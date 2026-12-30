# -*- coding: utf-8 -*-
"""Новогодний переполох — БД события, календарь, коэффициенты, Мастерская, Эльфы, производство, улучшения комнат, подарки и Инвентарь (этап 11)."""

import calendar
from bisect import bisect_left
import io
import json
import html
import math
import re
import secrets
import sqlite3
import time
from array import array
from functools import lru_cache
from contextlib import contextmanager
from datetime import date, datetime, timedelta
from pathlib import Path
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_UP
from fractions import Fraction
from typing import NamedTuple

# ==== ==== КАЛЕНДАРЬ СОБЫТИЯ ==== ====
EVENT_ID = "new_year"
EVENT_NAME = "Новогодний переполох"
_LEGACY_PERIOD_KEY = "event:new_year:last_calendar_period"
_HOLLY_GIFT_GRACE = 7 * 24 * 60 * 60
_DATE_PATTERN = re.compile(r"([0-9]{1,2})\.([0-9]{1,2})(?:\.([0-9]{2}|[0-9]{4}))?")

def _date_period(start_day, end_day):
    """Локальное время сервера; правая граница не включается."""
    if end_day < start_day:
        raise ValueError("Дата окончания не может быть раньше даты начала.")
    start = datetime.combine(start_day, datetime.min.time()).replace(minute=1)
    end = datetime.combine(end_day + timedelta(days=1), datetime.min.time())
    return int(start.timestamp()), int(end.timestamp())

def _standard_period(year):
    return _date_period(date(year, 12, 20), date(year + 1, 1, 11))

def _next_standard_start(period_end):
    """Первая стандартная дата начала не раньше исходного конца сезона."""
    year = datetime.fromtimestamp(period_end).year
    start = _standard_period(year)[0]
    return start if start >= period_end else _standard_period(year + 1)[0]

def _calendar_periods(now, override=None):
    """Текущий период и ближайший следующий.

    Ручной период заменяет стандартный до своего окончания. После него
    выбирается ближайший стандартный сезон, начинающийся не раньше окончания.
    """
    if override is not None:
        if now < override[0]:
            return None, override
        threshold = override[1]
    else:
        threshold = None

    reference = max(now, threshold) if threshold is not None else now
    year = datetime.fromtimestamp(reference).year
    periods = [_standard_period(y) for y in (year - 1, year, year + 1) if 1 <= y < 9999]
    if threshold is not None:
        periods = [p for p in periods if p[0] >= threshold]

    if override is not None and override[0] <= now < override[1]:
        current = override
    else:
        current = next((p for p in periods if p[0] <= now < p[1]), None)
    upcoming = next(p for p in periods if p[0] > now)
    return current, upcoming

def _period_text(period):
    if period is None:
        return ""
    start, end = period
    return (
        datetime.fromtimestamp(start).strftime("%d.%m.%Y %H:%M")
        + " — "
        + datetime.fromtimestamp(end - 1).strftime("%d.%m.%Y %H:%M")
    )

def _parse_date_token(token):
    match = _DATE_PATTERN.fullmatch(token)
    if not match:
        raise ValueError("Укажи даты в формате Д.М, Д.М.ГГ или Д.М.ГГГГ.")
    d, m = int(match[1]), int(match[2])
    try:
        date(2000, m, d)
    except ValueError:
        raise ValueError("Указана несуществующая дата.") from None
    y = int(match[3]) if match[3] is not None else None
    if match[3] is not None and len(match[3]) == 2:
        y += 2000
    if y is not None and not 1971 <= y <= 9996:
        raise ValueError("Укажи допустимый год (1971–9996).")
    return d, m, y

def _resolve_dates(start_token, end_token, now):
    sd, sm, sy = _parse_date_token(start_token)
    ed, em, ey = _parse_date_token(end_token)
    today = datetime.fromtimestamp(now).date()
    crosses_year = (em, ed) < (sm, sd)

    if sy is not None or ey is not None:
        if sy is None:
            sy = ey - int(crosses_year)
        if ey is None:
            ey = sy + int(crosses_year)
        candidates = [(sy, ey)]
    else:
        candidates = [(y, y + int(crosses_year))
                      for y in range(today.year - 1, min(today.year + 9, 9998))]

    invalid = False
    for start_year, end_year in candidates:
        try:
            start_day = date(start_year, sm, sd)
            end_day = date(end_year, em, ed)
        except ValueError:
            invalid = True
            continue
        if end_day < start_day:
            raise ValueError("Дата окончания не может быть раньше даты начала.")
        try:
            period = _date_period(start_day, end_day)
        except (ValueError, OSError, OverflowError):
            raise ValueError("Не удалось определить допустимый период.") from None
        if period[1] > now:
            return period
        if sy is not None or ey is not None:
            raise ValueError("Дата окончания уже прошла.")
    if invalid:
        raise ValueError("Указана несуществующая дата или не удалось подобрать период.")
    raise ValueError("Не удалось определить будущий период.")

def _month_from_now(now):
    local = datetime.fromtimestamp(now)
    year = local.year + int(local.month == 12)
    month = 1 if local.month == 12 else local.month + 1
    end_day = date(year, month, min(local.day, calendar.monthrange(year, month)[1]))
    end = datetime.combine(end_day + timedelta(days=1), datetime.min.time())
    return int(now), int(end.timestamp())

# ==== ==== КОЭФФИЦИЕНТЫ И СТАРТОВЫЕ ЗНАЧЕНИЯ ==== ====
class _Coefficient(NamedTuple):
    label: str
    default: Decimal
    minimum: Decimal
    maximum: Decimal
    step: object
    integer: bool

def _integer(label, default, minimum=1, maximum=1_000_000):
    return _Coefficient(label, Decimal(default), Decimal(minimum), Decimal(maximum), Decimal(1), True)

def _fraction(label, default, minimum="0", maximum="1000000", step=None):
    return _Coefficient(label, Decimal(str(default)), Decimal(str(minimum)), Decimal(str(maximum)),
                        Decimal(str(step)) if step is not None else None, False)

# ===== Редкость =====
# Код, название, вес, множитель улучшения, множитель продажи, шанс повышения, материалы.
_RARITY_SPECS = (
    ("common", "Обычная", "60", "1", "1", "60", 0),
    ("uncommon", "Необычная", "25", "1.1", "1.1", "35", 0),
    ("rare", "Редкая", "10", "1.2", "1.25", "15", 1),
    ("epic", "Эпическая", "4", "1.35", "1.5", "5", 2),
    ("legendary", "Легендарная", "0.9", "1.6", "2", "1", 3),
    ("ultimate", "Ультимативная", "0.1", "2", "3", None, 4),
)
_RARITY_ORDER = tuple(row[0] for row in _RARITY_SPECS)
_RARITY_LABELS = {row[0]: row[1] for row in _RARITY_SPECS}
_RARITY_SCALE = 10**6
_RARITY_EMOJI = dict(zip(_RARITY_ORDER, ("⬜","🟩","🟦","🟪","🟧","🟨")))

_COEFFICIENT_GROUPS = {
    "farm": ("Ферма", {
        "farm_rarity": _fraction("Коэффициент редкости", "0.8", "0.1", "2", "0.05"),
        "farm_max_reward": _integer("Максимальная награда, Падуб", 50, 1, 1000),
        "farm_cooldown_hours": _integer("Перезарядка, ч", 4, 1, 8760),
    }),
    "exchange": ("Обмен", {
        "exchange_base": _integer("Начальная цена Падуба", 5),
        "exchange_synth_base": _fraction("База поправки синтеза", "50.5", "0.000001"),
        "exchange_synth_step": _fraction("Рост поправки синтеза", "15"),
        "exchange_synth_weight": _fraction("Сила влияния синтеза", "1"),
        "exchange_holly_in": _integer("Падуб отдан за Детали", 5),
        "exchange_parts_out": _integer("Детали получены за Падуб", 3),
        "exchange_parts_in": _integer("Детали отданы за Падуб", 3),
        "exchange_holly_out": _integer("Падуб получен за Детали", 4),
    }),
    "workshop": ("Мастерская", {
        "workshop_fanfare_base": _integer("База Фанфар для уровня", 20),
        "workshop_fanfare_linear": _fraction("Линейный рост Фанфар", "5"),
        "workshop_fanfare_quad": _fraction("Квадратичный рост Фанфар", "0.4"),
        "room_cost_base": _integer("База цены комнаты", 10),
        "room_cost_linear": _fraction("Линейный рост цены", "3"),
        "room_cost_quad": _fraction("Квадратичный рост цены", "0.15"),
    }),
    "factory": ("Цех", {
        "factory_upgrade_parts_base": _integer("Начальная доплата за улучшение, Детали", 1),
        "factory_hours_initial": _fraction("Начальное время цикла, ч", "24", "1", "8760"),
        "factory_hours_min": _fraction("Минимальное время цикла, ч", "1", "0.01", "8760"),
        "factory_time_multiplier": _fraction("Множитель времени", "0.94", "0.01", "1"),
        "factory_parts_base": _integer("Начальная выработка за Эльфа", 3),
        "factory_parts_step_levels": _integer("Уровней на +1 Деталь", 5),
        "factory_elves_base": _integer("Начальный лимит Эльфов", 2, 0),
        "factory_elves_step_levels": _integer("Уровней на +1 Эльфа", 2),
    }),
    "warehouse": ("Склад", {
        "warehouse_parts_base": _integer("Начальный лимит Деталей", 20, 0),
        "warehouse_parts_linear": _fraction("Линейный рост лимита Деталей", "8"),
        "warehouse_parts_quad": _fraction("Квадратичный рост лимита Деталей", "0.5"),
        "warehouse_fanfare_pct_per_level": _fraction("Базовый бонус Фанфар за уровень, %", "2"),
        "warehouse_elves_base": _integer("Начальный лимит Эльфов", 1, 0),
        "warehouse_elves_step_levels": _integer("Уровней на +1 Эльфа", 2),
    }),
    "elves": ("Эльфы", {
        "elf_start": _integer("Стартовые постоянные Эльфы", 3, 0),
        "elf_hire_price": _integer("Цена найма, Падуб", 12),
        "elf_upkeep_daily": _integer("Содержание за сутки, Падуб", 3, 0),
        "elf_reward_step_levels": _integer("Уровней на повышение награды", 10),
        "elf_reward_max_level": _integer("Последний уровень награды", 50),
        "elf_restore_min_level": _integer("Уровень допуска восстановления", 30),
        "elf_restore_price": _integer("Цена восстановления, Падуб", 8),
    }),
    "gifts": ("Подарки", {
        "gift_price_growth_pct": _fraction("Рост цены подарков, коэффициент, %", "10", "0", "1000"),
        "gift_sender_variation_pct": _fraction("Максимальная поправка Фанфар отправителя, %", "50", "0", "100"),
        "gift_receiver_gain_pct": _fraction("Максимальный бонус Фанфар получателя, %", "150", "0", "1000"),
        "gift_receiver_loss_pct": _fraction("Максимальное снижение Фанфар получателя, %", "75", "0", "100"),
        "gift_warehouse_elf_pct": _fraction("Фанфары за Эльфа Склада, %", "2", "0", "1000"),
        "gift_factory_level_pct": _fraction("Цена продажи за уровень Цеха, %", "2", "0", "1000"),
        "gift_factory_elf_pct": _fraction("Цена продажи за Эльфа Цеха, %", "2", "0", "1000"),
        "gift_offer_ttl_hours": _integer("Срок предложения подарка, ч", 24, 1, 8760),
        "gift_pair_cooldown_hours": _integer("Перезарядка пары дарения, ч", 6, 1, 8760),
        "gift_merge_bonus_min": _fraction("Минимальный бонус объединения, %", "20", "0", "1000"),
        "gift_merge_bonus_max": _fraction("Максимальный бонус объединения, %", "35", "0", "1000"),
        "gift_random_price_parts": _integer("Цена Случайного подарка, Детали", 20),
        "gift_random_fanfare": _integer("Фанфары Случайного подарка", 15, 0),
    }),
    "security": ("С.А.Б. и Крампус", {
        "sab_elves_base": _integer("Начальный лимит Эльфов С.А.Б.", 2, 0),
        "sab_elves_step_levels": _integer("Уровней на +1 Эльфа С.А.Б.", 2),
        "coal_price_holly": _integer("Цена Угля, Падуб", 15),
        "coal_loss_pct": _fraction("Базовая потеря Фанфар, %", "15", "0.5", "100"),
        "coal_min_loss_pct": _fraction("Минимальная потеря Фанфар, %", "0.5", "0.000001", "100"),
        "coal_sab_level_pp": _fraction("Защита от Угля за уровень превосходства С.А.Б., п.п.", "0.5", "0", "100"),
        "coal_sab_elf_pp": _fraction("Защита от Угля за Эльфа С.А.Б., п.п.", "1", "0", "100"),
        "krampus_cost_holly": _integer("Цена Крампуса, Падуб", 25),
        "krampus_cost_parts": _integer("Цена Крампуса, Детали", 20),
        "krampus_steal_pct": _fraction("Кража Эльфов до защиты, %", "30", "0", "100"),
        "krampus_sab_level_pp": _fraction("Защита от Крампуса за уровень превосходства С.А.Б., п.п.", "1", "0", "100"),
        "krampus_sab_elf_pp": _fraction("Защита от Крампуса за Эльфа С.А.Б., п.п.", "2", "0", "100"),
        "krampus_min_attacker_level": _integer("Минимальный уровень атакующего", 10),
        "krampus_target_level_threshold": _integer("Уровень цели (строго выше)", 10, 0),
        "krampus_target_elf_threshold": _integer("Эльфов цели (строго больше)", 5, 0),
        "krampus_cooldown_hours": _integer("Перезарядка направленной пары, ч", 24, 1, 8760),
    }),
    "rarity": ("Редкость", {
        **{f"gift_rarity_{code}_weight": _fraction(f"{name}: вес выпадения", weight)
           for code, name, weight, _, _, _, _ in _RARITY_SPECS},
        **{f"gift_rarity_{code}_merge_pct": _fraction(f"{name}: шанс повышения при объединении, %", chance, "0", "100")
           for code, name, _, _, _, chance, _ in _RARITY_SPECS if chance is not None},
    }),
    "rarity_prices": ("Цены редкости", {
        "gift_upgrade_pct": _fraction("Доля исходной цены за улучшение, %", "50", "0.000001", "100"),
        **{f"gift_rarity_{code}_upgrade_mult": _fraction(f"{name}: множитель улучшения", price, "1", "100")
           for code, name, _, price, _, _, _ in _RARITY_SPECS},
        **{f"gift_rarity_{code}_sale_mult": _fraction(f"{name}: множитель продажи", sale, "1", "100")
           for code, name, _, _, sale, _, _ in _RARITY_SPECS},
        **{f"gift_rarity_{code}_min_mat": _integer(f"{name}: материалы за непродаваемый подарок", mats, 1, 4)
           for code, name, _, _, _, _, mats in _RARITY_SPECS if mats},
    }),
}
_COEFFICIENTS = {key: spec for _, specs in _COEFFICIENT_GROUPS.values() for key, spec in specs.items()}
_NUMBER_PATTERN = re.compile(r"[+-]?[0-9]{1,12}(?:[.,][0-9]{1,6})?")
_STAT_TAG = "NYCOF"
_RESET_TTL = 300

def _number_text(value):
    raw = format(value, "f")
    if "." in raw:
        raw = raw.rstrip("0").rstrip(".")
    return raw.replace(".", ",")

def _range_text(spec):
    result = f"{_number_text(spec.minimum)}–{_number_text(spec.maximum)}"
    if spec.integer:
        return result + ", целое"
    if spec.step is not None:
        return result + f", шаг {_number_text(spec.step)}"
    return result + ", до 6 знаков после запятой"

def _parse_coefficient(key, raw):
    spec = _COEFFICIENTS[key]
    text = str(raw)
    if not _NUMBER_PATTERN.fullmatch(text):
        raise ValueError("Укажи обычное число, без экспоненты, не более 6 знаков после запятой.")
    value = Decimal(text.replace(",", "."))
    if not value.is_finite() or not spec.minimum <= value <= spec.maximum:
        raise ValueError("Допустимые значения: " + _range_text(spec) + ".")
    if spec.integer and value != value.to_integral_value():
        raise ValueError("Для этой переменной допустимо только целое число.")
    if spec.step is not None and (value - spec.minimum) % spec.step != 0:
        raise ValueError("Допустимые значения: " + _range_text(spec) + ".")
    return value

def _validate_coefficients(values):
    """Проверки взаимосвязанных параметров без изменения игровых данных."""
    if values["factory_hours_min"] > values["factory_hours_initial"]:
        raise ValueError("Минимальное время Цеха не может превышать начальное.")
    if values["gift_merge_bonus_min"] > values["gift_merge_bonus_max"]:
        raise ValueError("Минимальный бонус объединения не может превышать максимальный.")
    if values["coal_min_loss_pct"] > values["coal_loss_pct"]:
        raise ValueError("Минимальная потеря Фанфар не может превышать базовую.")
    if (values["exchange_parts_out"] * values["exchange_holly_out"]
            > values["exchange_holly_in"] * values["exchange_parts_in"]):
        raise ValueError("Обратный обмен не может создать дополнительные ресурсы из ничего.")
    if not any(values[f"gift_rarity_{code}_weight"] > 0 for code in _RARITY_ORDER):
        raise ValueError("Хотя бы один вес редкости должен быть больше нуля.")

# ==== ==== ЕДИНЫЕ РАСЧЁТЫ ДЛЯ ПРИМЕРОВ И БУДУЩИХ ИГРОВЫХ КОМАНД ==== ====
def farm_weights(values):
    """Веса награды 1..N для Фермы и примеров коэффициентов."""
    n = int(values["farm_max_reward"])
    alpha = float(values["farm_rarity"])
    return tuple(k ** (-alpha) for k in range(1, n + 1))

def exchange_bio_cost(synth_level, values):
    """Цена 1 Падуба по уровню Синтеза, округление вверх без погрешности."""
    s = max(1, int(synth_level))
    price = Fraction(values["exchange_base"]) * (
        1 + Fraction(values["exchange_synth_weight"]) * Fraction(values["exchange_synth_step"])
        * (s - 1) / Fraction(values["exchange_synth_base"])
    )
    return math.ceil(price)

def workshop_next_fanfare(level, values):
    l = Decimal(max(1, int(level)))
    result = values["workshop_fanfare_base"] + values["workshop_fanfare_linear"] * l + values["workshop_fanfare_quad"] * l * l
    return int(result.to_integral_value(rounding=ROUND_CEILING))

def room_upgrade_cost(level, values, *, parts=False):
    """Общая цена в Падубе; у Цеха отдельно доплата Деталями с базы на 1-м уровне."""
    l = Decimal(max(1, int(level)) - int(parts))
    base = values["factory_upgrade_parts_base" if parts else "room_cost_base"]
    result = base + values["room_cost_linear"] * l + values["room_cost_quad"] * l * l
    return int(result.to_integral_value(rounding=ROUND_CEILING))

def factory_metrics(level, values):
    n = max(0, int(level) - 1)
    initial, minimum, factor = (values[k] for k in ("factory_hours_initial", "factory_hours_min", "factory_time_multiplier"))
    if factor == 1 or initial == minimum:
        hours = initial
    elif n > math.log(float(minimum / initial)) / math.log(float(factor)) + 1:
        hours = minimum
    else:
        hours = max(minimum, initial * factor ** n)
    parts = int(values["factory_parts_base"]) + n // int(values["factory_parts_step_levels"])
    elves = room_elf_limit("factory", level, values)
    return hours, parts, elves

def warehouse_metrics(level, values):
    n = max(0, int(level) - 1)
    parts = values["warehouse_parts_base"] + values["warehouse_parts_linear"] * n + values["warehouse_parts_quad"] * n * n
    bonus = values["warehouse_fanfare_pct_per_level"] * n
    elves = room_elf_limit("warehouse", level, values)
    return int(parts.to_integral_value(rounding=ROUND_FLOOR)), bonus, elves

def elf_level_reward(level, values):
    level = int(level)
    if level < 1 or level > int(values["elf_reward_max_level"]):
        return 0
    return 1 + (level - 1) // int(values["elf_reward_step_levels"])

# ==== ==== КАТАЛОГ И РАСЧЁТЫ ПОДАРКОВ ==== ====
class Gift(NamedTuple):
    name: str
    emoji: str
    currency: str
    price: int
    fanfare: int
    res: int
    mat: int
    components: tuple = ()

_GIFTS = {
    "candy": Gift("Карамелька", "🍬", "holly", 1, 1, 0, 0),
    "cookie": Gift("Печенье", "🍪", "holly", 3, 3, 0, 0),
    "gingerbread": Gift("Пряник", "🍪", "holly", 3, 3, 0, 0),
    "milk": Gift("Молоко", "🥛", "holly", 2, 2, 0, 0),
    "chocolate": Gift("Шоколад", "🍫", "holly", 4, 4, 0, 0),
    "mandarin": Gift("Мандарин", "🍊", "holly", 5, 5, 1, 1),
    "soldier": Gift("Солдатик", "💂", "parts", 15, 7, 3, 2),
    "doll": Gift("Кукла", "🎎", "parts", 15, 7, 3, 2),
    "model": Gift("Моделька", "🤖", "parts", 15, 7, 3, 2),
    "bear": Gift("Плюшевый мишка", "🧸", "parts", 15, 7, 2, 3),
    "fumo": Gift("Фумо", "🪆", "parts", 15, 7, 2, 3),
    "constructor": Gift("Конструктор", "🧰", "parts", 17, 9, 4, 3),
    "house": Gift("Домик", "🏠", "parts", 17, 9, 3, 4),
    "castle": Gift("Замок", "🏰", "parts", 17, 9, 3, 4),
    "plane": Gift("Самолётик", "🛩️", "parts", 16, 8, 4, 4),
    "car": Gift("Машинка", "🛻", "parts", 16, 8, 4, 4),
    "ship": Gift("Кораблик", "⛵", "parts", 16, 8, 4, 4),
    "cookies_milk": Gift("Печенье с молоком", "🍪🥛", "holly", 5, 4, 1, 1, ("cookie", "milk")),
    "nutcracker": Gift("Щелкунчик", "💂🏰", "parts", 32, 7, 4, 5, ("soldier", "castle")),
    "princess": Gift("Принцесса", "🎎🏰", "parts", 32, 7, 5, 4, ("doll", "castle")),
    "gundam": Gift("Гандам", "🪆🤖", "parts", 30, 8, 5, 6, ("fumo", "model")),
    "dollhouse": Gift("Кукольный домик", "🎎🏠", "parts", 32, 8, 6, 5, ("doll", "house")),
    "random": Gift("Случайный подарок", "🎁", "parts", 20, 15, 0, 0),
    "coal": Gift("Уголь", "🪨", "holly", 15, 0, 0, 0),
}
_GIFT_ALIASES = {g.name.casefold().replace("ё","е"): code for code,g in _GIFTS.items()}
_GIFT_ALIASES.update({
    "карамельку":"candy", "солдатика":"soldier", "куклу":"doll", "модельку":"model",
    "мишка":"bear", "мишку":"bear", "плюшевого мишку":"bear", "плюшевый мишку":"bear",
    "медведь":"bear", "медведя":"bear", "самолет":"plane", "самолетик":"plane",
    "машинку":"car", "щелкунчика":"nutcracker", "принцессу":"princess",
    "гандама":"gundam", "случайный":"random",
})

for _code,_gift in _GIFTS.items():
    if _gift.components:
        _a,_b=_gift.components
        _left=[k for k,v in _GIFT_ALIASES.items() if v==_a]
        _right=[k for k,v in _GIFT_ALIASES.items() if v==_b]
        for _first in _left:
            for _second in _right:
                for _sep in (" ","+"):
                    _GIFT_ALIASES[_first+_sep+_second]=_code
                    _GIFT_ALIASES[_second+_sep+_first]=_code
_GIFT_RANDOM_POOL=tuple(c for c in _GIFTS if c not in ("random","coal"))

def gift_parse(text):
    """Название (включая сочетание через +) с остатком для общего resolver."""
    raw=re.sub(r"\s*\+\s*", "+", re.sub(r"\s+", " ", str(text or "").strip()))
    low=raw.casefold().replace("ё","е")
    for alias in sorted(_GIFT_ALIASES,key=len,reverse=True):
        if low==alias or low.startswith(alias+" "):
            return _GIFT_ALIASES[alias],raw[len(alias):].strip()
    return None,raw

def _gift_round(n):
    return int(Decimal(n).to_integral_value(rounding=ROUND_HALF_UP))

def security_loss_pct(kind,attacker,defender,values):
    """С.А.Б. уменьшает размер потери, а не случайный шанс атаки."""
    if kind=="coal":
        base,minimum=values["coal_loss_pct"],values["coal_min_loss_pct"]
    elif kind=="krampus":
        base,minimum=values["krampus_steal_pct"],Decimal(0)
    else:
        raise ValueError("Неизвестный вид воздействия.")
    elves=int(defender["sab_elves"])
    if not elves:
        return base
    difference=max(0,int(defender["sab_level"])-int(attacker["sab_level"]))
    reduction=difference*values[kind+"_sab_level_pp"]+elves*values[kind+"_sab_elf_pp"]
    return max(minimum,base-reduction)

def security_loss_amount(kind,amount,attacker,defender,values):
    amount=max(0,int(amount))
    if not amount:
        return 0
    loss=_gift_round(Decimal(amount)*security_loss_pct(kind,attacker,defender,values)/100)
    return min(amount,max(1 if kind=="coal" else 0,loss))

def gift_price_factor(level,values):
    return 1+values["gift_price_growth_pct"]/100*(Decimal(max(1,int(level))).sqrt()-1)

def krampus_price(level,values):
    minimum=int(values["krampus_min_attacker_level"])
    factor=gift_price_factor(max(1,int(level)-minimum+1),values)
    return tuple(max(1,_gift_round(values[key]*factor)) for key in ("krampus_cost_holly","krampus_cost_parts"))

def gift_price(code,level,values):
    gift=_GIFTS[code]
    if gift.components:
        return sum(gift_price(c,level,values) for c in gift.components)
    base=values["gift_random_price_parts"] if code=="random" else values["coal_price_holly"] if code=="coal" else gift.price
    return max(1,_gift_round(base*gift_price_factor(level,values)))

def _gift_room_factor(player,room,level_pct,elf_pct):
    elves=int(player[room+"_elves"])
    return 1+(level_pct*(max(1,int(player[room+"_level"]))-1)+elf_pct*elves)/100 if elves else Decimal(1)

def gift_fanfares(base,sender,receiver,values):
    a,b=int(sender["workshop_level"]),int(receiver["workshop_level"])
    d=Decimal(a-b)/Decimal(a+b)
    source=1+values["gift_sender_variation_pct"]*d/100
    dest=1+values["gift_receiver_gain_pct" if d>=0 else "gift_receiver_loss_pct"]*d/100
    def amount(player,factor):
        bonus=_gift_room_factor(player,"warehouse",values["warehouse_fanfare_pct_per_level"],values["gift_warehouse_elf_pct"])
        return max(1,_gift_round(base*factor*bonus)) if base else 0
    return amount(sender,source),amount(receiver,dest)

def gift_sale(code,sender,receiver,values):
    gift=_GIFTS[code]
    factor=gift_price_factor(sender["workshop_level"],values)*_gift_room_factor(
        receiver,"factory",values["gift_factory_level_pct"],values["gift_factory_elf_pct"])
    def base(field):
        if not gift.components:
            return Decimal(getattr(gift,field))
        total=sum(getattr(_GIFTS[c],field) for c in gift.components)
        bonus=(values["gift_merge_bonus_min"]+values["gift_merge_bonus_max"])/200
        return max(Decimal(getattr(gift,field)),Decimal(total)*(1+bonus))
    return _gift_round(base("res")*factor),_gift_round(base("mat")*factor)

# ==== ==== КОЛЛЕКЦИОННЫЕ ПОДАРКИ: РЕДКОСТЬ И ЭКОНОМИКА ==== ====
def gift_rarity_weights(values, sources=None):
    """Целочисленные веса исходов. Без sources — платное присвоение редкости.
    При объединении sources содержит две редкости (None — без редкости).
    """
    if sources is None:
        return {code: int(values[f"gift_rarity_{code}_weight"] * _RARITY_SCALE)
                for code in _RARITY_ORDER}
    first, second = sources
    if first is None and second is None:
        return {None: 100 * _RARITY_SCALE}
    index = max(_RARITY_ORDER.index(code) for code in (first, second) if code is not None)
    code = _RARITY_ORDER[index]
    total = 100 * _RARITY_SCALE
    if index == len(_RARITY_ORDER) - 1:
        return {code: total}
    chance = int(values[f"gift_rarity_{code}_merge_pct"] * _RARITY_SCALE)
    return {code: total - chance, _RARITY_ORDER[index + 1]: chance}

def gift_rarity_percentages(values, sources=None):
    """Проценты для отображения: до шести знаков, в сумме ровно 100.
    Распределение остатков не влияет на точное случайное выпадение.
    """
    weights = gift_rarity_weights(values, sources)
    total = sum(weights.values())
    if not total:
        raise ValueError("Хотя бы один вес редкости должен быть больше нуля.")
    pairs = {code: divmod(weight * 100 * _RARITY_SCALE, total) for code, weight in weights.items()}
    rounded = {code: pair[0] for code, pair in pairs.items()}
    missing = 100 * _RARITY_SCALE - sum(rounded.values())
    for code in sorted(pairs, key=lambda key: pairs[key][1], reverse=True)[:missing]:
        rounded[code] += 1
    return {code: Decimal(amount) / _RARITY_SCALE for code, amount in rounded.items()}

def gift_roll_rarity(values, sources=None):
    """Один точный розыгрыш; вызывается только при подтверждённой операции."""
    weights = [(code, weight) for code, weight in gift_rarity_weights(values, sources).items() if weight > 0]
    if not weights:
        raise ValueError("Нет доступных редкостей.")
    if len(weights) == 1:
        return weights[0][0]
    ticket = secrets.randbelow(sum(weight for _, weight in weights))
    for code, weight in weights:
        if ticket < weight:
            return code
        ticket -= weight
    raise RuntimeError("Некорректное распределение редкости.")

def gift_upgrade_cost(code, level, rarity, values):
    """Валюта фактического вида и плата за первое присвоение редкости."""
    if code not in _GIFT_RANDOM_POOL or rarity not in _RARITY_ORDER:
        raise ValueError("Этому подарку нельзя присвоить указанную редкость.")
    cost = Decimal(gift_price(code, level, values)) * values["gift_upgrade_pct"] / 100
    cost *= values[f"gift_rarity_{rarity}_upgrade_mult"]
    return _GIFTS[code].currency, max(1, _gift_round(cost))

def gift_upgrade_quote(code, level, values):
    """Валюта, минимальная и максимальная плата среди возможных исходов."""
    prices = [gift_upgrade_cost(code, level, rarity, values)
              for rarity, weight in gift_rarity_weights(values).items() if weight > 0]
    if not prices:
        raise ValueError("Нет доступных редкостей.")
    amounts = [price for _, price in prices]
    return prices[0][0], min(amounts), max(amounts)

def gift_rarity_sale(code, base_res, base_mat, rarity, values):
    """Множитель к сохранённой исходной цене, а не к уже повышенной."""
    if rarity is None:
        return base_res, base_mat
    if code not in _GIFT_RANDOM_POOL or rarity not in _RARITY_ORDER:
        raise ValueError("Некорректная редкость подарка.")
    if not base_res and not base_mat:
        return 0, int(values.get(f"gift_rarity_{rarity}_min_mat", 0))
    factor = values[f"gift_rarity_{rarity}_sale_mult"]
    return _gift_round(Decimal(base_res) * factor), _gift_round(Decimal(base_mat) * factor)

# ==== ==== МАСТЕРСКАЯ: ЕДИНАЯ ФОРМУЛА ПРОГРЕССА ==== ====
_WORKSHOP_TAG = "NYWS"
_ROOM_SPECS = {
    "F": ("factory", "🏭", "Цех"),
    "W": ("warehouse", "⛺", "Склад"),
    "S": ("sab", "📡", "С.А.Б."),
}
_WORKSHOP_CONFIRM_TTL = 300
_SQLITE_INT_MAX = 2**63 - 1

class _RoomPayment(NamedTuple):
    holly: int
    parts: int
    exchange_units: int = 0
    exchange_parts: int = 0
    exchange_holly: int = 0
    error: str = ""

@lru_cache(maxsize=2)
def _fanfare_rounding_prefix(a, b, denominator):
    """Период поправок ceil для дробных коэффициентов; компактный массив."""
    result = array("Q", [0])
    a, b = a % denominator, b % denominator
    total = 0
    for k in range(1, denominator + 1):
        total += (-(a*k + b*k*k)) % denominator
        result.append(total)
    return result

def _quadratic_cost_prefix(n, base, linear, quad):
    """Сумма округлённых вверх цен от 1 до n, без обхода уровней."""
    n = max(0, int(n))
    if not n:
        return 0
    base = int(base)
    a_num, a_den = linear.as_integer_ratio()
    b_num, b_den = quad.as_integer_ratio()
    denominator = math.lcm(a_den, b_den)
    a, b = a_num*(denominator//a_den), b_num*(denominator//b_den)
    prefix = _fanfare_rounding_prefix(a, b, denominator)
    cycles, tail = divmod(n, denominator)
    summed = (base*n*denominator + a*n*(n+1)//2
              + b*n*(n+1)*(2*n+1)//6 + cycles*prefix[-1] + prefix[tail])
    return summed // denominator

def workshop_total_fanfare(level, values):
    """Сумма ceil(F(1))...ceil(F(level-1)), без обхода всех уровней."""
    return _quadratic_cost_prefix(int(level)-1, values["workshop_fanfare_base"],
                                  values["workshop_fanfare_linear"], values["workshop_fanfare_quad"])

def workshop_level_from_fanfare(total, values):
    """Максимальный уровень, суммарный порог которого уже достигнут."""
    total = max(0, int(total))
    low, high = 1, total//int(values["workshop_fanfare_base"]) + 2
    while low + 1 < high:
        middle = (low + high)//2
        if workshop_total_fanfare(middle, values) <= total:
            low = middle
        else:
            high = middle
    return low

def _first_level_elf_reward(old_high, level, values):
    """Сумма наград за впервые достигнутые уровни, не за стартовый 1-й."""
    step = int(values["elf_reward_step_levels"])
    stop = int(values["elf_reward_max_level"])
    def cumulative(n):
        q, r = divmod(max(0, min(n, stop)), step)
        return step*q*(q+1)//2 + r*(q+1)
    return max(0, cumulative(level)-cumulative(max(1, old_high)))

def room_elf_limit(room, level, values):
    return int(values[room+"_elves_base"]) + (max(1,int(level))-1)//int(values[room+"_elves_step_levels"])

def _coefficient_examples(group, values):
    v = values
    if group == "farm":
        weights = farm_weights(v)
        total = math.fsum(weights)
        mean = math.fsum(i * w for i, w in enumerate(weights, 1)) / total
        daily = mean * 24 / float(v["farm_cooldown_hours"])
        def fmt(x):
            return f"{x:.2f}".replace(".", ",")
        return [
            f"Шанс 1 Падуба: {fmt(100 * weights[0] / total)}%",
            f"Шанс {len(weights)} Падуба: {fmt(100 * weights[-1] / total)}%",
            f"Средняя награда: {fmt(mean)} Падуба",
            f"Средняя добыча за сутки при своевременных попытках: {fmt(daily)} Падуба",
        ]
    if group == "exchange":
        result = ["<i>S — уровень Синтеза.</i>"]
        if not v["exchange_synth_weight"] or not v["exchange_synth_step"]:
            result.append("<b>Влияние Синтеза отключено: цена фиксирована.</b>")
        for s in (1, 5, 10, 25, 100, 500):
            result.append(f"S={s} → {exchange_bio_cost(s, v)} био-материалов за 1 Падуб")
        return result + [
            f"{_number_text(v['exchange_holly_in'])} Падуб → {_number_text(v['exchange_parts_out'])} Детали",
            f"{_number_text(v['exchange_parts_in'])} Детали → {_number_text(v['exchange_holly_out'])} Падуб",
        ]
    if group == "workshop":
        return [f"Ур. {l} → {l+1}: {workshop_next_fanfare(l, v)} Фанфар; комната — {room_upgrade_cost(l, v)} Падуб"
                for l in (1, 5, 10, 25, 50)]
    if group == "factory":
        result = []
        for l in (1, 5, 10, 25, 50):
            hours, parts, elves = factory_metrics(l, v)
            result.append(f"Ур. {l}: {_number_text(hours.quantize(Decimal('0.01')))} ч, {parts} Деталей/Эльф, лимит {elves}; улучшение +{room_upgrade_cost(l, v, parts=True)} Деталей")
        return result
    if group == "warehouse":
        result = []
        for l in (1, 5, 10, 25, 50):
            parts, bonus, elves = warehouse_metrics(l, v)
            result.append(f"Ур. {l}: Детали {parts}; базовые Фанфары +{_number_text(bonus)}%; Эльфы {elves}")
        return result + ["Инвентарь подарков не ограничивается вместимостью Склада."]
    if group == "elves":
        return [f"Стартовые Эльфы: {int(v['elf_start'])} (ур. 1)."] + [
            f"На уровне {l}: +{elf_level_reward(l, v)} Эльфов при первом достижении"
            for l in (2, 10, 11, 20, 30, 40, 50, 51)]
    if group == "gifts":
        return [f"Объединение: +{_number_text(v['gift_merge_bonus_min'])}–{_number_text(v['gift_merge_bonus_max'])}% к сумме исходных цен.",
                *[f"Мастерская {l} ур.: Мишка {gift_price('bear',l,v)} 🧩; Случайный {gift_price('random',l,v)} 🧩" for l in (1,10,50,100)],
                "Фанфары учитывают разницу уровней и работающих Эльфов Склада."]
    if group == "rarity":
        chances = gift_rarity_percentages(v)
        return ["Веса относительны; фактические проценты пересчитываются до суммы 100%.",
                *[f"{_RARITY_LABELS[code]}: {_number_text(chances[code])}%" for code in _RARITY_ORDER],
                "Проценты показаны с точностью до 6 знаков; розыгрыш использует точные веса.",
                "Шанс перейти на одну ступень выше при объединении (от наибольшей редкости):",
                *[f"{_RARITY_LABELS[code]} → {_RARITY_LABELS[next_code].lower()}: "
                  f"{_number_text(gift_rarity_percentages(v, (code, None)).get(next_code, 0))}%"
                  for code, next_code in zip(_RARITY_ORDER, _RARITY_ORDER[1:])],
                "Два подарка без редкости — результат без редкости. Если редкость есть хотя бы у одного, "
                "результат не ниже наибольшей исходной. Ультимативная — предел."]
    if group == "rarity_prices":
        _, low, high = gift_upgrade_quote("bear", 1, v)
        return [f"Улучшение Мишки на ур. 1: {low}–{high} Деталей для возможных исходов.",
                "Плата зависит от выпавшей редкости. Для сладостей — Падуб, для игрушек — Детали.",
                "Продажа: пример исходных 100 био-ресурсов и 100 био-материалов.",
                *[f"{_RARITY_LABELS[code]}: Мишка — {gift_upgrade_cost('bear', 1, code, v)[1]} Деталей; "
                  f"продажа — {gift_rarity_sale('bear', 100, 100, code, v)[0]} каждого ресурса; "
                  f"Карамелька — {gift_rarity_sale('candy', 0, 0, code, v)[1]} био-материалов."
                  for code in _RARITY_ORDER],
                "Дарение остаётся без редкости; Уголь не улучшается."]
    return [
        "Лимит Эльфов С.А.Б.: " + "; ".join(f"{l} ур — {room_elf_limit('sab', l, v)}" for l in (1, 3, 5, 10, 25)),
        f"Базовая потеря Фанфар от Угля: {_number_text(v['coal_loss_pct'])}%; минимум {_number_text(v['coal_min_loss_pct'])}%.",
        f"Крампус: до {_number_text(v['krampus_steal_pct'])}% текущих Эльфов до учёта защиты.",
        *[f"Цена Крампуса на ур. {l}: {krampus_price(l,v)[0]} ☘️ + {krampus_price(l,v)[1]} 🧩" for l in (int(v["krampus_min_attacker_level"]),int(v["krampus_min_attacker_level"])+15,int(v["krampus_min_attacker_level"])+40)],
        "Без Эльфов защиты нет. Сравниваются уровни С.А.Б. цели и отправителя; к положительной разнице прибавляется бонус защитников.",
        *[f"С.А.Б. 1 → {l}, Эльфов цели {min(2,room_elf_limit('sab',l,v))}: Уголь "
          f"{_number_text(security_loss_pct('coal',{'sab_level':1},{'sab_level':l,'sab_elves':min(2,room_elf_limit('sab',l,v))},v))}%; "
          f"Крампус {security_loss_amount('krampus',20,{'sab_level':1},{'sab_level':l,'sab_elves':min(2,room_elf_limit('sab',l,v))},v)}/20 Эльфов"
          for l in (1,5,10,20,30)],
    ]

# ==== ==== БАЗА ДАННЫХ СОБЫТИЯ ==== ====
class NewYearEvent:
    """Интерфейс штатного загрузчика, без самостоятельных потоков.

    Своя SQLite-БД в data/. Основная БД используется через переданные
    функции BioWar; общий DB_LOCK обеспечивает единый порядок доступа.
    """

    def __init__(self, *, db_path, db_lock, main_db_one, main_db_exec, now,
                 keyboard, button, lead_button, icon_button=None,
                 skill_operation=None, user_label=None, blocked=None,
                 default_name=None, validate_name=None, fmt_short=None, fmt_full=None, plural=None,
                 bio_operation=None, lab_exchange_info=None, gender_pick=None, bot_id=None, gift_credit=None,
                 collectibles_enabled=None):
        self._db_path = Path(db_path)
        self._db_lock = db_lock
        self._main_db_one = main_db_one
        self._main_db_exec = main_db_exec
        self._now = now
        self._keyboard = keyboard
        self._button = button
        self._lead_button = lead_button
        self._icon_button = icon_button or (lambda emoji, **kw: self._lead_button(emoji, "", **kw))
        self._skill_operation = skill_operation
        self._bio_operation = bio_operation
        self._gift_credit = gift_credit
        self._collectibles_enabled = collectibles_enabled or (lambda: False)
        self._test_gift_number = 0
        self._lab_exchange_info = lab_exchange_info or (lambda uid: (1, 0))
        self._user_label = user_label or (lambda uid: f"<code>{int(uid)}</code>")
        self._blocked = blocked or (lambda uid: False)
        self._gender_pick = gender_pick or (lambda uid,key: {"ny_received":"получил","ny_owner":"Хозяин"}.get(key,""))
        self._bot_id = bot_id or (lambda: 0)
        self._fmt_amount = lambda value: str(int(value))
        self._default_name = default_name or (lambda uid: f"им. {uid}")
        self._validate_name = validate_name or (lambda name: bool(name.strip()) and len(name)<=40)
        self._fmt_short = fmt_short or self._fmt_amount
        self._fmt_full = fmt_full or self._fmt_amount
        self._plural = plural or (lambda n,a,b,c: c if 11<=abs(n)%100<=14 else
                                  a if abs(n)%10==1 else b if 2<=abs(n)%10<=4 else c)
        self._workshop_requests = {}
        self._inventory_requests = {}
        self._reset_requests = {}
        self._initialize_database()

    @contextmanager
    def _database(self, *, write=False, initialize=False):
        """Короткоживущее соединение; автоматические commit/rollback и close."""
        with self._db_lock:
            if not initialize and not self._db_path.is_file():
                raise FileNotFoundError("Файл БД новогоднего события недоступен.")
            db = sqlite3.connect(str(self._db_path), timeout=8)
            db.row_factory = sqlite3.Row
            try:
                db.execute("PRAGMA busy_timeout=8000")
                db.execute("PRAGMA foreign_keys=ON")
                if initialize:
                    mode = db.execute("PRAGMA journal_mode=WAL").fetchone()[0]
                    if mode.casefold() != "wal":
                        raise RuntimeError("Не удалось включить WAL для БД события.")
                db.execute("PRAGMA synchronous=FULL")
                if write:
                    db.execute("BEGIN IMMEDIATE")
                with db:
                    yield db
            finally:
                db.close()

    def _initialize_database(self):
        """Перенос единственного календарного ключа из основной БД (этап 01).

        Сначала надёжно сохраняется значение в БД события, затем удаляется
        старая запись. Повторный запуск не перезаписывает более новые данные.
        """
        self._db_path.parent.mkdir(parents=True, exist_ok=True)
        with self._db_lock:
            legacy = self._main_db_one(
                "SELECT value FROM bot_runtime_settings WHERE key=?",
                (_LEGACY_PERIOD_KEY,),
            )
            with self._database(write=True, initialize=True) as db:
                db.execute("""
                    CREATE TABLE IF NOT EXISTS event_calendar (
                        id INTEGER PRIMARY KEY CHECK (id=1),
                        override_start INTEGER,
                        override_end INTEGER,
                        observed_start INTEGER,
                        observed_end INTEGER,
                        updated_by INTEGER,
                        updated_at INTEGER,
                        CHECK (
                            (override_start IS NULL AND override_end IS NULL)
                            OR (override_start IS NOT NULL AND override_end IS NOT NULL
                                AND override_end>override_start)
                        ),
                        CHECK (
                            (observed_start IS NULL AND observed_end IS NULL)
                            OR (observed_start IS NOT NULL AND observed_end IS NOT NULL
                                AND observed_end>observed_start)
                        )
                    )
                """)
                db.execute("INSERT OR IGNORE INTO event_calendar(id) VALUES (1)")
                db.execute("""
                    CREATE TABLE IF NOT EXISTS event_coefficients (
                        id INTEGER PRIMARY KEY CHECK (id=1),
                        overrides TEXT NOT NULL DEFAULT '{}',
                        revision INTEGER NOT NULL DEFAULT 0 CHECK (revision>=0),
                        updated_by INTEGER,
                        updated_at INTEGER
                    )
                """)
                db.execute("INSERT OR IGNORE INTO event_coefficients(id) VALUES (1)")

                legacy_values = json.loads(db.execute(
                    "SELECT overrides FROM event_coefficients WHERE id=1").fetchone()[0])
                if isinstance(legacy_values, dict) and "gift_collectibles_enabled" in legacy_values:
                    previous = str(legacy_values["gift_collectibles_enabled"])
                    if previous not in ("0", "1"):
                        raise ValueError("Некорректное состояние коллекционных карточек.")
                    self._main_db_exec(
                        "INSERT OR IGNORE INTO bot_runtime_settings(key,value) VALUES (?,?)",
                        ("gift_collectibles_enabled", previous), commit=True,
                    )
                self._read_coefficients(db, migrate=True)
                if legacy is not None:
                    period = json.loads(legacy[0])
                    if (
                        not isinstance(period, list) or len(period) != 2
                        or any(type(t) is not int for t in period)
                        or period[0] >= period[1]
                    ):
                        raise ValueError("Некорректный календарь этапа 01; перенос отменён.")
                    db.execute(
                        "UPDATE event_calendar SET observed_start=?, observed_end=? "
                        "WHERE id=1 AND observed_start IS NULL",
                        tuple(period),
                    )
                preferences_exist=db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='event_user_settings'").fetchone()
                had_summary=db.execute("SELECT 1 FROM pragma_table_info('event_seasons') WHERE name='stats_partial_since'").fetchone()
                self._create_season_tables(db)
                if had_summary is None:
                    db.execute("UPDATE event_seasons SET stats_partial_since=? WHERE closed_at IS NULL",(int(self._now()),))
                if preferences_exist is None:
                    for row in db.execute("SELECT user_id FROM event_players UNION SELECT owner_id FROM event_gifts").fetchall():
                        uid=int(row[0])
                        if self._gift_is_bot(uid):
                            continue
                        old=self._main_db_one("SELECT COALESCE(hide_lab,0) FROM labs WHERE user_id=?",(uid,))
                        if old is not None and int(old[0] or 0)==1:
                            db.execute("INSERT OR IGNORE INTO event_user_settings(user_id,workshop_hidden) VALUES(?,1)",(uid,))
                now = int(self._now())
                self._migrate_observed_season(db, now)
                status=self._sync_lifecycle(db, now)
                if status["state"]=="active":
                    self._tick_workers(db,status["season_id"],now)

            if legacy is not None:
                self._main_db_exec(
                    "DELETE FROM bot_runtime_settings WHERE key=? AND value=?",
                    (_LEGACY_PERIOD_KEY, legacy[0]),
                    commit=True,
                )

            self._recover_event_operations()

    def reload_after_restore(self):
        """Восстановление из согласованного снимка; старые предосмотры недействительны."""
        with self._db_lock:
            self._workshop_requests.clear();self._inventory_requests.clear();self._reset_requests.clear()
            self._initialize_database()

    @staticmethod
    def _read_calendar(db):
        row = db.execute("SELECT * FROM event_calendar WHERE id=1").fetchone()
        if row is None:
            raise RuntimeError("Нет строки календаря события.")
        return row

    @staticmethod
    def _status_from_row(row, now):
        override = (
            (row["override_start"], row["override_end"])
            if row["override_start"] is not None else None
        )
        observed = (
            (row["observed_start"], row["observed_end"])
            if row["observed_start"] is not None else None
        )
        active, upcoming = _calendar_periods(now, override)
        if active is not None:
            state, label, period = "active", "Активен", active
        elif observed is not None and observed[1] <= now:
            state, label, period = "completed", "Завершён", observed
        else:
            state, label, period = "unavailable", "Недоступен", None
        return {
            "state": state,
            "label": label,
            "period": period,
            "period_text": _period_text(period),
            "next_period": upcoming,
            "next_period_text": _period_text(upcoming),
            "override_text": _period_text(override) if override and override[1] > now else "",
        }

    def status(self):
        """Состояние и сроки с предварительной синхронизацией жизненного цикла."""
        with self._database(write=True) as db:
            return self._sync_lifecycle(db, int(self._now()))

    def appearance_active(self):
        """Неизменяющая БД проверка общей темы, безопасная при сборке кнопок события."""
        with self._database() as db:
            now=int(self._now())
            status=self._status_from_row(self._read_calendar(db),now)
            if status["state"]!="active":
                return False
            season=self._open_season(db)
            if season is not None and int(season["period_end"])>now:
                return True
            return db.execute("SELECT 1 FROM event_seasons WHERE period_start=? AND period_end=? AND closed_at IS NOT NULL",
                              status["period"]).fetchone() is None

    def tick(self):
        """Существующий housekeeping, без нового потока."""
        with self._database(write=True) as db:
            now=int(self._now())
            status=self._sync_lifecycle(db,now)
            if status["state"]=="active":
                self._tick_workers(db,status["season_id"],now)
        self._recover_event_operations()

    def event_notice_batch(self,kind,chat_ids=None,limit=60):
        """Снимок адресатов и очередь уведомлений старта/завершения."""
        if kind not in ("start","finish"):
            raise ValueError("Неизвестный вид уведомления.")
        table="event_"+kind+"_notices"
        queued=kind+"_notice_queued"
        with self._database(write=True) as db:
            now=int(self._now())
            status=self._sync_lifecycle(db,now)
            if kind=="start":
                if status["state"]!="active":
                    return None,[],None
                season=self._open_season(db)
                summary=None
            else:
                season=db.execute("SELECT * FROM event_seasons s WHERE closed_at IS NOT NULL AND finish_summary<>'' "
                                  "AND (finish_notice_queued=0 OR EXISTS(SELECT 1 FROM event_finish_notices n "
                                  "WHERE n.season_id=s.season_id AND n.done=0 AND n.retry_at<=?)) ORDER BY season_id LIMIT 1",
                                  (now,)).fetchone()
                if season is None:
                    return None,[],None
                summary=json.loads(season["finish_summary"])
            sid=int(season["season_id"])
            if not season[queued]:
                if chat_ids is None:
                    return sid,None,summary
                db.executemany(f"INSERT OR IGNORE INTO {table}(season_id,chat_id) VALUES(?,?)",
                               ((sid,int(cid)) for cid in set(chat_ids) if int(cid)!=0))
                db.execute(f"UPDATE event_seasons SET {queued}=1 WHERE season_id=?",(sid,))
            rows=db.execute(f"SELECT chat_id FROM {table} WHERE season_id=? AND done=0 AND retry_at<=? "
                            "ORDER BY attempts,chat_id LIMIT ?",(sid,now,max(1,int(limit)))).fetchall()
            return sid,[int(r[0]) for r in rows],summary

    def mark_event_notice(self,kind,sid,chat_id,*,done,retry_after=120):
        if kind not in ("start","finish"):
            raise ValueError("Неизвестный вид уведомления.")
        with self._database(write=True) as db:
            db.execute(f"UPDATE event_{kind}_notices SET attempts=attempts+1,"
                       "done=CASE WHEN ? OR attempts>=4 THEN 1 ELSE 0 END,retry_at=? "
                       "WHERE season_id=? AND chat_id=? AND done=0",
                       (int(bool(done)),int(self._now())+max(1,int(retry_after)),int(sid),int(chat_id)))

    # ==== ==== СЕЗОННЫЕ ДАННЫЕ И ЖИЗНЕННЫЙ ЦИКЛ ==== ====
    @staticmethod
    def _create_season_tables(db):
        """Создаём таблицы в уже открытой транзакции обновления БД."""
        db.execute("""
            CREATE TABLE IF NOT EXISTS event_seasons (
                season_id INTEGER PRIMARY KEY AUTOINCREMENT,
                period_start INTEGER NOT NULL,
                period_end INTEGER NOT NULL CHECK(period_end>period_start),
                next_standard_start INTEGER NOT NULL CHECK(next_standard_start>=period_end),
                created_at INTEGER NOT NULL,
                closed_at INTEGER CHECK(closed_at IS NULL OR closed_at=period_end),
                paused_at INTEGER,
                paused_seconds INTEGER NOT NULL DEFAULT 0 CHECK(paused_seconds>=0),
                CHECK(closed_at IS NULL OR paused_at IS NULL)
            )
        """)
        season_columns={row[1] for row in db.execute("PRAGMA table_info(event_seasons)")}
        for column,definition in (
            ("start_notice_queued","INTEGER NOT NULL DEFAULT 0"),
            ("finish_notice_queued","INTEGER NOT NULL DEFAULT 0"),
            ("finish_summary","TEXT NOT NULL DEFAULT ''"),
            ("stats_partial_since","INTEGER NOT NULL DEFAULT 0"),
            ("spent_holly","TEXT NOT NULL DEFAULT '0'"),
            ("spent_parts","TEXT NOT NULL DEFAULT '0'"),
        ):
            if column not in season_columns:
                db.execute(f"ALTER TABLE event_seasons ADD COLUMN {column} {definition}")
        for kind in ("start","finish"):
            db.execute(f"""CREATE TABLE IF NOT EXISTS event_{kind}_notices (
                season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
                chat_id INTEGER NOT NULL,
                done INTEGER NOT NULL DEFAULT 0,
                retry_at INTEGER NOT NULL DEFAULT 0,
                attempts INTEGER NOT NULL DEFAULT 0,
                PRIMARY KEY(season_id,chat_id)
            ) WITHOUT ROWID""")
        db.execute("""CREATE TABLE IF NOT EXISTS event_participants (
            season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
            user_id INTEGER NOT NULL CHECK(user_id>0),
            PRIMARY KEY(season_id,user_id)
        ) WITHOUT ROWID""")

        db.execute("""
            CREATE UNIQUE INDEX IF NOT EXISTS event_one_open_season
            ON event_seasons((1)) WHERE closed_at IS NULL
        """)
        db.execute("""
            CREATE TABLE IF NOT EXISTS event_players (
                season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
                user_id INTEGER NOT NULL CHECK(user_id>0),
                created_at INTEGER NOT NULL,
                holly INTEGER NOT NULL DEFAULT 0 CHECK(holly>=0),
                parts INTEGER NOT NULL DEFAULT 0 CHECK(parts>=0),
                fanfares INTEGER NOT NULL DEFAULT 0 CHECK(fanfares>=0),
                workshop_level INTEGER NOT NULL DEFAULT 1 CHECK(workshop_level>=1),
                highest_workshop_level INTEGER NOT NULL DEFAULT 1
                    CHECK(highest_workshop_level>=workshop_level),
                permanent_elves INTEGER NOT NULL CHECK(permanent_elves>=0),
                hired_elves INTEGER NOT NULL DEFAULT 0 CHECK(hired_elves>=0),
                factory_level INTEGER NOT NULL DEFAULT 1 CHECK(factory_level>=1),
                warehouse_level INTEGER NOT NULL DEFAULT 1 CHECK(warehouse_level>=1),
                sab_level INTEGER NOT NULL DEFAULT 1 CHECK(sab_level>=1),
                factory_elves INTEGER NOT NULL DEFAULT 0 CHECK(factory_elves>=0),
                warehouse_elves INTEGER NOT NULL DEFAULT 0 CHECK(warehouse_elves>=0),
                sab_elves INTEGER NOT NULL DEFAULT 0 CHECK(sab_elves>=0),
                CHECK(factory_elves+warehouse_elves+sab_elves<=permanent_elves+hired_elves),
                PRIMARY KEY(season_id, user_id)
            ) WITHOUT ROWID
        """)

        columns = {row[1] for row in db.execute("PRAGMA table_info(event_players)")}
        for column, definition in (
            ("workshop_name", "TEXT NOT NULL DEFAULT ''"),
            ("gifts_sent", "INTEGER NOT NULL DEFAULT 0 CHECK(gifts_sent>=0)"),
            ("gifts_received", "INTEGER NOT NULL DEFAULT 0 CHECK(gifts_received>=0)"),
            ("workshop_open", "INTEGER NOT NULL DEFAULT 1 CHECK(workshop_open IN (0,1))"),
            ("farm_last_active_at", "INTEGER"),
            ("factory_clock", "INTEGER"),
            ("factory_progress", "INTEGER NOT NULL DEFAULT 0 CHECK(factory_progress>=0)"),
            ("lost_permanent_elves", "INTEGER NOT NULL DEFAULT 0 CHECK(lost_permanent_elves>=0)"),
            ("level_notice_from", "INTEGER NOT NULL DEFAULT 0 CHECK(level_notice_from>=0)"),
            ("level_notice_to", "INTEGER NOT NULL DEFAULT 0 CHECK(level_notice_to>=0)"),
            ("level_notice_elves", "INTEGER NOT NULL DEFAULT 0 CHECK(level_notice_elves>=0)"),
        ):
            if column not in columns:
                db.execute(f"ALTER TABLE event_players ADD COLUMN {column} {definition}")

        db.execute("""CREATE TABLE IF NOT EXISTS event_user_settings (
            user_id INTEGER PRIMARY KEY CHECK(user_id>0),
            enabled INTEGER NOT NULL DEFAULT 1 CHECK(enabled IN (0,1)),
            workshop_hidden INTEGER NOT NULL DEFAULT 0 CHECK(workshop_hidden IN (0,1))
        )""")
        db.execute("""CREATE TABLE IF NOT EXISTS event_user_pauses (
            id INTEGER PRIMARY KEY,
            season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
            user_id INTEGER NOT NULL CHECK(user_id>0),
            started_at INTEGER NOT NULL,
            active_at INTEGER NOT NULL,
            ended_at INTEGER CHECK(ended_at IS NULL OR ended_at>=started_at)
        )""")
        db.execute("CREATE UNIQUE INDEX IF NOT EXISTS event_user_pause_open ON event_user_pauses(season_id,user_id) WHERE ended_at IS NULL")
        db.execute("CREATE INDEX IF NOT EXISTS event_user_pause_history ON event_user_pauses(season_id,user_id,started_at)")

        db.execute("""CREATE TABLE IF NOT EXISTS event_bot_wallet (
            id INTEGER PRIMARY KEY CHECK(id=1),
            holly INTEGER NOT NULL DEFAULT 0 CHECK(typeof(holly)='integer' AND holly>=0),
            parts INTEGER NOT NULL DEFAULT 0 CHECK(typeof(parts)='integer' AND parts>=0)
        )""")
        db.execute("INSERT OR IGNORE INTO event_bot_wallet(id) VALUES(1)")

        db.execute("""CREATE TABLE IF NOT EXISTS event_gift_offers (
            token TEXT PRIMARY KEY CHECK(length(token)=32),
            season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
            sender_id INTEGER NOT NULL CHECK(sender_id>0),
            target_id INTEGER NOT NULL DEFAULT 0 CHECK(target_id>=0),
            target_username TEXT NOT NULL DEFAULT '',
            code TEXT NOT NULL,
            currency TEXT NOT NULL CHECK(currency IN ('holly','parts')),
            price INTEGER NOT NULL CHECK(price>0),
            comment TEXT NOT NULL DEFAULT '',
            created_at INTEGER NOT NULL,
            expires_at INTEGER NOT NULL CHECK(expires_at>created_at),
            inline INTEGER NOT NULL CHECK(inline IN (0,1)),
            chat_id INTEGER NOT NULL DEFAULT 0,
            message_id INTEGER NOT NULL DEFAULT 0,
            accepted_at INTEGER,
            chat_instance TEXT NOT NULL DEFAULT '',
            actual_code TEXT,
            gift_id INTEGER,
            sender_fanfare INTEGER,
            recipient_fanfare INTEGER
        )""")
        offer_columns={row[1] for row in db.execute("PRAGMA table_info(event_gift_offers)")}
        if "chat_instance" not in offer_columns:
            db.execute("ALTER TABLE event_gift_offers ADD COLUMN chat_instance TEXT NOT NULL DEFAULT ''")
        db.execute("""CREATE TABLE IF NOT EXISTS event_chat_instances (
            chat_instance TEXT PRIMARY KEY,
            chat_id INTEGER NOT NULL CHECK(chat_id<0)
        )""")
        db.execute("CREATE INDEX IF NOT EXISTS event_chat_instances_chat ON event_chat_instances(chat_id)")
        db.execute("CREATE INDEX IF NOT EXISTS event_gift_pair ON event_gift_offers(season_id,sender_id,target_id,accepted_at)")
        db.execute("CREATE INDEX IF NOT EXISTS event_gift_pending_expiry ON event_gift_offers(expires_at) WHERE accepted_at IS NULL")
        db.execute("""CREATE TABLE IF NOT EXISTS event_krampus_attacks (
            attack_id INTEGER PRIMARY KEY AUTOINCREMENT,
            season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
            attacker_id INTEGER NOT NULL CHECK(attacker_id>0),
            target_id INTEGER NOT NULL CHECK(target_id>0 AND target_id<>attacker_id),
            attempted_at INTEGER NOT NULL,
            holly_cost INTEGER NOT NULL CHECK(holly_cost>=0),
            parts_cost INTEGER NOT NULL CHECK(parts_cost>=0),
            permanent_stolen INTEGER NOT NULL CHECK(permanent_stolen>=0),
            hired_stolen INTEGER NOT NULL CHECK(hired_stolen>=0)
        )""")
        db.execute("CREATE INDEX IF NOT EXISTS event_krampus_pair ON event_krampus_attacks(season_id,attacker_id,target_id,attempted_at)")

        db.execute("""
            CREATE TABLE IF NOT EXISTS event_hired_elves (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                season_id INTEGER NOT NULL,
                user_id INTEGER NOT NULL,
                hired_at INTEGER NOT NULL,
                due_at INTEGER NOT NULL,
                amount INTEGER NOT NULL CHECK(amount>0),
                room TEXT NOT NULL DEFAULT '0' CHECK(room IN ('0','F','W','S')),
                FOREIGN KEY (season_id,user_id) REFERENCES event_players(season_id,user_id) ON DELETE CASCADE
            )
        """)
        db.execute("CREATE INDEX IF NOT EXISTS event_hired_due ON event_hired_elves(season_id,user_id,due_at,hired_at,id)")

        db.execute("""
            CREATE TABLE IF NOT EXISTS event_gifts (
                gift_id INTEGER PRIMARY KEY AUTOINCREMENT,
                season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
                owner_id INTEGER NOT NULL CHECK(owner_id>0),
                sender_id INTEGER CHECK(sender_id>0),
                gift_code TEXT NOT NULL CHECK(length(gift_code)>0),
                purchase_currency TEXT NOT NULL CHECK(purchase_currency IN ('holly', 'parts')),
                sell_bio_materials INTEGER NOT NULL DEFAULT 0 CHECK(sell_bio_materials>=0),
                sell_bio_resources INTEGER NOT NULL DEFAULT 0 CHECK(sell_bio_resources>=0),
                comment TEXT NOT NULL DEFAULT '',
                acquired_at INTEGER NOT NULL,
                expires_at INTEGER,
                permanent INTEGER NOT NULL DEFAULT 0 CHECK(permanent IN (0,1))
            )
        """)
        gift_columns={row[1] for row in db.execute("PRAGMA table_info(event_gifts)")}
        if "permanent" not in gift_columns:
            db.execute("ALTER TABLE event_gifts ADD COLUMN permanent INTEGER NOT NULL DEFAULT 0 CHECK(permanent IN (0,1))")
        if "sale_op" not in gift_columns:
            db.execute("ALTER TABLE event_gifts ADD COLUMN sale_op TEXT")
        if "merge_components" not in gift_columns:
            db.execute("ALTER TABLE event_gifts ADD COLUMN merge_components TEXT NOT NULL DEFAULT ''")
        for column,source in (("base_sell_bio_materials","sell_bio_materials"),
                              ("base_sell_bio_resources","sell_bio_resources")):
            if column not in gift_columns:
                db.execute(f"ALTER TABLE event_gifts ADD COLUMN {column} INTEGER "
                           f"CHECK({column} IS NULL OR (typeof({column})='integer' AND {column}>=0))")
            db.execute(f"UPDATE event_gifts SET {column}={source} WHERE {column} IS NULL")
        db.execute("""CREATE TRIGGER IF NOT EXISTS event_gifts_base_sale
            AFTER INSERT ON event_gifts
            WHEN NEW.base_sell_bio_materials IS NULL OR NEW.base_sell_bio_resources IS NULL
            BEGIN
                UPDATE event_gifts SET
                    base_sell_bio_materials=COALESCE(NEW.base_sell_bio_materials,NEW.sell_bio_materials),
                    base_sell_bio_resources=COALESCE(NEW.base_sell_bio_resources,NEW.sell_bio_resources)
                WHERE gift_id=NEW.gift_id;
            END""")
        rarities=",".join("'" + code + "'" for code in _RARITY_ORDER)
        db.execute(f"""CREATE TABLE IF NOT EXISTS event_gift_cards (
            gift_id INTEGER PRIMARY KEY CHECK(gift_id>0),
            rarity TEXT NOT NULL CHECK(rarity IN ({rarities})),
            recipe_json TEXT NOT NULL CHECK(length(recipe_json)>0),
            visual_signature TEXT NOT NULL CHECK(length(visual_signature)=64 AND visual_signature NOT GLOB '*[^0-9a-f]*'),
            created_at INTEGER NOT NULL
        )""")
        db.execute("CREATE INDEX IF NOT EXISTS event_gift_card_visual ON event_gift_cards(visual_signature)")
        db.execute(f"""CREATE TABLE IF NOT EXISTS event_gift_upgrade_intents (
            gift_id INTEGER PRIMARY KEY REFERENCES event_gifts(gift_id) ON DELETE CASCADE,
            owner_id INTEGER NOT NULL CHECK(owner_id>0),
            rarity TEXT NOT NULL CHECK(rarity IN ({rarities})),
            currency TEXT NOT NULL CHECK(currency IN ('holly','parts')),
            price INTEGER NOT NULL CHECK(typeof(price)='integer' AND price>0),
            seed TEXT NOT NULL CHECK(length(seed)=32),
            created_at INTEGER NOT NULL
        )""")
        db.execute(f"""CREATE TABLE IF NOT EXISTS event_gift_merge_intents (
            first_id INTEGER NOT NULL REFERENCES event_gifts(gift_id) ON DELETE CASCADE,
            second_id INTEGER NOT NULL REFERENCES event_gifts(gift_id) ON DELETE CASCADE,
            rarity TEXT NOT NULL CHECK(rarity IN ({rarities})),
            seed TEXT NOT NULL CHECK(length(seed)=32),
            PRIMARY KEY(first_id,second_id),
            CHECK(first_id<second_id)
        )""")
        db.execute("""CREATE TABLE IF NOT EXISTS event_gift_sales (
            op_id TEXT PRIMARY KEY CHECK(length(op_id)=32),
            user_id INTEGER NOT NULL CHECK(user_id>0),
            resources INTEGER NOT NULL CHECK(resources>=0),
            materials INTEGER NOT NULL CHECK(materials>=0),
            gift_count INTEGER NOT NULL CHECK(gift_count>0),
            state TEXT NOT NULL CHECK(state IN ('pending','applied')),
            created_at INTEGER NOT NULL,
            CHECK(resources>0 OR materials>0)
        )""")
        db.execute("CREATE INDEX IF NOT EXISTS event_gifts_sale_op ON event_gifts(sale_op) WHERE sale_op IS NOT NULL")
        db.execute("CREATE INDEX IF NOT EXISTS event_gift_history ON event_gift_offers(season_id,sender_id,accepted_at)")
        db.execute("""
            CREATE TABLE IF NOT EXISTS event_skill_operations (
                op_id TEXT PRIMARY KEY CHECK(length(op_id)=32),
                season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
                user_id INTEGER NOT NULL CHECK(user_id>0),
                room TEXT NOT NULL CHECK(room IN ('F','W','S')),
                old_level INTEGER NOT NULL CHECK(old_level>=1),
                state TEXT NOT NULL CHECK(state IN ('pending','applied','refund')),
                created_at INTEGER NOT NULL
            )
        """)
        db.execute("""
            CREATE TABLE IF NOT EXISTS event_bio_operations (
                op_id TEXT PRIMARY KEY CHECK(length(op_id)=32),
                season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
                user_id INTEGER NOT NULL CHECK(user_id>0),
                cost INTEGER NOT NULL CHECK(cost>0),
                amount INTEGER NOT NULL CHECK(amount>0),
                state TEXT NOT NULL CHECK(state IN ('pending','applied','refund')),
                created_at INTEGER NOT NULL
            )
        """)
        db.execute("""
            CREATE TABLE IF NOT EXISTS event_promo_rewards (
                op_id TEXT PRIMARY KEY CHECK(length(op_id)=32),
                season_id INTEGER NOT NULL REFERENCES event_seasons(season_id),
                user_id INTEGER NOT NULL CHECK(user_id>0),
                holly INTEGER NOT NULL CHECK(typeof(holly)='integer' AND holly>=0),
                parts INTEGER NOT NULL CHECK(typeof(parts)='integer' AND parts>=0),
                applied INTEGER NOT NULL DEFAULT 0 CHECK(applied IN (0,1)),
                created_at INTEGER NOT NULL,
                CHECK(holly>0 OR parts>0)
            )
        """)
        db.execute("CREATE INDEX IF NOT EXISTS event_gifts_owner ON event_gifts(owner_id, gift_id)")
        db.execute("CREATE INDEX IF NOT EXISTS event_gifts_season ON event_gifts(season_id)")
        db.execute("""
            CREATE INDEX IF NOT EXISTS event_gifts_expiry
            ON event_gifts(expires_at) WHERE expires_at IS NOT NULL
        """)

    @classmethod
    def _migrate_observed_season(cls, db, now):
        """Сохраняем последний завершённый период этапов 01–03 без игровых данных."""
        if db.execute("SELECT 1 FROM event_seasons LIMIT 1").fetchone() is not None:
            return
        row = cls._read_calendar(db)
        start, end = row["observed_start"], row["observed_end"]
        if start is not None and end <= now:
            db.execute(
                "INSERT INTO event_seasons(period_start, period_end, next_standard_start, created_at, closed_at) "
                "VALUES (?, ?, ?, ?, ?)", (start, end, _next_standard_start(end), now, end),
            )

    @staticmethod
    def _open_season(db):
        return db.execute("SELECT * FROM event_seasons WHERE closed_at IS NULL").fetchone()

    def record_participation(self,uid,*,season_id=None):
        """Учитываем явное действие события без создания кошелька/Мастерской."""
        uid=int(uid)
        if uid<=0 or self._gift_is_bot(uid) or self._blocked(uid):
            return
        with self._database(write=True) as db:
            status=self._sync_lifecycle(db,int(self._now()))
            if status["state"]=="active" and (season_id is None or season_id==status["season_id"]):
                db.execute("INSERT OR IGNORE INTO event_participants(season_id,user_id) VALUES(?,?)",(status["season_id"],uid))

    @staticmethod
    def _record_spending(db,sid,*,holly=0,parts=0):
        """Только реальные списания, атомарно с игровой операцией.
        Строки хранят точную сумму даже за пределами INTEGER SQLite."""
        if not (holly or parts):
            return
        row=db.execute("SELECT spent_holly,spent_parts FROM event_seasons WHERE season_id=?",(sid,)).fetchone()
        db.execute("UPDATE event_seasons SET spent_holly=?,spent_parts=? WHERE season_id=?",
                   (str(int(row[0])+int(holly)),str(int(row[1])+int(parts)),sid))

    def _close_season(self, db, season):
        """Сохранение итогов и существующий сброс в одной транзакции."""
        sid, end = int(season["season_id"]), int(season["period_end"])
        participants={int(r[0]) for r in db.execute(
            "SELECT user_id FROM event_participants WHERE season_id=? UNION "
            "SELECT user_id FROM event_user_pauses WHERE season_id=?",(sid,sid))}
        santas=sent=received=0
        for player in db.execute("SELECT user_id,workshop_open,gifts_sent,gifts_received FROM event_players WHERE season_id=?",(sid,)):
            uid=int(player["user_id"])
            if self._gift_is_bot(uid):
                continue
            participants.add(uid)
            s,r=int(player["gifts_sent"]),int(player["gifts_received"])
            santas+=int(bool(player["workshop_open"] or s))
            sent+=s
            received+=r
        participants.discard(int(self._bot_id() or 0))
        summary=dict(participants=len(participants),santas=santas,sent=sent,received=received,
                     holly=int(season["spent_holly"]),parts=int(season["spent_parts"]),
                     partial_since=int(season["stats_partial_since"]))
        db.execute("UPDATE event_seasons SET finish_summary=? WHERE season_id=?",(json.dumps(summary),sid))
        db.execute("DELETE FROM event_participants WHERE season_id=?",(sid,))

        db.execute(
            "UPDATE event_gifts SET expires_at=CASE WHEN expires_at IS NULL OR expires_at>? "
            "THEN ? ELSE expires_at END WHERE season_id=? AND purchase_currency='holly' AND gift_code<>'cookies_milk' AND permanent=0 "
            "AND NOT EXISTS (SELECT 1 FROM event_gift_cards c WHERE c.gift_id=event_gifts.gift_id)",
            (end + _HOLLY_GIFT_GRACE, end + _HOLLY_GIFT_GRACE, sid),
        )

        db.execute(
            "DELETE FROM event_gifts WHERE season_id=? AND purchase_currency<>'holly' "
            "AND sell_bio_materials=0 AND sell_bio_resources=0 AND permanent=0 AND sale_op IS NULL "
            "AND NOT EXISTS (SELECT 1 FROM event_gift_cards c WHERE c.gift_id=event_gifts.gift_id)", (sid,),
        )
        db.execute("DELETE FROM event_gift_upgrade_intents WHERE gift_id IN (SELECT gift_id FROM event_gifts WHERE season_id=?)",(sid,))
        db.execute("DELETE FROM event_gift_merge_intents WHERE first_id IN (SELECT gift_id FROM event_gifts WHERE season_id=?)",(sid,))

        db.execute("DELETE FROM event_gift_offers WHERE season_id=? AND accepted_at IS NULL",(sid,))
        db.execute("DELETE FROM event_players WHERE season_id=?", (sid,))
        db.execute("DELETE FROM event_user_pauses WHERE season_id=?", (sid,))
        pause = season["paused_at"]
        extra = max(0, int(season["period_start"]) - int(pause)) if pause is not None else 0
        db.execute(
            "UPDATE event_seasons SET closed_at=?, paused_at=NULL, paused_seconds=paused_seconds+? "
            "WHERE season_id=? AND closed_at IS NULL", (end, extra, sid),
        )

    @staticmethod
    def _reschedule_season(db, season, period, now):
        """Новое расписание того же незавершённого сезона; прогресс не сбрасывается."""
        pause = season["paused_at"]
        extra = 0
        if period[0] > now:
            if pause is None:
                pause = now
        elif pause is not None:
            extra = max(0, now - int(pause))
            pause = None
        db.execute(
            "UPDATE event_seasons SET period_start=?, period_end=?, paused_at=?, "
            "paused_seconds=paused_seconds+? WHERE season_id=? AND closed_at IS NULL",
            (*period, pause, extra, season["season_id"]),
        )
        db.execute(
            "UPDATE event_calendar SET observed_start=?, observed_end=? WHERE id=1", period,
        )

    def _sync_lifecycle(self, db, now):
        """Синхронизация перед любым доступом к сезонным данным.

        Вызывается только в транзакции записи с общим DB_LOCK: закрытие
        предыдущего сезона, очистка и открытие нового атомарны.
        """
        now = int(now)
        row = self._read_calendar(db)
        status = self._status_from_row(row, now)
        season = self._open_season(db)
        if season is not None and now >= season["period_end"]:
            self._close_season(db, season)
            season = None
        if status["state"] == "active":
            period = status["period"]
            if season is None:
                closed = db.execute(
                    "SELECT season_id FROM event_seasons WHERE period_start=? AND period_end=? "
                    "AND closed_at IS NOT NULL ORDER BY season_id DESC LIMIT 1", period,
                ).fetchone()
                if closed is not None:
                    status.update(state="completed", label="Завершён")
                else:
                    db.execute(
                        "INSERT INTO event_seasons(period_start, period_end, next_standard_start, created_at) "
                        "VALUES (?, ?, ?, ?)", (*period, _next_standard_start(period[1]), now),
                    )
                    season = self._open_season(db)
            if season is not None:
                if period != (season["period_start"], season["period_end"]):
                    raise RuntimeError("Календарь и незавершённый сезон не совпадают.")
                if season["paused_at"] is not None:

                    delay = max(0, int(season["period_start"]) - int(season["paused_at"]))
                    db.execute(
                        "UPDATE event_seasons SET paused_at=NULL, paused_seconds=paused_seconds+? "
                        "WHERE season_id=?", (delay, season["season_id"]),
                    )
                    season = self._open_season(db)
                if period != (row["observed_start"], row["observed_end"]):
                    db.execute("UPDATE event_calendar SET observed_start=?, observed_end=? WHERE id=1", period)

        db.execute("UPDATE event_gifts SET expires_at=NULL WHERE expires_at IS NOT NULL "
                   "AND EXISTS (SELECT 1 FROM event_gift_cards c WHERE c.gift_id=event_gifts.gift_id)")
        db.execute("DELETE FROM event_gifts WHERE permanent=0 AND sale_op IS NULL AND expires_at IS NOT NULL AND expires_at<=?", (now,))
        db.execute("DELETE FROM event_gift_offers WHERE accepted_at IS NULL AND expires_at<=?", (now,))
        latest = season if season is not None else db.execute(
            "SELECT * FROM event_seasons ORDER BY season_id DESC LIMIT 1"
        ).fetchone()
        status["season_id"] = int(latest["season_id"]) if latest is not None else None
        status["season_paused"] = bool(season is not None and season["paused_at"] is not None)
        status["season_limit"] = int(season["next_standard_start"]) if season is not None else None
        return status

    # ==== ==== ЛИЧНЫЕ НАСТРОЙКИ СОБЫТИЯ ==== ====
    @staticmethod
    def _user_preferences(db,uid):
        row=db.execute("SELECT enabled,workshop_hidden FROM event_user_settings WHERE user_id=?",(int(uid),)).fetchone()
        return (bool(row[0]),bool(row[1])) if row is not None else (True,False)

    def user_preferences(self,uid,*,active_only=False):
        with self._database(write=active_only) as db:
            if active_only and self._sync_lifecycle(db,int(self._now()))["state"]!="active":
                return None
            return self._user_preferences(db,uid)

    def set_user_preferences(self,uid,*,enabled=None,hidden=None):
        uid=int(uid)
        if uid<=0 or self._blocked(uid):
            return None
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now=int(self._now());status=self._sync_lifecycle(db,now)
                if status["state"]!="active":
                    return None
                if not self._gift_is_bot(uid):
                    db.execute("INSERT OR IGNORE INTO event_participants(season_id,user_id) VALUES(?,?)",(status["season_id"],uid))
                old_enabled,old_hidden=self._user_preferences(db,uid)
                enabled=old_enabled if enabled is None else bool(enabled)
                hidden=old_hidden if hidden is None else bool(hidden)
                if enabled!=old_enabled:
                    sid=status["season_id"]
                    season=self._open_season(db)
                    clock=now-int(season["paused_seconds"])
                    if not enabled:
                        row=db.execute("SELECT * FROM event_players WHERE season_id=? AND user_id=?",(sid,uid)).fetchone()
                        if row is not None:
                            self._advance_workers(db,row,clock,self._read_coefficients(db)[0])
                        db.execute("INSERT INTO event_user_pauses(season_id,user_id,started_at,active_at) VALUES(?,?,?,?)",
                                   (sid,uid,now,clock))
                    else:
                        pause=db.execute("SELECT * FROM event_user_pauses WHERE season_id=? AND user_id=? AND ended_at IS NULL",
                                         (sid,uid)).fetchone()
                        if pause is not None:
                            delay=max(0,clock-int(pause["active_at"]))
                            db.execute("UPDATE event_players SET factory_clock=factory_clock+?,farm_last_active_at=farm_last_active_at+? "
                                       "WHERE season_id=? AND user_id=?",(delay,delay,sid,uid))
                            db.execute("UPDATE event_hired_elves SET due_at=due_at+? WHERE season_id=? AND user_id=?",
                                       (delay,sid,uid))
                            db.execute("UPDATE event_user_pauses SET ended_at=? WHERE id=?",(max(now,int(pause["started_at"])),pause["id"]))
                db.execute("INSERT INTO event_user_settings(user_id,enabled,workshop_hidden) VALUES(?,?,?) "
                           "ON CONFLICT(user_id) DO UPDATE SET enabled=excluded.enabled,workshop_hidden=excluded.workshop_hidden",
                           (uid,int(enabled),int(hidden)))
            if old_enabled and not enabled:
                for key in [k for k in self._workshop_requests if k[0]==uid]:
                    self._workshop_requests.pop(key,None)
                for key in [k for k,r in self._inventory_requests.items() if r["uid"]==uid]:
                    self._inventory_requests.pop(key,None)
            return enabled,hidden

    @staticmethod
    def _paused_wall_seconds(db,sid,uid,start,end):
        return int(db.execute(
            "SELECT COALESCE(SUM(MAX(0,MIN(COALESCE(ended_at,?),?)-MAX(started_at,?))),0) "
            "FROM event_user_pauses WHERE season_id=? AND user_id=? AND started_at<? "
            "AND COALESCE(ended_at,?)>?",
            (end,end,start,sid,uid,end,end,start)).fetchone()[0])

    def get_player(self, user_id, *, create=False):
        """Снимок сезонного профиля. Создание — только в активном сезоне.

        Идентификация через основную БД BioWar, без копирования профиля
        пользователя или изменения его лаборатории. Игровые обработчики
        будут добавлены на последующих этапах.
        """
        uid = int(user_id)
        if uid <= 0:
            raise ValueError("Некорректный идентификатор пользователя.")
        with self._database(write=True) as db:
            now = int(self._now())
            status = self._sync_lifecycle(db, now)
            season = self._open_season(db)
            if season is None:
                return None
            player = self._player_row(db, int(season["season_id"]), uid, now,
                                      create=create and status["state"]=="active" and not self._blocked(uid))
            return dict(player) if player is not None else None

    def get_inventory(self, user_id):
        """Сохранившиеся экземпляры, в том числе вне активного сезона."""
        uid = int(user_id)
        if uid <= 0:
            raise ValueError("Некорректный идентификатор пользователя.")
        with self._database(write=True) as db:
            self._sync_lifecycle(db, int(self._now()))
            return [dict(row) for row in self._inventory_rows(db,uid)]

    # ==== ==== ИНВЕНТАРЬ, ПРОДАЖА, ОБЪЕДИНЕНИЕ И ИСТОРИЯ ==== ====
    _INVENTORY_PAGE=8

    @staticmethod
    def _inventory_cb(uid,action,*args):
        data=":".join(("NYIN",str(int(uid)),action,*(str(x) for x in args)))
        if len(data.encode("utf-8"))>64:
            raise ValueError("Слишком длинная кнопка инвентаря.")
        return data

    @staticmethod
    def _inventory_base36(n):
        n=int(n)
        if not 0<=n<=_SQLITE_INT_MAX:
            raise ValueError("Некорректный номер.")
        result=""
        while n:
            n,digit=divmod(n,36)
            result="0123456789abcdefghijklmnopqrstuvwxyz"[digit]+result
        return result or "0"

    def _inventory_nav_cb(self,uid,action,*args,view=None):
        if view is None:
            return self._inventory_cb(uid,action,*args)
        viewer,owner,origin=view
        enc=self._inventory_base36
        data=":".join(("NYIV",enc(viewer),enc(owner),origin+action,
                       *(enc(x) if type(x) is int else str(x) for x in args)))
        if len(data.encode("utf-8"))>64:
            raise ValueError("Слишком длинная кнопка инвентаря.")
        return data

    def _inventory_decode(self,data,uid):
        parts=str(data or "").split(":")
        if parts[0]=="NYIN" and len(parts) in (4,5) and parts[1]==str(uid):
            return uid,None,parts[2],parts[3],parts[4] if len(parts)==5 else ""
        if parts[0]!="NYIV" or len(parts) not in (5,6) or not re.fullmatch(r"[cpw][igvksmhruj]",parts[3]):
            return None
        def num(t):
            if not re.fullmatch(r"[0-9a-z]{1,13}",t):
                raise ValueError("Некорректная кнопка.")
            n=int(t,36)
            if not 0<=n<=_SQLITE_INT_MAX:raise ValueError("Некорректная кнопка.")
            return n
        actor,owner=num(parts[1]),num(parts[2])
        if actor!=uid or not owner:
            return None
        origin,action=parts[3]
        if (owner!=uid and action not in ("i","g","v","k","j")) or (origin=="w" and owner!=uid):
            return None
        arg=parts[4] if action=="g" else str(num(parts[4]))
        extra=str(num(parts[5])) if len(parts)==6 else ""
        return owner,(uid,owner,origin),action,arg,extra

    def inventory_access_target(self,data,actor_id):
        result=self._inventory_decode(data,int(actor_id))
        return result[0] if result is not None else None

    def _inventory_visible(self,status,owner=None):
        return (owner is not None and self._gift_is_bot(owner)) or status["state"] in ("active","completed")

    def inventory_button(self,viewer,owner):
        viewer,owner=int(viewer),int(owner)
        if min(viewer,owner)<=0 or self._blocked(viewer) or (not self._gift_is_bot(owner) and self._blocked(owner)):
            return None
        with self._database(write=True) as db:
            status=self._sync_lifecycle(db,int(self._now()))
            if not self._inventory_visible(status,owner) or (owner!=viewer and not self._gift_is_bot(owner) and self._user_preferences(db,owner)[1]):
                return None
            return self._lead_button("🎁","Инвентарь",callback_data=self._inventory_nav_cb(owner,"i",0,view=(viewer,owner,"p")))

    @staticmethod
    def _inventory_rows(db,uid,*,code=None,ids=None,sid=None,sellable=False):
        sql=("SELECT event_gifts.*,event_gift_cards.rarity,event_gift_cards.recipe_json,"
             "event_gift_cards.visual_signature FROM event_gifts LEFT JOIN event_gift_cards USING(gift_id) "
             "WHERE owner_id=? AND sale_op IS NULL")
        params=[uid]
        if code is not None:
            sql+=" AND gift_code=?";params.append(code)
        if sid is not None:
            sql+=" AND season_id=?";params.append(sid)
        if sellable:
            sql+=" AND (sell_bio_resources>0 OR sell_bio_materials>0) AND permanent=0"
        if ids is not None:
            want=set(ids)
            if not want:return []
            return [r for r in db.execute(sql+" ORDER BY gift_id",params) if int(r["gift_id"]) in want]
        return list(db.execute(sql+" ORDER BY gift_id",params))

    # ==== ==== ХРАНЕНИЕ КОЛЛЕКЦИОННЫХ КАРТОЧЕК ==== ====
    _CARD_VARIANTS = dict(zip(_RARITY_ORDER, (1,2,4,8,12,16)))

    def _reserve_gift_upgrade(self,db,status,uid,gift_id,now,values):
        """Вызывать после подтверждения в отдельной транзакции.
        До сохранения результата проверяем максимальную возможную цену.
        Повторная попытка использует прежний исход, даже если изменились веса.
        """
        if (status["state"]!="active" or not self._collectibles_enabled() or self._blocked(uid) or self._gift_is_bot(uid)
                or not self._user_preferences(db,uid)[0]):
            raise ValueError("Улучшение недоступно.")
        rows=self._inventory_rows(db,uid,ids=(gift_id,))
        if (not rows or rows[0]["permanent"] or rows[0]["rarity"] is not None
                or rows[0]["gift_code"] not in _GIFT_RANDOM_POOL or rows[0]["season_id"]!=status["season_id"]):
            raise ValueError("Этот подарок нельзя улучшить.")
        row=rows[0]
        if row["expires_at"] is not None and row["expires_at"]<=now:
            raise ValueError("Срок хранения подарка истёк.")
        player=self._player_row(db,status["season_id"],uid,now)
        if player is None:
            raise ValueError("Сезонный счёт недоступен.")
        saved=db.execute("SELECT * FROM event_gift_upgrade_intents WHERE gift_id=?",(gift_id,)).fetchone()
        if saved is not None:
            if int(saved["owner_id"])!=int(uid):
                raise ValueError("Владелец подарка изменился.")
            if int(player[saved["currency"]])<int(saved["price"]):
                raise ValueError("Недостаточно средств для улучшения.")
            return dict(saved)
        code=row["gift_code"];level=player["workshop_level"]
        currency,_,maximum=gift_upgrade_quote(code,level,values)
        if maximum>_SQLITE_INT_MAX or int(player[currency])<maximum:
            raise ValueError("Недостаточно средств для возможной стоимости улучшения.")
        rarity=gift_roll_rarity(values)
        _,price=gift_upgrade_cost(code,level,rarity,values)
        seed=secrets.token_hex(16)
        db.execute("INSERT INTO event_gift_upgrade_intents(gift_id,owner_id,rarity,currency,price,seed,created_at) "
                   "VALUES(?,?,?,?,?,?,?)",(gift_id,uid,rarity,currency,price,seed,now))
        return dict(db.execute("SELECT * FROM event_gift_upgrade_intents WHERE gift_id=?",(gift_id,)).fetchone())

    def _store_gift_card(self,db,gift_id,rarity,cards,seed,now):
        """Сохранение карточки в общей транзакции игровой операции.
        Для улучшения передаются редкость и seed сохранённого намерения;
        для объединения — результат розыгрыша нового экземпляра.
        Списание, изменение цены продажи и удаление намерения выполняются
        в той же транзакции, что и регистрация карточки.
        """
        row=db.execute("SELECT gift_code FROM event_gifts WHERE gift_id=? AND sale_op IS NULL",(gift_id,)).fetchone()
        if row is None or row["gift_code"] not in _GIFT_RANDOM_POOL or rarity not in _RARITY_ORDER:
            raise ValueError("Некорректный экземпляр коллекционного подарка.")
        code=row["gift_code"]
        saved=db.execute("SELECT rarity,recipe_json FROM event_gift_cards WHERE gift_id=?",(gift_id,)).fetchone()
        if saved is not None:
            if saved["rarity"]!=rarity:
                raise ValueError("Редкость этого экземпляра уже присвоена.")
            return json.loads(saved["recipe_json"])
        intent=db.execute("SELECT rarity,seed FROM event_gift_upgrade_intents WHERE gift_id=?",(gift_id,)).fetchone()
        if intent is not None and (intent["rarity"]!=rarity or intent["seed"]!=seed):
            raise ValueError("Нельзя менять уже определённый результат улучшения.")
        best=self._select_gift_card_recipe(db,code,rarity,cards,seed)
        cards.archive_recipe(best)
        db.execute("INSERT INTO event_gift_cards(gift_id,rarity,recipe_json,visual_signature,created_at) "
                   "VALUES(?,?,?,?,?)",(gift_id,rarity,json.dumps(best,ensure_ascii=False,sort_keys=True,
                   separators=(",",":"),allow_nan=False),best["visual_signature"],now))
        return best

    def _select_gift_card_recipe(self,db,code,rarity,cards,seed):
        best=None;best_count=None
        for attempt in range(self._CARD_VARIANTS[rarity]):
            recipe=cards.create_recipe(code,_GIFTS[code].name,rarity,seed=f"{seed}:{attempt}")
            count=db.execute("SELECT COUNT(*) FROM event_gift_cards WHERE visual_signature=?",
                             (recipe["visual_signature"],)).fetchone()[0]
            if best_count is None or count<best_count:
                best,best_count=recipe,count
            if count==0:
                break
        return best

    def test_gift(self):
        """Пробная карточка: только чтение коэффициентов и реестра, PNG в памяти."""
        with self._database() as db:
            values=self._read_coefficients(db)[0]
            code=secrets.choice(_GIFT_RANDOM_POOL)
            rarity=gift_roll_rarity(values)
            cards=self._gift_card_generator()
            recipe=self._select_gift_card_recipe(db,code,rarity,cards,secrets.token_hex(16))
            number=self._test_gift_number+1
            photo=cards.render(recipe,number,preview=True)
            self._test_gift_number=number
        emoji,name=self._inventory_name(code)
        caption=(f"{emoji} <b>{html.escape(name)}</b>\n"
                 f"Номер: <code>#пробный{number}</code>\n"
                 f"Редкость: {_RARITY_EMOJI[rarity]} <b>{_RARITY_LABELS[rarity]}</b>")
        return photo,caption

    def _gift_card_generator(self,recipe=None):
        from modules.minigame.new_year.gift_cards import GiftCards # type: ignore
        assets=Path(__file__).resolve().parent/"assets"
        cache=self._db_path.parent/"gift_cards"
        return GiftCards(assets,cache) if recipe is None else GiftCards.for_recipe(recipe,assets,cache)

    def _inventory_card_image(self,row):
        recipe=json.loads(row["recipe_json"])
        return self._gift_card_generator(recipe).render(recipe,int(row["gift_id"]))

    def inventory_image_target(self,data,actor_id):
        decoded=self._inventory_decode(data,int(actor_id))
        if decoded is None or decoded[2]!="j" or decoded[4] or not re.fullmatch(r"[0-9]{1,19}",decoded[3]):
            return None
        gift_id=int(decoded[3])
        if not 0<gift_id<=_SQLITE_INT_MAX:
            return None
        payload="ny_card_"+"_".join(self._inventory_base36(x) for x in (int(actor_id),decoded[0],gift_id))
        return decoded[0],gift_id,payload

    def inventory_image(self,viewer,owner,gift_id,*,private=False,render=True):
        viewer,owner,gift_id=int(viewer),int(owner),int(gift_id)
        if min(viewer,owner,gift_id)<=0 or self._blocked(viewer) or (not self._gift_is_bot(owner) and self._blocked(owner)):
            return None
        with self._database(write=True) as db:
            status=self._sync_lifecycle(db,int(self._now()))
            if not self._inventory_visible(status,owner):
                return None
            if not self._gift_is_bot(owner) and self._user_preferences(db,owner)[1] and (viewer!=owner or not private):
                return None
            rows=self._inventory_rows(db,owner,ids=(gift_id,))
            if not rows or rows[0]["rarity"] is None:
                return None
            row=rows[0];emoji,name=self._inventory_name(row["gift_code"]);rarity=row["rarity"]
            caption=f"{emoji} <b>{html.escape(name)}</b> #{gift_id}\n{_RARITY_EMOJI[rarity]} {_RARITY_LABELS[rarity]}"
            return (self._inventory_card_image(row) if render else None,caption)

    def _inventory_upgrade_terms(self,db,status,uid,row,values):
        if (status["state"]!="active" or not self._collectibles_enabled() or row["rarity"] is not None
                or row["permanent"] or row["season_id"]!=status["season_id"] or row["gift_code"] not in _GIFT_RANDOM_POOL
                or not self._user_preferences(db,uid)[0] or self._gift_is_bot(uid)):
            return None
        saved=db.execute("SELECT currency,price FROM event_gift_upgrade_intents WHERE gift_id=? AND owner_id=?",
                         (row["gift_id"],uid)).fetchone()
        if saved is not None:
            return saved["currency"],int(saved["price"]),int(saved["price"]),True
        player=db.execute("SELECT workshop_level FROM event_players WHERE season_id=? AND user_id=?",
                          (status["season_id"],uid)).fetchone()
        currency,low,high=gift_upgrade_quote(row["gift_code"],int(player[0]) if player else 1,values)
        return currency,low,high,False

    def _inventory_upgrade_quote(self,db,status,uid,cid,mid,row,*,view=None):
        values,_,revision=self._read_coefficients(db)
        terms=self._inventory_upgrade_terms(db,status,uid,row,values)
        if terms is None:
            return "🎁 Улучшение этого подарка недоступно.",self._inventory_panel(db,uid,view=view)[1],None
        currency,low,high,saved=terms
        if high>_SQLITE_INT_MAX:
            return "🎁 Достигнут предел суммы операции.",self._inventory_panel(db,uid,view=view)[1],None
        emoji="☘️" if currency=="holly" else "🧩"
        price=self._fmt_full(low)+(f"–{self._fmt_full(high)}" if high!=low else "")
        lines=[f"🎲 <b>Улучшение подарка #{row['gift_id']}</b>",
               f"Стоимость: {emoji} <b>{price}</b>"]
        if saved:
            lines.append("Результат и стоимость предыдущей попытки сохранены. Повторного розыгрыша не будет.")
        else:
            lines.append("Будет присвоена одна редкость. Для подтверждения необходим запас до максимальной стоимости; списывается только фактическая цена.")
            lines.extend(f"{_RARITY_EMOJI[code]} {_RARITY_LABELS[code]}: {_number_text(pct)}%"
                         for code,pct in gift_rarity_percentages(values).items() if pct>0)
        token,_=self._inventory_new_request(uid,cid,mid,"upgrade",ids=(int(row["gift_id"]),),sid=status["season_id"],
                                            revision=revision,terms=terms,view=view)
        kb=self._keyboard()
        kb.row(self._button("Подтвердить улучшение",callback_data=self._inventory_cb(uid,"c",token),style="success"),
               self._button("Отмена",callback_data=self._inventory_cb(uid,"x",token),style="danger"))
        return "\n".join(lines),kb,token

    def _complete_gift_upgrade(self,db,status,uid,gift_id,values,now):
        intent=self._reserve_gift_upgrade(db,status,uid,gift_id,now,values)
        row=self._inventory_rows(db,uid,ids=(gift_id,))[0]
        rarity,currency,price=intent["rarity"],intent["currency"],int(intent["price"])
        res,mat=gift_rarity_sale(row["gift_code"],row["base_sell_bio_resources"],row["base_sell_bio_materials"],rarity,values)
        if max(res,mat)>_SQLITE_INT_MAX:
            raise ValueError("Достигнут предел стоимости продажи.")
        try:
            cards=self._gift_card_generator()
            recipe=self._store_gift_card(db,gift_id,rarity,cards,intent["seed"],now)
            cards.render(recipe,gift_id)
        except Exception as exc:
            raise RuntimeError("Не удалось создать коллекционную карточку.") from exc
        if db.execute(f"UPDATE event_players SET {currency}={currency}-? WHERE season_id=? AND user_id=? AND {currency}>=?",
                      (price,status["season_id"],uid,price)).rowcount!=1:
            raise RuntimeError("Не удалось списать стоимость улучшения.")
        self._record_spending(db,status["season_id"],**{currency:price})
        db.execute("UPDATE event_gifts SET sell_bio_resources=?,sell_bio_materials=?,expires_at=NULL WHERE gift_id=?",(res,mat,gift_id))
        db.execute("DELETE FROM event_gift_upgrade_intents WHERE gift_id=?",(gift_id,))
        db.execute("DELETE FROM event_gift_merge_intents WHERE first_id=? OR second_id=?",(gift_id,gift_id))
        return self._inventory_rows(db,uid,ids=(gift_id,))[0],currency,price

    @staticmethod
    def _inventory_group(code):
        g=_GIFTS.get(code)
        if g is None or code in ("coal","random"):return "special"
        if g.components:return "combined"
        return "sweets" if g.currency=="holly" else "toys"

    @staticmethod
    def _inventory_date(ts):
        return datetime.fromtimestamp(int(ts)).strftime("%d.%m.%Y %H:%M")

    @staticmethod
    def _inventory_name(code):
        g=_GIFTS.get(code)
        return (g.emoji,g.name) if g else ("🎁","Подарок")

    def _inventory_price(self,res,mat,*,plus=False):
        sign="+" if plus else ""
        return " · ".join(f"{e} {sign}{self._fmt_full(n)}" for e,n in (("🧬",res),("💊",mat)) if n) or "Не продаётся"

    def _inventory_gift_button(self,uid,row,*,action="v",token=None,selected=False,view=None):
        emo,name=self._inventory_name(row["gift_code"])
        rank=f" · {_RARITY_LABELS[row['rarity']]}" if row["rarity"] is not None else ""
        label=f"#{row['gift_id']} {name}{rank} | {self._inventory_price(row['sell_bio_resources'],row['sell_bio_materials'])}"
        if token:
            label=("✓ " if selected else "○ ")+label
            data=self._inventory_cb(uid,action,token,row["gift_id"])
        else:
            data=self._inventory_nav_cb(uid,action,row["gift_id"],view=view)
        return self._lead_button(emo,label,callback_data=data)

    def _inventory_pages(self,kb,uid,action,prefix,page,count,*,view=None):
        last=max(0,(count-1)//self._INVENTORY_PAGE)
        page=min(max(0,int(page)),last)
        row=[]
        if page>0:row.append(self._button("‹",callback_data=self._inventory_nav_cb(uid,action,*prefix,page-1,view=view)))
        if last>0:row.append(self._button(f"{page+1}/{last+1}",callback_data=self._inventory_nav_cb(uid,action,*prefix,page,view=view)))
        if page<last:row.append(self._button("›",callback_data=self._inventory_nav_cb(uid,action,*prefix,page+1,view=view)))
        if row:kb.row(*row)
        return page

    def _inventory_panel(self,db,uid,page=0,*,view=None):
        counts={r[0]:int(r[1]) for r in db.execute(
            "SELECT gift_code,COUNT(*) FROM event_gifts WHERE owner_id=? AND sale_op IS NULL GROUP BY gift_code",(uid,))}
        groups=dict.fromkeys(("sweets","toys","combined","special"),0)
        for code,count in counts.items():groups[self._inventory_group(code)]+=count
        total=sum(counts.values())
        text=(f"🎁 <b>Инвентарь {self._user_label(uid)}</b>\n"
              "<blockquote expandable><b>СВОДКА:</b>\n"
              f"Всего подарков: {self._fmt_full(total)}\n"
              f"Сладости: {self._fmt_full(groups['sweets'])}\n"
              f"Игрушки: {self._fmt_full(groups['toys'])}\n"
              f"Составные: {self._fmt_full(groups['combined'])}\n"
              f"Особые: {self._fmt_full(groups['special'])}</blockquote>")
        kb=self._keyboard()
        codes=sorted(counts,key=lambda c:(_GIFTS.get(c) is None,list(_GIFTS).index(c) if c in _GIFTS else 0,c))
        page=min(max(0,int(page)),max(0,(len(codes)-1)//self._INVENTORY_PAGE))
        for code in codes[page*self._INVENTORY_PAGE:(page+1)*self._INVENTORY_PAGE]:
            emo,name=self._inventory_name(code)
            kb.row(self._lead_button(emo,f"{name} ×{self._fmt_full(counts[code])}",callback_data=self._inventory_nav_cb(uid,"g",code,0,view=view)))
        self._inventory_pages(kb,uid,"i",(),page,len(codes),view=view)
        own=view is None or view[0]==uid
        if own:
            kb.row(self._button("Моя история",callback_data=self._inventory_nav_cb(uid,"h",0,0,view=view),style="primary"))
        season=self._open_season(db)
        if own and view is not None and view[2]=="w" and season is not None and db.execute(
                "SELECT 1 FROM event_players WHERE season_id=? AND user_id=? AND workshop_open=1",
                (season["season_id"],uid)).fetchone():
            kb.row(self._button("Вернуться в Мастерскую",callback_data=self._workshop_cb(uid,season["season_id"],"f",str(uid)),style="primary"))
        if view is not None and view[2]=="p":
            kb.row(self._button("❰ К профилю",callback_data=f"PRF:{view[0]}:open:{uid}"))
        if not total:text+="\nУ вас пока нет подарков." if own else "\nПока нет подарков."
        return text,kb

    def _inventory_type_panel(self,db,uid,code,page=0,*,view=None):
        rows=self._inventory_rows(db,uid,code=code)
        emoji,name=self._inventory_name(code)
        text=f"{emoji} <b>{html.escape(name)}</b>\nЭкземпляров: {self._fmt_full(len(rows))}"
        kb=self._keyboard()
        page=min(max(0,int(page)),max(0,(len(rows)-1)//self._INVENTORY_PAGE))
        for r in rows[page*self._INVENTORY_PAGE:(page+1)*self._INVENTORY_PAGE]:
            kb.row(self._inventory_gift_button(uid,r,view=view))
        self._inventory_pages(kb,uid,"g",(code,),page,len(rows),view=view)
        kb.row(self._button("Вернуться в Инвентарь",callback_data=self._inventory_nav_cb(uid,"i",0,view=view),style="primary"))
        return text,kb

    def _inventory_card(self,db,status,uid,row,*,view=None,inline=False,media=False):
        code=row["gift_code"];emoji,name=self._inventory_name(code)
        gift_id=int(row["gift_id"]);res,mat=int(row["sell_bio_resources"]),int(row["sell_bio_materials"])
        text=[f"{emoji} <b>{html.escape(name)}</b>",f"Номер: <code>#{gift_id}</code>"]
        rarity=row["rarity"];values=self._read_coefficients(db)[0]
        collectibles=self._collectibles_enabled()
        if rarity is not None:
            text.append(f"Редкость: {_RARITY_EMOJI[rarity]} <b>{_RARITY_LABELS[rarity]}</b>")
        elif code in _GIFT_RANDOM_POOL and collectibles:
            text.append("Редкость: не присвоена")
        if row["sender_id"]:
            text.append(f"Отправитель: <b>{self._user_label(row['sender_id'])}</b>")
        else:
            text.append("Создан путём объединения")
        text.extend((f"Дата получения: {self._inventory_date(row['acquired_at'])}",
                     f"Стоимость: {self._inventory_price(res,mat)}"))
        if row["expires_at"]:
            text.append(f"Срок хранения: до {self._inventory_date(row['expires_at'])}")
        full_comment=False
        if row["merge_components"]:
            items=json.loads(row["merge_components"])
            for component in items:
                ce,cn=self._inventory_name(component["gift_code"])
                sender=self._user_label(component["sender_id"]) if component["sender_id"] else "Неизвестен"
                desc=f"{ce} {html.escape(cn)} #{component['gift_id']}\nОтправитель: {sender}"
                desc+=f"\nДата: {self._inventory_date(component['acquired_at'])}"
                if component["comment"]:
                    comment=component["comment"]
                    limit=25 if media else 700
                    full_comment=full_comment or len(comment)>limit
                    desc+="\n"+html.escape(comment[:limit])+("…" if len(comment)>limit else "")
                text.append(f"<blockquote expandable>{desc}</blockquote>")
        elif row["comment"]:
            comment=str(row["comment"])
            limit=160 if media else 1500
            full_comment=len(comment)>limit
            text.append("<blockquote expandable><b>Комментарий:</b>\n"+html.escape(comment[:limit])+("…" if full_comment else "")+"</blockquote>")
        kb=self._keyboard()
        own=view is None or view[0]==uid
        terms=self._inventory_upgrade_terms(db,status,uid,row,values) if own else None
        if terms is not None:
            currency,low,high,_=terms
            emoji="☘️" if currency=="holly" else "🧩"
            price=self._fmt_full(low)+(f"–{self._fmt_full(high)}" if high!=low else "")
            kb.row(self._lead_button(emoji,f"{price} | 🎲 Улучшить!",callback_data=self._inventory_nav_cb(uid,"u",gift_id,view=view),style="success"))
        if inline and rarity is not None:
            kb.row(self._button("Посмотреть изображение",callback_data=self._inventory_nav_cb(uid,"j",gift_id,view=view)))
        if full_comment:
            kb.row(self._button("Читать комментарии полностью",callback_data=self._inventory_nav_cb(uid,"k",gift_id,0,view=view)))
        enabled=status["state"]!="active" or self._user_preferences(db,uid)[0]
        if own and enabled and (res or mat) and not row["permanent"]:
            kb.row(self._button("Продать",callback_data=self._inventory_nav_cb(uid,"s",gift_id,view=view),style="success"))
        if own and enabled and status["state"]=="active" and row["season_id"]==status["season_id"] and not row["permanent"] and (rarity is None or collectibles):
            partners={c for gift in _GIFTS.values() if code in gift.components for c in gift.components if c!=code}
            if partners and any(not r["permanent"] and (r["rarity"] is None or collectibles)
                                for c in partners for r in self._inventory_rows(db,uid,code=c,sid=status["season_id"])):
                kb.row(self._button("Объединить",callback_data=self._inventory_nav_cb(uid,"m",gift_id,view=view),style="primary"))
        kb.row(self._button("К списку подарков",callback_data=self._inventory_nav_cb(uid,"g",code,0,view=view)),
               self._button("Инвентарь",callback_data=self._inventory_nav_cb(uid,"i",0,view=view)))
        return "\n".join(text),kb

    def _inventory_comment_panel(self,uid,row,page,*,view=None):
        gift_id=int(row["gift_id"])
        if row["merge_components"]:
            comments=[f"{self._inventory_name(item['gift_code'])[1]} #{item['gift_id']}\n{item['comment']}"
                      for item in json.loads(row["merge_components"]) if item["comment"]]
            text="\n\n".join(comments)
        else:
            text=str(row["comment"] or "")
        chunks=[text[i:i+1500] for i in range(0,len(text),1500)] or [""]
        page=min(max(0,int(page)),len(chunks)-1)
        kb=self._keyboard()
        nav=[]
        if page>0:nav.append(self._button("‹",callback_data=self._inventory_nav_cb(uid,"k",gift_id,page-1,view=view)))
        if len(chunks)>1:nav.append(self._button(f"{page+1}/{len(chunks)}",callback_data=self._inventory_nav_cb(uid,"k",gift_id,page,view=view)))
        if page+1<len(chunks):nav.append(self._button("›",callback_data=self._inventory_nav_cb(uid,"k",gift_id,page+1,view=view)))
        if nav:kb.row(*nav)
        kb.row(self._button("К карточке подарка",callback_data=self._inventory_nav_cb(uid,"v",gift_id,view=view)))
        return f"🎁 <b>Комментарии к подарку #{gift_id}</b>\n"+html.escape(chunks[page]),kb

    def _inventory_new_request(self,uid,cid,mid,mode,**args):
        stamp=time.monotonic()
        for token,r in list(self._inventory_requests.items()):
            if r["expires"]<=stamp or (mid and (r["uid"],r["cid"],r["mid"])==(uid,cid,mid)):
                self._inventory_requests.pop(token,None)
        if len(self._inventory_requests)>=512:
            self._inventory_requests.pop(next(iter(self._inventory_requests)),None)
        token=secrets.token_hex(6)
        self._inventory_requests[token]=dict(uid=uid,cid=cid,mid=mid,mode=mode,expires=stamp+_WORKSHOP_CONFIRM_TTL,**args)
        return token,self._inventory_requests[token]

    def bind_inventory_preview(self,uid,chat_id,message_id,token):
        with self._db_lock:
            r=self._inventory_requests.get(token)
            if r and r["uid"]==int(uid) and r["cid"]==int(chat_id) and not r["mid"]:
                r["mid"]=int(message_id)
                return True
            return False

    def rebind_inventory_message(self,uid,chat_id,old_message_id,new_message_id):
        with self._db_lock:
            for r in self._inventory_requests.values():
                if (r["uid"],r["cid"],r["mid"])==(int(uid),int(chat_id),int(old_message_id)):
                    r["mid"]=int(new_message_id)

    def _inventory_request(self,uid,cid,mid,token):
        r=self._inventory_requests.get(token)
        if r and r["expires"]<=time.monotonic():
            self._inventory_requests.pop(token,None);r=None
        return r if r and (r["uid"],r["cid"],r["mid"])==(uid,cid,mid) else None

    def _inventory_choices(self,db,status,uid,r):
        if r["mode"]=="sell_pick":
            return self._inventory_rows(db,uid,code=r["code"],sellable=True)
        if status["state"]!="active" or status["season_id"]!=r["sid"]:return []
        enabled=self._collectibles_enabled()
        return [row for row in self._inventory_rows(db,uid,sid=r["sid"])
                if row["gift_code"] in r["codes"] and not row["permanent"] and (enabled or row["rarity"] is None)]

    def _inventory_pick_panel(self,db,status,uid,token,r,page=0):
        rows=self._inventory_choices(db,status,uid,r)
        available={int(row["gift_id"]):row for row in rows}
        r["selected"]=[i for i in r["selected"] if i in available]
        count=r["count"];selected=r["selected"]
        action="Продажа" if r["mode"]=="sell_pick" else "Объединение"
        text=f"🎁 <b>{action} подарков</b>\nВыберите {count} {self._plural(count,'экземпляр','экземпляра','экземпляров')}.\nВыбрано: {len(selected)}/{count}"
        if selected:
            res=sum(int(available[i]["sell_bio_resources"]) for i in selected)
            mat=sum(int(available[i]["sell_bio_materials"]) for i in selected)
            if r["mode"]=="sell_pick":text+=f"\nВыручка выбранных: {self._inventory_price(res,mat)}"
            text+="\nНомера: "+", ".join(f"#{i}" for i in selected[:12])+(" …" if len(selected)>12 else "")
        if len(rows)<count:text+="\nНедостаточно доступных экземпляров."
        kb=self._keyboard()
        page=min(max(0,int(page)),max(0,(len(rows)-1)//self._INVENTORY_PAGE));r["page"]=page
        for row in rows[page*self._INVENTORY_PAGE:(page+1)*self._INVENTORY_PAGE]:
            kb.row(self._inventory_gift_button(uid,row,action="t",token=token,selected=row["gift_id"] in selected))
        self._inventory_pages(kb,uid,"l",(token,),page,len(rows))
        if r["mode"]=="sell_pick" and count==len(rows)>len(selected):
            kb.row(self._button("Выбрать все",callback_data=self._inventory_cb(uid,"a",token)))
        if len(selected)==count:
            kb.row(self._button("Предосмотр",callback_data=self._inventory_cb(uid,"p",token),style="success"))
        kb.row(self._button("Отмена",callback_data=self._inventory_cb(uid,"x",token),style="danger"))
        return text,kb

    def _inventory_merge_price(self,rows,values):
        codes=sorted(row["gift_code"] for row in rows)
        code=next((c for c,g in _GIFTS.items() if len(g.components)==2 and sorted(g.components)==codes),None)
        if code is None or (not self._collectibles_enabled() and any(r["rarity"] is not None for r in rows)):return None
        g=_GIFTS[code]
        bonus=(values["gift_merge_bonus_min"]+values["gift_merge_bonus_max"])/200
        res=max(g.res,_gift_round(sum(int(r["base_sell_bio_resources"]) for r in rows)*(1+bonus)))
        mat=max(g.mat,_gift_round(sum(int(r["base_sell_bio_materials"]) for r in rows)*(1+bonus)))
        return code,res,mat

    @staticmethod
    def _inventory_merge_sale(code,res,mat,rarity,rows,values):
        sale=gift_rarity_sale(code,res,mat,rarity,values)
        if rarity is None:
            return sale
        return (max(sale[0],sum(int(r["sell_bio_resources"]) for r in rows)),
                max(sale[1],sum(int(r["sell_bio_materials"]) for r in rows)))

    def _inventory_quote(self,db,status,uid,cid,mid,mode,ids,*,view=None):
        rows=self._inventory_rows(db,uid,ids=ids)
        if not ids or len(ids)!=len(set(ids)) or len(rows)!=len(ids):
            return "🎁 Один или несколько подарков уже недоступны.",self._inventory_panel(db,uid,view=view)[1],None
        source_rarities=tuple(r["rarity"] for r in rows)
        if mode=="sale":
            if any(r["permanent"] or not (r["sell_bio_resources"] or r["sell_bio_materials"]) for r in rows):
                return "🎁 Этот подарок нельзя продать.",self._inventory_panel(db,uid,view=view)[1],None
            res=sum(int(r["sell_bio_resources"]) for r in rows);mat=sum(int(r["sell_bio_materials"]) for r in rows)
            code=None;sid=None;revision=None
            title="Продажа подарков"
            outcome=f"Вы получите: <b>{self._inventory_price(res,mat,plus=True)}</b>"
        else:
            if len(rows)!=2 or status["state"]!="active" or any(r["season_id"]!=status["season_id"] or r["permanent"] for r in rows):
                return "🎁 Объединять можно только подарки текущего активного сезона.",self._inventory_panel(db,uid,view=view)[1],None
            values,_,revision=self._read_coefficients(db)
            result=self._inventory_merge_price(rows,values)
            if result is None:return "🎁 Эти подарки нельзя объединить.",self._inventory_panel(db,uid,view=view)[1],None
            code,res,mat=result;sid=status["season_id"]
            emoji,name=self._inventory_name(code)
            title="Объединение подарков"
            outcome=f"Будет создан: {emoji} <b>{html.escape(name)}</b>"
            if any(source_rarities):
                saved=db.execute("SELECT rarity FROM event_gift_merge_intents WHERE first_id=? AND second_id=?",tuple(sorted(ids))).fetchone()
                chances=gift_rarity_percentages(values,source_rarities)
                possible={rank for rank,pct in chances.items() if pct>0}
                if saved is not None:
                    possible.add(saved["rarity"])
                    outcome+="\nРанее определённая редкость сохранена; повторного розыгрыша не будет."
                for rank in _RARITY_ORDER:
                    if rank in possible:
                        a,b=self._inventory_merge_sale(code,res,mat,rank,rows,values)
                        if max(a,b)>_SQLITE_INT_MAX:
                            return "🎁 Достигнут предел суммы операции.",self._inventory_panel(db,uid,view=view)[1],None
                        chance=f" ({_number_text(chances[rank])}%)" if saved is None else ""
                        outcome+=f"\n{_RARITY_EMOJI[rank]} {_RARITY_LABELS[rank]}{chance}: {self._inventory_price(a,b)}"
            else:
                outcome+=f"\nСтоимость: <b>{self._inventory_price(res,mat)}</b>"
        if max(res,mat)>_SQLITE_INT_MAX:
            return "🎁 Достигнут предел суммы операции.",self._inventory_panel(db,uid,view=view)[1],None
        token,r=self._inventory_new_request(uid,cid,mid,mode,ids=tuple(sorted(ids)),res=res,mat=mat,code=code,sid=sid,revision=revision,source_rarities=source_rarities,view=view)
        lines=[f"🎁 <b>{title}</b>",f"Экземпляров: {len(rows)}"]
        for row in rows[:8]:
            emoji,name=self._inventory_name(row["gift_code"])
            lines.append(f"{emoji} #{row['gift_id']} {html.escape(name)} | {self._inventory_price(row['sell_bio_resources'],row['sell_bio_materials'])}")
        if len(rows)>8:lines.append(f"… и ещё {len(rows)-8}")
        lines.extend(("",outcome))
        kb=self._keyboard()
        kb.row(self._button("Подтвердить продажу" if mode=="sale" else "Подтвердить объединение",
                            callback_data=self._inventory_cb(uid,"c",token),style="success"),
               self._button("Отмена",callback_data=self._inventory_cb(uid,"x",token),style="danger"))
        return "\n".join(lines),kb,token

    def _inventory_select_sale(self,db,status,uid,cid,mid,query):
        match=re.fullmatch(r"#?([0-9]{1,19})(?: +([0-9]{1,19}))?",query)
        if match:
            gift_id=int(match[1]);count=int(match[2] or 1)
            if not 0<gift_id<=_SQLITE_INT_MAX or count!=1:
                return "🎁 Номер обозначает один экземпляр. Укажите его без количества или с количеством 1.",None,None
            return self._inventory_quote(db,status,uid,cid,mid,"sale",(gift_id,))
        code,tail=gift_parse(query)
        if not code or (tail and (not re.fullmatch(r"[0-9]{1,19}",tail) or not 0<int(tail)<=_SQLITE_INT_MAX)):
            return "🎁 Укажите номер или название подарка и количество.",None,None
        count=int(tail or 1)
        rows=self._inventory_rows(db,uid,code=code,sellable=True)
        if len(rows)<count:return "🎁 У вас нет столько доступных для продажи подарков этого вида.",None,None
        if len(rows)==1:
            return self._inventory_quote(db,status,uid,cid,mid,"sale",(int(rows[0]["gift_id"]),))
        token,r=self._inventory_new_request(uid,cid,mid,"sell_pick",code=code,count=count,selected=[])
        return (*self._inventory_pick_panel(db,status,uid,token,r),token)

    def _inventory_select_merge(self,db,status,uid,cid,mid,query,*,first=None,view=None):
        if status["state"]!="active":
            return "🎁 Объединение доступно только во время события.",None,None
        sid=status["season_id"]
        ids=re.fullmatch(r"#?([0-9]{1,19})(?:\s*\+\s*| +)#?([0-9]{1,19})",query)
        if ids and first is None:
            pair=tuple(map(int,ids.groups()))
            if any(not 0<x<=_SQLITE_INT_MAX for x in pair):return "🎁 Некорректный номер подарка.",None,None
            return self._inventory_quote(db,status,uid,cid,mid,"merge",pair,view=view)
        if first is not None:
            options=[g.components for g in _GIFTS.values() if first["gift_code"] in g.components]
            codes=tuple(dict.fromkeys(c for pair in options for c in pair))
            selected=[int(first["gift_id"])]
        else:
            code,tail=gift_parse(query)
            codes=_GIFTS[code].components if code and not tail else ()
            selected=[]
        if not codes:return "🎁 Укажите два совместимых подарка (названия или номера).",None,None
        enabled=self._collectibles_enabled()
        rows=[r for r in self._inventory_rows(db,uid,sid=sid) if r["gift_code"] in codes and not r["permanent"]
              and (enabled or r["rarity"] is None)]
        kinds={r["gift_code"] for r in rows}
        if first is not None:
            allowed_pairs=[p for p in options if set(p)<=kinds]
        else:
            allowed_pairs=[codes] if set(codes)<=kinds else []
        if not allowed_pairs:return "🎁 В Инвентаре нет пары совместимых подарков текущего сезона.",None,None
        codes=tuple(dict.fromkeys(c for p in allowed_pairs for c in p))
        token,r=self._inventory_new_request(uid,cid,mid,"merge_pick",codes=codes,sid=sid,count=2,selected=selected,view=view)
        return (*self._inventory_pick_panel(db,status,uid,token,r),token)

    def _inventory_history(self,db,status,uid,sid=0,page=0,ranking=False,*,view=None):
        seasons=list(db.execute("SELECT season_id,period_start,period_end FROM event_seasons ORDER BY season_id DESC"))
        if not seasons:
            return "🎁 <b>Моя история</b>\nИстория пока пуста.",None
        by_id={int(r["season_id"]):r for r in seasons}
        sid=int(sid or status["season_id"] or seasons[0]["season_id"])
        if sid not in by_id:sid=int(seasons[0]["season_id"])
        season=by_id[sid];pos=list(by_id).index(sid)
        total=int(db.execute("SELECT COUNT(*) FROM event_gift_offers WHERE season_id=? AND sender_id=? AND accepted_at IS NOT NULL",(sid,uid)).fetchone()[0])
        text=[f"🎁 <b>{'Рейтинг получателей' if ranking else 'Моя история'}</b>",
              f"Сезон: {_period_text((season['period_start'],season['period_end']))}",
              f"Подарено: {self._fmt_full(total)}"]
        kb=self._keyboard();action="r" if ranking else "h"
        if ranking:
            sql=("SELECT target_id,COUNT(*) AS n FROM event_gift_offers WHERE season_id=? AND sender_id=? AND accepted_at IS NOT NULL "
                 "GROUP BY target_id ORDER BY n DESC,target_id")
            count=int(db.execute("SELECT COUNT(DISTINCT target_id) FROM event_gift_offers WHERE season_id=? AND sender_id=? AND accepted_at IS NOT NULL",(sid,uid)).fetchone()[0])
        else:
            sql=("SELECT target_id,actual_code,accepted_at FROM event_gift_offers WHERE season_id=? AND sender_id=? AND accepted_at IS NOT NULL "
                 "ORDER BY accepted_at DESC,token")
            count=total
        page=min(max(0,int(page)),max(0,(count-1)//self._INVENTORY_PAGE))
        rows=db.execute(sql+" LIMIT ? OFFSET ?",(sid,uid,self._INVENTORY_PAGE,page*self._INVENTORY_PAGE))
        text.append("")
        for idx,r in enumerate(rows,page*self._INVENTORY_PAGE+1):
            label=self._user_label(r["target_id"])
            if ranking:text.append(f"{idx}. {label} — {self._fmt_full(r['n'])} {self._plural(r['n'],'подарок','подарка','подарков')}")
            else:
                emoji,name=self._inventory_name(r["actual_code"])
                text.append(f"{emoji} <b>{html.escape(name)}</b> → {label}\n{self._inventory_date(r['accepted_at'])}")
        if not count:text.append("В этом сезоне пока нет отправленных подарков.")
        self._inventory_pages(kb,uid,action,(sid,),page,count,view=view)
        nav=[]
        if pos+1<len(seasons):nav.append(self._button("‹ Прошлый сезон",callback_data=self._inventory_nav_cb(uid,action,seasons[pos+1]["season_id"],0,view=view)))
        if pos>0:nav.append(self._button("Следующий сезон ›",callback_data=self._inventory_nav_cb(uid,action,seasons[pos-1]["season_id"],0,view=view)))
        if nav:kb.row(*nav)
        kb.row(self._button("История подарков" if ranking else "Рейтинг получателей",
                            callback_data=self._inventory_nav_cb(uid,"h" if ranking else "r",sid,0,view=view),style="primary"))
        kb.row(self._button("Инвентарь",callback_data=self._inventory_nav_cb(uid,"i",0,view=view)))
        return "\n".join(text),kb

    def inventory_command(self,uid,cmd,args,chat_id,*,owner=None):
        uid,cid=int(uid),int(chat_id)
        owner=uid if owner is None else int(owner)
        if uid<=0 or owner<=0 or self._blocked(uid) or (not self._gift_is_bot(owner) and self._blocked(owner)):
            return None
        if owner!=uid and cmd!="ny_inventory":
            return None
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                status=self._sync_lifecycle(db,int(self._now()))
                if not self._inventory_visible(status,owner):return None
                if not self._gift_is_bot(owner) and self._user_preferences(db,owner)[1] and (owner!=uid or cid<=0):
                    return None
                if status["state"]=="active" and cmd in ("ny_sell","ny_merge") and not self._user_preferences(db,uid)[0]:
                    return None
                if cmd=="ny_inventory":
                    view=None if owner==uid else (uid,owner,"c")
                    return (*self._inventory_panel(db,owner,view=view),None)
                if cmd=="ny_history":return (*self._inventory_history(db,status,uid),None)
                if cmd=="ny_sell":return self._inventory_select_sale(db,status,uid,cid,0,str(args or "").strip())
                if cmd=="ny_merge":return self._inventory_select_merge(db,status,uid,cid,0,str(args or "").strip())
                return None

    def _settle_gift_sale(self,op_id):
        """Переживает остановку между двумя БД: сначала журнал и резерв,
        идемпотентное начисление обеих валют, удаление, затем снятие маркера."""
        with self._db_lock:
            with self._database() as db:
                r=db.execute("SELECT * FROM event_gift_sales WHERE op_id=?",(op_id,)).fetchone()
            if r is None:return False
            if self._gift_credit is None:raise RuntimeError("Начисление за продажу не подключено.")
            args=(int(r["user_id"]),op_id,int(r["resources"]),int(r["materials"]))
            if r["state"]=="pending":
                credited=self._gift_credit("credit",*args)
                with self._database(write=True) as db:
                    if not credited:
                        db.execute("UPDATE event_gifts SET sale_op=NULL WHERE sale_op=? AND owner_id=?",(op_id,r["user_id"]))
                        db.execute("DELETE FROM event_gift_sales WHERE op_id=?",(op_id,))
                        self._sync_lifecycle(db,int(self._now()))
                        return False
                    changed=db.execute("DELETE FROM event_gifts WHERE sale_op=? AND owner_id=?",(op_id,r["user_id"])).rowcount
                    if changed!=int(r["gift_count"]):raise RuntimeError("Нарушена целостность резерва подарков.")
                    db.execute("UPDATE event_gift_sales SET state='applied' WHERE op_id=?",(op_id,))
            self._gift_credit("finish",*args)
            with self._database(write=True) as db:
                db.execute("DELETE FROM event_gift_sales WHERE op_id=?",(op_id,))
            return True

    def inventory_callback(self,data,actor_id,chat_id,message_id):
        uid,cid=int(actor_id),int(chat_id);mid=str(message_id) if cid==0 else int(message_id)
        decoded=self._inventory_decode(data,uid)
        if decoded is None or uid<=0 or self._blocked(uid):
            return None
        owner,view,action,arg,extra=decoded
        if not self._gift_is_bot(owner) and self._blocked(owner):
            return None
        def number(s,zero=False):
            if not re.fullmatch(r"[0-9]{1,19}",s):raise ValueError("Некорректная кнопка.")
            n=int(s)
            if n>_SQLITE_INT_MAX or (not zero and n==0):raise ValueError("Некорректная кнопка.")
            return n
        with self._db_lock:
            self._recover_event_operations()
            sale_op=None;sale_gain=None;pending=None
            def card(row,notice="",prefix=""):
                media=cid!=0 and row["rarity"] is not None
                text,kb=self._inventory_card(db,status,owner,row,view=view,inline=cid==0,media=media)
                result=(prefix+text,kb,notice)
                if not media:return result
                try:
                    return (*result,self._inventory_card_image(row))
                except (OSError,ValueError,RuntimeError,KeyError):
                    text,kb=self._inventory_card(db,status,owner,row,view=view)
                    return prefix+text,kb,notice or "Не удалось восстановить изображение. Текстовая карточка доступна."
            with self._database(write=True) as db:
                status=self._sync_lifecycle(db,int(self._now()))
                if not self._inventory_visible(status,owner):return None
                if not self._gift_is_bot(owner) and self._user_preferences(db,owner)[1] and (owner!=uid or cid<=0):
                    return None
                if status["state"]=="active" and not self._user_preferences(db,uid)[0] and action not in ("i","g","h","r","k","v"):
                    return "",None,"🎄 Дополнение выключено."
                if action=="i" and not extra:return (*self._inventory_panel(db,owner,number(arg,True),view=view),"")
                if action=="g" and arg in _GIFTS and extra:return (*self._inventory_type_panel(db,owner,arg,number(extra,True),view=view),"")
                if action in ("h","r") and extra and owner==uid:return (*self._inventory_history(db,status,uid,number(arg,True),number(extra,True),ranking=action=="r",view=view),"")
                if action=="k" and extra:
                    rows=self._inventory_rows(db,owner,ids=(number(arg),))
                    if not rows:return (*self._inventory_panel(db,owner,view=view),"Подарок больше недоступен.")
                    return (*self._inventory_comment_panel(owner,rows[0],number(extra,True),view=view),"")
                if action in ("v","s","m","u") and not extra:
                    rows=self._inventory_rows(db,owner,ids=(number(arg),))
                    if not rows:return (*self._inventory_panel(db,owner,view=view),"Подарок больше недоступен.")
                    row=rows[0]
                    if action=="v":return card(row)
                    if owner!=uid:return None
                    if action=="s":result=self._inventory_quote(db,status,uid,cid,mid,"sale",(int(row["gift_id"]),),view=view)
                    elif action=="u":result=self._inventory_upgrade_quote(db,status,uid,cid,mid,row,view=view)
                    else:
                        if row["permanent"] or row["season_id"]!=status["season_id"]:
                            return card(row,"Этот подарок доступен только для просмотра или продажи.")
                        result=self._inventory_select_merge(db,status,uid,cid,mid,"",first=row,view=view)
                    return result[0],result[1],""
                if action not in ("t","l","a","p","c","x") or not re.fullmatch(r"[0-9a-f]{12}",arg):return None
                r=self._inventory_request(uid,cid,mid,arg)
                if r is None:return (*self._inventory_panel(db,uid),"Предосмотр устарел.")
                view=r.get("view")
                if action=="x" and not extra:
                    self._inventory_requests.pop(arg,None)
                    if r["mode"]=="upgrade":
                        rows=self._inventory_rows(db,uid,ids=r["ids"])
                        if rows:return card(rows[0])
                    return (*self._inventory_panel(db,uid,view=view),"")
                if action in ("t","l","a","p") and r["mode"] in ("sell_pick","merge_pick"):
                    rows=self._inventory_choices(db,status,uid,r);available={int(row["gift_id"]):row for row in rows}
                    r["selected"]=[i for i in r["selected"] if i in available]
                    if action=="t" and extra:
                        gift_id=number(extra)
                        if gift_id not in available:return (*self._inventory_pick_panel(db,status,uid,arg,r,r.get("page",0)),"Подарок недоступен.")
                        if gift_id in r["selected"]:r["selected"].remove(gift_id)
                        elif len(r["selected"])<r["count"]:
                            trial=[available[i] for i in (*r["selected"],gift_id)]
                            if r["mode"]=="merge_pick" and len(trial)==2 and not self._inventory_merge_price(trial,self._read_coefficients(db)[0]):
                                return (*self._inventory_pick_panel(db,status,uid,arg,r,r.get("page",0)),"Эти подарки нельзя объединить.")
                            r["selected"].append(gift_id)
                        else:return (*self._inventory_pick_panel(db,status,uid,arg,r,r.get("page",0)),"Выбрано нужное количество.")
                    elif action=="a" and not extra and r["mode"]=="sell_pick" and len(rows)==r["count"]:
                        r["selected"]=list(available)
                    elif action=="p" and not extra and len(r["selected"])==r["count"]:
                        ids=tuple(r["selected"]);mode="sale" if r["mode"]=="sell_pick" else "merge"
                        self._inventory_requests.pop(arg,None)
                        result=self._inventory_quote(db,status,uid,cid,mid,mode,ids,view=view)
                        return result[0],result[1],""
                    elif action!="l" or not extra:return None
                    page=number(extra,True) if action=="l" else r.get("page",0)
                    return (*self._inventory_pick_panel(db,status,uid,arg,r,page),"")
                if action!="c" or extra or r["mode"] not in ("sale","merge","upgrade"):return None
                self._inventory_requests.pop(arg,None)
                rows=self._inventory_rows(db,uid,ids=r["ids"])
                if len(rows)!=len(r["ids"]):
                    return (*self._inventory_panel(db,uid,view=view),"Один из экземпляров больше недоступен.")
                if r["mode"]=="upgrade":
                    values,_,rev=self._read_coefficients(db)
                    now=int(self._now())
                    if (status["season_id"]!=r["sid"] or rev!=r["revision"]
                            or self._inventory_upgrade_terms(db,status,uid,rows[0],values)!=r["terms"]):
                        return card(rows[0],"Условия улучшения изменились. Откройте новый предосмотр.")
                    try:
                        self._reserve_gift_upgrade(db,status,uid,r["ids"][0],now,values)
                    except ValueError as exc:
                        return card(rows[0],str(exc))
                    pending=("upgrade",r,values)
                elif r["mode"]=="sale":
                    res=sum(int(row["sell_bio_resources"]) for row in rows);mat=sum(int(row["sell_bio_materials"]) for row in rows)
                    if any(row["permanent"] or not (row["sell_bio_resources"] or row["sell_bio_materials"]) for row in rows) or (res,mat)!=(r["res"],r["mat"]):
                        return (*self._inventory_panel(db,uid,view=view),"Условия продажи изменились.")
                    sale_op=secrets.token_hex(16);sale_gain=(res,mat,len(rows))
                    db.execute("INSERT INTO event_gift_sales(op_id,user_id,resources,materials,gift_count,state,created_at) VALUES(?,?,?,?,?,'pending',?)",
                               (sale_op,uid,res,mat,len(rows),int(self._now())))
                    changed=db.executemany("UPDATE event_gifts SET sale_op=? WHERE owner_id=? AND gift_id=? AND sale_op IS NULL",
                                           ((sale_op,uid,int(row["gift_id"])) for row in rows)).rowcount
                    if changed!=len(rows):raise RuntimeError("Не удалось зарезервировать все подарки.")
                else:
                    values,_,rev=self._read_coefficients(db)
                    if (status["state"]!="active" or status["season_id"]!=r["sid"] or rev!=r["revision"]
                            or any(row["permanent"] or row["season_id"]!=r["sid"] for row in rows)
                            or tuple(row["rarity"] for row in rows)!=r["source_rarities"]
                            or self._inventory_merge_price(rows,values)!=(r["code"],r["res"],r["mat"])):
                        return (*self._inventory_panel(db,uid,view=view),"Условия объединения изменились. Откройте новый предосмотр.")
                    rarity=seed=None
                    if any(r["source_rarities"]):
                        saved=db.execute("SELECT rarity,seed FROM event_gift_merge_intents WHERE first_id=? AND second_id=?",r["ids"]).fetchone()
                        if saved is None:
                            rarity=gift_roll_rarity(values,r["source_rarities"]);seed=secrets.token_hex(16)
                            db.execute("INSERT INTO event_gift_merge_intents(first_id,second_id,rarity,seed) VALUES(?,?,?,?)",(*r["ids"],rarity,seed))
                        else:
                            rarity,seed=saved["rarity"],saved["seed"]
                    pending=("merge",r,values,rarity,seed)
            if pending:
                with self._database(write=True) as db:
                    now=int(self._now());status=self._sync_lifecycle(db,now)
                    kind,r,values,*extra_pending=pending
                    if status["state"]!="active" or status["season_id"]!=r["sid"]:
                        return (*self._inventory_panel(db,uid,view=view),"Сезон завершён.")
                    if kind=="upgrade":
                        row,currency,price=self._complete_gift_upgrade(db,status,uid,r["ids"][0],values,now)
                        emoji="☘️" if currency=="holly" else "🧩"
                        return card(row,prefix=f"✅ Редкость присвоена!\nСписано: {emoji} {self._fmt_full(price)}\n\n")
                    rarity,seed=extra_pending
                    rows=self._inventory_rows(db,uid,ids=r["ids"])
                    if len(rows)!=2:
                        return (*self._inventory_panel(db,uid,view=view),"Один из экземпляров больше недоступен.")
                    components=[{k:row[k] for k in ("gift_id","gift_code","sender_id","comment","acquired_at","sell_bio_resources","sell_bio_materials")} for row in rows]
                    for component,source in zip(components,rows):
                        if source["rarity"] is not None:component["rarity"]=source["rarity"]
                    code=r["code"];g=_GIFTS[code]
                    res,mat=self._inventory_merge_sale(code,r["res"],r["mat"],rarity,rows,values)
                    if max(res,mat)>_SQLITE_INT_MAX:
                        return (*self._inventory_panel(db,uid,view=view),"Достигнут предел суммы операции.")
                    gift_id=db.execute("""INSERT INTO event_gifts(season_id,owner_id,sender_id,gift_code,purchase_currency,
                            sell_bio_materials,sell_bio_resources,base_sell_bio_materials,base_sell_bio_resources,comment,acquired_at,merge_components)
                            VALUES(?,?,NULL,?,?,?,?,?,?,?,?,?)""",
                            (r["sid"],uid,code,g.currency,mat,res,r["mat"],r["res"],"",now,json.dumps(components,ensure_ascii=False))).lastrowid
                    if rarity is not None:
                        try:
                            cards=self._gift_card_generator()
                            recipe=self._store_gift_card(db,gift_id,rarity,cards,seed,now)
                            cards.render(recipe,gift_id)
                        except Exception as exc:
                            raise RuntimeError("Не удалось создать коллекционную карточку объединения.") from exc
                    db.executemany("DELETE FROM event_gifts WHERE owner_id=? AND gift_id=?",((uid,i) for i in r["ids"]))
                    row=self._inventory_rows(db,uid,ids=(gift_id,))[0]
                    return card(row,prefix="✅ Подарки объединены!\n\n")
            if sale_op:
                sold=self._settle_gift_sale(sale_op)
                with self._database(write=True) as db:
                    text,kb=self._inventory_panel(db,uid,view=view)
                if not sold:return "🎁 Продажа не выполнена: достигнут предел баланса.\n\n"+text,kb,""
                res,mat,count=sale_gain
                return f"✅ Продано: {count} {self._plural(count,'подарок','подарка','подарков')}.\nПолучено: <b>{self._inventory_price(res,mat,plus=True)}</b>\n\n"+text,kb,""
            return None

    # ==== ==== ЭЛЬФЫ И АВТОМАТИЧЕСКОЕ ПРОИЗВОДСТВО ==== ====
    @staticmethod
    def _factory_seconds(level,values):
        return max(1,math.ceil(factory_metrics(level,values)[0]*3600))

    @staticmethod
    def _reset_factory(db,player):
        db.execute("UPDATE event_players SET factory_progress=0 WHERE season_id=? AND user_id=?",
                   (player["season_id"],player["user_id"]))

    def _rebase_factory(self,db,player,new_level,old_values,new_values):
        before=self._factory_seconds(player["factory_level"],old_values)
        after=self._factory_seconds(new_level,new_values)
        if before!=after:
            progress=min(after-1,int(player["factory_progress"])*after//before)
            db.execute("UPDATE event_players SET factory_progress=? WHERE season_id=? AND user_id=?",
                       (progress,player["season_id"],player["user_id"]))

    def _rebase_factory_coefficients(self,db,old_values,new_values):
        keys=("factory_hours_initial","factory_hours_min","factory_time_multiplier")
        if any(old_values[k]!=new_values[k] for k in keys):
            for player in db.execute("SELECT * FROM event_players WHERE factory_progress>0").fetchall():
                self._rebase_factory(db,player,player["factory_level"],old_values,new_values)

    def _produce_until(self,player,active_now,values):
        """Часы активного сезона; выработка ограничена свободным местом.
        Если партия не помещается целиком, остаток теряется. Полный Склад
        останавливает часы цикла, но не обнуляет уже накопленный прогресс.
        """
        anchor=player["factory_clock"]
        now=max(int(anchor) if anchor is not None else active_now,active_now)
        elapsed=now-int(anchor) if anchor is not None else 0
        player["factory_clock"]=now
        if not player["factory_elves"]:
            return
        limit=min(_SQLITE_INT_MAX,warehouse_metrics(player["warehouse_level"],values)[0])
        if player["parts"]>=limit:
            return
        seconds=self._factory_seconds(player["factory_level"],values)
        batch=factory_metrics(player["factory_level"],values)[1]*player["factory_elves"]
        progress=int(player["factory_progress"])+elapsed
        cycles,rest=divmod(progress,seconds)
        if cycles:
            available=limit-player["parts"]
            made=min(available,batch*cycles)
            player["parts"]+=made
            player["factory_progress"]=0 if player["parts"]>=limit else rest
        else:
            player["factory_progress"]=progress

    def _advance_workers(self,db,row,active_now,values):
        """Один общий порядок: производство до наступившего платежа, затем
        содержание. Одинаковые сроки обработаны в порядке найма. После
        перезапуска воспроизводим все пропущенные платежи без нового списания.
        """
        player=dict(row)
        sid,uid=player["season_id"],player["user_id"]
        if not self._user_preferences(db,uid)[0]:
            return row
        before=player.copy()
        if player["factory_clock"] is None:
            player["factory_clock"]=active_now
        while True:
            hire=db.execute("SELECT * FROM event_hired_elves WHERE season_id=? AND user_id=? AND due_at<=? "
                            "ORDER BY due_at,hired_at,id LIMIT 1",(sid,uid,active_now)).fetchone()
            if hire is None:
                break
            self._produce_until(player,int(hire["due_at"]),values)
            price=int(values["elf_upkeep_daily"])
            count=int(hire["amount"])
            paid=count if not price else min(count,player["holly"]//price)
            gone=count-paid
            player["holly"]-=paid*price
            if paid:
                db.execute("UPDATE event_hired_elves SET amount=?,due_at=due_at+86400 WHERE id=?",
                           (paid,hire["id"]))
            else:
                db.execute("DELETE FROM event_hired_elves WHERE id=?",(hire["id"],))
            if gone:
                player["hired_elves"]-=gone
                if hire["room"]!="0":
                    key=_ROOM_SPECS[hire["room"]][0]+"_elves"
                    player[key]-=gone
                    if hire["room"]=="F" and player[key]>0:
                        player["factory_progress"]=0
        self._produce_until(player,active_now,values)
        keys=("holly","parts","hired_elves","factory_elves","warehouse_elves","sab_elves",
              "factory_clock","factory_progress")
        if any(player[k]!=before[k] for k in keys):
            db.execute("UPDATE event_players SET "+",".join(k+"=?" for k in keys)+" WHERE season_id=? AND user_id=?",
                       tuple(player[k] for k in keys)+(sid,uid))
            self._record_spending(db,sid,holly=before["holly"]-player["holly"])
        return db.execute("SELECT * FROM event_players WHERE season_id=? AND user_id=?",(sid,uid)).fetchone()

    def _tick_workers(self,db,sid,now):
        season=self._open_season(db)
        if season is None or season["paused_at"] is not None:
            return
        clock=now-int(season["paused_seconds"])
        values=self._read_coefficients(db)[0]
        rows=db.execute("SELECT * FROM event_players WHERE season_id=? AND (factory_elves>0 OR hired_elves>0) "
                        "AND NOT EXISTS(SELECT 1 FROM event_user_settings s WHERE s.user_id=event_players.user_id AND s.enabled=0)",
                        (sid,)).fetchall()
        for row in rows:
            self._advance_workers(db,row,clock,values)

    @staticmethod
    def _assign_hired(db,player,previous,occupied):
        """Постоянные/наёмные не смешиваются при учёте списаний.
        Сначала освобождаем наёмных из уменьшаемых комнат; свободных
        постоянных назначаем раньше свободных наёмных.
        """
        sid,uid=player["season_id"],player["user_id"]
        for code in previous:
            remove=max(0,previous[code]-occupied[code])
            if not remove:
                continue
            rows=db.execute("SELECT * FROM event_hired_elves WHERE season_id=? AND user_id=? AND room=? "
                            "ORDER BY hired_at DESC,id DESC",(sid,uid,code)).fetchall()
            for row in rows:
                if not remove: break
                moved=min(remove,row["amount"])
                NewYearEvent._move_hired(db,row,moved,"0")
                remove-=moved
        counts=dict(db.execute("SELECT room,SUM(amount) FROM event_hired_elves WHERE season_id=? AND user_id=? GROUP BY room",
                               (sid,uid)).fetchall())
        permanent_assigned=sum(min(previous[c],occupied[c])-counts.get(c,0) for c in previous)
        free_permanent=max(0,player["permanent_elves"]-permanent_assigned)
        for code in occupied:
            addition=max(0,occupied[code]-previous[code])
            permanent=min(addition,free_permanent)
            free_permanent-=permanent
            addition-=permanent
            if not addition: continue
            rows=db.execute("SELECT * FROM event_hired_elves WHERE season_id=? AND user_id=? AND room='0' "
                            "ORDER BY hired_at,id",(sid,uid)).fetchall()
            for row in rows:
                if not addition: break
                moved=min(addition,row["amount"])
                NewYearEvent._move_hired(db,row,moved,code)
                addition-=moved
            if addition:
                raise RuntimeError("Нарушен учёт свободных Эльфов.")

    @staticmethod
    def _move_hired(db,row,amount,room):
        if amount==row["amount"]:
            db.execute("UPDATE event_hired_elves SET room=? WHERE id=?",(room,row["id"]))
        elif amount>0:
            db.execute("UPDATE event_hired_elves SET amount=amount-? WHERE id=?",(amount,row["id"]))
            db.execute("INSERT INTO event_hired_elves(season_id,user_id,hired_at,due_at,amount,room) VALUES(?,?,?,?,?,?)",
                       (row["season_id"],row["user_id"],row["hired_at"],row["due_at"],amount,room))

    def _elf_terms(self,player,kind,amount,values):
        if not 1<=amount<=_SQLITE_INT_MAX:
            return 0,"Некорректное количество Эльфов."
        if kind=="T":
            if int(player["workshop_level"])<int(values["elf_restore_min_level"]):
                return 0,f"Возвращение доступно с {int(values['elf_restore_min_level'])}-го уровня Мастерской."
            if amount>int(player["lost_permanent_elves"]):
                return 0,"Нет такого количества украденных постоянных Эльфов."
        if player["permanent_elves"]+player["hired_elves"]>_SQLITE_INT_MAX-amount:
            return 0,"Достигнут технический предел Эльфов."
        cost=amount*int(values["elf_hire_price" if kind=="E" else "elf_restore_price"])
        if cost>_SQLITE_INT_MAX:
            return 0,"Сумма превышает технический предел."
        return cost,"📝 У вас нет столько Падуба." if player["holly"]<cost else ""

    def _elf_preview(self,db,player,kind,amount,ident,show_balance):
        values,_,revision=self._read_coefficients(db)
        cost,error=self._elf_terms(player,kind,amount,values)
        if not cost:
            return error,self._economy_keyboard(player,show_balance),None
        label="Наём" if kind=="E" else "Возвращение"
        text=f"{label} Эльфов ×{self._fmt_full(amount)}\n🧾 Стоимость: {self._fmt_full(cost)} ☘️"
        if kind=="E":
            text+=f"\nСодержание каждые 24 часа: {self._fmt_full(amount*int(values['elf_upkeep_daily']))} ☘️"
        text+=self._upgrade_balance(player,show_balance=show_balance,preview_cost=cost)
        if error:
            return text+"\n"+error,self._economy_keyboard(player,show_balance),None
        token=self._quote(player,kind,"elves",0,cost,revision,amount,ident)
        return text,self._economy_keyboard(player,show_balance,kind=kind,token=token),token

    def elf_command(self,uid,kind,amount,chat_id,*,show_balance=True):
        uid,amount,chat_id=map(int,(uid,amount,chat_id))
        if uid<=0 or self._blocked(uid) or kind not in ("E","T"):
            return None
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now=int(self._now());status=self._sync_lifecycle(db,now)
                if status["state"]!="active":
                    return None
                player=self._player_row(db,status["season_id"],uid,now,create=True)
                if player is None:
                    return None
                return self._elf_preview(db,player,kind,amount,(uid,chat_id,None),show_balance)

    def _apply_elf_order(self,db,player,kind,amount,cost,now):
        sid,uid=player["season_id"],player["user_id"]
        if kind=="E":
            clock=now-int(self._open_season(db)["paused_seconds"])
            db.execute("INSERT INTO event_hired_elves(season_id,user_id,hired_at,due_at,amount) VALUES(?,?,?,?,?)",
                       (sid,uid,clock,clock+86400,amount))
            db.execute("UPDATE event_players SET holly=holly-?,hired_elves=hired_elves+? WHERE season_id=? AND user_id=?",
                       (cost,amount,sid,uid))
        else:
            db.execute("UPDATE event_players SET holly=holly-?,permanent_elves=permanent_elves+?,"
                       "lost_permanent_elves=lost_permanent_elves-? WHERE season_id=? AND user_id=?",
                       (cost,amount,amount,sid,uid))
        self._record_spending(db,sid,holly=cost)
        return self._player_row(db,sid,uid,now)

    # ==== ==== МАСТЕРСКАЯ И ФАНФАРЫ ==== ====
    def _player_row(self, db, sid, uid, now, *, create=False, open_workshop=True):
        """Кошелёк существует и до открытия Мастерской; Эльфы выдаются при её первом открытии."""
        select = "SELECT * FROM event_players WHERE season_id=? AND user_id=?"
        row = db.execute(select, (sid, uid)).fetchone()
        if not self._user_preferences(db,uid)[0]:
            return None if create else row
        if row is not None:
            season=self._open_season(db)
            if season is not None and season["season_id"]==sid and season["paused_at"] is None and season["period_start"]<=now<season["period_end"]:
                row=self._advance_workers(db,row,now-int(season["paused_seconds"]),self._read_coefficients(db)[0])
        if not create:
            return row
        if row is None:
            if self._main_db_one("SELECT user_id FROM users WHERE user_id=?", (uid,)) is None:
                return None
            values, _, _ = self._read_coefficients(db)
            db.execute(
                "INSERT INTO event_players(season_id,user_id,created_at,permanent_elves,workshop_open) "
                "VALUES (?,?,?,?,?)",
                (sid,uid,now,int(values["elf_start"]) if open_workshop else 0,int(open_workshop)),
            )
            return db.execute(select,(sid,uid)).fetchone()
        if open_workshop and not row["workshop_open"]:
            values, _, _ = self._read_coefficients(db)
            db.execute("UPDATE event_players SET workshop_open=1,permanent_elves=permanent_elves+? WHERE season_id=? AND user_id=?",
                       (int(values["elf_start"]),sid,uid))
            return db.execute(select,(sid,uid)).fetchone()
        return row

    @staticmethod
    def _apply_fanfares(db, player, delta, values):
        """Внутри транзакции дарения/события: новый уровень и награда только один раз."""
        if type(delta) is not int:
            raise ValueError("Изменение Фанфар должно быть целым числом.")
        old_total = int(player["fanfares"])
        total = max(0, old_total + delta)
        old_level = int(player["workshop_level"])
        highest = int(player["highest_workshop_level"])
        if total > _SQLITE_INT_MAX:
            raise OverflowError("Лимит Фанфар в БД.")
        if total == old_total:
            return {"fanfares": total, "level": old_level, "reward_elves": 0, "highest_level": highest}
        level = workshop_level_from_fanfare(total, values)
        reward = _first_level_elf_reward(highest, level, values)
        new_high = max(highest, level)
        if int(player["permanent_elves"]) + reward > _SQLITE_INT_MAX:
            raise OverflowError("Лимит Эльфов в БД.")

        if level > old_level:
            pending_from = int(player["level_notice_from"]) or old_level
            pending_to = max(int(player["level_notice_to"]),level)
            pending_elves = int(player["level_notice_elves"]) + reward
            db.execute(
                "UPDATE event_players SET level_notice_from=?,level_notice_to=?,level_notice_elves=? "
                "WHERE season_id=? AND user_id=?",
                (pending_from,pending_to,pending_elves,player["season_id"],player["user_id"]),
            )
        db.execute(
            "UPDATE event_players SET fanfares=?, workshop_level=?, highest_workshop_level=?, "
            "permanent_elves=permanent_elves+? WHERE season_id=? AND user_id=?",
            (total, level, new_high, reward, player["season_id"], player["user_id"]),
        )
        return {"fanfares": total, "level": level, "reward_elves": reward, "highest_level": new_high}

    def change_fanfares(self, user_id, delta, *, create=False):
        """Служебная операция, не пользовательская команда; для будущих механик."""
        uid = int(user_id)
        if uid <= 0:
            raise ValueError("Некорректный идентификатор пользователя.")
        with self._database(write=True) as db:
            now = int(self._now())
            status = self._sync_lifecycle(db, now)
            if status["state"] != "active" or self._blocked(uid) or not self._user_preferences(db,uid)[0]:
                return None
            player = self._player_row(db, status["season_id"], uid, now, create=create)
            if player is None or not player["workshop_open"]:
                return None
            values, _, _ = self._read_coefficients(db)
            return self._apply_fanfares(db, player, delta, values)

    def _skill_points(self, uid):
        row = self._main_db_one("SELECT COALESCE(skill_points,0) FROM labs WHERE user_id=?", (uid,))
        return max(0, int(row[0])) if row is not None else 0

    @staticmethod
    def _workshop_cb(uid, sid, action, room="0", token=""):
        data = f"{_WORKSHOP_TAG}:{int(uid)}:{int(sid)}:{action}:{room}" + (":" + token if token else "")
        if len(data.encode("utf-8")) > 64:
            raise ValueError("Превышен лимит callback_data.")
        return data

    @staticmethod
    def _elf_distribution(player, values):
        occupied = {code: int(player[col+"_elves"]) for code,(col,_,_) in _ROOM_SPECS.items()}
        limits = {code: room_elf_limit(col,player[col+"_level"],values)
                  for code,(col,_,_) in _ROOM_SPECS.items()}
        free = int(player["permanent_elves"]) + int(player["hired_elves"]) - sum(occupied.values())
        return occupied, limits, free

    def _workshop_title(self, player):
        name = str(player["workshop_name"] or "").strip()
        if name:
            lock=self._main_db_one("SELECT ws_locked FROM user_name_restrictions WHERE user_id=?",(player["user_id"],))
            if lock and lock[0]:name=""
        display = f"«{html.escape(name)}»" if name else html.escape(self._default_name(player["user_id"]))
        return f"🏬 <b>Мастерская {display}</b>"

    def _workshop_owner_keyboard(self, player, values, viewer, show_balance, *, inline=False, enabled=True):
        uid, sid = player["user_id"], player["season_id"]
        kb = self._keyboard()
        if viewer>0:
            kb.row(*[
                self._icon_button(emoji, callback_data=self._workshop_cb(viewer,sid,"v",code) if viewer==uid
                                  else self._workshop_cb(viewer,sid,"w",code+str(uid)),style="primary")
                for code,(_,emoji,_) in _ROOM_SPECS.items()
            ])
        if viewer == uid:
            kb.row(self._lead_button("🎁","Инвентарь",callback_data=self._inventory_nav_cb(uid,"i",0,view=(uid,uid,"w")),style="primary"))
            occupied, _, free = self._elf_distribution(player, values)
            if enabled and not any(occupied.values()) and free > 0:
                kb.row(self._button("Распределить Эльфов", callback_data=self._workshop_cb(uid,sid,"a"), style="success"))
        if enabled and viewer == uid and int(player["workshop_level"])>=int(values["elf_restore_min_level"]) and int(player["lost_permanent_elves"])>0:
            amount=int(player["lost_permanent_elves"])
            price=amount*int(values["elf_restore_price"])
            kb.row(self._button(f"Вернуть эльфов ×{self._fmt_amount(amount)} ({self._fmt_amount(price)} ☘️)",
                                callback_data=self._economy_cb(uid,sid,"t","T")))
        if enabled and viewer == uid and any(occupied.values()):
            button=(self._button("♻️ Сбросить комнаты", callback_data=self._workshop_cb(uid,sid,"z"), style="danger")
                    if inline else self._lead_button("♻️","Сбросить комнаты",callback_data=self._workshop_cb(uid,sid,"z"),style="danger"))
            kb.row(button)
        if show_balance:
            kb.row(self._button("Открыть баланс", callback_data=self._workshop_cb(viewer,sid,"b",str(uid))))
        return kb

    def _workshop_card(self, db, player, values, *, viewer, show_balance, consume_notice=True, inline=False):
        uid = player["user_id"]
        enabled=self._user_preferences(db,uid)[0]
        level = int(player["workshop_level"])
        total = int(player["fanfares"])
        required = workshop_next_fanfare(level, values)
        threshold = workshop_total_fanfare(level, values)
        progress = min(required, max(0, total-threshold))
        percent = progress*100//required
        filled = progress*10//required
        scale = "█"*filled + "▒"*(10-filled)
        permanent, hired = int(player["permanent_elves"]), int(player["hired_elves"])
        occupied, limits, free = self._elf_distribution(player, values)
        lines = [
            self._workshop_title(player),
            f"Ур. {level} {scale} ({percent}%) | {self._fmt_amount(progress)}/{self._fmt_amount(required)} 🎊",
            f"{self._gender_pick(uid,'ny_owner')} мастерской: <b>{self._user_label(uid)}</b>",
        ]
        if not enabled:
            lines.append("🎄 Дополнение выключено. Прогресс приостановлен.")
        if viewer==uid and enabled and consume_notice and int(player["level_notice_to"])>0:
            old,new,reward = (int(player[k]) for k in ("level_notice_from","level_notice_to","level_notice_elves"))
            changes = []
            if reward:
                changes.append(f"{self._plural(reward,'Получен','Получено','Получено')} {self._fmt_amount(reward)} {self._plural(reward,'постоянный Эльф','постоянных Эльфа','постоянных Эльфов')}")
            changes.append(f"Предел улучшения комнат: {old} → {new} ур.")
            if level<new:
                changes.append(f"После потери Фанфар текущий уровень Мастерской: {level}.")
            lines.append(
                "<blockquote>⏫LEVEL UP⏫\n"
                f"Ваша Мастерская достигла уровня {new}! Так держать 🎉!\n"
                "📋 Изменения:\n" + "\n".join("• "+item for item in changes) + "</blockquote>"
            )
            db.execute("UPDATE event_players SET level_notice_from=0,level_notice_to=0,level_notice_elves=0 "
                       "WHERE season_id=? AND user_id=?", (player["season_id"],uid))
        if not threshold <= total < threshold + required:
            lines.append("<i>Новые коэффициенты будут учтены при следующем изменении Фанфар.</i>")
        lines.extend((
            "", "<i><b>ОСНОВНАЯ ИНФОРМАЦИЯ:</b></i>", "<i>🧝 ВАШИ ЭЛЬФЫ</i>" if viewer==uid else "<i>🧝 ЭЛЬФЫ</i>",
            f"Всего: {self._fmt_amount(permanent+hired)} (постоянных {self._fmt_amount(permanent)}, наёмных {self._fmt_amount(hired)})",
            f"Свободных Эльфов: {self._fmt_amount(free)}",
            "", "<i>КОМНАТЫ</i>",
        ))
        if viewer==uid and int(player["workshop_level"])>=int(values["elf_restore_min_level"]) and int(player["lost_permanent_elves"])>0:
            lines.insert(len(lines)-2,f"Доступно возвращение Эльфов: {self._fmt_amount(player['lost_permanent_elves'])}")

        for code, (col, emoji, label) in _ROOM_SPECS.items():
            title = "С.А.Б. (служба арктической безопасности)" if code=="S" else label
            line=f"{emoji} {title}: {player[col+'_level']} ур · Эльфов: {occupied[code]}/{limits[code]}"
            if code=="F":
                level=int(player["factory_level"])
                workers=int(player["factory_elves"])
                limit=min(_SQLITE_INT_MAX,warehouse_metrics(player["warehouse_level"],values)[0])
                if int(player["parts"])>=limit:
                    line+=" · достигнут лимит производства"
                elif workers:
                    batch=min(limit-int(player["parts"]),factory_metrics(level,values)[1]*workers)
                    remaining=max(0,self._factory_seconds(level,values)-int(player["factory_progress"]))
                    line+=(f" · +{self._fmt_full(batch)}🧩 через {self._farm_duration(remaining)}" if enabled else
                           f" · производство приостановлено, осталось {self._farm_duration(remaining)}")
                else:
                    line+=" · производство остановлено"
            lines.append(line)
        lines.extend(("", "🎁<i>СТАТИСТИКА:</i>",
                     f"Подарков подарено: {self._fmt_amount(player['gifts_sent'])}",
                     f"     получено: {self._fmt_amount(player['gifts_received'])}"))
        return "\n".join(lines), self._workshop_owner_keyboard(player,values,viewer,show_balance,inline=inline,enabled=enabled)

    def workshop_command(self, viewer_id, owner_id, *, show_balance=True, name=None):
        """Только действующий сезон; чтение чужого профиля не создаёт его."""
        viewer, owner = int(viewer_id), int(owner_id)
        if min(viewer, owner) <= 0 or self._blocked(viewer) or self._blocked(owner):
            return None
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now = int(self._now())
                status = self._sync_lifecycle(db, now)
                if status["state"] != "active":
                    return None
                enabled,hidden=self._user_preferences(db,owner)
                if hidden and viewer!=owner:
                    return "🏬 Мастерская скрыта пользователем.",None
                if name is not None and not enabled:
                    return None
                player = self._player_row(db, status["season_id"], owner, now, create=viewer==owner and enabled)
                if player is None or not player["workshop_open"]:
                    return "🎄 Этот пользователь ещё не создал свою Мастерскую.", None
                if name is not None:
                    if name:
                        lock=self._main_db_one("SELECT ws_locked FROM user_name_restrictions WHERE user_id=?",(owner,))
                        if lock and lock[0]:return "⛔ Изменение названия Мастерской ограничено техподдержкой.",None
                    if viewer != owner or (name and not self._validate_name(name)):
                        return "Название Мастерской недопустимо.", None
                    db.execute("UPDATE event_players SET workshop_name=? WHERE season_id=? AND user_id=?",
                               (name, status["season_id"], owner))
                    return ("✅ Имя Мастерской удалено." if not name else
                            f"✅ Имя Мастерской успешно изменено на {html.escape(name)}!", None)
                values, _, _ = self._read_coefficients(db)
                return self._workshop_card(db,player, values, viewer=viewer, show_balance=bool(show_balance))

    def workshop_inline(self,viewer,owner,*,show_balance=True):
        viewer,owner=int(viewer),int(owner)
        if min(viewer,owner)<=0 or self._blocked(viewer) or self._blocked(owner):
            return None
        with self._database(write=True) as db:
            now=int(self._now());status=self._sync_lifecycle(db,now)
            if status["state"]!="active":
                return None
            if self._user_preferences(db,owner)[1]:
                return None
            player=self._player_row(db,status["season_id"],owner,now)
            if player is None or not player["workshop_open"]:
                return None
            return self._workshop_card(db,player,self._read_coefficients(db)[0],viewer=viewer,
                                       show_balance=show_balance,consume_notice=False,inline=True)

    def balance_amounts(self, uid):
        """Для общего Баланса: нули новому игроку, None вне события; не создаёт профиль."""
        uid=int(uid)
        if uid<=0 or self._blocked(uid):
            return None
        with self._database(write=True) as db:
            now=int(self._now())
            status=self._sync_lifecycle(db,now)
            if status["state"]!="active":
                return None
            player=self._player_row(db,status["season_id"],uid,now)
            return (int(player["holly"]),int(player["parts"])) if player is not None else (0,0)

    # ==== ==== НАГРАДЫ ПРОМОКОДОВ ==== ====
    def prepare_promo_reward(self, uid, holly, parts):
        """Подготовка до транзакции promo_uses; без начисления и без открытия Мастерской."""
        uid, holly, parts = int(uid), int(holly), int(parts)
        if not (0 <= holly <= _SQLITE_INT_MAX and 0 <= parts <= _SQLITE_INT_MAX and (holly or parts)):
            return None, "Сумма сезонной награды превышает технический предел."
        if uid <= 0 or self._blocked(uid):
            return None, "Сезонные награды недоступны этому пользователю."
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now=int(self._now())
                status=self._sync_lifecycle(db,now)
                if status["state"]!="active":
                    return None, "Событие «Новогодний переполох» сейчас неактивно."
                if not self._user_preferences(db,uid)[0]:
                    return None, "У вас отключено дополнение «Новогодний переполох»."
                if self._main_db_one("SELECT user_id FROM users WHERE user_id=?", (uid,)) is None:
                    return None, "Не найдены данные пользователя."
                sid=status["season_id"]
                player=self._player_row(db,sid,uid,now)
                if player is not None and (int(player["holly"]) > _SQLITE_INT_MAX-holly
                                           or int(player["parts"]) > _SQLITE_INT_MAX-parts):
                    return None, "Достигнут технический предел сезонного баланса."
                op_id=secrets.token_hex(16)
                db.execute("INSERT INTO event_promo_rewards(op_id,season_id,user_id,holly,parts,created_at) VALUES(?,?,?,?,?,?)",
                           (op_id,sid,uid,holly,parts,now))
                return op_id, ""

    def settle_promo_reward(self, op_id):
        """Маркер основной БД подтверждает использование; начисление и applied атомарны."""
        key="event:new_year:promo:"+op_id
        with self._db_lock:
            with self._database(write=True) as db:
                row=db.execute("SELECT * FROM event_promo_rewards WHERE op_id=?", (op_id,)).fetchone()
                if row is None:
                    return False
                marker=self._main_db_one("SELECT value FROM bot_runtime_settings WHERE key=?", (key,))
                if marker is not None and str(marker[0]) != str(row["user_id"]):
                    raise ValueError("Владелец награды промокода не совпадает.")
                if not row["applied"]:
                    if marker is None:
                        db.execute("DELETE FROM event_promo_rewards WHERE op_id=?", (op_id,))
                        return False
                    sid,uid=int(row["season_id"]),int(row["user_id"])

                    season=db.execute("SELECT closed_at FROM event_seasons WHERE season_id=?", (sid,)).fetchone()
                    if season is not None and season[0] is None:
                        player=self._player_row(db,sid,uid,int(row["created_at"]),create=True,open_workshop=False)
                        if player is None:
                            raise RuntimeError("Не удалось восстановить сезонный счёт промокода.")
                        holly,parts=int(row["holly"]),int(row["parts"])
                        changed=db.execute("UPDATE event_players SET holly=holly+?,parts=parts+? "
                                           "WHERE season_id=? AND user_id=? AND holly<=? AND parts<=?",
                                           (holly,parts,sid,uid,_SQLITE_INT_MAX-holly,_SQLITE_INT_MAX-parts)).rowcount
                        if changed!=1:
                            raise OverflowError("Достигнут технический предел сезонного баланса.")
                    db.execute("UPDATE event_promo_rewards SET applied=1 WHERE op_id=?", (op_id,))

            if marker is not None:
                self._main_db_exec("DELETE FROM bot_runtime_settings WHERE key=? AND value=?", (key,str(row["user_id"])),commit=True)
            with self._database(write=True) as db:
                db.execute("DELETE FROM event_promo_rewards WHERE op_id=?", (op_id,))
            return True

    # ==== ==== ПЕРЕДАЧА СЕЗОННЫХ ВАЛЮТ БИОБОТУ ==== ====
    def bot_balance_amounts(self):
        with self._database(write=True) as db:
            if self._sync_lifecycle(db,int(self._now()))["state"]!="active":
                return None
            row=db.execute("SELECT holly,parts FROM event_bot_wallet WHERE id=1").fetchone()
            return int(row["holly"]),int(row["parts"])

    def transfer_to_bot(self,uid,currency,amount,*,show_balance=True):
        uid,amount=int(uid),int(amount)
        if uid<=0 or self._blocked(uid) or currency not in ("holly","parts"):
            return None
        if not 0<amount<=_SQLITE_INT_MAX:
            return "📑 Укажите корректное число для перевода."
        emoji,forms,shortage={
            "holly":("☘️",("падуб","падуба","падубов"),"Падуба"),
            "parts":("🧩",("деталь","детали","деталей"),"Деталей"),
        }[currency]
        with self._database(write=True) as db:
            now=int(self._now()); status=self._sync_lifecycle(db,now)
            if status["state"]!="active" or not self._user_preferences(db,uid)[0]:
                return None
            player=self._player_row(db,status["season_id"],uid,now)
            if player is None or int(player[currency])<amount:
                return f"📝 У вас нет столько {shortage}."
            wallet=db.execute("SELECT holly,parts FROM event_bot_wallet WHERE id=1").fetchone()
            if int(wallet[currency])>_SQLITE_INT_MAX-amount:
                return f"📑 Достигнут предел накоплений: {self._user_label(int(self._bot_id()))}."
            db.execute(f"UPDATE event_players SET {currency}={currency}-? WHERE season_id=? AND user_id=?",
                       (amount,status["season_id"],uid))
            db.execute(f"UPDATE event_bot_wallet SET {currency}={currency}+? WHERE id=1",(amount,))
            bot_id=int(self._bot_id())
            label=self._user_label(bot_id) if bot_id else "боту"
            text=f"✅ Успех. <b>{label}</b> передано {emoji} {self._fmt_short(amount)} {self._plural(amount,*forms)}."
            if show_balance:
                old=int(player[currency]);new=old-amount
                text+=("\n<blockquote expandable><b><u>🧾 Чек за перевод</u></b>\n"
                       f"Сумма до перевода:\n{self._fmt_full(old)}\n"
                       f"Осталось после перевода:\n{self._fmt_full(new)}</blockquote>")
            return text

    # ==== ==== ДАРЕНИЕ ПОДАРКОВ ==== ====
    @staticmethod
    def parse_gift(text):
        return gift_parse(text)

    def _gift_cooldown(self,db,sid,sender,target,now,values):
        if not target:
            return 0
        row=db.execute("SELECT MAX(accepted_at) FROM event_gift_offers WHERE season_id=? AND sender_id=? AND target_id=? AND accepted_at IS NOT NULL",
                       (sid,sender,target)).fetchone()
        last=row[0]
        if self._gift_is_bot(target):
            return -1 if last is not None else 0  # Один подарок от игрока за сезон.
        if last is None:
            return 0
        paused=self._paused_wall_seconds(db,sid,sender,int(last),now)
        return max(0,int(last)+int(values["gift_pair_cooldown_hours"])*3600+paused-now)

    def _gift_sender(self,db,status,uid,now):
        if self._blocked(uid) or not self._user_preferences(db,uid)[0]:
            return None
        player=self._player_row(db,status["season_id"],uid,now)
        return player if player is not None and player["workshop_open"] else None

    def _gift_is_bot(self,target):
        bot_id=int(self._bot_id())
        return bot_id>0 and int(target)==bot_id

    def _gift_target_available(self,db,target):
        return int(target)>0 and (self._gift_is_bot(target) or
               (not self._blocked(int(target)) and self._user_preferences(db,target)[0]))

    def _coal_target_error(self,db,sid,target):
        if self._gift_is_bot(target):
            return f"🪨 Нельзя подарить Уголь игроку {self._user_label(target)}."
        row=db.execute("SELECT fanfares FROM event_players WHERE season_id=? AND user_id=?",(sid,target)).fetchone()
        return "🪨 Игрок был слишком хорошим ребёнком." if row is None or not int(row[0]) else ""

    def _gift_wait_text(self,target,wait,explicit=True):
        if wait<0 and self._gift_is_bot(target):
            return f"🎁 {self._user_label(target)} принимает только один подарок от игрока за сезон."
        who="<b>этому игроку</b>" if explicit else f"игроку <b>{self._user_label(target)}</b>"
        return f"🎁 Следующий подарок {who} можно подарить через {self._farm_duration(wait)}."

    def _gift_record_offer(self,db,status,sender,target_id,target_username,code,comment,now,values,*,inline=False,chat_id=0):
        price=gift_price(code,sender["workshop_level"],values)
        currency=_GIFTS[code].currency
        token=secrets.token_hex(16)
        season=self._open_season(db)
        expires=min(int(season["period_end"]),now+int(values["gift_offer_ttl_hours"])*3600)
        db.execute("""INSERT INTO event_gift_offers
            (token,season_id,sender_id,target_id,target_username,code,currency,price,comment,created_at,expires_at,inline,chat_id)
            VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)""",
            (token,status["season_id"],sender["user_id"],target_id,target_username,code,currency,price,
             comment,now,expires,int(inline),chat_id))
        return token,price

    def _gift_create_offer(self,db,status,sender,target_id,target_username,code,comment,now,values):
        token,price=self._gift_record_offer(db,status,sender,target_id,target_username,code,comment,now,values,inline=True)
        text=f"🎁 {self._user_label(sender['user_id'])} хочет вам отдать подарок!"
        if target_id:
            text+=f"\nПолучатель: {self._user_label(target_id)}"
        elif target_username:
            text+=f"\nПолучатель: @{html.escape(target_username)}"
        kb=self._keyboard()
        kb.row(self._button("Подтвердить подарок" if self._gift_is_bot(target_id) else "Получить подарок",
                            callback_data=f"NYGF:{token}",style="success"))
        return token,text,kb,price

    def give_gift(self,uid,target_id,code,comment,chat_id,*,candidates=None,explicit=True):
        """Текстовое дарение без ожидания: выбор кандидата и покупка в одной транзакции."""
        uid,target_id,chat_id=int(uid),int(target_id or 0),int(chat_id)
        if uid<=0 or self._blocked(uid):
            return False,"🎄 Подарок недоступен.",0
        if code not in _GIFTS:
            return False,"🎄 Неизвестный подарок.",0
        with self._database(write=True) as db:
            now=int(self._now());status=self._sync_lifecycle(db,now)
            if status["state"]!="active":
                return False,"🎄 Событие недоступно.",0
            sender=self._gift_sender(db,status,uid,now)
            if sender is None:
                return False,"🎄 Сначала откройте свою Мастерскую.",0
            values,_,_=self._read_coefficients(db)
            if candidates is not None:
                sid=status["season_id"]
                duration=int(values["gift_pair_cooldown_hours"])*3600
                cutoff=now-duration-self._paused_wall_seconds(db,sid,uid,0,now)
                cooling={int(r[0]) for r in db.execute(
                    "SELECT target_id,MAX(accepted_at) FROM event_gift_offers WHERE season_id=? AND sender_id=? AND accepted_at>? GROUP BY target_id",
                    (sid,uid,cutoff)) if int(r[1])+duration+self._paused_wall_seconds(db,sid,uid,int(r[1]),now)>now}
                eligible=None
                if code=="coal":
                    eligible={int(r[0]) for r in db.execute("SELECT user_id FROM event_players WHERE season_id=? AND fanfares>0",(status["season_id"],))}
                pool=[t for t in dict.fromkeys(map(int,candidates)) if t>0 and t!=uid and t not in cooling
                      and not self._gift_is_bot(t) and self._gift_target_available(db,t) and (eligible is None or t in eligible)]
                if not pool:
                    return False,"🎄 Не найден доступный игрок для подарка.",0
                target_id=secrets.choice(pool)
            if uid==target_id:
                return False,"🎄 Нельзя отправить подарок самому себе.",target_id
            if not self._gift_target_available(db,target_id):
                return False,"🎄 Подарок этому пользователю недоступен.",target_id
            if code=="coal":
                error=self._coal_target_error(db,status["season_id"],target_id)
                if error:return False,error,target_id
            wait=self._gift_cooldown(db,status["season_id"],uid,target_id,now,values)
            if wait:
                return False,self._gift_wait_text(target_id,wait,explicit),target_id
            cost=gift_price(code,sender["workshop_level"],values)
            gift=_GIFTS[code]
            if cost>int(sender[gift.currency]):
                emoji="☘️" if gift.currency=="holly" else "🧩"
                return False,f"📝 Недостаточно {'Падуба' if gift.currency=='holly' else 'Деталей'}. Стоимость: {emoji} {self._fmt_short(cost)}.",target_id
            token,_=self._gift_record_offer(db,status,sender,target_id,"",code,str(comment),now,values,chat_id=chat_id)
            row=db.execute("SELECT * FROM event_gift_offers WHERE token=?",(token,)).fetchone()
            ok,text=self._gift_complete(db,status,row,sender,target_id,now,values)
            if not ok:
                db.execute("DELETE FROM event_gift_offers WHERE token=? AND accepted_at IS NULL",(token,))
            return ok,text,target_id

    def gift_catalog(self,uid,target_id,target_username,comment,query=""):
        """Инлайн-каталог: только по карману, одно предложение на вариант."""
        uid,target_id=int(uid),int(target_id)
        target_username=str(target_username or "").casefold()
        if uid<=0 or self._blocked(uid) or target_id==uid:
            return []
        with self._database(write=True) as db:
            now=int(self._now());status=self._sync_lifecycle(db,now)
            if status["state"]!="active" or (target_id and not self._gift_target_available(db,target_id)):
                return []
            sender=self._gift_sender(db,status,uid,now)
            if sender is None:
                return []
            values,_,_=self._read_coefficients(db)
            if self._gift_cooldown(db,status["season_id"],uid,target_id,now,values):
                return []
            low=str(query or "").casefold().replace("ё","е").strip()
            exact,tail=gift_parse(low)
            codes=[low] if low in _GIFTS else [exact] if exact and not tail else list(dict.fromkeys(
                code for alias,code in _GIFT_ALIASES.items() if not low or alias.startswith(low)))
            result=[]
            for code in codes:
                if code=="coal" and target_id and self._coal_target_error(db,status["season_id"],target_id):
                    continue
                g=_GIFTS[code];price=gift_price(code,sender["workshop_level"],values)
                if price>int(sender[g.currency]):
                    continue
                token,text,kb,price=self._gift_create_offer(db,status,sender,target_id,target_username,code,str(comment),now,values)
                emoji="☘️" if g.currency=="holly" else "🧩"
                result.append((token,code,f"{g.emoji} {g.name}",f"{self._fmt_short(price)} {emoji}",text,kb))
            return result

    def remember_chat_instance(self,chat_id,chat_instance):
        """Только подтверждённая Telegram пара: обычный callback в группе."""
        chat_id,chat_instance=int(chat_id),str(chat_instance or "")
        if chat_id>=0 or not chat_instance or len(chat_instance)>128:
            return
        with self._database(write=True) as db:
            if db.execute("SELECT 1 FROM event_chat_instances WHERE chat_instance=?",(chat_instance,)).fetchone():
                return
            if self._sync_lifecycle(db,int(self._now()))["state"]=="active":
                db.execute("INSERT OR IGNORE INTO event_chat_instances(chat_instance,chat_id) VALUES(?,?)",
                           (chat_instance,chat_id))

    def santa_ranking(self,limit=30,chat_id=0,*,include_daily=False):
        """Рейтинг и, по запросу, дневные суммы из одного снимка сезона."""
        limit=max(1,min(30,int(limit)))
        with self._database(write=True) as db:
            now=int(self._now())
            status=self._sync_lifecycle(db,now)
            if status["state"]!="active":
                return None
            where="season_id=? AND accepted_at IS NOT NULL"
            args=[status["season_id"]]
            if chat_id:
                where+=(" AND (chat_id=? OR (chat_id=0 AND chat_instance<>'' AND chat_instance IN "
                        "(SELECT chat_instance FROM event_chat_instances WHERE chat_id=?)) OR "
                        "(chat_id=0 AND chat_instance='' AND sender_id=? AND EXISTS ("
                        "SELECT 1 FROM event_gift_offers source WHERE source.season_id=event_gift_offers.season_id "
                        "AND source.sender_id=event_gift_offers.target_id AND source.target_id=event_gift_offers.sender_id "
                        "AND source.accepted_at=event_gift_offers.accepted_at AND source.gift_id=event_gift_offers.gift_id-1 "
                        "AND source.chat_id=?)))")
                args.extend((int(chat_id),int(chat_id),int(self._bot_id() or 0),int(chat_id)))
            start,end=status["period"]
            day_expr=("CASE WHEN accepted_at>=? AND accepted_at<? AND accepted_at<=? "
                      "THEN strftime('%Y-%m-%d',accepted_at,'unixepoch','localtime') END"
                      if include_daily else "NULL")
            params=[start,end,now,*args] if include_daily else args
            rows=db.execute("WITH gifts AS (SELECT sender_id,target_id,"+day_expr+" AS day FROM event_gift_offers WHERE "+where+
                "), counts AS (SELECT sender_id AS uid,day,1 AS sent,0 AS received FROM gifts UNION ALL "
                "SELECT target_id,day,0,1 FROM gifts) SELECT uid,day,SUM(sent) AS sent,SUM(received) AS received "
                "FROM counts GROUP BY uid,day",params)
            eligibility={};totals={};daily={}
            for row in rows:
                uid=int(row["uid"])
                if uid not in eligibility:
                    eligibility[uid]=uid>0 and not self._gift_is_bot(uid) and not self._blocked(uid)
                if not eligibility[uid]:
                    continue
                sent,received=int(row["sent"]),int(row["received"])
                total=totals.setdefault(uid,[0,0])
                total[0]+=sent;total[1]+=received
                if row["day"] is not None:
                    day=daily.setdefault(row["day"],[0,0])
                    day[0]+=sent;day[1]+=received
            result=sorted(((uid,*counts) for uid,counts in totals.items()),
                          key=lambda r:(-r[1]-r[2],-max(r[1],r[2]),r[0]))[:limit]
            if include_daily:
                return (start,end),result,daily
            return (start,min(now,end)),result

    def accept_gift(self,token,uid,recipient_matches,*,inline=False,chat_id=0,message_id=0,auto_sender=0,chat_instance=""):
        """Единая проверка отложенного дарения, включая старые текстовые предложения."""
        uid,auto_sender=int(uid),int(auto_sender or 0)
        if not re.fullmatch(r"[a-f0-9]{32}",str(token)):
            return False,"Подарок недоступен."
        with self._database(write=True) as db:
            now=int(self._now());status=self._sync_lifecycle(db,now)
            row=db.execute("SELECT * FROM event_gift_offers WHERE token=?",(token,)).fetchone()
            if row is None or status["state"]!="active" or row["season_id"]!=status["season_id"] or now>=row["expires_at"]:
                return False,"Срок получения подарка истёк."
            sender_id=int(row["sender_id"])
            to_bot=bool(auto_sender and self._gift_is_bot(row["target_id"]))
            if to_bot:
                if not inline or auto_sender!=sender_id or self._blocked(auto_sender):
                    return False,"Подарок недоступен."
                uid=int(row["target_id"])
            elif uid<=0 or self._blocked(uid) or self._gift_is_bot(uid) or uid==sender_id or not recipient_matches(row):
                return False,"Получить подарок может только его получатель."
            if bool(row["inline"])!=bool(inline) or (not inline and (not row["message_id"] or row["chat_id"]!=int(chat_id) or row["message_id"]!=int(message_id))):
                return False,"Это не исходное сообщение с подарком."
            if row["accepted_at"] is not None:
                return False,"Подарок уже получен."
            db.execute("INSERT OR IGNORE INTO event_participants(season_id,user_id) VALUES(?,?)",
                       (status["season_id"],sender_id if to_bot else uid))
            if (not self._user_preferences(db,sender_id)[0] or
                    (not to_bot and not self._user_preferences(db,uid)[0])):
                return False,"Дополнение выключено у отправителя или получателя. Попробуйте после включения."
            if self._blocked(sender_id) or not self._gift_target_available(db,uid):
                return False,"Отправитель или получатель больше не может участвовать в дарении."
            values,_,_=self._read_coefficients(db)
            wait=self._gift_cooldown(db,status["season_id"],sender_id,uid,now,values)
            if wait:
                return False,(f"Следующий подарок от этого игрока через {self._farm_duration(wait)}." if not to_bot
                              else self._gift_wait_text(uid,wait))
            code=row["code"]
            if code not in _GIFTS:
                return False,"Этот подарок недоступен."
            sender=self._gift_sender(db,status,sender_id,now)
            if sender is None:
                return False,"Мастерская отправителя недоступна."
            return self._gift_complete(db,status,row,sender,uid,now,values,
                                       inline_chat_id=int(chat_id) if inline else 0,
                                       chat_instance=str(chat_instance or "")[:128] if inline else "")

    def _gift_complete(self,db,status,row,sender,uid,now,values,*,inline_chat_id=0,chat_instance=""):
        """Одна реализация списания, начисления и истории для команды и инлайна."""
        sender_id=int(row["sender_id"]);code=row["code"]
        currency=row["currency"];cost=int(row["price"])
        if gift_price(code,sender["workshop_level"],values)!=cost:
            return False,"Цена подарка изменилась. Отправитель должен создать новое предложение."
        if int(sender[currency])<cost:
            return False,"У отправителя недостаточно средств. Попробуйте позже."
        wait=self._gift_cooldown(db,status["season_id"],sender_id,uid,now,values)
        if wait:
            return False,self._gift_wait_text(uid,wait)
        to_bot=self._gift_is_bot(uid)
        if code=="coal":
            error=self._coal_target_error(db,status["season_id"],uid)
            if error:return False,error
        receiver=({"workshop_level":1,"warehouse_level":1,"warehouse_elves":0,"factory_level":1,"factory_elves":0,
                   "fanfares":0,"gifts_received":0} if to_bot else
                  self._player_row(db,status["season_id"],uid,now,create=True,open_workshop=False))
        if receiver is None:
            return False,"Не удалось найти получателя."
        actual=secrets.choice(_GIFT_RANDOM_POOL) if code=="random" else code
        base=int(values["gift_random_fanfare"]) if code=="random" else _GIFTS[code].fanfare
        fs,fr=gift_fanfares(base,sender,receiver,values)
        coal_pct=None
        if code=="coal":
            coal_pct=security_loss_pct("coal",sender,receiver,values)
            fr=-security_loss_amount("coal",receiver["fanfares"],sender,receiver,values)
        if to_bot:
            fr=0
        res,mat=gift_sale(actual,sender,receiver,values)
        reply_code=None;reply_res=reply_mat=reply_price=0
        if to_bot:
            original=_GIFTS[actual]
            pool=[c for c in _GIFT_RANDOM_POOL if c!=actual and _GIFTS[c].currency==original.currency]
            base_price=gift_price(actual,1,values)
            distance=min(abs(gift_price(c,1,values)-base_price) for c in pool)
            reply_code=secrets.choice([c for c in pool if abs(gift_price(c,1,values)-base_price)==distance])
            reply_price=gift_price(reply_code,1,values)
            reply_res,reply_mat=gift_sale(reply_code,receiver,sender,values)
        if any(x>_SQLITE_INT_MAX for x in (fs+sender["fanfares"],fr+receiver["fanfares"],res,mat,reply_res,reply_mat)):
            return False,"Достигнут предел накоплений."
        if (sender["gifts_sent"]>=_SQLITE_INT_MAX or receiver["gifts_received"]>=_SQLITE_INT_MAX
                or (to_bot and sender["gifts_received"]>=_SQLITE_INT_MAX)):
            return False,"Достигнут предел числа подарков."
        db.execute(f"UPDATE event_players SET {currency}={currency}-?,gifts_sent=gifts_sent+1 WHERE season_id=? AND user_id=?",
                   (cost,status["season_id"],sender_id))
        self._record_spending(db,status["season_id"],**{currency:cost})
        self._apply_fanfares(db,sender,fs,values)
        if not to_bot:
            db.execute("UPDATE event_players SET gifts_received=gifts_received+1 WHERE season_id=? AND user_id=?",
                       (status["season_id"],uid))
            receiver_result=self._apply_fanfares(db,receiver,fr,values)
        gift_id=db.execute("""INSERT INTO event_gifts(season_id,owner_id,sender_id,gift_code,purchase_currency,
            sell_bio_materials,sell_bio_resources,comment,acquired_at,permanent) VALUES(?,?,?,?,?,?,?,?,?,?)""",
            (status["season_id"],uid,sender_id,actual,currency,mat,res,row["comment"],now,int(to_bot))).lastrowid
        origin_chat=int(row["chat_id"] or inline_chat_id)
        scope=str(row["chat_instance"] or chat_instance)
        db.execute("""UPDATE event_gift_offers SET accepted_at=?,target_id=?,actual_code=?,gift_id=?,
                      sender_fanfare=?,recipient_fanfare=?,chat_id=?,chat_instance=? WHERE token=? AND accepted_at IS NULL""",
                   (now,uid,actual,gift_id,fs,fr,origin_chat,scope,row["token"]))
        if reply_code is not None:
            reply_currency=_GIFTS[reply_code].currency
            reply_id=db.execute("""INSERT INTO event_gifts(season_id,owner_id,sender_id,gift_code,purchase_currency,
                sell_bio_materials,sell_bio_resources,comment,acquired_at,permanent) VALUES(?,?,?,?,?,?,?,?,?,0)""",
                (status["season_id"],sender_id,uid,reply_code,reply_currency,reply_mat,reply_res,"",now)).lastrowid
            db.execute("UPDATE event_players SET gifts_received=gifts_received+1 WHERE season_id=? AND user_id=?",
                       (status["season_id"],sender_id))
            db.execute("""INSERT INTO event_gift_offers(token,season_id,sender_id,target_id,code,currency,price,
                created_at,expires_at,inline,accepted_at,actual_code,gift_id,sender_fanfare,recipient_fanfare,
                chat_id,chat_instance)
                VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (secrets.token_hex(16),status["season_id"],uid,sender_id,reply_code,reply_currency,reply_price,
                 now,now+1,0,now,reply_code,reply_id,0,0,origin_chat,scope))

        g=_GIFTS[actual]
        text=(f"🎁 {self._user_label(uid)} {self._gender_pick(uid,'ny_received')} подарок от {self._user_label(sender_id)}!\n"
              f"{g.emoji} <b>{g.name}</b>\n"
              f"Отправитель: +{self._fmt_short(fs)} 🎊\nПолучатель: {'+' if fr>=0 else '−'}{self._fmt_short(abs(fr))} 🎊")
        if coal_pct is not None:
            text+=f"\nРасчётная потеря Фанфар: {_number_text(coal_pct)}%."
            if receiver_result["level"]<int(receiver["workshop_level"]):
                text+=f"\nУровень Мастерской: {receiver['workshop_level']} → {receiver_result['level']}."
        if reply_code is not None:
            reply=_GIFTS[reply_code]
            text+=(f"\n\n🎁 В ответ {self._user_label(uid)} дарит вам подарок!\n{reply.emoji} <b>{reply.name}</b>"
                   "\nЗа ответный подарок Фанфары не начисляются.")
        if row["comment"]:
            comment=str(row["comment"])
            text+="\n\n"+html.escape(comment[:2800])+("…" if len(comment)>2800 else "")
        return True,text

    # ==== ==== КРАМПУС: ПРЕДПРОСМОТР, КРАЖА И ПЕРЕЗАРЯДКА ==== ====
    @staticmethod
    def _krampus_cooldown(db,sid,attacker,target,now,values):
        last=db.execute("SELECT MAX(attempted_at) FROM event_krampus_attacks WHERE season_id=? AND attacker_id=? AND target_id=?",
                        (sid,attacker,target)).fetchone()[0]
        if last is None:
            return 0
        paused=NewYearEvent._paused_wall_seconds(db,sid,attacker,int(last),now)
        return max(0,int(last)+int(values["krampus_cooldown_hours"])*3600+paused-now)

    def _krampus_target(self,db,status,attacker,target,now,values):
        if target==attacker:
            return None,"🧌 Нельзя заказать Крампуса на самого себя."
        if target<=0 or self._gift_is_bot(target) or self._blocked(target) or not self._user_preferences(db,target)[0]:
            return None,"🧌 Этот игрок недоступен."
        player=self._player_row(db,status["season_id"],target,now)
        if player is None or not player["workshop_open"]:
            return None,"🧌 Цель ещё не открыла Мастерскую."
        total=int(player["permanent_elves"])+int(player["hired_elves"])
        level,elves=int(values["krampus_target_level_threshold"]),int(values["krampus_target_elf_threshold"])
        if not total or (int(player["workshop_level"])<=level and total<=elves):
            return None,f"🧌 У цели должны быть Эльфы и уровень Мастерской выше {level} или более {elves} Эльфов."
        wait=self._krampus_cooldown(db,status["season_id"],attacker,target,now,values)
        if wait:
            return None,f"🧌 Повторно натравить Крампуса на {self._user_label(target)} можно через {self._farm_duration(wait)}."
        return player,""

    def _krampus_sender_error(self,sender,values):
        if sender is None:
            return "🎄 Сначала откройте свою Мастерскую."
        level=int(values["krampus_min_attacker_level"])
        if int(sender["workshop_level"])<level:
            return f"🧌 Заказать Крампуса можно с {level}-го уровня Мастерской."
        holly,parts=krampus_price(sender["workshop_level"],values)
        if int(sender["holly"])<holly or int(sender["parts"])<parts:
            return f"📝 Недостаточно средств. Стоимость: {self._fmt_short(holly)} ☘️ + {self._fmt_short(parts)} 🧩."
        return ""

    def krampus_command(self,uid,target,chat_id,*,candidates=None,notify=False,show_balance=True):
        """Только предосмотр: цена и адресат фиксируются, защита проверяется при подтверждении."""
        uid,target,cid=int(uid),int(target or 0),int(chat_id)
        if uid<=0 or self._blocked(uid):return None
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now=int(self._now());status=self._sync_lifecycle(db,now)
                if status["state"]!="active":return None
                sid=status["season_id"]
                values,_,revision=self._read_coefficients(db)
                sender=self._gift_sender(db,status,uid,now)
                error=self._krampus_sender_error(sender,values)
                if error:return error,None,None
                if candidates is not None:
                    eligible={int(r[0]) for r in db.execute("""SELECT user_id FROM event_players WHERE season_id=? AND workshop_open=1
                        AND permanent_elves+hired_elves>0 AND (workshop_level>? OR permanent_elves+hired_elves>?)""",
                        (sid,int(values["krampus_target_level_threshold"]),int(values["krampus_target_elf_threshold"])))}
                    pool=[x for x in dict.fromkeys(map(int,candidates)) if x in eligible and x!=uid and x>0 and not self._blocked(x)]
                    secrets.SystemRandom().shuffle(pool)
                    for choice in pool:
                        defender,error=self._krampus_target(db,status,uid,choice,now,values)
                        if defender is not None:
                            target=choice;break
                    else:
                        return "🧌 Не найден доступный игрок для Крампуса.",None,None
                else:
                    defender,error=self._krampus_target(db,status,uid,target,now,values)
                    if error:return error,None,None
                holly,parts=krampus_price(sender["workshop_level"],values)
                text=(f"🧌 <b>Заказать Крампуса</b>\nЦель: <b>{self._user_label(target)}</b>\n"
                      f"Стоимость: {self._fmt_full(holly)} ☘️ + {self._fmt_full(parts)} 🧩\n"
                      f"Кража: {_number_text(values['krampus_steal_pct'])}% текущих Эльфов.\n"
                      "С.А.Б. может уменьшить или полностью предотвратить кражу. Оплата списывается при подтверждении даже при полной защите.")
                text+=self._upgrade_balance(sender,show_balance=show_balance,preview_cost=holly,preview_parts=parts)
                token=self._quote(sender,"K","krampus",target,holly,revision,parts,(uid,cid,None),units=int(bool(notify)))
                kb=self._keyboard()
                kb.row(self._button("Подтвердить",callback_data=self._economy_cb(uid,sid,"k","K",token),style="success"),
                       self._button("Отмена",callback_data=self._economy_cb(uid,sid,"j","K",token),style="danger"))
                return text,kb,token

    @staticmethod
    def _steal_elves(db,player,count):
        """Случайная выборка без предпочтения комнат и типа Эльфов.
        Группы наёмных содержат отдельные сроки оплаты, поэтому удаляем именно выбранные экземпляры.
        """
        count=int(count)
        total=int(player["permanent_elves"])+int(player["hired_elves"])
        if not 0<=count<=total:raise ValueError("Некорректное количество украденных Эльфов.")
        if not count:return 0,0
        sid,uid=int(player["season_id"]),int(player["user_id"])
        occupied={room:int(player[col+"_elves"]) for room,(col,_,_) in _ROOM_SPECS.items()}
        occupied["0"]=total-sum(occupied.values())
        hires=list(db.execute("SELECT id,room,amount FROM event_hired_elves WHERE season_id=? AND user_id=? ORDER BY id",(sid,uid)))
        hired_by_room=dict.fromkeys(occupied,0)
        groups=[]
        for row in hires:
            room,amount=row["room"],int(row["amount"])
            if room not in hired_by_room or amount<=0:raise RuntimeError("Нарушен учёт наёмных Эльфов.")
            hired_by_room[room]+=amount
            groups.append((room,int(row["id"]),amount))
        if sum(hired_by_room.values())!=int(player["hired_elves"]):raise RuntimeError("Нарушен учёт наёмных Эльфов.")
        for room,n in occupied.items():
            permanent=n-hired_by_room[room]
            if permanent<0:raise RuntimeError("Нарушен учёт распределения Эльфов.")
            if permanent:groups.append((room,None,permanent))
        if sum(g[2] for g in groups)!=total:raise RuntimeError("Нарушен учёт Эльфов.")
        rng=secrets.SystemRandom()
        complement=count>total-count
        sample_size=min(count,total-count)
        if sample_size<=100000 and total<=_SQLITE_INT_MAX:
            chosen=sorted(rng.sample(range(total),sample_size))
            prev=end=0; losses=[]
            for room,row_id,n in groups:
                end+=n
                i=bisect_left(chosen,end,prev)
                selected=i-prev;prev=i
                losses.append(n-selected if complement else selected)
        else:
            rng.shuffle(groups)
            offset=rng.randrange(total);end=prev=0;losses=[]
            for room,row_id,n in groups:
                end+=n
                quota=(end*count+offset)//total
                losses.append(quota-prev);prev=quota
        lost_rooms=dict.fromkeys(occupied,0);permanent_lost=hired_lost=0
        for (room,row_id,n),lost in zip(groups,losses):
            if not lost:continue
            lost_rooms[room]+=lost
            if row_id is None:permanent_lost+=lost
            else:hired_lost+=lost
        if permanent_lost+hired_lost!=count or int(player["lost_permanent_elves"])>_SQLITE_INT_MAX-permanent_lost:
            raise OverflowError("Достигнут предел учёта украденных Эльфов.")
        for (_,row_id,n),lost in zip(groups,losses):
            if row_id is not None and lost:
                if lost==n:db.execute("DELETE FROM event_hired_elves WHERE id=?",(row_id,))
                else:db.execute("UPDATE event_hired_elves SET amount=amount-? WHERE id=?",(lost,row_id))
        after={room:n-lost_rooms[room] for room,n in occupied.items()}

        progress=0 if lost_rooms["F"] and after["F"]>0 else int(player["factory_progress"])
        db.execute("""UPDATE event_players SET permanent_elves=permanent_elves-?,hired_elves=hired_elves-?,
            lost_permanent_elves=lost_permanent_elves+?,factory_elves=?,warehouse_elves=?,sab_elves=?,factory_progress=?
            WHERE season_id=? AND user_id=?""",
            (permanent_lost,hired_lost,permanent_lost,after["F"],after["W"],after["S"],progress,sid,uid))
        return permanent_lost,hired_lost

    def krampus_callback(self,data,actor_id,chat_id,message_id,*,show_balance=True):
        """Подтверждение/отмена штатного предосмотра; результат и адресат уведомления."""
        uid,cid=int(actor_id),int(chat_id)
        if cid==0 or uid<=0 or self._blocked(uid):return None,0
        match=re.fullmatch(r"NYEC:([1-9][0-9]{0,18}):([1-9][0-9]{0,18}):([kj]):K:([0-9a-f]{12})",str(data or ""))
        if not match or int(match[1])!=uid or int(match[2])>_SQLITE_INT_MAX:return None,0
        sid,action,token=int(match[2]),match[3],match[4]
        ident=(uid,cid,int(message_id))
        with self._db_lock:
            self._recover_event_operations()
            req=self._workshop_requests.get(ident)
            if req is None or req[:4]!=(token,sid,"K","krampus"):
                return ("",None,"Предосмотр устарел."),0
            self._workshop_requests.pop(ident,None)
            if req[-1]<=time.monotonic():return ("",None,"Предосмотр устарел."),0
            if action=="j":return ("Заказ Крампуса отменён.",None,""),0
            with self._database(write=True) as db:
                now=int(self._now());status=self._sync_lifecycle(db,now)
                if status["state"]!="active" or status["season_id"]!=sid:return ("Событие недоступно.",None,""),0
                values,_,revision=self._read_coefficients(db)
                _,_,_,_,target,holly,old_rev,parts,notify,_=req
                sender=self._gift_sender(db,status,uid,now)
                error=self._krampus_sender_error(sender,values)
                if error:return (error,None,""),0
                if revision!=old_rev or (holly,parts)!=krampus_price(sender["workshop_level"],values):
                    return ("Условия изменились. Откройте предосмотр заново.",None,""),0
                defender,error=self._krampus_target(db,status,uid,target,now,values)
                if error:return (error,None,""),0
                total=int(defender["permanent_elves"])+int(defender["hired_elves"])
                count=security_loss_amount("krampus",total,sender,defender,values)
                permanent,hired=self._steal_elves(db,defender,count)
                db.execute("UPDATE event_players SET holly=holly-?,parts=parts-? WHERE season_id=? AND user_id=?",(holly,parts,sid,uid))
                db.execute("""INSERT INTO event_krampus_attacks(season_id,attacker_id,target_id,attempted_at,holly_cost,parts_cost,permanent_stolen,hired_stolen)
                    VALUES(?,?,?,?,?,?,?,?)""",(sid,uid,target,now,holly,parts,permanent,hired))
                self._record_spending(db,sid,holly=holly,parts=parts)
                actor,owner=self._user_label(uid),self._user_label(target)
                text=f"🧌 Крампус отправлен к {owner} по заказу {actor}!"
                if count:
                    text+=(f"\nУкрадено: {self._fmt_full(count)} {self._plural(count,'Эльф','Эльфа','Эльфов')}."
                           f"\nПостоянных: {self._fmt_full(permanent)}\nНаёмных: {self._fmt_full(hired)}")
                else:
                    text+="\n📡 Ни один Эльф не украден."
                text+=f"\nПотрачено: {self._fmt_full(holly)} ☘️ + {self._fmt_full(parts)} 🧩"
                return (text,None,""),target if cid>0 or notify else 0

    def _room_panel(self, player, values, room, *, viewer=None, show_balance=True, enabled=True):
        col, emoji, label = _ROOM_SPECS[room]
        uid, sid = player["user_id"], player["season_id"]
        level = int(player[col+"_level"])
        price, parts_price = self._room_price(room, level, 1, values)
        occupied, limits, free = self._elf_distribution(player, values)
        text = [self._workshop_title(player), f"{emoji} {label}: {level} ур.",
                f"Назначено в комнату: {occupied[room]}/{limits[room]} {self._plural(limits[room],'Эльф','Эльфа','Эльфов')}",
                "", "<i>ОСНОВНАЯ ИНФОРМАЦИЯ:</i>"]
        if room == "F":
            hours, parts, _ = factory_metrics(level, values)
            text.extend((f"Цикл производства: {_number_text(hours.quantize(Decimal('0.01')))} ч",
                         f"Выработка одного Эльфа: {parts} 🧩"))
            workers=int(player["factory_elves"])
            limit=warehouse_metrics(player["warehouse_level"],values)[0]
            remaining=max(0,self._factory_seconds(level,values)-int(player["factory_progress"]))
            if not workers:
                text.append("Производство: остановлено (нет Эльфов)")
            elif int(player["parts"])>=limit:
                text.append("Производство: приостановлено (Склад заполнен)")
            else:
                text.append(f"Производство: +{parts*workers} 🧩 через {self._farm_duration(remaining)}" if enabled else
                            f"Производство приостановлено, осталось {self._farm_duration(remaining)}")
        elif room == "W":
            parts, bonus, _ = warehouse_metrics(level, values)
            text.extend((f"Лимит Деталей: {parts}",
                         f"Базовый бонус Фанфар: +{_number_text(bonus)}%",
                         f"Действующий бонус Фанфар: +{_number_text((_gift_room_factor(player,'warehouse',values['warehouse_fanfare_pct_per_level'],values['gift_warehouse_elf_pct'])-1)*100)}%"))
        else:
            text.extend(("Служба арктической безопасности",
                         f"Базовая потеря от Угля: {_number_text(values['coal_loss_pct'])}% 🎊 (минимум {_number_text(values['coal_min_loss_pct'])}%)",
                         f"Базовая кража Крампуса: {_number_text(values['krampus_steal_pct'])}% Эльфов",
                         f"За уровень превосходства С.А.Б.: Уголь −{_number_text(values['coal_sab_level_pp'])}, Крампус −{_number_text(values['krampus_sab_level_pp'])} п.п.",
                         f"За назначенного Эльфа: Уголь −{_number_text(values['coal_sab_elf_pp'])}, Крампус −{_number_text(values['krampus_sab_elf_pp'])} п.п."))
            if not occupied["S"]:
                text.append("Защита не действует (нет Эльфов)")
            else:
                equal={"sab_level":level}
                text.append(f"При равных уровнях: Уголь {_number_text(security_loss_pct('coal',equal,player,values))}%, Крампус {_number_text(security_loss_pct('krampus',equal,player,values))}%")
        kb = self._keyboard()
        if viewer is not None and int(viewer)!=uid:
            kb.row(*[self._icon_button(e,callback_data=self._workshop_cb(viewer,sid,"w",c+str(uid)),style="primary")
                     for c,(_,e,_) in _ROOM_SPECS.items()])
            if show_balance:
                kb.row(self._button("Открыть баланс",callback_data=self._workshop_cb(viewer,sid,"b",str(uid))))
            kb.row(self._button("Вернуться в Мастерскую",callback_data=self._workshop_cb(viewer,sid,"f",str(uid)),style="primary"))
            return "\n".join(text),kb
        if not enabled:
            kb.row(self._button("Вернуться в Мастерскую",callback_data=self._workshop_cb(uid,sid,"d"),style="primary"))
            return "\n".join(text),kb
        kb.row(self._lead_button("🧝", f"Свободных Эльфов {self._fmt_amount(free)}", callback_data=self._workshop_cb(uid,sid,"n",room)))
        kb.row(self._button("Назначить Эльфа", callback_data=self._workshop_cb(uid,sid,"e",room), style="success"),
               self._button("Назначить Эльфов", callback_data=self._workshop_cb(uid,sid,"m",room), style="success"))
        kb.row(self._lead_button("♻️","Сбросить комнату", callback_data=self._workshop_cb(uid,sid,"r",room), style="danger"))

        cost_text=self._fmt_amount(price)
        if parts_price:
            cost_text+=f" + {self._fmt_amount(parts_price)} 🧩"
        kb.row(self._lead_button("☘️",f"{cost_text} | Улучшить на 1 ур",callback_data=self._workshop_cb(uid,sid,"h",room)))
        kb.row(self._button("Вернуться в Мастерскую", callback_data=self._workshop_cb(uid,sid,"d"), style="primary"))
        return "\n".join(text), kb

    # ==== ==== ПРЕДПРОСМОТР И УЛУЧШЕНИЯ КОМНАТ ==== ====
    def _upgrade_balance(self, player, *, show_balance, preview_cost=None, spent_sp_from=None,
                         exchange=None, bio_balance=None, preview_parts=0):
        if not show_balance:
            return ""
        holly, parts = int(player["holly"]),int(player["parts"])
        sp = self._skill_points(player["user_id"])
        preview = preview_cost is not None or exchange is not None or preview_parts != 0
        after_h = holly-int(preview_cost or 0)
        after_p = parts-int(preview_parts)
        if exchange is not None:
            after_h += exchange.get("holly",0)
            after_p += exchange.get("parts",0)
        items=[]
        if bio_balance is not None:
            before_b,after_b = bio_balance
            amount = f"{self._fmt_short(before_b)} → {self._fmt_short(after_b)}" if preview else self._fmt_short(after_b)
            items.append(f"💊 {amount} {self._plural(abs(after_b),'био-материал','био-материала','био-материалов')}")
        for emoji, value, after, forms in (
            ("☘️",holly,after_h,("падуб","падуба","падубов")),
            ("🧩",parts,after_p,("деталь","детали","деталей")),
        ):
            amount = f"{self._fmt_short(value)} → {self._fmt_short(after)}" if preview else self._fmt_short(value)
            items.append(f"{emoji} {amount} {self._plural(abs(after if preview else value),*forms)}")
        if spent_sp_from is not None:
            items.append(f"🔹 {self._fmt_short(spent_sp_from)} → {self._fmt_short(sp)} {self._plural(sp,'очко навыка','очка навыка','очков навыков')}")
        elif sp:
            items.append(f"🔹 {self._fmt_short(sp)} {self._plural(sp,'очко навыка','очка навыка','очков навыков')}")
        return "\n<blockquote expandable>💰 "+("Ваш баланс:" if preview else "У вас осталось:")+"\n"+"\n".join(items)+"</blockquote>"

    @staticmethod
    def _room_price(room, level, steps, values):
        if steps <= 1000:
            holly=sum(room_upgrade_cost(level+n,values) for n in range(steps))
            parts=sum(room_upgrade_cost(level+n,values,parts=True) for n in range(steps)) if room=="F" else 0
            return holly,parts
        end=level+steps
        linear,quad=values["room_cost_linear"],values["room_cost_quad"]
        base=values["room_cost_base"]
        holly=_quadratic_cost_prefix(end-1,base,linear,quad)-_quadratic_cost_prefix(level-1,base,linear,quad)
        parts=0
        if room=="F":
            base=values["factory_upgrade_parts_base"]
            parts=(_quadratic_cost_prefix(end-2,base,linear,quad)
                   -_quadratic_cost_prefix(level-2,base,linear,quad)
                   +(int(base) if level==1 else 0))
        return holly,parts

    def _upgrade_delta_lines(self, room, before, after, values):
        col=_ROOM_SPECS[room][0]
        lines=[]
        def add(label,a,b,unit=""):
            if a!=b:
                lines.append(f"{label}: {a} → {b}{unit}")
        add("🧝 Лимит Эльфов",room_elf_limit(col,before,values),room_elf_limit(col,after,values))
        if room=="F":
            h1,p1,_=factory_metrics(before,values);h2,p2,_=factory_metrics(after,values)
            add("⏱️ Цикл производства",_number_text(h1.quantize(Decimal("0.01"))),_number_text(h2.quantize(Decimal("0.01")))," ч")
            add("🧩 Выработка одного Эльфа",p1,p2)
        elif room=="W":
            p1,b1,_=warehouse_metrics(before,values);p2,b2,_=warehouse_metrics(after,values)
            add("🧩 Лимит Деталей",p1,p2)
            add("🎊 Базовый бонус Фанфар",_number_text(b1),_number_text(b2),"%")
        return ("\n".join(lines)+"\n") if lines else ""

    def _quote(self, player, room, method, level, price, revision, steps, ident, units=0):
        uid,cid,mid=ident
        token=secrets.token_hex(6)
        stamp=time.monotonic()
        for key in [k for k,v in self._workshop_requests.items() if v[-1]<=stamp]:
            self._workshop_requests.pop(key,None)
        if len(self._workshop_requests)>=512:
            self._workshop_requests.pop(next(iter(self._workshop_requests)),None)
        key=(uid,cid,token) if mid is None else ident
        self._workshop_requests[key]=(token,player["season_id"],room,method,level,price,revision,steps,units,stamp+_WORKSHOP_CONFIRM_TTL)
        return token

    def bind_workshop_preview(self, uid, chat_id, actual_chat_id, message_id, token):
        """Привязываем текстовый предосмотр к отправленному сообщению; допустим штатный fallback в ЛС."""
        uid,chat_id,actual_chat_id,message_id=map(int,(uid,chat_id,actual_chat_id,message_id))
        with self._db_lock:
            pending=self._workshop_requests.pop((uid,chat_id,token),None)
            if pending and actual_chat_id in (chat_id,uid) and message_id>0 and pending[-1]>time.monotonic():
                self._workshop_requests[(uid,actual_chat_id,message_id)]=pending

    def _upgrade_keyboard(self, player, room, steps, *, confirm=None, preview=True,
                          show_balance=True, exchange=False, cancel=False, shortage=False):
        uid,sid=player["user_id"],player["season_id"]
        cb=lambda a,t="":self._workshop_cb(uid,sid,a,room,t)
        kb=self._keyboard()
        if confirm:
            kb.row(self._button("Подтвердить обмен" if exchange else "Подтвердить улучшение",
                                callback_data=cb("c",confirm),style="success"))
        if not exchange and not shortage:
            if not preview:
                kb.row(self._button("Улучшить",callback_data=cb(f"p{steps}"),style="primary"))
            kb.row(*[self._button(f"× {n}",callback_data=cb(f"p{n}")) for n in (1,2,3)])
        sp=self._skill_points(uid)
        if not exchange and sp>0 and self._skill_operation is not None:
            kb.row(self._lead_button("🔹","Использовать 1" if shortage else f"Использовать очко навыка из {self._fmt_short(sp)}",
                                    callback_data=cb("s"),style="primary"))
        if confirm and cancel:
            kb.row(self._button("Отмена",callback_data=cb("x",confirm)))
        kb.row(self._button("Вернуться в комнату",callback_data=cb("v"),style="primary"))
        return kb

    def _upgrade_preview(self, player, room, steps, method, values, revision, ident, show_balance):
        col,emoji,label=_ROOM_SPECS[room]
        level=int(player[col+"_level"])
        steps=1 if method=="s" else steps
        final=level+steps
        token=None
        text=(f"{emoji} Улучшение "+{"F":"Цеха","W":"Склада","S":"С.А.Б."}[room]+f" на {steps} ур ({final})\n"+
              self._upgrade_delta_lines(room,level,final,values))
        if method=="h":
            payment=self._room_payment(player,room,steps,values)
            text+=f"🏷️ Цена: ☘️ <b>{self._fmt_full(payment.holly)}</b> ({self._fmt_short(payment.holly)})"
            if payment.parts:
                text+=f" + 🧩 <b>{self._fmt_full(payment.parts)}</b> ({self._fmt_short(payment.parts)})"
            exchange=None
            if payment.exchange_units:
                text+=f"\nАвтоматический обмен: 🧩 {self._fmt_full(payment.exchange_parts)} → ☘️ {self._fmt_full(payment.exchange_holly)}"
                exchange={"parts":-payment.exchange_parts,"holly":payment.exchange_holly}
            text+=self._upgrade_balance(player,show_balance=show_balance,preview_cost=payment.holly,
                                        preview_parts=payment.parts,exchange=exchange)
            if payment.error:
                text+="\n"+self._upgrade_error(player,payment.error)
                if payment.error=="cap":
                    text+=" Улучшение за Падуб недоступно."
            else:
                token=self._quote(player,room,method,level,payment.holly,revision,steps,ident,units=payment.exchange_units)
                if not payment.exchange_units:
                    alias={"F":"цех","W":"склад","S":"саб"}[room]
                    text+=f'\n💬 Чтобы подтвердить улучшение, введите команду "<code>Био ++{alias} {steps}</code>"'
        else:
            text+="🏷️ Цена: 🔹 1 очко навыка"
            text+=self._upgrade_balance(player,show_balance=show_balance,preview_cost=0)
            if self._skill_operation is not None and self._skill_points(player["user_id"])>0 and final<=_SQLITE_INT_MAX:
                token=self._quote(player,room,method,level,1,revision,steps,ident)
            else:
                text+="\n📝 У вас нет очков навыка или достигнут технический предел."
        kb=self._upgrade_keyboard(player,room,steps,confirm=token,show_balance=show_balance,cancel=bool(token))

        if method=="h" and payment.error=="holly" and self._exchange_offer(player,steps,room,values)[0]>0:
            kb.row(self._button("Обмен",callback_data=self._workshop_cb(player["user_id"],player["season_id"],f"q{steps}",room),style="primary"))
        return text,kb,token

    def _exchange_offer(self, player, steps, room, values, *, prices=None, combined=False):
        col=_ROOM_SPECS[room][0]
        level=int(player[col+"_level"])
        if level+steps>min(int(player["workshop_level"]),_SQLITE_INT_MAX):
            return 0,0,0
        price,parts_price=prices if prices is not None else self._room_price(room,level,steps,values)
        shortage=max(0,price-int(player["holly"]))

        available=max(0,int(player["parts"])-parts_price)
        take,give=int(values["exchange_parts_in"]),int(values["exchange_holly_out"])
        units=min(available//take,(shortage+give-1)//give)

        if not combined:
            units=min(units,(_SQLITE_INT_MAX-int(player["holly"]))//give)
        return units,units*take,units*give

    def _room_payment(self, player, room, steps, values):
        """Одна калькуляция для предосмотра, ++комнаты и подтверждения."""
        level=int(player[_ROOM_SPECS[room][0]+"_level"])
        price,parts_price=self._room_price(room,level,steps,values)
        if level+steps>_SQLITE_INT_MAX:
            return _RoomPayment(price,parts_price,error="technical")
        if level+steps>int(player["workshop_level"]):
            return _RoomPayment(price,parts_price,error="cap")
        if int(player["parts"])<parts_price:
            return _RoomPayment(price,parts_price,error="parts")
        if int(player["holly"])>=price:
            return _RoomPayment(price,parts_price)
        units,cost,gain=self._exchange_offer(player,steps,room,values,prices=(price,parts_price),combined=True)
        if units and int(player["holly"])+gain>=price:
            return _RoomPayment(price,parts_price,units,cost,gain)
        return _RoomPayment(price,parts_price,error="holly")

    @staticmethod
    def _upgrade_error(player, reason):
        if reason=="cap":
            return f"📝 Достигнут предел Мастерской ({int(player['workshop_level'])} ур)."
        if reason=="technical":
            return "📝 Достигнут технический предел уровня комнаты."
        if reason=="parts":
            return "📝 У вас нет столько Деталей для улучшения Цеха."
        return "📝 У вас нет столько Падуба."

    def _upgrade_shortage(self, player, room, steps, values, show_balance, *, reason="holly"):
        uid,sid=player["user_id"],player["season_id"]
        sp=self._skill_points(uid)
        text=self._upgrade_error(player,reason)
        if sp>0:
            text+=f"\nОднако, на вашем счету имеется 🔹 {self._fmt_short(sp)} {self._plural(sp,'очко навыка','очка навыка','очков навыков')}. Хотите использовать?"
        kb=self._keyboard()
        buttons=[]
        if sp>0 and self._skill_operation is not None:
            buttons.append(self._lead_button("🔹","Использовать 1",callback_data=self._workshop_cb(uid,sid,"s",room),style="primary"))
        if reason=="holly" and self._exchange_offer(player,steps,room,values)[0]>0:
            buttons.append(self._button("Обмен",callback_data=self._workshop_cb(uid,sid,f"q{steps}",room),style="primary"))
        if show_balance:
            buttons.append(self._button("Баланс",callback_data=self._workshop_cb(uid,sid,"b",str(uid)),style="primary"))
        if buttons:kb.row(*buttons)
        kb.row(self._button("Вернуться к улучшению",callback_data=self._workshop_cb(uid,sid,f"p{steps}",room)))
        kb.row(self._button("Вернуться в комнату",callback_data=self._workshop_cb(uid,sid,"v",room),style="primary"))
        return text,kb

    def _upgrade_receipt(self, player, room, before, steps, values, show_balance, *, payment=None, spent_sp_from=None):
        label={"F":"Цеха","W":"Склада","S":"С.А.Б."}[room]
        final=before+steps
        text=f"✅ Улучшение {label} выполнено на {steps} ур ({final})\n"
        text+=self._upgrade_delta_lines(room,before,final,values)
        if spent_sp_from is not None:
            text+="🔹 Потрачено 1 очко навыка"
        else:
            text+=f"🧾 Потрачено ☘️ {self._fmt_short(payment.holly)}"
            if payment.parts:
                text+=f" + 🧩 {self._fmt_short(payment.parts)}"
            if payment.exchange_units:
                text+=f"\nАвтоматический обмен: 🧩 {self._fmt_full(payment.exchange_parts)} → ☘️ {self._fmt_full(payment.exchange_holly)}"
        text+=self._upgrade_balance(player,show_balance=show_balance,spent_sp_from=spent_sp_from)
        if spent_sp_from is None:
            text+="\nДополнительно:"
        return text,self._upgrade_keyboard(player,room,steps,preview=False,show_balance=show_balance)

    def _buy_room(self, db, player, room, steps, values, show_balance, payment):
        col=_ROOM_SPECS[room][0]; before=int(player[col+"_level"])
        if payment.error:
            return self._upgrade_shortage(player,room,steps,values,show_balance,reason=payment.error)
        sid,uid=player["season_id"],player["user_id"]
        new_holly=int(player["holly"])+payment.exchange_holly-payment.holly
        new_parts=int(player["parts"])-payment.parts-payment.exchange_parts
        if not (0<=new_holly<=_SQLITE_INT_MAX and 0<=new_parts<=_SQLITE_INT_MAX):
            raise ValueError("Условия улучшения изменились.")
        if room=="F":
            self._rebase_factory(db,player,before+steps,values,values)

        db.execute(f"UPDATE event_players SET {col}_level={col}_level+?, holly=?, parts=? WHERE season_id=? AND user_id=?",
                   (steps,new_holly,new_parts,sid,uid))
        self._record_spending(db,sid,holly=payment.holly,parts=payment.parts+payment.exchange_parts)
        player=self._player_row(db,sid,uid,int(self._now()))
        return self._upgrade_receipt(player,room,before,steps,values,show_balance,payment=payment)

    def _exchange_preview(self, player, room, steps, values, revision, ident, show_balance):
        payment=self._room_payment(player,room,steps,values)
        units,cost,gain=self._exchange_offer(player,steps,room,values)
        if not units:
            text,kb=self._upgrade_shortage(player,room,steps,values,show_balance,reason=payment.error or "holly")
            return text,kb,"Обмен сейчас недоступен."
        col=_ROOM_SPECS[room][0]
        token=self._quote(player,room,"exchange",int(player[col+"_level"]),cost,revision,steps,ident,units=units)
        text=self._format_exchange(player,"H",cost,gain,show_balance=show_balance)
        return text,self._upgrade_keyboard(player,room,steps,confirm=token,exchange=True,cancel=True), ""

    def workshop_upgrade_command(self, uid, room, steps, buy, chat_id, *, show_balance=True):
        """Единый расчёт для +комната и ++комната, без создания основной лаборатории."""
        uid,steps,chat_id=int(uid),int(steps),int(chat_id)
        if room not in _ROOM_SPECS or steps not in (1,2,3) or uid<=0 or self._blocked(uid):
            return None
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now=int(self._now());status=self._sync_lifecycle(db,now)
                if status["state"]!="active":
                    return None
                player=self._player_row(db,status["season_id"],uid,now,create=True)
                if player is None:
                    return None
                values,_,revision=self._read_coefficients(db)
                if buy:
                    payment=self._room_payment(player,room,steps,values)
                    if not payment.exchange_units:
                        text,kb=self._buy_room(db,player,room,steps,values,show_balance,payment)
                        return text,kb,None
                return self._upgrade_preview(player,room,steps,"h",values,revision,(uid,chat_id,None),show_balance)

    # ==== ==== ФЕРМА И ОБМЕН ==== ====
    @staticmethod
    def _economy_cb(uid,sid,action,kind="0",token=""):
        data=f"NYEC:{int(uid)}:{int(sid)}:{action}:{kind}"+(":"+token if token else "")
        if len(data.encode("utf-8"))>64:
            raise ValueError("Превышен лимит callback_data.")
        return data

    def _farm_left(self,db,player,values,now):
        if player is None or player["farm_last_active_at"] is None:
            return 0
        season=self._open_season(db)
        active_now=now-int(season["paused_seconds"])
        return max(0,int(player["farm_last_active_at"])+int(values["farm_cooldown_hours"])*3600-active_now)

    def _farm_duration(self,seconds):
        h,rest=divmod(max(0,int(seconds)),3600)
        m,s=divmod(rest,60)
        fields=[f"{n} {self._plural(n,*forms)}" for n,forms in (
            (h,("час","часа","часов")),(m,("минута","минуты","минут")),(s,("секунда","секунды","секунд"))
        ) if n]
        return " ".join(fields) or "0 секунд"

    def farm_button(self,uid):
        """Кнопка в общем Балансе, без открытия Мастерской/создания кошелька."""
        uid=int(uid)
        if uid<=0 or self._blocked(uid):
            return None
        with self._database(write=True) as db:
            now=int(self._now());status=self._sync_lifecycle(db,now)
            if status["state"]!="active" or not self._user_preferences(db,uid)[0]:
                return None
            sid=status["season_id"]
            player=self._player_row(db,sid,uid,now)
            values,_,_=self._read_coefficients(db)
            if self._farm_left(db,player,values,now)>0:
                return None
            return self._lead_button("🌱","Ферма",callback_data=self._economy_cb(uid,sid,"g"))

    def _economy_keyboard(self,player,show_balance,*,kind=None,token=None,repeat=None):
        uid,sid=player["user_id"],player["season_id"]
        kb=self._keyboard()
        if token:
            title="Подтвердить наём" if kind=="E" else "Подтвердить возвращение" if kind=="T" else "Подтвердить обмен"
            kb.row(self._button(title,callback_data=self._economy_cb(uid,sid,"c",kind,token),style="success"),
                   self._button("Отмена",callback_data=self._economy_cb(uid,sid,"x",kind,token)))
        if repeat is not None:
            amount = int(repeat)
            encoded = ""
            while amount:
                amount, digit = divmod(amount, 36)
                encoded = "0123456789abcdefghijklmnopqrstuvwxyz"[digit] + encoded
            callback = self._economy_cb(uid,sid,"r",kind,encoded)
            kb.row(self._lead_button("💳","Повторить покупку",callback_data=callback)
                   if kind == "B" else self._button("Повторить обмен",callback_data=callback))
        if show_balance:
            kb.row(self._button("Баланс",callback_data=self._workshop_cb(uid,sid,"b",str(uid)),style="primary"))
        return kb if token or show_balance or repeat is not None else None

    def farm_command(self,uid,*,show_balance=True,expected_sid=None):
        """Один розыгрыш в транзакции кошелька. Мастерская и Лаборатория не открываются."""
        uid=int(uid)
        if uid<=0 or self._blocked(uid):
            return None
        with self._database(write=True) as db:
            now=int(self._now());status=self._sync_lifecycle(db,now)
            sid=status["season_id"]
            if status["state"]!="active" or (expected_sid is not None and sid!=expected_sid):
                return None
            player=self._player_row(db,sid,uid,now,create=True,open_workshop=False)
            if player is None:
                return None
            values,_,_=self._read_coefficients(db)
            left=self._farm_left(db,player,values,now)
            kb=self._economy_keyboard(player,show_balance)
            if left:
                return "❌ <b>НЕУДАЧА!</b> Не удалось собрать урожай.\n\nДо следующей попытки осталось "+self._farm_duration(left),kb
            weights=farm_weights(values)
            reward=secrets.SystemRandom().choices(range(1,len(weights)+1),weights=weights,k=1)[0]
            if int(player["holly"])>_SQLITE_INT_MAX-reward:
                return "❌ <b>НЕУДАЧА!</b> Не удалось собрать урожай.\n\nДостигнут технический предел Падуба.",kb
            active_now=now-int(self._open_season(db)["paused_seconds"])
            db.execute("UPDATE event_players SET holly=holly+?,farm_last_active_at=? WHERE season_id=? AND user_id=?",
                       (reward,active_now,sid,uid))
            duration=self._farm_duration(int(values["farm_cooldown_hours"])*3600)
            return f"⭕ <b>УСПЕХ!</b> Собрано +{reward} ☘️\n\nСледующая попытка через {duration}.",kb

    @staticmethod
    def _exchange_resources(kind):
        return {
            "B":("био-материалы","💊","Падуб","☘️"),
            "H":("Детали","🧩","Падуб","☘️"),
            "P":("Падуб","☘️","Детали","🧩"),
        }[kind]

    def _exchange_terms(self,player,kind,amount,values):
        """Целевой объём. Цена, объём, сообщение ошибки, био-материалы на счёте."""
        if kind not in ("B","H","P") or not 1<=amount<=_SQLITE_INT_MAX:
            return 0,0,"Некорректное количество для обмена.",None
        uid=int(player["user_id"])
        bio=None
        if kind=="B":
            synth,bio=self._lab_exchange_info(uid)
            bio=max(0,int(bio))
            cost=exchange_bio_cost(synth,values)*amount
            have=bio
        else:
            take,give=(
                (int(values["exchange_parts_in"]),int(values["exchange_holly_out"])) if kind=="H" else
                (int(values["exchange_holly_in"]),int(values["exchange_parts_out"]))
            )
            if amount%give:
                label=self._exchange_resources(kind)[2]
                return 0,0,f"Обмен возможен целыми порциями: {give} ({label}). Укажите число, кратное {give}.",None
            cost=amount//give*take
            have=int(player["parts" if kind=="H" else "holly"])
        if cost>_SQLITE_INT_MAX:
            return 0,0,"Сумма превышает технический предел.",bio
        error=""
        if kind=="B" and self._bio_operation is None:
            error="Обмен био-материалов сейчас недоступен."
        elif kind=="P":
            limit=min(_SQLITE_INT_MAX,warehouse_metrics(int(player["warehouse_level"]),values)[0])
            if int(player["parts"])+amount>limit:
                error=f"📝 Недостаточно места для Деталей. Лимит Склада: {self._fmt_full(limit)}."
        elif int(player["holly"])+amount>_SQLITE_INT_MAX:
            error="Достигнут технический предел Падуба."
        if not error and have<cost:
            error={"B":"📝 У вас нет столько био-материалов.","H":"📝 У вас нет столько Деталей.",
                   "P":"📝 У вас нет столько Падуба."}[kind]
        return cost,amount,error,bio

    def _format_exchange(self,player,kind,cost,gain,*,show_balance,receipt=False,bio=None):
        src,src_emoji,dst,dst_emoji=self._exchange_resources(kind)
        if receipt:
            text=f"✅ Обмен выполнен.\n🧾 Отдано: {src_emoji} {self._fmt_full(cost)}\nПолучено: {dst_emoji} {self._fmt_full(gain)}"
            return text+self._upgrade_balance(player,show_balance=show_balance,
                                              bio_balance=(bio,bio) if bio is not None else None)
        title={"B":"Обмен био-материалов на Падуб","H":"Обмен Деталей на Падуб","P":"Обмен Падуба на Детали"}[kind]
        text=f"{title}\n🧾 Отдать: {src_emoji} {self._fmt_full(cost)}\nПолучить: {dst_emoji} {self._fmt_full(gain)}"
        delta={"holly":gain} if kind=="B" else {"parts":-cost,"holly":gain} if kind=="H" else {"holly":-cost,"parts":gain}
        return text+self._upgrade_balance(player,show_balance=show_balance,exchange=delta,
                                          bio_balance=(bio,bio-cost) if bio is not None else None)

    def _transfer_seasonal(self,db,player,kind,cost,gain):
        src,dst={"H":("parts","holly"),"P":("holly","parts")}[kind]
        if cost<=0 or gain<=0 or int(player[src])<cost or int(player[dst])>_SQLITE_INT_MAX-gain:
            raise ValueError("Сумма обмена изменена.")
        sid,uid=player["season_id"],player["user_id"]
        db.execute(f"UPDATE event_players SET {src}={src}-?,{dst}={dst}+? WHERE season_id=? AND user_id=?",
                   (cost,gain,sid,uid))
        self._record_spending(db,sid,**{src:cost})
        return self._player_row(db,sid,uid,int(self._now()))

    def exchange_command(self,uid,kind,amount,chat_id,*,show_balance=True):
        """Предпросмотр: никаких списаний до подтверждения."""
        uid,amount,chat_id=int(uid),int(amount),int(chat_id)
        if uid<=0 or self._blocked(uid) or kind not in ("B","H","P"):
            return None
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now=int(self._now());status=self._sync_lifecycle(db,now)
                if status["state"]!="active":
                    return None
                player=self._player_row(db,status["season_id"],uid,now,create=True,open_workshop=False)
                if player is None:
                    return None
                return self._currency_preview(db,player,kind,amount,(uid,chat_id,None),show_balance)

    def _currency_preview(self,db,player,kind,amount,ident,show_balance):
        values,_,revision=self._read_coefficients(db)
        cost,gain,error,bio=self._exchange_terms(player,kind,amount,values)
        if not cost:
            return error,self._economy_keyboard(player,show_balance),None
        text=self._format_exchange(player,kind,cost,gain,show_balance=show_balance,bio=bio)
        if error:
            return text+"\n"+error,self._economy_keyboard(player,show_balance),None
        token=self._quote(player,kind,"currency",0,cost,revision,gain,ident)
        return text,self._economy_keyboard(player,show_balance,kind=kind,token=token),token

    def economy_callback(self,data,actor_id,chat_id,message_id,*,show_balance=True):
        uid,cid=int(actor_id),int(chat_id)
        mid=str(message_id) if cid==0 else int(message_id)
        parts=str(data or "").split(":")
        if (len(parts) not in (5,6) or parts[0]!="NYEC" or parts[1]!=str(uid) or
                uid<=0 or self._blocked(uid) or not re.fullmatch(r"[1-9][0-9]{0,18}",parts[2])):
            return None
        sid,action,kind=int(parts[2]),parts[3],parts[4]
        if action=="g" and kind=="0" and len(parts)==5:
            result=self.farm_command(uid,show_balance=show_balance,expected_sid=sid)
            return (*result,"") if result is not None else None
        if action=="t" and kind=="T" and len(parts)==5:
            token=""
        else:
            if action not in ("c","x","r") or kind not in ("B","H","P","E","T") or len(parts)!=6:
                return None
            if action=="r" and kind not in ("B","H","P"):
                return None
            if not re.fullmatch(r"[0-9a-z]{1,13}" if action=="r" else r"[0-9a-f]{12}",parts[5]):
                return None
            token=parts[5]
        ident=(uid,cid,mid)
        with self._db_lock:
            self._recover_event_operations()
            with self._database(write=True) as db:
                now=int(self._now());status=self._sync_lifecycle(db,now)
                if status["state"]!="active" or status["season_id"]!=sid or not self._user_preferences(db,uid)[0]:
                    self._workshop_requests.pop(ident,None)
                    return None
                player=self._player_row(db,sid,uid,now)
                if player is None:
                    return None
                if action=="t":
                    self._workshop_requests.pop(ident,None)
                    text,kb,_=self._elf_preview(db,player,kind,int(player["lost_permanent_elves"]),ident,show_balance)
                    return text,kb,""
                if action=="r":
                    amount=int(token,36)
                    if not 1<=amount<=_SQLITE_INT_MAX:
                        return None
                    self._workshop_requests.pop(ident,None)
                    text,kb,_=self._currency_preview(db,player,kind,amount,ident,show_balance)
                    return text,kb,""
                req=self._workshop_requests.get(ident)
                method="elves" if kind in ("E","T") else "currency"
                if req is not None and req[:4]!=(token,sid,kind,method):
                    return None
                if req is None or req[-1]<=time.monotonic():
                    self._workshop_requests.pop(ident,None)
                    return "",None,"Подтверждение устарело. Откройте обмен заново."
                self._workshop_requests.pop(ident,None)
                kb=self._economy_keyboard(player,show_balance)
                if action=="x":
                    return ("Действие отменено." if method=="elves" else "Обмен отменён."),kb,""
                values,_,revision=self._read_coefficients(db)
                if method=="elves":
                    amount=req[7]
                    cost,error=self._elf_terms(player,kind,amount,values)
                    if error or revision!=req[6] or cost!=req[5]:
                        return error or "Условия изменились. Повторите запрос.",kb,""
                    player=self._apply_elf_order(db,player,kind,amount,cost,now)
                    text=f"✅ {'Нанято' if kind=='E' else 'Возвращено'} Эльфов: {self._fmt_full(amount)}.\nПотрачено: {self._fmt_full(cost)} ☘️"
                    text+=self._upgrade_balance(player,show_balance=show_balance)
                    return text,kb,""
                cost,gain,error,bio=self._exchange_terms(player,kind,req[7],values)
                if revision!=req[6] or cost!=req[5] or gain!=req[7] or error:
                    return error or "Условия обмена изменились. Повторите запрос.",kb,""
                if kind!="B":
                    player=self._transfer_seasonal(db,player,kind,cost,gain)
                    kb=self._economy_keyboard(player,show_balance,kind=kind,repeat=gain)
                    return self._format_exchange(player,kind,cost,gain,show_balance=show_balance,receipt=True),kb,""
                op_id=secrets.token_hex(16)
                db.execute("INSERT INTO event_bio_operations(op_id,season_id,user_id,cost,amount,state,created_at) "
                           "VALUES (?,?,?,?,?,'pending',?)",(op_id,sid,uid,cost,gain,now))
            applied=self._settle_event_operation(op_id,"bio",charge=True)
            with self._database(write=True) as db:
                status=self._sync_lifecycle(db,int(self._now()))
                if status["state"]!="active" or status["season_id"]!=sid:
                    return None
                player=self._player_row(db,sid,uid,int(self._now()))
                if player is None:
                    return None
                kb=self._economy_keyboard(player,show_balance)
                if not applied:
                    return "Обмен не выполнен. Проверьте количество био-материалов и повторите запрос.",kb,""
                bio=max(0,int(self._lab_exchange_info(uid)[1]))
                kb=self._economy_keyboard(player,show_balance,kind=kind,repeat=gain)
                return self._format_exchange(player,kind,cost,gain,show_balance=show_balance,receipt=True,bio=bio),kb,""

    def _settle_event_operation(self, op_id, kind, *, charge=False):
        """Один протокол для очков навыка и покупки Падуба за био-материалы."""
        if kind=="skill":
            table, operation = "event_skill_operations", self._skill_operation
        elif kind=="bio":
            table, operation = "event_bio_operations", self._bio_operation
        else:
            raise ValueError("Неизвестная межбазовая операция.")
        if operation is None:
            raise RuntimeError("Не подключена межбазовая операция: "+kind)
        with self._db_lock:
            with self._database() as db:
                row=db.execute(f"SELECT * FROM {table} WHERE op_id=?", (op_id,)).fetchone()
            if row is None:
                return False
            uid,sid,state=row["user_id"],row["season_id"],row["state"]
            args=(uid,op_id) if kind=="skill" else (uid,op_id,int(row["cost"]))
            if state=="pending":
                debited=operation("debit" if charge else "check",*args)
                with self._database(write=True) as db:
                    status=self._sync_lifecycle(db,int(self._now()))
                    player=(self._player_row(db,sid,uid,int(self._now()))
                            if status["state"]=="active" and status["season_id"]==sid else None)
                    if not debited:
                        db.execute(f"DELETE FROM {table} WHERE op_id=?", (op_id,))
                        return False
                    state="refund"
                    if player is not None and not self._blocked(uid):
                        if kind=="skill":
                            col=_ROOM_SPECS[row["room"]][0]+"_level"
                            old=int(row["old_level"])
                            if player["workshop_open"] and int(player[col])==old and old<_SQLITE_INT_MAX:
                                if row["room"]=="F":
                                    vals=self._read_coefficients(db)[0]
                                    self._rebase_factory(db,player,old+1,vals,vals)
                                db.execute(f"UPDATE event_players SET {col}={col}+1 WHERE season_id=? AND user_id=?", (sid,uid))
                                state="applied"
                        else:
                            amount=int(row["amount"])
                            if int(player["holly"])<=_SQLITE_INT_MAX-amount:
                                db.execute("UPDATE event_players SET holly=holly+? WHERE season_id=? AND user_id=?", (amount,sid,uid))
                                state="applied"
                    db.execute(f"UPDATE {table} SET state=? WHERE op_id=?", (state,op_id))
            operation("finish" if state=="applied" else "refund",*args)
            with self._database(write=True) as db:
                db.execute(f"DELETE FROM {table} WHERE op_id=?", (op_id,))
            return state=="applied"

    def _recover_event_operations(self):
        with self._db_lock:
            with self._database() as db:
                pending=[(kind,row["op_id"]) for kind,table in (
                    ("skill","event_skill_operations"),("bio","event_bio_operations"))
                    for row in db.execute(f"SELECT op_id FROM {table} ORDER BY created_at,op_id")]
            for kind,op_id in pending:
                self._settle_event_operation(op_id,kind)
            with self._database() as db:
                sales=[r[0] for r in db.execute("SELECT op_id FROM event_gift_sales ORDER BY created_at,op_id")]
            for op_id in sales:
                self._settle_gift_sale(op_id)
            with self._database() as db:
                promos=[r[0] for r in db.execute("SELECT op_id FROM event_promo_rewards ORDER BY created_at,op_id")]
            for op_id in promos:
                self.settle_promo_reward(op_id)

    def workshop_callback(self, data, actor_id, chat_id, message_id, *, show_balance=True):
        """Кнопки владельца и доступные читателю; подтверждение только один раз."""
        uid,cid=int(actor_id),int(chat_id)
        mid=str(message_id) if cid==0 else int(message_id)
        parts = str(data or "").split(":")
        if (len(parts) not in (5,6) or parts[0] != _WORKSHOP_TAG or parts[1] != str(uid)
                or not re.fullmatch(r"[1-9][0-9]{0,18}",parts[2]) or self._blocked(uid)):
            return None
        sid, action, room = int(parts[2]),parts[3],parts[4]
        token = parts[5] if len(parts)==6 else ""
        target = uid
        if action in ("a","z","d"):
            if room!="0" or token:
                return None
        elif action in ("b","f"):
            if token or not re.fullmatch(r"[1-9][0-9]{0,18}",room):
                return None
            target = int(room)
            if target>_SQLITE_INT_MAX or self._blocked(target) or (action=="b" and not show_balance):
                return None
        elif action=="w":
            if token or not re.fullmatch(r"[FWS][1-9][0-9]{0,18}",room):
                return None
            target=int(room[1:]);room=room[0]
            if target>_SQLITE_INT_MAX or target==uid or self._blocked(target):
                return None
        elif room not in _ROOM_SPECS or action not in (
            "v","h","s","c","x","e","m","r","n","p1","p2","p3","q1","q2","q3"
        ):
            return None
        if action in ("c","x"):
            if not re.fullmatch(r"[0-9a-f]{12}",token):
                return None
        elif len(parts)!=5:
            return None
        ident=(uid,cid,mid)
        notice=""
        with self._db_lock:
            self._recover_event_operations()
            stamp=time.monotonic()
            for key in [k for k,v in self._workshop_requests.items() if v[-1]<=stamp]:
                self._workshop_requests.pop(key,None)
            with self._database(write=True) as db:
                status = self._sync_lifecycle(db,int(self._now()))
                if status["state"]!="active" or status["season_id"]!=sid:
                    self._workshop_requests.pop(ident,None)
                    return None
                enabled=self._user_preferences(db,uid)[0]
                target_enabled,target_hidden=self._user_preferences(db,target)
                if target_hidden and (target!=uid or cid<=0):
                    return "",None,"Мастерская скрыта пользователем."
                if not enabled and action not in ("b","f","w","v","d","n"):
                    return "",None,"🎄 Дополнение выключено."
                player=self._player_row(db,sid,target,int(self._now()),create=(action=="f" and target==uid and enabled))
                if player is None:
                    return None
                values,_,revision=self._read_coefficients(db)
                if action=="b":
                    if target!=uid and not player["workshop_open"]:
                        return None
                    self._workshop_requests.pop(ident,None)
                    kb=self._keyboard()
                    label="Вернуться в Мастерскую" if player["workshop_open"] else "Открыть Мастерскую"
                    kb.row(self._button(label,callback_data=self._workshop_cb(uid,sid,"f",str(target)),style="primary"))
                    return "Баланс",kb,""
                if not player["workshop_open"]:
                    return None
                if action=="f":
                    self._workshop_requests.pop(ident,None)
                    text,kb=self._workshop_card(db,player,values,viewer=uid,show_balance=show_balance,inline=cid==0)
                    return text,kb,""
                if action=="w":
                    self._workshop_requests.pop(ident,None)
                    text,kb=self._room_panel(player,values,room,viewer=uid,show_balance=show_balance,enabled=target_enabled)
                    return text,kb,""
                if action=="n":
                    return "",None,""
                if not enabled and action=="v":
                    text,kb=self._room_panel(player,values,room,viewer=uid,show_balance=show_balance,enabled=False)
                    return text,kb,""
                if action in ("a","z","e","m","r"):
                    self._workshop_requests.pop(ident,None)
                    occupied, limits, free = self._elf_distribution(player,values)
                    previous = occupied.copy()
                    if action == "z":
                        occupied = dict.fromkeys(occupied,0)
                        notice = "Все Эльфы возвращены в свободный резерв."
                    elif action == "a":
                        if any(occupied.values()) or free <= 0:
                            notice = "Для распределения нужны пустые комнаты и свободные Эльфы."
                        else:
                            remaining = min(free, sum(limits.values()))
                            lo, hi = 0, max(limits.values())
                            while lo < hi:
                                height = (lo+hi+1)//2
                                if sum(min(height, limit) for limit in limits.values()) <= remaining:
                                    lo = height
                                else:
                                    hi = height-1
                            occupied = {code:min(lo,limit) for code,limit in limits.items()}
                            left = remaining-sum(occupied.values())
                            for code in occupied:
                                if left and occupied[code] < limits[code]:
                                    occupied[code] += 1
                                    left -= 1
                            notice = f"Распределено Эльфов: {sum(occupied.values())}."
                    elif action == "r":
                        occupied[room] = 0
                        notice = "Эльфы комнаты возвращены в свободный резерв."
                    else:
                        count = min(free, max(0,limits[room]-occupied[room]), 1 if action=="e" else free)
                        occupied[room] += count
                        notice = f"Назначено Эльфов: {count}." if count else "Нет свободных Эльфов или мест в комнате."
                    if occupied != previous:
                        self._assign_hired(db,player,previous,occupied)
                        if occupied["F"]!=previous["F"] and previous["F"]>0:
                            self._reset_factory(db,player)
                        db.execute("UPDATE event_players SET factory_elves=?, warehouse_elves=?, sab_elves=? "
                                   "WHERE season_id=? AND user_id=?",
                                   (occupied["F"],occupied["W"],occupied["S"],sid,uid))
                        player = self._player_row(db,sid,uid,int(self._now()))
                if action in ("d","a","z"):
                    self._workshop_requests.pop(ident,None)
                    text,kb=self._workshop_card(db,player,values,viewer=uid,show_balance=show_balance)
                    return text,kb,notice
                col=_ROOM_SPECS[room][0]
                level=int(player[col+"_level"])
                if action in ("v","e","m","r"):
                    self._workshop_requests.pop(ident,None)
                    text,kb=self._room_panel(player,values,room)
                    return text,kb,notice
                if action in ("h","s","p1","p2","p3"):
                    self._workshop_requests.pop(ident,None)
                    steps=int(action[1]) if action.startswith("p") else 1
                    text,kb,_=self._upgrade_preview(player,room,steps,"s" if action=="s" else "h",values,revision,ident,show_balance)
                    return text,kb,""
                if action in ("q1","q2","q3"):
                    self._workshop_requests.pop(ident,None)
                    return self._exchange_preview(player,room,int(action[1]),values,revision,ident,show_balance)

                req=self._workshop_requests.get(ident)
                if req is not None and req[:3]!=(token,sid,room):
                    return None
                if req is None:
                    text,kb=self._room_panel(player,values,room)
                    return text,kb,"Подтверждение устарело. Откройте улучшение заново."
                self._workshop_requests.pop(ident,None)
                _,_,_,method,old_level,price,quoted_revision,steps,units,_=req
                if action=="x":
                    text,kb=self._room_panel(player,values,room)
                    return text,kb,"Обмен отменён." if method=="exchange" else "Улучшение отменено."
                if old_level!=level or quoted_revision!=revision:
                    text,kb=self._room_panel(player,values,room)
                    return text,kb,"Уровень или стоимость изменились. Повторите запрос."
                if method=="h":
                    payment=self._room_payment(player,room,steps,values)
                    if payment.error or (payment.holly,payment.exchange_units)!=(price,units):
                        text,kb,_=self._upgrade_preview(player,room,steps,"h",values,revision,ident,show_balance)
                        return text,kb,"Условия улучшения изменились. Проверьте предосмотр."
                    text,kb=self._buy_room(db,player,room,steps,values,show_balance,payment)
                    return text,kb,"Комната улучшена." if text.startswith("✅") else ""
                if method=="exchange":
                    current_units,cost,gain=self._exchange_offer(player,steps,room,values)
                    if (current_units,cost)!=(units,price) or cost<=0:
                        payment=self._room_payment(player,room,steps,values)
                        text,kb=self._upgrade_shortage(player,room,steps,values,show_balance,
                            reason=payment.error or "holly")
                        return text,kb,"Условия обмена изменились. Повторите запрос."
                    player=self._transfer_seasonal(db,player,"H",cost,gain)
                    text=self._format_exchange(player,"H",cost,gain,show_balance=show_balance,receipt=True)
                    kb=self._keyboard()
                    kb.row(self._button("Вернуться к улучшению",callback_data=self._workshop_cb(uid,sid,f"p{steps}",room),style="primary"))
                    kb.row(self._button("Вернуться в комнату",callback_data=self._workshop_cb(uid,sid,"v",room),style="primary"))
                    return text,kb,""
                spent_sp_from=self._skill_points(uid)
                if method!="s" or self._skill_operation is None or not spent_sp_from or level>=_SQLITE_INT_MAX:
                    text,kb=self._room_panel(player,values,room)
                    return text,kb,"Нет очков навыка или достигнут технический предел."
                op_id=secrets.token_hex(16)
                db.execute("INSERT INTO event_skill_operations(op_id,season_id,user_id,room,old_level,state,created_at) "
                           "VALUES (?,?,?,?,?,'pending',?)",(op_id,sid,uid,room,level,int(self._now())))
            applied=self._settle_event_operation(op_id,"skill",charge=True)
            with self._database(write=True) as db:
                status=self._sync_lifecycle(db,int(self._now()))
                if status["state"]!="active" or status["season_id"]!=sid:
                    return None
                player=self._player_row(db,sid,uid,int(self._now()))
                if player is None:
                    return None
                values,_,_=self._read_coefficients(db)
                if applied:
                    text,kb=self._upgrade_receipt(player,room,level,1,values,show_balance,spent_sp_from=spent_sp_from)
                else:
                    text,kb=self._room_panel(player,values,room)
                return text,kb,"Потрачено 1 очко навыка. Комната улучшена." if applied else "Улучшение не выполнено."

    # ==== ==== АДМИНИСТРАТИВНОЕ УПРАВЛЕНИЕ ==== ====
    @staticmethod
    def _status_text(status):
        lines = [f"<b>{EVENT_NAME}</b>", f"Состояние: {status['label']}"]
        if status.get("season_id") is not None:
            lines.append(f"Сезон: #{status['season_id']}")
        if status.get("season_paused"):
            lines.append("Прогресс сохранён до возобновления сезона.")
        if status.get("season_limit") is not None:
            limit = datetime.fromtimestamp(status["season_limit"]).strftime("%d.%m.%Y %H:%M")
            lines.append("Граница переноса: " + limit)
        period = status["period_text"]
        override = status["override_text"]
        upcoming = status["next_period_text"]
        if period and period != override:
            lines.append("Период: " + period)
        if override:
            lines.append("Ручной период: " + override)
        if upcoming and upcoming != override:
            lines.append("Следующий период: " + upcoming)
        return "\n".join(lines)

    @staticmethod
    def _module_help():
        return (
            f"<b>Управление событием «{EVENT_NAME}»</b>\n\n"
            "<code>/module new_year</code> — состояние и сроки\n"
            "<code>/module new_year 20.12 11.01</code> — изменить период\n"
            "<code>/module new_year now</code> — начать сейчас на месяц\n\n"
            "Форматы дат: Д.М, Д.М.ГГ, Д.М.ГГГГ.\n"
            "Время сервера. После ручного периода — стандартный график 20.12–11.01."
        )

    def module_command(self, args, actor_id):
        """Вызывается только после проверки прав основным ботом."""
        parts = str(args or "").split()
        if not parts or parts[0].casefold() != EVENT_ID:
            return self._module_help()
        if len(parts) == 1:
            return self._status_text(self.status())
        immediate = len(parts) == 2 and parts[1].casefold() == "now"
        if not immediate and len(parts) != 3:
            return self._module_help()

        with self._database(write=True) as db:
            now = int(self._now())
            row = self._read_calendar(db)
            current = self._status_from_row(row, now)
            if immediate and current["state"] == "active":
                current = self._sync_lifecycle(db, now)
                return "Событие уже активно. Сроки не изменены.\n\n" + self._status_text(current)
            try:
                period = _month_from_now(now) if immediate else _resolve_dates(parts[1], parts[2], now)
            except (ValueError, OSError, OverflowError) as exc:
                return str(exc) + "\n\n" + self._module_help()

            self._sync_lifecycle(db, now)
            season = self._open_season(db)
            if season is not None and period[1] > season["next_standard_start"]:
                limit = datetime.fromtimestamp(season["next_standard_start"]).strftime("%d.%m.%Y %H:%M")
                return ("Перенос невозможен: новый период пересекает или начинается после "
                        "начала следующего стандартного сезона (" + limit + "). "
                        "Сначала должен завершиться текущий сезон.")
            db.execute(
                "UPDATE event_calendar SET override_start=?, override_end=?, "
                "updated_by=?, updated_at=? WHERE id=1",
                (*period, int(actor_id), now),
            )
            if season is not None:
                if season["paused_at"] is None and season["period_start"]<=now<season["period_end"]:
                    self._tick_workers(db,season["season_id"],now)
                self._reschedule_season(db, season, period, now)
            result = self._sync_lifecycle(db, now)

        return "Период события изменён.\n\n" + self._status_text(result)

    # ==== ==== ХРАНЕНИЕ КОЭФФИЦИЕНТОВ ==== ====
    @staticmethod
    def _read_coefficients(db, *, migrate=False):
        row = db.execute("SELECT * FROM event_coefficients WHERE id=1").fetchone()
        if row is None:
            raise RuntimeError("Нет строки коэффициентов события.")
        overrides = json.loads(row["overrides"])
        if not isinstance(overrides, dict):
            raise ValueError("Некорректный набор коэффициентов в БД.")
        retired = overrides.keys() & {"exchange_log", "exchange_power",
                                    "warehouse_gifts_base", "warehouse_gifts_step_levels",
                                    "gift_collectibles_enabled"} if migrate else set()
        for key in retired:
            del overrides[key]
        if any(key not in _COEFFICIENTS for key in overrides):
            raise ValueError("Некорректный набор коэффициентов в БД.")
        values = {key: spec.default for key, spec in _COEFFICIENTS.items()}
        for key, raw in overrides.items():
            values[key] = _parse_coefficient(key, raw)
        _validate_coefficients(values)
        revision = int(row["revision"])
        if retired:
            db.execute("UPDATE event_coefficients SET overrides=?, revision=revision+1 WHERE id=1",
                       (json.dumps(overrides, ensure_ascii=False, sort_keys=True, separators=(",", ":")),))
            revision += 1
        return values, overrides, revision

    def get_coefficients(self):
        """Актуальный снимок коэффициентов; будущие механики используют именно его."""
        with self._database() as db:
            return self._read_coefficients(db)[0]

    # ==== ==== КАЛЬКУЛЯТОРЫ СОБЫТИЯ (ТОЛЬКО РАСЧЁТЫ) ==== ====
    def calculator(self, kind, args, *, inline=False, user_id=None):
        """Расчёты по актуальным коэффициентам; user_id разрешает показать сезонный баланс."""
        raw=str(args or "").strip()
        if kind=="calc_room":
            hint=["Укажите начальный и конечный уровни комнаты (конечный > начального)."]
            match=re.fullmatch(r"([FWS]) +([0-9]{1,19}) +([0-9]{1,19})", raw)
            if not match:
                return None,hint
            room,start,end=match[1],int(match[2]),int(match[3])
            if not 1<=start<end<=_SQLITE_INT_MAX:
                return None,hint
            values=self.get_coefficients()
            holly,parts=self._room_price(room,start,end-start,values)
            _,emoji,name=_ROOM_SPECS[room]
            text=(f"🧮 Калькулятор: {emoji} {name} <b>{start}</b> → <b>{end}</b>\n"
                  f"Стоимость ☘️ <b>{self._fmt_full(holly)}</b> ({self._fmt_short(holly)})")
            if parts:
                text+=f"\nСтоимость 🧩 <b>{self._fmt_full(parts)}</b> ({self._fmt_short(parts)})"
            if user_id is not None:
                amounts=self.balance_amounts(user_id)
                if amounts is not None:
                    balance_items=[("☘️",amounts[0],holly,("падуб","падуба","падубов"))]
                    if room=="F":
                        balance_items.append(("🧩",amounts[1],parts,("деталь","детали","деталей")))
                    saved=[]
                    missing=[]
                    for icon,amount,cost,forms in balance_items:
                        need=max(0,cost-amount)
                        saved.append(f"{icon} {self._fmt_short(amount)} {self._plural(amount,*forms)}")
                        missing.append(f"Не хватает {icon}: {self._fmt_full(need)} ({self._fmt_short(need)})")
                    text+="\n<blockquote>💰 Ваши накопления:\n"+"\n".join(saved+missing)+"</blockquote>"
            text+=f"\n\nУлучшение комнаты доступно при 🏬 Мастерской ур. <b>{end}</b>"
            return text,[]

        hint=[
            "Укажите название подарка (или два совместимых подарка) и уровни двух Мастерских.",
            "С новой строки — Склад, его уровень и число Эльфов.",
            "Ещё с новой строки — Цех, его уровень и число Эльфов.",
            "Порядок комнат произвольный.",
            "<b>Пример:</b> <code>Калькулятор подарков Солдатик + Замок 10 7",
            "Склад 5 2",
            "Цех 3 4</code>",
        ]
        if kind!="calc_gift":
            return None,hint
        if inline:
            code,tail=gift_parse(raw)
            match=re.fullmatch(r"([0-9]{1,19}) +([0-9]{1,19}) +(склад|цех) +([0-9]{1,19}) +([0-9]{1,19}) +(склад|цех) +([0-9]{1,19}) +([0-9]{1,19})",tail,re.I)
            if not code or not match:
                return None,hint
            level,other_level=int(match[1]),int(match[2])
            room_args=((match[3],match[4],match[5]),(match[6],match[7],match[8]))
        else:
            rows=raw.splitlines()
            if len(rows)!=3:
                return None,hint
            code,tail=gift_parse(rows[0])
            match=re.fullmatch(r"([0-9]{1,19}) +([0-9]{1,19})",tail)
            if not code or not match:
                return None,hint
            level,other_level=map(int,match.groups())
            room_args=[]
            for row in rows[1:]:
                room_match=re.fullmatch(r"(склад|цех)[ \t]+([0-9]{1,19})[ \t]+([0-9]{1,19})",row.strip(),re.I)
                if not room_match:
                    return None,hint
                room_args.append(room_match.groups())
        rooms={name.casefold():(int(lv),int(elves)) for name,lv,elves in room_args}
        if set(rooms)!={"склад","цех"}:
            return None,hint
        warehouse_level,warehouse_elves=rooms["склад"]
        factory_level,factory_elves=rooms["цех"]
        if not (all(1<=n<=_SQLITE_INT_MAX for n in (level,other_level,warehouse_level,factory_level))
                and all(0<=n<=_SQLITE_INT_MAX for n in (warehouse_elves,factory_elves))):
            return None,hint

        values=self.get_coefficients()
        gift=_GIFTS[code]
        currency="☘️" if gift.currency=="holly" else "🧩"
        price=gift_price(code,level,values)
        player={"workshop_level":level,"warehouse_level":warehouse_level,"warehouse_elves":warehouse_elves,
                "factory_level":factory_level,"factory_elves":factory_elves}
        other={"workshop_level":other_level,"warehouse_level":1,"warehouse_elves":0,
               "factory_level":1,"factory_elves":0}
        base=int(values["gift_random_fanfare"]) if code=="random" else gift.fanfare
        sent=gift_fanfares(base,player,other,values)[0]
        received=gift_fanfares(base,other,player,values)[1]
        fmt=self._fmt_full
        lines=[f"🧮 Калькулятор: {gift.emoji} <b>{html.escape(gift.name)}</b>",
               f"🏬 Мастерская игрока №1: {fmt(level)} ур.",
               f"🏬 Мастерская игрока №2: {fmt(other_level)} ур.",
               f"⛺ Склад игрока №1: {fmt(warehouse_level)} ур. · 🧝 Эльфов: {fmt(warehouse_elves)}",
               f"🏭 Цех игрока №1: {fmt(factory_level)} ур. · 🧝 Эльфов: {fmt(factory_elves)}",
               f"Покупка: {currency} <b>{fmt(price)}</b>",
               "", "🎊 Фанфары игрока №1:",
               f"При дарении: +{fmt(sent)} 🎊"]
        if code=="coal":
            lines.append(f"При получении: −{_number_text(values['coal_loss_pct'])}% до защиты С.А.Б. (мин. {_number_text(values['coal_min_loss_pct'])}%)")
            lines.extend(("", "Улучшение недоступно.", "Продажа: Не продаётся."))
        else:
            lines.append(f"При получении: +{fmt(received)} 🎊")
            if code=="random":
                lines.extend(("", "Улучшение и продажа зависят от фактически выпавшего подарка.",
                              "Рассчитайте их для полученного вида."))
            else:
                res,mat=gift_sale(code,other,player,values)
                _,low,high=gift_upgrade_quote(code,level,values)
                chances=gift_rarity_percentages(values)
                lines.extend(("",f"Улучшение: {currency} <b>{fmt(low)}"+(f"–{fmt(high)}" if high!=low else "")+"</b>",
                              f"Продажа без редкости: {self._inventory_price(res,mat)}",
                              f"Для продажи: Цех {fmt(factory_level)} ур., Эльфов {fmt(factory_elves)};",
                              f"цена при Мастерской отправителя {fmt(other_level)} ур. (игрок №2).",
                              "",
                              "<blockquote expandable><b>🎲 Редкость: шанс · улучшение · продажа</b>"))
                for rarity in _RARITY_ORDER:
                    _,cost=gift_upgrade_cost(code,level,rarity,values)
                    r,m=gift_rarity_sale(code,res,mat,rarity,values)
                    lines.append(f"{_RARITY_EMOJI[rarity]} {_RARITY_LABELS[rarity]} ({_number_text(chances[rarity])}%) — {currency} {fmt(cost)} · {self._inventory_price(r,m)}")
                lines.append("</blockquote>")
                lines.append("Расчёт для указанного вида, а не для уже полученного экземпляра.")
        return "\n".join(lines),[]

    @staticmethod
    def _save_overrides(db, overrides, actor_id, now):
        db.execute(
            "UPDATE event_coefficients SET overrides=?, revision=revision+1, "
            "updated_by=?, updated_at=? WHERE id=1",
            (json.dumps(overrides, ensure_ascii=False, sort_keys=True, separators=(",", ":")),
             int(actor_id), int(now)),
        )

    def _coefficient_help(self):
        return (
            f"<b>Коэффициенты события «{EVENT_NAME}»</b>\n\n"
            "<code>/event_cof new_year {переменная} {число}</code> — изменить параметр\n"
            "<code>/event_cof new_year farm_rarity 0,9</code> — пример\n"
            "<code>/event_stat</code> — текущие и исходные значения, диапазоны, примеры и сброс.\n\n"
            "Дробные числа допускаются только для соответствующих переменных."
        )

    def _coefficient_command(self, args, actor_id):
        parts = str(args or "").split()
        if len(parts) != 3 or parts[0].casefold() != EVENT_ID:
            return self._coefficient_help()
        key = parts[1].casefold()
        if key not in _COEFFICIENTS:
            return "Неизвестная переменная. Список доступен в /event_stat."
        spec = _COEFFICIENTS[key]
        try:
            value = _parse_coefficient(key, parts[2])
        except ValueError as exc:
            return f"<code>{key}</code> — {str(exc)}"

        with self._database(write=True) as db:
            values, overrides, _ = self._read_coefficients(db)
            previous = values[key]
            old_values=values.copy()
            values[key] = value
            try:
                _validate_coefficients(values)
            except ValueError as exc:
                return str(exc)
            if previous == value:
                return f"<code>{key}</code> уже равен <b>{_number_text(value)}</b>."
            if value == spec.default:
                overrides.pop(key, None)
            else:
                overrides[key] = format(value, "f")
            now=int(self._now())
            status=self._sync_lifecycle(db,now)
            if status["state"]=="active":
                self._tick_workers(db,status["season_id"],now)
            self._rebase_factory_coefficients(db,old_values,values)
            self._save_overrides(db, overrides, actor_id, now)

        return (
            f"<b>{spec.label}</b>\n<code>{key}</code>: "
            f"{_number_text(previous)} → <b>{_number_text(value)}</b>\n"
            f"По умолчанию: {_number_text(spec.default)}.\n"
            "Значение сохранено. Панель — /event_stat."
        )

    # ==== ==== ПАНЕЛЬ EVENT_STAT ==== ====
    @staticmethod
    def _callback_data(uid, group, action, token=""):
        data = f"{_STAT_TAG}:{int(uid)}:{group}:{action}"
        if token:
            data += ":" + token
        if len(data.encode("utf-8")) > 64:
            raise ValueError("Превышен лимит callback_data.")
        return data

    @staticmethod
    def render_coefficient_chart(group,values,revision):
        """Графики строятся из одного снимка БД, без изменения игровых данных.
        Pillow уже используется ядром для схемы модулей.
        """
        from PIL import Image, ImageDraw, ImageFont
        defaults={key:spec.default for key,spec in _COEFFICIENTS.items()}
        levels=[1,5,10,20,30,40,50]
        synth=[1,5,10,16,25,50,100]
        def curve(title,x,fn,kind="line",axis="Выбранные уровни"):
            return title,x,[[float(fn(i,v)) for i in x] for v in (values,defaults)],kind,axis
        if group=="farm":
            n=max(int(values["farm_max_reward"]),int(defaults["farm_max_reward"]))
            def probabilities(v):
                w=farm_weights(v); total=math.fsum(w)
                return [100*w[i]/total if i<len(w) else 0 for i in range(n)]
            def mean(v):
                w=farm_weights(v)
                return math.fsum(i*k for i,k in enumerate(w,1))/math.fsum(w)
            panels=[("Вероятность награды, %",list(range(1,n+1)),
                     [probabilities(values),probabilities(defaults)],"line","Количество Падуба"),
                    curve("Средний доход при своевременных попытках, Падуб",[1,2,3,5,7],
                          lambda x,v:x*24*mean(v)/float(v["farm_cooldown_hours"]),"bar","Количество суток")]
        elif group=="exchange":
            panels=[curve("Цена 1 Падуба, био-материалы",synth,exchange_bio_cost,"bar","Уровень Синтеза"),
                    curve("Падуб → Детали: одна порция",["Падуб отдать","Детали получить"],
                          lambda x,v:v["exchange_holly_in" if x=="Падуб отдать" else "exchange_parts_out"],"bar","Валюта"),
                    curve("Детали → Падуб: одна порция",["Детали отдать","Падуб получить"],
                          lambda x,v:v["exchange_parts_in" if x=="Детали отдать" else "exchange_holly_out"],"bar","Валюта")]
        elif group=="workshop":
            panels=[curve("Фанфар до следующего уровня",levels,workshop_next_fanfare),
                    curve("Стоимость улучшения комнаты, Падуб",levels,room_upgrade_cost)]
        elif group=="factory":
            panels=[curve("Продолжительность цикла, часы",levels,lambda l,v:factory_metrics(l,v)[0]),
                    curve("Деталей за цикл на одного Эльфа",levels,lambda l,v:factory_metrics(l,v)[1],"bar"),
                    curve("Места для Эльфов в Цехе",levels,lambda l,v:factory_metrics(l,v)[2],"bar"),
                    curve("Теоретически Деталей за сутки",levels,
                          lambda l,v:24*factory_metrics(l,v)[1]*factory_metrics(l,v)[2]/factory_metrics(l,v)[0]),
                    curve("Доплата за улучшение Цеха, Детали",levels,lambda l,v:room_upgrade_cost(l,v,parts=True))]
        elif group=="warehouse":
            panels=[curve("Лимит Деталей",levels,lambda l,v:warehouse_metrics(l,v)[0]),
                    curve("Базовый бонус Фанфар, %",levels,lambda l,v:warehouse_metrics(l,v)[1]),
                    curve("Места для Эльфов на Складе",levels,lambda l,v:warehouse_metrics(l,v)[2],"bar")]
        elif group=="elves":
            panels=[curve("Награда Эльфами за впервые достигнутый уровень",[2,10,11,20,30,40,50,51],elf_level_reward,"bar"),
                    curve("Найм, Падуб",[1,2,3,5,10],lambda n,v:n*int(v["elf_hire_price"]),"bar","Число Эльфов"),
                    curve("Содержание за сутки, Падуб",[1,2,3,5,10],lambda n,v:n*int(v["elf_upkeep_daily"]),"bar","Число Эльфов"),
                    curve("Возвращение, Падуб",[1,2,3,5,10],lambda n,v:n*int(v["elf_restore_price"]),"bar","Число Эльфов")]
        elif group=="gifts":
            panels=[curve("Границы бонуса объединения, %",["Минимум","Максимум"],
                          lambda x,v:v["gift_merge_bonus_min" if x=="Минимум" else "gift_merge_bonus_max"],"bar","Граница"),
                    curve("Цена Плюшевого мишки, Детали",levels,lambda l,v:gift_price("bear",l,v)),
                    curve("Цена Случайного подарка, Детали",levels,lambda l,v:gift_price("random",l,v)),
                    curve("Случайный подарок",["Детали","Фанфары"],
                          lambda x,v:v["gift_random_price_parts" if x=="Детали" else "gift_random_fanfare"],"bar","Цена / награда")]
        elif group in ("rarity","rarity_prices"):
            labels = ("Обычная","Необычная","Редкая","Эпическая","Легенд.","Ультим.")
            codes = dict(zip(labels, _RARITY_ORDER))
            if group=="rarity":
                panels=[curve("Фактические шансы присвоения редкости, %",labels,
                              lambda x,v:gift_rarity_percentages(v)[codes[x]],"bar","Редкость"),
                        curve("Шанс повышения при объединении, %",labels[:-1],
                              lambda x,v:v[f"gift_rarity_{codes[x]}_merge_pct"],"bar","Наибольшая исходная редкость")]
            else:
                panels=[curve("Улучшение Мишки на 1-м уровне, Детали",labels,
                              lambda x,v:gift_upgrade_cost("bear",1,codes[x],v)[1],"bar","Выпавшая редкость"),
                        curve("Продажа: из 100 единиц исходного ресурса",labels,
                              lambda x,v:gift_rarity_sale("bear",100,100,codes[x],v)[0],"bar","Редкость"),
                        curve("Продажа Карамельки, био-материалы",labels,
                              lambda x,v:gift_rarity_sale("candy",0,0,codes[x],v)[1],"bar","Редкость")]
        else:
            panels=[curve("Места в С.А.Б.",levels,lambda l,v:room_elf_limit("sab",l,v),"bar"),
                    curve("Уголь: потеря Фанфар, %",levels,
                          lambda l,v:security_loss_pct("coal",{"sab_level":1},{"sab_level":l,"sab_elves":min(2,room_elf_limit("sab",l,v))},v),
                          "line","Уровень С.А.Б. цели (атакующий 1, до 2 защитников)"),
                    curve("Крампус: украдено из 20 Эльфов",levels,
                          lambda l,v:security_loss_amount("krampus",20,{"sab_level":1},{"sab_level":l,"sab_elves":min(2,room_elf_limit("sab",l,v))},v),
                          "line","Уровень С.А.Б. цели (атакующий 1, до 2 защитников)")]
        def font(size,bold=False):
            for face in (("DejaVuSans-Bold.ttf","segoeuib.ttf","arialbd.ttf","LiberationSans-Bold.ttf") if bold else
                         ("DejaVuSans.ttf","segoeui.ttf","arial.ttf","LiberationSans-Regular.ttf")):
                try: return ImageFont.truetype(face,size)
                except OSError: pass
            raise OSError("Нет шрифта с кириллицей для графиков события.")
        title,normal,small=font(31,True),font(24),font(19)
        width=1200; h=380; height=115+h*len(panels)+42
        image=Image.new("RGB",(width,height),"#131c19"); draw=ImageDraw.Draw(image)
        fg="#edf6f1"; muted="#a5bdb2"; colors=("#71e4a9","#e3bd71")
        draw.text((37,22),f"{_COEFFICIENT_GROUPS[group][0]} · ревизия {revision}",font=title,fill=fg)
        for i,label in enumerate(("Текущие значения","По умолчанию")):
            x=38+i*380
            draw.rectangle((x,74,x+25,93),fill=colors[i])
            draw.text((x+36,70),label,font=normal,fill=muted)
        def fmt(n):
            if abs(n)>=1000000: return f"{n:.2g}".replace(".",",")
            if abs(n)<0.01 and n!=0: return f"{n:.2g}".replace(".",",")
            return f"{n:.2f}".rstrip("0").rstrip(".").replace(".",",")
        for j,(name,xs,series,kind,axis) in enumerate(panels):
            top=115+j*h
            draw.rounded_rectangle((26,top,1174,top+h-12),radius=14,fill="#1a2923")
            draw.text((48,top+14),name,font=normal,fill=fg)
            x0,x1,y0,y1=125,1140,top+60,top+280
            maxv=max(1e-9,max(max(s) for s in series))*1.12
            for k in range(5):
                n=maxv*k/4; y=y1-(y1-y0)*k/4
                draw.line((x0,y,x1,y),fill="#385148",width=1)
                draw.text((x0-9,y),fmt(n),font=small,fill=muted,anchor="rm")
            count=len(xs)
            def xp(i): return x0+28+(x1-x0-56)*(i+.5)/count if kind=="bar" else x0+28+(x1-x0-56)*i/max(1,count-1)
            def yp(v): return y1-(y1-y0)*v/maxv
            for i in range(count):
                if count<=10 or i in (0,count-1) or (i+1)%max(1,count//5)==0:
                    draw.text((xp(i),y1+9),str(xs[i]),font=small,fill=muted,anchor="mt")
            for k,ys in reversed(list(enumerate(series))):
                c=colors[k]
                if kind=="bar":
                    bw=min(42,(x1-x0-56)/count*.30)
                    for i,y in enumerate(ys):
                        px=xp(i)+(-bw/2 if k==0 else bw/2)
                        draw.rectangle((px-bw/2,yp(y),px+bw/2,y1),fill=c)
                else:
                    pts=[(xp(i),yp(y)) for i,y in enumerate(ys)]
                    if len(pts)>1: draw.line(pts,fill=c,width=4 if k==0 else 7)
                    if count<=10:
                        for px,py in pts: draw.ellipse((px-4,py-4,px+4,py+4),fill=c)
                if count<=8 and (k==0 or (kind=="bar" and count<=7)):
                    for i,y in enumerate(ys):
                        shift=min(42,(x1-x0-56)/count*.30)/2
                        px=xp(i)+((-shift if k==0 else shift) if kind=="bar" else 0)
                        label=fmt(y)
                        if kind=="line":
                            box=draw.textbbox((px,yp(y)-9),label,font=small,anchor="mb")
                            draw.rectangle((box[0]-3,box[1]-2,box[2]+3,box[3]+2),fill="#1a2923")
                        draw.text((px,yp(y)-9),label,font=small,fill=c,anchor="mb")
            draw.text(((x0+x1)//2,top+332),axis,font=small,fill=muted,anchor="mm")
        foot="Сравнение текущих и исходных коэффициентов · значения на графиках округлены"
        if group=="factory": foot="Суточный объём без ограничения Склада · теоретический расчёт"
        if group=="exchange" and (not values["exchange_synth_weight"] or not values["exchange_synth_step"]):
            foot="Влияние Синтеза отключено: цена фиксирована при любом уровне."
        draw.text((37,height-32),foot,font=small,fill=muted)
        stream=io.BytesIO();stream.name="event_"+group+".png";image.save(stream,"PNG");stream.seek(0)
        return stream

    def _coefficient_panel(self, uid, group, *, details=False):
        with self._database() as db:
            values, overrides, revision = self._read_coefficients(db)
        title, specs = _COEFFICIENT_GROUPS[group]
        lines = [
            f"🎛️ <b>КОЭФФИЦИЕНТЫ СОБЫТИЯ</b>\n{EVENT_NAME}",
            f"<b>{title}</b>",
            f"Изменено: {len(overrides)} из {len(_COEFFICIENTS)} параметров",
            "",
        ]
        for key, spec in specs.items():
            lines.extend((
                f"<code>{key}</code> — {spec.label}",
                f"<b>{_number_text(values[key])}</b> · по умолчанию {_number_text(spec.default)}",
                f"<i>{_range_text(spec)}</i>",
                "",
            ))
        lines.append("<b>Примеры расчётов</b>")
        lines.extend(_coefficient_examples(group, values))
        first_key = next(iter(specs))
        lines.extend(("", f"<code>/event_cof new_year {first_key} {_number_text(values[first_key])}</code>"))
        text = "\n".join(lines)

        if details:
            return text

        caption=[f"🎛️ <b>КОЭФФИЦИЕНТЫ СОБЫТИЯ</b>\n{EVENT_NAME}",f"<b>{title}</b>",
                 f"Изменено: {len(overrides)} из {len(_COEFFICIENTS)}"]
        if group=="exchange" and (not values["exchange_synth_weight"] or not values["exchange_synth_step"]):
            caption.append("<b>Влияние Синтеза отключено: цена фиксирована.</b>")
        if group=="rarity":
            chances = gift_rarity_percentages(values)
            for key in specs:
                line = f"<code>{key}</code>: {_number_text(values[key])}"
                if key.endswith("_weight"):
                    code = key[len("gift_rarity_"):-len("_weight")]
                    line += f" → {_number_text(chances[code])}%"
                caption.append(line)
            caption.append("Вес → фактический шанс. Сумма шансов: 100%.")
        else:
            caption.extend(f"<code>{key}</code>: {_number_text(values[key])}" for key in specs)
        caption.append("Графики: текущие значения и значения по умолчанию.")
        text="\n".join(caption)
        kb = self._keyboard()
        buttons = [
            self._button(label, callback_data=self._callback_data(uid, key, "view"),
                         style="primary" if key == group else None)
            for key, (label, _) in _COEFFICIENT_GROUPS.items()
        ]
        for i in range(0, len(buttons), 2):
            kb.row(*buttons[i:i+2])
        kb.row(self._button("Параметры текстом",callback_data=self._callback_data(uid,group,"details")))
        kb.row(self._lead_button("🔄️", "Обновить", callback_data=self._callback_data(uid, group, "refresh")))
        kb.row(self._lead_button("♻️", "Сбросить по умолчанию",
                                callback_data=self._callback_data(uid, group, "reset"), style="danger"))
        return text, kb, (group,values,revision)

    def admin_command(self, command, args, actor_id):
        """Общий вход для ручных административных команд под проверкой ядра."""
        if command == "module":
            return self.module_command(args, actor_id), None
        if command == "event_cof":
            return self._coefficient_command(args, actor_id), None
        if command == "event_stat":
            if str(args or "").strip().casefold() not in ("", EVENT_ID):
                return "<code>/event_stat</code> — панель коэффициентов события.", None
            return self._coefficient_panel(actor_id, "farm")
        raise ValueError("Неизвестная административная команда события.")

    def coefficient_callback(self, data, actor_id, message_id):
        """Проверка панели и одноразового подтверждения; права проверяет ядро."""
        parts = str(data or "").split(":")
        if len(parts) not in (4, 5) or parts[0] != _STAT_TAG or parts[1] != str(int(actor_id)):
            return None
        _, _, group, action = parts[:4]
        token = parts[4] if len(parts) == 5 else ""
        if group not in _COEFFICIENT_GROUPS:
            return None
        if action in ("view", "refresh", "reset", "details"):
            if token or len(parts) != 4:
                return None
        elif action in ("confirm", "cancel"):
            if len(parts) != 5 or not re.fullmatch(r"[0-9a-f]{12}", token):
                return None
        else:
            return None

        uid = int(actor_id)
        ident = (uid, int(message_id))
        now = time.monotonic()
        with self._db_lock:
            for k in [k for k, req in self._reset_requests.items() if req[3] <= now]:
                self._reset_requests.pop(k, None)
            if action=="details":
                return self._coefficient_panel(uid,group,details=True),None,""
            if action in ("view", "refresh"):
                self._reset_requests.pop(ident, None)
                text,kb,chart=self._coefficient_panel(uid,group)
                return text,kb,"Обновлено." if action=="refresh" else "",chart
            if action == "reset":
                with self._database() as db:
                    _, overrides, revision = self._read_coefficients(db)
                if not overrides:
                    self._reset_requests.pop(ident, None)
                    text, kb, chart = self._coefficient_panel(uid, group)
                    return text, kb, "Все параметры уже по умолчанию.", chart
                if len(self._reset_requests) >= 256:
                    self._reset_requests.pop(next(iter(self._reset_requests)), None)
                token = secrets.token_hex(6)
                self._reset_requests[ident] = (token, group, revision, now + _RESET_TTL)
                kb = self._keyboard()
                kb.row(
                    self._button("Сбросить", callback_data=self._callback_data(uid, group, "confirm", token), style="danger"),
                    self._button("Отмена", callback_data=self._callback_data(uid, group, "cancel", token)),
                )
                text = (f"<b>Сбросить коэффициенты события «{EVENT_NAME}»?</b>\n\n"
                        f"Изменённых параметров: {len(overrides)}. Все коэффициенты вернутся к значениям по умолчанию.\n"
                        "Календарь, игровые ресурсы и прогресс не изменятся.")
                return text, kb, ""
            request = self._reset_requests.get(ident)
            if request is None or request[:2] != (token, group):
                if request is not None:
                    return None
                text, kb, chart = self._coefficient_panel(uid, group)
                return text, kb, "Подтверждение устарело. Повтори сброс.", chart
            self._reset_requests.pop(ident, None)

            if action == "cancel":
                text, kb, chart = self._coefficient_panel(uid, group)
                return text, kb, "Сброс отменён.", chart
            with self._database(write=True) as db:
                old_values, overrides, revision = self._read_coefficients(db)
                if request[2] != revision:
                    notice = "Параметры изменились. Повтори сброс."
                elif overrides:
                    now_wall=int(self._now())
                    status=self._sync_lifecycle(db,now_wall)
                    if status["state"]=="active":
                        self._tick_workers(db,status["season_id"],now_wall)
                    self._rebase_factory_coefficients(db,old_values,{k:v.default for k,v in _COEFFICIENTS.items()})
                    self._save_overrides(db, {}, uid, now_wall)
                    notice = "Коэффициенты сброшены по умолчанию."
                else:
                    notice = "Все параметры уже по умолчанию."
            text, kb, chart = self._coefficient_panel(uid, group)
            return text, kb, notice, chart

# ==== ==== ПОДКЛЮЧЕНИЕ К ОСНОВНОМУ БОТУ ==== ====
def register(*, db_path, db_lock, main_db_one, main_db_exec, now,
             keyboard, button, lead_button, icon_button=None,
             skill_operation=None, user_label=None, blocked=None,
                 default_name=None, validate_name=None, fmt_short=None, fmt_full=None, plural=None,
                 bio_operation=None, lab_exchange_info=None, gender_pick=None, bot_id=None, gift_credit=None,
                 collectibles_enabled=None):
    return NewYearEvent(
        db_path=db_path,
        db_lock=db_lock,
        main_db_one=main_db_one,
        main_db_exec=main_db_exec,
        now=now,
        keyboard=keyboard,
        button=button,
        lead_button=lead_button,
        icon_button=icon_button,
        skill_operation=skill_operation,
        user_label=user_label,
        blocked=blocked,
        default_name=default_name, validate_name=validate_name,
        fmt_short=fmt_short, fmt_full=fmt_full, plural=plural,
        bio_operation=bio_operation, lab_exchange_info=lab_exchange_info, gender_pick=gender_pick, bot_id=bot_id,
        gift_credit=gift_credit, collectibles_enabled=collectibles_enabled,
    )