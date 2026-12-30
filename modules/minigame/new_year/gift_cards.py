"""Локальная сборка карточек BioWar. Не меняет игровую БД и редкость."""
from __future__ import annotations

import hashlib
import io
import json
import os
import random
import re
import secrets
import tempfile
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont, PngImagePlugin

# ==== ==== ОФОРМЛЕНИЕ И ФОРМАТ РЕЦЕПТА ==== ====
RARITIES = {
    "common": ("Обычная", "#F5F5F2"),
    "uncommon": ("Необычная", "#77DB8A"),
    "rare": ("Редкая", "#82BBFF"),
    "epic": ("Эпическая", "#CE9AFF"),
    "legendary": ("Легендарная", "#FFB061"),
    "ultimate": ("Ультимативная", "#F5D46F"),
}
_GROUPS = ("backgrounds", "gifts", "accessories", "effects", "frames")
_SINGLE = {"backgrounds", "gifts", "frames"}

def _digest(data):
    return hashlib.sha256(data).hexdigest()

def _json_bytes(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")

def _json_digest(data):
    return _digest(_json_bytes(data))

class GiftCards:
    """Рецепт JSON хранит выбранные слои, а не только случайный seed.

    Генератору уже передаётся присвоенная игрой редкость. Вероятности,
    покупка, продажа, улучшение и предотвращение повторов — задачи игры.
    """
    def __init__(self, assets_dir=None, cache_dir=None, *, _archived=False):
        here = Path(__file__).resolve().parent
        self.assets = Path(assets_dir or here / "assets").resolve()
        self.cache = Path(cache_dir or self._default_cache())
        self._archived = _archived
        manifest = self.assets / "catalog.json"
        self.catalog = json.loads(manifest.read_text(encoding="utf-8"))
        self.version = self.catalog["version"]
        if self.catalog.get("schema") != 1 or not isinstance(self.version, str) or not self.version:
            raise ValueError("Неподдерживаемая версия каталога карточек.")
        self.catalog_hash = _json_digest(self.catalog)
        if self._archived and self.assets != (self.cache / "versions" / self.catalog_hash).resolve():
            raise ValueError("Контрольная сумма сохранённого каталога не совпадает.")
        self.size = tuple(self.catalog["canvas"])
        if (len(self.size) != 2 or any(type(n) is not int or not 1 <= n <= 2048 for n in self.size)):
            raise ValueError("Некорректный размер холста.")
        self.font = self._path(self.catalog["font"])
        self.layout = self.catalog["layout"]
        self.slots = []
        groups = self.catalog["layers"]
        if set(groups) != set(_GROUPS):
            raise ValueError("В каталоге должны быть все пять групп слоёв.")
        for group in _GROUPS:
            slots = groups[group]
            if group in _SINGLE and (len(slots) != 1 or not slots[0].get("required")):
                raise ValueError(f"{group}: необходим один обязательный слот.")
            names = set()
            for slot in slots:
                name = slot["slot"]
                if not isinstance(name, str) or not name or name in names:
                    raise ValueError(f"{group}: неверный или повторный слот.")
                names.add(name)
                opts = slot["options"]
                ids = set()
                for opt in opts:
                    oid = opt["id"]
                    if not isinstance(oid, str) or not oid or oid in ids:
                        raise ValueError(f"{group}/{name}: неверный ID слоя.")
                    ids.add(oid)
                    if opt.get("file") is None:
                        if slot.get("required"):
                            raise ValueError(f"{group}/{name}: обязательный слой не может быть пустым.")
                    else:
                        self._path(opt["file"], group=group)
                    weights = [opt.get("weight", 1), *opt.get("weights", {}).values()]
                    if any(type(w) is not int or not 0 <= w <= 10**9 for w in weights):
                        raise ValueError(f"{group}/{name}: веса должны быть целыми неотрицательными.")
                    if set(opt.get("weights", {})) - RARITIES.keys():
                        raise ValueError(f"{group}/{name}: неизвестная редкость в весах.")
                self.slots.append((group, name, bool(slot.get("required")), opts))

    # ==== ==== АРХИВ ИСПОЛЬЗОВАННЫХ ВЕРСИЙ ==== ====
    @staticmethod
    def _default_cache():
        return Path(__file__).resolve().parent.parents[2] / "data" / "gift_cards"

    @staticmethod
    def _hash_key(value):
        if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value):
            raise ValueError("Некорректная контрольная сумма ресурса карточки.")
        return value

    @classmethod
    def _archive_directory(cls, cache, recipe):
        return Path(cache) / "versions" / cls._hash_key(recipe["catalog_hash"])

    @classmethod
    def _has_archive(cls, cache, recipe):
        directory = cls._archive_directory(cache, recipe)
        hashes = [recipe["font_sha256"], *(layer["sha256"] for layer in recipe["layers"] if layer["sha256"] is not None)]
        objects = [directory / "objects" / cls._hash_key(key) for key in hashes]
        return (directory / "catalog.json").is_file() and all(path.is_file() for path in objects)

    @classmethod
    def for_recipe(cls, recipe, assets_dir=None, cache_dir=None):
        """Загрузка сохранённого каталога даже без действующей папки assets."""
        cache = Path(cache_dir or cls._default_cache())
        if cls._has_archive(cache, recipe):
            return cls(cls._archive_directory(cache, recipe), cache, _archived=True)
        return cls(assets_dir, cache)

    @staticmethod
    def _archive_file(path, data):
        """Один файл на контрольную сумму; атомарная запись без перезаписи другой версии."""
        if path.is_file():
            if path.read_bytes() != data:
                raise ValueError("Повреждён сохранённый ресурс карточки.")
            return
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = None
        try:
            with tempfile.NamedTemporaryFile(dir=path.parent, suffix=".tmp", delete=False) as f:
                tmp = Path(f.name)
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            tmp.replace(path)
        finally:
            if tmp is not None:
                tmp.unlink(missing_ok=True)

    def _resource_bytes(self, path, expected=None):
        if self._archived:
            path = self.assets / "objects" / self._hash_key(expected)
        data = path.read_bytes()
        if expected is not None and _digest(data) != expected:
            raise ValueError("Содержимое сохранённого ресурса карточки изменилось.")
        return data

    def archive_recipe(self, recipe):
        """Фиксируются только выбранные слои и шрифт, не черновые варианты.
        У одинаковых файлов в пределах версии один объект; изменения файлов
        без смены названия версии не перетирают уже сохранённые ресурсы.
        """
        if self._archived or recipe.get("schema") != 1 or recipe.get("catalog_hash") != self.catalog_hash or recipe.get("catalog_version") != self.version:
            raise ValueError("Нужна действующая версия каталога для сохранения рецепта.")
        font_data = self._resource_bytes(self.font, recipe["font_sha256"])
        _, _, signature = self._assemble(recipe["gift_code"], recipe["rarity"], recorded=recipe["layers"], archive=True)
        if signature != recipe["visual_signature"]:
            raise ValueError("Внешний вид сохранённой карточки не совпадает с рецептом.")
        directory = self._archive_directory(self.cache, recipe)
        self._archive_file(directory / "objects" / recipe["font_sha256"], font_data)
        self._archive_file(directory / "catalog.json", _json_bytes(self.catalog))

    def _path(self, relative, *, group=None):
        """Каталог не может ссылаться на посторонние файлы компьютера."""
        if not isinstance(relative, str) or not relative or "\\" in relative:
            raise ValueError("Пути в каталоге должны быть относительными, через /.")
        rel = Path(relative)
        if not rel.parts or rel.is_absolute() or ".." in rel.parts or (group and rel.parts[0] != group):
            raise ValueError("Недопустимый путь к ресурсу карточки.")
        path = (self.assets / rel).resolve()
        if not path.is_relative_to(self.assets) or (group and path.suffix.lower() != ".png"):
            raise ValueError("Ресурс находится вне каталога или не является PNG.")
        return path

    @staticmethod
    def _gift_key(gift_code, rarity):
        if not isinstance(gift_code, str) or not re.fullmatch(r"[a-z0-9_]{1,48}", gift_code):
            raise ValueError("Некорректный код подарка.")
        if gift_code in ("coal", "random"):
            raise ValueError("Уголь исключён; для случайного подарка передайте фактически выпавший вид.")
        if rarity not in RARITIES:
            raise ValueError("Неизвестная редкость карточки.")

    @staticmethod
    def _eligible(options, gift_code, rarity, tags, forbidden):
        for opt in options:
            if "gifts" in opt and gift_code not in opt["gifts"]:
                continue
            if "rarities" in opt and rarity not in opt["rarities"]:
                continue
            own_tags = set(opt.get("tags", ()))
            if (not set(opt.get("requires", ())) <= tags or
                    set(opt.get("excludes", ())) & tags or own_tags & forbidden):
                continue
            weight = opt.get("weights", {}).get(rarity, opt.get("weight", 1))
            if weight:
                yield opt, weight

    def _assemble(self, gift_code, rarity, *, rng=None, recorded=None, archive=False):
        """Общий порядок выбора и восстановления. Проверяется совместимость,
        совпадение рецепта с версией каталога и содержимое каждого слоя."""
        self._gift_key(gift_code, rarity)
        if (rng is None) == (recorded is None) or (rng is not None and (self._archived or archive)):
            raise ValueError("Нужен либо seed для действующего каталога, либо сохранённый рецепт.")
        if recorded is not None and len(recorded) != len(self.slots):
            raise ValueError("Неверное количество слоёв в рецепте.")
        art = Image.new("RGBA", self.size)
        tags, forbidden, layers = set(), set(), []
        for i, (group, slot, required, options) in enumerate(self.slots):
            candidates = list(self._eligible(options, gift_code, rarity, tags, forbidden))
            if rng is not None:
                if not candidates:
                    if required:
                        raise ValueError(f"Нет совместимого слоя: {group}/{slot}.")
                    opt = None
                else:
                    roll = rng.randrange(sum(w for _, w in candidates))
                    for opt, weight in candidates:
                        if roll < weight:
                            break
                        roll -= weight
            else:
                saved = recorded[i]
                if (saved["group"], saved["slot"]) != (group, slot):
                    raise ValueError("Неверный порядок слоёв в рецепте.")
                opt = next((o for o, _ in candidates if o["id"] == saved["id"]), None)
                if opt is None and (saved["id"] is not None or required or candidates):
                    raise ValueError(f"Слой из рецепта несовместим: {group}/{slot}.")
            item = {"group": group, "slot": slot, "id": None, "sha256": None}
            data = None
            if opt is not None:
                item["id"] = opt["id"]
                if opt.get("file") is not None:
                    path = self._path(opt["file"], group=group)
                    data = self._resource_bytes(path, recorded[i]["sha256"] if self._archived else None)
                    item["sha256"] = _digest(data)
                    with Image.open(io.BytesIO(data)) as img:
                        if img.format != "PNG" or img.size != self.size:
                            raise ValueError(f"Слой {group}/{opt['id']}: нужен PNG размера {self.size}.")
                        if group != "backgrounds" and "A" not in img.getbands() and "transparency" not in img.info:
                            raise ValueError(f"Слой {group}/{opt['id']}: нужен альфа-канал.")
                        art.alpha_composite(img.convert("RGBA"))
                tags.update(opt.get("tags", ()))
                forbidden.update(opt.get("excludes", ()))
            if recorded is not None and item != recorded[i]:
                raise ValueError(f"Содержимое слоя {group}/{slot} изменилось. Нужна сохранённая версия ресурсов.")
            if archive and data is not None:
                self._archive_file(self.cache / "versions" / self.catalog_hash / "objects" / item["sha256"], data)
            layers.append(item)
        signature = _digest(art.tobytes())
        return art, layers, signature

    def create_recipe(self, gift_code, name, rarity, *, seed=None):
        """Новый вариант оформления. Сохранять рецепт только при операции игры."""
        self._gift_key(gift_code, rarity)
        if not isinstance(name, str) or not name.strip() or len(name) > 160:
            raise ValueError("Некорректное название подарка.")
        seed = secrets.token_hex(16) if seed is None else str(seed)
        if not seed or len(seed) > 128:
            raise ValueError("Некорректный seed.")
        _, layers, signature = self._assemble(gift_code, rarity, rng=random.Random(seed))
        return {"schema": 1, "catalog_version": self.version, "catalog_hash": self.catalog_hash,
                "font_sha256": _digest(self.font.read_bytes()), "gift_code": gift_code, "name": name,
                "rarity": rarity, "seed": seed, "layers": layers, "visual_signature": signature}

    def _text(self, draw, key, text, font_data, color=None):
        spec = self.layout[key]
        fontsize = int(spec["size"])
        if fontsize < 10:
            raise ValueError("Слишком маленький размер шрифта.")
        while True:
            font = ImageFont.truetype(io.BytesIO(font_data), fontsize)
            if draw.textlength(text, font=font) <= int(spec["max_width"]):
                break
            if fontsize == 10:
                raise ValueError("Текст не помещается на карточке.")
            fontsize -= 1
        draw.text(tuple(spec["xy"]), text, font=font, anchor=spec["anchor"],
                  fill=color or spec["color"])

    def render(self, recipe, gift_id, *, preview=False):
        """PNG из рецепта. Для пробы — только поток в памяти, без кэша."""
        if type(gift_id) is not int or not 0 < gift_id <= 2**63 - 1:
            raise ValueError("Некорректный ID карточки.")
        if recipe.get("schema") != 1:
            raise ValueError("Неподдерживаемый формат рецепта.")
        code, rarity = recipe["gift_code"], recipe["rarity"]
        self._gift_key(code, rarity)
        key = _json_digest(recipe)
        path = self.cache / f"{code}_{gift_id:06d}_{key[:16]}.png"
        if not preview and path.is_file():
            try:
                with Image.open(path) as cached:
                    if (cached.format == "PNG" and
                            cached.info.get("recipe_sha256") == key and
                            cached.info.get("gift_id") == str(gift_id) and
                            cached.info.get("pixels_sha256") == _digest(cached.convert("RGBA").tobytes())):
                        return path
            except OSError:
                pass  # Повреждённый кэш восстанавливается из рецепта.
        if not preview and not self._archived and self._has_archive(self.cache, recipe):
            return self.for_recipe(recipe, self.assets, self.cache).render(recipe, gift_id)
        if (recipe.get("catalog_version") != self.version
                or recipe.get("catalog_hash") != self.catalog_hash):
            raise ValueError("Нужна прежняя версия каталога и шрифта карточки.")
        font_data = self._resource_bytes(self.font, recipe["font_sha256"])
        art, _, signature = self._assemble(code, rarity, recorded=recipe["layers"])
        if signature != recipe["visual_signature"]:
            raise ValueError("Внешний вид сохранённой карточки не совпадает с рецептом.")
        draw = ImageDraw.Draw(art)
        self._text(draw, "title", recipe["name"], font_data)
        label, color = RARITIES[rarity]
        self._text(draw, "rarity", label, font_data, color=color)
        self._text(draw, "id", f"#пробный{gift_id}" if preview else f"#{gift_id:06d}", font_data)
        if preview:
            stream = io.BytesIO()
            stream.name = f"gift_test_{gift_id}.png"
            art.save(stream, "PNG")
            stream.seek(0)
            return stream
        self.cache.mkdir(parents=True, exist_ok=True)
        meta = PngImagePlugin.PngInfo()
        meta.add_text("recipe_sha256", key)
        meta.add_text("gift_id", str(gift_id))
        meta.add_text("pixels_sha256", _digest(art.tobytes()))
        tmp = None
        try:
            with tempfile.NamedTemporaryFile(dir=self.cache, suffix=".png", delete=False) as f:
                tmp = Path(f.name)
                art.save(f, "PNG", pnginfo=meta)
            tmp.replace(path)
        finally:
            if tmp is not None:
                tmp.unlink(missing_ok=True)
        return path