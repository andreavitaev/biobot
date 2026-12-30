"""Bio War 4.4 | v12.1.beta1 · Статистика.
Регистрация создаёт только объект для текущей версии модуля.
Обновления Telegram, подключение SQLite и права принадлежат ядру.
"""
import hashlib
import json
import random
import re
from dataclasses import dataclass
from typing import Callable
from zoneinfo import ZoneInfoNotFoundError

# ===== ПАРАМЕТРЫ И ТЕКСТЫ =====
_TOP_KINDS = {"top_users": "U", "top_diseases": "D", "top_corps": "C"}
_PERIODS = {
    "seconds": "секунду", "minutes": "минуту", "hours": "час", "hours24": "сутки",
    "days": "день", "weeks": "неделю", "months": "месяц",
}

@dataclass(frozen=True, slots=True)
class Statistics:
    bot: object
    db_lock: object
    db_one: Callable
    db_all: Callable
    db_exec: Callable
    now: Callable
    period_start: Callable
    half: Callable
    unit: Callable
    escape: Callable
    emoji: Callable
    rp_emoji: Callable
    keyboard: Callable
    button: Callable
    icon_button: Callable
    settings_cb: Callable
    hint: Callable
    answer_hint: Callable
    edit: Callable
    blocked: Callable
    guard_game: Callable
    report: Callable
    rp_catalog: Callable
    rp_counts: Callable
    messages: Callable
    tops: dict
    duels: Callable
    chat_duels: Callable
    inline_duels: Callable
    article: Callable
    duel_thumb: str
    top_tag: str

    # === ПЕРИОДЫ И ЧИСЛО МЕСТ ===
    def message_args(self, args, chat_type=""):
        words = str(args or "").casefold().replace("ё", "е").split()
        limit = None
        if words and re.fullmatch(r"[0-9]+", words[0]):
            token = words.pop(0).lstrip("0")
            if not token:
                return None
            limit = int(token) if len(token) <= 2 else 31
            if limit > 30 and chat_type in ("group", "supergroup"):
                return None
            limit = min(30, limit)
        if not words:
            return limit, 1, "hours24", "сутки"
        label = " ".join(words)
        if label in ("вся", "весь"):
            return limit, 0, "all", "всё время"
        half = self.half(label)
        if half is not None:
            title, unit, amount = half
            return limit, amount, unit, title
        if len(words) != 1:
            return None
        unit = "hours24" if label in ("сутки", "суток") else self.unit(label)
        if unit in _PERIODS:
            return limit, 1, unit, _PERIODS[unit]
        return None

    @staticmethod
    def _top_limit(value):
        s = str(value or "").strip()
        if not s.isdecimal():
            return 30
        s = s.lstrip("0") or "0"
        return 100 if len(s) > 3 else max(1, min(100, int(s)))

    # === НОВОГОДНИЙ РЕЙТИНГ ===
    @staticmethod
    def render_santa_chart(daily,period,media_dir):
        """Суммарные подарки по календарным дням, с общим масштабом обеих частей."""
        import io
        from datetime import datetime,timedelta
        from pathlib import Path
        from PIL import Image,ImageDraw,ImageFont,ImageChops

        begin=datetime.fromtimestamp(int(period[0])).date()
        end=datetime.fromtimestamp(int(period[1])-1).date()
        days=(end-begin).days+1
        if days<1:
            raise ValueError("Некорректный период статистики.")
        per_panel=31
        panels=(days+per_panel-1)//per_panel
        if panels>22:
            raise ValueError("Для изображения по каждому дню период слишком длинный (более 682 дней).")
        width=1800
        panel_height=780 if panels==1 else min(680,(7980-240)//panels)
        height=1020 if panels==1 else 240+panels*panel_height
        supersample=2 if panels==1 else 1
        S=supersample
        media=Path(media_dir)
        with Image.open(media/"santa_bg.png") as bg:
            im=bg.convert("RGBA").resize((width*S,height*S),Image.Resampling.BICUBIC)
        draw=ImageDraw.Draw(im)
        def font(size,bold=False):
            faces=("DejaVuSans-Bold.ttf","segoeuib.ttf","arialbd.ttf","LiberationSans-Bold.ttf") if bold else (
                "DejaVuSans.ttf","segoeui.ttf","arial.ttf","LiberationSans-Regular.ttf")
            for face in faces:
                try:
                    return ImageFont.truetype(face,max(1,round(size*S)))
                except OSError:
                    pass
            raise OSError("Нет кириллического шрифта для статистики.")
        title_font=ImageFont.truetype(str(media/"miama.otf"),71*S)
        normal,bold,font_date=font(27),font(31,True),font(22)
        def text(x,y,value,face,fill,anchor="mm"):
            draw.text((round(x*S),round(y*S)),str(value),font=face,fill=fill,anchor=anchor)
        def rect(box,fill,r=0):
            coords=tuple(round(v*S) for v in box)
            if r:
                draw.rounded_rectangle(coords,radius=round(r*S),fill=fill)
            else:
                draw.rectangle(coords,fill=fill)
        def line(points,fill,w=1):
            draw.line([(round(x*S),round(y*S)) for x,y in points],fill=fill,width=max(1,round(w*S)))

        heading="Статистика новогоднего настроения"
        bbox=draw.textbbox((0,0),heading,font=title_font,anchor="lt")
        draw.text((round(width*S/2-(bbox[0]+bbox[2])/2),round(33*S-bbox[1])),
                  heading,font=title_font,fill=(248,231,184,255),anchor="lt")
        text(width/2,202,f"{begin:%d.%m.%Y} — {end:%d.%m.%Y}",normal,(218,232,218,255))
        values=[(begin+timedelta(days=i),*daily.get((begin+timedelta(days=i)).isoformat(),(0,0))) for i in range(days)]
        maximum=max(1,max(max(int(a),int(b)) for _,a,b in values))

        def icon_base(size,tint):
            px=max(8,round(size*3)); ico=Image.new("RGBA",(px,px)); g=ImageDraw.Draw(ico)
            def box(seq):
                return tuple(round(z*px) for z in seq)
            def rr(a,b,c,d):
                g.rounded_rectangle(box((a,b,c,d)),radius=max(1,round(.04*px)),fill=tint)
            g.ellipse(box((.19,.06,.47,.38)),outline=tint,width=max(2,round(px*.055)))
            g.ellipse(box((.53,.06,.81,.38)),outline=tint,width=max(2,round(px*.055)))
            g.line([box((.36,.30)),box((.50,.39)),box((.64,.30))],fill=tint,width=max(2,round(px*.042)))
            rr(.06,.37,.45,.50);rr(.55,.37,.94,.50)
            rr(.12,.54,.45,.91);rr(.55,.54,.88,.91)
            return ico

        def gift_pattern(xl,yt,xr,yb,upper,index):
            w=max(1,round((xr-xl)*S));h=max(1,round((yb-yt)*S))
            if h<11*S:
                return
            rng=random.Random(92041+index*137+(0 if upper else 911))
            motif=Image.new("RGBA",(w,h))
            amount=max(2,round(h/S/33))
            points=[]
            for j in range(amount):
                size=rng.uniform(14,32)
                y=(j+.5+rng.uniform(-.42,.42))*h/amount
                x=rng.uniform(w*.03,w*.97)
                points.append((x,y,size))
            points.extend((rng.uniform(w*.02,w*.98),rng.uniform(0,h),rng.uniform(10,20))
                          for _ in range(max(1,round(amount*.40))))
            rng.shuffle(points)
            for x,y,size in points:
                color=(255,255,255,rng.randint(80,130)) if upper else (191,140,38,rng.randint(75,125))
                size=max(8,min(size,w/S*.85))
                ico=icon_base(size,color).resize((max(1,round(size*S)),)*2,Image.Resampling.LANCZOS)
                ico=ico.rotate(rng.uniform(-65,65),resample=Image.Resampling.BICUBIC,expand=True)
                motif.alpha_composite(ico,(round(x-ico.width/2),round(y-ico.height/2)))
            mask=Image.new("L",(w,h));md=ImageDraw.Draw(mask)
            rad=min(round(6*S),w//2,h//2)
            if rad:
                md.rounded_rectangle((0,0,w-1,h-1),radius=rad,fill=255)
            else:
                md.rectangle((0,0,w-1,h-1),fill=255)
            if upper:
                md.rectangle((0,max(0,h-rad-1),w-1,h-1),fill=255)
            else:
                md.rectangle((0,0,w-1,min(h-1,rad)),fill=255)
            motif.putalpha(ImageChops.multiply(motif.getchannel("A"),mask))
            im.alpha_composite(motif,(round(xl*S),round(yt*S)))

        x0,x1=76,1724
        for panel in range(panels):
            offset=panel*per_panel
            chunk=values[offset:offset+per_panel]
            if panels==1:
                top_label,top,up,down,bottom,bottom_label=242,280,535,588,884,930
            else:
                y=240+panel*panel_height
                top_label=y+20;top=y+46;bottom=y+panel_height-56;bottom_label=bottom+24
                mid=(top+bottom)/2;up=mid-22;down=mid+22
            text(84,top_label,"ПОДАРЕНО",bold,(242,205,121,255),"lm")
            text(84,bottom_label,"ПОЛУЧЕНО",bold,(249,250,242,255),"lm")
            max_h=min(up-top,bottom-down)
            scale=max_h/maximum

            for ay,sign,ax,color in ((top_label,-1,x0+240,(242,205,121,255)),
                                     (bottom_label,1,x0+236,(249,250,242,255))):
                tip=ay+sign*10
                line([(ax,ay-sign*10),(ax,tip),(ax-6,tip-sign*7)],color,2)
                line([(ax,tip),(ax+6,tip-sign*7)],color,2)

            for j in (1,2,3):
                line([(x0,up-max_h*j/3),(x1,up-max_h*j/3)],(53,76,65,255))
                line([(x0,down+max_h*j/3),(x1,down+max_h*j/3)],(53,76,65,255))
            rect((x0,up,x1,down),(8,25,22,255))
            line([(x0,up),(x1,up)],(225,200,143,255),1.45)
            line([(x0,down),(x1,down)],(225,200,143,255),1.45)
            step=(x1-x0)/len(chunk)
            bw=min(48,step*.68)
            face=font_date
            while draw.textlength("31.12",font=face)>max(1,(step-4)*S):
                size=face.size/S
                if size<=10:
                    break
                face=font(size-1)
            for i,(day,sent,received) in enumerate(chunk):
                cx=x0+step*(i+.5);xl=cx-bw/2;xr=cx+bw/2
                for upper,value,base,color in ((True,int(sent),up,(214,167,76,255)),
                                               (False,int(received),down,(247,248,241,255))):
                    if value<=0:
                        continue
                    bar_h=max(1,value*scale)
                    yt,yb=(base-bar_h,base) if upper else (base,base+bar_h)
                    radius=min(6,bar_h/2,bw/2)
                    rect((xl,yt,xr,yb),color,r=radius)
                    if upper:
                        rect((xl,max(yt,yb-radius),xr,yb),color)
                    else:
                        rect((xl,yt,xr,min(yb,yt+radius)),color)
                    gift_pattern(xl,yt,xr,yb,upper,offset+i)
                text(cx,(up+down)/2,day.strftime("%d.%m"),face,(226,235,222,255))

        result=io.BytesIO()
        im.convert("RGB").resize((width,height),Image.Resampling.LANCZOS).save(result,format="PNG",optimize=True)
        result.seek(0)
        result.name="santa_mood.png"
        return result

    # === БАЗА ДАННЫХ И НАСТРОЙКИ РП ===
    def _actions(self) -> dict:
        items = {}
        for key, action in self.rp_catalog().items():
            if key != action["stats_key"] or not (action["stat1"] or action["stat2"]):
                continue
            if "stats_emoji" in action:
                action = dict(action, emoji=action["stats_emoji"], premium_id=action["stats_premium_id"])
            items[key] = action
        return items

    def _preferences(self, uid: int, operation: str = "", key: str = "") -> tuple[set, bool]:
        with self.db_lock:
            row = self.db_one(
                "SELECT selected_json, random_mode FROM rp_stats_settings WHERE user_id=?",
                (int(uid),)
            )
            selected = set()
            random_mode = True
            if row:
                try:
                    values = json.loads(row["selected_json"] or "[]")
                    if isinstance(values, list):
                        selected = {value for value in values if isinstance(value, str)}
                except (TypeError, ValueError):
                    pass
                random_mode = bool(int(row["random_mode"]))
            catalog = self.rp_catalog()
            selected = {catalog[k]["stats_key"] for k in selected if k in catalog}
            if not operation:
                return selected, random_mode
            actions = self._actions()
            if operation in ("toggle", "on", "off"):
                if key not in actions:
                    raise ValueError("📑 Действие больше недоступно в настройках статистики.")
                if operation == "on" or (operation == "toggle" and key not in selected):
                    selected.add(key)
                else:
                    selected.discard(key)
            elif operation == "all":
                selected.update(actions)
            elif operation == "none":
                selected.clear()
                random_mode = False
            elif operation == "random":
                random_mode = not random_mode
            elif operation in ("random_on", "random_off"):
                random_mode = operation == "random_on"
            else:
                raise ValueError("📑Неизвестная настройка РП-статистики.")
            self.db_exec(
                "INSERT INTO rp_stats_settings(user_id, selected_json, random_mode) VALUES (?,?,?) "
                "ON CONFLICT(user_id) DO UPDATE SET "
                "selected_json=excluded.selected_json, random_mode=excluded.random_mode",
                (int(uid), json.dumps(sorted(selected), ensure_ascii=False), int(random_mode)),
                commit=True
            )
            return selected, random_mode

    # === УЧЁТ И РАСЧЁТЫ ===
    def _rp_text(self, uid: int) -> str:
        actions = self._actions()
        selected, random_mode = self._preferences(uid)
        keys = [key for key in actions if key in selected]
        if random_mode:
            pool = keys or list(actions)
            keys = [random.choice(pool)] if pool else []
        lines = [
            self.emoji("📊") + " СТАТИСТИКА РП ДЕЙСТВИЙ:",
            "",
            "Эмодзи|Действие|Вы применили|На вас применили",
        ]
        if keys:
            counts = self.rp_counts(uid)
            lines.append("<blockquote expandable>")
            for key in keys:
                action = actions[key]
                sent, received = counts.get(key, (0, 0))
                emo = self.rp_emoji(action["emoji"], action["premium_id"])
                fields = [emo]
                if action["stat1"]:
                    fields.append(f'{self.escape(action["stat1"])}: {sent}')
                if action["stat2"]:
                    fields.append(f'{self.escape(action["stat2"])}: {received}')
                lines.append(" | ".join(fields))
            lines.append("</blockquote>")
        return "\n".join(lines)

    # === ТЕКСТЫ И КЛАВИАТУРЫ ===
    def rp_screen(self, uid: int, page: int = 1, *, from_settings=False, from_profile=False):
        actions = self._actions()
        items = list(actions.items())
        selected, random_mode = self._preferences(uid)
        page_size = 16
        pages = max(1, (len(items) + page_size - 1) // page_size)
        page = max(1, min(int(page), pages))
        start = (page - 1) * page_size
        lines = [self.emoji("⚙️") + " Параметры рп статистики", "", "<blockquote expandable>"]
        kb = self.keyboard()
        buttons = []
        tag = "RPSF" if from_profile else "RPSP" if from_settings else "RPS"
        prefix = f"{tag}:{int(uid)}:"
        for number, (key, action) in enumerate(items[start:start + page_size], start + 1):
            enabled = key in selected
            emo = self.rp_emoji(action["emoji"], action["premium_id"])
            lines.append(
                f'{number}. {emo} {self.escape(action["trigger"])} | {self.emoji("✅" if enabled else "❎")}'
            )
            token = hashlib.sha256(key.encode("utf-8")).hexdigest()[:16]
            buttons.append(self.button(
                str(number), callback_data=f"{prefix}t{token}:{page}",
                style="success" if enabled else "danger"
            ))
        if not items:
            lines.append("Пусто. Даже слишком...")
        lines.append("</blockquote>")
        if pages > 1:
            lines.append(f"Страница {page}/{pages}")
        for offset in range(0, len(buttons), 8):
            kb.row(*buttons[offset:offset + 8])
        controls = []
        if any(key not in selected for key in actions):
            controls.append(self.button(
                "Включить всё", callback_data=f"{prefix}all:{page}", style="success"
            ))
        if selected.intersection(actions) or random_mode:
            controls.append(self.button(
                "Отключить всё", callback_data=f"{prefix}none:{page}", style="danger"
            ))
        controls.append(self.icon_button(
            "🎲", callback_data=f"{prefix}random:{page}",
            style="success" if random_mode else "danger"
        ))
        kb.row(*controls)
        nav = []
        if page > 1:
            nav.append(self.button("‹", callback_data=f"{prefix}page:{page - 1}"))
        if page < pages:
            nav.append(self.button("›", callback_data=f"{prefix}page:{page + 1}"))
        if nav:
            kb.row(*nav)
        if from_profile:
            kb.add(self.button("❰ К профилю", callback_data=f"PRF:{uid}:open"))
        elif from_settings:
            kb.add(self.button("❰ К параметрам", callback_data=self.settings_cb(uid, "OPEN_SETTINGS")))
        return "\n".join(lines), kb

    # === ГРАФИКИ ===
    # ОБРАБОТЧИКИ КОМАНД
    def _message_top(self, message, args):
        private = message.chat.type == "private"
        spec = self.message_args(args, message.chat.type)
        if spec is None:
            self.bot.reply_to(message, self.hint(
                'Укажите число мест и период. В группе доступно от 1 до 30 мест. Примеры:«Топ 3…'
            ))
            return
        limit, number, unit, label = spec
        uid = int(message.from_user.id)
        end = int(getattr(message, "date", 0) or self.now())
        try:
            start = self.period_start(end, uid, number, unit)
        except (ZoneInfoNotFoundError, ValueError):
            self.bot.reply_to(message, self.hint('Не удалось прочитать часовой пояс', always_show=True))
            return
        heading = f"📊СТАТИСТИКА СООБЩЕНИЙ ЗА {self.escape(label.upper())}"
        text = self.messages(uid, message.chat.id, private, start, end, limit, heading)
        self.bot.reply_to(message, text, parse_mode="HTML", disable_web_page_preview=True)

    def _rp_settings(self, message, parsed):
        uid = int(message.from_user.id)
        arg = " ".join(str(parsed.args or "").split()).lower()
        if parsed.cmd == "rp_stats_settings" and arg in ("инфо", "информация"):
            self.bot.reply_to(
                message,
                "📑Подробнее по командам рп статистики."
                "\n\n🔸Открыть статистику рп: «<code>Био рп стата</code>», «<code>Био рп стат</code>», «<code>Био рпстат</code>», «<code>Био рпстата</code>»"
                "\n🔸Открыть настройки: «<code>Био рпсн</code>»"
                "\n🔸Изменить пункт: «<code>Био +рпсн</code>/<code>Био -рпсн</code>» + {название/номер}",
                parse_mode="HTML", disable_web_page_preview=True
            )
            return
        if parsed.cmd in ("rp_stats_settings_on", "rp_stats_settings_off"):
            enabled = parsed.cmd == "rp_stats_settings_on"
            if arg in ("все", "всё"):
                self._preferences(uid, "all" if enabled else "none")
            elif arg in ("рандом", "р", "случайность", "случайно", "случ", "слн"):
                self._preferences(uid, "random_on" if enabled else "random_off")
            else:
                actions = self._actions()
                keys = list(actions)
                key = ""
                if re.fullmatch(r"[0-9]+", arg):
                    number = int(arg) if len(arg) <= 8 else 0
                    if 1 <= number <= len(keys):
                        key = keys[number - 1]
                else:
                    action = self.rp_catalog().get(arg)
                    if action and action["stats_key"] in actions:
                        key = action["stats_key"]
                if not key:
                    self.bot.reply_to(message, self.hint('Укажите название или номер действия из настроек'))
                    return
                self._preferences(uid, "on" if enabled else "off", key)
        elif arg:
            self.bot.reply_to(message, self.hint('Подсказка по командам: «Био рпсн инфо»'))
            return
        text, kb = self.rp_screen(uid)
        if parsed.cmd in ("rp_stats_settings_on", "rp_stats_settings_off"):
            text = self.emoji("✅") + " Изменение сохранено\n\n" + text
        self.bot.reply_to(message, text, parse_mode="HTML", reply_markup=kb,
                     disable_web_page_preview=True)

    def command(self, message, parsed):
        cmd = parsed.cmd
        uid = int(message.from_user.id)
        if cmd == "message_stats":
            return self._message_top(message, parsed.args)
        if cmd.startswith("rp_stats_settings"):
            return self._rp_settings(message, parsed)
        if cmd == "rp_stats":
            return self.bot.reply_to(message, self._rp_text(uid), parse_mode="HTML",
                                     disable_web_page_preview=True, _no_pm_fallback=True)
        if cmd == "duel_stats":
            if message.chat.type == "private":
                text = self.duels(uid)
            else:
                title = (getattr(message.chat, "title", None) or "").strip()
                text = self.chat_duels(int(message.chat.id), title, uid)
            return self.bot.reply_to(message, text, parse_mode="HTML", disable_web_page_preview=True)
        kind = _TOP_KINDS[cmd.removesuffix("_chat")]
        cid = int(message.chat.id) if cmd.endswith("_chat") else 0
        text, kb = self.tops[kind](self._top_limit(parsed.args), cid)
        self.bot.reply_to(message, text, parse_mode="HTML", reply_markup=kb, disable_web_page_preview=True)

    def inline_duel(self, uid):
        try:
            return self.article(
                article_id=f"duel_stats_inline_{uid}", title="Дуэли",
                desc="Отправить в чат рейтинг дуэлянтов inline-режима",
                text=self.inline_duels(int(uid)), reply_markup=None, thumb_url=self.duel_thumb,
            )
        except Exception as exc:
            self.report("statistic.inline_duel", exc)
            return None

    # ОБРАБОТЧИКИ КНОПОК. 
    def _top_click(self, cq, parts):
        if len(parts) != 4 or parts[1] not in self.tops:
            return self.bot.answer_callback_query(cq.id)
        if not re.fullmatch(r"-?[0-9]{1,19}", parts[2]) or not re.fullmatch(r"[0-9]{1,3}", parts[3]):
            return self.bot.answer_callback_query(cq.id)
        cid = int(parts[2])
        inline = getattr(cq, "inline_message_id", None)
        msg = getattr(cq, "message", None)
        if not (msg or inline) or (cid and (inline or not msg or int(msg.chat.id) != cid)):
            return self.bot.answer_callback_query(cq.id)
        if self.guard_game(cq, int(cq.from_user.id), edit_current=False):
            return
        text, kb = self.tops[parts[1]](self._top_limit(parts[3]), cid)
        dest = {"inline_id": inline} if inline else {"chat_id": msg.chat.id, "msg_id": msg.message_id}
        self.bot.answer_callback_query(cq.id)
        self.edit(text=text, **dest, parse_mode="HTML", reply_markup=kb, disable_web_page_preview=True)

    def callback(self, cq):
        uid = int(cq.from_user.id)
        if self.blocked(uid):
            return self.bot.answer_callback_query(cq.id)
        parts = str(cq.data or "").split(":")
        if parts[0] == self.top_tag:
            return self._top_click(cq, parts)
        if (len(parts) != 4 or parts[0] not in ("RPS", "RPSP", "RPSF")
                or not parts[1].isdecimal() or not parts[3].isdecimal()):
            return self.bot.answer_callback_query(cq.id)
        if (not cq.message or cq.message.chat.type != "private"
                or int(parts[1]) != uid or int(cq.message.chat.id) != uid):
            return self.answer_hint(cq, self.hint(
                'Эти настройки доступны только в личных сообщениях бота'
            ), show_alert=True)
        operation, page = parts[2], int(parts[3])
        notice = ""
        if operation.startswith("t"):
            matches = [
                key for key in self._actions()
                if hashlib.sha256(key.encode("utf-8")).hexdigest()[:16] == operation[1:]
            ]
            if len(matches) != 1:
                self.answer_hint(cq, self.hint('Список действий изменился. Откройте настройки рп статистики заново'), show_alert=True)
                return
            self._preferences(uid, "toggle", matches[0])
        elif operation in ("all", "none", "random"):
            _, random_mode = self._preferences(uid, operation)
            if operation == "random":
                state = "включена. Да будет хаос!" if random_mode else "выключена. Просто выключена."
                notice = f"🎲 Случайность статистики {state}"
        elif operation != "page":
            self.bot.answer_callback_query(cq.id)
            return
        text, kb = self.rp_screen(
            uid, page,
            from_settings=parts[0] in ("RPSP", "RPSF"),
            from_profile=parts[0] == "RPSF"
        )
        self.bot.answer_callback_query(cq.id, text=notice, show_alert=False)
        self.edit(
            text=text, chat_id=cq.message.chat.id, msg_id=cq.message.message_id,
            parse_mode="HTML", reply_markup=kb, disable_web_page_preview=True
        )

def register(**services):
    """Создать экземпляр без новых потоков, подписок или подключений."""
    return Statistics(**services)