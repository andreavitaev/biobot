"""Локальное оформление цитат для /q и /qg (Pillow)."""
from functools import lru_cache
from hashlib import blake2s
from io import BytesIO
import os
from pathlib import Path
import re
import unicodedata

from PIL import Image, ImageDraw, ImageFont, ImageOps

_MAX_IMAGE_BYTES = 12 * 1024 * 1024
_MAX_IMAGE_PIXELS = 16_000_000
_LANCZOS = Image.Resampling.LANCZOS
_NAME_COLORS = ("#73C7FF", "#FFA792", "#C3A5FF", "#99E1BB", "#FFCD89")
_BUTTON_COLORS = {
    "": ("#313549", "#52596D", "#EEF2FF"),
    "primary": ("#235C9B", "#5594CF", "#FFFFFF"),
    "success": ("#256A4A", "#4F9B76", "#FFFFFF"),
    "danger": ("#9F344A", "#CA6575", "#FFFFFF"),
}

def _open_image(data):
    if not data or len(data) > _MAX_IMAGE_BYTES:
        raise ValueError("Изображение отсутствует или занимает больше 12 МБ.")
    with Image.open(BytesIO(data), formats=("WEBP", "PNG", "JPEG", "GIF")) as src:
        if src.width * src.height > _MAX_IMAGE_PIXELS:
            raise ValueError("Изображение слишком большого размера.")
        return ImageOps.exif_transpose(src).convert("RGBA")

@lru_cache(maxsize=64)
def _font(size, bold, font_dir, mono=False):
    candidates = ("DejaVuSans-Bold.ttf", "segoeuib.ttf", "arialbd.ttf") if bold else (
        "DejaVuSans.ttf", "segoeui.ttf", "arial.ttf",
    )
    if mono:
        preferred = ("DejaVuSansMono-Bold.ttf", "consolab.ttf", "courbd.ttf") if bold else (
            "DejaVuSansMono.ttf", "consola.ttf", "cour.ttf",
        )
    else:
        preferred = ()
    folders = [font_dir, "/usr/share/fonts/truetype/dejavu", Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"]
    for filenames in (preferred, candidates):
        for folder in folders:
            if folder is None:
                continue
            for filename in filenames:
                try:
                    return ImageFont.truetype(str(Path(folder) / filename), size)
                except OSError:
                    continue
    raise OSError("Для цитат нужен DejaVu Sans. Установите fonts-dejavu-core или укажите папку шрифтов.")

@lru_cache(maxsize=4)
def _emoji_font(font_dir):
    folders = [font_dir, "/usr/share/fonts/truetype/noto", Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"]
    for folder in folders:
        if folder is None:
            continue
        for filename in ("NotoColorEmoji.ttf", "seguiemj.ttf"):
            for size in (109, 128, 64, 32):
                try:
                    return ImageFont.truetype(str(Path(folder) / filename), size)
                except OSError:
                    continue
    return None

def _emoji_chunks(text):
    """Отделить последовательности emoji от обычных кусочков текста."""
    def starts_emoji(char):
        cp = ord(char)
        return (0x1F000 <= cp <= 0x1FAFF or 0x2600 <= cp <= 0x27BF
                or 0x2300 <= cp <= 0x23FF
                or char in "©®™↔↕↖↗↘↙↩↪‼⁉Ⓜ▪▫▶◀⤴⤵⬅⬆⬇⬛⬜⭐⭕〰〽㊗㊙")

    start = i = 0
    while i < len(text):
        char = text[i]
        if char in "0123456789#*":
            match = re.match(r"[0-9#*]\ufe0f?\u20e3", text[i:i + 3])
            end = i + len(match[0]) if match else i
        elif starts_emoji(char):
            end = i + 1
            if (0x1F1E6 <= ord(char) <= 0x1F1FF and end < len(text)
                    and 0x1F1E6 <= ord(text[end]) <= 0x1F1FF):
                end += 1
            while end < len(text):
                cp = ord(text[end])
                if cp in (0xFE0E, 0xFE0F) or 0x1F3FB <= cp <= 0x1F3FF or 0xE0020 <= cp <= 0xE007F:
                    end += 1
                elif cp == 0x200D and end + 1 < len(text) and starts_emoji(text[end + 1]):
                    end += 2
                else:
                    break
        else:
            end = i
        if end > i:
            if start < i:
                yield False, text[start:i]
            yield True, text[i:end]
            start = i = end
        else:
            i += 1
    if start < len(text):
        yield False, text[start:]

@lru_cache(maxsize=256)
def _emoji_image(text, size, font_dir):
    font = _emoji_font(font_dir)
    if font is None:
        return None
    try:
        left, top, right, bottom = font.getbbox(text)
        if right <= left or bottom <= top or right - left > 1200 or bottom - top > 500:
            return None
        image = Image.new("RGBA", (right - left, bottom - top))
        ImageDraw.Draw(image).text((-left, -top), text, font=font, fill="#eeeeee", embedded_color=True)
        box = image.getbbox()
        if not box:
            return None
        image = image.crop(box)
        image.thumbnail((size, size), _LANCZOS)
        return image
    except (OSError, ValueError):
        return None

class _Text:
    def __init__(self, size, font_dir, bold=False, mono=False, icons=None):
        self.font = _font(size, bold, font_dir, mono)
        self.font_dir = font_dir
        self.size = size
        self.step = round(size * 1.28)
        self.icons = {}
        for marker, original in (icons or {}).items():
            icon = original.copy()
            dim = round(self.size * 0.98)
            icon.thumbnail((dim, dim), _LANCZOS)
            self.icons[marker] = icon

    def pieces(self, text):
        parts = re.split(r"([\U000f0000-\U000ffffd])", text) if self.icons else (text,)
        for part in parts:
            custom = self.icons.get(part)
            if custom is not None:
                yield part, custom, custom.width + 2
                continue
            for emoji, value in _emoji_chunks(part):
                icon = _emoji_image(value, round(self.size * 0.98), self.font_dir) if emoji else None
                yield value, icon, (icon.width + 2 if icon else self.font.getlength(value))

    def width(self, text):
        return sum(width for _, _, width in self.pieces(text))

    def draw(self, image, x, y, text, color):
        draw = ImageDraw.Draw(image)
        for value, icon, width in self.pieces(text):
            if icon:
                image.alpha_composite(icon, (round(x), y + (self.step - icon.height) // 2))
            else:
                draw.text((round(x), y + self.size), value, fill=color, font=self.font, anchor="ls")
            x += width

    @staticmethod
    def _units(text):
        units = []
        for emoji, value in _emoji_chunks(text):
            if emoji:
                units.append(value)
                continue
            for char in value:
                if units and unicodedata.combining(char):
                    units[-1] += char
                else:
                    units.append(char)
        return units

    def ellipsis(self, text, width):
        if self.width(text) <= width:
            return text
        units = self._units(text)
        lo, hi = 0, len(units)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self.width("".join(units[:mid]).rstrip() + "…") <= width:
                lo = mid
            else:
                hi = mid - 1
        return "".join(units[:lo]).rstrip() + "…"

    def wrap(self, text, width):
        """Перенести полный текст, включая длинные слова и пустые строки."""
        result = []
        for paragraph in text.split("\n"):
            line = ""
            for token in re.findall(r"\s+|\S+", paragraph):
                if self.width(line + token) <= width:
                    line += token
                    continue
                if line:
                    result.append(line)
                    line = ""
                if self.width(token) <= width:
                    line = token
                    continue
                units = self._units(token)
                offset = 0
                while offset < len(units):
                    step = 1
                    while (offset + step <= len(units)
                           and self.width("".join(units[offset:offset + step])) <= width):
                        step *= 2
                    lo, hi = 1, min(step, len(units) - offset)
                    while lo < hi:
                        mid = (lo + hi + 1) // 2
                        if self.width("".join(units[offset:offset + mid])) <= width:
                            lo = mid
                        else:
                            hi = mid - 1
                    part = "".join(units[offset:offset + lo])
                    offset += lo
                    if offset < len(units):
                        result.append(part)
                    else:
                        line = part
            result.append(line)
        return result

def _clean_text(value, limit=None):
    text = str(value or "").replace("\r\n", "\n").replace("\r", "\n").replace("\t", " ")
    text = "".join(ch for ch in text if ch == "\n" or unicodedata.category(ch) not in ("Cc", "Cs"))
    return text if limit is None else text[:limit]

def _name_color(name):
    value = blake2s(name.encode("utf-8"), digest_size=1).digest()[0]
    return _NAME_COLORS[value % len(_NAME_COLORS)]

def _draw_avatar(image, avatar, name, point, font_dir):
    x, y = point
    size = 74
    try:
        mugshot = ImageOps.fit(_open_image(avatar), (size, size), _LANCZOS)
    except (OSError, ValueError, Image.DecompressionBombError):
        mugshot = Image.new("RGBA", (size, size), _name_color(name))
        glyph = _Text(32, font_dir, bold=True)
        letter = (name.removeprefix("@")[:1] or "?").upper()
        glyph.draw(mugshot, round((size - glyph.width(letter)) / 2), 17, letter, "#172133")
    mask = Image.new("L", (size, size))
    ImageDraw.Draw(mask).ellipse((0, 0, size - 1, size - 1), fill=255)
    mugshot.putalpha(mask)
    image.alpha_composite(mugshot, (x, y))

def _quote_card_parts(card, font_dir, emoji_assets):
    reply = card.get("reply") or {}
    buttons = [item for row in (card.get("buttons") or [])[:8] for item in row[:8]]
    fields = [card, reply, *(item for item in buttons if isinstance(item, dict))]
    taken = set("".join(str(field.get("text") or "") for field in fields))
    used = dict.fromkeys(eid for field in fields for _, _, eid, _ in field.get("emoji_spans", ())
                         if eid in emoji_assets)
    free = (chr(cp) for cp in range(0xF0000, 0xFFFFE) if chr(cp) not in taken)
    markers = {}
    icons = {}
    for eid, marker in zip(used, free):
        markers[eid] = marker
        icons[marker] = emoji_assets[eid]

    def with_icons(field):
        raw = str(field.get("text") or "")
        output = []
        pos = 0
        for start, end, eid, _ in field.get("emoji_spans", ()):
            marker = markers.get(eid)
            if marker and pos <= start < end <= len(raw):
                output.append(raw[pos:start] + marker)
                pos = end
        output.append(raw[pos:])
        return "".join(output)

    name_text = _Text(32, font_dir, bold=True)
    body_text = _Text(35, font_dir, icons=icons)
    button_text = _Text(24, font_dir, bold=True, icons=icons)
    reply_name = _Text(24, font_dir, bold=True)
    reply_body = _Text(24, font_dir, icons=icons)
    inner_max = 566
    name = _clean_text(card.get("name"), 100).strip().replace("\n", " ") or "Пользователь"
    name = name_text.ellipsis(name, inner_max)
    body = _clean_text(with_icons(card))
    r_name = reply_name.ellipsis(_clean_text(reply.get("name"), 100).replace("\n", " "), inner_max - 36)
    r_lines = reply_body.wrap(_clean_text(with_icons(reply)), inner_max - 36) if reply else []
    media = None
    if card.get("media"):
        try:
            media = _open_image(card["media"])
            media.thumbnail((inner_max, 300), _LANCZOS)
        except (OSError, ValueError, Image.DecompressionBombError):
            if not body:
                body = "[Изображение недоступно]"
    if not body and not media:
        body = "[Сообщение без текста]"
    lines = body_text.wrap(body, inner_max) if body else []
    content = [name_text.width(name), *(body_text.width(line) for line in lines), 138]
    if reply:
        content += [max(reply_name.width(r_name), *(reply_body.width(line) for line in r_lines)) + 36]
    if media:
        content.append(media.width)
    button_rows = []
    for row in (card.get("buttons") or [])[:8]:
        buttons = []
        for raw in row[:8]:
            item = raw if isinstance(raw, dict) else {"text": raw}
            label = _clean_text(with_icons(item), 200).replace("\n", " ").strip()
            if item.get("link"):
                label += " ↗"
            icon = emoji_assets.get(item.get("icon_id"))
            if icon is not None:
                icon = icon.copy()
                icon.thumbnail((23, 23), _LANCZOS)
            elif item.get("icon"):
                try:
                    icon = _open_image(item["icon"])
                    icon.thumbnail((23, 23), _LANCZOS)
                except (OSError, ValueError, Image.DecompressionBombError):
                    pass
            style = str(item.get("style") or "").lower()
            if label or icon:
                buttons.append((label, _BUTTON_COLORS.get(style, _BUTTON_COLORS[""]), icon))
        if buttons:
            button_rows.append(buttons)
            largest = max(button_text.width(label) + (icon.width + 4 if icon else 0)
                          for label, _, icon in buttons)
            content.append(min(inner_max, len(buttons) * (largest + 24) + (len(buttons) - 1) * 5))
    width = round(max(content) + 0.5)
    text_x = 119
    bubble_x = 96
    bubble_w = width + 46
    button_h, button_gap = 39, 5

    def page_height(reply_lines, has_media, body_lines, rows):
        y = 18 + name_text.step
        if reply_lines:
            y += reply_name.step + reply_body.step * len(reply_lines) + 18
        if has_media:
            y += media.height + 10
        y += body_text.step * len(body_lines)
        return max(93, y + 17) + (button_h + button_gap) * len(rows) + 8

    def draw_page(reply_lines, has_media, body_lines, rows):
        keyboard_h = (button_h + button_gap) * len(rows)
        total_h = page_height(reply_lines, has_media, body_lines, rows)
        height = total_h - keyboard_h - 8
        canvas = Image.new("RGBA", (bubble_x + bubble_w + 12, total_h))
        draw = ImageDraw.Draw(canvas)
        draw.rounded_rectangle((bubble_x, 0, bubble_x + bubble_w - 1, height - 1), radius=35,
                               fill="#292637", outline="#5D566D", width=2)
        draw.polygon(((bubble_x + 4, height - 23), (bubble_x - 11, height - 1),
                      (bubble_x + 35, height - 1), (bubble_x + 21, height - 23)), fill="#292637")
        _draw_avatar(canvas, card.get("avatar"), name, (5, height - 74), font_dir)
        y = 14
        name_text.draw(canvas, text_x, y, name, _name_color(name))
        y += name_text.step + 4
        if reply_lines:
            block_h = reply_name.step + reply_body.step * len(reply_lines) + 13
            draw.rounded_rectangle((text_x, y, text_x + width, y + block_h - 1),
                                   radius=13, fill="#353951")
            draw.rounded_rectangle((text_x, y + 2, text_x + 5, y + block_h - 3),
                                   radius=3, fill=_name_color(r_name))
            reply_name.draw(canvas, text_x + 16, y + 6, r_name or "Ответ", _name_color(r_name))
            for index, line in enumerate(reply_lines):
                reply_body.draw(canvas, text_x + 16, y + 6 + reply_name.step + index * reply_body.step, line, "#D9DDEF")
            y += block_h + 5
        if has_media:
            canvas.alpha_composite(media, (text_x, y + 2))
            y += media.height + 10
        for line in body_lines:
            body_text.draw(canvas, text_x, y, line, "#FAF8FF")
            y += body_text.step
        for ri, buttons in enumerate(rows):
            row_y = height + button_gap + ri * (button_h + button_gap)
            slots = bubble_w - (len(buttons) - 1) * button_gap
            for ci, (label, palette, icon) in enumerate(buttons):
                x0 = bubble_x + round(ci * slots / len(buttons)) + ci * button_gap
                x1 = bubble_x + round((ci + 1) * slots / len(buttons)) + ci * button_gap
                fill, outline, ink = palette
                draw.rounded_rectangle((x0, row_y, x1 - 1, row_y + button_h - 1), radius=9,
                                       fill=fill, outline=outline)
                icon_span = icon.width + (4 if label else 0) if icon else 0
                room = x1 - x0 - 10 - icon_span
                label = button_text.ellipsis(label, room) if room >= button_text.width("…") else ""
                total = icon_span + button_text.width(label)
                tx = round(x0 + (x1 - x0 - total) / 2)
                if icon:
                    canvas.alpha_composite(icon, (tx, row_y + (button_h - icon.height) // 2))
                button_text.draw(canvas, tx + icon_span, row_y + (button_h - button_text.step) // 2, label, ink)
        return canvas

    def piece(args):
        w = bubble_x + bubble_w + 12
        h = page_height(*args)
        return (w, h, lambda: draw_page(*args))

    all_args = (r_lines, bool(media), lines, button_rows)
    if page_height(*all_args) <= 12_000:
        yield piece(all_args)
        return

    units = ([("reply", line) for line in r_lines]
             + ([("media", media)] if media else [])
             + [("body", line) for line in lines]
             + [("buttons", row) for row in button_rows])
    reply_lines, body_lines, rows, has_media = [], [], [], False
    for kind, value in units:
        next_reply = reply_lines + [value] if kind == "reply" else reply_lines
        next_body = body_lines + [value] if kind == "body" else body_lines
        next_rows = rows + [value] if kind == "buttons" else rows
        next_media = has_media or kind == "media"
        if page_height(next_reply, next_media, next_body, next_rows) > 12_000:
            yield piece((reply_lines, has_media, body_lines, rows))
            reply_lines = [value] if kind == "reply" else []
            body_lines = [value] if kind == "body" else []
            rows = [value] if kind == "buttons" else []
            has_media = kind == "media"
        else:
            reply_lines, body_lines, rows, has_media = next_reply, next_body, next_rows, next_media
    yield piece((reply_lines, has_media, body_lines, rows))

def _quote_columns(parts, gap=8):
    columns = [[]]
    height = 0
    for part in parts:
        _, h, _ = part
        top = height + gap if columns[-1] else 0
        if top + h > 12_000:
            columns.append([])
            top = 0
        columns[-1].append((top, part))
        height = top + h
    return columns

def _quote_canvas(parts):
    columns = _quote_columns(parts)
    widths = [max(part[0] for _, part in column) for column in columns]
    gap = 24
    width = sum(widths) + gap * (len(columns) - 1)
    height = max(y + part[1] for column in columns for y, part in column)
    factor = min(1.0, 16_000 / max(width, height), (16_000_000 / (width * height)) ** 0.5)
    canvas = Image.new("RGBA", (max(1, round(width * factor)), max(1, round(height * factor))))
    x = 0
    for column, column_width in zip(columns, widths):
        for y, (w, h, draw_part) in column:
            bubble = draw_part()
            if factor < 1:
                w = max(1, round((x + w) * factor) - round(x * factor))
                h = max(1, round((y + h) * factor) - round(y * factor))
                bubble = bubble.resize((w, h), _LANCZOS)
            canvas.alpha_composite(bubble, (round(x * factor), round(y * factor)))
        x += column_width + gap
    return canvas

def render_quote(cards, font_dir=None, *, emoji_assets=None):
    """Вернуть читаемый WebP-стикер либо одно прозрачное PNG без обрезки."""
    if not 1 <= len(cards) <= 10:
        raise ValueError("Выберите от 1 до 10 сообщений.")
    font_dir = str(font_dir) if font_dir else None
    decoded = {}
    for eid, data in (emoji_assets or {}).items():
        try:
            image = _open_image(data)
            box = image.getchannel("A").getbbox()
            if box:
                image = image.crop(box)
                image.thumbnail((64, 64), _LANCZOS)
                decoded[eid] = image
        except (OSError, ValueError, Image.DecompressionBombError):
            pass
    parts = [part for card in cards for part in _quote_card_parts(card, font_dir, decoded)]
    canvas = _quote_canvas(parts)
    if len(parts) == len(cards) and max(canvas.size) <= 1040:
        factor = 512 / max(canvas.size)
        dimensions = (max(1, round(canvas.width * factor)), max(1, round(canvas.height * factor)))
        sticker = canvas.resize(dimensions, _LANCZOS)
        for options in ({"lossless": True, "method": 4}, {"quality": 85}, {"quality": 64}, {"quality": 40}):
            stream = BytesIO()
            sticker.save(stream, format="WEBP", **options)
            if stream.tell() <= 512 * 1024:
                return stream.getvalue()
    while True:
        stream = BytesIO()
        canvas.save(stream, format="PNG", optimize=True)
        if stream.tell() <= 6 * 1024 * 1024:
            return stream.getvalue()
        canvas.thumbnail(tuple(max(1, round(side * 0.75)) for side in canvas.size), _LANCZOS)

# Оформление групп цитат (/qg).
_QUOTE_AVATAR = Path(__file__).resolve().parents[1] / "data" / "quote_avatar.png"

@lru_cache(maxsize=8)
def _quote_group_logo(path, modified_ns, size):
    try:
        if path.stat().st_size > _MAX_IMAGE_BYTES:
            return None
        icon = _open_image(path.read_bytes())
        box = icon.getchannel("A").getbbox()
        if not box:
            return None
        icon = icon.crop(box)
        icon.thumbnail((size, size), _LANCZOS)
        return icon
    except (OSError, ValueError, Image.DecompressionBombError):
        return None

def render_group(title, rows, font_dir=None):
    """Собрать PNG с прозрачным полем и сеткой, где None — пустой слот."""
    font_dir = str(font_dir) if font_dir else None
    title = _clean_text(title, 120).strip().replace("\n", " ")
    if not title or not 1 <= len(rows) <= 5 or any(not 1 <= len(row) <= 5 for row in rows):
        raise ValueError("Нужно название и от 1 до 5 рядов по 1–5 слотов.")
    count = sum(sticker is not None for row in rows for sticker in row)
    if not 1 <= count <= 20:
        raise ValueError("В группе должно быть от 1 до 20 стикеров.")

    columns = max(map(len, rows))
    gap, pad = 18, 45
    item_w, item_h = 344, 242
    step_x = item_w + gap
    grid_w = columns * step_x - gap
    row_heights = [item_h] * len(rows)
    items = []
    for ri, row in enumerate(rows):
        for ci, binary in enumerate(row):
            if binary is None:
                continue
            end = ri + 1
            while end < len(rows) and ci < len(rows[end]) and rows[end][ci] is None:
                end += 1
            sticker = _open_image(binary)
            box = sticker.getbbox()
            if not box:
                raise ValueError("Один из стикеров полностью прозрачный.")
            sticker = sticker.crop(box)
            if end > ri + 1 and sticker.height > sticker.width:
                wanted_h = round(sticker.height * item_w / sticker.width)
                required = min(7200, wanted_h)
                available = sum(row_heights[ri:end]) + (end - ri - 1) * gap
                if required > available:
                    extra, rest = divmod(required - available, end - ri)
                    for index in range(ri, end):
                        row_heights[index] += extra + (index - ri < rest)
            if sticker.width > item_w:
                sticker = sticker.resize((item_w, max(1, round(sticker.height * item_w / sticker.width))),
                                         _LANCZOS)
            items.append((ri, ci, end, sticker))
    pixel_limit = 15_000_000 // (max(405, grid_w) + 2 * pad)
    budget_h = pixel_limit - (2 * pad + 68) - (len(row_heights) - 1) * gap
    if sum(row_heights) > budget_h:
        factor = budget_h / sum(row_heights)
        row_heights = [max(item_h, int(h * factor)) for h in row_heights]
    grid_h = sum(row_heights) + (len(row_heights) - 1) * gap
    width = max(405, grid_w) + 2 * pad
    frame_bottom = 2 * pad + grid_h
    height = frame_bottom + 68
    grid_x = (width - grid_w) // 2

    title_text = _Text(34, font_dir, bold=True, mono=True)
    try:
        logo = _quote_group_logo(_QUOTE_AVATAR, _QUOTE_AVATAR.stat().st_mtime_ns, 48)
    except OSError:
        logo = None

    prompt = "> "
    logo_w = logo.width + 12 if logo else 0
    title = title_text.ellipsis(title, width - 110 - logo_w - title_text.width(prompt))
    title_w = round(title_text.width(prompt + title))
    tab_width = max(210, title_w + logo_w + 64)
    tab_left = width - 26 - tab_width
    outline = (
        (7, 39), (37, 9), (width - 37, 9), (width - 8, 39),
        (width - 8, frame_bottom - 32), (width - 23, frame_bottom - 15),
        (width - 23, height - 26), (width - 40, height - 9),
        (tab_left + 20, height - 9), (tab_left, height - 29),
        (tab_left, frame_bottom - 12), (35, frame_bottom - 12),
        (7, frame_bottom - 40),
    )
    scale = 2 if width * height < 3_000_000 else 1
    frame = Image.new("RGBA", (width * scale, height * scale))
    draw = ImageDraw.Draw(frame)
    outline_hi = [(x * scale, y * scale) for x, y in outline]
    draw.line(outline_hi + outline_hi[:1], fill="#19543C", width=7 * scale, joint="curve")
    draw.line(outline_hi + outline_hi[:1], fill="#50F393", width=2 * scale, joint="curve")

    # Короткие внутренние риски напоминают разметку терминала.
    for x in (46, 56, 66):
        draw.line((x * scale, 19 * scale, (x + 4) * scale, 19 * scale),
                  fill="#36C97A", width=2 * scale)
    draw.line(((width - 75) * scale, 19 * scale, (width - 46) * scale, 19 * scale),
              fill="#36C97A", width=2 * scale)
    image = frame.resize((width, height), _LANCZOS) if scale != 1 else frame

    title_x = width - 50 - title_w
    label_y = frame_bottom + 22
    if logo:
        image.alpha_composite(logo, (title_x - logo_w, label_y - 10 + (48 - logo.height) // 2))
    title_text.draw(image, title_x, label_y - 6, prompt + title, "#65FFA0")

    for ri, ci, end, sticker in items:
        span_h = sum(row_heights[ri:end]) + (end - ri - 1) * gap
        if end > ri + 1 and sticker.height > sticker.width:
            ratio = min(item_w / sticker.width, span_h / sticker.height)
            sticker = sticker.resize((max(1, round(sticker.width * ratio)),
                                      max(1, round(sticker.height * ratio))), _LANCZOS)
        else:
            sticker.thumbnail((item_w, span_h), _LANCZOS)
        x = grid_x + ci * step_x + (item_w - sticker.width) // 2
        y = pad + sum(row_heights[:ri]) + ri * gap + (span_h - sticker.height) // 2
        image.alpha_composite(sticker, (x, y))

    output = BytesIO()
    image.save(output, format="PNG", optimize=True)
    return output.getvalue()