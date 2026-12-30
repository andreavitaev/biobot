"""Характер BioWar. Подключается через register, без второго обработчика Telegram."""
import os
import re
import random
import threading
import unicodedata
from functools import lru_cache

# ==== ==== ХАРАКТЕР БОТА ==== ====

# ==== Словарь ответов ====
_BW_MEDIA = {"photo","animation","video","audio","voice","video_note","sticker","document"}

# = Нормализация обращений =
def _bw_words(text):
    raw = unicodedata.normalize("NFKC",str(text or "")).casefold().replace("ё","е")
    return tuple(re.findall(r"[^\W_]+",raw))

# = Разбор разделов и ответов =
def _bw_read_dictionary(data):
    cfg = {"обращения":[], "похвала":[], "исключения":[], "правила":[]}
    section = ""
    for n,line in enumerate(data.splitlines(),1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            section = line[1:-1].strip().casefold()
            if section=="ответ":
                cfg["правила"].append(([],[]))
            elif section not in ("обращения","похвала","исключения"):
                raise ValueError(f"bot_character.txt · неизвестный раздел в строке {n}")
            continue
        if not section:
            raise ValueError(f"bot_character.txt · нет заголовка перед строкой {n}")
        if section!="ответ":
            cfg[section].extend(filter(None,(_bw_words(x) for x in line.split("|"))))
            continue
        keys,answers = cfg["правила"][-1]
        kind,sep,body = line.partition("|")
        kind,body = kind.strip().casefold(),body.strip()
        if not sep or not body:
            raise ValueError(f"bot_character.txt · нет значения в строке {n}")
        if kind=="ключи":
            keys.extend(filter(None,(_bw_words(x) for x in body.split("|"))))
        elif kind=="text":
            answers.append((kind,body.replace("\\n","\n"),""))
        elif kind in _BW_MEDIA:
            fid,_,caption = body.partition("|")
            fid,caption = fid.strip(),caption.strip().replace("\\n","\n")
            if (not re.fullmatch(r"[A-Za-z0-9_=-]+",fid) or fid=="FILE_ID"
                    or (caption and kind in ("sticker","video_note"))):
                raise ValueError(f"bot_character.txt · проверьте ID и подпись в строке {n}")
            answers.append((kind,fid,caption))
        else:
            raise ValueError(f"bot_character.txt · неизвестный тип ответа в строке {n}")
    if not cfg["правила"] or not cfg["похвала"] or any(not k or not v for k,v in cfg["правила"]):
        raise ValueError("bot_character.txt · нужны похвала, ключи и варианты ответов.")
    # Для каждого первого слова запоминаем полные ключи и порядок разделов.
    praise = set(cfg["похвала"]) | {("хорош",), ("хорошая",), ("хороший",), ("солнышко",)}
    cfg["индекс"] = {}
    for order, (keys, answers) in enumerate(cfg["правила"]):
        answers = frozenset(answers)
        for phrase in dict.fromkeys(keys):
            entry = (phrase in praise, order, phrase, answers)
            cfg["индекс"].setdefault(phrase[0], []).append(entry)
    return cfg

# ==== Обращения, контекст и РП ====
# = Поиск цельной фразы =
def _bw_contains(words,phrases):
    return any(words[i:i+len(p)]==p for p in phrases for i,w in enumerate(words) if w==p[0])

_BW_ME = "\ue000"
_BW_LEAD = set("""
    эй ой эх ох да а ну вот же блин бля блять блядь фу и просто опять какой какая
    такой такая вообще ваще боже что конечно походу реально совсем полный очень
    сука конченый ебаный сраный гребаный долбаный кусок настолько самый прямо
    как че чо почему за все таки пипец хах ахах еще уже снова точно явно правда
    видимо похоже только наверное короче там ага прям капец слышь слушай
    тупой бестолковый иди пошел пошла на нахуй хуй отвали заткнись ка ты
    пожалуйста теперь даже значит невероятно крайне действительно то пиздец
    ах ух охренеть давай ведь ж наконец какойто хватит
    привет алло але кстати здравствуй здрасте господи слышишь
""".split())

# = Исключение цитат и чужих упоминаний =
def _bw_character_text(raw, entities, bot_id, bot_username):
    # У Telegram смещения указаны в единицах UTF-16, в том числе после эмодзи.
    data = raw.replace(_BW_ME, " ").encode("utf-16-le")
    spans = []
    for e in entities:
        kind = getattr(e,"type","")
        if kind == "text_mention":
            mine = bot_id and getattr(getattr(e,"user",None),"id",None)==bot_id
            replacement = _BW_ME if mine else "@other"
        elif kind in ("blockquote","expandable_blockquote","code","pre","url","text_link","email"):
            replacement = "."
        else:
            continue
        spans.append((2*e.offset, 2*(e.offset+e.length), replacement))
    # Если цитата содержит ссылку, скрываем весь объединённый фрагмент.
    merged = []
    for start, end, repl in sorted(spans):
        if merged and start < merged[-1][1]:
            lo, hi, _ = merged.pop()
            start, end, repl = lo, max(hi,end), "."
        merged.append((start,end,repl))
    for start,end,repl in reversed(merged):
        data = data[:start] + (" "+repl+" ").encode("utf-16-le") + data[end:]
    text = data.decode("utf-16-le","replace")
    text = re.sub(r'«[^»]*»|"[^"]*"|“[^”]*”|„[^“]*“|`[^`]*`|(?:https?://|tg://|www\.)\S+', " . ", text)
    me = (bot_username or "").lstrip("@")
    if me:
        text = re.sub(r"(?<!\w)@"+re.escape(me)+r"(?!\w)", " "+_BW_ME+" ", text, flags=re.I)
    return text.strip()

# = Адресат и границы фраз =
_OTHER = "@other"
_GAPS = {",", ":", ";", ".", "!", "?", "…", "\n", "—", "–"}
_TOKEN = re.compile(r"@[a-z0-9_]+|[^\W_]+|[\ue000,:;.!?…\n—–]")
_ASIDE = re.compile(
    r"\bя\b(?:[\s,.:!…?—–-]+(?:же|ж|тебе|уже|ведь|снова|еще|прямо|просто|так|раз)){0,5}"
    r"[\s,.:!…?—–-]+(?:сказал[аи]?|говорил[аи]?|говорю|повторяю|повторил[аи]?|пишу|написал[аи]?|спрашиваю)\b"
)
_SECOND = {"ты", "вы", "тебе", "вам", "тебя", "вас"}
_OTHERS = set("""
    я мы меня мне мной нас нам он она они оно его ее их ему ей им него нее них
    та те этот эта этого эту эти кто чел человек парень девушка
    автор админ друг подруга сосед игрок хозяин разработчик
""".split())
_CONTRAST = {"а", "но", "зато", "однако", "впрочем"}
_PARTICLES = set("""
    и еще тоже а но зато однако впрочем хоть хотя даже уж же такой такая самый просто
    считаю думаю походу вообще точно сейчас реально совсем полный полная тот еще
    очень редкий редкостный сегодня вчера иногда ну что за да ни разу никакой
    как какой какая ты вы ли будто оказывается стал стала оказался оказалась
""".split())
_INSERT = {"ты","вы","же","ж","ка","уже","давай","просто","пожалуйста",_BW_ME}
_DIRECT_VERBS = {"иди","пошел","пошла","идите","пошли"}
_AMBIGUOUS = {("сука",), ("хуйня",), ("говно",), ("тварь",)}
_REPORT = {"сказал","сказала","сказали","написал","написала","назвал","назвала",
           "обозвал","обозвала","цитирую","называть","называют","обзывают"}


def _bw_tokens(text, addresses):
    text = unicodedata.normalize("NFKC", text).casefold().replace("ё", "е")
    # «Я сказала» обозначает говорящего. Отдельное «я» оставляем для фразы «я дурак».
    text = _ASIDE.sub(" ", text)
    tokens, cuts, stops = [], set(), set()
    for token in _TOKEN.findall(text):
        if token in _GAPS:
            cuts.add(len(tokens))
            if token in (".", "!", "?", "…", ";", "\n"):
                stops.add(len(tokens))
            continue
        if token.startswith("@") or re.fullmatch(r"(?:id)?\d{5,}", token):
            token = _OTHER
        tokens.append(token)
    # Сначала многословные обращения из файла. После замены пересчитываем границы.
    out, borders, ends = [], set(), set()
    i = 0
    while i < len(tokens):
        if i in cuts:
            borders.add(len(out))
        if i in stops:
            ends.add(len(out))
        for phrase in addresses:
            if tokens[i] == phrase[0] and tuple(tokens[i:i + len(phrase)]) == phrase:
                out.append(_BW_ME)
                i += len(phrase)
                break
        else:
            out.append(tokens[i])
            i += 1
    return out, borders, ends

# = Поиск ключей без подстрок и без повторного ответа =
def _bw_hits(tokens, index, normal):
    for i, word in enumerate(tokens):
        if word in (_BW_ME, _OTHER):
            continue
        entries = index.get(word, ())
        for positive, order, phrase, answers in entries:
            j = i + 1
            for part in phrase[1:]:
                if word in _DIRECT_VERBS:
                    while j < len(tokens) and tokens[j] != part and tokens[j] in _INSERT:
                        j += 1
                if j >= len(tokens) or tokens[j] != part:
                    break
                j += 1
            else:
                yield (i, j, positive, order, phrase, answers)
        if any(len(item[2]) == 1 for item in entries):
            continue
        base, _ = normal(word)
        if base and base != word:
            for positive, order, phrase, answers in index.get(base, ()):
                if len(phrase) == 1:
                    yield (i, i + 1, positive, order, phrase, answers)

def _bw_directed(tokens, cuts, stops, direct, start, end, phrase, covered, normal):
    lo, hi = max(0, start - 12), min(len(tokens), end + 8)
    left = tokens[lo:start]
    right = tokens[end:hi]

    before = next((k for k in range(start - 1, lo - 1, -1)
                   if tokens[k] in (_BW_ME, _OTHER)), None)
    after = next((k for k in range(end, hi) if tokens[k] in (_BW_ME, _OTHER)), None)
    prefix = before is not None and tokens[before] == _BW_ME
    suffix = after is not None and tokens[after] == _BW_ME

    if prefix:
        prefix = sum(k in stops for k in range(before + 1, start + 1)) <= 1

    if suffix:
        suffix = (after - end <= 4 and not any(k in stops for k in range(end, after + 1))
                  and not any(w in _OTHERS for w in tokens[end:after]))

    if not (direct or prefix or suffix or _BW_ME in tokens[start:end]):
        return False

    if before is not None and tokens[before] == _OTHER and not suffix:
        if not any(k in stops for k in range(before + 1, start + 1)):
            return False

    if after is not None and tokens[after] == _OTHER:
        if not any(k in stops for k in range(end, after + 1)):
            return False

    boundary = next((k for k in range(start, lo, -1)
                     if k in cuts or tokens[k - 1] in _CONTRAST), lo)
    local = tokens[boundary:start]
    if any(w in ("не", "ни") for w in local[-4:]) or (
            start and tokens[start - 1] in {"не", "ни"}):
        return False
    if right and end not in cuts:
        if right[0] in {"я", "мы", "он", "она", "они", "не"}:
            return False
        if end not in covered and right[0] not in _SECOND and normal(right[0])[1] == "NAME":
            return False
    if any(w in _REPORT for w in local[-5:]):
        return False

    for k in range(start - 1, max(lo, start - 7) - 1, -1):
        if k + 1 in stops:
            break
        w = tokens[k]
        if w == _BW_ME:
            break
        if w in _SECOND:
            if k > 0 and k in cuts and k not in stops and normal(tokens[k - 1])[1] == "NAME":
                return False
            break
        if w in _CONTRAST:
            break
        if k in covered:
            continue
        if w in _OTHERS or w == _OTHER:
            return False
        if w in _PARTICLES or w in _BW_LEAD:
            continue
        _, kind = normal(w)
        if kind in ("NOUN", "NPRO", "NAME"):
            return False
        if not kind and k == start - 1 and k + 1 not in cuts and not any(x in _SECOND for x in local):
            if w not in {"мой", "моя", "наш", "наша", "такой", "такая"} and not w.endswith(
                    ("но", "мо", "во", "ски", "ый", "ий", "ая", "ой", "ее", "ое")):
                return False
        if k in cuts:
            break

    if phrase in _AMBIGUOUS and not any(w in _SECOND for w in left + right):
        if any(w in ("за", "какая", "какой", "что", "че") for w in local):
            return False
        if not (prefix or suffix) and (left or right):
            return False
    return True

# ==== Подключение к боту ====
class BotCharacter:
    def __init__(self, *, bot, dictionary_path, identity, refresh, live_sender, extract,
                 parse_rp, strip_prefix, phrases_on, blocked, escape, report, get_morph=None):
        self.bot = bot
        self.path = dictionary_path
        self.identity = identity
        self.refresh = refresh
        self.live_sender = live_sender
        self.extract = extract
        self.parse_rp = parse_rp
        self.strip_prefix = strip_prefix
        self.phrases_on = phrases_on
        self.blocked = blocked
        self.escape = escape
        self.report = report
        self.lock = threading.RLock()
        self.cache = {}
        self.spoken = {}
        self.history = {}  # chat_id → блокировка, последние отправки, границы кругов
        self.get_morph = get_morph
        self.normal = lru_cache(maxsize=2048)(self._normal)

    # = Чтение словаря при изменении файла =
    def dictionary(self):
        with self.lock:
            cache = self.cache
            try:
                st = os.stat(self.path)
                stamp = (st.st_mtime_ns,st.st_size)
            except OSError:
                return None
            if cache.get("stamp")!=stamp:
                cache["stamp"] = stamp
                try:
                    with open(self.path,encoding="utf-8-sig") as f:
                        cache["data"] = _bw_read_dictionary(f.read())
                except (OSError,ValueError) as exc:
                    self.report("modules.bot_character.dictionary", exc)
            return cache.get("data")

    # = Словоформы без отправки текста сторонним сервисам =
    def _normal(self, word):
        if not self.get_morph or not re.fullmatch(r"[а-я]{2,40}", word):
            return "", ""
        try:
            analyzer = self.get_morph()
            if analyzer is None or not analyzer.word_is_known(word):
                return "", ""
            variants = analyzer.parse(word)
            if not variants:
                return "", ""
            entry = variants[0]
            if any(tag in entry.tag for tag in ("Name", "Surn", "Patr")):
                return "", "NAME"
            pos = str(entry.tag.POS or "")
            if pos in ("NOUN", "ADJF", "ADJS"):
                return entry.normal_form.casefold().replace("ё", "е"), pos
            return "", pos or ""
        except Exception as error:

            self.report("modules.bot_character.morph", error)
            return "", ""

    # = Подходящие реакции =
    def _matching_answers(self, message, rp=None):
        if not self.live_sender(message) or not self.phrases_on(message.chat.id):
            return
        raw, entities = self.extract(message)
        if not raw.strip() or re.match(r"^(?:/|\+|!мрп\b)", raw.lstrip(), re.I):
            return
        reply = getattr(message, "reply_to_message", None)
        author = getattr(reply, "from_user", None)
        bot_id, bot_title, bot_username = self.identity()
        if not bot_id and getattr(author, "is_bot", False):
            self.refresh()
            bot_id, bot_title, bot_username = self.identity()
        direct = bool(bot_id and getattr(author, "id", None) == bot_id)
        if (not reply and message.chat.type == "private"
                and message.chat.id == message.from_user.id):
            if rp is None:
                rp = self.parse_rp(raw, message.from_user.id)
            direct = not rp[0]
        cfg = self.dictionary()
        if not cfg:
            return
        text = _bw_character_text(raw, entities or (), bot_id, bot_username)
        addresses = sorted(set(filter(None, cfg["обращения"] + [_bw_words(bot_title)])),
                           key=len, reverse=True)
        if not direct and _BW_ME not in text and not _bw_contains(_bw_words(text), addresses):
            return
        if rp is None:
            rp = self.parse_rp(raw, message.from_user.id)
        if rp[0]:
            if reply and not direct:
                return

            text = self.strip_prefix(text.partition("\n")[0])
            if re.match(r"^(?:id)?\d+(?:\s|$)", rp[1] or "", re.I):
                return
        if _bw_contains(_bw_words(raw), cfg["исключения"]):
            return
        words, cuts, stops = _bw_tokens(text, addresses)
        if not words or (not direct and _BW_ME not in words):
            return
        hits = list(_bw_hits(words, cfg["индекс"], self.normal))
        covered = {k for i, j, *_ in hits for k in range(i, j)}

        hits.sort(key=lambda hit: (hit[2], hit[3], hit[0], -len(hit[4])))
        for i, j, positive, order, phrase, answers in hits:
            if _bw_directed(words, cuts, stops, direct, i, j, phrase, covered, self.normal):
                return answers

    # = Выбор без повторов и отправка =
    def retort(self, message, rp=None):
        key = sent = None
        try:
            answers = self._matching_answers(message, rp)
            if not answers or self.blocked(message.from_user.id):
                return False
            cid = message.chat.id
            with self.lock:
                tag = (cid, message.message_id)
                if tag in self.spoken:
                    return True
                key = tag
                self.spoken[key] = 1
                if len(self.spoken) > 1024:
                    self.spoken.pop(next(iter(self.spoken)))
                if cid not in self.history:
                    self.history[cid] = (threading.Lock(), {}, {})
                gate, used, rounds = self.history[cid]

            with gate:
                if not self.phrases_on(cid):
                    return False
                start = rounds.get(answers, 0)
                available = [a for a in answers if used.get(a, 0) <= start]
                if not available:

                    start = max(used[a] for a in answers)
                    available = [a for a in answers if used[a] != start] or list(answers)
                answer = random.choice(available)
                kind, value, caption = answer
                options = {}
                if getattr(message, "message_thread_id", None):
                    options["message_thread_id"] = message.message_thread_id
                if kind == "text":
                    sent = self.bot.reply_to(message, self.escape(value), parse_mode="HTML",
                                             _no_pm_fallback=True, **options)
                else:
                    options["reply_to_message_id"] = message.message_id
                    if caption:
                        options.update(caption=self.escape(caption), parse_mode="HTML")
                    sent = getattr(self.bot, "send_" + kind)(cid, value, **options)
                if sent:
                    used[answer] = max(used.values(), default=0) + 1
                    rounds[answers] = start
                return True
        except Exception as exc:
            self.report("modules.bot_character.reply", exc)
            return key is not None  # не запускать РП вместо неотправленной реплики
        finally:
            if key is not None and not sent:
                with self.lock:
                    self.spoken.pop(key, None)

# = Регистрация экземпляра для одного бота =
def register(**services):
    return BotCharacter(**services)
