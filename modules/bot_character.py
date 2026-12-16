"""Характер BioWar. Подключается через register, без второго обработчика Telegram."""
import os
import random
import re
import threading
import unicodedata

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
    # Положительные ответы могут иметь собственные ключи в разделе [ответ].
    praise = set(cfg["похвала"]) | {("хорош",), ("хорошая",), ("хороший",)}
    cfg["положительные"] = {"правила":[]}
    cfg["оскорбления"] = {"правила":[]}
    for keys,answers in cfg["правила"]:
        positive = [k for k in keys if k in praise]
        negative = [k for k in keys if k not in praise]
        if positive:
            cfg["положительные"]["правила"].append((positive,answers))
        if negative:
            cfg["оскорбления"]["правила"].append((negative,answers))
    cfg["слова_похвалы"] = sorted(praise,key=len,reverse=True)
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

# = Выделение обращений к боту =
def _bw_address_words(statement,addresses):
    text = unicodedata.normalize("NFKC",statement).casefold().replace("ё","е")
    words = re.findall(r"[^\W_]+|[\ue000,]", text)
    for phrase in addresses:
        for j in range(len(words)-len(phrase),-1,-1):
            if words[j]==phrase[0] and tuple(words[j:j+len(phrase)])==phrase:
                words[j:j+len(phrase)] = [_BW_ME]
    return words

# = Проверка адресата =
def _bw_match_statement(words, cfg, direct):
    if not words or (not direct and _BW_ME not in words):
        return
    tokens, breaks = [], set()
    for w in words:
        if w==",":
            breaks.add(len(tokens))
        else:
            tokens.append(w)
    for keys,answers in cfg["правила"]:
        for i,word in enumerate(tokens):
            for phrase in keys:
                if word!=phrase[0]:
                    continue
                end = i+1
                for part in phrase[1:]:
                    # «Иди ты на хуй» подходит к уже заданному «иди на хуй».
                    if word in ("иди","пошел","пошла","идите","пошли"):
                        while end<len(tokens) and tokens[end]!=part and tokens[end] in (
                            "ты","вы","же","ж","ка","уже","давай","просто","пожалуйста",_BW_ME
                        ):
                            end += 1
                    if end>=len(tokens) or tokens[end]!=part:
                        break
                    end += 1
                else:
                    left,right = tokens[:i],tokens[end:]
                    if "не" in left[-4:] or right[:1]==["не"]:
                        continue
                    if _BW_ME in left:
                        at = len(left)-1-left[::-1].index(_BW_ME)
                        if at in breaks:
                            left = left[at:]
                    if "ты" in left:
                        k = len(left)-1-left[::-1].index("ты")
                        if any(w not in _BW_LEAD and w!=_BW_ME for w in left[:k]):
                            continue
                        if any(w not in _BW_LEAD and w!=_BW_ME and not w.endswith(("но","мо","во","ски"))
                               and w not in ("сегодня","вчера","иногда","редкостный","редкая","редкий")
                               for w in left[k+1:]):
                            continue
                    elif any(w!=_BW_ME and w not in _BW_LEAD for w in left):
                        continue
                    if right and end not in breaks and right[0]!=_BW_ME and right[0] not in _BW_LEAD:
                        if word not in ("иди","пошел","пошла","отвали","отъебись","заткнись"):
                            continue
                    if _BW_ME not in tokens[:end] and not direct:
                        until = right[:right.index(_BW_ME)]
                        if any(w not in _BW_LEAD for w in until):
                            continue
                    if phrase in (("сука",),("хуйня",),("говно",),("тварь",)):
                        if "ты" not in left and any(w in left for w in ("за","какая","какой","что","че")):
                            continue
                        if not (_BW_ME in tokens or "ты" in tokens or (direct and not left and not right)):
                            continue
                        if right and right[0]!=_BW_ME and "ты" not in left and _BW_ME not in left:
                            continue
                    return random.choice(answers)

# = Разбор сочетаний похвалы и оскорблений =
def _bw_tone_words(words,cfg):
    # Работаем с копией. Оригинальные слова нужны для ответа на обычную похвалу.
    result = list(words)
    positive = False
    for key in cfg["слова_похвалы"]:
        for i in range(len(result)-len(key),-1,-1):
            if tuple(result[i:i+len(key)])==key:
                positive = True
                del result[i:i+len(key)]
    if positive:
        links = {"хоть","хотя","пусть","но","однако","зато","впрочем","равно","тем","менее"}
        result = [w for w in result if w not in links]
    return result,positive

# ==== Подключение к боту ====
class BotCharacter:
    def __init__(self, *, bot, dictionary_path, identity, refresh, live_sender, extract,
                 parse_rp, strip_prefix, phrases_on, blocked, escape, report):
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

    # = Выбор реакции =
    def choose(self, message, rp=None):
        if not self.live_sender(message):
            return
        raw, entities = self.extract(message)
        if not raw.strip() or raw.lstrip().startswith(("/",".","+","-","!мрп")):
            return
        reply = getattr(message,"reply_to_message",None)
        author = getattr(reply,"from_user",None)
        bot_id, bot_title, bot_username = self.identity()
        if not bot_id and getattr(author,"is_bot",False):
            self.refresh()
            bot_id, bot_title, bot_username = self.identity()
        direct = bool(bot_id and getattr(author,"id",None)==bot_id)
        cfg = self.dictionary()
        if not cfg or _bw_contains(_bw_words(raw),cfg["исключения"]):
            return
        text = _bw_character_text(raw, entities, bot_id, bot_username)
        addresses = sorted(set(filter(None, cfg["обращения"]+[_bw_words(bot_title)])),key=len,reverse=True)
        if not direct and _BW_ME not in text and not _bw_contains(_bw_words(text),addresses):
            return
        if rp is None:
            rp = self.parse_rp(raw, message.from_user.id)
        if rp[0]:
            if reply and not direct:
                return
            text = self.strip_prefix(text.partition("\n")[0])
            if re.match(r"^(?:id)?\d+(?:\s|$)",rp[1],re.I):
                return
        pending = False
        carry = False
        friendly = None
        for statement in re.split(r"[.!?;\n]+",text):
            if not statement.strip():
                continue
            if re.search(r"@[A-Za-z0-9_]+",statement):
                pending = carry = False
                continue
            words = _bw_address_words(statement,addresses)
            if pending or (carry and words and words[0] in ("но","однако","хоть","хотя","зато","ты")):
                words.insert(0,_BW_ME)
            pending = _BW_ME in words and all(w in (_BW_ME,",","эй","ну") for w in words)
            if pending:
                carry = False
                continue
            core,praise = _bw_tone_words(words,cfg)
            if carry:
                core = [w for w in core if w not in ("но","однако","хоть","хотя","зато")]
            carry = praise and _BW_ME in words
            answer = _bw_match_statement(core,cfg["оскорбления"],direct)
            if answer:
                if answer[0]=="text" and not self.phrases_on(message.chat.id):
                    return False
                return answer
            if praise and not friendly:
                friendly = _bw_match_statement(words,cfg["положительные"],direct)
        return friendly

    # = Отправка ответа =
    def retort(self, message, rp=None):
        key = None
        sent = None
        try:
            answer = self.choose(message,rp)
            if answer is False:
                return True
            if not answer or self.blocked(message.from_user.id):
                return False
            with self.lock:
                tag = (message.chat.id,message.message_id)
                if tag in self.spoken:
                    return True
                key = tag
                self.spoken[key] = 1
                if len(self.spoken)>1024:
                    self.spoken.pop(next(iter(self.spoken)))
            kind,value,caption = answer
            options = {}
            if getattr(message,"message_thread_id",None):
                options["message_thread_id"] = message.message_thread_id
            if kind=="text":
                sent = self.bot.reply_to(message,self.escape(value),parse_mode="HTML",**options)
            else:
                options["reply_to_message_id"] = message.message_id
                if caption:
                    options.update(caption=self.escape(caption),parse_mode="HTML")
                sent = getattr(self.bot,"send_"+kind)(message.chat.id,value,**options)
            return True
        except Exception as exc:
            self.report("modules.bot_character.reply", exc)
            return key is not None  # не запускать РП вместо неотправленной реплики
        finally:
            if key is not None and sent is None:
                with self.lock:
                    self.spoken.pop(key,None)

# = Регистрация экземпляра для одного бота =
def register(**services):
    return BotCharacter(**services)