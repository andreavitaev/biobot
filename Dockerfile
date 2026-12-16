FROM python:3.13-slim

WORKDIR /app

ENV PYTHONUNBUFFERED=1
ENV PYTHONDONTWRITEBYTECODE=1

RUN echo "BIOWAR_CUSTOM_DOCKERFILE_ACTIVE"
RUN python --version
RUN apt-get update && apt-get install -y --no-install-recommends fonts-dejavu-core fonts-noto-color-emoji && rm -rf /var/lib/apt/lists/*

COPY requirements.txt .

RUN python -m pip install --no-cache-dir -r requirements.txt

RUN python -c "import telebot; print('BIOWAR_TELEBOT_OK')"

COPY . .

CMD ["python", "biobot.py"]
