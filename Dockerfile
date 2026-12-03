# Cercaveicoli LDA, versione online: lo stesso programma su un server, dietro una password.
# Vedi LEGGIMI.txt, "VERSIONE ONLINE". La password e l'eventuale chiave Bright Data NON stanno qui:
# si scrivono nelle impostazioni del servizio (CV_PASSWORD, BRIGHTDATA_API_KEY, BRIGHTDATA_UNLOCKER_ZONE).
FROM python:3.12-slim
RUN useradd --create-home --uid 10001 app
WORKDIR /app
COPY server.py index.html cacert.pem ./
ENV CV_CLOUD=1 CV_NO_BROWSER=1 CV_NO_UPDATE=1 PYTHONUNBUFFERED=1 XDG_DATA_HOME=/tmp/cercaveicoli
USER app
EXPOSE 10000
CMD ["python", "server.py"]
