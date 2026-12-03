# Cercaveicoli LDA

Programma per cercare auto usate in Germania, Belgio, Francia e Spagna da un'unica pagina.

**Per installarlo su un PC:** scarica [Cercaveicoli.zip](https://github.com/Marco112344/cercaveicoli/raw/main/Cercaveicoli.zip), estrai la cartella e fai doppio clic su `Avvia.bat` (Windows) o `avvia.command` (Mac). Le istruzioni sono in `LEGGIMI.txt`.

Una volta installato si aggiorna da solo: a ogni avvio controlla `versione.json` in questa pagina e, se c'è una versione nuova, la scarica, la controlla e la installa.

In questi file non c'è nessuna chiave né password: le impostazioni di ogni PC restano su quel PC.

## Versione online (dal telefono, senza il PC acceso)

Lo stesso programma può girare su un piccolo server, protetto da una password che scegli tu. Con Render bastano pochi clic:

[![Deploy to Render](https://render.com/images/deploy-to-render-button.svg)](https://render.com/deploy?repo=https://github.com/Marco112344/cercaveicoli)

1. Premi il pulsante e accedi a Render (va bene l'account GitHub).
2. Quando chiede `CV_PASSWORD` scrivi una password di almeno 8 caratteri: servirà per entrare.
3. Premi il pulsante di conferma e aspetta che il servizio risulti attivo: l'indirizzo è quello che compare in alto (`https://...onrender.com`).

Per leggere anche i siti che rifiutano i server, nelle impostazioni del servizio (Environment) aggiungi `BRIGHTDATA_API_KEY` e `BRIGHTDATA_UNLOCKER_ZONE`. Dettagli e limiti in `LEGGIMI.txt`, sezione "VERSIONE ONLINE".
