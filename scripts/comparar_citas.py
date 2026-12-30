# ============================================================
# Comparar las citas de los archivos Lean con el texto vigente
# Author: Daniel Sanchez
# Purpose: Buscar cada texto citado en los comentarios de los archivos Lean
#          (bloques "> ..." y frases entre comillas) en dos textos de cada
#          norma: el texto vigente consolidado (copias de Lexis: Código del
#          Trabajo con reformas hasta el 2026-04-09, Constitución hasta el
#          2024-05-30) y el texto original del Registro Oficial. Una cita que
#          solo está en el original quedó desactualizada por una reforma.
#          Las citas con "[...]" se parten en fragmentos y se busca cada uno.
#          También comprueba que la cita esté en el artículo que nombra el
#          comentario donde aparece ("Art. 7, numeral 2:" o "Arts. 442 y
#          444"); si el comentario no nombra ninguno, cuentan los que nombra
#          el encabezado del archivo.
#          La comparación es por palabras: se ignoran mayúsculas, puntuación,
#          saltos de línea, guiones de corte de palabra, pies de página y las
#          notas de reforma entre paréntesis.
# Inputs:  LeyesEcuador/<carpeta>/*.lean de cada norma en `norms`
#          data/raw/comparacion/*.pdf (pdftotext), data/texto/*.txt
#          data/reformas/<norma>.txt: reformas posteriores al consolidado
# Outputs: data/verificacion-citas.csv
# ============================================================

# %% 0. Setup
import csv
import logging
import re
import subprocess
from io import StringIO
from pathlib import Path

from articulos_citas import (
    apply_reforms,
    article_order,
    cited_articles,
    collect_quotes,
    contains,
    labor_claims,
    read_reforms,
    rulings_heading,
    split_labor_articles,
    to_words,
)

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("comparar_citas")

project_root = Path(__file__).resolve().parent.parent
text_dir = project_root / "data" / "texto"
reform_dir = project_root / "data" / "reformas"
current_dir = project_root / "data" / "raw" / "comparacion"
output_path = project_root / "data" / "verificacion-citas.csv"

# Una entrada por norma: carpeta de sus módulos Lean y PDF del texto vigente
# en data/raw/comparacion/. Para sumar una ley basta agregar su línea. Fuera
# de la Constitución, los artículos se identifican como en el Código del
# Trabajo ("47.1", "innumerado-tras-16-1").
norms = {
    "constitucion-2008": ("Constitucion", "constitucion-lexis-2024.pdf"),
    "codigo-trabajo": ("CodigoTrabajo", "codigo-trabajo-lexis-2026.pdf"),
    "codigo-tributario": ("CodigoTributario", "codigo-tributario-lexis-2025.pdf"),
    "logjcc": ("LOGJCC", "logjcc-lexis-2023.pdf"),
    "ley-seguridad-social": (
        "LeySeguridadSocial",
        "ley-seguridad-social-lexis-iess-2025.pdf",
    ),
    "coip": ("COIP", "coip-defensoria-2026.pdf"),
    "cootad": ("COOTAD", "cootad-lexis-2026.pdf"),
    "losep": ("LOSEP", "losep-edicioneslegales-2026.pdf"),
    "codigo-civil": ("CodigoCivil", "codigo-civil-lexis-2025.pdf"),
    "lodc": ("DefensaConsumidor", "lodc-lexis-2022.pdf"),
    "lorhuaa": ("RecursosHidricos", "lorhuaa-edicioneslegales-2026.pdf"),
    "lomh": ("MovilidadHumana", "lomh-edicioneslegales-2025.pdf"),
    "ley-companias": ("LeyCompanias", "ley-companias-lexis-2025.pdf"),
    "cogep": ("COGEP", "cogep-lexis-senadi-2026.pdf"),
    "codigo-democracia": ("CodigoDemocracia", "codigo-democracia-lexis-tce-2025.pdf"),
    "lrti": ("RegimenTributario", "lrti-ediciones-legales-espol-2026.pdf"),
    "irbp": ("ImpuestoBotellas", "decreto-ley-877-sri-2023.pdf"),
    "comf": ("CodigoMonetario", "comf-lexis-bce-2025.pdf"),
    "lopd": ("Discapacidades", "lopd-edicioneslegales-2025.pdf"),
    "coplafip": ("Coplafip", "coplafip-lexis-2025.pdf"),
    "lopdp": ("LOPDP", "lopdp-lexis-cpccs-2021.pdf"),
    "losncp": ("ContratacionPublica", "losncp-edicioneslegales-2025.pdf"),
    "locge": ("Contraloria", "locge-edicioneslegales-2026.pdf"),
    "loes": ("EducacionSuperior", "loes-lexis-unemi-2026.pdf"),
    "logidc": ("IdentidadCivil", "logidc-lexis-cc-2024.pdf"),
    "lorcpm": ("PoderDeMercado", "lorcpm-lexis-sce-2026.pdf"),
    "inquilinato": ("Inquilinato", "inquilinato-edicioneslegales-2025.pdf"),
    "propiedad-horizontal": (
        "PropiedadHorizontal",
        "propiedad-horizontal-edicioneslegales-2025.pdf",
    ),
    "cona": ("Ninez", "cona-edicioneslegales-2026.pdf"),
    "coa": ("COA", "coa-edicioneslegales-2026.pdf"),
    "lofl": ("FuncionLegislativa", "lofl-edicioneslegales-2026.pdf"),
    "cofj": ("CodigoFuncionJudicial", "cofj-edicioneslegales-2026.pdf"),
    "lopc": ("ParticipacionCiudadana", "lopc-edicioneslegales-2024.pdf"),
    "lotttsv": ("Transito", "lotttsv-lexis-bomberosquito-2026.pdf"),
    "loei": ("Educacion", "loei-edicioneslegales-2025.pdf"),
    "lotaip": ("LOTAIP", "lotaip-lexis-rmpplayas-2025.pdf"),
    "copci": ("COPCI", "copci-lexis-aduana-2026.pdf"),
    "codigo-comercio": ("CodigoComercio", "codigo-comercio-lexis-rmpplayas-2025.pdf"),
    "coam": ("CodigoAmbiente", "coam-lexis-epmhvr-2021.pdf"),
}
# Saltos de numeración mayores que cinco: en la Ley de Seguridad Social, el
# Título VIII (Arts. 255 a 273) se derogó sin dejar encabezados; en el Código
# Tributario, el COGEP derogó los Arts. 229 a 278 (R.O.-S. 506, 22-V-2015).
# En la Ley de Compañías, los Arts. 423 a 428 se derogaron sin dejar encabezados.
# En el COOTAD, los Arts. 364 a 413 se derogaron sin dejar encabezados.
# En el Código de la Niñez, la ley de alimentos sustituyó los Arts. 126 a 147 por
# artículos sin número (R.O.-S. 643, 28-VII-2009).
# En la LOTTTSV, los Arts. 106 a 146 se derogaron sin dejar encabezados.
max_gaps = {
    "ley-seguridad-social": 20,
    "codigo-tributario": 55,
    "ley-companias": 7,
    "cootad": 51,
    "cona": 23,
    "lotttsv": 42,
    "lomh": 7,
    "copci": 10,
}
# Artículos del texto que el ledger cuenta dentro de otro (docs/fuentes.md).
grouped_articles = {
    "cogep": {"14A", "370A"},
    "lrti": {"40A", "innumerado-tras-40A-1"},
    # Artículos de la Ley de Telecomunicaciones que copian las reformatorias.
    "lopdp": {"78", "81", "82"},
    # Artículo de la LOGJCC que copian las reformatorias.
    "lotaip": {"47"},
    # El ledger del COMF termina en el Art. 520, con el Libro I.
    "comf": {f"innumerado-tras-520-{n}" for n in range(1, 8)},
    # Artículos que la LORCPM agregó a las leyes de bancos y de radiodifusión.
    "lorcpm": {"innumerado-tras-93-1", "innumerado-tras-93-2"},
}
lean_dirs = {folder: norm for norm, (folder, _) in norms.items()}
current_files = {norm: file_name for norm, (_, file_name) in norms.items()}


def split_articles(text: str, strict: bool = False) -> dict[int, str]:
    """Texto de cada artículo, en palabras, por su número. Un encabezado
    "Art. N.-" cuenta solo si N sigue al anterior (con saltos de hasta cinco,
    o repetido): las notas de Lexis copian artículos de otras normas, y el
    Régimen de Transición de la Constitución vuelve a numerar desde 1. Lo
    demás queda dentro del artículo en curso. Con `strict`, N tiene que ser
    el anterior o el siguiente: la Constitución no tiene huecos, y las notas
    de jurisprudencia que citan "Art. 148" o "Art. 315" no mueven el conteo. Lo
    que sigue a "JURISPRUDENCIA:" se descarta hasta el siguiente artículo."""
    parts = re.split(r"\bArt\. (\d+)\.\s?-", text)
    articles: dict[int, str] = {}
    current = 0
    in_rulings = False
    for heading, body in zip(parts[1::2], parts[2::2], strict=True):
        number = int(heading)
        if strict:
            accepted = number == current + 1
        else:
            accepted = current <= number <= current + 5
        if accepted:
            current = number
            in_rulings = False
        elif in_rulings:
            continue
        else:
            body = f"Art. {heading}.- {body}"
        body, rulings, _ = body.partition(rulings_heading)
        in_rulings = bool(rulings)
        articles[current] = articles.get(current, "") + " " + to_words(body)
    return articles


# %% 1. Read inputs
# Del texto consolidado se quitan los pies de página y las notas de reforma
# que Lexis intercala entre paréntesis ("(Reformado por ... R.O. 181-S)"),
# que si no cortarían una cita en dos.
sources = {}
for norm, file_name in current_files.items():
    current = subprocess.run(
        ["pdftotext", "-enc", "UTF-8", str(current_dir / file_name), "-"],
        capture_output=True,
        check=True,
    ).stdout.decode("utf-8")
    # Pie de Lexis: el nombre de la norma en mayúsculas y "Página N de M".
    current = re.sub(
        r"[A-ZÁÉÍÓÚÑ][A-ZÁÉÍÓÚÑ ,.-]{3,}\s+P[áa]gina \d+ de \d+",
        " ",
        current,
    )
    # Pie de la copia de Lexis de la LOGJCC: solo "LEXIS S.A." en su línea.
    current = re.sub(r"\n\s*LEXIS S\.A\.\s*\n", "\n", current)
    current = re.sub(
        r"https://edicioneslegales\S*|Todos los derechos[^\n]*|P[áa]g\. \d+ de \d+"
        r"|Piense en el medio ambiente\.[^\n]*",
        " ",
        current,
    )
    # La LOSEP de Ediciones Legales escribe algunos encabezados sin guion
    # ("Art. 118.Intransferibilidad"), sin punto ("Art. (...)- Directiva") o
    # con el carácter "…" ("Art. (…).- Derecho de organización").
    if norm == "losep":
        current = re.sub(r"\bArt\. (118|133)\.(?=[A-Z])", r"Art. \1.- ", current)
        current = re.sub(r"\bArt\. \((?:…|\.\.\.)\)\.?\s?-", "Art. (...).-", current)
    # La copia de Ediciones Legales de la LRTI escribe encabezados sin el
    # guion ("Art. 64.Facturación", "Art 4.1.-", "Art. ... (1).-",
    # "Art. (...) Residencia"). Se llevan a la forma "Art. N.-".
    if norm == "lrti":
        current = re.sub(r"\bArt (?=\d+(?:\.\d+)?\.)", "Art. ", current)
        current = re.sub(r"\bArt\. (\d+\.\d+)-", r"Art. \1.-", current)
        current = re.sub(
            r"\bArt\.-? (?:\(\s*(?:…|\.\.\.)\s*\)|\.\.\. \(\d+\))",
            "Art. (...)",
            current,
        )
        current = re.sub(r"\bArt\. \(\.\.\.\)\s+\.-", "Art. (...).-", current)
        current = re.sub(r"\bArt\. \(\.\.\.\)(?!\.\s?-)\.?", "Art. (...).- ", current)
        current = re.sub(
            r"\bArt\. (\d+(?:\.\d+)?)\.(?=\s?[A-ZÁÉÍÓÚÑ(])", r"Art. \1.- ", current
        )
    # El Código de la Niñez de Ediciones Legales escribe "Art. 82.Edad mínima",
    # "Art. ... (1).-", "Art.- 158.3.-", "Art 168.4.-", "Art. 424- " y las letras
    # en minúscula ("Art. 305-a.-").
    if norm == "cona":
        current = re.sub(r"\bArt\.? ?-? (?=\d+(?:\.\d+)?\.)", "Art. ", current)
        current = re.sub(r"\bArt\. (\d+)\.(?=[A-Z])", r"Art. \1.- ", current)
        current = re.sub(r"\bArt\. \.\.\. \(\d+\)\.\s?-", "Art. (...).-", current)
        current = re.sub(r"\bArt\. 424- ", "Art. 424.- ", current)
        current = re.sub(
            r"\bArt\. (\d+)-([a-e])\.\s?-",
            lambda m: f"Art. {m[1]}-{m[2].upper()}.-",
            current,
        )
    # La copia del COFJ escribe "Art. 114. 1.- " y "Art.- 224.- ".
    if norm == "cofj":
        current = current.replace("Art. 114. 1.-", "Art. 114.1.-")
        current = current.replace("Art.- 224.-", "Art. 224.-")
    current = re.sub(
        r"\((?:Reformad|Sustituid|Agregad|Derogad)[^)]*\)\.?-?", " ", current
    )
    # El Código Civil escribe "Art. 121.Nota:" en los derogados y "Art.
    # 67.1. La presunción" con el numeral 1 pegado al encabezado.
    if norm == "codigo-civil":
        current = re.sub(r"\bArt\. (\d+)\.(?=Nota:|1\. [A-Z])", r"Art. \1.- ", current)
    # La Ley de Compañías también escribe "Art. 276.Nota:" en los derogados.
    if norm == "ley-companias":
        current = re.sub(r"\bArt\. (\d+)\.(?=Nota:)", r"Art. \1.- ", current)

    # La LORCPM escribe "Art. 25.Nota:" en los derogados y numera así el 27.2.
    if norm == "lorcpm":
        current = re.sub(r"\bArt\. (\d+(?:\.\d+)?)\.(?=Nota:)", r"Art. \1.- ", current)
    # La Ley de Recursos Hídricos escribe tres encabezados sin punto ("Art. 48- ").
    if norm == "lorhuaa":
        current = re.sub(r"\bArt\. (48|61|75)- ", r"Art. \1.- ", current)
    # La copia de Ediciones Legales de la LOMH escribe los artículos con letra de
    # varias formas ("Art. 1.A.-", "Art. 81. A.-", "Art.- 73.A.-", "Art 77.B.-") y
    # pone entre paréntesis notas que empiezan con "Eliminado" o "Reenumerado".
    if norm == "lomh":
        current = re.sub(
            r"\bArt\.?-?\s+(\d+)\.?\s?([A-C])\.?\s?-", r"Art. \1\2.-", current
        )
        current = re.sub(r"\((?:Eliminad|Reenumerad)[^)]*\)\.?-?", " ", current)
    # La LOEI escribe cinco encabezados sin guion ("Art. 18. Obligaciones.-").
    if norm == "loei":
        current = re.sub(
            r"^(\f?)Art\. (\d+)\.\s(?=[A-ZÁÉÍÓÚÑ])",
            r"\1Art. \2.- ",
            current,
            flags=re.MULTILINE,
        )

    # El COPLAFIP escribe un innumerado con dos puntos ("Art. (..).-").
    if norm == "coplafip":
        current = current.replace("Art. (..).-", "Art. (...).-")

    # La copia de la LOSNCP marca los cortes de palabra con "¬" y escribe el
    # encabezado del Art. 89 sin punto ("Art. 89- Devolución").
    if norm == "losncp":
        current = re.sub(r"¬\s*", "", current)
        current = current.replace("Art. 89- ", "Art. 89.- ")

    # En la LOES, el texto de los Arts. 57 y 60 anterior a la sentencia
    # 14-11-IN/20 va sin "Nota:" y con su propio encabezado. Ya no rige.
    if norm == "loes":
        current = re.sub(
            r"El texto anterior a la inconstitucionalidad era el siguiente:.*?(?=Nota:)",
            " ",
            current,
            flags=re.DOTALL,
        )
    # La copia de la LOFL trae tres encabezados irregulares ("Art. 95.1: Solicitud",
    # "Art. 95.2. Calificación", "Art.- 127.1.- Sesiones virtuales").
    if norm == "lofl":
        current = re.sub(
            r"\bArt\.-? (95\.1|95\.2|127\.1)(?::|\.-?)", r"Art. \1.-", current
        )

    # La LOTTTSV escribe los derogados sin guion ("Art. 10.Nota:"), dos
    # artículos con guion en el número ("Art. 30-1.-", "Art. 30-1A.-") y cinco
    # con letra y número ("Art. 49A.1.-"), que se cuentan como innumerados
    # tras el 49A.
    if norm == "lotttsv":
        current = re.sub(r"\bArt\. 30-1(A?)\.-", r"Art. 30.1\1.-", current)
        current = re.sub(r"\bArt\. 49A\.\d\.-", "Art. (...).-", current)
        current = re.sub(r"\bArt\.? \(\.\.\.\)\.?(?=Nota:)", "Art. (...).- ", current)
        current = re.sub(
            r"\bArt\. (\d+(?:\.\d+)?[A-Z]?)\.(?=Nota:)", r"Art. \1.- ", current
        )

    # Cuando una sentencia cambia un artículo, Lexis copia el texto anterior
    # en una nota (Art. 459 del Código del Trabajo). Ese texto ya no rige.
    current = re.sub(
        r"Nota: El texto anterior.*?era el siguiente:.*?(?=Nota:|CONCORDANCIAS:)",
        " ",
        current,
        flags=re.DOTALL,
    )
    # En la copia del COIP algunos encabezados no llevan guion ("Art. 19.Clasificación",
    # "Art. 270.1. Obstrucción") o punto ("Art. 678-A- Clasificación").
    if norm == "coip":
        current = current.replace("Art. 678-A- ", "Art. 678-A.- ")
        current = re.sub(
            r"^(\f?)Art\. (\d+(?:\.\d+)?)\.\s?(?=[^\s\d-])",
            r"\1Art. \2.- ",
            current,
            flags=re.MULTILINE,
        )
    # El texto original del Registro Oficial es opcional para una ley nueva.
    base_path = text_dir / f"{norm}.txt"
    base = base_path.read_text(encoding="utf-8") if base_path.exists() else ""
    sources[norm] = {
        "vigente": to_words(current),
        "original": to_words(base),
        "articulos": split_articles(current, strict=True)
        if norm == "constitucion-2008"
        else {
            key: to_words(body)
            for key, body in split_labor_articles(
                current, max_gaps.get(norm, 5)
            ).items()
        },
    }
    # Artículos reformados después del consolidado, transcritos del Registro
    # Oficial: el texto nuevo reemplaza al anterior.
    reform_path = reform_dir / f"{norm}.txt"
    if reform_path.exists():
        reforms = read_reforms(reform_path)
        # En la Constitución los artículos se identifican con un número.
        if norm == "constitucion-2008":
            reforms = [r | {"articulo": int(r["articulo"])} for r in reforms]
        sources[norm]["vigente"], sources[norm]["articulos"] = apply_reforms(
            sources[norm]["vigente"], sources[norm]["articulos"], reforms
        )

# %% 2. Collect the quotes in the Lean comments
quotes = []
for folder, norm in lean_dirs.items():
    for lean_path in sorted((project_root / "LeyesEcuador" / folder).glob("*.lean")):
        source = lean_path.read_text(encoding="utf-8")
        for quote in collect_quotes(source):
            quotes.append((lean_path.name, norm, *quote))

# %% 3. Find each quote in the current and original texts
rows = []
for file_name, folder_norm, line, words, comment, header_text in quotes:
    # Un archivo del Código del Trabajo también cita la Constitución (Art.
    # 328 en Remuneraciones.lean): la cita se atribuye a la norma donde
    # aparece, empezando por la de su carpeta.
    norm = next(
        (
            n
            for n in [folder_norm, *sources]
            if contains(words, sources[n]["vigente"])
            or contains(words, sources[n]["original"])
        ),
        folder_norm,
    )

    labor = norm != "constitucion-2008"
    claimed = (
        labor_claims(comment, header_text)
        if labor
        else cited_articles(comment) or cited_articles(header_text)
    )

    # Si no aparece entera, cuánto de ella aparece en el texto vigente: la
    # parte de sus tramos de cinco palabras que sí están.
    tokens = words.split()
    spans = [" ".join(tokens[i : i + 5]) for i in range(len(tokens) - 4)]
    current = sources[norm]["vigente"]

    # Artículos del texto vigente que contienen la cita. Una cita que empieza
    # con el encabezado ("Art. 62.- Las personas...") se busca sin él.
    body_words = re.sub(r"^art \d+ ", "", words)
    if labor:
        for number in claimed:
            prefix = "art " + number.replace(".", " ") + " "
            if "." in number and words.startswith(prefix):
                body_words = words.removeprefix(prefix)
                break
    found = sorted(
        (
            number
            for number, text in sources[norm]["articulos"].items()
            if contains(body_words, text)
        ),
        key=article_order,
    )
    rows.append(
        {
            "archivo": file_name,
            "linea": line,
            "norma": norm,
            "palabras": len(tokens),
            "en_vigente": "sí" if contains(words, current) else "no",
            # Vacío cuando no hay texto original con qué comparar: no es lo mismo que "no".
            "en_original": ""
            if not sources[norm]["original"]
            else ("sí" if contains(words, sources[norm]["original"]) else "no"),
            "coincidencia_vigente": round(
                sum(contains(span, current) for span in spans) / len(spans), 2
            ),
            "articulos_citados": " ".join(map(str, sorted(claimed, key=article_order))),
            "articulo_encontrado": " ".join(map(str, found)),
            "en_articulo_citado": "sí" if set(found) & claimed else "no",
            "cita": words[:120].rstrip(),
        }
    )

# %% 4. Write outputs
if not rows:
    raise SystemExit("No se encontraron citas. Se conserva el informe anterior.")
buffer = StringIO(newline="")
writer = csv.DictWriter(buffer, fieldnames=list(rows[0]), lineterminator="\n")
writer.writeheader()
writer.writerows(rows)
content = buffer.getvalue().encode("utf-8")
pending = output_path.with_suffix(".csv.tmp")
try:
    if not output_path.exists() or output_path.read_bytes() != content:
        pending.write_bytes(content)
        pending.replace(output_path)
finally:
    pending.unlink(missing_ok=True)

logger.info(
    "%d citas, %d en el texto vigente, %d solo en el original, "
    "%d fuera del artículo que nombra el comentario",
    len(rows),
    sum(r["en_vigente"] == "sí" for r in rows),
    sum(r["en_vigente"] == "no" and r["en_original"] == "sí" for r in rows),
    sum(r["en_articulo_citado"] == "no" for r in rows),
)

# Artículos del texto vigente que no tienen fila en el ledger de su norma.
for norm, source in sources.items():
    ledger_path = project_root / "data" / f"cobertura-{norm.removesuffix('-2008')}.csv"
    if not ledger_path.exists():
        continue
    with ledger_path.open(encoding="utf-8", newline="") as handle:
        listed = {row["articulo"] for row in csv.DictReader(handle)}
    missing = {str(n) for n in source["articulos"]} - listed
    missing -= grouped_articles.get(norm, set()) | {"0"}
    if missing:
        logger.warning(
            "%s: sin fila en el ledger: %s",
            norm,
            " ".join(sorted(missing, key=article_order)),
        )

if any(r["en_vigente"] != "sí" or r["en_articulo_citado"] != "sí" for r in rows):
    raise SystemExit(1)
