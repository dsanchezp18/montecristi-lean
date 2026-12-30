# ============================================================
# Explorador de leyes y artículos
# Author: Daniel Sanchez
# Purpose: Llenar sitio/explorador.html con cada norma de sitio/normas.json,
#          el estado y la nota de cada artículo de su ledger, las citas
#          verificadas con el texto tal como está en el módulo Lean y las
#          interpretaciones que nombran el artículo.
# Inputs:  sitio/explorador.html, sitio/partes/cabecera.html,
#          sitio/normas.json, data/cobertura-*.csv,
#          data/verificacion-citas.csv, docs/interpretaciones.md,
#          LeyesEcuador/<carpeta>/*.lean
# Outputs: sitio/leyes.html
# ============================================================

# %% 0. Setup
import csv
import json
import logging
import re
from collections import defaultdict
from pathlib import Path

from articulos_citas import to_words

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("generar_explorador")

project_root = Path(__file__).resolve().parent.parent
site_dir = project_root / "sitio"
repo_url = "https://github.com/dsanchezp18/montecristi-lean"


def quotes_in(path: Path) -> dict[str, str]:
    """Cada cita de un módulo, con su puntuación original, por sus palabras."""
    found = {}
    for comment in re.findall(r"/-.*?-/", path.read_text(encoding="utf-8"), re.DOTALL):
        blocks = re.findall(r"(?:^> .*\n?)+", comment, re.MULTILINE)
        for text in blocks + re.findall(r'"([^"]+)"', comment):
            text = re.sub(r"^> ", "", text, flags=re.MULTILINE)
            for fragment in re.split(r"\[\.\.\.\]|\[…\]", text):
                # El informe guarda solo los primeros 120 caracteres.
                found[to_words(fragment)[:120]] = " ".join(fragment.split())
    return found


# %% 1. Read inputs
template = (site_dir / "explorador.html").read_text(encoding="utf-8")
laws = json.loads((site_dir / "normas.json").read_text(encoding="utf-8"))
with (project_root / "data" / "verificacion-citas.csv").open(
    encoding="utf-8", newline=""
) as handle:
    citas = list(csv.DictReader(handle))
interpretation_lines = (
    (project_root / "docs" / "interpretaciones.md")
    .read_text(encoding="utf-8")
    .splitlines()
)

# %% 2. Quotes by article
# El informe de citas nombra cada módulo solo por su archivo. Dos carpetas
# pueden repetir un nombre, así que se juntan las citas de todos los homónimos.
module_quotes = defaultdict(dict)
for lean_file in (project_root / "LeyesEcuador").glob("**/*.lean"):
    module_quotes[lean_file.name].update(quotes_in(lean_file))
quotes = defaultdict(list)
for row in citas:
    if row["en_vigente"] != "sí" or row["en_articulo_citado"] != "sí":
        continue
    text = module_quotes[row["archivo"]].get(row["cita"], row["cita"])
    cited = set(row["articulos_citados"].split())
    for number in row["articulo_encontrado"].split():
        if number in cited and text not in quotes[(row["norma"], number)]:
            quotes[(row["norma"], number)].append(text)

# %% 3. Interpretations by article
# La columna Norma dice "CRE 158" o "CT 404, 406, 408": prefijo y artículos.
interpretations = defaultdict(list)
for line in interpretation_lines:
    if not line.startswith("| I-"):
        continue
    code, where, reading, state = [
        cell.strip() for cell in line.strip().strip("|").split("|")
    ][:4]
    prefix, _, rest = where.partition(" ")
    for number in set(re.findall(r"\d+(?:\.\d+)?", re.sub(r"\([^)]*\)", "", rest))):
        interpretations[(prefix, number)].append([code, reading, state])

# %% 4. Assemble each law
data = []
for law in laws:
    if not law["ledger"]:
        continue
    with (project_root / law["ledger"]).open(encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle))
    data.append(
        {
            "clave": law["clave"],
            "nombre": law["nombre"],
            "corto": law["corto"],
            "detalle": law["detalle"],
            "carpeta": law["carpeta"],
            "articulos": [
                {
                    "n": row["articulo"],
                    "e": row["estado"],
                    "m": [Path(name).name for name in row["archivo"].split()],
                    "t": row["nota"],
                    "c": quotes.get((law["norma_citas"], row["articulo"]), []),
                    "i": [
                        entry
                        for prefix in law["prefijos"]
                        for entry in interpretations.get((prefix, row["articulo"]), [])
                    ],
                }
                for row in rows
            ],
        }
    )

# %% 5. Write outputs
data_json = json.dumps(
    {"repo": repo_url, "normas": data}, ensure_ascii=False, separators=(",", ":")
)
header = (site_dir / "partes" / "cabecera.html").read_text(encoding="utf-8")
header = header.replace("{{raiz}}", "").replace(
    'data-pagina="leyes"', 'aria-current="page"'
)
page = template.replace("{{cabecera}}", header).replace(
    "{{DATOS}}", data_json.replace("</", "<\\/")
)
(site_dir / "leyes.html").write_text(page, encoding="utf-8")
logger.info(
    "sitio/leyes.html: %d normas, %d artículos, %.1f MB",
    len(data),
    sum(len(law["articulos"]) for law in data),
    len(page.encode("utf-8")) / 1e6,
)
