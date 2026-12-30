# ============================================================
# Verificar las remisiones del Código del Trabajo
# Author: Daniel Sanchez
# Purpose: Chequeos 1 y 2 de la página "Ecuador legislation MCP" sobre el
#          Código del Trabajo.
#          Chequeo 1: menciones a normas derogadas (Código de Procedimiento
#          Civil, Código Penal, LOSCCA, Constitución de 1998, etc.).
#          Chequeo 2: remisiones internas a artículos que no existen o que
#          fueron derogados.
#          La fuente oficial es la codificación de 2005 (R.O.-S. 167). Para
#          saber si una mención sigue en el texto vigente se compara con la
#          copia consolidada de Lexis de 2026, que es solo de comparación,
#          y se listan las reformas que, según sus notas, tocaron cada
#          artículo.
#          Chequeo 6: remisiones sin número ("el artículo siguiente") que hoy
#          apuntan a un artículo derogado o distinto del de 2005.
#          Escribe también el archivo Lean con la estructura de 2005, donde
#          se prueban las listas de fallas.
# Inputs:  data/texto/codigo-trabajo.txt (R.O.-S. 167, 2005)
#          data/raw/comparacion/codigo-trabajo-lexis-2026.pdf (pdftotext)
#          data/derogaciones.csv (normas derogadas, a mano, con su R.O.)
#          data/cobertura-codigo-trabajo.csv (qué artículos están derogados)
# Outputs: data/remisiones/codigo-trabajo-2005.csv (todas las remisiones)
#          data/fallas/codigo-trabajo.csv (fallas de los chequeos 1 y 2)
#          LeyesEcuador/CodigoTrabajo/Remisiones.lean (generado)
# ============================================================

# %% 0. Setup
import csv
import logging
import re
import subprocess
from pathlib import Path

from articulos_citas import split_labor_articles

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("verificar_remisiones")

project_root = Path(__file__).resolve().parent.parent
official_path = project_root / "data" / "texto" / "codigo-trabajo.txt"
constitution_path = project_root / "data" / "texto" / "constitucion-2008.txt"
lexis_path = (
    project_root / "data" / "raw" / "comparacion" / "codigo-trabajo-lexis-2026.pdf"
)
ledger_path = project_root / "data" / "cobertura-codigo-trabajo.csv"
repeals_path = project_root / "data" / "derogaciones.csv"
references_path = project_root / "data" / "remisiones" / "codigo-trabajo-2005.csv"
faults_path = project_root / "data" / "fallas" / "codigo-trabajo.csv"
lean_path = project_root / "LeyesEcuador" / "CodigoTrabajo" / "Remisiones.lean"

# Una remisión es "artículo 15", "arts. 14 y 15", "artículos 115 al 120".
reference_pattern = re.compile(
    r"\b(?:art[íi]culos?|arts?\.)\s+((?:\d+(?:\.\d+)?(?:\s*(?:,|y|e|o|al|a)\s*)?)+)",
    re.IGNORECASE,
)

# Remisión sin número: "el artículo siguiente", "el artículo anterior".
relative_pattern = re.compile(
    r"\bart[íi]culo\s+(siguiente|anterior|precedente)\b", re.IGNORECASE
)

# Es externa si, antes de terminar la frase, dice de qué otra norma es:
# "artículo 25 de la Ley de ...", "artículo 118 de la Constitución".
external_pattern = re.compile(
    r"^[^.;:]{0,60}?\b(?:de|del)\s+(?:la|el|los|las)?\s*"
    r"(?:ley|c[óo]digo(?! del trabajo)|constituci[óo]n|reglamento|decreto|"
    r"convenio|resoluci[óo]n|estatuto|acuerdo|registro|norma)",
    re.IGNORECASE,
)

# %% 1. Read inputs
official = official_path.read_text(encoding="utf-8")
constitution_2008 = constitution_path.read_text(encoding="utf-8")
lexis = subprocess.run(
    ["pdftotext", "-enc", "UTF-8", str(lexis_path), "-"],
    capture_output=True,
    check=True,
).stdout.decode("utf-8")

with repeals_path.open(encoding="utf-8") as handle:
    repeals = list(csv.DictReader(handle))

with ledger_path.open(encoding="utf-8", newline="") as handle:
    states = {row["articulo"]: row["estado"] for row in csv.DictReader(handle)}

# %% 2. Prepare data: split each text into articles
# Texto oficial: se quitan marcas de página y cortes de palabra, y se toma
# solo el Código (desde su Art. 1 hasta las fuentes de la codificación).
official = re.sub(r"=== página \d+ ===", " ", official)
official = re.sub(r"-\s*\n\s*(?=[a-záéíóúñ])", "", official)
official = re.sub(r"\s+", " ", official)
code_start = official.find("Art. 1.-", official.find("CODIFICACIÓN 2005-017"))
code_end = official.find("FUENTES DE LA CODIFICACI")
parts = re.split(r"\bArt\. ?(\d+)\.?-", official[code_start:code_end])
numbers_2005 = [int(n) for n in parts[1::2]]
articles_2005 = {int(n): body for n, body in zip(parts[1::2], parts[2::2])}

# Copia de Lexis: el cuerpo de cada artículo va hasta su primera nota o sus
# concordancias. Las notas dicen qué reforma tocó el artículo. Un número
# derogado y luego reutilizado aparece dos veces; se juntan.
lexis = re.sub(r"Página \d+ de \d+", " ", lexis)
lexis = re.sub(r"\s+", " ", lexis)
parts = re.split(r"\bArt\. ?(\d+(?:\.\d+)?|\.\.\.)\.? ?-", lexis)
articles_2026 = {}
notes_2026 = {}

# Encabezados de artículo en orden, para los chequeos 3 y 4. Cuando una
# sentencia cambia un artículo, Lexis copia su texto anterior en una nota
# ("El texto anterior ... era el siguiente: Art. 459.- ..."). Esa copia no
# es un artículo y se salta.
headings_2026 = []
previous = ""
for number, body in zip(parts[1::2], parts[2::2]):
    quoted = re.search(r"era el siguiente:\s*$", previous)
    previous = body
    if quoted:
        continue
    headings_2026.append((number, body))
    if number == "...":
        continue
    text = re.split(r"Nota:|CONCORDANCIAS:", body)[0]
    notes = body[len(text) :]

    # Después del último artículo vienen las disposiciones generales,
    # transitorias y finales: en el texto de 2005 forman parte del Art. 637,
    # así que aquí también, aunque Lexis les ponga notas antes.
    closing = re.search(r"\bDISPOSICI[ÓO]N(?:ES)?\b", notes)
    if closing:
        text += " " + notes[closing.start() :]
        notes = notes[: closing.start()]
    articles_2026[number] = articles_2026.get(number, "") + " " + text
    notes_2026[number] = notes_2026.get(number, "") + " " + notes

# Para el chequeo 6 hace falta el orden real de los artículos, con los
# innumerados identificados como en el ledger.
ordered_2026 = split_labor_articles(lexis)

repealed_2026 = sorted(
    int(n)
    for n, body in articles_2026.items()
    if not body.strip() and re.match(r"\s*Nota: Art[íi]culo derogado", notes_2026[n])
)

# %% 3. Calculate estimates
# Chequeo 2: remisiones internas y externas del texto de 2005.
references = []
for origin, body in articles_2005.items():
    for match in reference_pattern.finditer(body):
        kind = (
            "externa"
            if external_pattern.search(body[match.end() : match.end() + 100])
            else "interna"
        )
        context = body[max(0, match.start() - 60) : match.end() + 60].strip()
        for target in re.findall(r"\d+(?:\.\d+)?", match.group(1)):
            references.append(
                {"origen": origin, "destino": target, "tipo": kind, "contexto": context}
            )

internal = [r for r in references if r["tipo"] == "interna"]
faults = [
    {
        "chequeo": "2. remisión a artículo inexistente (2005)",
        "articulo": r["origen"],
        "detalle": f"remite al artículo {r['destino']}",
        "derogada_por": "",
        "en_2005": "sí",
        "en_2026": "",
        "reformas_del_articulo": "",
    }
    for r in internal
    if int(float(r["destino"])) not in articles_2005
]

# Chequeo 2 sobre el texto vigente (copia de Lexis): remisiones internas a
# artículos que no existen o que están derogados.
for origin, body in articles_2026.items():
    for match in reference_pattern.finditer(body):
        if external_pattern.search(body[match.end() : match.end() + 100]):
            continue
        for target in re.findall(r"\d+(?:\.\d+)?", match.group(1)):
            missing = target not in articles_2026
            repealed = target.isdigit() and int(target) in repealed_2026
            if missing or repealed:
                faults.append(
                    {
                        "chequeo": "2. remisión a artículo inexistente o derogado (2026)",
                        "articulo": origin,
                        "detalle": f"remite al artículo {target}",
                        "derogada_por": "",
                        "en_2005": "",
                        "en_2026": "sí",
                        "reformas_del_articulo": "",
                    }
                )

# Chequeo 1: menciones a normas derogadas, en 2005 y en 2026.
mentions = []
for repeal in repeals:
    for origin, body in articles_2005.items():
        if re.search(repeal["patron"], body):
            current = articles_2026.get(str(origin), "")

            # Solo las notas que dicen que el artículo fue reformado: las
            # "Nota: Ver ..." remiten a reglamentos, y las concordancias y
            # la jurisprudencia citan otras ediciones.
            notes = [
                re.split(r"CONCORDANCIAS:|JURISPRUDENCIA:", note)[0]
                for note in notes_2026.get(str(origin), "").split("Nota:")
            ]
            reforms = [
                citation
                for note in notes
                if re.search(r"sustituid|reformad|agregad|derogad|suprimid", note)
                and not note.strip().startswith("Ver ")
                for citation in re.findall(
                    r"Registro Oficial (?:Suplemento )?\d+ de \d+ de \w+ del? \d{4}",
                    note,
                )
            ]
            mentions.append((origin, repeal["id"]))
            faults.append(
                {
                    "chequeo": "1. mención a norma derogada",
                    "articulo": origin,
                    "detalle": repeal["norma"],
                    "derogada_por": f"{repeal['derogada_por']} ({repeal['registro_oficial']})",
                    "en_2005": "sí",
                    "en_2026": "sí" if re.search(repeal["patron"], current) else "no",
                    "reformas_del_articulo": "; ".join(dict.fromkeys(reforms)),
                }
            )

# Chequeo 3: números de artículo repetidos en el texto vigente. En 2005 no
# hay (Lean prueba que la numeración va de 1 a 637 sin saltos). Un número
# puede repetirse porque se derogó un artículo y el número se volvió a usar.
numbered_2026 = [n for n, _ in headings_2026 if n != "..."]
for number in sorted(set(numbered_2026), key=float):
    count = numbered_2026.count(number)
    if count > 1:
        faults.append(
            {
                "chequeo": "3. número de artículo repetido (2026)",
                "articulo": number,
                "detalle": f"aparece {count} veces; "
                + " / ".join(
                    re.sub(r"\s+", " ", body)[:90].strip()
                    for n, body in headings_2026
                    if n == number
                ),
                "derogada_por": "",
                "en_2005": "",
                "en_2026": "sí",
                "reformas_del_articulo": "",
            }
        )

# Chequeo 4: artículos innumerados ("Art. ...-"), agregados a continuación
# de otro sin número propio, y remisiones que intentan apuntarles.
after = ""
for number, body in headings_2026:
    text = re.split(r"Nota:|CONCORDANCIAS:", body)[0].strip()
    if number != "...":
        after = number
        continue

    # Un innumerado agregado y luego derogado queda sin texto, solo con notas.
    if not text:
        continue
    faults.append(
        {
            "chequeo": "4. artículo innumerado (2026)",
            "articulo": f"después del {after}",
            "detalle": text[:90],
            "derogada_por": "",
            "en_2005": "",
            "en_2026": "sí",
            "reformas_del_articulo": "",
        }
    )
for origin, body in articles_2026.items():
    for match in re.finditer(
        r"art[íi]culo innumerado|a continuaci[óo]n del art[íi]culo \d+",
        body,
        re.IGNORECASE,
    ):
        faults.append(
            {
                "chequeo": "4. remisión a artículo innumerado (2026)",
                "articulo": origin,
                "detalle": body[max(0, match.start() - 60) : match.end() + 60].strip(),
                "derogada_por": "",
                "en_2005": "",
                "en_2026": "sí",
                "reformas_del_articulo": "",
            }
        )

# Chequeo 5: remisiones a artículos de la Constitución en el texto vigente.
# "Constitución Política" es la de 1998, cuya numeración ya no corresponde;
# las demás se comparan a mano con el artículo citado de la de 2008.
constitution = re.sub(r"\s+", " ", constitution_2008)
for origin, body in articles_2026.items():
    for match in re.finditer(
        r"(?:art[íi]culos?|arts?\.)\s+(\d+)[^.;]{0,50}?Constituci[óo]n(\s+Pol[íi]tica)?",
        body,
        re.IGNORECASE,
    ):
        target = match.group(1)
        if match.group(2):
            detail = f"Art. {target} de la Constitución de 1998 (numeración derogada)"
        else:
            cited = re.search(rf"\bArt\. {target}\.- (.{{0,80}})", constitution)
            detail = f"Art. {target} de la Constitución de 2008: " + (
                cited.group(1) if cited else "no existe"
            )
        faults.append(
            {
                "chequeo": "5. remisión a la Constitución, para revisar (2026)",
                "articulo": origin,
                "detalle": detail,
                "derogada_por": "",
                "en_2005": "",
                "en_2026": "sí",
                "reformas_del_articulo": "",
            }
        )

# Chequeo 6: remisiones sin número. El destino es el vecino en el texto
# vigente. Es falla si está derogado, o si el artículo ya existía en 2005 y
# su vecino de entonces era otro (se insertaron artículos en medio).
ids_2026 = list(ordered_2026)
relative_faults = []
for position, (origin, body) in enumerate(ordered_2026.items()):
    text = re.split(r"Nota:|CONCORDANCIAS:|JURISPRUDENCIA:", body)[0]
    for match in relative_pattern.finditer(text):
        step = 1 if match.group(1).lower() == "siguiente" else -1
        target = ids_2026[position + step]
        before = str(int(origin) + step) if origin.isdigit() else target
        if states[target] != "derogado" and target == before:
            continue
        relative_faults.append((origin, target, before))
        reason = (
            "que está derogado"
            if states[target] == "derogado"
            else f"y en 2005 era el {before}"
        )
        faults.append(
            {
                "chequeo": "6. remisión sin número rota (2026)",
                "articulo": origin,
                "detalle": f'"{match.group(0)}" es hoy el {target}, {reason}',
                "derogada_por": "",
                "en_2005": "",
                "en_2026": "sí",
                "reformas_del_articulo": "",
            }
        )

# %% 4. Write outputs
references_path.parent.mkdir(parents=True, exist_ok=True)
faults_path.parent.mkdir(parents=True, exist_ok=True)

with references_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(references[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(references)

with faults_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(faults[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(faults)

# Archivo Lean: artículos de 2005, remisiones internas, menciones a normas
# derogadas y la fecha de cada derogación. Las listas de fallas se prueban
# allí con `decide`.
internal_pairs = ", ".join(f"({r['origen']}, {r['destino']})" for r in internal)
mention_pairs = ", ".join(f"({a}, .{n})" for a, n in mentions)
constructors = "\n".join(
    f"  /-- {r['norma']}. Derogada por {r['derogada_por']}, {r['registro_oficial']}. -/\n"
    f"  | {r['id']}"
    for r in repeals
)
relative_list = ", ".join(f'("{a}", "{t}", "{b}")' for a, t, b in relative_faults)
dates = "\n".join(f"  | .{r['id']} => {r['fecha'].replace('-', '')}" for r in repeals)

lean_path.write_text(
    f"""/-!
# Estructura y remisiones del Código del Trabajo (codificación de 2005)

Generado por `scripts/verificar_remisiones.py` a partir del R.O.-S. 167,
16-XII-2005. No editar a mano.

Chequeos de la página "Ecuador legislation MCP":

* Chequeo 3: la numeración no tiene saltos ni números repetidos.
* Chequeo 2: toda remisión interna apunta a un artículo que existe.
* Chequeo 6: remisiones sin número que hoy apuntan a otro artículo.
* Chequeo 1: qué artículos mencionan normas que estaban derogadas en una fecha.

Las fechas son números `AAAAMMDD`.
-/

namespace LeyesEcuador.CodigoTrabajo.Remisiones

/-- La codificación de 2005 tiene los artículos 1 a {max(articles_2005)}, sin huecos
ni duplicados. -/
def ultimoArticulo : Nat := {max(articles_2005)}

def existe (n : Nat) : Bool := 1 ≤ n && n ≤ ultimoArticulo

/-- Números de artículo de la codificación de 2005, ordenados de menor a
mayor y con sus repeticiones. Se ordenan porque en la página 54 del R.O. una
tabla ocupa las dos columnas y la extracción del texto lee los Arts. 440 y
441 antes que el 439. -/
def numeracion : List Nat :=
  [{", ".join(str(n) for n in sorted(numbers_2005))}]

-- `decide` compara 637 elementos, más de lo que permite la profundidad de
-- recursión por defecto.
set_option maxRecDepth 4000 in
/-- Chequeo 3: los números van de 1 a {max(articles_2005)}, sin saltos ni
números repetidos. -/
theorem numeracion_continua : numeracion = List.range' 1 ultimoArticulo := by decide

/-- Remisiones internas (artículo de origen, artículo citado). -/
def remisionesInternas : List (Nat × Nat) :=
  [{internal_pairs}]

def remisionesRotas : List (Nat × Nat) :=
  remisionesInternas.filter (fun r => !existe r.2)

/-- Chequeo 2: ninguna remisión interna de 2005 apunta a un artículo que no
existe. -/
theorem sin_remisiones_rotas : remisionesRotas = [] := by decide

/-- Chequeo 6, sobre el texto vigente: remisiones sin número ("el artículo
siguiente" o "anterior") que se rompieron. Cada una es (artículo que remite,
artículo al que hoy apunta, artículo al que apuntaba en 2005). -/
def remisionesSinNumeroRotas : List (String × String × String) :=
  [{relative_list}]

/-- Son dos: el Art. 153 apunta al innumerado que se insertó tras el 152.4, y
el Art. 180 apunta al 181, derogado. -/
theorem dos_remisiones_sin_numero_rotas :
    remisionesSinNumeroRotas.map (·.1) = ["153", "180"] := by decide

/-- Normas que el Código menciona y que hoy están derogadas. -/
inductive NormaDerogada where
{constructors}
  deriving Repr, DecidableEq

/-- Fecha de publicación de la norma que derogó a cada una. -/
def fechaDerogacion : NormaDerogada → Nat
{dates}

/-- Menciones en el texto de 2005 (artículo, norma). -/
def menciones : List (Nat × NormaDerogada) :=
  [{mention_pairs}]

/-- Menciones a normas ya derogadas en la fecha `f`. -/
def mencionesDerogadas (f : Nat) : List (Nat × NormaDerogada) :=
  menciones.filter (fun m => fechaDerogacion m.2 ≤ f)

/-- Chequeo 1 al codificar: en diciembre de 2005 ninguna de estas normas
estaba derogada. -/
theorem limpio_al_codificar : mencionesDerogadas 20051216 = [] := by decide

/-- Chequeo 1 hoy: las {len(mentions)} menciones apuntan a normas derogadas. Cuáles
siguen en el texto vigente está en `data/fallas/codigo-trabajo.csv`. -/
theorem derogadas_hoy : mencionesDerogadas 20261209 = menciones := by decide

end LeyesEcuador.CodigoTrabajo.Remisiones
""",
    encoding="utf-8",
)

logger.info(
    "%d artículos, %d remisiones (%d internas), %d fallas",
    len(articles_2005),
    len(references),
    len(internal),
    len(faults),
)
