# ============================================================
# Páginas web del proyecto
# Author: Daniel Sanchez
# Purpose: Llenar las páginas del sitio con todo el avance del proyecto:
#          cada norma de sitio/normas.json con sus módulos, definiciones y
#          teoremas; el estado de cada artículo cuando la norma tiene ledger;
#          las citas verificadas; las interpretaciones; los hallazgos de
#          sitio/hallazgos.json con el enunciado de su teorema leído del
#          código; las referencias de cada norma a otras normas y artículos;
#          el código de las declaraciones que pide sitio/extractos.json; y la
#          evolución por commit (necesita el historial de git). Cada entrada
#          de sitio/proyecciones.json sale en su propia página.
#          Para sumar una norma basta agregarla a sitio/normas.json.
# Inputs:  sitio/partes/*.html, sitio/entradas/*.html, sitio/normas.json,
#          sitio/hallazgos.json, sitio/proyecciones.json,
#          sitio/extractos.json, LeyesEcuador/<carpeta>/*.lean
#          data/cobertura-*.csv (ledgers), data/verificacion-citas.csv
#          data/remisiones/*.csv, data/fallas/*.csv
#          docs/interpretaciones.md, historial de git
# Outputs: sitio/<página>.html, sitio/proyecciones/<entrada>.html
# ============================================================

# %% 0. Setup
import csv
import html
import json
import logging
import re
import subprocess
from collections import Counter
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("generar_sitio")

project_root = Path(__file__).resolve().parent.parent
site_dir = project_root / "sitio"
lean_dir = project_root / "LeyesEcuador"
citas_path = project_root / "data" / "verificacion-citas.csv"
interpretations_path = project_root / "docs" / "interpretaciones.md"
repo_url = "https://github.com/dsanchezp18/montecristi-lean"

# Cada página: su título, su descripción y los datos que usa sitio/sitio.js.
pages = {
    "index": (
        "Montecristi.lean · Las leyes del Ecuador, verificadas en Lean 4",
        (
            "La Constitución del Ecuador de 2008, y después el resto de la legislación, "
            "escrita como código que Lean 4 comprueba."
        ),
        [],
    ),
    "como-funciona": (
        "Cómo funciona · Montecristi.lean",
        (
            "Cómo se escribe un artículo de la ley en Lean 4 y qué comprueba Lean, "
            "con la regla del voto como ejemplo."
        ),
        ["extractos"],
    ),
    "proyecciones": (
        "Proyecciones · Montecristi.lean",
        (
            "Qué pasa cuando llega una fecha o cambia una cifra de la ley ecuatoriana, "
            "calculado con las reglas publicadas."
        ),
        [],
    ),
    "hallazgos": (
        "Hallazgos · Montecristi.lean",
        (
            "Lo que el texto de las leyes ecuatorianas deja abierto y lo que Lean "
            "demuestra sobre ellas."
        ),
        ["normas", "hallazgos"],
    ),
    "normas": (
        "Normas y teoremas · Montecristi.lean",
        (
            "Cada ley formalizada, con sus módulos, sus artículos y el enunciado de "
            "cada teorema."
        ),
        ["normas", "modulos", "articulos", "referencias"],
    ),
    "interpretaciones": (
        "Interpretaciones · Montecristi.lean",
        (
            "Las lecturas que eligió el proyecto cuando el texto de la ley deja algo "
            "abierto."
        ),
        ["normas", "interpretaciones"],
    ),
    "avance": (
        "Avance · Montecristi.lean",
        "Artículos formalizados y teoremas del proyecto, commit por commit.",
        ["historial"],
    ),
    "metodo": (
        "Cómo se verifica · Montecristi.lean",
        (
            "Cómo se comprueban las citas, las referencias y las demostraciones del "
            "proyecto."
        ),
        [],
    ),
}
months = [
    "ene",
    "feb",
    "mar",
    "abr",
    "may",
    "jun",
    "jul",
    "ago",
    "sep",
    "oct",
    "nov",
    "dic",
]

# Un teorema o una definición empieza al inicio de la línea; su docstring, si
# lo tiene, es el bloque /-- ... -/ que lo precede inmediatamente.
declaration_pattern = re.compile(
    r"(?:/--(?P<doc>(?:(?!-/).)*?)-/\s*)?^(?P<kind>theorem|def|abbrev|example"
    r"|structure|inductive)\b(?P<body>.*?)(?=^\S|\Z)",
    re.DOTALL | re.MULTILINE,
)


def statement(body: str) -> str:
    """El enunciado de un teorema: lo que va antes del primer ":=" que no está
    dentro de un paréntesis o una llave ({ p with edad := 30 })."""
    depth = 0
    for i, char in enumerate(body):
        if char in "({[⟨":
            depth += 1
        elif char in ")}]⟩":
            depth -= 1
        elif depth == 0 and body.startswith(":=", i):
            return body[:i]
    return body


# %% 1. Read inputs
parts = {
    path.stem: path.read_text(encoding="utf-8")
    for path in (site_dir / "partes").glob("*.html")
}
entries = json.loads((site_dir / "proyecciones.json").read_text(encoding="utf-8"))
laws = json.loads((site_dir / "normas.json").read_text(encoding="utf-8"))
findings = json.loads((site_dir / "hallazgos.json").read_text(encoding="utf-8"))
excerpt_names = json.loads((site_dir / "extractos.json").read_text(encoding="utf-8"))

with citas_path.open(encoding="utf-8", newline="") as handle:
    citas = list(csv.DictReader(handle))

interpretation_lines = interpretations_path.read_text(encoding="utf-8").splitlines()

git_log = subprocess.run(
    ["git", "log", "--reverse", "--format=%H%x09%aI%x09%s"],
    check=True,
    cwd=project_root,
    capture_output=True,
    encoding="utf-8",
).stdout.splitlines()

# %% 2. Read the Lean modules of each law
modules = []
declaration_code = {}
for law in laws:
    for lean_file in sorted((lean_dir / law["carpeta"]).glob("*.lean")):
        source = lean_file.read_text(encoding="utf-8")
        title = re.search(r"^# (.+)$", source, re.MULTILINE)
        declarations = list(declaration_pattern.finditer(source))

        theorems = [
            {
                "nombre": match["body"].split()[0],
                "enunciado": ("theorem" + statement(match["body"]).rstrip()).strip(),
                "doc": " ".join((match["doc"] or "").split()),
            }
            for match in declarations
            if match["kind"] == "theorem"
        ]
        kinds = Counter(match["kind"] for match in declarations)

        # El código completo de cada declaración con nombre, por si la página
        # lo muestra como ejemplo.
        declaration_code.update(
            {
                match["body"].split()[0]: (match["kind"] + match["body"]).rstrip()
                for match in declarations
                if match["kind"] != "example" and match["body"].split()
            }
        )
        modules.append(
            {
                "norma": law["clave"],
                "archivo": lean_file.name,
                "ruta": lean_file.relative_to(project_root).as_posix(),
                "titulo": title[1] if title else lean_file.stem,
                "definiciones": kinds["def"] + kinds["abbrev"],
                "tipos": kinds["structure"] + kinds["inductive"],
                "ejemplos": kinds["example"],
                "teoremas": theorems,
            }
        )

# %% 3. Prepare articles, quotes and interpretations


def verified(row: dict[str, str]) -> bool:
    return row["en_vigente"] == "sí" and row["en_articulo_citado"] == "sí"


# Solo cuenta la coincidencia con un artículo que la cita nombra.
quotes_by_law = Counter(row["norma"] for row in citas if verified(row))
quotes_by_article = Counter(
    (row["norma"], number)
    for row in citas
    if verified(row)
    for number in row["articulo_encontrado"].split()
    if number in row["articulos_citados"].split()
)

articles = {}
for law in laws:
    ledger_rows = []
    if law["ledger"]:
        with (project_root / law["ledger"]).open(encoding="utf-8") as handle:
            ledger_rows = list(csv.DictReader(handle))
        if law["total_articulos"] is None:
            law["total_articulos"] = len(ledger_rows)
    # El CSV anterior agrupaba los artículos con punto y los innumerados
    # bajo un número entero. En ese caso solo es fiable el total por norma.
    special_ids = {
        row["articulo"]
        for row in ledger_rows
        if row["estado"] == "formalizado" and not row["articulo"].isdigit()
    }
    law["citas_por_articulo"] = all(
        (law["norma_citas"], number) in quotes_by_article for number in special_ids
    )
    articles[law["clave"]] = [
        {
            "n": row["articulo"],
            "estado": row["estado"],
            "modulos": [Path(name).name for name in row["archivo"].split()],
            "nota": row["nota"],
            "citas": quotes_by_article[(law["norma_citas"], row["articulo"])],
        }
        for row in ledger_rows
    ]

# Cada norma puede tener tablas de referencias (a artículos y a otras leyes)
# y de chequeos con observaciones; se pasan a la página tal como están.
references = {}
for law in laws:
    references[law["clave"]] = []
    for table in law["referencias"]:
        with (project_root / table["ruta"]).open(encoding="utf-8") as handle:
            rows = list(csv.DictReader(handle))
        references[law["clave"]].append({**table, "filas": rows})

# Las filas de la tabla de interpretaciones empiezan con "| I-". El prefijo
# de la columna Norma (CRE, CT) dice a qué norma pertenece.
law_by_prefix = {prefix: law["clave"] for law in laws for prefix in law["prefijos"]}
interpretations = [
    {
        "id": cells[0],
        "norma": cells[1],
        "clave": law_by_prefix.get(cells[1].split()[0], "todas"),
        "decision": cells[2],
        "estado": cells[3],
    }
    for line in interpretation_lines
    if line.startswith("| I-")
    for cells in [[cell.strip() for cell in line.strip().strip("|").split("|")]]
]

# %% 4. Attach theorem statements to the findings
statements = {
    theorem["nombre"]: theorem["enunciado"]
    for module in modules
    for theorem in module["teoremas"]
}
for finding in findings:
    finding["enunciado"] = statements.get(finding.get("teorema", ""), "")
excerpts = {name: declaration_code[name] for name in excerpt_names}

# %% 5. Count progress commit by commit

# En cada commit se cuentan los teoremas y, para cada norma con ledger, los
# artículos formalizados. Un commit anterior al ledger no tiene ese dato.
history = []
for line in git_log:
    commit, date, subject = line.split("\t", 2)
    grep_counts = subprocess.run(
        ["git", "grep", "-c", "^theorem", commit, "--", "LeyesEcuador"],
        check=True,
        cwd=project_root,
        capture_output=True,
        encoding="utf-8",
    ).stdout.splitlines()
    formalized = {}
    for law in [law for law in laws if law["ledger"]]:
        ledger_text = subprocess.run(
            ["git", "show", f"{commit}:{law['ledger']}"],
            check=False,
            cwd=project_root,
            capture_output=True,
            encoding="utf-8",
        ).stdout
        formalized[law["clave"]] = (
            sum(
                row["estado"] == "formalizado"
                for row in csv.DictReader(ledger_text.splitlines())
            )
            if ledger_text
            else None
        )
    history.append(
        {
            "commit": commit[:7],
            "fecha": date,
            "mensaje": subject,
            "teoremas": sum(int(count.rsplit(":", 1)[1]) for count in grep_counts),
            "formalizados": formalized,
        }
    )

# %% 6. Summarize each law and the whole project
for law in laws:
    law_modules = [module for module in modules if module["norma"] == law["clave"]]
    law_articles = articles[law["clave"]]
    law["resumen"] = {
        "modulos": len(law_modules),
        "teoremas": sum(len(module["teoremas"]) for module in law_modules),
        "definiciones": sum(module["definiciones"] for module in law_modules),
        "ejemplos": sum(module["ejemplos"] for module in law_modules),
        "citas": quotes_by_law[law["norma_citas"]],
        "formalizados": sum(a["estado"] == "formalizado" for a in law_articles),
        "sin_regla": sum(a["estado"] == "sin_regla" for a in law_articles),
        "derogados": sum(a["estado"] == "derogado" for a in law_articles),
        "pendientes": sum(a["estado"] == "pendiente" for a in law_articles),
        "interpretaciones": sum(i["clave"] == law["clave"] for i in interpretations),
    }

summary = {
    "normas": sum(law["tipo"] == "norma" for law in laws),
    "modulos": len(modules),
    "teoremas": sum(len(module["teoremas"]) for module in modules),
    "definiciones": sum(module["definiciones"] for module in modules),
    "ejemplos": sum(module["ejemplos"] for module in modules),
    "citas": len(citas),
    "citas_vigentes": sum(row["en_vigente"] == "sí" for row in citas),
    "interpretaciones": len(interpretations),
    "abiertas": sum(i["estado"] == "Abierta" for i in interpretations),
    "commits": len(history),
    "formalizados_constitucion": laws[0]["resumen"]["formalizados"],
    "sin_regla_constitucion": laws[0]["resumen"]["sin_regla"],
    "articulos_constitucion": laws[0]["total_articulos"],
}

# %% 7. Write the projection entries
data = {
    "repo": repo_url,
    "normas": laws,
    "modulos": modules,
    "articulos": articles,
    "interpretaciones": interpretations,
    "referencias": references,
    "extractos": excerpts,
    "hallazgos": findings,
    "historial": history,
}


def long_date(iso: str) -> str:
    year, month, day = iso.split("-")
    return f"{int(day)} {months[int(month) - 1]} {year}"


def theorem_block(match: re.Match[str]) -> str:
    """El enunciado se lee del código; si el teorema no existe, falla."""
    text = html.escape(statements[match[1]], quote=False)
    return (
        "<pre>"
        + text.replace("theorem", '<span class="k">theorem</span>', 1)
        + "</pre>"
    )


def entry_row(entry: dict, level: str) -> str:
    return f"""
      <article class="entrada">
        <time datetime="{entry["fecha"]}">{long_date(entry["fecha"])}</time>
        <div>
          <{level}><a href="proyecciones/{entry["clave"]}.html">{entry["titulo"]}</a></{level}>
          <p>{entry["bajada"]}</p>
          <p class="estado">{entry["estado"]}</p>
        </div>
      </article>"""


def entry_page(entry: dict) -> str:
    source = site_dir / "entradas" / f"{entry['clave']}.html"
    body = re.sub(
        r"\{\{teorema:(\w+)\}\}", theorem_block, source.read_text(encoding="utf-8")
    )
    links = "".join(
        f'<li><a href="{link["url"]}">{link["texto"]}</a></li>'
        for link in entry["fuentes"]
    )
    sources = f"<h2>Fuentes</h2><ul>{links}</ul>" if links else ""
    return f"""<section>
  <div class="ancho">
    <article class="articulo">
      <p><a href="../proyecciones.html">Todas las proyecciones</a></p>
      <h1>{entry["titulo"]}</h1>
      <p class="bajada">{entry["bajada"]}</p>
      <p class="meta"><time datetime="{entry["fecha"]}">{long_date(entry["fecha"])}</time> · {entry["estado"]}<br>{entry["articulos"]}</p>
{body}{sources}
    </article>
  </div>
</section>
"""


# %% 8. Fill the pages
parts["index"] = parts["index"].replace(
    "{{ultimas_entradas}}", "".join(entry_row(entry, "h3") for entry in entries[:3])
)
parts["proyecciones"] = parts["proyecciones"].replace(
    "{{entradas}}", "".join(entry_row(entry, "h2") for entry in entries)
)


def fill(
    route: str, menu_key: str, title: str, description: str, body: str, keys: list[str]
) -> str:
    """Una página completa: base, cabecera con la página actual marcada y datos."""
    header = parts["cabecera"].replace(
        f'data-pagina="{menu_key}"', 'aria-current="page"'
    )
    page = parts["base"].replace("{{cabecera}}", header).replace("{{contenido}}", body)
    fields = {
        "titulo": html.escape(title),
        "descripcion": html.escape(description),
        "ruta": "" if route == "index.html" else route,
        "raiz": "../" * route.count("/"),
        **{key: f"{value:,}".replace(",", ".") for key, value in summary.items()},
    }
    for key, value in fields.items():
        page = page.replace("{{" + key + "}}", value)
    page_data = json.dumps(
        {"repo": repo_url, **{key: data[key] for key in keys}}, ensure_ascii=False
    )
    return page.replace("{{datos}}", page_data.replace("</", "<\\/"))


outputs = {
    f"{key}.html": fill(f"{key}.html", key, title, description, parts[key], keys)
    for key, (title, description, keys) in pages.items()
}
for entry in entries:
    route = f"proyecciones/{entry['clave']}.html"
    outputs[route] = fill(
        route,
        "proyecciones",
        f"{entry['titulo']} · Montecristi.lean",
        entry["bajada"],
        entry_page(entry),
        [],
    )

# %% 9. Write outputs
for route, page in outputs.items():
    output = site_dir / route
    output.parent.mkdir(exist_ok=True)
    pending = output.with_name(output.name + ".tmp")
    content = page.encode("utf-8")
    try:
        if not output.exists() or output.read_bytes() != content:
            pending.write_bytes(content)
            pending.replace(output)
    finally:
        pending.unlink(missing_ok=True)
logger.info(
    "sitio: %d páginas, %d normas, %d módulos, %d teoremas, %d commits",
    len(outputs),
    summary["normas"],
    summary["modulos"],
    summary["teoremas"],
    summary["commits"],
)
