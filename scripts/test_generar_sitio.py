# ============================================================
# Pruebas del mapa de artículos con dos ledgers pequeños y sin historial Git.
# Ejecutar con python -m unittest discover -s scripts
# ============================================================
import json
import runpy
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


class ArticleMapTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        project = Path(__file__).resolve().parent.parent
        self.generator = root / "scripts/generar_sitio.py"
        self.generator.parent.mkdir()
        shutil.copyfile(project / "scripts/generar_sitio.py", self.generator)
        site = root / "sitio"
        site.mkdir()
        self.output = site / "normas.html"
        # La página de normas queda reducida a sus datos.
        shutil.copytree(project / "sitio/partes", site / "partes")
        (site / "partes/base.html").write_text("{{datos}}", encoding="utf-8")
        for name in ("extractos", "hallazgos", "proyecciones"):
            (site / f"{name}.json").write_text("[]", encoding="utf-8")
        # Solo las dos normas cuyos ledgers crea la prueba, más las que no tienen.
        laws = [
            law
            for law in json.loads(
                (project / "sitio/normas.json").read_text(encoding="utf-8")
            )
            if law["clave"] in ("constitucion", "codigo-trabajo") or not law["ledger"]
        ]
        for law in laws:
            law["referencias"] = []
        (site / "normas.json").write_text(json.dumps(laws), encoding="utf-8")
        (root / "docs").mkdir()
        (root / "docs/interpretaciones.md").write_text("", encoding="utf-8")
        data = root / "data"
        data.mkdir()
        header = "articulo,estado,archivo,nota\n"
        (data / "cobertura-constitucion.csv").write_text(
            header + "118,formalizado,Asamblea.lean Escanos2025.lean,\n",
            encoding="utf-8",
        )
        (data / "cobertura-codigo-trabajo.csv").write_text(
            header + "24,derogado,,\n152,sin_regla,,\n"
            "152.2,formalizado,LeyesEcuador/CodigoTrabajo/Maternidad.lean,\n"
            "innumerado-tras-156-2,formalizado,LeyesEcuador/CodigoTrabajo/Otro.lean,\n",
            encoding="utf-8",
        )
        self.citations = data / "verificacion-citas.csv"
        self.header = "norma,en_vigente,en_articulo_citado,articulos_citados,articulo_encontrado\n"

    def generate(self):
        with patch("subprocess.run") as git:
            git.return_value.stdout = ""
            runpy.run_path(str(self.generator))
        return json.loads(self.output.read_text(encoding="utf-8"))

    def test_mapa_conserva_identificadores_estados_y_modulos(self):
        self.citations.write_text(
            self.header + "codigo-trabajo,sí,sí,152.2,152 152.2\n"
            "codigo-trabajo,sí,sí,innumerado-tras-156-2,innumerado-tras-156-2\n"
            "codigo-trabajo,no,sí,152.2,152.2\n"
            "codigo-trabajo,sí,no,152,152.2\n",
            encoding="utf-8",
        )
        data = self.generate()
        law = next(n for n in data["normas"] if n["clave"] == "codigo-trabajo")
        self.assertEqual(law["total_articulos"], 4)
        self.assertEqual(law["resumen"]["derogados"], 1)
        self.assertEqual(law["resumen"]["citas"], 2)
        self.assertTrue(law["citas_por_articulo"])
        rows = data["articulos"]["codigo-trabajo"]
        self.assertEqual(
            [a["n"] for a in rows], ["24", "152", "152.2", "innumerado-tras-156-2"]
        )
        self.assertEqual([a["citas"] for a in rows], [0, 0, 1, 1])
        self.assertEqual(rows[2]["modulos"], ["Maternidad.lean"])
        self.assertEqual(
            data["articulos"]["constitucion"][0]["modulos"],
            ["Asamblea.lean", "Escanos2025.lean"],
        )

    def test_informe_agrupado_no_se_presenta_como_desglose(self):
        self.citations.write_text(
            self.header + "codigo-trabajo,sí,sí,152,152\n", encoding="utf-8"
        )
        law = next(
            n for n in self.generate()["normas"] if n["clave"] == "codigo-trabajo"
        )
        self.assertFalse(law["citas_por_articulo"])
        self.assertEqual(law["resumen"]["citas"], 1)

    def test_reintento_limpia_temporal_y_conserva_la_pagina_identica(self):
        self.citations.write_text(self.header, encoding="utf-8")
        expected = self.generate()
        original = self.output.stat()
        pending = self.output.with_suffix(".html.tmp")
        pending.write_bytes(b"interrumpido")
        self.assertEqual(self.generate(), expected)
        self.assertFalse(pending.exists())
        self.assertEqual(self.output.stat().st_mtime_ns, original.st_mtime_ns)
