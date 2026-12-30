import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.CodigoDemocracia.SufragioYPosesion

/-!
# Posesión local tras las elecciones de noviembre de 2026 (Código de la Democracia, Art. 91)

Autor: Daniel Sánchez

El Art. 91 supone que la elección es antes de mayo. Las seccionales del 29 de noviembre de 2026
muestran qué pasa cuando no lo es.
-/

namespace LeyesEcuador.CodigoDemocracia

open LeyesEcuador.CodigoCivil (Fecha)

/-- Art. 91: las autoridades locales "se posesionarán y entrarán en funciones el catorce de mayo del
año de su elección". Fecha que sale de leer el artículo al pie de la letra (I-4634). -/
def posesionLocalLiteral (eleccion : Fecha) : Fecha := ⟨eleccion.anio, 5, posesionAutoridadesLocales⟩

/-- Leído así, la posesión habría sido el 14 de mayo de 2026, antes de la elección. El calendario del
CNE la puso el 14 de mayo de 2027. -/
theorem posesion_literal_antes_de_la_eleccion :
    (posesionLocalLiteral ⟨2026, 11, 29⟩).ordinal < (⟨2026, 11, 29⟩ : Fecha).ordinal := by
  decide

end LeyesEcuador.CodigoDemocracia
