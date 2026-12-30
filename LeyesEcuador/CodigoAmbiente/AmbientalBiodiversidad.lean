import LeyesEcuador.Basico

/-!
# Vida silvestre y especies exóticas (Código Orgánico del Ambiente, Arts. 66, 67, 69 y 70)

Autor: Daniel Sánchez

Quién regula cada medio de conservación ex situ, cuándo se puede introducir una especie exótica
y cuándo se puede cazar.
-/

namespace LeyesEcuador.CodigoAmbiente

inductive MedioExSitu where
  | vivero
  | jardinBotanico
  | zoologico
  | centroDeCria
  | centroDeRescate
  | bancoDeGermoplasma
  | acuario
  | otro
  deriving Repr, DecidableEq

inductive Regulador where
  | autoridadAmbiental
  | institutoDeBiodiversidad
  deriving Repr, DecidableEq

/-- Art. 66: los medios ex situ los administra y regula la Autoridad Ambiental Nacional,
"excepto los bancos de germoplasma, que serán administrados y regulados por el Instituto Público
de Investigación Científica sobre la biodiversidad". -/
def reguladorDelMedio : MedioExSitu → Regulador
  | .bancoDeGermoplasma => .institutoDeBiodiversidad
  | _ => .autoridadAmbiental

theorem solo_el_germoplasma_sale_de_la_autoridad (m : MedioExSitu) :
    reguladorDelMedio m = .institutoDeBiodiversidad ↔ m = .bancoDeGermoplasma := by
  cases m <;> simp [reguladorDelMedio]

/-- Art. 67: "Se prohíbe la introducción al territorio nacional, ya sea de forma temporal o
permanente, de cualquier tipo de especies exóticas de la fauna silvestre" que puedan perturbar el
equilibrio ecológico, "a excepción de un pedido expreso de la Autoridad Ambiental Nacional en
cumplimiento a lo que establece el artículo 71 de este Código." El Art. 71 trata del control de
poblaciones, no de introducciones (I-3805). Toda introducción "se realizará sobre la base de una
evaluación de riesgo". -/
def introduccionExoticaSilvestre (evaluacionDeRiesgo puedePerturbar pedidoDeLaAutoridad : Bool) :
    Bool :=
  evaluacionDeRiesgo && (!puedePerturbar || pedidoDeLaAutoridad)

/-- Art. 69: en las áreas protegidas "Se prohíbe la introducción de especies exóticas", salvo
"para el control biológico cuando exista la justificación técnica y científica demostrada a
través de la evaluación de riesgo y evaluación de impacto ambiental aprobada por la Autoridad
Ambiental Nacional". -/
def introduccionEnAreaProtegida (paraControlBiologico evaluacionDeRiesgo
    impactoAprobado : Bool) : Bool :=
  paraControlBiologico && evaluacionDeRiesgo && impactoAprobado

theorem sin_control_biologico_nunca (r i : Bool) :
    introduccionEnAreaProtegida false r i = false := rfl

structure Caceria where
  /-- Amenazada, en peligro o migratoria, en las listas nacionales o internacionales. -/
  especieListada : Bool
  exoticaOInvasora : Bool
  /-- Área protegida, área especial, Patrimonio Forestal o zona en periodo de cría. -/
  zonaVedada : Bool
  /-- Subsistencia o práctica cultural medicinal, sin comercio ni lucro. -/
  subsistenciaSinLucro : Bool
  /-- Control de poblaciones autorizado (Art. 71). -/
  controlAutorizado : Bool
  deriving Repr, DecidableEq

/-- Art. 70: "Se prohíbe la caza de especies de vida silvestre o sus partes y la caza de especies
amenazadas, en peligro de extinción o migratorias". "Con excepción de las especies exóticas o
invasoras, se prohíbe la cacería en el Sistema Nacional de Áreas Protegidas" y en las demás
zonas. "Se reconocerá las actividades de cacería con fines de subsistencia y las prácticas
culturales medicinales, cuyos objetivos no sean comerciales ni de lucro." Las excepciones no
alcanzan a las especies listadas, y las exóticas e invasoras se pueden cazar en cualquier zona. La
subsistencia tampoco distingue zona: `zonaVedada` no cambia el resultado (I-3806). -/
def cazaPermitida (c : Caceria) : Bool :=
  !c.especieListada && (c.subsistenciaSinLucro || c.exoticaOInvasora || c.controlAutorizado)

theorem listada_nunca (c : Caceria) (h : c.especieListada = true) : cazaPermitida c = false := by
  simp [cazaPermitida, h]

/-- La cacería deportiva de una especie nativa no está permitida en ninguna zona. -/
theorem deportiva_nativa_nunca (zona : Bool) :
    cazaPermitida ⟨false, false, zona, false, false⟩ = false := by
  cases zona <;> rfl

end LeyesEcuador.CodigoAmbiente
