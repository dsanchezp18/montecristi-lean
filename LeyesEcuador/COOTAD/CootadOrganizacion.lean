import LeyesEcuador.Constitucion.Propiedad
import LeyesEcuador.Constitucion.Territorio
import LeyesEcuador.COOTAD.CootadAutoridades
import LeyesEcuador.COOTAD.CreacionCircunscripciones
import LeyesEcuador.COOTAD.SesionesGAD

/-!
# Organización de los GAD: normas, creación de circunscripciones y órganos (COOTAD, Arts. 7 a 103)

Autor: Daniel Sánchez

Qué normas puede dictar cada nivel de gobierno, con qué instrumento se crea una
provincia, un cantón o una parroquia rural, cuántos miembros tiene un consejo
provincial, quién preside cada órgano y qué pasa con los gobiernos y las tierras
en una circunscripción territorial indígena.
-/

namespace LeyesEcuador.COOTAD

open Constitucion

/-- Los niveles de gobierno que el Código distingue al repartir facultades. A
diferencia de `NivelGAD`, que sigue el reparto del Art. 192, separa el nivel
regional y el metropolitano. -/
inductive NivelDeGobierno where
  | regional
  | provincial
  | metropolitano
  | municipal
  | parroquialRural
  deriving Repr, DecidableEq

/-! ## Arts. 7 y 8: facultad normativa -/

inductive ActoNormativo where
  | ordenanza
  | acuerdo
  | resolucion
  deriving Repr, DecidableEq

/-- Art. 7: se reconoce a los consejos regionales y provinciales y a los
concejos metropolitanos y municipales "la capacidad para dictar normas de
carácter general a través de ordenanzas, acuerdos y resoluciones". Art. 8: los
gobiernos parroquiales rurales "tienen capacidad para dictar acuerdos y
resoluciones", no ordenanzas. -/
def puedeDictar (n : NivelDeGobierno) (a : ActoNormativo) : Bool :=
  decide (n ≠ .parroquialRural) || decide (a ≠ .ordenanza)

example : puedeDictar .municipal .ordenanza = true := by decide
example : puedeDictar .parroquialRural .ordenanza = false := by decide

/-- La ordenanza es lo único que separa a las parroquias de los demás niveles. -/
theorem solo_la_ordenanza_se_niega (n : NivelDeGobierno) (a : ActoNormativo) :
    puedeDictar n a = false ↔ n = .parroquialRural ∧ a = .ordenanza := by
  cases n <;> cases a <;> decide

/-! ## Arts. 13, 18, 21 y 25: creación de circunscripciones -/

inductive CircunscripcionNueva where
  | provincia
  | canton
  | parroquiaRural
  deriving Repr, DecidableEq

inductive InstrumentoDeCreacion where
  | ley
  | ordenanza
  deriving Repr, DecidableEq

/-- Art. 18: "La creación de provincias se realizará mediante ley." Art. 21: "La
creación de cantones se realizará mediante ley." Art. 25: corresponde al concejo
"la creación o modificación de parroquias rurales, mediante ordenanza". -/
def instrumentoDeCreacion : CircunscripcionNueva → InstrumentoDeCreacion
  | .provincia => .ley
  | .canton => .ley
  | .parroquiaRural => .ordenanza

/-- Art. 18: el proyecto "contendrá la descripción del territorio que comprende
la provincia, sus límites, la designación de la capital provincial y la
demostración de la garantía de cumplimiento de- sus requisitos." Los Arts. 21 y
25 piden lo mismo para el cantón y la parroquia rural, con su cabecera. -/
structure ProyectoDeCreacion where
  circunscripcion : CircunscripcionNueva
  instrumento : InstrumentoDeCreacion
  iniciativaDelPresidente : Bool
  describeElTerritorio : Bool
  fijaLosLimites : Bool
  designaLaCabecera : Bool
  demuestraLosRequisitos : Bool

/-- Art. 18: el proyecto de provincia es "presentado por iniciativa del
Presidente de la República en ejercicio de su atribución privativa". Art. 21:
"El proyecto será presentado por iniciativa del Presidente de la República." La
parroquia la crea el concejo sin esa iniciativa. -/
def proyectoDeCreacionValido (p : ProyectoDeCreacion) : Bool :=
  decide (p.instrumento = instrumentoDeCreacion p.circunscripcion)
    && (p.iniciativaDelPresidente || decide (p.circunscripcion = .parroquiaRural))
    && p.describeElTerritorio && p.fijaLosLimites && p.designaLaCabecera
    && p.demuestraLosRequisitos

/-- Art. 13: la creación respetará los requisitos y "su inobservancia acarreará
la nulidad absoluta del acto normativo correspondiente." -/
def creacionNula (cumpleLosRequisitos : Bool) : Bool := !cumpleLosRequisitos

/-- Un cantón no se crea por ordenanza ni por iniciativa de un concejo. -/
example : proyectoDeCreacionValido ⟨.canton, .ordenanza, true, true, true, true, true⟩ = false := by
  decide
example : proyectoDeCreacionValido ⟨.canton, .ley, false, true, true, true, true⟩ = false := by
  decide
example : proyectoDeCreacionValido ⟨.parroquiaRural, .ordenanza, false, true, true, true, true⟩ =
    true := by decide

/-- Una región que pasa del veinte por ciento del territorio nacional es nula,
aunque cumpla lo que pide la Constitución (ver el Art. 15 en
`CreacionCircunscripciones.lean`). -/
example : creacionNula (cumpleRequisitosDeRegion 3 60000 1000000 17000000 256000 true true) =
    true := by decide

/-! ## Arts. 37, 43, 44, 56, 66 y 86: integración y presidencia de los órganos -/

/-- Art. 37, literal c): "El ejecutivo tendrá voto dirimente en caso de empate
en las votaciones del órgano legislativo y de fiscalización". Art. 56: el concejo
municipal se integra "por el alcalde o alcaldesa, que lo presidirá con voto
dirimente". Art. 86: "El alcalde o alcaldesa metropolitana lo presidirá con voto
dirimente." Los Arts. 43 y 66 dan el mismo voto al prefecto y al presidente de la
junta parroquial. -/
def resuelveElOrganoLegislativo (aFavor enContra : Nat) (votoDeQuienPreside : Bool) : Bool :=
  resuelveConDirimente aFavor enContra votoDeQuienPreside

/-- Es la misma regla del Art. 321, sin votos en blanco. -/
theorem dirimente_de_los_organos_es_el_321 (s n : Nat) (v : Bool) :
    resuelveElOrganoLegislativo s n v = votacionAprobada s n 0 v := rfl

/-- Art. 43: el consejo provincial está integrado "por el prefecto o prefecta
quien lo presidirá con voto dirimente, el viceprefecto o viceprefecta; por
alcaldes o alcaldesas o concejales o concejalas en representación de los
cantones; y, por representantes elegidos de entre quienes presidan los gobiernos
parroquiales rurales". Art. 44: "Cada cantón tendrá un representante en el
consejo provincial". El número de presidentes de juntas es el del Art. 45. -/
def integrantesDelConsejoProvincial (cantones habitantesRurales : Nat) : Nat :=
  2 + cantones + presidentesDeJuntasEnElConsejo habitantesRurales

/-- Una provincia de ocho cantones con 300 000 habitantes rurales tiene
diecisiete consejeros y necesita nueve para sesionar (Art. 320). -/
example : integrantesDelConsejoProvincial 8 300000 = 17 := by decide
example : hayQuorum 9 (integrantesDelConsejoProvincial 8 300000) = true := by decide
example : hayQuorum 8 (integrantesDelConsejoProvincial 8 300000) = false := by decide

/-- Con más de siete cantones, los alcaldes superan a los presidentes de juntas. -/
theorem alcaldes_superan_a_las_juntas (c h : Nat) (hc : 7 < c) :
    presidentesDeJuntasEnElConsejo h < c := by
  simp only [presidentesDeJuntasEnElConsejo]
  repeat' split
  all_goals omega

/-- Art. 66: la junta se integra por vocales "de entre los cuales el más votado
lo presidirá, con voto dirimente". Preside quien saca más votos que cada uno de
los otros vocales; el empate no lo define el texto (I-43). -/
def presideLaJuntaParroquial (votos : Nat) (votosDeLosOtros : List Nat) : Bool :=
  votosDeLosOtros.all (fun v => presideLaJunta votos v)

example : presideLaJuntaParroquial 120 [100, 90, 80, 70] = true := by decide
example : presideLaJuntaParroquial 120 [120, 90, 80, 70] = false := by decide

/-! ## Arts. 99 y 103: circunscripciones y tierras comunitarias -/

/-- Art. 99: si las circunscripciones asumen las competencias de las juntas
parroquiales, los municipios o los consejos provinciales, "estos niveles de
gobierno dejarán de existir en la circunscripción correspondiente." -/
def nivelSubsiste (competenciasAsumidas : List NivelDeGobierno) (n : NivelDeGobierno) : Bool :=
  !competenciasAsumidas.contains n

example : nivelSubsiste [.parroquialRural] .parroquialRural = false := by decide
example : nivelSubsiste [.parroquialRural] .municipal = true := by decide

/-- Art. 103: se garantiza "la propiedad imprescriptible de sus tierras
comunitarias que serán inalienables, inembargables e indivisibles y que estarán
exentas del pago de tasas e impuestos". Es la regla del Art. 57, numeral 4, de la
Constitución. -/
def actoSobreTierraComunitaria (a : ActoSobreTierra) : Bool :=
  actoPermitidoSobreTierra true (fun _ => true) a

theorem tierra_comunitaria_es_la_constitucional (g : ActoSobreTierra → Bool)
    (a : ActoSobreTierra) :
    actoSobreTierraComunitaria a = actoPermitidoSobreTierra true g a := rfl

/-- Art. 103: las tierras comunitarias están "exentas del pago de tasas e
impuestos". Tributo que se cobra sobre una tierra. -/
def tributoSobreLaTierra (tributo : Nat) (comunitaria : Bool) : Nat :=
  if comunitaria then 0 else tributo

example : tributoSobreLaTierra (usd 500) true = 0 := by decide

end LeyesEcuador.COOTAD
