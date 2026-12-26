import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.FuncionJudicial
import LeyesEcuador.COGEP.Terminos

/-!
# Órganos colegiados de la administración (Código Orgánico Administrativo, Arts. 54 a 63)

Autor: Daniel Sánchez

Cuántos miembros tiene un directorio o consejo, con cuántos se instala, con cuántos votos decide,
cuándo vale una sesión sin convocatoria ordinaria y quién responde por lo decidido.

El quórum es la mitad (Art. 58), pero el número de miembros es impar (Art. 54), así que en la
práctica hace falta la mayoría. Aun así, una minoría de los miembros puede decidir.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open Constitucion (alMenos mayoriaAbsoluta mayoriaSimple)

/-! ## Arts. 54 y 55: integración y competencias -/

/-- Art. 54: "Los órganos colegiados se integran en número impar y con un mínimo de tres personas
naturales o jurídicas." -/
def integracionValida (miembros : Nat) : Bool := decide (miembros % 2 = 1) && decide (3 ≤ miembros)

example : [1, 2, 3, 4, 5].filter integracionValida = [3, 5] := by decide

/-- Asuntos que se quieren atribuir a un órgano colegiado. -/
inductive AsuntoDelColegiado where
  | politicasPublicas
  | reglamentacionInterna
  | planesYPresupuestos
  | supervisionDeLaEjecucion
  | nombramientoDeAutoridades
  | recursoDeImpugnacion
  deriving Repr, DecidableEq

/-- Art. 55: "En ningún caso serán competentes para conocer y resolver recursos de impugnación, en
vía administrativa." Los otros cinco asuntos son los que el artículo manda tomar en cuenta. -/
def puedeAtribuirseAlColegiado (a : AsuntoDelColegiado) : Bool :=
  !decide (a = .recursoDeImpugnacion)

/-! ## Art. 58: quórum y decisión -/

/-- Art. 58: "Para la instalación de un órgano colegiado se requiere la presencia, al menos, de la
mitad de sus miembros." -/
def hayQuorumColegiado (presentes miembros : Nat) : Bool := alMenos 1 2 presentes miembros

/-- Con la integración impar del Art. 54, la mitad del Art. 58 es la mayoría de los miembros. -/
theorem quorum_es_mayoria (presentes miembros : Nat) (h : integracionValida miembros = true) :
    hayQuorumColegiado presentes miembros = mayoriaAbsoluta presentes miembros := by
  simp only [integracionValida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [hayQuorumColegiado, alMenos, mayoriaAbsoluta, decide_eq_decide]
  omega

/-- De cinco miembros hacen falta tres. -/
example : hayQuorumColegiado 2 5 = false ∧ hayQuorumColegiado 3 5 = true := by decide

/-- Art. 58: "Las decisiones se adoptarán por la mayoría simple de votos afirmativos de los miembros
asistentes a la sesión." Es más de la mitad de quienes asisten, así que quien se abstiene cuenta en
la base (I-2005). -/
def decisionAdoptada (afirmativos asistentes : Nat) : Bool := mayoriaAbsoluta afirmativos asistentes

/-- Una sesión: miembros del órgano, asistentes y votos. -/
structure Votacion where
  miembros : Nat
  asistentes : Nat
  afirmativos : Nat
  enContra : Nat
  deriving Repr, DecidableEq

/-- Nadie vota sin asistir y nadie vota dos veces. -/
def Votacion.valida (v : Votacion) : Prop :=
  v.afirmativos + v.enContra ≤ v.asistentes ∧ v.asistentes ≤ v.miembros

/-- La decisión vale si hubo quórum y se alcanzó la mayoría. -/
def decisionValida (v : Votacion) : Bool :=
  hayQuorumColegiado v.asistentes v.miembros && decisionAdoptada v.afirmativos v.asistentes

/-- Lo que se adopta por mayoría de asistentes también gana a los votos en contra. -/
theorem adoptada_gana_a_los_contrarios (v : Votacion) (hv : v.valida)
    (h : decisionAdoptada v.afirmativos v.asistentes = true) :
    mayoriaSimple v.afirmativos v.enContra = true := by
  obtain ⟨h1, h2⟩ := hv
  simp only [decisionAdoptada, mayoriaAbsoluta, mayoriaSimple, decide_eq_true_eq] at *
  omega

/-- Las dos lecturas de la mayoría simple solo se separan si hay abstenciones. -/
theorem lecturas_iguales_sin_abstenciones (v : Votacion)
    (h : v.afirmativos + v.enContra = v.asistentes) :
    decisionAdoptada v.afirmativos v.asistentes = mayoriaSimple v.afirmativos v.enContra := by
  simp only [decisionAdoptada, mayoriaAbsoluta, mayoriaSimple, decide_eq_decide]
  omega

/-- Con cinco asistentes, dos a favor, uno en contra y dos abstenciones no hay decisión, aunque los
votos a favor superen a los contrarios. -/
example : decisionValida ⟨5, 5, 2, 1⟩ = false ∧ mayoriaSimple 2 1 = true := by decide

/-- Dos personas pueden decidir por un órgano de cinco. -/
example : decisionValida ⟨5, 3, 2, 1⟩ = true := by decide

/-- Una decisión válida reúne siempre más de la cuarta parte de los miembros. -/
theorem mas_de_un_cuarto_decide (v : Votacion) (h : decisionValida v = true) :
    v.miembros < 4 * v.afirmativos := by
  simp only [decisionValida, hayQuorumColegiado, decisionAdoptada, alMenos, mayoriaAbsoluta,
    Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Nueve miembros: bastan tres votos si asisten cinco. -/
example : decisionValida ⟨9, 5, 3, 2⟩ = true ∧ decisionValida ⟨9, 5, 2, 3⟩ = false := by decide

/-! ## Art. 59: convocatoria -/

/-- Lo que exige la convocatoria. -/
structure ConvocatoriaColegiado where
  /-- Se cursó a cada miembro, a la dirección que dio. -/
  cursadaACadaMiembro : Bool
  /-- Por un medio del que queda constancia en el expediente. -/
  conConstancia : Bool
  constaElOrdenDelDia : Bool
  acompanaLosDocumentos : Bool
  /-- Días entre la convocatoria y la sesión. -/
  diasDeAnticipacion : Nat
  deriving Repr, DecidableEq

/-- Art. 59: la convocatoria se cursa a cada miembro "por cualquier medio del que quede constancia
en el expediente, con al menos un día de anticipación." "En la convocatoria constará el orden del
día y se acompañará los documentos que deban ser tratados en la correspondiente sesión". -/
def convocatoriaColegiadoValida (c : ConvocatoriaColegiado) : Bool :=
  c.cursadaACadaMiembro && c.conConstancia && c.constaElOrdenDelDia && c.acompanaLosDocumentos &&
    decide (1 ≤ c.diasDeAnticipacion)

/-! ## Art. 60: sesión extraordinaria -/

/-- Causas para sesionar con la mayoría de los miembros, sin los requisitos de instalación. -/
structure CausaExtraordinaria where
  /-- Número 1: urgencia declarada por quien convoca y motivada en una situación de excepcional
  gravedad. -/
  urgenciaMotivada : Bool
  /-- Miembros que pidieron la convocatoria. -/
  peticionarios : Nat
  /-- Quien preside se negó a convocar dentro de los tres meses desde el requerimiento. -/
  negativaEnTresMeses : Bool
  /-- Número 3: ausencia definitiva y necesidad de nombrar a quien presida. -/
  faltaPresidente : Bool
  deriving Repr, DecidableEq

/-- Art. 60: vale con "la mayoría de los miembros del órgano colegiado" si se da uno de los tres
casos: urgencia "motivada debidamente en una situación de excepcional gravedad"; convocatoria
"requerida por la mayoría de los miembros del órgano colegiado" que quien preside "se haya negado a
efectuarla dentro de un período de tres meses, desde el requerimiento"; o "Cuando sea necesario
nombrar al presidente o quien lo sustituya, en caso de ausencia definitiva." Basta uno (I-2006). -/
def causaExtraordinaria (c : CausaExtraordinaria) (miembros : Nat) : Bool :=
  c.urgenciaMotivada || (mayoriaAbsoluta c.peticionarios miembros && c.negativaEnTresMeses) ||
    c.faltaPresidente

/-- Art. 60: también vale "cuando participen en ella todos sus miembros y adopten sus decisiones por
unanimidad." -/
def sesionExtraordinariaValida (c : CausaExtraordinaria) (v : Votacion) : Bool :=
  (mayoriaAbsoluta v.asistentes v.miembros && causaExtraordinaria c v.miembros &&
      decisionAdoptada v.afirmativos v.asistentes) ||
    (decide (v.asistentes = v.miembros) && decide (v.afirmativos = v.miembros))

/-- Sin causa extraordinaria, un solo voto que falte invalida lo decidido sin convocatoria. -/
theorem sin_causa_hace_falta_unanimidad (v : Votacion) (h : v.afirmativos < v.miembros) :
    sesionExtraordinariaValida ⟨false, 0, false, false⟩ v = false := by
  have h1 : v.afirmativos ≠ v.miembros := by omega
  simp [sesionExtraordinariaValida, causaExtraordinaria, mayoriaAbsoluta, h1]

/-- Cuatro de cinco no bastan sin causa; con urgencia motivada bastan dos votos de tres
asistentes. -/
example : sesionExtraordinariaValida ⟨false, 0, false, false⟩ ⟨5, 5, 4, 1⟩ = false ∧
    sesionExtraordinariaValida ⟨false, 0, false, false⟩ ⟨5, 5, 5, 0⟩ = true ∧
    sesionExtraordinariaValida ⟨true, 0, false, false⟩ ⟨5, 3, 2, 1⟩ = true ∧
    sesionExtraordinariaValida ⟨false, 2, true, false⟩ ⟨5, 3, 2, 1⟩ = false := by decide

/-! ## Arts. 62 y 63: acta, responsabilidad y voto particular -/

/-- Art. 62: contenido mínimo del acta: "Nómina de los miembros asistentes", "El orden del día",
"Lugar y fecha", "Aspectos principales de los debates y deliberaciones" y "Decisiones adoptadas, con
la respectiva responsabilidad prevista en el ordenamiento jurídico". -/
structure Acta where
  nomina : Bool
  ordenDelDia : Bool
  lugarYFecha : Bool
  debates : Bool
  decisiones : Bool
  deriving Repr, DecidableEq

def Acta.completa (a : Acta) : Bool :=
  a.nomina && a.ordenDelDia && a.lugarYFecha && a.debates && a.decisiones

/-- Sentido del voto de un miembro. -/
inductive Voto where
  | aFavor
  | enContra
  | abstencion
  deriving Repr, DecidableEq

/-- Art. 63: "Cuando los miembros del órgano voten en contra o se abstengan, quedan exentos de la
responsabilidad, que en su caso, pueda derivarse de las decisiones adoptadas." -/
def exentoDeResponsabilidad : Voto → Bool
  | .aFavor => false
  | .enContra | .abstencion => true

/-- Siempre responde alguien: si la decisión se adoptó, hubo al menos un voto a favor, y ese voto no
está exento. -/
theorem alguien_responde (v : Votacion) (h : decisionValida v = true) :
    1 ≤ v.afirmativos ∧ exentoDeResponsabilidad .aFavor = false := by
  have := mas_de_un_cuarto_decide v h
  exact ⟨by omega, rfl⟩

/-- Art. 63: quien discrepa puede formular "su voto particular por escrito en el término de tres
días desde la fecha de finalización de la sesión." Son días hábiles. -/
def votoParticularOportuno (cal : COGEP.Calendario) (finDeLaSesion entrega : Nat) : Bool :=
  COGEP.enTermino cal 3 finDeLaSesion entrega

/-- La sesión termina un viernes: el voto particular cabe desde ese mismo día hasta el miércoles. -/
example : votoParticularOportuno (COGEP.semanaHabil []) 4 4 = true ∧
    votoParticularOportuno (COGEP.semanaHabil []) 4 9 = true ∧
    votoParticularOportuno (COGEP.semanaHabil []) 4 10 = false := by decide

end LeyesEcuador.COA
