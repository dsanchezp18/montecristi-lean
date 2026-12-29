/-!
# Buenas prácticas regulatorias (COPCI, Arts. 237, 238, 241, 242 y 246)

Autor: Daniel Sánchez

A quién obliga el Libro VII, cuándo se hace análisis de impacto, qué información sustenta una
regulación y cada cuánto se actualiza la agenda. Los demás artículos del Libro son programáticos.
-/

namespace LeyesEcuador.COPCI

inductive Organo where
  | funcionEjecutiva
  | otraFuncion
  | gobiernoAutonomo
  deriving Repr, DecidableEq

structure Regulacion where
  organo : Organo
  aplicacionGeneral : Bool
  cumplimientoObligatorio : Bool
  deriving Repr, DecidableEq

/-- Art. 238: "Regulación significa una medida de aplicación general, de cumplimiento
obligatorio"; la autoridad reguladora es un órgano "que forme parte de la Función Ejecutiva".
Art. 237: "Toda autoridad reguladora está obligada a aplicar buenas prácticas regulatorias". -/
def sujetaABuenasPracticas (m : Regulacion) : Bool :=
  m.organo == .funcionEjecutiva && m.aplicacionGeneral && m.cumplimientoObligatorio

theorem gad_no_sujeto (g o : Bool) : sujetaABuenasPracticas ⟨.gobiernoAutonomo, g, o⟩ = false := by
  simp [sujetaABuenasPracticas]

/-- Art. 246: "Las autoridades reguladoras realizarán un análisis de impacto en toda propuesta que
cree costos de cumplimiento". -/
def requiereAnalisisDeImpacto (m : Regulacion) (creaCostosDeCumplimiento : Bool) : Bool :=
  sujetaABuenasPracticas m && creaCostosDeCumplimiento

/-- Art. 241: las autoridades identifican la información que sustenta la regulación, "salvo que
la misma fuere reservada o confidencial". -/
def debeIdentificarLaInformacion (reservada confidencial : Bool) : Bool :=
  !reservada && !confidencial

/-- Art. 242: "La lista de regulaciones, con su respectiva agenda y cronograma, será actualizada
anualmente." Se lee como al menos una vez en cada año calendario (I-3713). -/
def agendaAlDia (anioDeLaUltimaActualizacion anioActual : Nat) : Bool :=
  decide (anioActual ≤ anioDeLaUltimaActualizacion)

end LeyesEcuador.COPCI
