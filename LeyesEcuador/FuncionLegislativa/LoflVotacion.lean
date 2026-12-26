import LeyesEcuador.FuncionLegislativa.LoflLeyes

/-!
# Votación (Ley Orgánica de la Función Legislativa, Arts. 142 a 151 y 157)

Autor: Daniel Sánchez

Cómo se cuentan los votos, cuándo puede repetirse una votación y cuándo una sesión es
reservada. El Art. 142 tiene una regla con mucho peso: el voto en blanco se suma a la
votación mayoritaria y cuenta para la mayoría absoluta.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Art. 142: los votos -/

/-- El resultado de una votación. -/
structure Votacion where
  aFavor : Nat
  enContra : Nat
  abstenciones : Nat
  enBlanco : Nat
  deriving Repr, DecidableEq

def Votacion.presentes (v : Votacion) : Nat := v.aFavor + v.enContra + v.abstenciones + v.enBlanco

/-- Art. 142: "El voto podrá ser afirmativo, negativo, de abstención y en blanco. En este último
caso, estos votos se sumarán a la votación mayoritaria, y se computarán para la conformación de la
mayoría absoluta." Los blancos van a la opción con más votos entre el sí y el no; si empatan, a
ninguna (I-2624). -/
def aFavorConBlancos (v : Votacion) : Nat :=
  if v.enContra < v.aFavor then v.aFavor + v.enBlanco else v.aFavor

/-- El voto en blanco cuenta para la mayoría absoluta. Para la calificada el artículo no lo dice, y
se cuentan solo los afirmativos (I-2624). -/
def apruebaPorAbsoluta (v : Votacion) (miembros : Nat) : Bool :=
  absolutaLofl (aFavorConBlancos v) miembros

def apruebaPorCalificada (v : Votacion) (miembros : Nat) : Bool := calificada v.aFavor miembros

/-- Una ley puede aprobarse con 39 votos afirmativos si hay 38 negativos y 38 en blanco. Si esos 38
se abstienen, no se aprueba. -/
theorem los_blancos_hacen_mayoria :
    apruebaPorAbsoluta ⟨39, 38, 0, 38⟩ 151 = true ∧ apruebaPorAbsoluta ⟨39, 38, 38, 0⟩ 151 = false := by
  decide

/-- La Constitución pide que la ley orgánica la apruebe la mayoría absoluta de los miembros.
Contando solo los votos a favor, esos 39 están lejos de 77. -/
theorem los_blancos_y_el_art133 :
    apruebaPorAbsoluta ⟨39, 38, 0, 38⟩ 151 = true ∧ aprobaLeyOrganica 39 151 = false := by decide

/-- Los blancos nunca bajan la votación a favor. -/
theorem blancos_solo_suman (v : Votacion) : v.aFavor ≤ aFavorConBlancos v := by
  unfold aFavorConBlancos
  split <;> omega

/-- Una mayoría de votos en contra no se vuelve aprobación por los blancos. -/
theorem blancos_no_cambian_al_ganador (v : Votacion) (h : v.aFavor ≤ v.enContra) :
    aFavorConBlancos v = v.aFavor := by
  have : ¬ v.enContra < v.aFavor := by omega
  simp [aFavorConBlancos, this]

/-- Dos tercios no se alcanzan con blancos: con 100 a favor y 51 en blanco no hay mayoría
calificada. -/
example : apruebaPorCalificada ⟨100, 0, 0, 51⟩ 151 = false ∧
    apruebaPorAbsoluta ⟨100, 0, 0, 51⟩ 151 = true := by decide

/-- Las formas de votar del Art. 142. -/
inductive FormaDeVotar where
  | ordinaria
  | nominativa
  | nominal
  deriving Repr, DecidableEq

/-- Art. 142: solo en la votación nominal hay "un máximo de tres minutos para justificar su voto,
sin derecho a réplica". La nominativa es "sin argumentación alguna". -/
def minutosParaJustificar : FormaDeVotar → Nat
  | .nominal => 3
  | _ => 0

/-- Una votación nominal de 151 puede durar 7 horas y 33 minutos. -/
example : 151 * minutosParaJustificar .nominal = 7 * 60 + 33 := by decide

/-- Art. 142: la forma la decide la Presidencia "o por decisión de la mayoría absoluta de los
miembros de la Asamblea". -/
def formaDeLaVotacion (dePresidencia : FormaDeVotar) (pideElPleno : Option FormaDeVotar)
    (votos miembros : Nat) : FormaDeVotar :=
  match pideElPleno with
  | some f => if absolutaLofl votos miembros then f else dePresidencia
  | none => dePresidencia

/-- Quién puede votar en la votación telemática. -/
structure VotoTelematico where
  fuerzaMayorOJustificacion : Bool
  representaAlExteriorYEstaAlli : Bool
  /-- Meses de gestión ya cumplidos. -/
  mesesDeGestion : Nat
  enfermedadGrave : Bool
  deriving Repr

/-- Art. 142: el voto telemático cabe "en caso fortuito, fuerza mayor o por circunstancias que lo
justifiquen", para quienes representan al exterior y están allí "luego de los primeros seis meses de
gestión legislativa", y "por enfermedad grave". -/
def puedeVotarTelematicamente (v : VotoTelematico) : Bool :=
  v.fuerzaMayorOJustificacion || (v.representaAlExteriorYEstaAlli && decide (6 ≤ v.mesesDeGestion))
    || v.enfermedadGrave

/-- Cumplidos seis meses, quien está en el exterior ya puede votar desde allí; con cinco, todavía no. -/
example : puedeVotarTelematicamente ⟨false, true, 6, false⟩ = true ∧
    puedeVotarTelematicamente ⟨false, true, 5, false⟩ = false := by decide

/-- Art. 142: quienes "tengan conflicto de intereses en la aprobación de un proyecto de ley o de una
resolución, se abstendrán en la votación, sin perjuicio de que principalicen a su suplente". El
escaño puede votar si actúa el suplente. -/
def escanoPuedeVotar (conflictoDelPrincipal actuaElSuplente : Bool) : Bool :=
  !conflictoDelPrincipal || actuaElSuplente

/-- Art. 142: si una comisión no alcanza la votación requerida, "fenecido el plazo de ley, estos
pasarán a conocimiento del Pleno de la Asamblea Nacional". Vale para los proyectos de ley y la
fiscalización. -/
def pasaAlPleno (alcanzoLaVotacion vencioElPlazo : Bool) : Bool := !alcanzoLaVotacion && vencioElPlazo

/-! ## Arts. 144 a 146: publicación, reconsideración y comprobación -/

/-- Art. 144: los registros se publican "en un plazo máximo de cuarenta y ocho horas luego de
concluida la sesión". -/
def publicacionATiempo (horas : Nat) : Bool := decide (horas ≤ 48)

/-- Art. 145: se pide la reconsideración "en la misma o en la siguiente sesión", se aprueba "por
mayoría absoluta", y "No podrá pedirse la reconsideración de lo que ya fue reconsiderado."
`sesionesDespues` es 0 en la misma sesión. -/
def reconsidera (sesionesDespues : Nat) (yaReconsiderado : Bool) (votos miembros : Nat) : Bool :=
  decide (sesionesDespues ≤ 1) && !yaReconsiderado && absolutaLofl votos miembros

example : reconsidera 1 false 77 151 = true ∧ reconsidera 2 false 77 151 = false ∧
    reconsidera 0 true 151 151 = false := by decide

/-- Reabrir una resolución cuesta más que haberla aprobado: 40 votos la aprueban con 77 presentes y
hacen falta 77 para reconsiderarla. -/
theorem reabrir_cuesta_mas :
    apruebaDecision .acuerdoOResolucion 1 40 77 151 false = true ∧ reconsidera 0 false 76 151 = false := by
  decide

/-- Art. 146: la comprobación "se realizará por una sola vez, en la misma forma en que se tomó la
primera votación", "inmediatamente después de proclamado el resultado", y "sólo podrán votar las y
los asambleístas que hubieren estado presentes en la primera votación". -/
def votaEnLaComprobacion (yaSeComprobo inmediatamente estuvoEnLaPrimera : Bool) : Bool :=
  !yaSeComprobo && inmediatamente && estuvoEnLaPrimera

/-- Quien llegó después de la primera votación no puede votar en la comprobación. En una
reconsideración aprobada el artículo no pone ese límite. -/
example : votaEnLaComprobacion false true false = false := by decide

/-! ## Arts. 150, 151 y 157: comisión general, reserva y participación -/

/-- Art. 150: el Pleno se declara en comisión general por iniciativa de la Presidencia "o a pedido
de la mayoría absoluta de sus miembros". -/
def declaraComisionGeneral (iniciativaDeLaPresidencia : Bool) (piden miembros : Nat) : Bool :=
  iniciativaDeLaPresidencia || absolutaLofl piden miembros

/-- Art. 150: "no podrán adoptar resolución alguna mientras se desarrolla la comisión general". -/
def puedeResolver (enComisionGeneral : Bool) (alcanzaLosVotos : Bool) : Bool :=
  !enComisionGeneral && alcanzaLosVotos

/-- Art. 151: las sesiones son públicas. "En casos excepcionales, por motivos de seguridad nacional,
previa calificación del Pleno de la Asamblea Nacional y con el voto favorable de la mayoría
absoluta, podrá declararse la reserva". En las comisiones, "la mayoría absoluta de sus miembros".
`integrantes` son los del órgano que decide. -/
def sesionReservada (seguridadNacional : Bool) (votos integrantes : Nat) : Bool :=
  seguridadNacional && absolutaLofl votos integrantes

/-- Sin un motivo de seguridad nacional, ni la unanimidad cierra la sesión. -/
theorem sin_motivo_es_publica (v n : Nat) : sesionReservada false v n = false := rfl

/-- Art. 157: "Asambleísta por un día" permite "a uno o más representantes de la ciudadanía
participar con voz en la comisión legislativa durante el debate". "En caso de que una sesión o un
punto del orden del día por tratarse tenga el carácter de reservado, no podrá aplicarse el
mecanismo". El par dice si tiene voz y si tiene voto. -/
def asambleistaPorUnDia (reservada : Bool) : Bool × Bool := (!reservada, false)

/-- La ciudadanía nunca vota en la Asamblea con este mecanismo. En los gobiernos autónomos, la silla
vacía del Art. 101 de la Constitución sí participa en la toma de decisiones. -/
theorem por_un_dia_no_vota (r : Bool) : (asambleistaPorUnDia r).2 = false := rfl

end LeyesEcuador.FuncionLegislativa
