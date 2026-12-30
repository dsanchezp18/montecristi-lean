import LeyesEcuador.COGEP.Terminos

/-!
# Inversión, arbitraje y contrato de inversión (COPCI, Arts. 13, 16.1, 18, 19, 25 y 26)

Autor: Daniel Sánchez

También los dos artículos sin número sobre arbitraje que siguen al Art. 16.2. Los montos están en
centavos y los términos se cuentan en días hábiles (I-601).
-/

namespace LeyesEcuador.COPCI

open COGEP (Calendario enTermino semanaHabil)

/-! ## Art. 13: inversión nacional, extranjera y nueva -/

/-- Quién es propietario o controla la inversión. -/
inductive Titular where
  | ecuatoriano
  | extranjeroResidente
  | extranjeroNoResidente
  deriving Repr, DecidableEq

inductive OrigenDeLaInversion where
  | nacional
  | extranjera
  deriving Repr, DecidableEq

/-- Art. 13, letra c): es extranjera la de extranjeros domiciliados afuera "o que implique capital
que no se hubiere generado en el Ecuador". Letra d): es nacional la de ecuatorianos o extranjeros
residentes, "salvo que demuestren que se trate de capital no generado en el Ecuador". Y no es
extranjera la de una empresa cuyas acciones o control mayoritario "le pertenezca a una persona
natural o sociedad ecuatoriana". Para un ecuatoriano con capital de afuera se sigue la letra d)
(I-3603). -/
def origen (t : Titular) (capitalGeneradoFuera controlEcuatoriano : Bool) : OrigenDeLaInversion :=
  if controlEcuatoriano then .nacional
  else match t with
    | .extranjeroNoResidente => .extranjera
    | .extranjeroResidente => if capitalGeneradoFuera then .extranjera else .nacional
    | .ecuatoriano => .nacional

example : origen .extranjeroResidente true false = .extranjera := by decide

theorem control_ecuatoriano_es_nacional (t : Titular) (f : Bool) :
    origen t f true = .nacional := rfl

/-- Art. 13, letra b): la inversión nueva debe ampliar la capacidad productiva y
"obligatoriamente generen nuevas fuentes de trabajo"; "El mero cambio de propiedad de activos
entre partes relacionadas, no implica inversión nueva". Para lo no tributario también lo es la de
una asociación público-privada. -/
def esInversionNueva (ampliaCapacidad generaTrabajo cambioEntreRelacionadas asociacionPP
    paraFinesTributarios : Bool) : Bool :=
  (!paraFinesTributarios && asociacionPP)
    || (ampliaCapacidad && generaTrabajo && !cambioEntreRelacionadas)

theorem sin_empleo_no_hay_inversion_nueva_tributaria (a r p : Bool) :
    esInversionNueva a false r p true = false := by
  simp [esInversionNueva]

/-! ## Arbitraje (artículos sin número que siguen al Art. 16.2) -/

/-- Art. innumerado-tras-16.2-1: "El estado ecuatoriano deberá pactar arbitraje nacional o
internacional para resolver disputas generadas a través de contratos de inversión". -/
def arbitrajeObligatorio : Bool := true

/-- Art. innumerado-tras-16.2-2: "Para contratos de inversión que superen los diez millones de
dólares de los Estados Unidos de América, el Estado deberá pactar arbitraje nacional o
internacional en derecho". Debajo de ese monto rige la obligación general del artículo anterior,
que no exige que sea en derecho (I-3604). -/
def debeSerEnDerecho (montoCentavos : Nat) : Bool := decide (usd 10000000 < montoCentavos)

example : debeSerEnDerecho (usd 10000000) = false ∧ debeSerEnDerecho (usd 10000001) = true := by
  decide

/-- Reglas que el artículo nombra como ejemplo. -/
inductive ReglasDeArbitraje where
  | cnudmiConCPA
  | cci
  | ciac
  | otras
  deriving Repr, DecidableEq

/-- Art. innumerado-tras-16.2-2: la controversia se resuelve "a elección del reclamante" y "Las
reglas de arbitraje de emergencia no se aplicarán en ningún caso." La lista de reglas es "entre
otras", así que no cierra la elección. -/
def reglasAdmisibles (_ : ReglasDeArbitraje) (deEmergencia : Bool) : Bool := !deEmergencia

/-! ## Art. 18: propiedad del inversionista -/

/-- Art. 18: "No se decretarán ni ejecutarán confiscaciones a las inversiones nacionales o
extranjeras." La expropiación es "de bienes inmuebles con el objeto de ejecutar planes de
desarrollo social, manejo sustentable del ambiente y de bienestar colectivo", con el
procedimiento legal, sin discriminar y con indemnización justa. -/
def expropiacionValida (esInmueble finPrevisto procedimientoLegal discriminatoria
    indemnizacionJusta : Bool) : Bool :=
  esInmueble && finPrevisto && procedimientoLegal && !discriminatoria && indemnizacionJusta

theorem sin_indemnizacion_no_hay_expropiacion (a b c d : Bool) :
    expropiacionValida a b c d false = false := by
  simp [expropiacionValida]

/-! ## Art. 19: transferencias al exterior -/

/-- Art. 19, letra d): "Libre transferencia al exterior, en divisas, de las ganancias periódicas o
utilidades que provengan de la inversión extranjera registrada, una vez cumplidas las
obligaciones concernientes a la participación de los trabajadores, las obligaciones tributarias
pertinentes y demás obligaciones legales". -/
def puedeRemitirUtilidades (registrada participacion tributarias otras : Bool) : Bool :=
  registrada && participacion && tributarias && otras

/-- Art. 19, letra e): la "Libre remisión de los recursos que se obtengan por la liquidación total
o parcial" de la empresa o la venta de acciones pide las obligaciones tributarias y otras
responsabilidades. -/
def puedeRemitirLiquidacion (registrada tributarias otras : Bool) : Bool :=
  registrada && tributarias && otras

/-! ## Art. 25: trámite y contenido del contrato de inversión -/

/-- Art. 25: el dictamen del ente de finanzas se emite "en un término no mayor a sesenta (60) días
contados a partir de que el Ministerio de Economía y Finanzas reciba el requerimiento de forma
oficial y completa". -/
def dictamenOportuno (cal : Calendario) (recepcion emision : Nat) : Bool :=
  enTermino cal 60 recepcion emision

/-- Art. 25: los informes tienen "un término máximo de quince (15) días"; "en el caso de no obtener
respuesta en el término establecido se entenderá afirmativo". -/
def informeSeEntiendeAfirmativo (cal : Calendario) (solicitud hoy : Nat) (respondido : Bool) :
    Bool :=
  !respondido && decide (solicitud < hoy) && !enTermino cal 15 solicitud hoy

/-- Pedido un lunes (día 0): el término de quince días hábiles vence el lunes de la cuarta
semana. -/
example : informeSeEntiendeAfirmativo (semanaHabil []) 0 21 false = false ∧
    informeSeEntiendeAfirmativo (semanaHabil []) 0 22 false = true := by decide

/-- Art. 25: "Los beneficios tributarios acumulados durante el periodo de la inversión no
excederán en ningún caso el monto de la inversión." Beneficio que todavía se puede usar. -/
def beneficioUtilizable (inversion acumulado beneficio : Nat) : Nat :=
  min beneficio (inversion - acumulado)

theorem beneficios_no_pasan_de_la_inversion (i a b : Nat) (h : a ≤ i) :
    a + beneficioUtilizable i a b ≤ i := by
  unfold beneficioUtilizable
  omega

/-! ## Arts. 26 y 16.1: vigencia -/

/-- Art. 26: "El plazo de vigencia de los contratos de inversión será de hasta 15 años", renovable
"hasta por el mismo plazo originalmente concedido". Si hay un título habilitante, manda este. Se
admite una sola renovación (I-3605). -/
def plazoValido (anios : Nat) (renovacion : Option Nat) : Bool :=
  decide (anios ≤ 15) && renovacion.all (fun r => decide (r ≤ anios))

/-- Con una renovación, un contrato sin título habilitante no pasa de treinta años. -/
theorem contrato_hasta_treinta (a r : Nat) (h : plazoValido a (some r) = true) : a + r ≤ 30 := by
  simp only [plazoValido, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 16.1: la estabilidad jurídica de la norma sectorial declarada esencial tiene un plazo que
"será el mismo plazo del contrato de inversión". -/
def plazoDeEstabilidadJuridica (plazoDelContrato : Nat) : Nat := plazoDelContrato

end LeyesEcuador.COPCI
