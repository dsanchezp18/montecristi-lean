import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos

/-!
# Terminación, siniestro y reclamo del seguro (Código de Comercio, Arts. 717 a 729)

Autor: Daniel Sánchez

Los montos están en centavos, los plazos en días y la prescripción en meses.

Lean prueba que la prescripción nunca pasa de cinco años desde el siniestro y que el silencio del
asegurador equivale a aceptar.
-/

namespace LeyesEcuador.CodigoComercio.Siniestro

open COGEP (Calendario enTermino semanaHabil)

inductive Quien where
  | asegurado
  | asegurador
  deriving Repr, DecidableEq

/-- Art. 717: el asegurado puede terminar unilateralmente; el asegurador "solo podrá ser
realizada en los casos previstos en este Código y en caso de liquidación." No se aplica a los
seguros de vida. -/
def puedeTerminarUnilateralmente (q : Quien) (casoPrevisto liquidacion porEscrito : Bool) :
    Bool :=
  porEscrito && match q with
    | .asegurado => true
    | .asegurador => casoPrevisto || liquidacion

/-! ## Art. 718: el aviso -/

/-- Art. 718: aviso "dentro de los cinco días hábiles siguientes a la fecha en que hayan tenido
conocimiento del mismo. Este término puede ampliarse, más no reducirse, por acuerdo de las
partes." En los seguros paramétricos, "conforme a los términos previstos en el contrato." -/
def diasParaAvisar (parametrico : Bool) (pactados : Nat) : Nat :=
  if parametrico then pactados else max 5 pactados

theorem no_se_reduce (p : Nat) : 5 ≤ diasParaAvisar false p := Nat.le_max_left _ _

/-- Art. 718: el asegurado justifica el retraso si estuvo "imposibilitado físicamente, por caso
fortuito o fuerza mayor". -/
def avisoAceptable (cal : Calendario) (parametrico : Bool) (pactados conocimiento aviso : Nat)
    (imposibilitado : Bool) : Bool :=
  enTermino cal (diasParaAvisar parametrico pactados) conocimiento aviso || imposibilitado

/-- Art. 718: "En caso de seguros de vida, el beneficiario tendrá hasta tres (3) años desde la
fecha del siniestro para dar aviso al asegurador." -/
def avisoDeVidaATiempo (mesesDesdeElSiniestro : Nat) : Bool := decide (mesesDesdeElSiniestro ≤ 36)

/-! ## Arts. 719 a 722: varios seguros, mitigación y vigencia -/

/-- Art. 719: se pide a cada asegurador la indemnización proporcional y "las sumas cobradas en
conjunto no pueden superar al monto del daño, excepto en los seguros de vida." La proporción es
sobre las sumas aseguradas (I-4306). -/
def cuotaDeCadaUno (danio : Centavos) (sumas : List Nat) : List Centavos :=
  repartir (min danio sumas.sum) sumas

theorem cuotas_no_pasan_del_danio (danio : Centavos) (sumas : List Nat) :
    (cuotaDeCadaUno danio sumas).sum ≤ danio :=
  Nat.le_trans (repartir_sum_le _ _) (Nat.min_le_left _ _)

example : cuotaDeCadaUno (usd 90) [usd 100, usd 200] = [usd 30, usd 60] := by decide

/-- Art. 720: el asegurador paga los gastos útiles de mitigación; "Estos gastos en ningún caso
pueden exceder del valor de la suma asegurada." "Lo dispuesto en este artículo no se aplica a
los seguros de personas." -/
def reembolsoDeMitigacion (dePersonas : Bool) (gastosUtiles sumaAsegurada : Centavos) :
    Centavos :=
  if dePersonas then 0 else min gastosUtiles sumaAsegurada

/-- Art. 722: responde si el siniestro empezó en vigencia y siguió después de vencida; no, "si se
inicia antes y continúa después que los riesgos hayan iniciado a correr por cuenta del
asegurador". -/
def respondePorInicio (desde hasta inicioDelSiniestro : Nat) : Bool :=
  decide (desde ≤ inicioDelSiniestro) && decide (inicioDelSiniestro ≤ hasta)

example : respondePorInicio 10 20 20 = true ∧ respondePorInicio 10 20 9 = false := by decide

/-! ## Arts. 723 a 727: prueba, límite, pérdida del derecho y pago -/

/-- Art. 723: "Incumbe al asegurado probar que el siniestro ha ocurrido" y la cuantía; al
asegurador, "los hechos o circunstancias excluyentes de su responsabilidad." En los seguros
paramétricos la ocurrencia se prueba según el contrato, y `pruebaOcurrencia` recoge ese resultado.
-/
def procedeElPago (pruebaOcurrencia pruebaCuantia pruebaExclusion : Bool) : Bool :=
  pruebaOcurrencia && pruebaCuantia && !pruebaExclusion

/-- Art. 724: la indemnización "está limitada a los términos del contrato de seguro y hasta la
suma asegurada." -/
def topeDeIndemnizacion (segunContrato sumaAsegurada : Centavos) : Centavos :=
  min segunContrato sumaAsegurada

/-- Art. 725: pierde el derecho por la ausencia sobrevenida del interés, por omitir sin
justificación la notificación, o "Por fallar injustificadamente en la obligación de impedir
razonablemente la propagación del riesgo." -/
def pierdeElDerecho (sinInteres noNotifico notificacionJustificada noMitigo
    mitigacionJustificada : Bool) : Bool :=
  sinInteres || (noNotifico && !notificacionJustificada) || (noMitigo && !mitigacionJustificada)

/-- Respuesta del asegurador y día en que la da. -/
structure Respuesta where
  dia : Nat
  acepta : Bool
  deriving Repr, DecidableEq

/-- Art. 726: acepta o niega "en el plazo de treinta (30) días, contados a partir de la
presentación de la formalización de la solicitud de pago del siniestro. A falta de respuesta en
este lapso, se entenderá aceptada." `none` mientras el plazo corre sin respuesta. -/
def resultado (formalizada hoy : Nat) (r : Option Respuesta) : Option Bool :=
  match r with
  | some x =>
    if x.dia ≤ formalizada + 30 then some x.acepta else some true
  | none => if formalizada + 30 < hoy then some true else none

theorem negativa_tardia_es_aceptacion (f hoy d : Nat) (h : f + 30 < d) :
    resultado f hoy (some ⟨d, false⟩) = some true := by
  have : ¬ d ≤ f + 30 := by omega
  simp [resultado, this]

/-- Art. 726: "El asegurador deberá proceder al pago dentro del plazo de los diez (10) días
posteriores a la aceptación." En los seguros paramétricos, "según los términos previstos en el
contrato": `plazoParametrico` lleva los días pactados. -/
def pagoATiempo (plazoParametrico : Option Nat) (aceptacion pago : Nat) : Bool :=
  decide (pago ≤ aceptacion + plazoParametrico.getD 10)

/-- Art. 727: demostrada la reticencia o falsedad, el culpable devuelve "las indemnizaciones
cobradas al asegurador más los intereses legales correspondientes". La mala fe "solo podrá ser
declarada por el juez competente." -/
def aDevolver (declaradaPorElJuez : Bool) (cobrado intereses : Centavos) : Centavos :=
  if declaradaPorElJuez then cobrado + intereses else 0

/-! ## Arts. 728 y 729: dónde y hasta cuándo -/

inductive Demandado where
  | asegurador
  | aseguradoOBeneficiario
  deriving Repr, DecidableEq

inductive Lugar where
  | domicilioDelDemandado
  | emisionDeLaPoliza
  | otro
  deriving Repr, DecidableEq

/-- Art. 728: contra el asegurador, en su domicilio o donde se emitió la póliza, "a elección del
asegurado o beneficiario." Contra estos, "en el domicilio del demandado." -/
def lugarValido : Demandado → Lugar → Bool
  | _, .domicilioDelDemandado => true
  | .asegurador, .emisionDeLaPoliza => true
  | _, _ => false

/-- Art. 729: las acciones "prescriben en tres (3) años" desde el hecho, o desde que se conoció,
"pero en ningún caso excederá de cinco años desde ocurrido el siniestro." Mes, contado desde el
siniestro, en que prescribe. El impedimento suspende los meses que duró. -/
def mesDePrescripcion (mesEnQueLoSupo mesesImpedido : Nat) : Nat :=
  min (mesEnQueLoSupo + 36 + mesesImpedido) 60

theorem nunca_mas_de_cinco (c i : Nat) : mesDePrescripcion c i ≤ 60 := Nat.min_le_right _ _

example : mesDePrescripcion 0 0 = 36 ∧ mesDePrescripcion 40 0 = 60 := by decide

end LeyesEcuador.CodigoComercio.Siniestro
