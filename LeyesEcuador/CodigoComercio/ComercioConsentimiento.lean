import LeyesEcuador.Basico

/-!
# Formación del contrato mercantil (Código de Comercio, Arts. 217 a 247)

Autor: Daniel Sánchez

Los plazos se cuentan en días de calendario y el día 0 es un lunes (I-4103).
-/

namespace LeyesEcuador.CodigoComercio.Consentimiento

/-- Art. 217: si la prestación es irrisoria en su monto, "no habrá contrato conmutativo o de
prestaciones correlativas, y en consecuencia el contrato o cláusula será absolutamente nulo."
Art. 217: "A petición de la parte legitimada para resolver el contrato, el órgano jurisdiccional
podrá adaptar el contrato o la cláusula". -/
inductive Efecto where
  | valido
  | nulo
  | adaptable
  deriving Repr, DecidableEq

def efectoDeLaPrestacion (irrisoria pideAdaptacion : Bool) : Efecto :=
  if irrisoria then (if pideAdaptacion then .adaptable else .nulo) else .valido

/-- Art. 219: "El contrato es mercantil desde el momento que se celebre con un comerciante o
empresario y se refiera a actos de comercio." -/
def esMercantil (conComerciante actoDeComercio : Bool) : Bool := conComerciante && actoDeComercio

/-- Art. 221: quien interrumpe las negociaciones "con mala fe, deberá asumir su responsabilidad,
por los daños y perjuicios". Art. 221: hay mala fe, por ejemplo, con carta de intención en la
que "la retractación no hubiere sido considerada como una de las opciones" y gastos de la
contraparte. -/
def respondePorRetirarse (hayCarta preveRetractacion gastos otraMalaFe : Bool) : Bool :=
  (hayCarta && !preveRetractacion && gastos) || otraMalaFe

/-- Art. 223: al resolverse un contrato de ejecución instantánea se restituye lo entregado; si no
es posible en especie, "se procederá a la respectiva indemnización de los daños y perjuicios". -/
def aRestituir (posibleEnEspecie : Bool) (danos : Nat) : Nat :=
  if posibleEnEspecie then 0 else danos

/-- Art. 224: "Se reputan cumplidas, las obligaciones ejecutadas antes de la terminación del
contrato de tracto sucesivo." -/
def seReputanCumplidas (ejecutadas : List Nat) (terminacion : Nat) : List Nat :=
  ejecutadas.filter (fun d => decide (d < terminacion))

/-! ## Arts. 225 a 233: oferta y aceptación -/

/-- Art. 225: "Toda propuesta no dirigida a una o varias personas determinadas, será considerada
como una simple invitación a cualquier persona a hacer ofertas, a menos que la persona que haga
la propuesta indique claramente lo contrario." -/
def esOferta (destinatarioDeterminado indicaLoContrario : Bool) : Bool :=
  destinatarioDeterminado || indicaLoContrario

/-- Art. 226: la propuesta verbal requiere que "sea aceptada inmediatamente por la persona a quien
se dirige, salvo que el proponente establezca un plazo". Art. 226: la hecha por teléfono "se
asimilará para los efectos de su aceptación o rechazo a la propuesta verbal entre presentes." -/
def aceptacionVerbalOportuna (inmediata : Bool) (plazo : Option Nat) (dias : Nat) : Bool :=
  match plazo with
  | some p => decide (dias ≤ p)
  | none => inmediata

/-- Art. 227: la propuesta escrita "deberá ser aceptada o rechazada dentro de los tres días
siguientes a la recepción de la propuesta, salvo que la propuesta tenga un plazo diferente." -/
def vencimientoDeLaPropuesta (recepcion : Nat) (plazo : Option Nat) : Nat :=
  recepcion + plazo.getD 3

/-- Art. 229: si la aceptación no puede entregarse el día del vencimiento por ser feriado o no
laborable donde está el oferente, "el plazo se prorrogará hasta el primer día laborable
siguiente." Art. 229: los feriados "no se excluirán del cómputo del plazo". -/
def primerLaborable (laborable : Nat → Bool) (dia : Nat) : Nat :=
  ((List.range 60).map (dia + ·)).find? laborable |>.getD dia

def laborablesDeSemana (d : Nat) : Bool := decide (d % 7 < 5)

/-- Propuesta recibida un miércoles (día 2): los tres días vencen el sábado y se prorrogan al
lunes (día 7). -/
example : primerLaborable laborablesDeSemana (vencimientoDeLaPropuesta 2 none) = 7 := by decide

/-- Art. 228: "Con la aceptación total de la oferta el contrato queda perfeccionado en el acto";
"El silencio o la inacción, por sí solos, constituirán negativa". La tácita vale "siempre que el
proponente tenga conocimiento de tal hecho dentro del plazo". Art. 231: "La aceptación
condicional, parcial, limitativa, con salvedades o extemporánea, será considerada como una nueva
propuesta." La tácita conocida fuera de plazo se trata como extemporánea (I-4617). -/
inductive Respuesta where
  | silencio
  | total (oportuna : Bool)
  | condicional
  | ejecucion (conocidaEnPlazo : Bool)
  deriving Repr, DecidableEq

inductive Resultado where
  | perfeccionado
  | negativa
  | nuevaPropuesta
  deriving Repr, DecidableEq

def resultado : Respuesta → Resultado
  | .silencio => .negativa
  | .total true => .perfeccionado
  | .total false => .nuevaPropuesta
  | .condicional => .nuevaPropuesta
  | .ejecucion true => .perfeccionado
  | .ejecucion false => .nuevaPropuesta

theorem silencio_nunca_perfecciona : resultado .silencio ≠ .perfeccionado := by decide

/-- Art. 228: perfeccionado, surte sus efectos "salvo la muerte o incapacidad legal del
proponente." -/
def surteEfectos (r : Respuesta) (proponenteMuertoOIncapaz : Bool) : Bool :=
  resultado r == .perfeccionado && !proponenteMuertoOIncapaz

/-- Art. 230: "La propuesta será irrevocable mientras no haya vencido el plazo para su
aceptación." Art. 230: "La oferta, aun cuando sea irrevocable, quedará extinguida cuando su
rechazo llegue al oferente." -/
def ofertaViva (hoy vence : Nat) (llegoElRechazo : Bool) : Bool :=
  !llegoElRechazo && decide (hoy ≤ vence)

/-- Art. 230: retractarse dentro del plazo obliga a "indemnizar los perjuicios que con su
revocatoria cause al destinatario". -/
def indemnizaPorRetractar (hoy vence : Nat) (rechazada : Bool) (perjuicios : Nat) : Nat :=
  if ofertaViva hoy vence rechazada then perjuicios else 0

/-- Art. 232: con las mismas leyes, el contrato se celebra en la residencia de quien "hubiere
aceptado la oferta original, la oferta modificada o la contraoferta." Art. 232: las acciones
pueden plantearse en el domicilio del oferente "si allí queda la sede de sus operaciones o si
allí se va a ejecutar el contrato". -/
def puedeDemandarDondeElOferente (sedeAlli ejecutaAlli : Bool) : Bool := sedeAlli || ejecutaAlli

/-- Art. 233: "La falta de señalamiento de plazo hará exigible la oferta hasta la última hora
laborable del día siguiente de la última publicación". Art. 233: si al aceptar se agotaron las
mercaderías, "se tendrá por terminada la oferta por justa causa." Tampoco obliga si sus condiciones
fueron "modificadas por una oferta posterior." -/
def ofertaPublicaExigible (publicacion hoy : Nat) (plazo : Option Nat)
    (agotadas modificadaPorOtra : Bool) : Bool :=
  !modificadaPorOtra && !agotadas && decide (hoy ≤ plazo.getD (publicacion + 1))

/-- Art. 233: la oferta en vitrina con precio es obligatoria "mientras tales mercaderías estén
expuestas al público." -/
def ofertaEnVitrinaObliga (conPrecio expuesta : Bool) : Bool := conPrecio && expuesta

/-! ## Arts. 234 a 237: arras y vencimientos -/

/-- Art. 234: "La dación de arras no importa reserva del derecho de arrepentirse del contrato ya
perfecto, a menos que se hubiere estipulado lo contrario." Art. 235: la oferta de abandonarlas
o devolverlas dobladas "no exonera a los contratantes de la obligación de cumplir el contrato
perfecto." -/
def puedeArrepentirse (estipulado _ofreceLasArras : Bool) : Bool := estipulado

theorem ofrecer_las_arras_no_libera : puedeArrepentirse false true = false := rfl

/-- Art. 236: "Cumplido el contrato, o pagada una indemnización, las arras serán devueltas". -/
def arrasSeDevuelven (cumplido indemnizado : Bool) : Bool := cumplido || indemnizado

/-- Art. 237: "La obligación que vence en día domingo o en día festivo, es pagadera en el
siguiente día hábil." Art. 220: no se reconocen "términos de gracia ni usos que difieran el
cumplimiento de las obligaciones más allá del plazo". El sábado no festivo no se corre
(I-4104), pero lo que se corre no cae en sábado (I-4614). -/
def diaDePago (festivo : Nat → Bool) (vence : Nat) : Nat :=
  if vence % 7 = 6 || festivo vence then
    primerLaborable (fun d => laborablesDeSemana d && !festivo d) vence
  else vence

/-- Vence el domingo (día 6) y se paga el lunes; el sábado se paga el mismo sábado. -/
example : diaDePago (fun _ => false) 6 = 7 ∧ diaDePago (fun _ => false) 5 = 5 := by decide

/-- Vence un viernes festivo (día 4) y se paga el lunes. -/
example : diaDePago (· == 4) 4 = 7 := by decide

/-! ## Arts. 238 a 247: mensajes de datos -/

/-- Art. 238: en un acto ofertado por teléfono con débito directo o cobro automático, "la
aceptación siempre deberá ser expresa, empleándose para el efecto medios o canales electrónicos." -/
def aceptacionTelefonicaValida (debitoAutomatico expresa tacita porMedioElectronico : Bool) :
    Bool :=
  if debitoAutomatico then expresa && porMedioElectronico else expresa || tacita

/-- Art. 240: el mensaje proviene del proponente si fue enviado "Por el propio emisor", por una
persona facultada o "Por un sistema de información programado por el proponente o en su
nombre para que opere automáticamente." -/
inductive Remitente where
  | elEmisor
  | facultado
  | sistemaProgramado
  | otro
  deriving Repr, DecidableEq

def provieneDelProponente : Remitente → Bool
  | .otro => false
  | _ => true

/-- Art. 241: el mensaje se emite al entrar en un sistema fuera del control del emisor; si no sale
de su sistema, "se considerará expedido en el momento de su ingreso al destinatario." -/
def momentoDeEmision (salida : Option Nat) (ingresoAlDestinatario : Nat) : Nat :=
  salida.getD ingresoAlDestinatario

/-- Art. 242: la recepción ocurre cuando el destinatario accede al sistema designado; en uno no
designado, "cuando, habiendo tenido conocimiento de su acceso al sistema no designado, este
pueda recuperarlo." -/
def recibido (designado accedio conoce puedeRecuperar : Bool) : Bool :=
  if designado then accedio else conoce && puedeRecuperar

/-- Art. 243: "La recepción, confirmación de recepción, o apertura del mensaje de datos, no
implica aceptación del contrato." -/
def implicaAceptacion (_recibido _confirmado _abierto : Bool) : Bool := false

/-- Art. 244: "Cuando no se haya indicado que los efectos del mensaje de datos estarán
condicionados a la recepción de un acuse de recibo, se considerará que el mensaje de datos no ha
sido enviado." Se transcribe tal cual (I-4105: el "no" parece un error). -/
def noEnviadoSegunArt244 (condicionadoAAcuse : Bool) : Bool := !condicionadoAAcuse

/-- Art. 245: con acuse condicionado, sin acuse en plazo, quien envía avisa y fija "un plazo
razonable, no menor de 24 horas, para su recepción". -/
def plazoDeAvisoValido (horas : Nat) : Bool := decide (24 ≤ horas)

/-- Art. 245: vencido ese plazo sin acuse puede, avisando, "considerar que el mensaje de datos no
ha sido enviado". -/
def puedeTenerloPorNoEnviado (horas : Nat) (llegoElAcuse avisa : Bool) : Bool :=
  plazoDeAvisoValido horas && !llegoElAcuse && avisa

example : puedeTenerloPorNoEnviado 24 false true = true ∧
    puedeTenerloPorNoEnviado 23 false true = false := by decide

/-- El Art. 244 deja sin efecto el mensaje sin condición, mientras el Art. 245 regula el
condicionado: con la letra, todo mensaje corriente se tendría por no enviado. -/
theorem el_mensaje_corriente_no_se_habria_enviado : noEnviadoSegunArt244 false = true := rfl

/-- Art. 247: "De no convenir otra cosa el emisor y el destinatario", con varios establecimientos
cuenta "el que guarde una relación más estrecha con la operación subyacente" y, sin operación, el
principal; sin establecimiento, "se tendrá en cuenta su lugar de residencia habitual." -/
def lugarDelMensaje (convenido vinculado principal : Option Nat) (residencia : Nat) : Nat :=
  convenido.getD (vinculado.getD (principal.getD residencia))

end LeyesEcuador.CodigoComercio.Consentimiento
