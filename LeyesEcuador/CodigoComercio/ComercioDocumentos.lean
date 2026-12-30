import LeyesEcuador.Basico

/-!
# Carta de crédito y factura comercial negociable (Código de Comercio, Arts. 192 a 212)

Autor: Daniel Sánchez

Los plazos se cuentan en días de calendario (I-4101). Los montos están en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Documentos

/-! ## Arts. 192 a 196: la carta de crédito -/

/-- Art. 193: "También deberá contener la cantidad por la cual se abre el crédito; y, si no se
expresare, será considerada como simple introducción o recomendación." -/
def esCartaDeCredito (cantidad : Option Nat) : Bool := cantidad.isSome

/-- Art. 192: se puede autorizar al tomador a girar "hasta por la suma que ella indique; pero la
letra deberá estar adherida a la carta de crédito que le sirve de base." -/
def giroAutorizado (maximo letra : Nat) (adherida : Bool) : Bool :=
  adherida && decide (letra ≤ maximo)

/-- Art. 196: "El tomador deberá poner en la misma carta los recibos por las cantidades que
reciba". Lo que queda disponible del máximo. -/
def saldoDisponible (maximo : Nat) (recibos : List Nat) : Nat := maximo - recibos.sum

theorem saldo_no_pasa_del_maximo (m : Nat) (r : List Nat) : saldoDisponible m r ≤ m := by
  simp [saldoDisponible]

/-- Art. 194: "El dador no puede revocar la carta de crédito, salvo que sobrevenga algún
accidente que menoscabe el crédito del tomador; y ni aún en este caso podrá revocarla si el
tomador hubiere dejado en su poder los valores de la carta." -/
def puedeRevocar (accidente valoresEnPoderDelDador : Bool) : Bool :=
  accidente && !valoresEnPoderDelDador

/-- Art. 194: "Revocándola intempestivamente, el dador será responsable de los daños y perjuicios
que se originen al tomador." -/
def indemnizaPorRevocar (accidente valores : Bool) (danos : Nat) : Nat :=
  if puedeRevocar accidente valores then 0 else danos

theorem con_los_valores_nunca_revoca (a : Bool) : puedeRevocar a true = false := by
  simp [puedeRevocar]

/-- Art. 195: "El dador está obligado a pagar a su corresponsal la cantidad que éste, en virtud de
la carta de crédito, entrega al tomador." El pagador no tiene acción contra el portador, salvo
que la carta muestre "que el dador solo quiso constituirse fiador de la cantidad que percibiere
el portador." -/
def pagadorTieneAccionContraPortador (dadorSoloFiador : Bool) : Bool := dadorSoloFiador

/-! ## Arts. 200 a 212: la factura comercial negociable -/

/-- Art. 200: "No podrá emitirse factura alguna que no corresponda a bienes entregados o
autoconsumidos real y materialmente, a servicios efectivamente prestados o a derechos
efectivamente transferidos en virtud de un contrato." -/
def puedeEmitirFactura (bienesEntregados serviciosPrestados derechosTransferidos : Bool) : Bool :=
  bienesEntregados || serviciosPrestados || derechosTransferidos

/-- Art. 202: la factura es tácitamente aceptada "si dentro del plazo de ocho días siguientes a
su fecha de recibo, no hubiera sido reclamada en cuanto a su contenido". El plazo "correrá a
partir del día siguiente a la recepción o notificación de la factura". -/
def aceptadaTacitamente (recibo hoy : Nat) (reclamada : Option Nat) : Bool :=
  decide (recibo + 8 < hoy) && reclamada.all (fun d => decide (recibo + 8 < d))

/-- Reclamar el octavo día impide la aceptación tácita; el noveno ya no. -/
example : aceptadaTacitamente 0 20 (some 8) = false ∧ aceptadaTacitamente 0 20 (some 9) = true ∧
    aceptadaTacitamente 0 8 none = false := by decide

structure Factura where
  ordenIncondicional : Bool
  aceptacionConRecepcion : Bool
  aceptadaTacitamente : Bool
  devueltaOReclamada : Bool
  exigible : Bool
  prescrita : Bool
  cumpleRequisitosDelCapitulo : Bool
  deriving Repr, DecidableEq

/-- Art. 203: son títulos negociables y ejecutivos "cuando contengan una orden incondicional de
pago, cuya aceptación sea suscrita por el comprador o adquirente de bienes, derechos o
servicios", con declaración de haberlos recibido, "o que hubieren sido aceptadas tácitamente y
siempre que cumplan con las reglas dispuestas en este capítulo." -/
def esTituloEjecutivo (f : Factura) : Bool :=
  f.cumpleRequisitosDelCapitulo && f.ordenIncondicional &&
    (f.aceptacionConRecepcion || f.aceptadaTacitamente)

/-- Art. 208: cobro ejecutivo si "la factura no haya sido devuelta o reclamada" y "su pago sea
actualmente exigible y la acción para el cobro, en vía ejecutiva, no se encuentre prescrita." -/
def cobroEjecutivo (f : Factura) : Bool :=
  esTituloEjecutivo f && !f.devueltaOReclamada && f.exigible && !f.prescrita

theorem reclamada_no_va_por_ejecutivo (f : Factura) (h : f.devueltaOReclamada = true) :
    cobroEjecutivo f = false := by
  simp [cobroEjecutivo, h]

/-- Art. 204: las físicas "se extenderán en tres ejemplares", "siendo únicamente transferible la
primera copia". -/
inductive Ejemplar where
  | original
  | primeraCopia
  | segundaCopia
  deriving Repr, DecidableEq

def Ejemplar.transferible : Ejemplar → Bool
  | .primeraCopia => true
  | _ => false

inductive Soporte where
  | fisica
  | electronica
  | desmaterializada
  deriving Repr, DecidableEq

/-- Art. 205: las físicas "serán transferidas por endoso sin necesidad de notificación al deudor
o aceptación de éste"; la de las desmaterializadas "se perfecciona por el registro en el sistema
de anotación en cuenta respectivo". La electrónica se trata como endosada (I-4102). -/
def transferida (s : Soporte) (endosada registrada : Bool) : Bool :=
  match s with
  | .desmaterializada => registrada
  | _ => endosada

/-- Documento que el tenedor presenta. -/
inductive Documento where
  | primeraCopia
  | certificadoDelDeposito
  | comprobanteElectronico
  deriving Repr, DecidableEq

/-- Art. 209: el deudor paga "a la sola presentación de la primera copia de la
factura"; si fue desmaterializada, "a la sola presentación del certificado emitido por un
depósito centralizado de compensación y liquidación de valores"; si es electrónica, del
comprobante autorizado. -/
def documentoDePago : Soporte → Documento
  | .fisica => .primeraCopia
  | .desmaterializada => .certificadoDelDeposito
  | .electronica => .comprobanteElectronico

/-- Art. 207: los requisitos que se suman a los tributarios: la identificación, "La fecha de pago
y el lugar donde debe efectuárselo", "La orden incondicional de pagar una suma determinada de
dinero", el monto en números y letras, la declaración de recibo y las firmas. -/
structure Requisitos where
  identificacion : Bool
  fechaYLugarDePago : Bool
  ordenIncondicional : Bool
  montoEnNumerosYLetras : Bool
  declaracionDeRecibo : Bool
  firmaDelEmisor : Bool
  firmaDelAdquirente : Bool
  fisica : Bool
  aceptacionFirmada : Bool
  aceptacionTacita : Bool
  deriving Repr, DecidableEq

/-- Art. 207: la firma del adquirente se exige "cuando la factura se emita físicamente" y la del
aceptante "salvo en el caso de que opere la aceptación tácita." -/
def cumpleRequisitos (r : Requisitos) : Bool :=
  r.identificacion && r.fechaYLugarDePago && r.ordenIncondicional && r.montoEnNumerosYLetras &&
    r.declaracionDeRecibo && r.firmaDelEmisor && (!r.fisica || r.firmaDelAdquirente) &&
    (r.aceptacionTacita || r.aceptacionFirmada)

/-- Art. 210: "Se prohíbe todo acuerdo, convenio, estipulación o actuación de cualquier
naturaleza que limite, restrinja o prohíba la libre circulación de un crédito que conste en una
factura comercial negociable". -/
def clausulaValida (limitaLaCirculacion : Bool) : Bool := !limitaLaCirculacion

/-- Art. 211: aceptada "expresa o tácitamente, por el adquirente del bien, derecho o servicio,
puede ser endosada o cedida y el endosatario o cesionario no asumirá las obligaciones de
saneamiento". -/
def puedeEndosarse (aceptadaExpresa aceptadaTacita : Bool) : Bool :=
  aceptadaExpresa || aceptadaTacita

/-- Art. 209: el deudor opone las excepciones por vicios "sólo contra el emisor de la factura y no
podrá retenerle al legítimo tenedor de la misma el precio pendiente de pago". -/
def puedeRetenerAlTenedor (_hayViciosOcultos tenedorEsElEmisor deudorTieneExcepcion : Bool) :
    Bool :=
  tenedorEsElEmisor && deudorTieneExcepcion

theorem al_endosatario_no_se_le_retiene (v e : Bool) : puedeRetenerAlTenedor v false e = false :=
  rfl

/-- Art. 212: "En ausencia de mención expresa en la factura, se entenderá que debe ser pagada
dentro de los treinta días siguientes a la recepción." -/
def vencimiento (recepcion : Nat) (pactado : Option Nat) : Nat := pactado.getD (recepcion + 30)

example : vencimiento 10 none = 40 ∧ vencimiento 10 (some 15) = 15 := by decide

end LeyesEcuador.CodigoComercio.Documentos
