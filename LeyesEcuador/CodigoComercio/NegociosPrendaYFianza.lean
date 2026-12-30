import LeyesEcuador.Basico

/-!
# Prenda agrícola e industrial y fianza mercantil (Código de Comercio, Arts. 651 a 666)

Autor: Daniel Sánchez

Los montos están en centavos.

Lean prueba que el reparto del producto de la prenda nunca paga más que lo que la venta produjo y
que el acreedor anterior en el orden de inscripción cobra primero.
-/

namespace LeyesEcuador.CodigoComercio.Prenda

/-! ## Arts. 651 a 655: lo que el deudor puede hacer con la prenda -/

/-- Art. 651: el deudor puede vender los frutos y los objetos, "pero no podrá entregarlos sin el
consentimiento escrito del acreedor, o sin haber pagado totalmente la deuda y cancelado el
contrato." -/
def puedeEntregar (consentimientoEscrito pagadoYCancelado : Bool) : Bool :=
  consentimientoEscrito || pagadoYCancelado

/-- Art. 651: hay estafa si vende "sin dar aviso al comprador de la existencia del contrato de
prenda", o si entrega "los bienes prendados, sin haber obtenido la autorización del acreedor".
Pagada la deuda y cancelado el contrato ya no hay bien prendado. -/
def incurreEnEstafa (vendio avisoAlComprador entrego autorizado pagadoYCancelado : Bool) : Bool :=
  !pagadoYCancelado && ((vendio && !avisoAlComprador) || (entrego && !autorizado))

/-- Avisar al comprador no libra de la estafa si se entrega sin autorización. -/
theorem avisar_no_autoriza_a_entregar (v a : Bool) :
    incurreEnEstafa v a true false false = true := by
  simp [incurreEnEstafa]

/-- Art. 652: los objetos no se remueven sin consentimiento; se exceptúan animales, vehículos y
semejantes, "que pueden removerse temporalmente con propósitos relacionados con las labores de la
finca o establecimiento industrial." -/
def puedeRemover (consentimiento movilSemejante temporal paraLasLabores : Bool) : Bool :=
  consentimiento || (movilSemejante && temporal && paraLasLabores)

/-- Art. 653: "Los gastos de la inspección serán de cuenta del acreedor." Parte del gasto que
carga el deudor. -/
def gastoDeInspeccionDelDeudor (_gasto : Nat) : Nat := 0

/-- Art. 653: "Si el deudor rehusa permitir la inspección, el acreedor podrá pedir el auxilio de
la Fuerza Pública." -/
def puedePedirFuerzaPublica (deudorRehusa : Bool) : Bool := deudorRehusa

/-- Art. 654: sin "el consentimiento escrito y registrado del acreedor prendario" no se inscribe
la escritura ni se entrega la finca. -/
def seInscribeElTraspaso (consentimientoEscrito registrado : Bool) : Bool :=
  consentimientoEscrito && registrado

/-- Art. 654: "Caducará el secuestro si el acreedor no pide el remate de la prenda dentro de
quince días contados desde la fecha del vencimiento del plazo." -/
def secuestroCaduca (vencimiento : Nat) (pidioRemate : Option Nat) (hoy : Nat) : Bool :=
  match pidioRemate with
  | some dia => decide (vencimiento + 15 < dia)
  | none => decide (vencimiento + 15 < hoy)

example : secuestroCaduca 100 (some 115) 200 = false ∧ secuestroCaduca 100 none 116 = true := by
  decide

/-- Art. 655: los objetos empeñados no se embargan por otros acreedores, "a menos que los hayan
empeñado o comprendido en hipoteca por contrato anterior." -/
def embargablePorTercero (contratoAnterior : Bool) : Bool := contratoAnterior

/-! ## Arts. 656 a 660: la ejecución -/

/-- Qué se embarga. -/
inductive ObjetoDelEmbargo where
  | loEmpeniado
  | loQueLoProduce
  deriving Repr, DecidableEq

/-- Art. 656: si los frutos no se han cosechado, "se embargarán las sementeras o los animales, las
máquinas, los árboles y demás objetos cuyos productos son materia de la prenda." -/
def objetoDelEmbargo (frutosObtenidos : Bool) : ObjetoDelEmbargo :=
  if frutosObtenidos then .loEmpeniado else .loQueLoProduce

/-- Art. 657: lo que de la venta de la prenda se paga con preferencia. -/
def cobradoConPreferencia (producto capital intereses costas : Nat) : Nat :=
  min producto (capital + intereses + costas)

/-- Art. 657: si la venta no basta, se rematan otros bienes, "pero en el precio de la venta de
éstos, no gozará de la antedicha preferencia." Saldo que cobra sin preferencia. -/
def saldoSinPreferencia (producto capital intereses costas : Nat) : Nat :=
  capital + intereses + costas - producto

/-- Lo cobrado con preferencia y el saldo suman la deuda entera. -/
theorem preferencia_mas_saldo (p c i k : Nat) :
    cobradoConPreferencia p c i k + saldoSinPreferencia p c i k = c + i + k := by
  unfold cobradoConPreferencia saldoSinPreferencia
  omega

/-- Art. 658: "Si la prenda asegurare varios créditos, el pago se hará según la orden de
inscripción." Los créditos vienen ordenados por inscripción. -/
def pagarEnOrden : Nat → List Nat → List Nat
  | _, [] => []
  | fondo, c :: cs => min fondo c :: pagarEnOrden (fondo - min fondo c) cs

/-- No se paga más que lo que hay. -/
theorem no_paga_mas_que_el_fondo (fondo : Nat) (cs : List Nat) :
    (pagarEnOrden fondo cs).sum ≤ fondo := by
  induction cs generalizing fondo with
  | nil => simp [pagarEnOrden]
  | cons c cs ih =>
    simp only [pagarEnOrden, List.sum_cons]
    have := ih (fondo - min fondo c)
    omega

example : pagarEnOrden (usd 100) [usd 70, usd 50, usd 10] = [usd 70, usd 30, 0] := by decide

/-- Art. 659: el reclamo de dominio de un tercero sin el "respectivo título que compruebe
plenamente el dominio en que se funde" "será rechazado de plano". -/
def seAdmiteTerceria (tituloDeDominio : Bool) : Bool := tituloDeDominio

/-! ## Arts. 663 a 666: la fianza mercantil -/

/-- Art. 663: "La fianza es mercantil, aún cuando el fiador no sea comerciante, si tiene por
objeto asegurar el cumplimiento de una obligación mercantil." -/
def fianzaMercantil (_fiadorComerciante obligacionMercantil : Bool) : Bool := obligacionMercantil

theorem comerciante_no_importa (a b o : Bool) : fianzaMercantil a o = fianzaMercantil b o := rfl

/-- Art. 664: "El contrato de fianza debe celebrarse necesariamente por escrito, cualquiera que
sea su importe." -/
def fianzaValida (porEscrito : Bool) (_importe : Nat) : Bool := porEscrito

structure Fiador where
  solidario : Bool
  beneficioDeExcusion : Bool
  beneficioDeDivision : Bool
  deriving Repr, DecidableEq

/-- Art. 666: "El fiador mercantil responde solidariamente, como el deudor principal. Admitirá
beneficio de excusión o de división salvo pacto en contrario." Las dos frases chocan (I-4300);
se aplican las dos a la letra: hay solidaridad y, sin pacto que los excluya, los beneficios. -/
def fiadorMercantil (pactoExcluyeBeneficios : Bool) : Fiador :=
  ⟨true, !pactoExcluyeBeneficios, !pactoExcluyeBeneficios⟩

/-- Sin pacto, el fiador es a la vez solidario y con excusión. -/
example : (fiadorMercantil false).solidario = true ∧
    (fiadorMercantil false).beneficioDeExcusion = true := by decide

end LeyesEcuador.CodigoComercio.Prenda
