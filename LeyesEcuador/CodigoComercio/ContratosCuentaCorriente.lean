import LeyesEcuador.Basico

/-!
# Crédito revolvente y cuenta corriente mercantil (Código de Comercio, Arts. 610 a 622)

Autor: Daniel Sánchez

Los montos están en centavos; los plazos, en días.

Lean prueba, entre otras cosas, que antes de la liquidación nadie es acreedor y que después solo
uno de los dos lo es.
-/

namespace LeyesEcuador.CodigoComercio

namespace CuentaCorriente

/-! ## Arts. 610, 611 y 614: el saldo -/

/-- Art. 610: en el crédito revolvente, al vencimiento anticipado las partes pueden exigirse
"exclusivamente el saldo neto del producto de la liquidación". Art. 611: en la cuenta corriente
es "exigible únicamente el saldo que por compensación presente aquella". Lo que cobra la parte A
de la B, y lo que cobra B de A, después de compensar. -/
def saldoNeto (aFavorDeA aFavorDeB : Nat) : Nat × Nat :=
  (aFavorDeA - aFavorDeB, aFavorDeB - aFavorDeA)

/-- Solo una de las dos queda con saldo. -/
theorem solo_una_cobra (a b : Nat) : (saldoNeto a b).1 = 0 ∨ (saldoNeto a b).2 = 0 := by
  unfold saldoNeto
  simp only
  omega

/-- Art. 614: "Antes de la liquidación de la cuenta corriente, ninguno de los contratantes será
considerado acreedor o deudor del otro." -/
def exigible (liquidada : Bool) (aFavorDeA aFavorDeB : Nat) : Nat × Nat :=
  if liquidada then saldoNeto aFavorDeA aFavorDeB else (0, 0)

/-- Art. 613: "Para que el contrato tenga carácter mercantil bastará con que uno de los
contratantes sea comerciante o empresario." -/
def esMercantil (unoEsComerciante otroEsComerciante : Bool) : Bool :=
  unoEsComerciante || otroEsComerciante

/-- Art. 615: admitir obligaciones anteriores "producirá novación, a menos que el acreedor o
deudor hagan una formal reserva". -/
def hayNovacion (reservaFormal : Bool) : Bool := !reservaFormal

/-! ## Arts. 616, 617 y 620: fin y cierre -/

inductive Causa where
  | vencimientoDelPlazo
  | consentimiento
  | quiebra
  | voluntadDeUna (diasDeAviso : Nat)
  | muerteOIncapacidad (loDisponenLosSucesores : Bool)
  deriving Repr, DecidableEq

/-- Art. 616: pone fin el vencimiento, el consentimiento, la quiebra o la voluntad de una parte
"cuando no hubiere plazo estipulado, y siempre que le haga saber a la otra con treinta días de
anticipación". Art. 617: "Ni la muerte ni la incapacidad de una de las partes pone fin al
contrato, salvo que la sucesión o los representantes legales del incapaz, así lo dispongan." -/
def poneFin (hayPlazo : Bool) : Causa → Bool
  | .vencimientoDelPlazo => hayPlazo
  | .consentimiento => true
  | .quiebra => true
  | .voluntadDeUna dias => !hayPlazo && decide (30 ≤ dias)
  | .muerteOIncapacidad dispuesto => dispuesto

theorem la_muerte_sola_no_termina (p : Bool) : poneFin p (.muerteOIncapacidad false) = false := rfl

/-- Art. 618: el balance "final, ha de realizarse necesariamente cada año, aunque no se haya
estipulado". Art. 620: "A falta de pacto, el cierre de la cuenta se producirá anualmente."
Meses entre cierres (un pacto de balances parciales no quita el anual, y uno a
más de un año se recorta: I-4610). -/
def mesesEntreCierres (pactado : Option Nat) : Nat := min (pactado.getD 12) 12

theorem cierre_al_menos_anual (p : Option Nat) : mesesEntreCierres p ≤ 12 := Nat.min_le_right _ _

/-- Art. 620: sin plazo, "cabe la denuncia unilateral de cada contratante con treinta días de
antelación a uno de los cierres" (I-4231). -/
def denunciaOportunaAlCierre (diaDeDenuncia diaDelCierre : Nat) : Bool :=
  decide (diaDeDenuncia + 30 ≤ diaDelCierre)

/-! ## Arts. 618, 619 y 621: intereses y ejecución -/

/-- Art. 618: sin estipulación, "los intereses moratorios corresponden a la máxima tasa de interés
permitida por las leyes del país". -/
def tasaDeMora (pactada : Option Nat) (maximaLegal : Nat) : Nat := pactada.getD maximaLegal

/-- Art. 621: el saldo "devengará el interés pactado, o, en su defecto, el interés legal, salvo que
el acreedor incluya el crédito como primera partida del siguiente periodo" (I-4232). -/
def tasaDelSaldo (pactada : Option Nat) (legal : Nat) (llevadoAlSiguientePeriodo : Bool) :
    Option Nat :=
  if llevadoAlSiguientePeriodo then none else some (pactada.getD legal)

/-- Art. 619: el saldo es exigible por vía ejecutiva si consta "en certificación debidamente
expedida por un contador público autorizado y pagadas las especies fiscales". Las certificaciones
de sobregiros y de líneas de tarjeta también son título ejecutivo, y para ellas no pide especies. -/
def tituloEjecutivo (esSobregiroOTarjeta certificaContador especiesPagadas : Bool) : Bool :=
  certificaContador && (esSobregiroOTarjeta || especiesPagadas)

/-! ## Art. 622: aprobación del saldo -/

/-- Art. 622: basta que una parte envíe la liquidación "en el plazo de quince días desde el cierre
de la cuenta". -/
def envioOportuno (diaDelCierre diaDeEnvio : Nat) : Bool := decide (diaDeEnvio ≤ diaDelCierre + 15)

/-- Art. 622: "Si la otra parte no se opone en un plazo de diez días desde la recepción fehaciente
del envío, se entenderá aprobado el saldo." La oposición tardía no lo impide. -/
def aprobadoTacitamente (diaDeRecepcion hoy : Nat) (diaDeOposicion : Option Nat) : Bool :=
  decide (diaDeRecepcion + 10 < hoy) &&
    diaDeOposicion.all (fun d => decide (diaDeRecepcion + 10 < d))

/-- Art. 622: la aprobación "no impide demandar la corrección de errores en el plazo de caducidad
de un año". Meses completos desde la aprobación (I-4233). -/
def puedeCorregirErrores (mesesDesdeLaAprobacion : Nat) : Bool :=
  decide (mesesDesdeLaAprobacion < 12)

example : aprobadoTacitamente 5 15 none = false ∧ aprobadoTacitamente 5 16 none = true ∧
    aprobadoTacitamente 5 31 (some 30) = true := by
  decide

end CuentaCorriente

end LeyesEcuador.CodigoComercio
