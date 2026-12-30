import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos

/-!
# Vencimiento, protesto y pago de la letra (Código de Comercio, Arts. 146 a 149, 153 y 155 a 159)

Autor: Daniel Sánchez

Las cuatro formas de girar, la fecha del vencimiento, la presentación al pago y lo que puede hacer
el girado. La copia es la de la última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

open COGEP (Calendario Fecha ultimoDiaDelPlazo diasDelMes)

/-! ## Arts. 146 a 149: las formas de vencimiento -/

inductive FormaDeVencimiento where
  | diaFijo
  | ciertoPlazoDeFecha
  | aLaVista
  | ciertoPlazoDeVista
  | otraForma
  deriving Repr, DecidableEq

/-- Art. 146: "Las letras de cambio podrán prever vencimientos sucesivos. Aquellas letras que
contengan vencimientos diferentes a los antes indicados serán nulas." -/
def letraNulaPorVencimiento (f : FormaDeVencimiento) : Bool := f == .otraForma

example : letraNulaPorVencimiento .otraForma = true := rfl
example : letraNulaPorVencimiento .ciertoPlazoDeVista = false := rfl

/-- Art. 146: con vencimientos sucesivos y sin convención sobre la anticipación, si hay mora de uno
o más "se ejecutarán exclusivamente aquellas que estuvieren en mora." Cada cuota es su importe y si
está en mora. -/
def exigibleConCuotas (convencionDeAnticipacion : Bool) (cuotas : List (Centavos × Bool)) :
    Centavos :=
  if convencionDeAnticipacion && cuotas.any (·.2) then (cuotas.map (·.1)).sum
  else ((cuotas.filter (·.2)).map (·.1)).sum

example : exigibleConCuotas false [(usd 100, true), (usd 100, false)] = usd 100 := by decide
example : exigibleConCuotas true [(usd 100, true), (usd 100, false)] = usd 200 := by decide

/-- Primera fecha hábil desde `f`, buscando hasta `vueltas` días. -/
def primeraFechaHabilDesde (habil : Fecha → Bool) : Nat → Fecha → Fecha
  | 0, f => f
  | v + 1, f => if habil f then f else primeraFechaHabilDesde habil v f.siguiente

/-- Art. 147: "La letra de cambio a la vista será pagadera a su presentación. Deberá presentarse al
pago dentro del plazo de seis meses de su fecha de emisión, salvo convención o disposición legal en
distinto sentido". El artículo añade una frase sobre las letras a cierto plazo de vista (I-4010).
Si el último día no es hábil, el plazo se prorroga (Art. 181). -/
def ultimoDiaParaPresentarALaVista (habil : Fecha → Bool) (emision : Fecha)
    (mesesPactados : Option Nat) : Fecha :=
  primeraFechaHabilDesde habil 30 (ultimoDiaDelPlazo emision (mesesPactados.getD 6))

example : ultimoDiaParaPresentarALaVista (fun _ => true) ⟨2026, 3, 15⟩ none =
    ⟨2026, 9, 15⟩ := by decide

/-- Art. 148: "A falta de protesto, una aceptación sin fecha se considerará, por lo que toca al
aceptante, como efectuada el último día del plazo legal o convencional fijado para la
presentación." Días numerados. -/
def diaDeVista (fechaDeAceptacion fechaDelProtesto : Option Nat) (ultimoDiaDePresentacion : Nat) :
    Nat :=
  (fechaDeAceptacion.or fechaDelProtesto).getD ultimoDiaDePresentacion

example : diaDeVista none none 180 = 180 := rfl

/-- Art. 149: "El protesto se efectuará cuando el acreedor de la letra o algún tenedor inserte la
cláusula" con protesto, en el anverso y visible; la cláusula sin protesto ratifica que no se
practique. Se lee que sin la primera cláusula no se exige (I-4011). -/
def debeProtestarse (clausulaConProtesto clausulaSinProtesto : Bool) : Bool :=
  clausulaConProtesto && !clausulaSinProtesto

/-- Art. 149: "La omisión del protesto producirá la caducidad de las acciones de regreso inherentes a
la letra de cambio." -/
def caducaElRegresoPorOmitirProtesto (exigido levantado : Bool) : Bool := exigido && !levantado

example : caducaElRegresoPorOmitirProtesto (debeProtestarse true false) false = true := by decide
example : caducaElRegresoPorOmitirProtesto (debeProtestarse false false) false = false := by decide

/-! ## Art. 153: los plazos en meses -/

/-- Art. 153: la letra a uno o varios meses vence en la fecha correspondiente del mes, y "A falta de
fecha correspondiente, el vencimiento caerá el último día de ese mes." A meses y medio "se contarán
primero los meses enteros." El medio mes es de quince días. -/
def vencimientoPorMeses (inicio : Fecha) (meses : Nat) (yMedio : Bool) : Fecha :=
  let enteros := ultimoDiaDelPlazo inicio meses
  if yMedio then Nat.repeat Fecha.siguiente 15 enteros else enteros

example : vencimientoPorMeses ⟨2026, 1, 31⟩ 1 false = ⟨2026, 2, 28⟩ := by decide
example : vencimientoPorMeses ⟨2026, 1, 31⟩ 1 true = ⟨2026, 3, 15⟩ := by decide

inductive ParteDelMes where
  | principios
  | mediados
  | fines
  deriving Repr, DecidableEq

/-- Art. 153: principios, mediados o fines de mes "se entenderá por estos términos el primero, el
quince o el último día del mes." -/
def diaDeLaParte (anio mes : Nat) : ParteDelMes → Nat
  | .principios => 1
  | .mediados => 15
  | .fines => diasDelMes anio mes

example : diaDeLaParte 2028 2 .fines = 29 := by decide

inductive ExpresionDePlazo where
  | ochoDias
  | quinceDias
  | medioMes
  deriving Repr, DecidableEq

/-- Art. 153: ocho días y quince días no son una o dos semanas, "sino como plazos de ocho y quince
días efectivos, respectivamente." El medio mes son quince días. -/
def diasDeLaExpresion : ExpresionDePlazo → Nat
  | .ochoDias => 8
  | .quinceDias | .medioMes => 15

/-! ## Arts. 155 a 159: el pago -/

/-- Primer día hábil desde `d`, buscando hasta `vueltas` días. -/
def primerDiaHabilDesde (cal : Calendario) : Nat → Nat → Nat
  | 0, d => d
  | v + 1, d => if cal d then d else primerDiaHabilDesde cal v (d + 1)

/-- Art. 155: "El portador deberá presentar la letra de cambio al pago, el día de su vencimiento; si
cae en día feriado o no laborable podrá presentarla al día hábil inmediato siguiente." -/
def diaDePresentacionAlPago (cal : Calendario) (vencimiento : Nat) : Nat :=
  primerDiaHabilDesde cal 30 vencimiento

/-- El lunes es el día 0 (I-601): la letra que vence el sábado (día 5) se presenta el lunes (7). -/
example : diaDePresentacionAlPago (COGEP.semanaHabil []) 5 = 7 := by decide
example : diaDePresentacionAlPago (COGEP.semanaHabil []) 4 = 4 := by decide

/-- Art. 156: "El portador podrá admitir o rehusar, a su voluntad, un pago parcial." Si lo admite,
"El portador debe protestar la letra por el resto." -/
def pagoParcial (admite : Bool) (debido ofrecido : Centavos) : Centavos × Centavos :=
  if admite then (min ofrecido debido, debido - min ofrecido debido) else (0, debido)

theorem lo_cobrado_y_el_resto_suman (a : Bool) (d o : Nat) :
    (pagoParcial a d o).1 + (pagoParcial a d o).2 = d := by
  cases a
  · exact Nat.zero_add _
  · exact Nat.add_sub_cancel' (Nat.min_le_right _ _)

/-- Art. 157: "El portador de una letra de cambio no podrá ser obligado a recibir el pago antes del
vencimiento. El girado que pagare antes del vencimiento, lo hará a su cuenta y riesgo. El que pagare
al vencimiento, quedará legítimamente exonerado, a menos que haya habido de su parte fraude o culpa
grave." -/
def quedaExonerado (pagaAntesDelVencimiento fraudeOCulpaGrave : Bool) : Bool :=
  !pagaAntesDelVencimiento && !fraudeOCulpaGrave

/-- Art. 157: el que paga debe verificar la regularidad de la serie de endosos, "pero no la firma de
los endosantes." Devuelve si verifica la serie y las firmas. -/
def queDebeVerificarElPagador : Bool × Bool := (true, false)

example : quedaExonerado true false = false := by decide

/-- Art. 158: el pago en moneda extranjera estipulado "debe satisfacerse en la moneda pactada. Sin
embargo, por acuerdo entre las partes la obligación podrá ser pagada en moneda de curso legal." -/
def puedePagarEnMonedaLegal (acuerdoEntrePartes : Bool) : Bool := acuerdoEntrePartes

/-- Art. 159: si la letra no se presenta al pago en el plazo, "todo deudor tendrá la facultad de
entregar en calidad de consignación el importe de ella al juzgado competente, de cuenta y riesgo del
portador." -/
def puedeConsignar (presentada : Bool) (dia ultimoDiaDePresentacion : Nat) : Bool :=
  !presentada && decide (ultimoDiaDePresentacion < dia)

example : puedeConsignar false 11 10 = true := by decide
example : puedeConsignar false 10 10 = false := by decide

end LeyesEcuador.CodigoComercio
