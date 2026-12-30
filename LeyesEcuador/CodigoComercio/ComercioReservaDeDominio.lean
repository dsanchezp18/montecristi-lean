import LeyesEcuador.Basico

/-!
# Reserva de dominio y venta de bienes raíces (Código de Comercio, Arts. 356 a 371)

Autor: Daniel Sánchez

Los montos están en centavos y los plazos de años se cuentan en meses.
-/

namespace LeyesEcuador.CodigoComercio.ReservaDeDominio

/-- Art. 356: cabe en ventas a plazos de muebles "que estén singularizadas y que sean susceptibles
de ser identificadas". -/
def admiteReserva (mueble aPlazos singularizada identificable : Bool) : Bool :=
  mueble && aPlazos && singularizada && identificable

/-- Art. 356: el comprador adquiere el dominio "solo con el pago de la totalidad del precio". -/
def compradorEsDueno (precio pagado : Nat) : Bool := decide (precio ≤ pagado)

/-- Art. 356: el comprador "asumirá el riesgo de la misma desde el momento en que la reciba
físicamente del vendedor." -/
def riesgoDelComprador (recibida : Bool) : Bool := recibida

/-- Art. 357: el contrato y sus cesiones "se formalizarán por escrito, se suscribirán por las
partes y se lo inscribirá en el Registro Mercantil". -/
def contratoFormalizado (escrito suscrito inscrito : Bool) : Bool := escrito && suscrito && inscrito

/-- Art. 358: el cambio de domicilio se notifica "a más tardar dentro de los diez días posteriores
a dicho cambio". -/
def notificacionOportuna (cambio notificacion : Nat) : Bool := decide (notificacion ≤ cambio + 10)

/-- Art. 359: no puede vender, permutar, arrendar ni prendar sin haber pagado todo, "salvo el caso
que el vendedor le autorizare expresamente y por escrito para ello." Art. 359: "Tales contratos
serán nulos". -/
def actoDelCompradorValido (precio pagado : Nat) (autorizaPorEscrito : Bool) : Bool :=
  compradorEsDueno precio pagado || autorizaPorEscrito

theorem pagado_todo_dispone (p : Nat) (a : Bool) : actoDelCompradorValido p p a = true := by
  simp [actoDelCompradorValido, compradorEsDueno]

/-! ## Art. 360: la mora del comprador -/

/-- Art. 360: se puede pactar que las cuotas pagadas queden al vendedor como indemnización, "pero
ésta en ningún caso podrá exceder de la tercera parte del precio fijado en el contrato, incluida
la cuota de contado". Sin pacto, no retiene nada (I-4110). -/
def retiene (precio abonado : Nat) (pactado : Bool) : Nat :=
  if pactado then min abonado (precio / 3) else 0

/-- Art. 360: "si las cantidades abonadas excedieren de la tercera parte, el vendedor devolverá
dicho exceso al comprador." -/
def devuelve (precio abonado : Nat) (pactado : Bool) : Nat := abonado - retiene precio abonado pactado

theorem retencion_hasta_un_tercio (p a : Nat) (b : Bool) : retiene p a b ≤ p / 3 := by
  unfold retiene; split <;> omega

theorem nada_se_pierde (p a : Nat) (b : Bool) : retiene p a b + devuelve p a b = a := by
  unfold devuelve retiene; split <;> omega

/-- Precio de US$ 900 con US$ 500 abonados: el vendedor retiene 300 y devuelve 200. -/
example : retiene (usd 900) (usd 500) true = usd 300 ∧ devuelve (usd 900) (usd 500) true = usd 200 := by
  decide

/-- Art. 360: el comprador recupera los objetos "si dentro de los quince días posteriores a dicho
vencimiento se pone al día en el pago de las cuotas" con intereses y costos, "u ofrezca garantía
suficiente". -/
def puedeRecuperar (vencimiento hoy : Nat) (alDia garantiaSuficiente : Bool) : Bool :=
  decide (hoy ≤ vencimiento + 15) && (alDia || garantiaSuficiente)

/-! ## Arts. 361 a 368: remate, concurso, cesión y prescripción -/

/-- Art. 361: "El producto del remate se aplicará al pago de las cuotas vencidas y se cubrirá
además los gastos del remate, debiendo entregarse al comprador el saldo que hubiere." -/
def saldoAlComprador (producto cuotasVencidas gastos : Nat) : Nat :=
  producto - (cuotasVencidas + gastos)

/-- Art. 361: si el producto "no alcanzare a cubrir el valor del crédito", se cobra el saldo por el
COGEP. El crédito es mayor que las cuotas vencidas, así que puede haber a la vez saldo para el
comprador y saldo en su contra (I-4111). -/
def saldoDebido (producto credito gastos : Nat) : Nat := credito + gastos - producto

theorem puede_haber_saldo_en_ambos_sentidos :
    saldoAlComprador 800 500 100 = 200 ∧ saldoDebido 800 1000 100 = 300 := by decide

/-- Art. 363: en quiebra del comprador, los acreedores pueden conservar las cosas "pagando al
vendedor las cuotas vencidas y la totalidad de los gastos a que hubiere lugar." -/
def paraConservar (cuotasVencidas gastos : Nat) : Nat := cuotasVencidas + gastos

/-- Art. 364: el vendedor se opone al embargo presentando el contrato registrado y un certificado
de que "el contrato no ha sido cancelado y subsiste la obligación." -/
def puedeOponerseAlEmbargo (contratoRegistrado certificadoVigente : Bool) : Bool :=
  contratoRegistrado && certificadoVigente

/-- Art. 367: la cesión del crédito incluye el dominio reservado, pero "no surtirá efecto respecto
del deudor, ni de terceros, sino en virtud de la notificación al comprador, que se hará
judicialmente o por medio de notario." -/
def cesionSurteEfecto (notificadoJudicialmente porNotario : Bool) : Bool :=
  notificadoJudicialmente || porNotario

/-- Art. 368: las acciones "prescribirán en el plazo de tres años contados a partir de la fecha del
vencimiento del pago del precio"; "La prescripción se interrumpirá con la presentación de la
demanda." Meses completos. -/
def prescrita (mesesDesdeElVencimiento : Nat) (demandaEnMes : Option Nat) : Bool :=
  decide (36 ≤ mesesDesdeElVencimiento) && demandaEnMes.all (fun d => decide (36 ≤ d))

example : prescrita 48 (some 30) = false ∧ prescrita 48 none = true := by decide

/-! ## Arts. 370 y 371: bienes raíces -/

/-- Art. 370: la venta es acto comercial si la hacen corredores o sociedades cuyo objeto es la
compraventa de inmuebles, y "En esta calidad actúan los promotores, sean constructores o no", con
giro habitual. Art. 370: no lo son las de "no comerciantes, que no reúnan los
elementos para constituir actividad mercantil, aun cuando se realicen con la intermediación de
corredores de bienes raíces". -/
def ventaEsComercial (vendedorEsCorredorOSociedadDelRamo vendedorEsPromotorHabitual soloIntermedia
    noComerciante : Bool) : Bool :=
  (vendedorEsCorredorOSociedadDelRamo || vendedorEsPromotorHabitual) &&
    !(soloIntermedia && noComerciante)

/-- Art. 371, letra d): la propiedad se transfiere "libre de todo gravamen en caso de pago o
solución total"; a plazos, "sin más gravámenes que los expresamente acordados." -/
def gravamenesAdmisibles (pagoTotal : Bool) (acordados : Nat) : Nat :=
  if pagoTotal then 0 else acordados

end LeyesEcuador.CodigoComercio.ReservaDeDominio
