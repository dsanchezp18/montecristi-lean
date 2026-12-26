import LeyesEcuador.Basico

/-!
# Impuestos prediales urbano y rural (COOTAD, Arts. 495, 496, 503 a 510, 512, 517, 518, 520 a 523, 525 y 526)

Autor: Daniel Sánchez

Las bandas de las tarifas que fija cada concejo, los recargos a los solares no
edificados, las exenciones, las deducciones y los descuentos por pronto pago
del impuesto predial.

Las tarifas se expresan en cienmilésimas del valor imponible: 0,25 por mil son
25 cienmilésimas, cinco por mil son 500. El dinero va en centavos y los
impuestos se redondean hacia abajo (I-01). Las remuneraciones básicas
unificadas (SBU) se reciben como dato del año.
-/

namespace LeyesEcuador.COOTAD

/-! ## Arts. 495, 496 y 522: avalúo y su actualización -/

/-- Art. 495: "El valor de la propiedad se establecerá mediante la suma del valor
del suelo y, de haberlas, el de las construcciones que se hayan edificado sobre
el mismo." El valor del suelo es "el precio unitario de suelo", "multiplicado
por la superficie del inmueble". Precio por metro cuadrado en centavos. -/
def valorDeLaPropiedad (precioUnitario superficieM2 valorDeLasEdificaciones : Nat) : Nat :=
  precioUnitario * superficieM2 + valorDeLasEdificaciones

example : valorDeLaPropiedad (usd 50) 200 (usd 40000) = usd 50000 := by decide

/-- Art. 496: "realizarán, en forma obligatoria, actualizaciones generales de
catastros y de la valoración de la propiedad urbana y rural cada bienio." Art.
522: "actualizaciones generales de catastros y de valoración de la propiedad
rural cada bienio." Si toca actualizar, con los años
transcurridos desde la última actualización. -/
def tocaActualizarAvaluo (aniosDesdeLaUltima : Nat) : Bool := 2 ≤ aniosDesdeLaUltima

/-! ## Arts. 504 y 517: bandas impositivas -/

/-- Art. 504: "Al valor de la propiedad urbana se aplicará un porcentaje que
oscilará entre un mínimo de cero punto veinticinco por mil (0,25 %o) y un máximo
del cinco por mil (5 %o) que será fijado mediante ordenanza por cada concejo
municipal." Tarifa urbana en cienmilésimas. -/
def tarifaUrbanaValida (tarifa : Nat) : Bool := 25 ≤ tarifa && tarifa ≤ 500

/-- Art. 517: "Al valor de la propiedad rural se aplicará un porcentaje que no
será inferior a cero punto veinticinco por mil (0,25 x 1000) ni superior al tres
por mil (3 x 1000), que será fijado mediante ordenanza por cada concejo
municipal o metropolitano." -/
def tarifaRuralValida (tarifa : Nat) : Bool := 25 ≤ tarifa && tarifa ≤ 300

/-- Impuesto que resulta de aplicar una tarifa (en cienmilésimas) a un valor
imponible en centavos. -/
def impuestoPredial (valorImponible tarifa : Nat) : Nat := valorImponible * tarifa / 100000

/-- Toda tarifa rural válida es también una tarifa urbana válida. -/
theorem banda_rural_dentro_de_la_urbana (t : Nat) (h : tarifaRuralValida t = true) :
    tarifaUrbanaValida t = true := by
  simp only [tarifaRuralValida, tarifaUrbanaValida, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Con la tarifa máxima, el impuesto urbano no pasa del cinco por mil del
valor. -/
theorem impuesto_urbano_maximo (v t : Nat) (h : tarifaUrbanaValida t = true) :
    impuestoPredial v t ≤ v * 5 / 1000 := by
  simp only [tarifaUrbanaValida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [impuestoPredial]
  have : v * t ≤ v * 500 := Nat.mul_le_mul_left v h.2
  have h2 : v * t / 100000 ≤ v * 500 / 100000 := Nat.div_le_div_right this
  omega

/-- Un predio de US$ 100 000 paga entre US$ 25 y US$ 500 al año. -/
example : impuestoPredial (usd 100000) 25 = usd 25 := by decide
example : impuestoPredial (usd 100000) 500 = usd 500 := by decide

/-! ## Arts. 505, 506 y 518: varios predios y condominios -/

/-- Art. 505: "se sumarán los valores imponibles de los distintos predios,
incluidos los derechos que posea en condominio, luego de efectuar la deducción
por cargas hipotecarias que afecten a cada predio. La tarifa que contiene el
artículo precedente se aplicará al valor así acumulado." Art. 518: "se sumarán
los valores de los predios que posea un propietario en un mismo cantón y la
tarifa se aplicará al valor acumulado". -/
def impuestoAcumulado (valoresImponibles : List Nat) (tarifa : Nat) : Nat :=
  impuestoPredial valoresImponibles.sum tarifa

/-- Acumular nunca da menos impuesto que liquidar cada predio por separado: el
redondeo de cada parte solo resta. -/
theorem acumular_no_da_menos (vs : List Nat) (t : Nat) :
    (vs.map (impuestoPredial · t)).sum ≤ impuestoAcumulado vs t := by
  simp only [impuestoAcumulado, impuestoPredial]
  have hs : (vs.map (· * t)).sum = vs.sum * t := by
    induction vs with
    | nil => simp
    | cons a as ih => simp [ih, Nat.add_mul]
  have h := sum_div_le 100000 (vs.map (· * t))
  rw [List.map_map, hs] at h
  exact h

/-! ## Art. 503: deducción por deudas hipotecarias -/

/-- Art. 503, literal d): "La rebaja por deudas hipotecarias será del veinte al
cuarenta por ciento del saldo del valor del capital de la deuda, sin que pueda
exceder del cincuenta por ciento del valor comercial del respectivo predio".
`porcentajeDeRebaja` es el que fija la municipalidad, entre 20 y 40. -/
def rebajaHipotecaria (porcentajeDeRebaja saldoDeCapital valorComercial : Nat) : Nat :=
  min (porcentaje (max 20 (min 40 porcentajeDeRebaja)) saldoDeCapital)
    (porcentaje 50 valorComercial)

/-- La rebaja nunca pasa de la mitad del valor comercial. -/
theorem rebaja_hasta_la_mitad (p s v : Nat) : rebajaHipotecaria p s v ≤ porcentaje 50 v :=
  Nat.min_le_right _ _

/-- Art. 503, literal a): "Las solicitudes deberán presentarse en la dirección
financiera, hasta el 30 de noviembre de cada año. Las solicitudes que se
presenten con posterioridad sólo se tendrán en cuenta para el pago del tributo
correspondiente al segundo semestre del año". -/
def solicitudDeDeduccionCompleta (mes dia : Nat) : Bool := mes < 11 || (mes == 11 && dia ≤ 30)

/-! ## Arts. 507 y 508: recargos a los inmuebles no edificados -/

/-- Art. 507: "Se establece un recargo anual del dos por mil (2%) que se cobrará
sobre el valor, que gravará a los inmuebles no edificados hasta que se realice
la edificación". Literal f): "No estarán sujetos al recargo los solares cuyo
valor de la propiedad sea inferior al equivalente a veinte y cinco
remuneraciones mensuales básicas mínimas unificadas del trabajador en general."
Lexis escribe "(2%)" donde el texto dice dos por mil; el modelo sigue las
palabras (I-720). -/
def recargoNoEdificado (valor sbu : Nat) (zonaUrbanizada exceptuado : Bool) : Nat :=
  if zonaUrbanizada && !exceptuado && decide (25 * sbu ≤ valor) then valor * 2 / 1000 else 0

example : recargoNoEdificado (usd 100000) (usd 482) true false = usd 200 := by decide
example : recargoNoEdificado (24 * usd 482) (usd 482) true false = 0 := by decide

/-- Art. 507, literales d) y e): sin recargo "en los cinco años inmediatos
siguientes al del siniestro"; tras una transferencia, "no habrá lugar a éste en
el año en que se efectúe el traspaso ni en el año siguiente", plazo que "se
extenderá a cinco años" si el adquirente no tiene otro inmueble en el cantón y
tramita un préstamo de vivienda, y que para los migrantes "se extenderá a diez
años". En el siniestro y en la transferencia, la entrada es el año del impuesto
menos el año del hecho (0 es el mismo año). Con préstamo de vivienda o con
migrantes, son los años completos desde la escritura. -/
inductive CausaDeExcepcion where
  | siniestro
  | transferencia
  | transferenciaConPrestamoDeVivienda
  | transferenciaAMigrante
  deriving Repr, DecidableEq

def aniosSinRecargo : CausaDeExcepcion → Nat
  | .siniestro => 5
  | .transferencia => 2
  | .transferenciaConPrestamoDeVivienda => 5
  | .transferenciaAMigrante => 10

/-- El siniestro cuenta desde el año siguiente: el año del siniestro y los cinco
siguientes quedan libres (I-720). Las transferencias cuentan desde su año.
`aniosDesdeElHecho` se mide como dice `CausaDeExcepcion`. -/
def exceptuadoDelRecargo (c : CausaDeExcepcion) (aniosDesdeElHecho : Nat) : Bool :=
  match c with
  | .siniestro => aniosDesdeElHecho ≤ 5
  | _ => aniosDesdeElHecho < aniosSinRecargo c

example : exceptuadoDelRecargo .transferencia 1 = true := by decide
example : exceptuadoDelRecargo .transferencia 2 = false := by decide
example : exceptuadoDelRecargo .transferenciaAMigrante 9 = true := by decide

/-- Art. 508: en las zonas de promoción inmediata, "El uno por mil (1%) adicional
que se cobrará sobre el avalúo imponible de los solares no edificados" y "El dos
por mil (2%) adicional que se cobrará sobre el avalúo imponible de las
propiedades consideradas obsoletas". Cada uno se aplica "transcurrido un año"
desde la declaración de la zona o la notificación. -/
def impuestoPromocionInmediata (avaluo : Nat) (obsoleta : Bool) (mesesTranscurridos : Nat) : Nat :=
  if mesesTranscurridos < 12 then 0
  else avaluo * (if obsoleta then 2 else 1) / 1000

example : impuestoPromocionInmediata (usd 50000) false 12 = usd 50 := by decide
example : impuestoPromocionInmediata (usd 50000) true 11 = 0 := by decide

/-! ## Arts. 509, 510 y 520: exenciones -/

/-- Art. 509, literal a): exentos "Los predios unifamiliares urbano-marginales
con avalúos de hasta veinticinco remuneraciones básicas unificadas del
trabajador en general". -/
def exentoUrbanoMarginal (avaluo sbu : Nat) : Bool := avaluo ≤ 25 * sbu

/-- Art. 520, literal a): exentas "Las propiedades cuyo valor no exceda de quince
remuneraciones básicas unificadas del trabajador privado en general". -/
def exentoRuralPorValor (valor sbu : Nat) : Bool := valor ≤ 15 * sbu

/-- Con el salario básico de 2026 (US$ 482) el límite urbano-marginal es
US$ 12 050 y el rural, US$ 7 230. -/
example : exentoUrbanoMarginal (usd 12050) (usd 482) = true := by decide
example : exentoRuralPorValor (usd 7231) (usd 482) = false := by decide

/-- Art. 510: "Gozarán de una exención por los cinco años posteriores al de su
terminación o al de la adjudicación", entre otros, los bienes del patrimonio
familiar "siempre que no rebasen un avalúo de cuarenta y ocho mil dólares". "Gozarán de una
exoneración hasta por dos años siguientes al de su construcción, las casas
destinadas a vivienda no contempladas en los literales a), b) y c)". Años de
exención según el caso. -/
inductive CasoDeExencionTemporal where
  | patrimonioFamiliar (avaluo : Nat)
  | prestamoDeVivienda
  | viviendaPopularOHotel
  | otraViviendaOIndustria
  deriving Repr, DecidableEq

def aniosDeExencion : CasoDeExencionTemporal → Nat
  | .patrimonioFamiliar avaluo => if avaluo ≤ usd 48000 then 5 else 0
  | .prestamoDeVivienda => 5
  | .viviendaPopularOHotel => 5
  | .otraViviendaOIndustria => 2

example : aniosDeExencion (.patrimonioFamiliar (usd 48000)) = 5 := by decide
example : aniosDeExencion (.patrimonioFamiliar (usd 48001)) = 0 := by decide

/-! ## Art. 512: descuentos y recargo del predial urbano -/

/-- Art. 512: "Los pagos que se hagan en la primera quincena de los meses de
enero a junio, inclusive, tendrán los siguientes descuentos: diez, ocho, seis,
cuatro, tres y dos por ciento, respectivamente. Si el pago se efectúa en la
segunda quincena de esos mismos meses, el descuento será de: nueve, siete,
cinco, tres, dos y uno por ciento, respectivamente." Descuento en puntos
porcentuales para un pago en el mes `mes` (1 a 12) y el día `dia`. La primera
quincena va del día 1 al 15 (I-721). -/
def descuentoPrimeraQuincena : Nat → Nat
  | 1 => 10 | 2 => 8 | 3 => 6 | 4 => 4 | 5 => 3 | 6 => 2 | _ => 0

def descuentoSegundaQuincena : Nat → Nat
  | 1 => 9 | 2 => 7 | 3 => 5 | 4 => 3 | 5 => 2 | 6 => 1 | _ => 0

def descuentoPredialUrbano (mes dia : Nat) : Nat :=
  if dia ≤ 15 then descuentoPrimeraQuincena mes else descuentoSegundaQuincena mes

/-- Art. 512: "Los pagos que se realicen a partir del primero de julio, tendrán
un recargo del diez por ciento del valor del impuesto a ser cancelado." Valor a
pagar, con descuento o recargo, redondeado hacia abajo. -/
def valorAPagarPredialUrbano (impuesto mes dia : Nat) : Nat :=
  if 7 ≤ mes then impuesto * 110 / 100
  else impuesto * (100 - descuentoPredialUrbano mes dia) / 100

/-- El descuento nunca pasa del diez por ciento. -/
theorem descuento_maximo (m d : Nat) : descuentoPredialUrbano m d ≤ 10 := by
  simp only [descuentoPredialUrbano, descuentoPrimeraQuincena, descuentoSegundaQuincena]
  split <;> split <;> omega

/-- Pagar antes nunca cuesta más: los descuentos bajan quincena a quincena. -/
theorem descuentos_decrecientes :
    let calendario := [(1, 1), (1, 16), (2, 1), (2, 16), (3, 1), (3, 16), (4, 1), (4, 16),
      (5, 1), (5, 16), (6, 1), (6, 16), (7, 1)]
    (calendario.map (fun p => descuentoPredialUrbano p.1 p.2)).Pairwise (· ≥ ·) := by
  decide

example : valorAPagarPredialUrbano (usd 100) 1 10 = usd 90 := by decide
example : valorAPagarPredialUrbano (usd 100) 6 20 = usd 99 := by decide
example : valorAPagarPredialUrbano (usd 100) 7 1 = usd 110 := by decide

/-! ## Arts. 521 y 523: predial rural -/

/-- Art. 521, literal a): "El total de la deducción por todos estos conceptos no
podrá exceder del cincuenta por ciento del valor de la propiedad". Deducción por
deudas a más de tres años para adquirir o mejorar el predio. -/
def deduccionRural (deudasAMasDeTresAnios valorDeLaPropiedad : Nat) : Nat :=
  min deudasAMasDeTresAnios (porcentaje 50 valorDeLaPropiedad)

/-- Art. 521, literal b), numeral 2: hay deducción cuando un contribuyente sufre
"la pérdida de más del veinte por ciento del valor de un predio o de sus
cosechas". -/
def perdidaDaDerechoADeduccion (perdida valor : Nat) : Bool := valor * 20 < perdida * 100

example : perdidaDaDerechoADeduccion 20 100 = false := by decide
example : perdidaDaDerechoADeduccion 21 100 = true := by decide

/-- Art. 523: "El pago del impuesto podrá efectuarse en dos dividendos: el primero
hasta el primero de marzo y el segundo hasta el primero de septiembre. Los pagos
que se efectúen hasta quince días antes de esas fechas, tendrán un descuento del
diez por ciento (10%) anual." Días de anticipación respecto del vencimiento del
dividendo; con quince o más hay descuento del diez por ciento sobre ese
dividendo (I-722). -/
def dividendoRuralAPagar (dividendo diasDeAnticipacion : Nat) : Nat :=
  if 15 ≤ diasDeAnticipacion then dividendo * 90 / 100 else dividendo

example : dividendoRuralAPagar (usd 50) 15 = usd 45 := by decide
example : dividendoRuralAPagar (usd 50) 14 = usd 50 := by decide

/-! ## Arts. 525 y 526: catastro -/

/-- Art. 525, literales a) y b): multa "que fluctúe entre el 25% y el 125% de la
remuneración mínima unificada del trabajador privado en general". Literal c):
"multa equivalente al 12,5% y hasta el 250% de la remuneración mensual mínima
unificada del trabajador privado en general". Límites en milésimas del salario
básico. -/
def multaCatastralValida (literalC : Bool) (multa sbu : Nat) : Bool :=
  if literalC then sbu * 125 ≤ multa * 1000 && multa * 1000 ≤ sbu * 2500
  else sbu * 250 ≤ multa * 1000 && multa * 1000 ≤ sbu * 1250

example : multaCatastralValida false (usd 120) (usd 480) = true := by decide
example : multaCatastralValida false (usd 119) (usd 480) = false := by decide
example : multaCatastralValida true (usd 60) (usd 480) = true := by decide

/-- Art. 526: la información se envía "dentro de los diez primeros días de cada
mes". -/
def informacionCatastralATiempo (diaDelMes : Nat) : Bool := 1 ≤ diaDelMes && diaDelMes ≤ 10

end LeyesEcuador.COOTAD
