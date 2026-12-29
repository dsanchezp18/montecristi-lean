import LeyesEcuador.Basico

/-!
# Indemnizaciones por accidente y enfermedad profesional (Código del Trabajo, Arts. 369 a 379 y 382 a 385)

Autor: Daniel Sánchez

El monto de la indemnización por muerte, incapacidad permanente y absoluta,
disminución permanente e incapacidad temporal; la rebaja por trabajo ocasional
y por situación económica; la revisión; el reparto entre empleadores de una
enfermedad profesional gradual; quién no tiene derecho; las pensiones
vitalicias y el pago íntegro. Los pagos van en centavos, los plazos en días y un
año tiene 365 días (I-02). La remuneración anual es la del Art. 390
(`ReglasIndemnizacion.lean`).

Quedan sin regla que se pueda calcular:

* Arts. 365, 366, 367 y 368: asistencia médica y prótesis sin reembolso, remisión
  a las normas del IESS para los no afiliados y presunción del lugar de
  trabajo en el trayecto.
* Art. 372: remite a los Arts. 374, 385 y 398.
* Arts. 377, 379, 380 y 381: herederos según el Código Civil, dependientes
  económicos, libre apreciación de pruebas y capacidad de los padres menores.
* Arts. 386, 387 y 388: denuncia, contenido y comprobación.

Defectos del texto vigente:

* Art. 369: el segundo inciso paga las dos terceras partes si la muerte
  sobreviene "después de los ciento ochenta días", sin tope. El tercer inciso
  paga la mitad si el trabajador fallece "después de los trescientos sesenta y
  cinco días, pero antes de dos años". Una muerte al día 400 cae en los dos
  (`traslape_incisos_2_y_3`). El quinto inciso niega la indemnización por
  muerte si la víctima fallece "después de dos años": una muerte al día 800
  también cae en el segundo inciso (`traslape_incisos_2_y_5`). Y el día 730 no
  es "antes de dos años" ni "después de dos años" (`vacio_en_el_dia_730`). El
  modelo da prioridad al tramo más específico y pone el día 730 en el tramo de
  la mitad (I-165).
* Art. 371: el cuadro valorativo al que remite no consta en el Código.
* Art. 378: numerales 1, 2, 3 y 5 distinguen por sexo. Un hijo de veinte años,
  sano y soltero, no tiene derecho; una hija de la misma edad y condición sí
  (`hijo_y_hija_en_igualdad_de_condiciones`). Solo se prevé a la viuda separada
  por su culpa, no al viudo.
* Art. 381: el título habla de "padres menores de quince años" y el texto de
  padre o madre menores de edad. Su segundo inciso remite a "la atribución
  señalada en el artículo que precede", y el Art. 380 no señala ninguna
  atribución a la madre.
* Art. 382: la pensión cesa para las beneficiarias que se casan y para los
  beneficiarios que llegan a los dieciocho años. Una beneficiaria que llega a
  los dieciocho años y un beneficiario que se casa no están previstos.

Las lecturas que el texto no fija son I-165 a I-172 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 369: muerte por accidente de trabajo -/

/-- Art. 369, inciso primero: "Si el accidente causa la muerte del trabajador y
ésta se produce dentro de los ciento ochenta días siguientes al accidente, el
empleador está obligado a indemnizar a los derechohabientes del fallecido con
una suma igual al sueldo o salario de cuatro años." -/
def sueldoDeCuatroAnios (remuneracionAnual : Centavos) : Centavos := 4 * remuneracionAnual

/-- El monto que corresponde según los días entre el accidente y la muerte. -/
inductive TramoDeMuerte where
  /-- Hasta el día 180: la suma entera. -/
  | completa
  /-- Del día 181 al 365: dos terceras partes. -/
  | dosTercios
  /-- Del día 366 al 730: la mitad. -/
  | mitad
  /-- Desde el día 731: no hay indemnización por muerte. -/
  | ninguno
  deriving DecidableEq, Repr

/-- Art. 369, inciso segundo: "Si la muerte debida al accidente sobreviene
después de los ciento ochenta días contados desde la fecha del accidente, el
empleador abonará a los derechohabientes del trabajador las dos terceras
partes de la suma indicada en el inciso anterior." Inciso tercero: "Si por
consecuencia del accidente el trabajador falleciere después de los trescientos
sesenta y cinco días, pero antes de dos años de acaecido el accidente, el
empleador deberá pagar la mitad de la suma indicada en el inciso primero."
Inciso quinto: "Si la víctima falleciere después de dos años del accidente no
habrá derecho a reclamar la indemnización por muerte". Se aplica el tramo más
específico. Los dos años se cumplen el día 730: una muerte ese día no es
"después de dos años" y entra en el tramo de la mitad (I-165). -/
def tramoDeMuerte (dias : Nat) : TramoDeMuerte :=
  if dias ≤ 180 then .completa
  else if dias ≤ 365 then .dosTercios
  else if dias ≤ 730 then .mitad
  else .ninguno

/-- Art. 369, inciso cuarto: "En los casos contemplados en los dos incisos
anteriores el empleador podrá eximirse del pago de la indemnización, probando
que el accidente no fue la causa de la defunción, sino otra u otras
supervinientes extrañas al accidente." Solo en los tramos de dos tercios y de
la mitad. -/
def indemnizacionPorMuerte (remuneracionAnual : Centavos) (dias : Nat)
    (probadaOtraCausa : Bool) : Centavos :=
  match tramoDeMuerte dias with
  | .completa => sueldoDeCuatroAnios remuneracionAnual
  | .dosTercios => if probadaOtraCausa then 0 else sueldoDeCuatroAnios remuneracionAnual * 2 / 3
  | .mitad => if probadaOtraCausa then 0 else sueldoDeCuatroAnios remuneracionAnual / 2
  | .ninguno => 0

/-- En el primer tramo no hay exoneración: se paga los cuatro años. -/
theorem muerte_pronta_paga_todo (r : Centavos) (d : Nat) (h : d ≤ 180) (p : Bool) :
    indemnizacionPorMuerte r d p = 4 * r := by
  simp [indemnizacionPorMuerte, tramoDeMuerte, h, sueldoDeCuatroAnios]

/-- Desde el día 731 no se paga indemnización por muerte. -/
theorem muerte_tardia_no_paga (r : Centavos) (d : Nat) (h : 731 ≤ d) (p : Bool) :
    indemnizacionPorMuerte r d p = 0 := by
  have h1 : ¬ d ≤ 180 := by omega
  have h2 : ¬ d ≤ 365 := by omega
  have h3 : ¬ d ≤ 730 := by omega
  simp [indemnizacionPorMuerte, tramoDeMuerte, h1, h2, h3]

/-- Con US$ 12 000 anuales: US$ 48 000 hasta el día 180, US$ 32 000 hasta el
365, US$ 24 000 hasta el 730 y nada después. -/
example : indemnizacionPorMuerte (usd 12000) 180 false = usd 48000 := by decide
example : indemnizacionPorMuerte (usd 12000) 181 false = usd 32000 := by decide
example : indemnizacionPorMuerte (usd 12000) 365 false = usd 32000 := by decide
example : indemnizacionPorMuerte (usd 12000) 366 false = usd 24000 := by decide
example : indemnizacionPorMuerte (usd 12000) 729 false = usd 24000 := by decide
example : indemnizacionPorMuerte (usd 12000) 730 false = usd 24000 := by decide
example : indemnizacionPorMuerte (usd 12000) 731 false = 0 := by decide
example : indemnizacionPorMuerte (usd 12000) 300 true = 0 := by decide

/-- Los incisos tal como están escritos: el segundo ("después de los ciento
ochenta días"), el tercero ("después de los trescientos sesenta y cinco días,
pero antes de dos años") y el quinto ("después de dos años"). -/
def inciso2 (dias : Nat) : Bool := decide (180 < dias)

def inciso3 (dias : Nat) : Bool := decide (365 < dias) && decide (dias < 730)

def inciso5 (dias : Nat) : Bool := decide (730 < dias)

/-- Defecto: una muerte al día 400 cae en el inciso segundo y en el tercero, que
pagan distinto. -/
theorem traslape_incisos_2_y_3 : inciso2 400 = true ∧ inciso3 400 = true := by decide

/-- Defecto: una muerte al día 800 cae en el inciso segundo y en el quinto, uno
paga dos tercios y el otro nada. -/
theorem traslape_incisos_2_y_5 : inciso2 800 = true ∧ inciso5 800 = true := by decide

/-- Defecto: el día 730 no es "antes de dos años" ni "después de dos años". -/
theorem vacio_en_el_dia_730 : inciso3 730 = false ∧ inciso5 730 = false := by decide

/-- El modelo resuelve el día 730 con la mitad: el quinto inciso solo niega la
indemnización "después de dos años" (I-165). -/
example : tramoDeMuerte 730 = .mitad := by decide

/-! ## Art. 370: incapacidad permanente y absoluta -/

/-- Art. 370: "la indemnización consistirá en una cantidad igual al sueldo o
salario total de cuatro años". -/
def indemnizacionPorIncapacidadAbsoluta (remuneracionAnual : Centavos) : Centavos :=
  sueldoDeCuatroAnios remuneracionAnual

/-- Art. 370: "o en una renta vitalicia equivalente a un sesenta y seis por
ciento de la última renta o remuneración mensual percibida por la víctima."
Quién elige entre las dos lo deja abierto el texto (I-166). -/
def rentaVitalicia (ultimaRemuneracionMensual : Centavos) : Centavos :=
  porcentaje 66 ultimaRemuneracionMensual

/-- Cuarenta y ocho mensualidades de la renta (cuatro años) no pasan de la
suma única: la renta solo supera a la suma si dura más de seis años. -/
theorem cuatro_anios_de_renta_no_pasan_de_la_suma (m : Centavos) :
    48 * rentaVitalicia m ≤ indemnizacionPorIncapacidadAbsoluta (12 * m) := by
  have h : m * 66 / 100 ≤ m := Nat.div_le_of_le_mul (by omega)
  simp only [rentaVitalicia, porcentaje, indemnizacionPorIncapacidadAbsoluta,
    sueldoDeCuatroAnios, Centavos] at *
  omega

example : rentaVitalicia (usd 1000) = usd 660 := by decide

/-! ## Art. 371: disminución permanente -/

/-- Art. 371: "Si el trabajador accidentado tuviere a su cargo y cuidado tres o
más hijos menores o tres o más hijas solteras, se pagará el máximo porcentaje
previsto en el cuadro valorativo." Si no, "Se tomará el tanto por ciento que
corresponda entre el máximo y el mínimo fijados en el cuadro". Los tres hijos
y las tres hijas no se suman (I-167). `estimado` es el porcentaje que fija el
juez según la edad, la importancia de la incapacidad y la reeducación. -/
def porcentajeDeDisminucion (minimo maximo estimado hijosMenores hijasSolteras : Nat) : Nat :=
  if decide (3 ≤ hijosMenores) || decide (3 ≤ hijasSolteras) then maximo
  else max minimo (min estimado maximo)

/-- Art. 371: "Los porcentajes fijados en el antedicho cuadro se computarán
sobre el importe del sueldo o salario de cuatro años." -/
def indemnizacionPorDisminucion (remuneracionAnual : Centavos)
    (minimo maximo estimado hijosMenores hijasSolteras : Nat) : Centavos :=
  porcentaje (porcentajeDeDisminucion minimo maximo estimado hijosMenores hijasSolteras)
    (sueldoDeCuatroAnios remuneracionAnual)

/-- El porcentaje queda siempre entre el mínimo y el máximo del cuadro. -/
theorem porcentaje_entre_limites {mn mx e h f : Nat} (hle : mn ≤ mx) :
    mn ≤ porcentajeDeDisminucion mn mx e h f ∧ porcentajeDeDisminucion mn mx e h f ≤ mx := by
  unfold porcentajeDeDisminucion
  split <;> omega

/-- Con tres hijos menores se paga el máximo, aunque el juez estime menos. -/
theorem tres_hijos_pagan_el_maximo (mn mx e f : Nat) :
    porcentajeDeDisminucion mn mx e 3 f = mx := by
  simp [porcentajeDeDisminucion]

/-- Dos hijos y dos hijas no alcanzan la regla de los tres. -/
example : porcentajeDeDisminucion 10 50 20 2 2 = 20 := by decide

/-! ## Art. 373: incapacidad temporal -/

/-- Art. 373: "La indemnización por incapacidad temporal será del setenta y
cinco por ciento de la remuneración que tuvo el trabajador al momento del
accidente". Por mes. -/
def pagoMensualPorIncapacidadTemporal (remuneracionAlAccidente : Centavos) : Centavos :=
  porcentaje 75 remuneracionAlAccidente

/-- Art. 373: la indemnización "no excederá del plazo de un año". Se paga por
los meses de incapacidad, hasta doce (I-168). -/
def pagoTotalPorIncapacidadTemporal (remuneracionAlAccidente : Centavos) (meses : Nat) :
    Centavos :=
  pagoMensualPorIncapacidadTemporal remuneracionAlAccidente * min meses 12

/-- Nunca se pagan más de doce mensualidades. -/
theorem temporal_no_pasa_de_doce_meses (r : Centavos) (m : Nat) :
    pagoTotalPorIncapacidadTemporal r m ≤ pagoTotalPorIncapacidadTemporal r 12 := by
  unfold pagoTotalPorIncapacidadTemporal
  exact Nat.mul_le_mul_left _ (by omega)

example : pagoTotalPorIncapacidadTemporal (usd 1000) 4 = usd 3000 := by decide
example : pagoTotalPorIncapacidadTemporal (usd 1000) 20 = usd 9000 := by decide

/-- Art. 373: "debiendo ser entregada por semanas o mensualidades vencidas,
según se trate de obrero o de empleado." -/
def seEntregaPorSemanas (esObrero : Bool) : Bool := esObrero

/-- Art. 373: "Si a los seis meses de iniciada una incapacidad no estuviere el
trabajador en aptitud de volver a sus labores, él o su empleador podrán pedir
que, en vista de los certificados médicos, de los exámenes que se practiquen y
de todas las pruebas conducentes, se resuelva" si sigue el tratamiento o se
declara la incapacidad permanente. -/
def puedePedirseResolucion (mesesDeIncapacidad : Nat) (aptoParaVolver : Bool) : Bool :=
  decide (6 ≤ mesesDeIncapacidad) && !aptoParaVolver

/-- Art. 373: "Estos exámenes pueden repetirse cada tres meses." -/
def examenRepetible (mesesDesdeElUltimo : Nat) : Bool := decide (3 ≤ mesesDesdeElUltimo)

example : puedePedirseResolucion 5 false = false := by decide
example : puedePedirseResolucion 6 false = true := by decide

/-! ## Arts. 374 y 385: rebajas de la indemnización -/

/-- Art. 374: "Si el accidente se produjere en la persona de un trabajador
llamado a ejecutar un trabajo ocasional que por su índole debe realizarse en
menos de seis días, el empleador podrá obtener del juez una rebaja de la
indemnización que en este caso no podrá exceder del cincuenta por ciento."
Devuelve el tope en por ciento. -/
def topeDeRebajaPorTrabajoOcasional (diasPrevistos : Nat) : Nat :=
  if diasPrevistos < 6 then 50 else 0

/-- Art. 385: "La disminución no podrá ser en caso alguno mayor del treinta por
ciento, sin perjuicio de lo dispuesto en el artículo 374 de este Código."
Y: "Siendo concurrentes las aludidas circunstancias, la rebaja no excederá del
cincuenta por ciento del monto de la indemnización capital." Los topes no se
suman: juntos, el tope es 50 (I-169). -/
def topeDeRebaja (trabajoOcasional condicionEconomicaProbada : Bool) : Nat :=
  if trabajoOcasional then 50
  else if condicionEconomicaProbada then 30 else 0

/-- La indemnización tras la rebaja que concede el juez, `pedida` en por
ciento, limitada al tope. -/
def indemnizacionRebajada (monto : Centavos) (pedida tope : Nat) : Centavos :=
  monto - porcentaje (min pedida tope) monto

/-- Con rebaja por trabajo ocasional y por situación económica, el tope es
50, no 80. -/
theorem topes_concurrentes : topeDeRebaja true true = 50 := rfl

/-- Con cualquier rebaja dentro del tope máximo de 50, la víctima recibe al
menos la mitad. -/
theorem rebaja_deja_la_mitad (monto : Centavos) (pedida : Nat) (tr ec : Bool) :
    monto - porcentaje 50 monto ≤ indemnizacionRebajada monto pedida (topeDeRebaja tr ec) := by
  have hp : min pedida (topeDeRebaja tr ec) ≤ 50 := by
    unfold topeDeRebaja
    split
    · omega
    · split <;> omega
  have h : monto * min pedida (topeDeRebaja tr ec) / 100 ≤ monto * 50 / 100 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ hp)
  simp only [indemnizacionRebajada, porcentaje, Centavos] at *
  omega

example : indemnizacionRebajada (usd 10000) 80 (topeDeRebaja true true) = usd 5000 := by decide
example : indemnizacionRebajada (usd 10000) 80 (topeDeRebaja false true) = usd 7000 := by decide

/-! ## Art. 375: revisión de la disminución permanente -/

/-- Art. 375: "Declarada una disminución permanente parcial para el trabajo, si
ésta aumentare, puede ser revisada dentro del plazo de un año a pedido del
trabajador. El plazo se contará a partir de dicha declaración." -/
def puedeRevisarseLaDisminucion (diasDesdeLaDeclaracion : Nat) (aumento : Bool) : Bool :=
  decide (diasDesdeLaDeclaracion ≤ 365) && aumento

example : puedeRevisarseLaDisminucion 365 true = true := by decide
example : puedeRevisarseLaDisminucion 366 true = false := by decide

/-! ## Art. 376: enfermedad profesional -/

/-- Art. 376, numeral 1: "La enfermedad debe ser de las catalogadas en el
artículo 363 de este Código para la clase de trabajo realizado por la víctima,
o la que determine la Comisión Calificadora de Riesgos. No se pagará la
indemnización si se prueba que el trabajador sufría esa enfermedad antes de
entrar a la ocupación que tuvo que abandonar a consecuencia de ella". La
excepción de la regla tercera se modela con el reparto siguiente (I-170). -/
def enfermedadIndemnizable (catalogadaOCalificada preexistenteProbada : Bool) : Bool :=
  catalogadaOCalificada && !preexistenteProbada

/-- Art. 376, numeral 3: "los empleadores que ocuparon a la víctima en el
trabajo o trabajos a que se debió la enfermedad, estarán obligados a pagar la
indemnización, proporcionalmente al tiempo durante el que cada cual ocupó al
trabajador." `tiempos` son los días de cada empleador. -/
def cuotaPorEmpleador (indemnizacion : Centavos) (tiempos : List Nat) : List Centavos :=
  repartir indemnizacion tiempos

/-- Los empleadores no pagan en conjunto más que la indemnización. -/
theorem cuotas_no_exceden (i : Centavos) (t : List Nat) :
    (cuotaPorEmpleador i t).sum ≤ i :=
  repartir_sum_le i t

/-- Dos empleadores con 300 y 100 días pagan tres cuartos y un cuarto. -/
example : cuotaPorEmpleador (usd 4000) [300, 100] = [usd 3000, usd 1000] := by decide

/-! ## Art. 378: quiénes no tienen derecho -/

/-- El vínculo del aspirante con el trabajador fallecido, para los numerales
del Art. 378. -/
inductive Vinculo where
  | descendiente
  | conyuge
  | madre
  | hermano
  | nieto
  | otro
  deriving DecidableEq, Repr

/-- Lo que el Art. 378 mira de cada aspirante. -/
structure Aspirante where
  vinculo : Vinculo
  esVaron : Bool
  edad : Nat
  casado : Bool
  incapacitadoTotalYPermanente : Bool
  sinBienes : Bool
  aniosSeparadaPorSuCulpa : Nat
  abandonoAlHijoEnLaInfancia : Bool
  diasACargoDelTrabajadorEnElAnioPrevio : Nat
  subsisteAExpensasDeSuPadre : Bool

/-- Numeral 1: "El varón mayor de dieciocho años, a no ser que por
incapacidad total y permanente para el trabajo y que por carecer de bienes se
halle en condiciones de no poder subsistir por sí mismo." Y: "Toda persona que
pasa de sesenta años se entenderá incapacitada para el trabajo en los términos
del numeral anterior." La incapacidad y la carencia de bienes son las de la
fecha de la muerte. Con la edad en años cumplidos, quien cumplió dieciocho ya
es mayor de dieciocho y quien cumplió sesenta ya pasa de sesenta (I-171, que
sigue a I-04). -/
def numeral1 (a : Aspirante) : Bool :=
  a.esVaron && decide (18 ≤ a.edad)
    && !((a.incapacitadoTotalYPermanente || decide (60 ≤ a.edad)) && a.sinBienes)

/-- Numeral 2: "Las descendientes casadas a la fecha del fallecimiento de la
víctima". -/
def numeral2 (a : Aspirante) : Bool :=
  decide (a.vinculo = .descendiente) && !a.esVaron && a.casado

/-- Numeral 3: "La viuda que por su culpa hubiere estado separada de su marido
durante los tres últimos años, por lo menos, a la fecha de la muerte". -/
def numeral3 (a : Aspirante) : Bool :=
  decide (a.vinculo = .conyuge) && !a.esVaron && decide (3 ≤ a.aniosSeparadaPorSuCulpa)

/-- Numeral 4: "La madre que hubiere abandonado a su hijo en la infancia". -/
def numeral4 (a : Aspirante) : Bool :=
  decide (a.vinculo = .madre) && a.abandonoAlHijoEnLaInfancia

/-- Numeral 5: "Las hermanas casadas, así como las solteras, que no hubieren
vivido a cargo del trabajador cuando menos el año anterior a la fecha de su
fallecimiento". La condición se aplica a las casadas y a las solteras (I-268). -/
def numeral5 (a : Aspirante) : Bool :=
  decide (a.vinculo = .hermano) && !a.esVaron
    && decide (a.diasACargoDelTrabajadorEnElAnioPrevio < 365)

/-- Numeral 6: "Los nietos que subsistieren a expensas de su padre". -/
def numeral6 (a : Aspirante) : Bool :=
  decide (a.vinculo = .nieto) && a.subsisteAExpensasDeSuPadre

/-- Art. 378: "No tendrán derecho a la indemnización" quienes caen en alguno de
los seis numerales. -/
def sinDerechoALaIndemnizacion (a : Aspirante) : Bool :=
  numeral1 a || numeral2 a || numeral3 a || numeral4 a || numeral5 a || numeral6 a

/-- Un descendiente de veinte años, soltero, sano y con bienes. -/
def descendienteDeVeinte (esVaron : Bool) : Aspirante :=
  { vinculo := .descendiente, esVaron := esVaron, edad := 20, casado := false
    incapacitadoTotalYPermanente := false, sinBienes := false
    aniosSeparadaPorSuCulpa := 0, abandonoAlHijoEnLaInfancia := false
    diasACargoDelTrabajadorEnElAnioPrevio := 0, subsisteAExpensasDeSuPadre := false }

/-- Defecto: en igualdad de condiciones, el hijo queda sin derecho y la hija
lo conserva. La diferencia es solo el sexo. -/
theorem hijo_y_hija_en_igualdad_de_condiciones :
    sinDerechoALaIndemnizacion (descendienteDeVeinte true) = true ∧
      sinDerechoALaIndemnizacion (descendienteDeVeinte false) = false := by
  decide

/-- La hermana casada que vivió a cargo del trabajador el último año conserva el derecho; la que
no, lo pierde. -/
example :
    sinDerechoALaIndemnizacion { descendienteDeVeinte false with
      vinculo := .hermano, casado := true, diasACargoDelTrabajadorEnElAnioPrevio := 365 } = false ∧
    sinDerechoALaIndemnizacion { descendienteDeVeinte false with
      vinculo := .hermano, casado := true } = true := by decide

/-- Un varón mayor de sesenta años y sin bienes sí conserva el derecho. -/
example : sinDerechoALaIndemnizacion
    { descendienteDeVeinte true with edad := 61, sinBienes := true } = false := by decide

/-- Con dieciocho años cumplidos el varón sano ya queda sin derecho; con
diecisiete lo conserva (I-171). -/
example : sinDerechoALaIndemnizacion { descendienteDeVeinte true with edad := 18 } = true ∧
    sinDerechoALaIndemnizacion { descendienteDeVeinte true with edad := 17 } = false := by
  decide

/-- Con sesenta años cumplidos y sin bienes se entiende incapacitado (I-171). -/
example : sinDerechoALaIndemnizacion
    { descendienteDeVeinte true with edad := 60, sinBienes := true } = false := by decide

/-! ## Art. 382: pensiones vitalicias -/

/-- Art. 382: "El empleador podrá otorgar pensiones vitalicias en vez de las
indemnizaciones establecidas en el inciso primero del artículo 369 de este
Código, siempre que hiciere reserva de tal derecho al contestar la reclamación
y las garantice suficientemente." -/
def puedeOtorgarPension (hizoReservaAlContestar garantizoSuficientemente : Bool) : Bool :=
  hizoReservaAlContestar && garantizoSuficientemente

/-- Art. 382: "Tales pensiones serán equivalentes al cuarenta por ciento de la
última remuneración percibida por el trabajador". -/
def pensionVitalicia (ultimaRemuneracion : Centavos) : Centavos :=
  porcentaje 40 ultimaRemuneracion

/-- Art. 382: "Estas pensiones cesarán respecto de las beneficiarias que
contrajeren matrimonio y de los beneficiarios que llegaren a los dieciocho años
y no fueren incapaces para el trabajo." (I-172). -/
def cesaLaPension (esMujer contrajoMatrimonio : Bool) (edad : Nat)
    (incapazParaElTrabajo : Bool) : Bool :=
  (esMujer && contrajoMatrimonio) || (!esMujer && decide (18 ≤ edad) && !incapazParaElTrabajo)

example : pensionVitalicia (usd 1000) = usd 400 := by decide

/-- Defecto: a los dieciocho años cesa la pensión del varón sano pero no la de
la mujer sana. -/
theorem cese_a_los_18_distingue_por_sexo :
    cesaLaPension false false 18 false = true ∧ cesaLaPension true false 18 false = false := by
  decide

/-! ## Arts. 383 y 384: pago íntegro y falta de derecho de los deudos -/

/-- Art. 383: las indemnizaciones "serán cubiertas íntegramente, sin
deducción de las remuneraciones o gastos de curación que haya pagado el
empleador durante el período transcurrido entre el accidente o presentación de
la enfermedad y la muerte o la declaración de incapacidad." -/
def pagoIntegro (indemnizacion _remuneracionesPagadas _gastosDeCuracion : Centavos) :
    Centavos :=
  indemnizacion

theorem sin_deducciones (i r g : Centavos) : pagoIntegro i r g = i := rfl

/-- Art. 384: "Si el trabajador a quien se indemnizó por incapacidad absoluta
fallece a consecuencia del accidente o enfermedad profesional que le
incapacitó para el trabajo, sus deudos no tendrán derecho a reclamar
indemnización por su fallecimiento." -/
def deudosPuedenReclamarPorLaMuerte (yaIndemnizadoPorIncapacidadAbsoluta : Bool) : Bool :=
  !yaIndemnizadoPorIncapacidadAbsoluta

theorem indemnizado_por_incapacidad_no_se_paga_dos_veces :
    deudosPuedenReclamarPorLaMuerte true = false := rfl

/-! ## Arts. 377 y 379: quién recibe la indemnización por muerte -/

/-- Art. 377: "tendrán derecho a las indemnizaciones los herederos del fallecido en el orden, proporción y límites fijados en las normas civiles que reglan la sucesión intestada, salvo lo prescrito en el artículo siguiente." El modelo recibe los herederos que el Código Civil llama y quita los que excluye el Art. 378. -/
def herederosConDerecho (herederos : List Aspirante) : List Aspirante :=
  herederos.filter fun a => !sinDerechoALaIndemnizacion a

/-- Art. 379: "A falta de herederos o si ninguno tuviere derecho, la indemnización corresponderá a las personas que comprueben haber dependido económicamente del trabajador fallecido". -/
def correspondeADependientes (herederos : List Aspirante) : Bool :=
  (herederosConDerecho herederos).isEmpty

/-- Art. 379: "y en la proporción en que dependían del mismo". Cada peso mide cuánto dependía cada persona; lo fija la autoridad y cada parte se redondea hacia abajo (I-3411). -/
def repartoEntreDependientes (indemnizacion : Centavos) (herederos : List Aspirante)
    (dependencia : List Nat) : List Centavos :=
  if correspondeADependientes herederos then repartir indemnizacion dependencia else []

/-- Art. 379: el reparto entre dependientes nunca pasa de la indemnización. -/
theorem reparto_dependientes_le (i : Centavos) (h : List Aspirante) (d : List Nat) :
    (repartoEntreDependientes i h d).sum ≤ i := by
  unfold repartoEntreDependientes
  split
  · exact repartir_sum_le i d
  · simp

/-- Art. 379: si todos los herederos están excluidos, pasan los dependientes. -/
example : correspondeADependientes [descendienteDeVeinte true] = true := by decide

/-- Art. 377: basta un heredero con derecho para que no pasen. -/
example :
    correspondeADependientes [descendienteDeVeinte true, descendienteDeVeinte false] = false := by
  decide

end LeyesEcuador.CodigoTrabajo
