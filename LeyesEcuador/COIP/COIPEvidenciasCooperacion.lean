import LeyesEcuador.COIP.COIPAcusacionDiligencias

/-!
# Destino de evidencias, interceptación, operaciones encubiertas y cooperación eficaz (COIP, Arts. 474 a 493)

Autor: Daniel Sánchez

Los plazos de destrucción y destino de drogas y armas aprehendidas (Arts. 474 a 474.4), los de la
interceptación y la conservación de datos (Arts. 476, 477.1 y 477.5), el tiempo de la identidad del
agente encubierto (Art. 484) y la pena mínima del cooperador eficaz (Art. 493).
-/

namespace LeyesEcuador.COIP

/-! ## Arts. 474 a 474.4: drogas y armas aprehendidas -/

/-- Art. 474, numeral 3: "Dentro de los quince días siguientes al inicio de la instrucción, la o el
juzgador dispondrá que se proceda a la destrucción de las sustancias catalogadas sujetas a
fiscalización aprehendidas".

Art. 474, numeral 3: los precursores y químicos el organismo competente los puede usar, donar,
enajenar o destruir "dentro de los sesenta días siguientes a la recepción".

Art. 474, numeral 6: sin responsable identificado, "El juzgador deberá ordenar la destrucción de
aquellas sustancias, dentro de los quince días de haber iniciado la investigación". -/
def plazoDestruccionSustancias : Nat := 15

def plazoDestinoPrecursores : Nat := 60

/-- Art. 474.2: "la o el fiscal en el plazo máximo de noventa (90) días desde que inicia la cadena de
custodia, deberá agotar todas las pericias pertinentes".

Art. 474.2: "El juez emitirá su pronunciamiento en un plazo máximo de diez días, en caso de no
hacerlo, se entenderá concedida la autorización." -/
def plazoPericiasArmas : Nat := 90

def plazoJuezArmas : Nat := 10

/-- La autorización de uso inmediato queda concedida si el juez la concede o si calla más de diez
días. -/
def usoInmediatoAutorizado (decision : Option Bool) (diasTranscurridos : Nat) : Bool :=
  match decision with
  | some d => d
  | none => decide (plazoJuezArmas < diasTranscurridos)

example : usoInmediatoAutorizado none 11 = true ∧ usoInmediatoAutorizado none 10 = false ∧
    usoInmediatoAutorizado (some false) 30 = false := by decide

/-- Art. 474.3: la Fiscalía individualiza las armas encontradas sin sospechoso "en un plazo máximo de
treinta días."

Art. 474.3: luego "el juez competente, en el plazo máximo de quince días, levantará la cadena de
custodia y declarará como bienes del Estado a estas armas".

Art. 474.3: "En caso de que el juez competente no emita la resolución dentro del plazo previsto, se
entenderá configurada la ocupación de pleno derecho". -/
def plazoFiscaliaArmasSinSospechoso : Nat := 30

def plazoJuezOcupacion : Nat := 15

/-- Desde que la Fiscalía recibe la noticia, las armas sin sospechoso pasan al Estado a más tardar en
cuarenta y cinco días, con o sin resolución del juez. -/
theorem armas_sin_sospechoso_45_dias : plazoFiscaliaArmasSinSospechoso + plazoJuezOcupacion = 45 :=
  rfl

/-- Art. 474.4: "Una vez presentada la petición, en el término máximo de diez (10) días, el juez
ordenará la notificación a la Fiscalía General del Estado".

Art. 474.4: presentado el informe, el juez "emitirá la declaratoria en el término máximo de diez (10)
días."

Art. 474.4: el procedimiento vale también para las armas "que se encuentran en cadena de custodia
por más de cinco (5) años." -/
def terminoNotificacionDefensa : Nat := 10

def terminoDeclaratoriaDefensa : Nat := 10

def armaRequeribleDirectamente (sinSospechoso : Bool) (diasEnCustodia : Nat) : Bool :=
  sinSospechoso || decide (anios 5 < diasEnCustodia)

/-! ## Arts. 476 a 477.5: interceptación y datos -/

/-- Art. 476, numeral 1: el tiempo de interceptación "no podrá ser mayor a un plazo de noventa días.
Transcurrido el tiempo autorizado se podrá solicitar motivadamente por una sola vez una prórroga
hasta por un plazo de noventa días."

Art. 476, numeral 1: "Cuando sean investigaciones de delincuencia organizada y sus delitos
relacionados, la interceptación podrá realizarse hasta por un plazo de seis meses." La prórroga es
también "por una sola vez" y de seis meses. -/
def interceptacionMaxima (delincuenciaOrganizada prorroga : Bool) : Nat :=
  let base := if delincuenciaOrganizada then meses 6 else 90
  if prorroga then 2 * base else base

/-- Con la prórroga única, la interceptación común no pasa de ciento ochenta días y la de
delincuencia organizada de un año de 360 días (I-501). -/
theorem interceptacion_topes :
    interceptacionMaxima false true = 180 ∧ interceptacionMaxima true true = meses 12 := by decide

/-- Art. 477.1, numeral 1: la orden de conservación de datos rige "hasta un máximo de noventa días,
prorrogables por igual período si se mantienen los motivos que fundamentaron la orden."

Art. 477.1, numeral 1: si la pide la Policía, "se notificará a la Fiscalía en el plazo máximo de ocho
horas posteriores a la solicitud."

Art. 477.5, numeral 5: el tiempo de preservación pedido por una autoridad extranjera "podrá ser hasta
un máximo de noventa días, prorrogables por igual período si se mantienen los motivos que
fundamentaron la orden." -/
def conservacionDatos (prorroga : Bool) : Nat := if prorroga then 90 + 90 else 90

def horasNotificacionConservacion : Nat := 8

def preservacionExtranjera (prorroga : Bool) : Nat := conservacionDatos prorroga

/-- La conservación nacional y la pedida desde el extranjero tienen el mismo tope, y es el de la
interceptación común. -/
theorem conservacion_como_interceptacion (p : Bool) :
    preservacionExtranjera p = conservacionDatos p ∧
      conservacionDatos p = interceptacionMaxima false p := by
  cases p <;> decide

/-! ## Arts. 484 y 493: agente encubierto y cooperación eficaz -/

/-- Art. 484, numeral 4: "La autorización para utilizar la identidad no podrá extenderse por un
período superior a dos años, prorrogable por dos años más mediante debida justificación." -/
def identidadEncubierta (prorroga : Bool) : Nat := if prorroga then anios 2 + anios 2 else anios 2

/-- Art. 493: "La o el fiscal propondrá a la o al juzgador una pena no menor del veinte por ciento del
mínimo de la fijada para la infracción en que se halle involucrado el cooperador."

Art. 493: en casos de alta relevancia social, cuando el testimonio permita procesar a la cúpula, "la o
el fiscal solicitará a la o al juzgador, una pena no menor al diez por ciento del mínimo de la pena
fijada para la infracción contra la persona procesada que colaboró eficazmente." -/
def pisoCooperacionEficaz (r : Rango) (altaRelevancia : Bool) : Nat :=
  porcentaje (if altaRelevancia then 10 else 20) r.min

/-- El piso de la cooperación eficaz queda siempre por debajo del tercio de la atenuante
trascendental del Art. 46, aplicado al mínimo del tipo. -/
theorem cooperacion_bajo_trascendental (r : Rango) (a : Bool) :
    pisoCooperacionEficaz r a ≤ penaAtenuanteTrascendental r.min 0 := by
  cases a <;> simp [pisoCooperacionEficaz, penaAtenuanteTrascendental, porcentaje] <;> omega

/-- Un cooperador en un delito de diez a trece años puede bajar hasta 730 días; con la cúpula,
hasta 365. -/
example : pisoCooperacionEficaz (rangoAnios 10 13) false = 730 ∧
    pisoCooperacionEficaz (rangoAnios 10 13) true = 365 := by decide

/-- Art. 493.1: en delitos de delincuencia organizada el cooperador "podrá acceder a una pena no menor al
siete por ciento del mínimo de la pena fijada para la infracción, sin que la pena resultante pueda ser
inferior a un año de privación de libertad".

Art. 493.1: "La reducción de la pena privativa de libertad no se aplicará a las penas impuestas por
delitos contra la vida o contra la integridad sexual y reproductiva de niñas, niños o adolescentes". En
esos casos no hay piso reducido (`none`). -/
def pisoCooperacionReforzada (r : Rango) (contraLaVidaOSexualDeMenores : Bool) : Option Nat :=
  if contraLaVidaOSexualDeMenores then none else some (max (porcentaje 7 r.min) (anios 1))

/-- Constituir un grupo (mínimo de veintidós años) puede bajar hasta 562 días. Colaborar desde fuera
(mínimo de diez) topa con el año. -/
example : pisoCooperacionReforzada (rangoAnios 22 26) false = some 562 ∧
    pisoCooperacionReforzada (rangoAnios 10 13) false = some (anios 1) := by decide

/-- En los delitos de los Arts. 369 a 369.4 el mínimo más bajo es de diez años. Ahí el piso común con
la cúpula y el reforzado son iguales: 365 días. -/
example : pisoCooperacionEficaz (rangoAnios 10 13) true = 365 ∧
    pisoCooperacionReforzada (rangoAnios 10 13) false = some 365 := by decide

end LeyesEcuador.COIP
