import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Huelga (Código del Trabajo, Arts. 501, 503 a 507, 509 y 513 a 516)

Autor: Daniel Sánchez

Qué protege la huelga al terminar (la permanencia de un año, Art. 503), cuándo
se cobra durante ella (Art. 504), los plazos y límites de la huelga solidaria
(Arts. 505 a 507, 509), cuándo es ilícita y qué permite al empleador (Art. 513),
y los plazos para suspender labores en las instituciones de servicio público o
de interés social (Art. 514) y el servicio mínimo (Art. 515).

El plazo de un año se cuenta en meses calendario (I-114) y los días, como dice
I-95. La permanencia se modela como dato: el texto no dice desde cuándo corre
(I-220). La ilicitud exige que la declaración corresponda a los hechos (I-221).
Los mínimos se comparan sin redondear (I-224).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 503: permanencia tras la huelga -/

/-- Meses que se garantiza la permanencia de quien vuelve a su puesto (Art. 503). -/
def mesesGarantiaRetorno : Nat := 12

/-- Art. 503: "Terminada la huelga volverán a sus puestos todos los trabajadores salvo el caso de huelga ilícita, y quedará garantizada su permanencia por un año, durante el cual no podrán ser separados sino por las causas determinadas en el artículo 172 de este Código."

Art. 509: "Los huelguistas solidarios no gozarán de la garantía de estabilidad, prevista en el artículo 503 de este Código."

Art. 504, numeral 3: "Si declararen la huelga fuera de los casos indicados en el artículo 497 de este Código o la continuaren después de ejecutoriado el fallo. En los casos de este inciso los huelguistas no gozarán de la garantía establecida en el artículo anterior." -/
def tieneGarantiaDeRetorno (ilicita solidaria fueraDeCasos continuaTrasFallo : Bool) : Bool :=
  !ilicita && !solidaria && !fueraDeCasos && !continuaTrasFallo

/-- Art. 503, con las excepciones de los Arts. 504 y 509: ¿puede el empleador separar a quien
vuelve? Sin garantía, sí. Con garantía, solo por una causa del Art. 172 o cuando
han pasado doce meses desde el retorno (I-220). -/
def puedeSepararseAlRetorno (ilicita solidaria fueraDeCasos continuaTrasFallo : Bool) (meses : Nat) (causaArt172 : Bool) : Bool :=
  !tieneGarantiaDeRetorno ilicita solidaria fueraDeCasos continuaTrasFallo || causaArt172
    || decide (mesesGarantiaRetorno ≤ meses)

/-- Art. 509: un huelguista solidario no tiene la garantía. -/
theorem solidario_sin_garantia (ilicita fuera continua : Bool) :
    tieneGarantiaDeRetorno ilicita true fuera continua = false := by
  simp [tieneGarantiaDeRetorno]

/-- Art. 503: antes de un año, sin causa del Art. 172, no se puede separar a un
trabajador que tiene la garantía. -/
theorem sin_separar_antes_de_un_anio (meses : Nat) (h : meses < mesesGarantiaRetorno) :
    puedeSepararseAlRetorno false false false false meses false = false := by
  simp only [puedeSepararseAlRetorno, tieneGarantiaDeRetorno]
  simp only [mesesGarantiaRetorno] at h ⊢
  simp [show ¬ 12 ≤ meses by omega]

/-- Art. 503: la huelga ilícita no tiene garantía, así que el empleador puede
separar a quien vuelve. -/
example : puedeSepararseAlRetorno true false false false 0 false = true := by decide

/-- Tampoco la hay si la huelga se declaró fuera de los casos del Art. 497. -/
example : puedeSepararseAlRetorno false false true false 0 false = true := by decide

/-! ## Art. 504: remuneración durante la huelga -/

/-- Art. 504: "Los trabajadores tendrán derecho a cobrar su remuneración durante los días de huelga, excepto en los casos siguientes:"

1. "Cuando el tribunal así lo resuelva por unanimidad;"

2. "Cuando el fallo rechace en su totalidad el pliego de peticiones; y,"

3. "Si declararen la huelga fuera de los casos indicados en el artículo 497 de este Código o la continuaren después de ejecutoriado el fallo."

Son cuatro excepciones; basta una para que no se cobre. -/
def cobraDuranteHuelga (unanimidad rechazoTotal fueraDeCasos continuaTrasFallo : Bool) : Bool :=
  !(unanimidad || rechazoTotal || fueraDeCasos || continuaTrasFallo)

/-- Art. 504: cobra quien no está en ninguno de los casos de excepción. -/
theorem cobra_solo_sin_excepcion (u r f c : Bool) :
    cobraDuranteHuelga u r f c = true ↔ u = false ∧ r = false ∧ f = false ∧ c = false := by
  cases u <;> cases r <;> cases f <;> cases c <;> simp [cobraDuranteHuelga]

/-- Sin excepciones se cobra, como en una huelga lícita del Art. 497. -/
example : cobraDuranteHuelga false false false false = true := by decide

/-! ## Arts. 505 a 507: huelga solidaria -/

/-- Art. 505: "El empleador no estará obligado al pago de la remuneración por los días de huelga solidaria." -/
def empleadorPagaHuelgaSolidaria : Bool := false

/-- Art. 506: "La suspensión de labores a consecuencia de la huelga solidaria, sólo podrá hacerse efectiva tres días después de haberse notificado su declaratoria a la autoridad del trabajo." -/
def suspensionSolidariaEfectiva (diasDesdeNotificacion : Nat) : Bool :=
  decide (3 ≤ diasDesdeNotificacion)

/-- Art. 506: "La huelga solidaria no podrá durar más de tres días hábiles consecutivos." -/
def duracionSolidariaValida (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 3)

/-- Art. 506: "quien hará conocer al empleador en las veinticuatro horas siguientes." -/
def horasParaAvisarAlEmpleador : Nat := 24

/-- Art. 506: el aviso al empleador llega dentro de veinticuatro horas. -/
def avisoAlEmpleadorOportuno (horas : Nat) : Bool := decide (horas ≤ horasParaAvisarAlEmpleador)

/-- Art. 506: la suspensión no puede hacerse efectiva antes de tres días. -/
theorem suspension_solidaria_no_antes_de_tres_dias (d : Nat) (h : d < 3) :
    suspensionSolidariaEfectiva d = false := by
  simp only [suspensionSolidariaEfectiva, decide_eq_false_iff_not]
  omega

/-- Art. 507: "La huelga solidaria será calificada como ilícita, en los casos señalados en el inciso segundo del artículo 513 de este Código." -/
def huelgaSolidariaEsIlicita (actosViolentos perjuiciosDeConsideracion : Bool) : Bool :=
  actosViolentos || perjuiciosDeConsideracion

/-! ## Art. 513: huelga ilícita -/

/-- Art. 513, inciso segundo: "La huelga se considerará ilícita, sólo cuando los huelguistas ejecutaren actos violentos contra las personas o causaren perjuicios de consideración a las propiedades." -/
def huelgaEsIlicita (actosViolentos perjuiciosDeConsideracion : Bool) : Bool :=
  actosViolentos || perjuiciosDeConsideracion

/-- Art. 513, inciso primero: "Si la huelga fuere declarada ilícita, el empleador tendrá derecho para despedir a los huelguistas." Se exige que la declaración corresponda a los hechos del inciso segundo (I-221). -/
def empleadorPuedeDespedir (declaradaIlicita actosViolentos perjuiciosDeConsideracion : Bool) : Bool :=
  declaradaIlicita && huelgaEsIlicita actosViolentos perjuiciosDeConsideracion

/-- Sin violencia ni perjuicios de consideración, una declaración de ilicitud no
da derecho a despedir. -/
theorem sin_hechos_no_hay_despido (d : Bool) :
    empleadorPuedeDespedir d false false = false := by
  simp [empleadorPuedeDespedir, huelgaEsIlicita]

/-! ## Art. 514: instituciones y servicios de interés social -/

/-- Art. 514: "sólo podrán suspender las labores, veinte días después de declarada la huelga." -/
def diasParaSuspender : Nat := 20

/-- Art. 514: "El plazo de veinte días empezará a contarse a partir de la fecha de notificación al empleador, con la declaratoria de huelga." Se cuenta desde la notificación (I-95, I-223). -/
def suspensionPermitida (diasDesdeNotificacion : Nat) : Bool :=
  decide (diasParaSuspender ≤ diasDesdeNotificacion)

/-- Art. 514: con diecinueve días no se puede suspender las labores. -/
example : suspensionPermitida 19 = false := by decide

/-- Art. 514: con veinte días sí. -/
example : suspensionPermitida 20 = true := by decide

/-! ## Art. 515: servicios mínimos -/

/-- Art. 515: "Dentro de las cuarenta y ocho horas de recibida por el empleador la notificación a que alude el artículo anterior, las partes deberán convenir las modalidades de la prestación de servicios mínimos que deberán mantenerse mientras dure la huelga con la permanencia en el trabajo de un número de trabajadores no inferior al veinte por ciento del plantel" -/
def horasParaConvenirServiciosMinimos : Nat := 48

/-- Art. 515: el convenio sobre servicios mínimos llega dentro de cuarenta y ocho horas. -/
def convenioServiciosMinimosOportuno (horas : Nat) : Bool :=
  decide (horas ≤ horasParaConvenirServiciosMinimos)

/-- Art. 515: permanecen al menos el veinte por ciento del plantel. Se compara sin
redondear (I-224): con siete trabajadores hacen falta dos. -/
def serviciosMinimosCumplidos (plantel permanecen : Nat) : Bool :=
  alMenos 20 100 permanecen plantel

example : serviciosMinimosCumplidos 7 1 = false := by decide
example : serviciosMinimosCumplidos 7 2 = true := by decide
example : serviciosMinimosCumplidos 10 2 = true := by decide

/-! ## Arts. 501 y 516: sustitutos durante la huelga -/

/-- Art. 501: "Durante la huelga, el trabajo no podrá reanudarse por medio de trabajadores sustitutos." Art. 516: si no se cumple lo que mandan los dos artículos anteriores, la autoridad puede ordenar reiniciar actividades, "de ser necesario con personal sustituto." -/
def puedeUsarSustitutos (incumplenServicioMinimoOPlazos autoridadLoOrdena : Bool) : Bool :=
  incumplenServicioMinimoOPlazos && autoridadLoOrdena

/-- Art. 501: si los huelguistas cumplen, no hay sustitutos. -/
theorem huelga_cumplida_sin_sustitutos (o : Bool) : puedeUsarSustitutos false o = false := by
  simp [puedeUsarSustitutos]

/-- Art. 516: "Los trabajadores que se negaren a prestar sus servicios, no percibirán sus remuneraciones por los días no laborados". -/
def remuneracionPerdidaPorNegarse (diasNoLaborados : Nat) (remuneracionDiaria : Centavos) :
    Centavos :=
  diasNoLaborados * remuneracionDiaria

end LeyesEcuador.CodigoTrabajo
