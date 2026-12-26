import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.COOTAD.SesionesGAD
import LeyesEcuador.Constitucion.Participacion
import LeyesEcuador.LOGJCC.Incumplimiento

/-!
# Acción ciudadana, audiencias públicas, cabildos y silla vacía (Ley Orgánica de Participación Ciudadana, Arts. 44, 74 a 77 y 74.1)

Autor: Daniel Sánchez

Cuánto tiene la autoridad para responder un pedido de audiencia y qué pasa si calla, cuándo debe
pronunciarse y ejecutar lo acordado, cada cuánto hay cabildo popular, y cuándo vota la silla vacía.
Casi todo viene de la reforma de 2024 (R.O.-4S. 584, 21-VI-2024). La convocatoria de 72 horas se
compara con las 24 horas que el COOTAD (Art. 319) permite para la sesión extraordinaria.
-/

namespace LeyesEcuador.ParticipacionCiudadana

open LeyesEcuador.Constitucion

/-! ## Art. 44: actos contrarios a los derechos de participación -/

/-- Art. 44: "Todo acto del poder público que viole los derechos de participación ciudadana y control
social carecerá de valor jurídico, salvo que se convalide el acto a través de la reparación del
derecho conculcado." -/
def actoValido (violaDerechosDeParticipacion derechoReparado : Bool) : Bool :=
  !violaDerechosDeParticipacion || derechoReparado

/-! ## Arts. 74 y 74.1: pedido de audiencia -/

/-- Para qué se puede pedir una audiencia pública. -/
inductive FinDeLaAudiencia where
  | solicitarInformacion
  | presentarPropuestasOQuejas
  | debatirProblemasColectivos
  | otro
  deriving Repr, DecidableEq

/-- Art. 74: la audiencia se pide a fin de "Solicitar información sobre los actos y decisiones de la
gestión pública", "Presentar propuestas o quejas sobre asuntos públicos" y "Debatir problemas que
afecten a los intereses colectivos". Art. 74: la piden la ciudadanía o las organizaciones "en temas
concernientes a la circunscripción político administrativa a la que pertenezcan". -/
def debeAtenderseLaAudiencia (fin : FinDeLaAudiencia) (temaDeSuCircunscripcion : Bool) : Bool :=
  fin != .otro && temaDeSuCircunscripcion

/-- Art. 74.1: la petición "deberá ser respondida en el término máximo de treinta días contados
desde el ingreso de la solicitud". -/
def respuestaATiempo (cal : COGEP.Calendario) (ingreso respuesta : Nat) : Bool :=
  COGEP.enTermino cal 30 ingreso respuesta

/-- La respuesta dada el mismo día del ingreso está a tiempo. -/
example : respuestaATiempo (COGEP.semanaHabil []) 0 0 = true := by decide

/-- Art. 74.1: "La falta de respuesta a la petición de audiencia pública, en el término previsto;
configurará la acción prevista en el artículo 52 de la Ley Orgánica de Garantías Jurisdiccionales y
Control Constitucional." Art. 74.1: además, la ciudadanía podrá pedir al Consejo de Participación
Ciudadana "que convoque a la audiencia por falta de atención de la autoridad". Los días son
hábiles desde el ingreso; `respuesta` es el de la respuesta, si la hubo. La que llega después del día
30 no deshace el silencio. El silencio abre las dos vías a la vez. -/
def silencioConfigurado (respuesta : Option Nat) (habilesDesdeElIngreso : Nat) : Bool :=
  !respuesta.any (fun d => decide (d ≤ 30)) && decide (30 < habilesDesdeElIngreso)

/-- Contestar el día hábil 30 evita la acción; contestar el 45, no. -/
example : silencioConfigurado (some 30) 60 = false ∧ silencioConfigurado (some 45) 60 = true := by
  decide

/-- La acción por incumplimiento común pide un reclamo previo y cuarenta días sin respuesta
(LOGJCC, Art. 54). El Art. 74.1 da por configurada la acción con el solo silencio de treinta días
(I-2718): el día 31 ya procede aquí, y por la regla común todavía no, ni con reclamo. -/
theorem silencio_antes_que_el_reclamo_comun (hayReclamo : Bool) :
    silencioConfigurado none 31 = true ∧
      LOGJCC.incumplimientoConfigurado hayReclamo false 31 = false := by
  cases hayReclamo <;> decide

/-! ## Art. 75: después de la audiencia -/

/-- Art. 75: la autoridad deberá "el mismo día de la audiencia o hasta dentro del término de diez
días hábiles de haberse celebrado dicha audiencia, pronunciarse por escrito y de forma motivada". -/
def pronunciamientoValido (cal : COGEP.Calendario) (audiencia pronunciamiento : Nat)
    (porEscrito motivado : Bool) : Bool :=
  COGEP.enTermino cal 10 audiencia pronunciamiento && porEscrito && motivado

/-- Con el día 0 en lunes y sin feriados, diez días hábiles después de un lunes es el lunes de dos
semanas más tarde. -/
example : pronunciamientoValido (COGEP.semanaHabil []) 0 14 true true = true := by decide
example : pronunciamientoValido (COGEP.semanaHabil []) 0 15 true true = false := by decide
example : pronunciamientoValido (COGEP.semanaHabil []) 0 0 true true = true := by decide

/-- Art. 75: si acogió la propuesta o queja, o aceptó acuerdos, "deberá ejecutar dichas acciones
aceptadas en el plazo máximo de seis meses". Sin nada acogido, no hay qué ejecutar. -/
def ejecucionATiempo (acogio : Bool) (mesesHastaEjecutar : Nat) : Bool :=
  !acogio || mesesHastaEjecutar ≤ 6

example : ejecucionATiempo true 7 = false := by decide

/-! ## Art. 76: cabildo popular -/

/-- Art. 76: "Cada Gobierno Autónomo Descentralizado cantonal realizará una sesión de cabildo popular
por lo menos una vez al año." -/
def cabildosCumplidos (cabildosPorAnio : List Nat) : Bool := cabildosPorAnio.all (1 ≤ ·)

example : cabildosCumplidos [2, 0, 1] = false := by decide

/-- Art. 76: "La convocatoria debe señalar: objeto, procedimiento, forma, fecha, hora y lugar del
cabildo popular." -/
def convocatoriaDeCabildoCompleta (objeto procedimiento forma fecha hora lugar : Bool) : Bool :=
  objeto && procedimiento && forma && fecha && hora && lugar

/-- Art. 76: la ciudadanía "tendrá, únicamente, carácter consultivo". Lo que vota el cabildo no
decide: la decisión del concejo es la que era. -/
def decisionTrasElCabildo (decisionDelConcejo _votoDelCabildo : Bool) : Bool := decisionDelConcejo

theorem cabildo_no_obliga (d a b : Bool) : decisionTrasElCabildo d a = decisionTrasElCabildo d b :=
  rfl

/-! ## Art. 77: silla vacía -/

/-- Art. 77: la silla "será ocupada por uno o varios representantes de la ciudadanía, en función de
cada uno de los temas que se vayan a tratar, quienes, con el propósito de participar en el debate y
en la toma de decisiones, intervendrán con voz y con voto". Art. 77: "En caso de que distintas
personas intervengan y tengan posturas diferentes, se establecerá un mecanismo para consensuar su
voto. De no lograrse el consenso en el tiempo determinado durante la sesión, participarán con voz,
pero sin voto."

`posturas` tiene la de cada ocupante (`true`, a favor) y `consenso`, el voto acordado si lo hubo. El
resultado es el voto de la silla, uno solo (I-2719), o `none` si no vota. -/
def votoDeLaSilla (posturas : List Bool) (consenso : Option Bool) : Option Bool :=
  match posturas with
  | [] => none
  | p :: resto => if resto.all (· == p) then some p else consenso

example : votoDeLaSilla [true, true, true] none = some true := by decide
example : votoDeLaSilla [true, false] none = none := by decide
example : votoDeLaSilla [true, false] (some false) = some false := by decide

/-- Una sola persona en la silla siempre vota, y vota lo que piensa. -/
theorem una_persona_siempre_vota (p : Bool) (c : Option Bool) : votoDeLaSilla [p] c = some p := rfl

/-- Por más personas que la ocupen, la silla suma a lo sumo un voto a los integrantes: es el conteo
del Art. 101 de la Constitución (I-55), que habla de una sola persona. -/
theorem la_silla_suma_a_lo_sumo_uno (integrantes : Nat) (ps : List Bool) (c : Option Bool) :
    votantesConSillaVacia integrantes (votoDeLaSilla ps c).isSome ≤ integrantes + 1 := by
  simp only [votantesConSillaVacia]
  split <;> omega

/-- La falta de consenso decide votaciones. En un concejo de 11, con 6 votos a favor y la silla en
desacuerdo interno, hay mayoría absoluta de 11; si la silla vota en contra, 6 de 12 no alcanzan. -/
theorem el_desacuerdo_de_la_silla_pesa :
    mayoriaAbsoluta 6 (votantesConSillaVacia 11 (votoDeLaSilla [true, false] none).isSome) = true ∧
      mayoriaAbsoluta 6 (votantesConSillaVacia 11 (votoDeLaSilla [false, false] none).isSome)
        = false := by decide

/-- Art. 77: "Las convocatorias a las sesiones se realizarán públicamente al menos con setenta y dos
horas de anticipación en medios de difusión". Art. 77: la convocatoria "obligatoriamente deberá
incluir los puntos de orden del día, las propuestas de ordenanzas y en general todos los documentos
de acompañamiento necesarios". El artículo no distingue la sesión extraordinaria (I-2720). -/
def convocatoriaPublicaConforme (horasDeAnticipacion : Nat)
    (ordenDelDia propuestasDeOrdenanza documentos : Bool) : Bool :=
  72 ≤ horasDeAnticipacion && ordenDelDia && propuestasDeOrdenanza && documentos

/-- Para la sesión ordinaria, la anticipación es la del Art. 318 del COOTAD. -/
theorem ordinaria_como_el_cootad (h : Nat) :
    convocatoriaPublicaConforme h true true true = COOTAD.convocatoriaATiempo false h := by
  simp [convocatoriaPublicaConforme, COOTAD.convocatoriaATiempo]

/-- El choque: una sesión extraordinaria convocada con entre 24 y 71 horas cumple el Art. 319 del
COOTAD y no cumple el Art. 77 de esta ley. -/
theorem extraordinaria_choca_con_el_cootad (h : Nat) :
    COOTAD.convocatoriaATiempo true h = true ∧ convocatoriaPublicaConforme h true true true = false
      ↔ 24 ≤ h ∧ h < 72 := by
  simp only [COOTAD.convocatoriaATiempo, convocatoriaPublicaConforme, ite_true, Bool.and_true,
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Art. 77: "La inobservancia de lo dispuesto en este artículo por parte de las autoridades, cuando
el solicitante hubiere cumplido todos los requisitos de ley, provocará la nulidad de la sesión y de
lo resuelto en ella". -/
def sesionNula (autoridadInobserva solicitanteCumplio : Bool) : Bool :=
  autoridadInobserva && solicitanteCumplio

/-- Sin alguien que haya pedido la silla cumpliendo los requisitos, la falta no anula la sesión por
este artículo. -/
theorem sin_solicitante_no_hay_nulidad (i : Bool) : sesionNula i false = false := by
  cases i <;> rfl

/-- Dónde se ocupa la silla vacía. -/
inductive OrganoConSilla where
  | gobiernoAutonomo
  | asambleaNacional
  deriving Repr, DecidableEq

/-- Art. 77: en las comisiones y el Pleno de la Asamblea Nacional los ciudadanos participan "en sus
sesiones, con voz y sin voto". En los gobiernos autónomos, con voz y con el voto de la silla. -/
def sillaVota (o : OrganoConSilla) (posturas : List Bool) (consenso : Option Bool) : Option Bool :=
  match o with
  | .gobiernoAutonomo => votoDeLaSilla posturas consenso
  | .asambleaNacional => none

/-- Art. 77: "El derecho a la silla vacía se ejercerá sin necesidad de que exista normativa adicional
a la presente Ley." Que falte la ordenanza no impide ocuparla; una ordenanza que restrinja lo que
dan la Constitución y la ley tampoco. -/
def puedeOcuparLaSilla (cumpleRequisitosDeLey _hayOrdenanza _laOrdenanzaRestringe : Bool) : Bool :=
  cumpleRequisitosDeLey

theorem sin_ordenanza_tambien (o r : Bool) : puedeOcuparLaSilla true o r = true := rfl

end LeyesEcuador.ParticipacionCiudadana
