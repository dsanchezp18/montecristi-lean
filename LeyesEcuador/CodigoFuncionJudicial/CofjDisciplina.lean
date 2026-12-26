import LeyesEcuador.CodigoFuncionJudicial.CofjPrincipios
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Constitucion.Garantias
import LeyesEcuador.LOSEP.RegimenDisciplinario

/-!
# Faltas, sanciones y prescripción (Código Orgánico de la Función Judicial, Arts. 105, 106, 107, 108, 109, 110, 111, 112, 112.1, 117, 118 y 119)

Autor: Daniel Sánchez

El régimen disciplinario tiene tres clases de falta y cuatro sanciones. Este módulo escribe qué
sanción cabe en cada clase, cómo la reincidencia sube de clase, cuándo prescribe la acción y cuándo
el sumario se queda sin tiempo.

Hay un choque dentro del propio Código: no comparecer a una audiencia es falta grave en el Art. 108 y
gravísima en el Art. 109, con las mismas palabras (I-2514). La Ley de Integridad Pública había quitado
el numeral del Art. 108 y la sentencia 52-25-IN/25 anuló esa ley. La copia consolidada repone el texto anterior de los
dos artículos y aquí se sigue (I-2540).
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha)

/-! ## Arts. 105, 107, 108 y 109: tres faltas y cuatro sanciones -/

/-- Clases de falta. -/
inductive Falta where
  | leve
  | grave
  | gravisima
  deriving Repr, DecidableEq

/-- Art. 105: las sanciones disciplinarias. -/
inductive Sancion where
  | amonestacionEscrita
  | pecuniaria
  | suspension
  | destitucion
  deriving Repr, DecidableEq

/-- Orden de severidad, el mismo en que las enumera el Art. 105. -/
def severidad : Sancion → Nat
  | .amonestacionEscrita => 1
  | .pecuniaria => 2
  | .suspension => 3
  | .destitucion => 4

/-- Art. 107: "Son infracciones leves sancionadas con amonestación escrita o pecuniaria". Art. 108: a la
grave le toca "la sanción de suspensión del cargo, sin goce de remuneración, por el plazo de hasta
treinta días". Art. 109: a la gravísima "se le impondrá sanción de destitución". Art. 110: en las faltas
del numeral 7 del Art. 109 el Consejo "podrá imponer, si es del caso, hasta la sanción de destitución", y
cabe una menor. -/
def sancionAdmisible (esElNumeral7 : Bool) : Falta → Sancion → Bool
  | .leve, .amonestacionEscrita => true
  | .leve, .pecuniaria => true
  | .grave, .suspension => true
  | .gravisima, .destitucion => true
  | .gravisima, _ => esElNumeral7
  | _, _ => false

/-- Fuera del numeral 7 del Art. 109, cada sanción corresponde a una sola clase de falta: por la sanción
se sabe la clase. -/
theorem la_sancion_dice_la_falta (f g : Falta) (s : Sancion) (hf : sancionAdmisible false f s = true)
    (hg : sancionAdmisible false g s = true) : f = g := by
  cases f <;> cases g <;> cases s <;> simp_all [sancionAdmisible]

/-- A diferencia de la LOSEP, donde una falta grave puede costar el puesto, aquí la falta grave solo
suspende. -/
theorem grave_no_destituye :
    sancionAdmisible false .grave .destitucion = false ∧
      LOSEP.sancionAdmisible .grave .destitucion true = true := by decide

/-- Art. 105: la multa no puede exceder "del diez por ciento de su remuneración mensual", y la
suspensión va "por un plazo que no exceda de treinta días". -/
def cuantiaValida (remuneracion : Centavos) (multa diasDeSuspension : Nat) : Sancion → Bool
  | .pecuniaria => decide (multa ≤ porcentaje 10 remuneracion)
  | .suspension => decide (diasDeSuspension ≤ 30)
  | _ => true

/-- El tope de la multa es el del Art. 43 de la LOSEP. -/
theorem multa_como_losep (r : Centavos) (m d : Nat) :
    cuantiaValida r m d .pecuniaria = LOSEP.multaValida m r := rfl

/-! ## La reincidencia -/

/-- Una falta sancionada: cuándo se cometió y cuándo se impuso la sanción. -/
structure FaltaSancionada where
  comision : Fecha
  sancion : Fecha
  deriving Repr, DecidableEq

/-- Art. 107: "Se entenderá por triple reiteración cuando las servidoras o los servidores judiciales
cometan este tipo de faltas por tres ocasiones en el periodo de un año y siempre que las respectivas
sanciones sean impuestas dentro de un período similar contado desde la imposición de la primera
sanción." Las tres vienen en orden de comisión y de sanción. -/
def tripleReiteracion (a _b c : FaltaSancionada) : Bool :=
  dentroDeAnios a.comision 1 c.comision && dentroDeAnios a.sancion 1 c.sancion

/-- No basta cometer tres faltas en un año: si la tercera sanción llega más de un año después de la
primera, no hay reiteración. -/
example : tripleReiteracion ⟨⟨2025, 1, 10⟩, ⟨2025, 2, 1⟩⟩ ⟨⟨2025, 6, 1⟩, ⟨2025, 7, 1⟩⟩
      ⟨⟨2025, 12, 20⟩, ⟨2026, 2, 1⟩⟩ = true ∧
    tripleReiteracion ⟨⟨2025, 1, 10⟩, ⟨2025, 2, 1⟩⟩ ⟨⟨2025, 6, 1⟩, ⟨2025, 7, 1⟩⟩
      ⟨⟨2025, 12, 20⟩, ⟨2026, 2, 2⟩⟩ = false := by decide

/-- Art. 107: "La triple reiteración de faltas leves será considerada como falta grave". Art. 108: "La
triple reiteración de faltas graves cometidas y sancionadas en un período de un año," es gravísima y
puede costar el cargo. La suspensión por reiterar faltas leves va "por el término de hasta treinta
días" (Art. 107), que se topa en los treinta días de plazo del Art. 105 (I-2513). -/
def claseTrasReiteracion (f : Falta) (reiterada : Bool) : Falta :=
  match f, reiterada with
  | .leve, true => .grave
  | .grave, true => .gravisima
  | f, _ => f

/-- La reiteración sube un peldaño, no dos: tres faltas leves nunca destituyen por esta vía. -/
theorem tres_leves_no_destituyen (r : Bool) :
    sancionAdmisible false (claseTrasReiteracion .leve r) .destitucion = false := by cases r <;> rfl

/-- Art. 109, numeral 3: es gravísima "Haber sido sancionado disciplinariamente con sanción pecuniaria
por más de tres veces en el lapso de un año". -/
def destituyePorMultas (multasEnUnAnio : Nat) : Bool := decide (3 < multasEnUnAnio)

/-- La cuarta multa del año destituye, aunque las cuatro sean por faltas leves; la tercera no. -/
theorem la_cuarta_multa_destituye :
    destituyePorMultas 3 = false ∧ destituyePorMultas 4 = true := by decide

/-- Art. 107, numeral 1: es leve incurrir "en un mismo mes, en tres o más faltas injustificadas de
puntualidad o atrasos al trabajo o tres o más abandonos de la oficina en horario de trabajo".

Art. 109, numeral 2: es gravísimo "Abandonar el trabajo por más de tres días laborables consecutivos o
por más de cinco no consecutivos injustificados en un mismo mes". -/
def clasePorInasistencia (atrasosEnElMes abandonosDeOficinaEnElMes diasSeguidos diasSueltosEnElMes : Nat) :
    Option Falta :=
  if 3 < diasSeguidos ∨ 5 < diasSueltosEnElMes then some .gravisima
  else if 3 ≤ atrasosEnElMes ∨ 3 ≤ abandonosDeOficinaEnElMes then some .leve
  else none

/-- Tres días seguidos de abandono no están en ninguno de los dos numerales; cuatro destituyen. -/
theorem tres_dias_quedan_en_medio :
    clasePorInasistencia 0 0 3 0 = none ∧ clasePorInasistencia 0 0 4 0 = some .gravisima ∧
      clasePorInasistencia 0 0 0 5 = none ∧ clasePorInasistencia 0 0 0 6 = some .gravisima := by decide

/-! ## No comparecer a una audiencia -/

/-- Art. 108, numeral 11: es grave "No comparecer a una audiencia, excepto por caso fortuito o fuerza
mayor." La enfermedad se justifica con certificado validado por el IESS "en el término de tres días
subsiguientes." -/
def ausenciaEsGrave (casoFortuitoOFuerzaMayor : Bool) : Option Falta :=
  if casoFortuitoOFuerzaMayor then none else some .grave

/-- Art. 109, numeral 17: es gravísimo "No comparecer a una audiencia, excepto por caso fortuito o
fuerza mayor." -/
def ausenciaEsGravisima (casoFortuitoOFuerzaMayor : Bool) : Option Falta :=
  if casoFortuitoOFuerzaMayor then none else some .gravisima

/-- Los dos numerales describen el mismo hecho y le dan dos sanciones: hasta treinta días de suspensión
o la destitución. -/
theorem misma_ausencia_dos_sanciones :
    (ausenciaEsGrave false).map (sancionAdmisible false · .suspension) = some true ∧
      (ausenciaEsGravisima false).map (sancionAdmisible false · .destitucion) = some true ∧
      ausenciaEsGrave false ≠ ausenciaEsGravisima false := by decide

/-- La sanción que queda: el Art. 76, numeral 5, de la Constitución manda aplicar la menos rigurosa
cuando dos leyes de la misma materia sancionan distinto un mismo hecho. Aquí la comparación es entre
los Arts. 108 y 109 del mismo Código (I-2514). -/
def severidadPorNoComparecer : Nat :=
  Constitucion.sancionAplicable (severidad .suspension) (severidad .destitucion)

theorem no_comparecer_suspende : severidadPorNoComparecer = severidad .suspension := rfl

/-- Retrasos en causas de niñas, niños y adolescentes. Art. 107, numeral 15, agregado el 14 de agosto
de 2026: es leve "Incumplir injustificadamente los plazos o términos establecidos en la ley para la
tramitación de los procesos de medidas judiciales de protección, privación de patria potestad,
declaratoria de adoptabilidad y juicio de adopción". -/
def retrasoEnAdopcionEsLeve (procesoDeLaLista injustificado : Bool) : Option Falta :=
  if procesoDeLaLista && injustificado then some .leve else none

/-! ## Arts. 110 a 112.1 y 117: cómo se impone -/

/-- Art. 111: exime de responsabilidad el "Caso fortuito o fuerza mayor" y la "Actuación en legítima
defensa en los casos de agresión." -/
def eximido (casoFortuitoOFuerzaMayor legitimaDefensaAnteAgresion : Bool) : Bool :=
  casoFortuitoOFuerzaMayor || legitimaDefensaAnteAgresion

/-- Peso de cada clase de falta. -/
def gravedadDeFalta : Falta → Nat
  | .leve => 1
  | .grave => 2
  | .gravisima => 3

/-- Art. 112: "En caso de concurrencia de faltas se impondrá la sanción por la falta más grave. De ser
todas de igual gravedad se impondrá el máximo de la sanción." Art. 117: "Ninguna resolución podrá
contener más de una sanción por cada servidora o servidor." Devuelve la gravedad que se sanciona y si
la sanción va al máximo. -/
def sancionPorConcurrencia (faltas : List Falta) : Nat × Bool :=
  let pesos := faltas.map gravedadDeFalta
  let mayor := pesos.foldr max 0
  (mayor, decide (2 ≤ faltas.length) && pesos.all (· == mayor))

/-- Cometer además una falta leve no agrava una grave; cometer dos graves sí lleva al máximo. -/
example : sancionPorConcurrencia [.grave, .leve] = (2, false) ∧
    sancionPorConcurrencia [.grave, .grave] = (2, true) := by decide

/-- Ninguna de las faltas que concurren pesa más que la sancionada. -/
theorem concurrencia_toma_la_mayor (l : List Falta) (f : Falta) (h : f ∈ l) :
    gravedadDeFalta f ≤ (sancionPorConcurrencia l).1 := by
  simp only [sancionPorConcurrencia]
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- Art. 110: la gravedad se califica por la naturaleza de la falta, la participación, la reiteración y
el daño, pero "Se exceptúan los casos en que la ley ya realiza la calificación". En el numeral 7 del
Art. 109 el Consejo "podrá imponer, si es del caso, hasta la sanción de destitución." La destitución
ahí es un techo, no una sanción fija. -/
def destitucionObligatoria (esElNumeral7 : Bool) : Bool := !esElNumeral7

/-- La destitución es obligatoria justo cuando a la falta gravísima no le cabe una suspensión. -/
theorem obligatoria_si_no_cabe_otra (n : Bool) :
    destitucionObligatoria n = !sancionAdmisible n .gravisima .suspension := by cases n <;> rfl

/-- Art. 112.1: "Las sanciones disciplinarias regirán a partir de la notificación de la resolución". Una
destitución en firme "dará por concluido el plazo de suspensión que esté vigente, incluso si tiene el
carácter de medida preventiva". Días de suspensión que se alcanzan a cumplir. -/
def suspensionCumplida (diasDeSuspension : Nat) (destitucionEnFirmeEnElDia : Option Nat) : Nat :=
  match destitucionEnFirmeEnElDia with
  | none => diasDeSuspension
  | some d => min diasDeSuspension d

/-! ## Art. 106: la prescripción -/

/-- Art. 106: la acción prescribe "Por infracciones susceptibles de sanción pecuniaria o de amonestación
en el plazo de treinta días"; "Por infracciones susceptibles de sanción de suspensión de funciones sin
goce de remuneración en el plazo de sesenta días"; y "Por las infracciones susceptibles de destitución,
en el plazo de un año, salvo las que estuvieren vinculadas con un delito que prescribirán en cinco
años". En días, con años de 365 (I-2501). -/
def diasDePrescripcion (f : Falta) (vinculadaADelito : Bool) : Nat :=
  match f with
  | .leve => 30
  | .grave => 60
  | .gravisima => if vinculadaADelito then 5 * 365 else 365

/-- Quién mueve la acción. -/
inductive Origen where
  | denuncia
  | deOficio
  deriving Repr, DecidableEq

/-- Art. 106: los plazos se cuentan "en el caso de queja o denuncia desde que se cometió la infracción; y
en el caso de acciones de oficio, desde la fecha que tuvo conocimiento la autoridad sancionadora." Para
el numeral 7 del Art. 109, si hay denuncia, "se entenderá que se cometió la infracción desde la fecha de
notificación de la declaratoria jurisdiccional previa que la califica." Los días se numeran. -/
def inicioDeLaPrescripcion (o : Origen) (infraccion conocimiento : Nat)
    (declaratoriaNotificada : Option Nat) : Nat :=
  match o, declaratoriaNotificada with
  | .denuncia, some d => d
  | .denuncia, none => infraccion
  | .deOficio, _ => conocimiento

/-- El sumario empezó antes de que la acción prescribiera. -/
def iniciadoATiempo (f : Falta) (delito : Bool) (inicioDelPlazo inicioDelSumario : Nat) : Bool :=
  decide (inicioDelSumario - inicioDelPlazo ≤ diasDePrescripcion f delito)

/-- Art. 106: "La iniciación del proceso disciplinario interrumpe la prescripción hasta por un año.
Vencido este plazo, la acción disciplinaria prescribe definitivamente." -/
def sancionOportuna (f : Falta) (delito : Bool) (inicioDelPlazo inicioDelSumario resolucion : Nat) :
    Bool :=
  iniciadoATiempo f delito inicioDelPlazo inicioDelSumario &&
    decide (resolucion - inicioDelSumario ≤ 365)

/-- Por una falta leve, la sanción nunca llega más de 395 días después de empezar el plazo. -/
theorem leve_a_lo_sumo_395_dias (p s r : Nat) (hs : p ≤ s)
    (h : sancionOportuna .leve false p s r = true) : r ≤ p + 395 := by
  simp only [sancionOportuna, iniciadoATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  have h30 : diasDePrescripcion .leve false = 30 := rfl
  omega

/-- La misma falta leve denunciada el día 31 ya prescribió, pero la autoridad que se entera ese día
todavía puede actuar de oficio: el plazo corre desde que la conoce. -/
theorem de_oficio_llega_donde_la_denuncia_no :
    iniciadoATiempo .leve false (inicioDeLaPrescripcion .denuncia 0 31 none) 31 = false ∧
      iniciadoATiempo .leve false (inicioDeLaPrescripcion .deOficio 0 31 none) 31 = true := by decide

/-- Frente a la LOSEP, que da noventa días para cualquier sanción, el Código da menos para las leves y
graves, y más para las gravísimas. Se comparan los números; la LOSEP cuenta días hábiles y el Código,
días de calendario. -/
theorem prescripcion_frente_a_losep :
    LOSEP.accionDisciplinariaPrescrita (diasDePrescripcion .grave false) = false ∧
      LOSEP.accionDisciplinariaPrescrita (diasDePrescripcion .gravisima false) = true := by decide

/-! ## Arts. 118 y 119: la denuncia maliciosa y la apelación -/

/-- Art. 118: si se ratifica la inocencia "y se califica la denuncia como maliciosa o temeraria, se
impondrá a la abogada o al abogado patrocinador, de acuerdo con la gravedad, una multa de uno a tres
salarios básicos unificados." `sbu` es el salario básico, en centavos. -/
def multaAlAbogadoValida (inocenciaRatificada maliciosaOTemeraria : Bool) (sbu multa : Nat) : Bool :=
  if inocenciaRatificada && maliciosaOTemeraria then decide (sbu ≤ multa ∧ multa ≤ 3 * sbu)
  else decide (multa = 0)

/-- Con el salario básico de 2026 (482 dólares), la multa va de 482 a 1446 dólares. -/
example : multaAlAbogadoValida true true (usd 482) (usd 1446) = true ∧
    multaAlAbogadoValida true true (usd 482) (usd 1447) = false ∧
    multaAlAbogadoValida false true (usd 482) (usd 482) = false := by decide

/-- Quién dictó la decisión disciplinaria. -/
inductive AutoridadSancionadora where
  | directorProvincial
  | plenoDelConsejo
  deriving Repr, DecidableEq

/-- Art. 119: "Las decisiones del Pleno del Consejo de la Judicatura en los sumarios disciplinarios no
serán susceptibles de recurso alguno en la vía administrativa. Las decisiones del director provincial,
serán apelables, dentro del término de tres días desde la notificación, para ante el Pleno". Art. 113: si
hubo denuncia, "la o el denunciante no podrá apelar en vía administrativa la decisión que tome la
autoridad correspondiente." -/
def apelacionAdmisible (cal : COGEP.Calendario) (a : AutoridadSancionadora) (apelaElDenunciante : Bool)
    (notificacion apelacion : Nat) : Bool :=
  a == .directorProvincial && !apelaElDenunciante && COGEP.enTermino cal 3 notificacion apelacion

/-- Notificada un viernes (día 4), la apelación vence el miércoles (día 9). -/
example : apelacionAdmisible (COGEP.semanaHabil []) .directorProvincial false 4 9 = true ∧
    apelacionAdmisible (COGEP.semanaHabil []) .directorProvincial false 4 10 = false := by decide

theorem pleno_sin_apelacion (cal : COGEP.Calendario) (d : Bool) (n a : Nat) :
    apelacionAdmisible cal .plenoDelConsejo d n a = false := rfl

end LeyesEcuador.CodigoFuncionJudicial
