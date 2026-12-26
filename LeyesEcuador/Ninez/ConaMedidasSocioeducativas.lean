import LeyesEcuador.Ninez.ConaJuzgamiento

/-!
# Medidas socioeducativas (Código de la Niñez y Adolescencia, Arts. 370 a 395)

Autor: Daniel Sánchez

Qué medidas hay (Arts. 378 y 379), cuánto duran según la pena del delito (Arts. 384 y 385), cuándo
se pasa a un régimen más abierto (Arts. 380 a 386), qué pasa si se incumplen (Art. 387) y cómo se
separa a las personas en los centros (Art. 393).

La tabla del Art. 385 es la restituida por la Sentencia 52-25-IN/25: el internamiento más largo es
de ocho años.

Las penas del COIP están en días (años de 365). Las medidas están en meses.
-/

namespace LeyesEcuador.Ninez

open COIP (anios meses)

/-! ## Arts. 378 y 379: clases de medidas -/

/-- Art. 378: "Las medidas socioeducativas no privativas de libertad que se pueden imponer son"
amonestación, reglas de conducta, orientación y apoyo, servicio a la comunidad y libertad asistida.
Art. 379: "Las medidas socioeducativas privativas de libertad son" internamiento domiciliario, de
fin de semana, con régimen semiabierto e institucional. -/
inductive MedidaSocioeducativa where
  | amonestacion
  | reglasDeConducta
  | orientacionYApoyo
  | servicioALaComunidad
  | libertadAsistida
  | internamientoDomiciliario
  | internamientoFinDeSemana
  | internamientoSemiabierto
  | internamientoInstitucional
  deriving Repr, DecidableEq

def MedidaSocioeducativa.privativa : MedidaSocioeducativa → Bool
  | .internamientoDomiciliario | .internamientoFinDeSemana | .internamientoSemiabierto
  | .internamientoInstitucional => true
  | _ => false

/-! ## Arts. 384 y 385: cuánto dura cada medida -/

/-- Los tres tramos del Art. 385, según la pena privativa de libertad del delito. -/
inductive TramoDePena where
  | hastaCincoAnios
  | hastaDiezAnios
  | masDeDiezAnios
  deriving Repr, DecidableEq

/-- Art. 385: numeral 1, "de más de un mes hasta cinco años"; numeral 2, "superior a cinco años y
hasta diez años"; numeral 3, "superior a diez años". `none` con pena de un mes o menos: el artículo
no la cubre. La pena es la máxima del tipo (I-1923). -/
def tramoDePena (penaMaximaDias : Nat) : Option TramoDePena :=
  if penaMaximaDias ≤ meses 1 then none
  else if penaMaximaDias ≤ anios 5 then some .hastaCincoAnios
  else if penaMaximaDias ≤ anios 10 then some .hastaDiezAnios
  else some .masDeDiezAnios

/-- Mínimo y máximo de cada medida, en meses. `none` si la medida no cabe en ese tramo o no tiene
duración, como la amonestación.

Art. 385, numeral 1: "Orientación y apoyo psico socio familiar de tres a seis meses"; "Libertad
asistida de tres meses a un año"; "Internamiento domiciliario de tres meses a un año";
"Internamiento de fin de semana de uno a seis meses"; "Internamiento con régimen semiabierto de tres
meses a un año". Las reglas de conducta y los servicios a la comunidad van de uno a seis meses.

Art. 385, numeral 2: "Internamiento domiciliario de seis meses a un año"; "Internamiento de fin de
semana de seis meses a un año"; "Internamiento con régimen semiabierto de seis meses a dos años";
"Internamiento institucional de uno a cuatro años".

Art. 385, numeral 3: "se aplicará la medida de amonestación e internamiento institucional de cuatro
a ocho años." -/
def duracionEnMeses : TramoDePena → MedidaSocioeducativa → Option (Nat × Nat)
  | .hastaCincoAnios, .reglasDeConducta => some (1, 6)
  | .hastaCincoAnios, .orientacionYApoyo => some (3, 6)
  | .hastaCincoAnios, .servicioALaComunidad => some (1, 6)
  | .hastaCincoAnios, .libertadAsistida => some (3, 12)
  | .hastaCincoAnios, .internamientoDomiciliario => some (3, 12)
  | .hastaCincoAnios, .internamientoFinDeSemana => some (1, 6)
  | .hastaCincoAnios, .internamientoSemiabierto => some (3, 12)
  | .hastaDiezAnios, .internamientoDomiciliario => some (6, 12)
  | .hastaDiezAnios, .internamientoFinDeSemana => some (6, 12)
  | .hastaDiezAnios, .internamientoSemiabierto => some (6, 24)
  | .hastaDiezAnios, .internamientoInstitucional => some (12, 48)
  | .masDeDiezAnios, .internamientoInstitucional => some (48, 96)
  | _, _ => none

/-- Una medida impuesta, con su duración en meses. -/
structure MedidaImpuesta where
  medida : MedidaSocioeducativa
  duracion : Nat
  deriving Repr, DecidableEq

def duracionValida (t : TramoDePena) (m : MedidaImpuesta) : Bool :=
  match duracionEnMeses t m.medida with
  | some (a, b) => decide (a ≤ m.duracion) && decide (m.duracion ≤ b)
  | none => false

/-- Art. 385: hasta cinco años de pena van la amonestación "y una o más de las siguientes medidas";
de cinco a diez, la amonestación "y una de las siguientes medidas"; sobre diez, la amonestación e
internamiento institucional. `otras` son las que acompañan a la amonestación. -/
def sentenciaValida (penaMaximaDias : Nat) (amonesta : Bool) (otras : List MedidaImpuesta) : Bool :=
  match tramoDePena penaMaximaDias with
  | none => false
  | some t => amonesta && otras.all (duracionValida t) &&
      match t with
      | .hastaCincoAnios => decide (1 ≤ otras.length)
      | _ => otras.length == 1

/-- Con una pena de siete años: un internamiento institucional de cuatro años cabe, uno de cinco no,
y dos medidas juntas tampoco. -/
example :
    sentenciaValida (anios 7) true [⟨.internamientoInstitucional, 48⟩] = true ∧
    sentenciaValida (anios 7) true [⟨.internamientoInstitucional, 60⟩] = false ∧
    sentenciaValida (anios 7) true [⟨.internamientoDomiciliario, 6⟩, ⟨.internamientoFinDeSemana, 6⟩] = false ∧
    sentenciaValida (anios 3) true [⟨.reglasDeConducta, 6⟩, ⟨.libertadAsistida, 12⟩] = true := by decide

/-- El internamiento institucional no cabe en delitos con pena de hasta cinco años. -/
theorem sin_internamiento_institucional_hasta_cinco_anios (d : Nat) :
    duracionValida .hastaCincoAnios ⟨.internamientoInstitucional, d⟩ = false := rfl

/-- Ninguna medida del Art. 385 dura más de ocho años, sea cual sea el delito. -/
theorem ninguna_medida_pasa_de_ocho_anios (t : TramoDePena) (m : MedidaImpuesta)
    (h : duracionValida t m = true) : m.duracion ≤ 96 := by
  obtain ⟨med, d⟩ := m
  cases t <;> cases med <;>
    simp only [duracionValida, duracionEnMeses, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h <;>
    simp only <;> omega

/-- Quien cometió el hecho antes de cumplir dieciocho y recibe la medida más larga puede terminarla
siendo una persona adulta: el Art. 388 dice que "al llegar a la mayoría de edad continuará con la
medida socioeducativa impuesta." Edad máxima al terminar, si la medida empezó con `edad` años. -/
def edadAlTerminar (edad mesesDeMedida : Nat) : Nat := edad + mesesDeMedida / 12

example : edadAlTerminar 17 96 = 25 := by decide

/-- Art. 385: tras la medida del numeral 3 puede haber "seguimiento y control de hasta dos años
posteriores al cumplimiento de la medida." Meses, según lo que determine la evaluación integral. -/
def seguimientoPosteriorValido (t : TramoDePena) (mesesDeSeguimiento : Nat) : Bool :=
  match t with
  | .masDeDiezAnios => decide (mesesDeSeguimiento ≤ 24)
  | _ => mesesDeSeguimiento == 0

/-- Las medidas que acompañan a la amonestación en una contravención. La amonestación se mira en
`sentenciaDeContravencionValida`.

Art. 384: "Imposición de reglas de conducta de uno a
tres meses", "Orientación y apoyo psico socio familiar de uno a tres meses" o "Servicios a la
comunidad de hasta cien horas". La cantidad va en meses, salvo el servicio a la comunidad, que va en
horas; cero horas no es una medida. -/
def medidaEnContravencionValida (m : MedidaSocioeducativa) (cantidad : Nat) : Bool :=
  match m with
  | .reglasDeConducta | .orientacionYApoyo => decide (1 ≤ cantidad) && decide (cantidad ≤ 3)
  | .servicioALaComunidad => decide (1 ≤ cantidad) && decide (cantidad ≤ 100)
  | _ => false

/-- Una contravención nunca lleva a una medida privativa de libertad. -/
theorem contravencion_sin_privacion_de_libertad (m : MedidaSocioeducativa) (c : Nat)
    (h : medidaEnContravencionValida m c = true) : m.privativa = false := by
  cases m <;> simp_all [medidaEnContravencionValida, MedidaSocioeducativa.privativa]

/-- Art. 384: "se aplicará la medida de amonestación al adolescente y llamado de atención a los padres
y una o más de las siguientes medidas". `otras` son las que acompañan a la amonestación, cada una con
su cantidad. -/
def sentenciaDeContravencionValida (amonesta llamaLaAtencionALosPadres : Bool)
    (otras : List (MedidaSocioeducativa × Nat)) : Bool :=
  amonesta && llamaLaAtencionALosPadres && decide (1 ≤ otras.length) &&
    otras.all (fun x => medidaEnContravencionValida x.1 x.2)

/-- La amonestación sola no basta, y tampoco se puede omitir. -/
example : sentenciaDeContravencionValida true true [(.reglasDeConducta, 2)] = true ∧
    sentenciaDeContravencionValida true true [(.reglasDeConducta, 3), (.servicioALaComunidad, 100)] = true ∧
    sentenciaDeContravencionValida true true [] = false ∧
    sentenciaDeContravencionValida false true [(.reglasDeConducta, 2)] = false := by decide

/-! ## Arts. 380 a 386: regímenes -/

inductive Regimen where
  | cerrado
  | semiabierto
  | abierto
  deriving Repr, DecidableEq

/-- Quién pide un cambio de régimen. -/
inductive SolicitanteDeRegimen where
  | adolescente
  | defensor
  | coordinadorDelCentro
  | otro
  deriving Repr, DecidableEq

/-- Art. 386: la solicitud la presenta "el adolescente infractor, su defensor público o privado o
por el Coordinador del Centro, si cumple el tiempo previsto para cada régimen de ejecución." Se
tramita en audiencia y con los informes del equipo técnico. Art. 380: "Un adolescente puede pasar de
un régimen a otro, por orden del juzgador". -/
def cambioDeRegimenProcede (s : SolicitanteDeRegimen) (cumpleElTiempo hayInformes huboAudiencia : Bool) : Bool :=
  decide (s ≠ .otro) && cumpleElTiempo && hayInformes && huboAudiencia

/-- Art. 382: "Si se cumpliere el sesenta por ciento de la medida socioeducativa impuesta, se podrá
modificar el internamiento institucional cerrado" por el semiabierto o el de fin de semana. Art.
383: "Para acceder a este régimen se requiere el cumplimiento del ochenta por ciento de la medida
socioeducativa." Y: "No podrán acceder a este régimen los adolescentes que se fugan de un Centro de
adolescentes infractores."

El juez decide con los informes del equipo técnico (Art. 386); aquí está solo el requisito de tiempo
y el de la fuga. -/
def puedePasarA (r : Regimen) (cumplido total : Nat) (seFugo : Bool) : Bool :=
  match r with
  | .cerrado => true
  | .semiabierto => decide (60 * total ≤ 100 * cumplido)
  | .abierto => decide (80 * total ≤ 100 * cumplido) && !seFugo

/-- En una medida de 48 meses: semiabierto desde el mes 29 (el 60 % son 28,8) y abierto desde el 39
(el 80 % son 38,4). -/
example : puedePasarA .semiabierto 28 48 false = false ∧ puedePasarA .semiabierto 29 48 false = true ∧
    puedePasarA .abierto 38 48 false = false ∧ puedePasarA .abierto 39 48 false = true ∧
    puedePasarA .abierto 48 48 true = false := by decide

/-- Quien llega al régimen abierto ya tenía el tiempo del semiabierto. -/
theorem abierto_implica_semiabierto (c t : Nat) (f : Bool) (h : puedePasarA .abierto c t f = true) :
    puedePasarA .semiabierto c t f = true := by
  simp only [puedePasarA, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-! ## Art. 387: incumplimiento -/

/-- Art. 387: si se incumplen reglas de conducta, orientación o servicio a la comunidad, "el
juzgador impondrá la medida de libertad asistida o internamiento domiciliario por el tiempo restante
de la medida inicial." Si se incumplen las de libertad asistida, internamiento domiciliario, de fin
de semana o semiabierto, "impondrá la medida socioeducativa inmediatamente superior por el tiempo
restante".

La inmediatamente superior es la que sigue en el orden de los Arts. 378 y 379 (I-1924). Hace falta
que el incumplimiento sea imputable al adolescente. -/
def medidasPorIncumplimiento (m : MedidaSocioeducativa) (imputable : Bool) : List MedidaSocioeducativa :=
  if !imputable then []
  else match m with
    | .amonestacion | .internamientoInstitucional => []
    | .reglasDeConducta | .orientacionYApoyo | .servicioALaComunidad =>
      [.libertadAsistida, .internamientoDomiciliario]
    | .libertadAsistida => [.internamientoDomiciliario]
    | .internamientoDomiciliario => [.internamientoFinDeSemana]
    | .internamientoFinDeSemana => [.internamientoSemiabierto]
    | .internamientoSemiabierto => [.internamientoInstitucional]

/-- Incumplir el semiabierto puede llevar al internamiento institucional incluso en delitos con pena
de hasta cinco años, donde el Art. 385 no permite imponerlo en la sentencia. -/
theorem incumplir_lleva_a_lo_que_la_sentencia_no_podia :
    medidasPorIncumplimiento .internamientoSemiabierto true = [.internamientoInstitucional] ∧
      ∀ d, duracionValida .hastaCincoAnios ⟨.internamientoInstitucional, d⟩ = false :=
  ⟨rfl, fun _ => rfl⟩

/-- Si el incumplimiento no es imputable al adolescente, la medida no cambia. -/
theorem incumplimiento_no_imputable (m : MedidaSocioeducativa) : medidasPorIncumplimiento m false = [] := rfl

/-! ## Arts. 389, 393 y 394: el centro -/

/-- Personas por quienes cabe una salida emergente. -/
inductive Familiar where
  | ascendientePrimerGrado
  | descendientePrimerGrado
  | conyugeOConviviente
  | hermano
  deriving Repr, DecidableEq

/-- Art. 389: hay salida emergente para atención médica especializada y para "Acudir al sepelio de
sus ascendientes o descendientes en primer grado, su cónyuge o pareja en unión de hecho". Los
hermanos no están en la lista. -/
def salidaPorSepelio : Familiar → Bool
  | .hermano => false
  | _ => true

/-- Subsecciones del Art. 393. -/
inductive Subseccion where
  | menoresDeQuince
  | quinceADieciocho
  | mayoresDeDieciocho
  | mayoresDeVeinticuatro
  deriving Repr, DecidableEq

/-- Art. 393: "Los adolescentes menores de quince años", "Los adolescentes entre quince y dieciocho
años de edad", "Los mayores de dieciocho años de edad y hasta veinticuatro años" y "Los mayores de
veinticuatro años de edad." Con años cumplidos, "mayores de dieciocho" empieza a los dieciocho
(I-1901) y "hasta veinticuatro" incluye todo ese año. -/
def subseccion (edad : Nat) : Subseccion :=
  if edad < 15 then .menoresDeQuince
  else if edad < 18 then .quinceADieciocho
  else if edad ≤ 24 then .mayoresDeDieciocho
  else .mayoresDeVeinticuatro

example : subseccion 14 = .menoresDeQuince ∧ subseccion 15 = .quinceADieciocho ∧
    subseccion 18 = .mayoresDeDieciocho ∧ subseccion 24 = .mayoresDeDieciocho ∧
    subseccion 25 = .mayoresDeVeinticuatro := by decide

/-- Adolescentes y personas adultas nunca comparten subsección. -/
theorem adultos_separados {a b : Nat} (ha : a < 18) (hb : 18 ≤ b) : subseccion a ≠ subseccion b := by
  have h1 : ¬ b < 15 := by omega
  have h2 : ¬ b < 18 := by omega
  simp only [subseccion, h1, h2, ha, ite_true, ite_false]
  split <;> split <;> simp

/-- Art. 394: "Un adolescente solo ingresará al Centro de adolescentes infractores con orden de
autoridad competente o por haber sido detenido en delito flagrante." -/
def puedeIngresarAlCentro (ordenDeAutoridad detenidoEnFlagrancia : Bool) : Bool :=
  ordenDeAutoridad || detenidoEnFlagrancia

end LeyesEcuador.Ninez
