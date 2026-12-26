import LeyesEcuador.Basico

/-!
# Términos y plazos (COGEP, Arts. 64, 65, 73 a 78, 82, 83 y 93)

Autor: Daniel Sánchez

El COGEP distingue el término, que corre en días hábiles (Arts. 73 y 78), del plazo, que corre en
días o meses de calendario. Este módulo da las dos cuentas y los términos generales del Libro II:
cuándo empieza y vence un término, el término para proveer, la suspensión de términos y de
audiencias, la notificación en veinticuatro horas y la decisión oral y escrita.

Los días se numeran desde un lunes, que es el día 0. Qué días son feriados lo dice un decreto, no
el Código: el calendario los recibe como dato (I-601). Los plazos de meses se cuentan con la regla
del Art. 33 del Código Civil (I-604).
-/

namespace LeyesEcuador.COGEP

/-! ## Días hábiles -/

/-- Un calendario dice qué días son hábiles. El día 0 es un lunes (I-601). -/
abbrev Calendario := Nat → Bool

/-- Art. 78: "No correrán los términos en los días sábados, domingos y feriados." Los feriados y
los días trasladados por decreto ejecutivo son dato (I-601). -/
def semanaHabil (feriados : List Nat) : Calendario :=
  fun d => decide (d % 7 < 5) && !feriados.contains d

/-- Días hábiles en los `n` días que siguen al día `desde` (sin contar el día `desde`). -/
def habilesTranscurridos (cal : Calendario) (desde : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => habilesTranscurridos cal desde n + (if cal (desde + n + 1) then 1 else 0)

/-- Nunca hay más días hábiles que días de calendario. -/
theorem habiles_le (cal : Calendario) (desde n : Nat) :
    habilesTranscurridos cal desde n ≤ n := by
  induction n with
  | zero => simp [habilesTranscurridos]
  | succ n ih =>
    simp only [habilesTranscurridos]
    split <;> omega

/-- Con más días de calendario no hay menos días hábiles. -/
theorem habiles_mono (cal : Calendario) (desde : Nat) {m n : Nat} (h : m ≤ n) :
    habilesTranscurridos cal desde m ≤ habilesTranscurridos cal desde n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [habilesTranscurridos]
    split <;> omega

/-- Si todo día hábil de un calendario lo es también en otro, el primero no tiene más días
hábiles. -/
theorem habiles_de_menos (c₁ c₂ : Calendario) (h : ∀ d, c₁ d = true → c₂ d = true)
    (desde n : Nat) : habilesTranscurridos c₁ desde n ≤ habilesTranscurridos c₂ desde n := by
  induction n with
  | zero => simp [habilesTranscurridos]
  | succ n ih =>
    simp only [habilesTranscurridos]
    have hd := h (desde + n + 1)
    cases h₁ : c₁ (desde + n + 1) <;> cases h₂ : c₂ (desde + n + 1) <;> simp_all <;> omega

/-- Un feriado nunca agrega días hábiles. -/
theorem feriado_no_agrega (feriados : List Nat) (d : Nat) :
    semanaHabil feriados d = true → semanaHabil [] d = true := by
  simp only [semanaHabil, Bool.and_eq_true, decide_eq_true_eq]
  intro h
  exact ⟨h.1, rfl⟩

/-! ## Arts. 73, 77 y 78: el término -/

/-- Art. 73: "Los términos correrán en días hábiles." Art. 77: "El término empieza a correr en
forma común, con respecto a todas las partes, desde el día hábil siguiente a la última citación o
notificación. Su vencimiento ocurre el último momento hábil de la jornada laboral."

Un acto del día `acto` está dentro de un término de `dias` días notificado el día `notificacion`
si, antes del día del acto, no se han cumplido todavía los `dias` días hábiles. Así vale el acto
del último día hábil y no vale el del sábado que lo sigue. También vale el del mismo día de la
notificación: el término fija hasta cuándo se puede actuar, no desde cuándo (I-601). -/
def enTermino (cal : Calendario) (dias notificacion acto : Nat) : Bool :=
  decide (notificacion ≤ acto) &&
    (decide (acto = notificacion) ||
      decide (habilesTranscurridos cal notificacion (acto - 1 - notificacion) < dias))

/-- Un plazo, en cambio, corre en días de calendario. Tampoco es tarde el acto del mismo día. -/
def enPlazo (dias notificacion acto : Nat) : Bool :=
  decide (notificacion ≤ acto) && decide (acto - notificacion ≤ dias)

/-- Lo que está dentro de un plazo de `n` días está dentro del término de `n` días: el término
nunca es más corto que el plazo del mismo número. -/
theorem plazo_dentro_de_termino (cal : Calendario) {dias n a : Nat}
    (h : enPlazo dias n a = true) : enTermino cal dias n a = true := by
  simp only [enPlazo, enTermino, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  have := habiles_le cal n (a - 1 - n)
  omega

/-- Un término más largo admite todo lo que admite uno más corto. -/
theorem enTermino_mono_dias (cal : Calendario) {d₁ d₂ n a : Nat} (hd : d₁ ≤ d₂)
    (h : enTermino cal d₁ n a = true) : enTermino cal d₂ n a = true := by
  simp only [enTermino, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  omega

/-- Si un acto llega a tiempo, también llega el que se hace antes (después de la notificación). -/
theorem enTermino_antes (cal : Calendario) {dias n a b : Nat} (hna : n < a) (hab : a ≤ b)
    (h : enTermino cal dias n b = true) : enTermino cal dias n a = true := by
  simp only [enTermino, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  have := habiles_mono cal n (show a - 1 - n ≤ b - 1 - n by omega)
  omega

/-- Un feriado nunca acorta un término. -/
theorem feriados_alargan (feriados : List Nat) {dias n a : Nat}
    (h : enTermino (semanaHabil []) dias n a = true) :
    enTermino (semanaHabil feriados) dias n a = true := by
  simp only [enTermino, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  have := habiles_de_menos (semanaHabil feriados) (semanaHabil []) (feriado_no_agrega feriados)
    n (a - 1 - n)
  omega

/-- Notificación el viernes (día 4), término de tres días: corre lunes, martes y miércoles. El
miércoles (día 9) está a tiempo y el jueves (día 10) no. -/
example : enTermino (semanaHabil []) 3 4 9 = true := by decide

example : enTermino (semanaHabil []) 3 4 10 = false := by decide

/-- El sábado y el domingo que siguen al último día hábil ya están fuera. -/
example : enTermino (semanaHabil []) 1 3 5 = false := by decide

/-- Término de diez días notificado un lunes (día 0): vence el lunes de la tercera semana (día
14). Un feriado el martes de la segunda semana (día 8) lo corre al martes (día 15). -/
example : enTermino (semanaHabil []) 10 0 14 = true ∧ enTermino (semanaHabil []) 10 0 15 = false :=
  by decide

example : enTermino (semanaHabil [8]) 10 0 15 = true := by decide

/-- Art. 77: el término común empieza tras la última citación o notificación. Se toma el último
de los días en que se notificó a cada parte. -/
def inicioComun (notificaciones : List Nat) : Nat := notificaciones.foldr max 0

/-- Ninguna parte empieza a contar antes de su propia notificación. -/
theorem inicioComun_ge {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ inicioComun l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [inicioComun, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

example : inicioComun [3, 7, 5] = 7 := by decide

/-! ## Arts. 74 a 76: término para proveer, término legal y término judicial -/

/-- Art. 74: "Si la ley no señala expresamente un término para dictar una determinada
providencia, estas se expedirán dentro del término de tres días contados desde la petición que
formule una parte, más un día adicional por cada cien folios a discreción de la o del juzgador."
El término más largo posible; cuenta solo cada cien folios completos (I-602). -/
def terminoMaximoParaProveer (folios : Nat) : Nat := 3 + folios / 100

/-- Nunca menos de tres días. -/
theorem proveer_al_menos_tres (f : Nat) : 3 ≤ terminoMaximoParaProveer f := by
  simp [terminoMaximoParaProveer]

/-- Más folios nunca dan menos término. -/
theorem proveer_mono {f g : Nat} (h : f ≤ g) :
    terminoMaximoParaProveer f ≤ terminoMaximoParaProveer g := by
  simp only [terminoMaximoParaProveer]
  have := Nat.div_le_div_right (c := 100) h
  omega

example : terminoMaximoParaProveer 99 = 3 := by decide

example : terminoMaximoParaProveer 250 = 5 := by decide

/-- Quién fija el término. -/
inductive OrigenDelTermino where
  /-- Lo señala la ley. -/
  | legal
  /-- Lo fija la o el juzgador porque la ley no lo prevé (Art. 76). -/
  | judicial
  deriving Repr, DecidableEq

/-- Art. 75: "Los términos señalados en la ley son irrenunciables e improrrogables." Art. 76:
"Las partes podrán reducir, suspender o ampliar los términos judiciales de común acuerdo." -/
def partesPuedenModificar : OrigenDelTermino → Bool
  | .legal => false
  | .judicial => true

/-- Art. 76: "Si el término judicial es común, la abreviación o la renuncia requerirá el
consentimiento de todas las partes y la aprobación de la o del juzgador." -/
def abreviacionDeTerminoComun (origen : OrigenDelTermino) (consientenTodas apruebaJuez : Bool) :
    Bool :=
  partesPuedenModificar origen && consientenTodas && apruebaJuez

/-- Ningún acuerdo abrevia un término legal. -/
theorem termino_legal_no_se_abrevia (c a : Bool) :
    abreviacionDeTerminoComun .legal c a = false := rfl

/-- Art. 76: "La suspensión no podrá durar más de ocho días." -/
def maximoDeSuspensionDeTerminos : Nat := 8

/-- Art. 76: la suspensión se concede "por fuerza mayor, caso fortuito, enfermedad grave o
impedimento físico de alguna de las partes o de sí mismos o por calamidad doméstica, siempre que
al solicitar la suspensión se acompañen pruebas." Los días se cuentan como hábiles (I-603). -/
def suspensionConcedible (causaPrevista conPruebas : Bool) (dias : Nat) : Bool :=
  causaPrevista && conPruebas && decide (dias ≤ maximoDeSuspensionDeTerminos)

example : suspensionConcedible true true 8 = true := by decide

example : suspensionConcedible true true 9 = false := by decide

example : suspensionConcedible true false 3 = false := by decide

/-! ## Arts. 64 y 65: citación y notificación -/

/-- Art. 65: "Las providencias judiciales deberán notificarse dentro de las veinticuatro horas
siguientes a su pronunciamiento." -/
def notificacionOportuna (horasDesdeElPronunciamiento : Nat) : Bool :=
  decide (horasDesdeElPronunciamiento ≤ 24)

example : notificacionOportuna 24 = true ∧ notificacionOportuna 25 = false := by decide

/-- Una fecha del calendario. -/
structure Fecha where
  anio : Nat
  mes : Nat
  dia : Nat
  deriving DecidableEq, Repr

/-- Orden de las fechas: año, mes y día. -/
def Fecha.clave (f : Fecha) : Nat := (f.anio * 13 + f.mes) * 32 + f.dia

/-- `f` no es posterior a `g`. -/
def Fecha.noDespuesDe (f g : Fecha) : Bool := decide (f.clave ≤ g.clave)

/-- Año bisiesto del calendario gregoriano. -/
def esBisiesto (anio : Nat) : Bool :=
  (anio % 4 == 0 && anio % 100 != 0) || anio % 400 == 0

/-- Días de cada mes. -/
def diasDelMes (anio mes : Nat) : Nat :=
  match mes with
  | 2 => if esBisiesto anio then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- El día siguiente. -/
def Fecha.siguiente (f : Fecha) : Fecha :=
  if f.dia < diasDelMes f.anio f.mes then ⟨f.anio, f.mes, f.dia + 1⟩
  else if f.mes < 12 then ⟨f.anio, f.mes + 1, 1⟩
  else ⟨f.anio + 1, 1, 1⟩

/-- Último día de un plazo de `meses` meses cuyo primer día es `inicio`: el de igual fecha en el
mes de llegada o, si ese mes no la tiene, su último día (Código Civil, Art. 33; I-604). -/
def ultimoDiaDelPlazo (inicio : Fecha) (meses : Nat) : Fecha :=
  let k := inicio.mes - 1 + meses
  let anio := inicio.anio + k / 12
  let mes := k % 12 + 1
  ⟨anio, mes, min inicio.dia (diasDelMes anio mes)⟩

/-- Un plazo de seis meses que empieza el 31 de agosto termina el último día de febrero. -/
example : ultimoDiaDelPlazo ⟨2026, 8, 31⟩ 6 = ⟨2027, 2, 28⟩ := by decide

example : ultimoDiaDelPlazo ⟨2027, 8, 31⟩ 6 = ⟨2028, 2, 29⟩ := by decide

example : ultimoDiaDelPlazo ⟨2026, 3, 15⟩ 6 = ⟨2026, 9, 15⟩ := by decide

example : Fecha.siguiente ⟨2026, 12, 31⟩ = ⟨2027, 1, 1⟩ := by decide

/-- Art. 64, numeral 4: "Interrumpir la prescripción. Si la demanda es citada dentro de los seis
meses de presentada, la interrupción de la prescripción se retrotraerá a la fecha de presentación
de la demanda." Fecha desde la que vale la interrupción (I-604). -/
def fechaDeInterrupcion (presentacion citacion : Fecha) : Fecha :=
  if citacion.noDespuesDe (ultimoDiaDelPlazo presentacion 6) then presentacion else citacion

/-- La interrupción nunca vale desde después de la citación. -/
theorem interrupcion_no_despues_de_citar (p c : Fecha) (h : p.noDespuesDe c = true) :
    (fechaDeInterrupcion p c).noDespuesDe c = true := by
  unfold fechaDeInterrupcion
  split
  · exact h
  · simp [Fecha.noDespuesDe]

/-- Demanda presentada el 10 de marzo de 2026: citada el 10 de septiembre, la interrupción vale
desde la presentación; citada el 11 de septiembre, desde la citación. -/
example : fechaDeInterrupcion ⟨2026, 3, 10⟩ ⟨2026, 9, 10⟩ = ⟨2026, 3, 10⟩ := by decide

example : fechaDeInterrupcion ⟨2026, 3, 10⟩ ⟨2026, 9, 11⟩ = ⟨2026, 9, 11⟩ := by decide

/-! ## Arts. 82, 83 y 93: audiencias -/

/-- Causas de suspensión de una audiencia ya iniciada (Art. 82). -/
inductive CausaDeSuspension where
  /-- Numeral 1: razones de absoluta necesidad. -/
  | absolutaNecesidad
  /-- Numeral 2: caso fortuito o fuerza mayor. -/
  | casoFortuito
  deriving Repr, DecidableEq

/-- Art. 82, numeral 1: la suspensión dura el tiempo mínimo necesario, "que no podrá ser mayor a
dos días". Numeral 2: el término para su reanudación "no podrá ser mayor a diez días". Los días
se cuentan como hábiles (I-603). -/
def maximoDeSuspension : CausaDeSuspension → Nat
  | .absolutaNecesidad => 2
  | .casoFortuito => 10

/-- Art. 82: "Transcurrido el término indicado en cada caso, sin que la audiencia se haya
reanudado, se dejará sin efecto y deberá realizarse nuevamente." -/
def audienciaDebeRepetirse (causa : CausaDeSuspension) (diasSuspendida : Nat) : Bool :=
  decide (maximoDeSuspension causa < diasSuspendida)

example : audienciaDebeRepetirse .absolutaNecesidad 2 = false := by decide

example : audienciaDebeRepetirse .absolutaNecesidad 3 = true := by decide

example : audienciaDebeRepetirse .casoFortuito 10 = false := by decide

/-- Art. 83: "El contenido de la grabación oficial podrá ser objetado hasta veinticuatro horas
después de realizada la audiencia." -/
def objecionDeGrabacionOportuna (horasDesdeLaAudiencia : Nat) : Bool :=
  decide (horasDesdeLaAudiencia ≤ 24)

/-- Art. 93: la o el juzgador "podrá suspender la audiencia por el término de hasta diez días
para emitir su decisión oral". Y: "La resolución escrita motivada se notificará en el término de
hasta diez días." -/
def decisionEnTermino (diasDeSuspension diasHastaLaNotificacionEscrita : Nat) : Bool :=
  decide (diasDeSuspension ≤ 10) && decide (diasHastaLaNotificacionEscrita ≤ 10)

/-- Del fin de los alegatos a la sentencia escrita notificada pasan a lo sumo veinte días
hábiles. -/
theorem sentencia_escrita_en_veinte_dias {s e : Nat} (h : decisionEnTermino s e = true) :
    s + e ≤ 20 := by
  simp only [decisionEnTermino, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

end LeyesEcuador.COGEP
