import LeyesEcuador.COIP.COIPTransito

/-!
# Puntos de la licencia de conducir (LOTTTSV, Arts. 97 a 98C)

Autor: Daniel Sánchez

La ley de tránsito da los puntos y dice cómo se recuperan; el COIP dice cuántos se pierden. El Art. 98
es el texto del R.O.-7S. 380, 30-IX-2026. El Art. 98A sigue en la redacción del R.O.-S. 512,
10-VIII-2021, y los dos no encajan del todo.
-/

namespace LeyesEcuador.Transito

open COIP (SancionTransito embriaguez conduccionDrogado primeraClase segundaClase)

/-! ## Art. 97: el saldo -/

/-- Art. 97: "Las licencias de conducir serán otorgadas con treinta puntos para su plazo regular de
vigencia de cinco años". -/
def puntosIniciales : Nat := 30

def vigenciaLicenciaAnios : Nat := 5

/-- Art. 97: "se utilizará el sistema de reducción de puntos por cada infracción cometida". El saldo no
baja de cero. -/
def trasSancion (saldo : Nat) (s : SancionTransito) : Nat := saldo - s.puntos

/-- El chofer de transporte público que pasa de 0,1 gramos de alcohol por litro (COIP, Art. 385) pierde
toda la licencia con una sola infracción, tenga el saldo que tenga. -/
theorem publico_ebrio_pierde_todo (nivel saldo : Nat) (h : 10 < nivel) (hs : saldo ≤ puntosIniciales) :
    ∃ s, embriaguez nivel true = some s ∧ trasSancion saldo s = 0 := by
  refine ⟨⟨⟨90, 90⟩, 0, 30⟩, ?_, ?_⟩
  · simp [embriaguez]; omega
  · have h30 : saldo ≤ 30 := hs
    show saldo - 30 = 0
    omega

/-! ## Art. 98: recuperación voluntaria -/

/-- Art. 98: los puntos que da cada curso según los ya aprobados en la vigencia de la licencia.
"Aprobado el curso, podrá recuperar hasta quince (15) puntos." La segunda vez "podrá recuperar hasta
diez (10) puntos" y la tercera "podrá recuperar únicamente hasta cinco (5) puntos." -/
def puntosDelCursoVoluntario (cursosPrevios : Nat) : Nat :=
  match cursosPrevios with
  | 0 => 15
  | 1 => 10
  | 2 => 5
  | _ => 0

/-- Art. 98: "En ningún caso el conductor podrá recuperar más de treinta (30) puntos durante el periodo
total de vigencia de su licencia." -/
def topeDeRecuperacion : Nat := 30

/-- Puntos que devuelve el curso voluntario con el tope del Art. 98. `recuperadosEnLaVigencia` son los ya
recuperados con la misma licencia, también en los cursos obligatorios del Art. 98A (I-2205). -/
def recuperacionVoluntaria (cursosPrevios recuperadosEnLaVigencia : Nat) : Nat :=
  min (puntosDelCursoVoluntario cursosPrevios) (topeDeRecuperacion - recuperadosEnLaVigencia)

/-- Art. 98: el curso se abre "Cuando el conductor registre en su licencia de conducir quince (15)
puntos o menos". Se recupera "como máximo una vez cada año, no pudiendo superar un máximo de tres
recuperaciones durante la vigencia del título habilitante". `diasDesdeLaUltima` es `none` si no hubo
otra; un año tiene 365 días (I-02). Quien ya recuperó los treinta puntos del tope no tiene nada que
recuperar. -/
def puedeTomarCurso (saldo cursosPrevios recuperadosEnLaVigencia : Nat) (diasDesdeLaUltima : Option Nat)
    (licenciaVigente : Bool) : Bool :=
  licenciaVigente && decide (saldo ≤ 15) && decide (cursosPrevios < 3) &&
    decide (recuperadosEnLaVigencia < topeDeRecuperacion) &&
    match diasDesdeLaUltima with
    | none => true
    | some d => decide (365 ≤ d)

example : puedeTomarCurso 15 0 0 none true = true ∧ puedeTomarCurso 16 0 0 none true = false ∧
    puedeTomarCurso 5 1 15 (some 364) true = false ∧ puedeTomarCurso 5 3 30 (some 400) true = false := by
  decide

/-- Dos cursos obligatorios del Art. 98A ya dieron treinta puntos: no queda curso voluntario. Con uno solo,
el primer voluntario da quince y el segundo, nada. -/
example : puedeTomarCurso 10 0 30 (some 400) true = false ∧ recuperacionVoluntaria 0 30 = 0 ∧
    recuperacionVoluntaria 0 15 = 15 ∧ recuperacionVoluntaria 1 30 = 0 := by decide

/-- Quien puede tomar el curso nunca pasa de treinta puntos al aprobarlo. -/
theorem curso_no_pasa_de_treinta (s c r : Nat) (d : Option Nat) (v : Bool)
    (h : puedeTomarCurso s c r d v = true) :
    s + recuperacionVoluntaria c r ≤ puntosIniciales := by
  simp only [puedeTomarCurso, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : puntosDelCursoVoluntario c ≤ 15 := by
    unfold puntosDelCursoVoluntario; split <;> omega
  have hr : recuperacionVoluntaria c r ≤ 15 := Nat.le_trans (Nat.min_le_left _ _) hp
  show s + recuperacionVoluntaria c r ≤ 30
  omega

/-- Los tres cursos voluntarios suman justo el tope de treinta: si no hubo un curso obligatorio del
Art. 98A, el tope no quita nada. -/
theorem tres_cursos_llenan_el_tope :
    recuperacionVoluntaria 0 0 + recuperacionVoluntaria 1 15 + recuperacionVoluntaria 2 25 =
      topeDeRecuperacion := by decide

/-- Ningún curso voluntario hace pasar del tope lo recuperado en la vigencia. -/
theorem voluntario_respeta_el_tope (c r : Nat) (h : r ≤ topeDeRecuperacion) :
    r + recuperacionVoluntaria c r ≤ topeDeRecuperacion := by
  have hr : recuperacionVoluntaria c r ≤ topeDeRecuperacion - r := Nat.min_le_right _ _
  omega

/-- Una contravención de primera clase no abre el curso a quien tenía los treinta puntos; dos sí. -/
theorem dos_de_primera_clase_abren_curso :
    puedeTomarCurso (trasSancion 30 (primeraClase .excesoVelocidad)) 0 0 none true = false ∧
      puedeTomarCurso (trasSancion (trasSancion 30 (primeraClase .excesoVelocidad))
        (primeraClase .excesoVelocidad)) 0 0 none true = true := by decide

/-- Una sola conducción bajo efecto de drogas (COIP, Art. 384) deja quince puntos y abre el curso. -/
theorem una_por_drogas_abre_curso :
    puedeTomarCurso (trasSancion 30 conduccionDrogado) 0 0 none true = true := by decide

/-! ## Art. 98A: pérdida total -/

/-- Los pasos del Art. 98A. -/
structure PerdidaTotal where
  /-- Días de suspensión. -/
  suspension : Nat
  /-- Puntos que da el curso obligatorio. -/
  recupera : Nat
  deriving DecidableEq, Repr

/-- Art. 98A: perdidos los treinta puntos "sin haber realizado ningún curso de capacitación voluntaria,
será suspendida de forma automática, por sesenta (60) días", y el curso devuelve "solo quince (15)
puntos".

Art. 98A: la segunda pérdida suspende "la licencia por ciento veinte (120) días", con curso "para
recuperar quince (15) puntos". La tercera suspende "la licencia por un (1) año y se deberá aprobar un
curso para recuperar diez (10) puntos".

Art. 98A: la cuarta suspende "la licencia de conducir durante un periodo de cinco (5) años", y después
hay que obtenerla como por primera vez. `previas` cuenta las pérdidas totales anteriores; un año tiene
365 días (I-02). -/
def perdidaTotal (previas : Nat) : PerdidaTotal :=
  match previas with
  | 0 => ⟨60, 15⟩
  | 1 => ⟨120, 15⟩
  | 2 => ⟨365, 10⟩
  | _ => ⟨5 * 365, 0⟩

/-- Art. 98A: "La aprobación del curso no significará el cese de la suspensión", y cumplir la suspensión
"no releva de la aprobación del mismo". Hacen falta las dos cosas.

Art. 98A: "La recuperación de puntos se realizará máximo una (1) vez al año". `diasDesdeLaUltimaRecuperacion`
es `none` si no hubo otra; un año tiene 365 días (I-02). -/
def recobraLicencia (previas diasSuspendido : Nat) (cursoAprobado : Bool)
    (diasDesdeLaUltimaRecuperacion : Option Nat) : Bool :=
  decide (previas < 3) && decide ((perdidaTotal previas).suspension ≤ diasSuspendido) && cursoAprobado &&
    match diasDesdeLaUltimaRecuperacion with
    | none => true
    | some d => decide (365 ≤ d)

example : recobraLicencia 0 60 true none = true ∧ recobraLicencia 0 59 true none = false ∧
    recobraLicencia 0 1000 false none = false ∧ recobraLicencia 3 3000 true (some 3000) = false := by decide

/-- Una segunda pérdida total poco después de la primera: pasan los 120 días de suspensión, pero hay que
completar un año desde la recuperación anterior. -/
example : recobraLicencia 1 120 true (some 200) = false ∧ recobraLicencia 1 285 true (some 365) = true := by
  decide

/-- La tabla del Art. 98A suma cuarenta puntos, diez más que el tope nuevo del Art. 98. -/
theorem tabla_de_perdida_total_pasa_el_tope :
    (perdidaTotal 0).recupera + (perdidaTotal 1).recupera + (perdidaTotal 2).recupera =
      topeDeRecuperacion + 10 := by decide

/-- Puntos que devuelve el curso obligatorio con el tope del Art. 98: `recuperadosEnLaVigencia` son los
ya recuperados con la misma licencia, también en cursos voluntarios. El tope vale por vigencia, así que la tabla del Art. 98A se
cumple entera si el curso cae en otra licencia (I-2205). -/
def recuperaTrasPerdidaTotal (previas recuperadosEnLaVigencia : Nat) : Nat :=
  min (perdidaTotal previas).recupera (topeDeRecuperacion - recuperadosEnLaVigencia)

/-- En una misma vigencia, el tercer curso obligatorio ya no devuelve ningún punto. -/
theorem tercer_curso_obligatorio_sin_puntos :
    recuperaTrasPerdidaTotal 0 0 = 15 ∧ recuperaTrasPerdidaTotal 1 15 = 15 ∧
      recuperaTrasPerdidaTotal 2 30 = 0 := by decide

/-- Suspensión que fija la ley a quien se queda sin puntos.

Art. 98: "La licencia de conducir será suspendida por un período de cinco (5) años cuando el conductor
pierda nuevamente los puntos recuperados luego de haber aprobado el número máximo de recuperaciones".

Art. 98A: su escala vale para quien no hizo ningún curso voluntario. Con uno o dos cursos voluntarios
ningún artículo fija los días: el Art. 100 suspende la licencia "Por efecto de pérdida del total del
puntaje" y no dice por cuánto (I-2206). -/
def suspensionPorQuedarSinPuntos (cursosVoluntarios perdidasPrevias : Nat) : Option Nat :=
  if cursosVoluntarios = 0 then some (perdidaTotal perdidasPrevias).suspension
  else if 3 ≤ cursosVoluntarios then some (5 * 365)
  else none

/-- El vacío está solo en quien hizo uno o dos cursos voluntarios. -/
theorem suspension_sin_dias (c p : Nat) :
    suspensionPorQuedarSinPuntos c p = none ↔ c = 1 ∨ c = 2 := by
  unfold suspensionPorQuedarSinPuntos
  split
  · simp; omega
  · split <;> simp <;> omega

/-! ## Art. 98B y 98C: renovación e incentivos -/

/-- Art. 98B: la licencia renovada "se emitirá con los puntos que se acredite a la fecha." No vuelve a
treinta. -/
def saldoAlRenovar (saldo : Nat) : Nat := saldo

/-- Art. 98C: quien pasa un año sin sanción gana "hasta cuatro (4) puntos extras", y el incentivo "no
sobrepasará el límite de 30 puntos". Es el máximo que se puede ganar por año. -/
def trasAnioSinSancion (saldo : Nat) : Nat := min puntosIniciales (saldo + 4)

/-- Años limpios que hacen falta, como mínimo, para volver a treinta desde `saldo`. -/
def aniosParaRecuperarTodo (saldo : Nat) : Nat := (puntosIniciales - saldo + 3) / 4

/-- Repetir el incentivo `n` años. -/
theorem incentivo_repetido (n saldo : Nat) (h : saldo ≤ puntosIniciales) :
    Nat.repeat trasAnioSinSancion n saldo = min puntosIniciales (saldo + 4 * n) := by
  have h30 : saldo ≤ 30 := h
  induction n with
  | zero => show saldo = min 30 (saldo + 4 * 0); omega
  | succ n ih =>
    show min 30 (Nat.repeat trasAnioSinSancion n saldo + 4) = min 30 (saldo + 4 * (n + 1))
    rw [ih]
    show min 30 (min 30 (saldo + 4 * n) + 4) = _
    omega

/-- Los años contados bastan y uno menos no basta. Quien perdió diez puntos por exceso de velocidad
necesita tres años limpios. -/
theorem anios_exactos (n saldo : Nat) (h : saldo ≤ puntosIniciales) :
    Nat.repeat trasAnioSinSancion n saldo = puntosIniciales ↔ aniosParaRecuperarTodo saldo ≤ n := by
  rw [incentivo_repetido n saldo h]
  have h30 : saldo ≤ 30 := h
  show min 30 (saldo + 4 * n) = 30 ↔ (30 - saldo + 3) / 4 ≤ n
  omega

example : aniosParaRecuperarTodo (trasSancion 30 (primeraClase .excesoVelocidad)) = 3 ∧
    aniosParaRecuperarTodo (trasSancion 30 (segundaClase true)) = 3 := by decide

/-- Art. 98C: a quien "no haya sido sancionado durante el tiempo de vigencia de la licencia de conducir y
mantiene los treinta (30) puntos, se le exonerará el 50 % en el pago del valor de la especie". Quien fue
sancionado y volvió a treinta no la recibe. -/
def especieAPagar (valor : Centavos) (sancionadoEnLaVigencia : Bool) (saldo : Nat) : Centavos :=
  if !sancionadoEnLaVigencia && saldo == puntosIniciales then valor - porcentaje 50 valor else valor

example : especieAPagar (usd 60) false 30 = usd 30 ∧ especieAPagar (usd 60) true 30 = usd 60 := by
  decide

end LeyesEcuador.Transito
