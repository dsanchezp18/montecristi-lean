import LeyesEcuador.LOTAIP.LotaipSolicitudes

/-!
# Gestión oficiosa ante la Defensoría del Pueblo (LOTAIP, Arts. 40 y 41)

Autor: Luis Reinoso

Quien recibe una respuesta deficiente puede exigir a la entidad que la corrija en diez días y, si no
lo hace, pedir la intervención de la Defensoría (Art. 40). La petición de gestión oficiosa se presenta
hasta treinta días después de que vence el plazo para contestar, y el trámite no dura más de treinta
días (Art. 41).

Cada plazo tiene su propio día de inicio. Todos se cuentan en días de calendario (I-3501). Las lecturas
que el texto no fija son I-3508 a I-3510 e I-3512, en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOTAIP

/-! ## Art. 40: pedir la corrección a la misma entidad -/

/-- Art. 40: puede exigir la corrección "Cualquier solicitante que considere que su solicitud no ha
sido atendida de conformidad con la calidad dispuesta en esta Ley, o que existe ambigüedad en el manejo
de la información expresada en los portales informáticos o en la información que se difunde en la propia
institución". Basta que lo considere: no tiene que probarlo antes. -/
def puedeExigirCorreccion (consideraMalaCalidad consideraAmbigua : Bool) : Bool :=
  consideraMalaCalidad || consideraAmbigua

/-- Art. 40: la institución "tendrá un plazo de diez (10) días para atender dicha solicitud, de no
hacerlo, podrá solicitarse la intervención del Defensor del Pueblo". El plazo corre desde el pedido de
corrección, no desde la solicitud original. `atencion` es el día en que la entidad corrigió; si se niega a
hacerlo, no hay atención y se esperan los diez días. Una corrección tardía no cierra la vía (I-3509). La
función no pone un límite final, porque la ley no dice desde cuándo contarlo (I-3508). -/
def puedePedirIntervencion (pedido : Nat) (atencion : Option Nat) (hoy : Nat) : Bool :=
  decide (pedido + 10 < hoy) && !atencion.any (dentroDelPlazo 10 pedido)

/-- Si la entidad corrige a tiempo, no hay intervención, se mire el día que se mire. -/
theorem corregida_a_tiempo_sin_intervencion (p a hoy : Nat) (h : dentroDelPlazo 10 p a = true) :
    puedePedirIntervencion p (some a) hoy = false := by
  simp [puedePedirIntervencion, h]

example : puedePedirIntervencion 20 none 30 = false ∧ puedePedirIntervencion 20 none 31 = true ∧
    puedePedirIntervencion 20 (some 20) 31 = false := by decide

/-! ## Art. 41: hasta cuándo se pide la gestión oficiosa -/

/-- Art. 41: "La petición para la gestión oficiosa deberá presentarse ante la Defensoría del Pueblo
dentro de un plazo no mayor a treinta (30) días desde el vencimiento de los plazos establecidos para la
contestación de una solicitud." El día de inicio es el vencimiento, no la solicitud ni el rechazo. -/
def ultimoDiaParaPedirGestion (s : Solicitud) : Nat := ultimoDiaParaResponder s + 30

/-- Si el día `peticion` se puede pedir la gestión oficiosa: ya hay denegación (Art. 36) y no han pasado
los treinta días. Tras un rechazo expreso no hace falta esperar a que venza el plazo (I-3508), ni pedir
antes la corrección del Art. 40 (I-3512). -/
def puedePedirGestion (s : Solicitud) (c : Option Contestacion) (peticion : Nat) : Bool :=
  esDenegacion s c peticion && decide (peticion ≤ ultimoDiaParaPedirGestion s)

theorem puedePedirGestion_iff (s : Solicitud) (c : Option Contestacion) (p : Nat) :
    puedePedirGestion s c p = true ↔
      esDenegacion s c p = true ∧ p ≤ ultimoDiaParaResponder s + 30 := by
  simp only [puedePedirGestion, Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- Ante el silencio, la ventana va del día siguiente al vencimiento hasta treinta días después. -/
theorem ventana_por_silencio (s : Solicitud) (p : Nat) :
    puedePedirGestion s none p = true ↔
      ultimoDiaParaResponder s < p ∧ p ≤ ultimoDiaParaResponder s + 30 := by
  rw [puedePedirGestion_iff, silencio_iff]

/-- Solicitud del día 0 sin respuesta ni prórroga: se puede pedir la gestión del día 11 al 40. -/
example : puedePedirGestion ⟨0, none⟩ none 10 = false ∧ puedePedirGestion ⟨0, none⟩ none 11 = true ∧
    puedePedirGestion ⟨0, none⟩ none 40 = true ∧ puedePedirGestion ⟨0, none⟩ none 41 = false := by
  decide

/-- Con un rechazo el día 3, se puede pedir desde ese mismo día y también hasta el 40. -/
example : puedePedirGestion ⟨0, none⟩ (some ⟨3, .rechazoExpreso⟩) 3 = true ∧
    puedePedirGestion ⟨0, none⟩ (some ⟨3, .rechazoExpreso⟩) 40 = true := by decide

/-! ## Art. 41: cuánto dura -/

/-- Art. 41: la gestión oficiosa "no podrá extenderse más allá del plazo de treinta (30) días desde que
sea recibida la petición". El inicio es la recepción, no la presentación. -/
def gestionATiempo (recepcion fin : Nat) : Bool := dentroDelPlazo 30 recepcion fin

/-- Si la gestión se pide por una denegación (Art. 36), de la solicitud a su fin pasan como mucho 75 días
de calendario, más los que haya entre presentar la petición (`p`) y que se reciba (`q`): quince para
responder, treinta para pedirla y treinta para tramitarla. No cubre la vía del Art. 40. -/
theorem hasta_75_dias_por_denegacion (s : Solicitud) (c : Option Contestacion) {p q f : Nat}
    (hp : puedePedirGestion s c p = true) (hq : p ≤ q) (hf : gestionATiempo q f = true) :
    f ≤ s.dia + 75 + (q - p) := by
  have h₀ := ((puedePedirGestion_iff s c p).mp hp).2
  simp only [ultimoDiaParaResponder] at h₀
  have h₁ := entre_diez_y_quince s
  have h₂ := (dentroDelPlazo_iff 30 q f).mp hf
  omega

/-- Los 75 días se pueden alcanzar, con prórroga. -/
example : puedePedirGestion ⟨0, some ⟨true, some 10⟩⟩ none 45 = true ∧ gestionATiempo 45 75 = true := by
  decide

/-! ## Art. 41: el informe y su incumplimiento -/

/-- Art. 41: "En el caso de las personas de derecho privado, se notificará con el informe al Servicio
Nacional de Contratación Pública." -/
def informeVaAlSercop (deDerechoPrivado : Bool) : Bool := deDerechoPrivado

/-- Art. 41: la Defensoría, "en un plazo de diez (10) días contados a partir del vencimiento del tiempo
determinado para que el sujeto obligado cumpla con lo contenido en el informe, de verificar su
incumplimiento, deberá notificar a la Contraloría General del Estado". `vencimiento` es el fin del
plazo que fijó el informe, no la fecha del informe. El mismo día del vencimiento la entidad todavía
puede cumplir, así que el aviso cabe desde el día siguiente. -/
def avisoAContraloriaATiempo (vencimiento aviso : Nat) : Bool :=
  decide (vencimiento < aviso) && COGEP.enPlazo 10 vencimiento aviso

/-- Sin incumplimiento verificado no hay aviso, aunque el plazo del informe haya vencido. -/
def procedeAvisoAContraloria (incumplio : Bool) (vencimiento aviso : Nat) : Bool :=
  incumplio && avisoAContraloriaATiempo vencimiento aviso

example : procedeAvisoAContraloria true 35 35 = false ∧ procedeAvisoAContraloria true 35 36 = true ∧
    procedeAvisoAContraloria true 35 46 = false ∧ procedeAvisoAContraloria false 35 36 = false := by
  decide

/-- Los plazos del Art. 41 no siempre caben en los treinta días: con un informe del día 25 que da diez
días para cumplir, el aviso puntual a la Contraloría puede llegar el día 45. El modelo no resuelve si
ese aviso es parte de la gestión (I-3510). -/
example : avisoAContraloriaATiempo (25 + 10) 45 = true ∧ gestionATiempo 0 45 = false := by decide

end LeyesEcuador.LOTAIP
