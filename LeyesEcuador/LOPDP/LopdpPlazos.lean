import LeyesEcuador.COGEP.Terminos

/-!
# Plazos de los derechos y de la notificación de vulneraciones (LOPDP, Arts. 12 a 16, 43 y 46)

Autor: Luis Reinoso

La LOPDP da quince días de plazo para atender los derechos de acceso, rectificación,
eliminación y oposición (Arts. 13 a 16). Para las vulneraciones de seguridad usa términos: cinco
días para que el responsable avise a la Autoridad, dos para que el encargado avise al
responsable (Art. 43) y tres para avisar al titular (Art. 46). El Art. 12 fija cuándo hay que
informar al titular cuyos datos no se obtuvieron de él.

La ley distingue el plazo del término. El modelo cuenta el plazo en días de calendario y el
término en días hábiles con las funciones del COGEP (`COGEP.enPlazo`, `COGEP.enTermino`), que
hacen esa distinción (I-1806). La Disposición General Primera remite al Código Orgánico
Administrativo para el procedimiento, que empieza a contar el día hábil siguiente. Aquí los
días se cuentan desde el día siguiente a la solicitud o a la constancia, sea hábil o no. Lo que se
hace el mismo día también llega a tiempo (I-1811).

Las lecturas que el texto no fija son I-1806, I-1807 e I-1809 a I-1811 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

open COGEP

/-! ## Arts. 13 a 16: quince días para atender un derecho -/

/-- Los derechos con plazo propio en los Arts. 13 a 16. -/
inductive Derecho where
  | acceso
  | rectificacion
  | eliminacion
  | oposicion
  deriving Repr, DecidableEq

/-- Art. 13: el derecho de acceso "deberá ser atendido dentro del plazo de quince (15) días".
Art. 14: "El responsable de tratamiento deberá atender el requerimiento en un plazo de quince
(15) días". Art. 15: "Esta obligación la deberá cumplir en el plazo de quince (15) días de
recibida la solicitud por parte del titular". Art. 16: "Esta solicitud deberá ser atendida
dentro del plazo de quince (15) días." -/
def plazoDelDerecho : Derecho → Nat
  | .acceso | .rectificacion | .eliminacion | .oposicion => 15

/-- Los cuatro derechos tienen el mismo plazo. -/
theorem mismo_plazo (d : Derecho) : plazoDelDerecho d = 15 := by cases d <;> rfl

/-- La respuesta del día `respuesta` a una solicitud del día `solicitud` llega a tiempo.
`COGEP.enPlazo` empieza al día siguiente; responder el mismo día también es a tiempo (I-1811). -/
def atendidoATiempo (d : Derecho) (solicitud respuesta : Nat) : Bool :=
  respuesta == solicitud || enPlazo (plazoDelDerecho d) solicitud respuesta

/-- A tiempo es desde el día de la solicitud hasta quince días después. -/
theorem atendidoATiempo_iff (d : Derecho) (s r : Nat) :
    atendidoATiempo d s r = true ↔ s ≤ r ∧ r ≤ s + 15 := by
  simp only [atendidoATiempo, enPlazo, mismo_plazo, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

example : atendidoATiempo .acceso 3 3 = true := rfl
example : atendidoATiempo .acceso 3 2 = false := rfl

example : atendidoATiempo .eliminacion 0 15 = true := rfl
example : atendidoATiempo .eliminacion 0 16 = false := rfl

/-- Lo que se atiende después del día de la solicitud, pero dentro del plazo de quince días, también
está dentro de un término de quince días hábiles: leerlo como término nunca acorta el tiempo que
tiene el responsable, y puede alargar la espera del titular. El Art. 62 da otro término, de diez días (I-1809). -/
theorem a_tiempo_tambien_en_termino (cal : Calendario) (d : Derecho) {s r : Nat}
    (hsr : s < r) (h : atendidoATiempo d s r = true) :
    enTermino cal (plazoDelDerecho d) s r = true := by
  simp only [atendidoATiempo, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  · exact plazo_dentro_de_termino cal h

/-! ## Art. 12: cuándo informar al titular -/

/-- Art. 12: "Cuando los datos personales no se obtuvieren de forma directa del titular o fueren
obtenidos de una fuente accesible al público, el titular deberá ser informado dentro de los
siguientes treinta (30) días o al momento de la primera comunicación con el titular, cualquiera
de las dos circunstancias que ocurra primero."

Devuelve el último día para informar. `primeraComunicacion` es el día de la primera
comunicación con el titular, si la hubo. Una comunicación anterior a la obtención de los datos no
cuenta: todavía no había nada que informar. Los treinta días se cuentan en calendario (I-1807). -/
def ultimoDiaParaInformar (obtencion : Nat) (primeraComunicacion : Option Nat) : Nat :=
  match primeraComunicacion with
  | some c => if obtencion ≤ c then min (obtencion + 30) c else obtencion + 30
  | none => obtencion + 30

/-- Nunca hay más de treinta días para informar. -/
theorem informar_a_mas_tardar_en_30 (o : Nat) (c : Option Nat) :
    ultimoDiaParaInformar o c ≤ o + 30 := by
  cases c <;> simp only [ultimoDiaParaInformar]
  · omega
  · split <;> omega

/-- El último día para informar nunca es anterior a la obtención de los datos. -/
theorem informar_no_antes_de_obtener (o : Nat) (c : Option Nat) :
    o ≤ ultimoDiaParaInformar o c := by
  cases c <;> simp only [ultimoDiaParaInformar]
  · omega
  · split <;> omega

/-- Si hay una comunicación con el titular dentro de los treinta días, hay que informarle en ella. -/
theorem primera_comunicacion_adelanta (o c : Nat) (hoc : o ≤ c) (h : c ≤ o + 30) :
    ultimoDiaParaInformar o (some c) = c := by
  simp only [ultimoDiaParaInformar, hoc, ite_true]
  omega

/-! ## Arts. 43 y 46: avisar una vulneración de seguridad -/

/-- Quién avisa y a quién, en los Arts. 43 y 46. -/
inductive Aviso where
  /-- Art. 43: el responsable a la Autoridad de Protección de Datos y a la ARCOTEL. -/
  | responsableAAutoridad
  /-- Art. 43: el encargado al responsable. -/
  | encargadoAResponsable
  /-- Art. 46: el responsable al titular. -/
  | responsableATitular
  deriving Repr, DecidableEq

/-- Art. 43: "a más tardar en el término de cinco (5) días después de que haya tenido constancia
de ella". Y: "dentro del término de dos (2) días contados a partir de la fecha en la que tenga
conocimiento de ella". Art. 46: "dentro del término de tres días contados a partir de la fecha
en la que tuvo conocimiento del riesgo". -/
def terminoDelAviso : Aviso → Nat
  | .responsableAAutoridad => 5
  | .encargadoAResponsable => 2
  | .responsableATitular => 3

/-- El aviso del día `aviso` por una vulneración conocida el día `conocimiento` llega a tiempo.
Avisar el mismo día también es a tiempo, aunque ese día no sea hábil (I-1811). -/
def avisoATiempo (cal : Calendario) (a : Aviso) (conocimiento aviso : Nat) : Bool :=
  aviso == conocimiento || enTermino cal (terminoDelAviso a) conocimiento aviso

/-- Avisar el mismo día en que se conoce la vulneración siempre es a tiempo. -/
theorem aviso_el_mismo_dia (cal : Calendario) (a : Aviso) (d : Nat) :
    avisoATiempo cal a d d = true := by simp [avisoATiempo]

example : avisoATiempo (fun _ => true) .responsableATitular 3 2 = false := by decide

/-- Los días hábiles de dos tramos seguidos se suman. -/
theorem habiles_en_dos_tramos (cal : Calendario) (d m n : Nat) :
    habilesTranscurridos cal d (m + n) =
      habilesTranscurridos cal d m + habilesTranscurridos cal (d + m) n := by
  induction n with
  | zero => simp [habilesTranscurridos]
  | succ n ih =>
    show habilesTranscurridos cal d (m + n) + (if cal (d + (m + n) + 1) then 1 else 0) =
      habilesTranscurridos cal d m +
        (habilesTranscurridos cal (d + m) n + (if cal (d + m + n + 1) then 1 else 0))
    rw [ih, Nat.add_assoc d m n, Nat.add_assoc]

/-- La cadena del Art. 43: el encargado avisa al responsable y este, a la Autoridad. El término del
responsable corre desde que él tiene constancia; aquí, desde el aviso del encargado (I-1810). -/
def cadenaATiempo (cal : Calendario) (conoceEncargado avisaEncargado avisaResponsable : Nat) : Bool :=
  avisoATiempo cal .encargadoAResponsable conoceEncargado avisaEncargado &&
    avisoATiempo cal .responsableAAutoridad avisaEncargado avisaResponsable

/-- Si los dos avisos llegan a tiempo, la Autoridad se entera el mismo día o a más tardar a los siete
días hábiles de que lo supo el encargado: dos más cinco. -/
theorem cadena_en_siete_dias (cal : Calendario) {c e r : Nat} (h : cadenaATiempo cal c e r = true) :
    r = c ∨ enTermino cal 7 c r = true := by
  simp only [cadenaATiempo, avisoATiempo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨rfl | h₁, rfl | h₂⟩ := h
  · exact .inl rfl
  · exact .inr (enTermino_mono_dias cal (by decide) h₂)
  · exact .inr (enTermino_mono_dias cal (by decide) h₁)
  right
  simp only [enTermino, Bool.and_eq_true, decide_eq_true_eq] at *
  obtain ⟨hce, h₁⟩ := h₁
  obtain ⟨her, h₂⟩ := h₂
  replace h₁ : habilesTranscurridos cal c (e - 1 - c) < 2 := h₁
  replace h₂ : habilesTranscurridos cal e (r - 1 - e) < 5 := h₂
  refine ⟨by omega, ?_⟩
  have hs : r - 1 - c = (e - 1 - c) + 1 + (r - 1 - e) := by omega
  have he : c + ((e - 1 - c) + 1) = e := by omega
  rw [hs, habiles_en_dos_tramos, he]
  have : habilesTranscurridos cal c ((e - 1 - c) + 1) ≤ habilesTranscurridos cal c (e - 1 - c) + 1 := by
    simp only [habilesTranscurridos]
    split <;> omega
  omega

/-- La cadena puede tomar siete días y ser puntual, aunque pase de los cinco contados desde que lo
supo el encargado. -/
example : cadenaATiempo (fun _ => true) 0 2 7 = true ∧
    avisoATiempo (fun _ => true) .responsableAAutoridad 0 7 = false := by decide

/-- Si el responsable conoce el mismo día la vulneración y el riesgo, el aviso al titular a tiempo
también cabe en el término para avisar a la Autoridad. -/
theorem titular_antes_que_autoridad (cal : Calendario) {c a : Nat}
    (h : avisoATiempo cal .responsableATitular c a = true) :
    avisoATiempo cal .responsableAAutoridad c a = true := by
  simp only [avisoATiempo, Bool.or_eq_true, beq_iff_eq] at *
  exact h.imp_right (enTermino_mono_dias cal (by decide))

/-- Si conoce el riesgo después, no: el Art. 43 cuenta desde la constancia de la vulneración (día 0) y
el Art. 46 desde el conocimiento del riesgo (día 6). -/
example : avisoATiempo (fun _ => true) .responsableATitular 6 9 = true ∧
    avisoATiempo (fun _ => true) .responsableAAutoridad 0 9 = false := by decide

/-- Art. 43: "Si la notificación a la Autoridad de Protección de Datos no tiene lugar en el término de
cinco (5) días, deberá ir acompañada de indicación de los motivos de la dilación." -/
def debeIndicarMotivos (cal : Calendario) (constancia aviso : Nat) : Bool :=
  !avisoATiempo cal .responsableAAutoridad constancia aviso

/-- Quien avisa a la Autoridad el mismo día no tiene ninguna dilación que explicar. -/
example : debeIndicarMotivos (fun _ => true) 3 3 = false := by decide

/-- Lo que se sabe de una vulneración. Los juicios entran como datos. -/
structure Vulneracion where
  /-- Art. 43: "sea improbable que dicha violación de la seguridad constituya un riesgo para los
  derechos y las libertades de las personas físicas". -/
  riesgoImprobable : Bool
  /-- Art. 46: "conlleve un riesgo a sus derechos fundamentales y libertades individuales". -/
  conllevaRiesgo : Bool
  /-- Art. 46, numeral 1: medidas de protección ya aplicadas "que se pueda demostrar que son
  efectivas". -/
  medidasEfectivas : Bool := false
  /-- Art. 46, numeral 2: medidas tomadas "que garanticen que el riesgo para los derechos
  fundamentales y las libertades individuales del titular, no ocurrirá". -/
  riesgoConjurado : Bool := false
  /-- Art. 46: la procedencia de las excepciones 1 y 2 "deberá ser calificada por la Autoridad de
  Protección de Datos". -/
  calificadaPorLaAutoridad : Bool := false
  /-- Art. 46, numeral 3: "Cuando se requiera un esfuerzo desproporcionado para hacerlo". -/
  esfuerzoDesproporcionado : Bool := false
  deriving Repr, DecidableEq

/-- Art. 46: las excepciones de los numerales 1 y 2, que valen si la Autoridad las califica. -/
def exceptuadaPorMedidas (v : Vulneracion) : Bool :=
  (v.medidasEfectivas || v.riesgoConjurado) && v.calificadaPorLaAutoridad

/-- Quién debe avisar. El encargado, siempre (Art. 43). El responsable a la Autoridad, salvo que el
riesgo sea improbable (Art. 43). El responsable al titular, si hay riesgo y no concurre una excepción:
"No se deberá notificar la vulneración de seguridad de datos personales al titular en los siguientes
casos" (Art. 46). -/
def debeAvisar (a : Aviso) (v : Vulneracion) : Bool :=
  match a with
  | .encargadoAResponsable => true
  | .responsableAAutoridad => !v.riesgoImprobable
  | .responsableATitular =>
    v.conllevaRiesgo && !exceptuadaPorMedidas v && !v.esfuerzoDesproporcionado

/-- Art. 46, numeral 3: si avisar a cada titular exige un esfuerzo desproporcionado, el responsable
"deberá realizar una comunicación pública a través de cualquier medio". -/
def debeComunicarEnPublico (v : Vulneracion) : Bool :=
  v.conllevaRiesgo && !exceptuadaPorMedidas v && v.esfuerzoDesproporcionado

/-- El encargado avisa siempre al responsable, haya o no riesgo: el segundo inciso del Art. 43
no tiene excepción. -/
theorem encargado_avisa_siempre (v : Vulneracion) : debeAvisar .encargadoAResponsable v = true := rfl

/-- Una vulneración con riesgo no queda en silencio: o se avisa al titular, o se comunica en público, o
la Autoridad calificó una excepción. -/
theorem riesgo_no_queda_en_silencio (v : Vulneracion) (h : v.conllevaRiesgo = true) :
    (debeAvisar .responsableATitular v || debeComunicarEnPublico v || exceptuadaPorMedidas v) =
      true := by
  simp only [debeAvisar, debeComunicarEnPublico, h]
  cases exceptuadaPorMedidas v <;> cases v.esfuerzoDesproporcionado <;> rfl

/-- Los dos umbrales no son el mismo: un riesgo posible, pero no establecido, obliga a avisar a la
Autoridad y no al titular. -/
example : debeAvisar .responsableAAutoridad ⟨false, false, false, false, false, false⟩ = true ∧
    debeAvisar .responsableATitular ⟨false, false, false, false, false, false⟩ = false := by decide

/-- Unas medidas que la Autoridad no ha calificado no relevan de avisar. -/
example : debeAvisar .responsableATitular
    { riesgoImprobable := false, conllevaRiesgo := true, medidasEfectivas := true } = true := by decide

end LeyesEcuador.LOPDP
