import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.LOGJCC.InformacionYDatos

/-!
# Solicitudes de información: plazo y denegación (LOTAIP, Arts. 4, 34 y 36)

Autor: Luis Reinoso

Una solicitud de información se responde en diez días, que pueden ser quince con una prórroga
justificada e informada (Art. 34). La falta de respuesta en ese plazo es una denegación (Art. 4,
numeral 3) y abre la gestión oficiosa y la acción constitucional (Art. 36).

El plazo se cuenta en días de calendario con `COGEP.enPlazo`. Que se cuente como término, en días
hábiles, es la lectura alternativa (I-3501). Las demás lecturas son I-3502 a I-3504, I-3511 e I-3513,
en `docs/interpretaciones.md`. El módulo supone que la solicitud se hizo a un sujeto obligado del Art. 8 y
sobre información que le corresponde entregar (I-3513).
-/

namespace LeyesEcuador.LOTAIP

open COGEP

/-! ## Días dentro de un plazo -/

/-- Un acto está dentro de un plazo de `dias` días si ocurre el mismo día en que nace el plazo o dentro
de los `dias` días de calendario siguientes. `COGEP.enPlazo` empieza a contar al día siguiente y no
incluye el mismo día: responder de inmediato también es responder a tiempo (I-3503). -/
def dentroDelPlazo (dias desde acto : Nat) : Bool := acto == desde || enPlazo dias desde acto

theorem dentroDelPlazo_iff (n d a : Nat) :
    dentroDelPlazo n d a = true ↔ d ≤ a ∧ a ≤ d + n := by
  simp only [dentroDelPlazo, enPlazo, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-! ## Art. 34: diez días, y cinco más -/

/-- La prórroga del Art. 34: "por causas debidamente justificadas e informadas a la persona
solicitante". Si las causas la justifican entra como dato (I-3511). -/
structure Prorroga where
  justificada : Bool
  /-- El día en que se informó a la persona solicitante, si se le informó. -/
  informadaElDia : Option Nat
  deriving Repr

/-- Una solicitud de información y su prórroga, si la hubo. Los días se numeran seguidos. -/
structure Solicitud where
  /-- Día en que se presentó. -/
  dia : Nat
  prorroga : Option Prorroga := none
  deriving Repr

/-- La prórroga vale si está justificada y se informó antes de que venzan los diez días: un plazo
vencido ya no se prorroga (I-3502). -/
def prorrogaValida (dia : Nat) (p : Prorroga) : Bool :=
  p.justificada && p.informadaElDia.any (dentroDelPlazo 10 dia)

/-- Art. 34: "Toda solicitud de acceso a la información pública deberá ser respondida en el plazo de
diez (10) días, que puede prorrogarse por cinco (5) días más, por causas debidamente justificadas e
informadas a la persona solicitante." -/
def diasParaResponder (s : Solicitud) : Nat :=
  if s.prorroga.any (prorrogaValida s.dia) then 15 else 10

/-- El último día para responder. -/
def ultimoDiaParaResponder (s : Solicitud) : Nat := s.dia + diasParaResponder s

/-- Si la respuesta del día `respuesta` llegó a tiempo. -/
def respondidaATiempo (s : Solicitud) (respuesta : Nat) : Bool :=
  dentroDelPlazo (diasParaResponder s) s.dia respuesta

/-- Nunca hay menos de diez días ni más de quince. -/
theorem entre_diez_y_quince (s : Solicitud) :
    10 ≤ diasParaResponder s ∧ diasParaResponder s ≤ 15 := by
  simp only [diasParaResponder]
  split <;> omega

theorem respondidaATiempo_iff (s : Solicitud) (r : Nat) :
    respondidaATiempo s r = true ↔ s.dia ≤ r ∧ r ≤ ultimoDiaParaResponder s :=
  dentroDelPlazo_iff _ _ _

/-- Una prórroga que no se informó a la persona solicitante no alarga el plazo. -/
theorem prorroga_no_informada_no_cuenta (d : Nat) (j : Bool) :
    diasParaResponder ⟨d, some ⟨j, none⟩⟩ = 10 := by
  simp [diasParaResponder, prorrogaValida]

/-- Tampoco la alarga una prórroga sin justificar. -/
theorem prorroga_sin_justificar_no_cuenta (d : Nat) (i : Option Nat) :
    diasParaResponder ⟨d, some ⟨false, i⟩⟩ = 10 := by
  simp [diasParaResponder, prorrogaValida]

/-- El mismo día y el día diez están a tiempo; el once, no. -/
example : respondidaATiempo ⟨3, none⟩ 3 = true ∧ respondidaATiempo ⟨3, none⟩ 13 = true ∧
    respondidaATiempo ⟨3, none⟩ 14 = false := by decide

/-- Informada el día diez, la prórroga vale hasta el quince. Informada el once, llega tarde. -/
example : respondidaATiempo ⟨0, some ⟨true, some 10⟩⟩ 15 = true ∧
    respondidaATiempo ⟨0, some ⟨true, some 10⟩⟩ 16 = false ∧
    respondidaATiempo ⟨0, some ⟨true, some 11⟩⟩ 11 = false := by decide

/-- Lo que se responde a tiempo contando días de calendario también está a tiempo si los días se
cuentan como hábiles (I-3501). El término de `COGEP.enTermino` empieza al día siguiente, y por eso se
pide que la respuesta no sea del mismo día. -/
theorem a_tiempo_tambien_en_termino (cal : Calendario) (s : Solicitud) {r : Nat} (hr : s.dia < r)
    (h : respondidaATiempo s r = true) : enTermino cal (diasParaResponder s) s.dia r = true := by
  apply plazo_dentro_de_termino
  have := (respondidaATiempo_iff s r).mp h
  simp only [ultimoDiaParaResponder] at this
  simp only [enPlazo, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Dónde difieren las dos lecturas: una solicitud del lunes (día 0) respondida el lunes de dos semanas
después (día 14) está fuera del plazo de calendario y dentro del término de diez días hábiles. -/
example : respondidaATiempo ⟨0, none⟩ 14 = false ∧ enTermino (semanaHabil []) 10 0 14 = true := by
  decide

/-! ## Art. 4, numeral 3: qué es una denegación -/

/-- Lo que contesta la entidad. -/
inductive Contenido where
  | rechazoExpreso
  /-- Entrega la información. Si es inexacta o falsa entra como dato (I-3511). -/
  | entrega (inexactaOFalsa : Bool)
  deriving Repr, DecidableEq

/-- Una contestación y su día. -/
structure Contestacion where
  dia : Nat
  contenido : Contenido
  deriving Repr

/-- Art. 4, numeral 3: "Es la falta de respuesta de una solicitud de acceso a la información pública en
el plazo señalado por la ley, el rechazo expreso a la solicitud o la respuesta inexacta o falsa
entregada por los sujetos obligados".

Dice si, vista el día `hoy`, la solicitud está denegada. Una contestación posterior a `hoy` todavía no
cuenta, y una anterior a la solicitud no la contesta. La que llega después del plazo no borra la
denegación (I-3504). -/
def esDenegacion (s : Solicitud) (c : Option Contestacion) (hoy : Nat) : Bool :=
  match c with
  | none => decide (ultimoDiaParaResponder s < hoy)
  | some c =>
    if hoy < c.dia ∨ c.dia < s.dia then decide (ultimoDiaParaResponder s < hoy)
    else match c.contenido with
      | .rechazoExpreso => true
      | .entrega inexactaOFalsa => inexactaOFalsa || !respondidaATiempo s c.dia

/-- El silencio es denegación desde el día siguiente al vencimiento, y no antes. -/
theorem silencio_iff (s : Solicitud) (hoy : Nat) :
    esDenegacion s none hoy = true ↔ ultimoDiaParaResponder s < hoy := by
  simp [esDenegacion]

/-- Quien entrega a tiempo información exacta nunca deniega, se mire el día que se mire. -/
theorem entrega_exacta_a_tiempo_no_deniega (s : Solicitud) (d hoy : Nat)
    (h : respondidaATiempo s d = true) : esDenegacion s (some ⟨d, .entrega false⟩) hoy = false := by
  have := (respondidaATiempo_iff s d).mp h
  simp only [esDenegacion]
  split
  · simp only [decide_eq_false_iff_not]
    omega
  · simp [h]

/-- Una contestación con fecha anterior a la solicitud equivale al silencio. -/
theorem contestacion_previa_no_cuenta (s : Solicitud) (c : Contestacion) (hoy : Nat)
    (h : c.dia < s.dia) : esDenegacion s (some c) hoy = esDenegacion s none hoy := by
  simp [esDenegacion, h]

/-- Una denegación no se borra con el paso de los días: tampoco cuando llega una respuesta tardía. -/
theorem denegacion_no_se_borra (s : Solicitud) (c : Option Contestacion) {hoy luego : Nat}
    (hl : hoy ≤ luego) (h : esDenegacion s c hoy = true) : esDenegacion s c luego = true := by
  cases c with
  | none =>
    simp only [esDenegacion, decide_eq_true_eq] at *
    omega
  | some c =>
    obtain ⟨d, k⟩ := c
    simp only [esDenegacion] at *
    by_cases h₁ : hoy < d ∨ d < s.dia
    · simp only [h₁, ite_true, decide_eq_true_eq] at h
      by_cases h₂ : luego < d ∨ d < s.dia
      · simp only [h₂, ite_true, decide_eq_true_eq]
        omega
      · have hf : respondidaATiempo s d = false := by
          rw [Bool.eq_false_iff]
          intro ht
          have := (respondidaATiempo_iff s d).mp ht
          omega
        simp only [h₂, ite_false]
        cases k <;> simp [hf]
    · have h₂ : ¬ (luego < d ∨ d < s.dia) := by omega
      simp only [h₁, h₂, ite_false] at *
      exact h

/-- El rechazo expreso es denegación desde el día en que se da, sin esperar a que venza el plazo. -/
example : esDenegacion ⟨0, none⟩ (some ⟨3, .rechazoExpreso⟩) 3 = true ∧
    esDenegacion ⟨0, none⟩ (some ⟨3, .rechazoExpreso⟩) 2 = false := by decide

/-! ## Art. 36: qué abre una denegación -/

/-- Art. 36: "La denegación de acceso a la información o la falta de contestación a la solicitud por
parte de los sujetos obligados en disposición a la presente Ley, dará lugar a la gestión oficiosa, así
como a la acción constitucional dispuesta en la Ley Orgánica de Garantías Jurisdiccionales y Control
Constitucional". La solicitud, vista como el pedido del que trata la LOGJCC. Que
la persona crea incompleta la información entra como dato: el Art. 4, numeral 3, no la llama denegación,
pero la LOGJCC también abre la acción en ese caso. -/
def comoPedido (s : Solicitud) (c : Option Contestacion) (creeIncompleta : Bool) (hoy : Nat) :
    LOGJCC.PedidoInformacion where
  denegadaExpresaOTacitamente := esDenegacion s c hoy
  incompletaOAlterada := creeIncompleta
  negadoAccesoALasFuentes := false
  negadaPorReserva := false

/-- Toda denegación de la LOTAIP basta para la acción de acceso a la información de la LOGJCC. -/
theorem denegacion_abre_la_accion (s : Solicitud) (c : Option Contestacion) (i : Bool) (hoy : Nat)
    (h : esDenegacion s c hoy = true) :
    LOGJCC.procedeAccesoInformacion (comoPedido s c i hoy) = true := by
  simp [LOGJCC.procedeAccesoInformacion, comoPedido, h]

/-- Al revés no vale: una entrega puntual que se cree incompleta abre la acción sin ser denegación. -/
example : esDenegacion ⟨0, none⟩ (some ⟨5, .entrega false⟩) 5 = false ∧
    LOGJCC.procedeAccesoInformacion
      (comoPedido ⟨0, none⟩ (some ⟨5, .entrega false⟩) true 5) = true := by decide

end LeyesEcuador.LOTAIP
