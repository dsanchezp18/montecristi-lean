import LeyesEcuador.COGEP.Terminos

/-!
# Glosas y órdenes de reintegro (Ley Orgánica de la Contraloría General del Estado, Arts. 53, 56 y 90)

Autor: Daniel Sánchez

La responsabilidad civil culposa se establece con una glosa (predeterminación),
que se contesta en sesenta días, o con una orden de reintegro, si hubo un pago
indebido, que se cumple en noventa. La Contraloría tiene ciento ochenta días para
confirmar o desvanecer la glosa.

Son plazos: corren en días de calendario, pero los de los Arts. 53 y 56 empiezan
en el día hábil siguiente a la notificación. El modelo cuenta ese día como el
primero (I-2814).

La Corte Nacional fijó que los ciento ochenta días del Art. 56 son un plazo fatal:
una resolución posterior es nula (Resolución 12-2021, R.O.-4S. 573, 9-XI-2021).
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.COGEP

/-! ## Art. 90: cómo se notifica y desde cuándo corre el plazo -/

/-- Formas de notificar, en el orden en que la ley las admite. -/
inductive FormaDeNotificar where
  | correoElectronico
  /-- El que da la Contraloría, si la persona lo tiene. -/
  | casilleroElectronico
  | personalOPorBoleta
  | prensa
  deriving Repr, DecidableEq

/-- Art. 90: las notificaciones se harán "en el correo electrónico constante en el Acuerdo
de uso de Medios o Servicios Electrónicos o contratos celebrados con el Estado". "También
podrá notificarse en el casillero electrónico provisto por la Contraloría General del
Estado, en caso de tenerlo." "En caso de desconocerse el domicilio electrónico para la
notificación electrónica, podrá realizarse la notificación personal o por boleta y ante la
falta de esto, se notificará por la prensa". Quien tiene casillero tiene un domicilio
electrónico conocido (I-2824). -/
def formaQueCorresponde (seConoceElCorreo tieneCasillero seConoceElDomicilio : Bool) :
    FormaDeNotificar :=
  if seConoceElCorreo then .correoElectronico
  else if tieneCasillero then .casilleroElectronico
  else if seConoceElDomicilio then .personalOPorBoleta
  else .prensa

/-- La prensa es el último recurso: solo cabe si no se conoce el correo ni el domicilio y la
persona no tiene casillero. -/
theorem prensa_solo_al_final (c k d : Bool) :
    formaQueCorresponde c k d = .prensa ↔ c = false ∧ k = false ∧ d = false := by
  cases c <;> cases k <;> cases d <;> simp [formaQueCorresponde]

/-- Sin correo conocido y con casillero, se notifica en el casillero. -/
example : formaQueCorresponde false true false = .casilleroElectronico := by decide

/-- Lo que debe constar en el expediente sobre una notificación electrónica. -/
structure ConstanciaDeNotificacion where
  transmisionYRecepcion : Bool
  fechaYHora : Bool
  contenidoIntegro : Bool
  identificaRemitenteYDestinatario : Bool
  firmaElectronica : Bool
  deriving Repr, DecidableEq

/-- Art. 90: la notificación vale si consta "la transmisión y recepción de la
notificación, de su fecha y hora, del contenido íntegro de la comunicación y se identifique
fidedignamente al remitente y al destinatario". "Toda notificación electrónica deberá estar
firmada electrónicamente." -/
def notificacionElectronicaValida (c : ConstanciaDeNotificacion) : Bool :=
  c.transmisionYRecepcion && c.fechaYHora && c.contenidoIntegro &&
    c.identificaRemitenteYDestinatario && c.firmaElectronica

/-- Primer día hábil desde el día `d`, mirando hasta `n` días adelante. -/
def primerHabilDesde (cal : Calendario) (d : Nat) : Nat → Nat
  | 0 => d
  | n + 1 => if cal d then d else primerHabilDesde cal (d + 1) n

theorem primerHabilDesde_ge (cal : Calendario) (d n : Nat) : d ≤ primerHabilDesde cal d n := by
  induction n generalizing d with
  | zero => exact Nat.le_refl d
  | succ n ih =>
    simp only [primerHabilDesde]
    split
    · exact Nat.le_refl d
    · have := ih (d + 1)
      omega

/-- Art. 90: si la notificación es en persona, por correo electrónico o por boleta, el
plazo del Art. 53 "se contará desde el día hábil siguiente. Si se efectuare por publicación
por la prensa, ocho días después de la fecha de la publicación por la prensa". Primer día
del plazo (I-2814). El casillero electrónico sigue la regla del correo. Se busca un día hábil
en los treinta siguientes. -/
def primerDiaDelPlazo (cal : Calendario) (forma : FormaDeNotificar) (notificacion : Nat) : Nat :=
  match forma with
  | .prensa => notificacion + 8
  | _ => primerHabilDesde cal (notificacion + 1) 30

/-- El plazo nunca empieza el mismo día de la notificación. -/
theorem no_empieza_el_mismo_dia (cal : Calendario) (f : FormaDeNotificar) (n : Nat) :
    n < primerDiaDelPlazo cal f n := by
  cases f <;> simp only [primerDiaDelPlazo]
  · have := primerHabilDesde_ge cal (n + 1) 30
    omega
  · have := primerHabilDesde_ge cal (n + 1) 30
    omega
  · have := primerHabilDesde_ge cal (n + 1) 30
    omega
  · omega

/-- Último día de un plazo de `dias` cuyo primer día se da. -/
def ultimoDiaDelPlazo (primerDia dias : Nat) : Nat := primerDia + dias - 1

/-- Un acto del día `acto` llega dentro de un plazo de `dias` notificado el día
`notificacion`. -/
def dentroDelPlazo (cal : Calendario) (forma : FormaDeNotificar) (dias notificacion acto : Nat) :
    Bool :=
  decide (notificacion ≤ acto) &&
    decide (acto ≤ ultimoDiaDelPlazo (primerDiaDelPlazo cal forma notificacion) dias)

/-- Empezar en el día hábil siguiente solo puede favorecer a quien tiene el plazo: todo lo
que llega contando desde el día siguiente a la notificación llega también con esta
cuenta. -/
theorem dia_habil_siguiente_no_acorta (cal : Calendario) (f : FormaDeNotificar) {dias n a : Nat}
    (h : enPlazo dias n a = true) : dentroDelPlazo cal f dias n a = true := by
  have hp := no_empieza_el_mismo_dia cal f n
  simp only [enPlazo, dentroDelPlazo, ultimoDiaDelPlazo, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, decide_eq_true ?_⟩
  omega

/-- Un plazo de más días admite todo lo que admite uno de menos. -/
theorem mas_dias_no_acortan (cal : Calendario) (f : FormaDeNotificar) {d₁ d₂ n a : Nat}
    (hd : d₁ ≤ d₂) (h : dentroDelPlazo cal f d₁ n a = true) : dentroDelPlazo cal f d₂ n a = true := by
  simp only [dentroDelPlazo, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, decide_eq_true ?_⟩
  have h2 := of_decide_eq_true h.2
  simp only [ultimoDiaDelPlazo] at h2 ⊢
  omega

/-! ## Art. 53, numeral 1: contestar la glosa -/

/-- Art. 53, numeral 1: a las personas implicadas se les concede "el plazo de sesenta días
para que las contesten y presenten las pruebas correspondientes". -/
def contestaGlosaATiempo (cal : Calendario) (forma : FormaDeNotificar) (notificacion
    contestacion : Nat) : Bool :=
  dentroDelPlazo cal forma 60 notificacion contestacion

set_option maxRecDepth 4000 in
/-- Una glosa notificada un viernes (día 4) empieza a correr el lunes (día 7) y se contesta
hasta el día 66; contestarla el mismo viernes también vale. Notificada el lunes 0, empieza el
martes y vence el día 60. -/
example : contestaGlosaATiempo (semanaHabil []) .correoElectronico 4 4 = true ∧
    contestaGlosaATiempo (semanaHabil []) .correoElectronico 4 66 = true ∧
    contestaGlosaATiempo (semanaHabil []) .correoElectronico 4 67 = false ∧
    contestaGlosaATiempo (semanaHabil []) .correoElectronico 0 60 = true ∧
    contestaGlosaATiempo (semanaHabil []) .correoElectronico 0 61 = false := by decide

/-! ## Art. 53, numeral 2: pago indebido y orden de reintegro -/

/-- Un desembolso de una entidad del Estado. -/
structure Desembolso where
  tieneFundamentoLegalOContractual : Bool
  /-- El beneficiario entregó el bien, hizo la obra o prestó el servicio. -/
  cumplio : Bool
  /-- Cumplió solo una parte. -/
  cumplioSoloParcialmente : Bool
  deriving Repr, DecidableEq

/-- Art. 53, numeral 2: es pago indebido "cualquier desembolso que se realizare sin
fundamento legal o contractual o sin que el beneficiario hubiere entregado el bien,
realizado la obra, o prestado el servicio, o la hubiere cumplido sólo parcialmente". -/
def esPagoIndebido (d : Desembolso) : Bool :=
  !d.tieneFundamentoLegalOContractual || !d.cumplio || d.cumplioSoloParcialmente

/-- Un pago con contrato y con obra terminada a medias es indebido. -/
example : esPagoIndebido ⟨true, true, true⟩ = true ∧ esPagoIndebido ⟨true, true, false⟩ = false := by
  decide

/-- Art. 53, numeral 2: notificada la orden, corre "el plazo improrrogable de noventa días
para que efectúen el reintegro". "Sin perjuicio de lo expresado, en el transcurso de dicho
plazo, los sujetos de la responsabilidad podrán solicitar a la Contraloría General del
Estado la reconsideración". El mismo plazo vale para pagar y para pedir. -/
def reintegraOPideReconsideracionATiempo (cal : Calendario) (forma : FormaDeNotificar)
    (notificacion acto : Nat) : Bool :=
  dentroDelPlazo cal forma 90 notificacion acto

/-- Art. 53, numeral 2: la Contraloría se pronuncia sobre la reconsideración "en el plazo de
treinta días contados a partir de la recepción de la petición y su resolución será
definitiva, pero podrá impugnarse en la vía contencioso administrativa". -/
def reconsideracionResueltaATiempo (recepcion resolucion : Nat) : Bool :=
  enPlazo 30 recepcion resolucion

example : reconsideracionResueltaATiempo 0 0 = true ∧ reconsideracionResueltaATiempo 0 30 = true ∧
    reconsideracionResueltaATiempo 0 31 = false := by decide

/-- Quien recibe una orden de reintegro tiene más tiempo que quien recibe una glosa: lo que
llega dentro de los sesenta días llega dentro de los noventa. -/
theorem reintegro_da_mas_tiempo (cal : Calendario) (f : FormaDeNotificar) (n a : Nat)
    (h : contestaGlosaATiempo cal f n a = true) :
    reintegraOPideReconsideracionATiempo cal f n a = true :=
  mas_dias_no_acortan cal f (by decide) h

/-! ## Art. 56: plazo para resolver la glosa -/

/-- Día de la última notificación entre varios responsables. -/
def ultimaNotificacion (primera : Nat) (otras : List Nat) : Nat := otras.foldl max primera

/-- Art. 56: la resolución se expide "dentro del plazo de ciento ochenta días, contado desde
el día hábil siguiente al de la notificación de la predeterminación". Si hay responsables
solidarios, "el plazo anterior se contará desde la última fecha de la notificación". Fuera
de ese plazo caducó la competencia para determinar (Resolución 12-2021 de la Corte
Nacional). -/
def glosaResueltaConCompetencia (cal : Calendario) (primera : Nat) (otras : List Nat)
    (resolucion : Nat) : Bool :=
  dentroDelPlazo cal .correoElectronico 180 (ultimaNotificacion primera otras) resolucion

set_option maxRecDepth 8000 in
/-- Con un solo responsable notificado el lunes 0, el último día es el 180. Si otro
solidario se notifica el día 28, es el 208. -/
example : glosaResueltaConCompetencia (semanaHabil []) 0 [] 180 = true ∧
    glosaResueltaConCompetencia (semanaHabil []) 0 [] 181 = false ∧
    glosaResueltaConCompetencia (semanaHabil []) 0 [28] 208 = true := by decide

/-- Lo que la Contraloría hace con el monto de la glosa. -/
inductive ResultadoDeLaGlosa where
  | confirmada
  | confirmadaEnParte
  | desvanecida
  deriving Repr, DecidableEq

/-- Art. 56: la resolución original "confirmará o desvanecerá total o parcialmente la
predeterminación de responsabilidad civil culposa". Con un monto confirmado mayor que el
glosado no hay resultado posible: la resolución no puede agravar la glosa. -/
def resultadoDeLaGlosa (glosado confirmado : Nat) : Option ResultadoDeLaGlosa :=
  if glosado < confirmado then none
  else if confirmado = 0 then some .desvanecida
  else if confirmado = glosado then some .confirmada
  else some .confirmadaEnParte

/-- Todo resultado posible confirma a lo sumo lo que se glosó. -/
theorem no_se_agrava_la_glosa (g c : Nat) :
    (resultadoDeLaGlosa g c).isSome = true ↔ c ≤ g := by
  unfold resultadoDeLaGlosa
  by_cases h : g < c
  · simp [h]
  · simp only [h, ↓reduceIte]
    constructor
    · intro _; omega
    · intro _; split <;> (try split) <;> rfl

example : resultadoDeLaGlosa 50000 20000 = some .confirmadaEnParte ∧
    resultadoDeLaGlosa 50000 0 = some .desvanecida ∧ resultadoDeLaGlosa 50000 60000 = none := by
  decide

/-! ## Art. 90: personas vinculadas que aparecen tarde -/

/-- Art. 90: los plazos para resolver se prorrogan "previa la decisión motivada del Contralor
General del Estado, por el tiempo necesario para garantizar el cumplimiento de las garantías
del debido proceso", para quien no fue notificado desde el principio porque "no era
previsible su participación o responsabilidad". No alcanza a los términos que la ley declara
improrrogables, como los del Art. 26 (I-2815). -/
def puedeProrrogarse (vinculadoImprevisto decisionMotivadaDelContralor
    laLeyLoDeclaraImprorrogable : Bool) : Bool :=
  vinculadoImprevisto && decisionMotivadaDelContralor && !laLeyLoDeclaraImprorrogable

example : puedeProrrogarse true true true = false := by decide

end LeyesEcuador.Contraloria
