import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Ninez.ConaAdopcionRequisitos

/-!
# Adoptabilidad e investigación familiar (Código de la Niñez y Adolescencia, Arts. 158 a 158.5 y 268 a 270)

Autor: Daniel Sánchez

Cuándo un juez puede declarar que un niño, niña o adolescente está en aptitud legal de ser adoptado
(Art. 158), qué juez lo hace (Arts. 158.1 y 158.2), el trámite cuando los progenitores consienten
(Art. 158.5), la investigación para ubicar a la familia (Art. 269) y la reinserción (Art. 270). Es
el texto de la Ley para la Agilización de la Adopción, publicada el 14 de agosto de 2026.

Los "términos" corren en días hábiles y los "plazos" en días de calendario, como en el COGEP.
-/

namespace LeyesEcuador.Ninez

open CodigoCivil (Consanguinidad)
open COGEP (Calendario enTermino enPlazo semanaHabil)

/-! ## Art. 158: aptitud legal -/

/-- Los cuatro casos del Art. 158, en su orden. -/
inductive CasoDeAdoptabilidad where
  /-- 1. "Orfandad respecto de ambos progenitores". -/
  | orfandad
  /-- 2. No se sabe quiénes son sus progenitores o sus parientes. -/
  | familiaIndeterminada
  /-- 3. Privación de la patria potestad. -/
  | privacionDeLaPatriaPotestad
  /-- 4. Consentimiento de los progenitores. -/
  | consentimiento
  deriving Repr, DecidableEq

/-- Un pariente ubicado por la investigación. -/
structure ParienteUbicado where
  parentesco : Consanguinidad
  /-- Puede asumir "de manera permanente y estable su cuidado y protección". -/
  puedeAsumirElCuidado : Bool
  deriving Repr, DecidableEq

/-- Art. 158: basta un pariente "hasta el tercer grado de consanguinidad" que pueda asumir el
cuidado. "No se presumirá la idoneidad de parientes por la sola existencia de vínculo biológico". -/
def hayParienteQueCuide (ps : List ParienteUbicado) : Bool :=
  ps.any (fun p => decide (p.parentesco.grado ≤ 3) && p.puedeAsumirElCuidado)

/-- Art. 158, numeral 2: "Imposibilidad de determinar quiénes son sus progenitores o, en su caso,
sus parientes hasta el tercer grado de consanguinidad". Numeral 3: "Privación de la patria potestad
a ambos progenitores o al único progenitor que conste registrado en el certificado de nacimiento".
Y: "En los casos de los numerales 1, 3 y 4 el juez declarará la adoptabilidad siempre que, además de
las circunstancias allí descritas, el niño, niña o adolescente carezca de otros parientes hasta el
tercer grado de consanguinidad, que puedan asumir de manera permanente y estable su cuidado y
protección." La resolución "deberá estar motivada". `caso` es `none` si no se probó ninguno.

Art. 158.1: en los numerales 1 y 2 la declaratoria cabe "cuando de la investigación realizada por la
Policía Especializada para Niños, Niñas y Adolescentes, no se hubiere identificado ni ubicado a
parientes hasta el tercer grado de consanguinidad que puedan asumir la tutela". Así, la falta de un
pariente que cuide se exige en los cuatro casos. -/
def puedeDeclararseAdoptable (caso : Option CasoDeAdoptabilidad) (parientes : List ParienteUbicado)
    (evaluacionIndividualizada motivada : Bool) : Bool :=
  evaluacionIndividualizada && motivada &&
    match caso with
    | none => false
    | some _ => !hayParienteQueCuide parientes

/-- La orfandad sola no basta: una abuela que puede cuidar impide la adoptabilidad. -/
example :
    puedeDeclararseAdoptable (some .orfandad) [⟨CodigoCivil.nietoYAbuelo, true⟩] true true = false ∧
    puedeDeclararseAdoptable (some .orfandad) [⟨CodigoCivil.nietoYAbuelo, false⟩] true true = true ∧
    puedeDeclararseAdoptable (some .orfandad) [⟨CodigoCivil.primosHermanos, true⟩] true true = true := by
  decide

/-- Tampoco hay adoptabilidad si no se sabe quiénes son los progenitores, pero la investigación ubicó
a una abuela que puede asumir la tutela. -/
example :
    puedeDeclararseAdoptable (some .familiaIndeterminada) [⟨CodigoCivil.nietoYAbuelo, true⟩] true true
      = false ∧
    puedeDeclararseAdoptable (some .familiaIndeterminada) [] true true = true := by decide

/-- Un pariente hasta el tercer grado que pueda cuidar impide la adoptabilidad en cualquier caso. -/
theorem pariente_que_cuida_impide (c : Option CasoDeAdoptabilidad) (ps : List ParienteUbicado)
    (e m : Bool) (h : hayParienteQueCuide ps = true) : puedeDeclararseAdoptable c ps e m = false := by
  cases c <;> simp [puedeDeclararseAdoptable, h]

/-- Ni la pobreza ni ninguna otra situación fuera de los cuatro casos permite declarar la
adoptabilidad. -/
theorem sin_caso_no_hay_adoptabilidad (ps : List ParienteUbicado) (e m : Bool) :
    puedeDeclararseAdoptable none ps e m = false := by
  cases e <;> cases m <;> rfl

/-- El Art. 113 y el Art. 158, numeral 3, piden lo mismo a los parientes: que ninguno hasta el
tercer grado pueda hacerse cargo. -/
theorem art113_como_art158 (ps : List ParienteUbicado) :
    (ps.map (fun p => (p.parentesco, p.puedeAsumirElCuidado))).all
        (fun p => decide (3 < p.1.grado) || !p.2) = !hayParienteQueCuide ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [hayParienteQueCuide, List.any_cons, List.map_cons, List.all_cons, Bool.not_or] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : p.parentesco.grado ≤ 3
    · have : ¬ 3 < p.parentesco.grado := by omega
      simp [h, this]
    · have : 3 < p.parentesco.grado := by omega
      simp [h, this]

/-! ## Arts. 158.1 y 158.2: quién resuelve -/

inductive JuezDeLaAdoptabilidad where
  | elDeLaMedidaDeProteccion
  | elDeLaPrivacionDeLaPatriaPotestad
  | elDelDomicilioDelNino
  deriving Repr, DecidableEq

/-- Art. 158.1: en los números 1 y 2, "la misma jueza o juez que conoció el proceso de medida
judicial de protección"; en el número 3, "la misma jueza o juez que conoce el proceso de privación
de la patria potestad". Art. 158.2: en el caso 4, "la jueza o juez del lugar del domicilio de la
niña, niño o adolescente." -/
def juezCompetente : CasoDeAdoptabilidad → JuezDeLaAdoptabilidad
  | .orfandad | .familiaIndeterminada => .elDeLaMedidaDeProteccion
  | .privacionDeLaPatriaPotestad => .elDeLaPrivacionDeLaPatriaPotestad
  | .consentimiento => .elDelDomicilioDelNino

/-- Solo el consentimiento abre un proceso nuevo; en los demás casos decide quien ya conocía el
asunto. -/
theorem proceso_nuevo_solo_por_consentimiento (c : CasoDeAdoptabilidad) :
    juezCompetente c = .elDelDomicilioDelNino ↔ c = .consentimiento := by
  cases c <;> decide

/-- Art. 158: el juez debe notificar a la Unidad Técnica de Adopciones "en el plazo máximo de diez
dias contados desde que la resolución quedó ejecutoriada." -/
def notificacionALaUnidadATiempo (ejecutoria notificacion : Nat) : Bool :=
  enPlazo 10 ejecutoria notificacion

/-! ## Art. 158.5: trámite por consentimiento -/

/-- Fechas del trámite, en días de un mismo calendario. -/
structure TramitePorConsentimiento where
  peticion : Nat
  calificacion : Nat
  reconocimientoDeFirma : Nat
  audiencia : Nat
  deriving Repr

/-- Art. 158.5: "En el término de tres días, la jueza o juez calificará la petición, dispondrá a los
comparecientes que en el término de tres días realicen el reconocimiento de su firma y rúbrica". La
audiencia "deberá realizarse en el término máximo de quince días contados desde que el o los
peticionarios reconocieron su firma y rúbrica." -/
def tramiteATiempo (cal : Calendario) (t : TramitePorConsentimiento) : Bool :=
  enTermino cal 3 t.peticion t.calificacion &&
    enTermino cal 3 t.calificacion t.reconocimientoDeFirma &&
    enTermino cal 15 t.reconocimientoDeFirma t.audiencia

/-- Petición el lunes 0, calificación el jueves 3, firmas el martes 8 y audiencia el martes 29: el
último día de cada término. Un día más tarde ya no llega. -/
example : tramiteATiempo (semanaHabil []) ⟨0, 3, 8, 29⟩ = true ∧
    tramiteATiempo (semanaHabil []) ⟨0, 3, 8, 30⟩ = false := by decide

/-- Resultado de la audiencia. -/
inductive ResultadoPorConsentimiento where
  | noProcede
  | tutelaAUnPariente
  | adoptabilidad
  deriving Repr, DecidableEq

/-- Art. 158.5: si se ubica a parientes hasta el tercer grado "y alguno de ellos expresa su
disposición de encargarse del cuidado, se le confiará la tutela de la niña, niño o adolescente. En
caso contrario, la jueza o juez resolverá la declaratoria de adoptabilidad". Todo eso, "si estos
ratifican su decisión". Para dar la tutela, el pariente debe además poder asumir el cuidado, como
piden los Arts. 158 y 270 (I-1921). -/
def resolverPorConsentimiento (ratifican : Bool) (dispuestos : List ParienteUbicado) :
    ResultadoPorConsentimiento :=
  if !ratifican then .noProcede
  else if hayParienteQueCuide dispuestos then .tutelaAUnPariente
  else .adoptabilidad

/-- Si los progenitores se arrepienten en la audiencia, no hay adoptabilidad. -/
theorem sin_ratificacion_no_procede (ps : List ParienteUbicado) :
    resolverPorConsentimiento false ps = .noProcede := rfl

/-- La tutela a un pariente y la adoptabilidad se excluyen, igual que en el Art. 158. -/
theorem adoptabilidad_como_art158 (ps : List ParienteUbicado) :
    resolverPorConsentimiento true ps = .adoptabilidad ↔
      puedeDeclararseAdoptable (some .consentimiento) ps true true = true := by
  simp only [resolverPorConsentimiento, puedeDeclararseAdoptable]
  cases hayParienteQueCuide ps <;> simp

/-! ## Arts. 268 a 270: investigación y reinserción -/

/-- Art. 269: el informe se presenta "en el plazo máximo de dos meses, contados desde que la jueza o
juez ordene" la investigación. El juez "podrá prorrogar este plazo una sola vez y por un período no
mayor a un mes". `prorrogaMeses` es `none` si no hubo prórroga. Meses completos. -/
def informeDeInvestigacionATiempo (meses diasSueltos : Nat) (prorroga : Bool) : Bool :=
  !masDeMeses (if prorroga then 3 else 2) meses diasSueltos

example : informeDeInvestigacionATiempo 2 0 false = true ∧ informeDeInvestigacionATiempo 2 1 false = false ∧
    informeDeInvestigacionATiempo 2 20 true = true ∧ informeDeInvestigacionATiempo 3 1 true = false := by
  decide

/-- Lo que mira el juez para devolver a un niño, niña o adolescente a su familia. -/
structure Reinsercion where
  conviene : Bool
  /-- "relación afectiva", entorno y aptitud para cuidar, valorados en el caso. -/
  entornoIdoneo : Bool
  separadoPorActosContraSuIntegridadSexual : Bool
  deriving Repr

/-- Art. 270: "En ningún caso se presumirá la idoneidad del entorno familiar únicamente por la
existencia de un vínculo biológico." Y: "No prevalecerá el entorno familiar cuando ello sea
contrario al interés superior del niño, niña o adolescente." Tampoco cabe si fue separado "por actos
que atentan contra su integridad sexual o reproductiva." -/
def reinsercionProcede (r : Reinsercion) : Bool :=
  r.conviene && r.entornoIdoneo && !r.separadoPorActosContraSuIntegridadSexual

theorem abuso_sexual_impide_reinsercion (r : Reinsercion)
    (h : r.separadoPorActosContraSuIntegridadSexual = true) : reinsercionProcede r = false := by
  simp [reinsercionProcede, h]

inductive EstadoDeReinsercion where
  | enCurso
  | reinsertado
  | debeDeclararseAdoptabilidad
  deriving Repr, DecidableEq

/-- Art. 270: "Si dentro del plazo señalado, no cabe la reinserción de la niña, niño o adolescente,
por no ser conveniente a su interés superior, se declarará su adoptabilidad, conforme lo establecido
en este Código." El plazo del mismo artículo es de seis meses. -/
def estadoDeReinsercion (meses diasSueltos : Nat) (seLogro : Bool) : EstadoDeReinsercion :=
  if seLogro then .reinsertado
  else if masDeMeses 6 meses diasSueltos then .debeDeclararseAdoptabilidad
  else .enCurso

example : estadoDeReinsercion 6 0 false = .enCurso ∧
    estadoDeReinsercion 6 1 false = .debeDeclararseAdoptabilidad := by decide

end LeyesEcuador.Ninez
