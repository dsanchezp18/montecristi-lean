import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoDemocracia.ConsultasYRevocatoria

/-!
# Revocatoria del mandato (Ley Orgánica de Participación Ciudadana, Arts. 25 a 28)

Autor: Daniel Sánchez

Cuándo y quién puede pedir la revocatoria, cuántas firmas necesita según el tamaño de la
circunscripción, cuánto tiempo hay para reunirlas y con cuántos votos se aprueba. La ley
reformatoria de 2011 (R.O. 445, 11-V-2011) reescribió los Arts. 25, 26 y 27. La votación se prueba
igual a la del Art. 106 de la Constitución y a la del Código de la Democracia; las firmas no
coinciden con el mínimo del Art. 105 de la Constitución, y aquí se mide la diferencia.

Los porcentajes van en centésimas de punto, como en `respaldoMinimo`: 1750 es 17,5 %.
-/

namespace LeyesEcuador.ParticipacionCiudadana

open LeyesEcuador.Constitucion

/-! ## Art. 25: oportunidad y legitimación -/

/-- Lo que el Art. 25 mira en una solicitud de revocatoria. -/
structure SolicitudRevocatoria where
  /-- Año de gestión en curso, contado desde 1. -/
  anio : Nat
  /-- Duración del período, en años. -/
  periodo : Nat
  /-- Ya se realizó un proceso de revocatoria en este período de gestión. -/
  yaHuboProceso : Bool
  /-- La persona está empadronada en la circunscripción de la autoridad. -/
  empadronadaEnLaCircunscripcion : Bool
  /-- La misma persona o sujeto político ya pidió esta revocatoria (I-2702). -/
  yaLaSolicito : Bool
  /-- Se alega incumplimiento del plan de trabajo. -/
  incumplePlan : Bool
  /-- Se alega incumplimiento de las disposiciones sobre participación ciudadana. -/
  incumpleParticipacion : Bool
  /-- Se alega incumplimiento de las demás funciones y obligaciones de la Constitución y la ley. -/
  incumpleFunciones : Bool
  deriving Repr

/-- Art. 25: se revoca "por incumplimiento de su plan de trabajo, de las disposiciones legales
relativas a la participación ciudadana y las demás funciones y obligaciones establecidas en la
Constitución de la República y la ley". Basta uno de los tres motivos (I-2703). -/
def motivoDeRevocatoria (s : SolicitudRevocatoria) : Bool :=
  s.incumplePlan || s.incumpleParticipacion || s.incumpleFunciones

/-- Art. 25: "La solicitud de revocatoria del mandato solamente podrá presentarse una vez cumplido
el primer año de gestión y antes del último." Art. 25: "Durante el periodo de gestión de una
autoridad podrá realizarse solo un proceso de revocatoria del mandato." Art. 25: la presentan
"las electoras y electores que estén empadronados en la circunscripción respectiva de la autoridad
a la que se pretende revocar el mandato". Art. 25: "Una persona o sujeto político podrá presentar
por una sola vez la solicitud de revocatoria del mandato." -/
def puedePedirRevocatoria (s : SolicitudRevocatoria) : Bool :=
  revocatoriaEnPlazo s.anio s.periodo && !s.yaHuboProceso && s.empadronadaEnLaCircunscripcion
    && !s.yaLaSolicito && motivoDeRevocatoria s

/-- Quien puede pedir la revocatoria según esta ley cumple también los tiempos del Art. 199 del
Código de la Democracia. -/
theorem pedir_implica_codigo_democracia (s : SolicitudRevocatoria)
    (h : puedePedirRevocatoria s = true) :
    CodigoDemocracia.puedeIniciarRevocatoria s.anio s.periodo s.yaHuboProceso = true := by
  simp only [puedePedirRevocatoria, Bool.and_eq_true] at h
  simp only [CodigoDemocracia.puedeIniciarRevocatoria, CodigoDemocracia.art199_es_art105,
    h.1.1.1.1, h.1.1.1.2, Bool.and_self]

/-- La vuelta no vale. El Art. 105 de la Constitución no pide motivo; la ley, desde 2011, sí: sin
un incumplimiento alegado, la solicitud oportuna de una persona empadronada no procede. -/
theorem sin_motivo_no_procede :
    puedePedirRevocatoria ⟨2, 4, false, true, false, false, false, false⟩ = false ∧
      CodigoDemocracia.puedeIniciarRevocatoria 2 4 false = true := by decide

example : puedePedirRevocatoria ⟨2, 4, false, true, false, true, false, false⟩ = true := by decide
example : puedePedirRevocatoria ⟨1, 4, false, true, false, true, false, false⟩ = false := by decide
example : puedePedirRevocatoria ⟨4, 4, false, true, false, true, false, false⟩ = false := by decide
example : puedePedirRevocatoria ⟨3, 4, false, true, true, true, false, false⟩ = false := by decide

/-! ## Artículo innumerado tras el Art. 25: admisión -/

/-- Artículo innumerado-tras-25-1: "Comprobación de la identidad del proponente y que este en
ejercicio de los derechos de participación". Artículo innumerado-tras-25-1: "Demostración de no
encontrarse incurso en alguna de las causales que lo inhabiliten". Artículo innumerado-tras-25-1:
"La Determinación clara y precisa de los motivos por los cuales se solicita la revocatoria".
El Art. 27 agrega que la motivación no puede atacar el ejercicio de las funciones legales. -/
def solicitudAdmisible (identidadComprobada enEjercicioDeDerechos incursoEnInhabilidad
    motivosClarosYPrecisos cuestionaElCumplimientoDeFunciones : Bool) : Bool :=
  identidadComprobada && enEjercicioDeDerechos && !incursoEnInhabilidad && motivosClarosYPrecisos
    && !cuestionaElCumplimientoDeFunciones

/-- Art. 27: "La motivación no podrá cuestionar el cumplimiento pleno de las funciones y atribuciones que
por ley les corresponde a las autoridades". Una motivación clara que reprocha a la autoridad haber
ejercido sus atribuciones no se admite. -/
example : solicitudAdmisible true true false true false = true ∧
    solicitudAdmisible true true false true true = false := by decide

/-- Artículo innumerado-tras-25-1: a la autoridad "se le otorgará siete días de término para
impugnar en forma documentada la solicitud". -/
def terminoParaImpugnar : Nat := 7

/-- Artículo innumerado-tras-25-1: "El CNE tendrá un término de siete días para admitir o negar la
solicitud de revocatoria presentada." -/
def terminoParaAdmitir : Nat := 7

/-- Art. 27: "dentro del término de quince días, el Consejo Nacional Electoral resolverá la
admisión a trámite de la solicitud presentada procediendo a entregar los formularios". -/
def terminoParaEntregarFormularios : Nat := 15

/-- Los tres términos encajan: siete días para impugnar y siete para resolver dejan un día hábil
de los quince que el Art. 27 da para resolver y entregar los formularios (I-2704). -/
theorem admision_cabe_en_quince_dias :
    terminoParaImpugnar + terminoParaAdmitir + 1 = terminoParaEntregarFormularios := rfl

/-! ## Art. 26: firmas -/

/-- Art. 26: "La solicitud de revocatoria deberá tener un respaldo proporcional al número de los
electores inscritos en el padrón de la correspondiente circunscripción".

* Art. 26, literal a): "El veinticinco por ciento (25%) de respaldos para las circunscripciones de
  hasta 5.000 electores".
* Art. 26, literal b): "El veinte por ciento (20%) de respaldos para las circunscripciones de 5.001
  hasta 10.000 electores".
* Art. 26, literal c): "El diecisiete punto cinco por ciento (17,5%) de respaldos para las
  circunscripciones de 10.001 hasta 50.000 electores".
* Art. 26, literal d): "El quince por ciento (15%) respaldos para las circunscripciones electorales
  de 50.001 a 150.000 electores".
* Art. 26, literal e): "El doce punto cinco por ciento (12,5%) de respaldos para las
  circunscripciones de 150.001 a 300.000 electores".
* Art. 26, literal f): "El diez por ciento (10%) para las circunscripciones de más de 300.000
  electores". -/
def escalaRevocatoria (electores : Nat) : Nat :=
  if electores ≤ 5000 then 2500
  else if electores ≤ 10000 then 2000
  else if electores ≤ 50000 then 1750
  else if electores ≤ 150000 then 1500
  else if electores ≤ 300000 then 1250
  else 1000

/-- Art. 26, inciso segundo: "Tratándose de la Presidenta o Presidente de la República, se
requerirá el respaldo de un número no inferior al quince por ciento (15%) de las personas
inscritas en el registro electoral nacional." La reforma de 2011 sustituyó solo el primer inciso
(I-2701). -/
def respaldoRevocatoriaLopc (esPresidente : Bool) (electores : Nat) : Nat :=
  if esPresidente then 1500 else escalaRevocatoria electores

/-- La escala nunca baja del 10 %, que el Art. 105 de la Constitución fija como piso. -/
theorem escala_respeta_el_piso (e : Nat) :
    Constitucion.respaldoRevocatoria false ≤ escalaRevocatoria e := by
  simp only [Constitucion.respaldoRevocatoria, escalaRevocatoria, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals omega

/-- Para la Presidencia, la ley y la Constitución piden lo mismo. -/
theorem presidencia_como_la_constitucion (e : Nat) :
    respaldoRevocatoriaLopc true e = Constitucion.respaldoRevocatoria true := rfl

/-- Solo las circunscripciones de más de 300.000 electores usan el mínimo constitucional. -/
theorem minimo_constitucional_solo_en_las_grandes (e : Nat) :
    escalaRevocatoria e = Constitucion.respaldoRevocatoria false ↔ 300000 < e := by
  simp only [Constitucion.respaldoRevocatoria, escalaRevocatoria, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals omega

/-- Hasta 50.000 electores, revocar a una autoridad local pide un porcentaje mayor que revocar a
la Presidencia de la República. -/
theorem cantones_pequenos_piden_mas_que_la_presidencia (e : Nat) :
    Constitucion.respaldoRevocatoria true < escalaRevocatoria e ↔ e ≤ 50000 := by
  simp only [Constitucion.respaldoRevocatoria, escalaRevocatoria, ite_true]
  repeat' split
  all_goals omega

/-- El menor número de firmas que alcanza, redondeado hacia arriba. -/
def firmasParaRevocar (esPresidente : Bool) (electores : Nat) : Nat :=
  (electores * respaldoRevocatoriaLopc esPresidente electores + 9999) / 10000

/-- El respaldo alcanza cuando las firmas llegan al porcentaje del padrón. -/
def respaldoAlcanza (esPresidente : Bool) (electores firmas : Nat) : Bool :=
  electores * respaldoRevocatoriaLopc esPresidente electores ≤ firmas * 10000

/-- `firmasParaRevocar` es exactamente el umbral. -/
theorem respaldo_alcanza_iff (p : Bool) (e f : Nat) :
    respaldoAlcanza p e f = true ↔ firmasParaRevocar p e ≤ f := by
  have h : ∀ n : Nat, (n + 9999) / 10000 ≤ f ↔ n ≤ f * 10000 := fun n => by omega
  simp only [respaldoAlcanza, firmasParaRevocar, decide_eq_true_eq]
  exact (h _).symm

/-- Las firmas que alcanzan aquí alcanzan para el mínimo de la Constitución. -/
theorem respaldo_alcanza_constitucion (p : Bool) (e f : Nat) (h : respaldoAlcanza p e f = true) :
    e * Constitucion.respaldoRevocatoria p ≤ f * 10000 := by
  simp only [respaldoAlcanza, decide_eq_true_eq] at h
  refine Nat.le_trans (Nat.mul_le_mul_left e ?_) h
  cases p
  · exact escala_respeta_el_piso e
  · exact Nat.le_refl _

/-- La escala salta en cada borde: un elector más en el padrón baja el número de firmas. Con 5.000
electores hacen falta 1.250 firmas; con 5.001, 1.001. -/
theorem un_elector_mas_menos_firmas :
    [5000, 10000, 50000, 150000, 300000].map
        (fun e => (firmasParaRevocar false e, firmasParaRevocar false (e + 1)))
      = [(1250, 1001), (2000, 1751), (8750, 7501), (22500, 18751), (37500, 30001)] := by
  decide

/-- El caso extremo: un cantón de 300.000 electores pide las mismas firmas que uno de 375.000. -/
example : firmasParaRevocar false 300000 = firmasParaRevocar false 375000 := by decide

/-! ## Artículo innumerado tras el Art. 26 y Art. 27: quién no puede intervenir -/

/-- Funciones de cada nivel de gobierno. -/
inductive OrganoDelNivel where
  | ejecutivo
  | legislativo
  deriving Repr, DecidableEq

/-- Artículo innumerado-tras-26-1: "Las autoridades ejecutivas de cada nivel de gobierno no podrán
impulsar ni promover ni participar en la campaña de revocatoria del mandato de los órganos
legislativos, ni viceversa." Se prohíbe el cruce entre los dos órganos de un mismo nivel; de otros
niveles el artículo no habla (I-2705). -/
def puedeHacerCampana (mismoNivel : Bool) (autoridad revocada : OrganoDelNivel) : Bool :=
  !(mismoNivel && autoridad != revocada)

/-- La prohibición es recíproca. -/
theorem prohibicion_reciproca (n : Bool) (a b : OrganoDelNivel) :
    puedeHacerCampana n a b = puedeHacerCampana n b a := by
  cases n <;> cases a <;> cases b <;> rfl

/-- Art. 27: "Queda prohibido que las personas que pudieran ser las potenciales beneficiarias del
proceso revocatorio de la autoridad cuestionada, intervengan de forma directa en la campaña." Art.
27: "De hacerlo podrán ser destituidos de su dignidad." -/
def expuestaADestitucion (potencialBeneficiaria intervieneDirectamente : Bool) : Bool :=
  potencialBeneficiaria && intervieneDirectamente

/-- Quien reemplazaría a un alcalde es la vicealcaldía, que sale del concejo: el innumerado le
prohíbe la campaña por legislativa y el Art. 27 por beneficiaria. -/
theorem reemplazo_doblemente_impedido :
    puedeHacerCampana true .legislativo .ejecutivo = false ∧
      expuestaADestitucion true true = true := by decide

/-! ## Art. 27: tiempos -/

/-- Art. 27, numeral 1: "Ciento ochenta días para el caso de pedido de revocatoria a funcionarios
nacionales y autoridades cuyas circunscripciones sean mayores a 300.000 electores".
Art. 27, numeral 2: "Ciento cincuenta días para las circunscripciones electorales de entre 150.001
a 300.000 electores".
Art. 27, numeral 3: "Ciento veinte días en las circunscripciones entre 50.001 y 150.000 electores".
Art. 27, numeral 4: "Noventa días cuando se trate de circunscripciones de 10.001 hasta 50.000
electores".
Art. 27, numeral 5: "Sesenta días cuando se trate de circunscripciones de hasta 10.000
electores". -/
def diasParaRecolectar (funcionarioNacional : Bool) (electores : Nat) : Nat :=
  if funcionarioNacional || 300000 < electores then 180
  else if 150000 < electores then 150
  else if 50000 < electores then 120
  else if 10000 < electores then 90
  else 60

/-- Más electores nunca dan menos días. -/
theorem mas_electores_mas_dias (n : Bool) {a b : Nat} (h : a ≤ b) :
    diasParaRecolectar n a ≤ diasParaRecolectar n b := by
  cases n
  · simp only [diasParaRecolectar, Bool.false_or, decide_eq_true_eq]
    repeat' split
    all_goals omega
  · simp [diasParaRecolectar]

/-- Art. 27: "Estos plazos correrán a partir del día de la entrega de los formularios por parte
del Consejo Nacional Electoral." Son plazos: corren en días de calendario. El día de la entrega no
se cuenta, como en `COGEP.enPlazo` (I-2706). -/
def recoleccionATiempo (funcionarioNacional : Bool) (electores entrega presentacion : Nat) : Bool :=
  COGEP.enPlazo (diasParaRecolectar funcionarioNacional electores) entrega presentacion

example : recoleccionATiempo false 10000 0 60 = true := by decide
example : recoleccionATiempo false 10000 0 61 = false := by decide
example : recoleccionATiempo false 10001 0 90 = true := by decide

/-- Art. 27: el Consejo, "dentro del término de quince días, verificará la autenticidad de los
respaldos". Art. 27: "se convocará, en el término de tres días, al proceso revocatorio
correspondiente, que se realizará en el plazo máximo de los sesenta días siguientes". Los tres
primeros argumentos son días: los de verificación y convocatoria, hábiles; los de votación, de
calendario. -/
def tramiteTrasLasFirmasATiempo (habilesVerificacion habilesConvocatoria diasVotacion : Nat) :
    Bool :=
  habilesVerificacion ≤ 15 && habilesConvocatoria ≤ 3 && diasVotacion ≤ 60

/-- Quien cumple este artículo cumple el Art. 200 del Código de la Democracia, que no fija término
para convocar. -/
theorem tramite_cumple_codigo_democracia (v c d : Nat)
    (h : tramiteTrasLasFirmasATiempo v c d = true) :
    CodigoDemocracia.revocatoriaATiempo v d = true := by
  simp only [tramiteTrasLasFirmasATiempo, CodigoDemocracia.revocatoriaATiempo, Bool.and_eq_true,
    decide_eq_true_eq] at *
  exact ⟨h.1.1, h.2⟩

/-- Para convocar, la ley es más corta que los quince días del Art. 106 de la Constitución, y para
votar da los mismos sesenta. -/
theorem convocatoria_mas_corta_que_la_constitucion :
    tramiteTrasLasFirmasATiempo 15 3 Constitucion.diasParaVotar = true ∧
      tramiteTrasLasFirmasATiempo 15 Constitucion.diasParaConvocar Constitucion.diasParaVotar
        = false := by decide

/-! ## Art. 28: votos -/

/-- Art. 28: la aprobación "requerirá la mayoría absoluta de los votos válidos emitidos, salvo en
el caso de revocatoria del mandato de la Presidenta o Presidente de la República, que requerirá la
mayoría absoluta de los sufragantes". -/
def apruebaRevocatoriaLopc (esPresidente : Bool) (e : Escrutinio) : Bool :=
  if esPresidente then mayoriaAbsoluta e.si e.sufragantes else mayoriaAbsoluta e.si e.validos

/-- Las tres normas aprueban la revocatoria con los mismos votos. -/
theorem tres_normas_mismos_votos (p : Bool) (e : Escrutinio) :
    apruebaRevocatoriaLopc p e = apruebaRevocatoria p e ∧
      apruebaRevocatoriaLopc p e = CodigoDemocracia.apruebaRevocatoriaArt201 p e := ⟨rfl, rfl⟩

/-- Art. 28: "la autoridad cuestionada cesará en su cargo y será reemplazada por quien
corresponda, de acuerdo con la Constitución y la ley". Aprobada la revocatoria, no hay paso
intermedio: el pronunciamiento es "obligatorio y de inmediato cumplimiento". -/
def cesaEnElCargo (esPresidente : Bool) (e : Escrutinio) : Bool :=
  apruebaRevocatoriaLopc esPresidente e

/-- Las firmas no garantizan el resultado: en un cantón de 5.000 electores se reúnen 1.250 firmas,
votan 3.000 personas, hay 2.800 votos válidos y los 1.250 firmantes no bastan para revocar. -/
example : respaldoAlcanza false 5000 1250 = true ∧
    cesaEnElCargo false ⟨1250, 2800, 3000⟩ = false := by decide

end LeyesEcuador.ParticipacionCiudadana
