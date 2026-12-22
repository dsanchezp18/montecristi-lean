import LeyesEcuador.COOTAD.CootadGestionTesoreria
import LeyesEcuador.COOTAD.CootadSistemaCompetencias
import LeyesEcuador.COOTAD.SesionesGAD

/-!
# Modalidades de gestión e incompatibilidades de las autoridades (COOTAD, Arts. 51 y 275 a 359)

Autor: Daniel Sánchez

De qué formas puede cada nivel prestar un servicio, cuándo puede delegarlo a la
iniciativa privada, qué figura forman los GAD que se asocian, qué otros cargos
puede tener una autoridad, qué parentescos le impiden actuar y cómo se designa a
quien ocupa una secretaría o reemplaza a un viceprefecto removido.
-/

namespace LeyesEcuador.COOTAD

/-! ## Arts. 275, 277 y 279: modalidades, empresas públicas y delegación -/

inductive ModalidadDeGestion where
  | directa
  | porContrato
  | gestionCompartida
  | cogestionConLaComunidad
  | empresaDeEconomiaMixta
  deriving Repr, DecidableEq

/-- Art. 275: los GAD regional, provincial, distrital o cantonal actúan "en forma
directa, por contrato, gestión compartida por delegación a otro nivel de gobierno
o cogestión con la comunidad y empresas de economía mixta." Los parroquiales
rurales, "en forma directa, por contrato o gestión compartida mediante la
suscripción de convenios con los gobiernos provinciales, municipales y con las
respectivas comunidades beneficiarias." El convenio de la parroquia con su
comunidad es gestión compartida; la única modalidad que no tiene es la empresa de
economía mixta. -/
def modalidadPermitida (n : NivelDeGobierno) (m : ModalidadDeGestion) : Bool :=
  decide (n ≠ .parroquialRural) || decide (m ≠ .empresaDeEconomiaMixta)

/-- Art. 277: "Los gobiernos regional, provincial, metropolitano o municipal
podrán crear empresas públicas". "La creación de estas empresas se realizará por
acto normativo del órgano de legislación". La parroquia rural no está en la
lista. -/
def puedeCrearEmpresaPublica (n : NivelDeGobierno) (actoNormativo : Bool) : Bool :=
  decide (n ≠ .parroquialRural) && actoNormativo

example : modalidadPermitida .parroquialRural .empresaDeEconomiaMixta = false := by decide
example : puedeCrearEmpresaPublica .parroquialRural true = false := by decide

/-- Art. 279: los GAD regional, provincial, metropolitano o municipal pueden
delegar la gestión. "Esta delegación requerirá acto normativo del órgano
legislativo correspondiente", "las partes suscribirán un convenio" y "Ningún
nivel de gobierno podrá delegar la prestación de servicios públicos que le
hubiere delegado otro nivel de gobierno." -/
def delegacionAOtroNivelValida (delegante : NivelDeGobierno)
    (actoNormativo convenio recibidaPorDelegacion : Bool) : Bool :=
  decide (delegante ≠ .parroquialRural) && actoNormativo && convenio && !recibidaPorDelegacion

/-- No hay subdelegación. -/
theorem delegado_no_delega (n : NivelDeGobierno) (a c : Bool) :
    delegacionAOtroNivelValida n a c true = false := by
  simp [delegacionAOtroNivelValida]

/-! ## Art. 283: delegación a la iniciativa privada -/

/-- Art. 283: la delegación a la iniciativa privada se hace "cuando el gobierno
autónomo descentralizado respectivo no se encuentre en capacidad técnica y
económica de gestionar directamente un servicio público o en caso de calamidad
pública o desastre natural." La falta de capacidad "será debidamente justificada
por la autoridad ejecutiva". -/
structure DelegacionPrivada where
  actoNormativo : Bool
  faltaDeCapacidadJustificada : Bool
  calamidadODesastre : Bool

def delegacionPrivadaProcede (d : DelegacionPrivada) : Bool :=
  d.actoNormativo && (d.faltaDeCapacidadJustificada || d.calamidadODesastre)

/-- Art. 283: "La selección correspondiente deberá realizarse mediante concurso
público con excepción de la delegación de las competencias de riego, agua potable
y alcantarillado a organizaciones comunitarias." -/
def requiereConcurso (riegoAguaOAlcantarillado aOrganizacionComunitaria : Bool) : Bool :=
  !(riegoAguaOAlcantarillado && aOrganizacionComunitaria)

example : delegacionPrivadaProcede ⟨true, false, false⟩ = false := by decide
example : requiereConcurso true true = false := by decide
example : requiereConcurso true false = true := by decide

/-! ## Arts. 285, 290, 291 y 292: mancomunidades y consorcios -/

inductive FiguraAsociativa where
  | mancomunidad
  | consorcio
  deriving Repr, DecidableEq

/-- Art. 290: "Los gobiernos autónomos descentralizados de distintos niveles o
que no fueren contiguos, podrán formar consorcios". Art. 285: los GAD "podrán
formar mancomunidades entre sí", y si son "del mismo nivel de gobierno que no
fueran contiguos o entre gobiernos autónomos descentralizados de distintos niveles
se denominarán consorcios." -/
def figuraAsociativa (mismoNivel contiguos : Bool) : FiguraAsociativa :=
  if mismoNivel && contiguos then .mancomunidad else .consorcio

example : figuraAsociativa true false = .consorcio := by decide
example : figuraAsociativa true true = .mancomunidad := by decide

/-- Art. 291: "Las normas para la conformación y el funcionamiento de los
consorcios serán similares a las establecidas en el presente Código para las
mancomunidades." El modelo usa los mismos cuatro pasos del Art. 287 (I-737). -/
def consorcioConformado (t : TramiteDeMancomunidad) : Bool := mancomunidadConformada t

theorem consorcio_sigue_el_tramite_de_mancomunidad (t : TramiteDeMancomunidad) :
    consorcioConformado t = mancomunidadConformada t := rfl

/-- Art. 292: quien se separa de una mancomunidad o consorcio "deberá previamente,
asumir los compromisos económicos que le correspondan derivados de la gestión
compartida y en ningún caso afectará al objeto". -/
def separacionPermitida (compromisosAsumidos compromisosQueLeCorresponden : Nat)
    (afectaAlObjeto : Bool) : Bool :=
  decide (compromisosQueLeCorresponden ≤ compromisosAsumidos) && !afectaAlObjeto

example : separacionPermitida (usd 9999) (usd 10000) false = false := by decide

/-! ## Arts. 300 y 302: planificación y participación -/

/-- Art. 300: los consejos de planificación "emitirán resolución favorable sobre
las prioridades estratégicas de desarrollo como requisito indispensable para su
aprobación ante el órgano legislativa correspondiente." -/
def planAprobado (resolucionFavorableDelConsejo aprobadoPorElLegislativo : Bool) : Bool :=
  resolucionFavorableDelConsejo && aprobadoPorElLegislativo

/-- Los votos del legislativo no suplen la resolución del consejo. -/
theorem sin_resolucion_no_hay_plan (v : Bool) : planAprobado false v = false := rfl

/-- Art. 302: "No se podrá cobrar valor alguno por peticiones o reuniones, ni por
ejercer ningún derecho de participación ciudadana, salvo los casos expresamente
previstos por ley." -/
def cobroPorParticipar (valor : Nat) (previstoPorLey : Bool) : Nat :=
  if previstoPorLey then valor else 0

/-! ## Arts. 51, 329, 331 y 356: otros cargos -/

inductive AutoridadDelGAD where
  | consejeroOConcejal
  | vocalParroquial
  | ejecutivo
  | ejecutivoParroquial
  | viceprefecto
  deriving Repr, DecidableEq

inductive OtraOcupacion where
  | catedraUniversitaria
  | otroCargoPublico
  | ejercicioDeSuProfesion
  deriving Repr, DecidableEq

/-- Art. 329, literal b): el legislador no puede "desempeñar cualquier otro cargo
público, aún cuando no fuere remunerado, excepto la cátedra universitaria"; los
vocales parroquiales "podrán ejercer cualquier otra función como servidor o
servidora pública o docente". Art. 331, literal b): el ejecutivo no puede
"Ejercer su profesión o desempeñar otro cargo público, aún cuando no fuere
remunerado, excepto la cátedra universitaria, con excepción de los ejecutivos de
los gobiernos parroquiales rurales". Art. 356: los ejecutivos "no podrán
desempeñar otros cargos ni ejercer la profesión, excepto la cátedra
universitaria". Art. 51: el viceprefecto "no podrá desempeñar otra función, con
excepción de la cátedra universitaria." El Art. 329 no prohíbe al legislador
ejercer su profesión. -/
def ocupacionPermitida : AutoridadDelGAD → OtraOcupacion → Bool
  | _, .catedraUniversitaria => true
  | .vocalParroquial, _ => true
  | .ejecutivoParroquial, _ => true
  | .consejeroOConcejal, .ejercicioDeSuProfesion => true
  | .consejeroOConcejal, .otroCargoPublico => false
  | .ejecutivo, _ => false
  | .viceprefecto, _ => false

example : ocupacionPermitida .consejeroOConcejal .otroCargoPublico = false := by decide
example : ocupacionPermitida .vocalParroquial .otroCargoPublico = true := by decide

/-- La cátedra universitaria es compatible con todos los cargos. -/
theorem catedra_siempre_permitida (a : AutoridadDelGAD) :
    ocupacionPermitida a .catedraUniversitaria = true := by cases a <;> rfl

/-- El viceprefecto tiene las mismas incompatibilidades que el prefecto. -/
theorem viceprefecto_como_el_ejecutivo (o : OtraOcupacion) :
    ocupacionPermitida .viceprefecto o = ocupacionPermitida .ejecutivo o := by
  cases o <;> rfl

/-! ## Arts. 329, 330 y 331: parentesco -/

/-- Art. 329, literal a): al legislador se le prohíbe "Gestionar en su propio
interés, de terceros, o de personas incluidas hasta el cuarto grado de
consanguinidad y segundo de afinidad". Art. 331, literal l): el ejecutivo no puede
"Asignar cargos y contratos a parientes que se encuentren dentro del cuarto grado
de consanguinidad y segundo de afinidad, aún a través de interpuesta persona".
Grado de cada vínculo, o `none` si no lo hay. -/
def parentescoVedado (consanguinidad afinidad : Option Nat) : Bool :=
  consanguinidad.any (· ≤ 4) || afinidad.any (· ≤ 2)

/-- Un primo hermano (cuarto grado) está vedado; el hijo de un primo (quinto) no.
Un cuñado (segundo de afinidad) está vedado. -/
example : parentescoVedado (some 4) none = true := by decide
example : parentescoVedado (some 5) none = false := by decide
example : parentescoVedado none (some 2) = true := by decide
example : parentescoVedado none (some 3) = false := by decide

/-- Art. 330: los legisladores o sus parientes "dentro del cuarto grado de
consanguinidad o segundo de afinidad, cuyos bienes fueren expropiados por el
respectivo gobierno autónomo descentralizado, por así requerirlo la realización de
una obra pública sin cuya expropiación no podría llevarse a cabo, podrán celebrar
con éste los contratos respectivos". Si puede contratar con el GAD sobre un bien
suyo. -/
def puedeContratarConElGAD (esLegislador : Bool) (consanguinidad afinidad : Option Nat)
    (expropiadoPorObraNecesaria : Bool) : Bool :=
  expropiadoPorObraNecesaria || !(esLegislador || parentescoVedado consanguinidad afinidad)

example : puedeContratarConElGAD true none none false = false := by decide
example : puedeContratarConElGAD true none none true = true := by decide

/-! ## Arts. 335 y 337: remoción -/

inductive EjecutivoDenunciado where
  | ejecutivoDelGAD
  | viceprefecto
  deriving Repr, DecidableEq

inductive QuienTramitaLaDenuncia where
  | subroganteDelEjecutivo
  | prefecto
  deriving Repr, DecidableEq

/-- Art. 335: si la denuncia es contra el ejecutivo, "ésta se la presentará ante
su subrogante". "Si la denuncia es en contra del viceprefecto o viceprefecta, ésta
será sustanciada por el prefecto o prefecta". -/
def quienTramitaLaDenuncia : EjecutivoDenunciado → QuienTramitaLaDenuncia
  | .ejecutivoDelGAD => .subroganteDelEjecutivo
  | .viceprefecto => .prefecto

/-- Art. 335: el reemplazo del viceprefecto removido "será designado por el
consejo, de fuera de su seno de una terna presentada por el prefecto o prefecta".
-/
def reemplazoDelViceprefectoValido (terna : List Nat) (elegido : Nat)
    (esMiembroDelConsejo : Bool) : Bool :=
  elegidoDeLaTerna terna elegido && !esMiembroDelConsejo

/-- Art. 337: la autoridad que "dentro del término previsto solicita la consulta
sobre el cumplimiento de formalidades y procedimiento, seguirá en el ejercicio de
sus funciones hasta que el Tribunal Contencioso Electoral se pronuncie." El
término es el de tres días del Art. 336. Días hábiles en que pidió la consulta
(`none` si no la pidió), una vez vencido el término. -/
def sigueEnElCargo (consultaPedidaAlDia : Option Nat) (tribunalSePronuncio : Bool) : Bool :=
  match consultaPedidaAlDia with
  | some d => consultaAlTCEATiempo d && !tribunalSePronuncio
  | none => false

example : sigueEnElCargo (some 3) false = true := by decide
example : sigueEnElCargo (some 4) false = false := by decide
example : sigueEnElCargo (some 2) true = false := by decide

/-! ## Arts. 357 y 359: secretaría y libre remoción -/

/-- Art. 357: los órganos legislativos "designarán de fuera de su seno, de una
terna presentada por el respectivo ejecutivo, a la secretaria o el secretario que
será abogada o abogado de profesión". En la parroquia rural lo designa el
ejecutivo, sin terna, y basta que sea "un profesional en el área relacionada con
el cargo a desempeñar". -/
def secretarioValido (n : NivelDeGobierno) (terna : List Nat) (elegido : Nat)
    (esMiembroDelOrgano esAbogado esProfesionalDelArea : Bool) : Bool :=
  if n = .parroquialRural then esProfesionalDelArea
  else elegidoDeLaTerna terna elegido && !esMiembroDelOrgano && esAbogado

example : secretarioValido .municipal [1, 2, 3] 3 false true true = true := by decide
example : secretarioValido .municipal [1, 2, 3] 3 false false true = false := by decide
example : secretarioValido .parroquialRural [] 9 false false true = true := by decide

inductive PuestoEnElGAD where
  | procuradorSindico
  | tesorero
  | asesor
  | director
  | puestoDeCarrera
  deriving Repr, DecidableEq

/-- Art. 359: "El procurador síndico, el tesorero, los asesores y los directores
de los gobiernos regional, provincial, metropolitano y municipal, son
funcionarios de libre nombramiento y remoción". -/
def esDeLibreRemocion (p : PuestoEnElGAD) : Bool := decide (p ≠ .puestoDeCarrera)

/-- Art. 359: el personal de carrera que ocupa por encargo un puesto de libre
remoción "volverá a ocupar el puesto o cargo que estuvo ocupando con anterioridad
a la designación del cargo de libre remoción independientemente del tiempo que
permanezca en esa función." Puesto al terminar el encargo. -/
def puestoAlTerminarElEncargo (anterior _encargado : PuestoEnElGAD) (_mesesEncargado : Nat) :
    PuestoEnElGAD := anterior

theorem el_encargo_no_quita_la_carrera (e : PuestoEnElGAD) (m : Nat) :
    esDeLibreRemocion (puestoAlTerminarElEncargo .puestoDeCarrera e m) = false := rfl

end LeyesEcuador.COOTAD
