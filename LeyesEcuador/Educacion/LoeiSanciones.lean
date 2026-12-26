import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.CodigoTrabajo.Prescripcion
import LeyesEcuador.Educacion.LoeiProteccion
import LeyesEcuador.LOSEP.RegimenDisciplinario

/-!
# Infracciones y sanciones (LOEI, Arts. 205, 207 a 214, 216, 220 y 223 a 225)

Autor: Daniel Sánchez

Qué sanción toca a un docente, a un estudiante y a una institución particular, quién la impone y hasta
cuándo. La violencia sexual del personal y de los promotores no tiene límite de tiempo; el Art. 214 no
nombra a los estudiantes.
-/

namespace LeyesEcuador.Educacion

/-! ## Art. 205: intervención -/

/-- Art. 205: son causales de intervención "La existencia de irregularidades e incumplimientos de la
normativa" que "atenten a los derechos y garantías de la comunidad educativa" y la vulneración de
derechos "por situaciones de violencia, que no hayan sido resueltas bajo sus mecanismos y procedimientos
internos". Basta una, verificada. -/
def procedeIntervencion (irregularidadesContraDerechos violenciaSinResolver : Bool) : Bool :=
  irregularidadesContraDerechos || violenciaSinResolver

/-! ## Arts. 207 a 209: gravedad de las infracciones -/

/-- Infracciones de los representantes legales, directivos y docentes. Se incluyen las que cambian de
gravedad según el detalle. -/
inductive InfraccionDocente where
  | negligencia
  | incumplirElCronograma
  | retenerDocumentosAcademicos (deliberadamente : Bool)
  | usarElPlantelConFinesPartidistas
  | mandarAActosPartidistas
  | negarMatriculaPorDiscriminacion
  | revictimizar
  | cobrarSinAutorizacion
  | violenciaEscolar
  /-- Callar una infracción cometida por servidores o trabajadores del Sistema Educativo. -/
  | noDenunciarALaJusticia
  | fraudeAcademico
  | mantenerASancionadosPorViolencia
  deriving Repr, DecidableEq

/-- Art. 207, infracciones leves: "Actuar con negligencia", "Incumplir el cronograma escolar", "Retener
bajo cualquier consideración los documentos académicos de los estudiantes" y permitir el uso de las
instalaciones "para fines político-partidistas". Art. 208, graves: ordenar la asistencia "a actos
públicos de proselitismo político-partidista", "Negar matricula o separar de la institución educativa a
estudiantes" por las razones que enumera, y las acciones "que re-victimicen a la persona agredida". Art.
209, muy graves: "Retener, destruir o desaparecer deliberadamente documentos oficiales de la institución
educativa o documentos académicos de los estudiantes", "Cobrar valores por servicios educativos sin
contar con la autorización de la Autoridad Educativa Nacional", "Ejercer violencia escolar", "Incumplir
con la obligación de denunciar a las autoridades jurisdiccionales correspondientes las infracciones o
vulneración de derechos cometidos por los servidores y trabajadores del Sistema Educativo", "Cometer
fraude o deshonestidad académica" y mantener "a personas que hubieren sido sancionadas" por violencia.
Retener documentos está en dos artículos: es muy grave si es deliberado (I-2316). -/
def gravedadDocente : InfraccionDocente → Gravedad
  | .negligencia | .incumplirElCronograma | .retenerDocumentosAcademicos false
  | .usarElPlantelConFinesPartidistas => .leve
  | .mandarAActosPartidistas | .negarMatriculaPorDiscriminacion | .revictimizar => .grave
  | .retenerDocumentosAcademicos true | .cobrarSinAutorizacion | .violenciaEscolar
  | .noDenunciarALaJusticia | .fraudeAcademico | .mantenerASancionadosPorViolencia => .muyGrave

/-! ## Art. 210: sanciones en la educación pública -/

/-- Sanciones del Art. 210. -/
inductive SancionDocente where
  | multaDelDiezPorCiento
  /-- Suspensión sin sueldo, con el mínimo y el máximo de días. -/
  | suspensionSinSueldo (minimo maximo : Nat)
  | destitucion
  deriving Repr, DecidableEq

/-- Art. 210: por una infracción leve, "Multa equivalente al diez por ciento de su remuneración", y "En
caso de reincidencia, el infractor será sancionado con suspensión sin sueldo por treinta días."; por una
grave, "Suspensión sin sueldo de entre treinta y un y sesenta días", y con reincidencia, "destitución del
cargo."; por una muy grave, "Destitución". Rige en los planteles públicos, municipales y fiscomisionales
de promotor público, previo sumario. El artículo no dice en qué tiempo hay reincidencia: se recibe como
dato (I-2317). -/
def sancionDocente (g : Gravedad) (reincide : Bool) : SancionDocente :=
  match g, reincide with
  | .leve, false => .multaDelDiezPorCiento
  | .leve, true => .suspensionSinSueldo 30 30
  | .grave, false => .suspensionSinSueldo 31 60
  | .grave, true => .destitucion
  | .muyGrave, _ => .destitucion

/-- El docente que no denuncia a la justicia una vulneración de derechos cometida por servidores o
trabajadores del Sistema Educativo es destituido desde la primera vez. -/
theorem no_denunciar_es_destitucion :
    sancionDocente (gravedadDocente .noDenunciarALaJusticia) false = .destitucion := rfl

/-- Retener los documentos de un estudiante va de una multa a la destitución según haya sido
deliberado. -/
theorem retener_documentos_dos_sanciones :
    sancionDocente (gravedadDocente (.retenerDocumentosAcademicos false)) false =
        .multaDelDiezPorCiento ∧
      sancionDocente (gravedadDocente (.retenerDocumentosAcademicos true)) false = .destitucion :=
  ⟨rfl, rfl⟩

/-- Peso de una sanción, para compararlas. La suspensión se mide por su mínimo. -/
def pesoDeLaSancion : SancionDocente → Nat
  | .multaDelDiezPorCiento => 0
  | .suspensionSinSueldo minimo _ => minimo
  | .destitucion => 1000

/-- Reincidir nunca baja la sanción, y la reincidencia leve pesa menos que la primera falta grave. -/
theorem reincidir_no_baja (g : Gravedad) :
    pesoDeLaSancion (sancionDocente g false) ≤ pesoDeLaSancion (sancionDocente g true) ∧
      pesoDeLaSancion (sancionDocente .leve true) <
        pesoDeLaSancion (sancionDocente .grave false) := by
  cases g <;> decide

/-- Art. 210, literal a: valor de la multa, redondeado hacia abajo (I-01). -/
def multaDocente (remuneracion : Centavos) : Centavos := porcentaje 10 remuneracion

/-- La multa por falta leve es el tope de la multa de la LOSEP. En esa ley la multa llega por
reincidencia, y en esta desde la primera falta. -/
theorem multa_docente_es_el_tope_losep (r : Centavos) : multaDocente r = LOSEP.multaMaxima r := rfl

/-- Quién impone la sanción. -/
inductive AutoridadSancionadora where
  | rectorODirector
  | directorDistrital
  | autoridadNominadora
  deriving Repr, DecidableEq

/-- Art. 210: la multa "estará a cargo del Rector o Director de la institución educativa"; la suspensión
por falta grave, "a cargo del Director Distrital de la jurisdicción correspondiente"; y la destitución
por falta muy grave, "a cargo de la Autoridad Nominadora de la Autoridad Educativa Nacional." Art. 220: la
máxima autoridad del plantel sanciona a docentes y estudiantes "que hayan cometido faltas leves". -/
def quienSanciona : Gravedad → AutoridadSancionadora
  | .leve => .rectorODirector
  | .grave => .directorDistrital
  | .muyGrave => .autoridadNominadora

/-! ## Arts. 211 y 212: estudiantes -/

/-- Faltas de los estudiantes, por letra del Art. 211. -/
inductive FaltaEstudiantil where
  | a | b | c | d | e | f | g
  deriving Repr, DecidableEq

/-- Sanciones del Art. 212. -/
inductive SancionEstudiantil where
  | amonestacionEscrita
  | suspensionTemporal
  | separacionDefinitiva
  deriving Repr, DecidableEq

/-- Art. 212: amonestación escrita por "la falta contenida en la letra b) del Art. 211"; suspensión
temporal por "las faltas contenidas en las letras e) y f) del Art. 211"; separación definitiva por "las
faltas contenidas en las letras a), c) y g) del Art. 211". La letra d no tiene sanción. -/
def sancionEstudiantil : FaltaEstudiantil → Option SancionEstudiantil
  | .b => some .amonestacionEscrita
  | .e | .f => some .suspensionTemporal
  | .a | .c | .g => some .separacionDefinitiva
  | .d => none

/-- Art. 211, letra d: es falta "Deteriorar o destruir en forma voluntaria las instalaciones
institucionales", y el Art. 212 no le pone sanción. Es la única sin sanción propia, y el Art. 223 advierte:
"En ningún caso se impondrá sanción que no esté prevista en la Ley". No se la trata como un
incumplimiento de la ley (letra e), aunque el Art. 15 obligue a cuidar las instalaciones (I-2320). -/
theorem solo_la_letra_d_sin_sancion (x : FaltaEstudiantil) : sancionEstudiantil x = none ↔ x = .d := by
  cases x <;> simp [sancionEstudiantil]

/-- Art. 212: se sube un escalón con "la reincidencia en casos de amonestación escrita" y con "la
reincidencia en casos de suspensión temporal". -/
def sancionPorReincidencia : SancionEstudiantil → SancionEstudiantil
  | .amonestacionEscrita => .suspensionTemporal
  | .suspensionTemporal => .separacionDefinitiva
  | .separacionDefinitiva => .separacionDefinitiva

/-- Dos reincidencias llevan de la amonestación a la separación. -/
example : sancionPorReincidencia (sancionPorReincidencia .amonestacionEscrita) =
    .separacionDefinitiva := rfl

/-- Lo que se debe asegurar al estudiante separado. -/
structure Continuidad where
  reubicadoEnOtraInstitucion : Bool
  estudiaDesdeElHogarMientrasTanto : Bool
  deriving Repr, DecidableEq

/-- Art. 212: al estudiante separado "se le reubicará en otra institución educativa", y mientras dura el
trámite se asegura "que la o el estudiante continúe con su proceso escolar desde el hogar." La separación
no termina sus estudios. -/
def separacionValida (c : Continuidad) : Bool :=
  c.reubicadoEnOtraInstitucion && c.estudiaDesdeElHogarMientrasTanto

example : separacionValida ⟨false, true⟩ = false := by decide

/-! ## Art. 213: instituciones particulares -/

/-- Art. 213: por infracciones graves, "una multa entre once a veinte remuneraciones básicas unificadas";
por muy graves, "una multa entre veintiuno a cincuenta remuneraciones básicas unificadas". Mínimo y
máximo en remuneraciones básicas. Para las leves el artículo no fija multa. -/
def rangoDeMultaParticular : Gravedad → Option (Nat × Nat)
  | .leve => none
  | .grave => some (11, 20)
  | .muyGrave => some (21, 50)

/-- Art. 213: el promotor que no aplica una sanción o una medida de protección incurre en negligencia, con
"una multa de uno (1) hasta cincuenta (50) remuneraciones básicas unificadas." -/
def rangoDeMultaPorNegligencia : Nat × Nat := (1, 50)

/-- Multa en centavos que cabe en un rango. La remuneración básica unificada se toma como el salario básico
unificado (I-2318). -/
def multaEnRango (rango : Nat × Nat) (salarioBasico multa : Centavos) : Bool :=
  decide (rango.1 * salarioBasico ≤ multa) && decide (multa ≤ rango.2 * salarioBasico)

/-- En 2026 la multa por una infracción muy grave va de US$ 10.122 a US$ 24.100. -/
example : multaEnRango (21, 50) (usd 482) (usd 10122) = true ∧
    multaEnRango (21, 50) (usd 482) (usd 24100) = true ∧
    multaEnRango (21, 50) (usd 482) (usd 24101) = false := by decide
example : Acuerdos.salarioBasico 2026 = some (usd 482) := rfl

/-- El rango de las graves termina justo antes de donde empieza el de las muy graves. -/
theorem rangos_no_se_cruzan :
    (rangoDeMultaParticular .grave).map (·.2 + 1) = (rangoDeMultaParticular .muyGrave).map (·.1) := by
  decide

/-- Art. 213: "En caso de reincidencia de faltas muy graves se procederá con la revocatoria de la
autorización de funcionamiento", y "se considerará el cometimiento de faltas dentro del mismo año
lectivo." La segunda causa es la negligencia del promotor: "En caso de reincidencia o desacato a la
resolución sancionatoria de multa prevista en el inciso precedente, la Autoridad Educativa Nacional aplicará
la revocatoria definitiva". Recibe cuántas faltas muy graves y cuántas negligencias hubo en cada año
lectivo; la reincidencia en negligencia se mide también dentro del año
(I-2322). -/
def procedeRevocatoria (muyGravesPorAnioLectivo negligenciasPorAnioLectivo : List Nat)
    (desacataLaMultaPorNegligencia : Bool) : Bool :=
  muyGravesPorAnioLectivo.any (2 ≤ ·) || negligenciasPorAnioLectivo.any (2 ≤ ·) ||
    desacataLaMultaPorNegligencia

/-- Una falta muy grave cada año, todos los años, no lleva a la revocatoria. -/
example : procedeRevocatoria [1, 1, 1, 1] [] false = false ∧
    procedeRevocatoria [0, 2] [] false = true := by decide

/-- Sin ninguna falta muy grave, dos negligencias en un año o no acatar la multa llevan a la
revocatoria. -/
example : procedeRevocatoria [0] [1] false = false ∧ procedeRevocatoria [0] [2] false = true ∧
    procedeRevocatoria [0] [1] true = true := by decide

/-! ## Arts. 214, 216 y 224: hasta cuándo se puede sancionar -/

/-- Art. 214: la Autoridad "podrá ejercer, en cualquier tiempo la potestad disciplinaria y sancionadora"
"respecto de autoridades, directivos, docentes, personal administrativo y trabajadores vinculados al Sistema
Educativo Nacional, en todos los casos de violencia o abuso sexual." La facultad "se extiende a los
establecimientos particulares y sus promotores, así como a cualquier autoridad o servidor público del
Sistema". `loNombraElArt214` dice si el responsable es uno de ellos: el estudiante no lo es. Art. 224: para
las demás acciones "se tendrán en cuenta los términos señalados en la Ley que regula el servicio público",
que son los noventa días de la LOSEP. Días de término desde que la autoridad conoció la infracción. -/
def puedeSancionarse (esViolenciaSexual loNombraElArt214 : Bool) (dias : Nat) : Bool :=
  (esViolenciaSexual && loNombraElArt214) || !LOSEP.accionDisciplinariaPrescrita dias

/-- La violencia sexual de quienes nombra el Art. 214 se puede sancionar siempre. -/
theorem violencia_sexual_no_caduca (d : Nat) : puedeSancionarse true true d = true := rfl

example : puedeSancionarse false true 90 = true ∧ puedeSancionarse false true 91 = false := by decide

/-- El Art. 214 no levanta el límite para un estudiante. -/
example : puedeSancionarse true false 91 = false := by decide

/-- Art. 216: en los casos de acoso, abuso o violencia sexual, la autoridad laboral "no se someterá a los
plazos previstos para la prescripción liberatoria del visto bueno, por lo que podrá tramitarlo en
cualquier tiempo." En los demás casos rige el mes del Art. 636 del Código del Trabajo. Meses desde el
hecho. -/
def vistoBuenoTramitable (esViolenciaSexual : Bool) (meses : Nat) : Bool :=
  esViolenciaSexual || !CodigoTrabajo.accionEspecialPrescrita .despedirOTerminar meses

/-- Al mes, el Código del Trabajo cierra el visto bueno por cualquier otra causa y esta ley lo mantiene
abierto por violencia sexual. -/
theorem excepcion_al_mes_del_codigo :
    vistoBuenoTramitable true 1 = true ∧ vistoBuenoTramitable false 1 = false := by
  simp [vistoBuenoTramitable, CodigoTrabajo.especial_prescribe_al_mes]

/-- Medidas del establecimiento particular frente a la violencia sexual. -/
inductive MedidaDelParticular where
  | ninguna
  | separacionPreventiva
  | desvinculacion
  deriving Repr, DecidableEq

/-- Art. 216: ante la denuncia, es "obligación de inmediato cumplimiento en estos casos la separación de
los presuntos agresor y agredido", y si se comprueba y sanciona, "la desvinculación inmediata del
establecimiento educativo." -/
def medidaDelParticular (denunciado sancionado : Bool) : MedidaDelParticular :=
  if sancionado then .desvinculacion
  else if denunciado then .separacionPreventiva
  else .ninguna

/-! ## Arts. 223 y 225 -/

/-- Art. 223: "Se garantizará la debida separación entre la función sustanciadora y sancionadora", la
sanción debe estar en la ley y tramitarse con su procedimiento, y al responsable se le notifican los
hechos, las infracciones y las sanciones. -/
structure Procedimiento where
  instructor : String
  sancionador : String
  sancionPrevistaEnLaLey : Bool
  notificado : Bool
  deriving Repr, DecidableEq

/-- Un procedimiento respeta el Art. 223 si nadie instruye y sanciona a la vez, la sanción está en la ley
y hubo notificación. -/
def procedimientoValido (p : Procedimiento) : Bool :=
  p.instructor != p.sancionador && p.sancionPrevistaEnLaLey && p.notificado

example : procedimientoValido ⟨"rector", "rector", true, true⟩ = false := by decide

/-- Art. 225: quien fue restituido "deberá ser reincorporada de manera inmediata", y quienes lo impidan
serán "destituidos en caso de demostrarse su responsabilidad." -/
def sancionPorImpedirRestitucion (responsabilidadDemostrada : Bool) : Option SancionDocente :=
  if responsabilidadDemostrada then some .destitucion else none

end LeyesEcuador.Educacion
