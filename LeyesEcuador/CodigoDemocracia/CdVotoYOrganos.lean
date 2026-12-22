import LeyesEcuador.Constitucion.FuncionJudicial
import LeyesEcuador.CodigoDemocracia.CdJuntasYEscrutinio
import LeyesEcuador.CodigoDemocracia.InfraccionesElectorales
import LeyesEcuador.CodigoDemocracia.Candidaturas

/-!
# Quién vota y dónde, órganos electorales, inscripción y actas (Código de la Democracia)

Autor: Daniel Sánchez

Reglas de los Arts. 8, 12, 13, 19, 26, 34, 37, 49, 50, 52, 56, 57, 67, 70, 82,
93, 94, 100, 136, 141 y 146: documentos para votar, dignidades que se eligen
desde el exterior, lugar de voto de la fuerza pública, reemplazos en el Consejo,
reelección, a quién se presentan las candidaturas y qué defectos no anulan una
votación.

Los plazos se reciben ya contados en días desde el hecho que los abre (I-1006).
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Art. 8: conflictos de competencia -/

/-- Quién pone fin a un conflicto entre los dos órganos electorales. -/
inductive ResuelveElConflicto where
  | acuerdoDeLasPartes
  | corteConstitucional
  deriving Repr, DecidableEq

/-- Art. 8: los conflictos de competencia entre el Consejo y el Tribunal "que no
sean resueltas con el acuerdo de las partes, se someterán a conocimiento y
resolución de la Corte Constitucional." -/
def resuelveConflictoElectoral (hayAcuerdo : Bool) : ResuelveElConflicto :=
  if hayAcuerdo then .acuerdoDeLasPartes else .corteConstitucional

/-! ## Arts. 12 y 50: con qué se vota -/

/-- Documento que presenta quien quiere votar. -/
inductive DocumentoDelElector where
  | cedula
  | pasaporte
  | identidadConsular
  | otro
  deriving Repr, DecidableEq

/-- Art. 12: la calidad de elector "se probará por la constancia de su nombre en
el registro electoral", y se verifica "con la presentación de la cédula de
identidad, el pasaporte, o el documento de identidad consular. La no vigencia de
estos documentos no impedirá el ejercicio del derecho al sufragio." -/
def acreditaCalidadDeElector (enElRegistro : Bool) (d : DocumentoDelElector) (_vigente : Bool) :
    Bool :=
  puedeSufragar enElRegistro (d != .otro)

/-- Una cédula caducada sirve igual que una vigente. -/
theorem documento_caducado_sirve (r : Bool) (d : DocumentoDelElector) :
    acreditaCalidadDeElector r d false = acreditaCalidadDeElector r d true := rfl

/-- Art. 50, numeral 1: la junta no puede "Rechazar el voto de las personas que
porten su cédula de identidad, pasaporte o el documento de identidad consular y
que consten en el registro electoral." Numeral 2: tampoco "Recibir el voto de
personas que no consten en el registro electoral". -/
def juntaDebeRecibirElVoto (enElRegistro : Bool) (d : DocumentoDelElector) : Bool :=
  enElRegistro && d != .otro

theorem art50_es_art12 (r : Bool) (d : DocumentoDelElector) (v : Bool) :
    juntaDebeRecibirElVoto r d = acreditaCalidadDeElector r d v := rfl

/-- Art. 50, numeral 3: se prohíbe permitir proselitismo "dentro del recinto
electoral y en un perímetro de cien metros". -/
def proselitismoProhibidoA (metrosDelRecinto : Nat) : Bool := metrosDelRecinto ≤ 100

/-- Art. 50, numeral 4: se prohíbe "Recibir el voto de los electores antes o
después del horario señalado para la correspondiente elección, con las
excepciones que establezca el Consejo Nacional Electoral". -/
def juntaPuedeRecibirVotoA (exterior : Bool) (minuto : Nat) (excepcionDelCNE : Bool) : Bool :=
  excepcionDelCNE || puedeVotarA exterior minuto

example : juntaPuedeRecibirVotoA false (17 * 60) false = false := by decide
example : juntaPuedeRecibirVotoA true (17 * 60) false = true := by decide

/-! ## Art. 13: qué se elige desde el exterior -/

/-- Dignidades de elección popular. -/
inductive DignidadPopular where
  | presidenciaYVicepresidencia
  | parlamentoAndino
  | consejoDeParticipacion
  | asambleaNacional
  | asambleaPorElExterior
  | asambleaProvincial
  | gobiernoLocal
  deriving Repr, DecidableEq

/-- Art. 13: los ecuatorianos en el exterior eligen al binomio presidencial,
"parlamentarias y parlamentarios andinos, consejeras y consejeros del Consejo de
Participación Ciudadana y Control Social, asambleístas nacionales y asambleístas
de la circunscripción del exterior". Las dignidades provinciales y locales no
están en la lista. -/
def seEligeDesdeElExterior : DignidadPopular → Bool
  | .asambleaProvincial => false
  | .gobiernoLocal => false
  | _ => true

/-! ## Arts. 56 y 57: fuerza pública y personas privadas de la libertad -/

/-- Situación de un militar o policía en servicio activo el día de la votación. -/
inductive SituacionDelUniformado where
  | acantonado
  | custodiaUnaJunta
  | funcionesFueraDelPais
  | franco
  deriving Repr, DecidableEq

/-- Dónde vota. -/
inductive LugarDeVoto where
  | circunscripcionDeSuUnidad
  | juntaQueResguarda
  | juntaEspecialDelExterior
  | domicilio
  deriving Repr, DecidableEq

/-- Art. 56: los acantonados votan en juntas "de la circunscripción en la que se
encuentren sus unidades"; los asignados a la custodia, "en las mismas juntas que
resguardan"; los que están fuera del país, "en las juntas receptoras especiales
de su jurisdicción en el exterior"; y los francos "podrán votar en las juntas
receptoras de su lugar de domicilio." -/
def dondeVotaElUniformado : SituacionDelUniformado → LugarDeVoto
  | .acantonado => .circunscripcionDeSuUnidad
  | .custodiaUnaJunta => .juntaQueResguarda
  | .funcionesFueraDelPais => .juntaEspecialDelExterior
  | .franco => .domicilio

/-- Art. 57: las juntas especiales son para "las personas empadronadas que se
encuentren privadas de la libertad en Centros de Rehabilitación Social sin haber
obtenido sentencia condenatoria ejecutoriada". -/
def votaEnElCentroDeRehabilitacion (empadronada privadaDeLibertad condenaEjecutoriada : Bool) :
    Bool :=
  empadronada && privadaDeLibertad && !condenaEjecutoriada

/-- Quien vota en el centro no está suspendido por condena: el Art. 57 sigue al
numeral 2 del Art. 64 de la Constitución. -/
theorem quien_vota_en_el_centro_no_esta_suspendido (e p c : Bool)
    (h : votaEnElCentroDeRehabilitacion e p c = true) :
    suspendidoPorArt64 false false c = false := by
  cases c <;> simp_all [votaEnElCentroDeRehabilitacion, suspendidoPorArt64]

/-! ## Arts. 19, 26 y 34: consejeros y jueces electorales -/

/-- Art. 19: consejeros y jueces electorales "no podrán ser privados de su
libertad ni procesados penalmente, salvo los casos de delito flagrante, delitos
sexuales, y de violencia de género sin autorización del pleno del Consejo
Nacional Electoral o del Tribunal Contencioso Electoral". -/
def privacionPermitidaArt19 (d : DelitoImputado) (autorizacionDelPleno : Bool) : Bool :=
  d != .otro || autorizacionDelPleno

/-- Es la regla del Art. 38 para los vocales de las juntas en funciones. -/
theorem art19_es_art38 (d : DelitoImputado) (a : Bool) :
    privacionPermitidaArt19 d a = privacionPermitidaArt38 true d a := by
  cases d <;> cases a <;> rfl

/-- Art. 19: la Función Legislativa "estará impedida de iniciarlo una vez que se
hubiere efectuado la convocatoria al proceso electoral y hasta que éste concluya
con la proclamación de resultados." -/
def puedeIniciarJuicioPoliticoElectoral (hayConvocatoria resultadosProclamados : Bool) : Bool :=
  !hayConvocatoria || resultadosProclamados

example : puedeIniciarJuicioPoliticoElectoral true false = false := by decide

/-- Quién dirige una sesión del Consejo Nacional Electoral. -/
inductive DirigeLaSesion where
  | presidencia
  | vicepresidencia
  | consejeroDesignado
  deriving Repr, DecidableEq

/-- Art. 26: las sesiones "las dirigirá la Presidenta o Presidente, en su
ausencia, la Vicepresidenta o Vicepresidente y, ocasionalmente, la consejera o
consejero que se designe, cuando falten tales autoridades." -/
def dirigeLaSesion (estaPresidencia estaVicepresidencia : Bool) : DirigeLaSesion :=
  if estaPresidencia then .presidencia
  else if estaVicepresidencia then .vicepresidencia
  else .consejeroDesignado

/-- Art. 34: el suplente se convoca "en orden de prelación" y, si el que sigue
no puede principalizarse, "la Secretaría General convocará al siguiente para que
asuma su condición." `suplentes` va en orden de prelación. -/
def suplentePrincipalizado (suplentes : List Nat) (puede : Nat → Bool) : Option Nat :=
  suplentes.find? puede

example : suplentePrincipalizado [1, 2, 3, 4, 5] (fun s => s != 1) = some 2 := by decide

/-- El convocado siempre es un suplente que puede asumir. -/
theorem suplente_convocado_puede (l : List Nat) (p : Nat → Bool) (s : Nat)
    (h : suplentePrincipalizado l p = some s) : p s = true ∧ s ∈ l :=
  ⟨List.find?_some h, List.mem_of_find?_eq_some h⟩

/-! ## Arts. 67 y 70: el Tribunal Contencioso Electoral -/

/-- Lo que el Art. 220 de la Constitución pide para el Tribunal, leído de los
mismos datos de una abogada o un abogado. -/
def comoCandidatoTCE (a : Abogado) : CandidatoTCE where
  ecuatoriano := a.ecuatoriano
  derechosPoliticos := a.enGoceDerechosPoliticos
  tituloTercerNivelDerecho := a.tituloTercerNivelDerecho
  probidadNotoria := a.probidadNotoria
  aniosEjercicio := a.aniosEjercicio

/-- Art. 67: para ser juez del Tribunal "se requerirán los mismos requisitos
exigidos para ser juez o jueza de la Corte Nacional de Justicia y aquellos
establecidos en la Constitución de la República." -/
def cumpleArt67 (a : Abogado) : Bool := cumpleArt183 a && puedeSerMiembroTCE (comoCandidatoTCE a)

/-- Las dos remisiones piden lo mismo: los Arts. 183 y 220 de la Constitución
tienen los mismos requisitos. -/
theorem art67_es_art183 (a : Abogado) : cumpleArt67 a = cumpleArt183 a := by
  have h : puedeSerMiembroTCE (comoCandidatoTCE a) = cumpleArt183 a := rfl
  simp [cumpleArt67, h]

/-- Art. 70, numeral 8: el Tribunal dicta "en los casos de fallos contradictorios,
por mayoría de votos de sus miembros, la disposición que debe regir para el
futuro". -/
def fijaReglaPorFallosContradictorios (votos : Nat) : Bool := mayoriaAbsoluta votos juecesArt63

/-- La mayoría de los cinco miembros son tres votos, los mismos que pide el Art.
66 para resolver. -/
theorem regla_con_tres_votos (v : Nat) : fijaReglaPorFallosContradictorios v = decide (3 ≤ v) := by
  simp only [fijaReglaPorFallosContradictorios, mayoriaAbsoluta, juecesArt63]
  congr 1
  apply propext
  omega

/-! ## Arts. 37, 49, 52 y 82: plazos y multa -/

/-- Art. 37, numeral 8: la junta remite el expediente al Tribunal "dentro del
plazo de dos días contados a partir de la presentación" del recurso. -/
def expedienteDeLaJuntaATiempo (dias : Nat) : Bool := dias ≤ 2

/-- Art. 49, numeral 12: al vocal que no participa en la capacitación se le
impone "una multa del valor equivalente al diez por ciento del salario básico
unificado." -/
def multaPorNoCapacitarse (salarioBasico : Centavos) : Centavos := porcentaje 10 salarioBasico

/-- Es el mismo porcentaje de la multa por no votar (Art. 292). -/
theorem no_capacitarse_como_no_votar (s : Centavos) : multaPorNoCapacitarse s = multaNoVotar s :=
  rfl

/-- Art. 52: "En el plazo máximo de quince días desde la fecha de convocatoria a
elecciones", las representaciones diplomáticas inician la difusión del proceso
en el exterior. -/
def difusionExteriorATiempo (diasDesdeLaConvocatoria : Nat) : Bool := diasDesdeLaConvocatoria ≤ 15

/-- Art. 82: el padrón se actualiza con los cambios de domicilio "que se
hubieren realizado hasta noventa (90) días plazo antes de la convocatoria al
proceso electoral." -/
def cambioDeDomicilioCuenta (diasAntesDeLaConvocatoria : Nat) : Bool :=
  90 ≤ diasAntesDeLaConvocatoria

/-- El último día para cambiar de domicilio es el día en que se dispone entregar
el registro a las organizaciones (Art. 78). -/
theorem cambio_hasta_la_entrega_del_registro (d : Nat) :
    cambioDeDomicilioCuenta d = decide (diasEntregaAntesDeConvocar ≤ d) := rfl

/-! ## Art. 93: reelección, renuncia y licencia -/

/-- Art. 93: los dignatarios "podrán reelegirse por una sola vez, consecutiva o
no, para el mismo cargo." -/
def puedeReelegirseArt93 (veces : Nat) : Bool := veces ≤ 1

/-- Es el límite del Art. 114 de la Constitución. -/
theorem art93_es_art114 (n : Nat) : puedeReelegirseArt93 n = puedeReelegirseArt114 n := rfl

/-- Art. 93: es también reelección la de quien pasó a otro cargo "por
subrogación definitiva", "siempre que tal subrogación se haya producido con dos
años de anticipación por lo menos, a la fecha de presentación de sus
candidaturas". Esa subrogación cuenta como una elección para el cargo al que
pasó (I-1022). `anios` son los transcurridos desde la subrogación. -/
def vecesEnElCargo (elecciones : Nat) (subrogacionHaceAnios : Option Nat) : Nat :=
  match subrogacionHaceAnios with
  | some a => if 2 ≤ a then elecciones + 1 else elecciones
  | none => elecciones

/-- Quien subrogó tres años antes y luego fue elegido no puede volver a
postularse a ese cargo; si subrogó un año antes, sí. -/
example : puedeReelegirseArt93 (vecesEnElCargo 1 (some 3)) = false ∧
    puedeReelegirseArt93 (vecesEnElCargo 1 (some 1)) = true := by decide

/-- Qué debe hacer con su cargo una autoridad que se postula. -/
inductive CondicionPrevia where
  | renunciarAntesDeInscribirse
  | licenciaDesdeLaCampana
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 93: quien va por un cargo diferente debe "renunciar al que desempeñan
antes de presentar la solicitud de inscripción de su candidatura"; quien busca
la reelección inmediata usa "licencia sin remuneración desde el inicio de la
campaña electoral." La regla no rige para los suplentes que "no estén en el
ejercicio de las funciones de principales". -/
def condicionParaPostularse (enFunciones mismoCargo : Bool) : CondicionPrevia :=
  if !enFunciones then .ninguna
  else if mismoCargo then .licenciaDesdeLaCampana
  else .renunciarAntesDeInscribirse

/-! ## Arts. 94 y 100: primarias e inscripción -/

/-- Art. 94: "al menos el cincuenta por ciento de todas las listas de
candidaturas pluripersonales y unipersonales para elecciones primarias o procesos
democráticos electorales internos, estarán encabezadas por mujeres." -/
def primariasEncabezadasPorMujeres (cabezas : List Constitucion.Sexo) : Bool :=
  alMenos 1 2 (mujeres cabezas) cabezas.length

/-- Es la misma cuota que el Art. 99 pide para las listas inscritas. -/
theorem art94_es_art99 (c : List Constitucion.Sexo) :
    primariasEncabezadasPorMujeres c = mitadEncabezadaPorMujeres c := by
  simp only [primariasEncabezadasPorMujeres, mitadEncabezadaPorMujeres, alMenos, Nat.mul_one,
    Nat.mul_comm]

/-- Ante quién se presenta una candidatura. -/
inductive ReceptorDeCandidaturas where
  | consejoNacionalElectoral
  | consulado
  | juntaProvincialElectoral
  deriving Repr, DecidableEq

/-- Art. 100: las candidaturas presidenciales, nacionales y andinas se presentan
"ante el Consejo Nacional Electoral"; las del exterior, "ante el Consejo Nacional
Electoral o ante los Consulados del Ecuador"; las provinciales y locales, "ante la
Junta Provincial Electoral correspondiente". El artículo no nombra las del
Consejo de Participación, a las que no postulan los partidos (Art. 207 de la
Constitución): la lista queda vacía. -/
def anteQuienSePresenta : DignidadPopular → List ReceptorDeCandidaturas
  | .presidenciaYVicepresidencia | .asambleaNacional | .parlamentoAndino =>
    [.consejoNacionalElectoral]
  | .asambleaPorElExterior => [.consejoNacionalElectoral, .consulado]
  | .asambleaProvincial | .gobiernoLocal => [.juntaProvincialElectoral]
  | .consejoDeParticipacion => []

/-- Lo que se inscribe ante la junta provincial no se vota desde el exterior. -/
theorem junta_provincial_no_exterior (d : DignidadPopular)
    (h : anteQuienSePresenta d = [.juntaProvincialElectoral]) :
    seEligeDesdeElExterior d = false := by
  cases d <;> simp_all [anteQuienSePresenta, seEligeDesdeElExterior]

/-! ## Arts. 136 y 141: actas y escrutinio nacional -/

/-- Art. 136: el acta de la sesión debe "ser firmada, al menos, por el
presidente y secretario." -/
def actaDeLaSesionFirmada (f : FirmasDelActa) : Bool := f.presidente && f.secretario

/-- El acta sin alguna de las dos firmas es la que anula el escrutinio (Art.
144, numeral 2). -/
theorem acta_sin_firma_anula (f : FirmasDelActa) :
    nulidadDelEscrutinio false f false = !actaDeLaSesionFirmada f := by
  cases f with
  | mk p s => cases p <;> cases s <;> rfl

/-- Art. 136: "Si los escrutinios duran más de un día, se levantará un acta por
cada jornada", y al concluir "se levantará por duplicado el acta general". Cuenta
las actas de jornada y la general. -/
def actasDelEscrutinio (jornadas : Nat) : Nat := jornadas + 1

/-- Art. 141: el Consejo se instala en audiencia de escrutinio nacional "no antes
de tres (3) días ni después de siete (7), contados desde aquel en que se
realizaron las elecciones." -/
def escrutinioNacionalEnPlazo (diasDesdeLaEleccion : Nat) : Bool :=
  3 ≤ diasDesdeLaEleccion && diasDesdeLaEleccion ≤ 7

/-- La audiencia nacional se instala antes de que venza el plazo de diez días de
las juntas (Art. 132): puede empezar con escrutinios provinciales en curso. -/
theorem escrutinio_nacional_antes_del_dia_diez (d : Nat)
    (h : escrutinioNacionalEnPlazo d = true) : escrutinioATiempo d false = true := by
  simp only [escrutinioNacionalEnPlazo, escrutinioATiempo, Bool.and_eq_true, Bool.false_or,
    decide_eq_true_eq] at *
  omega

/-! ## Art. 146: defectos que no anulan -/

/-- Los hechos que el Art. 146 excluye como causa de nulidad, por numeral. -/
inductive DefectoSinNulidad where
  /-- 1. "incapacidad o inhabilidad de uno o más de sus vocales" -/
  | vocalInhabil
  /-- 2. vocal nombrado para otra junta "de la misma parroquia" -/
  | vocalDeOtraJunta
  /-- 3. "La falta de posesión de un Vocal" con nombramiento -/
  | vocalSinPosesion
  /-- 4. más de una persona "para una misma vocalía" -/
  | vocaliaDuplicada
  /-- 5. actuaciones del vocal "anteriores a la notificación" de su revocación -/
  | vocalRevocadoAunNoNotificado
  /-- 6. "El error en el nombre de un Vocal" -/
  | errorEnElNombre
  /-- 7. "un homónimo del Vocal nombrado" -/
  | homonimo
  /-- 8. "La ausencia del Presidente, de un Vocal o del Secretario" -/
  | ausenciaDeUno
  /-- 9. "El error de cálculo o cualquier otro error evidente en las actas" -/
  | errorDeCalculo
  /-- 10. enmendaduras que no "hayan sido salvadas" -/
  | enmendaduraNoSalvada
  /-- 11. si "solo faltare la firma del Presidente o solo la del Secretario" -/
  | faltaUnaFirma
  /-- 12. personas "que no reúnan los requisitos señalados en estas normas" -/
  | integranteSinRequisitos
  /-- 13. intervención "sin contar con la correspondiente designación" -/
  | intervencionSinDesignacion
  deriving Repr, DecidableEq

/-- Lo que se alega para anular la votación de una junta receptora. -/
inductive AlegacionDeNulidad where
  | defecto (d : DefectoSinNulidad)
  | causalDelArt143 (h : HechosDeLaVotacion)
  deriving Repr, DecidableEq

/-- Art. 146: ninguno de los trece defectos anula, y "En general, en caso de
duda, se estará por la validez de las votaciones." La nulidad queda para las
causales del Art. 143. -/
def anulaLaVotacion : AlegacionDeNulidad → Bool
  | .defecto _ => false
  | .causalDelArt143 h => nulidadDeLaVotacion h

theorem ningun_defecto_anula (d : DefectoSinNulidad) : anulaLaVotacion (.defecto d) = false := rfl

/-- El numeral 11 del Art. 146 coincide con el numeral 4 del Art. 143: con una
firma de las dos, la votación no se anula por falta de firmas. -/
theorem una_firma_no_anula (f : FirmasDelActa) (h : (f.presidente || f.secretario) = true) :
    nulidadPorFirmas f = false := by
  cases f with
  | mk p s => cases p <;> cases s <;> simp_all [nulidadPorFirmas]

end LeyesEcuador.CodigoDemocracia
