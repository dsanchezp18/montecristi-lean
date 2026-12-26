import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.LOSEP.CompensacionYSupresion

/-!
# Personal académico (Ley Orgánica de Educación Superior, Arts. 70, 149 a 152, 157 y 158)

Autor: Daniel Sánchez

El régimen laboral de cada trabajador de una institución de educación
superior, las dedicaciones en horas, los cargos simultáneos, los requisitos de
los profesores titulares, el jurado de los concursos, la licencia para el
doctorado, el año sabático y la prohibición de jubilar a un docente por su
edad.

La ley fija tres dedicaciones (40, 20 y menos de 20 horas) y no nombra las
jornadas de 21 a 39 horas: el modelo no les asigna ninguna. El 40 % de
miembros externos del jurado se lee como un mínimo (I-2401). La prohibición de
cargos simultáneos a tiempo completo alcanza a todos los cargos (I-2402). La
prohibición de jubilar por edad se aplica al docente aunque la LOSEP ordene el
retiro a los setenta años (I-2403).

Fuente: Ley Orgánica de Educación Superior, texto consolidado de Lexis con
última reforma del 14-VIII-2026. El último inciso del Art. 70 y el Art. 150.1
los agregó la ley del R.O.-7S. 38, 14-V-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.EducacionSuperior

/-! ## Art. 70: régimen laboral -/

/-- Los cuatro regímenes que nombra el Art. 70. -/
inductive RegimenLaboral where
  | losep
  | codigoDelTrabajo
  | carreraYEscalafon
  | especialDeParticulares
  deriving DecidableEq, Repr

/-- Art. 70: el personal no académico de las instituciones públicas tiene como
régimen "el previsto en la Ley Orgánica del Servicio Público"; el de las
particulares "se regirá por el Código del Trabajo". Los profesores de las
públicas son "servidores públicos sujetos a un régimen propio", y para los de
las particulares se "establecerá un régimen especial de trabajo". No se modelan
los visitantes u ocasionales, que "podrán tener un régimen especial de
contratación y remuneraciones". -/
def regimenLaboral (academico publica : Bool) : RegimenLaboral :=
  match academico, publica with
  | false, true => .losep
  | false, false => .codigoDelTrabajo
  | true, true => .carreraYEscalafon
  | true, false => .especialDeParticulares

/-- Los cuatro casos llevan a cuatro regímenes distintos. -/
theorem regimenes_distintos (a p a' p' : Bool)
    (h : regimenLaboral a p = regimenLaboral a' p') : a = a' ∧ p = p' := by
  cases a <;> cases p <;> cases a' <;> cases p' <;> simp_all [regimenLaboral]

/-- Medidas que una institución puede tomar frente a la edad de un docente. -/
inductive MedidaPorEdad where
  | obligarAJubilarse
  | reducirCargaHoraria
  | cambiarFunciones
  | limitarAccesoACargoAcademico
  | compensarElRetiroVoluntario
  deriving DecidableEq, Repr

/-- Art. 70: las instituciones "no podrán obligar a ningún docente a acogerse a
la jubilación por razones de edad", y se prohíbe "la reducción de la carga
horaria o el cambio de funciones de las y los docentes por el solo hecho de
haber cumplido la edad necesaria para jubilarse". Art. 150.1: "No se podrá
limitar el acceso o permanencia a cargos académicos debido a la edad." El
retiro voluntario con requisitos de jubilación sí procede, y con compensación.
Vale igual para instituciones públicas y particulares. -/
def medidaPorEdadPermitida : MedidaPorEdad → Bool
  | .compensarElRetiroVoluntario => true
  | _ => false

/-- Art. 70: "En el caso de que cumplan con los requisitos establecidos en las
leyes de Seguridad Social para la jubilación, podrán retirarse de la docencia
voluntariamente". -/
def docentePuedeRetirarseConCompensacion (requisitosDeJubilacion quiereRetirarse : Bool) : Bool :=
  requisitosDeJubilacion && quiereRetirarse

/-- Si el docente de una institución pública sale por edad: la regla general
del Art. 81 de la LOSEP lo ordena a los setenta años y su último inciso lo deja
como excepción en la educación superior. El Art. 70 no admite excepciones: las
instituciones "no podrán obligar a ningún docente a acogerse a la
jubilación por razones de edad" (I-2403). -/
def docenteDebeRetirarsePorEdad (edad : Nat) (requisitosDeJubilacion casoExcepcional : Bool) :
    Bool :=
  LOSEP.retiroObligatorioSegunInstitucion edad requisitosDeJubilacion true casoExcepcional &&
    medidaPorEdadPermitida .obligarAJubilarse

/-- Las dos leyes chocan solo en el caso excepcional: con setenta años y requisitos,
la LOSEP permite retirar al docente y la LOES lo impide. -/
theorem docente_no_se_retira_por_edad (edad : Nat) (r e : Bool) :
    docenteDebeRetirarsePorEdad edad r e = false ∧
      LOSEP.retiroObligatorioSegunInstitucion 70 true true true = true := by
  constructor
  · simp [docenteDebeRetirarsePorEdad, medidaPorEdadPermitida]
  · decide

/-! ## Art. 149: dedicación -/

inductive Dedicacion where
  | tiempoCompleto
  | medioTiempo
  | tiempoParcial
  deriving DecidableEq, Repr

/-- Art. 149: "La dedicación a tiempo completo será de cuarenta horas
semanales; a medio tiempo de veinte horas semanales; y, a tiempo parcial de
menos de veinte horas semanales." `none` si las horas no corresponden a
ninguna de las tres. -/
def dedicacionSegunHoras (horas : Nat) : Option Dedicacion :=
  if horas = 0 then none
  else if horas < 20 then some .tiempoParcial
  else if horas = 20 then some .medioTiempo
  else if horas = 40 then some .tiempoCompleto
  else none

/-- La ley no nombra las jornadas de 21 a 39 horas. -/
theorem jornada_sin_nombre (h : Nat) (h1 : 20 < h) (h2 : h < 40) :
    dedicacionSegunHoras h = none := by
  unfold dedicacionSegunHoras
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

example : dedicacionSegunHoras 19 = some .tiempoParcial ∧
    dedicacionSegunHoras 20 = some .medioTiempo ∧
    dedicacionSegunHoras 21 = none ∧
    dedicacionSegunHoras 40 = some .tiempoCompleto := by decide

/-- Art. 149: los profesores "podrán desempeñar simultáneamente dos o más
cargos en el sistema educativo, público o particular, siempre y cuando la
dedicación de estos cargos no sea a tiempo completo y no afecte la calidad de
la educación superior". Con un solo cargo no hay nada que comprobar. Ninguno
de los cargos simultáneos puede ser a tiempo completo (I-2402). -/
def cargosSimultaneosPermitidos (cargos : List Dedicacion) (afectaLaCalidad : Bool) : Bool :=
  decide (cargos.length ≤ 1) || (!cargos.contains .tiempoCompleto && !afectaLaCalidad)

/-- Quien tiene un cargo a tiempo completo no puede sumar otro, por pequeño
que sea. -/
theorem tiempo_completo_no_admite_otro (otro : Dedicacion) (resto : List Dedicacion) (a : Bool) :
    cargosSimultaneosPermitidos (.tiempoCompleto :: otro :: resto) a = false := by
  simp [cargosSimultaneosPermitidos]

example : cargosSimultaneosPermitidos [.medioTiempo, .medioTiempo] false = true ∧
    cargosSimultaneosPermitidos [.tiempoCompleto] false = true := by decide

/-! ## Arts. 150 y 152: titulares y concursos -/

/-- Lo que se comprueba de un aspirante a profesor titular principal. -/
structure AspiranteATitular where
  /-- Doctorado (PhD o equivalente) afín al campo amplio. -/
  doctoradoAfin : Bool
  reconocimientoDeTrayectoria : Bool
  /-- Obras de relevancia o artículos indexados en el campo afín. -/
  tieneObrasAfines : Bool
  ganoElConcurso : Bool
  aniosDocencia : Nat
  requisitosDelEstatuto : Bool
  deriving DecidableEq, Repr

/-- Art. 150: el titular principal necesita doctorado "o reconocimiento de
trayectoria", obras o artículos, "Ser ganador del correspondiente concurso
público de merecimientos y oposición" y "Tener cuatro años de experiencia
docente, y reunir los requisitos adicionales, señalados en los estatutos". -/
def requisitosTitularPrincipal (a : AspiranteATitular) : Bool :=
  (a.doctoradoAfin || a.reconocimientoDeTrayectoria) && a.tieneObrasAfines &&
    a.ganoElConcurso && decide (4 ≤ a.aniosDocencia) && a.requisitosDelEstatuto

example : requisitosTitularPrincipal ⟨true, false, true, true, 4, true⟩ = true ∧
    requisitosTitularPrincipal ⟨true, false, true, true, 3, true⟩ = false ∧
    requisitosTitularPrincipal ⟨false, true, true, true, 4, true⟩ = true := by decide

/-- Art. 150: "Los profesores titulares agregados o auxiliares deberán contar como
mínimo con título de maestría afín al área en que ejercerán la cátedra, los demás
requisitos se establecerán en el reglamento respectivo." Es un mínimo: sirve también
un doctorado afín. -/
def requisitosTitularAgregadoOAuxiliar (maestriaAfinOSuperior requisitosDelReglamento : Bool) :
    Bool :=
  maestriaAfinOSuperior && requisitosDelReglamento

example : requisitosTitularAgregadoOAuxiliar false true = false := by decide

/-- Art. 152: en las públicas el concurso se convoca "a través de al menos dos
medios de comunicación escrito masivo", en la red del Sistema Nacional de
Información "y en los medios oficiales de la universidad o escuela politécnica
convocante". -/
def convocatoriaValida (mediosEscritos : Nat) (redDelSistema mediosOficiales : Bool) : Bool :=
  decide (2 ≤ mediosEscritos) && redDelSistema && mediosOficiales

/-- Art. 152: los miembros del jurado "serán docentes y deberán estar
acreditados como profesores titulares en sus respectivas universidades y
estarán conformados por un 40% de miembros externos a la universidad o escuela
politécnica que está ofreciendo la plaza titular". El 40 % se toma como mínimo
(I-2401). Rige en las públicas; en las particulares decide el estatuto. -/
def juradoValido (miembros titulares externos : Nat) : Bool :=
  decide (0 < miembros) && decide (titulares = miembros) && decide (externos ≤ miembros) &&
    Constitucion.alMenos 40 100 externos miembros

/-- Un jurado cumple el 40 % exacto solo si su número de miembros es múltiplo
de cinco; por eso el porcentaje no puede leerse como cifra exacta para
cualquier jurado. -/
theorem cuarenta_exacto_solo_en_multiplos_de_cinco (m e : Nat) (h : e * 100 = m * 40) :
    m % 5 = 0 := by omega

/-- Con tres miembros hacen falta dos externos; con cinco, dos. -/
example : juradoValido 3 3 1 = false ∧ juradoValido 3 3 2 = true ∧
    juradoValido 5 5 1 = false ∧ juradoValido 5 5 2 = true := by decide

/-- Art. 151: el personal académico "podrá ser cesado en sus funciones por los
resultados de sus evaluaciones, observando el debido proceso". Qué resultados
dan lugar a la cesación lo fija el reglamento de carrera. -/
def cesacionPorEvaluacion (resultadosSonCausalSegunReglamento debidoProceso : Bool) : Bool :=
  resultadosSonCausalSegunReglamento && debidoProceso

/-- Sin debido proceso no hay cesación, sea cual sea el resultado. -/
theorem sin_debido_proceso_no_hay_cesacion (r : Bool) :
    cesacionPorEvaluacion r false = false := by simp [cesacionPorEvaluacion]

/-! ## Arts. 157 y 158: licencia de doctorado y año sabático -/

/-- Art. 157: los "profesores titulares agregados de las universidades
públicas" que cursen un doctorado tienen licencia "por el tiempo estricto de
duración formal de los estudios". Meses de licencia. -/
def licenciaDeDoctorado (titularAgregado universidadPublica cursaDoctorado : Bool)
    (mesesFormales : Nat) : Nat :=
  if titularAgregado && universidadPublica && cursaDoctorado then mesesFormales else 0

/-- Art. 157: "En el caso de no graduarse en dichos programas el profesor de las
universidades públicas perderá su titularidad." -/
def conservaTitularidad (universidadPublica tomoLicencia seGraduo : Bool) : Bool :=
  !(universidadPublica && tomoLicencia && !seGraduo)

/-- Art. 158: "Luego de seis años de labores ininterrumpidas, los profesores o
profesoras titulares principales con dedicación a tiempo completo podrán
solicitar hasta doce meses de permiso". La máxima instancia colegiada académica
"analizará y aprobará el proyecto o plan académico". -/
def sabaticoProcede (aniosIninterrumpidos : Nat) (titularPrincipal : Bool)
    (dedicacion : Dedicacion) (mesesPedidos : Nat) (planAprobado : Bool) : Bool :=
  decide (6 ≤ aniosIninterrumpidos) && titularPrincipal && dedicacion == .tiempoCompleto &&
    decide (mesesPedidos ≤ 12) && planAprobado

example : sabaticoProcede 6 true .tiempoCompleto 12 true = true ∧
    sabaticoProcede 5 true .tiempoCompleto 12 true = false ∧
    sabaticoProcede 6 true .tiempoCompleto 13 true = false ∧
    sabaticoProcede 6 true .medioTiempo 12 true = false := by decide

/-- Art. 158: "en caso de no reintegrarse a sus funciones sin que medie debida
justificación, deberá restituir los valores recibidos por este concepto, con
los respectivos intereses legales". En centavos. -/
def restitucionPorSabatico (recibido interesesLegales : Centavos) (seReintegro justificado : Bool) :
    Centavos :=
  if seReintegro || justificado then 0 else recibido + interesesLegales

/-- Quien vuelve no devuelve nada; quien no vuelve sin justificación devuelve
al menos lo recibido. -/
theorem restitucion_sabatico (r i : Centavos) :
    restitucionPorSabatico r i true false = 0 ∧ r ≤ restitucionPorSabatico r i false false := by
  simp [restitucionPorSabatico]

end LeyesEcuador.EducacionSuperior
