import LeyesEcuador.CodigoFuncionJudicial.CofjCarrera
import LeyesEcuador.CodigoFuncionJudicial.CofjDisciplina
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Inhabilidades, incompatibilidades y salida del cargo (Código Orgánico de la Función Judicial, Arts. 41, 77, 78, 79, 120, 121, 122, 127 y 128)

Autor: Daniel Sánchez

Quién no puede entrar a la Función Judicial, quién tiene que cambiar de unidad por parentesco, y las
tres formas de salir contra la propia voluntad: cesación, remoción y destitución.

El Código da dos fechas distintas para la renuncia de un juez que quiere ser candidato: seis meses antes
de la elección (Arts. 16 y 98) o seis meses antes de inscribirse (Art. 120). La segunda llega antes. El
modelo aplica la primera, `juezPuedeSerCandidato` (I-2518).
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha sumarMeses)

/-! ## Art. 77: inhabilidades -/

/-- Delitos y contravenciones que el Art. 77, numeral 2, separa. -/
inductive Condena where
  /-- Prevaricato, violencia contra la mujer o el núcleo familiar, concusión, cohecho, extorsión, peculado
  o defraudación al Estado. -/
  | deLaLista
  | otra
  deriving Repr, DecidableEq

/-- Art. 77, numeral 2: está inhabilitado el condenado "por sentencia ejecutoriada con pena privativa de
libertad, mientras esta subsista", y por prevaricato, violencia contra la mujer o el núcleo familiar,
concusión, cohecho, extorsión, peculado o defraudación, "la inhabilidad será definitiva". -/
def inhabilitaCondena (c : Condena) (ejecutoriada penaPrivativa penaSubsiste : Bool) : Bool :=
  ejecutoriada &&
    match c with
    | .deLaLista => true
    | .otra => penaPrivativa && penaSubsiste

/-- Cumplida la pena, quien fue condenado por peculado sigue inhabilitado y quien lo fue por otro delito
ya no. -/
theorem pena_cumplida (p : Bool) :
    inhabilitaCondena .deLaLista true p false = true ∧ inhabilitaCondena .otra true p false = false := by
  cases p <;> decide

/-- Situación de quien quiere entrar o permanecer, según los diez numerales del Art. 77. -/
structure Situacion where
  interdiccionOConcursoSinRehabilitar : Bool
  condenaInhabilitante : Bool
  llamadoAJuicioPorDelito : Bool
  absuelto : Bool
  suspendidoEnLaProfesion : Bool
  /-- Otro cargo público o representación popular. -/
  otroCargoOEleccionPopular : Bool
  /-- Ese cargo es docencia universitaria fuera de horario. -/
  esDocenciaFueraDeHorario : Bool
  destituidoEnFirme : Bool
  ministroDeCultoEnEjercicio : Bool
  inhabilidadDelServicioPublico : Bool
  incompatibilidadFamiliar : Bool
  bienesEnParaisosFiscales : Bool
  deriving Repr, DecidableEq

/-- Art. 77: "No puede ser nombrado ni desempeñar un puesto o cargo en la Función Judicial" quien esté en
interdicción o concurso "mientras no se rehabilite", tenga una condena inhabilitante, haya sido llamado a
juicio "por providencia ejecutoriada, mientras no haya sido absuelto", esté "suspendido en el ejercicio
de la profesión", tenga otro cargo público "con excepción de la docencia universitaria que podrá
realizarse únicamente fuera de horario de trabajo", haya sido destituido "con resolución firme", sea
ministro de culto "mientras se halle en ejercicio de su ministerio", tenga una inhabilidad del servicio
público o de familia, o "Quien tuviere bienes o capitales en paraísos fiscales." -/
def inhabilitado (s : Situacion) : Bool :=
  s.interdiccionOConcursoSinRehabilitar || s.condenaInhabilitante ||
    (s.llamadoAJuicioPorDelito && !s.absuelto) || s.suspendidoEnLaProfesion ||
    (s.otroCargoOEleccionPopular && !s.esDocenciaFueraDeHorario) || s.destituidoEnFirme ||
    s.ministroDeCultoEnEjercicio || s.inhabilidadDelServicioPublico || s.incompatibilidadFamiliar ||
    s.bienesEnParaisosFiscales

/-- Una persona sin ninguna de las situaciones. -/
def sinImpedimentos : Situacion :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩

/-- El llamamiento a juicio inhabilita antes de que haya condena, y la absolución lo levanta. -/
theorem llamado_a_juicio_inhabilita_hasta_la_absolucion :
    inhabilitado { sinImpedimentos with llamadoAJuicioPorDelito := true } = true ∧
      inhabilitado { sinImpedimentos with llamadoAJuicioPorDelito := true, absuelto := true } = false := by
  decide

/-- Art. 41: la verificación se hace "obligatoriamente, al inicio del proceso de ingreso al servicio" y
después de forma periódica, aleatoria "o a petición de parte interesada siempre que, en este último
caso, se acompañen pruebas pertinentes." -/
def verificacionProcede (alIngreso periodicaOAleatoria aPeticion conPruebas : Bool) : Bool :=
  alIngreso || periodicaOAleatoria || (aPeticion && conPruebas)

/-! ## Arts. 78, 79 y 128: parentesco -/

/-- Art. 78: no puede ser nombrado "Quien sea cónyuge, tenga unión de hecho o sea familiar hasta el cuarto
grado de consanguinidad o segundo de afinidad de la autoridad nominadora", ni quien tenga ese vínculo con
otro servidor "que preste sus servicios en la misma dependencia." -/
def incompatiblePorFamilia (conLaAutoridad conColegaDeLaDependencia : LOSEP.Vinculo) : Bool :=
  LOSEP.vinculoDeNepotismo conLaAutoridad || LOSEP.vinculoDeNepotismo conColegaDeLaDependencia

/-- El Código va más allá del nepotismo de la LOSEP: dos primos no pueden trabajar en el mismo juzgado
aunque ninguno haya nombrado al otro. -/
theorem primos_en_el_mismo_juzgado :
    incompatiblePorFamilia .ninguno (.consanguinidad 4) = true ∧
      LOSEP.esNepotismo ⟨.ninguno, true, false⟩ = false := by decide

/-- Qué se hace con una incompatibilidad familiar. -/
inductive EfectoFamiliar where
  | ninguno
  | traslado
  | remocion
  deriving Repr, DecidableEq

/-- Art. 79: a quien le alcance la incompatibilidad cuando ya ocupaba el cargo legalmente "será trasladado a
otra unidad donde no exista la incompatibilidad, en la misma categoría o con la misma remuneración." Art.
122, numeral 2: se remueve a quien "hubiere sido nombrado y posesionado no obstante estar incurso en la
incompatibilidad por nepotismo". Lo que cuenta es el momento. -/
def efectoFamiliar (existiaAlNombrarlo existeAhora : Bool) : EfectoFamiliar :=
  if existiaAlNombrarlo then .remocion else if existeAhora then .traslado else .ninguno

/-- Casarse con una colega del mismo juzgado cuesta el puesto de trabajo, no el cargo. -/
example : efectoFamiliar false true = .traslado := rfl

/-- Art. 128, numeral 4: el juez no puede resolver causas en que intervengan "los amigos íntimos o enemigos
capitales o manifiestos y los parientes hasta el cuarto grado de consanguinidad o segundo de afinidad".
El cónyuge y el conviviente no están nombrados; se incluyen porque quien no puede juzgar a su cuñado
menos puede juzgar a su cónyuge (I-2519). -/
def juezImpedido (amigoIntimoOEnemigo : Bool) (v : LOSEP.Vinculo) : Bool :=
  amigoIntimoOEnemigo || LOSEP.vinculoDeNepotismo v

/-! ## Arts. 16, 98 y 120: el juez que quiere ser candidato -/

/-- Art. 120, numeral 5: "las juezas y jueces deberán renunciar por lo menos seis meses antes de la fecha de
inscripción de su candidatura". -/
def renunciaATiempoArt120 (renuncia inscripcion : Fecha) : Bool :=
  (sumarMeses renuncia 6).noDespues inscripcion

/-- Quien cumple el Art. 120 cumple también los Arts. 16 y 98: la inscripción siempre es anterior a la
elección. -/
theorem art120_es_mas_estricto (r i e : Fecha) (hie : i.noDespues e = true)
    (h : renunciaATiempoArt120 r i = true) : juezPuedeSerCandidato (some r) e = true := by
  simp only [renunciaATiempoArt120, juezPuedeSerCandidato, Fecha.noDespues, decide_eq_true_eq] at *
  omega

/-- Al revés no vale, y por eso importa cuál se aplica: el modelo sigue los Arts. 16 y 98 (I-2518). Con
elección el 14 de febrero de 2027 e inscripción el 1 de octubre de 2026, quien renunció el 1 de agosto de 2026 cumple el Art. 16 y no el Art. 120. -/
theorem los_dos_plazos_chocan :
    juezPuedeSerCandidato (some ⟨2026, 8, 1⟩) ⟨2027, 2, 14⟩ = true ∧
      renunciaATiempoArt120 ⟨2026, 8, 1⟩ ⟨2026, 10, 1⟩ = false := by decide

/-! ## Arts. 120 a 122 y 127: cesar, ser removido, ser destituido -/

/-- Causas por las que se deja de pertenecer a la Función Judicial. -/
inductive CausaDeCesacion where
  | fallecimiento
  | finDelPeriodo
  | renunciaAceptada
  | otroCargoPublico
  | eleccionPopular
  | remocion
  | destitucion
  | retiroVoluntario
  deriving Repr, DecidableEq

/-- Art. 122: "La remoción de su puesto o cargo no constituirá sanción disciplinaria". De las ocho causas
del Art. 120, solo la destitución lo es. -/
def esSancionDisciplinaria (c : CausaDeCesacion) : Bool := c == .destitucion

/-- Por qué se remueve a alguien (Art. 122). -/
inductive MotivoDeRemocion where
  | inhabilidad
  | nepotismoAlNombrar
  | segundaEvaluacionInsuficiente
  deriving Repr, DecidableEq

/-- Art. 122: el removido puede volver a concursar "una vez que se hubiesen subsanado los motivos por los
cuales fue removido, salvo el caso de la servidora o servidor que haya sido removido por haber merecido
una evaluación negativa". -/
def puedeVolverAConcursar (m : MotivoDeRemocion) (subsanado : Bool) : Bool :=
  m != .segundaEvaluacionInsuficiente && subsanado

/-- Quien sale por dos malas evaluaciones queda fuera como un destituido, aunque el Código diga que la
remoción no es sanción: ninguno de los dos puede volver. -/
theorem mala_evaluacion_cierra_la_puerta (s : Bool) :
    puedeVolverAConcursar .segundaEvaluacionInsuficiente s = false ∧
      inhabilitado { sinImpedimentos with destituidoEnFirme := true } = true ∧
      esSancionDisciplinaria .remocion = false := by
  cases s <;> decide

/-- El Art. 122, numeral 3, remueve "Cuando, por segunda ocasión en las evaluaciones periódicas de
desempeño, no superare los mínimos requeridos." Coincide con la segunda evaluación del Art. 87. -/
theorem segunda_ocasion_como_art87 (p : Bool) (s : Option Bool) :
    resultadoDeEvaluacion p s = .removido → p = false ∧ s = some false :=
  (remocion_exige_dos p s).mp

/-- Art. 121: quien cesa "desempeñará funciones prorrogadas hasta ser legalmente reemplazado." Y no queda
libre de responsabilidad "sino únicamente cuando haya entregado los archivos, documentos, bienes y
depósitos". No puede prorrogarse quien murió, ni quien fue removido o destituido (I-2520). -/
def continuaProrrogado (c : CausaDeCesacion) (yaFueReemplazado : Bool) : Bool :=
  !yaFueReemplazado && c != .fallecimiento && c != .remocion && c != .destitucion

def liberadoDeResponsabilidad (_ceso entregoArchivosYBienes : Bool) : Bool := entregoArchivosYBienes

/-- Art. 127: las secretarias, secretarios y demás servidores "que demoraren de forma injustificada o
negligente poner al despacho los expedientes de su oficina, o hacer la entrega que se les hubiere
ordenado, serán destituidos." -/
def demoraDelSecretario (injustificadaONegligente : Bool) : Option Sancion :=
  if injustificadaONegligente then some .destitucion else none

/-- La demora del secretario cuesta el cargo. La del juez que incumple los plazos de una adopción es una
falta leve desde agosto de 2026. -/
theorem demora_de_secretario_y_de_juez :
    demoraDelSecretario true = some .destitucion ∧
      (retrasoEnAdopcionEsLeve true true).map (sancionAdmisible false · .destitucion) = some false := by decide

end LeyesEcuador.CodigoFuncionJudicial
