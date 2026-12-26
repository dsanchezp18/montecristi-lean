import LeyesEcuador.FuncionLegislativa.LoflMayorias
import LeyesEcuador.CodigoDemocracia.Integracion
import LeyesEcuador.Constitucion.FinanzasPublicas

/-!
# Integración, instalación y autoridades (Ley Orgánica de la Función Legislativa, Arts. 4, 5, 10, 11, 16, 18, 19 y 20.1)

Autor: Daniel Sánchez

Cuántos integran la Asamblea, cuándo puede sesionar fuera de Quito, quién
dirige la primera sesión, cómo se eligen las siete autoridades, quién las
reemplaza y con cuántos votos se las destituye.
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion LeyesEcuador.CodigoDemocracia

/-! ## Art. 4: integración -/

/-- Art. 4: la Asamblea se integra por "Quince asambleístas elegidos en
circunscripción nacional"; dos "por cada provincia, y uno más por cada doscientos
mil habitantes o fracción que supere los ciento cincuenta mil"; "Seis asambleístas
elegidos en las circunscripciones especiales del exterior"; y los de regiones y
distritos metropolitanos, que fija otra ley y entran como dato. -/
def integrantesArt4 (poblaciones : List Nat) (deRegionesYDistritos : Nat) : Nat :=
  integrantesArt118 poblaciones + 6 + deRegionesYDistritos

/-- Los seis del exterior son los que reparte el Art. 150 del Código de la
Democracia. -/
theorem exterior_coincide_codigo_democracia : asambleistasExterior.sum = 6 := rfl

/-- Con el Censo 2022, Pichincha sin la población de Quito y los quince del
Distrito Metropolitano, el Art. 4 da los 151 integrantes de 2025. -/
theorem integrantes_2025 :
    integrantesArt4 ((censo2022.map (·.2)).map
        fun p => if p = 3089473 then 3089473 - quito2022 else p)
      (asambleistasProvinciales quito2022) = 151 := by decide

/-! ## Art. 5: sesiones fuera de la sede -/

/-- Art. 5: "De manera excepcional, se reunirá en cualquier parte del territorio
nacional o a través de medios telemáticos por convocatoria de la Presidenta o
Presidente de la Asamblea Nacional o por solicitud de las dos terceras partes de
sus integrantes". -/
def puedeSesionarFuera (convocaPresidencia : Bool) (solicitantes miembros : Nat) : Bool :=
  convocaPresidencia || calificada solicitantes miembros

/-- Art. 5: tras la solicitud, la convocatoria se hace "en el plazo máximo de
cuarenta y ocho horas desde la presentación de la solicitud". -/
def horasParaConvocarFuera : Nat := 48

/-- Art. 5: "a falta de convocatoria de la Presidenta o Presidente de la Asamblea
Nacional, con la voluntad de las dos terceras partes de sus integrantes, el Pleno
podrá autoconvocarse." Falta la convocatoria cuando pasaron las cuarenta y ocho
horas. -/
def puedeAutoconvocarse (horasDesdeLaSolicitud : Nat) (convocaPresidencia : Bool)
    (voluntades miembros : Nat) : Bool :=
  !convocaPresidencia && decide (horasParaConvocarFuera < horasDesdeLaSolicitud)
    && calificada voluntades miembros

/-- La Presidencia puede demorar una sesión fuera de la sede, no impedirla: con
los dos tercios que la pidieron, a la hora 49 el Pleno se convoca solo. -/
theorem presidencia_no_puede_impedir (v n : Nat) (h : calificada v n = true) :
    puedeSesionarFuera false v n = true ∧ puedeAutoconvocarse 49 false v n = true := by
  simp [puedeSesionarFuera, puedeAutoconvocarse, horasParaConvocarFuera, h]

/-- Art. 5: "En ausencia de autoridades, quien dirija la sesión será designada o
designado por decisión favorable de la mayoría absoluta." -/
def designaQuienDirige (votos miembros : Nat) : Bool := absolutaLofl votos miembros

/-! ## Arts. 10 y 11: instalación -/

/-- Art. 10: la Asamblea "se instalará en Quito, sin necesidad de convocatoria, el
catorce de mayo del año de su elección, a las diez horas." El 14 de mayo es el día
134 de un año no bisiesto. -/
def diaInstalacion : Nat := 31 + 28 + 31 + 30 + 14

/-- La Asamblea se instala diez días antes de posesionar a la Presidencia de la
República, el 24 de mayo. -/
theorem instalacion_diez_dias_antes : diaInstalacion + 10 = diaPosesion := by decide

/-- Art. 10: dirigen la sesión "los asambleístas nacionales que encabezaron las
tres listas con mayor votación a nivel nacional", y "En caso de inasistencia a la
sesión de instalación, de las y los asambleístas nacionales que encabezaron las
listas, asumirá en su lugar, la o el asambleísta siguiente de la respectiva lista".
`presentes` dice, en el orden de la lista, quién asistió. El resultado es la
posición de quien actúa, contada desde cero. -/
def actuaPorLaLista (presentes : List Bool) : Option Nat := presentes.findIdx? id

/-- Si quien encabeza la lista asistió, actúa sin que importe el resto. -/
theorem cabeza_presente_actua (resto : List Bool) :
    actuaPorLaLista (true :: resto) = some 0 := by
  simp [actuaPorLaLista, List.findIdx?_cons]

example : actuaPorLaLista [false, false, true] = some 2 := by decide

/-- El caso que el artículo no resuelve: nadie de la lista asistió. -/
example : actuaPorLaLista [false, false] = none := by decide

/-- Art. 11: verifica las credenciales "una comisión especial formada por cinco
asambleístas". -/
def miembrosComisionCredenciales : Nat := 5

/-- Las siete dignidades del Art. 10. -/
inductive Dignidad where
  | presidencia
  | primeraVicepresidencia
  | segundaVicepresidencia
  | vocal (n : Fin 4)
  deriving Repr, DecidableEq

def dignidades : List Dignidad :=
  [.presidencia, .primeraVicepresidencia, .segundaVicepresidencia,
   .vocal 0, .vocal 1, .vocal 2, .vocal 3]

/-- Las dignidades del Art. 10 son las que integran el órgano del Art. 122 de la
Constitución. -/
theorem dignidades_son_la_directiva : dignidades.length = miembrosDirectiva := rfl

/-- Art. 10: se posesiona a quienes "resulten electos por la mayoría absoluta de los
integrantes de la Asamblea Nacional". -/
def elegidaAutoridad (votos miembros : Nat) : Bool := absolutaLofl votos miembros

/-- Art. 10: "Las autoridades de la Asamblea Nacional durarán dos años en sus
funciones y podrán ser reelegidas." -/
def aniosAutoridades : Nat := 2

theorem autoridades_duran_lo_de_la_constitucion : aniosAutoridades = aniosDirectivaAsamblea := rfl

/-! ## Art. 10: vocales con pocas bancadas -/

/-- Un puesto sobra si todas las bancadas ya tienen un vocal entre los otros. La lista trae
las bancadas de los otros vocales. -/
def esPuestoSobrante (bancadas : Nat) (deLosOtrosVocales : List Nat) : Bool :=
  decide (bancadas ≤ deLosOtrosVocales.eraseDups.length)

/-- Quién puede ser vocal. `bancada` es la del candidato, si tiene.

Art. 10: "Las y los cuatro vocales serán elegidos de entre asambleístas
pertenecientes a diferentes bancadas legislativas." Y "En caso de no existir las
bancadas legislativas suficientes para la designación de los cuatro Vocales antes
referidos, éstas podrán nominar a cualquier integrante de la Asamblea Nacional, que
no forme parte de una bancada legislativa ya representada en el Consejo de
Administración Legislativa, para completar dicho Consejo." Son suficientes cuando son
cuatro o más (`puedeLlenarVocales`). Con menos, esa exclusión rige solo para los puestos
que sobran después de que cada bancada tiene su vocal; antes basta que la bancada no
tenga otro (I-2634). -/
def puedeSerVocal (bancadas : Nat) (bancada : Option Nat)
    (deLosOtrosVocales delConsejo : List Nat) : Bool :=
  if puedeLlenarVocales bancadas then
    match bancada with
    | some b => !deLosOtrosVocales.contains b
    | none => false
  else
    match bancada with
    | some b =>
      if esPuestoSobrante bancadas deLosOtrosVocales then !delConsejo.contains b
      else !deLosOtrosVocales.contains b
    | none => true

/-- La ley resuelve lo que el Art. 122 de la Constitución deja abierto (I-25): con
menos de cuatro bancadas, siempre puede ser vocal alguien sin bancada. -/
theorem independiente_puede_ser_vocal (bancadas : Nat) (h : bancadas < 4) (o c : List Nat) :
    puedeSerVocal bancadas none o c = true := by
  have : ¬ 4 ≤ bancadas := by omega
  simp [puedeSerVocal, puedeLlenarVocales, this]

/-- Con cuatro bancadas o más, nadie sin bancada llega a vocal. -/
theorem independiente_no_con_cuatro (bancadas : Nat) (h : 4 ≤ bancadas) (o c : List Nat) :
    puedeSerVocal bancadas none o c = false := by
  simp [puedeSerVocal, puedeLlenarVocales, h]

/-- La bancada de la Presidencia (la 1 en el ejemplo) puede tener un vocal, haya cuatro
bancadas o tres. -/
example : puedeSerVocal 4 (some 1) [2] [1, 2] = true ∧
    puedeSerVocal 3 (some 1) [2] [1, 2] = true := by decide

/-- Con tres bancadas y un vocal de cada una, el cuarto puesto no puede ir a ninguna de
ellas. Va a alguien sin bancada. -/
example : puedeSerVocal 3 (some 1) [1, 2, 3] [1, 2, 3] = false ∧
    puedeSerVocal 3 none [1, 2, 3] [1, 2, 3] = true := by decide

/-! ## Art. 16: reemplazo -/

/-- Art. 16: en ausencia o renuncia de la Presidencia "lo reemplazarán, en su orden,
la primera y la segunda Vicepresidenta o el Vicepresidente". -/
def reemplazaPresidencia (primeraDisponible segundaDisponible : Bool) : Option Dignidad :=
  if primeraDisponible then some .primeraVicepresidencia
  else if segundaDisponible then some .segundaVicepresidencia
  else none

/-- Art. 16: las vacantes se llenan "por el tiempo que falte para completar el período
de dos años previsto en la Ley". En meses. -/
def mesesDelReemplazo (mesesTranscurridos : Nat) : Nat := aniosAutoridades * 12 - mesesTranscurridos

/-- Un reemplazo no abre un período nuevo: entre la autoridad que sale y la que entra
completan veinticuatro meses. -/
theorem reemplazo_completa_el_periodo (m : Nat) (h : m ≤ 24) :
    m + mesesDelReemplazo m = 24 := by
  simp only [mesesDelReemplazo, aniosAutoridades]
  omega

/-! ## Arts. 18 y 19: destitución de autoridades -/

/-- Art. 18: la destitución de autoridades "requerirá el voto favorable de la mayoría absoluta del
Pleno de la Asamblea Nacional y procederá en caso de incumplimiento de funciones luego de un proceso
sustanciado por una comisión pluripartidista ad hoc de cinco miembros designada por el Pleno de la
Asamblea Nacional, con el voto favorable de la mayoría absoluta". Son dos votaciones:
`votosComision` es la que designó la comisión. Si hubo incumplimiento lo juzga el Pleno y entra como
dato. -/
def destituyeAutoridad (votos miembros miembrosComision votosComision : Nat)
    (incumplimiento pluripartidista : Bool) : Bool :=
  absolutaLofl votos miembros && incumplimiento && pluripartidista && miembrosComision == 5 &&
    absolutaLofl votosComision miembros

/-- Art. 9, numeral 23: "Destituir con el voto favorable de la mayoría calificada a las
y los asambleístas". -/
def votosParaDestituirAsambleista (votos miembros : Nat) : Bool := calificada votos miembros

/-- Quitarle el cargo de Presidenta de la Asamblea a una asambleísta cuesta menos votos
que quitarle el escaño. Art. 18: "La destitución del cargo de las autoridades, no
implica destitución del cargo de asambleísta." Con 151 integrantes son 77 y 101. -/
theorem autoridad_cae_antes_que_asambleista :
    destituyeAutoridad 77 151 5 77 true true = true ∧
      votosParaDestituirAsambleista 77 151 = false ∧
      votosParaDestituirAsambleista 101 151 = true := by decide

/-- Art. 18: a quien deja la Presidencia el Pleno le asigna una comisión "con el voto de
la mayoría simple de los integrantes de la Asamblea Nacional". Se aplica el Art. 8, que
define la mayoría simple sobre los presentes (I-2603). -/
def asignaComisionAExpresidencia (votos presentes : Nat) : Bool := mayoriaSimple votos presentes

/-- Art. 19: el binomio de la Secretaría General puede "ser removidos de su cargo por
decisión del Pleno con el voto favorable de la mayoría absoluta de sus integrantes". A
diferencia de las autoridades, el artículo no pide causa ni comisión. -/
def remueveSecretaria (votos miembros : Nat) : Bool := absolutaLofl votos miembros

theorem secretaria_sin_causa (v n k c : Nat) (i p : Bool)
    (h : destituyeAutoridad v n k c i p = true) : remueveSecretaria v n = true := by
  simp only [destituyeAutoridad, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- Art. 19: los del binomio están "impedidos de desempeñar otro cargo público a
excepción de la docencia universitaria, siempre que su horario lo permita". -/
def compatibleConSecretaria (otroCargoPublico docenciaUniversitaria horarioLoPermite : Bool) :
    Bool :=
  !otroCargoPublico || (docenciaUniversitaria && horarioLoPermite)

/-! ## Art. 20.1: ausencia de la Secretaría General -/

/-- Art. 20.1: el reemplazo temporal dura "hasta por un máximo de noventa días", y la
ausencia "que supere los noventa días, será considerada ausencia definitiva". -/
def ausenciaDefinitiva (dias : Nat) : Bool := decide (90 < dias)

/-- El plazo para llenar la vacante, según quién falte.

Art. 20.1: el nuevo secretario se designa "en el plazo máximo de noventa días posteriores
a quedar vacante el cargo"; para la prosecretaría, la Presidencia designa un reemplazo
"hasta por ocho días"; y si faltan los dos, la elección del binomio "se realizará en un
plazo máximo de treinta días". -/
inductive VacanteSecretaria where
  | secretaria
  | prosecretaria
  | ambas
  deriving Repr, DecidableEq

def diasParaLlenar : VacanteSecretaria → Nat
  | .secretaria => 90
  | .prosecretaria => 8
  | .ambas => 30

/-- Los plazos no se suman ni crecen con la vacante: cuando faltan los dos, el Pleno tiene
la tercera parte del tiempo que cuando falta solo quien ejerce la Secretaría. -/
theorem dos_vacantes_menos_tiempo : diasParaLlenar .ambas * 3 = diasParaLlenar .secretaria := rfl

/-- Art. 12, numeral 29: la Presidencia puede designar "por un plazo máximo de ocho días a
una Prosecretaria o un Prosecretario General Temporal". Es el mismo límite del
Art. 20.1. -/
def diasProsecretariaTemporal : Nat := 8

theorem prosecretaria_mismo_plazo : diasProsecretariaTemporal = diasParaLlenar .prosecretaria := rfl

end LeyesEcuador.FuncionLegislativa
