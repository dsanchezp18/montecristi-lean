import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.LOSEP.CompensacionYSupresion
import LeyesEcuador.LOSEP.JornadaYHorasExtra

/-!
# Jornada, remuneración y jubilación docente (LOEI, Arts. 191 a 193, 201 a 203 y disposiciones)

Autor: Daniel Sánchez

La jornada docente y su reparto, el sueldo mínimo en los particulares, los aportes al seguro social y
la compensación por jubilación. Las disposiciones generales y transitorias van en la copia a
continuación del Art. 227.
-/

namespace LeyesEcuador.Educacion

/-! ## Art. 192: jornada -/

/-- Art. 192, tabla de la p. 170 del R.O.-5S. 689: "6 horas diarias" para los periodos de clase, la
atención a padres de familia, las planificaciones, el registro de notas y la coordinación de área. -/
def horasDiariasEnLaInstitucion : Nat := 6

/-- Art. 192, misma tabla: "2 horas diarias" para actualización pedagógica, revisión de tareas y pruebas,
y preparación de clase, "las cuales podrán realizarse dentro o fuera de la institución educativa." -/
def horasDiariasDentroOFuera : Nat := 2

/-- Art. 192: "La jornada ordinaria semanal de trabajo será de cuarenta horas reloj de lunes a
viernes". -/
def jornadaDocente : List Nat :=
  List.replicate 5 (horasDiariasEnLaInstitucion + horasDiariasDentroOFuera)

/-- La tabla suma las cuarenta horas, es la jornada de la LOSEP y cabe en el tope del Código del
Trabajo. -/
theorem jornada_docente_cuadra : jornadaDocente.sum = 40 ∧ jornadaDocente = LOSEP.jornadaOrdinaria ∧
    CodigoTrabajo.jornadaOrdinariaValida jornadaDocente = true := by decide

/-- Art. 192: "25 periodos pedagógicos semanales de clase, el tiempo restante, en atención a padres de
familia, planificaciones, registro de notas en el sistema y coordinación de área." Minutos por semana que
quedan para esas tareas dentro de las seis horas, según lo que dure un periodo, que la ley no fija. -/
def minutosSemanalesParaOtrasTareas (minutosPorPeriodo : Nat) : Nat :=
  5 * horasDiariasEnLaInstitucion * 60 - 25 * minutosPorPeriodo

/-- Con periodos de 45 minutos quedan 675 minutos a la semana, algo más de once horas. -/
example : minutosSemanalesParaOtrasTareas 45 = 675 := by decide

/-- Los periodos de clase caben en las seis horas diarias mientras no pasen de 72 minutos. -/
theorem clases_caben (m : Nat) (h : m ≤ 72) : 25 * m ≤ 5 * horasDiariasEnLaInstitucion * 60 := by
  simp only [horasDiariasEnLaInstitucion]; omega

/-- Art. 192: la jornada "no podrá ser superior a las ocho horas diarias, caso contrario el empleador
deberá pagar las horas extraordinarias o suplementarias correspondientes." El exceso se mide día por
día. La jornada ordinaria va "de lunes a viernes", así que las horas del sábado y del domingo se pagan
todas. Horas a pagar de una semana, dada como lista desde el lunes. -/
def horasDocentesPorPagar (semana : List Nat) : Nat :=
  ((semana.take 5).map (· - 8)).sum + (semana.drop 5).sum

/-- Salir una hora antes un día no compensa la hora de más de otro. -/
example : horasDocentesPorPagar [9, 7, 8, 8, 8] = 1 := by decide

/-- Un sábado de ocho horas está fuera de la jornada ordinaria. -/
example : horasDocentesPorPagar [8, 8, 8, 8, 8, 8] = 8 := by decide

/-- La jornada de la tabla no genera horas extra. -/
theorem jornada_ordinaria_sin_extras : horasDocentesPorPagar jornadaDocente = 0 := by decide

/-! ## Art. 193: teletrabajo -/

/-- Art. 193: "En todos los casos se deberá garantizar el derecho a la desconexión, así como al
equipamiento tecnológico y acceso a internet para los docentes." La desconexión es la de doce horas
continuas de la LOSEP, que rige para el docente público. -/
def teletrabajoDocenteValido (horasDeDesconexion : Nat) (equipamiento internet : Bool) : Bool :=
  LOSEP.desconexionValida horasDeDesconexion && equipamiento && internet

example : teletrabajoDocenteValido 12 true false = false := by decide

/-! ## Arts. 191, 201 y 202: estímulos y evaluación -/

/-- Art. 191: la remuneración variable se concede a "Aquellos que hayan obtenido altas calificaciones", a
"Aquellos cuyas instituciones tengan altas calificaciones" y a los de instituciones con "una mejoría
sustancial" frente a la evaluación anterior. Basta uno de los casos. -/
def recibeRemuneracionVariable (altaPropia altaDeLaInstitucion mejoriaDeLaInstitucion : Bool) : Bool :=
  altaPropia || altaDeLaInstitucion || mejoriaDeLaInstitucion

/-- Art. 201, literal f: reconocimiento a los docentes "que al 13 de abril de cada año, hayan cumplido 25
años de servicio". -/
def mereceReconocimiento (aniosDeServicioAl13DeAbril : Nat) : Bool :=
  decide (25 ≤ aniosDeServicioAl13DeAbril)

/-- Art. 202: los docentes de instituciones privadas "deben someterse a las evaluaciones". "No se requerirá
de evaluación para el caso de docentes que impartan materias tales como religión, catecismo y las
relacionadas con manualidades en instituciones educativas confesionales, si sus ingresos son pagados con
fondos privados." -/
def particularDebeEvaluarse (religionOManualidades confesional pagadoConFondosPrivados : Bool) : Bool :=
  !(religionOManualidades && confesional && pagadoConFondosPrivados)

/-- El profesor de religión pagado con fondos públicos sí se evalúa. -/
example : particularDebeEvaluarse true true false = true := by decide

/-! ## Art. 203: sueldo mínimo en los particulares -/

/-- Art. 203: los docentes de instituciones particulares "deberán sin excepción alguna percibir una
remuneración no menor al salario básico unificado establecido en el Código del Trabajo". -/
def remuneracionParticularValida (salarioBasico remuneracion : Centavos) : Bool :=
  decide (salarioBasico ≤ remuneracion)

/-- En 2026 el mínimo es de US$ 482. -/
example : (Acuerdos.salarioBasico 2026).map (remuneracionParticularValida · (usd 482)) = some true := by
  decide
example : (Acuerdos.salarioBasico 2026).map (remuneracionParticularValida · (usd 470)) = some false := by
  decide

/-! ## Disposición General Octava: aportes -/

/-- Art. 227 (Disposición General Octava, en la copia después de ese artículo): "La aportación patronal
será de nueve punto quince por ciento y la personal será de once punto treinta y cinco por ciento." Se
calcula "sobre el cien por ciento de la remuneración mensual unificada". Aporte patronal y personal,
redondeados hacia abajo (I-01). -/
def aportesDocentes (remuneracion : Centavos) : Centavos × Centavos :=
  (remuneracion * 915 / 10000, remuneracion * 1135 / 10000)

/-- El docente aporta tanto o más que el Estado. -/
theorem docente_aporta_mas (r : Nat) : (aportesDocentes r).1 ≤ (aportesDocentes r).2 := by
  simp only [aportesDocentes]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left r (by decide))

example : aportesDocentes (usd 1000) = (9150, 11350) := by decide

/-! ## Disposición General Novena: jubilación -/

/-- Art. 227 (Disposición General Novena, en la copia después de ese artículo): los docentes que se
jubilan "tendrán derecho a recibir por una sola vez cinco salarios básicos unificados del trabajador
privado por cada año de servicio contados a partir del quinto año y hasta un monto máximo de ciento
cincuenta salarios básicos unificados del trabajador privado en total". Salarios que corresponden, con la
lectura de I-909. -/
def salariosPorJubilacionDocente (aniosDeServicio : Nat) : Nat :=
  if aniosDeServicio < 5 then 0 else min (5 * aniosDeServicio) 150

/-- Es la cuenta de salarios básicos del Art. 129 de la LOSEP. -/
theorem jubilacion_docente_igual_losep (n : Nat) :
    salariosPorJubilacionDocente n = LOSEP.salariosPorJubilacion n := rfl

/-- Compensación con el salario básico que se le entregue. La disposición no dice de qué año es ese salario.
Lo dice la ley que la interpreta (R.O.-S. 407, 16-I-2019, artículo 1): el vigente en la fecha en que se presentó
la solicitud de jubilación (I-2314). -/
def compensacionDocente (salarioBasicoVigente : Centavos) (aniosDeServicio : Nat) : Centavos :=
  salariosPorJubilacionDocente aniosDeServicio * salarioBasicoVigente

/-- Si se usara el salario básico de 2015, como manda el Art. 129 de la LOSEP, se obtendría la
compensación de esa ley. -/
theorem con_salario_de_2015_es_la_losep (s : Centavos) (n : Nat) :
    compensacionDocente s n = LOSEP.compensacionPorJubilacion s n := rfl

/-- Con treinta años de servicio, a quien presenta la solicitud en 2026 le corresponden US$ 72.300. Con el
salario de 2015, que el Art. 129 de la LOSEP fija para los demás servidores, serían US$ 53.100: US$ 19.200
menos. -/
theorem diferencia_por_el_salario_de_2015 :
    (Acuerdos.salarioBasico 2026).map (compensacionDocente · 30) = some (usd 72300) ∧
      compensacionDocente (usd 354) 30 = usd 53100 := by decide

/-- El tope se alcanza a los treinta años y no antes. -/
example : salariosPorJubilacionDocente 29 = 145 ∧ salariosPorJubilacionDocente 30 = 150 ∧
    salariosPorJubilacionDocente 40 = 150 := by decide

/-- Art. 227 (Disposición General Novena): el beneficio se recibe "por una sola vez". -/
def compensacionDocenteAlJubilarse (yaLaRecibio : Bool) (salarioBasicoVigente : Centavos)
    (aniosDeServicio : Nat) : Centavos :=
  if yaLaRecibio then 0 else compensacionDocente salarioBasicoVigente aniosDeServicio

/-! ## Disposiciones Generales Séptima y Décima: nombramientos -/

/-- Art. 227 (Disposición General Séptima, en la copia después de ese artículo): los bachilleres con
experiencia en docencia artística reciben "un nombramiento provisional por seis años, período en el cual
deberán obtener un título profesional docente." La Transitoria Cuadragésima Segunda repite la regla con
"un nombramiento provisional por cinco (05) años". El modelo usa los seis años (I-2315). -/
def aniosDelNombramientoArtistico : Nat := 6

/-- Art. 227 (Disposición General Séptima): "Se revocará el nombramiento provisional a los bachilleres que
no obtengan su título profesional docente en este periodo." Días desde el nombramiento, con años de 365
días (I-02). -/
def seRevocaElNombramientoArtistico (dias : Nat) (obtuvoTitulo : Bool) : Bool :=
  !obtuvoTitulo && decide (aniosDelNombramientoArtistico * 365 < dias)

example : seRevocaElNombramientoArtistico 2190 false = false := by decide
example : seRevocaElNombramientoArtistico 2191 false = true := by decide

/-- Art. 227 (Disposición General Décima, en la copia después de ese artículo): a los maestros con contrato
"por más de cuatro años, se les otorgará el nombramiento respectivo", "previo concurso de oposición y
méritos." El tiempo de contrato no reemplaza al concurso. -/
def recibeNombramiento (mesesDeContrato : Nat) (ganoConcurso : Bool) : Bool :=
  decide (48 < mesesDeContrato) && ganoConcurso

example : recibeNombramiento 120 false = false := by decide
example : recibeNombramiento 48 true = false ∧ recibeNombramiento 49 true = true := by decide

end LeyesEcuador.Educacion
