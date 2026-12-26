import LeyesEcuador.CodigoFuncionJudicial.CofjConcursos
import LeyesEcuador.Constitucion.Asamblea

/-!
# Carreras, categorías y evaluación (Código Orgánico de la Función Judicial, Arts. 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 82, 87, 89.1, 90.1, 92, 94, 101 y 103)

Autor: Daniel Sánchez

Las carreras judicial, fiscal y de la defensoría tienen diez categorías y se sube una cada tres años
por lo menos. Este módulo cuenta ese tiempo, dice quién queda fuera de la carrera, cómo se evalúa y
con qué se protege a quien juzga, y recoge las reglas de subrogación y traslado.

Una cuenta sale de aquí: quien entra a la carrera necesita doce años para llegar a la categoría que
le permite concursar por una corte provincial.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

open CodigoTributario (Fecha)

/-! ## Arts. 42 a 44: quién está en qué carrera -/

/-- Personas que prestan servicios en la Función Judicial. -/
inductive Servidor where
  | juez
  | juezNacionalOConjuez
  | administrativoJudicial
  | fiscal
  | fiscalGeneral
  | administrativoFiscalia
  | defensorPublico
  | defensorPublicoGeneral
  | administrativoDefensoria
  | vocalDelConsejo
  | notario
  | personalDeNotaria
  /-- Labores en que prima el esfuerzo físico sobre el intelectual. -/
  | laborFisica
  deriving Repr, DecidableEq

/-- Las seis carreras del Art. 42. -/
inductive Carrera where
  | judicialJurisdiccional
  | judicialAdministrativa
  | fiscal
  | fiscalAdministrativa
  | defensoria
  | defensorialAdministrativa
  deriving Repr, DecidableEq

/-- Art. 42: "Quienes prestan sus servicios como juezas y jueces pertenecen a la carrera judicial
jurisdiccional", y así los fiscales, los defensores y el personal administrativo de cada órgano. Los
vocales del Consejo, los jueces nacionales y conjueces, el Fiscal General, el Defensor Público
General, los notarios, su personal y "las servidoras y servidores que desempeñan labores en que prima
el esfuerzo físico sobre el intelectual, no pertenecen a ninguna de estas carreras." -/
def carreraDe : Servidor → Option Carrera
  | .juez => some .judicialJurisdiccional
  | .administrativoJudicial => some .judicialAdministrativa
  | .fiscal => some .fiscal
  | .administrativoFiscalia => some .fiscalAdministrativa
  | .defensorPublico => some .defensoria
  | .administrativoDefensoria => some .defensorialAdministrativa
  | _ => none

/-- Las cabezas de los tres órganos y los jueces nacionales están fuera de la carrera: su período lo
fija la Constitución. -/
theorem altas_autoridades_sin_carrera :
    [Servidor.juezNacionalOConjuez, .fiscalGeneral, .defensorPublicoGeneral, .vocalDelConsejo].map carreraDe =
      [none, none, none, none] := rfl

/-- Régimen laboral que se aplica a cada persona. -/
inductive Regimen where
  | soloCofj
  | cofjYLosepSubsidiaria
  | codigoDelTrabajo
  deriving Repr, DecidableEq

/-- Art. 43: la carrera administrativa está sujeta "a este Código y subsidiariamente a la Ley Orgánica
del Servicio Público." Art. 44: "Quienes prestan sus servicios en las notarías son trabajadores
privados dependientes del titular de la notaría y se someten al Código del Trabajo". Quienes no están
en esos dos grupos siguen el Código; quien hace labor física queda fuera de esta función, porque el
artículo no dice su régimen. -/
def regimenDe : Servidor → Option Regimen
  | .administrativoJudicial | .administrativoFiscalia | .administrativoDefensoria =>
    some .cofjYLosepSubsidiaria
  | .personalDeNotaria => some .codigoDelTrabajo
  | .laborFisica => none
  | _ => some .soloCofj

/-- La LOSEP suple al Código solo para quienes están en una carrera administrativa. -/
theorem losep_solo_en_carrera_administrativa (s : Servidor) :
    regimenDe s = some .cofjYLosepSubsidiaria ↔
      carreraDe s = some .judicialAdministrativa ∨ carreraDe s = some .fiscalAdministrativa ∨
        carreraDe s = some .defensorialAdministrativa := by
  cases s <;> decide

/-- Art. 43: al personal administrativo "les está prohibido, aún por delegación, ejecutar funciones de
carácter jurisdiccional, o aquellas exclusivas de fiscales y defensores." -/
def puedeEjercerJurisdiccion (s : Servidor) (_delegacion : Bool) : Bool :=
  s == .juez || s == .juezNacionalOConjuez

theorem delegacion_no_basta (d : Bool) :
    puedeEjercerJurisdiccion .administrativoJudicial d = false := by cases d <;> rfl

/-- Por qué se necesita a alguien que no es titular. -/
inductive MotivoTemporal where
  | vacante
  | titularSuspenso
  | vacacionesLicenciaOFormacion
  | excusaORecusacion
  | necesidadExtraordinaria
  | reemplazoDefinitivo
  deriving Repr, DecidableEq

/-- Art. 40: son temporales los designados "para prestar servicios provisionales en un puesto
vacante", para suplir a quien esté suspenso, de vacaciones, con licencia o en formación, por excusa o
recusación, o "si se requiera atender necesidades extraordinarias o emergentes del servicio de
justicia." -/
def justificaTemporal : MotivoTemporal → Bool
  | .reemplazoDefinitivo => false
  | _ => true

/-! ## Arts. 45 a 50: las diez categorías -/

/-- Art. 45: "las categorías se gradúan en orden ascendente, desde el número uno hasta el diez." Arts.
46 y 48: lo mismo para fiscales y defensores. -/
def categoriaValida (c : Nat) : Bool := decide (1 ≤ c ∧ c ≤ 10)

/-- Art. 50: quien está en las carreras judicial jurisdiccional, fiscal o de defensoría "permanecerá en
cada categoría por un período de tres años". Años completos que hacen falta para llegar a la
categoría `c` desde la uno, si cada revisión termina en promoción inmediata. -/
def aniosMinimosHasta (c : Nat) : Nat := 3 * (c - 1)

/-- Llegar a la cima de la carrera toma por lo menos veintisiete años. -/
theorem veintisiete_anios_hasta_la_diez : aniosMinimosHasta 10 = 27 := rfl

/-- Art. 50: cumplidos los tres años, el expediente se revisa "en un plazo no mayor de noventa días, de
oficio o a solicitud de la interesada o interesado". -/
def revisionATiempo (diasDesdeLosTresAnios : Nat) : Bool := decide (diasDesdeLosTresAnios ≤ 90)

/-- Art. 45: "Las juezas y jueces que ostenten la categoría cinco podrán participar en el concurso
público para la designación de juezas y jueces de corte provincial." Se lee como la categoría cinco o
una superior (I-2506). -/
def juezDeCarreraConcursaPorProvincial (categoria : Nat) : Bool :=
  categoriaValida categoria && decide (5 ≤ categoria)

/-- Un juez de carrera necesita doce años para concursar por la corte provincial. A un abogado en
libre ejercicio el Art. 207 le pide siete (`CofjCorteProvincialYPaz.lean`). -/
theorem doce_anios_para_concursar (c : Nat) (h : juezDeCarreraConcursaPorProvincial c = true) :
    12 ≤ aniosMinimosHasta c := by
  simp only [juezDeCarreraConcursaPorProvincial, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [aniosMinimosHasta]; omega

/-- Art. 45: "Las juezas y jueces en materia penal de categoría tres podrán optar por el cambio a
tribunal penal." -/
def optaPorTribunalPenal (materiaPenal : Bool) (categoria : Nat) : Bool :=
  materiaPenal && categoriaValida categoria && decide (3 ≤ categoria)

/-- Arts. 46 y 48: para dirigir la Fiscalía o la Defensoría en una sección territorial concursan "los
fiscales que se hallen por lo menos en la tercera categoría de la carrera" y "los defensores que se
hallen por lo menos en la categoría tres de la carrera." -/
def concursaPorRepresentacionTerritorial (categoria : Nat) : Bool :=
  categoriaValida categoria && decide (3 ≤ categoria)

/-- Quien puede concursar por una corte provincial lleva el doble de tiempo que quien puede
representar a la Fiscalía en una provincia. -/
theorem tiempos_minimos_de_carrera : aniosMinimosHasta 3 = 6 ∧ aniosMinimosHasta 5 = 12 := ⟨rfl, rfl⟩

/-- Arts. 47 y 49: el subrogante es "quien ostente el más alto puntaje y categoría de la carrera".
El Art. 47 pide que la ausencia temporal sea justificada. En la definitiva "se procederá a llenar esta
vacante en forma inmediata." Art. 290: "En caso de ausencia temporal o definitiva de la máxima autoridad
del órgano autónomo, le reemplazará la o el subrogante". En la definitiva actúa hasta que se llene la
vacante (I-2541). -/
def reemplazaElSubrogante (ausenciaDefinitiva justificada esFiscalia : Bool) : Bool :=
  ausenciaDefinitiva || justificada || !esFiscalia

/-- La ausencia definitiva la cubre el subrogante mientras dura el concurso. -/
theorem la_ausencia_definitiva_la_cubre_el_subrogante (j f : Bool) :
    reemplazaElSubrogante true j f = true := rfl

/-- A la Fiscalía no la subroga nadie en una ausencia temporal sin justificar. -/
example : reemplazaElSubrogante false false true = false ∧ reemplazaElSubrogante false true true = true := by
  decide

/-! ## Arts. 82, 87 y 89.1: escuela y evaluación -/

/-- Art. 82: el Consejo Directivo de la Escuela tiene dos personas designadas por el Consejo de la
Judicatura, las cabezas de los organismos de formación de la Fiscalía y de la Defensoría, y un
delegado de la Corte Nacional. -/
def integrantesConsejoDirectivo : Nat := 2 + 1 + 1 + 1

/-- Art. 82: las sesiones se convocan por la presidencia "o por pedido de al menos tres de sus
integrantes." Y: "Para instalar las sesiones deberá contarse con, al menos, la mitad más uno de las y
los integrantes." Se lee como más de la mitad: tres de cinco (I-2507). -/
def instalaConsejoDirectivo (presentes : Nat) : Bool :=
  Constitucion.mayoriaAbsoluta presentes integrantesConsejoDirectivo

/-- Los tres integrantes que pueden pedir la sesión bastan también para instalarla. -/
theorem quienes_convocan_pueden_instalar :
    instalaConsejoDirectivo 3 = true ∧ instalaConsejoDirectivo 2 = false := by decide

/-- Resultado de la evaluación de una servidora o un servidor. -/
inductive ResultadoEvaluacion where
  | permanece
  | nuevaEvaluacionEnTresMeses
  | removido
  deriving Repr, DecidableEq

/-- Art. 87: "Las personas que no alcancen los mínimos requeridos serán evaluadas nuevamente en un
lapso de tres meses. En caso de mantenerse una calificación deficiente, serán removidos."
`segunda` es el resultado de la nueva evaluación, si ya la hubo. -/
def resultadoDeEvaluacion (primeraSuficiente : Bool) (segunda : Option Bool) : ResultadoEvaluacion :=
  match primeraSuficiente, segunda with
  | true, _ => .permanece
  | false, none => .nuevaEvaluacionEnTresMeses
  | false, some true => .permanece
  | false, some false => .removido

/-- Nadie sale por una sola mala evaluación: hacen falta dos, separadas por tres meses. -/
theorem remocion_exige_dos (p : Bool) (s : Option Bool) :
    resultadoDeEvaluacion p s = .removido ↔ p = false ∧ s = some false := by
  cases p <;> cases s <;> simp [resultadoDeEvaluacion]
  rename_i b; cases b <;> simp

/-- El Art. 187 de la Constitución manda remover a quien no alcanza los mínimos. El Código aplica esa
regla al resultado de la segunda evaluación. -/
theorem remocion_conforme_a_constitucion (s : Bool) :
    (resultadoDeEvaluacion false (some s) = .permanece) ↔ Constitucion.permaneceEnCargo false s = true := by
  cases s <;> decide

/-- Arts. 87 y 89.1: los dos regímenes evalúan "cada tres años", pero el Art. 87 rige "con excepción de
las juezas, jueces, conjuezas y conjueces de la Corte Nacional de Justicia". Para ellos la evaluación
es "para la mejora continua" y el Art. 89.1 no prevé remoción. -/
def remuevePorEvaluacion (s : Servidor) (r : ResultadoEvaluacion) : Bool :=
  s != .juezNacionalOConjuez && r == .removido

theorem juez_nacional_no_sale_por_evaluacion (r : ResultadoEvaluacion) :
    remuevePorEvaluacion .juezNacionalOConjuez r = false := rfl

/-- Un juez nacional pasa por tres evaluaciones en su período de nueve años. -/
theorem evaluaciones_por_periodo : Constitucion.aniosCorteNacional / 3 = 3 := rfl

/-- Arts. 87 y 89.1: "En ningún caso se evaluará o puntuará el fallo o decisión adoptada por la o el
juzgador." Se puede mirar la calidad de la sentencia, no lo que decidió. -/
def puedeEvaluarse (calidadYTecnica sentidoDelFallo : Bool) : Bool :=
  calidadYTecnica && !sentidoDelFallo

/-- Art. 89.1: "Al menos dos de las y los integrantes del Comité deberán ser exjuezas o exjueces de la
Corte Nacional de Justicia con destacada trayectoria." -/
def comiteDeEvaluacionValido (exjuecesNacionales : Nat) : Bool := decide (2 ≤ exjuecesNacionales)

/-! ## Arts. 90.1 y 103: protección y prohibición de reunirse a solas -/

/-- Art. 90.1, inciso agregado por la Ley Antimafias (R.O.-8S. 407, 11-XI-2026): si la amenaza contra
un juez "está relacionada con el conocimiento de causas vinculadas con delincuencia organizada, se
dispondrá, mediante decisión motivada y por el tiempo necesario, medidas de protección que restrinjan
el acceso público a sus datos personales de localización y contacto". Protege a jueces; la regla
general del primer inciso cubre a todos los servidores. -/
def restringeDatosPersonales (esJuez causaDeDelincuenciaOrganizada decisionMotivada : Bool) : Bool :=
  esJuez && causaDeDelincuenciaOrganizada && decisionMotivada

/-- Dato de quien juzga que se quiere conocer. -/
inductive DatoDelJuez where
  | localizacion
  | contacto
  | biometrico
  | identidad
  | cargo
  | competencia
  deriving Repr, DecidableEq

/-- Art. 90.1: se restringen la localización, el contacto y los biométricos, pero "Estas medidas no
impedirán que las partes procesales conozcan la identidad, cargo y competencia de la jueza o del
juez." Qué puede reservarse frente a las partes. -/
def puedeReservarseALasPartes : DatoDelJuez → Bool
  | .identidad | .cargo | .competencia => false
  | _ => true

/-- La reforma no crea jueces sin rostro. -/
theorem no_hay_juez_sin_rostro : puedeReservarseALasPartes .identidad = false := rfl

/-- Art. 103, numeral 14: es prohibido reunirse con una de las partes "sin que haya sido notificada
previamente la otra por medio de la secretaría de la judicatura, con una antelación no menor a
cuarenta y ocho horas". -/
def reunionConUnaParteValida (horasDeAntelacion : Option Nat) : Bool :=
  match horasDeAntelacion with
  | none => false
  | some h => decide (48 ≤ h)

example : reunionConUnaParteValida (some 47) = false ∧ reunionConUnaParteValida (some 48) = true := by
  decide

/-! ## Arts. 92, 94 y 101: pagos, subrogación y traslado -/

/-- Art. 92: la remuneración empieza "con el primer día del mes siguiente al de la posesión, salvo el
caso en que la posesión se haya llevado a cabo el primer día del mes". Los días anteriores se pagan
como honorarios, y al cesar se paga "hasta el último día del mes en que se produjere la cesación del
cargo." -/
def primerDiaDeRemuneracion (posesion : Fecha) : Fecha :=
  if posesion.dia = 1 then posesion
  else if posesion.mes = 12 then ⟨posesion.anio + 1, 1, 1⟩
  else ⟨posesion.anio, posesion.mes + 1, 1⟩

example : primerDiaDeRemuneracion ⟨2026, 3, 1⟩ = ⟨2026, 3, 1⟩ ∧
    primerDiaDeRemuneracion ⟨2026, 3, 2⟩ = ⟨2026, 4, 1⟩ ∧
    primerDiaDeRemuneracion ⟨2026, 12, 15⟩ = ⟨2027, 1, 1⟩ := by decide

/-- Art. 94: quien sustituye a un superior cobra, además de lo suyo, "la diferencia de la remuneración
que correspondiere a la servidora o servidor subrogado. El plazo de esta subrogación no excederá de
noventa días." -/
def pagoPorSubrogacion (propia delSuperior : Nat) (dias : Nat) : Option Nat :=
  if dias ≤ 90 then some (propia + (delSuperior - propia)) else none

/-- Mientras subroga, gana exactamente lo del superior. -/
theorem subrogante_gana_como_el_superior (p s d : Nat) (h : p ≤ s) (hd : d ≤ 90) :
    pagoPorSubrogacion p s d = some s := by
  simp only [pagoPorSubrogacion, hd, ite_true]; congr 1; omega

/-- Art. 101: se puede trasladar por necesidad del servicio, por relación familiar o por amenazas
graves, a un puesto "de igual categoría o con la misma remuneración." Pero "El traslado a otra
localidad solo podrá ordenarse previa aceptación del servidor o servidora." -/
def trasladoValido (motivoLegal igualCategoriaOMismaRemuneracion otraLocalidad aceptacion : Bool) :
    Bool :=
  motivoLegal && igualCategoriaOMismaRemuneracion && (!otraLocalidad || aceptacion)

/-- Ni la necesidad del servicio permite mover de ciudad a quien no acepta. -/
theorem otra_ciudad_exige_aceptacion (m r : Bool) : trasladoValido m r true false = false := by
  cases m <;> cases r <;> rfl

end LeyesEcuador.CodigoFuncionJudicial
