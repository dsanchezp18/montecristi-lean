import LeyesEcuador.CodigoCivil.Plazos
import LeyesEcuador.LOPDP.LopdpAmbito
import LeyesEcuador.LOPDP.LopdpPlazos
import LeyesEcuador.LOPDP.LopdpSanciones

/-!
# Obligaciones, reclamos, infracciones y medidas correctivas (LOPDP, Arts. 42, 45, 48, 50, 62, 64, 66 a 70, 73 y 77)

Autor: Daniel Sánchez

Los Arts. 42 y 48 dicen cuándo hacen falta una evaluación de impacto y un delegado de protección de datos.
El Art. 62 da diez días de término para contestar al titular, y el Art. 64 abre el reclamo ante la
Autoridad si no hay respuesta a tiempo o es negativa. Los Arts. 67 a 70 listan 32 infracciones, y el
Art. 66 dice cuándo se sanciona directamente y cuándo se empieza por medidas correctivas.

Lean prueba una consecuencia del Art. 66: a quien ya consta en el registro de incumplidos se lo sanciona
directamente por una infracción leve, pero por una grave recibe primero medidas correctivas.

El régimen sancionatorio rige desde el 26 de mayo de 2023, dos años después de publicada la ley
(Disposición Transitoria Primera).

Las lecturas que el texto no fija son I-1809 e I-1821 a I-1825 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.LOPDP

open COGEP (Calendario enTermino semanaHabil)
open CodigoCivil (Fecha finPlazoAnios)

/-! ## Art. 42: evaluación de impacto -/

/-- Lo que se sabe de un tratamiento antes de empezarlo. -/
structure RiesgoDelTratamiento where
  /-- Art. 42: el tratamiento "conlleve un alto riesgo para los derechos y libertades del titular". -/
  altoRiesgo : Bool := false
  /-- Art. 42: "cuando la Autoridad de Protección de Datos Personales lo requiera". -/
  loPideLaAutoridad : Bool := false
  /-- Art. 42, literal a: "Evaluación sistemática y exhaustiva de aspectos personales de personas físicas que
  se base en un tratamiento automatizado", para decisiones con efectos jurídicos. -/
  perfilesConEfectosJuridicos : Bool := false
  /-- Art. 42, literal b: "Tratamiento a gran escala de las categorías especiales de datos, o de los datos
  personales relativos a condenas e infracciones penales". -/
  categoriasEspecialesAGranEscala : Bool := false
  /-- Art. 42, literal c: "Observación sistemática a gran escala de una zona de acceso público." -/
  vigilanciaDeZonaPublica : Bool := false
  deriving Repr, DecidableEq

/-- Art. 42: "La evaluación de impacto relativa a la protección de los datos será de carácter obligatoria" en
los literales a, b y c; también con alto riesgo o si la Autoridad la pide. -/
def debeEvaluarImpacto (r : RiesgoDelTratamiento) : Bool :=
  r.altoRiesgo || r.loPideLaAutoridad || r.perfilesConEfectosJuridicos ||
    r.categoriasEspecialesAGranEscala || r.vigilanciaDeZonaPublica

/-- Art. 42: "La evaluación de impacto deberá efectuarse previo al inicio del tratamiento de datos
personales." `evaluacion` es el día en que se hizo, si se hizo. -/
def cumpleEvaluacionDeImpacto (r : RiesgoDelTratamiento) (evaluacion : Option Nat) (inicio : Nat) : Bool :=
  !debeEvaluarImpacto r ||
    match evaluacion with
    | some e => decide (e < inicio)
    | none => false

/-- Una red de cámaras a gran escala en la calle necesita la evaluación antes de encenderse, no después. -/
example : cumpleEvaluacionDeImpacto { vigilanciaDeZonaPublica := true } (some 9) 10 = true ∧
    cumpleEvaluacionDeImpacto { vigilanciaDeZonaPublica := true } (some 11) 10 = false ∧
    cumpleEvaluacionDeImpacto {} none 10 = true := by decide

/-! ## Art. 45: grabación de comunicaciones -/

/-- Art. 45: "Únicamente por orden judicial, los prestadores de servicios de telecomunicaciones podrán
utilizar equipos, infraestructuras e instalaciones que permitan grabar los contenidos de las comunicaciones
específicas dispuestas por los jueces competentes." -/
def puedeGrabar (ordenJudicial comunicacionIncluidaEnLaOrden : Bool) : Bool :=
  ordenJudicial && comunicacionIncluidaEnLaOrden

/-! ## Arts. 48 y 50: delegado de protección de datos -/

/-- Lo que decide si hace falta un delegado. -/
structure NecesidadDeDelegado where
  /-- Art. 48, numeral 1: tratan los datos "quienes conforman el sector público de acuerdo con lo establecido
  en el artículo 225 de la Constitución de la República". -/
  sectorPublico : Bool := false
  /-- Art. 48, numeral 2: las actividades requieren "un control permanente y sistematizado por su volumen,
  naturaleza, alcance o finalidades del tratamiento". -/
  controlPermanente : Bool := false
  /-- Art. 48, numeral 3: "tratamiento a gran escala de categorías especiales de datos". -/
  categoriasEspecialesAGranEscala : Bool := false
  /-- Art. 48, numeral 4: "datos relacionados con la seguridad nacional y defensa del Estado que adolezcan de
  reserva" o secretos. -/
  soloSeguridadNacionalReservada : Bool := false
  deriving Repr, DecidableEq

/-- Art. 48: "Se designará un delegado de protección de datos personales en los siguientes casos". Al pie de
la letra, el numeral 4 obligaría a casi todos los que tratan datos; aquí se lee como un límite de los otros
tres (I-1821). -/
def debeDesignarDelegado (n : NecesidadDeDelegado) : Bool :=
  (n.sectorPublico || n.controlPermanente || n.categoriasEspecialesAGranEscala) &&
    !n.soloSeguridadNacionalReservada

/-- Toda entidad pública necesita delegado, sea cual sea su tamaño; un negocio privado pequeño, no. -/
example : debeDesignarDelegado { sectorPublico := true } = true ∧ debeDesignarDelegado {} = false := by decide

/-- Art. 50, numeral 4: "No podrán destituir o sancionar al delegado de protección de datos personales por el
correcto desempeño de sus funciones". -/
def puedeSancionarAlDelegado (hayCausa porCumplirSuFuncion : Bool) : Bool :=
  hayCausa && !porCumplirSuFuncion

/-! ## Arts. 62 y 64: requerimiento directo y reclamo -/

/-- Lo que pide el titular al responsable. -/
inductive Requerimiento where
  /-- Uno de los derechos de los Arts. 13 a 16, que tienen plazo propio de quince días (I-1809). -/
  | derecho (d : Derecho)
  /-- Cualquier otro: portabilidad, suspensión, queja o reclamación. -/
  | otro
  deriving Repr, DecidableEq

/-- La respuesta del día `respuesta` llega a tiempo. Art. 62: el responsable "contará con un término de diez
(10) días para contestar afirmativa o negativamente, notificar y ejecutar lo que corresponda." -/
def contestadoATiempo (cal : Calendario) (r : Requerimiento) (presentacion respuesta : Nat) : Bool :=
  match r with
  | .derecho d => atendidoATiempo d presentacion respuesta
  | .otro => enTermino cal 10 presentacion respuesta

/-- La respuesta del responsable. -/
structure RespuestaDelResponsable where
  dia : Nat
  acepta : Bool
  deriving Repr, DecidableEq

/-- El titular puede reclamar ante la Autoridad el día `hoy`. Art. 64: si el responsable "no conteste el
requerimiento, en el término establecido en la presente Ley, o éste fuere negado". Una aceptación tardía no
quita el reclamo por no haber contestado a tiempo. -/
def puedeReclamar (cal : Calendario) (r : Requerimiento) (presentacion hoy : Nat)
    (respuesta : Option RespuestaDelResponsable) : Bool :=
  match respuesta with
  | none => !contestadoATiempo cal r presentacion hoy
  | some x =>
    if x.dia ≤ hoy then !x.acepta || !contestadoATiempo cal r presentacion x.dia
    else !contestadoATiempo cal r presentacion hoy

/-- Una negativa abre el reclamo de inmediato, sin esperar a que venza el tiempo para contestar. -/
theorem negativa_abre_el_reclamo (cal : Calendario) (r : Requerimiento) {p d hoy : Nat} (h : d ≤ hoy) :
    puedeReclamar cal r p hoy (some ⟨d, false⟩) = true := by
  simp [puedeReclamar, h]

/-- Aceptar a tiempo cierra el reclamo. -/
theorem aceptar_a_tiempo_cierra (cal : Calendario) (r : Requerimiento) {p d hoy : Nat} (h : d ≤ hoy)
    (ht : contestadoATiempo cal r p d = true) : puedeReclamar cal r p hoy (some ⟨d, true⟩) = false := by
  simp [puedeReclamar, h, ht]

/-- Queja presentada un lunes (día 0): el término vence el lunes de dos semanas después (día 14). Si nadie
contesta, el martes (día 15) ya se puede reclamar. -/
example : puedeReclamar (semanaHabil []) .otro 0 14 none = false ∧
    puedeReclamar (semanaHabil []) .otro 0 15 none = true := by decide

/-! ## Arts. 67 a 70: infracciones -/

/-- Las infracciones del responsable (Arts. 67 y 68) y del encargado (Arts. 69 y 70). -/
inductive Infraccion where
  /-- Art. 67, numeral 1: "No tramitar, tramitar fuera del término previsto o negar injustificadamente las
  peticiones o quejas realizadas por el titular". -/
  | r67_1
  /-- Art. 67, numeral 2: "No implementar protección de datos desde el diseño y por defecto". -/
  | r67_2
  /-- Art. 67, numeral 3: "No mantener disponibles políticas de protección de datos personales". -/
  | r67_3
  /-- Art. 67, numeral 4: "Elegir un encargado del tratamiento de datos personales que no ofrezca garantías
  suficientes". -/
  | r67_4
  /-- Art. 67, numeral 5: "Incumplir las medidas correctivas dispuestas por la Autoridad de Protección de
  Datos Personales." -/
  | r67_5
  /-- Art. 68, numeral 1: "No implementar medidas administrativas, técnicas y físicas, organizativas y
  jurídicas". -/
  | r68_1
  /-- Art. 68, numeral 2: "Utilizar información o datos para fines distintos a los declarados". -/
  | r68_2
  /-- Art. 68, numeral 3: "Ceder o comunicar datos personales sin cumplir con los requisitos". -/
  | r68_3
  /-- Art. 68, numeral 4: "No utilizar metodologías de análisis y gestión de riesgos". -/
  | r68_4
  /-- Art. 68, numeral 5: "No realizar evaluaciones de impacto al tratamiento de datos en los casos en que
  era necesario realizarlas". -/
  | r68_5
  /-- Art. 68, numeral 6: no tomar medidas contra "los riesgos y las vulneraciones a la seguridad de datos
  personales que hayan sido identificadas". -/
  | r68_6
  /-- Art. 68, numeral 7: "No notificar a la Autoridad de Protección de Datos Personales y al titular, de
  vulneraciones a la seguridad y protección de datos personales". -/
  | r68_7
  /-- Art. 68, numeral 8: "No notificar a la Autoridad de Protección de Datos Personales del titular las
  vulneraciones de seguridad y protección de datos personales". -/
  | r68_8
  /-- Art. 68, numeral 9: "No suscribir contratos que incluyan cláusulas de confidencialidad". -/
  | r68_9
  /-- Art. 68, numeral 10: "No mantener actualizado el Registro Nacional de protección de datos
  personales". -/
  | r68_10
  /-- Art. 68, numeral 11: "No consignar en el Registro Nacional de Protección de Datos Personales lo
  dispuesto en la presente Ley". -/
  | r68_11
  /-- Art. 68, numeral 12: "No designar al delegado de protección de datos personales cuando
  corresponda". -/
  | r68_12
  /-- Art. 68, numeral 13: "No permitir y no contribuir a la realización de auditorías o inspecciones". -/
  | r68_13
  /-- Art. 68, numeral 14: "Incumplir las medidas correctivas o cumplir de forma tardía, parcial o
  defectuosa", con sus condiciones (ver `incumplirMedidas`). -/
  | r68_14
  /-- Art. 69, numeral 1: "No colaborar con el responsable del tratamiento datos personales". -/
  | e69_1
  /-- Art. 69, numeral 2: "No facilitar el acceso al responsable del tratamiento de datos personales a toda la
  información". -/
  | e69_2
  /-- Art. 69, numeral 3: "No permitir o no contribuir a la realización de auditorías o inspecciones". -/
  | e69_3
  /-- Art. 69, numeral 4: "Incumplir las medidas correctivas dispuestas por la Autoridad de Protección de
  Datos Personales." -/
  | e69_4
  /-- Art. 70, numeral 1: "Realizar tratamientos de datos personales sin observar los principios y
  derechos". -/
  | e70_1
  /-- Art. 70, numeral 2: no tratar los datos según "el contrato que mantenga con el responsable del
  tratamiento". -/
  | e70_2
  /-- Art. 70, numeral 3: "No suscribir contratos que contengan cláusulas de confidencialidad". -/
  | e70_3
  /-- Art. 70, numeral 4: "No implementar mecanismos destinados a mantener la confidencialidad, integridad,
  disponibilidad y resiliencia de los datos personales". -/
  | e70_4
  /-- Art. 70, numeral 5: "No implementar medidas preventivas y correctivas en la seguridad de los datos
  personales". -/
  | e70_5
  /-- Art. 70, numeral 6: "No suprimir los datos personales transferidos o comunicados al responsable". -/
  | e70_6
  /-- Art. 70, numeral 7: "Proceder a la comunicación de datos personales sin cumplir con los requisitos". -/
  | e70_7
  /-- Art. 70, numeral 8: "Incumplir las medidas correctivas o cumplirlas de forma tardía parcial o
  defectuosa", con su condición (ver `incumplirMedidas`). -/
  | e70_8
  /-- Art. 70, numeral 9: "No notificar al responsable del tratamiento de datos personales sobre cualquier
  vulneración de la seguridad", "o hacerlo con retraso injustificado". -/
  | e70_9
  deriving Repr, DecidableEq

/-- La gravedad según el artículo que la lista: Arts. 67 y 69, "Se consideran infracciones leves las
siguientes"; Arts. 68 y 70, "Se consideran infracciones graves las siguientes". -/
def gravedadDe : Infraccion → Gravedad
  | .r67_1 | .r67_2 | .r67_3 | .r67_4 | .r67_5 | .e69_1 | .e69_2 | .e69_3 | .e69_4 => .leve
  | _ => .grave

/-- Impedir una auditoría es leve para el encargado y grave para el responsable. -/
theorem impedir_auditoria_distinta_gravedad :
    gravedadDe .r68_13 = .grave ∧ gravedadDe .e69_3 = .leve := by decide

/-- Quién incumple las medidas correctivas. -/
inductive Obligado where
  | responsable
  | encargado
  deriving Repr, DecidableEq

/-- Infracción por incumplir medidas correctivas. Es leve (Arts. 67, numeral 5, y 69, numeral 4) y pasa a
grave si antes hubo una sanción leve por la misma causa. Art. 70, numeral 8: "siempre y cuando hubiese
precedido por dicha causa la aplicación de una sanción por infracción leve". Al responsable el Art. 68,
numeral 14, le suma "e incurrir de forma reiterada en faltas leves" (I-1825). -/
def incumplirMedidas (o : Obligado) (sancionLevePrevia reiteraLeves : Bool) : Infraccion :=
  match o with
  | .responsable => if sancionLevePrevia && reiteraLeves then .r68_14 else .r67_5
  | .encargado => if sancionLevePrevia then .e70_8 else .e69_4

/-- La primera vez que se incumplen las medidas la infracción es leve para los dos. -/
theorem primer_incumplimiento_es_leve (o : Obligado) (r : Bool) :
    gravedadDe (incumplirMedidas o false r) = .leve := by
  cases o <;> cases r <;> rfl

/-- Las omisiones de los Arts. 42, 48 y 62 que son infracción del responsable. -/
def infraccionesPorOmision (cal : Calendario) (riesgo : RiesgoDelTratamiento) (evaluacion : Option Nat)
    (inicio : Nat) (n : NecesidadDeDelegado) (tieneDelegado : Bool) (r : Requerimiento)
    (presentacion respuesta : Nat) : List Infraccion :=
  (if cumpleEvaluacionDeImpacto riesgo evaluacion inicio then [] else [.r68_5]) ++
    (if debeDesignarDelegado n && !tieneDelegado then [.r68_12] else []) ++
    (if contestadoATiempo cal r presentacion respuesta then [] else [.r67_1])

/-- Una entidad pública sin delegado que contesta tarde una queja comete una infracción grave y una leve. -/
example : (infraccionesPorOmision (semanaHabil []) {} none 0 { sectorPublico := true } false .otro 0 15).map
    gravedadDe = [.grave, .leve] := by decide

/-! ## Art. 66: medidas correctivas y sanción -/

/-- Cómo se cumplieron las medidas correctivas. -/
inductive Cumplimiento where
  | aTiempoYCompleto
  /-- Art. 66, numeral 2: "cumplidas de forma tardía, parcial o defectuosa". -/
  | tardioParcialODefectuoso
  /-- No se cumplieron: se trata igual que el cumplimiento defectuoso (I-1824). -/
  | ninguno
  deriving Repr, DecidableEq

/-- El primer paso de la Autoridad. -/
inductive PrimerPaso where
  /-- Se abre el procedimiento sancionatorio y la resolución fija medidas y sanción. -/
  | sancionDirecta
  /-- Se aplican primero las medidas correctivas. -/
  | medidasPrimero
  deriving Repr, DecidableEq

/-- Art. 66, numeral 1: ante una infracción leve, si constan en el "Registro Único de responsables y
encargados incumplidos", la Autoridad "activará directamente el procedimiento administrativo sancionatorio".
Numeral 2: ante una grave, "aplicará en primera instancia medidas correctivas". Para una leve de quien no
consta en el registro el artículo calla, y se empieza por medidas correctivas (I-1823). El numeral 3 habla de
infracciones muy graves, que la ley no define (I-1822). -/
def primerPaso (g : Gravedad) (constaEnElRegistro : Bool) : PrimerPaso :=
  match g with
  | .leve => if constaEnElRegistro then .sancionDirecta else .medidasPrimero
  | .grave => .medidasPrimero

/-- Quien ya consta como incumplido recibe sanción directa por una infracción leve y medidas correctivas por
una grave. -/
theorem reincidente_sancion_directa_solo_por_leve :
    primerPaso .leve true = .sancionDirecta ∧ primerPaso .grave true = .medidasPrimero := by decide

/-- Hay sanción por la infracción grave. Art. 66, numeral 2: si las medidas fueron cumplidas mal, la Autoridad
"aplicará las sanciones que corresponden a las infracciones graves". -/
def graveTerminaEnSancion (c : Cumplimiento) : Bool := decide (c ≠ .aTiempoYCompleto)

/-- Quien corrige a tiempo y por completo una infracción grave no recibe multa por ella. -/
theorem corregir_a_tiempo_evita_la_multa : graveTerminaEnSancion .aTiempoYCompleto = false := by decide

/-! ## Art. 73: volumen de negocio -/

/-- Art. 73: "la cuantía resultante de la venta de productos y de la prestación de servicios realizados por
operadores económicos, durante el último ejercicio que corresponda a sus actividades, previa deducción del
Impuesto al Valor Agregado y de otros impuestos directamente relacionados con la operación económica". En
centavos. -/
def volumenDeNegocio (ventas servicios iva otrosImpuestos : Nat) : Nat :=
  ventas + servicios - iva - otrosImpuestos

/-- Descontar los impuestos nunca sube la multa. -/
theorem descontar_impuestos_no_sube_multa (g : Gravedad) (v s i o : Nat) :
    (multaEntidad g (volumenDeNegocio v s i o)).max ≤ (multaEntidad g (v + s)).max := by
  have h : volumenDeNegocio v s i o ≤ v + s := by simp only [volumenDeNegocio]; omega
  cases g <;> simp only [multaEntidad, porMil] <;>
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Ventas con IVA por USD 1.150.000, de los que 150.000 son IVA: la multa grave se calcula sobre 1.000.000 y
llega como máximo a USD 10.000. -/
example : (multaEntidad .grave (volumenDeNegocio (usd 1150000) 0 (usd 150000) 0)).max = usd 10000 := by
  decide

/-! ## Art. 77: Superintendencia de Protección de Datos -/

/-- Art. 77: "un profesional del Derecho, de Sistemas de Información, de Comunicación o de Tecnologías". -/
inductive Profesion where
  | derecho
  | sistemasDeInformacion
  | comunicacion
  | tecnologias
  | otra
  deriving Repr, DecidableEq

/-- Art. 77: además de la profesión, "título de cuarto nivel y experiencia de al menos 10 años con áreas
afines a la materia objeto de regulación de esta Ley". -/
def puedeSerSuperintendente (p : Profesion) (cuartoNivel : Bool) (aniosDeExperiencia : Nat) : Bool :=
  decide (p ≠ .otra) && cuartoNivel && decide (10 ≤ aniosDeExperiencia)

example : puedeSerSuperintendente .derecho true 10 = true ∧
    puedeSerSuperintendente .derecho true 9 = false ∧
    puedeSerSuperintendente .otra true 30 = false := by decide

/-- Art. 77: "Ejercerá sus funciones por un período de 5 años". Último día del período. -/
def finDelPeriodo (posesion : Fecha) : Fecha := finPlazoAnios posesion 5

end LeyesEcuador.LOPDP
