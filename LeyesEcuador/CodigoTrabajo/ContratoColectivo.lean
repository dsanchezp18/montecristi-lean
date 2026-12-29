import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.Constitucion.Trabajo
import LeyesEcuador.CodigoTrabajo.ClasesContrato
import LeyesEcuador.CodigoTrabajo.Capacidad
import LeyesEcuador.CodigoTrabajo.Jornada
import LeyesEcuador.CodigoTrabajo.Principios

/-!
# Contrato colectivo: naturaleza, trámite y efectos (Código del Trabajo, Arts. 220 a 247)

Autor: Daniel Sánchez

Quién queda amparado, con qué asociación se celebra, los plazos de
notificación, negociación y arbitraje, lo que prohíbe el despido y el pliego
durante el trámite, las formalidades y el contenido, y los límites del
amparo. El Art. 244 se contrasta con el Art. 326.2 de la Constitución.

Los plazos "de N días" se cuentan hasta el día N inclusive (I-95). Las
lecturas que el texto no fija son I-141 a I-146 en `docs/interpretaciones.md`.
La revisión, la terminación y el contrato obligatorio (Arts. 248 a 261) están
en `ContratoColectivoVigencia.lean`.

Sin regla que se pueda calcular: el Art. 222 (cómo se justifica la capacidad
para contratar), el Art. 229 (el presidente convoca a firmar), el Art. 232
(equivalencia de efectos), el Art. 241 (suspensión por pacto), el Art. 242
(acciones de las asociaciones) y el Art. 243 (disolución de la asociación).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Arts. 220 y 247: a quiénes ampara -/

/-- Art. 220, inciso segundo: "El contrato colectivo ampara a todos los
trabajadores de una entidad o empresa sin ningún tipo de discriminación sean o
no sindicalizados." Art. 247: "Los contratos colectivos de trabajo no amparan
a los representantes y funcionarios con nivel directivo o administrativo de
las entidades con finalidad social o pública o de aquellas, que total o
parcialmente, se financien con impuestos, tasas o subvenciones fiscales o
municipales." Ampara a quien no es de nivel directivo o administrativo de una de
esas entidades, sea o no sindicalizado. -/
def amparadoPorContratoColectivo (_sindicalizado directivoDeEntidadDelArt247 : Bool) :
    Bool :=
  !directivoDeEntidadDelArt247

/-- La sindicalización no cambia el amparo. -/
theorem amparo_no_depende_de_sindicalizacion (s₁ s₂ d : Bool) :
    amparadoPorContratoColectivo s₁ d = amparadoPorContratoColectivo s₂ d := rfl

/-- Todo trabajador común queda amparado, sindicalizado o no. -/
theorem trabajador_comun_amparado (s : Bool) : amparadoPorContratoColectivo s false = true := rfl

/-- Los directivos de una entidad del Art. 247 no quedan amparados. -/
theorem directivo_no_amparado (s : Bool) : amparadoPorContratoColectivo s true = false := rfl

/-! ## Art. 221: con quién se celebra -/

/-- Art. 221: "En el sector privado, el contrato colectivo de trabajo deberá
celebrarse con el comité de empresa. De no existir éste, con la asociación que
tenga mayor número de trabajadores afiliados, siempre que ésta cuente con más
del cincuenta por ciento de los trabajadores de la empresa." Con comité, solo
el comité; sin comité, la asociación de mayor afiliación con más de la mitad
de los trabajadores. -/
def puedeCelebrarEnSectorPrivado (esElComite hayComiteDeEmpresa esLaDeMayorAfiliacion : Bool)
    (afiliados trabajadores : Nat) : Bool :=
  if esElComite then hayComiteDeEmpresa
  else !hayComiteDeEmpresa && esLaDeMayorAfiliacion && mayoriaAbsoluta afiliados trabajadores

/-- Con comité de empresa, ninguna asociación puede celebrar. -/
theorem con_comite_no_celebra_la_asociacion (m : Bool) (a t : Nat) :
    puedeCelebrarEnSectorPrivado false true m a t = false := by
  simp [puedeCelebrarEnSectorPrivado]

/-- Dos asociaciones sin afiliados comunes no pueden tener ambas más de la mitad
de los trabajadores. Por eso, en el Art. 221, la condición "mayor número
de trabajadores afiliados" no agrega nada a la de superar la mitad (I-141). -/
theorem dos_asociaciones_no_ambas_mayoria (a b t : Nat) (h : a + b ≤ t) :
    ¬ (mayoriaAbsoluta a t = true ∧ mayoriaAbsoluta b t = true) := by
  simp only [mayoriaAbsoluta, decide_eq_true_eq]
  omega

/-- Art. 221, inciso segundo: en las instituciones del Estado y las empresas
públicas "el contrato colectivo se suscribirá con un comité central único
conformado por más del cincuenta por ciento de dichos trabajadores. En todo
caso sus representantes no podrán exceder de quince principales y sus
respectivos suplentes". Más de la mitad de los trabajadores y a lo sumo quince
principales, cada uno con su suplente. -/
def comiteCentralUnicoValido (integrantes trabajadores principales suplentes : Nat) : Bool :=
  mayoriaAbsoluta integrantes trabajadores && decide (principales ≤ 15) &&
    decide (suplentes ≤ principales)

example : comiteCentralUnicoValido 60 100 15 15 = true := by decide

example : comiteCentralUnicoValido 50 100 10 10 = false := by decide

example : comiteCentralUnicoValido 60 100 16 16 = false := by decide

/-! ## Arts. 223, 224, 227, 230 y 231: plazos -/

/-- Art. 223: el inspector "dispondrá se notifique con el mismo al empleador o
a su representante, en el término de cuarenta y ocho horas." -/
def notificacionDelProyectoEnTiempo (horasDesdeLaPresentacion : Nat) : Bool :=
  horasDesdeLaPresentacion ≤ 48

/-- Art. 224: "Transcurrido el plazo de quince días a partir de dicha
notificación, las partes deberán iniciar la negociación". Último día de la
espera, contado desde el día de la notificación. -/
def ultimoDiaDeEsperaParaNegociar (diaDeNotificacion : Nat) : Nat := diaDeNotificacion + 15

/-- Art. 224: la negociación "concluirá en el plazo máximo de treinta días,
salvo que éstas de común acuerdo comuniquen al inspector del trabajo la
necesidad de un plazo determinado adicional para concluir la negociación."
Último día de la negociación, con los días adicionales que las partes
comuniquen. -/
def ultimoDiaDeNegociacion (diaDeNotificacion diasAdicionales : Nat) : Nat :=
  ultimoDiaDeEsperaParaNegociar diaDeNotificacion + 30 + diasAdicionales

/-- Sin prórroga, la negociación termina a los cuarenta y cinco días de la
notificación. -/
theorem negociacion_sin_prorroga (d : Nat) : ultimoDiaDeNegociacion d 0 = d + 45 := by
  simp only [ultimoDiaDeNegociacion, ultimoDiaDeEsperaParaNegociar]

/-- La prórroga solo alarga el plazo. -/
theorem prorroga_no_acorta (d x : Nat) : ultimoDiaDeNegociacion d 0 ≤ ultimoDiaDeNegociacion d x := by
  simp only [ultimoDiaDeNegociacion, ultimoDiaDeEsperaParaNegociar]
  omega

/-- Art. 225: "Si transcurridos los plazos previstos en el artículo anterior,
las partes no se pusieren de acuerdo sobre la totalidad del contrato, el
asunto será sometido obligatoriamente a conocimiento y resolución de un
Tribunal de Conciliación y Arbitraje". -/
def debeIrAlTribunalDeConciliacion (plazosVencidos acuerdoSobreLaTotalidad : Bool) : Bool :=
  plazosVencidos && !acuerdoSobreLaTotalidad

/-- Art. 227: el Director Regional, "dentro de las siguientes veinticuatro
horas, dispondrá se notifique al requerido concediéndole tres días para
contestar." -/
def notificacionAlRequeridoEnTiempo (horasDesdeLaReclamacion : Nat) : Bool :=
  horasDesdeLaReclamacion ≤ 24

/-- Días que tiene el requerido para contestar (Art. 227). -/
def diasParaContestarLaReclamacion : Nat := 3

/-- Art. 230: la audiencia de conciliación "deberá llevarse a cabo dentro del
término de las cuarenta y ocho horas subsiguientes". -/
def audienciaDeConciliacionEnTiempo (horasDesdeLaConvocatoria : Nat) : Bool :=
  horasDesdeLaConvocatoria ≤ 48

/-- Art. 231: "el Tribunal de Conciliación y Arbitraje concederá un término de
seis días para las indagaciones". Último día de las indagaciones, contado
desde el día en que fracasó la conciliación. -/
def ultimoDiaDeIndagaciones (diaDelFracaso : Nat) : Nat := diaDelFracaso + 6

/-- Art. 231: "Concluido dicho término, resolverá el asunto materia de la
controversia, dentro del término de tres días." -/
def ultimoDiaParaResolver (diaDelFracaso : Nat) : Nat := ultimoDiaDeIndagaciones diaDelFracaso + 3

/-- Art. 231: "podrá pedirse aclaración o ampliación dentro de dos días,
disponiendo de otros dos días el tribunal para resolver." Último día para
resolver la aclaración o ampliación, contado desde la resolución. -/
def ultimoDiaParaAclarar (diaDeLaResolucion : Nat) : Nat := diaDeLaResolucion + 2 + 2

/-- Desde el fracaso de la conciliación hasta la resolución pasan a lo sumo
nueve días, y con la aclaración o ampliación, a lo sumo trece. -/
theorem plazo_total_del_tribunal (d : Nat) :
    ultimoDiaParaResolver d = d + 9 ∧ ultimoDiaParaAclarar (ultimoDiaParaResolver d) = d + 13 := by
  refine ⟨?_, ?_⟩ <;> simp only [ultimoDiaParaResolver, ultimoDiaDeIndagaciones, ultimoDiaParaAclarar] <;> omega

/-! ## Art. 224: cláusulas desmedidas en el sector público -/

/-- Lo que el Art. 224 compara en una cláusula de contrato colectivo del sector
público. Cada cantidad pactada va junto al valor que fija la ley o el mandato
al que remite el artículo. -/
structure ClausulasDelSectorPublico where
  /-- Numeral 1: indemnización por despido intempestivo pactada. -/
  indemnizacionPorDespido : Centavos
  /-- Límite máximo del Mandato Constituyente No. 4, dato externo. -/
  topeDelMandato4 : Centavos
  /-- Numeral 2: pago de vacaciones pactado y el de la ley. -/
  pagoDeVacaciones : Centavos
  pagoDeVacacionesDeLey : Centavos
  /-- Numeral 2: decimotercera remuneración pactada y la de la ley. -/
  decimotercera : Centavos
  decimoterceraDeLey : Centavos
  /-- Numeral 2: decimocuarta remuneración pactada y la de la ley. -/
  decimocuarta : Centavos
  decimocuartaDeLey : Centavos
  /-- Numeral 3: días de descanso obligatorio pactados que el Art. 65 no
  reconoce. -/
  feriadosNoLegales : Nat
  /-- Numeral 4: días de vacaciones adicionales a los del Código. -/
  diasDeVacacionesAdicionales : Nat
  /-- Numeral 5: horas mensuales sobre las que se calcula el trabajo
  suplementario. -/
  horasDeBaseMensual : Nat
  /-- Numeral 6: indemnización pactada por renuncia voluntaria para acogerse a
  la jubilación de obreros públicos. -/
  indemnizacionPorJubilacion : Centavos
  /-- Límite del artículo 8 del Mandato Constituyente No. 2, dato externo. -/
  topeDelMandato2 : Centavos
  deriving Repr

/-- Art. 224: "Se prohíbe toda negociación o cláusula que contenga privilegios
y beneficios desmedidos y exagerados que atentan contra el interés general".
Es desmedida la cláusula que incurre en alguno de los seis numerales: pago de
indemnización por despido sobre el tope del Mandato No. 4; vacaciones y
décimos sobre la ley; días feriados fuera del Art. 65; días adicionales de
vacaciones; cálculo del trabajo suplementario sobre una base distinta de 240
horas mensuales (I-143); e indemnización por jubilación sobre el tope del
Mandato No. 2. -/
def clausulaDesmedida (c : ClausulasDelSectorPublico) : Bool :=
  decide (c.topeDelMandato4 < c.indemnizacionPorDespido) ||
    decide (c.pagoDeVacacionesDeLey < c.pagoDeVacaciones) ||
    decide (c.decimoterceraDeLey < c.decimotercera) ||
    decide (c.decimocuartaDeLey < c.decimocuarta) ||
    decide (0 < c.feriadosNoLegales) ||
    decide (0 < c.diasDeVacacionesAdicionales) ||
    decide (c.horasDeBaseMensual ≠ 240) ||
    decide (c.topeDelMandato2 < c.indemnizacionPorJubilacion)

/-- Una cláusula que repite la ley y calcula sobre 240 horas no es desmedida. -/
example : clausulaDesmedida
    { indemnizacionPorDespido := usd 1000, topeDelMandato4 := usd 1000,
      pagoDeVacaciones := usd 400, pagoDeVacacionesDeLey := usd 400,
      decimotercera := usd 500, decimoterceraDeLey := usd 500,
      decimocuarta := usd 470, decimocuartaDeLey := usd 470,
      feriadosNoLegales := 0, diasDeVacacionesAdicionales := 0,
      horasDeBaseMensual := 240, indemnizacionPorJubilacion := usd 100,
      topeDelMandato2 := usd 100 } = false := by decide

/-- Una base de 173 horas mensuales (semana de 40 horas) hace desmedida la
cláusula. -/
example : clausulaDesmedida
    { indemnizacionPorDespido := usd 1000, topeDelMandato4 := usd 1000,
      pagoDeVacaciones := usd 400, pagoDeVacacionesDeLey := usd 400,
      decimotercera := usd 500, decimoterceraDeLey := usd 500,
      decimocuarta := usd 470, decimocuartaDeLey := usd 470,
      feriadosNoLegales := 0, diasDeVacacionesAdicionales := 0,
      horasDeBaseMensual := 173, indemnizacionPorJubilacion := usd 100,
      topeDelMandato2 := usd 100 } = true := by decide

/-- Con la base de 240 horas del numeral 5, el valor de la hora suplementaria
es el de `valorHoraDiurna` (I-09): la remuneración mensual dividida para 240. -/
theorem base_de_240_horas (r : Centavos) : valorHoraDiurna r = r / 240 := rfl

/-! ## Art. 233: despido y pliegos durante el trámite -/

/-- Art. 233: durante el trámite el empleador "no podrá despedir a ninguno de
sus trabajadores estables o permanentes". "Si lo hiciere indemnizará a los
trabajadores afectados con una suma equivalente al sueldo o salario de doce
meses". -/
def indemnizacionPorDespidoEnNegociacion (remuneracion : Centavos) : Centavos :=
  12 * remuneracion

/-- Art. 233: la suma es "sin perjuicio de las demás indemnizaciones previstas
en este Código o en otro instrumento". Con la del Art. 188 (ya formalizada) el
despido en negociación cuesta las dos. -/
def costoDelDespidoEnNegociacion (remuneracion : Centavos) (diasDeServicio : Nat) : Centavos :=
  indemnizacionPorDespidoEnNegociacion remuneracion +
    indemnizacionDespido remuneracion diasDeServicio

/-- El despido en negociación cuesta al menos doce meses más tres. -/
theorem costo_en_negociacion_ge (r : Centavos) (d : Nat) :
    indemnizacionPorDespidoEnNegociacion r + 3 * r ≤ costoDelDespidoEnNegociacion r d := by
  unfold costoDelDespidoEnNegociacion indemnizacionDespido
  exact Nat.add_le_add_left (Nat.mul_le_mul_right r (meses_entre_3_y_25 d).1) _

/-- Art. 233: "Mientras transcurra el tiempo de la negociación o tramitación
obligatoria del Contrato Colectivo, no podrá presentarse pliego de peticiones
respecto de los asuntos pendientes materia de la negociación o tramitación." -/
def pliegoPuedePresentarse (enNegociacion sobreAsuntosPendientes : Bool) : Bool :=
  !(enNegociacion && sobreAsuntosPendientes)

/-- Art. 234: "Si en el tiempo de duración del contrato colectivo, se
presentaren uno o varios pliegos de peticiones que contuvieren temas o
aspectos contemplados en el contrato colectivo vigente, la autoridad laboral
ordenará su inmediato archivo." -/
def pliegoSeArchiva (contratoVigente contieneTemasContemplados : Bool) : Bool :=
  contratoVigente && contieneTemasContemplados

/-- Art. 235: "los trabajadores podrán declarar la huelga, si notificado el
empleador con el proyecto, despidiere a uno o más trabajadores." -/
def puedeDeclararseHuelga (empleadorNotificado : Bool) (trabajadoresDespedidos : Nat) : Bool :=
  empleadorNotificado && decide (1 ≤ trabajadoresDespedidos)

example : puedeDeclararseHuelga true 1 = true := by decide

example : puedeDeclararseHuelga true 0 = false := by decide

example : puedeDeclararseHuelga false 3 = false := by decide

/-! ## Art. 236: formalidades -/

/-- Art. 236: "El contrato colectivo deberá celebrarse por escrito, ante el
Director Regional del Trabajo, y a falta de éste, ante un inspector del ramo,
y extenderse por triplicado, bajo pena de nulidad." Con tres ejemplares al
menos: uno por cada parte y uno para la autoridad (I-145). -/
def formalidadesDelColectivo (porEscrito anteLaAutoridadCompetente : Bool) (ejemplares : Nat) :
    Bool :=
  porEscrito && anteLaAutoridadCompetente && decide (3 ≤ ejemplares)

/-- Sin la escritura el contrato es nulo. -/
theorem sin_escritura_es_nulo (a : Bool) (e : Nat) : formalidadesDelColectivo false a e = false := by
  simp [formalidadesDelColectivo]

/-! ## Arts. 237, 238 y 240: contenido -/

/-- Lo que el contrato colectivo debe fijar según los Arts. 237, 238 y 240. -/
structure ContenidoDelColectivo where
  /-- Art. 237, numeral 1: "Las horas de trabajo". -/
  horasDeTrabajo : Bool
  /-- Art. 237, numeral 2: "El monto de las remuneraciones". -/
  montoDeRemuneraciones : Bool
  /-- Art. 237, numeral 3: "La intensidad y calidad del trabajo". -/
  intensidadYCalidad : Bool
  /-- Art. 237, numeral 4: "Los descansos y vacaciones". -/
  descansosYVacaciones : Bool
  /-- Art. 237, numeral 5: "El subsidio familiar". -/
  subsidioFamiliar : Bool
  /-- Art. 238: "la empresa o empresas, establecimientos o dependencias que
  comprenda, y la circunscripción territorial en que haya de aplicarse". -/
  ambito : Bool
  /-- Art. 240: "el número de trabajadores miembros del comité de empresa o de
  la asociación contratante". -/
  miembrosDeLaAsociacion : Option Nat
  /-- Art. 240: "el número total de los que presten sus servicios al empleador
  al momento de celebrarse el contrato". -/
  totalDeTrabajadores : Option Nat

/-- El contrato fija todo lo que los Arts. 237, 238 y 240 exigen, y los miembros
de la asociación no superan el total de trabajadores. -/
def contenidoCompleto (c : ContenidoDelColectivo) : Bool :=
  c.horasDeTrabajo && c.montoDeRemuneraciones && c.intensidadYCalidad &&
    c.descansosYVacaciones && c.subsidioFamiliar && c.ambito &&
    match c.miembrosDeLaAsociacion, c.totalDeTrabajadores with
    | some m, some t => decide (m ≤ t)
    | _, _ => false

example : contenidoCompleto
    { horasDeTrabajo := true, montoDeRemuneraciones := true, intensidadYCalidad := true,
      descansosYVacaciones := true, subsidioFamiliar := true, ambito := true,
      miembrosDeLaAsociacion := some 60, totalDeTrabajadores := some 100 } = true := by decide

example : contenidoCompleto
    { horasDeTrabajo := true, montoDeRemuneraciones := true, intensidadYCalidad := true,
      descansosYVacaciones := true, subsidioFamiliar := true, ambito := true,
      miembrosDeLaAsociacion := none, totalDeTrabajadores := some 100 } = false := by decide

/-! ## Art. 244: preeminencia del colectivo -/

/-- Art. 244: "si las estipulaciones de dichos contratos individuales
contravinieren las bases fijadas en el colectivo, regirán estas últimas,
cualesquiera que fueren las condiciones convenidas en los individuales." Leída
al pie de la letra, rige lo colectivo aunque lo individual sea mejor. -/
def condicionQueRigeArt244 (colectivo _pactadoIndividual : Centavos) : Centavos := colectivo

/-- Leído al pie de la letra, el Art. 244 quita al trabajador lo que pactó por
encima del colectivo, y así rige menos de lo que el Art. 326.2 de la
Constitución deja en pie: el mayor entre lo pactado y el mínimo (I-144). -/
theorem art244_literal_baja_lo_pactado :
    ∃ colectivo pactado : Centavos,
      condicionQueRigeArt244 colectivo pactado < valorEfectivo pactado colectivo := by
  refine ⟨100, 200, ?_⟩
  decide

/-- Con el piso del Art. 23 (lo pactado no baja de lo colectivo) sí se conserva
lo mejor pactado: ese es el efecto que da la lectura de la Constitución. -/
theorem piso_del_art23_conserva_lo_mejor (c p : Nat) (h : c ≤ p) :
    individualConforme (some c) p = true ∧ valorEfectivo p c = p := by
  refine ⟨?_, ?_⟩
  · simp [individualConforme, h]
  · simp [valorEfectivo, Nat.not_lt.mpr h]

/-! ## Arts. 245 y 246 -/

/-- Art. 245: "sólo podrán intervenir como representantes de las asociaciones
de trabajadores, personas mayores de dieciocho años." Se lee como haber
cumplido dieciocho años (I-04). -/
def puedeRepresentarALaAsociacion (edad : Nat) : Bool := 18 ≤ edad

/-- Art. 246: "La nulidad de los contratos colectivos de trabajo surtirá los
mismos efectos señalados por el artículo 40 de este Código para los
individuales." Solo la parte trabajadora puede alegar la nulidad. -/
def nulidadDelColectivoAlegable (esLaParteTrabajadora : Bool) : Bool :=
  puedeAlegarNulidad esLaParteTrabajadora

/-- El colectivo sigue la regla del Art. 40 para los individuales. -/
theorem nulidad_colectiva_como_art40 (b : Bool) :
    nulidadDelColectivoAlegable b = puedeAlegarNulidad b := rfl

/-! ## Artículo innumerado posterior al 247 -/

/-- Fecha de las enmiendas constitucionales (R.O.-S. 653, 21 de diciembre de
2015), como número `AAAAMMDD`. -/
def fechaDeLasEnmiendasDe2015 : Nat := 20151221

/-- `innumerado-tras-247-1` Art. 247, artículo innumerado posterior: "La negociación y contratación
colectiva en el sector público prevista en el presente Título, se aplica
únicamente respecto de quienes con anterioridad a la fecha de la publicación
de las enmiendas constitucionales en el Registro Oficial Suplemento No. 653 de
21 de diciembre de 2015, tenían la calidad de trabajadores en el sector
público, siempre y cuando no hubieren cambiado con posterioridad su régimen."
Recibe la fecha desde la que la persona era trabajadora del sector público. El
artículo se aplica como está, aunque la Corte Constitucional anuló en 2018 las
enmiendas que nombra (I-274). -/
def negociacionColectivaPublicaAplica (fechaDeIngresoComoTrabajador : Nat)
    (cambioDeRegimen : Bool) : Bool :=
  decide (fechaDeIngresoComoTrabajador < fechaDeLasEnmiendasDe2015) && !cambioDeRegimen

example : negociacionColectivaPublicaAplica 20151220 false = true := by decide

example : negociacionColectivaPublicaAplica 20151221 false = false := by decide

example : negociacionColectivaPublicaAplica 20100101 true = false := by decide

/-! ## Arts. 226 y 228: contenido de la reclamación y de la contestación -/

/-- Lo que el Art. 226 pide a la reclamación. -/
structure Reclamacion where
  autoridad : Bool
  reclamantesConCredenciales : Bool
  requeridoYLugarDeNotificacion : Bool
  fundamentosDeHechoYDeDerecho : Bool
  vocalesDesignadosYAceptados : Bool
  domicilioLegal : Bool
  /-- Si tienen pruebas instrumentales. -/
  dispongoDePruebas : Bool
  pruebasAcompanadas : Bool

/-- Art. 226: "La reclamación contendrá los siguientes puntos:" Y: "Con el libelo se acompañarán las pruebas instrumentales de que dispongan." -/
def reclamacionCompleta (r : Reclamacion) : Bool :=
  r.autoridad && r.reclamantesConCredenciales && r.requeridoYLugarDeNotificacion
    && r.fundamentosDeHechoYDeDerecho && r.vocalesDesignadosYAceptados && r.domicilioLegal
    && (!r.dispongoDePruebas || r.pruebasAcompanadas)

/-- Lo que el Art. 228 pide a la contestación. -/
structure ContestacionColectiva where
  autoridad : Bool
  pronunciamientoExpreso : Bool
  excepciones : Bool
  vocalesDesignadosYAceptados : Bool
  domicilioLegal : Bool

/-- Art. 228: "La contestación a la reclamación contendrá lo siguiente:" -/
def contestacionCompleta (c : ContestacionColectiva) : Bool :=
  c.autoridad && c.pronunciamientoExpreso && c.excepciones
    && c.vocalesDesignadosYAceptados && c.domicilioLegal

/-- Art. 228: sin pronunciamiento sobre las pretensiones, la contestación no está completa. -/
theorem sin_pronunciamiento_incompleta (c : ContestacionColectiva)
    (h : c.pronunciamientoExpreso = false) : contestacionCompleta c = false := by
  simp [contestacionCompleta, h]

end LeyesEcuador.CodigoTrabajo
