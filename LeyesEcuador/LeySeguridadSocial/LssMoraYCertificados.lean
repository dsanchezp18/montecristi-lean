import LeyesEcuador.LeySeguridadSocial.Aportes
import LeyesEcuador.LeySeguridadSocial.Recaudacion

/-!
# Materia gravada, mora patronal, certificados y préstamos hipotecarios (Ley de Seguridad Social)

Autor: Daniel Sánchez

Reglas con plazo, monto o porcentaje de los Arts. 1.1, 11, 14, 15.1, 80, 83,
85 a 88, 90, 91, 93, 97 a 100, 150, 223, 247, 248, 287 y 307, y de los dos
innumerados que siguen al Art. 62 (préstamos hipotecarios). Los innumerados se
nombran por su identificador del ledger, por ejemplo `innumerado-tras-62-1`.

Los plazos se reciben ya contados en la unidad que fija cada artículo. Los
montos van en centavos y los porcentajes se redondean hacia abajo (I-01).
-/

namespace LeyesEcuador.LeySeguridadSocial

/-! ## Art. 1.1: publicación de los estados financieros -/

/-- Art. 1.1: el IESS publica cada año, "en los primeros treinta (30) días de
cada ejercicio fiscal, sus estados financieros detallados". -/
def publicacionFinancieraATiempo (diaDelEjercicio : Nat) : Bool := diaDelEjercicio ≤ 30

example : publicacionFinancieraATiempo 30 = true ∧ publicacionFinancieraATiempo 31 = false :=
  ⟨rfl, rfl⟩

/-! ## Arts. 11 y 14: materia gravada y exenciones -/

/-- Art. 11: "Para efecto del aporte, en ningún caso el sueldo básico mensual
será inferior al sueldo básico unificado, al sueldo básico sectorial, al
establecido en las leyes de defensa profesional o al sueldo básico determinado
en la escala de remuneraciones de los servidores públicos". `minimoAplicable` es
el que corresponde a la actividad del afiliado. -/
def sueldoBasicoDeAportacion (sueldoBasico minimoAplicable : Centavos) : Centavos :=
  max sueldoBasico minimoAplicable

theorem aportacion_nunca_bajo_el_minimo (s m : Centavos) : m ≤ sueldoBasicoDeAportacion s m :=
  Nat.le_max_right s m

/-- Art. 11: "La Compensación Económica para alcanzar el salario digno no será
materia gravada." La materia gravada del dependiente es el sueldo de aportación
más los demás ingresos que la integran, sin la compensación. -/
def materiaGravadaDependiente (sueldoDeAportacion otrosIngresosGravados
    _compensacionSalarioDigno : Centavos) : Centavos :=
  sueldoDeAportacion + otrosIngresosGravados

theorem compensacion_no_cambia_la_materia (s o c c' : Centavos) :
    materiaGravadaDependiente s o c = materiaGravadaDependiente s o c' := rfl

/-- Art. 11, inciso agregado en diciembre de 2026: "Para los afiliados del sector público y
privado con relación de dependencia, las decimotercera y decimocuarta remuneraciones
constituyen materia gravada para el cálculo de las aportaciones, cualquiera sea la
modalidad en que se perciban". La disposición general tercera de la ley de alivio (R.O.-7S.
439) lo aplica a lo devengado desde el 1 de enero de 2027, así que cada décimo se separa
en lo devengado antes y después de esa fecha. -/
def decimosGravados (enDependencia : Bool) (_devengadoHasta2026 devengadoDesde2027 : Centavos) :
    Centavos :=
  if enDependencia then devengadoDesde2027 else 0

/-- Lo devengado hasta 2026 no aporta, aunque se pague en 2027. -/
theorem decimos_de_2026_no_aportan (d : Bool) (antes : Centavos) :
    decimosGravados d antes 0 = 0 := by
  cases d <;> rfl

/-- Art. 14: "La suma de las exenciones comprendidas en los numerales 1 al 5 de
este artículo no podrá superar en ningún caso una cuantía equivalente al veinte
por ciento (20%) de la retribución monetaria del trabajador por conceptos que
constituyan materia gravada." Parte de las exenciones que no se grava; lo que
pasa del tope vuelve a la materia gravada. -/
def exencionesAdmitidas (exencionesNumerales1a5 retribucionGravada : Centavos) : Centavos :=
  min exencionesNumerales1a5 (porcentaje 20 retribucionGravada)

theorem exenciones_le_veinte (e r : Centavos) :
    exencionesAdmitidas e r ≤ porcentaje 20 r := Nat.min_le_right e _

/-- Con US$ 1 000 de retribución gravada, exenciones por US$ 300 solo excluyen
US$ 200. -/
example : exencionesAdmitidas (usd 300) (usd 1000) = usd 200 := by decide

/-! ## Art. 15.1: portabilidad de aportes -/

/-- Art. 15.1: los aportes de cualquier modalidad "servirán para el computo de
los períodos de aporte necesarios para acceder a las prestaciones económicas del
Sistema". Se suman los períodos de cada modalidad. -/
def periodosPortables (imposicionesGeneral imposicionesCampesino : Nat) : Nat :=
  imposicionesGeneral + imposicionesCampesino

/-- Art. 15.1: "la determinación del monto de la pensión se realizará aplicando
la fórmula de cálculo que mas beneficie a la persona afiliada o a sus
derechohabientes". -/
def pensionPortable (segunUnaFormula segunOtraFormula : Centavos) : Centavos :=
  max segunUnaFormula segunOtraFormula

theorem portable_ge_cada_formula (a b : Centavos) :
    a ≤ pensionPortable a b ∧ b ≤ pensionPortable a b :=
  ⟨Nat.le_max_left a b, Nat.le_max_right a b⟩

/-! ## Innumerados tras el Art. 62: préstamos hipotecarios -/

/-- Destino de un préstamo hipotecario del IESS. -/
inductive DestinoHipotecario where
  | adquisicionOConstruccion
  | remodelacionOAmpliacion
  deriving Repr, DecidableEq

/-- `innumerado-tras-62-1`: "Los plazos de concesión de los préstamos
hipotecarios serán de hasta veinte y cinco años, para el caso de adquisición o
construcción de vivienda; quince años en el caso de remodelación, ampliación o
mejoramiento de las mismas". El plazo de los jubilados depende de su
probabilidad de vida y lo fija el reglamento. -/
def plazoMaximoHipotecario : DestinoHipotecario → Nat
  | .adquisicionOConstruccion => 25
  | .remodelacionOAmpliacion => 15

def plazoHipotecarioValido (d : DestinoHipotecario) (anios : Nat) : Bool :=
  anios ≤ plazoMaximoHipotecario d

/-- `innumerado-tras-62-1`: "En caso de incumplimiento por parte del
beneficiario del préstamo en el pago de tres cuotas mensuales o más, se
declarará vencida la totalidad del crédito". -/
def hipotecarioVencido (cuotasImpagas : Nat) : Bool := 3 ≤ cuotasImpagas

/-- `innumerado-tras-62-1`: "Los afiliados y jubilados podrán acceder a un
sólo crédito hipotecario". Tampoco participan "aquellos afiliados que se
encuentren en mora de sus obligaciones con el IESS, ni aquellos que tengan
calificación D o E en los burós de crédito". -/
def puedeSolicitarHipotecario (creditosHipotecariosPrevios : Nat) (enMoraConElIESS : Bool)
    (calificacionDoE : Bool) : Bool :=
  creditosHipotecariosPrevios == 0 && !enMoraConElIESS && !calificacionDoE

/-- `innumerado-tras-62-1`: si la mora es del patrono, "estos serán obligados a
solucionar sus deudas en un plazo no mayor de treinta días". -/
def patronoSolucionaATiempo (diasDesdeElRequerimiento : Nat) : Bool :=
  diasDesdeElRequerimiento ≤ 30

/-- `innumerado-tras-62-2`: "Los préstamos hipotecarios que conceda el IESS a
sus afiliados están exentos del pago de toda clase de impuestos. Sólo se pagarán
los impuestos a favor de los organismos seccionales autónomos." -/
def impuestoSobreHipotecarioIESS (aFavorDeUnOrganismoSeccional : Bool) : Bool :=
  aFavorDeUnOrganismoSeccional

/-! ## Art. 80: afiliación fraudulenta -/

/-- Art. 80: "el Instituto retendrá, en concepto de multa, los aportes
personales y patronales, así como los fondos de reserva que se hubieren
consignado." -/
def multaPorAfiliacionFraudulenta (aportesPersonales aportesPatronales
    fondosDeReserva : Centavos) : Centavos :=
  aportesPersonales + aportesPatronales + fondosDeReserva

/-! ## Art. 83: descuento de los aportes personales -/

/-- Art. 83: si el patrono no descontó los aportes personales al pagar el
sueldo, "podrá ejercerlo en el pago siguiente o subsiguiente, como plazo
máximo. Si no lo hiciere, esos aportes personales quedarán también de cargo
del patrono". `pagosDespues` cuenta los pagos de sueldo posteriores al que
debió llevar el descuento. -/
def puedeDescontarAportesAtrasados (pagosDespues : Nat) : Bool := pagosDespues ≤ 2

example : puedeDescontarAportesAtrasados 2 = true ∧ puedeDescontarAportesAtrasados 3 = false :=
  ⟨rfl, rfl⟩

/-! ## Art. 85: bancos depositarios de fondos públicos -/

/-- Art. 85: los bancos entregan los valores "dentro del término de cuarenta y
ocho (48) horas". -/
def entregaDelBancoATiempo (horas : Nat) : Bool := horas ≤ 48

/-- Art. 85: si no cumplen, el IESS exige "el reintegro del capital adeudado con
un recargo equivalente a la tasa de interés interbancaria vigente a la fecha de
la operación más cinco (5) puntos porcentuales". Tasas en centésimas de punto:
la interbancaria es dato. -/
def tasaDeRecargoBancario (interbancaria : Nat) : Nat := interbancaria + 500

/-- Recargo sobre el capital, como tasa simple: `capital * tasa / 10 000`. -/
def recargoBancario (interbancaria : Nat) (capital : Centavos) : Centavos :=
  capital * tasaDeRecargoBancario interbancaria / 10000

theorem recargo_al_menos_cinco_puntos (i c : Nat) : porcentaje 5 c ≤ recargoBancario i c := by
  simp only [porcentaje, recargoBancario, tasaDeRecargoBancario]
  have h : c * 5 / 100 = c * 500 / 10000 := by omega
  rw [h]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left c (by omega))

/-! ## Arts. 86 y 87: contratistas de obras públicas -/

/-- Art. 86: "Ni el Fisco ni los demás organismos y entidades que integran el
sector público podrán abonar a los contratistas cantidad alguna mientras no se
paguen primero estas obligaciones a favor del IESS." Art. 87: para pagar
planillas, el contratista presenta "la certificación que acredite estar al día
en el pago de aportes, fondos de reserva y descuentos". -/
def puedePagarseAlContratista (obligacionesPendientesConElIESS : Centavos)
    (presentaCertificado : Bool) : Bool :=
  obligacionesPendientesConElIESS == 0 && presentaCertificado

/-- Art. 86: "El fondo de garantía que se establezca en los contratos de
ejecución de obras, cualquiera sea su forma, no podrá devolverse al contratista
mientras no presente el certificado conferido por el IESS". -/
def devuelveFondoDeGarantia (presentaCertificado : Bool) : Bool := presentaCertificado

/-! ## Arts. 88 y 97: certificados del IESS -/

/-- Art. 88: la certificación de no estar en mora se concede "en el plazo
perentorio de quince (15) días contados desde la fecha de presentación de la
respectiva solicitud, y tendrá validez por un máximo de treinta (30) días." -/
def certificadoPatronalATiempo (diasDesdeLaSolicitud : Nat) : Bool := diasDesdeLaSolicitud ≤ 15

def certificadoPatronalVigente (diasDesdeLaEmision : Nat) : Bool := diasDesdeLaEmision ≤ 30

/-- Art. 88: el empleador usa los derechos que le da el Código del Trabajo
solo si prueba "mediante certificación del IESS que no se halla en mora". -/
def empleadorPuedeUsarDerechosDelCodigo (diasDesdeLaEmision : Option Nat) : Bool :=
  match diasDesdeLaEmision with
  | none => false
  | some d => certificadoPatronalVigente d

/-- Art. 97: el IESS confiere el certificado de obligaciones del antecesor
"dentro del plazo de treinta (30) días, a partir de la fecha de presentación de
la solicitud." -/
def certificadoDelAntecesorATiempo (diasDesdeLaSolicitud : Nat) : Bool :=
  diasDesdeLaSolicitud ≤ 30

/-! ## Arts. 90, 91, 93 y 100: bloqueo de fondos y convenios de purga de mora -/

/-- Art. 90: el bloqueo y la retención de fondos públicos "solamente se
interrumpirán si tales entidades suscribieren convenios de purga de mora
patronal, debidamente garantizados." -/
def bloqueoSeInterrumpe (suscribioConvenio convenioGarantizado : Bool) : Bool :=
  suscribioConvenio && convenioGarantizado

/-- Art. 91: el IESS cobra el convenio por la vía coactiva "cuando el deudor
incumpliere el pago de dos o más dividendos." -/
def convenioExigiblePorCoactiva (dividendosImpagos : Nat) : Bool := 2 ≤ dividendosImpagos

/-- Art. 100: "Prohíbese la exoneración de intereses, multas y más recargos" y,
al liquidar un convenio, "se cuidará de incluir los intereses, multas y más
recargos". -/
def liquidacionDelConvenio (capital intereses multasYRecargos : Centavos) : Centavos :=
  capital + intereses + multasYRecargos

theorem liquidacion_sin_exoneracion (c i m : Centavos) :
    c + i ≤ liquidacionDelConvenio c i m := Nat.le_add_right _ _

/-- Art. 93: las garantías de entidades financieras o aseguradoras "podrán ser
de un valor igual al valor neto de la obligación con sus intereses y recargos".
-/
def garantiaFinancieraSuficiente (garantia obligacionConInteresesYRecargos : Centavos) : Bool :=
  obligacionConInteresesYRecargos ≤ garantia

/-! ## Arts. 98 y 99: suspensión en las cámaras y castigo de la mora -/

/-- Art. 98: la Cámara suspende la matrícula de los afiliados "que estuvieren en
mora en sus obligaciones patronales por más de noventa (90) días." -/
def camaraSuspendeMatricula (diasDeMora : Nat) : Bool := 90 < diasDeMora

/-- Art. 99: el IESS "analizará obligatoriamente, cada tres (3) meses, la
situación de la mora patronal." -/
def analisisDeMoraATiempo (mesesDesdeElUltimo : Nat) : Bool := mesesDesdeElUltimo ≤ 3

/-- Art. 99: el castigo de una deuda prohíbe al deudor "acogerse a las
prestaciones y beneficios del Seguro Social" y "Se levantarán estas sanciones
cuando se hubiere cancelado la obligación que las causó." -/
def deudorCastigadoRecibePrestaciones (obligacionCastigada saldoPendiente : Centavos) : Bool :=
  obligacionCastigada == 0 || saldoPendiente == 0

/-! ## Art. 150: semana integral en la construcción -/

/-- Art. 150: si la relación termina "antes de cumplidas las cinco jornadas por
semana del trabajador de la construcción", el empleador paga los aportes "por
la parte proporcional de la semana integral". -/
def aporteSemanaIncompleta (aporteDeLaSemana : Centavos) (jornadas : Nat) : Centavos :=
  aporteDeLaSemana * min jornadas 5 / 5

theorem semana_completa (a : Centavos) : aporteSemanaIncompleta a 5 = a := by
  simp [aporteSemanaIncompleta]

/-! ## Art. 223: aportes excedentes con varios empleadores -/

/-- Art. 223: con aportaciones simultáneas, "los aportes resultantes de la suma
de los ingresos individuales que excedieren la suma de quinientos dólares de los
Estados Unidos de América (US$ 500) serán transferidos al Instituto". Es el mismo
tramo sobre US$ 500 del Art. 177, aplicado a la suma de los ingresos. -/
def ingresoExcedenteSimultaneo (ingresos : List Centavos) : Centavos :=
  tramoSobreQuinientos ingresos.sum

theorem excedente_como_art_177 (l : List Centavos) :
    ingresoExcedenteSimultaneo l = l.sum - usd 500 := rfl

/-- Art. 223: "El afiliado tendrá un plazo de treinta (30) días para decidir el
destino de ese aporte excedente. Si no lo hiciere, esos aportes serán
acreditados como ahorro voluntario". -/
def excedenteVaAAhorroVoluntario (diasSinDecidir : Nat) (decidio : Bool) : Bool :=
  !decidio && 30 < diasSinDecidir

/-! ## Arts. 247 y 248: historia laboral -/

/-- Art. 247: el IESS remite la historia laboral "con una periodicidad no mayor
de un año". -/
def historiaLaboralATiempo (mesesDesdeElUltimoEnvio : Nat) : Bool := mesesDesdeElUltimoEnvio ≤ 12

/-- Art. 248: "Dentro del plazo de sesenta (60) días desde la recepción de la
notificación de la información, el asegurado podrá consignar sus
observaciones". Pasado el plazo se presume "conformidad con los datos
registrados e informados salvo que se pruebe error u omisión evidentes." -/
def presumeConformidad (diasDesdeLaNotificacion : Nat) (observo errorEvidente : Bool) : Bool :=
  60 < diasDesdeLaNotificacion && !observo && !errorEvidente

example : presumeConformidad 60 false false = false ∧ presumeConformidad 61 false false = true :=
  ⟨rfl, rfl⟩

/-! ## Art. 287: excepciones en la coactiva -/

/-- Art. 287: "No se admitirán excepciones, cualquiera fuera el motivo o
fundamento de estas, sino después de realizada la consignación". -/
def excepcionesAdmitidas (consignacionRealizada : Bool) : Bool := consignacionRealizada

/-! ## Art. 307: contribución al Seguro Social Campesino -/

/-- Art. 307: contribución "del cero punto cinco por ciento (0.5%) sobre el
valor de las primas netas de seguros directos" y, en la medicina prepagada,
"sobre el valor de las cuotas de afiliación". "Están exentos de esta
contribución obligatoria al Seguro Social Campesino los seguros que contraten
por cuenta de sus afiliados, el IESS, el ISSFA, el ISSPOL." -/
def contribucionAlCampesino (contratadoPorIESSISSFAoISSPOL : Bool) (primaOCuota : Centavos) :
    Centavos :=
  if contratadoPorIESSISSFAoISSPOL then 0 else primaOCuota * 5 / 1000

/-- Una prima de US$ 1 000 paga US$ 5. -/
example : contribucionAlCampesino false (usd 1000) = usd 5 := by decide

end LeyesEcuador.LeySeguridadSocial
