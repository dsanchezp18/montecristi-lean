import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos

/-!
# El contrato de seguro: elementos, póliza, riesgo y prima (Código de Comercio, Arts. 691 a 716)

Autor: Daniel Sánchez

Los montos están en centavos. Los términos van en días hábiles (COGEP, I-601) y los plazos en
días de calendario.

Lean prueba que con dolo no hay cobertura aunque se pacte, y que la mora de más de sesenta días
siempre es posterior a la suspensión de la cobertura.
-/

namespace LeyesEcuador.CodigoComercio.Seguro

open COGEP (Calendario enTermino semanaHabil)

/-! ## Arts. 691 a 696: validez y prueba -/

structure Elementos where
  asegurador : Bool
  tomador : Bool
  interesAsegurable : Bool
  riesgoAsegurable : Bool
  prima : Bool
  obligacionDePago : Bool
  montoOLimite : Bool
  deriving Repr, DecidableEq

/-- Art. 691: "A falta de uno o más de estos elementos el contrato de seguros es absolutamente
nulo." -/
def nuloPorFaltaDeElementos (e : Elementos) : Bool :=
  !(e.asegurador && e.tomador && e.interesAsegurable && e.riesgoAsegurable && e.prima &&
    e.obligacionDePago && e.montoOLimite)

example : nuloPorFaltaDeElementos ⟨true, true, true, true, false, true, true⟩ = true := by decide

/-- Art. 693: el riesgo es un evento incierto "que no depende exclusivamente de la voluntad del
solicitante, asegurado o beneficiario, ni la del asegurador". "En términos generales, los hechos
ciertos, salvo la muerte, y los imposibles, no constituyen riesgo." Es la regla general: en los
seguros paramétricos la Junta de Política y Regulación Financiera y Monetaria "podrá determinar los
elementos o eventos que constituyan riesgo asegurable". -/
def esRiesgo (imposible cierto esMuerte dependeSoloDeLasPartes : Bool) : Bool :=
  !imposible && (!cierto || esMuerte) && !dependeSoloDeLasPartes

/-- La muerte es cierta y aun así asegurable. -/
example : esRiesgo false true true false = true ∧ esRiesgo false true false false = false := by
  decide

/-- Art. 694: "Es asegurable todo interés del asegurado que, además de lícito, sea susceptible de
estimación en dinero. También existe interés asegurable sobre la vida y la salud." -/
def interesAsegurable (licito estimableEnDinero sobreVidaOSalud : Bool) : Bool :=
  (licito && estimableEnDinero) || sobreVidaOSalud

/-- Medios con que se quiere probar el contrato. -/
inductive Prueba where
  | documental
  | pericial
  | notaDeCobertura
  | testimonial
  deriving Repr, DecidableEq

/-- Art. 696: el contrato se acredita "por cualquier medio de prueba regulado por la legislación
pertinente, excepto la prueba testimonial." -/
def pruebaAdmisible : Prueba → Bool
  | .testimonial => false
  | _ => true

/-- Art. 696: "Bajo ningún concepto podrá alegarse como aceptación tácita del asegurado, su falta
de pronunciamiento." -/
def haAceptado (consintio _callo : Bool) : Bool := consintio

/-! ## Arts. 697 a 704: la póliza -/

/-- Art. 697: "el asegurador deberá emitir la póliza dentro del término de tres días." -/
def polizaATiempo (cal : Calendario) (perfeccionado emision : Nat) : Bool :=
  enTermino cal 3 perfeccionado emision

/-- Contrato perfeccionado un lunes (día 0): el jueves es el último día. -/
example : polizaATiempo (semanaHabil []) 0 3 = true ∧
    polizaATiempo (semanaHabil []) 0 4 = false := by decide

/-- Art. 697: si el siniestro ocurre antes de la póliza, "se presumirá que el asegurado tiene
derecho a la cobertura que según el ramo hubiere sido aprobado". -/
def presumeCoberturaAprobada (siniestro : Nat) (emision : Option Nat) : Bool :=
  emision.all (fun e => decide (siniestro < e))

/-- Art. 698: sin estipulación ni norma, los riesgos corren "inmediatamente después de que se
perfeccione el contrato." -/
def inicioDeCobertura (perfeccionado : Nat) (pactado : Option Nat) : Nat :=
  pactado.getD perfeccionado

/-- Datos que trae una póliza. -/
inductive Dato where
  | asegurador
  | partes
  | calidadDelSolicitante
  | identificacion
  | vigencia
  | sumaAsegurada
  | prima
  | riesgos
  | fecha
  | eventoDesencadenante
  | parametrosDeActivacion
  | esquemaDePago
  deriving Repr, DecidableEq

/-- Art. 699: los datos de las letras a) a i) y, en los paramétricos, "además, el evento
desencadenante, los niveles o parámetros de activación, y el esquema de pago." La calidad del
solicitante solo cuando no es asegurado o beneficiario. -/
def datosExigidos (solicitanteEsTercero parametrico : Bool) : List Dato :=
  [.asegurador, .partes, .identificacion, .vigencia, .sumaAsegurada, .prima, .riesgos, .fecha] ++
    (if solicitanteEsTercero then [.calidadDelSolicitante] else []) ++
    (if parametrico then [.eventoDesencadenante, .parametrosDeActivacion, .esquemaDePago]
     else [])

example : (datosExigidos false false).length = 8 ∧ (datosExigidos true true).length = 12 := by
  decide

/-- Art. 700: "Las renovaciones requerirán de la aceptación previa y expresa del asegurado". -/
def renovacionValida (aceptacionExpresa aceptacionPrevia : Bool) : Bool :=
  aceptacionExpresa && aceptacionPrevia

/-- Art. 701: la póliza trae los medios de contacto de la aseguradora y, "En el caso de seguros de
vida, la póliza también deberá contener los medios de contacto del o los beneficiarios". -/
def contactosCompletos (deVida contactoAseguradora contactoBeneficiarios : Bool) : Bool :=
  contactoAseguradora && (!deVida || contactoBeneficiarios)

/-- Art. 703: "La cesión de la póliza nominativa en ningún caso produce efecto sin previa
aceptación del asegurador." -/
def cesionEficaz (nominativa aceptada : Bool) : Bool := !nominativa || aceptada

/-- Qué se cobra con la póliza. -/
inductive Cobro where
  | dotalVencido
  | rescateDeVida
  | fianza
  | otro
  deriving Repr, DecidableEq

/-- Art. 704: ni la póliza ni sus documentos "prestan mérito ejecutivo contra el asegurador, sino
en los siguientes casos": el seguro dotal vencido, los valores de rescate y el seguro de
fianza. -/
def prestaMeritoEjecutivo : Cobro → Bool
  | .otro => false
  | _ => true

/-! ## Arts. 706 a 709: riesgos inasegurables y seguro por cuenta ajena -/

/-- Art. 706: "El dolo y los actos meramente potestativos del asegurado son inasegurables. Toda
estipulación en contrario es absolutamente nula." -/
def cubre (dolo potestativo _pactoDeCubrirlos cubiertoPorElContrato : Bool) : Bool :=
  !dolo && !potestativo && cubiertoPorElContrato

theorem dolo_no_se_cubre (p pacto c : Bool) : cubre true p pacto c = false := rfl

/-- Art. 706: "es nula la estipulación que tenga por objeto garantizar al asegurado contra las
sanciones de carácter penal o policial." -/
def estipulacionNula (cubreSancionPenalOPolicial : Bool) : Bool := cubreSancionPenalOPolicial

/-- Art. 708: quien contrata a nombre ajeno sin poder cumple las obligaciones "hasta el momento
que se produzca la ratificación o la impugnación por parte del tercero." -/
def solicitanteSigueObligado (ratificado impugnado : Bool) : Bool := !ratificado && !impugnado

/-- Art. 709: en el seguro por cuenta ajena el solicitante "no puede hacer valer esos derechos sin
expreso consentimiento del mismo asegurado", aunque tenga la póliza. -/
def solicitantePuedeCobrar (_tieneLaPoliza consentimientoDelAsegurado : Bool) : Bool :=
  consentimientoDelAsegurado

/-! ## Arts. 710 a 712: la declaración del riesgo y su agravamiento -/

/-- Art. 710: la reticencia o falsedad sobre un hecho conocido que habría influido vicia el
contrato de nulidad relativa. No la hay si el asegurador no pidió más información y no se prueba
dolo, ni si conocía o debía conocer el hecho, ni si después lo acepta (I-4316). Queda fuera la edad
en el seguro de vida, "con la salvedad prevista para el seguro de vida en el caso de inexactitud en
la declaración de la edad del asegurado", que tiene su propia regla. -/
def nulidadRelativa (edadEnSeguroDeVida conocidoPorElSolicitante habriaInfluido ocultado dolo
    pidioMasInformacion
    aseguradorLoConocia aceptadoDespues : Bool) : Bool :=
  !edadEnSeguroDeVida && conocidoPorElSolicitante && habriaInfluido && ocultado &&
    (dolo || pidioMasInformacion) &&
    !aseguradorLoConocia && !aceptadoDespues

/-- Art. 710: "la nulidad de que trata este artículo se entiende como saneada" si el asegurador
conocía las circunstancias. -/
theorem lo_conocido_no_anula (v a b c d e f : Bool) :
    nulidadRelativa v a b c d e true f = false := by
  simp [nulidadRelativa]

/-- Art. 712: la notificación va "dentro de los diez días hábiles siguientes a la fecha de la
modificación o agravamiento del riesgo, si ésta depende de su propio arbitrio. Si le es extraña,
dentro de los cinco días siguientes a aquel en que tenga conocimiento de él." Los cinco se
cuentan también como hábiles (I-4304). -/
def diasParaNotificar (dependeDeSuArbitrio : Bool) : Nat := if dependeDeSuArbitrio then 10 else 5

def notificacionDelRiesgoOportuna (cal : Calendario) (depende : Bool) (hecho aviso : Nat) : Bool :=
  enTermino cal (diasParaNotificar depende) hecho aviso

inductive Remedio where
  | ninguno
  | terminar
  | ajustarPrima
  | terminarYRetenerPrima
  deriving Repr, DecidableEq

/-- Art. 712: notificado, el asegurador termina el contrato "si la modificación es producto de
mala fe, dolo o fraude; o a exigir un ajuste en la prima" si no. "La falta de notificación da
derecho al asegurador a dar por terminado el contrato", con la prima devengada como pena. Nada
de esto corre en los seguros de personas. La sanción por no notificar tampoco, si el asegurador
conoció el cambio y "consiente en ella expresamente por escrito." La remisión al inciso
segundo para los términos está rota (I-4303). -/
def remedioPorAgravamiento (dePersonas consintioPorEscrito notificado malaFe : Bool) : Remedio :=
  if dePersonas then .ninguno
  else if notificado then (if malaFe then .terminar else .ajustarPrima)
  else if consintioPorEscrito then .ninguno
  else .terminarYRetenerPrima

theorem personas_sin_remedio (c n m : Bool) : remedioPorAgravamiento true c n m = .ninguno := rfl

/-- Art. 711: terminado o rescindido el contrato por los vicios de la declaración, "el asegurador
tiene derecho a retener la prima por el tiempo transcurrido". Art. 714: "el asegurador no pierde
su derecho para exigir el pago de la prima devengada". Prima anual prorrateada por días. -/
def primaDevengada (primaAnual dias : Nat) : Centavos := primaAnual * min dias 365 / 365

theorem devengada_no_pasa_de_la_prima (p d : Nat) : primaDevengada p d ≤ p :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm 365]; exact Nat.mul_le_mul_left p (Nat.min_le_right _ _))

/-! ## Arts. 713, 715 y 716: la prima -/

/-- Art. 713: "en el plazo de treinta días desde perfeccionado el contrato, a menos que las partes
acuerden un plazo mayor." -/
def plazoParaPagarLaPrima (pactado : Nat) : Nat := max 30 pactado

theorem nunca_menos_de_treinta (p : Nat) : 30 ≤ plazoParaPagarLaPrima p := Nat.le_max_left _ _

/-- Art. 713: si el solicitante de un seguro por cuenta de terceros no paga, se puede exigir al
asegurado o beneficiario, "excepto para el seguro de vida." -/
def seExigeAlAsegurado (incumpleElSolicitante deVida : Bool) : Bool :=
  incumpleElSolicitante && !deVida

inductive EstadoPorMora where
  | cubierto
  | suspendido
  | terminado
  deriving Repr, DecidableEq

/-- Art. 713: en mora hay cobertura "por treinta días, contados a partir de la fecha en que debió
realizar el último pago; fenecido dicho plazo, se suspenderá la cobertura." Con mora "por más de
sesenta (60) días" se notifica "la terminación automática". Choca con el Art. 779 (I-4305). -/
def estadoPorMora (diasDeMora : Nat) : EstadoPorMora :=
  if diasDeMora ≤ 30 then .cubierto
  else if diasDeMora ≤ 60 then .suspendido
  else .terminado

example : estadoPorMora 30 = .cubierto ∧ estadoPorMora 31 = .suspendido ∧
    estadoPorMora 60 = .suspendido ∧ estadoPorMora 61 = .terminado := by decide

theorem terminado_solo_tras_sesenta (d : Nat) (h : estadoPorMora d = .terminado) : 60 < d := by
  unfold estadoPorMora at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · omega

/-- Art. 713: el cheque "no se reputa válido sino cuando éste se ha hecho efectivo, pero sus
efectos se retrotraen al momento de la entrega." Día en que cuenta el pago. -/
def fechaDePagoConCheque (entrega : Nat) (cobrado : Bool) : Option Nat :=
  if cobrado then some entrega else none

/-- Art. 715: si el riesgo disminuye, se reduce la prima "por el tiempo no corrido del seguro
siempre y cuando se haya notificado el hecho de manera oportuna". -/
def rebajaPorMenorRiesgo (primaAnterior primaDeTarifa diasNoCorridos : Nat)
    (notificadoATiempo : Bool) : Centavos :=
  if notificadoATiempo then (primaAnterior - primaDeTarifa) * diasNoCorridos / 365 else 0

/-- Art. 716: el intermediario entrega la prima "dentro del plazo de dos días" y, mientras no lo
haga, "no podrá recibir comisión". -/
def puedeRecibirComision (entregoLaPrima : Bool) : Bool := entregoLaPrima

def entregaDelIntermediarioATiempo (recibida entregada : Nat) : Bool :=
  decide (entregada ≤ recibida + 2)

end LeyesEcuador.CodigoComercio.Seguro
