import LeyesEcuador.CodigoTributario.Coactiva
import LeyesEcuador.CodigoTributario.Intereses
import LeyesEcuador.CodigoTributario.Prelacion

/-!
# Títulos, embargo, tercerías, remate y excepciones (Código Tributario, Arts. 150, 152, 154, 157, 162, 166, 172, 174, 175, 178, 180, 187, 193, 194, 198, 200, 204 a 206, 208, 212, 216 y 297)

Autor: Daniel Sánchez

Condiciones de la ejecución coactiva que no son un plazo, y que `Coactiva.lean`
no trata: qué anula un título de crédito (Art. 150), qué deudas no admiten
facilidades (Art. 152), en qué orden se embarga (Art. 166, I-417), qué pasa con
los embargos y las tercerías que concurren (Arts. 172, 174, 175 y 178), el avalúo
mínimo (Art. 180), los saldos a plazo y la quiebra del remate (Arts. 193, 194
y 198, I-418), la venta directa (Art. 200), quién no puede comprar (Art. 206),
las diez excepciones (Art. 212) y los intereses en la consignación (Art. 297,
I-419).
-/

namespace LeyesEcuador.CodigoTributario

/-! ## Art. 150: requisitos del título de crédito -/

/-- Art. 150: "La falta de alguno de los requisitos establecidos en este
artículo, excepto el señalado en el numeral 6, causará la nulidad del título de
crédito."

`presentes` son los números de los requisitos que el título cumple (1 a 7). -/
def tituloNulo (presentes : List Nat) : Bool := [1, 2, 3, 4, 5, 7].any fun r => !presentes.contains r

/-- Sin la fecha desde la que corren los intereses, el título vale. -/
example : tituloNulo [1, 2, 3, 4, 5, 7] = false := by decide

/-- Sin firma, no. -/
example : tituloNulo [1, 2, 3, 4, 5, 6] = true := by decide

/-! ## Arts. 152 y 154: facilidades de pago -/

/-- Deuda para la que se piden facilidades. -/
inductive DeudaConFacilidad where
  | retenidoOPercibido
  | pagoAnticipado
  | aduanera (deControlPosterior : Bool)
  | otra
  deriving Repr, DecidableEq

/-- Art. 152: "No se concederán facilidades de pago sobre los tributos
percibidos y retenidos por agentes de percepción y retención, pagos anticipados
u obligaciones tributarias cuyo monto sea igual o menor al establecido para las
obligaciones de recuperación onerosa, ni para las obligaciones tributarias
aduaneras salvo aquellas determinadas en procedimientos de control posterior".

`recuperacionOnerosa` es el monto fijado para las obligaciones de recuperación
onerosa. -/
def admiteFacilidades (deuda : DeudaConFacilidad) (monto recuperacionOnerosa : Nat) : Bool :=
  decide (recuperacionOnerosa < monto) &&
    match deuda with
    | .retenidoOPercibido | .pagoAnticipado => false
    | .aduanera deControlPosterior => deControlPosterior
    | .otra => true

/-- Lo retenido nunca se paga a plazos. -/
theorem retenido_sin_facilidades (m r : Nat) :
    admiteFacilidades .retenidoOPercibido m r = false := by simp [admiteFacilidades]

/-- Una deuda igual al monto de recuperación onerosa tampoco. -/
theorem onerosa_sin_facilidades (d : DeudaConFacilidad) (m : Nat) :
    admiteFacilidades d m m = false := by simp [admiteFacilidades]

/-- Art. 154: "se suspenderá el procedimiento de ejecución que se hubiere
iniciado, respecto a la obligación u obligaciones tributarias sobre las cuales
se haya solicitado facilidad de pago".

Obligaciones cuyo cobro continúa: las que no están en la facilidad concedida. -/
def obligacionesEnEjecucion (todas conFacilidad : List Nat) : List Nat :=
  todas.filter fun o => !conFacilidad.contains o

example : obligacionesEnEjecucion [1, 2, 3] [2] = [1, 3] := by decide

/-! ## Art. 157: requerimientos del ejecutor -/

/-- Art. 157: "deberán ser atendidos dentro del término de diez (10) días."
Último día para atender un requerimiento de información, certificación o
inscripción. -/
def limiteParaAtenderAlEjecutor (feriados : List Fecha) (requerimiento : Fecha) : Fecha :=
  vencimientoEnDias feriados requerimiento 10

set_option maxRecDepth 4000 in
/-- Un requerimiento del martes 1 de diciembre de 2026 se atiende hasta el
martes 15. -/
example : limiteParaAtenderAlEjecutor [] ⟨2026, 12, 1⟩ = ⟨2026, 12, 15⟩ := by decide

/-! ## Art. 162: acumulación -/

/-- Art. 162: "antes del remate, podrá decretarse la acumulación de procesos,
respecto de los cuales estuviere vencido el plazo para deducir excepciones o no
hubiere pendiente acción contencioso - tributaria o acción de nulidad." -/
def procesoAcumulable (mismoDeudor rematado plazoDeExcepcionesVencido accionPendiente : Bool) :
    Bool :=
  mismoDeudor && !rematado && (plazoDeExcepcionesVencido || !accionPendiente)

example : procesoAcumulable true true true false = false := by decide

/-! ## Art. 166: orden del embargo -/

/-- Grupos de bienes embargables, en el orden del Art. 166 (I-417). -/
inductive BienEmbargable where
  /-- Dinero, metales preciosos, títulos de acciones y valores fiduciarios. -/
  | dineroYValores
  /-- Joyas y objetos de arte, frutos o rentas. -/
  | joyasFrutosORentas
  /-- Bienes en prenda o hipoteca, o ya sujetos a prohibición de enajenar,
  secuestro o retención. -/
  | yaGravados
  /-- Créditos o derechos del deudor. -/
  | creditos
  /-- Bienes raíces y establecimientos o empresas. -/
  | inmueblesYEmpresas
  deriving Repr, DecidableEq

/-- Art. 166: "prefiriendo en su orden: dinero, metales preciosos, títulos de
acciones y valores fiduciarios; joyas y objetos de arte, frutos o rentas; los
bienes dados en prenda o hipoteca o los que fueren materia de la prohibición de
enajenar, secuestro o retención; créditos o derechos del deudor; bienes raíces,
establecimientos o empresas comerciales, industriales o agrícolas." -/
def lugarEnElEmbargo : BienEmbargable → Nat
  | .dineroYValores => 0
  | .joyasFrutosORentas => 1
  | .yaGravados => 2
  | .creditos => 3
  | .inmueblesYEmpresas => 4

/-- Se embarga `a` antes que `b`. -/
def seEmbargaAntes (a b : BienEmbargable) : Bool :=
  decide (lugarEnElEmbargo a < lugarEnElEmbargo b)

/-- El dinero se embarga antes que cualquier otro grupo. -/
theorem dinero_primero (b : BienEmbargable) (h : b ≠ .dineroYValores) :
    seEmbargaAntes .dineroYValores b = true := by
  cases b <;> first | exact absurd rfl h | rfl

/-- Los inmuebles y las empresas son lo último. -/
theorem inmuebles_al_final (b : BienEmbargable) :
    seEmbargaAntes .inmueblesYEmpresas b = false := by cases b <;> rfl

/-! ## Arts. 172, 174, 175 y 178: concurrencia y tercerías -/

/-- Art. 172: "no impedirá el embargo dispuesto por el ejecutor en el
procedimiento coactivo".

Art. 172: "No se aplicará lo dispuesto en el inciso primero de este artículo
cuando el crédito tributario no tuviere preferencia según lo previsto en el
artículo 57".

El ejecutor puede embargar lo que ya embargó un juez ordinario por el crédito
`c`. -/
def embargoSobreElDelJuez (c : Credito) : Bool := tributarioAntesQue c

/-- El embargo que pidió un trabajador por sus salarios no cede; el de un
acreedor común, sí. -/
example : embargoSobreElDelJuez .laboral = false ∧ embargoSobreElDelJuez .otro = true := by decide

/-- Art. 174: "no podrán cancelarse por embargos decretados posteriormente por
funcionarios ejecutores de otras administraciones tributarias, aunque se
invoque la preferencia que considera el artículo 58."

Art. 174: "hacer valer su prelación luego de satisfecho el crédito del primer
ejecutante."

Lo que cobran el primer ejecutante y la otra administración del producto del
remate. -/
def repartoEntreAdministraciones (producto primero otra : Nat) : Nat × Nat :=
  let alPrimero := min producto primero
  (alPrimero, min (producto - alPrimero) otra)

/-- La otra administración no cobra nada mientras el primer ejecutante no
quede satisfecho. -/
theorem primero_el_que_embargo (p a b : Nat) (h : p ≤ a) :
    (repartoEntreAdministraciones p a b).2 = 0 := by
  simp only [repartoEntreAdministraciones]
  omega

/-- Art. 175: "desde que se hubiere decretado el embargo de bienes hasta antes
del remate, acompañando el título en que se funde". -/
def terceriaCoadyuvanteOportuna (embargoDecretado rematado conTitulo : Bool) : Bool :=
  embargoDecretado && !rematado && conTitulo

/-- Art. 175: "El pago de estos créditos procederá, cuando el deudor en escrito
presentado al ejecutor, consienta expresamente en ello, siempre que no existan
terceristas tributarios."

Lo que cobra el particular del sobrante del remate. -/
def cobroDelParticular (sobrante credito : Nat) (deudorConsiente hayTerceristasTributarios : Bool) :
    Nat :=
  if deudorConsiente && !hayTerceristasTributarios then min sobrante credito else 0

theorem con_tercerista_tributario_no_cobra (s c : Nat) (d : Bool) :
    cobroDelParticular s c d true = 0 := by cases d <;> rfl

/-- Efecto de la tercería excluyente (Art. 178). -/
inductive EfectoDeLaTerceria where
  | suspendeLaCoactiva
  | sigueConOtrosBienes
  | sigueSinAdjudicar
  | sigueHastaQueElTribunalOrdene
  deriving Repr, DecidableEq

/-- Art. 178: "suspende el procedimiento coactivo hasta que el Tribunal
Distrital de lo Fiscal la resuelva, previo el trámite que este Código establece,
salvo que el ejecutor prefiera embargar otros bienes del deudor".

Art. 178: "no se suspenderá la coactiva; pero si llegare a verificarse el
remate, no surtirá efecto ni podrá decretarse la adjudicación, mientras no se
deseche la tercería."

Art. 178: "la tercería excluyente no suspenderá la ejecución, sino a partir de
que el Tribunal de lo Contencioso Tributario así lo ordene". Este último inciso
es para el embargo hecho con la Ley para la Defensa de los Derechos Laborales. -/
def efectoDeLaTerceria (embargoPorDerechosLaborales conTituloDeDominio embargaOtrosBienes : Bool) :
    EfectoDeLaTerceria :=
  if embargoPorDerechosLaborales then .sigueHastaQueElTribunalOrdene
  else if !conTituloDeDominio then .sigueSinAdjudicar
  else if embargaOtrosBienes then .sigueConOtrosBienes
  else .suspendeLaCoactiva

example : efectoDeLaTerceria false true false = .suspendeLaCoactiva := by decide

example : efectoDeLaTerceria false false false = .sigueSinAdjudicar := by decide

/-! ## Art. 180: avalúo mínimo -/

/-- Con qué se compara el avalúo pericial (Art. 180). -/
inductive ReferenciaDeAvaluo where
  | ninguna
  /-- Avalúo municipal del inmueble; `impugnado`, por una razón justificada. -/
  | municipal (avaluo : Nat) (impugnado : Bool)
  /-- Cotización en la Bolsa de Valores. -/
  | bolsa (cotizacion : Nat)
  deriving Repr, DecidableEq

/-- Art. 180: "el avalúo pericial no podrá ser inferior al último avalúo que
hubiere practicado la municipalidad del lugar en que se encuentren ubicados, a
menos que se impugne ese avalúo por una razón justificada."

Art. 180: "no podrá ser inferior a las cotizaciones respectivas que hubieren en
la Bolsa de Valores, al momento de practicarlo."

Solo el avalúo municipal se puede impugnar. -/
def avaluoValido (pericial : Nat) : ReferenciaDeAvaluo → Bool
  | .ninguna => true
  | .municipal avaluo impugnado => impugnado || decide (avaluo ≤ pericial)
  | .bolsa cotizacion => decide (cotizacion ≤ pericial)

example : avaluoValido 90000 (.municipal 100000 false) = false := by decide

example : avaluoValido 90000 (.municipal 100000 true) = true := by decide

example : avaluoValido 90000 (.bolsa 100000) = false := by decide

/-! ## Arts. 187, 193, 194 y 198: postura, saldo y quiebra -/

/-- Art. 187: "La falta de fijación de domicilio no anulará la postura; pero en
tal caso, no se notificarán al postor las providencias respectivas."

Requisitos en el orden de los numerales; el tercero es el domicilio. -/
def posturaCompleta (nombre valorYForma _domicilio firma : Bool) : Bool :=
  nombre && valorYForma && firma

theorem sin_domicilio_vale (n v f : Bool) :
    posturaCompleta n v false f = posturaCompleta n v true f := rfl

/-- Art. 193: "Los saldos del valor de las posturas, ofrecidas a plazo,
devengarán el máximo de interés establecido en el artículo 21 de este Código."

El máximo del Art. 21 es el de 1,3 veces la tasa activa referencial (I-418). -/
def interesDelSaldoAPlazo (saldo : Nat) (tasas : List Nat) : Nat :=
  interesTrasDeterminacion saldo tasas

/-- El saldo a plazo nunca paga menos que la mora ordinaria. -/
theorem saldo_paga_el_maximo (s : Nat) (t : List Nat) :
    interesDeMora s t ≤ interesDelSaldoAPlazo s t := determinacion_cuesta_mas s t

/-- Art. 194: "responderá de la quiebra del remate, o sea del valor de la
diferencia existente entre el precio que ofreció pagar y el que propuso el
postor que le siga en preferencia."

Art. 198: "La diferencia que exista entre estas posturas, se pagará de la suma
consignada con la oferta desistida, sin opción a reclamo." -/
def quiebraDelRemate (ofrecido siguiente : Nat) : Nat := ofrecido - siguiente

/-- Art. 194: "se pagarán con la cantidad consignada con la postura, y si ésta
fuere insuficiente, con bienes del postor". Lo que falta cobrar en bienes del
postor después de usar lo consignado. -/
def faltanteDeLaQuiebra (ofrecido siguiente costas consignado : Nat) : Nat :=
  quiebraDelRemate ofrecido siguiente + costas - consignado

/-- Quien ofreció US$ 90.000 y desistió, con US$ 9.000 consignados, el siguiente
en US$ 80.000 y US$ 500 de costas, debe todavía US$ 1.500. -/
example : faltanteDeLaQuiebra 90000 80000 500 9000 = 1500 := by decide

/-! ## Art. 200: venta directa -/

/-- Casos en que se pide la venta directa. -/
inductive CasoDeVentaDirecta where
  | semoviente (mantenimientoOneroso : Bool)
  | fungibleODescomponible
  | subastasSinPosturas (cuantas : Nat)
  | pedidaPorElDeudor (precio avaluo : Nat) (seDestinaALaDeuda : Bool)
  deriving Repr, DecidableEq

/-- Art. 200, numeral 1: "Cuando se trate de semovientes y el costo de su
mantenimiento resultare oneroso, a juicio del depositario".

Art. 200, numeral 2: "Cuando se trate de bienes fungibles o de artículos de
fácil descomposición o con fecha de expiración".

Art. 200, numeral 3: "Cuando se hubieren efectuado dos subastas sin que se
presenten posturas admisibles."

Art. 200, numeral 4: "siempre que dicha venta sea por un valor no menor al
avalúo pericial efectuado y que el producto de dicha venta se destine al pago de
las obligaciones tributarias contenidas en el auto de pago." -/
def procedeVentaDirecta : CasoDeVentaDirecta → Bool
  | .semoviente oneroso => oneroso
  | .fungibleODescomponible => true
  | .subastasSinPosturas n => decide (2 ≤ n)
  | .pedidaPorElDeudor precio avaluo aLaDeuda => decide (avaluo ≤ precio) && aLaDeuda

example : procedeVentaDirecta (.subastasSinPosturas 1) = false := by decide

example : procedeVentaDirecta (.pedidaPorElDeudor 99999 100000 true) = false := by decide

/-! ## Arts. 204, 205, 206 y 208: segundo señalamiento, rescate y compradores -/

/-- Art. 204: "Habrá lugar a segundo señalamiento para el remate, cuando en el
primero no se hubieren presentado postores, o cuando las posturas formuladas no
fueren admisibles."

`admisibles` dice de cada postura del primer señalamiento si se admitió. -/
def haySegundoSenalamiento (admisibles : List Bool) : Bool := !admisibles.any id

example : haySegundoSenalamiento [] = true := by decide

example : haySegundoSenalamiento [false, true] = false := by decide

/-- Art. 205: "Antes de cerrarse el remate o la subasta en su caso, el deudor
podrá librar sus bienes pagando en el acto la deuda, intereses y costas." -/
def liberaSusBienes (remateCerrado : Bool) (deuda intereses costas pago : Nat) : Bool :=
  !remateCerrado && decide (deuda + intereses + costas ≤ pago)

example : liberaSusBienes false 1000 200 50 1250 = true := by decide

/-- Relación del comprador con alguien que intervino en el procedimiento o que
trabaja en la administración tributaria. -/
inductive VinculoDelPostor where
  | intervinoOEsFuncionario
  | terceristaCoadyuvante
  | conyugeOConviviente
  | consanguineo (grado : Nat)
  | afin (grado : Nat)
  | ninguno
  deriving Repr, DecidableEq

/-- Art. 206: "a sus cónyuges, convivientes con derecho y parientes dentro del
cuarto grado de consanguinidad y segundo de afinidad, adquirir los bienes
materia del remate o subasta."

Art. 206: "a quienes, de cualquier modo, hubieren intervenido en dichos
procedimientos, salvo los terceristas coadyuvantes." -/
def puedeComprarEnElRemate : VinculoDelPostor → Bool
  | .intervinoOEsFuncionario | .conyugeOConviviente => false
  | .terceristaCoadyuvante | .ninguno => true
  | .consanguineo g => decide (4 < g)
  | .afin g => decide (2 < g)

example : puedeComprarEnElRemate (.consanguineo 4) = false := by decide

example : puedeComprarEnElRemate (.afin 3) = true := by decide

/-- Art. 208: "a falta de postura admisible, por la base legal señalada; o, en
caso contrario, por el valor de la mejor postura."

Precio por el que se adjudica el acreedor tributario. La base es la del Art.
185, redondeada hacia arriba para no quedar por debajo de ella (I-411). -/
def precioParaElAcreedor (avaluo senalamiento : Nat) (mejorPostura : Option Nat) : Nat :=
  match mejorPostura with
  | some p => p
  | none => (avaluo * porcentajeDeBase senalamiento + 99) / 100

/-- Sin posturas, el precio alcanza la base del Art. 185. -/
theorem acreedor_alcanza_la_base (a s : Nat) :
    alcanzaLaBase a (precioParaElAcreedor a s none) s = true := by
  have h : ∀ n : Nat, n ≤ (n + 99) / 100 * 100 := by intro n; omega
  exact decide_eq_true (h (a * porcentajeDeBase s))

example : precioParaElAcreedor 100000 2 none = 50000 := by decide

/-! ## Arts. 212 y 216: excepciones y queja -/

/-- Art. 212: "sólo podrán oponerse las excepciones siguientes", una por
numeral. -/
inductive ExcepcionCoactiva where
  | incompetencia
  | ilegitimidadDePersoneria
  | inexistenciaDeLaObligacion
  | noSerDeudor
  | extincion
  | reclamoPendiente
  | facilidadesEnTramiteOAlDia
  | demandaPresentada
  | duplicacionDeTitulos
  | nulidadDelAutoDePago
  deriving Repr, DecidableEq

/-- Numeral del Art. 212 que contiene cada excepción. -/
def numeralDeLaExcepcion : ExcepcionCoactiva → Nat
  | .incompetencia => 1
  | .ilegitimidadDePersoneria => 2
  | .inexistenciaDeLaObligacion => 3
  | .noSerDeudor => 4
  | .extincion => 5
  | .reclamoPendiente => 6
  | .facilidadesEnTramiteOAlDia => 7
  | .demandaPresentada => 8
  | .duplicacionDeTitulos => 9
  | .nulidadDelAutoDePago => 10

/-- No hay excepciones fuera de los diez numerales. -/
theorem diez_excepciones (e : ExcepcionCoactiva) :
    1 ≤ numeralDeLaExcepcion e ∧ numeralDeLaExcepcion e ≤ 10 := by cases e <;> decide

/-- Art. 212, numeral 7: "Hallarse en trámite la petición de facilidades para el
pago o no estar vencido ninguno de los plazos concedidos, ni en mora de alguno
de los dividendos correspondientes". La segunda parte supone que las facilidades
se concedieron. -/
def procedeExcepcionDeFacilidades
    (enTramite facilidadesConcedidas plazoVencido dividendoEnMora : Bool) : Bool :=
  enTramite || (facilidadesConcedidas && !plazoVencido && !dividendoEnMora)

/-- Ni quien está en mora de una cuota ni quien nunca pidió facilidades tiene la excepción. -/
example : procedeExcepcionDeFacilidades false true false true = false ∧
    procedeExcepcionDeFacilidades false false false false = false := by decide

/-- Art. 216: "podrá imponer una multa de veinte a cuatrocientos dólares, sin
perjuicio de ordenar la destitución del cargo del funcionario ejecutor en caso
de reincidencia." Multa pedida, ajustada al rango, en centavos. -/
def multaAlEjecutor (pedida : Nat) : Nat := min (max pedida 2000) 40000

theorem multa_al_ejecutor_en_rango (p : Nat) :
    2000 ≤ multaAlEjecutor p ∧ multaAlEjecutor p ≤ 40000 := by
  simp only [multaAlEjecutor]
  omega

/-! ## Art. 297: consignación -/

/-- Art. 297: "Sobre el valor de las obligaciones tributarias pagadas por
consignación, no habrá lugar al cobro de intereses, desde la fecha de
presentación de la demanda."

Meses de mora que se cobran: los que empezaron antes del día de la demanda
(I-419). -/
def mesesDeMoraConConsignacion (exigibilidad demanda : Fecha) : Nat :=
  let tope := (demanda.anio + 1 - exigibilidad.anio) * 12
  ((List.range tope).filter fun k => !(demanda.noDespues (sumarMeses exigibilidad k))).length

/-- Demandar el día en que empieza el tercer mes deja dos meses de interés; el
pago ordinario de ese día cuesta tres. -/
example : mesesDeMoraConConsignacion ⟨2026, 3, 1⟩ ⟨2026, 5, 1⟩ = 2 ∧
    mesesDeMora ⟨2026, 3, 1⟩ ⟨2026, 5, 1⟩ = 3 := by decide

/-- Demandar el día en que la obligación se hace exigible no causa interés. -/
example : mesesDeMoraConConsignacion ⟨2026, 3, 1⟩ ⟨2026, 3, 1⟩ = 0 := by decide

end LeyesEcuador.CodigoTributario
