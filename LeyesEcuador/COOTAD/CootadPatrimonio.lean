import LeyesEcuador.COOTAD.CootadBienes
import LeyesEcuador.COOTAD.CootadSistemaCompetencias
import LeyesEcuador.COOTAD.CootadSuelo

/-!
# Clases de bienes, permuta, expropiación y partición (COOTAD, Arts. 415 a 595)

Autor: Daniel Sánchez

De qué clase es un bien de un GAD y qué actos admite, cuándo se puede permutar,
hipotecar o construir en una ribera, qué documentos lleva una declaratoria de
utilidad pública y cuándo es nula una partición judicial.
-/

namespace LeyesEcuador.COOTAD

/-! ## Arts. 415 a 419: clases de bienes -/

/-- Art. 415: "Los bienes se dividen en bienes del dominio privado y bienes del
dominio público. Estos últimos se subdividen, a su vez, en bienes de uso público
y bienes afectados al servicio público." -/
inductive ClaseDeBien where
  | usoPublico
  | afectadoAlServicioPublico
  | dominioPrivado
  deriving Repr, DecidableEq

/-- Algunos de los bienes que nombran los Arts. 417, 418 y 419. -/
inductive BienDelGAD where
  | calleOPlaza
  | quebradaOLechoDeRio (esPropiedadPrivada : Bool)
  | mercadoOCancha (cedidoPorElUrbanizador : Bool)
  | edificioAdministrativo
  | alcantarilladoSubterraneo
  | cementerio
  | activoDeEmpresa (prestaServicioDeSuCompetencia : Bool)
  | bienMostrenco
  | inversionFinancieraDirecta
  deriving Repr, DecidableEq

/-- Art. 417: son de uso público "Las calles, avenidas, puentes, pasajes y demás
vías de comunicación y circulación", y las quebradas y los ríos "siempre que no
sean de propiedad privada". Los mercados y canchas de su literal g) lo son
"siempre y cuando hayan sido parte del porcentaje que obligatoriamente deben dejar
los urbanizadores". Art. 418: están afectados al servicio público "Los edificios
destinados a la administración de los gobiernos autónomos descentralizados" y
bienes "tales como cementerios y casas comunales". Art. 419: son de dominio
privado "Los bienes del activo de las empresas de los gobiernos autónomos
descentralizados que no prestan los servicios de su competencia", "Los bienes
mostrencos situados dentro de las respectivas circunscripciones territoriales" y
las inversiones financieras directas. `none` si el bien no es del GAD o ninguno
de estos literales lo nombra. -/
def claseDelBien : BienDelGAD → Option ClaseDeBien
  | .calleOPlaza => some .usoPublico
  | .quebradaOLechoDeRio privada => if privada then none else some .usoPublico
  | .mercadoOCancha cedido => if cedido then some .usoPublico else none
  | .edificioAdministrativo => some .afectadoAlServicioPublico
  | .alcantarilladoSubterraneo => some .afectadoAlServicioPublico
  | .cementerio => some .afectadoAlServicioPublico
  | .activoDeEmpresa presta =>
    if presta then some .afectadoAlServicioPublico else some .dominioPrivado
  | .bienMostrenco => some .dominioPrivado
  | .inversionFinancieraDirecta => some .dominioPrivado

def esDeDominioPublico (c : ClaseDeBien) : Bool := decide (c ≠ .dominioPrivado)

inductive ActoSobreBien where
  | enajenar
  | embargar
  | adquirirPorPrescripcion
  | aportarAEmpresaDeServicioPublico
  deriving Repr, DecidableEq

/-- Art. 416: "Los bienes de dominio público son inalienables, inembargables e
imprescriptibles; en consecuencia, no tendrán valor alguno los actos, pactos o
sentencias, hechos concertados o dictados en contravención a esta disposición."
Pero "podrán ser entregados como aporte de capital del gobierno autónomo
descentralizado para la constitución de empresas públicas o mixtas", "siempre que
el objetivo sea la prestación de servicios públicos". Para un bien de dominio
privado vale la regla general, que se recibe como dato. -/
def actoSobreBienVale (c : ClaseDeBien) (reglaGeneral : ActoSobreBien → Bool)
    (a : ActoSobreBien) : Bool :=
  if esDeDominioPublico c then decide (a = .aportarAEmpresaDeServicioPublico) else reglaGeneral a

theorem plaza_no_se_vende (g : ActoSobreBien → Bool) :
    actoSobreBienVale .usoPublico g .enajenar = false := rfl

example : (claseDelBien .edificioAdministrativo).map
    (actoSobreBienVale · (fun _ => true) .embargar) = some false := by decide
example : claseDelBien (.activoDeEmpresa false) = some .dominioPrivado := by decide

/-- Art. 417: los bienes de uso público "no figurarán contablemente en el activo
del balance del gobierno autónomo descentralizado". Art. 418: los afectados al
servicio público, "en cuanto tengan precio o sean susceptibles de avalúo,
figurarán en el activo del balance". `none` para el dominio privado, que esos
artículos no tratan. -/
def figuraEnElBalance (c : ClaseDeBien) (susceptibleDeAvaluo : Bool) : Option Bool :=
  match c with
  | .usoPublico => some false
  | .afectadoAlServicioPublico => some susceptibleDeAvaluo
  | .dominioPrivado => none

/-- Art. 426: el inventario comprende "todos los bienes valorizados del dominio
privado y de los afectados al servicio público que sean susceptibles de
valorización." -/
def vaAlInventario (c : ClaseDeBien) (susceptibleDeAvaluo : Bool) : Bool :=
  decide (c ≠ .usoPublico) && susceptibleDeAvaluo

/-- Lo que figura en el balance está en el inventario. -/
theorem balance_dentro_del_inventario (c : ClaseDeBien) (s : Bool)
    (h : figuraEnElBalance c s = some true) : vaAlInventario c s = true := by
  cases c <;> cases s <;> simp_all [figuraEnElBalance, vaAlInventario]

/-- Art. 426: "Los catastros de estos bienes se actualizarán anualmente." -/
def catastroDeBienesCadaAnio (aniosActualizados : List Nat) (primero n : Nat) : Bool :=
  cumplidoCadaAnio aniosActualizados primero n

example : catastroDeBienesCadaAnio [2025, 2026] 2024 3 = false := by decide

/-! ## Art. 432: obras en riberas y quebradas -/

/-- Art. 432: "Excepcionalmente y siempre que sea para uso público, se podrá
ejecutar, previo informe favorable de la autoridad ambiental correspondiente y de
conformidad al plan general de desarrollo territorial, obras de regeneración, de
mejoramiento, recreación y deportivas, en las riberas", "sin estrechar su cauce o
dificultar el curso de las aguas, o causar daño a las propiedades vecinas." -/
structure ObraEnRibera where
  paraUsoPublico : Bool
  informeAmbientalFavorable : Bool
  conformeAlPlan : Bool
  estrechaElCauceODificultaElAgua : Bool
  danaPropiedadesVecinas : Bool

def obraEnRiberaPermitida (o : ObraEnRibera) : Bool :=
  o.paraUsoPublico && o.informeAmbientalFavorable && o.conformeAlPlan
    && !o.estrechaElCauceODificultaElAgua && !o.danaPropiedadesVecinas

/-- Art. 432: las obras en contravención "serán destruidas a costa del
infractor." Lo que paga el infractor por la demolición. -/
def costoDeDestruirLaObra (o : ObraEnRibera) (costoDeDemolicion : Nat) : Nat :=
  if obraEnRiberaPermitida o then 0 else costoDeDemolicion

example : costoDeDestruirLaObra ⟨true, false, true, false, false⟩ (usd 8000) = usd 8000 := by decide

/-! ## Arts. 438, 439 y 440: permuta e hipoteca -/

inductive RequisitoDeVenta where
  | dosTerciosDelLegislativo
  | valorNoInferiorAlCatastral
  | subasta
  deriving Repr, DecidableEq

/-- Requisitos de la venta de inmuebles: los dos del Art. 436 y la subasta. -/
def requisitosDeVenta : List RequisitoDeVenta :=
  [.dosTerciosDelLegislativo, .valorNoInferiorAlCatastral, .subasta]

/-- Art. 438: para la permuta "se observarán las mismas solemnidades que para la
venta de bienes inmuebles, en lo que fueren aplicables, a excepción del requisito
de subasta." -/
def requisitosDePermuta : List RequisitoDeVenta := requisitosDeVenta.filter (· ≠ .subasta)

example : requisitosDePermuta = [.dosTerciosDelLegislativo, .valorNoInferiorAlCatastral] := by
  decide

/-- Art. 439: "Será permitida la permuta de bienes del dominio privado: a) Cuando
con una operación de esta clase el patrimonio del gobierno autónomo
descentralizado aumente de valor o pueda ser aplicado con mejor provecho"; "b)
Cuando deba tomarse todo o parte del inmueble ajeno para aumentar las áreas de
predios destinados a servicios públicos", para vías y plazas o "para proyectos de
interés social y que deberán estar contemplados en el plan de uso y gestión de
suelo." -/
def permutaProcede (c : ClaseDeBien) (valorQueRecibe valorQueEntrega : Nat)
    (mejorProvecho paraObraOServicioPublico : Bool) : Bool :=
  decide (c = .dominioPrivado)
    && (decide (valorQueEntrega < valorQueRecibe) || mejorProvecho || paraObraOServicioPublico)

example : permutaProcede .dominioPrivado (usd 60000) (usd 50000) false false = true := by decide
example : permutaProcede .dominioPrivado (usd 50000) (usd 50000) false false = false := by decide
example : permutaProcede .usoPublico (usd 90000) (usd 50000) true true = false := by decide

/-- Art. 440: "Solo se procederá a la hipoteca de los bienes del dominio privado
cuando sea necesario garantizar obligaciones propias de los gobiernos autónomos
descentralizados contraídas de acuerdo con este Código." -/
def hipotecaProcede (c : ClaseDeBien) (obligacionPropiaDelGAD : Bool) : Bool :=
  decide (c = .dominioPrivado) && obligacionPropiaDelGAD

/-! ## Arts. 446, 447, 456 y 595: expropiación -/

/-- Art. 446: en los programas de vivienda de interés social, "el precio de venta
de los terrenos comprenderá únicamente el valor de las expropiaciones y de las
obras básicas de mejoramiento realizadas." -/
def precioDeVentaDeTerrenos (valorDeExpropiaciones obrasBasicas : Nat) : Nat :=
  valorDeExpropiaciones + obrasBasicas

example : precioDeVentaDeTerrenos (usd 200000) (usd 50000) = usd 250000 := by decide

/-- Art. 447: la declaratoria se hace "mediante acto debidamente motivado en el
que constará en forma obligatoria la individualización del bien o bienes
requeridos y los fines a los que se destinará." Se le adjuntan el informe de que
no se opone a la planificación, "el certificado del registrador de la propiedad,
el informe de valoración del bien; y, la certificación presupuestaria". -/
structure DeclaratoriaDeUtilidad where
  motivada : Bool
  individualizaElBien : Bool
  senalaLosFines : Bool
  informeDePlanificacion : Bool
  certificadoDelRegistrador : Bool
  informeDeValoracion : Bool
  certificacionPresupuestaria : Bool

def declaratoriaCompleta (d : DeclaratoriaDeUtilidad) : Bool :=
  d.motivada && d.individualizaElBien && d.senalaLosFines && d.informeDePlanificacion
    && d.certificadoDelRegistrador && d.informeDeValoracion && d.certificacionPresupuestaria

example : declaratoriaCompleta ⟨true, true, true, true, true, true, false⟩ = false := by decide

/-- Art. 447: "Si el gobierno parroquial requiriera la expropiación de bienes
inmuebles, solicitará documentadamente la declaratoria de utilidad pública al
alcalde o alcaldesa del respectivo cantón." Nivel cuya autoridad declara la
utilidad pública. -/
def nivelQueDeclaraLaUtilidad (n : NivelDeGobierno) : NivelDeGobierno :=
  if n = .parroquialRural then .municipal else n

/-- Art. 456: "a partir de la notificación de la declaratoria, no se generarán
sobre el bien, impuestos, tasas, derechos o cualquier otra prestación
patrimonial". Tributo por un hecho según el día en que ocurre. -/
def tributoDuranteLaExpropiacion (tributo dia diaDeLaNotificacion : Nat) : Nat :=
  if diaDeLaNotificacion ≤ dia then 0 else tributo

example : tributoDuranteLaExpropiacion (usd 100) 40 40 = 0 := by decide
example : tributoDuranteLaExpropiacion (usd 100) 39 40 = usd 100 := by decide

/-- Art. 595: el GAD municipal "podrá expropiar inmuebles comprendidos en los
casos previstos en el artículo precedente", con ocupación inmediata, "siempre que
el solicitante justifique la necesidad y el interés social del programa, así como
su capacidad económica o de financiamiento y además", "consigne el valor del
inmueble a expropiarse." Los casos son las causales del Art. 594. -/
def expropiacionUrgenteProcede (causal : CausalDeExpropiacionSocial)
    (necesidadJustificada capacidadEconomica : Bool) (valorConsignado valorDelInmueble : Nat) :
    Bool :=
  procedeExpropiacionSocial causal && necesidadJustificada && capacidadEconomica
    && decide (valorDelInmueble ≤ valorConsignado)

example : expropiacionUrgenteProcede (.sinEdificar 6 6 3) true true (usd 90000) (usd 90000) = true := by
  decide
example : expropiacionUrgenteProcede (.sinEdificar 4 4 3) true true (usd 90000) (usd 90000) = false := by
  decide

/-! ## Art. 473: partición de inmuebles -/

inductive ParticionDeInmueble where
  /-- Judicial: si se citó al municipio y si el concejo informó a favor. -/
  | judicial (municipioCitado informeFavorable : Bool)
  /-- Extrajudicial: si el municipio la autorizó. -/
  | extrajudicial (autorizada : Bool)
  deriving Repr, DecidableEq

/-- Art. 473: en la partición judicial se cita a la municipalidad "y no se podrá
realizar la partición sino con informe favorable del respectivo concejo. Si de
hecho se realiza la partición, será nula." En la extrajudicial se pide "la
autorización respectiva, sin la cual no podrá realizarse la partición." -/
def particionPuedeRealizarse : ParticionDeInmueble → Bool
  | .judicial citado informe => citado && informe
  | .extrajudicial autorizada => autorizada

example : particionPuedeRealizarse (.judicial true false) = false := by decide

end LeyesEcuador.COOTAD
