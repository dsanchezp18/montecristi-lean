import LeyesEcuador.Basico
import LeyesEcuador.COOTAD.AlcabalaYUtilidades
import LeyesEcuador.COOTAD.ContribucionMejoras
import LeyesEcuador.COOTAD.ImpuestosMunicipales
import LeyesEcuador.COOTAD.PredialMunicipal

/-!
# Reglas de los tributos municipales: sujetos, copropiedad, exenciones y devoluciones (COOTAD, Arts. 497 a 591)

Autor: Daniel Sánchez

En qué sector tributa un predio partido por el límite urbano, cómo se reparte el
impuesto entre condóminos, qué paga quien compra un predio rematado, qué parte de
una partición causa alcabala, quién no paga el impuesto a los vehículos ni la
patente y qué costos no entran en la contribución de mejoras. El dinero va en
centavos y se redondea hacia abajo (I-01).
-/

namespace LeyesEcuador.COOTAD

/-! ## Arts. 497 y 499: vigencia del impuesto revisado y garantía hipotecaria -/

/-- Art. 497: hecha la actualización de los avalúos, "será revisado el monto de
los impuestos prediales urbano y rural que regirán para el bienio". Si el monto
revisado sigue rigiendo, con los años desde la revisión. -/
def impuestoRevisadoRige (aniosDesdeLaRevision : Nat) : Bool := aniosDesdeLaRevision < 2

/-- El monto deja de regir justo cuando toca la siguiente actualización (Art.
496). -/
theorem rige_hasta_la_siguiente_actualizacion (a : Nat) :
    impuestoRevisadoRige a = !tocaActualizarAvaluo a := by
  simp only [impuestoRevisadoRige, tocaActualizarAvaluo, ← decide_not, Nat.not_le]

/-- Art. 499: las entidades financieras reciben el inmueble en garantía "con su
valor real, el cual no será inferior al valor de la propiedad registrado en el
catastro". -/
def valorDeGarantiaValido (valorAceptado valorCatastral : Nat) : Bool :=
  valorCatastral ≤ valorAceptado

example : valorDeGarantiaValido (usd 79999) (usd 80000) = false := by decide

/-! ## Art. 501: predio cortado por el límite urbano -/

inductive SectorDelPredio where
  | urbano
  | rural
  deriving Repr, DecidableEq

/-- Art. 501: "Cuando un predio resulte cortado por la línea divisoria de los
sectores urbano y rural, se considerará incluido, a los efectos tributarios, en el
sector donde quedará más de la mitad del valor de la propiedad." `none` si queda
en dos mitades iguales, caso que el texto no resuelve (I-735). -/
def sectorDelPredio (valorEnLoUrbano valorEnLoRural : Nat) : Option SectorDelPredio :=
  if valorEnLoRural < valorEnLoUrbano then some .urbano
  else if valorEnLoUrbano < valorEnLoRural then some .rural
  else none

/-- Cuenta el valor y no la superficie. -/
example : sectorDelPredio (usd 60000) (usd 40000) = some .urbano := by decide
example : sectorDelPredio (usd 50000) (usd 50000) = none := by decide

/-- "Más de la mitad" del valor total es lo mismo que más que el otro sector. -/
theorem urbano_es_mas_de_la_mitad (u r : Nat) :
    sectorDelPredio u r = some .urbano ↔ u + r < 2 * u := by
  simp only [sectorDelPredio]
  repeat' split
  all_goals simp <;> omega

/-! ## Arts. 506 y 519: condominio y copropiedad -/

/-- Art. 506: "se podrán dividir los títulos prorrateando el valor del impuesto
causado entre todos los copropietarios, en relación directa con el avalúo de su
propiedad." Art. 519: para los predios rurales, "prorrateando el valor del
impuesto causado entre todos los copropietarios". -/
def impuestoPorCopropietario (impuesto : Nat) (avaluos : List Nat) : List Nat :=
  repartir impuesto avaluos

/-- Dividir los títulos nunca cobra más que el impuesto del predio. -/
theorem titulos_no_exceden (i : Nat) (avaluos : List Nat) :
    (impuestoPorCopropietario i avaluos).sum ≤ i := repartir_sum_le i avaluos

example : impuestoPorCopropietario (usd 120) [usd 50000, usd 30000, usd 20000] =
    [usd 60, usd 36, usd 24] := by decide

/-- Art. 506: la deducción por hipoteca "se dividirá y se aplicará a prorrata del
valor de los derechos de cada uno." Art. 519: "El valor de las hipotecas se
deducirá a prorrata del valor del predio." Y "Cada dueño tendrá derecho a que se
aplique la tarifa del impuesto según el valor de su parte" (Art. 506). Impuesto de
cada condómino que pidió separar su parte. -/
def impuestoDeLaParte (parte deduccionTotal valorDelPredio tarifa : Nat) : Nat :=
  impuestoPredial (parte - deduccionTotal * parte / valorDelPredio) tarifa

/-- La mitad de un predio de US$ 100 000 con una deducción de US$ 20 000 tributa
sobre US$ 40 000; al uno por mil paga US$ 40. -/
example : impuestoDeLaParte (usd 50000) (usd 20000) (usd 100000) 100 = usd 40 := by decide

/-- Art. 519: "Presentada la solicitud, la enmienda tendrá efecto el año
inmediato siguiente." -/
def anioDeEfectoDeLaEnmienda (anioDeLaSolicitud : Nat) : Nat := anioDeLaSolicitud + 1

/-! ## Arts. 511, 516 y 524: cobro, valor rural y responsables -/

/-- Art. 511: "con base en todas las modificaciones operadas en los catastros
hasta el 31 de diciembre de cada año, determinarán el impuesto para su cobro a
partir del 1 de enero en el año siguiente." Si un cambio del catastro cuenta para
el impuesto que se cobra en un año. -/
def cambioCuentaParaElCobro (anioDelCambio anioDelCobro : Nat) : Bool := anioDelCambio < anioDelCobro

example : cambioCuentaParaElCobro 2026 2027 = true := by decide
example : cambioCuentaParaElCobro 2027 2027 = false := by decide

/-- Art. 516: "Para efectos de cálculo del impuesto, del valor de los inmuebles
rurales se deducirán los gastos e inversiones realizadas por los contribuyentes
para la dotación de servicios básicos, construcción de accesos y vías,
mantenimiento de espacios verdes y conservación de áreas protegidas." -/
def valorRuralParaElImpuesto (valor serviciosBasicos accesosYVias espaciosVerdes areasProtegidas :
    Nat) : Nat :=
  valor - (serviciosBasicos + accesosYVias + espaciosVerdes + areasProtegidas)

example : valorRuralParaElImpuesto (usd 90000) (usd 5000) (usd 8000) 0 (usd 2000) = usd 75000 := by
  decide

/-- Un impuesto predial impago de años anteriores. -/
structure ImpuestoImpago where
  monto : Nat
  prescrito : Bool
  deriving Repr, DecidableEq

/-- Art. 524: "El adjudicatario de un predio rematado responderá por todos los
impuestos no satisfechos por los anteriores propietarios y que no hayan
prescrito". -/
def deudaDelAdjudicatario (impagos : List ImpuestoImpago) : Nat :=
  ((impagos.filter (fun i => !i.prescrito)).map (·.monto)).sum

example : deudaDelAdjudicatario [⟨100, true⟩, ⟨120, false⟩, ⟨130, false⟩] = 250 := by decide

/-- Art. 524: para inscribir una adjudicación rural se exige probar el pago de
los impuestos o la liberación. Los registradores "que efectuaren las inscripciones
sin cumplir este requisito", "serán responsables solidarios con el deudor del
tributo." -/
def registradorEsSolidario (inscribio pagoOLiberacionAcreditado : Bool) : Bool :=
  inscribio && !pagoOLiberacionAcreditado

/-! ## Arts. 528, 529 y 531: alcabala -/

/-- Art. 528: las adjudicaciones por partición están sujetas a la alcabala "en la
parte en que las adjudicaciones excedan de la cuota a la que cada condómino o
socio tiene derecho." -/
def alcabalaPorParticion (adjudicado cuota : Nat) : Nat := alcabala (adjudicado - cuota)

/-- Dos herederos con derecho a US$ 50 000 cada uno: el que recibe US$ 70 000 paga
sobre US$ 20 000 y el otro no paga. -/
example : alcabalaPorParticion (usd 70000) (usd 50000) = usd 200 := by decide
example : alcabalaPorParticion (usd 30000) (usd 50000) = 0 := by decide

/-- Lo que puede pasar con un acto por el que ya se pagó alcabala. -/
inductive SuerteDelActo where
  | reforma
  | resolucionORescision
  | nulidadPrevisible
  | nulidadPorCausaImprevisible
  | nulidadDelAutoDeAdjudicacion
  | noSeRealizo
  deriving Repr, DecidableEq

/-- Art. 529: "No habrá lugar a la devolución del impuesto que se haya pagado en
los casos de reforma, nulidad, resolución o rescisión de los actos o contratos".
Se exceptúan "los casos en que la nulidad fuere declarada por causas que no
pudieron ser previstas por las partes; y, en el caso de nulidad del auto de
adjudicación". Si el acto no llegó a realizarse, "se tomará como pago indebido". -/
def alcabalaDevuelta (pagado : Nat) : SuerteDelActo → Nat
  | .reforma | .resolucionORescision | .nulidadPrevisible => 0
  | .nulidadPorCausaImprevisible | .nulidadDelAutoDeAdjudicacion | .noSeRealizo => pagado

example : alcabalaDevuelta (usd 900) .resolucionORescision = 0 := by decide
example : alcabalaDevuelta (usd 900) .noSeRealizo = usd 900 := by decide

/-- Art. 529: "La reforma de los actos o contratos causará derechos de alcabala
solamente cuando hubiere aumento de la cuantía más alta y el impuesto se
calculará únicamente sobre la diferencia." Cuantía más alta hasta la reforma y
cuantía nueva. -/
def alcabalaPorReforma (cuantiaMasAlta cuantiaNueva : Nat) : Nat :=
  alcabala (cuantiaNueva - cuantiaMasAlta)

theorem reforma_a_la_baja_no_paga (alta nueva : Nat) (h : nueva ≤ alta) :
    alcabalaPorReforma alta nueva = 0 := by
  simp [alcabalaPorReforma, alcabala, porcentaje, Nat.sub_eq_zero_of_le h]

/-- Art. 531: si una entidad exonerada es parte, "la obligación tributaria se
causará únicamente en proporción al beneficio que corresponda a la parte o partes
que no gozan de esa exención." -/
def alcabalaConParteExonerada (impuesto beneficioNoExento beneficioTotal : Nat) : Nat :=
  impuesto * beneficioNoExento / beneficioTotal

/-- "Salvo estipulación específica, se presumirá que el beneficio es mutuo y
proporcional a la respectiva cuantía" (Art. 531): con beneficios iguales, se cobra
la mitad. -/
example : alcabalaConParteExonerada (usd 1000) 1 2 = usd 500 := by decide

/-! ## Arts. 538 y 541: impuesto a los vehículos -/

/-- Art. 538: el impuesto del año se debe "aún cuando la propiedad del vehículo
hubiere pasado a otro dueño, quién será responsable si el anterior no lo hubiere
pagado." Lo que debe el nuevo dueño. -/
def deudaVehicularDelNuevoDueno (impuestoDelAnio : Nat) (loPagoElAnterior : Bool) : Nat :=
  if loPagoElAnterior then 0 else impuestoDelAnio

/-- Usos del vehículo que nombra el Art. 541. -/
inductive UsoDelVehiculo where
  | diplomaticoOConsular
  | organismoInternacional (hayReciprocidad : Bool)
  | cruzRoja
  | bomberos
  | enTransito
  | dePersonaConDiscapacidad
  | cualquierOtro
  deriving Repr, DecidableEq

/-- Art. 541: están exentos los vehículos oficiales "De los miembros del cuerpo
diplomático y consular", "De organismos internacionales, aplicando el principio de
reciprocidad", "De la Cruz Roja Ecuatoriana" y "De los cuerpos de bomberos". "Los
vehículos en tránsito no deberán el impuesto." También los que importen o
adquieran las personas con discapacidad, "según lo establecido por la Ley Sobre
Discapacidades"; las condiciones de esa ley no se modelan aquí. -/
def vehiculoExento : UsoDelVehiculo → Bool
  | .organismoInternacional reciprocidad => reciprocidad
  | .cualquierOtro => false
  | _ => true

def impuestoVehicularConExencion (avaluo : Nat) (uso : UsoDelVehiculo) : Nat :=
  if vehiculoExento uso then 0 else tarifaVehicular avaluo

example : impuestoVehicularConExencion (usd 45000) .bomberos = 0 := by decide
example : impuestoVehicularConExencion (usd 45000) .cualquierOtro = tarifaVehicular (usd 45000) := by
  decide

/-! ## Arts. 547 y 550: patente -/

inductive ActividadEconomica where
  | comercialIndustrialOFinanciera
  | inmobiliariaOProfesional
  | agricolaPecuariaAcuicolaOForestal
  | sinFinEconomico
  deriving Repr, DecidableEq

/-- Art. 547: deben la patente las personas "domiciliadas o con establecimiento en
la respectiva jurisdicción municipal o metropolitana, que ejerzan permanentemente
actividades comerciales, industriales, financieras, inmobiliarias y
profesionales." La Ley Orgánica de Incentivos Tributarios (Art. 5, R.O.-S. 860,
12-X-2016) interpretó el artículo: los productores agrícolas, pecuarios y
acuícolas y las plantaciones forestales no pagan la patente (I-738). -/
def obligadoALaPatente (a : ActividadEconomica) (domicilioOEstablecimiento permanente : Bool) :
    Bool :=
  domicilioOEstablecimiento && permanente &&
    match a with
    | .comercialIndustrialOFinanciera | .inmobiliariaOProfesional => true
    | .agricolaPecuariaAcuicolaOForestal | .sinFinEconomico => false

/-- Art. 550: "Estarán exentos del impuesto únicamente los artesanos calificados
como tales por la Junta Nacional de Defensa del Artesano." -/
def patenteAPagar (tarifa : Nat) (obligado artesanoCalificado : Bool) : Nat :=
  if obligado && !artesanoCalificado then tarifa else 0

example : patenteAPagar (usd 50) (obligadoALaPatente .inmobiliariaOProfesional true true) false =
    usd 50 := by decide
example : patenteAPagar (usd 50) (obligadoALaPatente .inmobiliariaOProfesional true true) true =
    0 := by decide
example : obligadoALaPatente .agricolaPecuariaAcuicolaOForestal true true = false := by decide

/-! ## Art. 558: utilidad en la venta de predios -/

/-- Art. 558: el comprador que paga el impuesto que debe el vendedor puede pedir
"le sea reintegrado el valor correspondiente. No habrá lugar al ejercicio de este
derecho si quien pagó el impuesto hubiere aceptado contractualmente esa
obligación." -/
def reintegroAlComprador (impuestoPagado : Nat) (loAceptoEnElContrato : Bool) : Nat :=
  if loAceptoEnElContrato then 0 else impuestoPagado

/-! ## Arts. 573, 587, 589 y 591: contribución de mejoras -/

/-- Art. 573: "Existe el beneficio a que se refiere el artículo anterior, cuando
una propiedad resulta colindante con una obra pública, o se encuentra comprendida
dentro del área declarada zona de beneficio o influencia por ordenanza del
respectivo concejo." -/
def beneficioPresunto (colindante enZonaDeBeneficio : Bool) : Bool :=
  colindante || enZonaDeBeneficio

inductive ContribucionFueraDelCanton where
  | seAplica
  | resuelveElConsejoDeCompetencias
  | noSeAplica
  deriving Repr, DecidableEq

/-- Art. 587: si la obra "beneficie en forma directa e indudable a propiedades
ubicadas fuera de su jurisdicción y si mediare un convenio con el gobierno
autónomo descentralizado donde se encuentran dichas propiedades, podrá aplicarse
la contribución especial de mejoras. Si no mediare dicho convenio con la
municipalidad limítrofe, el caso será sometido a resolución del Consejo Nacional
de Competencias." -/
def contribucionFueraDelCanton (beneficioDirecto convenio : Bool) : ContribucionFueraDelCanton :=
  if !beneficioDirecto then .noSeAplica
  else if convenio then .seAplica
  else .resuelveElConsejoDeCompetencias

example : contribucionFueraDelCanton true false = .resuelveElConsejoDeCompetencias := by decide

/-- Rubros que se quieren cargar al costo de una obra: los del Art. 588 y los que
excluye el Art. 589. -/
inductive RubroDelCosto where
  | reembolsableSegunArt588
  | gastoGeneralDeAdministracion
  | mantenimiento
  | depreciacion
  deriving Repr, DecidableEq

/-- Art. 589: "En ningún caso se incluirán en el costo, los gastos generales de
administración, mantenimiento y depreciación de las obras que se reembolsan
mediante esta contribución." -/
def costoParaLaContribucion (rubros : List (RubroDelCosto × Nat)) : Nat :=
  ((rubros.filter (fun r => r.1 == .reembolsableSegunArt588)).map (·.2)).sum

example : costoParaLaContribucion [(.reembolsableSegunArt588, usd 90000),
    (.mantenimiento, usd 4000), (.gastoGeneralDeAdministracion, usd 6000)] = usd 90000 := by decide

/-- Art. 591: "se incluirán todas las propiedades beneficiadas. Las exenciones
establecidas por el órgano normativo competente serán de cargo de las
municipalidades o distritos metropolitanos respectivos." Cada propiedad lleva su
cuota y si está exenta: lo que se cobra a los propietarios y lo que asume el
municipio. -/
def cobroALosPropietarios (cuotas : List (Nat × Bool)) : Nat :=
  ((cuotas.filter (fun c => !c.2)).map (·.1)).sum

def cargoDelMunicipioPorExenciones (cuotas : List (Nat × Bool)) : Nat :=
  ((cuotas.filter (·.2)).map (·.1)).sum

/-- Una exención no sube la cuota de los demás: entre propietarios y municipio se
cubre el total. -/
theorem exenciones_no_recargan (cuotas : List (Nat × Bool)) :
    cobroALosPropietarios cuotas + cargoDelMunicipioPorExenciones cuotas
      = (cuotas.map (·.1)).sum := by
  induction cuotas with
  | nil => rfl
  | cons c cs ih =>
    simp only [cobroALosPropietarios, cargoDelMunicipioPorExenciones] at *
    cases h : c.2 <;> simp [h] <;> omega

example : cargoDelMunicipioPorExenciones [(300, false), (200, true), (500, false)] = 200 := by decide

end LeyesEcuador.COOTAD
