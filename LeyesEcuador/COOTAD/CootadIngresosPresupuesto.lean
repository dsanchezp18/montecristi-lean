import LeyesEcuador.Basico
import LeyesEcuador.COOTAD.CootadOrganizacion
import LeyesEcuador.COOTAD.PresupuestoGAD

/-!
# Ingresos, endeudamiento y manejo del presupuesto de los GAD (COOTAD, Arts. 172 a 281)

Autor: Daniel Sánchez

Quién puede organizar loterías, cómo se reparten entre regiones los impuestos
sobre vehículos, qué obras comunitarias no pagan contribución de mejoras, a qué
gastos puede ir la deuda, en qué título del presupuesto entra cada ingreso y qué
se necesita para reformarlo.
-/

namespace LeyesEcuador.COOTAD

/-! ## Art. 172: ingresos propios -/

/-- Art. 172: "Sólo los gobiernos autónomos regionales podrán organizar loterías
para generarse ingresos propios." -/
def puedeOrganizarLoterias (n : NivelDeGobierno) : Bool := decide (n = .regional)

/-- Art. 172: "Las tasas que por un concepto determinado creen los gobiernos
autónomos descentralizados, en ejercicio de sus competencias, no podrán
duplicarse en los respectivos territorios." Conceptos de las tasas vigentes en un
territorio, identificados con números. -/
def tasasSinDuplicar (conceptos : List Nat) : Bool := decide conceptos.Nodup

example : tasasSinDuplicar [1, 2, 3] = true := by decide
example : tasasSinDuplicar [1, 2, 1] = false := by decide

/-! ## Arts. 177 y 178: impuestos transferidos a las regiones -/

/-- Bienes que nombra el Art. 177 al transferir el impuesto a los consumos
especiales. -/
inductive BienConICE where
  | vehiculoMotorizado
  | aeronave (transporteComercial : Bool)
  | motoAcuaticaCuadronOYate
  | otroConsumoEspecial
  deriving Repr, DecidableEq

/-- Art. 177, literal c): "El impuesto a los consumos especiales sobre vehículos
motorizados y aviones, avionetas y helicópteros, excepto aquellas destinadas al
transporte comercial de pasajeros, carga y servicios; motos acuáticas, tricares,
cuadrones, yates y barcos de recreo." Si el ICE de un bien va a la región. -/
def iceVaALaRegion : BienConICE → Bool
  | .vehiculoMotorizado => true
  | .aeronave comercial => !comercial
  | .motoAcuaticaCuadronOYate => true
  | .otroConsumoEspecial => false

example : iceVaALaRegion (.aeronave true) = false := by decide
example : iceVaALaRegion (.aeronave false) = true := by decide

/-- Art. 178: la recaudación "será distribuida entre los gobiernos regionales en
razón del domicilio de los sujetos incididos." Cada pago lleva la región del
domicilio que se registró en la matriculación y el monto. -/
def recaudacionDeLaRegion (region : Nat) (pagos : List (Nat × Nat)) : Nat :=
  ((pagos.filter (fun p => p.1 == region)).map (·.2)).sum

/-- Lo que recibe una región más lo que va a las demás es todo lo recaudado. -/
theorem region_mas_las_demas (r : Nat) (pagos : List (Nat × Nat)) :
    recaudacionDeLaRegion r pagos
      + ((pagos.filter (fun p => !(p.1 == r))).map (·.2)).sum = (pagos.map (·.2)).sum := by
  induction pagos with
  | nil => rfl
  | cons p ps ih =>
    simp only [recaudacionDeLaRegion] at *
    cases h : (p.1 == r) <;> simp [h] <;> omega

example : recaudacionDeLaRegion 7 [(7, 120), (3, 80), (7, 50)] = 170 := by decide

/-- Art. 177: en los reclamos de devolución, la región debe restituir los fondos
"previa resolución del Servicio de Rentas Internas o sentencia judicial que así
lo determine." -/
def regionDebeRestituir (resolucionDelSRI sentenciaJudicial : Bool) : Bool :=
  resolucionDelSRI || sentenciaJudicial

/-! ## Arts. 183, 281 y 570: obras con aporte de la comunidad -/

/-- Art. 183: las provincias pueden desarrollar proyectos "con la participación
pecuniaria o aportación de trabajo de las comunidades organizadas, en cuyo caso
éstas no pagarán contribución especial de mejoras." Art. 570: en los servicios
básicos municipales con aporte de las comunidades, "éstas no pagarán contribución
de mejoras." -/
def contribucionConAporteComunitario (contribucion : Nat) (hayAporte : Bool) : Nat :=
  if hayAporte then 0 else contribucion

/-- Art. 281: la cogestión con la comunidad "estará exenta del pago de la
contribución especial por mejoras y del incremento del impuesto predial por un
tiempo acordado con la comunidad." El tiempo acordado limita las dos exenciones
(I-745). Contribución e incremento del predial que se cobran, con los meses
transcurridos y los acordados. -/
def cobroEnCogestion (contribucion incrementoPredial meses mesesAcordados : Nat) : Nat × Nat :=
  if meses < mesesAcordados then (0, 0) else (contribucion, incrementoPredial)

example : cobroEnCogestion (usd 300) (usd 40) 23 24 = (0, 0) := by decide
example : cobroEnCogestion (usd 300) (usd 40) 24 24 = (usd 300, usd 40) := by decide

/-! ## Art. 189: ingresos permanentes y no permanentes -/

/-- Art. 189, literal a): son no permanentes "los ingresos de capital que
administra el tesoro nacional, exceptuando los de financiamiento, entre los
cuales consta la cuenta de financiamiento e importación de derivados (CFID)".
La CFID va dentro del financiamiento. -/
def ingresosNoPermanentesTransferibles (ingresosDeCapital financiamientoSinCFID cfid : Nat) : Nat :=
  ingresosDeCapital - (financiamientoSinCFID + cfid)

example : ingresosNoPermanentesTransferibles 1000 300 200 = 500 := by decide

/-! ## Arts. 211 y 214: endeudamiento -/

/-- Un gasto que se quiere pagar con deuda. -/
structure GastoConDeuda where
  permanente : Bool
  priorizadoEnElPlanTerritorial : Bool
  contribuyeAlPlanNacional : Bool
  deriving Repr, DecidableEq

/-- Art. 211: los ingresos del endeudamiento "únicamente financiarán egresos no
permanentes, es decir programas y proyectos de mediano y largo plazo debidamente
priorizados en sus respectivos planes de desarrollo territorial y que contribuyan
al Plan Nacional de Desarrollo." -/
def destinosDeLaDeudaValidos (gastos : List GastoConDeuda) : Bool :=
  gastos.all (fun g => !g.permanente && g.priorizadoEnElPlanTerritorial
    && g.contribuyeAlPlanNacional)

/-- Basta un gasto permanente para que el destino de la deuda no valga. -/
theorem deuda_no_paga_gasto_permanente (gs : List GastoConDeuda) (g : GastoConDeuda)
    (hg : g ∈ gs) (hp : g.permanente = true) : destinosDeLaDeudaValidos gs = false := by
  simp only [destinosDeLaDeudaValidos, List.all_eq_false]
  exact ⟨g, hg, by simp [hp]⟩

/-- Art. 214: el gobierno central puede subrogar deuda de un GAD "únicamente en
situaciones excepcionales calificadas por el Presidente de la República y previo
dictamen favorable del Comité de Deuda y Financiamiento." Antes deben existir los
mecanismos "para la restitución de los valores al gobierno central y de contra
garantías necesarias, así como un plan de reducción de endeudamiento." -/
structure SubrogacionDeDeuda where
  calificadaPorElPresidente : Bool
  dictamenFavorableDelComite : Bool
  mecanismoDeRestitucion : Bool
  contragarantias : Bool
  planDeReduccion : Bool

def subrogacionPermitida (s : SubrogacionDeDeuda) : Bool :=
  s.calificadaPorElPresidente && s.dictamenFavorableDelComite && s.mecanismoDeRestitucion
    && s.contragarantias && s.planDeReduccion

example : subrogacionPermitida ⟨true, true, true, true, false⟩ = false := by decide

/-! ## Arts. 223 y 225 a 227: títulos y capítulos de los ingresos -/

inductive TituloDeIngreso where
  | tributario
  | noTributario
  | emprestito
  deriving Repr, DecidableEq

/-- Clases de ingreso que nombran los Arts. 225 a 227. -/
inductive ClaseDeIngreso where
  | impuesto
  | tasaDeTesoreria
  | contribucionEspecial
  | rentaPatrimonial
  | transferenciaOAporte
  | ventaDeActivos
  | ingresoVarioODonacion
  | emprestitoInterno
  | emprestitoExterno
  | tasaDeEmpresaPublica
  deriving Repr, DecidableEq

/-- Art. 223: "Título I. Ingresos tributarios; Título II. Ingresos no
tributarios; y, Título III. Empréstitos." Título y capítulo de cada clase. Art.
225: el capítulo de tasas comprende "únicamente las que recaude la tesorería",
"no incluyéndose, por consiguiente, las tasas que recauden las empresas de los
gobiernos autónomos descentralizados." Art. 226: "Capítulo I.- Rentas
patrimoniales", "Capítulo II.- Transferencias y aportes", "Capítulo III.- Venta de
activos", "Capítulo IV.- Ingresos varios". Art. 227: "Capítulo I.- Internos.
Capítulo II.- Externos." -/
def tituloYCapitulo : ClaseDeIngreso → Option (TituloDeIngreso × Nat)
  | .impuesto => some (.tributario, 1)
  | .tasaDeTesoreria => some (.tributario, 2)
  | .contribucionEspecial => some (.tributario, 3)
  | .rentaPatrimonial => some (.noTributario, 1)
  | .transferenciaOAporte => some (.noTributario, 2)
  | .ventaDeActivos => some (.noTributario, 3)
  | .ingresoVarioODonacion => some (.noTributario, 4)
  | .emprestitoInterno => some (.emprestito, 1)
  | .emprestitoExterno => some (.emprestito, 2)
  | .tasaDeEmpresaPublica => none

/-- Total de un título en una lista de ingresos. -/
def totalDelTitulo (t : TituloDeIngreso) (ingresos : List (ClaseDeIngreso × Nat)) : Nat :=
  ((ingresos.filter (fun i => (tituloYCapitulo i.1).map (·.1) == some t)).map (·.2)).sum

/-- La clasificación decide la base del Art. 249: con 500 de impuestos, 300 de
tasas, 200 de arriendos y 1 000 de empréstitos, el diez por ciento para grupos de
atención prioritaria se mide sobre 200. -/
example : totalDelTitulo .noTributario [(.impuesto, 500), (.tasaDeTesoreria, 300),
    (.rentaPatrimonial, 200), (.emprestitoInterno, 1000)] = 200 := by decide
example : asignacionPrioritariaSuficiente (totalDelTitulo .noTributario [(.impuesto, 500),
    (.tasaDeTesoreria, 300), (.rentaPatrimonial, 200), (.emprestitoInterno, 1000)]) 20 = true := by
  decide

/-! ## Arts. 238 y 241: participación en el presupuesto -/

/-- Art. 238: "El cálculo definitivo de ingresos será presentado en el mismo
plazo del artículo anterior, por el ejecutivo, en la asamblea local". Es el plazo
del Art. 237, hasta el 15 de agosto. -/
def calculoEnLaAsambleaATiempo (dia prorroga : Nat) : Bool :=
  etapaATiempo .limitesDelGasto dia prorroga

example : calculoEnLaAsambleaATiempo (diaDelAnio 8 15) 0 = true := by decide
example : calculoEnLaAsambleaATiempo (diaDelAnio 8 16) 0 = false := by decide

/-- Art. 241: la asamblea local conoce el anteproyecto "antes de su presentación
al órgano legislativo correspondiente, y emitirá mediante resolución su
conformidad con las prioridades de inversión". "La resolución de dicho organismo
se adjuntará a la documentación". La presentación al legislativo vence el 31 de
octubre (Art. 242). -/
def proyectoPresentable (dia prorroga : Nat) (resolucionDeLaAsamblea adjunta : Bool) : Bool :=
  etapaATiempo .proyectoDefinitivo dia prorroga && resolucionDeLaAsamblea && adjunta

example : proyectoPresentable (diaDelAnio 10 31) 0 true true = true := by decide
example : proyectoPresentable (diaDelAnio 10 20) 0 false false = false := by decide

/-! ## Arts. 253, 254 y 264: fondos de terceros y ejercicios anteriores -/

/-- Art. 253: "Los fondos de terceros no podrán servir para cubrir egresos que no
sean los que correspondan a las entregas que deben hacerse a sus propios
beneficiarios." Cada egreso dice si fue al beneficiario y su monto; el total
desviado es por lo que responden los funcionarios. -/
def fondosDeTercerosDesviados (egresos : List (Bool × Nat)) : Nat :=
  ((egresos.filter (fun e => !e.1)).map (·.2)).sum

example : fondosDeTercerosDesviados [(true, 900), (false, 100), (false, 50)] = 150 := by decide

/-- Art. 253: responden los funcionarios que autoricen "y el tesorero que lo
hiciere, con o sin orden". -/
def respondeElTesorero (hizoElEgreso _tuvoOrden : Bool) : Bool := hizoElEgreso

theorem la_orden_no_excusa_al_tesorero (hizo o o' : Bool) :
    respondeElTesorero hizo o = respondeElTesorero hizo o' := rfl

inductive PartidaDeCargo where
  | delEjercicio
  | deudasDeEjerciciosAnteriores
  deriving Repr, DecidableEq

/-- Art. 264: las obligaciones por bienes o servicios "legalmente recibidos antes
del cierre del ejercicio financiero conservarán su validez en el próximo año
presupuestario, debiendo imputarse a la partida de deudas pendientes de ejercicios
anteriores, del nuevo presupuesto." -/
def partidaDeCargo (anioDeRecepcion anioEnCurso : Nat) : PartidaDeCargo :=
  if anioDeRecepcion < anioEnCurso then .deudasDeEjerciciosAnteriores else .delEjercicio

/-- Art. 254: "No se podrá efectuar ningún egreso sino con cargo al presupuesto
del ejercicio vigente." -/
def egresoPermitido (obligadoALaRegla anioDePosesion : Bool)
    (anioDelPresupuesto anioEnCurso : Nat) : Bool :=
  presupuestoRige obligadoALaRegla anioDePosesion anioDelPresupuesto anioEnCurso

/-- Lo recibido el año pasado no se paga con el presupuesto del año pasado, sino
con la partida de deudas del nuevo. Vale fuera de los casos en que el presupuesto
anterior sigue rigiendo (`presupuestoRige`). -/
theorem deuda_vieja_presupuesto_nuevo (a : Nat) :
    egresoPermitido false false a (a + 1) = false ∧
      partidaDeCargo a (a + 1) = .deudasDeEjerciciosAnteriores := by
  simp [egresoPermitido, presupuestoRige, partidaDeCargo]

/-! ## Arts. 255, 258, 261 y 271: reformas -/

inductive CambioDelPresupuesto where
  | traspaso
  | suplemento
  | reduccionDeCredito
  | otro
  deriving Repr, DecidableEq

/-- Art. 255: aprobado el presupuesto, "sólo podrá ser reformado por alguno de
los siguientes medios: traspasos, suplementos y reducciones de créditos." -/
def medioDeReformaAdmitido (c : CambioDelPresupuesto) : Bool := decide (c ≠ .otro)

/-- Art. 258: el ejecutivo "deberá informar al legislativo correspondiente, en la
sesión más próxima, acerca de los traspasos que hubiere autorizado." Número de la
sesión en que informa, contada desde el traspaso. -/
def informeDeTraspasoATiempo (sesionDesdeElTraspaso : Nat) : Bool := sesionDesdeElTraspaso = 1

/-- Art. 261: si "los ingresos efectivos tienden a ser inferiores a las
cantidades asignadas en el presupuesto", el legislativo, "a petición del
ejecutivo, y previo informe de la persona responsable de la unidad financiera,
resolverá la reducción de las partidas de egresos". -/
def reduccionDeCreditoProcede (ingresosEsperados ingresosPresupuestados : Nat)
    (peticionDelEjecutivo informeFinanciero : Bool) : Bool :=
  decide (ingresosEsperados < ingresosPresupuestados) && peticionDelEjecutivo && informeFinanciero

/-- Art. 261: la reducción busca "mantener el equilibrio presupuestario." Lo que
falta para cubrir los gastos con los ingresos esperados. -/
def reduccionParaElEquilibrio (gastos ingresosEsperados : Nat) : Nat := gastos - ingresosEsperados

/-- Con esa reducción los gastos vuelven a caber en los ingresos (Art. 243). -/
theorem reduccion_equilibra (g i : Nat) :
    proyectoEquilibrado (g - reduccionParaElEquilibrio g i) i 0 = true := by
  simp only [proyectoEquilibrado, reduccionParaElEquilibrio]
  apply decide_eq_true
  omega

example : reduccionDeCreditoProcede 900 1000 true true = true := by decide
example : reduccionDeCreditoProcede 900 1000 false true = false := by decide

/-- Art. 271: en las empresas de los GAD, es "facultad del gerente de la empresa
autorizar los traspasos, suplementos y reducciones de créditos de las partidas de
un mismo programa." Entre programas distintos "requerirán, además, del informe
favorable del directorio de la empresa." -/
def reformaEnEmpresaAutorizada (gerenteAutoriza mismoPrograma informeDelDirectorio : Bool) : Bool :=
  gerenteAutoriza && (mismoPrograma || informeDelDirectorio)

example : reformaEnEmpresaAutorizada true false false = false := by decide

/-! ## Art. 272: excedentes de las empresas -/

/-- Art. 272: "Los excedentes correspondientes a los gobiernos autónomos
descentralizados que no fueren invertidos ni reinvertidos, se considerarán
recursos propios que se integrarán directamente al presupuesto del gobierno
autónomo descentralizado correspondiente." -/
def excedenteAlPresupuesto (excedenteDelGAD invertidoOReinvertido : Nat) : Nat :=
  excedenteDelGAD - invertidoOReinvertido

example : excedenteAlPresupuesto (usd 80000) (usd 50000) = usd 30000 := by decide

end LeyesEcuador.COOTAD
