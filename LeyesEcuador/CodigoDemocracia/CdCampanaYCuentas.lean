import LeyesEcuador.CodigoDemocracia.CdFinanciamientoYContencioso
import LeyesEcuador.CodigoDemocracia.SufragioYPosesion

/-!
# Publicidad en campaña, aportes, contabilidad y patrimonio de las organizaciones (Código de la Democracia)

Autor: Daniel Sánchez

Reglas de los Arts. 203 a 205, 207, 208, 211.1, 213, 214, 216, 217, 220, 353,
356, 359, 362, 363.1, 364 y 378.1.

Los plazos se reciben ya contados en días desde el hecho que los abre (I-1006).
Los montos van en centavos.
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Arts. 203 a 205, 207 y 208: publicidad y propaganda -/

/-- Motivo de una publicidad de una institución del Estado. Si un tema es "de
naturaleza similar" a los del numeral 3 del Art. 203 lo decide la autoridad: el
modelo recibe el motivo ya clasificado (I-1023). -/
inductive MotivoPublicidadEstatal where
  | cierreOHabilitacionDeVias
  | emergencia
  | importanciaNacional
  | otro
  deriving Repr, DecidableEq

/-- Art. 203: "Durante la campaña electoral se prohíbe la publicidad o propaganda
de las instituciones del Estado, en todos los niveles de Gobierno, salvo las
excepciones": informar "sobre cierres o habilitación de vías u obras alternas",
"situaciones de emergencia" y "temas de importancia nacional". -/
def publicidadEstatalPermitida (enCampana : Bool) (m : MotivoPublicidadEstatal) : Bool :=
  !enCampana || m != .otro

/-- Fuera de las excepciones rige la prohibición del Art. 115 de la
Constitución. -/
theorem publicidad_estatal_como_art115 :
    publicidadEstatalPermitida true .otro = usoEstatalEnCampaniaPermitido := rfl

/-- Art. 203: "se prohíbe durante la campaña electoral la contratación y difusión
de propaganda y publicidad por parte de sujetos de derecho privado referente al
proceso electoral". -/
def privadoPuedeContratarPropaganda (enCampana sobreElProceso : Bool) : Bool :=
  !(enCampana && sobreElProceso)

/-- Lo que un sujeto político entrega a la ciudadanía. -/
inductive EntregaDeCampana where
  | donacion
  | dadivaORegalo
  | articuloPromocionalReglamentado
  deriving Repr, DecidableEq

/-- Art. 204: los sujetos políticos "no podrán entregar donaciones, dádivas o
regalos a las ciudadanas y ciudadanos, a excepción de los artículos
promocionales reglamentados." -/
def entregaPermitida (e : EntregaDeCampana) : Bool := e == .articuloPromocionalReglamentado

/-- Momento respecto de la convocatoria y la campaña. -/
inductive EtapaElectoral where
  | antesDeLaConvocatoria
  | convocadaSinCampana
  | campana
  deriving Repr, DecidableEq

/-- Art. 205: "A partir de la convocatoria a elecciones se prohíbe cualquier tipo
de publicidad con fines electorales con excepción de las dispuestas por el
Consejo Nacional Electoral." -/
def publicidadElectoralPermitida (e : EtapaElectoral) (dispuestaPorElCNE : Bool) : Bool :=
  e == .antesDeLaConvocatoria || dispuestaPorElCNE

/-- Art. 208: "Desde la convocatoria a elecciones hasta el inicio de la campaña
electoral", las organizaciones pueden difundir sus principios y programas
"siempre que no implique para este efecto, la contratación en prensa escrita,
radio, televisión, medios digitales y vallas publicitarias." -/
def difusionPropiaPermitida (e : EtapaElectoral) (contrataMedios : Bool) : Bool :=
  e == .convocadaSinCampana && !contrataMedios

/-- Entre la convocatoria y la campaña una organización puede difundir su
programa sin contratar medios, aunque la publicidad electoral ya esté
prohibida. -/
example : publicidadElectoralPermitida .convocadaSinCampana false = false ∧
    difusionPropiaPermitida .convocadaSinCampana false = true ∧
    difusionPropiaPermitida .convocadaSinCampana true = false := by decide

/-- Art. 207: "Cuarenta y ocho horas antes del día de los comicios y hasta las
17h00 del día del sufragio" se prohíbe la publicidad electoral y los actos de
campaña. `hora` se cuenta desde la medianoche que abre el día de las elecciones;
las anteriores son negativas, como en el Art. 123. -/
def silencioElectoral (hora : Int) : Bool := -48 ≤ hora && hora < 17

/-- El silencio empieza doce horas antes que la prohibición de alcohol. -/
theorem silencio_empieza_antes :
    silencioElectoral (-48) = true ∧ prohibidoAlcohol (-48) = false ∧
      prohibidoAlcohol (-36) = true := by decide

/-- Al cierre de la votación en el país ya terminó el silencio, y sigue
prohibido el alcohol. -/
example : silencioElectoral 17 = false ∧ prohibidoAlcohol 17 = true := by decide

/-- Art. 207: lo contratado por las entidades públicas para informar "no podrá
exceder al promedio mensual del último año anterior a la convocatoria a
elecciones." Se compara el gasto de cada mes con la doceava parte del gasto del
año anterior, sin redondeo (I-1024). -/
def gastoMensualEstatalValido (gastoDelMes gastoUltimoAnio : Centavos) : Bool :=
  gastoDelMes * 12 ≤ gastoUltimoAnio

example : gastoMensualEstatalValido (usd 100000) (usd 1200000) = true ∧
    gastoMensualEstatalValido (usd 100000 + 1) (usd 1200000) = false := by decide

/-! ## Arts. 211.1 y 213: información al Consejo Nacional Electoral -/

/-- Art. 211.1: la información de ingresos y gastos "deberá reportarse en lapsos
continuos de máximo quince días al Consejo Nacional Electoral". `lapsos` son los
días entre un reporte y el siguiente. -/
def reportesAlDia (lapsos : List Nat) : Bool := lapsos.all (· ≤ 15)

theorem lapsos_suman_a_lo_mas (l : List Nat) (h : reportesAlDia l = true) :
    l.sum ≤ 15 * l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [reportesAlDia, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := ih h.2
    simp only [List.sum_cons, List.length_cons]
    omega

/-- Una campaña de 45 días (Art. 202) necesita al menos tres reportes. -/
theorem tres_reportes_por_campana (l : List Nat) (h : reportesAlDia l = true)
    (hs : l.sum = 45) : 3 ≤ l.length := by
  have := lapsos_suman_a_lo_mas l h
  omega

/-- Art. 213: la información que piden los órganos electorales se suministra "en
el plazo de ocho días de notificado el pedido", y no se niega "argumentando
sigilo o reserva bancaria". -/
def informacionEntregadaATiempo (dias : Nat) : Bool := dias ≤ 8

/-! ## Arts. 214, 216, 217, 220 y 353: responsables y aportes -/

/-- A quién se inscribe ante el Consejo para una campaña. -/
inductive ResponsableDeCampana where
  | manejoEconomico
  | contador
  | procuradorComun
  | jefeDeCampana
  deriving Repr, DecidableEq

/-- Art. 214: se inscribe "al responsable del manejo económico, al contador, al
representante o procurador común en caso de alianzas y al jefe de campaña." "No
será obligatoria la inscripción de jefe de campaña en elecciones a concejales
municipales y miembros de juntas parroquiales." -/
def inscripcionObligatoria (enAlianza concejaliaOJuntaParroquial : Bool) :
    List ResponsableDeCampana :=
  [.manejoEconomico, .contador] ++ (if enAlianza then [.procuradorComun] else [])
    ++ (if concejaliaOJuntaParroquial then [] else [.jefeDeCampana])

example : inscripcionObligatoria false true = [.manejoEconomico, .contador] := by decide
example : (inscripcionObligatoria true false).length = 4 := by decide

/-- El manejo económico tiene siempre un responsable inscrito. -/
theorem siempre_hay_responsable_economico (a c : Bool) :
    (inscripcionObligatoria a c).contains .manejoEconomico = true := by
  cases a <;> cases c <;> decide

/-- Art. 216, numeral 2: pueden aportar "personas naturales de nacionalidad
ecuatoriana, sea que residan en el país o en el extranjero" y "las personas
naturales extranjeras residentes en el Ecuador". Las jurídicas privadas no
aportan a campañas (Art. 219). -/
def puedeAportarACampana (personaNatural ecuatoriana resideEnElEcuador : Bool) : Bool :=
  personaNatural && (ecuatoriana || resideEnElEcuador)

example : puedeAportarACampana true false false = false := by decide

/-- Una persona jurídica no aporta según ninguno de los dos artículos. -/
theorem juridica_no_aporta (e r : Bool) :
    puedeAportarACampana false e r = false ∧
      aporteDeCampanaProhibido ⟨false, false, false, true, false⟩ = true :=
  ⟨rfl, rfl⟩

/-- Cómo se recibió un aporte de campaña. -/
structure RecepcionDelAporte where
  porTransferencia : Bool
  formularioSuscrito : Bool
  nominativo : Bool
  comprobante : Bool
  deriving Repr, DecidableEq

/-- Art. 217: "Serán nulos los aportes en especie, contribuciones o donaciones si
no tuvieren el correspondiente comprobante." -/
def aporteNulo (a : RecepcionDelAporte) : Bool := !a.comprobante

/-- Art. 220: "Cuando los aportes no sean mediante transferencia bancaria, los
aportantes deberán suscribir los formularios de aportación generados para el
efecto. En todo caso, las aportaciones serán nominativas." -/
def aporteBienRegistrado (a : RecepcionDelAporte) : Bool :=
  !aporteNulo a && a.nominativo && (a.porTransferencia || a.formularioSuscrito)

/-- Un aporte en efectivo sin formulario no queda bien registrado aunque tenga
comprobante. -/
example : aporteBienRegistrado ⟨false, false, true, true⟩ = false := by decide

/-- Art. 353: las organizaciones reciben aportes en dinero "únicamente a través
del Sistema Financiero Nacional, la que se realizará en la cuenta bancaria única
registrada en el Consejo Nacional Electoral, para lo cual los aportantes llenarán
el formulario en línea". -/
def aporteEnDineroValido (porSistemaFinanciero enLaCuentaUnica formularioEnLinea : Bool) :
    Bool :=
  porSistemaFinanciero && enLaCuentaUnica && formularioEnLinea

/-! ## Art. 356: entrega del Fondo Partidario Permanente -/

/-- Art. 356: el fondo se entrega a las organizaciones con derecho "solo si
previamente han presentado la documentación contable correspondiente al último
ejercicio económico y no tuvieren obligaciones pendientes con el Estado." -/
def seEntregaElFondo (tieneDerecho documentacionPresentada debeAlEstado : Bool) : Bool :=
  tieneDerecho && documentacionPresentada && !debeAlEstado

/-- Una mora de un año con el Servicio de Rentas Internas no llega a los dos años
del Art. 374, pero ya detiene la entrega del fondo por el Art. 356. -/
theorem mora_corta_detiene_el_fondo :
    bloqueadoPorMoraSRI 12 = false ∧ seEntregaElFondo true true true = false := by decide

/-! ## Art. 359: contribuciones ordinarias -/

/-- Art. 359: "No podrán existir contribuciones anónimas" y nadie puede aportar en
un año "con un monto superior al valor de 200 canastas básicas familiares", "o
que suponga más del diez por ciento del presupuesto anual de la organización
política respectiva." Rigen los dos topes. `canasta` es el valor que fija el INEC
para diciembre del año anterior. -/
def contribucionAnualValida (monto canasta presupuestoAnual : Centavos) (anonima : Bool) : Bool :=
  !anonima && monto ≤ 200 * canasta && monto * 10 ≤ presupuestoAnual

/-- Con una canasta de US$ 800 (cifra de ejemplo) el primer tope es US$ 160.000,
pero con un presupuesto de US$ 500.000 manda el segundo: US$ 50.000. -/
example : contribucionAnualValida (usd 50000) (usd 800) (usd 500000) false = true ∧
    contribucionAnualValida (usd 50000 + 1) (usd 800) (usd 500000) false = false ∧
    contribucionAnualValida (usd 160000 + 1) (usd 800) (usd 9000000) false = false := by decide

/-- Hacen falta al menos diez aportantes para cubrir todo el presupuesto. -/
theorem diez_aportantes (montos : List Nat) (c p : Nat)
    (h : ∀ m ∈ montos, contribucionAnualValida m c p false = true) :
    montos.sum * 10 ≤ montos.length * p := by
  induction montos with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    simp only [contribucionAnualValida, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hs := ih fun m hm => h m (by simp [hm])
    have h2 : a * 10 ≤ p := ha.2
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-! ## Arts. 362 y 363.1: libros, auditorías y retención -/

/-- Art. 362: "Los libros y documentos de respaldo de todas las transacciones
serán conservados durante siete años después de realizadas las mismas." Art.
363.1: los mismos libros, "durante siete años desde su expedición." -/
def aniosConservacionLibros : Nat := 7

/-- El Art. 229 pide conservar los registros de campaña cinco años después de su
juzgamiento. Un documento de campaña se guarda hasta que venzan los dos plazos
(I-1025). Años calendario. -/
def guardarHasta (anioDelDocumento anioDelJuzgamiento : Nat) : Nat :=
  max (anioDelDocumento + aniosConservacionLibros)
    (anioDelJuzgamiento + aniosConservacionRegistros)

/-- Si el juzgamiento tarda hasta dos años, mandan los siete años. -/
theorem juzgamiento_pronto_siete_anios (d j : Nat) (h : j ≤ d + 2) : guardarHasta d j = d + 7 := by
  simp only [guardarHasta, aniosConservacionLibros, aniosConservacionRegistros]
  omega

example : guardarHasta 2023 2027 = 2032 := by decide

/-- Art. 363.1: los registros contables se someten "a auditorías cada tres años",
"debiéndose alternar la designación de auditores, sin poder ejercer la función de
manera consecutiva." `auditores` va en orden de auditoría. -/
def auditoresAlternados : List Nat → Bool
  | a :: b :: r => a != b && auditoresAlternados (b :: r)
  | _ => true

def auditoriaPendiente (aniosDesdeLaUltima : Nat) : Bool := 3 ≤ aniosDesdeLaUltima

example : auditoresAlternados [1, 2, 1] = true ∧ auditoresAlternados [1, 2, 2] = false := by decide

/-- Art. 363.1: "En caso de no justificar la totalidad de los fondos públicos
asignados, el Consejo Nacional Electoral retendrá el valor no justificado del
Fondo Partidario Permanente correspondiente al siguiente ejercicio anual hasta su
justificación." -/
def retencionDelFondo (asignado justificado : Centavos) : Centavos := asignado - justificado

theorem todo_justificado_sin_retencion (a : Centavos) : retencionDelFondo a a = 0 := Nat.sub_self a

/-! ## Arts. 364 y 378.1: impuestos y devolución -/

/-- Art. 364: los bienes raíces de las organizaciones no pagan impuestos
"únicamente cuando estos estén dedicados para fines políticos de la
organización." -/
def impuestoPredialDebido (impuesto : Centavos) (paraFinesPoliticos : Bool) : Centavos :=
  if paraFinesPoliticos then 0 else impuesto

/-- Art. 364: las alianzas "con una duración no menor a dos procesos electorales
continuos, tendrán una rebaja del 50% por ciento en el pago del impuesto a la
renta." -/
def rentaDeLaAlianza (impuesto : Centavos) (procesosContinuos : Nat) : Centavos :=
  if 2 ≤ procesosContinuos then impuesto - porcentaje 50 impuesto else impuesto

example : rentaDeLaAlianza (usd 1000) 2 = usd 500 ∧ rentaDeLaAlianza (usd 1000) 1 = usd 1000 := by
  decide

/-- Art. 378.1: la organización legalizada con fraude pierde esa condición y
devuelve "el cien por ciento de los valores que le fueron entregados como fondo
partidario, más los correspondientes intereses de ley." -/
def devolucionPorFraude (fondosRecibidos : List Centavos) (intereses : Centavos) : Centavos :=
  fondosRecibidos.sum + intereses

example : devolucionPorFraude [usd 1000, usd 500] (usd 30) = usd 1530 := by decide

end LeyesEcuador.CodigoDemocracia
