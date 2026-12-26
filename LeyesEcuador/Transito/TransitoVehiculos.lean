import LeyesEcuador.COIP.COIPContravenciones

/-!
# Vehículos: placas, traspaso, matrícula, revisión y SPPAT (LOTTTSV, Arts. 101 a 104, 179, 196A, 206, 206A y 214Z)

Autor: Daniel Sánchez

Qué se entrega con un vehículo nuevo, cuándo hay que registrar una compraventa, cuánto duran los papeles y
cuánto crece la tasa del Servicio Público para Pago de Accidentes de Tránsito (SPPAT) que no se paga. Los
Arts. 101, 101A, 102 y 206 son el texto del R.O.-7S. 380, 30-IX-2026.
-/

namespace LeyesEcuador.Transito

open COIP (traspasoTardio)

/-! ## Arts. 101, 101A y 101.1: vehículo nuevo -/

/-- Lo que la casa comercial entrega con el vehículo. -/
structure Entrega where
  matriculado : Bool
  placas : Nat
  cascoHomologado : Bool
  deriving DecidableEq, Repr

/-- Art. 101: el vehículo se entrega "debidamente matriculado y con las placas de identificación
correspondientes".

Art. 101: con la motocicleta se entrega "un casco homologado", salvo que el comprador ya tenga uno.

Art. 101A: todo vehículo "deberá portar dos placas de identificación vehicular, colocadas en la parte
anterior y posterior del automotor". La regla no exceptúa a las motocicletas (I-2222). -/
def entregaCompleta (esMotocicleta compradorYaTieneCasco : Bool) (e : Entrega) : Bool :=
  e.matriculado && e.placas == 2 && (!esMotocicleta || compradorYaTieneCasco || e.cascoHomologado)

example : entregaCompleta true false ⟨true, 2, false⟩ = false ∧
    entregaCompleta true true ⟨true, 2, false⟩ = true ∧
    entregaCompleta false false ⟨true, 1, false⟩ = false := by decide

/-- Art. 101.1: las unidades de carga se entregan matriculadas "en un plazo no mayor a 72 horas de la
compra". Horas transcurridas. -/
def unidadDeCargaATiempo (horas : Nat) : Bool := decide (horas ≤ 72)

/-! ## Art. 102: traspaso de dominio -/

/-- Art. 102: el comprador hace el traspaso "dentro del plazo de un mes contado a partir de la fecha del
reconocimiento de firmas del contrato de compraventa". El mes se cuenta de fecha a fecha, así que tiene de
28 a 31 días según cuándo se firme (I-2223). `diasDelMes` son esos días. -/
def traspasoATiempo (diasDesdeElReconocimiento diasDelMes : Nat) : Bool :=
  decide (diasDesdeElReconocimiento ≤ diasDelMes)

/-- El COIP (Art. 392) castiga el traspaso que pasa de treinta días desde la fecha del contrato. La ley de
tránsito da un mes desde el reconocimiento de firmas. En un mes de 31 días, el último día está a tiempo
para una ley y es contravención para la otra. -/
theorem a_tiempo_y_contravencion :
    traspasoATiempo 31 31 = true ∧ traspasoTardio 31 = true := by decide

/-- En febrero pasa al revés: el día 29 ya es tarde para la ley de tránsito y no es contravención. -/
theorem tarde_sin_contravencion :
    traspasoATiempo 29 28 = false ∧ traspasoTardio 29 = false := by decide

/-- Si las firmas se reconocen más de treinta días después del contrato, la contravención del COIP ya
ocurrió antes de que empiece a correr el mes del Art. 102. -/
theorem reconocer_tarde_ya_es_contravencion (delContratoAlReconocimiento despues : Nat)
    (h : 30 < delContratoAlReconocimiento) :
    traspasoTardio (delContratoAlReconocimiento + despues) = true := by
  simp only [traspasoTardio, decide_eq_true_eq]
  omega

inductive Responsable where
  | vendedor
  | comprador
  deriving DecidableEq, Repr

/-- Art. 102: las multas contra el vendedor "producto de la omisión del proceso de traspaso de dominio por
parte del comprador luego del reconocimiento de firmas en el contrato de compraventa" se trasladan al
comprador "cuando se demuestre documentalmente este hecho." -/
def quienPagaLaMulta (posteriorAlReconocimiento traspasoOmitido demostradoConDocumentos : Bool) :
    Responsable :=
  if posteriorAlReconocimiento && traspasoOmitido && demostradoConDocumentos then .comprador else .vendedor

/-- Sin reconocimiento de firmas, el vendedor sigue pagando las multas. -/
theorem sin_firmas_paga_el_vendedor (o d : Bool) : quienPagaLaMulta false o d = .vendedor := rfl

/-! ## Arts. 104, 196A y 206: cuánto duran los papeles -/

/-- Los documentos del vehículo. -/
inductive Documento where
  | matricula
  | revisionTecnica
  | permisoDeVidriosPolarizados
  deriving DecidableEq, Repr

/-- Años de vigencia.

Art. 104: "La matrícula tendrá una duración de cinco años." La revisión técnica vehicular es "anual".

Art. 196A: el permiso de vidrios polarizados "tendrá una duración anual." -/
def aniosDeVigencia : Documento → Nat
  | .matricula => 5
  | .revisionTecnica | .permisoDeVidriosPolarizados => 1

/-- Art. 104: "Cada año se cancelará los valores respectivos asociados a la matriculación vehicular". No
pagan los "vehículos de transporte público masivo que sean administrados de forma directa por el Estado".
Pagos durante la vida de una matrícula. -/
def pagosPorMatricula (publicoMasivoDelEstado : Bool) : Nat :=
  if publicoMasivoDelEstado then 0 else aniosDeVigencia .matricula

/-- Art. 103: la matrícula se emite "previo pago de las tasas e impuestos correspondientes", y el SPPAT
"será documento habilitante antes de la matriculación y circulación de un vehículo."

Art. 206: la revisión técnica se hace a los vehículos automotores "previo a su matriculación en todo el
país". Art. 206A: para el transporte público y comercial es "un requisito previo al otorgamiento de la
matrícula respectiva." En los vehículos de transporte masivo del Estado, las condiciones técnicas del
Art. 104 la sustituyen y cuentan aquí como `revisionAprobada`.

Art. 179: quien tiene multas no matricula "si antes no ha cancelado el valor de las multas más los recargos
correspondientes o ha suscrito el correspondiente convenio de pago". -/
def puedeMatricular (tasasPagadas sppatPagado revisionAprobada debeMultas convenioDePago : Bool) : Bool :=
  tasasPagadas && sppatPagado && revisionAprobada && (!debeMultas || convenioDePago)

/-- El convenio de pago libera la matrícula sin haber pagado las multas. -/
example : puedeMatricular true true true true true = true ∧
    puedeMatricular true true true true false = false := by decide

/-- Art. 206: la revisión hecha "en cualquier parte del territorio nacional será suficiente y válida para
transitar libremente en todo el territorio ecuatoriano."

Art. 206: los GAD "no podrán imponer multas ni cobrar retroactivamente valores por este concepto a los
propietarios de los vehículos que no hayan realizado la revisión técnica vehicular dentro de su
circunscripción territorial." La prohibición protege a quien la hizo en otro lugar: el Art. 104 mantiene la
multa para quien no la hizo a tiempo (I-2230). -/
def puedeMultarPorRevision (hizoLaRevisionVigenteEnAlgunCanton : Bool) : Bool :=
  !hizoLaRevisionVigenteEnAlgunCanton

/-- Quién puede llevar vidrios polarizados que impidan ver hacia adentro. -/
inductive Solicitante where
  | autoridadOExautoridadConInformePolicial
  | condicionMedicaCertificada
  | cuerpoDiplomaticoConReciprocidad
  | transporteDeValoresAutorizado
  | otro
  deriving DecidableEq, Repr

/-- Art. 196A: se prohíben los vidrios polarizados que "impidan la visibilidad desde el exterior, a
excepción de los vehículos cuya fabricación y homologación lo permitan". Los demás necesitan permiso, y
solo cuatro grupos pueden tenerlo. -/
def puedeUsarPolarizados (deFabricaHomologado : Bool) (s : Solicitante) (diasDesdeElPermiso : Option Nat) :
    Bool :=
  deFabricaHomologado ||
    match s, diasDesdeElPermiso with
    | .otro, _ => false
    | _, none => false
    | _, some d => decide (d ≤ 365)

theorem sin_causa_no_hay_permiso (d : Option Nat) : puedeUsarPolarizados false .otro d = false := by
  cases d <;> rfl

/-! ## Tasa SPPAT -/

/-- innumerado-tras-214Z-2: el retraso en el pago de la tasa "dará lugar al cobro de un recargo del quince
por ciento de su valor, por mes o fracción del mes previsto". "Se exonera el pago de multas y recargos
adeudados al Sistema Público para Pago de Accidentes de Tránsito a los vehículos del sector público."

El recargo es simple: siempre sobre la tasa y no sobre el recargo anterior (I-2224). `mesesIniciados`
cuenta el mes empezado como entero. -/
def recargoSppat (tasa mesesIniciados : Nat) (sectorPublico : Bool) : Nat :=
  if sectorPublico then 0 else tasa * (15 * mesesIniciados) / 100

/-- Al séptimo mes de retraso el recargo ya pasa de la tasa. -/
theorem septimo_mes_duplica (tasa : Nat) : tasa ≤ recargoSppat tasa 7 false := by
  show tasa ≤ tasa * (15 * 7) / 100
  omega

example : recargoSppat (usd 40) 6 false = usd 36 ∧ recargoSppat (usd 40) 7 false = usd 42 ∧
    recargoSppat (usd 40) 7 true = 0 := by decide

/-- innumerado-tras-214Z-5: lo que el SPPAT no cubre "seguirá constituyendo responsabilidad del causante del
accidente". -/
def saldoDelCausante (perjuicios cubierto : Nat) : Nat := perjuicios - cubierto

/-- Entre el SPPAT y el causante, la víctima cobra todo el perjuicio. -/
theorem la_victima_cobra_todo (p c : Nat) (h : c ≤ p) : c + saldoDelCausante p c = p := by
  unfold saldoDelCausante
  omega

/-- innumerado-tras-214Z-7 (Art. 214.z.1): el vehículo de matrícula extranjera paga la tasa "de manera
proporcional al período de permanencia autorizado en el país". Si se queda más tiempo debe el "pago
complementario que corresponda". La tabla es de la normativa secundaria; aquí la proporción se toma sobre
una tasa anual y un año de 365 días (I-2225). -/
def tasaMatriculaExtranjera (tasaAnual diasAutorizados : Nat) : Nat := tasaAnual * diasAutorizados / 365

def pagoComplementario (tasaAnual diasIniciales diasTotales : Nat) : Nat :=
  tasaMatriculaExtranjera tasaAnual diasTotales - tasaMatriculaExtranjera tasaAnual diasIniciales

/-- Pagar en dos partes cuesta lo mismo que haber pedido todo el período desde el principio. -/
theorem prorroga_cuesta_lo_mismo (t a b : Nat) (h : a ≤ b) :
    tasaMatriculaExtranjera t a + pagoComplementario t a b = tasaMatriculaExtranjera t b := by
  have : tasaMatriculaExtranjera t a ≤ tasaMatriculaExtranjera t b :=
    Nat.div_le_div_right (Nat.mul_le_mul_left t h)
  unfold pagoComplementario
  omega

end LeyesEcuador.Transito
