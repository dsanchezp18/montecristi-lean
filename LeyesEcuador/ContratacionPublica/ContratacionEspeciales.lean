import LeyesEcuador.ContratacionPublica.ContratacionProcedimientos

/-!
# Precio fijo, ingeniería y construcción, y emergencia (LOSNCP, Arts. 54 a 60)

Autor: Daniel Sánchez

Cuándo se puede pactar un contrato integral por precio fijo, qué cambia si el contratista también hace
la ingeniería, y cuánto dura una emergencia y los contratos que se firman con ella.
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino enPlazo semanaHabil)
open CodigoCivil

/-! ## Art. 54: contrato integral por precio fijo -/

/-- Lo que la entidad debe demostrar (Art. 54, numerales 1, 2 y 4). -/
structure AnalisisDePrecioFijo where
  /-- Es más ventajoso que contratar por precios unitarios. -/
  masVentajoso : Bool
  /-- Es infraestructura y conviene un solo contratista. -/
  beneficioDeConsolidar : Bool
  /-- Hay estudios completos, definitivos y actualizados. -/
  estudiosCompletos : Bool
  /-- Resolución razonada de la máxima autoridad. -/
  resolucionRazonada : Bool
  deriving Repr, DecidableEq

/-- Art. 54: los requisitos se cumplen "de forma conjunta". Numeral 3: "Si el presupuesto referencial de
dicha contratación sobrepasa el valor que resulte de multiplicar el coeficiente" 0,000007 por "el monto
del Presupuesto Inicial del Estado del correspondiente ejercicio económico". Numeral 4: "Que la Entidad
Contratante cuente con los estudios completos, definitivos y actualizados." -/
def procedePrecioFijo (a : AnalisisDePrecioFijo)
    (presupuestoReferencial presupuestoInicialDelEstado : Centavos) : Bool :=
  a.masVentajoso && a.beneficioDeConsolidar && a.estudiosCompletos && a.resolucionRazonada &&
    sobreElCoeficiente 7 presupuestoReferencial presupuestoInicialDelEstado

/-- Con un presupuesto inicial de US$ 40 000 millones hace falta pasar de US$ 280 000. -/
example : procedePrecioFijo ⟨true, true, true, true⟩ (usd 280000) (usd 40000000000) = false ∧
    procedePrecioFijo ⟨true, true, true, true⟩ (usd 280001) (usd 40000000000) = true := by decide

/-- Una obra que admite precio fijo es demasiado grande para la preferencia a microempresas del Art.
48, si el Presupuesto General no supera al Inicial. -/
theorem precio_fijo_excluye_preferencia_micro (a : AnalisisDePrecioFijo) (pr inicial general : Centavos)
    (hp : general ≤ inicial) (h : procedePrecioFijo a pr inicial = true) :
    obraConPreferenciaMicro pr general = false := by
  simp only [procedePrecioFijo, sobreElCoeficiente, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : ¬ 1000000 * pr < 2 * general := by
    have h1 := h.2
    have h2 : 2 * general ≤ 2 * inicial := Nat.mul_le_mul_left 2 hp
    have h3 : 2 * inicial ≤ 7 * inicial := Nat.mul_le_mul_right inicial (by decide)
    exact Nat.not_lt.mpr (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_of_lt h1)))
  simp [obraConPreferenciaMicro, bajoElCoeficiente, hn]

/-! ## Arts. 54 a 57: qué puede cambiar en el contrato -/

/-- Forma del contrato de obra. -/
inductive ModalidadDeObra where
  | preciosUnitarios
  | precioFijo
  /-- Ingeniería, procura y construcción (Art. 57). -/
  | ingenieriaProcuraConstruccion
  deriving Repr, DecidableEq

/-- Causas para mover el plazo de una obra. -/
inductive CausaDeAmpliacion where
  | fuerzaMayorOCasoFortuito
  /-- Cambio en el alcance definido por la entidad y previsto en el contrato. -/
  | variacionDelAlcance
  | otra
  deriving Repr, DecidableEq

/-- Art. 54: "El plazo de ejecución no será sujeto a modificaciones salvo exclusivamente en los casos de
fuerza mayor o caso fortuito." Art. 57: en ingeniería, procura y construcción se agrega "o por
variaciones en el alcance de la ejecución." Para los precios unitarios estos artículos no dicen nada
(`none`); una adenda, en todo caso, no puede aumentar el plazo (Art. 83, ver `modificacionValida`). -/
def puedeAmpliarseElPlazo : ModalidadDeObra → CausaDeAmpliacion → Option Bool
  | .preciosUnitarios, _ => none
  | _, .fuerzaMayorOCasoFortuito => some true
  | .ingenieriaProcuraConstruccion, .variacionDelAlcance => some true
  | _, _ => some false

example : puedeAmpliarseElPlazo .precioFijo .variacionDelAlcance = some false ∧
    puedeAmpliarseElPlazo .ingenieriaProcuraConstruccion .variacionDelAlcance = some true ∧
    puedeAmpliarseElPlazo .preciosUnitarios .otra = none := by decide

/-- Art. 57: se prohíbe "cualquier otro mecanismo de variación de precios, salvo variaciones por
causales contractualmente estipuladas en el alcance de la ejecución definida por la entidad
contratante, siempre que no cambie el objeto del contrato." En el precio fijo del Art. 54 no hay
excepción: se prohíben "contratos complementarios, la inclusión de fórmulas de reajustes de precios o
cualquier otro mecanismo de variación de precios." -/
def precioPuedeVariar (m : ModalidadDeObra) (causalPactadaDeAlcance cambiaElObjeto : Bool) : Bool :=
  match m with
  | .preciosUnitarios => true
  | .precioFijo => false
  | .ingenieriaProcuraConstruccion => causalPactadaDeAlcance && !cambiaElObjeto

/-- Art. 57: se celebra con resolución razonada, si es más ventajoso, si conviene un solo contratista y
"Si el monto previsto para la contratación cumple con el monto mínimo determinado en el Reglamento
General de esta Ley." No se exigen estudios completos: los de la entidad "serán a nivel de diseños e
ingeniería básica o conceptual". El Art. 57 también remite al Art. 54, pero sus propios requisitos
reemplazan a los numerales 3 y 4 de este (I-2110). -/
def procedeIngenieriaProcuraConstruccion (masVentajoso beneficioDeConsolidar resolucionRazonada : Bool)
    (monto minimoReglamentario : Centavos) : Bool :=
  masVentajoso && beneficioDeConsolidar && resolucionRazonada && decide (minimoReglamentario ≤ monto)

/-- Art. 57: "El período mínimo entre recepción provisional y definitiva será de trece meses". -/
def recepcionDefinitivaDesde (provisional : Fecha) : Fecha := finPlazoMeses provisional 13

example : recepcionDefinitivaDesde ⟨2026, 11, 30⟩ = ⟨2027, 12, 30⟩ := by decide

/-- Art. 55: la selección va "mediante el procedimiento de licitación, sin que se puedan aplicar
procedimientos especiales o de excepción." El Art. 59 abre una puerta solo para ingeniería, procura y
construcción: en emergencia, "de manera excepcional, se podrá emplear el mecanismo de contratación
definido en el artículo 57", "con la aprobación de la máxima autoridad, sustentada en informes técnicos
respectivos." El contrato integral por precio fijo del Art. 54 no se firma por emergencia. -/
def puedeContratarsePorEmergencia (m : ModalidadDeObra) (emergencia aprobacionConInformes : Bool) :
    Bool :=
  match m with
  | .preciosUnitarios => emergencia
  | .precioFijo => false
  | .ingenieriaProcuraConstruccion => emergencia && aprobacionConInformes

/-- Art. 56: "La terminación por mutuo acuerdo de estos contratos procederá exclusivamente por causas
de fuerza mayor o caso fortuito". En los demás contratos también valen las causas imprevistas, técnicas
o económicas (Art. 107). -/
def causaAdmiteMutuoAcuerdo (m : ModalidadDeObra) (fuerzaMayor causaImprevistaTecnicaOEconomica : Bool) :
    Bool :=
  fuerzaMayor || (m == .preciosUnitarios && causaImprevistaTecnicaOEconomica)

/-! ## Arts. 58 a 60: emergencia -/

/-- Art. 58: "El plazo de duración de toda declaratoria de emergencia no podrá ser mayor a sesenta (60)
días, y en casos excepcionales podrá ampliarse bajo las circunstancias que determine el SERCOP." La Ley
no pone tope a la ampliación; aquí entra como dato (I-2111). -/
def ultimoDiaDeEmergencia (declaratoria duracion ampliacionAutorizada : Nat) : Nat :=
  declaratoria + min duracion 60 + ampliacionAutorizada

/-- Sin ampliación, ninguna declaratoria llega al día 61. -/
theorem sin_ampliacion_sesenta_dias (d n : Nat) : ultimoDiaDeEmergencia d n 0 ≤ d + 60 := by
  simp only [ultimoDiaDeEmergencia]
  omega

/-- Art. 58: la calificación de emergencia: "concreta, inmediata, imprevista, probada y objetiva". -/
structure SituacionDeEmergencia where
  concreta : Bool
  inmediata : Bool
  imprevista : Bool
  probada : Bool
  objetiva : Bool
  deriving Repr, DecidableEq

/-- Art. 58: la resolución motivada es de la máxima autoridad ("no podrá ser delegable"), se publica de
inmediato y declara "la imposibilidad de realizar procedimientos de contratación comunes". -/
def declaratoriaValida (s : SituacionDeEmergencia) (laFirmaLaMaximaAutoridad motivada publicada
    imposibleProcedimientoComun : Bool) : Bool :=
  s.concreta && s.inmediata && s.imprevista && s.probada && s.objetiva && laFirmaLaMaximaAutoridad &&
    motivada && publicada && imposibleProcedimientoComun

/-- Una resolución firmada por un delegado no declara la emergencia. -/
theorem delegado_no_declara_emergencia (s : SituacionDeEmergencia) (m p i : Bool) :
    declaratoriaValida s false m p i = false := by
  simp [declaratoriaValida]

/-- Art. 59: "Tampoco se podrá realizar contrataciones cuyo plazo de ejecución contractual se extienda
más allá del tiempo previsto para la declaratoria de emergencia". El último día de ejecución no pasa
del último día de la emergencia. -/
def contratoDentroDeLaEmergencia (inicio plazoDeEjecucion ultimoDia : Nat) : Bool :=
  decide (inicio + plazoDeEjecucion ≤ ultimoDia)

/-- Un contrato firmado el día 45 de una emergencia de 60 días tiene como mucho 15 días de plazo. -/
example : contratoDentroDeLaEmergencia 45 15 (ultimoDiaDeEmergencia 0 60 0) = true ∧
    contratoDentroDeLaEmergencia 45 16 (ultimoDiaDeEmergencia 0 60 0) = false := by decide

/-- Sin ampliación, ningún contrato de emergencia dura más de 60 días. -/
theorem contrato_de_emergencia_hasta_sesenta (d n i p : Nat) (hi : d ≤ i)
    (h : contratoDentroDeLaEmergencia i p (ultimoDiaDeEmergencia d n 0) = true) : p ≤ 60 := by
  have h1 : i + p ≤ ultimoDiaDeEmergencia d n 0 := of_decide_eq_true h
  have h2 := sin_ampliacion_sesenta_dias d n
  omega

/-- Art. 59: la entidad contrata lo que se requiera "de manera estricta para superar la situación de
emergencia", y toda contratación tiene "relación directa y objetiva con el problema o situación
suscitada." No se usa la emergencia "para realizar contrataciones que se encontraban planificadas en la
entidad, salvo que la contratación fuese estrictamente necesaria y tenga relación directa con la
situación de emergencia": lo planificado cabe con las mismas dos condiciones que lo demás. -/
def contratacionCabeEnLaEmergencia (_planificada necesaria relacionDirecta : Bool) : Bool :=
  necesaria && relacionDirecta

/-- Lo que no es necesario para superar la emergencia no se contrata, aunque no estuviera planificado y
tenga relación con ella. Lo necesario cabe aunque estuviera planificado. -/
example : contratacionCabeEnLaEmergencia false false true = false ∧
    contratacionCabeEnLaEmergencia true true true = true := by decide

/-- Art. 60: si falta una publicación, el SERCOP avisa a la Contraloría "en el término máximo de diez
(10) días contados desde la fecha de emisión del respectivo informe." -/
def avisoALaContraloriaATiempo (cal : Calendario) (informe aviso : Nat) : Bool :=
  enTermino cal 10 informe aviso

/-- El aviso del mismo día del informe está a tiempo. -/
example : avisoALaContraloriaATiempo (semanaHabil []) 0 0 = true := by decide

end LeyesEcuador.ContratacionPublica
