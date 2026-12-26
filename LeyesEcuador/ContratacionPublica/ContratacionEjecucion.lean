import LeyesEcuador.ContratacionPublica.ContratacionEspeciales

/-!
# Ejecución, multas, subcontratación, recepción y reajuste (LOSNCP, Arts. 81 a 83, 90 a 93 y 95 a 98)

Autor: Daniel Sánchez

Qué pasa entre la firma y la entrega: respuestas de la entidad, multas por retardo, cambios al contrato,
cuánto se puede subcontratar, cuándo hay recepción y cuándo se reajusta el precio.
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino enPlazo semanaHabil)

/-! ## Art. 81: respuesta a los pedidos -/

/-- Art. 81: la entidad se pronuncia por escrito "en el término máximo fijado en cada contrato, que no
excederá el término de diez (10) días, contados desde la fecha de recepción de la petición." Un contrato
que fije más de diez días se lee como si dijera diez. -/
def respuestaATiempo (cal : Calendario) (terminoPactado recepcion respuesta : Nat) : Bool :=
  enTermino cal (min terminoPactado 10) recepcion respuesta

/-- Pactar treinta días no alarga el término. -/
theorem pacto_mas_largo_no_sirve (cal : Calendario) (n r a : Nat) (h : 10 ≤ n) :
    respuestaATiempo cal n r a = enTermino cal 10 r a := by
  simp only [respuestaATiempo, Nat.min_eq_right h]

/-- Responder el mismo día en que llega la petición es responder a tiempo. -/
example : respuestaATiempo (semanaHabil []) 10 0 0 = true := by decide

/-- Art. 81: si los servidores que intervienen en el pago no concuerdan, "primará la postura del
administrador del contrato." -/
def posturaQuePrima (administrador _otroServidor : Bool) : Bool := administrador

/-! ## Art. 82: multas -/

/-- Coeficiente de multa pactado, en tanto por mil diario, y tope pactado en tanto por ciento del
contrato. La Ley no fija ninguno de los dos: los deja al Reglamento, a los pliegos y al contrato
(I-2116). -/
structure ClausulaDeMultas where
  porMilDiario : Nat
  topePorcentual : Option Nat
  deriving Repr, DecidableEq

/-- Art. 82, numeral 4: las multas "se impondrán por cada día de retardo y se calcularán sobre la valoración
de la obligación incumplida". La base es la obligación incumplida, no el contrato entero; el tope sí va
"en razón del monto del contrato". -/
def multaPorRetardo (c : ClausulaDeMultas) (obligacionIncumplida montoDelContrato : Centavos)
    (diasDeRetardo : Nat) : Centavos :=
  let acumulada := obligacionIncumplida * c.porMilDiario * diasDeRetardo / 1000
  match c.topePorcentual with
  | none => acumulada
  | some t => min acumulada (porcentaje t montoDelContrato)

/-- Uno por mil diario sobre un entregable de US$ 20 000 en un contrato de US$ 500 000: diez días de
retardo son US$ 200, no US$ 5 000. -/
example : multaPorRetardo ⟨1, none⟩ (usd 20000) (usd 500000) 10 = usd 200 := by decide

/-- Lo ya cumplido no genera multa. -/
theorem sin_obligacion_incumplida_no_hay_multa (c : ClausulaDeMultas) (m d : Nat) :
    multaPorRetardo c 0 m d = 0 := by
  unfold multaPorRetardo
  cases c.topePorcentual <;> simp

/-- Con tope pactado, la multa nunca lo pasa. -/
theorem multa_respeta_el_tope (n t : Nat) (o m d : Nat) :
    multaPorRetardo ⟨n, some t⟩ o m d ≤ porcentaje t m := Nat.min_le_right _ _

/-- Art. 82: imponer la multa "de manera paralela a la terminación unilateral del contrato o posterior a
ella acarrea su ilegalidad". `terminacion` es el día en que empezó la terminación unilateral, si empezó. -/
def multaImpuestaATiempo (imposicion : Nat) (terminacion : Option Nat) : Bool :=
  match terminacion with
  | none => true
  | some t => decide (imposicion < t)

example : multaImpuestaATiempo 30 (some 30) = false ∧ multaImpuestaATiempo 29 (some 30) = true := by
  decide

/-- Art. 82, numeral 6: con pagos retardados sin justificación "no se podrá exigir el cumplimiento o avance
de la ejecución del contrato", y la demora es de la entidad. -/
def demoraImputableAlContratista (hayRetardo entidadRetardaPagosSinJustificacion : Bool) : Bool :=
  hayRetardo && !entidadRetardaPagosSinJustificacion

/-! ## Art. 83: contratos modificatorios y adendas -/

/-- Lo que cambia una modificación. -/
structure Modificacion where
  /-- Lo único que hace es corregir un error manifiesto de hecho, transcripción o cálculo, de buena fe. -/
  soloCorrigeErrorManifiesto : Bool
  /-- Hay causa imprevista o técnica motivada y la ejecución se ha dificultado. -/
  causaMotivadaYEjecucionDificultada : Bool
  mutuoAcuerdo : Bool
  alteraObjetoOAlcance : Bool
  aumentaElPrecio : Bool
  aumentaElPlazo : Bool
  subsanaNulidad : Bool
  deriving Repr, DecidableEq

/-- Art. 83: el contrato modificatorio corrige "errores manifiestos de hecho, de transcripción o de
cálculo que se hubieren producido de buena fe". Para lo demás hay adendas, que "no podrán alterar en
ningún momento el objeto y alcance de contratación, aumentar el precio o el plazo, ni tampoco podrán
subsanar vicios de nulidad." Unos y otras piden acuerdo: "En todo caso serán de mutuo acuerdo". El
instrumento que corrige un error y además cambia otra cosa se juzga como adenda. -/
def modificacionValida (m : Modificacion) : Bool :=
  m.mutuoAcuerdo && (m.soloCorrigeErrorManifiesto ||
    (m.causaMotivadaYEjecucionDificultada && !m.alteraObjetoOAlcance && !m.aumentaElPrecio &&
      !m.aumentaElPlazo && !m.subsanaNulidad))

/-- Corregir un error basta si las partes están de acuerdo; no, si una se opone. -/
example : modificacionValida ⟨true, false, true, false, false, false, false⟩ = true ∧
    modificacionValida ⟨true, false, false, false, false, false, false⟩ = false := by decide

/-- Una adenda no sube el precio aunque las dos partes estén de acuerdo: para eso están los contratos
complementarios. -/
theorem adenda_no_sube_el_precio (m : Modificacion) (he : m.soloCorrigeErrorManifiesto = false)
    (hp : m.aumentaElPrecio = true) : modificacionValida m = false := by
  simp [modificacionValida, he, hp]

/-! ## Arts. 90 y 91: cesión y subcontratación -/

/-- Art. 90: "El contratista está prohibido de ceder los derechos y obligaciones emanados del
contrato." -/
def puedeCederElContrato : Bool := false

/-- Art. 91: las subcontrataciones no se hacen "con personas inhabilitadas para contratar de acuerdo con
esta Ley, ni podrán superar el treinta (30%) por ciento del monto del contrato reajustado." El
subcontratista está registrado en el RUP. Comprar materia prima, materiales o insumos no es
subcontratar. En consultoría, solo las actividades que consten en los pliegos y en la oferta. -/
def subcontratacionValida (contratoReajustado : Centavos) (subcontratos : List Centavos)
    (todosEnElRUPyHabiles esConsultoria constaEnPliegosYOferta : Bool) : Bool :=
  decide (100 * subcontratos.sum ≤ 30 * contratoReajustado) && todosEnElRUPyHabiles &&
    (!esConsultoria || constaEnPliegosYOferta)

/-- El tope se mide sobre el contrato reajustado: el mismo subcontrato puede caber después del reajuste. -/
example : subcontratacionValida (usd 100000) [usd 20000, usd 11000] true false false = false ∧
    subcontratacionValida (usd 104000) [usd 20000, usd 11000] true false false = true := by decide

/-! ## Art. 92: administrador y fiscalizador -/

/-- Art. 92: todo contrato u orden de compra tiene administrador. "Exclusivamente en los contratos de obras, la
entidad contratante designará de manera expresa un fiscalizador o equipo de fiscalización". -/
def designacionesCompletas (objeto : Objeto) (administrador fiscalizador : Bool) : Bool :=
  administrador && (objeto != .obra || fiscalizador)

example : designacionesCompletas .obra true false = false ∧
    designacionesCompletas .bienOServicio true false = true := by decide

/-! ## Art. 93: recepción -/

/-- Art. 93: bienes, servicios y consultoría tienen "una sola recepción", con efectos de definitiva. En
obras y en contratos integrales por precio fijo "existirán una recepción provisional y una definitiva." -/
def numeroDeRecepciones (objeto : Objeto) (integralPorPrecioFijo : Bool) : Nat :=
  if objeto = .obra ∨ integralPorPrecioFijo = true then 2 else 1

/-- Art. 93: si el contratista no firma el acta "en el término de diez días, contado desde el requerimiento
formal de la entidad contratante", o se niega expresamente, la entidad declara la recepción presunta. -/
def recepcionPresuntaAFavorDeLaEntidad (cal : Calendario) (requerimiento hoy : Nat)
    (firmo seNegoExpresamente : Bool) : Bool :=
  !firmo && (seNegoExpresamente || (decide (requerimiento < hoy) && !enTermino cal 10 requerimiento hoy))

example : recepcionPresuntaAFavorDeLaEntidad (semanaHabil []) 0 14 false false = false ∧
    recepcionPresuntaAFavorDeLaEntidad (semanaHabil []) 0 15 false false = true := by decide

/-- Art. 93: a favor del contratista, si la entidad "no formulare ningún pronunciamiento ni iniciare la
recepción dentro de los períodos determinados en el Reglamento de esta Ley, se considerará que tal
recepción se ha efectuado de pleno derecho". Los períodos son del Reglamento y entran como dato. -/
def recepcionDePlenoDerecho (solicitada entidadRespondio vencioElPeriodoReglamentario : Bool) : Bool :=
  solicitada && !entidadRespondio && vencioElPeriodoReglamentario

/-! ## Art. 95: extinción -/

/-- Art. 95: "solo con el pago efectivo de los valores liquidados se extinguen absolutamente las obligaciones
derivadas del contrato administrativo". Ni la recepción ni la liquidación bastan. -/
def obligacionesExtinguidas (liquidado pagado : Centavos) (hayLiquidacion : Bool) : Bool :=
  hayLiquidacion && decide (liquidado ≤ pagado)

example : obligacionesExtinguidas (usd 100) (usd 99) true = false ∧
    obligacionesExtinguidas (usd 100) (usd 100) true = true := by decide

/-! ## Arts. 96 a 98: reajuste -/

/-- Datos del contrato que decide si hay reajuste. -/
structure DatosDeReajuste where
  /-- La forma de pago es el sistema de precios unitarios. -/
  preciosUnitarios : Bool
  consultoria : Bool
  /-- Modalidad de la obra. Si no es obra, `.preciosUnitarios`: las otras dos solo existen en obras. -/
  modalidad : ModalidadDeObra
  /-- Plazo de ejecución en días. -/
  plazo : Nat
  dentroDelEjercicioFiscal : Bool
  deriving Repr, DecidableEq

/-- Art. 97: el reajuste está prohibido sin precios unitarios, en precio fijo, en ingeniería, procura y
construcción, y "cuando el plazo de ejecución contractual sea inferior a sesenta días, siempre y cuando la
ejecución contractual se la realice dentro del ejercicio fiscal." Art. 96: "Serán también reajustables los
contratos de consultoría que se suscribieran bajo cualquier modalidad", aunque no sean de precios unitarios
(I-2117). -/
def cabeReajuste (d : DatosDeReajuste) : Bool :=
  (d.preciosUnitarios || d.consultoria) && d.modalidad == .preciosUnitarios &&
    !(decide (d.plazo < 60) && d.dentroDelEjercicioFiscal)

/-- Un contrato de 45 días no se reajusta si termina en el mismo año fiscal, y sí si cruza al siguiente. -/
example : cabeReajuste ⟨true, false, .preciosUnitarios, 45, true⟩ = false ∧
    cabeReajuste ⟨true, false, .preciosUnitarios, 45, false⟩ = true ∧
    cabeReajuste ⟨true, false, .preciosUnitarios, 60, true⟩ = true := by decide

/-- Art. 98: "No serán aplicables las disposiciones contenidas en este Capítulo a los contratos integrales
por precio fijo." Coincide con la prohibición del Art. 54. -/
theorem precio_fijo_sin_reajuste (d : DatosDeReajuste) (h : d.modalidad = .precioFijo) (c o : Bool) :
    cabeReajuste d = false ∧ precioPuedeVariar d.modalidad c o = false := by
  simp [cabeReajuste, precioPuedeVariar, h]

/-- Art. 97: el INEC califica los índices propuestos "en el término de cinco (5) días contado desde la
recepción de la solicitud"; si no lo hace, "se considerarán calificados tales precios e índice de
precios". `respuesta` es el día de la respuesta y si fue favorable. -/
def indicesCalificados (cal : Calendario) (solicitud hoy : Nat) (respuesta : Option (Nat × Bool)) :
    Bool :=
  let vencio := decide (solicitud < hoy) && !enTermino cal 5 solicitud hoy
  match respuesta with
  | some (d, favorable) => if enTermino cal 5 solicitud d then favorable else vencio
  | none => vencio

/-- La negativa que llega tarde no quita la calificación por silencio. -/
example : indicesCalificados (semanaHabil []) 0 9 (some (8, false)) = true ∧
    indicesCalificados (semanaHabil []) 0 9 (some (7, false)) = false := by decide

end LeyesEcuador.ContratacionPublica
