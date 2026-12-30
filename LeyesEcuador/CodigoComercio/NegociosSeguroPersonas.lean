import LeyesEcuador.Basico

/-!
# Seguros de personas, de vida y reaseguro (Código de Comercio, Arts. 767 a 792)

Autor: Daniel Sánchez

Los montos están en centavos, los plazos en días o meses según diga el artículo.

Lean prueba que en el seguro del deudor el acreedor nunca recibe más que la deuda y que el
reparto entre acreedor y beneficiarios agota el seguro.
-/

namespace LeyesEcuador.CodigoComercio.Vida

/-! ## Arts. 767 a 778: interés y beneficiarios -/

/-- Art. 767: hay interés en la propia vida, en la de quienes deben alimentos y en la de aquellas
"cuya muerte puede aparejarle un perjuicio económico o moral". -/
def tieneInteres (propia puedeReclamarleAlimentos perjuicioPorSuMuerte : Bool) : Bool :=
  propia || puedeReclamarleAlimentos || perjuicioPorSuMuerte

/-- Art. 770: es gratuito el que se designa por simple liberalidad. "A falta de estipulación en
contrario, se presume que el beneficiario ha sido designado a título gratuito." -/
def esGratuito (estipuladoOneroso : Bool) : Bool := !estipuladoOneroso

inductive Titular where
  | beneficiario
  | herederosDelAsegurado
  | conyugeYHerederosDelAsegurado
  | herederosDelBeneficiario
  deriving Repr, DecidableEq

structure Muerte where
  hayBeneficiario : Bool
  simultaneaODudosa : Bool
  oneroso : Bool
  deriving Repr, DecidableEq

/-- Art. 772: en muerte simultánea o dudosa, "tendrán derecho al seguro el cónyuge y los
herederos del asegurado, si el título de beneficiario es gratuito; si es oneroso, los herederos
del beneficiario." Se prefiere al Art. 771, que no nombra al cónyuge (I-4308). Sin beneficiario,
"tienen derecho al seguro los herederos del asegurado" (Art. 771). -/
def quienCobra (m : Muerte) : Titular :=
  if !m.hayBeneficiario then .herederosDelAsegurado
  else if m.simultaneaODudosa then
    if m.oneroso then .herederosDelBeneficiario else .conyugeYHerederosDelAsegurado
  else .beneficiario

/-- Art. 773: en el seguro sobre la vida del deudor, "el acreedor solo recibirá una parte del
seguro igual al monto no pagado de la deuda." Acreedor y saldo para los demás. -/
def repartoDelSeguroDeDeudor (seguro deudaImpaga : Nat) : Nat × Nat :=
  (min seguro deudaImpaga, seguro - min seguro deudaImpaga)

theorem acreedor_no_pasa_de_la_deuda (s d : Nat) :
    (repartoDelSeguroDeDeudor s d).1 ≤ d ∧
      (repartoDelSeguroDeDeudor s d).1 + (repartoDelSeguroDeDeudor s d).2 = s := by
  simp only [repartoDelSeguroDeDeudor]
  omega

/-- Art. 774: el asegurado no revoca al beneficiario oneroso "mientras subsista el interés que la
legitima, a menos que dicho beneficiario consienta expresamente en la revocación." -/
def puedeRevocar (oneroso subsisteElInteres consiente : Bool) : Bool :=
  !oneroso || !subsisteElInteres || consiente

/-- Art. 775: en vida del asegurado el beneficiario gratuito carece de derecho propio; el oneroso
lo tiene, "pero no puede disponer de él sin consentimiento escrito del asegurado." -/
def puedeDisponer (aseguradoVive oneroso consentimientoEscrito : Bool) : Bool :=
  !aseguradoVive || (oneroso && consentimientoEscrito)

/-- Art. 776: el beneficiario que provocó intencionalmente la muerte, "como autor o como
cómplice", "pierde el derecho a cobrar el valor del seguro"; a los demás se paga el rescate. -/
def pagoPorLaMuerte (provocadaPorElBeneficiario : Bool) (valorDelSeguro rescate : Nat) :
    Nat × Nat :=
  if provocadaPorElBeneficiario then (0, rescate) else (valorDelSeguro, 0)

/-- Art. 777: la mera ausencia no da derecho; se reclama con "la declaración de muerte presunta
por desaparecimiento". -/
def puedeReclamarPorAusente (muertePresuntaDeclarada : Bool) : Bool := muertePresuntaDeclarada

/-- Art. 778: la cesión de un seguro nominativo se opone "si éste la ha aceptado expresamente"; el
cambio de beneficiario "sólo requerirá ser" notificado por escrito. -/
def oponibleAlAsegurador (esCesion nominativo aceptada notificadaPorEscrito : Bool) : Bool :=
  if esCesion then !nominativo || aceptada else notificadaPorEscrito

/-! ## Arts. 779 a 788: vida y asistencia médica -/

/-- Art. 779: "la falta de pago de la prima por más de treinta días, producirá la caducidad del
contrato, a menos que sea procedente la aplicación del artículo que sigue." Vale para el seguro de
vida: en la asistencia médica, por el Art. 780, el plazo "se sujetará a lo previsto en la ley de la
materia." -/
def caducaPorMora (diasDeMora : Nat) (rigeElArt780 : Bool) : Bool :=
  !rigeElArt780 && decide (30 < diasDeMora)

/-- Art. 780: "por falta del pago de la prima mensual", pagadas "las primas correspondientes a los
dos primeros años", hay "hasta por el plazo de tres meses contados desde el último pago realizado".
Se exceptúan los temporales por muerte y los autorizados. -/
def rigeGraciaDeTresMeses (primaMensual : Bool) (aniosPagados : Nat) (temporalOAutorizado : Bool) :
    Bool :=
  primaMensual && decide (2 ≤ aniosPagados) && !temporalOAutorizado

def caducaTrasDosAnios (hayPrimaImpaga : Bool) (mesesDesdeElUltimoPago : Nat) : Bool :=
  hayPrimaImpaga && decide (3 < mesesDesdeElUltimoPago)

/-- Art. 780: con plan de ahorro, caduca cuando las primas atrasadas o "el de los préstamos
efectuados con sus intereses excedan el valor de rescate de la póliza." -/
def caducaElPlanDeAhorro (primasAtrasadas prestamosConInteres rescate : Nat) : Bool :=
  decide (rescate < primasAtrasadas) || decide (rescate < prestamosConInteres)

/-- Art. 781: la tabla de valores garantizados corre por cada período anual "a partir del segundo
año." -/
def tieneValorGarantizado (anio : Nat) : Bool := decide (2 ≤ anio)

inductive CausaDeMuerte where
  | suicidio
  | otra
  deriving Repr, DecidableEq

/-- Art. 782: en el riesgo de muerte "solo pueden excluirse el suicidio del asegurado ocurrido
durante los dos primeros años de vigencia del contrato." -/
def exclusionValida (c : CausaDeMuerte) (mesDeVigencia : Nat) : Bool :=
  decide (c = .suicidio) && decide (mesDeVigencia < 24)

theorem solo_el_suicidio (m : Nat) : exclusionValida .otra m = false := by
  simp [exclusionValida]

/-- Art. 784: "El asegurador no podrá alegar la nulidad por error en la declaración proveniente de
buena fe exenta de culpa." Art. 785: tras dos años en vida del asegurado desde el
perfeccionamiento o la rehabilitación, "el seguro de vida es indisputable." La indisputabilidad
no salva la edad fuera de tarifa, regida por el Art. 788 (I-4309). -/
def puedeDisputar (mesesEnVida : Nat) (errorDeBuenaFeSinCulpa : Bool) : Bool :=
  decide (mesesEnVida < 24) && !errorDeBuenaFeSinCulpa

/-- Art. 786: "Dentro de los cinco años posteriores a la fecha en que caduca la póliza, el
asegurado puede obtener la rehabilitación" si cumple los requisitos del contrato. -/
def puedeRehabilitar (mesesDesdeLaCaducidad : Nat) (cumpleRequisitos : Bool) : Bool :=
  decide (mesesDesdeLaCaducidad ≤ 60) && cumpleRequisitos

/-- Art. 787: "En ningún caso el asegurador puede revocar unilateralmente el contrato de seguro
de vida." -/
def aseguradorPuedeRevocar : Bool := false

/-- Art. 788: el error de edad no anula salvo edad real "fuera de los límites previstos por las
tarifas del asegurador." -/
def anulaPorEdad (edadReal minima maxima : Nat) : Bool :=
  decide (edadReal < minima) || decide (maxima < edadReal)

/-- Art. 788: el valor se ajusta "en relación matemática con la prima efectivamente pagada": prima
pagada sobre la prima que correspondía a la edad real (I-4310). -/
def valorAjustado (valor primaPagada primaDeLaEdadReal : Nat) : Nat :=
  valor * primaPagada / primaDeLaEdadReal

example : valorAjustado (usd 1000) 80 100 = usd 800 ∧ valorAjustado (usd 1000) 100 80 = usd 1250 := by
  decide

/-! ## Arts. 790 a 792: reaseguro -/

/-- Art. 790: el reasegurador sigue la suerte del cedente, "salvo que se compruebe la mala fe del
asegurador, en cuyo caso el contrato de reaseguro no surtirá efecto alguno." Se modela la cesión por
porcentaje; en otros reaseguros el cargo es "sujeto a los términos del contrato de reaseguro". -/
def cargoDelReasegurador (debidoPorElCedente porcentajeCedido : Nat) (malaFe : Bool) : Nat :=
  if malaFe then 0 else porcentaje porcentajeCedido debidoPorElCedente

/-- Art. 790: su responsabilidad "en ningún caso será inferior a los plazos de prescripción de las
acciones del asegurado." -/
def mesesDeResponsabilidad (pactados prescripcionDelAsegurado : Nat) : Nat :=
  max pactados prescripcionDelAsegurado

/-- Art. 791: "solamente los reasegurados tienen derechos y acciones" bajo la póliza de reaseguro.
Art. 792: no "da al asegurado acción directa contra el reasegurador." -/
def puedeReclamarAlReasegurador (esElReasegurado : Bool) : Bool := esElReasegurado

end LeyesEcuador.CodigoComercio.Vida
