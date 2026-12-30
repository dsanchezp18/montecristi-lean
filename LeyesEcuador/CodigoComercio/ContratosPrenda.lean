import LeyesEcuador.Basico

/-!
# La prenda comercial ordinaria, agrícola e industrial (Código de Comercio, Arts. 623 a 650)

Autor: Daniel Sánchez

Los montos están en centavos; el plazo de prescripción, en meses completos.

Lean prueba, entre otras cosas, que la subasta nunca entrega al acreedor más de lo que se le debe
y que lo que sobra vuelve al deudor.
-/

namespace LeyesEcuador.CodigoComercio

namespace Prenda

/-! ## Arts. 623 a 631: la prenda comercial ordinaria -/

/-- Art. 623: "El contrato de prenda debe celebrarse por escrito, y las firmas de las partes
suscriptoras deberán estar reconocidas legalmente". -/
def contratoEnForma (porEscrito firmasReconocidas : Bool) : Bool := porEscrito && firmasReconocidas

/-- Art. 624: "Si falta el acto escrito, la prenda no surte efecto respecto de tercero." -/
def surteEfectoFrenteATerceros (porEscrito : Bool) : Bool := porEscrito

inductive Titulo where
  | aLaOrden
  | nominativo
  | alPortador
  deriving Repr, DecidableEq

structure Constitucion where
  endosoEnGarantia : Bool
  registradoEnLibroDeAcciones : Bool
  entregado : Bool
  deriving Repr, DecidableEq

/-- Art. 625: a la orden, endoso "con las palabras valor en garantía u otras equivalentes"; en
acciones y títulos nominativos, constancia en el libro de registro de la compañía; al portador,
"la prenda se perfecciona con la entrega del título" (I-4234). -/
def constituida : Titulo → Constitucion → Bool
  | .aLaOrden, c => c.endosoEnGarantia
  | .nominativo, c => c.registradoEnLibroDeAcciones
  | .alPortador, c => c.entregado

/-- Dónde está la cosa. -/
inductive Tenencia where
  | acreedor
  | terceroElegido
  | almacenesONavesDelAcreedor
  | comisionistaAduanaODeposito
  | enTransitoConCarta
  | deudor
  deriving Repr, DecidableEq

/-- Art. 626: el privilegio "no subsiste sino en tanto que la cosa dada en prenda ha sido
entregada al acreedor y permanece en su poder, o en el de un tercero elegido por las partes".
Art. 637: en la prenda agrícola o industrial los bienes "no dejan de permanecer en poder del
deudor". -/
def subsistePrivilegio (agricolaOIndustrial : Bool) : Tenencia → Bool
  | .deudor => agricolaOIndustrial
  | _ => true

/-- Art. 627: "El acreedor se reembolsará con preferencia de los gastos que la prenda le causare y
luego que esté satisfecho de su crédito y de los gastos hechos, debe rendir cuenta." Lo cobrado,
repartido en gastos, crédito y resto a rendir. -/
def aplicarCobro (cobrado gastos credito : Nat) : Nat × Nat × Nat :=
  let g := min cobrado gastos
  let c := min (cobrado - g) credito
  (g, c, cobrado - g - c)

theorem cobro_se_reparte_entero (x g c : Nat) :
    (aplicarCobro x g c).1 + (aplicarCobro x g c).2.1 + (aplicarCobro x g c).2.2 = x := by
  unfold aplicarCobro
  simp only
  omega

/-- Art. 628: "se extenderá en dos ejemplares", pero "La omisión de presentación del duplicado no
invalida la vigencia de la prenda". En el contrato de dinero constan la cantidad, el interés y
el plazo. Art. 629: el objeto se designa de forma "que la individualice y permita su
identificación". -/
def vigentePrenda (hayContrato cosaIndividualizada _presentaDuplicado : Bool) : Bool :=
  hayContrato && cosaIndividualizada

theorem el_duplicado_no_importa (a b : Bool) : vigentePrenda a b true = vigentePrenda a b false :=
  rfl

/-- Art. 630: cede con anotación en el contrato; si las obligaciones se cancelan por
parcialidades, "la prenda sólo garantizará el saldo insoluto de la obligación". -/
def saldoGarantizado (obligacion pagado : Nat) : Nat := obligacion - pagado

/-! ## Arts. 633 y 636: subasta y pacto comisorio -/

/-- Art. 633: la subasta "podrá llevarse a cabo una vez vencidos los tres días posteriores a la
publicación del aviso" (I-4235). -/
def puedeSubastarse (diaDelAviso dia : Nat) : Bool := decide (diaDelAviso + 3 < dia)

/-- Art. 633: el juez entrega al acreedor el valor debido más los gastos y los intereses, "y el
saldo, si lo hubiere, lo depositará a la orden del deudor prendario". Si no alcanza, el acreedor
repite por el saldo. Devuelve: lo del acreedor, lo del deudor y lo que falta. -/
def liquidarSubasta (producto gastos intereses deuda : Nat) : Nat × Nat × Nat :=
  let debido := gastos + intereses + deuda
  (min producto debido, producto - debido, debido - producto)

theorem el_acreedor_no_recibe_de_mas (p g i d : Nat) :
    (liquidarSubasta p g i d).1 ≤ g + i + d ∧
      (liquidarSubasta p g i d).1 + (liquidarSubasta p g i d).2.1 = p := by
  unfold liquidarSubasta
  simp only
  omega

/-- Art. 636: "Es nula toda cláusula que autorice al acreedor para apropiarse de la prenda, o para
disponer de ella en otra forma que la prescrita". -/
def clausulaValida (permiteApropiacion disponeDeOtraForma : Bool) : Bool :=
  !permiteApropiacion && !disponeDeOtraForma

/-! ## Arts. 639 a 644: la prenda agrícola e industrial -/

inductive Bien where
  | animales
  | frutos
  | productosForestalesOAgricolas
  | maquinariaYAperosDeAgricultura
  | otraEspecieIdentificable
  | maquinariaIndustrial
  | instalacionesIndustriales
  | herramientasIndustriales
  | elementosDeTrabajoIndustrial
  | animalesDeServicioIndustrial
  | productosIndustriales
  deriving Repr, DecidableEq

/-- Art. 639: "La prenda agrícola puede constituirse únicamente sobre los siguientes bienes".
Art. 640: incluye "cualquier otro género, o especie animal, que pueda criarse, cultivarse,
desarrollarse, con tal que se pueda identificar en debida forma". -/
def admiteAgricola : Bien → Bool
  | .animales | .frutos | .productosForestalesOAgricolas | .maquinariaYAperosDeAgricultura
  | .otraEspecieIdentificable => true
  | _ => false

/-- Art. 641: "La prenda industrial puede constituirse únicamente sobre los siguientes bienes". -/
def admiteIndustrial : Bien → Bool
  | .maquinariaIndustrial | .instalacionesIndustriales | .herramientasIndustriales
  | .elementosDeTrabajoIndustrial | .animalesDeServicioIndustrial | .productosIndustriales => true
  | _ => false

/-- Cada bien del tipo está en una sola lista. Vale por cómo se separó el tipo: un animal al
servicio de una industria podría caber en ambas según el texto. -/
theorem listas_disjuntas (b : Bien) : (admiteAgricola b && admiteIndustrial b) = false := by
  cases b <;> rfl

/-- Art. 642: sobre frutos no cosechados, productos no obtenidos o inmuebles por destino de una
finca hipotecada "debe obtenerse permiso del acreedor hipotecario". -/
def puedeConstituirse (pendienteOInmueblePorDestino fincaHipotecada permisoHipotecario : Bool) :
    Bool :=
  !(pendienteOInmueblePorDestino && fincaHipotecada) || permisoHipotecario

/-- Art. 642: si la prenda es anterior a la hipoteca, los "bienes inmuebles por su
destino se considerarán excluidos del gravamen hipotecario". No lo dice de los frutos pendientes. -/
def excluidoDeLaHipoteca (diaDeLaPrenda diaDeLaHipoteca : Nat) : Bool :=
  decide (diaDeLaPrenda < diaDeLaHipoteca)

/-- Art. 643: debe constar por escrito (escritura o documento reconocido) e inscribirse; "no
surtirán efecto entre las partes, ni respecto de terceros, sino desde la fecha del registro".
Si los muebles están en varios cantones, "se registrará el contrato en todos ellos". -/
def surteEfecto (porEscrito : Bool) (cantones registrados : List Nat) : Bool :=
  porEscrito && cantones.all (registrados.contains ·)

example : surteEfecto true [1, 2] [1] = false ∧ surteEfecto true [1, 2] [2, 1] = true := by decide

/-- Art. 644: para ganado se registra una marca y constan "la clase, edad, sexo, marca o señal,
calidad y número del ganado". -/
def constanciaDeGanado (marcaRegistrada marcaAplicada clase edad sexo calidad numero : Bool) :
    Bool :=
  marcaRegistrada && marcaAplicada && clase && edad && sexo && calidad && numero

/-! ## Arts. 645 a 650: cesión, pago, extinción y cuidado -/

/-- Art. 645: la cesión "no surtirá efecto respecto del deudor, ni de terceros, sino en virtud de
la notificación al deudor", y "Cada transferencia se registrará". El registro es un deber
aparte: el artículo ata el efecto a la notificación. -/
def cesionOponible (notificada _registrada : Bool) : Bool := notificada

/-- Art. 646: el deudor extingue antes del vencimiento "pagando íntegramente el capital y los
intereses debidos, más el interés de un mes adicional" (I-4237). Interés mensual simple en
centésimas de por ciento. -/
def pagoAnticipado (capital interesesDebidos tasaMensualBps : Nat) : Nat :=
  capital + interesesDebidos + capital * tasaMensualBps / 10000

/-- Capital de US$ 1 000, sin intereses pendientes, al 1 % mensual: US$ 1 010. -/
example : pagoAnticipado (usd 1000) 0 100 = usd 1010 := by decide

/-- Art. 647: para cancelar la inscripción se presenta el contrato con la anotación de cancelado
por el acreedor, o la sentencia "con el certificado de la ejecutoria". -/
def puedeCancelarseInscripcion (anotadoPorElAcreedor sentencia ejecutoria : Bool) : Bool :=
  anotadoPorElAcreedor || (sentencia && ejecutoria)

/-- Art. 648: "Los derechos del acreedor prendario prescriben en dos años contados desde el
vencimiento del plazo. Prescrito el derecho subsiste la posibilidad de que el acreedor ejerza su
crédito pero sin el privilegio" (I-4238). -/
def conPrivilegio (mesesDesdeElVencimiento : Nat) : Bool := decide (mesesDesdeElVencimiento < 24)

def puedeCobrarElCredito (_mesesDesdeElVencimiento : Nat) (creditoVigente : Bool) : Bool :=
  creditoVigente

theorem prescrita_la_prenda_queda_el_credito : conPrivilegio 24 = false ∧
    puedeCobrarElCredito 24 true = true := by decide

/-- Art. 649: "El acreedor prendario tendrá derecho en todo tiempo a exigir al deudor que le
mejore la prenda" si las cosas se perdieren o deterioraren hasta no bastar, "a no ser que
consienta en que se le dé otra seguridad equivalente". -/
def puedeExigirMejora (perdidaODeterioro : Bool) (valorDeLaPrenda deuda : Nat)
    (aceptoOtraSeguridad : Bool) : Bool :=
  perdidaODeterioro && decide (valorDeLaPrenda < deuda) && !aceptoOtraSeguridad

/-- Art. 650: la póliza se extiende a favor del acreedor, "a fin de que pueda cobrar el seguro en
caso de daño, y reembolsarse en cuanto sea posible el monto del préstamo, los intereses y
gastos". -/
def delSeguroAlAcreedor (indemnizacion prestamo intereses gastos : Nat) : Nat :=
  min indemnizacion (prestamo + intereses + gastos)

end Prenda

end LeyesEcuador.CodigoComercio
