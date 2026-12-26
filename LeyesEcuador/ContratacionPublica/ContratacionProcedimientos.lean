import LeyesEcuador.ContratacionPublica.ContratacionPreferencias

/-!
# Procedimientos del régimen común (LOSNCP, Arts. 42 y 46 a 51)

Autor: Daniel Sánchez

Qué procedimiento toca según el objeto y el presupuesto referencial. Desde el 7 de octubre de 2025 el
corte entre la ínfima cuantía y los procedimientos competitivos es un monto fijo, US$ 10 000, y ya no
un coeficiente del presupuesto del Estado. El coeficiente 0,000002 queda para dar preferencia en obras
pequeñas (Art. 48).
-/

namespace LeyesEcuador.ContratacionPublica

/-! ## Coeficientes del presupuesto del Estado -/

/-- `monto` es menor que el coeficiente de `millonesimas` millonésimas por `presupuesto`. El
coeficiente 0,000002 son 2 millonésimas. Se compara sin dividir, así que no hay redondeo (I-2107). -/
def bajoElCoeficiente (millonesimas : Nat) (monto presupuesto : Centavos) : Bool :=
  decide (1000000 * monto < millonesimas * presupuesto)

/-- `monto` es mayor que el coeficiente por `presupuesto`. -/
def sobreElCoeficiente (millonesimas : Nat) (monto presupuesto : Centavos) : Bool :=
  decide (millonesimas * presupuesto < 1000000 * monto)

/-! ## Arts. 42, 47, 48 y 50: qué procedimiento toca -/

/-- Qué se contrata. -/
inductive Objeto where
  | consultoria
  | obra
  | bienOServicio
  deriving Repr, DecidableEq

/-- Lo que hace falta saber para elegir procedimiento en el régimen común. -/
structure Necesidad where
  objeto : Objeto
  presupuestoReferencial : Centavos
  enCatalogo : Bool
  /-- La subasta inversa electrónica es el procedimiento idóneo (Art. 48). -/
  subastaIdonea : Bool
  deriving Repr, DecidableEq

inductive ProcedimientoComun where
  | catalogoElectronico
  | infimaCuantia
  | concursoPublico
  | subastaInversa
  | licitacion
  deriving Repr, DecidableEq

/-- Umbral de los Arts. 42, 47, 48 y 50: "diez mil dólares de los Estados Unidos de América (USD
$10.000)". -/
def umbralDeInfimaCuantia : Centavos := usd 10000

/-- Art. 42: la consultoría va a concurso público "cuando el presupuesto referencial del contrato sea
superior a diez mil dólares". Art. 50: la ínfima cuantía admite bienes, servicios, consultoría y obras
"cuya cuantía sea igual o inferior a diez mil dólares", "siempre que no consten en el Catálogo
Electrónico." Art. 48: la licitación se usa "cuando la subasta inversa electrónica no sea el
procedimiento idóneo, y el bien o servicio no se encuentre en el Catálogo Electrónico." El catálogo va
primero, sin importar el monto (Art. 46). -/
def procedimientoComun (n : Necesidad) : ProcedimientoComun :=
  if n.objeto = .bienOServicio ∧ n.enCatalogo = true then .catalogoElectronico
  else if n.presupuestoReferencial ≤ umbralDeInfimaCuantia then .infimaCuantia
  else match n.objeto with
    | .consultoria => .concursoPublico
    | .obra => .licitacion
    | .bienOServicio => if n.subastaIdonea then .subastaInversa else .licitacion

/-- Diez mil dólares exactos todavía son ínfima cuantía; un centavo más obliga a competir. -/
example : procedimientoComun ⟨.obra, usd 10000, false, false⟩ = .infimaCuantia ∧
    procedimientoComun ⟨.obra, usd 10000 + 1, false, false⟩ = .licitacion := by decide

/-- Una compra de veinte dólares de un bien catalogado va por catálogo, no por ínfima cuantía. -/
example : procedimientoComun ⟨.bienOServicio, usd 20, true, true⟩ = .catalogoElectronico := by decide

/-- El concurso, la subasta y la licitación solo aparecen por encima de los diez mil dólares. -/
theorem competitivo_supera_el_umbral (n : Necesidad)
    (h : procedimientoComun n = .concursoPublico ∨ procedimientoComun n = .subastaInversa ∨
      procedimientoComun n = .licitacion) :
    umbralDeInfimaCuantia < n.presupuestoReferencial := by
  unfold procedimientoComun at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · next hn => exact Nat.lt_of_not_le hn

/-- Art. 50: las ínfimas cuantías "no podrán emplearse como medio de evasión de los procedimientos
precontractuales, o como una contratación constante y recurrente durante el ejercicio fiscal o para
subdividir contratos". Compras del mismo objeto en el mismo ejercicio: cada una cabe en el umbral y
juntas lo pasan. El Reglamento fija las excepciones. -/
def indicioDeSubdivision (compras : List Centavos) (excepcionReglamentaria : Bool) : Bool :=
  !excepcionReglamentaria && compras.all (fun c => decide (c ≤ umbralDeInfimaCuantia)) &&
    decide (umbralDeInfimaCuantia < compras.sum)

example : indicioDeSubdivision [usd 6000, usd 6000] false = true := by decide

/-- Una sola compra no es subdivisión. -/
theorem una_compra_no_subdivide (c : Centavos) (e : Bool) : indicioDeSubdivision [c] e = false := by
  simp only [indicioDeSubdivision, List.all_cons, List.all_nil, Bool.and_true, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  by_cases h : c ≤ umbralDeInfimaCuantia
  · have : ¬ umbralDeInfimaCuantia < c := Nat.not_lt.mpr h
    simp [this]
  · simp [h]

/-! ## Art. 46: comprar fuera del catálogo -/

/-- Art. 46, letra a: el proveedor externo cumple "sin excepción, con todas las condiciones establecidas
en la ficha técnica correspondiente, el convenio marco vigente y los parámetros del sistema electrónico,
incluidos los estándares de calidad, plazos de entrega, garantías y niveles de servicio" y "la oferta
externa representa una mejora mínima del cinco por ciento (5%) en relación con el precio vigente en el
Catálogo". -/
def ofertaExternaMejora (cumpleFichaTecnica cumpleConvenioMarcoYParametros : Bool)
    (precioCatalogo precioExterno : Centavos) : Bool :=
  cumpleFichaTecnica && cumpleConvenioMarcoYParametros &&
    decide (100 * precioExterno ≤ 95 * precioCatalogo)

example : ofertaExternaMejora true true (usd 100) (usd 95) = true ∧
    ofertaExternaMejora true true (usd 100) (usd 95 + 1) = false := by decide

/-- Un precio mucho más bajo no compensa entregar más tarde de lo que pide el convenio marco. -/
example : ofertaExternaMejora true false (usd 100) (usd 50) = false := by decide

/-- Art. 46: el SERCOP autoriza si se cumple la letra a o la letra b, "Cuando las especificaciones
técnicas o términos de referencia del bien o servicio requerido difieren de lo catalogado." El texto
une las dos letras con "y", pero la primera pide cumplir la ficha del catálogo y la segunda pide algo
distinto de lo catalogado: se leen como dos causales (I-2108). -/
def puedeComprarseFueraDelCatalogo (mejoraDeLaOfertaExterna especificacionesDifieren : Bool) :
    Bool :=
  mejoraDeLaOfertaExterna || especificacionesDifieren

/-- Letra a leída con la "y": quien cumple la ficha técnica del catálogo no puede a la vez ofrecer algo
que difiere de lo catalogado, y nunca habría autorización. -/
theorem con_y_nunca_se_autoriza (cumpleFicha cumpleLoDemas difiere : Bool) (pc pe : Centavos)
    (excluyentes : difiere = !cumpleFicha) :
    (ofertaExternaMejora cumpleFicha cumpleLoDemas pc pe && difiere) = false := by
  subst excluyentes
  cases cumpleFicha <;> simp [ofertaExternaMejora]

/-! ## Art. 47: subasta inversa -/

inductive EtapaDeLaSubasta where
  | desierta
  | negociacionUnica
  | puja
  deriving Repr, DecidableEq

/-- Art. 47: "De existir una sola oferta técnica calificada, no se realizará la puja y en su lugar se
efectuará la sesión única de negociación entre la entidad contratante y el oferente." Sin ninguna
oferta calificada procede la declaratoria de desierto (Art. 31). -/
def etapaDeLaSubasta (ofertasCalificadas : Nat) : EtapaDeLaSubasta :=
  if ofertasCalificadas = 0 then .desierta
  else if ofertasCalificadas = 1 then .negociacionUnica
  else .puja

/-- Art. 47: "El único objetivo de la sesión será mejorar la oferta económica." Una negociación que
sube el precio no es válida. -/
def negociacionValida (ofertaInicial ofertaNegociada : Centavos) : Bool :=
  decide (ofertaNegociada ≤ ofertaInicial)

/-- Postura ganadora de la puja: "pujan hacia la baja el precio ofertado" (Art. 47). -/
def mejorPostura (primera : Centavos) (siguientes : List Centavos) : Centavos :=
  siguientes.foldl min primera

/-- Cada postura nueva deja el precio igual o más bajo. -/
theorem pujar_no_encarece (p : Centavos) (ps : List Centavos) : mejorPostura p ps ≤ p := by
  induction ps generalizing p with
  | nil => exact Nat.le_refl p
  | cons q qs ih => exact Nat.le_trans (ih (min p q)) (Nat.min_le_left p q)

example : mejorPostura (usd 15000) [usd 14000, usd 14500, usd 13200] = usd 13200 := by decide

/-! ## Arts. 48 y 49: licitación de obras -/

/-- Art. 48: en obras "con un presupuesto referencial que sea inferior al 0,000002 del Presupuesto
General del Estado del correspondiente ejercicio económico", se prefiere a "micro empresas, o
profesionales individuales, de manera individual o consorciada, preferentemente domiciliados en la
circunscripción territorial". Los Arts. 54 y 85 usan el Presupuesto Inicial: aquí se recibe la cifra
del Presupuesto General aparte (I-2107). -/
def obraConPreferenciaMicro (presupuestoReferencial presupuestoGeneralDelEstado : Centavos) : Bool :=
  decide (umbralDeInfimaCuantia < presupuestoReferencial) &&
    bajoElCoeficiente 2 presupuestoReferencial presupuestoGeneralDelEstado

/-- Con un presupuesto del Estado de US$ 40 000 millones, la preferencia llega a las obras de menos de
US$ 80 000. -/
example : obraConPreferenciaMicro (usd 79999) (usd 40000000000) = true ∧
    obraConPreferenciaMicro (usd 80000) (usd 40000000000) = false := by decide

/-- Una obra que el proveedor ya ganó en licitación. -/
structure ObraGanada where
  entidad : Nat
  recepcionProvisional : Bool
  deriving Repr, DecidableEq

/-- Art. 49: quien ganó una licitación de obras "no podrá obtener la adjudicación de un nuevo contrato
de obra en la misma entidad contratante y por el mismo procedimiento de contratación, sea por
adjudicación directa o consorcio, hasta que obtenga la recepción provisional de la obra anterior." En
`obras` van las que ganó solo y las que ganó en consorcio (I-2109). -/
def puedeGanarOtraLicitacionDeObra (obras : List ObraGanada) (entidad : Nat) : Bool :=
  obras.all (fun o => o.entidad != entidad || o.recepcionProvisional)

/-- La traba es por entidad: la obra sin recibir en la entidad 1 no impide ganar en la 2. -/
example : puedeGanarOtraLicitacionDeObra [⟨1, false⟩] 1 = false ∧
    puedeGanarOtraLicitacionDeObra [⟨1, false⟩] 2 = true ∧
    puedeGanarOtraLicitacionDeObra [⟨1, true⟩] 1 = true := by decide

/-! ## Art. 51: feria inclusiva -/

/-- Art. 51: "únicamente podrán participar los proveedores de origen local y que a su vez sean
productores nacionales", a través de la economía popular y solidaria, artesanos, emprendedores,
negocios populares, agricultura familiar campesina "o a través de las micro y pequeñas empresas". -/
def puedeParticiparEnFeria (local_ productorNacional : Bool) (clase : Preferido) : Bool :=
  local_ && productorNacional && decide (nivelDePrelacion clase = some 1)

/-- La mediana empresa tiene preferencia en el Art. 35 y no entra a la feria del Art. 51. -/
theorem mediana_fuera_de_la_feria (l p : Bool) :
    puedeParticiparEnFeria l p .mediana = false ∧ prefierePorClase .mediana .sinPreferencia = true := by
  cases l <;> cases p <;> decide

end LeyesEcuador.ContratacionPublica
