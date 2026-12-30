import LeyesEcuador.Basico

/-!
# La contabilidad como prueba y su conservación (Código de Comercio, Arts. 29 a 35)

Autor: Daniel Sánchez

Cuándo se exhiben los libros, a quién dan la razón, dónde se examinan y hasta cuándo se
guardan. La copia es la de la última reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

/-! ## Arts. 29 y 32: la exhibición -/

/-- Art. 29: el juez o el árbitro pueden ordenar, a petición de parte o de oficio, la inspección o
exhibición contable, "pero sólo para el examen y compulsa de lo que tenga relación con el asunto
que se ventila; lo cual deberá designarse previa y determinadamente." -/
def exhibicionParcialProcede (relacionadaConElAsunto designadaPreviamente : Bool) : Bool :=
  relacionadaConElAsunto && designadaPreviamente

example : exhibicionParcialProcede true false = false := by decide

/-- Casos en que el Art. 32 permite el examen de toda la contabilidad. -/
inductive CasoDeExamenGeneral where
  | sucesionUniversal
  | comunidadDeBienes
  | liquidacionDeSociedades
  | quiebra
  | indiciosDeAbusoDeLaPersonalidadJuridica
  | otroExpresoEnLaLey
  deriving Repr, DecidableEq

/-- Art. 32: "No podrá ordenarse de oficio, ni a petición de parte, la inspección, exhibición o
examen general de la totalidad de la contabilidad del comerciante o empresario, sino, exclusivamente
en los casos expresamente determinados en la ley". -/
def examenGeneralProcede (caso : Option CasoDeExamenGeneral) : Bool := caso.isSome

theorem sin_caso_no_hay_examen_general : examenGeneralProcede none = false := rfl

/-! ## Arts. 30, 31 y 34: a quién dan la razón los libros -/

/-- Quién litiga contra el dueño de los libros. -/
inductive Contraparte where
  | comerciante (librosConformes : Bool)
  | noComerciante
  deriving Repr, DecidableEq

/-- Con qué se decide la diferencia. -/
inductive BaseDeDecision where
  | librosDelDueño
  | librosDeLaContraparte
  | lasDemasPruebas
  | ambosLibros
  deriving Repr, DecidableEq

/-- Art. 30: la contabilidad que no se ajuste a las normas no vale a favor de su dueño y las
diferencias "con otro comerciante, por hechos mercantiles, serán decididas por los libros de éste,
siempre y cuando estuvieren a lo dispuesto en la ley. En caso de que ningún comerciante mantenga
sus registros contables conforme a derecho, los jueces y árbitros decidirán según el mérito que
suministren las demás pruebas." El caso de los dos conformes no está en el artículo; aquí se atiende
a ambos libros (I-4616). -/
def decidePor (dueñoConforme contraparteConforme : Bool) : BaseDeDecision :=
  match dueñoConforme, contraparteConforme with
  | true, true => .ambosLibros
  | true, false => .librosDelDueño
  | false, true => .librosDeLaContraparte
  | false, false => .lasDemasPruebas

example : decidePor false true = .librosDeLaContraparte := rfl
example : decidePor false false = .lasDemasPruebas := rfl

/-- Art. 30: frente a quien no es comerciante, "los asientos de los libros solo harán fe contra su
dueño, pero la otra parte no podrá aceptar lo favorable sin admitir también lo adverso que ellos
contengan." -/
def asientosHacenFeAFavorDelDueño (contraparte : Contraparte) (dueñoConforme : Bool) : Bool :=
  match contraparte with
  | .noComerciante => false
  | .comerciante _ => dueñoConforme

/-- Saldo que puede invocar la contraparte: lo favorable junto con lo adverso, o nada. -/
def saldoInvocable (favorable adverso : Int) (invocaLosLibros : Bool) : Int :=
  if invocaLosLibros then favorable - adverso else 0

theorem nunca_solo_lo_favorable (f a : Int) (h : 0 ≤ a) : saldoInvocable f a true ≤ f := by
  simp only [saldoInvocable, ite_true]
  omega

theorem al_no_comerciante_no_se_le_oponen_a_favor (c : Bool) :
    asientosHacenFeAFavorDelDueño .noComerciante c = false := rfl

/-- Art. 31: "Los libros y asientos contables hacen fe de los actos del comerciante que los lleva y
no se le admitirá prueba que tienda a destruir lo que resultare de sus asientos." -/
def admitePruebaContraSusAsientos (laOfreceElDueño : Bool) : Bool := !laOfreceElDueño

example : admitePruebaContraSusAsientos true = false := by decide

/-- Art. 34: si el contendor se niega a exhibir los libros sin causa suficiente, el juzgador
"podrá deferir al juramento de la otra parte, o decidir la controversia por lo que resulte de los
libros de este si fuere comerciante." -/
inductive SalidaPorNegativa where
  | juramentoDeLaOtraParte
  | librosDeLaOtraParte
  deriving Repr, DecidableEq

def salidasPorNegativaAExhibir (ofreceEstarALosLibros seNiega causaSuficiente
    otraParteEsComerciante : Bool) : List SalidaPorNegativa :=
  if ofreceEstarALosLibros && seNiega && !causaSuficiente then
    .juramentoDeLaOtraParte ::
      (if otraParteEsComerciante then [.librosDeLaOtraParte] else [])
  else []

example : salidasPorNegativaAExhibir true true false false = [.juramentoDeLaOtraParte] := by decide
example : salidasPorNegativaAExhibir true true true true = [] := by decide

/-! ## Art. 33: dónde se examinan -/

/-- Art. 33: "No podrá obligarse a un comerciante o empresario a trasladar su contabilidad fuera de
su oficina mercantil". Si los libros están en otra localidad, el examen puede someterse a un juez
de ese lugar. -/
def puedePedirseAlJuezDelLugarDeLosLibros (librosEnOtraLocalidad : Bool) : Bool :=
  librosEnOtraLocalidad

example : puedePedirseAlJuezDelLugarDeLosLibros true = true := rfl

/-! ## Art. 35: la conservación -/

/-- Art. 35: el comerciante y sus herederos deben conservar libros y soportes "hasta que termine de
todo punto la liquidación de sus negocios, y siete años después." -/
def debeConservarLibros (liquidacionTerminada : Bool) (aniosDesdeLaLiquidacion : Nat) : Bool :=
  !liquidacionTerminada || decide (aniosDesdeLaLiquidacion < 7)

theorem mientras_no_liquide_conserva (n : Nat) : debeConservarLibros false n = true := rfl
example : debeConservarLibros true 6 = true ∧ debeConservarLibros true 7 = false := by decide

end LeyesEcuador.CodigoComercio
