import LeyesEcuador.Basico

/-!
# Mínimo vital y tarifas (Ley Orgánica de Recursos Hídricos, Arts. 57, 59, 68, 85, 140, 141 y 145)

Autor: Daniel Sánchez

La cantidad vital de agua cruda que se entrega gratis, qué paga lo que excede, quién no paga la tarifa
del riego y cómo contribuyen los usuarios de una cuenca. Es el desarrollo del Art. 12 de la
Constitución, que declara el agua un derecho humano irrenunciable.

Los volúmenes están en litros y el dinero en centavos.

Fuente: Ley Orgánica de Recursos Hídricos, Usos y Aprovechamiento del Agua, R.O.-2S. 305,
6-VIII-2014, copia de Ediciones Legales. La cantidad vital la fija un acuerdo ministerial (ver
`docs/fuentes.md`).
-/

namespace LeyesEcuador.RecursosHidricos

/-! ## Arts. 59 y 140: cantidad vital de agua cruda -/

/-- Litros de agua cruda por habitante y día que la Autoridad Única del Agua fijó como cantidad vital.
La ley no trae la cifra: el Art. 59 manda que la Autoridad la establezca.

* Desde el 21 de julio de 2017: 200 litros (Acuerdo Ministerial 2017-1523, R.O. 41).
* Desde el 21 de enero de 2025: 121 litros (Acuerdo MAATE-MAATE-2024-0083-A, R.O.-3S. 726), que cambió
  el artículo 1 del anterior.

Se toma la fecha de publicación de cada acuerdo como la de su vigencia (I-2917). -/
def cantidadVital2017 : Nat := 200

@[inherit_doc cantidadVital2017]
def cantidadVital2025 : Nat := 121

/-- Litros gratuitos de un período. -/
def volumenGratuito (vital personas dias : Nat) : Nat := vital * personas * dias

/-- Litros que pagan tarifa. Art. 59: "La cantidad vital de agua cruda destinada al procesamiento para
el consumo humano es gratuita en garantía del derecho humano al agua. Cuando exceda la cantidad mínima
vital establecida, se aplicará la tarifa correspondiente". Art. 140: "Cuando el volumen que se entregue
a los prestadores del servicio exceda de la cantidad mínima vital determinada, se aplicará la tarifa
que corresponda". Solo paga el exceso (I-2918). -/
def volumenConTarifa (vital personas dias entregado : Nat) : Nat :=
  entregado - volumenGratuito vital personas dias

/-- Cada litro entregado es gratuito o paga tarifa, y nunca las dos cosas. -/
theorem gratuito_mas_pagado (vital personas dias entregado : Nat) :
    min entregado (volumenGratuito vital personas dias) +
      volumenConTarifa vital personas dias entregado = entregado := by
  simp only [volumenConTarifa]
  omega

/-- Bajar la cantidad vital nunca reduce lo que paga el prestador. -/
theorem bajar_la_cantidad_vital_encarece {v w : Nat} (h : v ≤ w) (personas dias entregado : Nat) :
    volumenConTarifa w personas dias entregado ≤ volumenConTarifa v personas dias entregado := by
  have : volumenGratuito v personas dias ≤ volumenGratuito w personas dias :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
  simp only [volumenConTarifa]
  omega

/-- Una junta que sirve a mil personas con 200 litros diarios cada una recibía gratis toda el agua
cruda del mes. Con 121 litros paga tarifa por 2 370 000 litros. -/
example : volumenConTarifa cantidadVital2017 1000 30 6000000 = 0 ∧
    volumenConTarifa cantidadVital2025 1000 30 6000000 = 2370000 := by decide

/-- El agua que llega a la casa. -/
inductive Agua where
  | cruda
  | procesada
  deriving DecidableEq, Repr

/-- Litros que pagan tarifa según el tipo de agua. Art. 59: "La cantidad vital del agua procesada por
persona tendrá una tarifa que garantice la sostenibilidad de la provisión del servicio". La gratuidad
es del agua cruda; la procesada paga desde el primer litro. -/
def litrosTarifados (agua : Agua) (vital personas dias entregado : Nat) : Nat :=
  match agua with
  | .cruda => volumenConTarifa vital personas dias entregado
  | .procesada => entregado

/-- El mismo consumo, dentro de la cantidad vital, no paga nada como agua cruda y paga todo como agua
potable. La ley alivia al prestador, no la planilla del hogar. -/
theorem la_gratuidad_es_del_agua_cruda (vital personas dias entregado : Nat)
    (h : entregado ≤ volumenGratuito vital personas dias) :
    litrosTarifados .cruda vital personas dias entregado = 0 ∧
      litrosTarifados .procesada vital personas dias entregado = entregado := by
  refine ⟨?_, rfl⟩
  simp only [litrosTarifados, volumenConTarifa]
  omega

/-! ## Arts. 57 y 85: el contenido del derecho -/

/-- Atributos del agua y del servicio a los que tiene derecho toda persona. -/
structure AguaRecibida where
  limpia : Bool
  suficiente : Bool
  salubre : Bool
  aceptable : Bool
  accesible : Bool
  asequible : Bool
  continua : Bool
  conCobertura : Bool
  /-- Acceso al saneamiento ambiental. -/
  conSaneamiento : Bool
  deriving DecidableEq, Repr

/-- Art. 57: es "el derecho de todas las personas a disponer de agua limpia, suficiente, salubre,
aceptable, accesible y asequible para el uso personal y doméstico en cantidad, calidad, continuidad y
cobertura". Art. 57: "Forma parte de este derecho el acceso al saneamiento ambiental". Todo se exige
junto; la cantidad y la calidad son que el agua sea suficiente, limpia y salubre. -/
def satisfaceElDerecho (a : AguaRecibida) : Bool :=
  a.limpia && a.suficiente && a.salubre && a.aceptable && a.accesible && a.asequible &&
    a.continua && a.conCobertura && a.conSaneamiento

/-- Art. 57: "El derecho humano al agua es fundamental e irrenunciable", las mismas palabras del Art. 12
de la Constitución, y "Ninguna persona puede ser privada y excluida o despojada de este derecho". Que
la persona haya renunciado no cambia el resultado: importa solo si recibe el agua. -/
def derechoVulnerado (a : AguaRecibida) (_renuncio : Bool) : Bool := !satisfaceElDerecho a

/-- Agua limpia y barata pero insuficiente no cumple el derecho, aunque la persona haya renunciado. -/
example : derechoVulnerado ⟨true, false, true, true, true, true, true, true, true⟩ true = true := by
  decide

/-- Tampoco lo cumple el agua buena que llega a ratos, ni la que llega sin saneamiento. -/
example : derechoVulnerado ⟨true, true, true, true, true, true, false, true, true⟩ false = true ∧
    derechoVulnerado ⟨true, true, true, true, true, true, true, true, false⟩ false = true ∧
    derechoVulnerado ⟨true, true, true, true, true, true, true, true, true⟩ false = false := by
  decide

/-- Art. 85: el Estado no puede tomar medidas "de carácter regresivo que supongan una restricción o
empeoramiento significativo de las formas y condiciones de acceso al agua o signifiquen una limitación
arbitraria en el ejercicio del derecho humano al agua". Si el empeoramiento es significativo o la
limitación arbitraria lo valora quien juzga. -/
def medidaRegresivaProhibida (regresiva empeoramientoSignificativo limitacionArbitraria : Bool) :
    Bool :=
  regresiva && (empeoramientoSignificativo || limitacionArbitraria)

/-! ## Art. 68: contribución de los usuarios -/

/-- Art. 68: los usuarios "contribuirán económicamente, en forma proporcional a la cantidad de agua que
utilizan" para conservar la cuenca. Reparte `costo` según los volúmenes usados. -/
def contribuciones (costo : Nat) (volumenes : List Nat) : List Nat := repartir costo volumenes

/-- Las contribuciones nunca suman más que el costo de conservar la cuenca. -/
theorem contribuciones_no_exceden (costo : Nat) (volumenes : List Nat) :
    (contribuciones costo volumenes).sum ≤ costo := repartir_sum_le costo volumenes

/-- Quien usa el triple aporta el triple. -/
example : contribuciones (usd 1000) [300, 100] = [usd 750, usd 250] := by decide

/-! ## Art. 141: quién no paga la tarifa del riego -/

/-- Quien riega para la soberanía alimentaria. El caudal va en mililitros por segundo. -/
structure Regante where
  comunitarioConDerechosColectivos : Bool
  prestadorComunitario : Bool
  caudal : Nat
  vinculadoALaSoberaniaAlimentaria : Bool
  deriving DecidableEq, Repr

/-- Art. 141: "Se exceptúan del pago de esta tarifa los sistemas comunitarios portadores de derechos
colectivos y los prestadores comunitarios de servicios que reciben caudales inferiores a cinco litros
por segundo y que están vinculados a la producción para la soberanía alimentaria". Se lee que el
límite de caudal es solo de los prestadores comunitarios (I-2919). -/
def exentoDeTarifaDeRiego (r : Regante) : Bool :=
  r.comunitarioConDerechosColectivos ||
    (r.prestadorComunitario && decide (r.caudal < 5000) && r.vinculadoALaSoberaniaAlimentaria)

/-- La otra lectura: el límite vale para los dos grupos. -/
def exentoLecturaEstricta (r : Regante) : Bool :=
  (r.comunitarioConDerechosColectivos || r.prestadorComunitario) && decide (r.caudal < 5000) &&
    r.vinculadoALaSoberaniaAlimentaria

/-- La lectura elegida exime a todos los que exime la estricta. -/
theorem la_lectura_elegida_es_mas_amplia (r : Regante) (h : exentoLecturaEstricta r = true) :
    exentoDeTarifaDeRiego r = true := by
  simp only [exentoLecturaEstricta, exentoDeTarifaDeRiego, Bool.and_eq_true, Bool.or_eq_true] at *
  obtain ⟨⟨hc | hp, hq⟩, hv⟩ := h
  · exact Or.inl hc
  · exact Or.inr ⟨⟨hp, hq⟩, hv⟩

/-- Exactamente cinco litros por segundo ya no es un caudal inferior a cinco. Las lecturas difieren en
una comuna con derechos colectivos que riega con ocho. -/
example : exentoDeTarifaDeRiego ⟨false, true, 4999, true⟩ = true ∧
    exentoDeTarifaDeRiego ⟨false, true, 5000, true⟩ = false ∧
    exentoDeTarifaDeRiego ⟨true, false, 8000, true⟩ = true ∧
    exentoLecturaEstricta ⟨true, false, 8000, true⟩ = false := by decide

/-! ## Art. 145: vertidos -/

/-- Art. 145: "La autorización de vertidos generará el pago anual de una tarifa". Total de `anios`
años. -/
def tarifaDeVertidos (tarifaAnual anios : Nat) : Nat := tarifaAnual * anios

end LeyesEcuador.RecursosHidricos
