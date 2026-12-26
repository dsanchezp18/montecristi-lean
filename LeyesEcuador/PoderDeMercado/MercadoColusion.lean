import LeyesEcuador.PoderDeMercado.MercadoAbuso

/-!
# Acuerdos prohibidos, exenciones y regla de mínimis (LORCPM, Arts. 11, 12 y 13)

Autor: Daniel Sánchez

Los acuerdos entre competidores de cinco tipos (precios, producción, reparto, boicot y licitaciones)
están prohibidos por su objeto: no hace falta probar el efecto. Todos los demás, y los acuerdos
verticales, se analizan por su efecto. Hay dos salidas: la exención del Art. 12, con todas sus
condiciones, y la regla de mínimis del Art. 13, que no alcanza a los prohibidos por objeto.

El Art. 11 es el que el Presidente publicó en el R.O.-7S. 333 (24-VII-2026), en cumplimiento de la
sentencia 43-24-IN/26.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

/-! ## Art. 11: prácticas colusorias -/

/-- Prácticas horizontales, letras a) a l) del Art. 11. -/
inductive PracticaHorizontal where
  /-- a) "La fijación o manipulación concertada, directa o indirecta, de precios, tarifas". -/
  | precios
  /-- b) Limitar la producción, las ventas, el desarrollo técnico o las inversiones. -/
  | produccion
  /-- c) "El reparto concertado de mercados, clientes o proveedores". -/
  | reparto
  /-- d) Boicot a otros operadores. -/
  | boicot
  /-- e) Concertar ofertas o abstenerse en licitaciones, subastas y remates. -/
  | licitaciones
  /-- f) Condiciones desiguales concertadas. -/
  | condicionesDesiguales
  /-- g) Prestaciones adicionales atadas. -/
  | prestacionesAtadas
  /-- h) Negativa concertada de trato. -/
  | negativaDeTrato
  /-- i) Obstaculizar la entrada o permanencia de un competidor. -/
  | obstaculizarEntrada
  /-- j) Distribución o venta exclusiva. -/
  | exclusividad
  /-- k) Concertar la calidad sin norma técnica o ambiental. -/
  | calidad
  /-- l) "Otras prácticas de efecto equivalente". -/
  | otra
  deriving DecidableEq, Repr

/-- Prácticas verticales, letras a) a g) del Art. 11. -/
inductive PracticaVertical where
  | preciosDeReventa
  | discriminacion
  | represalias
  | ventaAtada
  | negativaDeTrato
  | suspenderServicioMonopolico
  | otra
  deriving DecidableEq, Repr

/-- Una práctica del Art. 11. Horizontales son "aquellas en las que intervienen operadores
económicos competidores entre sí"; verticales, aquellas en las que "intervienen operadores
económicos que participan en distintos planos de la cadena de producción, distribución o
comercialización." -/
inductive Practica where
  | horizontal (p : PracticaHorizontal)
  | vertical (p : PracticaVertical)
  deriving DecidableEq, Repr

/-- Art. 11: "Las prácticas colusorias horizontales descritas en los literales a), b), c), d) y e)
constituyen prohibiciones por su objeto anticompetitivo. Las demás prácticas colusorias distintas a
ellas deben analizarse como anticompetitivas por su efecto." Y "Las prácticas colusorias verticales
deben analizarse como anticompetitivas por su efecto." -/
def prohibidaPorObjeto : Practica → Bool
  | .horizontal .precios | .horizontal .produccion | .horizontal .reparto | .horizontal .boicot
  | .horizontal .licitaciones => true
  | _ => false

/-- Ningún acuerdo vertical está prohibido por su objeto, ni siquiera el de precios de reventa. -/
theorem vertical_siempre_por_efecto (p : PracticaVertical) :
    prohibidaPorObjeto (.vertical p) = false := by
  cases p <;> rfl

/-- Las letras del Art. 11 que solo prohíben la conducta injustificada. Horizontales: f) condiciones
desiguales "que coloquen de manera injustificada a unos competidores en situación de desventaja frente a
otros"; g) "Concertar injustificadamente la subordinación de la celebración de contratos"; h) "La negativa
concertada e injustificada"; i) "Obstaculizar de manera concertada e injustificada la entrada o
permanencia de un competidor"; j) "Concertar injustificadamente una distribución o venta exclusiva".
Verticales: b) "La discriminación injustificada de precios, condiciones o modalidades"; d) "La venta atada
o condicionada injustificada"; e) "Denegarse de modo concertado e injustificado a satisfacer las
demandas". -/
def exigeInjustificacion : Practica → Bool
  | .horizontal .condicionesDesiguales | .horizontal .prestacionesAtadas
  | .horizontal .negativaDeTrato | .horizontal .obstaculizarEntrada | .horizontal .exclusividad => true
  | .vertical .discriminacion | .vertical .ventaAtada | .vertical .negativaDeTrato => true
  | _ => false

/-- Lo prohibido por su objeto no admite justificación. -/
theorem por_objeto_no_admite_justificacion (p : Practica) (h : prohibidaPorObjeto p = true) :
    exigeInjustificacion p = false := by
  cases p with
  | horizontal q => cases q <;> simp_all [prohibidaPorObjeto, exigeInjustificacion]
  | vertical q => simp [vertical_siempre_por_efecto] at h

/-- Un posible acuerdo prohibido. -/
structure CasoDeColusion where
  practica : Practica
  /-- Cuántos operadores intervienen. -/
  operadores : Nat
  /-- La práctica tiene una justificación. -/
  justificada : Bool
  /-- Tiene por efecto impedir, restringir, falsear o eliminar la competencia. -/
  efectoProbado : Bool
  /-- Es un descuento de una práctica comercial generalmente aceptada. -/
  descuentoAceptado : Bool
  /-- El descuento se da en todos los casos con condiciones equivalentes. -/
  condicionesEquivalentes : Bool
  deriving DecidableEq, Repr

/-- Art. 11: están prohibidos "todos los acuerdos, decisiones de asociaciones o prácticas
concertadas entre dos o más operadores económicos que tengan por objeto o efecto impedir,
restringir, falsear o eliminar la competencia en todo o en parte del mercado nacional, según lo
establecido en este artículo." En las letras que piden que la conducta sea injustificada, la justificación
la saca de la prohibición.

"No se considera anticompetitivo el otorgamiento de descuentos y bonificaciones que correspondan a
prácticas comerciales generalmente aceptadas". El inciso cierra el artículo y se lee para las
prácticas horizontales y las verticales (I-3003). -/
def practicaProhibida (c : CasoDeColusion) : Bool :=
  decide (2 ≤ c.operadores) && (prohibidaPorObjeto c.practica || c.efectoProbado) &&
    !(exigeInjustificacion c.practica && c.justificada) &&
    !descuentoLicito c.descuentoAceptado c.condicionesEquivalentes

/-- Repartirse el mercado está prohibido aunque no se pruebe efecto alguno; fijar un precio de
reventa necesita la prueba del efecto. -/
example : practicaProhibida ⟨.horizontal .reparto, 2, false, false, false, false⟩ = true ∧
    practicaProhibida ⟨.vertical .preciosDeReventa, 2, false, false, false, false⟩ = false ∧
    practicaProhibida ⟨.vertical .preciosDeReventa, 2, false, true, false, false⟩ = true := by decide

/-- Una distribución exclusiva con efecto probado está prohibida si es injustificada y no lo está si
tiene justificación. Repartirse el mercado está prohibido con justificación o sin ella. -/
example : practicaProhibida ⟨.horizontal .exclusividad, 2, false, true, false, false⟩ = true ∧
    practicaProhibida ⟨.horizontal .exclusividad, 2, true, true, false, false⟩ = false ∧
    practicaProhibida ⟨.horizontal .reparto, 2, true, false, false, false⟩ = true := by decide

/-- Un operador solo no colude: su conducta se mira por el Art. 9. -/
theorem uno_solo_no_colude (c : CasoDeColusion) (h : c.operadores ≤ 1) :
    practicaProhibida c = false := by
  have : ¬ 2 ≤ c.operadores := by omega
  simp [practicaProhibida, this]

/-- Art. 11: "Los actos derivados de prácticas colusorias determinadas en resolución firme que ha
causado estado, adolecen de nulidad." -/
def actoNulo (derivaDeColusion resolucionFirme causoEstado : Bool) : Bool :=
  derivaDeColusion && resolucionFirme && causoEstado

/-! ## Art. 12: exención -/

/-- Lo que se mira para eximir un acuerdo. -/
structure Exencion where
  /-- Contribuye a mejorar la producción, la comercialización o la distribución. -/
  mejoraLaProduccion : Bool
  /-- Promueve el progreso técnico o económico. -/
  promueveElProgreso : Bool
  /-- a. "Permitan a los consumidores o usuarios participar de forma equitativa de sus ventajas". -/
  ventajasParaConsumidores : Bool
  /-- b. "No impongan restricciones que no sean indispensables". -/
  restriccionesIndispensables : Bool
  /-- c. Deja a los operadores la posibilidad de eliminar la competencia en una parte sustancial. -/
  puedeEliminarLaCompetencia : Bool
  /-- Se aplica de manera abusiva. -/
  aplicadaDeFormaAbusiva : Bool
  /-- Es contraria al objeto de la ley. -/
  contrariaAlObjeto : Bool
  deriving DecidableEq, Repr

/-- Art. 12: están exentos "los acuerdos que contribuyan a mejorar la producción o la
comercialización y distribución de bienes y servicios o a promover el progreso técnico o económico,
sin que sea necesaria autorización previa, siempre y cuando se cumplan todas las siguientes
condiciones". Las tres condiciones son las letras a, b y c. -/
def exento (e : Exencion) : Bool :=
  (e.mejoraLaProduccion || e.promueveElProgreso) && e.ventajasParaConsumidores &&
    e.restriccionesIndispensables && !e.puedeEliminarLaCompetencia

/-- Art. 12: si la conducta "no cumple con cualquiera de las condiciones establecidas en el inciso
anterior, o se aplican de manera abusiva o son contrarios al objeto de esta Ley, mediante
resolución, dispondrá la cesación correspondiente". -/
def procedeLaCesacion (e : Exencion) : Bool :=
  !exento e || e.aplicadaDeFormaAbusiva || e.contrariaAlObjeto

/-- Cumplir las tres condiciones no asegura la exención para siempre: puede cesar por abuso. -/
example : exento ⟨true, false, true, true, false, true, false⟩ = true ∧
    procedeLaCesacion ⟨true, false, true, true, false, true, false⟩ = true := by decide

/-- Lo que no se ordena cesar cumple las condiciones de la exención. -/
theorem sin_cesacion_hay_exencion (e : Exencion) (h : procedeLaCesacion e = false) :
    exento e = true := by
  simp only [procedeLaCesacion, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  exact h.1.1

/-! ## Art. 13: regla de mínimis -/

/-- Art. 13: los acuerdos del Art. 11 "no serán sancionables, cuando los operadores económicos que
por su pequeña cuota de mercado o escala de operación dentro del mercado relevante analizado, no
sean capaces de forma actual o potencial de afectar la competencia. No será aplicable la regla de
mínimis para aquellos acuerdos o prácticas restrictivas prohibidas por su objeto."

Si la cuota es pequeña y si puede afectar la competencia se mide con los criterios de la Junta de
Regulación, que la ley no da: entran como dato. -/
def aplicaMinimis (p : Practica) (cuotaOEscalaPequena capazDeAfectar : Bool) : Bool :=
  !prohibidaPorObjeto p && cuotaOEscalaPequena && !capazDeAfectar

/-- Arts. 12 y 13: un caso se puede sancionar si está prohibido y no lo salvan la exención del
Art. 12 ni la regla de mínimis. La exención que se aplica de forma abusiva o contra el objeto de la
ley no salva: el Art. 12 manda la cesación "sin perjuicio de la aplicación de medidas preventivas,
correctivas y sanciones". La exención puede alcanzar también a las prácticas prohibidas por su
objeto: el Art. 12 no las excluye, y el Art. 13 sí lo hace con su propia regla (I-3004). -/
def colusionSancionable (c : CasoDeColusion) (e : Exencion) (cuotaPequena capazDeAfectar : Bool) :
    Bool :=
  practicaProhibida c && procedeLaCesacion e && !aplicaMinimis c.practica cuotaPequena capazDeAfectar

/-- Dos negocios muy pequeños que fijan juntos el precio son sancionables igual que dos grandes. -/
theorem minimis_no_salva_al_cartel (c : CasoDeColusion) (e : Exencion) (q a : Bool)
    (h : prohibidaPorObjeto c.practica = true) :
    colusionSancionable c e q a = colusionSancionable c e false true := by
  simp [colusionSancionable, aplicaMinimis, h]

/-- El mismo acuerdo vertical, con efecto probado, deja de ser sancionable si la cuota es pequeña y
no puede afectar la competencia. -/
example :
    let c : CasoDeColusion := ⟨.vertical .ventaAtada, 2, false, true, false, false⟩
    let sinExencion : Exencion := ⟨false, false, false, false, true, false, false⟩
    colusionSancionable c sinExencion true false = false ∧
      colusionSancionable c sinExencion false true = true := by decide

end LeyesEcuador.PoderDeMercado
