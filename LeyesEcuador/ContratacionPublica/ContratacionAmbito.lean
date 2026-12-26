import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoCivil.Plazos

/-!
# Ámbito, Directorio y Registro Único de Proveedores (LOSNCP, Arts. 1, 10, 13, 19, 20 y 22)

Autor: Daniel Sánchez

Quién contrata con esta Ley, cómo vota el Directorio, quién paga por inscribirse en el RUP, cuánto
dura cada suspensión y hasta cuándo se publica el plan anual.

La Ley usa las palabras "término" y "plazo". El término corre en días hábiles y el plazo en días de
calendario; aquí se cuentan con las dos cuentas del COGEP (I-2101).
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino semanaHabil)
open CodigoCivil

/-! ## Art. 1: ámbito -/

/-- Quién contrata (Art. 1, numerales 1 a 3). -/
inductive Contratante where
  /-- Numeral 1: organismo del sector público del Art. 225 de la Constitución. -/
  | sectorPublico
  /-- Numerales 2 y 3: corporación, fundación, sociedad civil o compañía mercantil que posee o
  administra bienes o fondos del Estado, con la participación estatal en su capital o en los
  recursos que se le asignan. -/
  | privadoConBienesDelEstado (participacionEstatal capital : Nat)
  /-- Numeral 2, letra a: corporación, fundación o sociedad civil integrada mayoritariamente por
  entidades del Estado. -/
  | integradaPorElEstado
  | otro
  deriving Repr, DecidableEq

/-- Art. 1, numerales 2 y 3: la Ley alcanza a la persona privada cuyo capital "esté integrado en el
cincuenta (50%) por ciento o más con participación estatal; y en general toda contratación en que se
utilice, en cada caso, recursos públicos en más del cincuenta (50%) por ciento del costo del
respectivo contrato." El primer 50 % se cumple con la mitad exacta y el segundo no (I-2102). Fuera
del modelo quedan las exclusiones expresas del mismo artículo: compras de innovación con capital de
riesgo público, asociaciones público-privadas y lo que otra ley exceptúe. -/
def dentroDelAmbito (c : Contratante) (recursosPublicos costoDelContrato : Nat) : Bool :=
  match c with
  | .sectorPublico => true
  | .integradaPorElEstado => true
  | .privadoConBienesDelEstado p k =>
      (decide (0 < k) && decide (50 * k ≤ 100 * p)) ||
        decide (50 * costoDelContrato < 100 * recursosPublicos)
  | .otro => decide (50 * costoDelContrato < 100 * recursosPublicos)

/-- La mitad exacta basta en el capital de una compañía y no basta en el costo de un contrato. -/
example : dentroDelAmbito (.privadoConBienesDelEstado 50 100) 0 1000 = true ∧
    dentroDelAmbito .otro 500 1000 = false ∧ dentroDelAmbito .otro 501 1000 = true := by decide

/-- Art. 1: queda excluida la compra que "individualmente o en su sumatoria, lleguen hasta a un monto
máximo equivalente a USD 20.000 dólares de los Estados Unidos de América por periodo fiscal, que
realicen las entidades cooperantes con proveedores del Estado." `anteriores` son las compras del
mismo período fiscal. -/
def compraDeCooperanteExcluida (anteriores : List Centavos) (compra : Centavos) : Bool :=
  decide (anteriores.sum + compra ≤ usd 20000)

example : compraDeCooperanteExcluida [usd 12000] (usd 8000) = true := by decide
example : compraDeCooperanteExcluida [usd 12000] (usd 8001) = false := by decide

/-- Partir una compra en varias no la saca del límite: cuenta la suma. -/
theorem partir_no_excluye (previas partes : List Centavos) (compra : Centavos) :
    compraDeCooperanteExcluida (previas ++ partes) compra =
      compraDeCooperanteExcluida previas (partes.sum + compra) := by
  simp [compraDeCooperanteExcluida, List.sum_append, Nat.add_assoc]

/-! ## Art. 10: Directorio -/

/-- Art. 10: número de miembros, del numeral 1 al 9. -/
def miembrosDelDirectorio : Nat := 9

/-- Art. 10, numeral 1: "El Presidente de la República, o su delegado, quien lo presidirá y tendrá
voto dirimente". Resultado de una votación con `aFavor` y `enContra` votos, contando el del
presidente. La Ley no fija el quórum ni la mayoría: se toma la simple de los votos emitidos y el voto
dirimente decide solo el empate (I-2103). -/
def directorioAprueba (aFavor enContra : Nat) (presidenteAFavor : Bool) : Bool :=
  decide (enContra < aFavor) || (decide (aFavor = enContra) && presidenteAFavor)

/-- Si votan los nueve no puede haber empate y el voto dirimente no cambia nada. -/
theorem con_nueve_votos_no_hay_empate (f c : Nat) (h : f + c = miembrosDelDirectorio) (p : Bool) :
    directorioAprueba f c p = decide (c < f) := by
  have : f ≠ c := by simp only [miembrosDelDirectorio] at h; omega
  simp [directorioAprueba, this]

example : directorioAprueba 4 4 true = true ∧ directorioAprueba 4 4 false = false := by decide

/-! ## Art. 13: entrega de información al SERCOP -/

/-- Art. 13: la información se entrega "en forma obligatoria y gratuita en un término máximo de cinco
(5) días de producida la solicitud." -/
def informacionATiempo (cal : Calendario) (solicitud entrega : Nat) : Bool :=
  enTermino cal 5 solicitud entrega

/-! ## Art. 19: inscripción en el RUP -/

/-- Art. 19: el proveedor actualiza sus datos "dentro del término de diez (10) días posterior a la
fecha en la cual ocurrió la detección" y, si cambia algo, "dentro del mismo plazo contado desde la
ocurrencia del hecho." El "mismo plazo" son otra vez diez días hábiles (I-2101). -/
def actualizacionATiempo (cal : Calendario) (hecho actualizacion : Nat) : Bool :=
  enTermino cal 10 hecho actualizacion

/-- Un hecho del lunes 0 se informa hasta el lunes 14; el martes 15 ya es tarde. -/
example : actualizacionATiempo (semanaHabil []) 0 14 = true ∧
    actualizacionATiempo (semanaHabil []) 0 15 = false := by decide

/-- Entregar la información o actualizar los datos el mismo día es hacerlo a tiempo. -/
example : informacionATiempo (semanaHabil []) 0 0 = true ∧
    actualizacionATiempo (semanaHabil []) 0 0 = true := by decide

/-- Clase de proveedor para los pagos del RUP. -/
inductive ClaseDeProveedor where
  | economiaPopularYSolidaria
  | artesano
  | microempresa
  | agriculturaFamiliarCampesina
  | pequenaEmpresa
  | medianaEmpresa
  | granEmpresa
  | otro
  deriving Repr, DecidableEq

/-- Art. 19: "Los actores de la economía popular y solidaria, artesanos, las microempresas; así como,
los pertenecientes a la agricultura familiar campesina estarán exentos del pago de los derechos de
inscripción, tarifas y contribuciones". La pequeña empresa sí paga, aunque el Art. 35 la prefiere en
el mismo nivel que a la micro. -/
def exentoDePagosDelRUP : ClaseDeProveedor → Bool
  | .economiaPopularYSolidaria => true
  | .artesano => true
  | .microempresa => true
  | .agriculturaFamiliarCampesina => true
  | _ => false

/-! ## Art. 20: suspensión en el RUP -/

/-- Causas de suspensión con tiempo propio o que duran mientras exista la causa (Art. 20). -/
inductive CausaDeSuspension where
  /-- Numeral 1. -/
  | contratistaIncumplido
  /-- Numeral 1. -/
  | adjudicatarioFallido
  /-- Numeral 3: consultor inhabilitado por el Art. 113. -/
  | consultorPorSusEstudios
  /-- Numerales 2, 4, 5, 6 y 7: dura hasta que se supere la causa. -/
  | mientrasDureLaCausa
  /-- Inciso final: documentación falsa declarada en sentencia ejecutoriada de última instancia. -/
  | documentacionFalsaConSentencia
  deriving Repr, DecidableEq

/-- Cuánto dura una suspensión. -/
inductive DuracionDeSuspension where
  | anios (n : Nat)
  | hastaSuperarla
  | definitiva
  deriving Repr, DecidableEq

/-- Art. 20, numeral 1: "Ser declarado contratista incumplido o adjudicatario fallido, durante el
tiempo de cinco (5) años y tres (3) años, respectivamente". Los años del consultor son los del Art.
113: "el consultor sea suspendido del RUP por el plazo de cinco (5) años". Y: "Es causa de suspensión
definitiva de un proveedor en el RUP haber utilizado y entregado para su registro documentación
falsa". -/
def duracionDeLaSuspension : CausaDeSuspension → DuracionDeSuspension
  | .contratistaIncumplido => .anios 5
  | .adjudicatarioFallido => .anios 3
  | .consultorPorSusEstudios => .anios 5
  | .mientrasDureLaCausa => .hastaSuperarla
  | .documentacionFalsaConSentencia => .definitiva

/-- Art. 20: los años van "contados a partir de la inscripción de la resolución de terminación
unilateral del contrato o de la resolución con la que se declare adjudicatario fallido". Suspendido
el día `hoy`, con la causa todavía presente o no. El último día del plazo cuenta entero (Art. 33 del
Código Civil). -/
def suspendidoEnElRUP (causa : CausaDeSuspension) (inscripcion hoy : Fecha)
    (laCausaSigue : Bool) : Bool :=
  match duracionDeLaSuspension causa with
  | .anios n => decide (inscripcion.ordinal ≤ hoy.ordinal) &&
      decide (hoy.ordinal ≤ (finPlazoAnios inscripcion n).ordinal)
  | .hastaSuperarla => laCausaSigue
  | .definitiva => decide (inscripcion.ordinal ≤ hoy.ordinal)

example : suspendidoEnElRUP .contratistaIncumplido ⟨2026, 3, 10⟩ ⟨2031, 3, 10⟩ false = true := by
  decide
/-- "Una vez superadas las causas o los tiempos de sanción", el SERCOP rehabilita de forma automática
(Art. 20). -/
example : suspendidoEnElRUP .contratistaIncumplido ⟨2026, 3, 10⟩ ⟨2031, 3, 11⟩ false = false := by
  decide
/-- El adjudicatario fallido vuelve dos años antes que el contratista incumplido. -/
example : suspendidoEnElRUP .adjudicatarioFallido ⟨2026, 3, 10⟩ ⟨2029, 3, 11⟩ false = false := by
  decide

/-- La suspensión definitiva no se levanta aunque el proveedor corrija su registro. -/
theorem suspension_definitiva_no_caduca (i h : Fecha) (c : Bool) (hh : i.ordinal ≤ h.ordinal) :
    suspendidoEnElRUP .documentacionFalsaConSentencia i h c = true := by
  simp [suspendidoEnElRUP, duracionDeLaSuspension, hh]

/-- Art. 20: en un consorcio, las sanciones "recaerán sobre el procurador común y todos los
consorciados o partícipes." Basta un consorcio sancionado para que quede suspendido cada miembro. -/
def alcanzadoPorLaSancionDelConsorcio (sancionados : List (List Nat)) (proveedor : Nat) : Bool :=
  sancionados.any (·.contains proveedor)

example : alcanzadoPorLaSancionDelConsorcio [[1, 2, 3]] 3 = true := by decide

/-! ## Art. 22: Plan Anual de Contratación -/

/-- Art. 22: el PAC "se elaborará y publicará a través del Portal de Contratación Pública hasta el 15
de enero de cada año." -/
def pacPublicadoATiempo (anioFiscal : Nat) (publicacion : Fecha) : Bool :=
  decide (publicacion.ordinal ≤ (Fecha.mk anioFiscal 1 15).ordinal)

example : pacPublicadoATiempo 2027 ⟨2027, 1, 15⟩ = true ∧
    pacPublicadoATiempo 2027 ⟨2027, 1, 16⟩ = false := by decide

end LeyesEcuador.ContratacionPublica
