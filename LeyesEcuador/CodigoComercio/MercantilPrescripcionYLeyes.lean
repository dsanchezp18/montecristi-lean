import LeyesEcuador.Basico
import LeyesEcuador.CodigoComercio.MercantilVencimientoPago

/-!
# Copias, alteraciones, prescripción, días feriados y ley aplicable (Código de Comercio, Arts. 175 y 177 a 183)

Autor: Daniel Sánchez

El recurso contra quienes endosaron una copia, lo que obliga una letra alterada, los cinco años de
la prescripción, el cómputo de los plazos y la ley de la capacidad. La copia es la de la última
reforma del 13-X-2025.
-/

namespace LeyesEcuador.CodigoComercio

open COGEP (Calendario)

/-- Art. 175: si quien tiene el original se niega a entregarlo, el portador de la copia no acciona
contra los endosantes de la copia "sino después de haber hecho constar, por medio de un protesto,
que ha pedido el original y no le ha sido entregado." -/
def accionaContraEndosantesDeLaCopia (originalEntregado protestoDeLaNegativa : Bool) : Bool :=
  originalEntregado || protestoDeLaNegativa

example : accionaContraEndosantesDeLaCopia false false = false := by decide

/-- Art. 177: "La falsificación de una firma, aun cuando sea la del girador o del aceptante, no afecta
en nada la validez de las demás firmas." -/
def firmaValidaPeseAFalsificacion (firmaValida _otraFalsificada : Bool) : Bool := firmaValida

theorem la_falsedad_ajena_no_afecta (v a b : Bool) :
    firmaValidaPeseAFalsificacion v a = firmaValidaPeseAFalsificacion v b := rfl

/-- Art. 178: tras una alteración, "los signatarios posteriores a dicha alteración se obligan según
los términos del texto alterado, y los firmantes anteriores, según los términos del texto
original". -/
def importeQueObliga {α : Type} (textoOriginal textoAlterado : α) (firmoDespues : Bool) : α :=
  if firmoDespues then textoAlterado else textoOriginal

example : importeQueObliga (usd 100) (usd 900) false = usd 100 := rfl
example : importeQueObliga (usd 100) (usd 900) true = usd 900 := rfl

/-! ## Arts. 179 y 180: la prescripción -/

inductive AccionPrescriptible where
  | contraElAceptante
  | portadorContraEndosantesYGirador
  | entreEndosantes
  | enriquecimientoSinCausa
  deriving Repr, DecidableEq

/-- Los hechos desde los que corre cada término, como números de día. -/
structure HechosDeLaLetra where
  vencimiento : Nat
  protesto : Option Nat
  sinGastos : Bool
  protestoExigido : Bool
  reembolso : Option Nat
  demanda : Option Nat
  perdidaDeLaCambiaria : Nat
  deriving Repr, DecidableEq

/-- Art. 179: las acciones contra el aceptante prescriben en cinco años desde el vencimiento; las del
portador contra endosantes y girador, "a partir de la fecha del protesto levantado en tiempo útil o de
la fecha del vencimiento en caso de la cláusula de devolución sin gastos"; las de los endosantes,
desde que reembolsó o fue demandado, "lo que ocurra primero"; y la de enriquecimiento, "desde el día
en que se perdió la acción cambiaria." Si el protesto no se exigía ni se hizo, la del portador corre
desde el vencimiento (I-4623). -/
def inicioDeLaPrescripcion (a : AccionPrescriptible) (h : HechosDeLaLetra) : Option Nat :=
  match a with
  | .contraElAceptante => some h.vencimiento
  | .portadorContraEndosantesYGirador =>
      if h.sinGastos then some h.vencimiento
      else h.protesto.or (if h.protestoExigido then none else some h.vencimiento)
  | .entreEndosantes =>
      match h.reembolso, h.demanda with
      | some r, some d => some (min r d)
      | some r, none => some r
      | none, d => d
  | .enriquecimientoSinCausa => some h.perdidaDeLaCambiaria

def aniosDePrescripcionCambiaria : Nat := 5

def accionCambiariaPrescrita (aniosDesdeElInicio : Nat) : Bool :=
  decide (aniosDePrescripcionCambiaria ≤ aniosDesdeElInicio)

example : accionCambiariaPrescrita 4 = false ∧ accionCambiariaPrescrita 5 = true := by decide
example : inicioDeLaPrescripcion .entreEndosantes ⟨0, none, true, false, some 9, some 7, 0⟩ =
    some 7 := by decide

/-- Art. 180: "La interrupción de la prescripción sólo tiene efecto contra la persona con respecto a
quien se ha efectuado la interrupción." -/
def interrumpidaPara (personaInterrumpida persona : Nat) : Bool := persona == personaInterrumpida

theorem la_interrupcion_es_personal (a b : Nat) (h : b ≠ a) : interrumpidaPara a b = false := by
  simp [interrumpidaPara, h]

/-! ## Arts. 181 y 182: feriados y cómputo -/

/-- Art. 181: el pago de la letra que vence en feriado "no podrá exigirse sino el primer día hábil
siguiente" y, cuando el último día de un término es feriado, "se prorrogará el plazo hasta el primer
día hábil siguiente a la expiración del término. Los días feriados intermedios quedarán comprendidos
en el cómputo del término." -/
def ultimoDiaDelTerminoCambiario (cal : Calendario) (partida dias : Nat) : Nat :=
  primerDiaHabilDesde cal 30 (partida + dias)

/-- Art. 182: "Los plazos legales o convencionales no comprenden el día que les sirve de punto de
partida. No se admite ningún día de gracia, legal ni judicial." Art. 181: los actos "sólo podrán
efectuarse en días hábiles." -/
def enPlazoCambiario (cal : Calendario) (partida dias acto : Nat) : Bool :=
  cal acto && decide (acto ≤ ultimoDiaDelTerminoCambiario cal partida dias)

/-- Partida el lunes (día 0), cinco días: vence el sábado (día 5) y se prorroga al lunes (día 7). El
fin de semana intermedio cuenta. -/
example : ultimoDiaDelTerminoCambiario (COGEP.semanaHabil []) 0 5 = 7 := by decide
example : ultimoDiaDelTerminoCambiario (COGEP.semanaHabil []) 0 4 = 4 := by decide
example : enPlazoCambiario (COGEP.semanaHabil []) 0 4 5 = false := by decide

/-! ## Art. 183: la capacidad -/

/-- Art. 183: la capacidad se rige por la ley nacional de la persona, pero el incapaz según ella queda
"válidamente obligada si se hubiere comprometido en el territorio de un Estado conforme a cuya
legislación sería capaz." La ley nacional ya incluye el reenvío. -/
def obligadoPorLaLetra (capazSegunLeyAplicable capazDondeSeComprometio : Bool) : Bool :=
  capazSegunLeyAplicable || capazDondeSeComprometio

example : obligadoPorLaLetra false true = true := by decide
example : obligadoPorLaLetra false false = false := by decide

end LeyesEcuador.CodigoComercio
