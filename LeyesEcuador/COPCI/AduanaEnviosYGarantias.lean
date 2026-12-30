import LeyesEcuador.Basico

/-!
# Reembarque, regímenes de excepción y garantías (COPCI, Arts. 162, 164 a 167, 173 y 174)

Autor: Daniel Sánchez

Cuándo cabe o es obligatorio el reembarque, qué envíos se despachan con formalidades
simplificadas, qué entra libre de tributos en la frontera y con el turista, la prenda aduanera y
las garantías. Los límites de valor y los plazos que fija el reglamento entran como dato.
-/

namespace LeyesEcuador.COPCI

/-! ## Art. 162: reembarque -/

/-- La situación de la mercancía para la que se pide el reembarque. -/
structure Reembarque where
  /-- Manifestada y en depósito temporal, sin régimen asignado. -/
  sinRegimen : Bool
  /-- El control cambió la partida y exige documentos que no se exigían e impiden importar. -/
  cambioDePartidaQueImpide : Bool
  presuncionDeDelito : Bool
  /-- De prohibida importación y fuera de las que se donan. -/
  prohibidaNoDonable : Bool
  deriving Repr, DecidableEq

/-- Art. 162: pueden reembarcarse las mercancías en espera de un régimen; las ya declaradas, si
el control cambia la clasificación y ello obstaculiza la importación. "No se autorizará el
reembarque cuando se haya configurado respecto de las mercancías presunción fundada de
delito." -/
def cabeReembarque (r : Reembarque) : Bool :=
  (r.sinRegimen || r.cambioDePartidaQueImpide || r.prohibidaNoDonable) && !r.presuncionDeDelito

theorem delito_impide_reembarque (r : Reembarque) (h : r.presuncionDeDelito = true) :
    cabeReembarque r = false := by
  simp [cabeReembarque, h]

inductive Prohibida where
  | prendasDeVestir
  | perecibles
  | materialEducativo
  | otra
  deriving Repr, DecidableEq

inductive DestinoDeLaProhibida where
  | reembarqueObligatorio
  | donacionAPoliticaSocial
  deriving Repr, DecidableEq

/-- Art. 162: "El reembarque será obligatorio en el caso de mercancías de prohibida importación,
excepto las prendas de vestir, perecibles y materiales educativos que serán donadas". Con presunción
fundada de delito el reembarque no se autoriza, y el artículo no fija otro destino. -/
def destinoDeProhibida (p : Prohibida) (presuncionDeDelito : Bool) : Option DestinoDeLaProhibida :=
  match p with
  | .otra => if presuncionDeDelito then none else some .reembarqueObligatorio
  | _ => some .donacionAPoliticaSocial

/-! ## Arts. 164 a 167: regímenes de excepción -/

inductive Despacho where
  | simplificado
  | general
  deriving Repr, DecidableEq

inductive TipoDeEnvio where
  | postal
  | courier
  deriving Repr, DecidableEq

/-- Art. 164: los paquetes postales cuyo valor en aduana "no exceda del límite que se establece
en el reglamento se despacharán mediante formalidades simplificadas"; los que lo excedan "se
sujetarán a las normas aduaneras generales". Art. 165: lo mismo para el courier, que además debe
cumplir lo que pide el reglamento. -/
def despachoDeEnvio (e : TipoDeEnvio) (limite valorEnAduana : Centavos) (cumpleReglamento : Bool) :
    Despacho :=
  match e with
  | .postal => if valorEnAduana ≤ limite then .simplificado else .general
  | .courier => if valorEnAduana ≤ limite ∧ cumpleReglamento then .simplificado else .general

theorem sobre_el_limite_es_general (e : TipoDeEnvio) (l v : Centavos) (c : Bool) (h : l < v) :
    despachoDeEnvio e l v c = .general := by
  have : ¬ v ≤ l := Nat.not_le.mpr h
  cases e <;> simp [despachoDeEnvio, this]

/-- Art. 166: entre poblaciones fronterizas se intercambian mercancías "destinadas al uso o
consumo doméstico", "libre de formalidades y del pago de tributos al comercio exterior, dentro
de los límites geográficos que fije el Servicio Nacional de Aduana". -/
def traficoFronterizoLibre (usoDomestico entrePoblacionesFronterizas dentroDeLimites : Bool) :
    Bool :=
  usoDomestico && entrePoblacionesFronterizas && dentroDeLimites

/-- Art. 167: el vehículo de uso privado del turista ingresa "libre del pago de tributos dentro
de los plazos y condiciones previstos". -/
def vehiculoDeTuristaLibre (usoPrivado esTurista cumpleCondiciones : Bool) (dia plazo : Nat) :
    Bool :=
  usoPrivado && esTurista && cumpleCondiciones && decide (dia ≤ plazo)

/-! ## Art. 173: derecho de prenda -/

/-- Un crédito sobre una mercancía sometida a la potestad aduanera. -/
inductive Credito where
  | aduanero
  | laboral
  | prendaContractual
  | otro
  deriving Repr, DecidableEq

/-- Art. 173: la aduana tiene "derecho de prenda especial y preferente sobre las mercancías
sometidas a la potestad aduanera" y "Este derecho prevalece sobre cualquier otro establecido
legal o convencionalmente." El crédito laboral va primero por el Art. 328 de la Constitución y
los privilegios del trabajador, que una ley no puede desplazar (I-3703). Un número menor cobra
antes. -/
def orden : Credito → Nat
  | .laboral => 0
  | .aduanero => 1
  | .prendaContractual => 2
  | .otro => 3

theorem aduana_antes_que_prenda : orden .aduanero < orden .prendaContractual := by decide

/-! ## Art. 174: garantías -/

inductive ClaseDeGarantia where
  | general
  | especifica
  deriving Repr, DecidableEq

/-- Art. 174: "Las Garantías Generales son aquellas que afianzan toda la actividad de una
persona" en el tráfico internacional; "Las Garantías Específicas son aquellas que afianzan una
operación aduanera o de comercio exterior particular." -/
def claseSegunAlcance (todaLaActividad : Bool) : ClaseDeGarantia :=
  if todaLaActividad then .general else .especifica

structure Garantia where
  irrevocable : Bool
  incondicional : Bool
  cobroInmediato : Bool
  admiteEjecucionParcial : Bool
  deriving Repr, DecidableEq

/-- Art. 174: "Las garantías aduaneras serán irrevocables, de ejecución total o parcial,
incondicionales y de cobro inmediato". -/
def garantiaAdmisible (g : Garantia) : Bool :=
  g.irrevocable && g.incondicional && g.cobroInmediato && g.admiteEjecucionParcial

example : garantiaAdmisible ⟨true, false, true, true⟩ = false := by decide

end LeyesEcuador.COPCI
