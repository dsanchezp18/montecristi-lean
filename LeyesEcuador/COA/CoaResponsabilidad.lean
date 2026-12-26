import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.LOGJCC.Repeticion

/-!
# Responsabilidad extracontractual del Estado (Código Orgánico Administrativo, Arts. 330 a 344)

Autor: Daniel Sánchez

Cuándo responde el Estado por un daño, quién paga si el servicio estaba delegado o si actuaron varias
entidades, qué debe probar cada parte y hasta cuándo se cobra a la persona servidora que lo causó.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha)

/-! ## Arts. 330, 331, 334 y 337: cuándo hay responsabilidad -/

/-- Hechos de un reclamo de responsabilidad. -/
structure CasoDeDanio where
  /-- El daño viene de la Función Judicial, que tiene su propia ley. -/
  deLaFuncionJudicial : Bool
  /-- Falta o deficiencia de un servicio público o de otra prestación debida. -/
  faltaODeficiencia : Bool
  /-- La persona no tenía la obligación jurídica de soportarlo, o rompe la igualdad en las cargas
  públicas. -/
  noDebiaSoportarlo : Bool
  /-- Se deriva específica e inmediatamente de la acción u omisión. -/
  especificoEInmediato : Bool
  nexoCausal : Bool
  /-- No se pudo prever o evitar según el estado de la ciencia o la técnica. -/
  imprevisibleParaLaCiencia : Bool
  /-- Caso fortuito, fuerza mayor, culpa de la víctima o hecho de un tercero. -/
  eximente : Bool
  /-- La actuación que lo causó fue lícita. -/
  actuacionLicita : Bool
  deriving Repr, DecidableEq

/-- Art. 334: daño calificado es "aquel que la persona no tiene la obligación jurídica de soportar o
que resulte de la violación del principio de igualdad en el reparto de las cargas públicas y se
deriva específica e inmediatamente de la acción u omisión". -/
def danioCalificado (c : CasoDeDanio) : Bool := c.noDebiaSoportarlo && c.especificoEInmediato

/-- Art. 330: responden "Las instituciones del sector público, con excepción de la función judicial",
"incluso cuando estas sean lícitas". Art. 331: concurren "La falta o deficiencia en la provisión de
un servicio público", "El daño calificado" y "La existencia de un nexo causal". Art. 334: no la hay
por hechos "que no se hubiesen podido prever o evitar según el estado de los conocimientos de la
ciencia o de la técnica". Art. 337: "El caso fortuito, la fuerza mayor, la culpa de la víctima o el
hecho de un tercero son eximentes de responsabilidad." La falta o deficiencia se pide también cuando
la actuación fue lícita (I-2028). -/
def hayResponsabilidad (c : CasoDeDanio) : Bool :=
  !c.deLaFuncionJudicial && c.faltaODeficiencia && danioCalificado c && c.nexoCausal &&
    !c.imprevisibleParaLaCiencia && !c.eximente

/-- Que la administración haya actuado conforme a la ley no la libra de responder. -/
theorem la_licitud_no_exime (c : CasoDeDanio) (b : Bool) :
    hayResponsabilidad { c with actuacionLicita := b } = hayResponsabilidad c := rfl

/-! ## Arts. 330, 332 y 339: quién responde -/

/-- Cómo se presta el servicio. -/
inductive FormaDePrestacion where
  | directa
  | delegada
  deriving Repr, DecidableEq

/-- Quien responde. -/
inductive Responsable where
  | estado
  | delegatario
  deriving Repr, DecidableEq

/-- Art. 332: si presta el Estado, "la responsabilidad es de este"; si es por delegación, "la
responsabilidad es del correspondiente delegatario o concesionario y subsidiariamente del Estado".
Orden en que se cobra. -/
def ordenDeResponsables : FormaDePrestacion → List Responsable
  | .directa => [.estado]
  | .delegada => [.delegatario, .estado]

/-- El Estado siempre está en la lista: delegar cambia el orden y no lo libera. -/
theorem el_estado_siempre_responde (f : FormaDePrestacion) :
    Responsable.estado ∈ ordenDeResponsables f := by
  cases f <;> decide

/-- Lo que paga el Estado cuando el servicio está delegado: lo que no alcance a pagar la empresa. -/
def pagoSubsidiarioDelEstado (indemnizacion pagoDelDelegatario : Nat) : Nat :=
  indemnizacion - pagoDelDelegatario

/-- Art. 339: por la "gestión conjunta de varias administraciones públicas" se responde "de forma
solidaria". En los demás casos se fija "para cada administración pública atendiendo a los criterios
de competencia, interés público tutelado e intensidad de la intervención". Lo que se puede exigir a
una de ellas, con la cuota que se le fijó. -/
def exigibleAUnaEntidad (gestionConjunta : Bool) (indemnizacion cuota : Nat) : Nat :=
  if gestionConjunta then indemnizacion else min cuota indemnizacion

theorem conjunta_se_cobra_entera (i c : Nat) : exigibleAUnaEntidad true i c = i := rfl

/-! ## Art. 338: prueba -/

/-- Lo que hay que probar. -/
inductive HechoDelReclamo where
  | danio
  | nexoCausal
  | eximente
  /-- Diligencia exigible en acciones u omisiones lícitas, en actividades que no son anormalmente
  peligrosas. -/
  | diligencia
  deriving Repr, DecidableEq

/-- Art. 338: "La persona que alegue debe probar el daño sufrido y el nexo causal." A las
administraciones, delegatarias o concesionarias les corresponde "la prueba de los eximentes de
responsabilidad y la prueba de la diligencia exigible". -/
def loPruebaQuienReclama : HechoDelReclamo → Bool
  | .danio | .nexoCausal => true
  | .eximente | .diligencia => false

/-! ## Art. 340: reclamo -/

/-- Art. 340: el reclamo administrativo va "en el término de noventa días, desde el día siguiente al
de la actuación u omisión administrativa que originó el daño". -/
def reclamoDeDanioOportuno (cal : COGEP.Calendario) (actuacion reclamo : Nat) : Bool :=
  COGEP.enTermino cal 90 actuacion reclamo

set_option maxRecDepth 4000 in
/-- Noventa días hábiles sin feriados son dieciocho semanas. -/
example : reclamoDeDanioOportuno (COGEP.semanaHabil []) 0 126 = true ∧
    reclamoDeDanioOportuno (COGEP.semanaHabil []) 0 127 = false := by decide

/-! ## Arts. 333 y 344: repetición -/

/-- Art. 333: la repetición va contra quienes "generaron el daño por dolo o culpa grave". Art. 344:
procede "declarada la responsabilidad extracontractual del Estado y efectuado el pago completo de la
respectiva indemnización", y el dolo o la culpa grave "deberá ser declarada en el proceso
judicial". -/
def procedeRepetir (responsabilidadDeclarada pagoCompleto doloOCulpaGrave : Bool) : Bool :=
  responsabilidadDeclarada && pagoCompleto && doloOCulpaGrave

/-- Con culpa leve, el Estado paga y no puede cobrar a nadie. -/
theorem culpa_leve_no_se_repite (r p : Bool) : procedeRepetir r p false = false := by
  simp [procedeRepetir]

/-- Art. 344: "La acción prescribirá en cuatro años contados a partir de la fecha en que se efectuó
el pago único o el último, si se efectúo en cuotas." -/
def aniosParaRepetir : Nat := 4

/-- Fecha desde la que corre: la del último pago. `none` si no se ha pagado nada. -/
def inicioDeLaRepeticion (pagos : List Fecha) : Option Fecha := pagos.getLast?

/-- La repetición todavía se puede demandar. -/
def repeticionATiempo (feriados : List Fecha) (pagos : List Fecha) (hoy : Fecha) : Bool :=
  match inicioDeLaRepeticion pagos with
  | some f => hoy.noDespues (ultimoDiaDelPlazoEnAnios feriados f aniosParaRepetir)
  | none => false

/-- Pagar en cuotas alarga el tiempo para repetir. -/
example : repeticionATiempo [] [⟨2021, 3, 1⟩] ⟨2026, 1, 5⟩ = false ∧
    repeticionATiempo [] [⟨2021, 3, 1⟩, ⟨2023, 3, 1⟩] ⟨2026, 1, 5⟩ = true := by decide

/-- Son los mismos cuatro años de la repetición por condenas en garantías jurisdiccionales (LOGJCC,
Art. 67). -/
theorem cuatro_anios_como_en_garantias :
    12 * aniosParaRepetir = LOGJCC.mesesPrescripcionRepeticion := rfl

end LeyesEcuador.COA
