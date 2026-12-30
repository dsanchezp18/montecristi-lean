import LeyesEcuador.CodigoTributario.PlazosTributarios

/-!
# Control aduanero y control posterior (COPCI, Arts. 144.1 a innumerado-tras-146-1)

Autor: Daniel Sánchez

La inspección no intrusiva de la carga perfilada como riesgosa, el control posterior de las
declaraciones, la declaración sustitutiva, las auditorías a los regímenes especiales y los motivos
para iniciar un procedimiento sobre mercancías.

Los tres plazos de cinco años del Art. 145 arrancan de fechas distintas: el control posterior,
del pago; la sustitutiva, de la aceptación; la auditoría, de la declaración. Los plazos de años se
cuentan con `sumarAnios` del Código Tributario. El Art. 146 solo define los perfiles de riesgo.
-/

namespace LeyesEcuador.COPCI

open CodigoTributario (Fecha sumarAnios)

/-! ## Art. 144.1: inspección no intrusiva -/

/-- El paso por la zona primaria. -/
inductive Paso where
  | ingreso
  | salida
  deriving Repr, DecidableEq

/-- Art. 144.1: "Todas las mercancías, unidades de carga y los medios de transporte que hayan sido
perfiladas como riesgosas, serán sometidos a revisión a través de equipos de inspección no
intrusiva previo al ingreso y salida de zona primaria aduanera". La obligación es la misma al
entrar y al salir. -/
def requiereInspeccionNoIntrusiva (perfiladaComoRiesgosa : Bool) (_ : Paso) : Bool :=
  perfiladaComoRiesgosa

theorem inspeccion_en_ambos_pasos (r : Bool) :
    requiereInspeccionNoIntrusiva r .ingreso = requiereInspeccionNoIntrusiva r .salida := rfl

/-! ## Art. 145: control posterior -/

/-- Art. 145: "Dentro del plazo de cinco años contados desde la fecha de pago de los tributos al
comercio exterior el Servicio Nacional de Aduana del Ecuador podrá someter a verificación las
declaraciones aduaneras". -/
def puedeVerificar (pago hoy : Fecha) : Bool := hoy.noDespues (sumarAnios pago 5)

/-- Lo que se sabe de una declaración sustitutiva que se quiere presentar. -/
structure Sustitutiva where
  deBuenaFe : Bool
  valorAnterior : Centavos
  valorNuevo : Centavos
  yaHuboRectificacionPorElMismoMotivo : Bool
  controlPosteriorIniciado : Bool
  deriving Repr, DecidableEq

/-- Art. 145: el sujeto pasivo corrige errores "de buena fe en las declaraciones aduaneras cuando
éstos impliquen una mayor recaudación o inclusive si no modifican el valor a pagar, dentro del
plazo de cinco años contados desde la aceptación de la declaración, siempre que la administración
no hubiese emitido una rectificación de tributos por el mismo motivo o no se hubiere iniciado
formalmente el proceso control posterior". Las dos condiciones finales se exigen juntas
(I-3700). -/
def puedeSustituir (s : Sustitutiva) (aceptacion hoy : Fecha) : Bool :=
  s.deBuenaFe && decide (s.valorAnterior ≤ s.valorNuevo) &&
    hoy.noDespues (sumarAnios aceptacion 5) && !s.yaHuboRectificacionPorElMismoMotivo &&
    !s.controlPosteriorIniciado

/-- La declaración sustitutiva nunca sirve para pagar menos. -/
theorem sustitutiva_no_rebaja (s : Sustitutiva) (a h : Fecha)
    (hp : puedeSustituir s a h = true) : s.valorAnterior ≤ s.valorNuevo := by
  simp only [puedeSustituir, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1.1.1.2

/-- Art. 145: con el control posterior formalmente iniciado ya no cabe sustitutiva. -/
theorem control_iniciado_cierra (s : Sustitutiva) (a h : Fecha)
    (hc : s.controlPosteriorIniciado = true) : puedeSustituir s a h = false := by
  simp [puedeSustituir, hc]

/-- Aceptada el 10 de marzo de 2026 y pagada el 20: el 15 de marzo de 2031 la aduana todavía
puede verificar y el importador ya no puede sustituir. -/
example : puedeVerificar ⟨2026, 3, 20⟩ ⟨2031, 3, 15⟩ = true ∧
    puedeSustituir ⟨true, usd 100, usd 120, false, false⟩ ⟨2026, 3, 10⟩ ⟨2031, 3, 15⟩ = false := by
  decide

/-- Art. 145: las auditorías a los regímenes especiales caben "dentro de un plazo de cinco años
contados a partir de la fecha de la declaración aduanera". -/
def puedeAuditarRegimenEspecial (declaracion hoy : Fecha) : Bool :=
  hoy.noDespues (sumarAnios declaracion 5)

/-- Art. 145: si hay diferencias "a favor del sujeto activo, se procederá a la rectificación
respectiva". Lo que se cobra por la rectificación; una diferencia a favor del importador no la
activa. -/
def diferenciaARectificar (declarado debido : Centavos) : Centavos := debido - declarado

example : diferenciaARectificar (usd 800) (usd 1000) = usd 200 ∧
    diferenciaARectificar (usd 1000) (usd 800) = 0 := by decide

/-! ## Art. innumerado tras el 146: procedimientos sobre bienes sujetos a la potestad -/

/-- Las razones que enumera el artículo. -/
inductive Razon where
  | ordenPublico
  | interesSocialONacional
  | seguridadOVidaYSalud
  | patrimonio
  | propiedadIntelectualOComercial
  /-- Una razón que este artículo no enumera; otras normas pueden habilitar el procedimiento. -/
  | otra
  deriving Repr, DecidableEq

/-- Art. innumerado-tras-146-1: "Por razones de orden público, interés social o nacional,
seguridad o protección de la vida y salud de las personas, plantas o animales, protección del
patrimonio artístico, cultural, histórico o arqueológico nacional o protección de la propiedad
intelectual y comercial, el Servicio Nacional de Aduana del Ecuador podrá iniciar los
procedimientos administrativos". Dice qué razones habilita este artículo, sin excluir las de
otras normas. -/
def habilitaProcedimiento : Razon → Bool
  | .otra => false
  | _ => true

end LeyesEcuador.COPCI
