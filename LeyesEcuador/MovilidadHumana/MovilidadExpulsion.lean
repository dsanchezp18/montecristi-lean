import LeyesEcuador.COIP.COIPAudienciasPlazos
import LeyesEcuador.MovilidadHumana.MovilidadDeportacion

/-!
# Seguridad, grave conmoción interna y expulsión (Ley Orgánica de Movilidad Humana, Arts. 141A, 141B y 147)

Autor: Daniel Sánchez

La deportación por amenaza o riesgo, la deportación durante una grave conmoción interna, con cuarenta años sin poder
volver, y la expulsión que sigue a una condena penal.

El Art. 147 y el Art. 61 del Código Orgánico Integral Penal regulan la misma expulsión con excepciones distintas. La lectura
elegida está en I-3123.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025, que agregó los Arts. 141A y 141B y cambió el 147 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Art. 141A: amenaza o riesgo -/

/-- Art. 141A: el procedimiento "comprenderá una audiencia única y simplificada, que deberá ser convocada y efectuada dentro de
un plazo no superior a veinticuatro" horas, "garantizando el derecho a la defensa". -/
def audienciaPorAmenazaValida (horas : Nat) (defensaGarantizada : Bool) : Bool :=
  decide (horas ≤ 24) && defensaGarantizada

example : audienciaPorAmenazaValida 24 true = true ∧ audienciaPorAmenazaValida 25 true = false := by decide

/-! ## Art. 141B: grave conmoción interna -/

/-- Situación penal de una persona extranjera privada de libertad. -/
structure PrivadaDeLibertad where
  conmocionVigente : Bool
  /-- El caso está entre los que determina el ente rector de la seguridad ciudadana. -/
  casoDeterminado : Bool := true
  delitoConPenaPrivativa : Bool := true
  prisionPreventiva : Bool := false
  condenaEjecutoriada : Bool := false
  penaCumplida : Bool := false
  deriving DecidableEq, Repr

/-- Art. 141B: la persona privada de libertad se deporta mientras dure la conmoción "en los casos en que determine el ente rector
de la seguridad ciudadana, protección interna y orden público". Vale para "cualquier delito sancionado con pena privativa de
libertad; y no se requerirá sentencia condenatoria ejecutoriada, o que se haya cumplido parcial o totalmente la pena; sin embargo,
será necesario al menos que se encuentre dictada prisión preventiva". Quien ya tiene condena cumple ese mínimo. -/
def deportablePorConmocion (p : PrivadaDeLibertad) : Bool :=
  p.conmocionVigente && p.casoDeterminado && p.delitoConPenaPrivativa && (p.prisionPreventiva || p.condenaEjecutoriada)

/-- Basta la prisión preventiva: se puede deportar sin sentencia. Fuera de la conmoción, no. -/
example : deportablePorConmocion { conmocionVigente := true, prisionPreventiva := true } = true ∧
    deportablePorConmocion { conmocionVigente := false, prisionPreventiva := true } = false ∧
    deportablePorConmocion { conmocionVigente := true } = false := by decide

/-- Haber cumplido o no la pena no cambia nada. -/
theorem pena_cumplida_no_importa (p : PrivadaDeLibertad) (b : Bool) :
    deportablePorConmocion { p with penaCumplida := b } = deportablePorConmocion p := rfl

/-- Lo que pasa si la persona regresa. -/
structure ConsecuenciaDelRegreso where
  cometeDelito : Bool
  vuelveACumplirLaPena : Bool
  objetivoDeCaptura : Bool
  deriving DecidableEq, Repr

/-- Art. 141B: "queda prohibida de retornar a territorio ecuatoriano por un plazo de cuarenta años". Si regresa antes, "comete el
delito de incumplimiento de decisiones legítimas de autoridad competente, además volverá a cumplir la pena privativa de libertad
si es que ya fue emitida una sentencia condenatoria ejecutoriada y si la pena no está prescrita". Si la conmoción sigue, es
objetivo de captura inmediata. -/
def regresoTrasConmocion (diasDesdeLaSalida : Nat) (condenaEjecutoriada penaPrescrita conmocionVigente : Bool) :
    ConsecuenciaDelRegreso :=
  let antes := decide (diasDesdeLaSalida < diasDeAnios 40)
  ⟨antes, antes && condenaEjecutoriada && !penaPrescrita, antes && conmocionVigente⟩

/-- El plazo de cuarenta años es el dato que el Art. 633.1 del Código Orgánico Integral Penal toma de esta ley: quien vuelve antes
cumple la pena suspendida, y quien espera los cuarenta años la tiene extinguida. -/
theorem suspension_de_la_pena :
    (regresoTrasConmocion (diasDeAnios 39) true false false).vuelveACumplirLaPena = true ∧
      COIP.estadoTrasDeportacion true false = .seEjecuta ∧
      (regresoTrasConmocion (diasDeAnios 40) true false false).vuelveACumplirLaPena = false ∧
      COIP.estadoTrasDeportacion false true = .extinguida := by decide

/-! ## Art. 147: expulsión judicial -/

/-- Situación de la persona condenada antes de la infracción. -/
structure PersonaPorExpulsar where
  penaCumplida : Bool := true
  /-- Días de matrimonio o unión de hecho con una persona ecuatoriana antes de la infracción. -/
  diasDeUnionConEcuatoriana : Option Nat := none
  hijosEcuatorianos : Bool := false
  /-- Necesita protección internacional o por razones humanitarias. -/
  proteccionInternacionalOHumanitaria : Bool := false
  /-- Padre o madre ecuatorianos, o padre, madre o hijos extranjeros que residen en el país. -/
  otroVinculoDePrimerGrado : Bool := false
  /-- Días de matrimonio o unión de hecho con una persona extranjera residente antes de la infracción. -/
  diasDeUnionConResidente : Option Nat := none
  graveConmocion : Bool := false
  /-- Alguno de los delitos que excluye el Art. 61 del Código Orgánico Integral Penal, o una amenaza o riesgo para el Estado
  determinado por la autoridad competente. -/
  delitoExcluidoPorCOIP : Bool := false
  deriving DecidableEq, Repr

/-- Art. 147: "No se dispondrá la expulsión en los casos en que la persona extranjera, con anterioridad a la fecha del cometimiento
de la infracción, haya contraído matrimonio, se le haya reconocido una unión de hecho con una persona ecuatoriana o tenga hijas o
hijos ecuatorianos." No pide un tiempo mínimo. En grave conmoción interna "no se aplicará lo previsto en el inciso anterior". -/
def exceptuadaPorArt147 (p : PersonaPorExpulsar) : Bool :=
  !p.graveConmocion && (p.diasDeUnionConEcuatoriana.isSome || p.hijosEcuatorianos)

/-- La excepción del Art. 61 del Código Orgánico Integral Penal para la misma persona. Cubre además a quien necesita protección
internacional o humanitaria y los vínculos con personas extranjeras residentes, y tampoco vale en grave conmoción interna. -/
def exceptuadaPorCOIP (p : PersonaPorExpulsar) : Bool :=
  let excluido := p.delitoExcluidoPorCOIP || p.graveConmocion
  COIP.expulsionExceptuada p.proteccionInternacionalOHumanitaria (p.hijosEcuatorianos || p.otroVinculoDePrimerGrado)
      p.diasDeUnionConEcuatoriana excluido ||
    COIP.expulsionExceptuada false false p.diasDeUnionConResidente excluido

/-- Las dos leyes chocan con un matrimonio de menos de dos años y con los delitos que el Código excluye: el Art. 147 impide la
expulsión y el Código no. -/
theorem choque_con_el_coip :
    exceptuadaPorArt147 { diasDeUnionConEcuatoriana := some 365 } = true ∧
      exceptuadaPorCOIP { diasDeUnionConEcuatoriana := some 365 } = false ∧
      exceptuadaPorArt147 { hijosEcuatorianos := true, delitoExcluidoPorCOIP := true } = true ∧
      exceptuadaPorCOIP { hijosEcuatorianos := true, delitoExcluidoPorCOIP := true } = false := by decide

/-- Con hijas, hijos, cónyuge o pareja ecuatorianos, el Art. 147 protege en todos los casos en que protege el Código. -/
theorem art147_protege_mas_a_la_familia_ecuatoriana (p : PersonaPorExpulsar)
    (hp : p.proteccionInternacionalOHumanitaria = false) (hv : p.otroVinculoDePrimerGrado = false)
    (hr : p.diasDeUnionConResidente = none) (h : exceptuadaPorCOIP p = true) : exceptuadaPorArt147 p = true := by
  rcases p with ⟨a, u, hijos, i, v, r, g, d⟩
  simp only at hp hv hr
  subst hp hv hr
  cases u <;> cases hijos <;> cases g <;> cases d <;>
    simp_all [exceptuadaPorCOIP, exceptuadaPorArt147, COIP.expulsionExceptuada]

/-- En los demás casos solo protege el Código: la protección internacional, el vínculo con el padre o la madre y la unión de dos
años con una persona residente no están en el Art. 147. -/
theorem coip_protege_a_otras_personas :
    exceptuadaPorCOIP { proteccionInternacionalOHumanitaria := true } = true ∧
      exceptuadaPorArt147 { proteccionInternacionalOHumanitaria := true } = false ∧
      exceptuadaPorCOIP { otroVinculoDePrimerGrado := true } = true ∧
      exceptuadaPorArt147 { otroVinculoDePrimerGrado := true } = false ∧
      exceptuadaPorCOIP { diasDeUnionConResidente := some 730 } = true ∧
      exceptuadaPorCOIP { diasDeUnionConResidente := some 729 } = false ∧
      exceptuadaPorArt147 { diasDeUnionConResidente := some 730 } = false := by decide

/-- Si procede la expulsión. Art. 147: es para quien "ha cumplido una pena privativa de la libertad"; en grave conmoción no hace
falta. Basta que la proteja una de las dos leyes: la familia ecuatoriana se rige por el Art. 147 y los demás casos, por el Código
(I-3123, I-3128). -/
def procedeExpulsion (p : PersonaPorExpulsar) : Bool :=
  (p.penaCumplida || p.graveConmocion) && !exceptuadaPorArt147 p && !exceptuadaPorCOIP p

/-- Días que la persona expulsada no puede volver. Art. 147: "quedando prohibido su retorno al Ecuador por un lapso de diez años
según lo establece la ley penal". En grave conmoción, el Art. 141 fija cuarenta. -/
def diasSinVolverTrasExpulsion (graveConmocion : Bool) : Nat := if graveConmocion then diasDeAnios 40 else diasDeAnios 10

/-- Los diez años son los mismos del Art. 61 del Código Orgánico Integral Penal, y los de la deportación por condena penal. -/
theorem diez_anios_en_las_dos_leyes :
    diasSinVolverTrasExpulsion false = COIP.prohibicionRetorno ∧
      diasSinVolverTrasExpulsion false = diasSinReingresar .condenaPenal false := by decide

example : procedeExpulsion {} = true ∧ procedeExpulsion { hijosEcuatorianos := true } = false ∧
    procedeExpulsion { hijosEcuatorianos := true, graveConmocion := true } = true := by decide

/-- La protección internacional impide la expulsión, salvo por un delito excluido o en grave conmoción. -/
example : procedeExpulsion { proteccionInternacionalOHumanitaria := true } = false ∧
    procedeExpulsion { otroVinculoDePrimerGrado := true } = false ∧
    procedeExpulsion { diasDeUnionConResidente := some 730 } = false ∧
    procedeExpulsion { proteccionInternacionalOHumanitaria := true, delitoExcluidoPorCOIP := true } = true ∧
    procedeExpulsion { proteccionInternacionalOHumanitaria := true, graveConmocion := true } = true := by decide

end LeyesEcuador.MovilidadHumana
