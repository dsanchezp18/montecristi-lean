import LeyesEcuador.CodigoAmbiente.GestionProcedimientoYMultas
import LeyesEcuador.CodigoAmbiente.GestionRegularizacion

/-!
# Infracciones y sanciones ambientales (COAM, Arts. 316 a 320)

Autor: Daniel Sánchez

Art. 317:

> Las siguientes infracciones se considerarán graves y se les aplicará, además de la multa
> económica

Cada numeral de los Arts. 317 y 318 remite a las sanciones del Art. 320; aquí está la tabla. Lean
prueba que ninguna infracción remite a una sanción que el Art. 320 no tenga.
-/

namespace LeyesEcuador.CodigoAmbiente

/-! ## Arts. 316 a 318: gravedad y sanciones adicionales -/

/-- Cuántos numerales tiene cada lista. Art. 316: siete; Art. 317: veintidós; Art. 318:
dieciséis. -/
def numeralesDe : Gravedad → Nat
  | .leve => 7
  | .grave => 22
  | .muyGrave => 16

/-- Numerales del Art. 320 que acompañan a la multa. Art. 317, numeral 1: "la sanción contenida
en el numeral 2 del artículo 320". Los numerales que solo dicen multa dan la lista vacía; las
destrucciones de los Arts. 317.3, 318.2 y 318.15 son el numeral 3 (I-3914). Las leves no tienen
sanción adicional. -/
def sancionesAdicionales : Gravedad → Nat → List Nat
  | .leve, _ => []
  | .grave, n =>
    match n with
    | 1 | 2 | 4 | 8 | 9 | 20 => [2]
    | 3 => [2, 3]
    | 5 => [6]
    | 6 | 12 | 14 | 15 | 17 | 18 | 19 => [4]
    | 7 | 10 | 11 => [2, 4]
    | 16 => [5]
    | _ => []
  | .muyGrave, n =>
    match n with
    | 1 | 4 | 7 | 9 | 10 => [2]
    | 2 => [2, 3]
    | 3 => [7]
    | 5 => [5]
    | 8 => [2, 5]
    | 11 | 12 => [4]
    | 15 => [3]
    | _ => []

/-- Art. 318, numeral 8: "las sanciones contenidas en los numerales 2 y 5 del artículo 320". -/
example : sancionesAdicionales .muyGrave 8 = [2, 5] := by decide

/-- Art. 320 tiene siete numerales y ninguna remisión se sale de ellos. -/
theorem remisiones_dentro_del_320 (g : Gravedad) :
    ∀ n < 23, ∀ s ∈ sancionesAdicionales g n, 2 ≤ s ∧ s ≤ 7 := by
  cases g <;> decide

/-! ## Arts. 316, 317 y 318: iniciar sin autorización -/

/-- Art. 316, numeral 1: "El inicio de un proyecto, obra o actividad categorizada como de bajo
impacto sin la autorización administrativa" es leve. Art. 317, numeral 13: "El inicio de un proyecto,
obra o actividad categorizada como de mediano impacto sin la autorización administrativa". Art.
318, numeral 12: alto impacto, muy grave. Las de impacto no significativo no tienen que
regularizarse (Art. 178) y no hay infracción. -/
def inicioSinAutorizacion : Impacto → Option Gravedad
  | .noSignificativo => none
  | .bajo => some .leve
  | .mediano => some .grave
  | .alto => some .muyGrave

/-- Hay infracción exactamente cuando la actividad debía regularizarse. -/
theorem infraccion_solo_si_debe_regularizarse (i : Impacto) :
    (inicioSinAutorizacion i).isSome = debeRegularizarse i := by
  cases i <;> decide

/-! ## Art. 320: clausura definitiva -/

/-- Art. 320: "Se impondrá la clausura definitiva de establecimientos, edificaciones o servicios
cuando los daños ambientales no han cesado por el incumplimiento de las medidas correctivas
ordenadas." -/
def procedeClausuraDefinitiva (danosCesaron incumplioMedidas : Bool) : Bool :=
  !danosCesaron && incumplioMedidas

/-- Art. 320: la reparación integral se impone "en todas las infracciones en la cuales exista la
responsabilidad y ocurrencia de daños ambientales". -/
def debeReparar (responsabilidad huboDanos : Bool) : Bool := responsabilidad && huboDanos

end LeyesEcuador.CodigoAmbiente
