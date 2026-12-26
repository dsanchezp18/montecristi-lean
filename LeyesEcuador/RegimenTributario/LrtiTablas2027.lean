import LeyesEcuador.RegimenTributario.RentaPersonas

/-!
# Impuesto a la renta de 2027 (LRTI, Art. 36)

Autor: Daniel Sánchez

El Art. 36 manda actualizar cada año los rangos de sus tablas con el índice de precios al consumidor. La
Resolución NAC-DGERCGC26-00000045 del Servicio de Rentas Internas (R.O.-7S. 434, 22-XII-2026) fija los de
2027, con una inflación anual del 2,0013 % a noviembre de 2026. Rige desde el 1 de enero de 2027. Las
tarifas no cambian.

Lean prueba que con la misma base nadie paga más en 2027 que en 2026, y que la tabla nueva conserva
el defecto de la anterior: al redondear al dólar, el impuesto baja unos centavos al cruzar cinco límites.

Las tablas de 2026 están en `RentaPersonas.lean`.
-/

namespace LeyesEcuador.RegimenTributario

/-- Tabla de personas naturales y sucesiones indivisas de 2027, en centavos (Art. 2 de la resolución). -/
def tablaPersonas2027 : List Tramo :=
  [ ⟨usd 0, 0, 0⟩, ⟨usd 12452, 0, 5⟩, ⟨usd 15860, usd 170, 10⟩, ⟨usd 20592, usd 644, 12⟩,
    ⟨usd 27234, usd 1441, 15⟩, ⟨usd 35839, usd 2731, 20⟩, ⟨usd 47507, usd 5065, 25⟩,
    ⟨usd 63246, usd 9000, 30⟩, ⟨usd 84334, usd 15326, 35⟩, ⟨usd 112157, usd 25064, 37⟩ ]

/-- Tabla de herencias, legados y donaciones de 2027, en centavos (Art. 3 de la resolución). -/
def tablaHerencias2027 : List Tramo :=
  [ ⟨usd 0, 0, 0⟩, ⟨usd 80099, 0, 5⟩, ⟨usd 160196, usd 4005, 10⟩, ⟨usd 320394, usd 20025, 15⟩,
    ⟨usd 480623, usd 44059, 20⟩, ⟨usd 640842, usd 76103, 25⟩, ⟨usd 801038, usd 116152, 30⟩,
    ⟨usd 961213, usd 164204, 35⟩ ]

/-- La resolución actualiza los rangos y deja las tarifas de la ley. -/
theorem tarifas_no_cambian_en_2027 :
    tablaPersonas2027.map Tramo.tarifa = tarifasPersonas ∧
      tablaHerencias2027.map Tramo.tarifa = tablaHerencias2026.map Tramo.tarifa := by decide

/-- En 2027 no se paga hasta US$ 12.452: US$ 244 más que en 2026. -/
theorem fraccion_basica_2027 :
    fraccionBasicaDesgravada tablaPersonas2027 = usd 12452 ∧
      fraccionBasicaDesgravada tablaPersonas2027 =
        fraccionBasicaDesgravada tablaPersonas2026 + usd 244 := by decide

/-- Impuesto a la renta de una persona natural en 2027. -/
def impuestoRentaPersonas2027 (base : Nat) : Nat := impuestoPorTabla tablaPersonas2027 base

/-- Una base de US$ 30.000 paga US$ 1.441 más el 15 % de US$ 2.766: US$ 1.855,90. En 2026 pagaba
US$ 1.907. -/
example : impuestoRentaPersonas2027 (usd 30000) = 185590 ∧
    impuestoRentaPersonas2026 (usd 30000) = usd 1907 := by decide

set_option maxHeartbeats 4000000 in
/-- Con la misma base, nadie paga más en 2027 que en 2026. -/
theorem nadie_paga_mas_en_2027 (b : Nat) :
    impuestoRentaPersonas2027 b ≤ impuestoRentaPersonas2026 b := by
  simp only [impuestoRentaPersonas2027, impuestoRentaPersonas2026, impuestoPorTabla, tablaPersonas2027,
    tablaPersonas2026, impuestoDesdeTramo, usd, porcentaje, Nat.zero_mul, Nat.zero_le, ↓reduceIte,
    Nat.zero_add, Nat.mul_zero, Nat.zero_div]
  repeat' split
  all_goals omega

/-- En cinco límites de la tabla de 2027, un centavo más de base baja el impuesto. -/
theorem tabla_2027_baja_en_cinco_limites :
    [15860, 27234, 35839, 84334, 112157].all (fun d =>
      decide (impuestoRentaPersonas2027 (usd d) < impuestoRentaPersonas2027 (usd d - 1))) = true := by
  decide

/-- La baja mayor está en US$ 35.839: 74 centavos. -/
example : impuestoRentaPersonas2027 (usd 35839 - 1) = impuestoRentaPersonas2027 (usd 35839) + 74 := by
  decide

end LeyesEcuador.RegimenTributario
