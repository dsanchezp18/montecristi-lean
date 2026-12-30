import LeyesEcuador.RegimenTributario.Rimpe
import LeyesEcuador.RegimenTributario.LrtiTablas2027

/-!
# Salida del RIMPE al régimen general en 2027 (LRTI, Arts. 36, 97.5 y 97.6)

Autor: Daniel Sánchez

Compara lo que paga un emprendedor en el RIMPE, sobre sus ventas, con lo que pagaría una persona
natural en el régimen general, sobre su utilidad. Usa la tabla de 2027 de `LrtiTablas2027.lean`.

Es una cuenta con las reglas vigentes: no predice cuántos salen ni si cambian sus ventas. No
incluye gastos personales, otros ingresos ni el costo de llevar contabilidad.
-/

namespace LeyesEcuador.RegimenTributario

/-- Desde el cuarto ejercicio (`3`, contando desde 0) un emprendedor está fuera, venda lo que venda. -/
theorem emprendedor_sale_al_cuarto_anio (ejercicio ventas : Nat) (excluidoAntes : Bool)
    (h : 3 ≤ ejercicio) : sigueEnRimpe ejercicio ventas false excluidoAntes = false := by
  have h' : ¬ ejercicio < 3 := by omega
  simp [sigueEnRimpe, h']

/-- El plazo no saca a un negocio popular que conserva su condición. -/
theorem negocio_popular_no_sale_por_plazo (ejercicio ventas : Nat) (h : ventas ≤ usd 20000) :
    sigueEnRimpe ejercicio ventas true false = true := by
  have h' : ventas ≤ usd 300000 := by simp only [usd] at *; omega
  simp [sigueEnRimpe, topeRimpe, h']

/-- Una persona natural con ventas sobre US$ 2.500 y utilidad de hasta US$ 12.452 paga menos impuesto
a la renta fuera del RIMPE, con cualquier nivel de ventas del régimen. -/
theorem con_utilidad_baja_paga_menos_fuera (ventas utilidad : Nat) (hv : ventas > usd 2500)
    (ht : ventas ≤ usd 300000) (hu : utilidad ≤ usd 12452) :
    ∃ t, impuestoRimpe ventas = some t ∧ impuestoRentaPersonas2027 utilidad < t := by
  have h0 : impuestoRentaPersonas2027 utilidad = 0 := by
    simp only [impuestoRentaPersonas2027, impuestoPorTabla, tablaPersonas2027, impuestoDesdeTramo,
      usd, porcentaje] at *
    repeat' split
    all_goals omega
  have h1 : ∃ t, impuestoRimpe ventas = some t ∧ 0 < t := by
    cases h : impuestoRimpe ventas with
    | none =>
      unfold impuestoRimpe at h
      repeat' split at h
      all_goals (try simp only [usd, reduceCtorEq] at *)
      all_goals omega
    | some t =>
      refine ⟨t, rfl, ?_⟩
      unfold impuestoRimpe at h
      repeat' split at h
      all_goals (try simp only [usd, Option.some.injEq] at *)
      all_goals omega
  obtain ⟨t, h2, h3⟩ := h1
  exact ⟨t, h2, by omega⟩

/-- Con ventas de US$ 100.000, el RIMPE cobra US$ 1.047,50. Fuera, una persona paga cero si gana
US$ 10.000, y US$ 1.855,90 si gana US$ 30.000. Una sociedad con tarifa de 22 % paga US$ 2.200 con
utilidad de US$ 10.000. -/
theorem salir_depende_del_margen :
    impuestoRimpe (usd 100000) = some 104750 ∧ impuestoRentaPersonas2027 (usd 10000) = 0 ∧
      impuestoRentaPersonas2027 (usd 30000) = 185590 ∧ porcentaje 22 (usd 10000) = usd 2200 := by
  decide

end LeyesEcuador.RegimenTributario
