import LeyesEcuador.LeySeguridadSocial.Aportes
import LeyesEcuador.LeySeguridadSocial.FondoReservaCesantia
import LeyesEcuador.LeySeguridadSocial.LssMoraYCertificados
import LeyesEcuador.RegimenTributario.RentaPersonas
import LeyesEcuador.RegimenTributario.Exenciones
import LeyesEcuador.COPCI.ProduccionSalarioDigno

/-!
# Qué reglas quedan desajustadas en 2027 (Ley de Seguridad Social, Arts. 11, 206 y 280)

Autor: Daniel Sánchez

Desde el 1 de enero de 2027 los décimos son materia gravada (Art. 11). Este módulo muestra tres
reglas que no se escribieron para eso, o para un salario básico de US$ 500: el depósito del fondo de
reserva, la base del impuesto a la renta y los tramos de aportación. No decide cómo se aplicarán:
las lecturas abiertas son I-4632 e I-4633.
-/

namespace LeyesEcuador.LeySeguridadSocial

/-! ## Fondo de reserva -/

/-- Art. 280: el fondo de reserva se deposita "en el equivalente al ocho punto treinta y tres por
ciento (8,33%) de la materia gravada". Depósito de un año si esa materia incluye los décimos del
Art. 11 (I-4632). -/
def fondoAnualConDecimos (remuneracion decimos : Centavos) : Centavos :=
  depositoMensualDelFondo (12 * remuneracion + decimos)

/-- Con sueldo y básico de US$ 500, el depósito sube de US$ 499,80 a US$ 583,10: más que el mes de
sueldo que pide el Art. 282. -/
theorem fondo_con_decimos_pasa_de_un_mes :
    fondoAnualConDecimos (usd 500) 0 = 49980 ∧ fondoAnualConDecimos (usd 500) (usd 1000) = 58310 ∧
      aportacionAcumuladaAlFondo (usd 500) (2 * 365) = usd 500 := by
  decide

/-- Si los décimos suman al menos un sueldo, el depósito del año supera el mes de remuneración con
cualquier sueldo desde US$ 1. -/
theorem fondo_con_decimos_excede (r d : Nat) (hr : 100 ≤ r) (hd : r ≤ d) :
    r < fondoAnualConDecimos r d := by
  simp only [fondoAnualConDecimos, depositoMensualDelFondo, Centavos]
  omega

/-! ## Impuesto a la renta -/

/-- Los décimos están exentos del impuesto a la renta y el aporte personal se resta de la base. Si se
resta también el aporte sobre los décimos (I-4633), baja la base que viene del sueldo. -/
theorem aporte_de_decimos_baja_la_base (sueldos tercero cuarto aporteSueldo aporteDecimos : Nat)
    (h : aporteSueldo + aporteDecimos ≤ sueldos) :
    RegimenTributario.baseImponibleDependencia
        (RegimenTributario.ingresoGravadoSinDecimos (sueldos + tercero + cuarto) tercero cuarto)
        (aporteSueldo + aporteDecimos) false 0 + aporteDecimos =
      RegimenTributario.baseImponibleDependencia
        (RegimenTributario.ingresoGravadoSinDecimos (sueldos + tercero + cuarto) tercero cuarto)
        aporteSueldo false 0 := by
  simp only [RegimenTributario.baseImponibleDependencia,
    RegimenTributario.ingresoGravadoSinDecimos, Bool.false_eq_true, ite_false]
  omega

/-! ## Salario básico de US$ 500 -/

/-- Art. 206: con un básico de US$ 500, el sueldo mínimo llena el tramo de ahorro obligatorio, que
llega "hasta un límite de quinientos dólares de los Estados Unidos de América (US$ 500)". Con US$ 482
quedaban US$ 18 libres. -/
theorem basico_de_500_llena_el_tramo :
    tramoAhorroObligatorio (usd 500) = usd 335 ∧ tramoAhorroObligatorio (usd 482) = usd 317 ∧
      ∀ s : Nat, usd 500 ≤ s → tramoAhorroObligatorio s = usd 335 := by
  refine ⟨by decide, by decide, fun s h => ?_⟩
  simp only [tramoAhorroObligatorio, limiteAhorroObligatorio, limiteSolidario, usd, Centavos] at *
  omega

/-- El salario digno de 2025 fue US$ 506,99 (Acuerdo MDT-2026-087). Un año completo con básico de
US$ 500 y sus dos décimos equivale a US$ 583,32 al mes, sin contar nada más. -/
theorem basico_de_500_pasa_el_salario_digno_de_2025 :
    COPCI.recibeSalarioDigno 50699 ⟨usd 500, usd 500, usd 500, 0, 0, 0, 0, 12⟩ = true ∧
      COPCI.componentesMensuales ⟨usd 500, usd 500, usd 500, 0, 0, 0, 0, 12⟩ = 58332 := by
  decide

end LeyesEcuador.LeySeguridadSocial
