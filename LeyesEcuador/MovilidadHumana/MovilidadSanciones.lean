import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.MovilidadHumana.MovilidadResidencia

/-!
# Faltas y multas migratorias (Ley Orgánica de Movilidad Humana, Arts. 170 a 171)

Autor: Daniel Sánchez

Las trece faltas del Art. 170, su multa en salarios básicos unificados, la regla para familias, quién no paga y en qué
plazo se paga.

La ley habla unas veces de "salario básico unificado" y otras de "remuneración básica unificada". El modelo usa el mismo
valor, el del acuerdo ministerial de cada año (I-3124).

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025, que sustituyó el Art. 170 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-! ## Art. 170: faltas -/

/-- Las faltas del Art. 170, por grupo y en su orden. -/
inductive FaltaMigratoria where
  /-- Leve 1. -/
  | actividadNoPermitida
  /-- Leve 2, literal a). -/
  | sinCambiarCondicion
  /-- Leve 2, literal b). -/
  | turistaExcedido
  /-- Leve 3. -/
  | ausenciaDeResidentePermanente
  /-- Leve 4. -/
  | residenteEvadeSalida
  /-- Leve 5. -/
  | residenteEvadeIngreso
  /-- Grave 1. -/
  | unionSimulada
  /-- Grave 2. -/
  | facilitaEvasion
  /-- Grave 3. -/
  | contrataSinAutorizacion
  /-- Muy grave 1. -/
  | transporteEnLugarNoAutorizado
  /-- Muy grave 2. -/
  | transporteSinDocumentacion
  /-- Muy grave 3. -/
  | transporteSinInformacionAnticipada
  /-- Muy grave 4. -/
  | transporteNoEspera
  /-- Muy grave 5. -/
  | transporteNoReembarca
  deriving DecidableEq, Repr

inductive GravedadMigratoria where
  | leve
  | grave
  | muyGrave
  deriving DecidableEq, Repr

/-- Art. 170: "Las faltas migratorias se clasifican en leves, graves y muy graves". -/
def FaltaMigratoria.gravedad : FaltaMigratoria → GravedadMigratoria
  | .actividadNoPermitida | .sinCambiarCondicion | .turistaExcedido | .ausenciaDeResidentePermanente
  | .residenteEvadeSalida | .residenteEvadeIngreso => .leve
  | .unionSimulada | .facilitaEvasion | .contrataSinAutorizacion => .grave
  | _ => .muyGrave

/-- Multa en medios salarios básicos, para no perder las multas del cincuenta por ciento.

Art. 170, faltas leves. Numeral 1: "multa de un salario básico unificado del trabajador en general". Numeral 2, literal a):
"una multa correspondiente al cincuenta por ciento de un salario básico unificado del trabajador en general"; literal b):
"una multa correspondiente a una remuneración básica unificada". Numeral 3: "será sancionada con el cincuenta por ciento de
un salario básico unificado". Numeral 4: "una multa equivalente al cincuenta por ciento de una remuneración básica
unificada. En caso de reincidencia, la multa será equivalente a una remuneración básica unificada". Numeral 5: "será
sancionada con el cincuenta por ciento de un salario básico unificado; en caso de reincidencia, con un salario básico
unificado".

Art. 170, faltas graves: "multa de cinco salarios básicos unificados" por la unión simulada y por contratar sin
autorización; "una multa de tres salarios básicos unificados" por facilitar la evasión de los filtros.

Art. 170, faltas muy graves, todas de empresas de transporte: "multa de quince salarios básicos unificados". -/
def multaEnMediosSalarios (f : FaltaMigratoria) (reincide : Bool) : Nat :=
  match f with
  | .actividadNoPermitida | .turistaExcedido => 2
  | .sinCambiarCondicion | .ausenciaDeResidentePermanente => 1
  | .residenteEvadeSalida | .residenteEvadeIngreso => if reincide then 2 else 1
  | .facilitaEvasion => 6
  | .unionSimulada | .contrataSinAutorizacion => 10
  | _ => 30

/-- La multa en centavos con el salario básico `sbu`. -/
def multaMigratoria (sbu : Nat) (f : FaltaMigratoria) (reincide : Bool) : Nat :=
  multaEnMediosSalarios f reincide * sbu / 2

/-- Una falta de mayor gravedad siempre cuesta más, aunque la otra persona reincida. -/
theorem gravedad_ordena_multas (f g : FaltaMigratoria) (r s : Bool)
    (h : (f.gravedad = .leve ∧ g.gravedad ≠ .leve) ∨ (f.gravedad = .grave ∧ g.gravedad = .muyGrave)) :
    multaEnMediosSalarios f r < multaEnMediosSalarios g s := by
  revert h
  cases f <;> cases g <;> cases r <;> cases s <;> decide

/-- Multas de 2026, con el salario básico de US$ 482: US$ 241 por no cambiar de condición, US$ 482 al turista excedido,
US$ 2.410 a quien contrata sin autorización y US$ 7.230 a la empresa de transporte. -/
theorem multas_2026 :
    (Acuerdos.salarioBasico 2026).map (multaMigratoria · .sinCambiarCondicion false) = some 24100 ∧
      (Acuerdos.salarioBasico 2026).map (multaMigratoria · .turistaExcedido false) = some 48200 ∧
      (Acuerdos.salarioBasico 2026).map (multaMigratoria · .contrataSinAutorizacion false) = some 241000 ∧
      (Acuerdos.salarioBasico 2026).map (multaMigratoria · .transporteSinDocumentacion false) = some 723000 := by
  decide

/-! ## Art. 170, leve 2: familias -/

/-- Personas con la misma falta que viajan juntas. -/
structure GrupoFamiliar where
  integrantes : Nat
  /-- Lo forman padres e hijos menores de edad. -/
  padresEHijosMenores : Bool
  deriving DecidableEq, Repr

/-- Multa de todo el grupo en medios salarios, por una de las dos faltas del numeral 2.

Art. 170: para núcleos familiares "compuestos por padres e hijos menores de edad y cuya integración sea igual o mayor a tres
integrantes, el valor de la multa será de un salario básico unificado del trabajador en general por familia". La regla está
dentro del numeral 2 y se aplica a sus dos literales (I-3125). -/
def multaDelGrupo (g : GrupoFamiliar) (f : FaltaMigratoria) : Nat :=
  if g.padresEHijosMenores && decide (3 ≤ g.integrantes) &&
      (f == .sinCambiarCondicion || f == .turistaExcedido) then 2
  else g.integrantes * multaEnMediosSalarios f false

/-- Una familia de tres paga menos que una pareja de turistas excedidos: un salario contra dos. -/
theorem familia_de_tres_paga_menos_que_dos :
    multaDelGrupo ⟨3, true⟩ .turistaExcedido = 2 ∧ multaDelGrupo ⟨2, true⟩ .turistaExcedido = 4 := by decide

/-- La regla de familia nunca cuesta más que multar a cada integrante. -/
theorem familia_no_paga_mas (g : GrupoFamiliar) (f : FaltaMigratoria) :
    multaDelGrupo g f ≤ g.integrantes * multaEnMediosSalarios f false := by
  unfold multaDelGrupo
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h.2 with hf | hf <;> subst hf <;> simp only [multaEnMediosSalarios] <;> omega
  · exact Nat.le_refl _

/-! ## Art. 170, leve 3: ausencia de la persona residente permanente -/

/-- Art. 170: se multa a la persona residente permanente "que se ausente más de ciento ochenta días dentro del año contado
desde la fecha de obtención de su condición". `anioDeResidencia` es 1 para el primer año. -/
def ausenciaMultada (anioDeResidencia diasFuera : Nat) : Bool :=
  anioDeResidencia == 1 && decide (180 < diasFuera)

/-- El Art. 65 limita la ausencia en cada uno de los dos primeros años y remite a la multa de la ley; el Art. 170 solo describe
la falta del primer año. Una ausencia de 200 días en el segundo año pasa el límite del Art. 65 y no encaja en la falta
(I-3126). -/
theorem segundo_anio_sin_multa :
    ausenciaMultada 1 200 = true ∧ ausenciaMultada 2 200 = false ∧ ausenciaMultada 1 180 = false := by decide

/-! ## Art. 170: otras consecuencias -/

/-- Lo que pasa además de la multa. -/
inductive OtraConsecuencia where
  | ninguna
  /-- Se cancela la condición y no puede pedir otra en estos días. -/
  | cancelacion (diasSinPedirOtra : Nat)
  /-- La autoridad revisa si la visa continúa. -/
  | revisionDeLaVisa
  deriving DecidableEq, Repr

/-- Art. 170, leve 1: en caso de reincidencia se cancela la condición migratoria "y no podrá solicitar una nueva por un plazo
de dos años". Leve 5: "se pondrá en conocimiento de la autoridad de movilidad humana para que revise la continuidad de la
visa"; se lee como consecuencia de la reincidencia. -/
def otraConsecuencia (f : FaltaMigratoria) (reincide : Bool) : OtraConsecuencia :=
  match f, reincide with
  | .actividadNoPermitida, true => .cancelacion (diasDeAnios 2)
  | .residenteEvadeIngreso, true => .revisionDeLaVisa
  | _, _ => .ninguna

/-- La reincidencia en actividades no permitidas no sube la multa: quita la condición migratoria. -/
theorem reincidir_quita_la_condicion :
    multaEnMediosSalarios .actividadNoPermitida true = multaEnMediosSalarios .actividadNoPermitida false ∧
      otraConsecuencia .actividadNoPermitida true = .cancelacion 730 := by decide

/-! ## Arts. 170A y 171: exención y pago -/

/-- Art. 170A: no pagan multas "por la situación migratoria irregular" quienes tramitan su residencia "y cuya demora del trámite
corresponda a hechos ajenos a su voluntad debidamente justificados y comprobados". Art. 170A: "Están exentos del pago de multas
u otras sanciones migratorias las personas declaradas en situación de vulnerabilidad por la autoridad competente." La primera
exención solo cubre multas por irregularidad; la segunda, cualquiera. -/
def exentaDeMulta (porSituacionIrregular tramiteEnCurso demoraAjena declaradaVulnerable : Bool) : Bool :=
  declaradaVulnerable || (porSituacionIrregular && tramiteEnCurso && demoraAjena)

example : exentaDeMulta true true true false = true ∧ exentaDeMulta false true true false = false ∧
    exentaDeMulta false false false true = true := by decide

/-- Art. 171: el pago se hace "dentro del plazo de treinta días contados a partir del día siguiente a su notificación". Días de
calendario; también vale pagar el mismo día de la notificación. -/
def pagoATiempo (diaDeNotificacion diaDePago : Nat) : Bool :=
  COGEP.enPlazo 30 diaDeNotificacion diaDePago

example : pagoATiempo 0 0 = true ∧ pagoATiempo 0 30 = true ∧ pagoATiempo 0 31 = false := by decide

end LeyesEcuador.MovilidadHumana
