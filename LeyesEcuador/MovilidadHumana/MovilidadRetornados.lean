import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.Discapacidades.LopdVehiculos

/-!
# Personas ecuatorianas retornadas (Ley Orgánica de Movilidad Humana, Arts. 25, 36, 36A, 38 y 41)

Autor: Daniel Sánchez

Quién es persona retornada, cuándo se certifica esa condición, cuántas veces y hasta cuándo se piden
los beneficios, y la exención de tributos del menaje de casa, el equipo de trabajo y el vehículo.

Un año se cuenta como 365 días (I-3101). El reglamento fija el recorrido máximo de los vehículos con
más de cinco años y los demás requisitos: entran como datos.

Fuente: Ley Orgánica de Movilidad Humana, texto consolidado de Ediciones Legales con última reforma del
R.O.-7S. 151, 24-X-2025 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.MovilidadHumana

/-- Días de `n` años, a 365 días por año (I-3101). -/
def diasDeAnios (n : Nat) : Nat := 365 * n

/-! ## Arts. 25 y 38: quién es persona retornada -/

/-- Lo que se comprueba de una persona ecuatoriana que vuelve a domiciliarse en el Ecuador. -/
structure Regreso where
  /-- Días de permanencia en el exterior antes del regreso. -/
  diasEnElExterior : Nat
  /-- Días, seguidos o no, que estuvo en el Ecuador en los dos años anteriores al regreso. -/
  diasEnEcuadorEnLosDosAnios : Nat := 0
  vulnerabilidadCalificada : Bool := false
  nacioEnElExterior : Bool := false
  /-- Presta servicios en una misión diplomática, oficina consular u organismo internacional. -/
  servidorEnElExterior : Bool := false
  deriving DecidableEq, Repr

/-- Art. 25: para los beneficios basta una de dos condiciones. Numeral 1: "Haber permanecido más de
dos años en el exterior y retornar de manera voluntaria o forzada." Numeral 2: "Estar en condiciones de
vulnerabilidad calificada por la autoridad de movilidad humana". También gozan de ellos "las y los
ecuatorianos nacidos en el exterior que ingresen al Ecuador para domiciliarse en él".

Art. 25: "Se exceptúa de este grupo a las personas ecuatorianas que prestan sus servicios en las
misiones diplomáticas u oficinas consulares del Ecuador y organismos internacionales".

La Disposición General Quinta pone otra condición para los derechos de esta ley: no haber estado en el
Ecuador más de ciento ochenta días, seguidos o no, en los dos años anteriores al retorno. Se aplica a la vía
de los dos años en el exterior y no a la vulnerabilidad ni al nacimiento en el exterior (I-3127). -/
def accedeABeneficios (r : Regreso) : Bool :=
  !r.servidorEnElExterior &&
    ((decide (diasDeAnios 2 < r.diasEnElExterior) && decide (r.diasEnEcuadorEnLosDosAnios ≤ 180)) ||
      r.vulnerabilidadCalificada || r.nacioEnElExterior)

/-- Art. 38: el reconocimiento se da a quien permaneció en el exterior "por al menos" dos años "en forma
ininterrumpida, y lo acrediten mediante el certificado de movimiento migratorio o declaración juramentada".

La Disposición General Quinta admite hasta ciento ochenta días en el Ecuador, consecutivos o no, dentro de
los dos años anteriores al retorno. Esas estancias no interrumpen la permanencia en el exterior
(I-3102). -/
def certificadoDeRetorno (r : Regreso) : Bool :=
  decide (diasDeAnios 2 ≤ r.diasEnElExterior) && decide (r.diasEnEcuadorEnLosDosAnios ≤ 180)

/-- Con dos años exactos los Arts. 25 y 38 no coinciden: hay certificado y no se cumple el numeral 1 del
Art. 25. -/
theorem dos_anios_exactos :
    certificadoDeRetorno { diasEnElExterior := 730 } = true ∧
      accedeABeneficios { diasEnElExterior := 730 } = false := by decide

/-- Un día más que dos años y el certificado abre los beneficios, salvo para el personal del servicio
exterior y de organismos internacionales. -/
theorem certificado_abre_beneficios (r : Regreso) (h : certificadoDeRetorno r = true)
    (hd : r.diasEnElExterior ≠ 730) :
    accedeABeneficios r = !r.servidorEnElExterior := by
  simp only [certificadoDeRetorno, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [diasDeAnios] at h
  have hx : 365 * 2 < r.diasEnElExterior := by omega
  simp [accedeABeneficios, diasDeAnios, hx, h.2]

/-- La vulnerabilidad calificada abre los beneficios aunque no haya certificado de dos años. -/
example : accedeABeneficios { diasEnElExterior := 90, vulnerabilidadCalificada := true } = true ∧
    certificadoDeRetorno { diasEnElExterior := 90, vulnerabilidadCalificada := true } = false := by
  decide

/-- Con 180 días de visitas al Ecuador hay certificado; con 181, no. -/
example : certificadoDeRetorno ⟨1000, 180, false, false, false⟩ = true ∧
    certificadoDeRetorno ⟨1000, 181, false, false, false⟩ = false := by decide

/-- El mismo límite vale para los beneficios, salvo que haya vulnerabilidad calificada. -/
example : accedeABeneficios ⟨1000, 180, false, false, false⟩ = true ∧
    accedeABeneficios ⟨1000, 181, false, false, false⟩ = false ∧
    accedeABeneficios ⟨1000, 181, true, false, false⟩ = true := by decide

/-! ## Art. 41: cuántas veces y hasta cuándo -/

/-- Art. 41: los beneficios "serán concedidos una vez cada diez años", y se podrán solicitar "hasta sesenta
meses después de su regreso al territorio nacional". Meses desde el regreso y, si hubo un beneficio
anterior, meses desde que se concedió. -/
def beneficioATiempo (mesesDesdeElRegreso : Nat) (mesesDesdeElAnterior : Option Nat) : Bool :=
  decide (mesesDesdeElRegreso ≤ 60) &&
    match mesesDesdeElAnterior with
    | none => true
    | some m => decide (120 ≤ m)

/-- Un mismo regreso no da dos veces el beneficio: si el primero se concedió después del regreso, la ventana
de sesenta meses se cierra antes de los diez años. -/
theorem un_beneficio_por_regreso (regreso primero ahora : Nat) (h : regreso ≤ primero) (h' : primero ≤ ahora) :
    beneficioATiempo (ahora - regreso) (some (ahora - primero)) = false := by
  simp only [beneficioATiempo, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

example : beneficioATiempo 60 none = true ∧ beneficioATiempo 61 none = false ∧
    beneficioATiempo 5 (some 120) = true ∧ beneficioATiempo 5 (some 119) = false := by decide

/-! ## Art. 36: equipo de trabajo y vehículos -/

/-- Art. 36: están exentas "las importaciones del equipo de trabajo cuyo valor no exceda de ciento sesenta
salarios básicos del trabajador en general". -/
def equipoDeTrabajoExento (valor salario : Centavos) : Bool := decide (valor ≤ 160 * salario)

inductive ClaseDeVehiculo where
  | vehiculo
  | motocicleta
  deriving DecidableEq, Repr

/-- Art. 36: exentos "los vehículos cuyo valor no exceda de ochenta salarios básicos del trabajador en
general y las motocicletas que no excedan los veinte y cinco salarios básicos del trabajador en general". -/
def salariosDelTope : ClaseDeVehiculo → Nat
  | .vehiculo => 80
  | .motocicleta => 25

/-- Art. 36: la exención rige "siempre que el año del modelo corresponda a los últimos cinco años anteriores
a la importación" o si el vehículo más antiguo "no supere el máximo de recorrido establecido en el
Reglamento de la Ley". -/
def modeloAdmisible (anioModelo anioImportacion : Nat) (recorridoBajoElMaximo : Bool) : Bool :=
  decide (anioImportacion ≤ anioModelo + 5) || recorridoBajoElMaximo

/-- Art. 36: "Se exceptúan del beneficio configurado para la importación del vehículo automotor, a las
personas ecuatorianas que se ausentaron del país exclusivamente por motivos de estudio." -/
def vehiculoConBeneficio (anioModelo anioImportacion : Nat)
    (recorridoBajoElMaximo ausenteSoloPorEstudio : Bool) : Bool :=
  !ausenteSoloPorEstudio && modeloAdmisible anioModelo anioImportacion recorridoBajoElMaximo

/-- Valor sobre el que se calculan los tributos de un vehículo con beneficio.

Art. 36: si el precio pasa del tope pero el excedente no supera "el valor equivalente a diez salarios
básicos unificados del trabajador en general", los tributos se calculan "únicamente sobre la diferencia
entre el precio del vehículo o motocicleta y el valor máximo de la exención". Si el excedente es mayor, no
hay exención y tributa todo el precio (I-3103). -/
def baseGravada (c : ClaseDeVehiculo) (precio salario : Nat) : Nat :=
  if precio ≤ salariosDelTope c * salario then 0
  else if precio ≤ (salariosDelTope c + 10) * salario then precio - salariosDelTope c * salario
  else precio

/-- Con el salario básico de 2026 (US$ 482): un vehículo de US$ 38.560 no tributa; uno de US$ 43.380 tributa
sobre US$ 4.820, y uno de un centavo más tributa sobre todo su precio. -/
example : (Acuerdos.salarioBasico 2026).map (fun s =>
      (baseGravada .vehiculo (usd 38560) s, baseGravada .vehiculo (usd 43380) s,
        baseGravada .vehiculo (usd 43380 + 1) s)) =
    some (0, usd 4820, usd 43380 + 1) := by decide

/-- Dentro del beneficio, nunca se tributa sobre más de diez salarios básicos. -/
theorem base_dentro_del_beneficio (c : ClaseDeVehiculo) (precio salario : Nat)
    (h : precio ≤ (salariosDelTope c + 10) * salario) : baseGravada c precio salario ≤ 10 * salario := by
  unfold baseGravada
  rw [Nat.add_mul] at *
  split
  · omega
  · omega

/-- Un centavo sobre el límite multiplica la base por nueve o más en el vehículo: pasa de diez a más de
noventa salarios básicos. -/
theorem salto_en_el_limite (salario : Nat) (h : 0 < salario) :
    baseGravada .vehiculo (90 * salario) salario = 10 * salario ∧
      baseGravada .vehiculo (90 * salario + 1) salario = 90 * salario + 1 := by
  have ht : salariosDelTope .vehiculo = 80 := rfl
  constructor
  · unfold baseGravada; rw [ht]
    split
    · omega
    · split <;> omega
  · unfold baseGravada; rw [ht]
    split
    · omega
    · split <;> omega

/-- El tope del vehículo de quien retorna es un tercio mayor que el de uso personal de la Ley Orgánica de
las Personas con Discapacidad (sesenta salarios básicos). -/
theorem tope_mayor_que_discapacidad :
    salariosDelTope .vehiculo * 3 = Discapacidades.salariosDelTopeFOB .personal * 4 := by decide

/-- Art. 36A: los vehículos o motocicletas comprados en el Ecuador "deben ser nuevos y no pueden exceder un
valor equivalente a ochenta o veinticinco salarios básicos del trabajador en general, respectivamente". Aquí
no hay margen de diez salarios. -/
def compraLocalConBeneficio (c : ClaseDeVehiculo) (precio salario : Centavos) (nuevo retornoJustificado : Bool) :
    Bool :=
  nuevo && retornoJustificado && decide (precio ≤ salariosDelTope c * salario)

/-- Todo vehículo que cabe en la compra local estaría exento de tributos si se importara. -/
theorem compra_local_sin_base (c : ClaseDeVehiculo) (p s : Nat) (n r : Bool)
    (h : compraLocalConBeneficio c p s n r = true) : baseGravada c p s = 0 := by
  simp only [compraLocalConBeneficio, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [baseGravada, h.2]

/-! ## Art. 36: enajenación y desaduanización -/

inductive CausaDeEnajenacion where
  | ordinaria
  | fallecimientoDelPropietario
  | crisisOEmergenciaNacional
  deriving DecidableEq, Repr

/-- Art. 36: "Transcurrido el plazo de cuatro años contados desde la fecha en que dichos bienes fueron
nacionalizados, podrán ser enajenados o transferidos su dominio." Antes, solo cuando "El propietario del
vehículo o motocicleta ha fallecido" o cuando "El Ecuador estuviese sumido en crisis, grave conmoción o
emergencia nacional". -/
def enajenacionPermitida (c : CausaDeEnajenacion) (mesesDesdeLaNacionalizacion : Nat) : Bool :=
  match c with
  | .ordinaria => decide (48 ≤ mesesDesdeLaNacionalizacion)
  | _ => true

/-- Art. 36, segunda excepción: se procede "con el pago de los tributos proporcionales por el tiempo restante
para completar el plazo establecido". El pago está en el numeral de la crisis y no se extiende al
fallecimiento (I-3104). El monto se redondea hacia abajo al centavo. -/
def tributosAlEnajenar (c : CausaDeEnajenacion) (exonerado : Centavos) (meses : Nat) : Centavos :=
  match c with
  | .crisisOEmergenciaNacional => exonerado * (48 - min meses 48) / 48
  | _ => 0

/-- A los cuatro años, quien retornó vende sin pagar tributos; con el vehículo importado por discapacidad
todavía se paga la quinta parte, porque esa ley cuenta los tributos sobre cinco años. -/
theorem venta_a_los_cuatro_anios :
    enajenacionPermitida .ordinaria 48 = true ∧ tributosAlEnajenar .ordinaria (usd 12000) 48 = 0 ∧
      Discapacidades.tributosPorTransferencia .ordinaria (usd 12000) 48 = some (usd 2400) := by decide

/-- Cumplido el plazo no queda nada por pagar, sea cual sea la causa. -/
theorem sin_tributos_tras_el_plazo (c : CausaDeEnajenacion) (t : Nat) {m : Nat} (h : 48 ≤ m) :
    tributosAlEnajenar c t m = 0 := by
  cases c <;> simp [tributosAlEnajenar, Nat.min_eq_right h]

example : enajenacionPermitida .ordinaria 47 = false ∧
    tributosAlEnajenar .crisisOEmergenciaNacional (usd 4800) 36 = usd 1200 := by decide

/-- Art. 36: la desaduanización "no podrá durar en ningún caso más de diez días contados a partir de la fecha
en la que los interesados presenten toda la documentación requerida". Días de calendario. -/
def desaduanizacionATiempo (dias : Nat) : Bool := decide (dias ≤ 10)

end LeyesEcuador.MovilidadHumana
