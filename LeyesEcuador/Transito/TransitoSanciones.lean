import LeyesEcuador.COGEP.Terminos

/-!
# Infracciones administrativas de operadoras (LOTTTSV, Arts. 49A, 77B a 77D, 80 a 85A)

Autor: Daniel Sánchez

Las infracciones de los conductores están en el COIP; las de las empresas de transporte siguen en esta
ley. Son cuatro regímenes con las mismas tres gravedades: operadoras (Arts. 80 a 82), mercancías
peligrosas (Arts. 49A.1 a 49A.3), alquiler de vehículos (Arts. 77B a 77D) y escuelas de conducción
(Art. 194).
-/

namespace LeyesEcuador.Transito

open COGEP (Calendario enTermino)

/-- Gravedad de una infracción administrativa. -/
inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving DecidableEq, Repr

/-- A quién se sanciona. -/
inductive Regimen where
  | operadora
  | mercanciasPeligrosas
  | alquilerDeVehiculos
  | escuelaDeConduccion
  deriving DecidableEq, Repr

/-- Multa en remuneraciones básicas unificadas y días de suspensión, mínimo y máximo. -/
structure SancionAdministrativa where
  rbu : Nat
  suspensionMin : Nat
  suspensionMax : Nat
  deriving DecidableEq, Repr

/-! ## Las cuatro tablas -/

/-- Art. 80: las leves llevan "multa de cuatro (4) remuneraciones básicas unificadas del trabajador en
general". Art. 81: las graves, "multa de seis (6) remuneraciones básicas unificadas del trabajador en
general". Art. 82: las muy graves, "multa de ocho (8) remuneraciones básicas unificadas del trabajador en
general". Ninguna lleva días de suspensión en su artículo; el Art. 83 permite además suspender o revocar
el título. -/
def sancionOperadora : Gravedad → SancionAdministrativa
  | .leve => ⟨4, 0, 0⟩
  | .grave => ⟨6, 0, 0⟩
  | .muyGrave => ⟨8, 0, 0⟩

/-- innumerado-tras-49A-1 (Art. 49A.1): "multa de diez (10) remuneraciones básicas unificadas del
trabajador en general y la suspensión temporal de actividades de la operadora hasta por treinta días." -/
def mercanciasLeve : SancionAdministrativa := ⟨10, 0, 30⟩

/-- innumerado-tras-49A-2 (Art. 49A.2): "multa de quince (15) remuneraciones básicas unificadas del
trabajador en general y la suspensión temporal de actividades de la operadora hasta por cuarenta y cinco
días." -/
def mercanciasGrave : SancionAdministrativa := ⟨15, 0, 45⟩

/-- innumerado-tras-49A-3 (Art. 49A.3): "la suspensión temporal de la autorización de funcionamiento por
180 días y una multa de veinte (20) remuneraciones básicas unificadas del trabajador en general". -/
def mercanciasMuyGrave : SancionAdministrativa := ⟨20, 180, 180⟩

/-- Art. 77B: "multa de cinco (5) remuneraciones básicas unificadas del trabajador en general."

Art. 77C: "multa de diez (10) remuneraciones básicas unificadas del trabajador en general y la suspensión
temporal de actividades de la compañía de alquiler hasta por veinte días."

Art. 77D: "la suspensión temporal de la autorización de funcionamiento por 180 días y una multa de veinte
(20) remuneraciones básicas unificadas del trabajador en general". -/
def sancionAlquiler : Gravedad → SancionAdministrativa
  | .leve => ⟨5, 0, 0⟩
  | .grave => ⟨10, 0, 20⟩
  | .muyGrave => ⟨20, 180, 180⟩

/-- Art. 194: las leves se sancionan "con multa de cinco (5) remuneraciones básicas y hasta quince (15)
días de suspensión temporal". El texto no dice "unificadas"; se lee la misma remuneración (I-2210).

Art. 194: las graves, "con una multa de diez (10) remuneraciones básicas unificadas del trabajador en
general y la suspensión de actividades de la escuela o instituto hasta por treinta (30) días".

Art. 194: las muy graves, "con multa de veinte (20) remuneraciones básicas unificadas del trabajador en
general y la suspensión temporal de sesenta (60) días de la autorización de funcionamiento." -/
def sancionEscuela : Gravedad → SancionAdministrativa
  | .leve => ⟨5, 0, 15⟩
  | .grave => ⟨10, 0, 30⟩
  | .muyGrave => ⟨20, 60, 60⟩

def sancion : Regimen → Gravedad → SancionAdministrativa
  | .operadora, g => sancionOperadora g
  | .mercanciasPeligrosas, .leve => mercanciasLeve
  | .mercanciasPeligrosas, .grave => mercanciasGrave
  | .mercanciasPeligrosas, .muyGrave => mercanciasMuyGrave
  | .alquilerDeVehiculos, g => sancionAlquiler g
  | .escuelaDeConduccion, g => sancionEscuela g

/-- En los cuatro regímenes la multa sube con la gravedad, y la suspensión no baja. -/
theorem la_gravedad_sube_la_sancion (r : Regimen) :
    (sancion r .leve).rbu < (sancion r .grave).rbu ∧
      (sancion r .grave).rbu < (sancion r .muyGrave).rbu ∧
      (sancion r .leve).suspensionMax ≤ (sancion r .grave).suspensionMax ∧
      (sancion r .grave).suspensionMax ≤ (sancion r .muyGrave).suspensionMax := by
  cases r <;> decide

/-- La falta leve de quien lleva mercancías peligrosas se multa más que la muy grave de cualquier otra
operadora. -/
theorem leve_de_mercancias_supera_muy_grave_de_operadora :
    (sancion .operadora .muyGrave).rbu < (sancion .mercanciasPeligrosas .leve).rbu := by decide

/-- La multa muy grave de una operadora no llega a la mitad de la de los otros tres regímenes. -/
theorem operadora_menos_de_la_mitad (r : Regimen) (h : r ≠ .operadora) :
    2 * (sancion .operadora .muyGrave).rbu < (sancion r .muyGrave).rbu := by
  cases r <;> first | exact absurd rfl h | decide

/-- Multa en centavos. -/
def multa (r : Regimen) (g : Gravedad) (sbu : Centavos) : Centavos := (sancion r g).rbu * sbu

/-- Con el salario básico de US$ 482, de US$ 1.928 a US$ 9.640. -/
example : multa .operadora .leve (usd 482) = usd 1928 ∧
    multa .mercanciasPeligrosas .muyGrave (usd 482) = usd 9640 := by decide

/-! ## Reincidencia -/

/-- Lo que trae reincidir. -/
inductive Consecuencia where
  | comoGrave
  | comoMuyGrave
  | revocatoria
  deriving DecidableEq, Repr

/-- Art. 81, numeral 1: es grave "Reincidir en el plazo de seis meses en el cometimiento de una infracción
leve". Art. 82, numeral 1: es muy grave "Reincidir en el plazo de seis meses, en el cometimiento de una
infracción grave".

Art. 77B: a la reincidencia "dentro del lapso de un año, contado a partir de la fecha de imposición de la
primera sanción, se aplicará la sanción correspondiente a las faltas graves."

Art. 77D: a la reincidencia tras cumplir la sanción "se aplicará la revocatoria definitiva de la
autorización de funcionamiento de la compañía".

Art. 194: "En caso de reincidencia se aplicará la sanción correspondiente a las faltas graves", y en las
graves "se aplicará la sanción establecida para faltas muy graves." Con dos sanciones muy graves "dentro
del periodo de cinco años, se procederá a aplicar la revocatoria de la autorización".

Los artículos de mercancías peligrosas siguen la misma escala, salvo en las leves, donde no dicen nada.
Los Arts. 80 a 82 tampoco dicen nada de reincidir en una muy grave. -/
def alReincidir : Regimen → Gravedad → Option Consecuencia
  | .operadora, .leve => some .comoGrave
  | .operadora, .grave => some .comoMuyGrave
  | .operadora, .muyGrave => none
  | .mercanciasPeligrosas, .leve => none
  | .alquilerDeVehiculos, .leve | .escuelaDeConduccion, .leve => some .comoGrave
  | _, .grave => some .comoMuyGrave
  | _, .muyGrave => some .revocatoria

/-- Solo dos casos quedan sin regla propia de reincidencia. -/
theorem sin_regla_de_reincidencia (r : Regimen) (g : Gravedad) :
    alReincidir r g = none ↔
      (r = .operadora ∧ g = .muyGrave) ∨ (r = .mercanciasPeligrosas ∧ g = .leve) := by
  cases r <;> cases g <;> decide

/-- innumerado-tras-49A-3 (Art. 49A.3): "En caso de reincidencia dentro de un año, contado a partir de la
fecha de haberse cumplido la primera sanción, se aplicará la revocatoria definitiva". El Art. 77D dice lo
mismo de las compañías de alquiler.

Días desde que empezó la suspensión de 180 días. El año corre desde que se cumple, no desde que se impone,
así que la infracción cometida durante la suspensión no entra (I-2211). -/
def reincidenciaRevoca (diasDesdeInicioDeLaSuspension : Nat) : Bool :=
  decide (180 < diasDesdeInicioDeLaSuspension) && decide (diasDesdeInicioDeLaSuspension ≤ 180 + 365)

/-- La ventana de la revocatoria se abre el día 181 y se cierra el 545. -/
theorem ventana_de_revocatoria (d : Nat) :
    reincidenciaRevoca d = true ↔ 181 ≤ d ∧ d ≤ 545 := by
  simp only [reincidenciaRevoca, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-! ## Arts. 80, 83 y 84A: plazos y medidas -/

/-- Art. 80, numeral 3: es leve no entregar la información que pide la autoridad "en el término de cuatro
días", que son hábiles. Art. 80, numeral 2: los reclamos por frecuencias se resuelven "en el plazo de un
día". -/
def informacionATiempo (cal : Calendario) (pedido entrega : Nat) : Bool :=
  enTermino cal 4 pedido entrega

/-- Entregarla el mismo día del pedido también vale (I-601). -/
example : informacionATiempo (fun _ => true) 10 10 = true ∧ informacionATiempo (fun _ => true) 10 14 = true ∧
    informacionATiempo (fun _ => true) 10 15 = false := by decide

/-- Art. 83: la medida cautelar permite "la suspensión de la operación de la ruta o de la unidad hasta por
sesenta (60) días". Hace falta que se presuman varias infracciones a la vez o que el interés público esté
seriamente comprometido. -/
def cautelarValida (variasInfracciones interesPublicoComprometido : Bool) (dias : Nat) : Bool :=
  (variasInfracciones || interesPublicoComprometido) && decide (dias ≤ 60)

/-- Lo que le pasa a la autorización por cuenta propia usada fuera de lo autorizado. -/
inductive MedidaCuentaPropia where
  | suspensionDeLaHabilitacion (dias : Nat)
  | revocatoria
  deriving DecidableEq, Repr

/-- Art. 84A: "La autoridad competente suspenderá por quince días (15) la habilitación operacional del
vehículo". "De verificarse el cometimiento de la infracción como resultado del procedimiento
administrativo", viene la revocatoria. No hay sanción intermedia. -/
def medidaCuentaPropia (verificadaEnProcedimiento : Bool) : MedidaCuentaPropia :=
  if verificadaEnProcedimiento then .revocatoria else .suspensionDeLaHabilitacion 15

/-! ## Art. 85A: prescripción -/

/-- Art. 85A: la potestad sancionadora prescribe "Al año para las infracciones leves", "A los tres años
para las infracciones graves" y "A los cinco años para las infracciones muy graves". -/
def aniosDePrescripcion : Gravedad → Nat
  | .leve => 1
  | .grave => 3
  | .muyGrave => 5

/-- Cómo se cometió la infracción. Los días están en una misma línea de tiempo. -/
inductive Comision where
  | instantanea (hecho : Nat)
  | continuada (cese : Nat)
  | oculta (conocimiento : Nat)
  deriving DecidableEq, Repr

/-- Art. 85A: "Por regla general los plazos se contabilizan desde el día siguiente al de la comisión del
hecho." La continuada, "desde el día siguiente al cese de los hechos constitutivos de la infracción", y la
oculta, "desde el día siguiente a aquel en que la administración pública tenga conocimiento de los
hechos." -/
def primerDiaDePrescripcion : Comision → Nat
  | .instantanea d | .continuada d | .oculta d => d + 1

/-- Ya no se puede sancionar. Un año tiene 365 días (I-02); el último día del plazo todavía sirve. -/
def prescrita (g : Gravedad) (c : Comision) (hoy : Nat) : Bool :=
  decide (primerDiaDePrescripcion c + aniosDePrescripcion g * 365 ≤ hoy)

example : prescrita .leve (.instantanea 0) 365 = false ∧ prescrita .leve (.instantanea 0) 366 = true := by
  decide

/-- Lo que prescribió como grave también habría prescrito como leve. -/
theorem prescribe_antes_la_leve (c : Comision) (hoy : Nat) (h : prescrita .grave c hoy = true) :
    prescrita .leve c hoy = true := by
  have h' : primerDiaDePrescripcion c + 3 * 365 ≤ hoy := of_decide_eq_true h
  exact decide_eq_true (show primerDiaDePrescripcion c + 1 * 365 ≤ hoy by omega)

/-- La infracción oculta prescribe después: descubierta `d` días más tarde, se gana ese tiempo. -/
theorem oculta_prescribe_despues (g : Gravedad) (hecho d hoy : Nat)
    (h : prescrita g (.oculta (hecho + d)) hoy = true) : prescrita g (.instantanea hecho) hoy = true := by
  have h' : hecho + d + 1 + aniosDePrescripcion g * 365 ≤ hoy := of_decide_eq_true h
  exact decide_eq_true (show hecho + 1 + aniosDePrescripcion g * 365 ≤ hoy by omega)

end LeyesEcuador.Transito
