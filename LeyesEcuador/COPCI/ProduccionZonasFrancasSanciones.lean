import LeyesEcuador.Basico

/-!
# Zonas francas: infracciones y sanciones (COPCI, Arts. 50.24 a 50.27)

Autor: Daniel Sánchez

El salario básico unificado entra como dato, en centavos.
-/

namespace LeyesEcuador.COPCI

inductive Gravedad where
  | leve
  | grave
  deriving Repr, DecidableEq

/-- Art. 50.25, letra h): es grave "La segunda reincidencia de cualquiera de las faltas leves". La
primera falta no es reincidencia, así que la segunda reincidencia es la tercera vez (I-3614).
`previas` cuenta las veces anteriores que se cometió una falta leve; la letra h) del Art. 50.24
hace leve todo incumplimiento reglamentario no previsto como grave. -/
def gravedadDeFaltaLeve (previas : Nat) : Gravedad := if 2 ≤ previas then .grave else .leve

example : gravedadDeFaltaLeve 1 = .leve ∧ gravedadDeFaltaLeve 2 = .grave := by decide

/-- Las causales del Art. 50.24 (leves) y del Art. 50.25 (graves). -/
inductive Infraccion where
  | obligacionesDelAcuerdo
  | sinGarantiaVigente
  | usuarioNoInforma
  | sinReglamentosInternos
  | sinRegistroInformatico
  | procedimientosDeIngresoYSalida
  | cronogramas
  | otraNormaReglamentaria
  | incumpleObjetivos
  | vinculacionProhibida
  | operadorNoControla
  | niegaInspecciones
  | mercanciaNoPermitida
  | danoAmbiental
  | conductaInexcusable
  deriving Repr, DecidableEq

/-- Art. 50.24: son leves, entre otras, que el usuario "no cuente con su garantía aduanera vigente"
o el "incumplimiento de los cronogramas de avance de obra". Art. 50.25: es grave, entre otras, "La
negativa a admitir inspecciones, verificaciones o auditorías". -/
def gravedadDe : Infraccion → Gravedad
  | .obligacionesDelAcuerdo | .sinGarantiaVigente | .usuarioNoInforma | .sinReglamentosInternos
  | .sinRegistroInformatico | .procedimientosDeIngresoYSalida | .cronogramas
  | .otraNormaReglamentaria => .leve
  | _ => .grave

/-- Art. 50.26, letra a): "Amonestación por escrito al cometimiento de la infracción leve por
primera vez". -/
def bastaAmonestacion (previas : Nat) : Bool := previas == 0

/-- Art. 50.26, letra b): multa de "un mínimo de diez (10) y un máximo de cincuenta (50) Salarios
Básicos Unificados". -/
def multaLeveValida (sbu multa : Nat) : Bool := decide (10 * sbu ≤ multa ∧ multa ≤ 50 * sbu)

/-- Art. 50.27, letra a): multa de "un mínimo equivalente a cincuenta (50) salarios básicos
unificados y un máximo equivalente a doscientos (200)". -/
def multaGraveValida (sbu multa : Nat) : Bool := decide (50 * sbu ≤ multa ∧ multa ≤ 200 * sbu)

/-- El máximo de la falta leve y el mínimo de la grave son la misma multa. -/
theorem cincuenta_salarios_en_los_dos (sbu : Nat) :
    multaLeveValida sbu (50 * sbu) = true ∧ multaGraveValida sbu (50 * sbu) = true := by
  simp only [multaLeveValida, multaGraveValida, decide_eq_true_eq]
  omega

example : multaLeveValida (usd 470) (usd 4700) = true ∧
    multaGraveValida (usd 470) (usd 94001) = false := by decide

/-- Art. 50.27: en la cancelación o revocatoria por falta grave "con perjuicio tributario, el
Servicio de Rentas Internas dispondrá el cobro de los tributos que se dejaron de percibir". -/
def cobraTributos (canceladaORevocada perjuicioTributario : Bool) (dejados : Nat) : Nat :=
  if canceladaORevocada && perjuicioTributario then dejados else 0

end LeyesEcuador.COPCI
