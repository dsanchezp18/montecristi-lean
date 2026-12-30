import LeyesEcuador.Basico

/-!
# Inhabilidades, infracciones y revocatoria de los incentivos (COPCI, Arts. 30 a 33)

Autor: Daniel Sánchez
-/

namespace LeyesEcuador.COPCI

/-! ## Art. 30: quiénes no pueden tener incentivos -/

structure SolicitanteDeIncentivos where
  /-- Presidente, Vicepresidente, Ministro, Secretario de Estado o servidor del ente rector. -/
  altoCargoODelEnteRector : Bool
  porInterpuestaPersona : Bool
  intervinoEnElProcedimiento : Bool
  /-- Por sus funciones se presume que cuenta con información privilegiada. -/
  presumeInformacionPrivilegiada : Bool
  conyugeDeLosAnteriores : Bool
  alDiaEnObligaciones : Bool
  deriving Repr, DecidableEq

/-- Art. 30: no pueden serlo esos cargos "ni directamente ni por interpuesta persona", quienes
intervinieron en el procedimiento si "se podría presumir razonadamente que cuentan con información
privilegiada de estos procesos", sus cónyuges, "y, quienes no se encuentren al día en el
cumplimiento de sus obligaciones tributarias, laborales, ambientales y de seguridad social". La
lista no nombra a la pareja en unión de hecho (I-3607). -/
def inhabilitado (s : SolicitanteDeIncentivos) : Bool :=
  s.altoCargoODelEnteRector || s.porInterpuestaPersona
    || (s.intervinoEnElProcedimiento && s.presumeInformacionPrivilegiada)
    || s.conyugeDeLosAnteriores || !s.alDiaEnObligaciones

theorem moroso_inhabilitado (a b c d e : Bool) : inhabilitado ⟨a, b, c, d, e, false⟩ = true := by
  simp [inhabilitado]

/-! ## Arts. 31 y 32: causales y revocatoria -/

/-- Art. 31: "Constituyen causales de infracción en las que podrían incurrir los inversionistas que se beneficien de los incentivos que prevé esta normativa".
Las nueve causales del Art. 31, de la letra a) a la i). -/
inductive Causal where
  /-- a) -/
  | aportesAtrasados
  /-- b) -/
  | retiroConIncumplimiento
  /-- c) -/
  | condicionesMinimasNoEjecutadas
  /-- d) -/
  | cesionSinRequisitos
  /-- e) -/
  | incumplimientoDoloso
  /-- f) -/
  | falsedadJudicial
  /-- g) -/
  | obstruccionOEngano
  /-- h) -/
  | cohecho
  /-- i) -/
  | beneficiarioProhibido
  deriving Repr, DecidableEq

/-- Art. 31, letras e), f) y h): la falta de la e) debe estar "comprobado por autoridad
competente"; la f) es "Falsedad comprobada judicialmente"; el cohecho de la h) se declara
"judicialmente". -/
def exigeDeclaracionPrevia : Causal → Bool
  | .incumplimientoDoloso | .falsedadJudicial | .cohecho => true
  | _ => false

/-- Art. 32: la causal comprobada genera "la revocatoria de los beneficios otorgados" y el cobro
de los tributos dejados de percibir, por resolución del Comité con informe del ente rector. -/
def seRevoca (comprobada resolucionMotivada informeDelEnteRector : Bool) : Bool :=
  comprobada && resolucionMotivada && informeDelEnteRector

/-! ## Art. 33: reembolso y reforma del cronograma -/

/-- Art. 33: si la causal es de "los literales e, f, g, h, i, del artículo 31", hay además
reembolso de incentivos, tributos e intereses. -/
def reembolsaConIntereses : Causal → Bool
  | .incumplimientoDoloso | .falsedadJudicial | .obstruccionOEngano | .cohecho
  | .beneficiarioProhibido => true
  | _ => false

/-- Art. 33: en los casos a) y c), "por una sola vez siempre que el cronograma original aún se
encuentre vigente podrá solicitar la reforma de su cronograma de inversión, sin que esto implique
sanción de ninguna naturaleza" (I-3608). -/
def puedeReformarCronograma (c : Causal) (yaReformo cronogramaVigente : Bool) : Bool :=
  (c == .aportesAtrasados || c == .condicionesMinimasNoEjecutadas) && !yaReformo
    && cronogramaVigente

/-- Ninguna causal que obliga a reembolsar admite reformar el cronograma. -/
theorem reforma_o_reembolso (c : Causal) (y v : Bool)
    (h : puedeReformarCronograma c y v = true) : reembolsaConIntereses c = false := by
  cases c <;> simp_all [puedeReformarCronograma, reembolsaConIntereses]

theorem reforma_una_sola_vez (c : Causal) (v : Bool) : puedeReformarCronograma c true v = false := by
  simp [puedeReformarCronograma]

/-- Art. 33: la reforma del cronograma "no amplía el plazo acordado, ni los incentivos
estabilizados". -/
def plazoTrasReforma (acordado _solicitado : Nat) : Nat := acordado

end LeyesEcuador.COPCI
