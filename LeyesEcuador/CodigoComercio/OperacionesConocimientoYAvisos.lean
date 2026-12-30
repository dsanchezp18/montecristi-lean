import LeyesEcuador.Basico

/-!
# Conocimiento de embarque, flete, avisos y jueces (Código de Comercio, Arts. 1022, 1024, 1025, 1028 a 1031, 1033 a 1036)

Autor: Daniel Sánchez

Los días se cuentan desde la entrega o el hecho; los montos están en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## El conocimiento de embarque (Arts. 1022, 1024, 1025 y 1030) -/

/-- Art. 1022: se emite "en tres originales y en el número de copias que él lo solicite, siendo
negociable únicamente el" ejemplar que lleve esa denominación. -/
def emisionConforme (originales : Nat) : Bool := originales == 3

/-- Art. 1024: con contenedores precintados puede constar "dice contener"; si no, el conocimiento
hace presumir lo descrito y "No se admitirá al transportador prueba en contrario, si el conocimiento
de embarque ha sido transferido a un tercero" de buena fe. La frase excluye las dos reglas
(I-4406). -/
def admitePruebaEnContrario (diceContener transferidoATerceroDeBuenaFe : Bool) : Bool :=
  diceContener || !transferidoATerceroDeBuenaFe

example : admitePruebaEnContrario false true = false ∧ admitePruebaEnContrario true true = true := by
  decide

/-- Art. 1025: si no consta el estado aparente, "se entenderá que ha indicado en el conocimiento de
embarque que las mercancías estaban en buen estado." -/
def estadoIndicado (constaBuenEstado : Option Bool) : Bool := constaBuenEstado.getD true

theorem silencio_es_buen_estado : estadoIndicado none = true := rfl

/-- Art. 1030: "El cargador indemnizará al transportador de los perjuicios resultantes de la
inexactitud de esos datos, aun cuando haya transferido el conocimiento de embarque." -/
def indemnizaElCargador (datosInexactos _transferido : Bool) (perjuicio : Nat) : Nat :=
  if datosInexactos then perjuicio else 0

/-! ## Flete (Arts. 1028 y 1029) -/

inductive Perdida where
  | ninguna
  | casoFortuitoOFuerzaMayor
  | averiaGruesa
  | otra
  deriving Repr, DecidableEq

/-- Art. 1028: "Se deberá flete aún por las mercancías perdidas por caso fortuito o fuerza mayor." y
por las perdidas en avería gruesa "como si aquellas hubiesen llegado a su destino." La pérdida por
otra causa no tiene regla aquí; se lee que no causa flete (I-4407). -/
def seDebeFlete : Perdida → Bool
  | .otra => false
  | _ => true

/-- Art. 1029: "Con el flete, también se deben los gastos y demoras que la operación de carga o
retiro de las mercancías generen por culpa o responsabilidad del cargador o del consignatario." -/
def totalPorFlete (p : Perdida) (flete gastos : Nat) (porCulpa : Bool) : Nat :=
  (if seDebeFlete p then flete else 0) + (if porCulpa then gastos else 0)

example : totalPorFlete .averiaGruesa (usd 100) (usd 10) true = usd 110 ∧
    totalPorFlete .otra (usd 100) (usd 10) false = 0 := by decide

/-! ## Avisos (Arts. 1031, 1033 y 1034) -/

/-- Art. 1031: se presume entrega conforme salvo aviso escrito "a más tardar dentro de los tres días
hábiles siguientes" o, si el daño no es detectable, "en el plazo de ocho días consecutivos". Los
días se dan ya contados: hábiles en el primer caso, corridos en el segundo. No hace falta aviso de lo
comprobado en inspección conjunta. -/
def sePresumeEntregaConforme (avisoEnDia : Option Nat) (detectable
    comprobadoEnInspeccionConjunta : Bool) : Bool :=
  !comprobadoEnInspeccionConjunta &&
    avisoEnDia.all (fun d => decide (if detectable then 3 < d else 8 < d))

example : sePresumeEntregaConforme (some 3) true false = false ∧
    sePresumeEntregaConforme (some 4) true false = true ∧
    sePresumeEntregaConforme (some 4) false false = false ∧
    sePresumeEntregaConforme none true false = true := by decide

/-- Art. 1033: el aviso al transportador efectivo "tendrá el mismo efecto que si se hubiere dado al
transportador." y vale el dado a quien actúe por ellos o por el cargador, incluido el capitán. -/
inductive Destinatario where
  | transportador
  | transportadorEfectivo
  | representante
  | capitanUOficialAlMando
  | tercero
  deriving Repr, DecidableEq

def avisoValido : Destinatario → Bool
  | .tercero => false
  | _ => true

/-- Art. 1034: el transportador avisa el daño que causó el cargador "dentro de veinte días
consecutivos contados desde la fecha en que se produjo tal pérdida o daño o desde la fecha de entrega
de las mercancías." Se cuenta desde la más tardía (I-4408). -/
def sePresumeSinDanioDelCargador (hecho entrega : Nat) (aviso : Option Nat) : Bool :=
  aviso.all (fun a => decide (max hecho entrega + 20 < a))

example : sePresumeSinDanioDelCargador 1 10 (some 30) = false ∧
    sePresumeSinDanioDelCargador 1 10 (some 31) = true := by decide

/-! ## Jueces (Arts. 1035 y 1036) -/

inductive Fuero where
  | domicilioDelDemandado
  | celebracionConEstablecimiento
  | puertoDeCargaODescarga
  | designadoEnElContrato
  | puertoEcuatorianoConNaveRetenida
  | otro
  deriving Repr, DecidableEq

/-- Art. 1035: son competentes, entre otros, "a) El del lugar donde se encuentre el establecimiento
principal o la residencia habitual del demandado"; el designado en el contrato solo "En las acciones
contra el transportador". Art. 1036: también "ante los jueces del puerto ecuatoriano" donde la nave,
u otra del mismo propietario, esté retenida. -/
def competente (contraElTransportador : Bool) : Fuero → Bool
  | .designadoEnElContrato => contraElTransportador
  | .otro => false
  | _ => true

end LeyesEcuador.CodigoComercio.Operaciones
