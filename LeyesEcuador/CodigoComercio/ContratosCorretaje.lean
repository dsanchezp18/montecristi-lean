import LeyesEcuador.Basico

/-!
# El corretaje (Código de Comercio, Arts. 501 a 520)

Autor: Daniel Sánchez

Los montos están en centavos; la prescripción se cuenta en meses completos.

Lean prueba, entre otras cosas, que el reparto de honorarios entre varios corredores nunca pasa de
la retribución.
-/

namespace LeyesEcuador.CodigoComercio

namespace Corretaje

/-! ## Arts. 501 a 504: quién y cómo -/

/-- Art. 501: los contratos de compra y venta, hipoteca, anticresis u otros de bienes raíces solo
se encargan a personas "habilitadas como corredores de bienes raíces". -/
def puedeIntermediar (bienRaiz habilitado capacidadParaComerciar : Bool) : Bool :=
  capacidadParaComerciar && (!bienRaiz || habilitado)

theorem bien_raiz_exige_habilitacion (c : Bool) : puedeIntermediar true false c = false := by
  cases c <;> rfl

/-- Art. 502: "La representación compete exclusivamente a los corredores de bienes raíces, los
cuales pueden intervenir representando solamente a una de las partes involucradas en el negocio
inmobiliario, salvo que los contratantes de estos negocios acuerden ser representados por un
mismo corredor". -/
def puedeRepresentar (corredorDeBienesRaices : Bool) (partes : Nat)
    (acuerdoDeAmbas : Bool) : Bool :=
  corredorDeBienesRaices && (decide (partes ≤ 1) || acuerdoDeAmbas)

/-- Art. 503: los corredores "reciben por escrito el encargo". Art. 504: "El contrato de
corretaje se otorgará por escrito, y en él se hará constar, obligatoriamente, el plazo en que se
realizará la operación y los honorarios". -/
def contratoValido (porEscrito conPlazo conHonorarios : Bool) : Bool :=
  porEscrito && conPlazo && conHonorarios

/-- Art. 504: vencido el plazo sin operación, el cliente puede desistir o contratar a otro
"siempre que el incumplimiento del contrato no se deba al cliente". -/
def clienteQuedaLibre (vencido cumplida culpaDelCliente : Bool) : Bool :=
  vencido && !cumplida && !culpaDelCliente

/-! ## Arts. 505 a 511: honorarios, expensas y responsabilidad -/

/-- Art. 501: el monto es el convenido; a falta de él, "se estará a la tabla de honorarios fijada
para el sector, o se aplicará el usual de la plaza". Art. 509: "a falta de estipulación, a la
usual y, en su defecto, a la que se fije por peritos." (I-4214) -/
def retribucion (pactada usual : Option Centavos) (dePeritos : Centavos) : Centavos :=
  pactada.getD (usual.getD dePeritos)

/-- Art. 509: si inició la gestión sin concluirla, o la concluyó sin haberla iniciado, "tendrá
derecho a un cincuenta por ciento de la retribución", salvo pacto (I-4215). -/
def cuota (retribucionTotal : Centavos) (seCelebra inicio concluyo : Bool) : Centavos :=
  if !seCelebra then 0
  else if inicio && concluyo then retribucionTotal
  else if inicio || concluyo then porcentaje 50 retribucionTotal
  else 0

theorem cuota_no_pasa_del_total (r : Centavos) (s i c : Bool) : cuota r s i c ≤ r := by
  unfold cuota porcentaje Centavos at *
  cases s <;> cases i <;> cases c <;> simp <;> omega

/-- Art. 505: varios corredores sin convenio: cobra quien concretó la negociación y, si no puede
establecerse, "la retribución se dividirá en partes iguales". Art. 509: "la retribución se
distribuirá entre ellos por partes iguales, salvo pacto en contrario" (I-4213). -/
def reparto (retribucionTotal : Centavos) (corredores : Nat) (concreto : Option Nat) :
    List Centavos :=
  match concreto with
  | some i => (List.range corredores).map (fun j => if j = i then retribucionTotal else 0)
  | none => repartir retribucionTotal (List.replicate corredores 1)

theorem partes_iguales_no_pasan (r : Centavos) (n : Nat) : (reparto r n none).sum ≤ r :=
  repartir_sum_le _ _

example : reparto 100 3 none = [33, 33, 33] ∧ reparto 100 2 (some 1) = [0, 100] := by decide

/-- Art. 507: los corredores que intervienen "responderán solidariamente ante terceros de los
daños y perjuicios". Lo que puede exigirse a cualquiera de ellos. -/
def exigibleACadaUno (danio : Centavos) (_corredores : Nat) : Centavos := danio

theorem solidaria_no_se_divide (d : Centavos) (m n : Nat) :
    exigibleACadaUno d m = exigibleACadaUno d n := rfl

/-- Art. 508: prohibiciones. Literal b: vender o prometer "sin las correspondientes garantías
económicas de su terminación", lo que se lee solo para bienes por terminar (I-4613); literal c: en
planos, "sin un fideicomiso que garantice su terminación o la devolución de los dineros". -/
def ventaPermitida (competenciaExclusivaAjena permitidoPorLey bienRaizEnPlanos fideicomiso
    porTerminar garantiaEconomica : Bool) : Bool :=
  (!competenciaExclusivaAjena || permitidoPorLey) &&
    (if bienRaizEnPlanos then fideicomiso else !porTerminar || garantiaEconomica)

theorem en_planos_sin_fideicomiso_prohibido (a p t g : Bool) :
    ventaPermitida a p true false t g = false := by cases a <;> cases p <;> rfl

/-- Art. 510: "el corredor tendrá derecho a que se le abonen las expensas que haya hecho por
causa de la gestión encomendada o aceptada, aunque el negocio no se haya celebrado", salvo
estipulación. "Este artículo no se aplicará a los corredores de seguros." (I-4216) -/
def expensas (hechas : Centavos) (pactoEnContrario corredorDeSeguros : Bool) : Centavos :=
  if pactoEnContrario || corredorDeSeguros then 0 else hechas

inductive Condicion where
  | ninguna
  | suspensiva (cumplida : Bool)
  | resolutoria
  deriving Repr, DecidableEq

/-- Art. 511: con condición suspensiva la remuneración "sólo se causará al cumplirse la
condición"; con resolutoria, desde la fecha del negocio. "La nulidad del contrato no afectará
estos derechos cuando el corredor haya ignorado la causal de invalidez." -/
def seCausa (c : Condicion) (nulo ignorabaLaCausal : Bool) : Bool :=
  (match c with | .suspensiva cumplida => cumplida | _ => true) && (!nulo || ignorabaLaCausal)

/-! ## Arts. 515 a 520: garantías, cobros y prescripción -/

/-- Art. 515: responden "de la identidad y capacidad de las personas que contrataren por su
intermedio". -/
def respondePorIncapaz (contratanteIncapaz danioDirecto : Bool) : Bool :=
  contratanteIncapaz && danioDirecto

/-- Art. 516: "El corredor no garantiza la cantidad de las mercancías vendidas ni su calidad",
salvo mala fe. -/
def garantizaCalidad (malaFe : Bool) : Bool := malaFe

/-- Art. 517: "El corredor no puede demandar a su nombre el precio de las mercaderías vendidas por
su intermedio", salvo que obre como comisionista. -/
def puedeDemandarElPrecio (obraComoComisionista : Bool) : Bool := obraComoComisionista

/-- Art. 519: quien recibe el documento endosado con esa cláusula queda "mandatario para el efecto
de recibir el precio y liberar válidamente al que lo hubiera entregado". -/
def liberaAlPagar (endosadoConValorRecibidoAlContado : Bool) : Bool :=
  endosadoConValorRecibidoAlContado

/-- Art. 520: las acciones "prescriben en un año, contado desde la fecha en que se concluyó la
operación"; en "bienes inmuebles o derechos reales" la operación concluye "con la inscripción del
contrato". Mes en que empieza a correr y si ya prescribió. -/
def inicioDelPlazo (inmuebleODerechoReal : Bool) (mesDeConclusion mesDeInscripcion : Nat) : Nat :=
  if inmuebleODerechoReal then mesDeInscripcion else mesDeConclusion

def prescrita (inmuebleODerechoReal : Bool) (mesDeConclusion mesDeInscripcion mesActual : Nat) :
    Bool :=
  decide (inicioDelPlazo inmuebleODerechoReal mesDeConclusion mesDeInscripcion + 12 ≤ mesActual)

example : prescrita false 0 6 12 = true ∧ prescrita true 0 6 12 = false := by decide

end Corretaje

end LeyesEcuador.CodigoComercio
