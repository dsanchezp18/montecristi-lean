import LeyesEcuador.ContratacionPublica.ContratacionEjecucion

/-!
# Contratos complementarios, diferencias y órdenes de trabajo (LOSNCP, Arts. 99 a 105)

Autor: Daniel Sánchez

Cuánto puede crecer un contrato después de firmado. La Ley pone un tope a cada vía (8 % en contratos
complementarios, 5 % en diferencias de cantidades y 2 % en órdenes de trabajo) y otro a la suma en obras
(15 %). Lean prueba que los tres topes suman justo el total, de modo que el del 15 % no agrega nada
mientras se cumplan los otros.
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino semanaHabil)

/-! ## Art. 99: cuándo cabe un contrato complementario -/

/-- Art. 99: caben por "causas imprevistas o técnicas, debidamente motivadas, presentadas con su
ejecución". "No cabe ninguna de las modalidades de contratos complementarios" en la adquisición de bienes,
el precio fijo y la ingeniería, procura y construcción. -/
def cabeComplementario (adquisicionDeBienes : Bool) (m : ModalidadDeObra)
    (causaImprevistaOTecnicaMotivada : Bool) : Bool :=
  !adquisicionDeBienes && m == .preciosUnitarios && causaImprevistaOTecnicaMotivada

/-- Art. 105: "No serán aplicables las disposiciones contenidas en este capítulo a los contratos integrales
por precio fijo." -/
theorem precio_fijo_sin_complementarios (b c : Bool) : cabeComplementario b .precioFijo c = false := by
  cases b <;> rfl

/-! ## Arts. 101 a 103: topes en condiciones normales -/

/-- Lo que se agregó a un contrato, en centavos. -/
structure Aumentos where
  complementarios : Nat
  /-- Diferencias entre las cantidades reales y las estimadas. Solo en obras. -/
  diferenciasDeCantidades : Nat
  /-- Rubros nuevos por orden de trabajo. Solo en obras. -/
  ordenesDeTrabajo : Nat
  deriving Repr, DecidableEq

def Aumentos.total (a : Aumentos) : Nat :=
  a.complementarios + a.diferenciasDeCantidades + a.ordenesDeTrabajo

/-- Art. 102: la entidad ordena y paga las diferencias "directamente sin necesidad de contrato
complementario, hasta el cinco por ciento (5%) del valor del contrato principal, siempre que no se
modifique el objeto contractual." -/
def diferenciasDentroDelTope (contrato diferencias : Nat) : Bool :=
  decide (100 * diferencias ≤ 5 * contrato)

/-- Art. 103: "hasta del dos por ciento (2%) del valor del contrato principal, para la realización de
rubros nuevos, mediante órdenes de trabajo". -/
def ordenesDentroDelTope (contrato ordenes : Nat) : Bool := decide (100 * ordenes ≤ 2 * contrato)

/-- Art. 101: "La suma total de las cuantías de los contratos complementarios no podrá exceder del ocho por
ciento (8%) del valor del contrato principal." En obras, además, la suma de las tres vías "en ningún caso
excederá del quince por ciento (15%) del valor del contrato principal." -/
def aumentosDeObraNormales (contrato : Nat) (a : Aumentos) : Bool :=
  decide (100 * a.complementarios ≤ 8 * contrato) &&
    diferenciasDentroDelTope contrato a.diferenciasDeCantidades &&
    ordenesDentroDelTope contrato a.ordenesDeTrabajo &&
    decide (100 * a.total ≤ 15 * contrato)

/-- 8 + 5 + 2 = 15: quien respeta los tres topes parciales respeta el del 15 %. El tope total de las obras
no restringe nada por sí solo. -/
theorem tope_total_es_redundante (contrato : Nat) (a : Aumentos)
    (h8 : 100 * a.complementarios ≤ 8 * contrato)
    (h5 : diferenciasDentroDelTope contrato a.diferenciasDeCantidades = true)
    (h2 : ordenesDentroDelTope contrato a.ordenesDeTrabajo = true) :
    aumentosDeObraNormales contrato a = true := by
  have h5' := of_decide_eq_true h5
  have h2' := of_decide_eq_true h2
  have ht : 100 * a.total ≤ 15 * contrato := by
    simp only [Aumentos.total]
    omega
  simp [aumentosDeObraNormales, h8, h5, h2, ht]

/-- El margen que sobra en una vía no pasa a otra: 9 % en complementarios excede aunque no haya nada más. -/
example : aumentosDeObraNormales (usd 100000) ⟨usd 8000, usd 5000, usd 2000⟩ = true ∧
    aumentosDeObraNormales (usd 100000) ⟨usd 9000, 0, 0⟩ = false := by decide

/-- Art. 101: "El valor de los contratos complementarios de consultoría no podrá exceder del quince por
ciento (15%) del valor del contrato principal." Los servicios quedan en la regla general del 8 % (I-2118). -/
def topeDeComplementarios : Objeto → Nat
  | .consultoria => 15
  | _ => 8

/-- Complementarios de un servicio o de una consultoría. Con caso excepcional e informe favorable, el Art. 101
sube al 35 % "el valor de los contratos complementarios de consultoría"; no nombra a los servicios. Las obras
tienen su propia cuenta, abajo. -/
def complementariosValidos (o : Objeto) (contrato complementarios : Nat)
    (casoExcepcional informeFavorable : Bool) : Bool :=
  decide (100 * complementarios ≤ topeDeComplementarios o * contrato) ||
    (o == .consultoria && casoExcepcional && informeFavorable &&
      decide (100 * complementarios ≤ 35 * contrato))

/-- Una consultoría puede crecer 35 % con informe favorable; un servicio no pasa del 8 % ni con informe. -/
example : complementariosValidos .consultoria (usd 100000) (usd 35000) true true = true ∧
    complementariosValidos .consultoria (usd 100000) (usd 15001) false false = false ∧
    complementariosValidos .bienOServicio (usd 100000) (usd 8001) true true = false := by decide

/-! ## Art. 101: el caso excepcional del 35 % -/

/-- Art. 101: "La Contraloría General del Estado tendrá el término de treinta (30) días para emitir su
informe, caso contrario se considerará favorable." -/
def informeDeContraloriaFavorable (cal : Calendario) (solicitud hoy : Nat)
    (informe : Option (Nat × Bool)) : Bool :=
  let vencio := decide (solicitud < hoy) && !enTermino cal 30 solicitud hoy
  match informe with
  | some (d, favorable) => if enTermino cal 30 solicitud d then favorable else vencio
  | none => vencio

set_option maxRecDepth 4000 in
/-- Solicitud del lunes 0: sin respuesta, el informe es favorable desde el martes 43. -/
example : informeDeContraloriaFavorable (semanaHabil []) 0 42 none = false ∧
    informeDeContraloriaFavorable (semanaHabil []) 0 43 none = true := by decide

/-- Art. 101: "Solo en casos excepcionales y previo informe favorable del Contralor General del Estado", la
suma de las tres vías en obras y los complementarios de consultoría "podrán alcanzar hasta el treinta y
cinco por ciento (35%) del valor del contrato principal." Las diferencias y las órdenes de trabajo siguen
en su 5 % y su 2 %, porque se pagan sin contrato; el exceso va en contratos complementarios (I-2119). -/
def aumentosDeObraExcepcionales (contrato : Nat) (a : Aumentos) (casoExcepcional informeFavorable : Bool) :
    Bool :=
  casoExcepcional && informeFavorable && diferenciasDentroDelTope contrato a.diferenciasDeCantidades &&
    ordenesDentroDelTope contrato a.ordenesDeTrabajo && decide (100 * a.total ≤ 35 * contrato)

/-- Si el 8 % de los complementarios siguiera vigente en el caso excepcional, el 35 % sería inalcanzable: la
suma no pasaría del 15 %. Por eso el informe favorable tiene que levantar ese tope (I-2119). -/
theorem con_el_ocho_por_ciento_no_se_llega_al_35 (contrato : Nat) (a : Aumentos) (e i : Bool)
    (h : aumentosDeObraExcepcionales contrato a e i = true)
    (h8 : 100 * a.complementarios ≤ 8 * contrato) : 100 * a.total ≤ 15 * contrato := by
  simp only [aumentosDeObraExcepcionales, diferenciasDentroDelTope, ordenesDentroDelTope,
    Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Aumentos.total] at *
  omega

example : aumentosDeObraExcepcionales (usd 100000) ⟨usd 28000, usd 5000, usd 2000⟩ true true = true ∧
    aumentosDeObraExcepcionales (usd 100000) ⟨usd 28001, usd 5000, usd 2000⟩ true true = false ∧
    aumentosDeObraExcepcionales (usd 100000) ⟨usd 28000, usd 5000, usd 2000⟩ true false = false := by
  decide

/-- Art. 101: si no hay informe favorable o se superan los porcentajes, "la máxima autoridad deberá dar por
terminado el contrato, iniciar un nuevo proceso de contratación previo los estudios del caso". -/
def debeTerminarsePorExceso (contrato : Nat) (a : Aumentos) (casoExcepcional informeFavorable : Bool) :
    Bool :=
  !aumentosDeObraNormales contrato a && !aumentosDeObraExcepcionales contrato a casoExcepcional informeFavorable

/-- Ninguna obra puede seguir por esta vía si creció más del 35 %. -/
theorem mas_del_35_termina (contrato : Nat) (a : Aumentos) (e i : Bool)
    (h : 35 * contrato < 100 * a.total) : debeTerminarsePorExceso contrato a e i = true := by
  have h1 : ¬ 100 * a.total ≤ 15 * contrato := by omega
  have h2 : ¬ 100 * a.total ≤ 35 * contrato := by omega
  simp [debeTerminarsePorExceso, aumentosDeObraNormales, aumentosDeObraExcepcionales, h1, h2]

/-! ## Arts. 100 y 104: precios de los rubros nuevos y certificación -/

/-- Art. 100: los rubros nuevos se pagan "a los precios referenciales actualizados de la Entidad
Contratante, si los tuviere; en caso contrario, se los determinará de mutuo acuerdo entre las partes." -/
def precioDelRubroNuevo (referencialDeLaEntidad : Option Centavos) (acordado : Centavos) : Centavos :=
  referencialDeLaEntidad.getD acordado

/-- Vías por las que la entidad contrae más gasto. -/
inductive ViaDeAumento where
  | contratoComplementario
  | obraAdicional
  | ordenDeTrabajo
  | diferenciaDeCantidades
  deriving Repr, DecidableEq

/-- Art. 104: antes de autorizar hace falta la certificación de recursos, "excepto en el caso de diferencia
en cantidades de obra que no impliquen erogación de recursos adicionales." -/
def requiereCertificacion (v : ViaDeAumento) (implicaErogacion : Bool) : Bool :=
  v != .diferenciaDeCantidades || implicaErogacion

end LeyesEcuador.ContratacionPublica
