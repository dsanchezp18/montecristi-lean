import LeyesEcuador.ContratacionPublica.ContratacionAmbito

/-!
# Estudios, pliegos, ofertas y adjudicación (LOSNCP, Arts. 18, 23, 25, 28, 29, 31, 32, 33, 39, 40, 41 y 80)

Autor: Daniel Sánchez

Qué puede cobrar y cambiar la entidad mientras el procedimiento está abierto, cuándo se declara
desierto o se cancela, qué pasa con el adjudicatario que no firma y quién puede ser consultor.
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino enPlazo semanaHabil)
open CodigoCivil

/-! ## Art. 18: documentos del RUP -/

/-- Art. 18: las entidades no pueden "exigir a sus oferentes o proveedores la presentación de los documentos ya
solicitados para la obtención del RUP." Documentos que sí se pueden pedir de una lista. -/
def documentosExigibles (pedidos entregadosParaElRUP : List Nat) : List Nat :=
  pedidos.filter (fun d => !entregadosParaElRUP.contains d)

example : documentosExigibles [1, 2, 3] [2, 5] = [1, 3] := by decide

/-! ## Art. 23: estudios -/

/-- Art. 23: quien elaboró los estudios informa al administrador del contrato, si este se lo pide, "en el término máximo de
quince (15) días contados desde la notificación, sobre la existencia de justificación para suscribir
contratos complementarios, órdenes de trabajo y diferencias en cantidades de obra que superen el
quince por ciento (15%) del valor del contrato principal." Hay que informar solo si los tres rubros
juntos pasan del 15 % (I-2106). -/
def consultorDebeInformar (contrato rubrosAdicionales : Centavos) : Bool :=
  decide (15 * contrato < 100 * rubrosAdicionales)

def informeDelConsultorATiempo (cal : Calendario) (notificacion informe : Nat) : Bool :=
  enTermino cal 15 notificacion informe

/-! ## Art. 25: consorcio -/

/-- Art. 25: "No se podrán presentar ofertas en compromiso de consorcio o asociación, cuando se trate
de procedimientos en los que se cursa invitación específica o directa a los proveedores, salvo que
todos los miembros hayan sido invitados." Y según el Art. 19, "los integrantes deben constar inscritos
y habilitados en el RUP." Cada miembro se describe con dos datos: habilitado e invitado. -/
def consorcioPuedeOfertar (porInvitacionDirecta : Bool) (miembros : List (Bool × Bool)) : Bool :=
  miembros.all (fun m => m.1 && (!porInvitacionDirecta || m.2))

example : consorcioPuedeOfertar true [(true, true), (true, false)] = false := by decide
example : consorcioPuedeOfertar false [(true, true), (true, false)] = true := by decide

/-- Un solo miembro sin habilitar en el RUP cierra la puerta a todo el consorcio. -/
theorem un_inhabilitado_excluye_al_consorcio (inv : Bool) (ms : List (Bool × Bool)) (i : Bool)
    (h : (false, i) ∈ ms) : consorcioPuedeOfertar inv ms = false := by
  simp only [consorcioPuedeOfertar, List.all_eq_false]
  exact ⟨_, h, by simp⟩

/-! ## Art. 28: pliegos -/

/-- Art. 28: "En ningún procedimiento de contratación, sea cual sea su monto o modalidad, se cobrará
valor alguno por derecho de inscripción." Solo el adjudicado "pagará a la entidad el valor previsto en
forma previa en los pliegos, y con el cual se cubra exclusivamente los costos de levantamiento de
textos, reproducción y edición de los pliegos". Valor que se puede cobrar: nada a quien no gana, y al
que gana, lo previsto sin pasar del costo. -/
def cobroPorPliegos (esAdjudicado : Bool) (previstoEnPliegos costoDeEdicion : Centavos) : Centavos :=
  if esAdjudicado then min previstoEnPliegos costoDeEdicion else 0

/-- Lo que la entidad puede cobrar no crece con el presupuesto: nunca pasa del costo de editar. -/
theorem cobro_acotado_por_el_costo (a : Bool) (v c : Centavos) : cobroPorPliegos a v c ≤ c := by
  unfold cobroPorPliegos
  split
  · exact Nat.min_le_right v c
  · exact Nat.zero_le c

/-- Partes de los pliegos que pueden querer cambiarse en la etapa de preguntas. -/
inductive ParteDelPliego where
  | objetoContractual
  | presupuestoReferencial
  | otra
  deriving Repr, DecidableEq

/-- Art. 28: en preguntas y aclaraciones los pliegos se modifican, pero "En ningún caso se podrán
modificar el objeto contractual y el presupuesto referencial." -/
def aclaracionPuedeModificar : ParteDelPliego → Bool
  | .objetoContractual => false
  | .presupuestoReferencial => false
  | .otra => true

/-! ## Art. 29: vigencia de la oferta -/

/-- Art. 29: "De no preverse el plazo de vigencia se entenderá que la oferta está vigente hasta la
fecha de celebración del contrato, pudiendo prorrogarse el plazo previsto por disposición de la entidad
contratante." Hasta qué día obliga la oferta; `prorroga` son los días que agregó la entidad al plazo de los
pliegos. -/
def ofertaVigenteHasta (previstoEnPliegos : Option Nat) (prorroga celebracionDelContrato : Nat) : Nat :=
  match previstoEnPliegos with
  | some dia => dia + prorroga
  | none => celebracionDelContrato

example : ofertaVigenteHasta none 0 90 = 90 ∧ ofertaVigenteHasta (some 60) 0 90 = 60 ∧
    ofertaVigenteHasta (some 60) 15 90 = 75 := by decide

/-! ## Arts. 31 y 32: desierto y cancelación -/

/-- Estado del procedimiento cuando se piensa declararlo desierto (Art. 31, letras a a e). -/
structure Procedimiento where
  ofertasPresentadas : Nat
  ofertasInhabilitadas : Nat
  /-- La inconveniencia está sustentada en razones económicas, técnicas o jurídicas. -/
  inconvenienciaMotivada : Bool
  adjudicado : Bool
  /-- La información del adjudicatario resultó inconsistente, simulada o inexacta. -/
  informacionInexactaDelAdjudicatario : Bool
  /-- El contrato no se celebró por causas imputables al adjudicatario. -/
  noSeFirmoPorSuCulpa : Bool
  /-- Hay otra oferta calificada que conviene adjudicar. -/
  hayOtraOfertaConveniente : Bool
  deriving Repr, DecidableEq

/-- Art. 31: "a. Por no haberse presentado oferta alguna; b. Por haber sido inhabilitadas todas las
ofertas o la única presentada, de conformidad con la ley; c. Por considerarse inconveniente para los
intereses nacionales o institucionales todas las ofertas, la única presentada, o la continuación del
procedimiento de contratación, siempre y cuando no se haya adjudicado el contrato." Después de
adjudicar solo cabe por las letras d y e, y solo si no hay otra oferta a la cual adjudicar. -/
def procedeDeclararDesierto (p : Procedimiento) : Bool :=
  decide (p.ofertasPresentadas = 0) ||
    decide (p.ofertasPresentadas ≤ p.ofertasInhabilitadas) ||
    (p.inconvenienciaMotivada && !p.adjudicado) ||
    (p.adjudicado && (p.informacionInexactaDelAdjudicatario || p.noSeFirmoPorSuCulpa) &&
      !p.hayOtraOfertaConveniente)

/-- Con el contrato adjudicado a una oferta hábil, la inconveniencia ya no sirve para declararlo
desierto. -/
theorem adjudicado_no_cabe_inconveniencia (p : Procedimiento) (ha : p.adjudicado = true)
    (ho : p.ofertasInhabilitadas < p.ofertasPresentadas)
    (hi : p.informacionInexactaDelAdjudicatario = false) (hf : p.noSeFirmoPorSuCulpa = false) :
    procedeDeclararDesierto p = false := by
  have h0 : p.ofertasPresentadas ≠ 0 := by omega
  have h1 : ¬ p.ofertasPresentadas ≤ p.ofertasInhabilitadas := by omega
  simp [procedeDeclararDesierto, ha, hi, hf, h0, h1]

/-- Motivos de cancelación (Art. 32). -/
inductive MotivoDeCancelacion where
  | noPersisteLaNecesidad
  | reformaSustancialDelObjeto
  | violacionSustancialDelProcedimiento
  | otro
  deriving Repr, DecidableEq

/-- Art. 32: "En cualquier momento entre la convocatoria y 24 horas antes de la fecha de presentación
de las ofertas, la máxima autoridad de la entidad podrá declarar cancelado el procedimiento". Los
instantes se cuentan en horas. -/
def puedeCancelar (motivo : MotivoDeCancelacion) (convocatoria presentacion ahora : Nat) : Bool :=
  motivo != .otro && decide (convocatoria ≤ ahora) && decide (ahora + 24 ≤ presentacion)

example : puedeCancelar .noPersisteLaNecesidad 0 240 216 = true ∧
    puedeCancelar .noPersisteLaNecesidad 0 240 217 = false := by decide

/-- Presentadas las ofertas, ya no se cancela: queda la declaratoria de desierto. -/
theorem con_ofertas_no_se_cancela (m : MotivoDeCancelacion) (c p a : Nat) (h : p ≤ a) :
    puedeCancelar m c p a = false := by
  have : ¬ a + 24 ≤ p := by omega
  simp [puedeCancelar, this]

/-! ## Arts. 33 y 80: suscripción y adjudicatario fallido -/

/-- Art. 80: "Una vez que cause estado la resolución de adjudicación correspondiente, los contratos de
manera general, se suscribirán en un término máximo de 15 días." -/
def suscripcionATiempo (cal : Calendario) (firmeza suscripcion : Nat) : Bool :=
  enTermino cal 15 firmeza suscripcion

/-- Informar el mismo día del pedido (Art. 23) y firmar el mismo día en que la adjudicación causa estado
(Art. 80) es hacerlo a tiempo. -/
example : informeDelConsultorATiempo (semanaHabil []) 0 0 = true ∧
    suscripcionATiempo (semanaHabil []) 0 0 = true := by decide

/-- A quién se imputa que el contrato no se firme. -/
inductive CausaDeNoFirmar where
  | delAdjudicatario
  | deLaEntidad
  /-- No es imputable a ninguna de las dos partes. -/
  | ajena
  deriving Repr, DecidableEq

/-- Qué sigue cuando no se firma el contrato. -/
inductive TrasNoFirmar where
  /-- Se declara fallido al adjudicatario y se adjudica al siguiente oferente. -/
  | fallidoYSiguienteOferente
  /-- Se declara fallido al adjudicatario y desierto el procedimiento. -/
  | fallidoYDesierto
  /-- La falta es de la entidad: responde por los daños o los gastos del adjudicatario. -/
  | respondeLaEntidad
  /-- La Ley no da consecuencia a la causa ajena a las dos partes. -/
  | sinRegla
  deriving Repr, DecidableEq

/-- Art. 33: "adjudicará el contrato al siguiente oferente según un orden de prelación, de convenir a
los intereses nacionales o institucionales. Si no es posible adjudicar el contrato al oferente según
el orden de prelación, el procedimiento será declarado desierto por oferta fallida". Art. 80: "Si el
contrato no se celebrare por causas imputables a la Entidad Contratante, el adjudicatario podrá
demandar la correspondiente indemnización de los daños y perjuicios". -/
def trasNoFirmar (causa : CausaDeNoFirmar) (siguienteConviene : Bool) : TrasNoFirmar :=
  match causa with
  | .delAdjudicatario => if siguienteConviene then .fallidoYSiguienteOferente else .fallidoYDesierto
  | .deLaEntidad => .respondeLaEntidad
  | .ajena => .sinRegla

/-- El adjudicatario fallido queda suspendido justo el tiempo que fija el Art. 33: "será inhabilitado
del RUP por el plazo de tres (3) años". Es el mismo del Art. 20. -/
theorem fallido_tres_anios : duracionDeLaSuspension .adjudicatarioFallido = .anios 3 := rfl

/-! ## Arts. 39 a 41: consultores -/

/-- Art. 39: se autoriza a los consultores extranjeros "Si en un plazo de ocho (8) días de solicitada
dicha expresión de interés no existen interesados nacionales, o los que manifiesten su interés no
cumplen con la capacidad técnica o experiencia solicitada". `nacionales` dice, por cada interesado,
el día en que se presentó y si cumple. -/
def autorizaConsultoriaExtranjera (solicitud hoy : Nat) (nacionales : List (Nat × Bool)) : Bool :=
  decide (solicitud + 8 < hoy) &&
    !nacionales.any (fun n => n.2 && enPlazo 8 solicitud n.1)

example : autorizaConsultoriaExtranjera 0 9 [(3, false), (10, true)] = true := by decide
example : autorizaConsultoriaExtranjera 0 9 [(8, true)] = false := by decide
/-- El consultor nacional capaz que responde el mismo día del aviso también cierra la puerta. -/
example : autorizaConsultoriaExtranjera 0 9 [(0, true)] = false := by decide
example : autorizaConsultoriaExtranjera 0 8 [] = false := by decide

/-- Art. 40: el consultor individual debe tener "por lo menos título profesional de tercer nivel", y si
es extranjero, "reconocido en el país conforme a la Ley". En un contrato "cuyo plazo sea de hasta seis
meses" basta con presentar el título extranjero sin registrar, sea el consultor nacional o extranjero. -/
def tituloHabilitaAlConsultor (nivel : Nat) (tituloExtranjero registradoEnEcuador : Bool)
    (mesesDelContrato : Nat) : Bool :=
  decide (3 ≤ nivel) && (!tituloExtranjero || registradoEnEcuador || decide (mesesDelContrato ≤ 6))

example : tituloHabilitaAlConsultor 3 true false 6 = true ∧
    tituloHabilitaAlConsultor 3 true false 7 = false := by decide

/-- Art. 41: la empresa nacional debe "tener en su objeto social incluida esta actividad." La extranjera
registrada como consultora en el RUP no puede "ejercer en el país ninguna otra actividad que no sea la
consultoría en los campos de su registro." Contratos que admite cada una. -/
def empresaConsultoraPuedeContratar (extranjera consultoriaEnSuObjetoSocial esConsultoria
    dentroDeSusCampos : Bool) : Bool :=
  if extranjera then esConsultoria && dentroDeSusCampos
  else !esConsultoria || consultoriaEnSuObjetoSocial

/-- Una consultora extranjera no puede vender bienes al Estado; una nacional sí. -/
example : empresaConsultoraPuedeContratar true true false false = false ∧
    empresaConsultoraPuedeContratar false true false false = true := by decide

end LeyesEcuador.ContratacionPublica
