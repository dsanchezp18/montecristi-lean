import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.Coplafip.CoplafipRecursos
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Auditoría: independencia, plazos e informes (Ley Orgánica de la Contraloría General del Estado, Arts. 14, 15, 16, 17, 20, 21, 23.2, 25, 26, 28 y 89)

Autor: Daniel Sánchez

Quién puede auditar y a quién, cuánto puede durar una auditoría y qué pasa con
el informe que se aprueba tarde.

El Art. 26 da ciento ochenta días de término desde la orden de trabajo hasta la
aprobación, y treinta de término desde la firma. La Corte Nacional fijó que es
un término fatal: vencido, caduca la facultad de control y la aprobación es nula
(Resolución 10-2021, R.O.-S. 556, 12-X-2021). Los términos corren en días
hábiles y se cuentan con el calendario de `COGEP/Terminos.lean`.

Lean prueba que cumplir uno de los dos términos no basta para cumplir el otro y
que el término de ciento ochenta días del Art. 26 nunca es más corto que un plazo
de ciento ochenta días como el del Art. 56.
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.COGEP
open LeyesEcuador.LOSEP (Vinculo parienteHasta vinculoDeNepotismo)

/-! ## Art. 14: unidades de auditoría interna -/

/-- Art. 14: las instituciones del Estado contarán con una unidad de auditoría
interna "cuando se justifique", y la Contraloría "para su creación o supresión
emitirá informe previo". El texto no dice que el informe deba ser favorable
(I-2803). -/
def puedeCrearseAuditoriaInterna (seJustifica hayInformePrevio : Bool) : Bool :=
  seJustifica && hayInformePrevio

/-- Quién paga la remuneración de un auditor interno. -/
inductive QuienPaga where
  | laPropiaInstitucion
  | contraloria
  deriving Repr, DecidableEq

/-- Art. 14: las remuneraciones y gastos de las unidades "serán cubiertos por las
propias instituciones del Estado a las que ellas sirven y controlan". La
excepción son las máximas autoridades de las unidades de "los Gobiernos Autónomos
Descentralizados", cuyas remuneraciones "serán cubiertas por la Contraloría
General del Estado". -/
def quienPagaAlAuditorInterno (esGAD esMaximaAutoridadDeLaUnidad : Bool) : QuienPaga :=
  if esGAD && esMaximaAutoridadDeLaUnidad then .contraloria else .laPropiaInstitucion

/-- Fuera de los gobiernos autónomos, la entidad controlada paga a todos sus
auditores internos, también al jefe que nombra el Contralor. -/
theorem fuera_del_gad_paga_la_controlada (esMaxima : Bool) :
    quienPagaAlAuditorInterno false esMaxima = .laPropiaInstitucion := rfl

/-! ## Arts. 16 y 17: plan anual e informes de auditoría interna -/

/-- Art. 16: el Plan Anual de Trabajo se presenta a la Contraloría "hasta el 30 de
septiembre de cada año". -/
def planAnualEnPlazo (mes dia : Nat) : Bool := Coplafip.noDespuesDe mes dia 9 30

example : planAnualEnPlazo 9 30 = true ∧ planAnualEnPlazo 10 1 = false := by decide

/-- Art. 17: las unidades enviarán a la Contraloría ejemplares de sus informes "en
el término de ocho días contados desde la fecha de suscripción". Días numerados
como en el calendario del COGEP (día 0, lunes). -/
def informeInternoRemitidoATiempo (cal : Calendario) (suscripcion envio : Nat) : Bool :=
  enTermino cal 8 suscripcion envio

/-- Un informe firmado el lunes (día 0) se puede enviar ese mismo día y hasta el jueves de la
semana siguiente (día 10). -/
example : informeInternoRemitidoATiempo (semanaHabil []) 0 0 = true ∧
    informeInternoRemitidoATiempo (semanaHabil []) 0 10 = true ∧
    informeInternoRemitidoATiempo (semanaHabil []) 0 11 = false := by decide

/-! ## Arts. 15 y 25: independencia del auditor -/

/-- Relación de un auditor con la entidad y con la actividad que va a examinar. -/
structure RelacionDelAuditor where
  /-- Meses completos desde que dejó de servir en la institución; `none` si nunca
  sirvió en ella. -/
  mesesDesdeQueSirvio : Option Nat
  /-- Si sirvió ahí como auditor interno. -/
  fueAuditorInterno : Bool
  /-- Vínculo con quien realizó la actividad. -/
  vinculo : Vinculo
  conflictoDeIntereses : Bool
  deriving Repr, DecidableEq

/-- Art. 25: los auditores no harán auditoría en instituciones "en las que hubieren
prestado sus servicios dentro de los últimos cinco años, excepto en calidad de
auditor interno". Con sesenta meses completos, los cinco años ya pasaron. -/
def sirvioHacePoco (a : RelacionDelAuditor) : Bool :=
  match a.mesesDesdeQueSirvio with
  | none => false
  | some m => decide (m < 60) && !a.fueAuditorInterno

/-- Art. 25: "Tampoco auditarán actividades realizadas por su cónyuge, por sus
parientes comprendidos dentro del cuarto grado de consanguinidad o segundo de
afinidad, ni cuando existiere conflicto de intereses." La unión de hecho no se
nombra (I-2804). -/
def impedidoPorVinculo (a : RelacionDelAuditor) : Bool :=
  a.vinculo == .conyuge || parienteHasta 4 2 a.vinculo || a.conflictoDeIntereses

/-- Arts. 15 y 25: quién puede auditar. Según el Art. 15, las prohibiciones del Art. 25
"se aplicarán en lo pertinente a los auditores internos". El modelo les aplica las de
vínculo y conflicto; servir en la propia entidad no los impide (I-2805). -/
def puedeAuditar (esAuditorInternoDeLaEntidad : Bool) (a : RelacionDelAuditor) : Bool :=
  (esAuditorInternoDeLaEntidad || !sirvioHacePoco a) && !impedidoPorVinculo a

example : puedeAuditar false ⟨some 59, false, .ninguno, false⟩ = false ∧
    puedeAuditar false ⟨some 60, false, .ninguno, false⟩ = true ∧
    puedeAuditar false ⟨some 1, true, .ninguno, false⟩ = true := by decide

/-- Ningún auditor, interno o externo, puede examinar lo que hizo su cónyuge. -/
theorem conyuge_impide_siempre (interno : Bool) (a : RelacionDelAuditor)
    (h : a.vinculo = .conyuge) : puedeAuditar interno a = false := by
  simp [puedeAuditar, impedidoPorVinculo, h]

/-- Todo vínculo que impide auditar también impediría nombrar a la persona según el
Art. 6 de la LOSEP (nepotismo). Al revés no: la unión de hecho impide nombrar y el
Art. 25 no la menciona. -/
theorem vinculos_de_auditoria_dentro_de_nepotismo (v : Vinculo)
    (h : (v == .conyuge || parienteHasta 4 2 v) = true) : vinculoDeNepotismo v = true := by
  cases v <;> simp_all [vinculoDeNepotismo, parienteHasta]

example : vinculoDeNepotismo .unionDeHecho = true ∧
    impedidoPorVinculo ⟨none, false, .unionDeHecho, false⟩ = false := by decide

/-! ## Art. 26: cuánto puede durar una auditoría -/

/-- Fechas de una auditoría, en días del calendario del COGEP. -/
structure TramiteDelInforme where
  ordenDeTrabajo : Nat
  suscripcion : Nat
  aprobacion : Nat
  deriving Repr, DecidableEq

/-- Art. 26: los informes "serán tramitados desde la emisión de la orden de trabajo
de la auditoría, hasta la aprobación del informe en el término máximo de ciento
ochenta días improrrogables". -/
def tramiteEnTermino (cal : Calendario) (t : TramiteDelInforme) : Bool :=
  enTermino cal 180 t.ordenDeTrabajo t.aprobacion

/-- Art. 26: suscritos por el director, los informes "serán aprobados por el
Contralor General o su delegado en el término máximo de treinta días
improrrogables". Los treinta días están dentro de los ciento ochenta, no se suman
(I-2806). -/
def aprobacionEnTermino (cal : Calendario) (t : TramiteDelInforme) : Bool :=
  enTermino cal 30 t.suscripcion t.aprobacion

/-- El informe se aprobó con competencia. La Corte Nacional fijó que fuera del
término del Art. 26 caduca la facultad de control y la aprobación tiene nulidad
absoluta (Resolución 10-2021). -/
def informeAprobadoConCompetencia (cal : Calendario) (t : TramiteDelInforme) : Bool :=
  tramiteEnTermino cal t && aprobacionEnTermino cal t

/-- Un calendario sin sábados, domingos ni feriados, para ejemplos que cuentan
días hábiles uno a uno. -/
private def soloHabiles : Calendario := fun _ => true

set_option maxRecDepth 4000 in
/-- Hay que cumplir los dos términos. Un informe firmado el día hábil 170 y aprobado
trece días hábiles después respeta los treinta y no los ciento ochenta; uno firmado
el día 10 y aprobado el 60 respeta los ciento ochenta y no los treinta. -/
theorem los_dos_terminos_hacen_falta :
    aprobacionEnTermino soloHabiles ⟨0, 170, 183⟩ = true ∧
      tramiteEnTermino soloHabiles ⟨0, 170, 183⟩ = false ∧
      tramiteEnTermino soloHabiles ⟨0, 10, 60⟩ = true ∧
      aprobacionEnTermino soloHabiles ⟨0, 10, 60⟩ = false := by decide

set_option maxRecDepth 4000 in
/-- El informe que se aprueba el mismo día en que se firma se aprobó con competencia. -/
example : informeAprobadoConCompetencia (semanaHabil []) ⟨0, 50, 50⟩ = true := by decide

/-- El término del Art. 26 y el plazo del Art. 56 tienen el mismo número y no duran
lo mismo: lo que llega dentro de ciento ochenta días de calendario siempre llega
dentro de ciento ochenta días hábiles. -/
theorem termino_art26_no_menor_que_plazo_de_180 (cal : Calendario) (t : TramiteDelInforme)
    (h : enPlazo 180 t.ordenDeTrabajo t.aprobacion = true) : tramiteEnTermino cal t = true :=
  plazo_dentro_de_termino cal h

/-- Aprobar antes, desde el día de la firma, nunca hace perder la competencia. -/
theorem aprobar_antes_no_perjudica (cal : Calendario) (t : TramiteDelInforme) (antes : Nat)
    (ho : t.ordenDeTrabajo ≤ antes) (hs : t.suscripcion ≤ antes) (ha : antes ≤ t.aprobacion)
    (h : informeAprobadoConCompetencia cal t = true) :
    informeAprobadoConCompetencia cal { t with aprobacion := antes } = true := by
  simp only [informeAprobadoConCompetencia, tramiteEnTermino, aprobacionEnTermino,
    Bool.and_eq_true] at h ⊢
  have paso : ∀ {dias n : Nat}, n ≤ antes → enTermino cal dias n t.aprobacion = true →
      enTermino cal dias n antes = true := by
    intro dias n hn ht
    rcases Nat.lt_or_eq_of_le hn with hlt | heq
    · exact enTermino_antes cal hlt ha ht
    · simp [enTermino, heq]
  exact ⟨paso ho h.1, paso hs h.2⟩

/-! ## Art. 23.2: auditoría forense detectiva -/

/-- Art. 23.2: "Se debe realizar auditoría forense detectiva cuando existan
indicios de responsabilidad penal en conductas penadas por la Ley" y su informe "se
remitirá a la Fiscalía General del Estado". Las dos cosas dependen de los indicios:
¿es obligatoria la auditoría?, ¿se remite el informe? -/
def forenseDetectiva (indiciosDePenal informeConIndicios : Bool) : Bool × Bool :=
  (indiciosDePenal, informeConIndicios)

example : forenseDetectiva true false = (true, false) := rfl

/-! ## Arts. 20, 21 y 89: opinión profesional y firma -/

/-- Clases de auditoría que la ley distingue por su resultado. -/
inductive ClaseDeAuditoria where
  | financiera
  | deGestion
  | examenEspecial
  deriving Repr, DecidableEq

/-- Art. 20: la auditoría financiera "concluirá con la elaboración de un informe profesional de
auditoría, en el que se incluirán las opiniones correspondientes".

Art. 21: el resultado de la auditoría de gestión "no implica la emisión de una opinión
profesional, sino la elaboración de un informe amplio". -/
def llevaOpinionProfesional : ClaseDeAuditoria → Bool
  | .financiera => true
  | .deGestion => false
  | .examenEspecial => false

/-- Quién firma. -/
inductive Firmante where
  | jefeDeLaUnidadDeAuditoriaExterna
  | contadorPublicoAutorizado
  deriving Repr, DecidableEq

/-- Art. 89: los informes "que no impliquen la emisión de un dictamen profesional, serán
suscritos por quien ejerciere la jefatura o dirección de la pertinente unidad de auditoría
externa"; "La opinión profesional a los estados financieros será suscrita por un contador
público autorizado". -/
def quienFirma (c : ClaseDeAuditoria) : Firmante :=
  if llevaOpinionProfesional c then .contadorPublicoAutorizado
  else .jefeDeLaUnidadDeAuditoriaExterna

/-- De las tres clases, solo la financiera necesita la firma de un contador. -/
theorem contador_solo_en_la_financiera (c : ClaseDeAuditoria) :
    quienFirma c = .contadorPublicoAutorizado ↔ c = .financiera := by
  cases c <;> decide

/-! ## Art. 28: auditoría por compañías privadas -/

/-- Art. 28: la Contraloría puede contratar compañías privadas de auditoría "cuando
así lo determinen convenios internacionales, o cuando la materia a auditarse exija
personal especializado del que no disponga". -/
def puedeContratarFirmaPrivada (loDeterminaUnConvenio exigePersonalEspecializado
    disponeDeEsePersonal : Bool) : Bool :=
  loDeterminaUnConvenio || (exigePersonalEspecializado && !disponeDeEsePersonal)

/-- Si la Contraloría ya tiene ese personal, solo un convenio internacional
permite contratar afuera. -/
theorem con_personal_propio_solo_por_convenio (convenio especializado : Bool) :
    puedeContratarFirmaPrivada convenio especializado true = convenio := by
  cases convenio <;> cases especializado <;> rfl

/-- Art. 28: "Los costos de la auditoría externa privada correrán a cargo de la
institución auditada." Costo para la Contraloría y para la institución. -/
def repartoDelCosto (costo : Centavos) : Centavos × Centavos := (0, costo)

end LeyesEcuador.Contraloria
