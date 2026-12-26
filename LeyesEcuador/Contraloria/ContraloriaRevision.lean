import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion
import LeyesEcuador.CodigoCivil.Plazos

/-!
# Recurso de revisión, silencio y juicio contencioso (Ley Orgánica de la Contraloría General del Estado, Arts. 56, 60, 61, 62, 63, 64, 69, 71 y 85)

Autor: Daniel Sánchez

Cuándo cabe pedir a la Contraloría que revise su resolución, cuánto tiene para
responder, qué pasa si no responde y qué decisiones suyas se pueden llevar a juicio.

El silencio no tiene un solo efecto. Si la Contraloría no resuelve la glosa en el
plazo del Art. 56, pierde la competencia (Resolución 12-2021 de la Corte Nacional). Si
no resuelve un recurso en un año, la resolución original queda firme (Art. 71). La
Corte Constitucional desestimó la demanda contra esa regla (45-21-IN/26, 17-XII-2026) y
leyó los Arts. 71 y 85 como complementarios: uno cierra la vía administrativa y el
otro abre la judicial.
-/

namespace LeyesEcuador.Contraloria

open LeyesEcuador.COGEP (Calendario enPlazo enTermino semanaHabil plazo_dentro_de_termino
  enTermino_mono_dias demandaSubjetivaOportuna)
open LeyesEcuador.CodigoCivil (Fecha finPlazoAnios actoEnPlazo derechoNacidoOExpirado diasEntre
  plazo_de_un_anio)

/-! ## Arts. 60, 61 y 64: cuándo cabe el recurso de revisión -/

/-- Causales del Art. 60. -/
inductive CausalDeRevision where
  | errorEvidenteDeHechoODerecho
  | documentosIgnorados
  | documentosFalsosONulosDeclaradosEnSentencia
  | delitoDeServidoresDeLaContraloriaDeclaradoEnSentencia
  deriving Repr, DecidableEq

/-- Un pedido de revisión. -/
structure PedidoDeRevision where
  causal : Option CausalDeRevision
  /-- La resolución es una orden de reintegro. -/
  esOrdenDeReintegro : Bool
  /-- La causa está o estuvo ante el tribunal contencioso administrativo. -/
  enContenciosoAdministrativo : Bool
  /-- El proceso está o estuvo ante la justicia ordinaria, civil o penal. -/
  enJusticiaOrdinaria : Bool
  fundamentadoYDocumentado : Bool
  notificacion : Nat
  interposicion : Nat
  deriving Repr, DecidableEq

/-- Art. 60: se revisan las resoluciones de responsabilidad civil culposa "Con excepción de
las órdenes de reintegro", por una de cuatro causales, como las que fueron "expedidas con
evidente error de hecho o de derecho".

Art. 61: el recurso se interpone "dentro del plazo de sesenta días contado desde el día
siguiente al de la notificación de la resolución original".

Art. 64: no procede "Cuando la causa estuviere en conocimiento o hubiere sido resuelta por
los Tribunales Distritales de lo Contencioso Administrativo", "Si el proceso estuviere
sustanciándose o hubiere sido resuelto por la justicia ordinaria civil o penal", ni "Cuando el
correspondiente recurso no fuere legal o documentadamente fundamentado". -/
def procedeLaRevision (p : PedidoDeRevision) : Bool :=
  p.causal.isSome && !p.esOrdenDeReintegro && !p.enContenciosoAdministrativo &&
    !p.enJusticiaOrdinaria && p.fundamentadoYDocumentado &&
    enPlazo 60 p.notificacion p.interposicion

/-- El Art. 61 y el Art. 64 fijan el mismo borde: el día sesenta cabe y el sesenta y uno
no. También cabe el día de la notificación. -/
example : procedeLaRevision ⟨some .documentosIgnorados, false, false, false, true, 0, 0⟩ = true ∧
    procedeLaRevision ⟨some .documentosIgnorados, false, false, false, true, 0, 60⟩ = true ∧
    procedeLaRevision ⟨some .documentosIgnorados, false, false, false, true, 0, 61⟩ = false := by
  decide

/-- Quien ya demandó no puede volver a la Contraloría: ir primero al tribunal cierra la
revisión. -/
theorem demandar_cierra_la_revision (p : PedidoDeRevision)
    (h : p.enContenciosoAdministrativo = true) : procedeLaRevision p = false := by
  simp [procedeLaRevision, h]

/-- Art. 60: la causal de documentos falsos y la de delitos de los servidores piden que el
hecho esté "declarados en sentencia ejecutoriada" y "así declarados en sentencia
ejecutoriada". El error evidente aparece del propio expediente o de disposiciones legales
expresas, y los documentos ignorados son los que se conocieron después; ninguno pide una
sentencia. -/
def requiereSentenciaPrevia : CausalDeRevision → Bool
  | .documentosFalsosONulosDeclaradosEnSentencia => true
  | .delitoDeServidoresDeLaContraloriaDeclaradoEnSentencia => true
  | _ => false

/-- Art. 61: la Contraloría califica el recurso "En el plazo de treinta días, contado a partir
de la interposición del recurso". -/
def calificadoATiempo (interposicion providencia : Nat) : Bool := enPlazo 30 interposicion providencia

example : calificadoATiempo 0 0 = true ∧ calificadoATiempo 0 30 = true ∧
    calificadoATiempo 0 31 = false := by decide

/-! ## Arts. 62 y 63: efectos y fallo -/

/-- Art. 62: la notificación de la providencia que concede el recurso "suspenderá los efectos
de la resolución original recurrida". Interponerlo no basta: hace falta que se conceda. Los
efectos siguen suspendidos hasta el fallo o hasta que pase el año del Art. 71, cuando la
resolución original queda firme. `caduco` es el resultado de `caducoLaFacultadDeResolver`. -/
def efectosSuspendidos (interpuesto concedidoYNotificado fallado caduco : Bool) : Bool :=
  interpuesto && concedidoYNotificado && !fallado && !caduco

example : efectosSuspendidos true false false false = false ∧
    efectosSuspendidos true true false false = true ∧
    efectosSuspendidos true true false true = false := by decide

/-- Art. 62: "La revisión no constituye requisito previo para impugnar una resolución ante los
Tribunales Distritales de lo Contencioso Administrativo." -/
def puedeDemandarSinRevision (_pidioRevision : Bool) : Bool := true

/-- Lo que el fallo puede hacer con la resolución original. -/
inductive Fallo where
  | confirma
  | revoca
  | modifica
  | sustituye
  deriving Repr, DecidableEq

/-- Art. 63: "en el plazo de sesenta días, contados a partir de dicha notificación, dictará
resolución motivada, en la que confirme, revoque, modifique o sustituya la resolución
original revisada". -/
def falloATiempo (notificacionDeLaProvidencia fallo : Nat) : Bool :=
  enPlazo 60 notificacionDeLaProvidencia fallo

example : falloATiempo 0 0 = true ∧ falloATiempo 0 60 = true ∧ falloATiempo 0 61 = false := by
  decide

/-! ## Art. 71, inciso tercero: un año para resolver el recurso -/

/-- Art. 71: caduca la facultad de resolver los recursos "cuando hubiere transcurrido un año
desde la notificación de la providencia respectiva y no se hubiere expedido la resolución que
resuelva los recursos". Los años se cuentan de fecha a fecha, como manda el Art. 33 del Código
Civil. -/
def caducoLaFacultadDeResolver (notificacion hoy : Fecha) : Bool :=
  derechoNacidoOExpirado (finPlazoAnios notificacion 1) hoy

example : caducoLaFacultadDeResolver ⟨2026, 3, 10⟩ ⟨2027, 3, 10⟩ = false ∧
    caducoLaFacultadDeResolver ⟨2026, 3, 10⟩ ⟨2027, 3, 11⟩ = true := by decide

/-- El plazo del Art. 63 cabe entero dentro del año del Art. 71: quien falla en sesenta días
todavía tiene la facultad. Entre el día sesenta y uno y el año, la Contraloría está en mora
pero todavía puede resolver (I-2817). -/
theorem fallo_en_sesenta_dias_no_caduca (n hoy : Fecha) (hv : n.valida = true)
    (h : hoy.ordinal ≤ n.ordinal + 60) : caducoLaFacultadDeResolver n hoy = false := by
  have ha := (plazo_de_un_anio n hv).1
  simp only [diasEntre] at ha
  simp only [caducoLaFacultadDeResolver, derechoNacidoOExpirado, decide_eq_false_iff_not]
  omega

/-! ## Arts. 56, 71 y 85: qué pasa si la Contraloría no responde -/

/-- Trámites que la Contraloría debe resolver en un plazo. -/
inductive TramitePendiente where
  /-- Confirmar o desvanecer la glosa (Art. 56). -/
  | determinacionDeLaGlosa
  /-- Resolver un recurso de revisión concedido (Art. 63). -/
  | recursoDeRevision
  /-- Resolver la reconsideración de una orden de reintegro (Art. 53). -/
  | reconsideracion
  deriving Repr, DecidableEq

/-- Lo que produce el silencio. -/
inductive EfectoDelSilencio where
  /-- La Contraloría ya no puede determinar la responsabilidad. -/
  | caducaLaDeterminacion
  /-- La resolución original queda firme en la vía administrativa y se puede demandar. -/
  | quedaFirmeYSePuedeDemandar
  deriving Repr, DecidableEq

/-- Art. 71: si no se resuelve el recurso, "las resoluciones originales materia de tales
recursos quedarán firmes".

Art. 85: la falta de resolución "causará el efecto de denegación tácita y el interesado podrá
ejercitar las acciones previstas en la ley". El artículo también nombra la "impugnación de
responsabilidades civiles culposas"; el modelo no aplica la denegación tácita a la glosa, que
caduca según el Art. 56 y la Resolución 12-2021 (I-2818). -/
def efectoDelSilencio : TramitePendiente → EfectoDelSilencio
  | .determinacionDeLaGlosa => .caducaLaDeterminacion
  | .recursoDeRevision => .quedaFirmeYSePuedeDemandar
  | .reconsideracion => .quedaFirmeYSePuedeDemandar

/-- El silencio favorece al glosado antes de la resolución y lo perjudica después: solo la
glosa sin resolver se cae. -/
theorem silencio_favorece_solo_en_la_glosa (t : TramitePendiente) :
    efectoDelSilencio t = .caducaLaDeterminacion ↔ t = .determinacionDeLaGlosa := by
  cases t <;> simp [efectoDelSilencio]

/-! ## Art. 69: qué se puede llevar a juicio -/

/-- Decisiones y documentos de la Contraloría. -/
inductive ActoDeLaContraloria where
  | resolucionDeResponsabilidadAdministrativa
  | resolucionDeResponsabilidadCivilCulposa
  | informeDeAuditoria
  | dictamenOInformeLegal
  | indicioDeResponsabilidadPenal
  deriving Repr, DecidableEq

/-- Art. 69: se impugnan las resoluciones "que impliquen establecimiento de responsabilidades
administrativas y civiles culposas"; no se impugnan "los informes de auditoría, de exámenes
especiales, los que consistan en dictámenes o informes que le corresponda emitir de acuerdo
con la ley, ni las actuaciones que establecieren indicios de responsabilidad penal". -/
def esImpugnable : ActoDeLaContraloria → Bool
  | .resolucionDeResponsabilidadAdministrativa => true
  | .resolucionDeResponsabilidadCivilCulposa => true
  | _ => false

/-- El informe del que nace la glosa no se impugna; la resolución que la confirma, sí. -/
example : esImpugnable .informeDeAuditoria = false ∧
    esImpugnable .resolucionDeResponsabilidadCivilCulposa = true := by decide

/-! ## Art. 63: demandar después de la revisión -/

/-- Art. 63: "la acción contencioso administrativa puede ser planteada dentro de los sesenta
días de haberse fallado dicho recurso de revisión". -/
def dentroDelPlazoDelArt63 (fallo demanda : Nat) : Bool := enPlazo 60 fallo demanda

/-- Término que aplica el modelo: los noventa días hábiles del Art. 306 del COGEP desde que se
notifica el fallo, por la misma razón que en la destitución (I-2812). -/
def demandaTrasLaRevision (cal : Calendario) (notificacionDelFallo demanda : Nat) : Bool :=
  demandaSubjetivaOportuna cal notificacionDelFallo demanda

/-- Demandar dentro de los sesenta días de calendario de la LOCGE siempre está dentro de los
noventa días hábiles del COGEP, si el fallo se notificó el mismo día. -/
theorem sesenta_dias_es_lo_seguro (cal : Calendario) (f d : Nat)
    (h : dentroDelPlazoDelArt63 f d = true) : demandaTrasLaRevision cal f d = true :=
  enTermino_mono_dias cal (by decide) (plazo_dentro_de_termino cal h)

set_option maxRecDepth 4000 in
/-- El día 61 ya no cabe con la LOCGE y todavía cabe con el COGEP. -/
example : dentroDelPlazoDelArt63 0 61 = false ∧
    demandaTrasLaRevision (semanaHabil []) 0 61 = true := by decide

end LeyesEcuador.Contraloria
