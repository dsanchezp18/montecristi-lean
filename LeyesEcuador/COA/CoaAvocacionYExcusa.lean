import LeyesEcuador.COGEP.Recusacion
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion

/-!
# Avocación, conflictos y excusa (Código Orgánico Administrativo, Arts. 78 a 88 y 144)

Autor: Daniel Sánchez

Cuándo un órgano superior toma para sí un asunto, quién resuelve un conflicto de competencia y
cuándo una persona servidora debe apartarse de un caso.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

/-! ## Arts. 78 a 80: avocación -/

/-- Quién quiere avocar un asunto. -/
structure Avocacion where
  esSuperiorJerarquico : Bool
  esElDelegante : Bool
  /-- Circunstancias técnicas, económicas, sociales, jurídicas o territoriales. -/
  convenienteONecesaria : Bool
  notificadaAntesDelActo : Bool
  deriving Repr, DecidableEq

/-- Art. 78: "Los órganos superiores pueden avocar para sí el conocimiento de un asunto" de sus
dependientes cuando las circunstancias "lo hagan conveniente o necesario"; se notifica "con
anterioridad a la expedición del acto administrativo". Art. 79: entre órganos no dependientes, el
asunto "puede ser avocado únicamente por el órgano delegante". -/
def avocacionValida (a : Avocacion) : Bool :=
  (a.esSuperiorJerarquico || a.esElDelegante) && a.convenienteONecesaria &&
    a.notificadaAntesDelActo

example : avocacionValida ⟨false, false, true, true⟩ = false ∧
    avocacionValida ⟨false, true, true, true⟩ = true ∧
    avocacionValida ⟨true, false, true, false⟩ = false := by decide

/-- Decisiones de trámite que este Código deja sin recurso propio. -/
inductive DecisionDeTramite where
  | avocar
  | acumularODisgregar
  | otra
  deriving Repr, DecidableEq

/-- Art. 80: "Contra la decisión de avocación no cabe recurso", pero se discute "con ocasión del
recurso que se interponga contra el acto administrativo". Art. 144: "Contra la decisión de
acumulación o disgregación no procede recurso alguno." -/
def sinRecursoPropio : DecisionDeTramite → Bool
  | .avocar | .acumularODisgregar => true
  | .otra => false

/-- Solo la avocación tiene escrito cuándo se discute: al recurrir el acto final. -/
def seDiscuteConElActoFinal (d : DecisionDeTramite) : Bool := decide (d = .avocar)

/-! ## Art. 85: conflictos de competencia -/

/-- Quién resuelve el conflicto. -/
inductive QuienDirime where
  | maximaAutoridad
  | superiorComun
  | tribunalContenciosoAdministrativo
  | loQueDigaLaConstitucionYLaLey
  deriving Repr, DecidableEq

/-- Art. 85: los conflictos "entre órganos administrativos de la misma administración pública serán
resueltos por su máxima autoridad". Si no existe un superior que dirima, "se resolverá por una o un
juzgador del Tribunal Distrital de lo Contencioso Administrativo". Los conflictos "entre la
administración pública central y los Gobiernos Autónomos Descentralizados o entre estos, serán
resueltos conforme con lo dispuesto en la Constitución y la ley". -/
def quienDirime (mismaAdministracion intervieneUnGAD haySuperior : Bool) : QuienDirime :=
  if mismaAdministracion then .maximaAutoridad
  else if intervieneUnGAD then .loQueDigaLaConstitucionYLaLey
  else if haySuperior then .superiorComun
  else .tribunalContenciosoAdministrativo

/-- Art. 85: quien se considera incompetente remite el asunto "en el término de tres días desde la
fecha en que tuvo conocimiento", y el superior se pronuncia "en el término de tres días". -/
def terminoParaRemitirElAsunto : Nat := 3
def terminoParaDirimir : Nat := 3

/-- Dentro de la administración, remitir y dirimir ocupan a lo más seis días hábiles. Ante el
tribunal, el conflicto entre órganos administrativos puede tomar trece (COGEP, Art. 14A). -/
theorem dirimir_dentro_es_mas_rapido :
    terminoParaRemitirElAsunto + terminoParaDirimir = 6 ∧
      terminoParaRemitirElAsunto + terminoParaDirimir < COGEP.maximoConflictoAdministrativo := by
  decide

/-! ## Arts. 86 a 88: excusa y recusación -/

/-- Relación del servidor con el asunto. Los grados de parentesco son `none` si no hay. -/
structure RelacionConElAsunto where
  interesPersonal : Bool
  /-- Número 2: negocios con contribuyentes o contratistas del Estado a quienes debe atender. -/
  negociosConQuienAtiende : Bool
  /-- Número 3: grado más cercano con cualquiera de los interesados o con su representante legal,
  mandatario o administrador. -/
  consanguinidad : Option Nat
  /-- Número 3: afinidad con esas mismas personas. -/
  afinidad : Option Nat
  amistadEnemistadOConflicto : Bool
  /-- Número 5: representante, perito o testigo en el mismo procedimiento. -/
  intervinoEnElProcedimiento : Bool
  /-- Número 6: tiene hoy relación laboral con la persona interesada. -/
  relacionLaboral : Bool
  /-- Meses desde que le prestó servicios profesionales; `none` si nunca. -/
  mesesDesdeSusServicios : Option Nat
  deriving Repr, DecidableEq

/-- Art. 86: son causas "Tener interés personal o profesional en el asunto"; "Mantener relaciones
comerciales, societarias o financieras" con contribuyentes o contratistas que deba atender; "Ser
pariente hasta el cuarto grado de consanguinidad o segundo de afinidad de cualquiera de los
interesados, de su representante legal, mandatario o administrador"; "Tener amistad íntima,
enemistad manifiesta, conflicto de intereses o controversia pendiente"; "Haber intervenido como
representante, perito o testigo en el procedimiento"; y la relación laboral o los servicios
prestados "en el año inmediato anterior". -/
def debeExcusarse (r : RelacionConElAsunto) : Bool :=
  r.interesPersonal || r.negociosConQuienAtiende ||
    COGEP.parienteImpedido r.consanguinidad r.afinidad || r.amistadEnemistadOConflicto ||
    r.intervinoEnElProcedimiento || r.relacionLaboral ||
    (match r.mesesDesdeSusServicios with
      | some m => decide (m ≤ 12)
      | none => false)

/-- Quien no podría juzgar a un pariente tampoco puede resolverle un trámite: el límite es el mismo
del COGEP, Art. 22. -/
theorem parentesco_que_impide_juzgar (r : RelacionConElAsunto)
    (h : COGEP.parienteImpedido r.consanguinidad r.afinidad = true) : debeExcusarse r = true := by
  simp [debeExcusarse, h]

/-- El hermano (segundo grado) de quien administra la compañía solicitante tiene que excusarse. -/
example : debeExcusarse ⟨false, false, some 2, none, false, false, false, none⟩ = true := by decide

example : debeExcusarse ⟨false, false, some 5, none, false, false, false, some 13⟩ = false ∧
    debeExcusarse ⟨false, false, none, none, false, false, false, some 12⟩ = true := by decide

/-- Art. 87: el superior "debe resolver la excusa en el término de cinco días". Art. 88: si la
persona recusada niega la causa, "el superior resolverá en el término de tres días sobre el mérito
del expediente". -/
def terminoParaResolverLaExcusa : Nat := 5
def terminoParaResolverLaRecusacion : Nat := 3

end LeyesEcuador.COA
