import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.COGEP.Terminos

/-!
# Organización y delegación (Código Orgánico Administrativo, Arts. 45 a 77)

Autor: Daniel Sánchez

Qué entidades forman la administración pública central, cuándo se puede crear un órgano, a quién se
delega una competencia y con qué límites.

El Art. 45 se lee con la condición que fijó la Corte Constitucional en la sentencia 29-21-IN/24.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open Constitucion (alMenos)

/-! ## Arts. 45, 47, 51 y 52: la administración pública central -/

/-- Art. 45, numeral 4: son de la administración pública central las entidades "cuyos órganos de
dirección estén integrados, en la mitad o más, por delegados o representantes" de esa misma
administración. -/
def centralPorSuDirectorio (delegadosDelEjecutivo miembros : Nat) : Bool :=
  alMenos 1 2 delegadosDelEjecutivo miembros

/-- Dos de cuatro bastan; dos de cinco, no. -/
example : centralPorSuDirectorio 2 4 = true ∧ centralPorSuDirectorio 2 5 = false := by decide

/-- Norma que creó la entidad. -/
inductive OrigenDeLaEntidad where
  | constitucion
  | ley
  | decreto
  deriving Repr, DecidableEq

/-- Lo que la Presidencia quiere hacer con la entidad. -/
inductive MedidaDeOrganizacion where
  | suprimir
  | modificarOrganizacionInterna
  deriving Repr, DecidableEq

/-- Art. 45: la Presidencia "puede crear, reformar o suprimir los órganos o entidades de la
administración pública central, cualquiera sea su origen, mediante decreto ejecutivo". Según la
sentencia 29-21-IN/24, en las "creadas por la Constitución o la ley" esa potestad "únicamente se
aplique para la modificación de la organización interna, conforme a lo dispuesto en la norma que las
creó, no siendo posible suprimirlas". -/
def puedeLaPresidencia (o : OrigenDeLaEntidad) (m : MedidaDeOrganizacion)
    (conformeALaNormaQueLaCreo : Bool) : Bool :=
  match o, m with
  | .decreto, _ => true
  | _, .suprimir => false
  | _, .modificarOrganizacionInterna => conformeALaNormaQueLaCreo

/-- Solo se suprime por decreto lo que se creó por decreto. -/
theorem suprimir_solo_lo_creado_por_decreto (o : OrigenDeLaEntidad) (c : Bool) :
    puedeLaPresidencia o .suprimir c = true ↔ o = .decreto := by
  cases o <;> cases c <;> decide

/-- Requisitos para crear un órgano o entidad. El informe es `none` cuando no se requiere. -/
structure CreacionDeOrgano where
  formaYAdscripcion : Bool
  competencias : Bool
  recursos : Bool
  informesPresentados : Option Bool
  /-- Duplica a otro ya existente. -/
  duplica : Bool
  /-- El mismo acto suprime o restringe la competencia del otro. -/
  suprimeORestringeAlOtro : Bool
  deriving Repr, DecidableEq

/-- Art. 51: son requisitos la "Determinación de su forma de integración y su dependencia o
adscripción", la "Delimitación de sus competencias", la "Especificación de los recursos necesarios
para su funcionamiento" y los informes "de los órganos competentes en materia de planificación y
finanzas, cuando se requiera". Art. 52: no se crean órganos que dupliquen otros, "salvo que en el
mismo acto se suprima o restrinja la competencia de estos". -/
def creacionValida (c : CreacionDeOrgano) : Bool :=
  c.formaYAdscripcion && c.competencias && c.recursos && c.informesPresentados.getD true &&
    (!c.duplica || c.suprimeORestringeAlOtro)

example : creacionValida ⟨true, true, true, none, true, false⟩ = false ∧
    creacionValida ⟨true, true, true, none, true, true⟩ = true ∧
    creacionValida ⟨true, true, true, some false, false, false⟩ = false := by decide

/-- Art. 47: la máxima autoridad representa a su entidad y "no requiere delegación o autorización
alguna de un órgano o entidad superior, salvo en los casos expresamente previstos en la ley". -/
def necesitaAutorizacionSuperior (laLeyLaExigeExpresamente : Bool) : Bool :=
  laLeyLaExigeExpresamente

/-! ## Arts. 66 y 68: quién ejerce la competencia -/

/-- Art. 66: si la norma da la competencia a una administración "sin especificar el órgano que la
ejercerá, corresponde a la máxima autoridad de esa administración pública determinarlo". -/
def organoCompetente {α : Type} (enLaNorma : Option α) (determinadoPorMaximaAutoridad : α) : α :=
  enLaNorma.getD determinadoPorMaximaAutoridad

/-- La máxima autoridad no puede cambiar el órgano que ya fijó la norma. -/
theorem la_norma_prevalece {α : Type} (o x y : α) :
    organoCompetente (some o) x = organoCompetente (some o) y := rfl

/-- Título con que un órgano ejerce una competencia. -/
inductive TituloDeLaCompetencia where
  | laPropia
  | delegacion
  | avocacion
  | suplencia
  | subrogacion
  | descentralizacion
  | desconcentracion
  /-- Renuncia, acuerdo entre servidores o cualquier otra vía. -/
  | otro
  deriving Repr, DecidableEq

/-- Art. 68: "La competencia es irrenunciable" y la ejercen los órganos señalados, "salvo los casos de
delegación, avocación, suplencia, subrogación, descentralización y desconcentración cuando se
efectúen en los términos previstos en la ley". -/
def ejerceValidamente (t : TituloDeLaCompetencia) (cumpleLaLey : Bool) : Bool :=
  match t with
  | .laPropia => true
  | .otro => false
  | _ => cumpleLaLey

/-- La competencia no se pasa por acuerdo, aunque las partes cumplan todo lo demás. -/
theorem no_hay_otra_via (c : Bool) : ejerceValidamente .otro c = false := rfl

/-! ## Arts. 69 a 73: delegación -/

/-- A quién se delega. -/
inductive Delegado where
  | dependienteDeLaMismaAdministracion
  | otraAdministracion
  | dependienteParaFirma
  | sujetoPrivado
  deriving Repr, DecidableEq

/-- Lo que se quiere delegar. -/
structure ActoDeDelegacion where
  delegado : Delegado
  /-- Coordinación previa e instrumentación, para otra administración. -/
  coordinacionPrevia : Bool
  /-- Para el sujeto privado, conforme con la ley de la materia. -/
  conformeALeyDeLaMateria : Bool
  competenciaReservada : Bool
  /-- Quien delega ejerce la competencia por delegación. -/
  yaEsDelegada : Bool
  autorizacionExpresaDelTitular : Bool
  disposicionGeneral : Bool
  /-- Resolver un reclamo contra un acto que dictó el propio órgano delegado. -/
  reclamoContraActoPropio : Bool
  /-- Delegación de gestión sobre prestaciones de un contrato público pagado en dinero. -/
  gestionDeContratoPagado : Bool
  deriving Repr, DecidableEq

/-- Art. 69: se delega en órganos "de la misma administración pública, jerárquicamente
dependientes", en "otras administraciones", en titulares de órganos dependientes "para la firma de
sus actos administrativos" y en "Sujetos de derecho privado, conforme con la ley de la materia". La
delegación en otra administración "exige coordinación previa de los órganos o entidades afectados".

Art. 72: no se delegan "Las competencias reservadas por el ordenamiento jurídico a una entidad u
órgano administrativo específico", ni las que "se ejerzan por delegación, salvo autorización expresa
del órgano titular de la competencia", ni "La adopción de disposiciones de carácter general", ni "La
resolución de reclamos en los órganos administrativos que hayan dictado los actos objeto de dicho
reclamo". La de gestión no cubre "prestaciones en los contratos públicos, cuando se la instrumenta
con respecto a una contraprestación dineral". -/
def delegacionPermitida (d : ActoDeDelegacion) : Bool :=
  (match d.delegado with
    | .dependienteDeLaMismaAdministracion | .dependienteParaFirma => true
    | .otraAdministracion => d.coordinacionPrevia
    | .sujetoPrivado => d.conformeALeyDeLaMateria) &&
    !d.competenciaReservada && (!d.yaEsDelegada || d.autorizacionExpresaDelTitular) &&
    !d.disposicionGeneral && !d.reclamoContraActoPropio && !d.gestionDeContratoPagado

/-- La subdelegación necesita siempre la autorización del titular. -/
theorem subdelegar_pide_autorizacion (d : ActoDeDelegacion) (h : d.yaEsDelegada = true)
    (hv : delegacionPermitida d = true) : d.autorizacionExpresaDelTitular = true := by
  simp only [delegacionPermitida, h, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hv
  exact hv.1.1.1.2

/-- La autorización del titular no permite delegar la potestad de dictar normas generales. -/
theorem normas_generales_no_se_delegan (d : ActoDeDelegacion) (h : d.disposicionGeneral = true) :
    delegacionPermitida d = false := by
  simp [delegacionPermitida, h]

example : delegacionPermitida
      ⟨.dependienteDeLaMismaAdministracion, false, false, false, true, false, false, false, false⟩
      = false ∧
    delegacionPermitida
      ⟨.dependienteDeLaMismaAdministracion, false, false, false, true, true, false, false, false⟩
      = true ∧
    delegacionPermitida
      ⟨.otraAdministracion, false, false, false, false, false, false, false, false⟩ = false := by
  decide

/-- Art. 70: contenido de la delegación. El plazo o condición solo va "cuando sean necesarios"
(`none` si no lo son). -/
structure ContenidoDeDelegacion where
  delegado : Bool
  deleganteYAtribucion : Bool
  competenciasOActos : Bool
  plazoOCondicion : Option Bool
  lugarFechaYNumero : Bool
  decisionesPosibles : Bool
  deriving Repr, DecidableEq

/-- Art. 70: la delegación contendrá "La especificación del delegado", la del "órgano delegante y la
atribución para delegar dicha competencia", "Las competencias que son objeto de delegación", "El
plazo o condición, cuando sean necesarios", "lugar, fecha y número" y "Las decisiones que pueden
adoptarse por delegación". -/
def ContenidoDeDelegacion.completo (c : ContenidoDeDelegacion) : Bool :=
  c.delegado && c.deleganteYAtribucion && c.competenciasOActos && c.plazoOCondicion.getD true &&
    c.lugarFechaYNumero && c.decisionesPosibles

/-- Art. 71: "Las decisiones delegadas se consideran adoptadas por el delegante." Autoridad a la que
se atribuye el acto. -/
def autorDelActo {α : Type} (firma : α) (delegante : Option α) : α := delegante.getD firma

/-- Dos personas delegadas por la misma autoridad producen actos de un mismo autor. -/
theorem el_acto_es_del_delegante {α : Type} (firma1 firma2 delegante : α) :
    autorDelActo firma1 (some delegante) = autorDelActo firma2 (some delegante) := rfl

/-- Hechos que pueden poner fin a una delegación. -/
inductive HechoSobreLaDelegacion where
  | revocacion
  | cumplimientoDelPlazo
  | cumplimientoDeLaCondicion
  | cambioDeTitular
  deriving Repr, DecidableEq

/-- Art. 73: la delegación se extingue por "Revocación" y por "El cumplimiento del plazo o de la
condición". "El cambio de titular del órgano delegante o delegado no extingue la delegación de la
competencia". -/
def extingueLaDelegacion : HechoSobreLaDelegacion → Bool
  | .cambioDeTitular => false
  | _ => true

/-- Art. 73: quien permanece en el cargo informa al nuevo titular "dentro los tres días siguientes a
la posesión de su cargo". Se cuentan como hábiles (I-2003). -/
def informeAlNuevoTitularATiempo (cal : COGEP.Calendario) (posesion informe : Nat) : Bool :=
  COGEP.enTermino cal 3 posesion informe

/-- Posesionado el nuevo titular un lunes, el informe cabe ese mismo día y hasta el jueves. -/
example : informeAlNuevoTitularATiempo (COGEP.semanaHabil []) 0 0 = true ∧
    informeAlNuevoTitularATiempo (COGEP.semanaHabil []) 0 3 = true ∧
    informeAlNuevoTitularATiempo (COGEP.semanaHabil []) 0 4 = false := by decide

/-! ## Arts. 74, 76 y 77: delegación de gestión a privados -/

/-- Situación en que se quiere delegar la gestión a un sujeto privado. -/
structure GestionPrivada where
  sectorEstrategicoOServicioPublico : Bool
  necesariaYMotivada : Bool
  sinCapacidadTecnicaOEconomica : Bool
  demandaNoCubierta : Bool
  deriving Repr, DecidableEq

/-- Art. 74: la delegación de sectores estratégicos y servicios públicos es excepcional y motivada,
"cuando no se tenga la capacidad técnica o económica o cuando la demanda del servicio no pueda ser
cubierta por empresas públicas o mixtas con mayoría pública". La de otras actividades económicas "no
está sujeta al criterio de excepcionalidad", "sino a los criterios de eficiencia y eficacia
administrativas". -/
def gestionPrivadaPermitida (g : GestionPrivada) : Bool :=
  !g.sectorEstrategicoOServicioPublico ||
    (g.necesariaYMotivada && (g.sinCapacidadTecnicaOEconomica || g.demandaNoCubierta))

/-- Quién presta el servicio delegado. -/
inductive NivelDelServicio where
  | nacional
  | gobiernoAutonomo
  deriving Repr, DecidableEq

/-- Autoridad que califica la excepción. -/
inductive QuienCalifica where
  | laLeyOLaNormaLocal
  | presidencia
  | maximaAutoridadDelGAD
  deriving Repr, DecidableEq

/-- Art. 77: "Cuando la ley especial no haya determinado la excepcionalidad de modo general, le
corresponde al Presidente de la República, dicha calificación." En los servicios de los Gobiernos
Autónomos Descentralizados "le corresponde esta calificación a su máxima autoridad
administrativa". -/
def quienCalificaLaExcepcion (normaYaLaDetermina : Bool) : NivelDelServicio → QuienCalifica
  | nivel =>
    if normaYaLaDetermina then .laLeyOLaNormaLocal
    else match nivel with
      | .nacional => .presidencia
      | .gobiernoAutonomo => .maximaAutoridadDelGAD

/-- Art. 76, número 1: "La selección del gestor de derecho privado se efectuará mediante concurso
público." -/
def seleccionDeGestorValida (porContrato concursoPublico : Bool) : Bool :=
  !porContrato || concursoPublico

end LeyesEcuador.COA
