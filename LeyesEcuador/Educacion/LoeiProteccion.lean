import LeyesEcuador.Constitucion.Asamblea

/-!
# Denuncia, medidas de protección y Juntas de Resolución de Conflictos (LOEI, Arts. 18, 21, 95, 109, 112, 119, 121, 125, 127, 128, 131 y 216)

Autor: Daniel Sánchez

Cuánto tiempo hay para denunciar una vulneración de derechos, cuándo se suspende al presunto agresor,
qué conflictos admiten diálogo y cómo se integran las Juntas Distritales de Resolución de Conflictos.
El tiempo para denunciar se cuenta en horas.
-/

namespace LeyesEcuador.Educacion

open Constitucion (mayoriaAbsoluta)

/-! ## Arts. 18, 95, 112 y 216: plazo para denunciar -/

/-- Art. 112: quienes conozcan "un acto de vulneración de derechos contra estudiantes u otra persona de
la comunidad educativa" deben "denunciarlo a las autoridades competentes, en el plazo máximo de
cuarenta y ocho horas." Horas desde que lo conocen. Es la regla general: el establecimiento particular y
sus promotores deben denunciar algunos hechos de inmediato (`denunciaDelEstablecimientoValida`). -/
def denunciaEnPlazo (horasDesdeQueLoConoce : Nat) : Bool := decide (horasDesdeQueLoConoce ≤ 48)

/-- Art. 18, literal t: los docentes deben poner en conocimiento de la máxima autoridad los hechos "que
impliquen cualquier forma de violencia, en especial de naturaleza sexual, en un plazo máximo de
cuarenta y ocho horas, sin perjuicio de la obligación de denuncia ante los órganos jurisdiccionales
correspondientes." -/
def avisoDelDocenteEnPlazo (horasDesdeQueLoConoce : Nat) : Bool := decide (horasDesdeQueLoConoce ≤ 48)

/-- El docente tiene el mismo plazo que da el Art. 112 al resto de la comunidad educativa. No es el de los
promotores y autoridades de los establecimientos particulares y fiscomisionales en los hechos que deben
denunciar de inmediato. -/
theorem mismo_plazo_docente_y_comunidad (h : Nat) :
    avisoDelDocenteEnPlazo h = denunciaEnPlazo h := rfl

/-- Hecho que conoce el establecimiento. -/
inductive HechoConocido where
  | acosoAbusoOViolenciaSexual
  /-- Otro hecho de naturaleza penal. -/
  | otroPenal
  | otraVulneracion
  deriving Repr, DecidableEq

/-- Art. 95, literal h: el establecimiento particular pone en conocimiento de la Fiscalía, "en forma
inmediata, cualquier forma de abuso sexual o de cualquier otra naturaleza penal". Art. 216: los promotores y
las autoridades de los particulares y fiscomisionales responden de "denunciar de manera inmediata todo tipo
de infracción vinculada a acoso, abuso o violencia sexual". -/
def debeDenunciarDeInmediato (fiscomisional : Bool) : HechoConocido → Bool
  | .acosoAbusoOViolenciaSexual => true
  | .otroPenal => !fiscomisional
  | .otraVulneracion => false

/-- Arts. 95, literal h, 112 y 216: si el establecimiento, por sus promotores y autoridades, denunció a
tiempo. La inmediatez no tiene un número de horas en la ley y se recibe como dato; en lo demás rigen las
cuarenta y ocho horas. -/
def denunciaDelEstablecimientoValida (fiscomisional : Bool) (h : HechoConocido)
    (denuncioDeInmediato : Bool) (horas : Nat) : Bool :=
  denunciaEnPlazo horas && (!debeDenunciarDeInmediato fiscomisional h || denuncioDeInmediato)

/-- Esperar 48 horas cumple con la regla general y no con la de la violencia sexual. -/
example : denunciaDelEstablecimientoValida false .otraVulneracion false 48 = true ∧
    denunciaDelEstablecimientoValida false .acosoAbusoOViolenciaSexual false 48 = false ∧
    denunciaDelEstablecimientoValida true .acosoAbusoOViolenciaSexual true 1 = true := by decide

/-- Lo que un docente ya hizo frente a un hecho de violencia. -/
structure ActuacionDelDocente where
  horasHastaElAviso : Nat
  /-- Horas hasta la denuncia ante las autoridades competentes, o `none` si no denunció. -/
  horasHastaLaDenuncia : Option Nat
  deriving Repr, DecidableEq

/-- Art. 18, literal t: avisar a la autoridad educativa no reemplaza la denuncia. Art. 112: la denuncia
tiene su propio "plazo máximo de cuarenta y ocho horas", que obliga también al docente. -/
def docenteCumplio (a : ActuacionDelDocente) : Bool :=
  avisoDelDocenteEnPlazo a.horasHastaElAviso && a.horasHastaLaDenuncia.any denunciaEnPlazo

/-- El aviso interno, por rápido que sea, no basta. -/
theorem aviso_interno_no_basta (h : Nat) : docenteCumplio ⟨h, none⟩ = false := by
  simp [docenteCumplio]

example : docenteCumplio ⟨48, some 48⟩ = true ∧ docenteCumplio ⟨49, some 48⟩ = false ∧
    docenteCumplio ⟨48, some 49⟩ = false := by decide

/-- Lo que hizo la autoridad del plantel ante indicios de reclutamiento, consumo de drogas u otro
riesgo. -/
structure RespuestaAlRiesgo where
  activoLaRutaDeInmediato : Bool
  avisoALasAutoridades : Bool
  garantizoLaContinuidadEducativa : Bool
  deriving Repr, DecidableEq

/-- Art. 112, inciso agregado en octubre de 2026: ante "indicios o factores de riesgo relacionados con el
reclutamiento, uso o utilización de niñas, niños y adolescentes" y el consumo de drogas, las autoridades
"activarán de manera inmediata los protocolos y rutas de protección correspondientes y pondrán los hechos
en conocimiento de las autoridades competentes". Art. 109: garantizarán "el acompañamiento psicosocial y
la continuidad educativa". Bastan los indicios y no hay cuarenta y ocho horas de espera. -/
def respuestaAlRiesgoValida (r : RespuestaAlRiesgo) : Bool :=
  r.activoLaRutaDeInmediato && r.avisoALasAutoridades && r.garantizoLaContinuidadEducativa

/-- Avisar a las autoridades y sacar al estudiante del plantel incumple la ley. -/
example : respuestaAlRiesgoValida ⟨true, true, false⟩ = false := by decide

/-! ## Arts. 21 y 95: suspensión del presunto agresor -/

/-- Integridad que está amenazada o afectada. -/
inductive Afectacion where
  | fisica
  | psicologica
  | sexual
  deriving Repr, DecidableEq

/-- Medidas del Art. 21. -/
structure MedidasDeLaJunta where
  denunciarAnteLaAutoridadJudicial : Bool
  suspenderAlPresuntoAgresor : Bool
  deriving Repr, DecidableEq

/-- Art. 21: si la integridad de un estudiante está amenazada o fue afectada, la Junta Distrital
"denunciará ante la autoridad judicial respectiva". "En caso de amenaza o afectación a la integridad
sexual de los y las estudiantes, la Junta Distrital de Resolución de Conflictos procederá a dictar la
suspensión temporal de las funciones o tareas del presunto agresor, como medida de protección." El
texto manda la suspensión solo en el caso sexual. -/
def medidasDeLaJunta (a : Afectacion) : MedidasDeLaJunta :=
  { denunciarAnteLaAutoridadJudicial := true,
    suspenderAlPresuntoAgresor := a == .sexual }

/-- La Junta denuncia siempre; la suspensión es obligatoria solo cuando la afectación es sexual. -/
theorem suspension_solo_si_es_sexual (a : Afectacion) :
    (medidasDeLaJunta a).denunciarAnteLaAutoridadJudicial = true ∧
      ((medidasDeLaJunta a).suspenderAlPresuntoAgresor = true ↔ a = .sexual) := by
  cases a <;> simp [medidasDeLaJunta]

/-- Art. 95, literal c: un establecimiento particular protege a la víctima "dictando la suspensión
inmediata de funciones o actividades de el o los implicados" cuando el abuso atenta "contra su
integridad física, psicológica o sexual". -/
def particularSuspendeAlImplicado (_a : Afectacion) : Bool := true

/-- La regla para el establecimiento particular es más amplia que la de la Junta: suspende también
cuando la afectación es física o psicológica. -/
theorem particular_suspende_en_mas_casos :
    (∀ a, (medidasDeLaJunta a).suspenderAlPresuntoAgresor = true →
      particularSuspendeAlImplicado a = true) ∧
      particularSuspendeAlImplicado .fisica = true ∧
      (medidasDeLaJunta .fisica).suspenderAlPresuntoAgresor = false :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

/-! ## Arts. 119 y 121: prevención -/

/-- Art. 119: la autoridad "supervisará quimestralmente los planes y programas que se estén instaurando
en las instituciones educativas". Un año lectivo tiene dos quimestres. -/
def supervisionesAnuales : Nat := 2

/-- Art. 121, literal b: "en caso de solicitud de reingreso al Sistema Nacional de Educación, la
Autoridad Educativa Nacional procederá de manera obligatoria a realizar la correspondiente
calificación de idoneidad" de quien tiene sentencia por delitos contra la integridad sexual. -/
def exigeCalificacionDeIdoneidad (sentenciaPorDelitoSexual pideReingreso : Bool) : Bool :=
  sentenciaPorDelitoSexual && pideReingreso

/-! ## Art. 125: qué se puede resolver dialogando -/

/-- Clases de conflicto que distingue el Art. 125. -/
inductive Conflicto where
  | ordinario
  | delito
  | violenciaEscolar
  | acosoEscolar
  | hostigamientoAcademico
  deriving Repr, DecidableEq

/-- Art. 125: los espacios de diálogo "son aplicables a aquellos casos que no constituyan delitos,
hechos de violencia escolar, acoso escolar y hostigamiento académico." -/
def admiteSolucionAlternativa : Conflicto → Bool
  | .ordinario => true
  | _ => false

/-- El acoso escolar no se arregla en una mesa de diálogo. -/
theorem acoso_no_se_media : admiteSolucionAlternativa .acosoEscolar = false ∧
    admiteSolucionAlternativa .violenciaEscolar = false := ⟨rfl, rfl⟩

/-! ## Arts. 127 y 128: Juntas Distritales de Resolución de Conflictos -/

/-- Un integrante de la Junta. -/
structure IntegranteDeLaJunta where
  esAbogado : Bool
  acreditaExperienciaYProbidad : Bool
  nombradoPorConcurso : Bool
  deriving Repr, DecidableEq

/-- Art. 127: la Junta "Se conformará por tres abogados o abogadas, quienes deberán acreditar experiencia y
probidad notoria en el ejercicio de su profesión", "nombrados mediante concurso público de méritos y
oposición, y durarán en el cargo por seis años." -/
def juntaBienIntegrada (l : List IntegranteDeLaJunta) : Bool :=
  l.length == 3 && l.all (fun i =>
    i.esAbogado && i.acreditaExperienciaYProbidad && i.nombradoPorConcurso)

/-- Un integrante que no acredita experiencia y probidad basta para que la Junta esté mal integrada. -/
example : juntaBienIntegrada (List.replicate 3 ⟨true, true, true⟩) = true ∧
    juntaBienIntegrada [⟨true, true, true⟩, ⟨true, true, true⟩, ⟨true, false, true⟩] = false := by decide

/-- Con tres integrantes, dos votos hacen mayoría. -/
theorem dos_votos_deciden : mayoriaAbsoluta 2 3 = true ∧ mayoriaAbsoluta 1 3 = false := by decide

/-- Años que dura en el cargo un integrante de la Junta (Art. 127). -/
def aniosEnLaJunta : Nat := 6

/-- Art. 127: la impugnación "se concederá únicamente en el efecto devolutivo; por excepción, podrá
solicitarse el efecto suspensivo cuando se justifique que la ejecución de la resolución causaría grave
daño al afectado o a la institución educativa." La sanción se ejecuta salvo que se haya pedido y
justificado la excepción. -/
def sancionSeEjecutaPendienteLaImpugnacion (pidioSuspension justificoGraveDanio : Bool) : Bool :=
  !(pidioSuspension && justificoGraveDanio)

/-- Impugnar sin pedir y justificar la suspensión no detiene la sanción. -/
theorem impugnar_no_suspende (g : Bool) :
    sancionSeEjecutaPendienteLaImpugnacion false g = true ∧
      sancionSeEjecutaPendienteLaImpugnacion true false = true := by
  simp [sancionSeEjecutaPendienteLaImpugnacion]

/-- Gravedad de una falta (Arts. 206 a 209 y 211). -/
inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving Repr, DecidableEq

/-- Cómo llega una falta a la Junta. -/
inductive PapelDeLaJunta where
  | primeraInstancia
  | apelacion
  deriving Repr, DecidableEq

/-- Art. 128, literal b: la Junta resuelve "los sumarios administrativos que se hayan dispuesto sobre
las faltas graves o muy graves". Literal e: resuelve también "las apelaciones a las sanciones leves que
presentaren los estudiantes, docentes y directivos". -/
def papelDeLaJunta : Gravedad → PapelDeLaJunta
  | .leve => .apelacion
  | _ => .primeraInstancia

/-! ## Art. 131: comité de gestión de riesgo -/

/-- Art. 131: el Comité "estará integrado por el rector o su delegado, el inspector general, el
presidente de padres de familia, el representante estudiantil, el representante de los profesores, y el
representante del personal administrativo." -/
inductive MiembroDelComiteDeRiesgo where
  | rectorODelegado
  | inspectorGeneral
  | presidenteDePadres
  | representanteEstudiantil
  | representanteDeProfesores
  | representanteAdministrativo
  deriving Repr, DecidableEq

/-- Todos los miembros. -/
def comiteDeRiesgo : List MiembroDelComiteDeRiesgo :=
  [.rectorODelegado, .inspectorGeneral, .presidenteDePadres, .representanteEstudiantil,
    .representanteDeProfesores, .representanteAdministrativo]

/-- Son seis, así que cuatro hacen mayoría absoluta y tres empatan. -/
theorem comite_de_seis : comiteDeRiesgo.length = 6 ∧ (∀ m, m ∈ comiteDeRiesgo) ∧
    mayoriaAbsoluta 4 6 = true ∧ mayoriaAbsoluta 3 6 = false := by
  refine ⟨rfl, ?_, by decide, by decide⟩
  intro m; cases m <;> decide

end LeyesEcuador.Educacion
