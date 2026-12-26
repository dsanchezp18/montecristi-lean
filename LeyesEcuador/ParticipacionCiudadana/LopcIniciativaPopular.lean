import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoDemocracia.ConsultasYRevocatoria
import LeyesEcuador.Constitucion.Legislacion

/-!
# Iniciativa popular normativa (Ley Orgánica de Participación Ciudadana, Arts. 6 a 12)

Autor: Daniel Sánchez

Qué puede proponer la ciudadanía, con cuántas firmas, qué debe traer el proyecto, quién lo admite y
qué pasa si el órgano no lo trata, lo rechaza o la Presidencia lo objeta. Los números se prueban
iguales a los de los Arts. 103 y 135 de la Constitución y 193 y 194 del Código de la Democracia.
La Sentencia 38-14-AN/20 quitó del Art. 10 las palabras "empezar a": en 180 días el órgano debe
tratar la propuesta, no solo empezar a tratarla.
-/

namespace LeyesEcuador.ParticipacionCiudadana

open LeyesEcuador.Constitucion

/-! ## Art. 6: qué se puede proponer -/

/-- Art. 6: la iniciativa "no podrá referirse a crear, modificar o suprimir impuestos, aumentar el
gasto público o modificar la organización territorial político administrativa del país". Las
materias son las del Art. 135 de la Constitución. -/
def materiaPermitidaIniciativa : MateriaProyecto → Bool
  | .impuestos | .aumentoGastoPublico | .divisionPoliticoAdministrativa => false
  | .otra => true

/-- Lo que la ciudadanía no puede proponer es lo que la Constitución reserva a la Presidencia. La
ley extiende el límite a toda norma, también a las ordenanzas. -/
theorem limite_es_la_reserva_presidencial (m : MateriaProyecto) :
    materiaPermitidaIniciativa m = !soloPresidencia m := by
  cases m <;> rfl

/-- Quién propone. -/
inductive ProponenteIniciativa where
  /-- Persona ciudadana; el dato es si goza de sus derechos políticos. -/
  | ciudadania (enGoceDeDerechosPoliticos : Bool)
  /-- Organización social; el dato es si es lícita. -/
  | organizacionSocial (licita : Bool)
  deriving Repr, DecidableEq

/-- Art. 6: pueden proponer normas "Las ciudadanas y los ciudadanos que estén en goce de sus
derechos políticos, así como, organizaciones sociales lícitas". -/
def puedeProponer : ProponenteIniciativa → Bool
  | .ciudadania g => g
  | .organizacionSocial l => l

/-! ## Art. 7: firmas -/

/-- Art. 7: "un número no inferior al cero punto veinticinco por ciento (0.25%) de las personas
inscritas en el registro electoral de la jurisdicción correspondiente". En centésimas de punto. -/
def respaldoIniciativaLopc : Nat := 25

/-- Las tres normas piden el mismo respaldo. -/
theorem respaldo_iniciativa_tres_normas :
    respaldoIniciativaLopc = respaldoMinimo .iniciativaNormativa ∧
      respaldoIniciativaLopc = CodigoDemocracia.respaldoIniciativaArt193 := ⟨rfl, rfl⟩

/-- En un cantón de 40.000 electores bastan 100 firmas para proponer una ordenanza. -/
example : firmasNecesarias .iniciativaNormativa 40000 = 100 := by decide

/-! ## Art. 8: requisitos del proyecto -/

/-- Los requisitos del Art. 8. La calidad de cada pieza la aprecia quien admite. -/
structure ProyectoPopular where
  titulo : Bool
  exposicionDeMotivos : Bool
  propuestaRedactada : Bool
  identidadDeLaComision : Bool
  firmasDeRespaldo : Bool
  descripcionDelProceso : Bool
  unaSolaMateria : Bool
  deriving Repr

/-- Art. 8: "Título o nombre que lo identifique al proyecto de ley"; "Exposición de motivos
conteniendo una explicación sobre el alcance y contenido de las normas"; "La propuesta normativa
adecuadamente redactada"; "se hará constar la identidad de los miembros de la comisión popular
promotora"; "Las firmas de respaldo de acuerdo con la Constitución y la ley"; "La descripción del
proceso de construcción del proyecto de norma presentado". Art. 8: "Toda propuesta normativa debe
regular una sola materia de forma clara y específica." -/
def cumpleRequisitosArt8 (p : ProyectoPopular) : Bool :=
  p.titulo && p.exposicionDeMotivos && p.propuestaRedactada && p.identidadDeLaComision
    && p.firmasDeRespaldo && p.descripcionDelProceso && p.unaSolaMateria

/-- Al proyecto de ley popular que cumple el Art. 8 solo le puede faltar una cosa de las que pide el
Art. 136 de la Constitución: la lista clara de los artículos que deroga o reforma. El Art. 8
solo pide explicar esas normas en la exposición de motivos. -/
theorem lo_que_falta_para_tramitar (p : ProyectoPopular) (derogaciones : Bool)
    (h : cumpleRequisitosArt8 p = true) :
    seTramita ⟨p.unaSolaMateria, p.exposicionDeMotivos, p.propuestaRedactada, derogaciones⟩
      = derogaciones := by
  simp only [cumpleRequisitosArt8, Bool.and_eq_true] at h
  simp only [seTramita, h.1.1.1.1.1.2, h.1.1.1.1.2, h.2, Bool.and_self, Bool.true_and]

/-! ## Art. 9: admisión -/

/-- Art. 9: el órgano "revisará el cumplimiento de los requisitos de admisibilidad y se pronunciará
en el plazo de quince días". -/
def plazoParaAdmitir : Nat := 15

/-- Art. 9: la comisión promotora "podrá subsanarlo en el plazo de treinta días". -/
def plazoParaSubsanar : Nat := 30

/-- Art. 9: la comisión promotora "podrá solicitar su pronunciamiento a la Corte Constitucional,
quien lo hará en el plazo de treinta días". -/
def plazoDeLaCorte : Nat := 30

/-- Qué pasa con la iniciativa tras la revisión. -/
inductive ResultadoAdmision where
  | seAdmite
  /-- Se notifica el incumplimiento y corre el plazo para subsanar. -/
  | seNotificaParaSubsanar
  | noSeAdmite
  deriving Repr, DecidableEq

/-- Art. 9: "No se podrá rechazar la tramitación de una iniciativa popular, salvo el incumplimiento
de uno o varios de los requisitos establecidos en el artículo anterior." Art. 9: "Dicho
incumplimiento se notificará a la comisión popular promotora, quien podrá subsanarlo en el plazo
de treinta días, luego de lo cual, el máximo órgano decidor competente resolverá la procedencia de
la admisibilidad." `cumpleDesde` es el día en que se completaron los requisitos, si ya se
completaron; `notificado` es el día en que se notificó el incumplimiento, si lo hubo. Lo que se
subsana después de los treinta días no cuenta. -/
def admision (cumpleDesde notificado : Option Nat) (hoy : Nat) : ResultadoAdmision :=
  match cumpleDesde, notificado with
  | some _, none => .seAdmite
  | none, none => .seNotificaParaSubsanar
  | some d, some n => if d ≤ n + plazoParaSubsanar then .seAdmite else .noSeAdmite
  | none, some n => if hoy - n ≤ plazoParaSubsanar then .seNotificaParaSubsanar else .noSeAdmite

/-- Nadie recibe un rechazo directo: sin notificación previa del incumplimiento no hay
inadmisión. -/
theorem sin_notificacion_no_hay_rechazo (c : Option Nat) (hoy : Nat) :
    admision c none hoy ≠ .noSeAdmite := by
  cases c <;> simp [admision]

/-- El proyecto que cumple los requisitos se admite si no hubo notificación de incumplimiento o si se
subsanó dentro de los treinta días. -/
theorem si_cumple_a_tiempo_se_admite (d : Nat) (n : Option Nat) (hoy : Nat)
    (h : n.all (fun n => decide (d ≤ n + plazoParaSubsanar)) = true) :
    admision (some d) n hoy = .seAdmite := by
  cases n <;> simp_all [admision]

example : admision none (some 100) 130 = .seNotificaParaSubsanar := by decide
example : admision none (some 100) 131 = .noSeAdmite := by decide

/-- Notificado el día 100, subsanar el día 130 vale y el día 131 ya no. -/
example : admision (some 130) (some 100) 140 = .seAdmite ∧
    admision (some 131) (some 100) 140 = .noSeAdmite := by decide

/-- Quiénes integran la comisión de calificación. -/
structure ComisionDeCalificacion where
  primeraFuerza : Nat
  segundaFuerza : Nat
  minorias : Nat
  deriving Repr, DecidableEq

/-- Art. 9: la comisión está "conformada por dos representantes de las dos fuerzas políticas más
votadas y un representante de las minorías". Se lee uno por cada fuerza (I-2707). Art. 9: "De
existir solo dos agrupaciones políticas representadas en el órgano legislativo competente, la
comisión se conformará por dos representantes de la fuerza política más votada y un representante
de la segunda." -/
def comisionDeCalificacion (soloDosAgrupaciones : Bool) : ComisionDeCalificacion :=
  if soloDosAgrupaciones then ⟨2, 1, 0⟩ else ⟨1, 1, 1⟩

/-- Con la lectura de I-2707 la comisión siempre tiene tres integrantes, así que no empata. -/
theorem comision_de_tres (d : Bool) :
    (comisionDeCalificacion d).primeraFuerza + (comisionDeCalificacion d).segundaFuerza
      + (comisionDeCalificacion d).minorias = 3 := by
  cases d <;> rfl

/-- Con solo dos agrupaciones, la primera tiene mayoría en la comisión; con más, ninguna. -/
theorem mayoria_en_la_comision (d : Bool) :
    mayoriaAbsoluta (comisionDeCalificacion d).primeraFuerza 3 = d := by
  cases d <;> decide

/-- Art. 9: "si la Corte Constitucional resolviera que la iniciativa normativa popular fuera
admisible, se procederá a notificar al Consejo Nacional Electoral para su tramitación, caso
contrario, se archivará". Sin pedido a la Corte, la inadmisión queda como está. -/
def siguePeseALaInadmision (pidioALaCorte corteLaAdmite : Bool) : Bool :=
  pidioALaCorte && corteLaAdmite

/-! ## Art. 10: tratamiento en 180 días -/

/-- Art. 10: "El órgano con competencia normativa deberá tratar la iniciativa popular normativa, en
el plazo máximo de ciento ochenta días, contados desde la fecha en la que fue notificado por el
Consejo Nacional Electoral; si no lo hace, la propuesta entrará en vigencia de conformidad con la
Constitución." Tratar es conocer, analizar y decidir (Sentencia 38-14-AN/20, párr. 40).

`decision` es el día en que el órgano decidió, si lo hizo; los días se cuentan desde la notificación.
La decisión posterior al día 180 llega cuando la propuesta ya entró en vigencia. -/
def entraEnVigenciaSinDecision (decision : Option Nat) (hoy : Nat) : Bool :=
  !decision.any (fun d => decide (d ≤ 180)) && decide (180 < hoy)

/-- Es la misma regla del Art. 194 del Código de la Democracia, si por tratada se entiende la propuesta
decidida dentro de los 180 días. -/
theorem vigencia_como_codigo_democracia (decision : Option Nat) (hoy : Nat) :
    entraEnVigenciaSinDecision decision hoy
      = CodigoDemocracia.entraEnVigenciaPorOmision (decision.any (fun d => decide (d ≤ 180))) hoy :=
  rfl

/-- La regla hasta 2020, cuando el Art. 10 pedía al órgano "empezar a tratar" la propuesta: con
empezar bastaba. No rige; sirve para medir lo que cambió la sentencia. `inicio` es el día en que el
órgano empezó a tratarla, si lo hizo. -/
def entrabaEnVigenciaHasta2020 (inicio : Option Nat) (hoy : Nat) : Bool :=
  !inicio.any (fun d => decide (d ≤ 180)) && decide (180 < hoy)

/-- La sentencia solo cambia el caso de la propuesta empezada a tiempo y no decidida a tiempo. La
hipótesis `h` dice que no se decide sin haber empezado. -/
theorem lo_que_cambio_la_sentencia (inicio decision : Option Nat) (hoy : Nat) (hoy180 : 180 < hoy)
    (h : decision.any (fun d => decide (d ≤ 180)) = true →
      inicio.any (fun d => decide (d ≤ 180)) = true) :
    entraEnVigenciaSinDecision decision hoy ≠ entrabaEnVigenciaHasta2020 inicio hoy ↔
      inicio.any (fun d => decide (d ≤ 180)) = true ∧
        decision.any (fun d => decide (d ≤ 180)) = false := by
  simp only [entraEnVigenciaSinDecision, entrabaEnVigenciaHasta2020, hoy180, decide_true,
    Bool.and_true]
  revert h
  cases inicio.any (fun d => decide (d ≤ 180)) <;>
    cases decision.any (fun d => decide (d ≤ 180)) <;> simp

example : entraEnVigenciaSinDecision none 180 = false := by decide

/-- Decidida el día 180, la propuesta no entra en vigencia por esta vía; decidida el día 300, ya
estaba vigente desde el 181. -/
example : entraEnVigenciaSinDecision (some 180) 400 = false ∧
    entraEnVigenciaSinDecision (some 300) 400 = true := by decide

/-! ## Art. 11: consulta popular -/

/-- Qué hizo el órgano con el proyecto. -/
inductive DestinoDelProyecto where
  | aprobadoSinCambios
  /-- Modificado; los datos son si la comisión promotora consintió y si el cambio es relevante. -/
  | modificado (consentida relevante : Bool)
  | rechazado
  deriving Repr, DecidableEq

/-- Art. 11: "En caso de rechazo o modificación no consentida del proyecto de iniciativa popular
normativa por la Asamblea u órgano con competencia normativa, o bien modificación en términos
relevantes, la comisión popular promotora podrá solicitar al Ejecutivo del nivel de gobierno
correspondiente, la convocatoria a consulta popular". La modificación relevante abre la consulta
aunque se haya consentido (I-2708). -/
def puedePedirConsulta : DestinoDelProyecto → Bool
  | .aprobadoSinCambios => false
  | .modificado consentida relevante => !consentida || relevante
  | .rechazado => true

/-- Solo una modificación consentida y sin importancia cierra la consulta. -/
theorem modificacion_que_cierra (c r : Bool) :
    puedePedirConsulta (.modificado c r) = false ↔ c = true ∧ r = false := by
  cases c <;> cases r <;> decide

/-! ## Art. 12: objeción presidencial y cambio de período -/

/-- Lo que puede hacer la Presidencia ante un proyecto aprobado. -/
inductive ObjecionPresidencial where
  | enmienda
  | vetoTotal
  deriving Repr, DecidableEq

/-- Art. 12: ante un proyecto de ley de iniciativa popular, la Presidencia "podrá enmendar el
proyecto, pero no vetarlo totalmente". En los demás proyectos la objeción total sí existe
(Constitución, Art. 138). -/
def objecionPermitida (iniciativaPopular : Bool) : ObjecionPresidencial → Bool
  | .enmienda => true
  | .vetoTotal => !iniciativaPopular

/-- La diferencia pesa un año: tras una objeción total la Asamblea no puede ratificar antes de 365
días, y al proyecto popular esa espera no se le puede imponer. -/
theorem iniciativa_popular_evita_el_anio (dias votos miembros : Nat) (h : dias < 365) :
    ratificaTrasObjecionTotal dias votos miembros = false ∧
      objecionPermitida true .vetoTotal = false :=
  ⟨objecion_total_un_anio dias votos miembros h, rfl⟩

/-- Art. 12: la autoridad "deberá notificar a la comisión popular promotora de forma inmediata, en
el plazo de cinco días desde su recepción". -/
def notificaObjecionATiempo (recepcion notificacion : Nat) : Bool :=
  COGEP.enPlazo 5 recepcion notificacion

example : notificaObjecionATiempo 10 10 = true := by decide
example : notificaObjecionATiempo 10 15 = true := by decide
example : notificaObjecionATiempo 10 16 = false := by decide

/-- Art. 12: "Una vez emprendido el trámite, la iniciativa popular normativa continuará, no
obstante, la disolución o expiración del mandato del órgano normativo competente." -/
def tramiteContinua (emprendido _seDisolvioOExpiro : Bool) : Bool := emprendido

/-- El fin del mandato del órgano no cambia nada para el trámite. -/
theorem fin_de_mandato_no_archiva (e : Bool) : tramiteContinua e true = tramiteContinua e false :=
  rfl

end LeyesEcuador.ParticipacionCiudadana
