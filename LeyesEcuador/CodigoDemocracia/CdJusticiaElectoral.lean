import LeyesEcuador.CodigoDemocracia.CdFinanciamientoYContencioso
import LeyesEcuador.CodigoDemocracia.SufragioYPosesion

/-!
# Trámite de las causas ante el Tribunal Contencioso Electoral (Código de la Democracia)

Autor: Daniel Sánchez

Reglas de los Arts. 244, 244.1, 245.1, 245.2, 245.4, 245.5, 248, 248.1, 248.3,
263, 269, 269.1, 269.4, 284 y 371: quién puede recurrir, en qué plazo, qué se
inadmite, cuándo se excusa el juez, cuándo se suspenden los plazos y cuándo queda
ejecutoriada la sentencia.

Los plazos se reciben ya contados en días desde el hecho que los abre (I-1006).
-/

namespace LeyesEcuador.CodigoDemocracia

open Constitucion

/-! ## Arts. 244, 244.1 y 269.1: quién comparece -/

/-- Sobre qué trata la causa. -/
inductive MateriaElectoral where
  | eleccion
  | consultaOReferendum
  | revocatoria
  deriving Repr, DecidableEq

/-- Quién presenta el recurso. -/
inductive Recurrente where
  /-- Partido, movimiento, alianza o candidato. En la democracia directa cuenta
  si se registró para participar en ese proceso. -/
  | sujetoPolitico (registradoEnElProceso : Bool)
  /-- Persona con capacidad de elegir, o persona jurídica. -/
  | otraPersona (derechoSubjetivoVulnerado : Bool)
  /-- Quien pidió la consulta o la revocatoria. -/
  | proponente
  /-- La autoridad a quien se pide revocar el mandato. -/
  | autoridadCuestionada
  | veeduria
  deriving Repr, DecidableEq

/-- Art. 244: los sujetos políticos "pueden proponer los recursos"; las demás
personas, "exclusivamente cuando sus derechos subjetivos hayan sido vulnerados".
En consultas y referéndum, "quienes hayan solicitado el ejercicio de la democracia
directa"; en revocatorias, además, quien es "servidor público de elección popular
a quien se solicite revocar el mandato"; y las organizaciones "que se hubieran
registrado en el Consejo Nacional Electoral para participar activamente en estos
procesos". "Las veedurías ciudadanas no constituyen parte procesal". -/
def puedeRecurrir (m : MateriaElectoral) : Recurrente → Bool
  | .sujetoPolitico registrado => m == .eleccion || registrado
  | .otraPersona vulnerado => vulnerado
  | .proponente => m != .eleccion
  | .autoridadCuestionada => m == .revocatoria
  | .veeduria => false

example : puedeRecurrir .revocatoria (.sujetoPolitico false) = false := by decide
example : puedeRecurrir .consultaOReferendum .autoridadCuestionada = false := by decide

/-- Cómo interviene quien no es parte. -/
inductive IntervencionDeTercero where
  | terceroInteresado (interesDirectoYLegitimo : Bool)
  | amicusCuriae
  deriving Repr, DecidableEq

/-- Art. 244.1: los terceros intervienen "hasta antes de dictar sentencia" si
demuestran "interés directo y legítimo en una causa"; cualquier persona puede
presentar "un escrito de amicus curiae que será admitido al expediente para mejor
resolver hasta antes de la sentencia." -/
def intervencionAdmitida (sentenciaDictada : Bool) : IntervencionDeTercero → Bool
  | .terceroInteresado interes => !sentenciaDictada && interes
  | .amicusCuriae => !sentenciaDictada

/-- El amicus curiae no necesita interés en la causa: lo que se admite a un
tercero se admite también a él. -/
theorem amicus_menos_exigente (s i : Bool)
    (h : intervencionAdmitida s (.terceroInteresado i) = true) :
    intervencionAdmitida s .amicusCuriae = true := by
  cases s <;> cases i <;> simp_all [intervencionAdmitida]

/-- Art. 269.1: por exclusiones o errores del registro electoral "únicamente podrá
presentar el recurso la persona afectada por sí misma o mediante procuración
judicial; salvo cuando la negativa afecte de manera colectiva a un grupo humano
determinado, que podrá presentarse a través de un procurador común." -/
def puedeRecurrirElRegistro (afectadaOSuProcurador afectacionColectiva procuradorComun : Bool) :
    Bool :=
  afectadaOSuProcurador || (afectacionColectiva && procuradorComun)

example : puedeRecurrirElRegistro false false true = false := by decide

/-! ## Arts. 245.1, 245.2 y 245.4: ingreso y admisión -/

/-- Art. 245.1: el órgano administrativo remite el recurso y el expediente
"íntegro y sin calificarlo, dentro del plazo o término máximo de dos días". Es el
plazo del Art. 269: "deberán remitir al Tribunal Contencioso Electoral el
expediente íntegro y original, dentro del plazo máximo de dos días." -/
def expedienteRemitidoATiempo (dias : Nat) : Bool := dias ≤ 2

/-- Qué pasa con el escrito que abre la causa. -/
inductive DestinoDelEscrito where
  | sigueATramite
  | archivo
  deriving Repr, DecidableEq

/-- Art. 245.2: si faltan requisitos, "a excepción de los numerales 1 y 6", el
juez "mandará a aclarar y /o completar en dos días." Si no se cumple, "dispondrá
el archivo de la causa." `faltantes` son los numerales del artículo sin cumplir;
`completadoEnDias`, cuándo se completó. -/
def debeCompletarse (faltantes : List Nat) : Bool := faltantes.any fun n => n != 1 && n != 6

def destinoDelEscrito (faltantes : List Nat) (completadoEnDias : Option Nat) : DestinoDelEscrito :=
  if debeCompletarse faltantes then
    match completadoEnDias with
    | some d => if d ≤ 2 then .sigueATramite else .archivo
    | none => .archivo
  else .sigueATramite

/-- Olvidar la casilla electoral (numeral 6) no archiva la causa; no anunciar
pruebas (numeral 5) sí, si no se completa a tiempo. -/
example : destinoDelEscrito [6] none = .sigueATramite ∧ destinoDelEscrito [5] none = .archivo ∧
    destinoDelEscrito [5, 6] (some 2) = .sigueATramite ∧
    destinoDelEscrito [5] (some 3) = .archivo := by decide

/-- Art. 245.2: con el expediente completo, el juez deberá "en el plazo de dos
días admitir a trámite la causa." Es el plazo del Art. 248.2. -/
def admisionATiempo (dias : Nat) : Bool := dias ≤ diasParaAdmitir

/-- Lo que el Art. 245.4 mira de un escrito. -/
structure EscritoContencioso where
  juezCompetente : Bool
  /-- Asunto interno de una organización sin agotar sus instancias. -/
  faltaAgotarInstanciasInternas : Bool
  pretensionesIncompatibles : Bool
  dentroDelTiempoLegal : Bool
  legitimacionActiva : Bool
  deriving Repr, DecidableEq

/-- Art. 245.4: "Serán causales de inadmisión": la "Incompetencia del órgano
jurisdiccional", no haber "agotado las instancias internas dentro de las
organizaciones políticas", las "pretensiones incompatibles", haber sido
"presentados fuera del tiempo legal establecido" y la "falta de legitimación
activa." -/
def seInadmite (e : EscritoContencioso) : Bool :=
  !e.juezCompetente || e.faltaAgotarInstanciasInternas || e.pretensionesIncompatibles
    || !e.dentroDelTiempoLegal || !e.legitimacionActiva

/-- Solo se admite el escrito sin ninguna de las cinco causales. -/
theorem admitido_sin_causales (e : EscritoContencioso) :
    seInadmite e = false ↔ e = ⟨true, false, false, true, true⟩ := by
  rcases e with ⟨a, b, c, d, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> simp [seInadmite]

/-! ## Arts. 245.5 y 248.3: suspensión de los plazos -/

/-- Motivo para suspender los plazos de una causa. -/
inductive MotivoDeSuspension where
  | recusacionOExcusa
  | aperturaDeUrnas
  | verificacionDeFirmas
  | recursoDeRevision
  | otro
  deriving Repr, DecidableEq

/-- Art. 245.5: en las causas con "incidentes de recusación o excusa", "diligencias
de apertura de urnas y verificación de los paquetes electorales", "verificación de
firmas" y "en el recurso excepcional de revisión, los plazos podrán ser
suspendidos". El Art. 248.3 repite la lista: "los plazos o términos podrán ser
suspendidos". -/
def puedeSuspenderPlazos (m : MotivoDeSuspension) : Bool := m != .otro

/-- Días que cuentan para resolver, sin los de una suspensión permitida. -/
def diasComputables (transcurridos suspendidos : Nat) (m : MotivoDeSuspension) : Nat :=
  if puedeSuspenderPlazos m then transcurridos - suspendidos else transcurridos

/-- La causa se resuelve a tiempo según el plazo del Art. 248.2. -/
def causaResueltaATiempo (c : CausaTCE) (transcurridos suspendidos : Nat)
    (m : MotivoDeSuspension) : Bool :=
  diasComputables transcurridos suspendidos m ≤ diasParaResolver c

/-- Un recurso subjetivo resuelto a los 20 días está a tiempo si la apertura de
urnas lo suspendió seis días; con otro motivo, no. -/
example : causaResueltaATiempo .recursoSubjetivo 20 6 .aperturaDeUrnas = true ∧
    causaResueltaATiempo .recursoSubjetivo 20 6 .otro = false := by decide

/-- La apertura de paquetes tarda entre ocho y doce días (Art. 250). Suspendidos
esos días, el juez conserva los quince para resolver. -/
theorem apertura_no_consume_el_plazo (dias apertura : Nat)
    (h : dias ≤ 15) :
    causaResueltaATiempo .recursoSubjetivo (dias + apertura) apertura .aperturaDeUrnas = true := by
  simp [causaResueltaATiempo, diasComputables, puedeSuspenderPlazos, diasParaResolver]
  omega

/-! ## Arts. 248 y 248.1: acumulación, excusa y recusación -/

/-- Art. 248: se acumulan las causas "cuando exista identidad de sujeto y acción",
"a aquella que primero haya sido admitida". Da el día de admisión de la causa que
recibe a la otra, o nada si no se acumulan. -/
def acumulaEn (mismoSujeto mismaAccion : Bool) (admisionA admisionB : Nat) : Option Nat :=
  if mismoSujeto && mismaAccion then some (min admisionA admisionB) else none

example : acumulaEn true true 9 4 = some 4 ∧ acumulaEn true false 9 4 = none := by decide

/-- Relación del juez con las partes, según las causales del Art. 248.1. -/
structure VinculoDelJuez where
  /-- Numerales 1 y 2: es parte, cónyuge o conviviente. -/
  parteOConyuge : Bool := false
  /-- Numeral 3: grados de parentesco, si lo hay. -/
  gradoConsanguinidad : Option Nat := none
  gradoAfinidad : Option Nat := none
  /-- Numerales 4 y 6: ya conoció la causa u opinó sobre ella. -/
  conocioUOpino : Bool := false
  /-- Numerales 8 y 9: amistad íntima, enemistad, obligaciones o conflicto. -/
  amistadEnemistadUObligacion : Bool := false
  /-- Numerales 5, 10, 11 y 12: años desde que fue socio, afiliado, candidato o
  defensor hasta su designación como juez. -/
  aniosDesdeVinculoPrevio : Option Nat := none
  /-- Numerales 7 y 13: años desde que recibió bienes de una parte o aportó a su
  campaña hasta el conocimiento de la causa. -/
  aniosDesdeAporteORecepcion : Option Nat := none
  deriving Repr, DecidableEq

/-- Un dato presente que no pasa del máximo. -/
def hastaElMaximo (maximo : Nat) : Option Nat → Bool
  | some n => n ≤ maximo
  | none => false

/-- Art. 248.1: son causales, entre otras, "Ser pariente hasta el cuarto grado de
consanguinidad o segundo de afinidad de alguna de las partes procesales", "Haber
sido afiliado o adherente permanente de la organización política que interviene en
la causa como parte procesal, dentro de los últimos cinco años previos a su
designación como juez electoral" y haber aportado a su campaña "dentro de los
últimos cinco años previos al conocimiento de la causa." El numeral 7, "en un
periodo no menor a cinco años antes del ejercicio de la causa", se lee como los
cinco años anteriores (I-1027). -/
def debeExcusarse (v : VinculoDelJuez) : Bool :=
  v.parteOConyuge || hastaElMaximo 4 v.gradoConsanguinidad || hastaElMaximo 2 v.gradoAfinidad
    || v.conocioUOpino || v.amistadEnemistadUObligacion
    || hastaElMaximo 5 v.aniosDesdeVinculoPrevio || hastaElMaximo 5 v.aniosDesdeAporteORecepcion

/-- Un primo hermano (cuarto grado) obliga a excusarse; un cuñado (segundo de
afinidad) también; quien dejó el partido seis años antes de ser juez puede
conocer la causa. -/
example : debeExcusarse { gradoConsanguinidad := some 4 } = true ∧
    debeExcusarse { gradoAfinidad := some 2 } = true ∧
    debeExcusarse { gradoAfinidad := some 3 } = false ∧
    debeExcusarse { aniosDesdeVinculoPrevio := some 6 } = false := by decide

/-- Art. 248.1: "La misma parte procesal no podrá proponer más de un incidente de
recusación dentro de la misma causa." -/
def puedeProponerRecusacion (incidentesPropuestos : Nat) : Bool := incidentesPropuestos = 0

/-! ## Art. 263: ejecutoria -/

/-- Art. 263: "Transcurrido el plazo de tres días posterior a la notificación, la
sentencia causará ejecutoria y deberá cumplirse inmediatamente." -/
def sentenciaEjecutoriada (diasDesdeLaNotificacion : Nat) : Bool := 3 < diasDesdeLaNotificacion

/-- Una aclaración pedida al notificarse la sentencia y resuelta a tiempo (Art.
274) sale antes de la ejecutoria. -/
theorem aclaracion_antes_de_ejecutoria (d : Nat) (h : aclaracionATiempo d = true) :
    sentenciaEjecutoriada d = false := by
  simp only [aclaracionATiempo, sentenciaEjecutoriada, decide_eq_true_eq,
    decide_eq_false_iff_not] at *
  omega

/-! ## Arts. 269, 269.4 y 371: recurso subjetivo contencioso electoral -/

/-- Art. 269: el recurso se presenta "dentro de tres días posteriores al día
siguiente de la notificación de la resolución que se recurra." El día siguiente
a la notificación es el primero de los tres (I-1026). -/
def recursoSubjetivoATiempo (diasDesdeLaNotificacion : Nat) : Bool := diasDesdeLaNotificacion ≤ 3

/-- Es el plazo del Art. 137 para la adjudicación de escaños pluripersonales. -/
theorem art269_es_art137 (d : Nat) :
    recursoSubjetivoATiempo d = admiteRecursoAdjudicacion true d := by
  simp [recursoSubjetivoATiempo, admiteRecursoAdjudicacion]

/-- Casos del Art. 269 cuyo recurso no suspende: nulidad de la votación, de
elecciones y del escrutinio (numerales 7 a 9), validez de la votación y de los
escrutinios (10 y 11) y cualquier otra resolución (15). -/
def casosSinEfectoSuspensivo : List Nat := [7, 8, 9, 10, 11, 15]

/-- Art. 269: el recurso "tendrá efecto suspensivo respecto a la ejecución de la
resolución recurrida." "En los recursos relativos a la declaración de validez o
nulidad de votaciones, escrutinios y elecciones, así como en los casos del
numeral 15 supra, su presentación y trámite no tendrá efecto suspensivo." -/
def tieneEfectoSuspensivo (numeral : Nat) : Bool :=
  1 ≤ numeral && numeral ≤ 15 && !casosSinEfectoSuspensivo.contains numeral

/-- Apelar los resultados numéricos (5) o los escaños (6) detiene su ejecución;
pedir la nulidad de la votación (7), no. -/
example : tieneEfectoSuspensivo 5 = true ∧ tieneEfectoSuspensivo 6 = true ∧
    tieneEfectoSuspensivo 7 = false := by decide

/-- De los casos con dos instancias (Art. 72), los numerales 12 y 13 suspenden y
el 15 no. -/
theorem dos_instancias_y_suspension :
    [12, 13, 15].map instanciasDelRecursoSubjetivo = [2, 2, 2] ∧
      [12, 13, 15].map tieneEfectoSuspensivo = [true, true, false] := by decide

/-- Art. 269.4: en los asuntos internos el recurso cabe "siempre que se hayan
agotado las instancias internas de la organización política, salvo que los órganos
competentes no estuvieren integrados e instalados con antelación a los hechos
litigiosos, o no respondieren a las solicitudes". -/
def puedeAcudirAlTribunal (instanciasAgotadas organosInstalados respondieron : Bool) : Bool :=
  instanciasAgotadas || !organosInstalados || !respondieron

/-- Art. 371: "Únicamente cuando se agoten los recursos internos de la
organización, los interesados tendrán derecho de acudir ante el Tribunal
Contencioso Electoral". -/
def acudeSegunArt371 (instanciasAgotadas : Bool) : Bool := instanciasAgotadas

/-- Los dos artículos difieren solo cuando los órganos internos no existían o no
respondieron. Se aplica el Art. 269.4 (I-1028). -/
theorem art371_y_art269_4 (a : Bool) :
    puedeAcudirAlTribunal a true true = acudeSegunArt371 a ∧
      puedeAcudirAlTribunal a false true = true ∧ puedeAcudirAlTribunal a true false = true := by
  cases a <;> decide

/-- Art. 269.4: el recurso se interpone "dentro del plazo de tres días, contados a
partir de la fecha de la notificación de la resolución de la organización
política, o desde cuando el afectado tenga conocimiento del acto o hecho"; la
organización remite el expediente "en el plazo máximo de dos días." -/
def recursoPorAsuntoInternoATiempo (dias : Nat) : Bool := dias ≤ 3

theorem asunto_interno_como_recurso_general (d : Nat) :
    recursoPorAsuntoInternoATiempo d = recursoSubjetivoATiempo d := rfl

/-! ## Art. 284: infracciones -/

/-- Art. 284: "Las infracciones electorales serán resueltas dentro de los treinta
días posteriores a la fecha en la que se admitió a trámite la causa." -/
def infraccionResueltaATiempo (dias : Nat) : Bool := dias ≤ 30

/-- Son los treinta días del Art. 248.2. -/
theorem art284_es_art248_2 (d : Nat) :
    infraccionResueltaATiempo d = decide (d ≤ diasParaResolver .infraccion) := rfl

/-- Unidad en que corren los treinta días. -/
inductive UnidadDeTiempo where
  | diasCorridos
  | diasHabiles
  deriving Repr, DecidableEq

/-- El Art. 248.2 cuenta esos treinta días como término, "excepto cuando se trate
de casos propios del proceso electoral, que se resolverán en el plazo máximo de
treinta días." El Art. 284 no dice la unidad y sigue esa regla (I-1029). -/
def unidadDeLosTreintaDias (propioDelProcesoElectoral : Bool) : UnidadDeTiempo :=
  if propioDelProcesoElectoral then .diasCorridos else .diasHabiles

end LeyesEcuador.CodigoDemocracia
