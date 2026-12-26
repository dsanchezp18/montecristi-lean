import LeyesEcuador.Constitucion.Elecciones
import LeyesEcuador.Constitucion.Participacion

/-!
# Democracia directa: iniciativas, consultas y revocatoria (Código de la Democracia, Arts. 183 a 185, 187 a 190 y 192 a 201)

Autor: Daniel Sánchez

Cuántas firmas pide cada iniciativa ciudadana, en qué plazos convoca el
Consejo Nacional Electoral y con qué votos se aprueba una consulta o una
revocatoria. Casi todo repite la Constitución: aquí se prueba que los números
coinciden con `respaldoMinimo`, `apruebaReferendum` y `apruebaRevocatoria`.

Los porcentajes van en centésimas de punto, como en `respaldoMinimo`. Los
plazos se cuentan en días, cada uno desde el acto anterior (I-1014).
-/

namespace LeyesEcuador.CodigoDemocracia

open LeyesEcuador.Constitucion

/-! ## Respaldos de las iniciativas ciudadanas -/

/-- Art. 187: la enmienda pide "el respaldo de al menos el ocho por ciento de
las personas inscritas en el registro electoral". -/
def respaldoEnmiendaArt187 : Nat := 800

/-- Es el mismo porcentaje del Art. 441, numeral 1 de la Constitución. -/
theorem art187_es_art441 : respaldoEnmiendaArt187 = respaldoMinimo .enmiendaReferendum := rfl

/-- Art. 188: la reforma parcial pide "el respaldo de al menos el uno por
ciento de ciudadanas y ciudadanos inscritos en el registro electoral
nacional". -/
def respaldoReformaArt188 : Nat := 100

/-- Es el mismo porcentaje del Art. 442 de la Constitución. -/
theorem art188_es_art442 : respaldoReformaArt188 = respaldoMinimo .reformaParcial := rfl

/-- Art. 193: la iniciativa popular normativa pide "un número no inferior al
cero punto veinte y cinco por ciento de las personas inscritas en el registro
electoral de la jurisdicción correspondiente". -/
def respaldoIniciativaArt193 : Nat := 25

/-- Es el mismo porcentaje del Art. 103 de la Constitución. -/
theorem art193_es_art103 : respaldoIniciativaArt193 = respaldoMinimo .iniciativaNormativa := rfl

/-- Art. 195: la consulta nacional pide "un número no inferior al cinco por
ciento (5%) de personas inscritas en el registro electoral"; la local, "un
número no inferior al diez por ciento (10%) del correspondiente registro
electoral"; la del exterior, "un número no inferior al cinco por ciento de las
personas inscritas en el registro electoral de la circunscripción especial". -/
def respaldoConsultaArt195 : PedidoCiudadano → Nat
  | .consultaNacional => 500
  | .consultaLocal => 1000
  | .consultaExterior => 500
  | p => respaldoMinimo p

/-- Los tres porcentajes son los del Art. 104 de la Constitución. -/
theorem art195_es_art104 (p : PedidoCiudadano) : respaldoConsultaArt195 p = respaldoMinimo p := by
  cases p <;> rfl

/-- Art. 197: la consulta para una Asamblea Constituyente podrá ser solicitada
"por el doce por ciento de las personas inscritas en el registro electoral
nacional". -/
def respaldoConstituyenteArt197 : Nat := 1200

/-- Es el mismo porcentaje del Art. 444 de la Constitución. -/
theorem art197_es_art444 :
    respaldoConstituyenteArt197 = respaldoMinimo .asambleaConstituyente := rfl

/-! ## Mayorías de los órganos que piden una consulta -/

/-- Art. 195: los gobiernos autónomos descentralizados piden una consulta "con
la decisión de las tres cuartas partes de sus integrantes". -/
def gadPideConsultaArt195 (votos integrantes : Nat) : Bool := alMenos 3 4 votos integrantes

theorem art195_es_art104_gad (v i : Nat) :
    gadPideConsultaArt195 v i = gadPuedePedirConsulta v i := rfl

/-- Art. 197: la consulta para una Asamblea Constituyente también la piden "las
dos terceras partes de la Asamblea Nacional". -/
def asambleaPideConstituyenteArt197 (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

theorem art197_es_art444_asamblea (v m : Nat) :
    asambleaPideConstituyenteArt197 v m = asambleaPideConstituyente v m := rfl

/-- Art. 195: las consultas que pidan los gobiernos autónomos o la ciudadanía
"no podrán referirse a asuntos relativos a tributos o a la organización
político administrativa del país, salvo lo dispuesto en la Constitución". -/
def temaPermitidoArt195 (pideGadOCiudadania tributosOOrganizacion : Bool) : Bool :=
  !(pideGadOCiudadania && tributosOOrganizacion)

/-! ## Plazos -/

/-- Art. 183: la Secretaría de la Asamblea certifica la fecha de presentación
"en el plazo de tres días". Art. 189: la propuesta se remite al Consejo
Nacional Electoral "en el plazo de tres días", y el Consejo "dispondrá de un
término de quince días para emitir su resolución". -/
def verificacionATiempo (diasCertificacion diasRemision diasResolucion : Nat) : Bool :=
  diasCertificacion ≤ 3 && diasRemision ≤ 3 && diasResolucion ≤ 15

/-- Art. 184: el Consejo Nacional Electoral "convocará en el plazo de quince
días a referéndum o consulta popular, que deberá efectuarse en el plazo de
sesenta días". Los sesenta días corren desde la convocatoria (I-1014). Art.
197: para la Asamblea Constituyente, convoca "en el plazo de los quince días
después de recibida la solicitud" y la consulta se realiza "como máximo en los
sesenta días siguientes". -/
def consultaATiempo (diasConvocatoria diasVotacion : Nat) : Bool :=
  diasConvocatoria ≤ 15 && diasVotacion ≤ 60

/-- Art. 200: el Consejo verifica los respaldos de la revocatoria "en un
término de quince días" y el proceso se realiza "máximo en los sesenta días
siguientes". `diasVerificacion` va en días hábiles, porque es un término y mide la verificación de
respaldos; `diasVotacion`, en días corridos. Por eso el total de 75 días de la consulta no se
aplica a la revocatoria. -/
def revocatoriaATiempo (diasVerificacion diasVotacion : Nat) : Bool :=
  diasVerificacion ≤ 15 && diasVotacion ≤ 60

/-- Desde la decisión hasta la votación pasan a lo más 75 días. -/
theorem consulta_en_75_dias (c v : Nat) (h : consultaATiempo c v = true) : c + v ≤ 75 := by
  simp only [consultaATiempo, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Art. 190: desde la notificación a la Asamblea "empezará a correr el plazo
de un año para que se trate el proyecto de reforma constitucional". -/
def aniosParaTratarReforma : Nat := 1

/-- Art. 192: si la Asamblea no trata la reforma en un año, el Consejo
"convocará en el plazo de siete días y la Consulta se realizará máximo en los
sesenta días posteriores". -/
def consultaPorOmisionATiempo (diasConvocatoria diasVotacion : Nat) : Bool :=
  diasConvocatoria ≤ 7 && diasVotacion ≤ 60

/-- Este plazo de convocatoria es más corto que el del Art. 184. -/
theorem omision_mas_rapida (c v : Nat) (h : consultaPorOmisionATiempo c v = true) :
    consultaATiempo c v = true := by
  simp only [consultaPorOmisionATiempo, consultaATiempo, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

/-- Art. 194: desde la notificación "empezará a correr el plazo de ciento
ochenta días para tratar la propuesta de iniciativa popular normativa; si no
lo hiciere, entrará en vigencia la propuesta". Entra en vigencia el día
siguiente al último del plazo (I-1014). `tratada` es si se la trató dentro de los ciento
ochenta días; tratarla después no cuenta. -/
def entraEnVigenciaPorOmision (tratada : Bool) (diasDesdeNotificacion : Nat) : Bool :=
  !tratada && 180 < diasDesdeNotificacion

example : entraEnVigenciaPorOmision false 180 = false := by decide
example : entraEnVigenciaPorOmision false 181 = true := by decide
example : entraEnVigenciaPorOmision true 400 = false := by decide

/-- Art. 192: si la Asamblea no trata la reforma en el plazo de un año, los
proponentes piden la consulta "sin necesidad de presentar el ocho por ciento
de respaldo de los inscritos en el registro electoral". El respaldo que se
exige en ese momento es cero. -/
def respaldoConsultaPorOmision (tratadaEnUnAnio : Bool) : Nat :=
  if tratadaEnUnAnio then respaldoEnmiendaArt187 else 0

/-- Por la reforma parcial se llega a la consulta con el 1 % de firmas y un
año de espera; por la enmienda hace falta el 8 %. -/
theorem reforma_pide_menos_firmas_que_enmienda :
    respaldoReformaArt188 < respaldoEnmiendaArt187 := by decide

/-- Art. 192: "Mientras se tramite una propuesta ciudadana de reforma
constitucional no podrá presentarse otra." -/
def puedePresentarReforma (otraEnTramite : Bool) : Bool := !otraEnTramite

/-- Art. 198: el Consejo dispone la publicación de los resultados en el
Registro Oficial "dentro de los siete días siguientes". -/
def publicacionATiempo (dias : Nat) : Bool := dias ≤ 7

/-! ## Quién paga la consulta -/

/-- Quién convoca o pide la consulta. -/
inductive Promotor where
  | presidencia
  | asamblea
  | ciudadania
  | gad
  deriving Repr, DecidableEq

/-- Art. 185: las consultas que se convoquen por disposición de los gobiernos
autónomos descentralizados "se imputarán al presupuesto del correspondiente
nivel de gobierno"; las demás, y las revocatorias, al Presupuesto General del
Estado. `true` es el presupuesto del gobierno autónomo. -/
def pagaElGobiernoAutonomo (p : Promotor) (esRevocatoria : Bool) : Bool :=
  !esRevocatoria && p == .gad

/-- La revocatoria la paga siempre el Estado, aunque la pida la ciudadanía de un
cantón. -/
theorem revocatoria_la_paga_el_estado (p : Promotor) : pagaElGobiernoAutonomo p true = false := by
  cases p <;> rfl

/-! ## Votos para aprobar -/

/-- Art. 198: "Para la aprobación de un asunto en referéndum o consulta popular
se requerirá al menos la mitad más uno de los votos válidos emitidos." Se lee
como más de la mitad (I-17). -/
def apruebaConsultaArt198 (si validos : Nat) : Bool := validos < si * 2

theorem art198_es_art442 (s v : Nat) : apruebaConsultaArt198 s v = apruebaReferendum s v := rfl

/-- Art. 196: el estatuto regional se aprueba con "la mayoría absoluta de los
votos válidos emitidos en cada provincia y cantón en su caso". Cada par es
(votos por el sí, votos válidos) de una provincia o cantón. -/
def apruebaEstatutoRegional (escrutinios : List (Nat × Nat)) : Bool :=
  escrutinios.all (fun e => mayoriaAbsoluta e.1 e.2)

/-- Una sola provincia que diga no basta para rechazar el estatuto, aunque el
total de la región diga sí: 900 de 1000 y 400 de 1000 suman 1300 de 2000. -/
example : apruebaEstatutoRegional [(900, 1000), (400, 1000)] = false := by decide
example : mayoriaAbsoluta (900 + 400) (1000 + 1000) = true := by decide

/-- Art. 196: para las autoridades de la nueva región "se convocará a elecciones en los siguientes
cuarenta y cinco días posteriores a la proclamación de los resultados". El plazo es para convocar,
no para votar. -/
def convocatoriaRegionalATiempo (diasHastaLaConvocatoria : Nat) : Bool :=
  diasHastaLaConvocatoria ≤ 45

/-! ## Revocatoria del mandato -/

/-- Art. 199: la solicitud "podrá presentarse una vez cumplido el primero y
antes del último año del período para el que fue electa la autoridad
cuestionada". `anio` cuenta desde 1. -/
def revocatoriaEnPlazoArt199 (anio periodo : Nat) : Bool := 2 ≤ anio && anio < periodo

theorem art199_es_art105 (a p : Nat) : revocatoriaEnPlazoArt199 a p = revocatoriaEnPlazo a p :=
  rfl

/-- Art. 199: "Durante el período de gestión de una autoridad podrá realizarse
sólo un proceso de revocatoria del mandato". -/
def puedeIniciarRevocatoria (anio periodo : Nat) (yaHubo : Bool) : Bool :=
  revocatoriaEnPlazoArt199 anio periodo && !yaHubo

/-- Art. 201: se requiere "la mayoría absoluta de los votos válidos emitidos,
salvo la revocatoria de la Presidenta o Presidente de la República en cuyo
caso se requerirá la mayoría absoluta de los sufragantes". -/
def apruebaRevocatoriaArt201 (esPresidente : Bool) (e : Escrutinio) : Bool :=
  if esPresidente then mayoriaAbsoluta e.si e.sufragantes else mayoriaAbsoluta e.si e.validos

theorem art201_es_art106 (p : Bool) (e : Escrutinio) :
    apruebaRevocatoriaArt201 p e = apruebaRevocatoria p e := rfl

/-- Para las demás autoridades, revocar pide los mismos votos que aprobar una
consulta (Art. 198). -/
theorem revocatoria_como_consulta_art198 (e : Escrutinio) :
    apruebaRevocatoriaArt201 false e = apruebaConsultaArt198 e.si e.validos := rfl

end LeyesEcuador.CodigoDemocracia
