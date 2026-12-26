import LeyesEcuador.FuncionLegislativa.LoflAtribuciones

/-!
# Asambleístas y bancadas (Ley Orgánica de la Función Legislativa, Arts. 110 a 123, 159 y 160)

Autor: Daniel Sánchez

El fuero, el reemplazo de quien se ausenta, las licencias, el abandono del cargo, las
causas de cesación, la formación de bancadas y el personal de cada asambleísta.

En el fuero la ley se aparta de la Constitución dos veces. Pide dos tercios para
autorizar un juicio penal, cuando el Art. 128 no fija mayoría, y permite privar de
libertad en dos casos que ese artículo no menciona (I-2625).
-/

namespace LeyesEcuador.FuncionLegislativa

open LeyesEcuador.Constitucion

/-! ## Arts. 110 y 113: deberes -/

/-- Art. 110, numeral 9: la declaración patrimonial se presenta "al inicio, dos años después de la
primera declaración y al final de su gestión". Días de un período de cuatro años en que toca
declarar, con años de 365 días. -/
def declaracionesPatrimoniales : List Nat := [0, 2 * 365, 4 * 365]

/-- Art. 113: "laborarán ordinariamente, por lo menos cuarenta horas semanales", incluido "un tiempo
destinado a la atención ciudadana". -/
def jornadaCumplida (horasSemanales horasDeAtencionCiudadana : Nat) : Bool :=
  decide (40 ≤ horasSemanales) && decide (0 < horasDeAtencionCiudadana)

example : jornadaCumplida 40 1 = true ∧ jornadaCumplida 45 0 = false := by decide

/-! ## Art. 111: fuero -/

/-- Qué contestó la Asamblea al pedido de autorización. -/
inductive RespuestaAlPedido where
  | sinContestar
  | votacion (aFavor : Nat)
  deriving Repr, DecidableEq

/-- Art. 111: si la solicitud "no se contesta en el plazo de treinta días, se entenderá concedida",
y si se debate, la autorización "requerirá el voto favorable de la mayoría calificada de los
integrantes del Pleno". Los días de receso no cuentan (`autorizacionTacita`). `dias` va de la
solicitud al día de la pregunta, o al de la votación si la hubo: una votación tardía ya no quita la
autorización que dio el silencio. -/
def autorizaJuicioPenal (r : RespuestaAlPedido) (dias receso miembros : Nat) : Bool :=
  match r with
  | .sinContestar => autorizacionTacita dias receso
  | .votacion v => autorizacionTacita dias receso || calificada v miembros

/-- Callar autoriza y votar puede impedirlo: si nadie contesta, la autorización se da por concedida
el día 31; si el día 30 votan a favor 100 de 151, no se concede. -/
theorem callar_autoriza_y_votar_no :
    autorizaJuicioPenal .sinContestar 31 0 151 = true ∧
      autorizaJuicioPenal (.votacion 100) 30 0 151 = false ∧
      autorizaJuicioPenal (.votacion 101) 30 0 151 = true ∧
      autorizaJuicioPenal (.votacion 0) 31 0 151 = true := by decide

/-- Dentro del plazo, 51 votos en contra bastan para que la autorización no salga, aunque los otros
100 estén a favor. -/
theorem un_tercio_bloquea (enContra aFavor : Nat) (h : enContra + aFavor ≤ 151) (hc : 51 ≤ enContra)
    (dias receso : Nat) (hd : dias - receso ≤ 30) :
    autorizaJuicioPenal (.votacion aFavor) dias receso 151 = false := by
  have h1 : autorizacionTacita dias receso = false := by
    have hn : ¬ 30 < dias - receso := by omega
    exact decide_eq_false hn
  have h2 : calificada aFavor 151 = false := by
    simp only [calificada, alMenos, decide_eq_false_iff_not]
    omega
  simp [autorizaJuicioPenal, h1, h2]

/-- Art. 111: hace falta la autorización "excepto en los casos que no se encuentren relacionados con
el ejercicio de sus funciones". Es la regla del Art. 128 de la Constitución (`puedeIniciarCausa`),
con la respuesta de esta ley. -/
def juicioPenalPuedeIniciar (relacionadoConElCargo : Bool) (r : RespuestaAlPedido)
    (dias receso miembros : Nat) : Bool :=
  puedeIniciarCausa relacionadoConElCargo (autorizaJuicioPenal r dias receso miembros)

theorem sin_relacion_no_hay_fuero (r : RespuestaAlPedido) (d x n : Nat) :
    juicioPenalPuedeIniciar false r d x n = true := rfl

/-- Art. 111: se puede privar de libertad "en caso de delito flagrante, sentencia condenatoria
ejecutoriada, en las causas que no tengan relación con el ejercicio de sus funciones o, en las que
se hayan iniciado con anterioridad a su posesión". -/
def puedePrivarDeLibertadLofl (flagrante sentenciaEjecutoriada sinRelacionConElCargo
    iniciadaAntesDeLaPosesion : Bool) : Bool :=
  flagrante || sentenciaEjecutoriada || sinRelacionConElCargo || iniciadaAntesDeLaPosesion

/-- La ley permite más que la Constitución. El Art. 128 de la Constitución dice que "Solo se les
podrá privar de libertad en caso de delito flagrante o sentencia ejecutoriada". Una prisión
preventiva en una causa ajena al cargo cabe en la ley y no en ese texto (I-2625). -/
theorem la_ley_agrega_dos_casos :
    puedePrivarDeLibertadLofl false false true false = true ∧
      puedePrivarDeLibertadLofl false false false true = true ∧
      puedePrivarDeLibertad false false = false := by decide

/-- Todo lo que permite la Constitución lo permite la ley. -/
theorem la_ley_contiene_a_la_constitucion (f s a b : Bool) (h : puedePrivarDeLibertad f s = true) :
    puedePrivarDeLibertadLofl f s a b = true := by
  simp only [puedePrivarDeLibertad] at h
  simp [puedePrivarDeLibertadLofl, h]

/-! ## Arts. 112 y 114: reemplazo, licencias y abandono -/

/-- Quién actúa en una sesión. -/
inductive Actua where
  | principal
  | suplente
  | alterno
  | nadie
  deriving Repr, DecidableEq

/-- Art. 112: "las y los asambleístas principales serán reemplazados por sus suplentes y, en
ausencia o imposibilidad de asistir de estos, por sus alternos". -/
def quienActua (principal suplente alterno : Bool) : Actua :=
  if principal then .principal else if suplente then .suplente else if alterno then .alterno else .nadie

example : quienActua false true true = .suplente ∧ quienActua false false true = .alterno := by decide

/-- Art. 112: la ausencia se notifica "por lo menos con veinticuatro horas de anticipación", y el
suplente que no puede ir lo dice "con al menos doce horas de antelación". -/
def avisoDeAusenciaATiempo (esSuplente : Bool) (horas : Nat) : Bool :=
  if esSuplente then decide (12 ≤ horas) else decide (24 ≤ horas)

/-- Art. 114: la Presidencia concede licencia "hasta por treinta días". La que pasa de treinta "y
hasta los noventa días en un año calendario, será autorizada por el Consejo de Administración
Legislativa, en caso de enfermedad o incapacidad física o psicológica, debidamente comprobadas". No
incluye la maternidad ni la paternidad, que siguen la regla de los servidores públicos. -/
def licenciaPermitida (diasEnElAnio : Nat) (enfermedadComprobada : Bool) : Option ConcedeLicencia :=
  if diasEnElAnio ≤ 30 then some .presidencia
  else if diasEnElAnio ≤ 90 && enfermedadComprobada then some .consejo
  else none

/-- El Art. 114 es más estricto que el Art. 12, numeral 25, que manda al Consejo toda licencia mayor
de treinta días sin decir tope ni causa. -/
theorem art114_mas_estricto_que_art12 :
    quienConcedeLicencia 45 = .consejo ∧ licenciaPermitida 45 false = none ∧
      licenciaPermitida 45 true = some .consejo ∧ quienConcedeLicencia 91 = .consejo ∧
      licenciaPermitida 91 true = none := by decide

/-- Cuando el Art. 114 permite una licencia, la concede quien dice el Art. 12. -/
theorem concede_quien_dice_el_art12 (d : Nat) (e : Bool) (q : ConcedeLicencia)
    (h : licenciaPermitida d e = some q) : quienConcedeLicencia d = q := by
  by_cases h30 : d ≤ 30
  · simp [licenciaPermitida, h30] at h
    simp [quienConcedeLicencia, h30, h]
  · simp [licenciaPermitida, h30] at h
    simp [quienConcedeLicencia, h30, h.2]

/-- Art. 114: "La ausencia injustificada de una legisladora o legislador por más de treinta días
consecutivos o más allá del plazo máximo de licencia permitido por esta Ley, se considerará abandono
del cargo." -/
def abandonaElCargo (diasInjustificadosSeguidos diasMasAllaDeLaLicenciaMaxima : Nat) : Bool :=
  decide (30 < diasInjustificadosSeguidos) || decide (0 < diasMasAllaDeLaLicenciaMaxima)

example : abandonaElCargo 30 0 = false ∧ abandonaElCargo 31 0 = true ∧ abandonaElCargo 1 1 = true := by decide

/-- Art. 115: las siete causas de cesación. -/
inductive CausaDeCesacion where
  | terminacionDelPeriodo
  | renuncia
  | destitucion
  | revocatoriaDelMandato
  | sentenciaPenalEjecutoriada
  | abandono
  | muerte
  deriving Repr, DecidableEq

/-- Las causas que decide un voto de la Asamblea. La destitución es "conforme al trámite previsto en
esta ley" (Art. 115, numeral 3) y pide la mayoría calificada (Art. 163). El abandono lo tramita el
Consejo de Administración Legislativa (Art. 114). -/
def laDecideElPleno : CausaDeCesacion → Bool
  | .destitucion => true
  | _ => false

/-- Faltar treinta y un días seguidos cuesta el escaño sin votación del Pleno; una destitución pide
101 votos de 151. -/
theorem abandonar_no_pide_votos :
    abandonaElCargo 31 0 = true ∧ laDecideElPleno .abandono = false ∧
      laDecideElPleno .destitucion = true ∧ calificada 100 151 = false := by decide

/-! ## Arts. 116 a 121: bancadas -/

/-- Art. 116: una bancada necesita "al menos el 10 % de las y los miembros de la Asamblea Nacional"
y "Cuando el 10 % no sea igual a un número entero, se entenderá que el número requerido es igual al
entero inmediato superior." -/
def minimoDeBancada (miembros : Nat) : Nat := (miembros + 9) / 10

/-- El entero inmediato superior es justo el umbral del Art. 124 de la Constitución: el redondeo de
la ley no agrega nada. -/
theorem bancada_como_art124 (a n : Nat) :
    puedeFormarBancada a n = true ↔ minimoDeBancada n ≤ a := by
  simp only [puedeFormarBancada, alMenos, decide_eq_true_eq, minimoDeBancada]
  omega

example : minimoDeBancada 151 = 16 := by decide

/-- Un grupo que quiere ser bancada. -/
structure GrupoDeBancada where
  /-- Asambleístas de cada formación política que se une. -/
  formaciones : List Nat
  /-- Una sola formación que ya forma otra bancada, o que se presentó unida a otra en las
  elecciones. -/
  separaUnaMismaFormacion : Bool
  pactaProgramaMarco : Bool
  diasDesdeLaInstalacion : Nat
  deriving Repr

/-- Art. 117: se unen formaciones "que por separado no reúnan dicho porcentaje mínimo pero que
unidos si lo alcancen", y "deberán pactar un programa-marco para el período legislativo". Art. 118:
"En ningún caso pueden constituir bancada legislativa por separado, las y los asambleístas que
pertenezcan a un mismo partido o movimiento político." Art. 119: se constituyen "hasta cinco días
después de la sesión de instalación de la Asamblea Nacional". -/
def constituyeBancada (g : GrupoDeBancada) (miembros : Nat) : Bool :=
  puedeFormarBancada g.formaciones.sum miembros && !g.separaUnaMismaFormacion
    && decide (g.diasDesdeLaInstalacion ≤ 5)
    && (decide (g.formaciones.length ≤ 1)
      || (g.pactaProgramaMarco && g.formaciones.all (fun f => !puedeFormarBancada f miembros)))

/-- Dos grupos de ocho forman una bancada si pactan un programa; un grupo de dieciséis no necesita
pacto y no puede sumar a otro menor con el Art. 117, que habla de formaciones que por separado no
llegan. -/
example : constituyeBancada ⟨[8, 8], false, true, 5⟩ 151 = true ∧
    constituyeBancada ⟨[8, 8], false, false, 5⟩ 151 = false ∧
    constituyeBancada ⟨[16], false, false, 5⟩ 151 = true ∧
    constituyeBancada ⟨[16, 8], false, true, 5⟩ 151 = false ∧
    constituyeBancada ⟨[16], false, false, 6⟩ 151 = false := by decide

/-- Art. 116: "Dos o más bancadas legislativas legalmente constituidas podrán formar un bloque
parlamentario." -/
def formaBloque (bancadasConstituidas : Nat) : Bool := decide (2 ≤ bancadasConstituidas)

/-- Art. 121: quienes llegan después de la instalación "deberán incorporarse a una bancada
legislativa dentro de los cinco días siguientes a su principalización definitiva". -/
def incorporacionATiempo (diasDesdeLaPrincipalizacion : Nat) : Bool :=
  decide (diasDesdeLaPrincipalizacion ≤ 5)

/-- Art. 120: el escrito de constitución "irá firmado por todos los que deseen formar parte de la
misma" y lleva la denominación, los nombres y "su coordinadora o coordinador titular y su respectivo
suplente". -/
def escritoDeBancadaCompleto (firmanTodos denominacion nombres coordinacionTitularYSuplente : Bool) : Bool :=
  firmanTodos && denominacion && nombres && coordinacionTitularYSuplente

/-- Art. 123: quienes coordinan las bancadas se reúnen con la Presidencia de la Asamblea "al menos
una vez al mes". Reuniones de cada mes de un período. -/
def coordinacionAlDia (reunionesPorMes : List Nat) : Bool := reunionesPorMes.all (fun r => decide (1 ≤ r))

example : coordinacionAlDia [1, 2, 1] = true ∧ coordinacionAlDia [2, 0, 1] = false := by decide

/-! ## Arts. 159 y 160: personal y compensaciones -/

/-- Art. 159: "Cada asambleísta podrá solicitar la contratación de dos asesores y dos asistentes", y
"Cada bancada podrá solicitar al Consejo de Administración la contratación de dos asesores". -/
def personalMaximo (asambleistas bancadas : Nat) : Nat := 4 * asambleistas + 2 * bancadas

/-- Con 151 asambleístas y las nueve bancadas que como mucho caben, hasta 622 contratos, sin contar
comisiones, autoridades ni consultorías. -/
example : personalMaximo 151 9 = 622 := by decide

/-- Art. 160: hay compensación por vivienda si la residencia habitual está "a más de sesenta
kilómetros a la redonda del Distrito Metropolitano de Quito". -/
def recibeCompensacionDeVivienda (kilometros : Nat) : Bool := decide (60 < kilometros)

/-- Art. 160: quienes representan al exterior reciben por movilización "un incremento de al menos el
25 %" sobre lo que reciben "las y los asambleístas que residan en la provincia más distante del
territorio nacional". -/
def movilizacionExteriorValida (valor valorDeLaProvinciaMasDistante : Centavos) : Bool :=
  alMenos 125 100 valor valorDeLaProvinciaMasDistante

example : movilizacionExteriorValida (usd 1250) (usd 1000) = true ∧
    movilizacionExteriorValida (usd 1249) (usd 1000) = false := by decide

end LeyesEcuador.FuncionLegislativa
