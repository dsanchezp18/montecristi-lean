import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Conflictos colectivos: pliego, mediación, tribunales y causales de huelga (Código del Trabajo, Arts. 468 a 488, 495 a 498)

Autor: Daniel Sánchez

El camino de un conflicto colectivo: el pliego de peticiones y su contestación,
la mediación obligatoria, el Tribunal de Conciliación y Arbitraje (integración,
quórum y plazos), la apelación al Tribunal Superior, la postura de los
trabajadores en el remate y las siete causales para declarar la huelga con su
mayoría. Los plazos son números de horas o de días (I-209); la mayoría absoluta
es la de `Constitucion.mayoriaAbsoluta`.

Quedan sin regla que se pueda calcular los Arts. 467, 473, 476, 477, 484,
489 a 494, 499 y 500: definen la huelga,
mandan a la autoridad designar o ejecutar, o describen trámites sin cifra. Los
Arts. 469 y 470 se formalizan en la contestación y la mediación; el 472, el 475,
el 479, el 481 y el 488 en los plazos.

Las lecturas que el texto no fija son I-209 a I-218 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Arts. 468 y 469: pliego de peticiones y contestación -/

/-- Art. 468: el pliego se notifica "dentro de veinticuatro horas" al empleador,
"concediéndole tres días para contestar." Horas del inspector para notificar. -/
def pliegoNotificadoEnPlazo (horas : Nat) : Bool := horas ≤ 24

/-- Días que tiene el empleador para contestar el pliego. -/
def diasParaContestarElPliego : Nat := 3

/-- Cómo contestó el empleador. -/
inductive ContestacionAlPliego where
  | ninguna
  | negativa
  | parcial
  | favorable
  deriving Repr, DecidableEq

/-- La contestación que cuenta: la que llega pasados los tres días es como no
haberla dado (Art. 497, numeral 1: "no contestare en el término legal"). -/
def contestacionVigente (diasQueTardo : Nat) (c : ContestacionAlPliego) : ContestacionAlPliego :=
  if diasQueTardo ≤ diasParaContestarElPliego then c else .ninguna

/-- Art. 469: "Si la contestación fuere favorable a las peticiones de los
trabajadores, se extenderá un acta firmada por las partes, ante la misma
autoridad, y terminará el conflicto." -/
def conflictoTerminaPorContestacion : ContestacionAlPliego → Bool
  | .favorable => true
  | _ => false

/-- Art. 470: "Si no hubiere contestación o si ésta no fuere enteramente
favorable a las peticiones de los trabajadores", el inspector remite todo a la
mediación. La mediación se abre justo cuando el conflicto no termina por el
Art. 469. -/
def hayMediacionObligatoria (c : ContestacionAlPliego) : Bool := !conflictoTerminaPorContestacion c

/-- Una contestación tardía abre la mediación y no termina el conflicto. -/
theorem contestacion_tardia_abre_mediacion (d : Nat) (c : ContestacionAlPliego)
    (h : diasParaContestarElPliego < d) :
    hayMediacionObligatoria (contestacionVigente d c) = true := by
  have : ¬ d ≤ diasParaContestarElPliego := by omega
  simp [hayMediacionObligatoria, contestacionVigente, this, conflictoTerminaPorContestacion]

/-! ## Art. 470: mediación obligatoria -/

/-- Art. 470: la Dirección de Mediación convoca a las partes "con veinte y cuatro
horas de anticipación por lo menos". -/
def convocatoriaValida (horasDeAnticipacion : Nat) : Bool := 24 ≤ horasDeAnticipacion

/-- Art. 470: las partes procuran superar las diferencias "dentro del término de
quince días contados desde la fecha de inicio de su intervención. Este término
podrá ampliarse a petición conjunta de las partes." Y: "Si los empleadores no
concurrieren en forma injustificada a dos reuniones consecutivas, terminará la
etapa de mediación obligatoria". Si faltan los trabajadores, "forzosamente se
cumplirá el término de quince días". La mediación sigue vigente mientras no
pasen los días del término (con su ampliación) ni el empleador falte dos veces
seguidas (I-209). -/
def mediacionVigente (diasDesdeElInicio diasDeAmpliacion faltasConsecutivasDelEmpleador : Nat) :
    Bool :=
  diasDesdeElInicio ≤ 15 + diasDeAmpliacion && faltasConsecutivasDelEmpleador < 2

/-- Dos faltas seguidas del empleador terminan la mediación, sea cual sea el día. -/
theorem dos_faltas_terminan_la_mediacion (d a : Nat) :
    mediacionVigente d a 2 = false := by
  simp [mediacionVigente]

/-- Cumplidos los quince días sin ampliación, la mediación termina aunque nadie
haya faltado. -/
theorem a_los_dieciseis_dias_termina (f : Nat) :
    mediacionVigente 16 0 f = false := by
  simp [mediacionVigente]

/-! ## Arts. 471 y 497: causales de huelga -/

/-- Las siete causales del Art. 497, en el orden del texto. -/
inductive CausalDelArt497 where
  | sinRespuestaONegativa
  | despidoTrasNotificar
  | tribunalNoOrganizado
  | sinConciliacion
  | sinFallo
  | faltasDelEmpleadorEnMediacion
  | desmantelamiento
  deriving Repr, DecidableEq

/-- Número del numeral del Art. 497. -/
def CausalDelArt497.numeral : CausalDelArt497 → Nat
  | .sinRespuestaONegativa => 1
  | .despidoTrasNotificar => 2
  | .tribunalNoOrganizado => 3
  | .sinConciliacion => 4
  | .sinFallo => 5
  | .faltasDelEmpleadorEnMediacion => 6
  | .desmantelamiento => 7

/-- Art. 471: "Los trabajadores reclamantes no podrán declararse en huelga,
mientras duren las negociaciones de que trata el artículo anterior, salvo por
las causales previstas en los numerales 1, 2 y 7 del artículo 497 de este
Código." -/
def causalPermitidaEnMediacion (c : CausalDelArt497) : Bool :=
  c.numeral == 1 || c.numeral == 2 || c.numeral == 7

/-- Si la huelga puede declararse con esa causal, dado que la mediación sigue o
no vigente. -/
def huelgaPuedeDeclararse (mediacionVigente : Bool) (c : CausalDelArt497) : Bool :=
  !mediacionVigente || causalPermitidaEnMediacion c

/-- Las causales 3, 4, 5 y 6 quedan vedadas mientras dura la mediación. -/
theorem causales_3_a_6_vedadas_en_mediacion :
    huelgaPuedeDeclararse true .tribunalNoOrganizado = false ∧
    huelgaPuedeDeclararse true .sinConciliacion = false ∧
    huelgaPuedeDeclararse true .sinFallo = false ∧
    huelgaPuedeDeclararse true .faltasDelEmpleadorEnMediacion = false := by decide

/-- Art. 497, numeral 1: se puede declarar la huelga "si notificado el empleador
con el pliego de peticiones no contestare en el término legal, o si la
contestación fuere negativa". -/
def causalSinRespuestaONegativa : ContestacionAlPliego → Bool
  | .ninguna => true
  | .negativa => true
  | _ => false

/-- La mediación obligatoria solo veda la huelga de verdad si el empleador contestó
en parte a favor: si no contestó o contestó que no, el numeral 1 se cumple y el
Art. 471 lo exceptúa. Toda contestación que abre la mediación da la causal 1 o es
parcial (I-210). -/
theorem mediacion_da_causal_1_o_es_parcial (c : ContestacionAlPliego)
    (h : hayMediacionObligatoria c = true) :
    causalSinRespuestaONegativa c = true ∨ c = .parcial := by
  cases c <;> simp_all [hayMediacionObligatoria, conflictoTerminaPorContestacion,
    causalSinRespuestaONegativa]

/-- Con contestación parcial el numeral 1 no se cumple: la mediación sí veda la
huelga, salvo por las causales 2 y 7. -/
theorem parcial_no_da_causal_1 : causalSinRespuestaONegativa .parcial = false := rfl

/-- Art. 497, numeral 2: "Si después de notificado el empleador, despidiere a uno
o más trabajadores. Exceptúase el caso de despido del trabajador que haya
cometido actos violentos contra los bienes de la empresa o fábrica o contra la
persona del empleador o su representante". -/
def causalDespidoTrasNotificar (despidio actosViolentosDelDespedido : Bool) : Bool :=
  despidio && !actosViolentosDelDespedido

/-- Horas que el Art. 472 da para organizar el tribunal: cuarenta y ocho para
nombrar vocales y veinticuatro para posesionarse. -/
def horasParaOrganizarElTribunal : Nat := 48 + 24

/-- Art. 497, numeral 3: "Si no se organizare el Tribunal de Conciliación y
Arbitraje en el término fijado en el artículo 472 de este Código, o si
organizado no funcionare por cualquier motivo dentro de los tres días
posteriores a su organización, siempre que, en uno y otro caso, no sea por
falta de los vocales designados por los trabajadores". -/
def causalTribunalNoOrganizado (horasDesdeLaOrden : Nat) (organizado : Bool)
    (diasSinFuncionar : Nat) (faltanVocalesDeLosTrabajadores : Bool) : Bool :=
  !faltanVocalesDeLosTrabajadores &&
    ((!organizado && horasParaOrganizarElTribunal < horasDesdeLaOrden) ||
      (organizado && 3 < diasSinFuncionar))

/-- Si faltan los vocales de los trabajadores, esta causal no existe. -/
theorem sin_vocales_de_trabajadores_no_hay_causal_3 (h : Nat) (o : Bool) (d : Nat) :
    causalTribunalNoOrganizado h o d true = false := by
  simp [causalTribunalNoOrganizado]

/-- Art. 497, numeral 4: "Si no se produjere la conciliación, salvo que las
bases dictadas por unanimidad sean aceptadas en su totalidad por el empleador.
La inasistencia del empleador a la audiencia se considerará como negativa". -/
def causalSinConciliacion (huboConciliacion basesUnanimesAceptadasEnTotal : Bool) : Bool :=
  !huboConciliacion && !basesUnanimesAceptadasEnTotal

/-- Art. 479: el tribunal concede un "término de prueba e indagaciones por seis días
improrrogables". Luego "el tribunal dictará su fallo dentro de tres días".
Días del tribunal para fallar desde que abre la prueba. -/
def diasParaFallarDesdeLaPrueba : Nat := 6 + 3

/-- Art. 497, numeral 5: "Si no se pronuncia el fallo en el término previsto en
el artículo 479 de este Código". Días transcurridos desde que se abrió la
prueba (I-211). -/
def causalSinFallo (diasDesdeAbrirLaPrueba : Nat) (hayFallo : Bool) : Bool :=
  !hayFallo && diasParaFallarDesdeLaPrueba < diasDesdeAbrirLaPrueba

/-- Art. 497, numeral 6: el empleador faltó "en forma injustificada, a dos
reuniones consecutivas convocadas por el funcionario de la Dirección de
Mediación Laboral, siempre que se interpongan entre ellas dos días hábiles, y
que hubieren concurrido los representantes de los trabajadores". El texto
remite a "el artículo 488", que trata del Tribunal Superior; la mediación es la
del Art. 470 (I-212). -/
def causalFaltasEnMediacion (faltasConsecutivas diasHabilesEntreReuniones : Nat)
    (concurrieronLosTrabajadores : Bool) : Bool :=
  2 ≤ faltasConsecutivas && 2 ≤ diasHabilesEntreReuniones && concurrieronLosTrabajadores

/-- Dos faltas seguidas del empleador terminan la mediación (Art. 470) aunque no
haya dos días hábiles entre las reuniones; en ese caso la causal 6 no se cumple
(I-213). -/
theorem dos_faltas_con_un_dia_terminan_sin_causal_6 (d a : Nat) :
    mediacionVigente d a 2 = false ∧ causalFaltasEnMediacion 2 1 true = false := by
  simp [mediacionVigente, causalFaltasEnMediacion]

/-- Con dos faltas, tras terminar la mediación, el Art. 471 deja de vedar la
huelga: la causal 6 puede declararse sin pasar por las excepciones 1, 2 y 7. -/
theorem terminada_la_mediacion_se_puede_declarar (d a : Nat) (c : CausalDelArt497) :
    huelgaPuedeDeclararse (mediacionVigente d a 2) c = true := by
  simp [huelgaPuedeDeclararse, dos_faltas_terminan_la_mediacion]

/-- Art. 497, numeral 7: si "el empleador sacare maquinaria con el claro objetivo
de desmantelar su industria o negocio", los trabajadores ejecutan la huelga
ipso facto; el inspector "verificará tal hecho y, si no fuere ese el caso,
dicha autoridad ordenará el reinicio inmediato de las actividades
productivas." -/
def inspectorOrdenaElReinicio (hechoVerificado : Bool) : Bool := !hechoVerificado

/-! ## Art. 498: quién declara la huelga -/

/-- Art. 498: "La huelga no podrá declararse sino por el comité de empresa, donde
lo hubiere, o por la mitad más uno de los trabajadores de la empresa o fábrica."
Donde hay comité decide el comité; donde no, la mayoría absoluta de los
trabajadores (I-214). -/
def declaratoriaDeHuelgaValida (hayComite decideElComite : Bool)
    (votosDeTrabajadores trabajadores : Nat) : Bool :=
  if hayComite then decideElComite else mayoriaAbsoluta votosDeTrabajadores trabajadores

/-- La mitad más uno es la mayoría absoluta de la Constitución: `n / 2 + 1`
votos de `n` trabajadores. -/
theorem mitad_mas_uno_es_mayoria_absoluta (v n : Nat) :
    n / 2 + 1 ≤ v ↔ mayoriaAbsoluta v n = true := by
  simp only [mayoriaAbsoluta, decide_eq_true_eq]
  omega

/-- Donde hay comité, los votos de los trabajadores no cuentan. -/
theorem con_comite_decide_el_comite (d : Bool) (v n : Nat) :
    declaratoriaDeHuelgaValida true d v n = d := rfl

/-- Con diez trabajadores y sin comité hacen falta seis votos. -/
example : declaratoriaDeHuelgaValida false false 6 10 = true ∧
    declaratoriaDeHuelgaValida false false 5 10 = false := by decide

/-! ## Art. 485: apelación de los huelguistas -/

/-- Art. 485: "Los huelguistas no podrán apelar sino por acuerdo de la mayoría
absoluta de votos. La votación será secreta." La mayoría es sobre el total de
huelguistas (I-215). -/
def apelacionDeHuelguistasAprobada (votosAFavor huelguistas : Nat) : Bool :=
  mayoriaAbsoluta votosAFavor huelguistas

/-! ## Arts. 474 y 480: el Tribunal de Conciliación y Arbitraje -/

/-- Art. 474: "El Tribunal de Conciliación y Arbitraje estará compuesto por cinco
vocales: el inspector del trabajo, quien lo presidirá, dos vocales designados
por el empleador y dos por los trabajadores." Número de vocales. -/
def vocalesDelTribunal : Nat := 1 + 2 + 2

/-- Art. 474: "Los suplentes serán dos por cada parte." -/
def suplentesDelTribunal : Nat := 2 + 2

/-- Art. 480: "El tribunal podrá sesionar y resolver siempre que se encuentren
presentes, por lo menos, tres de sus vocales. Pero, en todo caso, las
resoluciones serán aprobadas con tres votos conformes. Si faltare el presidente
no podrá sesionar el tribunal." Con tres presentes hace falta unanimidad
(I-218). -/
def tribunalPuedeResolver (presentes : Nat) (presidentePresente : Bool) (votosConformes : Nat) :
    Bool :=
  presidentePresente && 3 ≤ presentes && 3 ≤ votosConformes

/-- Tres votos son la mayoría absoluta de cinco: el texto fija como regla
general lo que la Constitución llama mayoría absoluta. -/
theorem tres_votos_son_mayoria_absoluta_de_cinco (v : Nat) :
    3 ≤ v ↔ mayoriaAbsoluta v vocalesDelTribunal = true := by
  have h5 : vocalesDelTribunal = 5 := rfl
  rw [h5]
  simp only [mayoriaAbsoluta, decide_eq_true_eq]
  omega

/-- Sin el presidente el tribunal no sesiona, tengan los demás los votos que
tengan. -/
theorem sin_presidente_no_resuelve (p v : Nat) :
    tribunalPuedeResolver p false v = false := rfl

/-- Con solo tres presentes (el mínimo), la resolución exige unanimidad. -/
theorem con_tres_presentes_exige_unanimidad (v : Nat) (h : v ≤ 3) :
    tribunalPuedeResolver 3 true v = true ↔ v = 3 := by
  simp only [tribunalPuedeResolver, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and]
  omega

/-- Los dos vocales de una parte, solos, no resuelven. -/
theorem dos_votos_no_resuelven (p : Nat) (b : Bool) :
    tribunalPuedeResolver p b 2 = false := by
  simp [tribunalPuedeResolver]

/-- Art. 487: el Tribunal Superior tiene presidente, "dos vocales designados por
los empleadores y dos designados por los trabajadores": también cinco. El texto no fija su quórum (I-218). -/
def vocalesDelTribunalSuperior : Nat := 1 + 2 + 2

/-- El Tribunal Superior tiene tantos vocales como el de primera instancia. -/
theorem superior_igual_en_vocales : vocalesDelTribunalSuperior = vocalesDelTribunal := rfl

/-! ## Plazos del trámite -/

/-- Art. 472: las partes nombran a los vocales "dentro de cuarenta y ocho horas"
y estos se posesionan "dentro de las veinte y cuatro horas". Art. 475: la
audiencia de conciliación se hace "dentro de los dos días siguientes a la
posesión". Art. 479: seis días de prueba y tres para el fallo. Días máximos
desde la posesión de los vocales hasta el fallo, si no hay conciliación. -/
def diasMaximosHastaElFallo : Nat := 2 + diasParaFallarDesdeLaPrueba

/-- El fallo de primera instancia llega, a más tardar, a los once días de la
posesión de los vocales. -/
theorem fallo_a_los_once_dias : diasMaximosHastaElFallo = 11 := rfl

/-- Art. 481: "Notificado el fallo, las partes podrán pedir aclaración o
ampliación en el término de dos días." Y "También será de dos días el término
para apelar ante el Tribunal Superior de Conciliación y Arbitraje". -/
def apelacionEnTermino (diasDesdeLaNotificacion : Nat) : Bool := diasDesdeLaNotificacion ≤ 2

/-- Art. 483: "Si no se interpusiere el recurso dentro del término legal, el
fallo quedará ejecutoriado." -/
def falloEjecutoriado (apeloEnTermino : Bool) : Bool := !apeloEnTermino

/-- Art. 488, literal a): las partes designan a sus vocales "dentro de cuarenta y
ocho horas", se posesionan "dentro de las veinticuatro horas siguientes" y la
audiencia debe realizarse "dentro de las cuarenta y ocho horas siguientes a la
posesión de los vocales". Horas máximas hasta la audiencia del Tribunal
Superior. -/
def horasMaximasHastaLaAudienciaSuperior : Nat := 48 + 24 + 48

/-- Art. 478: "En ningún caso el tribunal admitirá como condición para el
arreglo la remoción de ninguno de los trabajadores reclamantes, salvo que el
trabajador hubiere atentado contra la persona o bienes del empleador o de sus
representantes." -/
def removerReclamanteEsCondicionAdmisible (atentoContraElEmpleador : Bool) : Bool :=
  atentoContraElEmpleador

/-! ## Arts. 495 y 496: ejecución -/

/-- Art. 495: los trabajadores pueden hacer postura "e imputarla al valor de su
crédito sin consignar el diez por ciento del valor total de la oferta". Y: "Si
el avalúo de los bienes embargados fuere superior al valor del crédito materia
de la ejecución, consignarán el diez por ciento de lo que la oferta excediere al
crédito." Lo que consigna el trabajador (I-216). -/
def depositoDelTrabajadorEnRemate (avaluo credito oferta : Centavos) : Centavos :=
  if credito < avaluo then porcentaje 10 (oferta - credito) else 0

/-- Lo que consigna cualquier otro postor: el diez por ciento de la oferta. -/
def depositoDeOtroPostor (oferta : Centavos) : Centavos := porcentaje 10 oferta

/-- El trabajador nunca consigna más que otro postor con la misma oferta. -/
theorem trabajador_consigna_menos (a c o : Nat) :
    depositoDelTrabajadorEnRemate a c o ≤ depositoDeOtroPostor o := by
  unfold depositoDelTrabajadorEnRemate depositoDeOtroPostor porcentaje
  split
  · show (o - c) * 10 / 100 ≤ o * 10 / 100
    exact Nat.div_le_div_right (Nat.mul_le_mul_right 10 (Nat.sub_le o c))
  · exact Nat.zero_le _

/-- Si la oferta no pasa del crédito, el trabajador no consigna nada. -/
theorem oferta_bajo_el_credito_sin_deposito (a c o : Nat) (h : o ≤ c) :
    depositoDelTrabajadorEnRemate a c o = 0 := by
  unfold depositoDelTrabajadorEnRemate porcentaje
  split
  · have : o - c = 0 := by omega
    show (o - c) * 10 / 100 = 0
    rw [this]
  · rfl

/-- Ejemplo: crédito de US$ 5.000, avalúo de US$ 8.000 y oferta de US$ 7.000: el
trabajador consigna US$ 200; otro postor, US$ 700. -/
example : depositoDelTrabajadorEnRemate (usd 8000) (usd 5000) (usd 7000) = usd 200 ∧
    depositoDeOtroPostor (usd 7000) = usd 700 := by decide

/-- Art. 496: "En ningún caso se suspenderá la ejecución de una sentencia o acta
transaccional que ponga fin a un conflicto colectivo", "salvo el caso en que
aquél o aquellos efectúen el pago en dinero en efectivo o cheque certificado." -/
def ejecucionSeSuspende (pagoEnEfectivoOChequeCertificado : Bool) : Bool :=
  pagoEnEfectivoOChequeCertificado

/-! ## Art. 486: tribunales superiores y provincias -/

/-- Las provincias del Ecuador hoy. -/
inductive ProvinciaParaTribunales where
  | azuay | bolivar | canar | carchi | cotopaxi | chimborazo | elOro | esmeraldas
  | guayas | imbabura | loja | losRios | manabi | moronaSantiago | napo | pastaza
  | pichincha | tungurahua | zamoraChinchipe | galapagos | sucumbios | orellana
  | santoDomingoDeLosTsachilas | santaElena
  deriving Repr, DecidableEq

/-- Sedes de los tribunales superiores de conciliación y arbitraje. -/
inductive SedeDelTribunalSuperior where
  | quito | guayaquil | cuenca | ambato
  deriving Repr, DecidableEq

/-- Todas las provincias, en una lista. -/
def todasLasProvincias : List ProvinciaParaTribunales :=
  [.azuay, .bolivar, .canar, .carchi, .cotopaxi, .chimborazo, .elOro, .esmeraldas,
   .guayas, .imbabura, .loja, .losRios, .manabi, .moronaSantiago, .napo, .pastaza,
   .pichincha, .tungurahua, .zamoraChinchipe, .galapagos, .sucumbios, .orellana,
   .santoDomingoDeLosTsachilas, .santaElena]

/-- Art. 486: "el de Quito, tendrá jurisdicción en las provincias de Carchi,
Imbabura, Pichincha, Sucumbíos, Napo y Orellana; el de Guayaquil, tendrá
jurisdicción en las provincias de Esmeraldas, Manabí, Los Ríos, Guayas, El Oro
y Galápagos; el de Cuenca, tendrá jurisdicción en las provincias de Cañar,
Azuay, Loja, Morona Santiago y Zamora Chinchipe; y, el de Ambato, tendrá
jurisdicción en las provincias de Cotopaxi, Tungurahua, Chimborazo, Bolívar y
Pastaza." Tribunal superior de cada provincia, si el texto le asigna uno. -/
def sedeDelTribunalSuperior : ProvinciaParaTribunales → Option SedeDelTribunalSuperior
  | .carchi | .imbabura | .pichincha | .sucumbios | .napo | .orellana => some .quito
  | .esmeraldas | .manabi | .losRios | .guayas | .elOro | .galapagos => some .guayaquil
  | .canar | .azuay | .loja | .moronaSantiago | .zamoraChinchipe => some .cuenca
  | .cotopaxi | .tungurahua | .chimborazo | .bolivar | .pastaza => some .ambato
  | .santoDomingoDeLosTsachilas | .santaElena => none

/-- La lista tiene las veinticuatro provincias. -/
theorem hay_veinticuatro_provincias : todasLasProvincias.length = 24 := by decide

/-- El texto asigna tribunal superior a veintidós provincias. -/
theorem veintidos_provincias_con_tribunal :
    (todasLasProvincias.filter (fun p => (sedeDelTribunalSuperior p).isSome)).length = 22 := by
  decide

/-- Falla del texto: Santo Domingo de los Tsáchilas y Santa Elena, creadas en
2007, no están en el Art. 486, y ningún tribunal superior tiene jurisdicción
sobre ellas (I-217). -/
theorem provincias_sin_tribunal_superior :
    todasLasProvincias.filter (fun p => (sedeDelTribunalSuperior p).isNone) =
      [.santoDomingoDeLosTsachilas, .santaElena] := by
  decide

/-! ## Art. 482: trámite del recurso -/

/-- Art. 482: la autoridad "lo concederá y elevará el proceso al Director Regional del Trabajo, sin más trámite, dentro de dos días." -/
def elevacionDelRecursoEnPlazo (dias : Nat) : Bool := decide (dias ≤ 2)

/-- Art. 482: el segundo día está en plazo y el tercero no (I-95). -/
example : elevacionDelRecursoEnPlazo 2 = true ∧ elevacionDelRecursoEnPlazo 3 = false := by decide

end LeyesEcuador.CodigoTrabajo
