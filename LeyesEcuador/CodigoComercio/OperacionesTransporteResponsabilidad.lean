import LeyesEcuador.Basico

/-!
# La responsabilidad del transportador marítimo (Código de Comercio, Arts. 993, 995, 997, 999, 1000, 1002 a 1004, 1006 a 1014, 1016, 1017 y 1019 a 1021)

Autor: Daniel Sánchez

A quién se aplica, cuándo responde el transportador, el tope por retraso, la carga sobre cubierta,
el transportador efectivo y el cargador. Los montos están en centavos.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Ámbito y custodia (Arts. 993, 995 y 997) -/

/-- Art. 993: se aplica si el puerto de carga o descarga está en el territorio, si el documento
"estipule que el contrato se regirá por las disposiciones de la ley ecuatoriana", o si el puerto
efectivo de descarga está en el territorio. -/
def seAplicaLaLeyEcuatoriana (puertoPrevistoNacional estipulaLeyEcuatoriana
    descargaEfectivaNacional : Bool) : Bool :=
  puertoPrevistoNacional || estipulaLeyEcuatoriana || descargaEfectivaNacional

/-- Art. 995: no rige para el fletamento, pero sí para su conocimiento de embarque "si este regula la
relación entre el transportador o el transportador efectivo y el tenedor del conocimiento que no sea
el fletador." -/
def rigeLaSeccion (hayFletamento hayConocimiento tenedorEsElFletador : Bool) : Bool :=
  !hayFletamento || (hayConocimiento && !tenedorEsElFletador)

example : rigeLaSeccion true true false = true ∧ rigeLaSeccion true true true = false := by decide

/-- Art. 997: la custodia va "desde el momento en que este las haya tomado a su cargo" y hasta que
las entrega al consignatario, las pone a su disposición o las consigna a la autoridad. -/
def bajoCustodia (recibidas instante : Nat) (entregadas : Option Nat) : Bool :=
  decide (recibidas ≤ instante) && entregadas.all (fun e => decide (instante ≤ e))

/-! ## Cuándo responde (Arts. 999, 1000, 1002 a 1004) -/

/-- Art. 999: responde del daño ocurrido bajo su custodia, "a menos que pruebe que él, sus
dependientes u operadores de carga, adoptaron todas las medidas que razonablemente podían exigirse
para evitar el hecho y sus consecuencias." -/
def respondePorDanio (enCustodia pruebaMedidasRazonables : Bool) : Bool :=
  enCustodia && !pruebaMedidasRazonables

/-- Art. 1000: en incendio la carga de la prueba se invierte: responde "si el reclamante prueba que
el incendio se produjo por culpa o negligencia del transportador" o que la hubo al apagarlo. -/
def respondePorIncendio (pruebaCulpaEnElOrigen pruebaCulpaAlApagarlo : Bool) : Bool :=
  pruebaCulpaEnElOrigen || pruebaCulpaAlApagarlo

/-- Sin prueba del reclamante no responde del incendio, aunque sí de otro daño sin prueba suya. -/
theorem incendio_invierte_la_prueba :
    respondePorIncendio false false = false ∧ respondePorDanio true false = true := by decide

/-- Art. 1002: en animales vivos se presume el riesgo especial si prueba que cumplió las
instrucciones, pero no "cuando existan pruebas que la totalidad o parte de estos hechos; han tenido
su origen en la culpa o negligencia del transportador". Sin la presunción, también se exonera si
prueba directamente que el daño es "resultante de los riesgos especiales inherentes a este tipo de
transporte." -/
def seExoneraPorAnimales (pruebaDirectaDelRiesgo cumplioInstrucciones atribuibleAlRiesgo
    pruebaDeCulpa : Bool) : Bool :=
  pruebaDirectaDelRiesgo || (cumplioInstrucciones && atribuibleAlRiesgo && !pruebaDeCulpa)

/-- Art. 1003: "no será responsable salvo por avería" gruesa del daño por salvar vidas o por medidas
razonables para salvar bienes. -/
def exentoPorAuxilio (salvarVidas salvarBienes medidaRazonable averiaGruesa : Bool) : Bool :=
  !averiaGruesa && (salvarVidas || (salvarBienes && medidaRazonable))

/-- Art. 1004: con culpa concurrente responde solo de su parte, "siempre que pruebe el monto de la
pérdida, daño o retraso que son imputables a la otra u otras causas." -/
def parteDelTransportador (danio : Nat) (probadoDeOtrasCausas : Option Nat) : Nat :=
  danio - probadoDeOtrasCausas.getD 0

example : parteDelTransportador (usd 100) none = usd 100 ∧
    parteDelTransportador (usd 100) (some (usd 30)) = usd 70 := by decide

/-! ## Límites (Arts. 1006 a 1010 y 1017) -/

/-- Art. 1006: el retraso responde solo si se pactó fecha de entrega, con tope de "dos veces y medio
el flete que deba pagarse por las mercancías que hayan sufrido retraso, pero no excederá de la
cuantía total del flete" del contrato. -/
def topePorRetraso (fechaPactada : Bool) (fleteRetrasado fleteTotal : Nat) : Nat :=
  if fechaPactada then min (fleteRetrasado * 5 / 2) fleteTotal else 0

example : topePorRetraso true (usd 100) (usd 1000) = usd 250 ∧
    topePorRetraso true (usd 600) (usd 1000) = usd 1000 ∧
    topePorRetraso false (usd 100) (usd 1000) = 0 := by decide

theorem retraso_no_pasa_del_flete (p : Bool) (r t : Nat) : topePorRetraso p r t ≤ t := by
  unfold topePorRetraso; split <;> omega

/-- Art. 1007: en esos límites "no se consideran incluidos los intereses producidos por la suma en
que se avalúen los daños y las costas judiciales." Art. 1010: no hay límite si el daño vino de
acción u omisión dolosa o temeraria. Art. 1010: no cabe la limitación "si se prueba que la pérdida
o el daño provinieron de una acción u omisión dolosa del transportador". -/
def indemnizacion (capital tope intereses costas : Nat) (doloOTemeridad : Bool) : Nat :=
  (if doloOTemeridad then capital else min capital tope) + intereses + costas

example : indemnizacion (usd 900) (usd 500) (usd 10) (usd 20) false = usd 530 ∧
    indemnizacion (usd 900) (usd 500) (usd 10) (usd 20) true = usd 930 := by decide

/-- Art. 1008: el empleado u operador se acoge a las exoneraciones y límites "siempre que prueben que
han actuado en el ejercicio de sus funciones." -/
def dependienteInvocaLosLimites (pruebaEjercicioDeFunciones : Bool) : Bool :=
  pruebaEjercicioDeFunciones

/-- Art. 1009: la suma exigible al transportador y a sus dependientes "no excederá los límites de
responsabilidad establecidos en esta subsección." Art. 1017: ni sumando al transportador efectivo.
`cobros` es lo que se reclama a cada uno. Art. 1017: el total "no excederá en caso alguno de los
límites de responsabilidad". -/
def totalExigible (cobros : List Nat) (limite : Nat) : Nat := min cobros.sum limite

theorem varios_demandados_un_solo_limite (cobros : List Nat) (l : Nat) :
    totalExigible cobros l ≤ l := Nat.min_le_right _ _

/-! ## Carga sobre cubierta (Arts. 1011 a 1013) -/

/-- Art. 1011: en nave no diseñada para contenedores en cubierta, "sólo podrá transportar mercancías
sobre cubierta en virtud de un acuerdo previo con el cargador." Art. 1012: el acuerdo se expresa en
el conocimiento de embarque u otro documento. Art. 1012: "así lo expresará en el conocimiento de
embarque o en otro documento que haga prueba del contrato de transporte marítimo." -/
def puedeLlevarEnCubierta (naveAdecuada acuerdoPrevio : Bool) : Bool := naveAdecuada || acuerdoPrevio

def puedeInvocarElAcuerdo (acuerdoPrevio expresadoEnElDocumento : Bool) : Bool :=
  acuerdoPrevio && expresadoEnElDocumento

/-- Art. 1013: transportadas contraviniendo las normas o sin acuerdo invocable, responde del daño
"siempre que sean consecuencia de su transporte sobre cubierta." -/
def respondePorCubierta (contravieneNormas acuerdoInvocable consecuenciaDeLaCubierta : Bool) : Bool :=
  (contravieneNormas || !acuerdoInvocable) && consecuenciaDeLaCubierta

/-- Art. 1013: "Se presumirá que se ha incurrido en conductas dolosas o culposas cuando se ha
infringido el acuerdo expreso de transportarlos bajo cubierta." -/
def sePresumeCulpa (acuerdoBajoCubierta llevadasEnCubierta : Bool) : Bool :=
  acuerdoBajoCubierta && llevadasEnCubierta

/-! ## Transportador efectivo (Arts. 1014, 1016 y 1019) -/

/-- Art. 1014: encomendado el transporte, "el transportador seguirá siendo responsable de la
totalidad del transporte convenido." y responde solidariamente por el tramo del efectivo. Art. 1019:
cabe pactar que no responda de un tramo de un efectivo expresamente nominado, si prueba dónde ocurrió
el hecho y que pudo demandarse a aquel. Art. 1019: "La prueba de que la pérdida o daño fueron causados
por un hecho que ocurrió mientras las mercancías estaban bajo la custodia del transportador efectivo" y la otra
"corresponderá al primer transportador." -/
def respondeElContractual (pactoDeExoneracionConNominado pruebaHechoEnSuCustodia
    pruebaQuePudoDemandarse : Bool) : Bool :=
  !(pactoDeExoneracionConNominado && pruebaHechoEnSuCustodia && pruebaQuePudoDemandarse)

theorem sin_pacto_responde_siempre (a b : Bool) : respondeElContractual false a b = true := by
  simp [respondeElContractual]

/-- Art. 1016: el acuerdo que agrava las obligaciones del transportador "solo surtirá efectos
respecto del transportador efectivo cuando éste lo acepte expresamente y por escrito." -/
def acuerdoObligaA (esEfectivo aceptaPorEscrito : Bool) : Bool := !esEfectivo || aceptaPorEscrito

/-! ## El cargador (Arts. 1020 y 1021) -/

/-- Art. 1020: el cargador y sus agentes "sólo serán responsables" del daño causado por su culpa o
negligencia. Art. 1020: basta que el daño haya sido "causados por culpa o negligencia de dicho
cargador". -/
def respondeElCargador (culpaONegligencia : Bool) : Bool := culpaONegligencia

/-- Art. 1021: sin marcar ni informar la mercancía peligrosa, "El cargador será responsable" de los
perjuicios de su embarque; no puede invocarlo quien se hizo cargo "a sabiendas de su carácter
peligroso." -/
def cargadorPorPeligrosas (marcadas informado invocanteSabia : Bool) : Bool :=
  !(marcadas && informado) && !invocanteSabia

/-- Art. 1021: descargarlas o destruirlas no da indemnización si hubo la omisión; aun informado, si
son un peligro real, "salvo cuando exista la obligación de contribuir a la avería gruesa o cuando el
transportador sea responsable". La omisión no la invoca quien recibió la mercancía "a sabiendas de
su carácter peligroso." -/
def indemnizaLaDestruccion (marcadasEInformadas invocanteSabia peligroReal hayContribucionPorAveria
    transportadorResponsable : Bool) : Bool :=
  (marcadasEInformadas || invocanteSabia) &&
    (!peligroReal || hayContribucionPorAveria || transportadorResponsable)

theorem sin_aviso_no_hay_indemnizacion (p a t : Bool) :
    indemnizaLaDestruccion false false p a t = false := by
  simp [indemnizaLaDestruccion]

end LeyesEcuador.CodigoComercio.Operaciones
