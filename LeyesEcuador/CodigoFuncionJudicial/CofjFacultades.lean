import LeyesEcuador.CodigoFuncionJudicial.CofjInhabilidades
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Facultades de los jueces y despacho de las causas (Código Orgánico de la Función Judicial, Arts. 126, 129, 130, 131, 132, 133, 136, 140, 142, 142.1, 143, 145, 146, 147, 148 y 149)

Autor: Daniel Sánchez

Qué puede ordenar un juez, con qué multas y hasta dónde, y cuánto puede tardar en resolver. Las multas
del Código se miden en salarios básicos unificados y se calculan aquí en centavos, con el salario de
cada año.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Art. 129: el juez que no es competente -/

/-- Por qué un juez es incompetente. -/
inductive Incompetencia where
  | fueroPersonal
  | territorio
  | grado
  | materia
  deriving Repr, DecidableEq

/-- Art. 129, numeral 9: por fuero personal, territorio o grado el juez se inhibe "sin declarar nulo el
proceso", que sigue "a partir del punto en que se produjo la inhibición"; pero "Si la incompetencia es en
razón de la materia, declarará la nulidad" y se remite "para que dé inicio al juzgamiento". -/
def anulaLoActuado (i : Incompetencia) : Bool := i == .materia

/-- Art. 129, numeral 9: cuando se anula, "el tiempo transcurrido entre la citación con la demanda y la
declaratoria de nulidad no se computarán dentro de los plazos o términos de caducidad o prescripción del
derecho o la acción". Días que corrieron contra quien demandó. -/
def diasCorridosTrasNulidad (hastaLaCitacion _entreCitacionYNulidad despuesDeLaNulidad : Nat) : Nat :=
  hastaLaCitacion + despuesDeLaNulidad

/-- Equivocarse de juez por la materia obliga a empezar de nuevo, pero la demora del juicio anulado no
prescribe el derecho. -/
theorem juicio_anulado_no_prescribe (a t1 t2 d : Nat) :
    diasCorridosTrasNulidad a t1 d = diasCorridosTrasNulidad a t2 d := rfl

/-! ## Art. 130: motivar, conducir y conciliar -/

/-- Art. 130, numeral 4: "No habrá motivación si en la resolución no se enuncian las normas o principios
jurídicos en que se funda y no se explica la pertinencia de su aplicación a los antecedentes de hecho."
Hacen falta las dos cosas (I-2521). -/
def estaMotivada (enunciaNormas explicaPertinencia : Bool) : Bool := enunciaNormas && explicaPertinencia

/-- Art. 130, numeral 4: los fallos no motivados "serán nulos". -/
def falloNulo (enunciaNormas explicaPertinencia : Bool) : Bool := !estaMotivada enunciaNormas explicaPertinencia

/-- Citar artículos sin explicar por qué se aplican no es motivar. -/
theorem citar_no_es_motivar : falloNulo true false = true := rfl

/-- Art. 130, numeral 7: la comparecencia por medio de la Policía "no podrá tener una duración superior a
veinticuatro horas, pero podrá reiterarse cuantas veces sea necesario hasta que se dé cumplimiento a la
orden de comparecencia". Cada retención se mide sola. -/
def comparecenciaForzadaValida (horasDeCadaVez : List Nat) : Bool := horasDeCadaVez.all (· ≤ 24)

/-- La duración total no tiene tope: tres veces veinticuatro horas es válido, una de veinticinco no. -/
example : comparecenciaForzadaValida [24, 24, 24] = true ∧ comparecenciaForzadaValida [25] = false := by
  decide

/-- Art. 130, numeral 7: además cabe "la multa de dos salarios básicos unificados del trabajador en general,
salvo caso fortuito o fuerza mayor." -/
def multaPorNoComparecer (sbu : Nat) (casoFortuitoOFuerzaMayor : Bool) : Nat :=
  if casoFortuitoOFuerzaMayor then 0 else 2 * sbu

/-- Con el salario básico de 2026, no comparecer cuando el juez lo ordena cuesta 964 dólares. -/
theorem multa_por_no_comparecer_2026 :
    (Acuerdos.salarioBasico 2026).map (multaPorNoComparecer · false) = some (usd 964) := by decide

/-- Art. 130, numeral 11: el juez deriva a mediación "Cuando las partes lo consideren pertinente", y "Se
exceptúan los casos en que se halla prohibida la transacción". El Art. 17 agrega la violencia
intrafamiliar. -/
def derivaAMediacion (partesDeAcuerdo materiaTransigible violenciaIntrafamiliar : Bool) : Bool :=
  partesDeAcuerdo && cabeMediacion materiaTransigible violenciaIntrafamiliar

/-- El juez no puede mandar a mediar a quien no quiere. -/
theorem mediacion_voluntaria (t v : Bool) : derivaAMediacion false t v = false := rfl

/-! ## Art. 142.1: el acta de mediación -/

/-- Art. 142.1: el acta con el acuerdo "tiene efecto de sentencia ejecutoriada y cosa juzgada", y el juez de
la ejecución no acepta "excepción alguna, salvo las que se originen con posterioridad a la suscripción del
acta de mediación." Los días se numeran. -/
def excepcionContraElActa (firmaDelActa origenDeLaExcepcion : Nat) : Bool :=
  decide (firmaDelActa < origenDeLaExcepcion)

/-- Haber pagado después de firmar sí se puede alegar; un vicio anterior a la firma, no ante este
juez. -/
example : excepcionContraElActa 10 11 = true ∧ excepcionContraElActa 10 9 = false := by decide

/-! ## Arts. 131 y 132: sanciones a quien litiga -/

/-- Art. 131, numeral 4: los defensores privados que no comparezcan a una audiencia pagan una "multa de hasta
dos salarios básicos unificados del trabajador en general, salvo caso fortuito o fuerza mayor". -/
def multaAlDefensorAusenteValida (sbu multa : Nat) (casoFortuitoOFuerzaMayor : Bool) : Bool :=
  if casoFortuitoOFuerzaMayor then decide (multa = 0) else decide (multa ≤ 2 * sbu)

/-- Art. 131: la apelación de la multa "solo suspenderá la ejecución de la sanción y no impedirá el trámite y
resolución de la causa principal." -/
def causaPrincipalSigue (_apelaLaSancion : Bool) : Bool := true

/-- Art. 132, numeral 1: la multa compulsiva va "de entre una quinta parte de una remuneración básica
unificada, y una remuneración básica unificada diaria". -/
def multaDiariaValida (rbu multaDiaria : Nat) : Bool :=
  decide (rbu ≤ 5 * multaDiaria ∧ multaDiaria ≤ rbu)

/-- Art. 132, numeral 1: "sin que en ningún caso exceda de veinticinco remuneraciones básicas unificadas".
Lo que se debe después de `dias` de desobediencia. -/
def multaCompulsiva (rbu multaDiaria dias : Nat) : Nat := min (multaDiaria * dias) (25 * rbu)

/-- Nunca pasa de veinticinco remuneraciones. -/
theorem multa_compulsiva_con_tope (r m d : Nat) : multaCompulsiva r m d ≤ 25 * r := Nat.min_le_right _ _

/-- Con la multa diaria más alta el tope se alcanza al día veinticinco; con la más baja, al ciento
veinticinco. Después, desobedecer ya no cuesta más. -/
theorem cuando_se_agota (r : Nat) :
    multaCompulsiva (5 * r) (5 * r) 25 = 25 * (5 * r) ∧ multaCompulsiva (5 * r) r 125 = 25 * (5 * r) := by
  simp only [multaCompulsiva]
  omega

theorem tope_alcanzado_no_crece (r m d e : Nat) (h : 25 * r ≤ m * d) (hde : d ≤ e) :
    multaCompulsiva r m e = multaCompulsiva r m d := by
  have : m * d ≤ m * e := Nat.mul_le_mul_left m hde
  simp only [multaCompulsiva]
  omega

/-- En 2026 el tope es de 12 050 dólares. -/
example : multaCompulsiva (usd 482) (usd 482) 100 = usd 12050 := by decide

/-! ## Art. 140: lo que el juez puede suplir -/

/-- Art. 140: el juez aplica el derecho "aunque no haya sido invocado por las partes o lo haya sido
erróneamente", pero "no podrá ir más allá del petitorio ni fundar su decisión en hechos diversos de los
que han sido alegados por las partes", salvo "cuando en esta forma se puedan vulnerar derechos reconocidos
en la Constitución y en los instrumentos internacionales de derechos humanos." -/
def falloCongruente (dentroDelPetitorio hechosAlegados seVulnerarianDerechos : Bool) : Bool :=
  (dentroDelPetitorio && hechosAlegados) || seVulnerarianDerechos

/-- Fuera del caso de los derechos, conceder más de lo pedido no es posible aunque los hechos lo
justifiquen. -/
theorem no_ultra_petita (h : Bool) : falloCongruente false h false = false := by cases h <;> rfl

/-! ## Arts. 142, 143, 145 y 146: ejecutar y encargar -/

/-- Quién resolvió en primera instancia. -/
inductive PrimeraInstancia where
  | juezDePrimerNivel
  | corteProvincial
  | corteNacional
  deriving Repr, DecidableEq

/-- Art. 142: "Corresponde al tribunal, jueza o juez de primera instancia ejecutar las sentencias." Si conoció
una corte en primera instancia, el proceso pasa a un juez "de primer nivel competente del lugar en donde
tenga su domicilio el demandado". ¿Ejecuta quien juzgó? -/
def ejecutaQuienJuzgo (p : PrimeraInstancia) : Bool := p == .juezDePrimerNivel

/-- Art. 143: reconoce la sentencia extranjera "la sala de la corte provincial especializada en razón de la
materia del distrito del demandado", y la ejecuta el juez de primer nivel de su domicilio "Una vez
ejecutoriada la sentencia que declare el reconocimiento". -/
def sentenciaExtranjeraEjecutable (reconocidaPorCorteProvincial reconocimientoEjecutoriado : Bool) : Bool :=
  reconocidaPorCorteProvincial && reconocimientoEjecutoriado

/-- Arts. 145 y 146: fuera de su territorio el juez puede hacer "reconocimientos o inspecciones"; "para la
práctica de cualquier otra diligencia judicial, deprecarán o comisionarán a la jueza o juez competente en
ese lugar." El comisionado "no podrá excusarse, ni aceptar recurso alguno". -/
def puedeActuarFueraDeSuTerritorio (esInspeccionOReconocimiento : Bool) : Bool := esInspeccionOReconocimiento

/-- Art. 147: los documentos electrónicos de la tramitación judicial "Tendrán la validez y eficacia de un
documento físico original" si cumplen los procedimientos de ley. "Las alteraciones que afecten la
autenticidad o integridad de dichos soportes les harán perder el valor jurídico". -/
def valeComoOriginal (cumpleProcedimientos alterado : Bool) : Bool := cumpleProcedimientos && !alterado

/-- Art. 148: "Cuando la mala fe o la temeridad resulten plenamente acreditadas, la parte será condenada,
además, al pago de los daños y perjuicios." El monto se fija en la misma sentencia si hay prueba; "de lo
contrario se tramitará como incidente." Devuelve si hay condena y si el monto va en la sentencia. -/
def condenaPorMalaFe (acreditadaPlenamente pruebaDelMonto : Bool) : Bool × Bool :=
  (acreditadaPlenamente, acreditadaPlenamente && pruebaDelMonto)

/-! ## Arts. 126 y 149: cuánto puede tardar el fallo -/

/-- Art. 149: en la Corte Nacional, cortes provinciales y tribunales, "el despacho se realizará en el término
de noventa días más un día por cada cien fojas, a partir de que se venza el término establecido en la Ley
para resolver". Cuenta por cada centenar completo (I-2522). -/
def terminoDeDespacho (fojas : Nat) : Nat := 90 + fojas / 100

/-- Un expediente de mil fojas agrega diez días hábiles. -/
example : terminoDeDespacho 99 = 90 ∧ terminoDeDespacho 1000 = 100 := by decide

/-- Es la misma escala del Art. 74 del COGEP para proveer, con base de noventa días en vez de tres. -/
theorem despacho_frente_a_proveer (f : Nat) :
    terminoDeDespacho f = COGEP.terminoMaximoParaProveer f + 87 := by
  simp only [terminoDeDespacho, COGEP.terminoMaximoParaProveer]
  omega

theorem mas_fojas_mas_termino (a b : Nat) (h : a ≤ b) : terminoDeDespacho a ≤ terminoDeDespacho b := by
  simp only [terminoDeDespacho]
  exact Nat.add_le_add_left (Nat.div_le_div_right h) 90

/-- Art. 149: vencido el término, "a solicitud de parte, el recurso se remitirá a los conjueces". Los titulares
pierden la competencia "en la fecha en que se presente el escrito recusando a la sala". Sin solicitud, la
sala sigue. El vencimiento del término para resolver y el escrito se dan en días numerados. -/
def titularPierdeCompetencia (cal : COGEP.Calendario) (fojas vencimientoParaResolver : Nat)
    (escritoDeRecusacion : Option Nat) : Bool :=
  match escritoDeRecusacion with
  | none => false
  | some e => decide (terminoDeDespacho fojas <
      COGEP.habilesTranscurridos cal vencimientoParaResolver (e - vencimientoParaResolver))

/-- La demora por sí sola no quita la causa a nadie: tiene que pedirlo una parte. -/
theorem sin_solicitud_no_cambia (cal : COGEP.Calendario) (f v : Nat) :
    titularPierdeCompetencia cal f v none = false := rfl

/-- Art. 149: a los conjueces que también se pasan, el Consejo les cobra "la multa de un décimo de remuneración
básica unificada del trabajador, por cada día laborable de retardado", y "no perderán la competencia por
demora en el despacho ni por imposición de la multa". -/
def multaAlConjuez (rbu diasLaborablesDeRetardo : Nat) : Nat := rbu * diasLaborablesDeRetardo / 10

/-- Diez días laborables de retraso le cuestan una remuneración básica a cada conjuez. -/
theorem diez_dias_una_remuneracion (r : Nat) : multaAlConjuez r 10 = r := by
  simp only [multaAlConjuez]
  omega

/-- Art. 126: los jueces informan a su corte provincial, y esta a la Nacional, "en el primer mes de cada
semestre". No hacerlo es "falta disciplinaria". -/
def mesDeInforme (mes : Nat) : Bool := mes == 1 || mes == 7

/-- Art. 133: los jueces y conjueces "aunque hubiesen cesado en el puesto, continuarán desempeñándolo hasta ser
legalmente reemplazados, salvo los casos expresamente señalados por la ley." El Art. 154 señala esos casos: la
jurisdicción se pierde definitivamente "Por renuncia de su cargo, desde que la misma es aceptada" y "Por posesión en
otro cargo público", además de la muerte, la remoción y la destitución. Un cargo de elección popular también es otro
cargo público. -/
def juezSigueEnElCargo (c : CausaDeCesacion) (reemplazado : Bool) : Bool :=
  continuaProrrogado c reemplazado && c != .renunciaAceptada && c != .otroCargoPublico && c != .eleccionPopular

/-- A quien se le acaba el período sigue juzgando hasta que llegue su reemplazo. -/
example : juezSigueEnElCargo .finDelPeriodo false = true ∧ juezSigueEnElCargo .finDelPeriodo true = false := by
  decide

/-- Con la renuncia aceptada deja de juzgar, aunque nadie lo reemplace. A otro servidor judicial el Art. 121 sí lo
prorroga. -/
example : juezSigueEnElCargo .renunciaAceptada false = false ∧ juezSigueEnElCargo .otroCargoPublico false = false ∧
    continuaProrrogado .renunciaAceptada false = true := by decide

/-! ## Art. 136: quién tiene estabilidad -/

/-- Servidores de la Función Judicial según cómo llegan al cargo. -/
inductive ServidorJudicial where
  | juezDeCarreraPorConcurso
  | otroDeCarreraPorConcurso
  | juezNacional
  | conjuez
  | vocalDelConsejo
  | juezTemporal
  | notario
  | contratoOcasional
  deriving Repr, DecidableEq

/-- Art. 136: gozan de estabilidad los nombrados "previo concurso de merecimientos y oposición" dentro de las carreras. "Serán a periodo fijo los vocales del
Consejo de la Judicatura, las juezas y jueces de la Corte Nacional de Justicia; las conjuezas y conjueces, juezas y jueces temporales, notarias y
notarios, servidoras y servidores temporales y personal a contrato por servicios ocasionales." -/
def tieneEstabilidad : ServidorJudicial → Bool
  | .juezDeCarreraPorConcurso | .otroDeCarreraPorConcurso => true
  | _ => false

/-- Ganar un concurso no siempre da estabilidad: jueces nacionales y notarios también concursan y tienen período fijo. -/
example : tieneEstabilidad .juezNacional = false ∧ tieneEstabilidad .notario = false ∧
    tieneEstabilidad .juezDeCarreraPorConcurso = true := by decide

end LeyesEcuador.CodigoFuncionJudicial
