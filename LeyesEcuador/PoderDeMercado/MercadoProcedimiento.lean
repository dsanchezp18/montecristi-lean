import LeyesEcuador.COGEP.Terminos

/-!
# Investigación y resolución (LORCPM, Arts. 38, 48, 49, 51 y 53 a 62)

Autor: Daniel Sánchez

Del inicio a la resolución de primera instancia: quién prueba, cuándo hace falta un juez, qué debe
tener la denuncia y cuánto dura cada etapa. La ley mezcla términos (días hábiles) y plazos (días de
calendario), y aquí se respeta la palabra de cada artículo. Los términos se cuentan con el
calendario de `COGEP/Terminos.lean`: el día 0 es un lunes y los feriados son dato.

Fuente: Ley Orgánica de Regulación y Control del Poder de Mercado, R.O.-S. 555, 13-X-2011, texto
consolidado de Lexis con última reforma del 24-VII-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.PoderDeMercado

open COGEP (Calendario semanaHabil enPlazo enTermino)

/-! ## Arts. 48, 49 y 51: prueba e inspecciones -/

/-- Quién debe probar. -/
inductive CargaDeLaPrueba where
  | superintendencia
  | operador
  deriving DecidableEq, Repr

/-- Art. 48: "La carga de la prueba corresponderá a la Superintendencia de Competencia Económica".
Pero "en el caso de los acuerdos y prácticas prohibidas de conformidad con el artículo 11 de la
presente Ley, si un operador económico o persona negare, dificultare o impidiere el acceso a
información" o la dañare, ocultare o entregare falsa, "se invertirá la carga de la prueba a dicho
operador económico o persona". -/
def cargaDeLaPrueba (esAcuerdoDelArt11 impideElAcceso danaUOculta entregaInformacionFalsa : Bool) :
    CargaDeLaPrueba :=
  if esAcuerdoDelArt11 && (impideElAcceso || danaUOculta || entregaInformacionFalsa) then .operador
  else .superintendencia

/-- En un caso de abuso de poder, ocultar información no invierte la carga. -/
theorem en_abuso_no_se_invierte (i d f : Bool) :
    cargaDeLaPrueba false i d f = .superintendencia := rfl

/-- Qué hacen los ocupantes del lugar. -/
inductive Ocupantes where
  | consienten
  | sinRespuesta
  | seOponen
  deriving DecidableEq, Repr

/-- Una inspección. -/
structure Inspeccion where
  /-- El lugar es el domicilio de una persona natural. -/
  domicilioDePersonaNatural : Bool
  ocupantes : Ocupantes
  /-- Hay que descerrajar un local cerrado. -/
  requiereDescerrajar : Bool
  ordenJudicial : Bool
  deriving DecidableEq, Repr

/-- Art. 38, numeral 15: la Superintendencia accede "con el consentimiento de los ocupantes o
mediante orden judicial cuando se trate del domicilio de una persona natural". Art. 49, numeral 3:
las inspecciones se hacen "con o sin previa notificación", y "De ser necesario el descerrajamiento
en el caso de locales o establecimientos que estuvieran cerrados, se deberá contar con autorización
judicial". Art. 51: también se pide al juez para que los funcionarios "efectúen allanamientos,
retenciones".

Al domicilio se entra con consentimiento u orden. En un local de empresa basta que nadie se oponga;
entrar contra la oposición de los ocupantes es un allanamiento y pide orden (I-3014). -/
def inspeccionLicita (i : Inspeccion) : Bool :=
  i.ordenJudicial || (!i.requiereDescerrajar && match i.ocupantes with
    | .consienten => true
    | .sinRespuesta => !i.domicilioDePersonaNatural
    | .seOponen => false)

/-- Sin orden judicial, lo que cabe en un domicilio cabe también en un local de empresa. -/
theorem domicilio_mas_protegido (o : Ocupantes) (r : Bool)
    (h : inspeccionLicita ⟨true, o, r, false⟩ = true) :
    inspeccionLicita ⟨false, o, r, false⟩ = true := by
  cases o <;> cases r <;> simp_all [inspeccionLicita]

/-- La inspección sin aviso a un local abierto cabe sin juez; la del domicilio y la que rompe una
cerradura, no. -/
example : inspeccionLicita ⟨false, .sinRespuesta, false, false⟩ = true ∧
    inspeccionLicita ⟨true, .sinRespuesta, false, false⟩ = false ∧
    inspeccionLicita ⟨false, .consienten, true, false⟩ = false := by decide

/-- Art. 38, numeral 15: el juez "deberá resolver en el plazo de 24 horas." Art. 51: la autorización
se da "dentro del término de 24 horas previsto en esta Ley." Como el Art. 51 remite al plazo ya
previsto, las horas se cuentan corridas en los dos (I-3015). -/
def juezResuelveATiempo (horasTranscurridas : Nat) : Bool := decide (horasTranscurridas ≤ 24)

/-! ## Arts. 53 a 57: denuncia e inicio -/

/-- Contenido de la denuncia, literales a) a g) del Art. 54. -/
structure Denuncia where
  nombreYDomicilio : Bool
  presuntosResponsables : Bool
  descripcionDetallada : Bool
  relacionDeInvolucrados : Bool
  datosDeLosInvolucrados : Bool
  bienesOServicios : Bool
  elementosDePrueba : Bool
  deriving DecidableEq, Repr

/-- Art. 54: "La denuncia deberá contener" los siete literales. En el e), los datos de los
involucrados, "la falta de uno o más requisitos del presente literal no invalida la denuncia". -/
def denunciaCompleta (d : Denuncia) : Bool :=
  d.nombreYDomicilio && d.presuntosResponsables && d.descripcionDetallada &&
    d.relacionDeInvolucrados && d.bienesOServicios && d.elementosDePrueba

/-- No saber la dirección ni el correo del denunciado no afecta la denuncia. -/
theorem literal_e_no_invalida (d : Denuncia) (b : Bool) :
    denunciaCompleta { d with datosDeLosInvolucrados := b } = denunciaCompleta d := rfl

/-- Lo que sigue a la presentación de una denuncia. -/
inductive SuerteDeLaDenuncia where
  | archivo
  | trasladoParaExplicaciones
  deriving DecidableEq, Repr

/-- Art. 55: si la denuncia no cumple los requisitos, "se otorgará al denunciante el término de tres
días para que la aclare o complete. Si no lo hiciere dentro del término señalado, sin más trámite se
ordenará su archivo." `completada` es el día en que la completó, si lo hizo. -/
def calificarDenuncia (cal : Calendario) (d : Denuncia) (pedidoDeCompletar : Nat)
    (completada : Option Nat) : SuerteDeLaDenuncia :=
  if denunciaCompleta d then .trasladoParaExplicaciones
  else match completada with
    | none => .archivo
    | some dia => if enTermino cal 3 pedidoDeCompletar dia then .trasladoParaExplicaciones else .archivo

/-- Se pide completar un jueves (día 3): el martes siguiente (día 8) está a tiempo y el miércoles
no. -/
example :
    let d : Denuncia := ⟨true, true, true, true, false, true, false⟩
    calificarDenuncia (semanaHabil []) d 3 (some 8) = .trasladoParaExplicaciones ∧
      calificarDenuncia (semanaHabil []) d 3 (some 9) = .archivo ∧
      calificarDenuncia (semanaHabil []) d 3 none = .archivo := by decide

/-- La denuncia que se completa el mismo día del pedido no se archiva. -/
example : calificarDenuncia (semanaHabil []) ⟨true, true, true, true, false, true, false⟩ 3 (some 3) =
    .trasladoParaExplicaciones := by decide

/-- Organismos que la ley manda contar en una investigación. -/
inductive OrganismoFinanciero where
  | superintendenciaDeBancos
  | economiaPopularYSolidaria
  deriving DecidableEq, Repr

/-- Art. 53: "Para el caso de entidades del Sistema Financiero Nacional, desde el inicio del
procedimiento de investigación deberá contarse con la Superintendencia de Bancos y la
Superintendencia de Economía Popular y Solidaria, en sus ámbitos." -/
def organismoQueParticipa (esEntidadFinanciera esDelSectorPopularYSolidario : Bool) :
    Option OrganismoFinanciero :=
  if !esEntidadFinanciera then none
  else if esDelSectorPopularYSolidario then some .economiaPopularYSolidaria
  else some .superintendenciaDeBancos

/-- Art. 57: se archiva la denuncia si el órgano "considera satisfactorias las explicaciones del
denunciado, o si concluida la investigación no existiere mérito para la prosecución de la
instrucción del procedimiento". -/
def seArchiva (explicacionesSatisfactorias investigacionConcluida hayMerito : Bool) : Bool :=
  explicacionesSatisfactorias || (investigacionConcluida && !hayMerito)

/-! ## Arts. 55, 56, 58 y 59: términos -/

/-- Etapas con término en días hábiles. -/
inductive Etapa where
  | completarLaDenuncia
  | correrTraslado
  | explicaciones
  | decidirElInicio
  | excepciones
  | prueba
  | alegatos
  deriving DecidableEq, Repr

/-- Art. 55: "el término de tres días para que la aclare o complete"; "en el término de tres días (3
días) el órgano de sustanciación correrá traslado"; "para que presenten explicaciones en el término
de quince (15) días." Art. 56: pronunciarse "sobre el inicio de la investigación en el término de
diez días." Art. 58: "deduzca las excepciones en el término de quince días." Art. 59: "apertura del
término probatorio de sesenta (60) días"; "las partes podrán presentar alegatos en el término de
diez (10) días." -/
def terminoDe : Etapa → Nat
  | .completarLaDenuncia => 3
  | .correrTraslado => 3
  | .explicaciones => 15
  | .decidirElInicio => 10
  | .excepciones => 15
  | .prueba => 60
  | .alegatos => 10

/-- Art. 59: la prueba es de sesenta días "prorrogables por hasta un término de treinta (30) días
adicionales, a criterio de la autoridad." -/
def terminoDePrueba (prorroga : Nat) : Nat := terminoDe .prueba + min prorroga 30

/-- La prueba nunca pasa de noventa días hábiles, sea cual sea la prórroga que se dicte. -/
theorem prueba_hasta_noventa (n : Nat) : terminoDePrueba n ≤ 90 := by
  simp only [terminoDePrueba, terminoDe]
  omega

/-- Los tres términos entre la notificación de cargos y el fin de los alegatos (excepciones, prueba con su
prórroga y alegatos) suman a lo sumo 115 días hábiles. No cuenta lo que tarde el órgano en abrir la
prueba, para lo que el Art. 59 no fija término, ni la suspensión de hasta ciento veinte días del Art. 89.
Entre la denuncia y los cargos la ley no pone un total: el Art. 56 deja que cada resolución fije la duración
de la investigación, "plazo que podrá ser ampliado si fuere necesario." -/
theorem de_los_cargos_a_los_alegatos :
    terminoDe .excepciones + terminoDePrueba 30 + terminoDe .alegatos = 115 := by decide

/-- Art. 58: "Si el presunto infractor no contestare la formulación de cargos en el término previsto
en este artículo, el procedimiento continuará en rebeldía." -/
def enRebeldia (cal : Calendario) (notificacion hoy : Nat) (contesto : Option Nat) : Bool :=
  let aTiempo := match contesto with
    | none => false
    | some dia => enTermino cal (terminoDe .excepciones) notificacion dia
  !aTiempo && decide (notificacion < hoy) && !enTermino cal (terminoDe .excepciones) notificacion hoy

/-- Cargos notificados un lunes (día 0): el día 21 todavía se puede contestar; el 22, quien no lo
hizo está en rebeldía. -/
example : enRebeldia (semanaHabil []) 0 21 none = false ∧
    enRebeldia (semanaHabil []) 0 22 none = true ∧
    enRebeldia (semanaHabil []) 0 22 (some 21) = false := by decide

/-- Quien contesta el mismo día en que le notifican los cargos no cae en rebeldía. -/
example : enRebeldia (semanaHabil []) 0 22 (some 0) = false := by decide

/-! ## Arts. 60 y 61: audiencia y resolución -/

/-- Art. 61: "Una vez efectuada la audiencia o concluido el término de prueba, el órgano de
resolución de la Superintendencia de Competencia Económica dictará resolución debidamente motivada
en un plazo máximo de noventa (90) días." La audiencia es facultativa: por el Art. 60, el órgano la
convoca "si lo estimare conveniente para la marcha de las investigaciones". Si la hubo, el plazo
corre desde ella; si no, desde el fin de la prueba (I-3016). `finDeLaPrueba` es el último día del término:
ese día todavía se actúa prueba, y sin audiencia se resuelve desde el siguiente. -/
def resueltaATiempo (finDeLaPrueba : Nat) (audiencia : Option Nat) (resolucion : Nat) : Bool :=
  match audiencia with
  | some a => enPlazo 90 a resolucion
  | none => decide (finDeLaPrueba < resolucion) && enPlazo 90 finDeLaPrueba resolucion

/-- La resolución del día 91 llega tarde. La ley no dice qué efecto tiene ese retraso: el silencio
que autoriza es solo el de las concentraciones (Art. 23). -/
example : resueltaATiempo 100 none 190 = true ∧ resueltaATiempo 100 none 191 = false ∧
    resueltaATiempo 100 (some 110) 200 = true := by decide

/-- Sin audiencia no se resuelve el último día de la prueba, porque el término no ha concluido. Con
audiencia se puede resolver al terminarla. -/
example : resueltaATiempo 100 none 100 = false ∧ resueltaATiempo 100 none 101 = true ∧
    resueltaATiempo 100 (some 110) 110 = true := by decide

/-! ## Art. 62: medidas preventivas -/

/-- Contenido de una medida preventiva. -/
inductive MedidaPreventiva where
  | ceseDeLaConducta
  | condiciones
  | suspensionDeActosJuridicos
  | comportamientosPositivos
  | privacionDeLaLibertad
  | prohibicionDeSalidaDelPais
  | arraigo
  | otra
  deriving DecidableEq, Repr

/-- Art. 62: "Las medidas preventivas no podrán consistir en la privación de la libertad, la
prohibición de salida del país o el arraigo. Las medidas preventivas deberán ajustarse a la
intensidad, proporcionalidad y necesidades del daño que se pretenda evitar." -/
def medidaPreventivaAdmisible (m : MedidaPreventiva) (proporcional : Bool) : Bool :=
  proporcional && match m with
    | .privacionDeLaLibertad | .prohibicionDeSalidaDelPais | .arraigo => false
    | _ => true

/-- Art. 62: "Cuando la medida preventiva se adopte antes del inicio del procedimiento de
investigación, dicha medida caducará si no se inicia el referido procedimiento en un plazo de 15
días contados a partir de la fecha de su notificación." -/
def medidaCaducada (adoptadaAntesDelInicio : Bool) (notificacion : Nat) (inicio : Option Nat)
    (hoy : Nat) : Bool :=
  let empezoATiempo := match inicio with
    | none => false
    | some dia => decide (dia ≤ notificacion + 15)
  adoptadaAntesDelInicio && !empezoATiempo && decide (notificacion + 15 < hoy)

/-- La medida del día 0 vive hasta el 15; desde el 16 caduca si la investigación no empezó, aunque
empiece después. -/
example : medidaCaducada true 0 none 15 = false ∧ medidaCaducada true 0 none 16 = true ∧
    medidaCaducada true 0 (some 20) 21 = true ∧ medidaCaducada true 0 (some 15) 40 = false := by
  decide

/-- Art. 62: "En caso de desacato, podrá ordenar la clausura de los establecimientos en los que se
lleve a cabo la actividad objeto de la investigación hasta por noventa días." -/
def clausuraAdmisible (hayDesacato : Bool) (dias : Nat) : Bool := hayDesacato && decide (dias ≤ 90)

end LeyesEcuador.PoderDeMercado
