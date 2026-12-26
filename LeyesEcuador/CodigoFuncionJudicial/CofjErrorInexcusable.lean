import LeyesEcuador.CodigoFuncionJudicial.CofjDisciplina

/-!
# Dolo, manifiesta negligencia y error inexcusable (Código Orgánico de la Función Judicial, Arts. 102, 109, 109.1, 109.2, 109.3, 109.4, 113, 114, 114.1, 115, 116, 124 y 125)

Autor: Daniel Sánchez

El Consejo de la Judicatura no puede decidir por su cuenta que un juez se equivocó de forma
inexcusable. La sentencia 3-19-CN/20 (R.O. E.C. 77, 7-IX-2020) condicionó el Art. 109, numeral 7, a que
antes lo declare un juez, y la ley del 8 de diciembre de 2020 escribió ese procedimiento en los Arts.
109.1 a 109.4.

Este módulo sigue las dos etapas: quién declara, qué debe verificar, cuándo se archiva la denuncia y
qué queda para el Consejo.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Arts. 109 y 109.3: qué es cada cosa -/

/-- Conductas del Art. 109, numeral 7. -/
inductive ConductaJudicial where
  | dolo
  | manifiestaNegligencia
  | errorInexcusable
  deriving Repr, DecidableEq

/-- Lo que se sabe de una actuación judicial cuestionada. -/
structure Actuacion where
  infringeDeberJuridico : Bool
  /-- Quien actuó sabía que infringía su deber. -/
  conocimiento : Bool
  /-- No se puede ofrecer motivo o argumentación válida para disculparla. -/
  sinArgumentacionValida : Bool
  /-- Es una diferencia legítima en la interpretación o aplicación de una norma. -/
  diferenciaLegitima : Bool
  /-- Causó un daño efectivo y grave al justiciable, a terceros o a la administración de justicia. -/
  danoGrave : Bool
  /-- Causó un daño, de cualquier gravedad, a la administración de justicia. -/
  danoALaAdministracionDeJusticia : Bool
  deriving Repr, DecidableEq

/-- Art. 109: para el dolo "es suficiente que quien cometa la falta tenga conocimiento o conciencia de
que determinada conducta infringe o quebranta, de manera sustancial, su deber jurídico". No pide
daño. -/
def hayDolo (a : Actuacion) : Bool := a.infringeDeberJuridico && a.conocimiento

/-- Art. 109: en la negligencia el servidor "infringe su deber, pero sin el conocimiento del mismo por
falta de diligencia o cuidado". Es la diferencia con el dolo. La manifiesta negligencia supone además
un daño a la administración de justicia, que "se produce siempre". No pide que sea grave. -/
def hayManifiestaNegligencia (a : Actuacion) : Bool :=
  a.infringeDeberJuridico && !a.conocimiento && a.danoALaAdministracionDeJusticia

/-- Un mismo acto no puede ser doloso y negligente a la vez. -/
theorem dolo_excluye_negligencia (a : Actuacion) (h : hayDolo a = true) :
    hayManifiestaNegligencia a = false := by
  simp only [hayDolo, hayManifiestaNegligencia, Bool.and_eq_true] at *
  simp [h.2]

/-- Art. 109.3: quien declara el error inexcusable verifica tres cosas: que sea de los errores "sobre los
cuales no se puede ofrecer motivo o argumentación válida para disculparlo", que "no se trate de una
controversia derivada de diferencias legítimas, e incluso polémicas, en la interpretación o aplicación
de disposiciones jurídicas", y que "cause un daño efectivo y de gravedad al justiciable, a terceros o a
la administración de justicia." -/
def esErrorInexcusable (a : Actuacion) : Bool :=
  a.sinArgumentacionValida && !a.diferenciaLegitima && a.danoGrave

/-- Interpretar la ley de una forma polémica no es error inexcusable, por grave que sea su efecto. -/
theorem interpretacion_polemica_no_es_error (a : Actuacion) (h : a.diferenciaLegitima = true) :
    esErrorInexcusable a = false := by simp [esErrorInexcusable, h]

/-- Un error sin daño grave tampoco lo es. -/
theorem sin_dano_no_hay_error (a : Actuacion) (h : a.danoGrave = false) :
    esErrorInexcusable a = false := by simp [esErrorInexcusable, h]

/-- Un daño leve a la administración de justicia basta para la manifiesta negligencia y no para el error
inexcusable. -/
example : hayManifiestaNegligencia ⟨true, false, true, false, false, true⟩ = true ∧
    esErrorInexcusable ⟨true, false, true, false, false, true⟩ = false := by decide

/-! ## Arts. 109.1, 109.2 y 113: la declaración previa -/

/-- Art. 109.1: el procedimiento "implicará, en todos los casos, las siguientes etapas diferenciadas y
secuenciales": la declaración jurisdiccional previa y motivada, y el sumario administrativo. Art. 109.2:
"La declaración jurisdiccional previa, constituirá condición suficiente para que el Consejo de la
Judicatura inicie el sumario correspondiente." Para las demás infracciones "no requerirá de la
declaración jurisdiccional previa". -/
def puedeIniciarSumario (esElNumeral7 declaracionPreviaMotivada : Bool) : Bool :=
  !esElNumeral7 || declaracionPreviaMotivada

/-- Sin declaración de un juez, el Consejo no puede abrir sumario por estas tres conductas. -/
theorem sin_declaracion_no_hay_sumario : puedeIniciarSumario true false = false := rfl

/-- Art. 113: "El Consejo de la Judicatura no podrá iniciar de oficio la acción disciplinaria por dolo,
manifiesta negligencia o error inexcusable." Las demás se ejercen "de oficio o por denuncia." La
comunicación del juez que resuelve un recurso (Art. 109.2) no es inicio de oficio (I-2515). -/
def accionProcede (esElNumeral7 comunicacionDelJuezSuperior : Bool) (o : Origen) : Bool :=
  match o with
  | .denuncia => true
  | .deOficio => !esElNumeral7 || comunicacionDelJuezSuperior

theorem de_oficio_vedado : accionProcede true false .deOficio = false := rfl

/-- Art. 109.2: "Si la parte denunciante no adjunta la referida declaración jurisdiccional o la o el juez o
tribunal no la dictan, la denuncia será archivada. En ningún caso, la denuncia será tramitada, de manera
directa, por el Consejo de la Judicatura". El Consejo pide la declaración a un tribunal sorteado y no
opina sobre la falta. -/
def denunciaSeArchiva (esElNumeral7 adjuntaDeclaracion tribunalLaDicta : Bool) : Bool :=
  esElNumeral7 && !(adjuntaDeclaracion || tribunalLaDicta)

/-- Una denuncia que no se archiva por esta causa es justamente la que permite abrir el sumario. -/
theorem archivo_o_sumario (n a t : Bool) :
    denunciaSeArchiva n a t = !puedeIniciarSumario n (a || t) := by
  cases n <;> cases a <;> cases t <;> rfl

/-- Órganos jurisdiccionales, del menor al mayor. -/
inductive Organo where
  | unidadJudicial
  | corteProvincial
  | salaCorteNacional
  | plenoCorteNacional
  | corteConstitucional
  deriving Repr, DecidableEq

/-- Proceso donde ocurrió la conducta. -/
inductive TipoDeProceso where
  | conRecurso
  | unicaInstancia
  | garantiaJurisdiccional
  deriving Repr, DecidableEq

/-- Art. 109.2: declara quien conoce el recurso; "En procesos de única instancia, la declaración
jurisdiccional deberá realizarla la o el juez del nivel orgánicamente superior." Para jueces y conjueces
nacionales, "la declaratoria deberá realizarla el Pleno de la Corte Nacional." En garantías
jurisdiccionales la hace quien resuelve la apelación "y, en el caso de las autoridades judiciales de
última instancia, la Corte Constitucional." A fiscales y defensores se les aplica la regla del juez ante
quien actuaron. En garantías, la última instancia es la corte provincial (Art. 86.3 de la Constitución)
o la Corte Nacional si conoció en apelación (I-2516). Una corte provincial que conoció en primera
instancia, como en el hábeas corpus contra una prisión ordenada en un proceso penal, no es la última: la
apelación va a la Corte Nacional, y es ella la que declara. `resolvioLaApelacion` solo cuenta para la corte
provincial en garantías. Art. 109.2: la declaratoria "también podrá ser emitida por los jueces que conozcan
el respectivo juicio contra el Estado por inadecuada administración de justicia" (Art. 32); esa vía es
adicional y queda fuera de la función. -/
def quienDeclara (p : TipoDeProceso) (o : Organo) (resolvioLaApelacion : Bool) : Option Organo :=
  match p, o with
  | .garantiaJurisdiccional, .unidadJudicial => some .corteProvincial
  | .garantiaJurisdiccional, .corteProvincial =>
    if resolvioLaApelacion then some .corteConstitucional else some .salaCorteNacional
  | .garantiaJurisdiccional, .corteConstitucional => none
  | .garantiaJurisdiccional, _ => some .corteConstitucional
  | _, .unidadJudicial => some .corteProvincial
  | _, .corteProvincial => some .salaCorteNacional
  | _, .salaCorteNacional => some .plenoCorteNacional
  | _, _ => none

/-- Nadie se declara a sí mismo: el órgano que declara siempre es otro. -/
theorem declara_otro_organo (p : TipoDeProceso) (o d : Organo) (a : Bool)
    (h : quienDeclara p o a = some d) : d ≠ o := by
  cases p <;> cases o <;> cases a <;> simp_all [quienDeclara] <;> (subst h; decide)

/-- A una corte provincial la juzga la Corte Nacional en un proceso ordinario y la Corte Constitucional en
una acción de protección que resolvió en apelación. Si conoció un hábeas corpus en primera instancia, vuelve
a ser la Corte Nacional. -/
example : quienDeclara .conRecurso .corteProvincial true = some .salaCorteNacional ∧
    quienDeclara .garantiaJurisdiccional .corteProvincial true = some .corteConstitucional ∧
    quienDeclara .garantiaJurisdiccional .corteProvincial false = some .salaCorteNacional := ⟨rfl, rfl, rfl⟩

/-! ## Arts. 109.2, 109.4 y 114.1: qué decide el Consejo -/

/-- Lo que trae la resolución sancionadora del Consejo. -/
structure ResolucionDelConsejo where
  refiereLaDeclaracionPrevia : Bool
  analizaLaIdoneidad : Bool
  razonaLaGravedad : Bool
  respondeALaDefensa : Bool
  sancionProporcional : Bool
  deriving Repr, DecidableEq

/-- Art. 109.4: la resolución "contendrá como mínimo" la referencia a la declaración previa, "El análisis de
la idoneidad de la o el servidor judicial para el ejercicio de su cargo", las razones de la gravedad y
"Un análisis autónomo y suficientemente motivado respecto a los alegatos de defensa". La sanción
proporcional se incluye "Si es el caso, la sanción proporcional a la infracción." -/
def resolucionCompleta (r : ResolucionDelConsejo) (sanciona : Bool) : Bool :=
  r.refiereLaDeclaracionPrevia && r.analizaLaIdoneidad && r.razonaLaGravedad && r.respondeALaDefensa &&
    (!sanciona || r.sancionProporcional)

/-- Art. 109.2: aun con declaración previa, el Consejo "analizará y motivará, de forma autónoma, la
existencia de una falta disciplinaria, la gravedad de la conducta y la proporcionalidad de la sanción."
La declaración abre el sumario pero no decide la sanción. -/
def destituyePorNumeral7 (declaracionPrevia faltaDisciplinariaAutonoma destitucionProporcional : Bool)
    (r : ResolucionDelConsejo) : Bool :=
  puedeIniciarSumario true declaracionPrevia && faltaDisciplinariaAutonoma && destitucionProporcional &&
    resolucionCompleta r true

/-- La declaración del juez es necesaria y no suficiente: sin ella no hay destitución, y con ella el
Consejo todavía puede absolver. -/
theorem declaracion_necesaria_no_suficiente :
    (∀ f p r, destituyePorNumeral7 false f p r = false) ∧
      ∃ f p r, destituyePorNumeral7 true f p r = false :=
  ⟨fun _ _ _ => rfl, false, false, ⟨true, true, true, true, true⟩, rfl⟩

/-- Art. 109.4: "La resolución del Consejo de la Judicatura no afecta lo resuelto jurisdiccionalmente". La
sentencia del juez sancionado sigue en pie. -/
def sentenciaSigueVigente (vigenteAntes _sancionado : Bool) : Bool := vigenteAntes

/-- Art. 114.1: en estos sumarios, "por petición de la o el servidor judicial sumariado se realizará una
audiencia pública, en cualquier momento, hasta antes de dictar resolución". No hay audiencia de
oficio. -/
def hayAudienciaPublica (esElNumeral7 laPide yaHayResolucion : Bool) : Bool :=
  esElNumeral7 && laPide && !yaHayResolucion

/-! ## Arts. 113 a 115: la denuncia -/

/-- Lo que trae una denuncia. -/
structure Denuncia where
  nombresYFirma : Bool
  identificaAlServidor : Bool
  resumenDeHechos : Bool
  /-- Pruebas autenticadas o indicios razonables. -/
  pruebasOIndicios : Bool
  direccionParaNotificar : Bool
  /-- Trata de actos de corrupción. -/
  sobreCorrupcion : Bool
  deriving Repr, DecidableEq

/-- Art. 113: la denuncia trae "Nombres y apellidos completos de la persona que presenta la denuncia,
acompañada de su firma", quién es el denunciado, "Un resumen de los hechos denunciados y la posible
infracción cometida", pruebas o "indicios razonables que permitan presumir la comisión de la infracción
disciplinaria", y una dirección para notificaciones. Las normas infringidas se citan solo "cuando la
persona lo considere pertinente". "Si no cumplen estos requisitos, no se admitirá a trámite la
denuncia." -/
def denunciaCompleta (d : Denuncia) : Bool :=
  d.nombresYFirma && d.identificaAlServidor && d.resumenDeHechos && d.pruebasOIndicios &&
    d.direccionParaNotificar

/-- Art. 115: "No se admitirá a trámite la denuncia si los hechos materia de ella, no constituyen
infracción disciplinaria, o si ha prescrito la acción. Asimismo, no se admitirá a trámite la denuncia si
en ella se impugnan criterios de interpretación de normas jurídicas, valoración de pruebas y otros
elementos, netamente jurisdiccionales." El Art. 113 dice que el Consejo "receptará y aceptará a trámite
las denuncias sobre hechos vinculados con actos de corrupción", y se lee como un deber de recibirlas
aunque les falten requisitos de forma (I-2517). -/
def denunciaAdmitida (d : Denuncia) (esInfraccion prescrita impugnaCriterioJurisdiccional : Bool) : Bool :=
  (denunciaCompleta d || d.sobreCorrupcion) && esInfraccion && !prescrita && !impugnaCriterioJurisdiccional

/-- No se puede denunciar disciplinariamente a un juez por cómo valoró la prueba. -/
theorem criterio_judicial_no_se_denuncia (d : Denuncia) (i p : Bool) :
    denunciaAdmitida d i p true = false := by
  simp [denunciaAdmitida]

/-- Autoridades que pueden conocer el sumario. -/
inductive Denunciado where
  | juezOConjuezNacional
  | directorGeneral
  | directorRegionalOProvincial
  | directorDeComisionOUnidad
  | otro
  deriving Repr, DecidableEq

/-- Art. 114: contra jueces y conjueces nacionales, el Director General y los directores, "será el Pleno del
Consejo de la Judicatura quien tramite los sumarios e imponga las sanciones correspondientes." Los demás
los inicia el Director Provincial, y si la sanción excede su competencia "enviará el expediente del
sumario al Pleno" (Art. 117). -/
def tramitaElPleno (d : Denunciado) : Bool := d != .otro

/-- Art. 116: "se le presumirá inocente mientras no se declare, por resolución firme, su responsabilidad disciplinaria." -/
def responsableDisciplinariamente (resolucionSancionadora firme : Bool) : Bool := resolucionSancionadora && firme

/-- Una sanción que todavía se puede apelar no quita la presunción. -/
example : responsableDisciplinariamente true false = false := rfl

/-- Art. 102: el régimen disciplinario del Código cubre a todos los servidores judiciales; a las carreras "judicial administrativa, fiscal administrativa y
defensorial administrativa, además de lo previsto expresamente en este Código, se aplicarán las normas de la Ley Orgánica del Servicio
Público." Devuelve si rige el Código y si además rige la LOSEP. -/
def regimenDisciplinario (carreraAdministrativa : Bool) : Bool × Bool := (true, carreraAdministrativa)

/-! ## Arts. 124 y 125: el juez que revisa -/

/-- Art. 124: quien conoce un recurso "está obligado a revisar si las servidoras y servidores de la Función
Judicial observaron los plazos y leyes" y a comunicarlo, pero "En ningún caso los tribunales, juezas o
jueces podrán asumir atribuciones sancionadoras". -/
def juezSuperiorPuedeSancionar (_encontroViolacion : Bool) : Bool := false

/-- Art. 125: quienes "hayan violado los derechos y garantías constitucionales en la forma prevista en los
artículos 75, 76 y 77 de la Constitución" van a procedimiento administrativo "siempre que, de oficio o a
petición de parte, así lo declare el tribunal que haya conocido de la causa vía recurso, o que el
perjudicado haya deducido reclamación". -/
def procedimientoPorViolarGarantias (violoGarantias declaradoPorTribunal reclamoDelPerjudicado : Bool) :
    Bool :=
  violoGarantias && (declaradoPorTribunal || reclamoDelPerjudicado)

/-- Aquí basta el reclamo del perjudicado; por error inexcusable no basta. -/
theorem reclamo_basta_en_uno_y_no_en_otro :
    procedimientoPorViolarGarantias true false true = true ∧ puedeIniciarSumario true false = false :=
  ⟨rfl, rfl⟩

end LeyesEcuador.CodigoFuncionJudicial
