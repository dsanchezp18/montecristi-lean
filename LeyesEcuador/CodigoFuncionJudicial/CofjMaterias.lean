import LeyesEcuador.CodigoFuncionJudicial.CofjCorteNacional

/-!
# Qué juez conoce cada asunto (Código Orgánico de la Función Judicial, Arts. 159, 160, 161, 217, 219, 221, 222, 225, 228, 229, 230, 230.1, 230.2, 231, 234, 238, 240, 243, 244, 245 y 246)

Autor: Daniel Sánchez

Un catálogo de asuntos frecuentes con el órgano que los conoce en primera instancia, y las reglas de
reemplazo cuando en el lugar no hay un juez especializado.

La Ley de Solidaridad Nacional quiso dar a los jueces especializados del Art. 230.1 los delitos del
conflicto armado interno. La sentencia 51-25-IN/25 anuló esa ley entera, con efecto retroactivo. En la copia
consolidada el título del artículo conserva la frase y el texto ya no.
-/

namespace LeyesEcuador.CodigoFuncionJudicial

/-! ## Primera instancia por materia -/

/-- Órganos de primera instancia. -/
inductive JuezDeMateria where
  | contenciosoAdministrativo
  | contenciosoTributario
  | tribunalDeGarantiasPenales
  | garantiasPenales
  | adolescentesInfractores
  | transito
  | garantiasPenitenciarias
  | contravenciones
  | familia
  | trabajo
  | civil
  | inquilinato
  deriving Repr, DecidableEq

/-- Asuntos de quien acude a la justicia. -/
inductive AsuntoJudicial where
  | actoAdministrativoNoTributario
  | contratoConElEstado
  | errorJudicial
  | sancionDelConsejoDeLaJudicatura
  | propiedadIntelectual
  | coactivaNoTributaria
  | determinacionTributaria
  | pagoIndebidoDeTributos
  | delitoDeAccionPublicaEnJuicio
  | procedimientoDirecto
  | accionPenalPrivada
  | delitoDeAdolescente
  | infraccionDeTransito
  | regimenSemiabierto
  | contravencionPenal
  | defensaDelConsumidor
  | divorcioOAlimentos
  | herencia
  | unionDeHecho
  | conflictoIndividualDeTrabajo
  | deudaCivilOMercantil
  | juicioColusorio
  | arrendamientoUrbano
  | propiedadHorizontal
  deriving Repr, DecidableEq

/-- Art. 217: lo contencioso administrativo conoce los "actos o hechos administrativos" no tributarios, los "contratos suscritos por los
particulares con las instituciones del Estado", la "Ley de Propiedad Intelectual", las "resoluciones expedidas por el Consejo de la
Judicatura", los "daños y perjuicios causados por error judicial" y las "excepciones a la coactiva en materia no tributaria". -/
def juezDeLoAdministrativo : List AsuntoJudicial :=
  [.actoAdministrativoNoTributario, .contratoConElEstado, .errorJudicial, .sancionDelConsejoDeLaJudicatura,
    .propiedadIntelectual, .coactivaNoTributaria]

/-- Art. 219: lo contencioso tributario conoce la impugnación de "todo acto administrativo de determinación tributaria" y las "acciones directas
del pago indebido". -/
def juezDeLoTributario : List AsuntoJudicial := [.determinacionTributaria, .pagoIndebidoDeTributos]

/-- Primera instancia. Art. 221: el tribunal penal lleva la "etapa de juicio" de la acción pública, "exceptuándose los casos de fuero y aquellos que
deban tramitarse por el procedimiento directo". Art. 225: los de garantías penales, los "procedimientos de ejercicio privado de la acción
penal" y los "procedimientos abreviados y directos". Art. 228: "todos los asuntos relativos a adolescentes infractores". Art. 229: los
"procesos por infracciones de tránsito". Art. 230: el "otorgamiento de los regímenes semiabierto y abierto". Art. 231: las "contravenciones
tipificadas en el Código Orgánico Integral Penal" y las infracciones a la "Ley Orgánica de Defensa al Consumidor". Art. 234: familia, "desde el
título del Matrimonio hasta la correspondiente a la Remoción de Tutores y Curadores", el "libro tercero de dicho Código" y "las uniones de
hecho". Art. 238: "los conflictos individuales provenientes de relaciones de trabajo". Art. 240: lo civil, "todos los asuntos de materia
patrimonial y mercantil" y los "juicios colusorios". Art. 243: los "actos preprocesales derivados de relaciones del arrendamiento" y la
"relación de vecindad exclusivamente en inmuebles sometidos al régimen de la propiedad horizontal". Para lo contencioso, ver los Arts. 217 y 219. -/
def primeraInstancia : AsuntoJudicial → JuezDeMateria
  | .actoAdministrativoNoTributario | .contratoConElEstado | .errorJudicial | .sancionDelConsejoDeLaJudicatura
  | .propiedadIntelectual | .coactivaNoTributaria => .contenciosoAdministrativo
  | .determinacionTributaria | .pagoIndebidoDeTributos => .contenciosoTributario
  | .delitoDeAccionPublicaEnJuicio => .tribunalDeGarantiasPenales
  | .procedimientoDirecto | .accionPenalPrivada => .garantiasPenales
  | .delitoDeAdolescente => .adolescentesInfractores
  | .infraccionDeTransito => .transito
  | .regimenSemiabierto => .garantiasPenitenciarias
  | .contravencionPenal | .defensaDelConsumidor => .contravenciones
  | .divorcioOAlimentos | .herencia | .unionDeHecho => .familia
  | .conflictoIndividualDeTrabajo => .trabajo
  | .deudaCivilOMercantil | .juicioColusorio => .civil
  | .arrendamientoUrbano | .propiedadHorizontal => .inquilinato

/-- Las dos listas de lo contencioso coinciden con el catálogo. -/
theorem contencioso_en_el_catalogo :
    (∀ a ∈ juezDeLoAdministrativo, primeraInstancia a = .contenciosoAdministrativo) ∧
      ∀ a ∈ juezDeLoTributario, primeraInstancia a = .contenciosoTributario := by decide

/-- Una herencia no la reparte el juez civil sino el de familia, porque las sucesiones están en el libro tercero del
Código Civil. La casación va también a la sala de familia. -/
theorem herencia_es_de_familia :
    primeraInstancia .herencia = .familia ∧ salaCompetente .familiaOSucesiones = .familia := by decide

/-! ## Cuando no hay juez especializado -/

/-- Art. 230: donde "no existan jueces de garantías penitenciarias, la competencia será de cualquier juez." Art. 234, numeral 4: el de familia conoce lo
de adolescentes infractores "en los cantones en los que no exista juez o jueza de adolescentes infractores." Art. 245: los multicompetentes,
"dentro de la circunscripción territorial que el Consejo de la Judicatura determine conocerán de todas las materias." Devuelve quién reemplaza al especializado que falta, si el Código lo dice. -/
def reemplazoSiFalta : JuezDeMateria → Option (List JuezDeMateria)
  | .adolescentesInfractores => some [.familia]
  | .garantiasPenitenciarias =>
    some [.tribunalDeGarantiasPenales, .garantiasPenales, .adolescentesInfractores, .transito, .contravenciones, .familia,
      .trabajo, .civil, .inquilinato]
  | _ => none

/-- Una persona presa puede acudir a un juez civil o laboral si en el lugar no hay juez penitenciario. -/
example : (reemplazoSiFalta .garantiasPenitenciarias).map (·.contains .trabajo) = some true := by decide

/-- Art. 244: el Consejo "podrá crear juzgados únicos o multicompetentes, preferentemente en cantones o parroquias rurales apartados." Art. 161: si no hay
juez en la sección, las personas "deben someterse a las juezas o los jueces de la sección más inmediata". Antes de eso se
busca, entre los `otrosJueces` del lugar, a quien el Código pone como reemplazo (Arts. 230 y 234). -/
def quienConoce (a : AsuntoJudicial) (hayEspecializado hayMulticompetente : Bool) (otrosJueces : List JuezDeMateria) :
    Option JuezDeMateria :=
  if hayEspecializado || hayMulticompetente then some (primeraInstancia a)
  else (reemplazoSiFalta (primeraInstancia a)).bind (·.find? (otrosJueces.contains ·))

/-- Con un multicompetente en el cantón, la causa se queda ahí. Sin especializado, multicompetente ni reemplazo previsto en el
Código, pasa a la sección más cercana. -/
theorem multicompetente_basta (a : AsuntoJudicial) (o : List JuezDeMateria) :
    quienConoce a false true o = quienConoce a true false o ∧
      (reemplazoSiFalta (primeraInstancia a) = none → quienConoce a false false o = none) :=
  ⟨rfl, fun h => by simp [quienConoce, h]⟩

/-- Sin juez de adolescentes infractores conoce el de familia, y sin juez penitenciario, cualquiera del lugar. Un juicio
laboral no se queda con el juez civil. -/
example : quienConoce .delitoDeAdolescente false false [.civil, .familia] = some .familia ∧
    quienConoce .regimenSemiabierto false false [.civil] = some .civil ∧
    quienConoce .conflictoIndividualDeTrabajo false false [.civil] = none := by decide

/-- Art. 159: entre jueces "de igual clase de una misma sección territorial, una jueza o un juez excluye a los demás por la prevención." Art. 160: hay sorteo
"en aquellos lugares donde haya pluralidad de juzgados". -/
def hayQueSortear (jueces : Nat) : Bool := decide (2 ≤ jueces)

/-- Art. 222: en lo penal se sortea el tribunal y "por sorteo se seleccionará a la o al juez ponente de entre los jueces que integran el Tribunal". Con
tres jueces siempre hay ponente que sortear. -/
example : hayQueSortear 3 = true ∧ hayQueSortear 1 = false := by decide

/-! ## Arts. 230.1 y 230.2: corrupción y crimen organizado -/

/-- Art. 230.1: los jueces especializados tienen "jurisdicción distrital de carácter nacional, con sede en la ciudad de Quito" para los "delitos relacionados
con corrupción y crimen organizado", y el Art. 230.2 pone tribunales "En la ciudad de Quito". La sentencia 9-22-IN/22 aceptó el artículo si los delitos
de crimen organizado cumplen los parámetros del Art. 369 del COIP y los de corrupción están en su lista. -/
def vaAJuecesEspecializados (crimenOrganizadoSegunCOIP corrupcionDeLaLista : Bool) : Bool :=
  crimenOrganizadoSegunCOIP || corrupcionDeLaLista

/-- Un delito común no llega a los jueces especializados. -/
example : vaAJuecesEspecializados false false = false := rfl

/-! ## Art. 243: dos maneras de juzgar un arriendo -/

/-- Destino del inmueble arrendado. -/
inductive DestinoDelInmueble where
  | vivienda
  | viviendaConTallerOComercio
  | soloComercio
  deriving Repr, DecidableEq

/-- Art. 243: los jueces de inquilinato "aplicarán los principios de derecho social, salvo en las causas originadas en relaciones de arrendamiento,
subarrendamiento y anticresis de inmuebles urbanos que no se destinen a vivienda, vivienda-comercio o vivienda-taller, en que aplicarán los
principios del derecho civil o mercantil". -/
def aplicaDerechoSocial (urbano : Bool) (d : DestinoDelInmueble) : Bool := !(urbano && d == .soloComercio)

/-- La misma jueza protege a quien arrienda una casa y trata como iguales a las partes de un local comercial. -/
theorem casa_y_local :
    aplicaDerechoSocial true .vivienda = true ∧ aplicaDerechoSocial true .viviendaConTallerOComercio = true ∧
      aplicaDerechoSocial true .soloComercio = false := by decide

/-- Art. 246: el Consejo podrá crear "judicaturas especiales de primer nivel" para los derechos de la naturaleza, tierras, aguas, soberanía alimentaria,
consumidores y migración. Mientras no las cree, rige la regla general. -/
def judicaturaEspecialConoce (materiaDeLaLista creadaPorElConsejo : Bool) : Bool := materiaDeLaLista && creadaPorElConsejo

/-- Art. 231: los gobiernos autónomos juzgan las contravenciones a sus ordenanzas e imponen "sanciones que no impliquen privación de libertad." -/
def municipioPuedeSancionar (contravieneOrdenanza privaDeLibertad : Bool) : Bool := contravieneOrdenanza && !privaDeLibertad

end LeyesEcuador.CodigoFuncionJudicial
