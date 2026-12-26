import LeyesEcuador.CodigoCivil.Parentesco
import LeyesEcuador.Ninez.ConaAdopcionTramite
import LeyesEcuador.Ninez.ConaMedidasProteccion

/-!
# Representación, acogimiento y justicia especializada (Código de la Niñez y Adolescencia, Arts. 108 a 269.1)

Autor: Daniel Sánchez

Quién representa a un hijo cuando sus progenitores tienen intereses opuestos (Art. 108), la pensión
provisional y su prelación (innumerado-tras-125-9 y siguientes), los tiempos para arrancar la
adopción (Art. 168.2), la adopción internacional (Art. 182), el orden y el fin del acogimiento
(Arts. 225 a 233), la declaración de quien fue víctima (Art. 258) y la acción judicial de protección
(Arts. 265 y 266).
-/

namespace LeyesEcuador.Ninez

/-! ## Art. 108: conflicto de intereses -/

inductive Representante where
  | ambos
  | progenitorSinConflicto
  | curadorEspecial
  deriving Repr, DecidableEq

/-- Art. 108: si hay intereses contrapuestos, "ejercerá la representación el padre o la madre que no
se encuentre en conflicto de intereses, o el curador especial que nombre el Juez si el interés los
inhabilita a ambos." Los Bool dicen si cada progenitor está en conflicto. -/
def quienRepresenta (conflictoUno conflictoDos : Bool) : Representante :=
  match conflictoUno, conflictoDos with
  | false, false => .ambos
  | true, true => .curadorEspecial
  | _, _ => .progenitorSinConflicto

/-- Hay curador especial exactamente cuando los dos están en conflicto. -/
theorem curador_solo_si_ambos (a b : Bool) : quienRepresenta a b = .curadorEspecial ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-! ## Innumerados 9, 17 y 30: la pensión -/

/-- innumerado-tras-125-9: "Con la calificación de la demanda el Juez/a fijará una pensión
provisional de acuerdo a la Tabla". Y el acuerdo de las partes en la audiencia "en ningún caso podrá
ser inferior a lo establecido en la mencionada tabla." Los dos montos tienen el mismo piso. -/
def pensionProvisionalValida (tabla pension : Nat) (demandaCalificada : Bool) : Bool :=
  demandaCalificada && decide (tabla ≤ pension)

/-- innumerado-tras-125-17: la providencia que fija la pensión y los obligados "no tiene el efecto
de cosa juzgada." Puede pedirse otra cifra cuantas veces cambien las circunstancias. -/
def puedeRevisarseLaPension (circunstanciasCambiaron : Bool) (_vecesRevisada : Nat) : Bool :=
  circunstanciasCambiaron

/-- innumerado-tras-125-30: la prestación "tiene privilegio de primera clase y se preferirá a
cualquier otra obligación." Reparto de un patrimonio que no alcanza entre la pensión y las demás
deudas: primero los alimentos. Devuelve lo que recibe cada uno. -/
def pagarPrimeroAlimentos (disponible alimentos otras : Nat) : Nat × Nat :=
  (min disponible alimentos, min (disponible - alimentos) otras)

/-- Las otras deudas cobran algo solo si los alimentos quedaron pagados por completo. -/
theorem otras_deudas_despues (d a o : Nat) (h : 0 < (pagarPrimeroAlimentos d a o).2) :
    (pagarPrimeroAlimentos d a o).1 = a := by
  simp only [pagarPrimeroAlimentos] at h ⊢
  omega

example : pagarPrimeroAlimentos 500 300 400 = (300, 200) ∧ pagarPrimeroAlimentos 200 300 400 = (200, 0) := by
  decide

/-! ## Arts. 168.2 y 182: adopción -/

/-- Art. 168.2: el juez notifica la adoptabilidad a la Unidad Técnica de Adopciones "en el plazo
máximo de diez días contados a partir de la ejecutoria de la sentencia". Son días de calendario. -/
def notificaAdoptabilidadATiempo (ejecutoria notificacion : Nat) : Bool :=
  COGEP.enPlazo 10 ejecutoria notificacion

/-- Lo que mira el Art. 182, numerales 1 a 5, en una adopción internacional. -/
structure AdopcionInternacional where
  /-- Numeral 1: tratado entre el Ecuador y el país de residencia u origen, que cumple los
  convenios. -/
  tratadoEntrePaises : Bool
  /-- Numeral 2: convenio con una entidad intermediaria acreditada. -/
  convenioConEntidad : Bool
  idoneidadGarantizada : Bool
  garantiasIgualesOMayores : Bool
  domiciliadoFuera : Bool
  /-- Si vive fuera, dice si lo hace en su país de origen. -/
  enPaisDeOrigen : Bool
  /-- Meses de residencia en el país donde vive, sea el Ecuador u otro. -/
  mesesDeResidencia : Nat
  deriving Repr

/-- Art. 182: hace falta "La existencia de un tratado o convenio internacional sobre adopción entre
el Ecuador y el país de residencia u origen" y, a falta de él, un convenio con una entidad que
intermedie. Los adoptantes son extranjeros "domiciliados fuera del territorio nacional, domiciliados
en el país por un tiempo inferior a tres años o residentes en otro país diferente al de origen por
igual período". El Art. 180 aclara ese período para quien vive en un tercer país: "una residencia
mínima de tres años". El convenio con la entidad suple al que falta con el Estado
(I-1928). Los requisitos del Art. 159 van aparte. -/
def esAdopcionInternacionalViable (a : AdopcionInternacional) : Bool :=
  (a.tratadoEntrePaises || a.convenioConEntidad) && a.idoneidadGarantizada && a.garantiasIgualesOMayores &&
    (if a.domiciliadoFuera then a.enPaisDeOrigen || decide (36 ≤ a.mesesDeResidencia)
      else decide (a.mesesDeResidencia < 36))

/-- Un extranjero que lleva tres años domiciliado en el Ecuador ya no adopta por esta vía. -/
example : esAdopcionInternacionalViable ⟨true, false, true, true, false, false, 36⟩ = false ∧
    esAdopcionInternacionalViable ⟨true, false, true, true, false, false, 35⟩ = true := by decide

/-- En un tercer país es al revés: con un año de residencia no puede y con tres sí. En su país de origen
no se mira el tiempo. -/
example : esAdopcionInternacionalViable ⟨true, false, true, true, true, false, 12⟩ = false ∧
    esAdopcionInternacionalViable ⟨true, false, true, true, true, false, 36⟩ = true ∧
    esAdopcionInternacionalViable ⟨false, true, true, true, true, true, 0⟩ = true := by decide

/-- Lo que el Art. 182 permite es una adopción internacional según el Art. 180. -/
theorem viable_es_internacional (a : AdopcionInternacional)
    (h : esAdopcionInternacionalViable a = true) :
    esAdopcionInternacional
      (if a.domiciliadoFuera then
        .enElExterior a.tratadoEntrePaises a.convenioConEntidad a.enPaisDeOrigen a.mesesDeResidencia
      else .enEcuador true a.mesesDeResidencia) = true := by
  simp only [esAdopcionInternacionalViable, Bool.and_eq_true] at h
  cases hf : a.domiciliadoFuera <;> simp_all [esAdopcionInternacional]

/-! ## Arts. 225 a 233: acogimiento -/

inductive OpcionDeAcogimiento where
  | familiaElegidaPorLosProgenitores
  | familiaDeSuCultura
  | otraFamiliaIdonea
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 225: primero "La familia a la cual ambos progenitores o el padre o la madre según quien
ejerza la patria potestad, haya entregado al niño"; después "Una familia que garantice la protección
y desarrollo integral del niño, niña o adolescente, preferentemente de su etnia, pueblo o cultura."
-/
def familiaDeAcogida (elegida idoneaDeSuCultura otraIdonea : Bool) : OpcionDeAcogimiento :=
  if elegida then .familiaElegidaPorLosProgenitores
  else if idoneaDeSuCultura then .familiaDeSuCultura
  else if otraIdonea then .otraFamiliaIdonea
  else .ninguna

/-- Art. 231: quienes acogieron a un niño, niña o adolescente "tendrán opción prioritaria para su
adopción, siempre que cumplan con los requisitos legales." Devuelve quién va primero: `true`, la
familia acogiente. -/
def prefiereALaFamiliaAcogiente (loAcogio cumpleRequisitos : Bool) : Bool := loAcogio && cumpleRequisitos

/-- Causas de los Arts. 229 y 233. -/
inductive FinDelAcogimiento where
  | reinsercionEnLaFamilia
  | adopcion
  | emancipacionLegal
  | resolucionDeLaAutoridad
  | pasoAAcogimientoFamiliar
  deriving Repr, DecidableEq

/-- Art. 229: el acogimiento familiar termina por cuatro causas, entre ellas "La emancipación legal
del acogido, por las causas previstas en los ordinales 2o. y 4o. del artículo 328 del Código Civil".
Art. 233: el institucional termina además por pasar a "Acogimiento familiar". -/
def terminaElAcogimiento (t : TipoDeAcogimiento) (c : FinDelAcogimiento) : Bool :=
  match t, c with
  | .familiar, .pasoAAcogimientoFamiliar => false
  | _, _ => true

/-- La única diferencia entre las dos listas es el paso a una familia. -/
theorem diferencia_de_las_listas (c : FinDelAcogimiento) :
    terminaElAcogimiento .familiar c ≠ terminaElAcogimiento .institucional c ↔
      c = .pasoAAcogimientoFamiliar := by
  cases c <;> decide

/-! ## Art. 239 -/

/-- Art. 239: "podrá establecer un receso de hasta tres días hábiles." -/
def recesoValido (diasHabiles : Nat) : Bool := decide (diasHabiles ≤ 3)

/-! ## Arts. 258, 262, 265 y 266: justicia especializada -/

/-- Cómo se toma la declaración a un niño, niña o adolescente ofendido por un delito. -/
structure Declaracion where
  juramentado : Bool
  acompanadoPorProgenitorOGuardador : Bool
  acompanadoPorCuradorEspecial : Bool
  reservada : Bool
  /-- Las partes interrogaron sin pasar por el juez. -/
  partesPreguntanDirectamente : Bool
  deriving Repr

/-- Art. 258: declaran "sin juramento, ante la presencia de sus progenitores o guardador." A falta
de ellos, el juez posesiona un curador especial. "La declaración deberá practicarse en forma
reservada", y el juez "podrá autorizar el interrogatorio de las partes por su intermedio." El
interrogatorio es opcional; lo que no cabe es que las partes pregunten directamente. -/
def declaracionValida (d : Declaracion) : Bool :=
  !d.juramentado && (d.acompanadoPorProgenitorOGuardador || d.acompanadoPorCuradorEspecial) && d.reservada &&
    !d.partesPreguntanDirectamente

example : declaracionValida ⟨false, true, false, true, false⟩ = true ∧
    declaracionValida ⟨false, true, false, true, true⟩ = false := by decide

/-- Nadie declara solo. -/
theorem nadie_declara_solo (j r p : Bool) : declaracionValida ⟨j, false, false, r, p⟩ = false := by
  cases j <;> rfl

inductive JuezDeAdolescentes where
  | juezDeAdolescentesInfractores
  | juezDeFamilia
  deriving Repr, DecidableEq

/-- Art. 262: "En los cantones en los que no exista juez de adolescentes infractores corresponderá
el conocimiento de las causas al juez de la Familia, mujer, niñez y adolescencia." -/
def juezDelAdolescente (hayJuezEspecializadoEnElCanton : Bool) : JuezDeAdolescentes :=
  if hayJuezEspecializadoEnElCanton then .juezDeAdolescentesInfractores else .juezDeFamilia

inductive Accionante where
  | juntaDeProteccion (derechoVioladoEnSuJurisdiccion : Bool)
  | defensoriaDelPueblo
  | persona (edad : Nat) (tieneInteres conAbogado : Bool)
  deriving Repr, DecidableEq

/-- Art. 265: pueden proponer la acción "Las Juntas de Protección de Derechos, en casos de amenazas
o violaciones de derechos producidos en su respectiva jurisdicción", la Defensoría del Pueblo y
"Cualquier persona mayor de quince años que tenga interés en ello." Y: "Para la acción del literal
c), se requerirá el patrocinio de abogado." Desde los quince cumplidos (I-1901). -/
def puedeProponerAccionDeProteccion : Accionante → Bool
  | .juntaDeProteccion enSuJurisdiccion => enSuJurisdiccion
  | .defensoriaDelPueblo => true
  | .persona edad interes abogado => decide (15 ≤ edad) && interes && abogado

/-- Una adolescente de quince años puede demandar por los derechos colectivos de la niñez, con
abogado. -/
example : puedeProponerAccionDeProteccion (.persona 15 true true) = true ∧
    puedeProponerAccionDeProteccion (.persona 14 true true) = false ∧
    puedeProponerAccionDeProteccion (.persona 30 true false) = false := by decide

/-- Art. 266: conoce el juez "de la jurisdicción en que se ha producido la violación del derecho, en
el domicilio del demandado o en el del accionante, a elección de este último." Los cantones van
numerados. -/
def juezCompetenteEnLaAccion (elegido dondeOcurrio domicilioDemandado domicilioAccionante : Nat) : Bool :=
  elegido == dondeOcurrio || elegido == domicilioDemandado || elegido == domicilioAccionante

/-! ## Art. 269.1: citación policial -/

/-- Art. 269.1: la policía cita a "parientes hasta el tercer grado de consanguinidad de la niña,
niño o adolescente que tiene una medida judicial de protección". Si después sigue un juicio de
privación de la patria potestad derivado de esa medida, no hace falta otra citación. -/
def debeCitarsePorLaPolicia (p : CodigoCivil.Consanguinidad) (hayMedidaJudicial : Bool) : Bool :=
  hayMedidaJudicial && decide (p.grado ≤ 3)

/-- Los tíos se citan; los primos hermanos, no. -/
example : debeCitarsePorLaPolicia CodigoCivil.tioYSobrino true = true ∧
    debeCitarsePorLaPolicia CodigoCivil.primosHermanos true = false := by decide

end LeyesEcuador.Ninez
