import LeyesEcuador.Basico
import LeyesEcuador.COOTAD.CootadOrganizacion

/-!
# Sectores, competencias y su control (COOTAD, Arts. 107 a 162)

Autor: Daniel Sánchez

Qué sectores se pueden descentralizar, cuándo una competencia es adicional o
residual, qué gobierno responde por el tránsito, el riego y las licencias
ambientales, y qué pasa cuando una autoridad incumple los plazos o termina una
intervención.
-/

namespace LeyesEcuador.COOTAD

/-! ## Art. 107: recursos que acompañan a una competencia -/

/-- Art. 107: la transferencia va acompañada de "los talentos humanos y recursos
financieros, materiales y tecnológicos correspondientes, los cuales, en ningún
caso, podrán ser inferiores a los que destina el gobierno central para el
ejercicio de dichas competencias." Cada par es lo que se transfiere y lo que el
gobierno central destinaba, por clase de recurso. -/
def recursosTransferidosSuficientes (porClase : List (Nat × Nat)) : Bool :=
  porClase.all (fun r => r.2 ≤ r.1)

/-- Dar más dinero no compensa transferir menos personal. -/
example : recursosTransferidosSuficientes [(10, 12), (usd 9000, usd 5000)] = false := by decide
example : recursosTransferidosSuficientes [(12, 12), (usd 5000, usd 5000)] = true := by decide

/-! ## Arts. 109 a 112: sectores -/

/-- Art. 109: los sectores "Se clasifican en sectores privativos, estratégicos y
comunes." -/
inductive ClaseDeSector where
  | privativo
  | estrategico
  | comun
  deriving Repr, DecidableEq

/-- Art. 110: "Son sectores privativos la defensa nacional, protección interna y
orden público las relaciones internacionales; las políticas económica,
tributaria, aduanera, arancelaria, fiscal y monetaria; de comercio exterior: y de
endeudamiento externo." Art. 111: "Son sectores estratégicos la generación de
energía en todas sus formas: las telecomunicaciones; los recursos naturales no
renovables; el transporte y la refinación de hidrocarburos: la biodiversidad y el
patrimonio genético; el espectro radioeléctrico; el agua; y los demás que
determine la Ley." -/
inductive Sector where
  | defensaNacional
  | proteccionInternaYOrdenPublico
  | relacionesInternacionales
  | politicasEconomicaTributariaYMonetaria
  | comercioExterior
  | endeudamientoExterno
  | generacionDeEnergia
  | telecomunicaciones
  | recursosNaturalesNoRenovables
  | transporteYRefinacionDeHidrocarburos
  | biodiversidadYPatrimonioGenetico
  | espectroRadioelectrico
  | agua
  | otroEstrategicoSegunLey
  | cualquierOtro
  deriving Repr, DecidableEq

/-- Art. 112: los sectores comunes "Son todos los demás sectores de
responsabilidad del Estado". -/
def claseDeSector : Sector → ClaseDeSector
  | .defensaNacional | .proteccionInternaYOrdenPublico | .relacionesInternacionales
  | .politicasEconomicaTributariaYMonetaria | .comercioExterior | .endeudamientoExterno =>
    .privativo
  | .generacionDeEnergia | .telecomunicaciones | .recursosNaturalesNoRenovables
  | .transporteYRefinacionDeHidrocarburos | .biodiversidadYPatrimonioGenetico
  | .espectroRadioelectrico | .agua | .otroEstrategicoSegunLey => .estrategico
  | .cualquierOtro => .comun

/-- Art. 110: en los sectores privativos "todas las competencias y facultades
corresponden exclusivamente al gobierno central, y no son descentralizables."
Art. 111: en los estratégicos "El ejercicio de las restantes facultades y
competencias podrá ser concurrente en los distintos niveles de gobierno". Si un
GAD puede ejercer alguna competencia en el sector. -/
def admiteGestionDeLosGAD (s : Sector) : Bool := decide (claseDeSector s ≠ .privativo)

/-- Art. 111: "La facultad de rectoría y la definición del modelo de gestión de
cada sector estratégico corresponden de manera exclusiva al gobierno central."
En los privativos el Art. 110 le da todas las facultades. -/
def rectoriaSoloDelGobiernoCentral (s : Sector) : Bool := decide (claseDeSector s ≠ .comun)

example : admiteGestionDeLosGAD .defensaNacional = false := by decide
example : admiteGestionDeLosGAD .agua = true := by decide
example : rectoriaSoloDelGobiernoCentral .agua = true := by decide

/-- Donde los GAD no entran, la rectoría es solo del gobierno central. -/
theorem sin_gestion_no_hay_rectoria_local (s : Sector) (h : admiteGestionDeLosGAD s = false) :
    rectoriaSoloDelGobiernoCentral s = true := by
  cases s <;> simp_all [admiteGestionDeLosGAD, rectoriaSoloDelGobiernoCentral, claseDeSector]

/-! ## Arts. 149 y 150: competencias adicionales y residuales -/

/-- Art. 149: "Son competencias adicionales aquellas que son parte de los
sectores o materias comunes y que al no estar asignadas expresamente por la
Constitución o este Código a los gobiernos autónomos descentralizados, serán
transferidas en forma progresiva". -/
def esCompetenciaAdicional (sector : ClaseDeSector) (asignadaALosGAD : Bool) : Bool :=
  decide (sector = .comun) && !asignadaALosGAD

/-- Art. 150: "Son competencias residuales aquellas que no están asignadas en la
Constitución o en la ley a favor de los gobiernos autónomos descentralizados, y
que no forman parte de los sectores estratégicos, competencias privativas o
exclusivas del gobierno central." -/
def esCompetenciaResidual (sector : ClaseDeSector)
    (asignadaALosGAD exclusivaDelGobiernoCentral : Bool) : Bool :=
  !asignadaALosGAD && decide (sector ≠ .estrategico) && decide (sector ≠ .privativo)
    && !exclusivaDelGobiernoCentral

/-- Como los sectores son tres, toda competencia residual es también adicional. -/
theorem residual_es_adicional (s : ClaseDeSector) (a e : Bool)
    (h : esCompetenciaResidual s a e = true) : esCompetenciaAdicional s a = true := by
  cases s <;> cases a <;> cases e <;> simp_all [esCompetenciaResidual, esCompetenciaAdicional]

/-- Lo contrario no vale: una competencia exclusiva del gobierno central en un
sector común es adicional pero no residual. -/
example : esCompetenciaAdicional .comun false = true ∧
    esCompetenciaResidual .comun false true = false := by decide

/-! ## Art. 122: secretario ejecutivo -/

/-- Art. 122: el titular de la secretaría ejecutiva será nombrado por el Consejo
"de una terna presentada por su Presidente." Una terna tiene tres nombres,
identificados con números, y el elegido es uno de ellos. -/
def elegidoDeLaTerna (terna : List Nat) (elegido : Nat) : Bool :=
  terna.length = 3 && terna.contains elegido

example : elegidoDeLaTerna [1, 2, 3] 2 = true := by decide
example : elegidoDeLaTerna [1, 2, 3] 4 = false := by decide
example : elegidoDeLaTerna [1, 2] 1 = false := by decide

/-! ## Art. 130: tránsito y transporte -/

/-- Art. 130: "A los gobiernos autónomos descentralizados municipales les
corresponde de forma exclusiva planificar, regular y controlar el tránsito, el
transporte y la seguridad vial, dentro de su territorio cantonal." Los
regionales regulan el tránsito regional "y el cantonal, en tanto no lo asuman los
municipios." -/
def reguladorDelTransitoCantonal (elMunicipioLoAsumio : Bool) : NivelDeGobierno :=
  if elMunicipioLoAsumio then .municipal else .regional

/-! ## Art. 133: riego -/

inductive AlcanceDelRiego where
  | unaProvincia
  | variasProvincias
  | binacional
  deriving Repr, DecidableEq

inductive ResponsableDelRiego where
  | gobiernoProvincial
  | coordinacionConMancomunidad
  | gobiernoCentral
  deriving Repr, DecidableEq

/-- Art. 133: el riego "está asignada constitucionalmente a los gobiernos
autónomos descentralizados provinciales." En los sistemas de varias provincias
coordinan la autoridad del agua, el rector agropecuario y "la mancomunidad que
deberá conformarse para el efecto". "Cuando se trate de sistemas de riego
binacionales, la responsabilidad de esta competencia será del gobierno central". -/
def responsableDelRiego : AlcanceDelRiego → ResponsableDelRiego
  | .unaProvincia => .gobiernoProvincial
  | .variasProvincias => .coordinacionConMancomunidad
  | .binacional => .gobiernoCentral

inductive PrestadorDeRiego where
  | personaJuridicaEstatal
  | personaJuridicaComunitaria
  | empresaPrivada
  deriving Repr, DecidableEq

/-- Art. 133: "El servicio de riego será prestado únicamente por personas
jurídicas estatales o comunitarias". -/
def puedePrestarRiego (p : PrestadorDeRiego) : Bool := decide (p ≠ .empresaPrivada)

/-! ## Art. 136: licencias ambientales -/

inductive AutoridadAmbiental where
  | nacional
  | provincial
  | municipal
  deriving Repr, DecidableEq

/-- Art. 136: "En los cantones en los que el gobierno autónomo descentralizado
municipal no se haya calificado, esta facultad le corresponderá al gobierno
provincial." "En el caso de proyectos de carácter estratégico la emisión de la
licencia ambiental será responsabilidad de la autoridad nacional ambiental." -/
def autoridadQueLicencia (proyectoEstrategico municipioCalificado : Bool) : AutoridadAmbiental :=
  if proyectoEstrategico then .nacional
  else if municipioCalificado then .municipal
  else .provincial

/-- Art. 136: "Cuando un municipio ejecute por administración directa obras que
requieran de licencia ambiental, no podrá ejercer como entidad ambiental de
control sobre esa obra; el gobierno autónomo descentralizado provincial
correspondiente será, entonces, la entidad ambiental de control". -/
def entidadDeControlAmbiental (obraDirectaDelMunicipio proyectoEstrategico
    municipioCalificado : Bool) : AutoridadAmbiental :=
  if obraDirectaDelMunicipio then .provincial
  else autoridadQueLicencia proyectoEstrategico municipioCalificado

/-- Un municipio nunca controla su propia obra. -/
theorem municipio_no_se_controla (e c : Bool) :
    entidadDeControlAmbiental true e c ≠ .municipal := by
  simp [entidadDeControlAmbiental]

example : autoridadQueLicencia true true = .nacional := by decide
example : autoridadQueLicencia false false = .provincial := by decide

/-! ## Art. 141: áridos y pétreos -/

/-- Art. 141: los municipios "Establecerán y recaudarán la regalía que
corresponda." Pero "deberán autorizar el acceso sin costo al aprovechamiento de
los materiales pétreos necesarios para la obra pública". -/
def regaliaPorMateriales (regalia : Nat) (paraObraPublica : Bool) : Nat :=
  if paraObraPublica then 0 else regalia

/-! ## Arts. 155 y 162: incumplimiento -/

inductive ConsecuenciaPorIncumplir where
  | destitucion
  | enjuiciamientoPolitico
  deriving Repr, DecidableEq

/-- Art. 155: quienes no cumplan sus obligaciones "dentro de los plazos
determinados en la Constitución, este Código y por el Consejo Nacional de
Competencias, serán sancionados con la destitución de sus funciones". El
incumplimiento "será motivo de enjuiciamiento político por parte de la Función
Legislativa, si se tratase de autoridades sometidas a fiscalización". Días que
tardó la autoridad y plazo que tenía. -/
def consecuenciasPorIncumplir (dias plazo : Nat) (fiscalizadaPorLaAsamblea : Bool) :
    List ConsecuenciaPorIncumplir :=
  if dias ≤ plazo then []
  else if fiscalizadaPorLaAsamblea then [.destitucion, .enjuiciamientoPolitico]
  else [.destitucion]

example : consecuenciasPorIncumplir 30 30 true = [] := by decide
example : consecuenciasPorIncumplir 31 30 false = [.destitucion] := by decide

/-- Art. 162: si la omisión es del gobierno central, el Consejo exige correctivos
y "le fijará un plazo determinado. Si esta exigencia no es atendida
oportunamente, solicitará a la autoridad nominadora la destitución inmediata de
dicho funcionario". `none` si nunca atendió la exigencia. -/
def consejoPideLaDestitucion (diasEnAtender : Option Nat) (plazoFijado : Nat) : Bool :=
  match diasEnAtender with
  | some d => decide (plazoFijado < d)
  | none => true

example : consejoPideLaDestitucion (some 15) 15 = false := by decide
example : consejoPideLaDestitucion (some 16) 15 = true := by decide

/-! ## Arts. 156 y 161: informe anual y fin de la intervención -/

/-- Si hay un registro por cada uno de `n` años seguidos desde `primero`. -/
def cumplidoCadaAnio (aniosCumplidos : List Nat) (primero n : Nat) : Bool :=
  (List.range n).all (fun k => aniosCumplidos.contains (primero + k))

/-- Art. 156: "El Consejo Nacional de Competencias presentará anualmente a la
Asamblea Nacional un informe sobre el cumplimiento del proceso de
descentralización". -/
def informesAnualesCompletos (aniosConInforme : List Nat) (primero n : Nat) : Bool :=
  cumplidoCadaAnio aniosConInforme primero n

example : informesAnualesCompletos [2024, 2025, 2026] 2024 3 = true := by decide
example : informesAnualesCompletos [2024, 2026] 2024 3 = false := by decide

/-- Art. 161: la gestión intervenida se restituye "en cualquier momento, aún
antes del vencimiento del tiempo, mediante resolución motivada o por el solo
transcurso del tiempo establecido en el cronograma, si no existe resolución que
mantenga la intervención del otro gobierno." -/
def gestionRestituida (resolucionDeRestitucion : Bool) (transcurrido cronograma : Nat)
    (resolucionQueMantiene : Bool) : Bool :=
  resolucionDeRestitucion || (decide (cronograma ≤ transcurrido) && !resolucionQueMantiene)

example : gestionRestituida true 3 12 false = true := by decide
example : gestionRestituida false 12 12 false = true := by decide
example : gestionRestituida false 12 12 true = false := by decide

end LeyesEcuador.COOTAD
