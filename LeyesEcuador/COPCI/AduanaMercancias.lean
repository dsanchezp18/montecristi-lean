import LeyesEcuador.COGEP.Terminos

/-!
# Subasta, adjudicación gratuita y destrucción (COPCI, Arts. 202 a 204.1)

Autor: Daniel Sánchez

Cuándo cabe subastar, quién no puede participar, a quién se adjudica cada mercancía, qué se
destruye y el procedimiento de excepción para lo que lleva más de un año en custodia.
-/

namespace LeyesEcuador.COPCI

open COGEP (Calendario enTermino semanaHabil)

/-! ## Art. 202: subasta pública -/

/-- Art. 202: la subasta "procederá únicamente bajo última instancia, siempre que resulte más
beneficiosa para el Estado y, no se vulneren los derechos de propiedad intelectual; previo
informe técnico y económico". -/
def cabeSubasta (ultimaInstancia masBeneficiosa vulneraPropiedadIntelectual informe : Bool) :
    Bool :=
  ultimaInstancia && masBeneficiosa && !vulneraPropiedadIntelectual && informe

inductive Condicion where
  | infractorAduaneroODePropiedadIntelectual
  | servidorAduanero
  | servidorJudicialPenalOFiscalDelRamo
  | fuerzaPublica
  | ninguna
  deriving Repr, DecidableEq

inductive Vinculo where
  | elMismo
  | conyugeOConviviente
  | consanguinidad (grado : Nat)
  | afinidad (grado : Nat)
  | interpuestaPersona
  | ajeno
  deriving Repr, DecidableEq

/-- Art. 202: la inhabilidad alcanza a cónyuges, convivientes y "parientes comprendidos hasta el
cuarto grado de consanguinidad y segundo de afinidad o por interpuesta persona". -/
def vinculoAlcanzado : Vinculo → Bool
  | .elMismo | .conyugeOConviviente | .interpuestaPersona => true
  | .consanguinidad g => decide (g ≤ 4)
  | .afinidad g => decide (g ≤ 2)
  | .ajeno => false

/-- Art. 202: no participan los autores y cómplices de infracciones, los servidores aduaneros, los
servidores judiciales en materia penal, los fiscales de delitos aduaneros o de propiedad intelectual
y la fuerza pública, ni sus allegados. Para los tres
últimos grupos el texto limita la prohibición a bienes objeto de delitos o infracciones
(I-3711). -/
def puedeParticipar (c : Condicion) (v : Vinculo) (bienDeInfraccion : Bool) : Bool :=
  match c with
  | .ninguna => true
  | .infractorAduaneroODePropiedadIntelectual => !vinculoAlcanzado v
  | _ => !(bienDeInfraccion && vinculoAlcanzado v)

theorem primo_hermano_de_infractor_no_participa (b : Bool) :
    puedeParticipar .infractorAduaneroODePropiedadIntelectual (.consanguinidad 4) b = false := by
  rfl

theorem cunado_si_tercer_grado : puedeParticipar .servidorAduanero (.afinidad 3) true = true := by
  decide

/-! ## Art. 203: adjudicación gratuita -/

inductive Bien where
  | alimentosPrendasOCalzado
  | medicamentosOEquipoMedico
  | agropecuarioOVeterinario
  | materialEducativo
  | transporteTerrestre
  | combustible
  | otro
  deriving Repr, DecidableEq

inductive Beneficiario where
  | inclusionEconomicaYSocial
  | salud
  | agricultura
  | educacion
  | transporteYObrasPublicas
  | represionDelDelitoOFuerzaPublica
  | porElOrdenGeneral
  deriving Repr, DecidableEq

/-- Art. 203, letras b) a g): destino de la adjudicación directa: "Todos los alimentos de consumo
humano así como prendas de vestir y calzado, al Ministerio de Inclusión Económica y Social",
medicamentos al de Salud, lo agropecuario al de Agricultura, lo educativo al de Educación, los
medios de transporte al de Transporte y los combustibles a las entidades de represión del delito
aduanero o la fuerza pública. Devuelve el primer beneficiario que nombra cada letra; las
letras b) y f) admiten otros. -/
def destinoDirecto : Bien → Beneficiario
  | .alimentosPrendasOCalzado => .inclusionEconomicaYSocial
  | .medicamentosOEquipoMedico => .salud
  | .agropecuarioOVeterinario => .agricultura
  | .materialEducativo => .educacion
  | .transporteTerrestre => .transporteYObrasPublicas
  | .combustible => .represionDelDelitoOFuerzaPublica
  | .otro => .porElOrdenGeneral

inductive Receptor where
  | institucionPublica
  | socialSinFinesDeLucro
  | privado
  deriving Repr, DecidableEq

/-- Art. 203: se prioriza al sector público; "Las mercancías de prohibida importación solo podrán
donarse a instituciones públicas, siempre que sirvan específicamente para las actividades
institucionales, o deberán destruirse." Las demás pueden ir además a instituciones sin fines de
lucro "que las requieran para el cumplimiento de sus fines". Lo perjudicial para la salud se
destruye "sin excepción alguna". -/
def puedeAdjudicarse (r : Receptor) (prohibida sirveALaInstitucion perjudicial : Bool) : Bool :=
  !perjudicial &&
    match r with
    | .institucionPublica => !prohibida || sirveALaInstitucion
    | .socialSinFinesDeLucro => !prohibida && sirveALaInstitucion
    | .privado => false

theorem perjudicial_no_se_adjudica (r : Receptor) (p s : Bool) :
    puedeAdjudicarse r p s true = false := by
  simp [puedeAdjudicarse]

/-! ## Art. 204: destrucción -/

inductive Clase where
  | caducada
  | noAptaOSinAutorizacionSanitaria
  | nocivaParaSaludOAmbiente
  | contraMoralOrdenOSoberania
  | bebidasAlcoholicasOCigarrillos
  | porNormaExpresa
  | armasMunicionesOUniformes
  | otra
  deriving Repr, DecidableEq

inductive Disposicion where
  | destruir
  | entregarAAutoridadMilitar
  | otroTramite
  deriving Repr, DecidableEq

/-- Art. 204: se destruyen las mercancías caducadas, no aptas, nocivas, contrarias a la moral o la
soberanía, "Bebidas alcohólicas y cigarrillos" y las que diga norma expresa; las armas y
uniformes en abandono o decomiso "serán puestas a disposición de la autoridad militar
competente". -/
def disposicion : Clase → Disposicion
  | .armasMunicionesOUniformes => .entregarAAutoridadMilitar
  | .otra => .otroTramite
  | _ => .destruir

/-- Art. 204: la destrucción se dispone "dentro de los (30) treinta días siguientes al
decomiso". -/
def destruccionOportuna (diasDesdeElDecomiso : Nat) : Bool := decide (diasDesdeElDecomiso ≤ 30)

/-! ## Art. 204.1: excepción para lo almacenado más de un año -/

/-- Art. 204.1: entran los bienes "almacenados por más de un año bajo custodia de la
administración aduanera", tras inventario, avalúo y "tres publicaciones en días distintos". El año
se cuenta como 365 días (I-4620). -/
def listoParaElTermino (diasEnCustodia : Nat) (publicaciones : List Nat) : Bool :=
  decide (365 < diasEnCustodia) && decide (publicaciones.length = 3) && decide publicaciones.Nodup

structure Resultado where
  acreditaDerechos : Bool
  procesoPenal : Bool
  sinValorComercial : Bool
  ropaDeProhibidaImportacion : Bool
  deriving Repr, DecidableEq

inductive Salida where
  | enTermino
  | tramiteDelReclamante
  | destruccion
  | adjudicacionAPoliticaSocial
  | adjudicacionOSubastaConDepositoEnAduana
  | adjudicacionOSubasta
  deriving Repr, DecidableEq

/-- Art. 204.1: corre "el término de quince (15) días contados desde la fecha de la última
publicación". Sin reclamante, las mercancías "serán adjudicadas o subastadas"; si hay proceso
penal, el valor se deposita a nombre de la aduana hasta el fin del juicio; sin valor comercial,
se destruyen; la ropa de prohibida importación pasa a la política social. El orden entre estas
reglas es del modelo (I-3712). -/
def salida (cal : Calendario) (ultimaPublicacion hoy : Nat) (r : Resultado) : Salida :=
  if enTermino cal 15 ultimaPublicacion hoy then .enTermino
  else if r.acreditaDerechos then .tramiteDelReclamante
  else if r.sinValorComercial then .destruccion
  else if r.ropaDeProhibidaImportacion then .adjudicacionAPoliticaSocial
  else if r.procesoPenal then .adjudicacionOSubastaConDepositoEnAduana
  else .adjudicacionOSubasta

/-- Publicación un lunes: el día 21 todavía corre el término y el 22 ya no. -/
example : salida (semanaHabil []) 0 21 ⟨false, false, false, false⟩ = .enTermino ∧
    salida (semanaHabil []) 0 22 ⟨false, false, false, false⟩ = .adjudicacionOSubasta := by decide

/-- Art. 204.1: si el juez manda devolver, se entrega el valor de la subasta o adjudicación "sin
intereses"; si dispone el decomiso, va a la Cuenta Única del Tesoro. Lo que recibe el
dueño. -/
def devolucionAlDueno (ordenDeDevolver : Bool) (valorSubasta : Centavos) : Centavos :=
  if ordenDeDevolver then valorSubasta else 0

end LeyesEcuador.COPCI
