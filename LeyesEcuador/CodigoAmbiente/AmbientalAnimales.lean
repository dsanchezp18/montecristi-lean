import LeyesEcuador.Basico

/-!
# Fauna urbana y prohibiciones sobre animales (Código Orgánico del Ambiente, Arts. 145, 145C, 145E, 145F y 146 a 150)

Autor: Daniel Sánchez

Las necesidades básicas que debe cubrir el tenedor, la experimentación, los actos prohibidos y
sus excepciones, los espectáculos y el control de poblaciones.
-/

namespace LeyesEcuador.CodigoAmbiente

structure Cuidados where
  alimentacionAguaRefugio : Bool
  sinAgresiones : Bool
  atencionVeterinaria : Bool
  respetaSuComportamiento : Bool
  deriving Repr, DecidableEq

/-- Art. 145: el tenedor "deberán satisfacer las siguientes necesidades básicas", que son cuatro
y se cumplen todas. -/
def cumpleNecesidadesBasicas (c : Cuidados) : Bool :=
  c.alimentacionAguaRefugio && c.sinAgresiones && c.atencionVeterinaria &&
    c.respetaSuComportamiento

theorem sin_veterinario_no_cumple (a s r : Bool) :
    cumpleNecesidadesBasicas ⟨a, s, false, r⟩ = false := by
  cases a <;> cases s <;> cases r <;> rfl

/-- Art. 145C: "Está prohibida la posesión de animales a través de métodos de caza o pesca
crueles. Se respetarán los métodos ancestrales practicados por pueblos y nacionalidades
indígenas, afroecuatorianos o montubios, en sus territorios." -/
def posesionPorCazaPermitida (metodoCruel ancestral enSuTerritorio : Bool) : Bool :=
  !metodoCruel || (ancestral && enSuTerritorio)

inductive Nivel where
  | inicialBasicaOBachillerato
  | superior
  deriving Repr, DecidableEq

/-- Art. 145E: "Se prohíbe la vivisección para fines didácticos." Art. 147, numeral 9: queda
prohibida "La vivisección de animales en los planteles de educación inicial, básica y
bachillerato." La primera no distingue niveles y es la que rige (I-3810). -/
def viviseccionDidacticaPermitida (_n : Nivel) : Bool := false

/-- Art. 147: "La experimentación con animales vivos en universidades, laboratorios o centros de
educación se permitirá únicamente en los casos en donde no se pueda aplicar otros procedimientos
o alternativas." Art. 145E: "La experimentación animal que implique un sufrimiento físico o
psicológico es incompatible con los derechos del animal" (I-3811). Art. 147, numerales 3 y 8: los
animales vienen "de criaderos especializados autorizados" y se prohíbe su uso "con fines
industriales y experimentales cosmetológicos". -/
def experimentacionPermitida (causaSufrimiento hayAlternativa finCosmetologico
    deCriaderoAutorizado : Bool) : Bool :=
  !causaSufrimiento && !hayAlternativa && !finCosmetologico && deCriaderoAutorizado

/-- Art. 145F: "Se prohíbe la venta de animales domésticos de compañía, perros y gatos, con fines
de reproducción para su comercialización." (I-3812). -/
def ventaDePerroOGatoPermitida (paraReproducirYComercializar : Bool) : Bool :=
  !paraReproducirYComercializar

inductive Destino where
  | consumo
  | riesgoSanitarioOAmbiental
  | eutanasiaPorProfesionalAutorizado
  | otro
  deriving Repr, DecidableEq

/-- Art. 146, numeral 1: queda prohibido "Provocar muerte a animales", salvo los destinados al
consumo, los que representen riesgo para la salud pública, animal y ambiental y la eutanasia
hecha por profesionales autorizados. `exceptuado` es el inciso final del artículo: procedimientos
científicos autorizados, tratamientos veterinarios y prácticas culturales reconocidas (I-3813). -/
def muertePermitida (d : Destino) (exceptuado : Bool) : Bool := exceptuado || d != .otro

example : muertePermitida .otro false = false ∧ muertePermitida .otro true = true := by decide

inductive Acto where
  | bestialismo
  | maltratoOAbandono
  | hacinamientoOAislamiento
  | alimentoDanino
  | peleaDeAnimales (espectaculoPublico : Bool)
  | venderPorMediosDigitalesOTiendaDeInsumos
  | reproducirBraquicefalos
  deriving Repr, DecidableEq

/-- Art. 146: "Se exceptúan los procedimientos científicos autorizados, tratamientos veterinarios
especializados, prácticas culturales reconocidas por el Estado y materiales educativos, en
cualquier formato." Las peleas en espectáculos públicos se rigen por el Art. 148 (I-3813). -/
def actoProhibido (a : Acto) (exceptuado : Bool) : Bool :=
  !exceptuado &&
    match a with
    | .peleaDeAnimales espectaculoPublico => !espectaculoPublico
    | _ => true

theorem el_abandono_esta_prohibido : actoProhibido .maltratoOAbandono false = true := rfl

inductive Espectaculo where
  | circoConAnimales
  | carreraDeCaballosODeporteEcuestre
  | otraCarrera
  | apuestasConCaballos (cumpleRegulaciones : Bool)
  | apuestasConGallos (cumpleRegulaciones : Bool)
  | otrasApuestasConAnimales
  | zoologico (finDeConservacion : Bool)
  | corridaAMuerte (cantonQueVotoEnContra : Bool)
  deriving Repr, DecidableEq

/-- Art. 147: se prohíben circos con animales, las carreras "exceptuando carreras de caballos y
deportes ecuestres", las apuestas "exceptuando las carreras de caballos y peleas de gallos que
cumplan con todas las regulaciones" y "los zoológicos que no tengan fines de conservación".
Art. 148: los municipios "prohibirán las corridas de toros cuya finalidad sea dar muerte al
animal en los cantones en los que la ciudadanía se pronunció en ese sentido en la consulta
popular del 7 de mayo de 2011". -/
def espectaculoPermitido : Espectaculo → Bool
  | .circoConAnimales | .otraCarrera | .otrasApuestasConAnimales => false
  | .carreraDeCaballosODeporteEcuestre => true
  | .apuestasConCaballos cumple | .apuestasConGallos cumple => cumple
  | .zoologico conservacion => conservacion
  | .corridaAMuerte votoEnContra => !votoEnContra

theorem el_circo_con_animales_nunca : espectaculoPermitido .circoConAnimales = false := rfl

structure ControlDePoblacion where
  educacion : Bool
  gestionDeResiduos : Bool
  adopcion : Bool
  vacunacionEsterilizacionYParasitos : Bool
  regulacionDeLaReproduccionComercial : Bool
  deriving Repr, DecidableEq

/-- Art. 149: para el control de poblaciones "se implementarán al menos las siguientes medidas",
que son cinco. -/
def controlSuficiente (c : ControlDePoblacion) : Bool :=
  c.educacion && c.gestionDeResiduos && c.adopcion && c.vacunacionEsterilizacionYParasitos &&
    c.regulacionDeLaReproduccionComercial

/-- Art. 150: "La eutanasia será considerada como el último mecanismo de control de animales". -/
def eutanasiaDeControl (quedanOtrosMecanismos : Bool) : Bool := !quedanOtrosMecanismos

end LeyesEcuador.CodigoAmbiente
