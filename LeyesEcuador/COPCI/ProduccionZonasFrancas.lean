import LeyesEcuador.Basico

/-!
# Zonas francas: actividades, operadores, usuarios y mercancías (COPCI, Arts. 34 a 50.11)

Autor: Daniel Sánchez

Cubre los Arts. 34, 37, 38, 39, 40, 42, 43, 46, 49, 50, 50.2, 50.7, 50.9, 50.10 y 50.11.
-/

namespace LeyesEcuador.COPCI

/-! ## Arts. 37, 49 y 50: actividades -/

inductive ClaseDeActividad where
  | industrialDeBienes
  | industrialDeServicios
  | comercialYLogistica
  /-- Otra que señale el CEPAI. -/
  | senaladaPorElCEPAI
  | noPrevista
  deriving Repr, DecidableEq

inductive Actividad where
  | prevista (clase : ClaseDeActividad)
  | extraccionMinera
  | hidrocarburos
  | armas
  /-- Otra que deteriore el ambiente o que el CEPAI prohíba por la letra e). -/
  | danoAmbientalOProhibidaPorElCEPAI
  deriving Repr, DecidableEq

/-- Art. 37: "Las actividades que pueden realizarse en las Zonas Francas, son las siguientes".
Art. 50: no pueden establecerse usuarios que causen deterioro ambiental, como "Extracción
minera", "Exploración o extracción de hidrocarburos" o la producción y comercio de armas, y
"Otras que pueda determinar el CEPAI". Art. 49:
los usuarios pueden hacer las actividades del Art. 37 "y las que señale el CEPAI". -/
def actividadPermitida : Actividad → Bool
  | .prevista .noPrevista => false
  | .prevista _ => true
  | _ => false

/-- Art. 37: las clases son "Industriales de bienes", "Industriales de Servicios" y "Comercial y
logística"; el CEPAI puede señalar más. -/
theorem lo_prohibido_no_entra :
    actividadPermitida .extraccionMinera = false ∧ actividadPermitida .hidrocarburos = false ∧
      actividadPermitida .armas = false ∧
      actividadPermitida .danoAmbientalOProhibidaPorElCEPAI = false := by decide

/-! ## Arts. 34, 38 a 40, 43 y 50.2: quién puede estar en la zona -/

structure Empresa where
  personaJuridica : Bool
  /-- Ecuatoriana, o extranjera domiciliada en Ecuador. -/
  constituidaODomiciliada : Bool
  objetoExclusivoZonaFranca : Bool
  instaladaSoloEnLaZona : Bool
  deriving Repr, DecidableEq

/-- Art. 38: "Se denomina usuario operador de la Zona Franca a la persona jurídica que ha sido designada mediante Acuerdo Ministerial".
Art. 38: el usuario operador es la persona jurídica "designada mediante Acuerdo Ministerial"
con permisos de operación. Art. 43: debe estar constituido en el país "o domiciliada en Ecuador en
caso de ser persona jurídica extranjera". Art. 34: instalado "exclusivamente en las áreas
declaradas Zonas Francas". Art. 50.2: con "objeto social exclusivo para la actividad económica". -/
def puedeSerOperador (e : Empresa) (acuerdoMinisterial permisos : Bool) : Bool :=
  e.personaJuridica && e.constituidaODomiciliada && e.objetoExclusivoZonaFranca
    && e.instaladaSoloEnLaZona && acuerdoMinisterial && permisos

/-- Art. 39: el usuario es una persona jurídica "calificada por el usuario operador"; "deben tener
como objeto social exclusivo solo realizar actividades que se autoricen en esta Ley". Art. 48: las
extranjeras "deberán cumplir con los requisitos y formalidades establecidos en la Ley de Compañías".
-/
def puedeSerUsuario (e : Empresa) (calificada : Bool) (a : Actividad) : Bool :=
  e.personaJuridica && e.constituidaODomiciliada && e.objetoExclusivoZonaFranca
    && e.instaladaSoloEnLaZona && calificada && actividadPermitida a

theorem persona_natural_no_es_usuario (e : Empresa) (c : Bool) (a : Actividad)
    (h : e.personaJuridica = false) : puedeSerUsuario e c a = false := by
  simp [puedeSerUsuario, h]

inductive EnLaZona where
  | usuarioOperador
  | usuario
  | servicioDeApoyo
  | entidadFinanciera
  deriving Repr, DecidableEq

/-- Art. 40: las empresas de servicios de apoyo "no gozan de ninguno de los regímenes especiales
que señala la presente Ley y su Reglamento." Art. 50.7: las entidades financieras "no podrán gozar
de ninguno de los regímenes especiales que propone esta Ley." -/
def gozaDelRegimenEspecial : EnLaZona → Bool
  | .usuarioOperador | .usuario => true
  | .servicioDeApoyo | .entidadFinanciera => false

/-! ## Arts. 42 y 46: declaratoria y plazo -/

/-- Art. 42: la declaratoria es por "Acuerdo Ministerial emitido por el Ministerio rector de la
producción, comercio exterior e inversiones, previo dictamen favorable del CEPAI". -/
def declaratoriaValida (acuerdo dictamenFavorable requisitos : Bool) : Bool :=
  acuerdo && dictamenFavorable && requisitos

/-- Art. 46: la declaratoria tiene "un periodo mínimo de 30 años". -/
def plazoDeZonaValido (anios : Nat) : Bool := decide (30 ≤ anios)

/-- Art. 46: "La autorización de los usuarios no podrá exceder el plazo establecido en la
calificación para el usuario operador". Los dos se dan como año de vencimiento. -/
def autorizacionValida (finUsuario finOperador : Nat) : Bool := decide (finUsuario ≤ finOperador)

/-- Art. 46: sin autorización vigente, "la mera operación dentro de dicha zona franca, sin
autorización vigente, no conferirá beneficio alguno al usuario." -/
def tieneBeneficios (finUsuario finOperador anio : Nat) : Bool :=
  autorizacionValida finUsuario finOperador && decide (anio ≤ finUsuario)

theorem sin_autorizacion_vigente_no_hay_beneficio (u o a : Nat) (h : u < a) :
    tieneBeneficios u o a = false := by
  have : ¬ a ≤ u := by omega
  simp [tieneBeneficios, this]

/-! ## Art. 50.9: trabajadores de los servicios de apoyo -/

/-- Art. 50.9: la contratación para servicios de apoyo debe ser "de al menos el 80% de mano de obra
ecuatoriana". Se mide en número de personas (I-3609). -/
def cumpleCuotaEcuatoriana (ecuatorianos total : Nat) : Bool :=
  decide (80 * total ≤ 100 * ecuatorianos) && decide (ecuatorianos ≤ total)

example : cumpleCuotaEcuatoriana 8 10 = true ∧ cumpleCuotaEcuatoriana 7 9 = false := by decide

/-! ## Arts. 50.10 y 50.11: mercancías -/

inductive Mercancia where
  | ordinaria
  | armas
  | explosivos
  | residuosNucleares
  | desechosToxicos
  | atentaContraSaludAmbienteOMoral
  deriving Repr, DecidableEq

/-- Art. 50.10: no entran las mercancías de importación o exportación prohibida ni "Armas",
"Explosivos", residuos nucleares, desechos tóxicos y las que atenten contra la salud o el ambiente.
Se exceptúan "las armas de dotación utilizadas por los cuerpos de seguridad", con autorización
previa; la excepción vale para toda "la prohibición de este artículo" (I-4608). Art. 50.11: entra
toda mercancía "salvo restricciones por parte del sistema normativo ecuatoriano". -/
def puedeIngresar (m : Mercancia) (prohibidaORestringida dotacionDeSeguridad autorizada : Bool) :
    Bool :=
  match m with
  | .ordinaria => !prohibidaORestringida
  | .armas => dotacionDeSeguridad && autorizada
  | _ => false

theorem armas_sin_autorizacion (p d : Bool) : puedeIngresar .armas p d false = false := by
  simp [puedeIngresar]

end LeyesEcuador.COPCI
