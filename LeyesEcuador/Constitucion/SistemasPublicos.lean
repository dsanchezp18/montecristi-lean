import LeyesEcuador.Basico

/-!
# Justicia, control de recursos públicos y sistemas nacionales (Constitución, Arts. 168, 211, 229, 360, 384 y 386)

Autor: Daniel Sánchez

Quién puede administrar justicia ordinaria y cuándo un juicio es público, a quién controla la
Contraloría, qué régimen laboral tiene quien trabaja en el sector público, y quién integra la red
pública de salud y los sistemas de comunicación y de ciencia. El sistema de cultura (Art. 378) está
en `Cultura.lean`.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 168: administración de justicia -/

/-- De qué función del Estado es una autoridad. -/
inductive OrigenDeLaAutoridad where
  | judicial
  | otraFuncion
  deriving Repr, DecidableEq

/-- Art. 168, numeral 3: "ninguna autoridad de las demás funciones del Estado podrá desempeñar
funciones de administración de justicia ordinaria, sin perjuicio de las potestades jurisdiccionales
reconocidas por la Constitución". La justicia ordinaria es solo de la Función Judicial; otra
potestad jurisdiccional exige que la Constitución la reconozca. -/
def puedeAdministrarJusticia (f : OrigenDeLaAutoridad)
    (esJusticiaOrdinaria reconocidaPorLaConstitucion : Bool) : Bool :=
  match f with
  | .judicial => esJusticiaOrdinaria || reconocidaPorLaConstitucion
  | .otraFuncion => !esJusticiaOrdinaria && reconocidaPorLaConstitucion

/-- La unidad jurisdiccional: ninguna otra función administra justicia ordinaria. -/
theorem justicia_ordinaria_solo_judicial (f : OrigenDeLaAutoridad) (r : Bool) :
    puedeAdministrarJusticia f true r = true ↔ f = .judicial := by
  cases f <;> simp [puedeAdministrarJusticia]

/-- Una potestad jurisdiccional que solo da la ley no basta para otra función. -/
theorem otra_funcion_necesita_la_constitucion :
    puedeAdministrarJusticia .otraFuncion false false = false := rfl

/-- Art. 168, numeral 5: "En todas sus etapas, los juicios y sus decisiones serán públicos, salvo
los casos expresamente señalados en la ley." -/
def juicioEsPublico (excepcionExpresaEnLaLey : Bool) : Bool := !excepcionExpresaEnLaLey

/-- Sin una excepción legal expresa, el juez no puede cerrar la audiencia. -/
theorem sin_ley_el_juicio_es_publico : juicioEsPublico false = true := rfl

/-! ## Art. 211: Contraloría General del Estado -/

/-- Quién maneja los recursos. -/
inductive ManejaRecursos where
  | institucionDelEstado
  | personaDeDerechoPrivado (disponeDeRecursosPublicos : Bool)
  deriving Repr, DecidableEq

/-- Art. 211: la Contraloría controla "la utilización de los recursos estatales, y la consecución
de los objetivos de las instituciones del Estado y de las personas jurídicas de derecho privado que
dispongan de recursos públicos". -/
def sujetoAContraloria : ManejaRecursos → Bool
  | .institucionDelEstado => true
  | .personaDeDerechoPrivado dispone => dispone

/-- Ser de derecho privado no libra del control: lo que cuenta es el recurso público. -/
theorem privada_con_recursos_publicos_se_controla :
    sujetoAContraloria (.personaDeDerechoPrivado true) = true := rfl

theorem privada_sin_recursos_publicos_no_se_controla :
    sujetoAContraloria (.personaDeDerechoPrivado false) = false := rfl

/-! ## Art. 229: servidores y obreros del sector público -/

/-- Qué norma rige la relación de trabajo. -/
inductive RegimenLaboral where
  | leyDelServicioPublico
  | codigoDelTrabajo
  deriving Repr, DecidableEq

/-- Art. 229: son servidores públicos quienes "en cualquier forma o a cualquier título trabajen,
presten servicios o ejerzan un cargo, función o dignidad dentro del sector público". Basta uno de
los tres vínculos. -/
def esServidorPublico (trabaja prestaServicios ejerceCargo enElSectorPublico : Bool) : Bool :=
  enElSectorPublico && (trabaja || prestaServicios || ejerceCargo)

/-- Art. 229: "Las obreras y obreros del sector público estarán sujetos al Código de Trabajo." A los
demás servidores los rige la ley que organiza el servicio público. Fuera del sector público rige el
Código del Trabajo. Si alguien es obrero entra como dato. -/
def regimenLaboral (enElSectorPublico esObrero : Bool) : RegimenLaboral :=
  if enElSectorPublico && !esObrero then .leyDelServicioPublico else .codigoDelTrabajo

/-- Un obrero tiene el mismo régimen en el sector público y en el privado. -/
theorem obrero_siempre_codigo_del_trabajo (publico : Bool) :
    regimenLaboral publico true = .codigoDelTrabajo := by
  cases publico <;> rfl

example : regimenLaboral true false = .leyDelServicioPublico := by decide

/-! ## Art. 360: red pública integral de salud -/

/-- De quién es un establecimiento de salud. -/
inductive EstablecimientoDeSalud where
  | estatal
  | seguridadSocial
  | otroProveedorDelEstado
  | privado
  deriving Repr, DecidableEq

/-- Art. 360: la red "estará conformada por el conjunto articulado de establecimientos estatales,
de la seguridad social y con otros proveedores que pertenecen al Estado". -/
def integraLaRedPublicaDeSalud : EstablecimientoDeSalud → Bool
  | .privado => false
  | _ => true

/-- La clínica privada es lo único que queda fuera de la red pública. -/
theorem solo_lo_privado_queda_fuera (e : EstablecimientoDeSalud) :
    integraLaRedPublicaDeSalud e = false ↔ e = .privado := by
  cases e <;> simp [integraLaRedPublicaDeSalud]

/-! ## Arts. 384 y 386: comunicación social y ciencia -/

/-- Art. 384: el sistema de comunicación social se conforma "por las instituciones y actores de
carácter público, las políticas y la normativa; y los actores privados, ciudadanos y comunitarios
que se integren voluntariamente a él". -/
def integraElSistemaDeComunicacion (actorPublico seIntegraVoluntariamente : Bool) : Bool :=
  actorPublico || seIntegraVoluntariamente

/-- Un medio privado no puede ser incorporado contra su voluntad. -/
theorem medio_privado_no_se_integra_a_la_fuerza :
    integraElSistemaDeComunicacion false false = false := rfl

/-- Art. 386: el sistema incorpora a instituciones públicas, universidades, empresas y personas "en
tanto realizan actividades de investigación, desarrollo tecnológico, innovación y aquellas ligadas a
los saberes ancestrales". Cuenta la actividad, no la naturaleza pública o privada. -/
def integraElSistemaDeCiencia (_esPublico investigacion desarrolloTecnologico innovacion
    saberesAncestrales : Bool) : Bool :=
  investigacion || desarrolloTecnologico || innovacion || saberesAncestrales

/-- Ser público no basta: una institución que no realiza esas actividades no integra el sistema. -/
theorem sin_actividad_no_integra (p : Bool) :
    integraElSistemaDeCiencia p false false false false = false := rfl

/-- En comunicación, el actor público integra el sistema siempre; en ciencia, solo por lo que
hace. -/
theorem comunicacion_y_ciencia_difieren :
    integraElSistemaDeComunicacion true false = true
      ∧ integraElSistemaDeCiencia true false false false false = false := ⟨rfl, rfl⟩

end LeyesEcuador.Constitucion
