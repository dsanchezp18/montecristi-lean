import LeyesEcuador.Basico

/-!
# Control de recursos públicos y sistemas nacionales (Constitución, Arts. 211, 360, 384 y 386)

Autor: Daniel Sánchez

A quién controla la Contraloría y quién integra la red pública de salud y los sistemas de
comunicación y de ciencia. El sistema de cultura (Art. 378) está en `Cultura.lean`.
-/

namespace LeyesEcuador.Constitucion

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
