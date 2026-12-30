import LeyesEcuador.Basico

/-!
# Quién ejerce cada competencia (Código Orgánico del Ambiente, Arts. 26, 27, 44 a 46, 63F y 101)

Autor: Daniel Sánchez

El reparto entre la provincia y el cantón según la zona, la acreditación para sancionar, la
administración de los subsistemas de áreas protegidas, el órgano directivo de los geoparques y
quién hace el plan de un páramo.
-/

namespace LeyesEcuador.CodigoAmbiente

inductive Area where
  | urbana
  | rural
  deriving Repr, DecidableEq

/-- Art. 26: las facultades provinciales son las "que ejercerán en las áreas rurales de su
respectiva circunscripción territorial". -/
def provinciaEjerce (provinciaTieneLaCompetencia : Bool) (a : Area) : Bool :=
  provinciaTieneLaCompetencia && a == .rural

/-- Art. 27: "Cuando el Gobierno Autónomo Descentralizado Provincial tenga la competencia, los
Gobiernos Autónomos Municipales o Metropolitanos de la misma provincia solo ejercerán estas
facultades en la zona urbana." Sin competencia provincial, el municipio las ejerce en todo el
cantón (I-3800). -/
def municipioEjerce (provinciaTieneLaCompetencia : Bool) (a : Area) : Bool :=
  !provinciaTieneLaCompetencia || a == .urbana

/-- En cada zona hay exactamente un nivel que ejerce la facultad. -/
theorem sin_superposicion_ni_vacio (p : Bool) (a : Area) :
    (provinciaEjerce p a != municipioEjerce p a) = true := by
  cases p <;> cases a <;> rfl

/-- Art. 26, numeral 6: normas para sancionar la contaminación "una vez que el Gobierno Autónomo
Descentralizado se haya acreditado ante el Sistema Único de Manejo Ambiental". Art. 27, numeral
9: la misma condición para el cantón. -/
def puedeNormarYSancionarContaminacion (acreditado : Bool) : Bool := acreditado

/-- Art. 27, numeral 17: "A los Gobiernos Autónomos Descentralizados les queda prohibido efectuar
descargas de aguas residuales en estos cuerpos de agua." Los cuerpos son ríos, lagos, lagunas,
quebradas y humedales. -/
def gadPuedeDescargarAguasResiduales (_acreditado : Bool) : Bool := false

/-- Los cuatro subsistemas del Sistema Nacional de Áreas Protegidas. -/
inductive Subsistema where
  | estatal
  | autonomoDescentralizado
  | comunitario
  | privado
  deriving Repr, DecidableEq

inductive Administrador where
  | gobiernoAutonomo
  | comunidad
  | propietarios
  deriving Repr, DecidableEq

/-- Art. 44: la administración "le corresponde al Gobierno Autónomo Descentralizado
pertinente". Art. 45: la de las actividades del plan "le corresponde a la comuna, comunidad,
pueblo o nacionalidad en el marco de dicho plan". Art. 46: "le corresponderá a sus
propietarios". Del subsistema estatal estos artículos no nombran administrador. -/
def administradorDe : Subsistema → Option Administrador
  | .estatal => none
  | .autonomoDescentralizado => some .gobiernoAutonomo
  | .comunitario => some .comunidad
  | .privado => some .propietarios

/-- Art. 63F: el órgano directivo de los geoparques tiene los miembros de las letras a) a f) y
"La persona representante del Consejo de Gobierno del Régimen Especial para la provincia de
Galápagos actuará como un integrante más, en caso de que exista el reconocimiento de geoparque
en el Ecuador Insular." -/
def integrantesDelOrganoDeGeoparques (hayGeoparqueInsular : Bool) : Nat :=
  if hayGeoparqueInsular then 7 else 6

theorem galapagos_suma_uno :
    integrantesDelOrganoDeGeoparques true = integrantesDelOrganoDeGeoparques false + 1 := rfl

inductive QuienElaboraElPlan where
  | autoridadDeAgricultura
  | autoridadAmbientalConLosGad
  deriving Repr, DecidableEq

/-- Art. 101: "Si son páramos intervenidos donde existen y se realizan actividades agrarias"
hace el instrumento la Autoridad de Agricultura, con los lineamientos ambientales; "Si son
páramos no intervenidos le corresponde a la Autoridad Ambiental Nacional en coordinación con los
Gobiernos Autónomos Descentralizados". El numeral 3 no es un tercer caso, y el páramo
intervenido sin actividad agraria, que el artículo no prevé, sigue la segunda regla (I-3801). -/
def planDelParamo (intervenidoConActividadAgraria : Bool) : QuienElaboraElPlan :=
  if intervenidoConActividadAgraria then .autoridadDeAgricultura
  else .autoridadAmbientalConLosGad

example : planDelParamo true = .autoridadDeAgricultura := by decide

end LeyesEcuador.CodigoAmbiente
