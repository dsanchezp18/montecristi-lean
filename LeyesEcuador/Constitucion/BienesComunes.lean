import LeyesEcuador.Basico

/-!
# Bienes que no se apropian y naturaleza (Constitución, Arts. 1, 12, 15, 72, 73, 74, 317, 322 y 402)

Autor: Daniel Sánchez

Qué actos prohíbe la Constitución sobre el agua y los recursos naturales no renovables, qué
conocimientos y recursos no pueden apropiarse, qué armas y sustancias están prohibidas, y la
restauración de la naturaleza. Lo que el texto no nombra queda sin respuesta (I-1804).
-/

namespace LeyesEcuador.Constitucion

/-! ## Arts. 1, 12 y 317: agua y recursos no renovables -/

/-- Los dos bienes del Estado que la Constitución protege con esas palabras. -/
inductive BienEstrategico where
  | agua
  | recursoNoRenovable
  deriving Repr, DecidableEq

/-- Actos sobre un bien del Estado. -/
inductive ActoSobreBien where
  | enajenar
  | renunciar
  | adquirirPorPrescripcion
  | embargar
  deriving Repr, DecidableEq

/-- Art. 1: los recursos naturales no renovables "pertenecen a su patrimonio inalienable,
irrenunciable e imprescriptible". Art. 317: "pertenecen al patrimonio inalienable e
imprescriptible del Estado". Art. 12: "El agua constituye patrimonio nacional estratégico de uso
público, inalienable, imprescriptible, inembargable y esencial para la vida", y el derecho al
agua "es fundamental e irrenunciable". Es verdadero cuando alguno de los tres artículos prohíbe
el acto. Falso significa que estos artículos no lo prohíben, no que esté permitido (I-1804). -/
def actoProhibidoSobreBien : BienEstrategico → ActoSobreBien → Bool
  | .recursoNoRenovable, .embargar => false
  | _, _ => true

/-- Ni el agua ni los recursos no renovables se venden ni se ganan por prescripción. -/
theorem inalienable_e_imprescriptible (b : BienEstrategico) :
    actoProhibidoSobreBien b .enajenar = true
      ∧ actoProhibidoSobreBien b .adquirirPorPrescripcion = true := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- Solo el Art. 12 dice "inembargable": la palabra falta en los Arts. 1 y 317. -/
theorem solo_el_agua_es_inembargable (b : BienEstrategico) :
    actoProhibidoSobreBien b .embargar = true ↔ b = .agua := by
  cases b <;> simp [actoProhibidoSobreBien]

/-! ## Arts. 74, 322 y 402: lo que no puede apropiarse -/

/-- Sobre qué se pide un derecho exclusivo. -/
inductive ObjetoDeApropiacion where
  | servicioAmbiental
  | conocimientoColectivo
  | recursoGenetico
  /-- Producto derivado o sintetizado; el dato dice si salió del conocimiento colectivo asociado
  a la biodiversidad nacional. -/
  | productoDerivado (delConocimientoColectivo : Bool)
  | obraOInvencionPropia
  deriving Repr, DecidableEq

/-- Art. 74: "Los servicios ambientales no serán susceptibles de apropiación". Art. 322: "Se
prohíbe toda forma de apropiación de conocimientos colectivos, en el ámbito de las ciencias,
tecnologías y saberes ancestrales. Se prohíbe también la apropiación sobre los recursos genéticos
que contienen la diversidad biológica y la agro-biodiversidad." Art. 402: "Se prohíbe el
otorgamiento de derechos, incluidos los de propiedad intelectual, sobre productos derivados o
sintetizados, obtenidos a partir del conocimiento colectivo asociado a la biodiversidad
nacional." -/
def apropiacionProhibida : ObjetoDeApropiacion → Bool
  | .servicioAmbiental | .conocimientoColectivo | .recursoGenetico => true
  | .productoDerivado delConocimientoColectivo => delConocimientoColectivo
  | .obraOInvencionPropia => false

/-- Art. 322: "Se reconoce la propiedad intelectual de acuerdo con las condiciones que señale la
ley." Cabe un derecho de propiedad intelectual si la ley lo reconoce y el objeto no está
prohibido. -/
def cabePropiedadIntelectual (cumpleLasCondicionesDeLaLey : Bool) (o : ObjetoDeApropiacion) :
    Bool :=
  cumpleLasCondicionesDeLaLey && !apropiacionProhibida o

/-- Cumplir la ley no basta: un producto obtenido del conocimiento colectivo no se patenta. -/
theorem derivado_del_conocimiento_colectivo_no_se_patenta (c : Bool) :
    cabePropiedadIntelectual c (.productoDerivado true) = false := by
  cases c <;> rfl

example : cabePropiedadIntelectual true (.productoDerivado false) = true := by decide

/-! ## Arts. 15 y 73: sustancias, armas y organismos -/

/-- Qué se quiere producir, tener, usar o introducir en el país. -/
inductive ObjetoPeligroso where
  | armaQuimica
  | armaBiologica
  | armaNuclear
  | contaminanteOrganicoPersistente (altamenteToxico : Bool)
  | agroquimico (prohibidoInternacionalmente : Bool)
  | organismoModificado (perjudicial : Bool)
  | residuoNuclear
  | desechoToxico
  deriving Repr, DecidableEq

/-- Art. 15: "Se prohíbe el desarrollo, producción, tenencia, comercialización, importación,
transporte, almacenamiento y uso de armas químicas, biológicas y nucleares, de contaminantes
orgánicos persistentes altamente tóxicos, agroquímicos internacionalmente prohibidos" y de los
"organismos genéticamente modificados perjudiciales para la salud humana o que atenten contra la
soberanía alimentaria o los ecosistemas, así como la introducción de residuos nucleares y
desechos tóxicos al territorio nacional". Las armas y los residuos se prohíben siempre; los demás,
solo con el calificativo del texto, que entra como dato (I-1805). -/
def prohibidoPorArt15 : ObjetoPeligroso → Bool
  | .contaminanteOrganicoPersistente toxico => toxico
  | .agroquimico prohibido => prohibido
  | .organismoModificado perjudicial => perjudicial
  | _ => true

/-- Ninguna de las tres clases de armas admite excepción. -/
theorem armas_siempre_prohibidas :
    prohibidoPorArt15 .armaQuimica = true ∧ prohibidoPorArt15 .armaBiologica = true
      ∧ prohibidoPorArt15 .armaNuclear = true := ⟨rfl, rfl, rfl⟩

example : prohibidoPorArt15 (.agroquimico false) = false := by decide

/-- Art. 73: el Estado aplica medidas de precaución a las actividades "que puedan conducir a la
extinción de especies, la destrucción de ecosistemas o la alteración permanente de los ciclos
naturales". Basta el riesgo de uno de los tres efectos. -/
def requiereMedidasDePrecaucion (extincion destruccionDeEcosistemas alteracionDeCiclos : Bool) :
    Bool :=
  extincion || destruccionDeEcosistemas || alteracionDeCiclos

/-- Art. 73: "Se prohíbe la introducción de organismos y material orgánico e inorgánico que puedan
alterar de manera definitiva el patrimonio genético nacional." -/
def introduccionPermitida (puedeAlterarElPatrimonioGenetico : Bool) : Bool :=
  !puedeAlterarElPatrimonioGenetico

theorem riesgo_genetico_impide_introducir : introduccionPermitida true = false := rfl

/-! ## Art. 72: restauración -/

/-- Lo que se debe tras un daño a un sistema natural. -/
structure DeudaPorDanio where
  restaurar : Bool
  indemnizar : Bool
  deriving Repr, DecidableEq

/-- Art. 72: "Esta restauración será independiente de la obligación que tienen el Estado y las
personas naturales o jurídicas de indemnizar a los individuos y colectivos que dependan de los
sistemas naturales afectados." La naturaleza se restaura si fue dañada; se indemniza si además hay
personas que dependen de ella. -/
def deudaPorDanio (sistemaAfectado hayPersonasQueDependen yaIndemnizo : Bool) : DeudaPorDanio where
  restaurar := sistemaAfectado
  indemnizar := sistemaAfectado && hayPersonasQueDependen && !yaIndemnizo

/-- Pagar la indemnización no extingue el deber de restaurar. -/
theorem indemnizar_no_extingue_la_restauracion (p : Bool) :
    (deudaPorDanio true p true).restaurar = true := rfl

/-- Aunque nadie dependa del sistema natural, hay que restaurarlo. -/
theorem sin_personas_afectadas_igual_se_restaura (y : Bool) :
    deudaPorDanio true false y = ⟨true, false⟩ := by
  cases y <;> rfl

end LeyesEcuador.Constitucion
