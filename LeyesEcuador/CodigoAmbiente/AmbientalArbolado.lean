import LeyesEcuador.Basico

/-!
# Arbolado urbano e infraestructura verde (Código Orgánico del Ambiente, Arts. 155 y 157E)

Autor: Daniel Sánchez

Cuándo se puede remover arbolado y qué debe contener el plan maestro.
-/

namespace LeyesEcuador.CodigoAmbiente

structure Remocion where
  decisionPolitica : Bool
  analisisTecnico : Bool
  acuerdoComunitario : Bool
  propuestaQueMejora : Bool
  deriving Repr, DecidableEq

/-- Art. 155: "En caso de remoción tiene que estar debidamente justificado desde la decisión
política, el análisis técnico y el acuerdo comunitario", con una propuesta que mejore las
condiciones de la zona afectada. -/
def remocionJustificada (r : Remocion) : Bool :=
  r.decisionPolitica && r.analisisTecnico && r.acuerdoComunitario && r.propuestaQueMejora

theorem sin_la_comunidad_no (d t p : Bool) : remocionJustificada ⟨d, t, false, p⟩ = false := by
  cases d <;> cases t <;> rfl

structure PlanMaestro where
  protocolosDeCatastrofe : Bool
  protocolosDeEmergencia : Bool
  herramientasDeMedicionDeCobertura : Bool
  censo : Bool
  manualesDeProteccion : Bool
  equipoTecnico : Bool
  comunidadParticipativa : Bool
  deriving Repr, DecidableEq

/-- Art. 157E: "El plan maestro debe incluir protocolos de gestión en caso de eventos
catastróficos y protocolos de gestión en casos de emergencias." y debe contar además con medición
de cobertura, censo, manuales, equipo técnico y "una comunidad activa y participativa". -/
def planMaestroCompleto (p : PlanMaestro) : Bool :=
  p.protocolosDeCatastrofe && p.protocolosDeEmergencia && p.herramientasDeMedicionDeCobertura &&
    p.censo && p.manualesDeProteccion && p.equipoTecnico && p.comunidadParticipativa

example : planMaestroCompleto ⟨true, true, true, true, true, true, true⟩ = true ∧
    planMaestroCompleto ⟨true, true, true, false, true, true, true⟩ = false := by decide

end LeyesEcuador.CodigoAmbiente
