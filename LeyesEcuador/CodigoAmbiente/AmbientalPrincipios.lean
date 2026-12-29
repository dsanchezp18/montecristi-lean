import LeyesEcuador.Constitucion.Ambiente

/-!
# Principios y responsabilidad ambiental (Código Orgánico del Ambiente, Arts. 9 y 11)

Autor: Daniel Sánchez

La precaución y la prevención según haya o no certeza sobre el daño, la subsidiariedad del
Estado en la reparación y la responsabilidad objetiva. Las reglas que repiten el Art. 396 de la
Constitución se prueban iguales a él.
-/

namespace LeyesEcuador.CodigoAmbiente

/-- Cuál de los dos principios del Art. 9 gobierna una afectación. -/
inductive Principio where
  | prevencion
  | precaucion
  deriving Repr, DecidableEq

/-- Art. 9, numeral 8: "Cuando exista certidumbre o certeza científica sobre el impacto o daño
ambiental que puede generar una actividad o producto". Art. 9, numeral 7: "Cuando no exista
certeza científica sobre el impacto o daño que supone para el ambiente alguna acción u
omisión". -/
def principioAplicable (hayCertezaCientifica : Bool) : Principio :=
  if hayCertezaCientifica then .prevencion else .precaucion

/-- Art. 9, numeral 7: el Estado "adoptará medidas eficaces y oportunas destinadas a evitar,
reducir, mitigar o cesar la afectación". Con certeza o sin ella hay medidas: la falta de certeza
no es excusa, igual que en el Art. 396 de la Constitución. -/
def debeHaberMedidas (certeza posibleImpacto : Bool) : Bool := certeza || posibleImpacto

theorem medidas_como_la_constitucion :
    debeHaberMedidas = Constitucion.debeAdoptarMedidas := rfl

/-- Art. 9, numeral 5: "se aplicará lo que más favorezca al ambiente y a la naturaleza". Cada
lectura posible de una norma dudosa se mide por cuánto protege; se toma la mayor. -/
def inDubioProNatura (a b : Nat) : Nat := max a b

theorem in_dubio_no_protege_menos (a b : Nat) :
    a ≤ inDubioProNatura a b ∧ b ≤ inDubioProNatura a b := by
  unfold inDubioProNatura
  omega

/-- Art. 9, numeral 10: "El Estado intervendrá de manera subsidiaria y oportuna en la
reparación del daño ambiental, cuando el que promueve u opera una actividad no asuma su
responsabilidad sobre la reparación integral de dicho daño". -/
def estadoInterviene (operadorAsumeLaReparacion : Bool) : Bool := !operadorAsumeLaReparacion

/-- Art. 9, numeral 10: el Estado "exigirá o repetirá en contra del responsable del daño, el
pago de todos los gastos incurridos". Lo que se cobra al responsable. -/
def aRepetir (operadorAsumeLaReparacion : Bool) (gastosDelEstado : Nat) : Nat :=
  if estadoInterviene operadorAsumeLaReparacion then gastosDelEstado else 0

/-- Lo que el Estado gasta al suplir al operador lo recupera entero. -/
theorem la_subsidiariedad_no_le_cuesta_al_estado (gastos : Nat) :
    aRepetir false gastos = gastos := rfl

/-- Art. 11: "toda persona natural o jurídica que cause daño ambiental tendrá responsabilidad
objetiva, aunque no exista dolo, culpa o negligencia". -/
def respondePorElDanio (causoElDanio dolo culpa : Bool) : Bool :=
  Constitucion.respondePorDanio causoElDanio (dolo || culpa)

theorem sin_dolo_ni_culpa_responde : respondePorElDanio true false false = true := rfl

end LeyesEcuador.CodigoAmbiente
