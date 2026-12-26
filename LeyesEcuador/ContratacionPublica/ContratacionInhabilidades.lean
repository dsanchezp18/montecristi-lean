import LeyesEcuador.ContratacionPublica.ContratacionProcedimientos
import LeyesEcuador.LOSEP.Nepotismo

/-!
# Inhabilidades y nulidad (LOSNCP, Arts. 75 a 79)

Autor: Daniel Sánchez

Quién no puede contratar con el Estado y qué le pasa al contrato que se firma igual. El parentesco se
describe con el tipo de la LOSEP: los grados son los mismos, pero la LOSNCP no nombra al conviviente en
unión de hecho (I-2114).
-/

namespace LeyesEcuador.ContratacionPublica

open LOSEP (Vinculo parienteHasta vinculoDeNepotismo)

/-! ## El vínculo que inhabilita -/

/-- Art. 75, numeral 2: inhabilita a "los cónyuges o parientes dentro del cuarto grado de consanguinidad
y segundo de afinidad". El Art. 76 usa los mismos grados. La Ley no nombra la unión de hecho y una
inhabilidad no se extiende por analogía (I-2114). -/
def vinculoInhabilitante : Vinculo → Bool
  | .conyuge => true
  | .unionDeHecho => false
  | v => parienteHasta 4 2 v

/-- La lista es la del nepotismo de la LOSEP menos la unión de hecho: todo lo que inhabilita aquí es
nepotismo allá, y la única diferencia es el conviviente. -/
theorem difiere_del_nepotismo_solo_en_la_union_de_hecho (v : Vinculo) :
    vinculoInhabilitante v = (vinculoDeNepotismo v && v != .unionDeHecho) := by
  cases v <;> simp [vinculoInhabilitante, vinculoDeNepotismo, parienteHasta]

example : vinculoInhabilitante (.consanguinidad 4) = true ∧
    vinculoInhabilitante (.consanguinidad 5) = false ∧
    vinculoInhabilitante (.afinidad 3) = false := by decide

/-! ## Art. 75: inhabilidades generales -/

/-- Datos del proponente que miran las inhabilidades generales. -/
structure Proponente where
  /-- Incapacidad del Código Civil o inhabilidad general de la ley (numeral 1). -/
  incapazOInhabilPorLey : Bool
  /-- Es una de las personas del numeral 2: Presidente, Vicepresidente, ministros y secretarios de Estado,
  el Director Ejecutivo y demás funcionarios del SERCOP, legisladores, presidentes o representantes
  legales de entidades contratantes, prefectos o alcaldes. -/
  esDelNumeral2 : Bool
  /-- Vínculos con esas personas. -/
  vinculosConAutoridades : List Vinculo
  /-- Servidor con vinculación, responsabilidad o información privilegiada (numeral 3). -/
  servidorVinculadoAlProcedimiento : Bool
  /-- Numeral 4. -/
  suspendidoEnRUP : Bool
  /-- Numeral 6. -/
  deudorMorosoDelEstado : Bool
  deriving Repr, DecidableEq

/-- Art. 75: "No podrán celebrar contratos previstos en esta Ley con las Entidades Contratantes" los de
los numerales 1 a 4 y 6; entre ellos "Quienes consten suspendidos en el RUP" y "Los deudores morosos del
Estado o sus instituciones." -/
def inhabilGeneral (p : Proponente) : Bool :=
  p.incapazOInhabilPorLey || p.esDelNumeral2 || p.vinculosConAutoridades.any vinculoInhabilitante ||
    p.servidorVinculadoAlProcedimiento || p.suspendidoEnRUP || p.deudorMorosoDelEstado

/-- Un proponente sin ninguna causa. -/
def sinTacha : Proponente := ⟨false, false, [], false, false, false⟩

/-- Un primo hermano de un alcalde no contrata con ninguna entidad del país; el hijo de ese primo sí. -/
example : inhabilGeneral { sinTacha with vinculosConAutoridades := [.consanguinidad 4] } = true ∧
    inhabilGeneral { sinTacha with vinculosConAutoridades := [.consanguinidad 5] } = false := by decide

/-- Art. 75, numeral 5: no contratan "Los que, no habiendo estado inhabilitados en el procedimiento
precontractual, al momento de celebrar el contrato, lo estuvieren". Se mira el estado al ofertar y otra
vez al firmar. -/
def puedeCelebrar (alOfertar alFirmar : Proponente) : Bool :=
  !inhabilGeneral alOfertar && !inhabilGeneral alFirmar

/-- Quien cae en mora con el Estado entre la oferta y la firma pierde el contrato. -/
theorem mora_sobreviniente_impide_firmar (o f : Proponente) (h : f.deudorMorosoDelEstado = true) :
    puedeCelebrar o f = false := by
  simp [puedeCelebrar, inhabilGeneral, h]

/-! ## Art. 76: inhabilidades especiales -/

/-- Relación del proponente con la entidad que contrata (Art. 76). -/
inductive RelacionConLaEntidad where
  /-- Numeral 1: consejero provincial, concejal o vocal de junta parroquial. -/
  | autoridadLocal (enSuJurisdiccion : Bool)
  /-- Numeral 1: cónyuge o pariente de esa autoridad. -/
  | parienteDeAutoridadLocal (enSuJurisdiccion : Bool) (v : Vinculo)
  /-- Numeral 2: hizo los estudios o diseños y está vinculado con los ejecutores, o elaboró las
  especificaciones de los bienes. -/
  | autorDeEstudios
  /-- Numeral 3: miembro del directorio o de la comisión técnica. -/
  | miembroDeDirectorioOComision
  | parienteDeMiembro (v : Vinculo)
  /-- Numeral 4: funcionario que intervino y puede resultar favorecido, aunque haya renunciado. -/
  | funcionarioQueIntervino
  | parienteDeFuncionario (v : Vinculo)
  /-- Numeral 4: persona jurídica en que participan el funcionario, su cónyuge o sus parientes. -/
  | sociedadConParticipacionDe (v : Option Vinculo)
  /-- Numeral 5: vinculado directamente con los pliegos. -/
  | vinculadoConLosPliegos
  /-- Numeral 6: el SERCOP determinó una vinculación entre oferentes. -/
  | vinculacionDeterminadaPorSERCOP
  | ninguna
  deriving Repr, DecidableEq

/-- Qué se va a contratar, para la excepción del numeral 2 (Art. 76). -/
inductive ObjetoDelContrato where
  /-- Fiscalización, supervisión o actualización de estudios, diseños o proyectos. -/
  | fiscalizacionSupervisionOActualizacion
  /-- Ingeniería, procura y construcción, también en emergencia (Arts. 57 y 59). -/
  | ingenieriaProcuraYConstruccion
  | otro
  deriving Repr, DecidableEq

/-- Art. 76, numeral 2: quien hizo los estudios no contrata "salvo que el contrato se refiera a
fiscalización, supervisión, o actualización de los estudios, diseños o proyectos." Y: "Quedan exentas de
esta inhabilidad especial, los proveedores que participen en las modalidades de contratación previstas
en el artículo 57 y el penúltimo inciso del artículo 59 de esta Ley". Numeral 1: las autoridades locales,
"en su respectiva jurisdicción, su cónyuge o sus parientes hasta el cuarto grado de consanguinidad o
segundo de afinidad". Numeral 4: también las sociedades "en las que los indicados funcionarios,
servidores o empleados, su cónyuge o sus parientes hasta el cuarto grado de consanguinidad y segundo de
afinidad tengan participación". -/
def inhabilEspecial (r : RelacionConLaEntidad) (o : ObjetoDelContrato) : Bool :=
  match r with
  | .autoridadLocal j => j
  | .parienteDeAutoridadLocal j v => j && vinculoInhabilitante v
  | .autorDeEstudios => o == .otro
  | .miembroDeDirectorioOComision => true
  | .parienteDeMiembro v => vinculoInhabilitante v
  | .funcionarioQueIntervino => true
  | .parienteDeFuncionario v => vinculoInhabilitante v
  | .sociedadConParticipacionDe none => true
  | .sociedadConParticipacionDe (some v) => vinculoInhabilitante v
  | .vinculadoConLosPliegos => true
  | .vinculacionDeterminadaPorSERCOP => true
  | .ninguna => false

/-- Quien diseñó una obra y está vinculado con quien la ejecuta no contrata, salvo, por ejemplo, para
fiscalizarla. -/
example : inhabilEspecial .autorDeEstudios .otro = true ∧
    inhabilEspecial .autorDeEstudios .fiscalizacionSupervisionOActualizacion = false := by decide

/-- La excepción por el objeto solo salva al autor de los estudios. -/
theorem la_excepcion_es_solo_del_autor (r : RelacionConLaEntidad) (o o' : ObjetoDelContrato)
    (h : r ≠ .autorDeEstudios) : inhabilEspecial r o = inhabilEspecial r o' := by
  cases r <;> first
    | exact absurd rfl h
    | rfl
    | (rename_i v; cases v <;> rfl)

/-- Un concejal no contrata en su cantón, y fuera de él la inhabilidad especial no lo alcanza. A un
alcalde lo alcanza la general, en todo el país. -/
example : inhabilEspecial (.autoridadLocal true) .otro = true ∧
    inhabilEspecial (.autoridadLocal false) .otro = false ∧
    inhabilGeneral { sinTacha with esDelNumeral2 := true } = true := by decide

/-! ## Arts. 77 a 79: el contrato celebrado igual -/

/-- Estado del contrato al revisarlo. -/
structure RevisionDelContrato where
  /-- Nulidad general de la ley (Art. 78, numeral 1). -/
  nulidadGeneral : Bool
  /-- Se prescindió de los procedimientos y solemnidades (numeral 2). -/
  sinProcedimientoNiSolemnidades : Bool
  /-- Órgano manifiestamente incompetente (numeral 3). -/
  organoIncompetente : Bool
  /-- Se celebró contra expresa prohibición de la Ley (Art. 77). -/
  contraExpresaProhibicion : Bool
  deriving Repr, DecidableEq

/-- Art. 78: nulos "Por las causas generales establecidas en la Ley", "Por haberse prescindido de los
procedimientos y las solemnidades legalmente establecidas" o "Por haber sido adjudicados o celebrados por
un órgano manifiestamente incompetente." La nulidad la demanda el Procurador. -/
def esNulo (r : RevisionDelContrato) : Bool :=
  r.nulidadGeneral || r.sinProcedimientoNiSolemnidades || r.organoIncompetente

/-- Art. 77: el contrato "contra expresa prohibición de esta Ley" lo termina la propia entidad, de forma
unilateral, "sin que proceda reconocer indemnización alguna al contratista." -/
def terminaPorProhibicion (r : RevisionDelContrato) : Bool := r.contraExpresaProhibicion

/-- Art. 77: después de la declaratoria no se paga nada "salvo el que resultare de la liquidación que se
practicará." -/
def pagoTrasTerminarPorProhibicion (liquidacion _indemnizacionReclamada : Centavos) : Centavos :=
  liquidacion

/-- Art. 79, numerales 1 a 6: además de lo que pide el Código Civil, el contrato necesita, entre otros,
"La existencia de disponibilidad presupuestaria y de los recursos financieros necesarios para el
cumplimiento de las obligaciones". Las garantías se piden solo "en los casos que corresponda", y la
representación legal se acredita solo "En el caso de personas jurídicas". -/
def cumpleRequisitosDelContrato (organoCompetente adjudicatarioCapaz disponibilidadPresupuestaria
    garantiaExigible garantiaRendida esPersonaJuridica representacionAcreditada formalizado : Bool) :
    Bool :=
  organoCompetente && adjudicatarioCapaz && disponibilidadPresupuestaria &&
    (!garantiaExigible || garantiaRendida) && (!esPersonaJuridica || representacionAcreditada) &&
    formalizado

example : cumpleRequisitosDelContrato true true true false false true true true = true ∧
    cumpleRequisitosDelContrato true true true true false true true true = false := by decide

/-- Una persona natural firma sin acreditar representación legal; una compañía, no. -/
example : cumpleRequisitosDelContrato true true true false false false false true = true ∧
    cumpleRequisitosDelContrato true true true false false true false true = false := by decide

end LeyesEcuador.ContratacionPublica
