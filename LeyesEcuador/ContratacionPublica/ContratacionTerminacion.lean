import LeyesEcuador.ContratacionPublica.ContratacionEjecucion
import LeyesEcuador.ContratacionPublica.ContratacionGarantias

/-!
# Terminación de los contratos (LOSNCP, Arts. 106 a 110)

Autor: Daniel Sánchez

Cómo termina un contrato público: por mutuo acuerdo, por decisión de la entidad o por demanda del
contratista. La entidad lo termina sola, con diez días de aviso; el contratista tiene que ir a juicio.
-/

namespace LeyesEcuador.ContratacionPublica

open COGEP (Calendario enTermino semanaHabil)
open CodigoCivil

/-! ## Art. 106: formas de terminar -/

/-- Hechos que terminan un contrato (Art. 106). -/
inductive FormaDeTerminar where
  | cumplimiento
  | mutuoAcuerdo
  /-- Sentencia o laudo ejecutoriados que declaran la nulidad, o la resolución a pedido del
  contratista. -/
  | sentenciaOLaudoEjecutoriado
  /-- Declaración unilateral por incumplimiento del contratista. -/
  | declaracionUnilateral
  /-- Colusión evidente antes de firmar. -/
  | colusionDemostrada
  | muerteDelContratista
  /-- Disolución de la persona jurídica; dice si vino de una decisión interna voluntaria. -/
  | disolucion (porDecisionInternaVoluntaria : Bool)
  deriving Repr, DecidableEq

/-- Art. 106, numeral 6: termina "por disolución de la persona jurídica contratista que no se origine en
decisión interna voluntaria de los órganos competentes de tal persona jurídica." Las demás formas
terminan siempre. -/
def terminaElContrato : FormaDeTerminar → Bool
  | .disolucion voluntaria => !voluntaria
  | _ => true

/-- Una compañía no se libera del contrato votando su propia disolución. -/
example : terminaElContrato (.disolucion true) = false ∧ terminaElContrato (.disolucion false) = true := by
  decide

/-- Art. 106: antes de disolver a una compañía se pregunta al SERCOP, para que "en el término de diez (10)
días, informen si la persona jurídica cuya disolución se tramita no tiene contratos pendientes". Con la
respuesta "o vencido el antedicho término, se dará trámite a la resolución". -/
def puedeTramitarseLaDisolucion (cal : Calendario) (consulta hoy : Nat) (respondio : Bool) : Bool :=
  respondio || (decide (consulta < hoy) && !enTermino cal 10 consulta hoy)

/-! ## Art. 107: mutuo acuerdo -/

/-- Art. 107: tras el mutuo acuerdo, "La entidad no podrá contratar lo que faltare por ejecutar del contrato
terminado con el mismo contratista." Sí puede contratar lo pendiente de forma directa con otro proveedor,
en un proceso que "deberá realizarse en un plazo máximo de dos (2) meses, caso contrario la entidad
contratante deberá iniciar un nuevo procedimiento". Los dos meses corren desde que se suscribe la
terminación (I-2120). -/
def puedeContratarDirectoLoPendiente (mismoContratista : Bool) (suscripcion contratacion : Fecha) : Bool :=
  !mismoContratista && decide (suscripcion.ordinal ≤ contratacion.ordinal) &&
    decide (contratacion.ordinal ≤ (finPlazoMeses suscripcion 2).ordinal)

example : puedeContratarDirectoLoPendiente false ⟨2026, 12, 31⟩ ⟨2027, 2, 28⟩ = true ∧
    puedeContratarDirectoLoPendiente false ⟨2026, 12, 31⟩ ⟨2027, 3, 1⟩ = false ∧
    puedeContratarDirectoLoPendiente true ⟨2026, 12, 31⟩ ⟨2027, 1, 5⟩ = false := by decide

/-- Art. 107, inciso agregado en diciembre de 2026: en las obras de gobiernos autónomos "que hayan sido
objeto de evaluación técnica, jurídica y financiera conforme al artículo 274.1" del COOTAD, "y cuya
terminación contractual se hubiera declarado de conformidad con esta Ley", la entidad "podrá proceder a la
contratación inmediata y directa del saldo pendiente de ejecución de la obra". Este inciso no pone plazo.
La prohibición de contratar con el mismo contratista, que está en el mismo artículo, sigue (I-2127). -/
def puedeContratarElSaldoDeObraInconclusa (obraDeGAD evaluada terminacionDeclarada mismoContratista :
    Bool) : Bool :=
  obraDeGAD && evaluada && terminacionDeclarada && !mismoContratista

/-! ## Art. 108: causales de terminación unilateral -/

/-- Causales del Art. 108. Las que tienen un límite llevan sus datos. -/
inductive CausalUnilateral where
  | incumplimiento
  | quiebraOInsolvencia
  /-- Multas acumuladas y garantía de fiel cumplimiento; `none` si el contrato no la lleva. -/
  | multasSuperanGarantia (multas : Centavos) (garantia : Option Centavos)
  /-- Suspensión decidida por el contratista, en días. -/
  | suspensionDelContratista (dias : Nat) (fuerzaMayor : Bool)
  | contraExpresaProhibicion
  | pactadaEnElContrato
  /-- Circunstancia imprevista o fuerza mayor y el contratista no quiso el mutuo acuerdo. -/
  | imprevistaSinMutuoAcuerdo (comprobada : Bool)
  | previstaEnElReglamento
  deriving Repr, DecidableEq

/-- Art. 108, numeral 3: "Si el valor de las multas supera el monto de la garantía de fiel cumplimiento del
contrato". Numeral 4: "Por suspensión de los trabajos, por decisión del contratista, por más de sesenta (60)
días, sin que medie fuerza mayor o caso fortuito". Un contrato sin garantía de fiel cumplimiento no entra
en el numeral 3 (I-2121). -/
def procedeTerminarUnilateralmente : CausalUnilateral → Bool
  | .multasSuperanGarantia m (some g) => decide (g < m)
  | .multasSuperanGarantia _ none => false
  | .suspensionDelContratista d fm => decide (60 < d) && !fm
  | .imprevistaSinMutuoAcuerdo c => c
  | _ => true

example : procedeTerminarUnilateralmente (.multasSuperanGarantia (usd 5000) (some (usd 5000))) = false ∧
    procedeTerminarUnilateralmente (.multasSuperanGarantia (usd 5000 + 1) (some (usd 5000))) = true := by
  decide
example : procedeTerminarUnilateralmente (.suspensionDelContratista 60 false) = false ∧
    procedeTerminarUnilateralmente (.suspensionDelContratista 61 false) = true ∧
    procedeTerminarUnilateralmente (.suspensionDelContratista 61 true) = false := by decide

/-- Una oferta muy baja obliga a una garantía mayor, y con ella el contrato aguanta más multas antes de que
la entidad lo pueda terminar por el numeral 3. Obra de US$ 1 000 000 de presupuesto contratada en
US$ 900 000: caben US$ 65 000 de multas. -/
example : procedeTerminarUnilateralmente (.multasSuperanGarantia (usd 65000)
    (some (garantiaDeFielCumplimiento ⟨usd 1000000, usd 900000, true, false, false⟩ (usd 40000000000))))
      = false := by decide

/-- Art. 108, numeral 7: si el contrato termina por circunstancias imprevistas o fuerza mayor, "no se
ejecutará la garantía de fiel cumplimiento del contrato ni se inscribirá al contratista como incumplido."
En las demás causales la entidad tiene derecho a ejecutarla (Art. 109). -/
def seEjecutaElFielCumplimiento : CausalUnilateral → Bool
  | .imprevistaSinMutuoAcuerdo _ => false
  | _ => true

/-- Art. 108, numeral 7: en ese caso el contratista devuelve el anticipo no amortizado "en el término de
treinta (30) días de haberse notificado la terminación unilateral del contrato". Si no, se ejecuta la
garantía de buen uso del anticipo "por el monto no devengado." -/
def seEjecutaLaGarantiaDelAnticipo (cal : Calendario) (notificacion hoy : Nat) (devolucion : Option Nat) :
    Bool :=
  match devolucion with
  | some d => !enTermino cal 30 notificacion d
  | none => decide (notificacion < hoy) && !enTermino cal 30 notificacion hoy

/-! ## Art. 109: trámite -/

/-- Art. 109: la entidad avisa "con la anticipación de diez (10) días término, sobre su intención de
terminarlo unilateralmente." El contratista remedia o justifica dentro de ese término. -/
def remedioATiempo (cal : Calendario) (notificacion remedio : Nat) : Bool :=
  enTermino cal 10 notificacion remedio

/-- Art. 109: la resolución se comunica "en un plazo máximo de un mes contado desde que finalizó el término
de diez (10) días". Antes de que termine ese aviso no se puede terminar el contrato. La Ley no dice qué
pasa si el mes vence (I-2122). -/
def resolucionEnSuMes (finDelTermino comunicacion : Fecha) : Bool :=
  decide (finDelTermino.ordinal < comunicacion.ordinal) &&
    decide (comunicacion.ordinal ≤ (finPlazoMeses finDelTermino 1).ordinal)

example : resolucionEnSuMes ⟨2027, 1, 31⟩ ⟨2027, 1, 31⟩ = false ∧
    resolucionEnSuMes ⟨2027, 1, 31⟩ ⟨2027, 2, 28⟩ = true ∧
    resolucionEnSuMes ⟨2027, 1, 31⟩ ⟨2027, 3, 1⟩ = false := by decide

/-- Art. 109: la notificación señala "el incumplimiento o mora en que ha incurrido el contratista" y le
advierte que, "de no remediarlo en el término señalado", termina el contrato. Solo se remedia lo que todavía
se puede cumplir: el incumplimiento y la suspensión de los trabajos (I-2122). -/
def admiteRemedio : CausalUnilateral → Bool
  | .incumplimiento => true
  | .suspensionDelContratista _ _ => true
  | _ => false

/-- Trámite completo: hay causal, se avisó y "se remitirán los informes técnico y económico",
el contratista no la remedió ni la justificó a tiempo cuando cabía, la resolución es de la máxima autoridad y salió en su mes (Arts. 108 y 109). -/
def terminacionUnilateralValida (causal : CausalUnilateral) (avisoConInformes remedioOJustifico
    resuelveLaMaximaAutoridad : Bool) (finDelTermino comunicacion : Fecha) : Bool :=
  procedeTerminarUnilateralmente causal && avisoConInformes && !(admiteRemedio causal && remedioOJustifico) &&
    resuelveLaMaximaAutoridad && resolucionEnSuMes finDelTermino comunicacion

/-- Ponerse al día dentro del aviso salva el contrato del contratista incumplido. -/
theorem remediar_salva_el_contrato (av m : Bool) (f r : Fecha) :
    terminacionUnilateralValida .incumplimiento av true m f r = false := by
  simp [terminacionUnilateralValida, admiteRemedio]

/-- Art. 109: "Solo se aducirá mora en el cumplimiento de las obligaciones económicas de la Entidad
Contratante cuando esté amortizado totalmente el anticipo entregado al contratista, y éste mantenga
obligaciones económicas pendientes de pago." El Art. 110 repite la regla para la demanda del
contratista. Ese "Solo" pone una condición necesaria, no suficiente: además la deuda tiene que estar
vencida. Art. 114: la entidad paga "en el plazo máximo de dos (2) meses, una vez cumplida la condición de
pago". `vencioElPlazoDePago` dice si ya pasaron (ver `pagoDentroDelPlazo`). -/
def entidadEnMora (anticipo amortizado pendienteDePago : Centavos) (vencioElPlazoDePago : Bool) : Bool :=
  decide (anticipo ≤ amortizado) && decide (0 < pendienteDePago) && vencioElPlazoDePago

/-- Un centavo de anticipo sin amortizar impide alegar la mora, por grande que sea la deuda. -/
theorem anticipo_sin_amortizar_excluye_mora (a m p : Nat) (v : Bool) (h : m < a) :
    entidadEnMora a m p v = false := by
  have : ¬ a ≤ m := by omega
  simp [entidadEnMora, this]

/-- Sin anticipo, una deuda vencida pone en mora a la entidad: renunciar a él (Art. 86) deja al
contratista mejor protegido en este punto. -/
theorem sin_anticipo_hay_mora (p : Nat) (h : 0 < p) : entidadEnMora 0 0 p true = true := by
  simp [entidadEnMora, h]

/-- Mientras corren los dos meses para pagar no hay mora. -/
theorem sin_vencer_no_hay_mora (a m p : Nat) : entidadEnMora a m p false = false := by
  simp [entidadEnMora]

/-- Art. 109: tras la terminación, el contratista tiene "el plazo término de diez (10) días para realizar el
pago respectivo." Es un término: días hábiles (I-2101). Después corren intereses. -/
def liquidacionPagadaSinIntereses (cal : Calendario) (notificacion pago : Nat) : Bool :=
  enTermino cal 10 notificacion pago

/-- Remediar, pagar la liquidación o devolver el anticipo el mismo día de la notificación es hacerlo a
tiempo. -/
example : remedioATiempo (semanaHabil []) 0 0 = true ∧
    liquidacionPagadaSinIntereses (semanaHabil []) 0 0 = true ∧
    seEjecutaLaGarantiaDelAnticipo (semanaHabil []) 0 60 (some 0) = false := by decide

/-! ## Art. 110: demanda del contratista -/

/-- Causas imputables a la entidad (Art. 110). -/
inductive CausaDeLaEntidad where
  /-- Incumplimiento de obligaciones contractuales, en días. -/
  | incumplimiento (dias : Nat)
  /-- Suspensión dispuesta por la entidad, en días. -/
  | suspension (dias : Nat) (fuerzaMayor : Bool)
  | disenosInejecutablesOSinCorregir
  /-- Circunstancias imprevistas y la entidad no quiso el mutuo acuerdo. -/
  | negativaAlMutuoAcuerdo (comprobada : Bool)
  deriving Repr, DecidableEq

/-- Art. 110: el contratista demanda la resolución "Por incumplimiento de las obligaciones contractuales por
más de sesenta (60) días" o "Por la suspensión de los trabajos por más de sesenta (60) días, dispuestos por
la entidad sin que medie fuerza mayor o caso fortuito". -/
def puedeDemandarLaResolucion : CausaDeLaEntidad → Bool
  | .incumplimiento d => decide (60 < d)
  | .suspension d fm => decide (60 < d) && !fm
  | .disenosInejecutablesOSinCorregir => true
  | .negativaAlMutuoAcuerdo c => c

/-- La suspensión pesa igual para las dos partes: más de sesenta días y sin fuerza mayor. -/
theorem suspension_simetrica (d : Nat) (fm : Bool) :
    procedeTerminarUnilateralmente (.suspensionDelContratista d fm) =
      puedeDemandarLaResolucion (.suspension d fm) := rfl

/-- El incumplimiento no pesa igual: el del contratista permite terminar desde el primer día, con aviso; el
de la entidad solo permite demandar después de sesenta. -/
example : procedeTerminarUnilateralmente .incumplimiento = true ∧
    puedeDemandarLaResolucion (.incumplimiento 60) = false := by decide

/-- Art. 110: "Una vez calificada y citada la entidad contratante con la demanda, no podrá iniciar
terminaciones unilaterales del contrato." `citacion` es el día de la citación, si la hubo. -/
def entidadPuedeIniciarTerminacion (inicio : Nat) (citacion : Option Nat) : Bool :=
  match citacion with
  | none => true
  | some c => decide (inicio < c)

example : entidadPuedeIniciarTerminacion 100 (some 100) = false ∧
    entidadPuedeIniciarTerminacion 99 (some 100) = true := by decide

end LeyesEcuador.ContratacionPublica
