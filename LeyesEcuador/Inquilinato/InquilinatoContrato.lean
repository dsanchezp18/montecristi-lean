import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.Inquilinato.InquilinatoCanon

/-!
# Contrato, garantía y plazo mínimo (Ley de Inquilinato, Arts. 22, 27 a 27.5, 27.7, 28 y 29)

Autor: Daniel Sánchez

Art. 28:

> Sin perjuicio de lo pactado, el arrendatario tendrá derecho a una duración mínima de
> dos años, salvo las excepciones previstas en este artículo.

Los Arts. 27.1 a 27.7 los agregó la reforma del R.O.-7S. 433, 21-XII-2026. Los términos corren en
días hábiles y los plazos en días de calendario (I-601); la garantía del Art. 27.7 usa los dos.

Lean prueba que la garantía se reparte entera entre lo descontado, lo devuelto y lo disputado, y
que la objeción a la liquidación siempre vence antes que la devolución, con cualquier calendario
de feriados.
-/

namespace LeyesEcuador.Inquilinato

open COGEP (Calendario enTermino enPlazo semanaHabil habilesTranscurridos habiles_le)

/-! ## Art. 22: derechos irrenunciables -/

/-- Art. 22: "Los derechos reconocidos al arrendatario por la presente Ley son irrenunciables.
Será nula toda estipulación contractual que implique renuncia, disminución o menoscabo de estos
derechos." -/
def estipulacionNula (renuncia disminuye menoscaba : Bool) : Bool :=
  renuncia || disminuye || menoscaba

/-! ## Arts. 27 y 27.2 a 27.5: forma del contrato -/

inductive Soporte where
  | fisico
  | electronico
  | verbal
  deriving Repr, DecidableEq

/-- Art. 27: los contratos constan por escrito, "ya sea en soporte físico o electrónico". Art.
27.3: "Su celebración por dichos medios satisfará el requisito de forma escrita previsto en la
Ley de Comercio Electrónico, Firmas Electrónicas y Mensajes de Datos". -/
def esEscrito : Soporte → Bool
  | .verbal => false
  | _ => true

/-- Contenido mínimo del contrato, por los numerales del Art. 27. -/
structure Contenido where
  partes : Bool
  inmueble : Bool
  estadoDeConservacion : Bool
  canon : Bool
  plazo : Bool
  destino : Bool
  garantia : Bool
  domicilio : Bool
  deriving Repr, DecidableEq

/-- Art. 27: los contratos "contendrán, al menos, los siguientes elementos", ocho en total. Si se
arriendan muebles, el numeral 3 pide el "inventario de los bienes muebles entregados
conjuntamente con este". -/
def contenidoCompleto (c : Contenido) (hayMuebles inventario : Bool) : Bool :=
  c.partes && c.inmueble && c.estadoDeConservacion && c.canon && c.plazo && c.destino &&
    c.garantia && c.domicilio && (!hayMuebles || inventario)

/-- Art. 27.4: el contrato electrónico cumple los requisitos del Art. 27 y cuenta con mecanismos
"que permitan identificar a las partes, expresar inequívocamente su consentimiento y garantizar
la integridad y conservación del contrato". Art. 27.5: así tiene "la misma validez" que el
papel y produce "los mismos efectos jurídicos que aquellos celebrados en soporte físico". -/
def electronicoEquivaleAlFisico (completo identifica expresaConsentimiento garantizaIntegridad :
    Bool) : Bool :=
  completo && identifica && expresaConsentimiento && garantizaIntegridad

/-- Art. 27: "La falta de instrumento escrito no afectará por sí sola la existencia, validez o
eficacia del contrato cuando la relación arrendaticia pueda acreditarse por otros medios
admitidos por la ley." -/
def contratoEficaz (s : Soporte) (acreditadoPorOtrosMedios : Bool) : Bool :=
  esEscrito s || acreditadoPorOtrosMedios

/-- Art. 27.2: en la vivienda de interés social o público la forma escrita o electrónica es
"requisito para el registro en el sistema de información que determine el ente rector de hábitat
y vivienda y, cuando corresponda, para acceder a los subsidios estatales". -/
def puedeRegistrarseYPedirSubsidio (s : Soporte) : Bool := esEscrito s

/-- Un arriendo verbal que se prueba vale, pero no abre la puerta al subsidio. -/
theorem verbal_vale_sin_subsidio :
    contratoEficaz .verbal true = true ∧ puedeRegistrarseYPedirSubsidio .verbal = false :=
  ⟨rfl, rfl⟩

/-! ## Art. 29: registro ante notario -/

/-- Art. 29: los contratos "cuyo canon de arrendamiento exceda de un salario básico unificado del
trabajador en general mensual, se celebrarán por escrito" y se registran ante notario. -/
def debeRegistrarse (canon salarioBasico : Nat) : Bool := decide (salarioBasico < canon)

/-- Art. 29: el arrendador los registra "dentro de los treinta días siguientes a su
celebración". Días de calendario (I-3312). -/
def registroOportuno (celebracion registro : Nat) : Bool :=
  decide (celebracion ≤ registro) && decide (registro ≤ celebracion + 30)

/-- Con el salario básico de 2026, un canon de US$ 482 no se registra y uno de US$ 482,01 sí. -/
example : (Acuerdos.salarioBasico 2026).map (debeRegistrarse (usd 482)) = some false ∧
    (Acuerdos.salarioBasico 2026).map (debeRegistrarse (usd 482 + 1)) = some true := by decide

/-! ## Art. 27.1: inmuebles amoblados -/

/-- Art. 27.1: el valor de los muebles puede pactarse aparte, pero no sirve "como mecanismo para
eludir el límite máximo del canon de arrendamiento establecido en el artículo 17 de esta Ley".
El juicio de si es "razonable y proporcional al valor, estado, antigüedad y vida útil de los
bienes" es de la autoridad. Cobro mensual total admisible. -/
def cobroConMuebles (canon porMuebles tope : Nat) (constaEnElContrato razonable : Bool) : Bool :=
  decide (canon ≤ tope) && (decide (porMuebles = 0) || (constaEnElContrato && razonable))

/-- Quién prueba el estado de los muebles al entregarlos. -/
inductive CargaDeLaPrueba where
  | segunInventario
  | arrendador
  deriving Repr, DecidableEq

/-- Art. 27.1: "A falta de inventario debidamente suscrito por las partes, corresponderá al
arrendador acreditar la existencia, cantidad, estado de conservación y funcionamiento de los
bienes muebles al momento de su entrega." -/
def quienPruebaLosMuebles (inventarioSuscrito : Bool) : CargaDeLaPrueba :=
  if inventarioSuscrito then .segunInventario else .arrendador

/-- Comunicación dentro de `dias` días de calendario desde la entrega del inmueble; vale también
el mismo día de la entrega. -/
def comunicadoEnPlazo (dias entrega : Nat) (comunicacion : Option Nat) : Bool :=
  match comunicacion with
  | some dia => decide (entrega ≤ dia) && decide (dia ≤ entrega + dias)
  | none => false

/-- Art. 27.1: "El arrendador contará con el plazo de diez días para comunicar por escrito al
arrendatario cualquier daño o faltante debidamente justificado". Pasado ese tiempo, "no podrán
efectuarse retenciones por daños o faltantes no comunicados oportunamente". La ley lo llama
primero plazo y después término; se cuenta como plazo (I-3313). -/
def puedeRetenerPorMuebles (terminacion : Nat) (comunicacion : Option Nat)
    (usoOrdinario : Bool) : Bool :=
  comunicadoEnPlazo 10 terminacion comunicacion && !usoOrdinario

example : puedeRetenerPorMuebles 0 (some 10) false = true ∧
    puedeRetenerPorMuebles 0 (some 11) false = false ∧
    puedeRetenerPorMuebles 0 (some 3) true = false := by decide

/-! ## Art. 27.7: la garantía -/

/-- Art. 27.7: el valor de la garantía "no podrá exceder el equivalente a dos cánones mensuales
de arrendamiento". -/
def garantiaMaxima (canon : Nat) : Nat := 2 * canon

/-- Lo que se necesita para mudarse, primer mes y garantía, no pasa de tres cánones. -/
theorem entrada_hasta_tres_canones (canon garantia : Nat) (h : garantia ≤ garantiaMaxima canon) :
    canon + garantia ≤ 3 * canon := by
  unfold garantiaMaxima at h
  omega

/-- Liquidación que el arrendador presenta al final del contrato. -/
structure Liquidacion where
  /-- Valores que el arrendatario no objetó. -/
  noObjetado : Nat
  /-- Valores objetados a tiempo. -/
  objetado : Nat
  deriving Repr, DecidableEq

/-- Art. 27.7: si el arrendador no comunica la liquidación "Dentro del plazo de diez días, contado
desde la entrega del inmueble", "se entenderá que no existen valores pendientes susceptibles de
ser descontados de la garantía". Valores que se pueden descontar. -/
def liquidacionVigente (entrega : Nat) (comunicacion : Option Nat) (l : Liquidacion) :
    Liquidacion :=
  if comunicadoEnPlazo 10 entrega comunicacion then l else ⟨0, 0⟩

/-- Destino de la garantía. -/
structure Destino where
  descontado : Nat
  enDisputa : Nat
  devuelto : Nat
  deriving Repr, DecidableEq

/-- Art. 27.7: el arrendador restituye la garantía "o, de ser el caso, el saldo resultante una vez
efectuados los descuentos debidamente justificados". Con objeción, "la restitución de la garantía
quedará suspendida únicamente respecto de los valores objetados". -/
def destinoDeLaGarantia (garantia : Nat) (l : Liquidacion) : Destino :=
  let descontado := min garantia l.noObjetado
  let enDisputa := min (garantia - descontado) l.objetado
  ⟨descontado, enDisputa, garantia - descontado - enDisputa⟩

/-- La garantía se reparte entera: nada se pierde ni se inventa. -/
theorem garantia_se_reparte_entera (garantia : Nat) (l : Liquidacion) :
    (destinoDeLaGarantia garantia l).descontado + (destinoDeLaGarantia garantia l).enDisputa +
      (destinoDeLaGarantia garantia l).devuelto = garantia := by
  simp only [destinoDeLaGarantia]
  omega

/-- El arrendador que no comunica la liquidación en diez días devuelve la garantía entera, aunque
haya daños. -/
theorem sin_comunicacion_devuelve_todo (garantia entrega : Nat) (c : Option Nat)
    (l : Liquidacion) (h : comunicadoEnPlazo 10 entrega c = false) :
    (destinoDeLaGarantia garantia (liquidacionVigente entrega c l)).devuelto = garantia := by
  simp [destinoDeLaGarantia, liquidacionVigente, h]

/-- Garantía de US$ 600: US$ 80 sin objeción y US$ 150 objetados. Se devuelven US$ 370 ya. Si la
liquidación llega el día once, se devuelve todo. -/
example : destinoDeLaGarantia (usd 600) (liquidacionVigente 0 (some 10) ⟨usd 80, usd 150⟩) =
      ⟨usd 80, usd 150, usd 370⟩ ∧
    destinoDeLaGarantia (usd 600) (liquidacionVigente 0 (some 11) ⟨usd 80, usd 150⟩) =
      ⟨0, 0, usd 600⟩ := by decide

/-- Art. 27.7: "El arrendatario podrá objetar la liquidación dentro del término de cinco días
contado desde su notificación." -/
def objecionOportuna (cal : Calendario) (notificacion objecion : Nat) : Bool :=
  enTermino cal 5 notificacion objecion

/-- Art. 27.7: la garantía o el saldo se restituyen "dentro del término máximo de quince días
contado desde la entrega del inmueble". -/
def restitucionOportuna (cal : Calendario) (entrega restitucion : Nat) : Bool :=
  enTermino cal 15 entrega restitucion

/-- Los días hábiles de dos tramos seguidos se suman. -/
theorem habiles_suma (cal : Calendario) (d a b : Nat) :
    habilesTranscurridos cal d (a + b) =
      habilesTranscurridos cal d a + habilesTranscurridos cal (d + a) b := by
  induction b with
  | zero => simp [habilesTranscurridos]
  | succ b ih =>
    have e : d + a + b + 1 = d + (a + b) + 1 := by omega
    rw [show a + (b + 1) = (a + b) + 1 from rfl]
    simp only [habilesTranscurridos, ih, e]
    omega

/-- Los tres tiempos del Art. 27.7 calzan. Si la liquidación llega dentro de sus diez días de
calendario y la objeción dentro de sus cinco hábiles, la objeción llega siempre antes de que
venzan los quince hábiles de la devolución, haya los feriados que haya. -/
theorem la_objecion_llega_a_tiempo (cal : Calendario) {entrega comunicacion objecion : Nat}
    (h₁ : comunicadoEnPlazo 10 entrega (some comunicacion) = true)
    (h₂ : objecionOportuna cal comunicacion objecion = true) :
    restitucionOportuna cal entrega objecion = true := by
  simp only [comunicadoEnPlazo, objecionOportuna, restitucionOportuna, enTermino,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  obtain ⟨h1, h2⟩ := h₁
  obtain ⟨h3, h4⟩ := h₂
  refine ⟨by omega, ?_⟩
  by_cases hm : objecion = comunicacion
  · have := habiles_le cal entrega (objecion - 1 - entrega)
    omega
  refine Or.inr ?_
  have e : objecion - 1 - entrega =
      (comunicacion - entrega) + (objecion - 1 - comunicacion) := by omega
  have hs := habiles_suma cal entrega (comunicacion - entrega) (objecion - 1 - comunicacion)
  have hc : entrega + (comunicacion - entrega) = comunicacion := by omega
  have hb := habiles_le cal entrega (comunicacion - entrega)
  rw [hc] at hs
  rw [e, hs]
  omega

/-- Entrega un lunes (día 0): la garantía puede devolverse hasta el lunes de la cuarta semana. -/
example : restitucionOportuna (semanaHabil []) 0 21 = true ∧
    restitucionOportuna (semanaHabil []) 0 22 = false := by decide

/-- Devolver la garantía al recibir el inmueble, u objetar la liquidación el día en que llega, es
hacerlo a tiempo. -/
example : restitucionOportuna (semanaHabil []) 0 0 = true ∧
    objecionOportuna (semanaHabil []) 0 0 = true := by decide

/-! ## Art. 28: duración mínima -/

/-- Contratos sin duración mínima, por los numerales del Art. 28. -/
inductive Excepcion where
  | alojamientoTemporalRegulado
  | viviendaTransitoria (residenciaHabitualEnOtroLugar constaEnElContrato : Bool)
  | exhibicionOEvento
  deriving Repr, DecidableEq

/-- Art. 28: la duración mínima no se aplica al "alojamiento temporal en hoteles, hostales,
pensiones, posadas y demás establecimientos de alojamiento regulados por la normativa
correspondiente"; a la vivienda transitoria, "cuando el arrendatario mantenga su residencia
habitual en otro lugar y dicha circunstancia conste expresamente en el contrato"; ni a los
"inmuebles destinados a exhibiciones, espectáculos, ferias, eventos". -/
def estaExceptuado : Option Excepcion → Bool
  | none => false
  | some .alojamientoTemporalRegulado => true
  | some (.viviendaTransitoria residencia consta) => residencia && consta
  | some .exhibicionOEvento => true

/-- Meses que el arrendatario puede quedarse. Art. 28: "Cuando se hubiere pactado un plazo
inferior a dos años, el arrendatario podrá ejercer su derecho a permanecer en el inmueble hasta
completar dicho período, siempre que cumpla las obligaciones establecidas en el contrato y en
esta Ley". -/
def mesesQuePuedeQuedarse (pactados : Nat) (e : Option Excepcion) (cumple : Bool) : Nat :=
  if cumple && !estaExceptuado e then max pactados 24 else pactados

/-- Meses a los que se obliga el arrendatario. Art. 28: "El plazo estipulado en el contrato de
arrendamiento será obligatorio para el arrendador y el arrendatario." Los dos años son un
derecho suyo, no una carga (I-3314). -/
def mesesQueObliganAlArrendatario (pactados : Nat) : Nat := pactados

/-- El mínimo de dos años juega solo a favor del arrendatario: nunca queda obligado más tiempo
del que puede quedarse. -/
theorem minimo_a_favor_del_arrendatario (p : Nat) (e : Option Excepcion) (c : Bool) :
    mesesQueObliganAlArrendatario p ≤ mesesQuePuedeQuedarse p e c := by
  unfold mesesQueObliganAlArrendatario mesesQuePuedeQuedarse
  split <;> omega

/-- Quien cumple y no está exceptuado tiene al menos dos años, se pacte lo que se pacte. -/
theorem al_menos_dos_anios (p : Nat) (e : Option Excepcion) (h : estaExceptuado e = false) :
    24 ≤ mesesQuePuedeQuedarse p e true := by
  simp only [mesesQuePuedeQuedarse, h]
  simp
  omega

/-- Contrato de un año: puede quedarse dos y solo se obliga a uno. Si es vivienda transitoria pero
el contrato no lo dice, el mínimo rige igual. -/
example : mesesQuePuedeQuedarse 12 none true = 24 ∧ mesesQueObliganAlArrendatario 12 = 12 ∧
    mesesQuePuedeQuedarse 6 (some (.viviendaTransitoria true false)) true = 24 ∧
    mesesQuePuedeQuedarse 6 (some (.viviendaTransitoria true true)) true = 6 := by decide

end LeyesEcuador.Inquilinato
