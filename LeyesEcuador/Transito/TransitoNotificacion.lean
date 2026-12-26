import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.COIP.COIPTransito
import LeyesEcuador.Transito.TransitoPuntos

/-!
# Fotomultas, notificación y pago (LOTTTSV, Arts. 30.2, 30.3A, 148, 163, 179 a 179B, 182 y 240B)

Autor: Daniel Sánchez

Qué debe cumplir un radar antes de multar, cuándo vale la notificación, cuántos días hay para impugnar y
cuánto se ahorra quien paga pronto. Las multas mismas están en el COIP.
-/

namespace LeyesEcuador.Transito

open COGEP (Calendario enTermino enPlazo)
open COIP (SancionTransito embriaguez primeraClase)

/-! ## Arts. 30.2 y 30.3A: el radar -/

/-- Un medio tecnológico de control. -/
structure MedioTecnologico where
  homologadoPorLaAgencia : Bool
  informeDeFactibilidad : Bool
  calibradoYOperativo : Bool
  enCurvaOPendiente : Bool
  diasDeSocializacion : Nat
  /-- Distancia, en metros, de la señal previa al punto de control. -/
  metrosDeLaSenialPrevia : Nat
  senialEnElPunto : Bool
  deriving DecidableEq, Repr

/-- Art. 30.3A, letra a): no se pone en marcha "sin que previamente cuente con un informe de factibilidad
de la entidad competente".

Art. 30.3A, letra b): los medios "deberán estar calibrados, operativos y funcionales", "sin que puedan ser
ubicados en curvas, pendientes y otros definidos en la normativa".

Art. 30.3A, letra c): socialización "por un período no menor a veinte días".

Art. 30.3A, letra d): "señalización visible vertical y horizontal en el punto de control y mínimo 500
metros antes del mismo como medida de prevención." La señal previa va a quinientos metros o más
(I-2220). -/
def radarHabilitado (m : MedioTecnologico) : Bool :=
  m.homologadoPorLaAgencia && m.informeDeFactibilidad && m.calibradoYOperativo && !m.enCurvaOPendiente &&
    decide (20 ≤ m.diasDeSocializacion) && m.senialEnElPunto && decide (500 ≤ m.metrosDeLaSenialPrevia)

example : radarHabilitado ⟨true, true, true, false, 20, 500, true⟩ = true ∧
    radarHabilitado ⟨true, true, true, false, 20, 499, true⟩ = false ∧
    radarHabilitado ⟨true, true, true, false, 19, 500, true⟩ = false := by decide

/-- Cómo cobra el contratista privado que opera los radares. -/
inductive PagoAlContratista where
  | montoDelContrato (monto : Nat)
  | porcentajeDeLasMultas (p : Nat)
  deriving DecidableEq, Repr

/-- Art. 30.2: "la retribución económica para el contratista no podrá, en ningún caso, basarse en
porcentajes, participaciones o incentivos vinculados a la recaudación de multas". -/
def pagoAdmitido : PagoAlContratista → Bool
  | .montoDelContrato _ => true
  | .porcentajeDeLasMultas _ => false

/-! ## Arts. 163, 179 y 179B: notificar -/

/-- Art. 179: la boleta que no se entrega en persona se remite "en un plazo no mayor de setenta y dos (72)
horas contadas desde la fecha en que fue cometida la contravención." Art. 163: los partes van a la
fiscalía "dentro del plazo de veinticuatro horas". Horas transcurridas. -/
def boletaRemitidaATiempo (horas : Nat) : Bool := decide (horas ≤ 72)

def parteRemitidoATiempo (horas : Nat) : Bool := decide (horas ≤ 24)

/-- Lo que pasó con una citación por medio tecnológico. -/
structure Citacion where
  /-- Se la notificó de manera efectiva. Publicarla en una página web no cuenta. -/
  notificacionEfectiva : Bool
  constanciaDeHomologacion : Bool
  conductorIdentificado : Bool
  deriving DecidableEq, Repr

/-- Art. 179B: la notificación "no se verifica por la sola difusión de la citación en una página web
institucional". Sin la constancia del certificado de homologación vigente, la boleta "será considerada
nula."

Art. 179: "En ningún caso se impondrá la sanción pecuniaria ni se iniciará procedimiento coactivo" sin
verificar que la persona fue notificada "y haya tenido la posibilidad de presentar su impugnación". Aquí
se comprueban solo la notificación y la homologación; el término para impugnar, en `hayTituloDeCredito`. -/
def puedeCobrarse (c : Citacion) : Bool := c.notificacionEfectiva && c.constanciaDeHomologacion

/-- Art. 179B: "No se aplicará rebaja de puntos en la licencia en los casos de infracciones de tránsito
donde no haya sido posible determinar la identidad del conductor, únicamente se aplicará la sanción
pecuniaria que recaerá sobre el propietario del vehículo." -/
def sancionPorMedioTecnologico (c : Citacion) (s : SancionTransito) : Option SancionTransito :=
  if !puedeCobrarse c then none
  else if c.conductorIdentificado then some s
  else some { s with prision := ⟨0, 0⟩, puntos := 0 }

/-- El exceso de velocidad captado por radar sin saber quién conducía cuesta la multa completa del COIP y
ningún punto: el saldo del propietario no cambia. -/
theorem radar_sin_conductor_no_quita_puntos (saldo : Nat) :
    ∃ s, sancionPorMedioTecnologico ⟨true, true, false⟩ (primeraClase .excesoVelocidad) = some s ∧
      s.multa = (primeraClase .excesoVelocidad).multa ∧ trasSancion saldo s = saldo :=
  ⟨⟨⟨0, 0⟩, 100, 0⟩, by decide, by decide, rfl⟩

/-- Sin notificación efectiva no hay multa, aunque el radar haya medido bien. -/
theorem sin_notificacion_no_hay_multa (h c : Bool) (s : SancionTransito) :
    sancionPorMedioTecnologico ⟨false, h, c⟩ s = none := rfl

/-- Art. 179B: la citación "podrá ser impugnada en el término de tres días, contados a partir del momento en
que se realizó efectivamente la notificación". Son días hábiles. -/
def impugnacionATiempo (cal : Calendario) (notificacion impugnacion : Nat) : Bool :=
  enTermino cal 3 notificacion impugnacion

/-- Vale impugnar el mismo día de la notificación (I-601). -/
example : impugnacionATiempo (fun _ => true) 10 10 = true ∧ impugnacionATiempo (fun _ => true) 10 13 = true ∧
    impugnacionATiempo (fun _ => true) 10 14 = false := by decide

/-- Impugnar dentro de tres días de calendario siempre está a tiempo. -/
theorem impugnar_en_tres_dias (cal : Calendario) (n i : Nat) (h : enPlazo 3 n i = true) :
    impugnacionATiempo cal n i = true := COGEP.plazo_dentro_de_termino cal h

/-- Art. 179A: "La boleta de citación no impugnada o el acta de juzgamiento" es título de crédito contra el
conductor o el propietario. Con el inciso nuevo del Art. 179 hace falta además la notificación, "y haya tenido
la posibilidad de presentar su impugnación": sin acta, la boleta se cobra cuando ya vencieron los tres días
del Art. 179B. -/
def hayTituloDeCredito (c : Citacion) (impugnada terminoParaImpugnarVencido actaDeJuzgamiento : Bool) : Bool :=
  puedeCobrarse c && ((!impugnada && terminoParaImpugnarVencido) || actaDeJuzgamiento)

/-- Mientras se resuelve la impugnación no hay nada que cobrar. -/
theorem impugnada_sin_acta_no_se_cobra (c : Citacion) (v : Bool) : hayTituloDeCredito c true v false = false := by
  simp [hayTituloDeCredito]

/-- Notificada el día 0, la boleta no impugnada todavía no se cobra el día 3 y sí el día 4. -/
example : hayTituloDeCredito ⟨true, true, true⟩ false (!impugnacionATiempo (fun _ => true) 0 3) false = false ∧
    hayTituloDeCredito ⟨true, true, true⟩ false (!impugnacionATiempo (fun _ => true) 0 4) false = true := by decide

/-- Art. 148: donde no haya juzgado de tránsito ni de contravenciones de tránsito, las causas corresponden
"a los jueces de lo penal de la respectiva jurisdicción." -/
inductive JuezCompetente where
  | deTransito
  | deLoPenal
  deriving DecidableEq, Repr

def juezCompetente (hayJuzgadoDeTransito : Bool) : JuezCompetente :=
  if hayJuzgadoDeTransito then .deTransito else .deLoPenal

/-! ## Disposición General Trigésima Cuarta: pronto pago -/

/-- Disposición General Trigésima Cuarta (en el consolidado queda tras el Art. 240B): quien paga "dentro
del término de veinte (20) días contados a partir de la fecha en que sean debidamente notificadas" recibe
el "50 % de reducción del monto de la multa respectiva." Vale solo para los que "sin impugnar la citación,
acepten la sanción impuesta". La mitad que se descuenta se redondea hacia abajo (I-01). -/
def multaAPagar (cal : Calendario) (monto : Nat) (notificacion pago : Nat) (impugno : Bool) : Nat :=
  if !impugno && enTermino cal 20 notificacion pago then monto - monto * 50 / 100 else monto

/-- Impugnar cuesta el descuento: quien impugna y pierde paga completo, aunque pague el mismo día. -/
theorem impugnar_pierde_el_descuento (cal : Calendario) (m n p : Nat) :
    multaAPagar cal m n p true = m := by simp [multaAPagar]

/-- Quien paga a tiempo sin impugnar paga a lo sumo la mitad más un centavo. -/
theorem pronto_pago_la_mitad (cal : Calendario) (m n p : Nat) (h : enPlazo 20 n p = true) :
    2 * multaAPagar cal m n p false ≤ m + 1 := by
  simp only [multaAPagar, COGEP.plazo_dentro_de_termino cal h, Bool.not_false, Bool.and_self, ite_true]
  omega

/-- El término para impugnar vence antes que el del pronto pago: quien espera a usar el descuento después
de los tres días ya no puede impugnar. -/
theorem primero_vence_la_impugnacion (cal : Calendario) (n i : Nat)
    (h : impugnacionATiempo cal n i = true) : enTermino cal 20 n i = true :=
  COGEP.enTermino_mono_dias cal (by decide) h

/-- Multa en centavos de una sanción del COIP, que la da en porcentaje del salario básico. -/
def multaEnCentavos (s : SancionTransito) (sbu : Nat) : Nat := sbu * s.multa / 100

/-- Con el salario básico de US$ 482, el exceso de velocidad cuesta US$ 482, o US$ 241 con pronto pago, que
puede hacerse el mismo día de la notificación. -/
example : multaEnCentavos (primeraClase .excesoVelocidad) (usd 482) = usd 482 ∧
    multaAPagar (fun _ => true) (usd 482) 0 0 false = usd 241 ∧
    multaAPagar (fun _ => true) (usd 482) 0 20 false = usd 241 ∧
    multaAPagar (fun _ => true) (usd 482) 0 21 false = usd 482 := by decide

/-! ## Art. 182: negarse a la prueba de alcohol -/

/-- Lo que muestra el control. -/
inductive PruebaDeAlcohol where
  /-- Resultado en centésimas de gramo por litro de sangre. -/
  | resultado (nivel : Nat)
  | seNego
  deriving DecidableEq, Repr

/-- Art. 182: la negativa a hacerse los exámenes "será considerada como presunción de estar en el máximo
grado de intoxicación." En la escala del COIP (Art. 385) el grado más alto empieza al pasar de 1,2 gramos;
se usa 1,21. Es una presunción y admite prueba en contrario (I-2221). -/
def nivelConsiderado : PruebaDeAlcohol → Nat
  | .resultado n => n
  | .seNego => 121

/-- Negarse no le ahorra al particular prisión ni multa: ningún resultado lleva más. En puntos es distinto:
el grado más alto no resta ninguno y suspende la licencia sesenta días. -/
theorem negarse_no_ahorra_prision_ni_multa (n : Nat) (s t : SancionTransito)
    (hs : embriaguez (nivelConsiderado (.resultado n)) false = some s)
    (ht : embriaguez (nivelConsiderado .seNego) false = some t) :
    s.prision.max ≤ t.prision.max ∧ s.multa ≤ t.multa := by
  have ht' : t = ⟨⟨30, 30⟩, 300, 0⟩ := by
    have : embriaguez 121 false = some ⟨⟨30, 30⟩, 300, 0⟩ := by decide
    exact Option.some.inj (ht.symm.trans this)
  subst ht'
  simp only [nivelConsiderado, embriaguez] at hs
  by_cases h1 : n < 30 <;> by_cases h2 : n ≤ 80 <;> by_cases h3 : n ≤ 120 <;>
    simp [h1, h2, h3] at hs <;> subst hs <;> decide

end LeyesEcuador.Transito
