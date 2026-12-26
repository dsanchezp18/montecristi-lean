import LeyesEcuador.Acuerdos.SalarioBasico
import LeyesEcuador.COGEP.Terminos

/-!
# Facilidades de pago (Código Orgánico Administrativo, Arts. 273 a 278)

Autor: Daniel Sánchez

Cuándo se puede pagar por partes una deuda con la administración, con qué garantía, en cuánto tiempo
y qué pasa si se incumple. Los Arts. 274, 275, 276 y 278 tienen el texto del 13 de octubre de 2025,
y el Art. 277, el del 25 de marzo de 2024.

La regla cambia según el tamaño de la deuda: el límite son cien salarios básicos de capital.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

/-! ## Arts. 273 a 275: solicitud -/

/-- Art. 273: quien no tiene la competencia remite la solicitud "en el término de tres días". -/
def terminoParaRemitirLaSolicitud : Nat := 3

/-- Art. 274: se puede solicitar "A partir de la notificación con el requerimiento de pago
voluntario", y no "mientras se encuentre en curso la etapa de remate de los bienes embargados". Sin
postores y cerrada esa etapa, se puede volver a pedir (I-2019). -/
def puedePedirFacilidades (requerimientoNotificado remateEnCurso : Bool) : Bool :=
  requerimientoNotificado && !remateEnCurso

/-- Art. 274: iniciado el cobro, "la determinación de la obligación incluirá los gastos en los que
haya incurrido la administración pública hasta la fecha de la petición". -/
def obligacionAlPedirFacilidades (deuda gastos : Nat) (cobroIniciado : Bool) : Nat :=
  if cobroIniciado then deuda + gastos else deuda

/-- Art. 275: "Se requerirá garante o fiador únicamente cuando la garantía para la obligación no sea
suficiente." -/
def necesitaGarante (garantiaSuficiente : Bool) : Bool := !garantiaSuficiente

/-! ## Art. 276: restricciones -/

/-- Solicitud de facilidades, con montos en centavos. -/
structure SolicitudDeFacilidades where
  capital : Nat
  /-- Salario básico unificado vigente. -/
  sbu : Nat
  garantiaSuficiente : Bool
  /-- Si ofrece garante o fiador, si es idóneo. -/
  garanteIdoneo : Option Bool
  /-- Solo ofrece débitos automáticos. -/
  soloDebitoAutomatico : Bool
  cuota : Nat
  /-- Ingresos en el mismo período de la cuota. -/
  ingresos : Nat
  /-- Veces que ya se concedieron facilidades por la misma obligación. -/
  concesionesPrevias : Nat
  /-- Incumplió el convenio anterior y paga esta parte del capital para la última facilidad. -/
  pagoTrasIncumplir : Nat
  alteraLaPrelacion : Bool
  riesgoOstensible : Bool
  /-- La acreedora es una entidad financiera pública, también en liquidación. -/
  financieraPublica : Bool
  deriving Repr, DecidableEq

/-- El capital pasa de "cien salarios básicos unificados del trabajador en general" (Art. 276). -/
def deudaGrande (s : SolicitudDeFacilidades) : Bool := decide (100 * s.sbu < s.capital)

/-- En 2026 el límite es de US$ 48.200 de capital. -/
example : (Acuerdos.salarioBasico 2026).map (100 * ·) = some (usd 48200) := by decide

/-- Art. 276, números 1 a 3. Deuda "superior a cien salarios básicos": la garantía por la diferencia
debe ser "suficiente o adecuada". Deuda "igual o menor a cien salarios básicos": si hay garante, debe
ser idóneo; si "únicamente se ha ofertado mecanismos automatizados de débito", la cuota no puede
superar "el 50% de los ingresos de la o del deudor en el mismo periodo". Sin garantía suficiente
hace falta un garante idóneo (Art. 275) o el débito automático que admite el número 3. -/
def respaldoAceptable (s : SolicitudDeFacilidades) : Bool :=
  if deudaGrande s then s.garantiaSuficiente
  else
    (!necesitaGarante s.garantiaSuficiente || s.garanteIdoneo == some true ||
      s.soloDebitoAutomatico) &&
    s.garanteIdoneo.getD true && (!s.soloDebitoAutomatico || decide (s.cuota * 2 ≤ s.ingresos))

/-- Art. 278: tras incumplir, cabe "por una última vez a otra facilidad de pago, con el pago de un
monto que represente al menos el diez por ciento del capital adeudado". -/
def pagaElDiezPorCiento (s : SolicitudDeFacilidades) : Bool :=
  decide (s.capital * 10 ≤ s.pagoTrasIncumplir * 100)

/-- Art. 276, número 4: no caben si las obligaciones "ya han sido objeto de concesión de facilidades
de pago". Las excepciones son dos: la última facilidad del Art. 278, y las entidades financieras
públicas, que pueden dar "de manera excepcional y por única vez, un convenio de pago adicional".
La salvedad de las financieras se
aplica solo a este número, y cada una sirve para una sola segunda vez (I-2020). -/
def concesionesPermiten (s : SolicitudDeFacilidades) : Bool :=
  decide (s.concesionesPrevias = 0) ||
    (decide (s.concesionesPrevias = 1) && (pagaElDiezPorCiento s || s.financieraPublica))

/-- Art. 276, números 5 y 6: tampoco si se pretende "alterar la prelación de créditos del régimen
común" o si la concesión incrementa "de manera ostensible el riesgo de no poder efectuarse la
recuperación". -/
def facilidadesProceden (s : SolicitudDeFacilidades) : Bool :=
  respaldoAceptable s && concesionesPermiten s && !s.alteraLaPrelacion && !s.riesgoOstensible

/-- Nadie obtiene una tercera facilidad por la misma deuda. -/
theorem no_hay_tercera_facilidad (s : SolicitudDeFacilidades) (h : 2 ≤ s.concesionesPrevias) :
    facilidadesProceden s = false := by
  have h0 : s.concesionesPrevias ≠ 0 := by omega
  have h1 : s.concesionesPrevias ≠ 1 := by omega
  simp [facilidadesProceden, concesionesPermiten, h0, h1]

/-- Una deuda de US$ 5.000 con débito automático de US$ 300 al mes. Con ingresos de US$ 600 se
acepta; con US$ 599, no. -/
example :
    facilidadesProceden ⟨usd 5000, usd 482, false, none, true, usd 300, usd 600, 0, 0, false, false,
      false⟩ = true ∧
    facilidadesProceden ⟨usd 5000, usd 482, false, none, true, usd 300, usd 599, 0, 0, false, false,
      false⟩ = false := by decide

/-- La misma deuda sin garantía suficiente, sin garante y sin débito automático no se acepta; con un
garante idóneo, sí. -/
example :
    facilidadesProceden ⟨usd 5000, usd 482, false, none, false, usd 300, usd 600, 0, 0, false,
      false, false⟩ = false ∧
    facilidadesProceden ⟨usd 5000, usd 482, false, some true, false, usd 300, usd 600, 0, 0, false,
      false, false⟩ = true := by decide

/-- Un centavo sobre los cien salarios básicos cambia la regla: el débito automático ya no sirve y
hace falta una garantía suficiente. -/
example :
    facilidadesProceden ⟨usd 48200, usd 482, false, none, true, usd 300, usd 900, 0, 0, false, false,
      false⟩ = true ∧
    facilidadesProceden ⟨usd 48200 + 1, usd 482, false, none, true, usd 300, usd 900, 0, 0, false,
      false, false⟩ = false := by decide

/-! ## Art. 277: plazos -/

/-- Art. 277: aceptada la petición, se paga "en diez días la cantidad ofrecida al contado". Se
cuentan como hábiles (I-2003). -/
def pagoAlContadoATiempo (cal : COGEP.Calendario) (notificacion pago : Nat) : Bool :=
  COGEP.enTermino cal 10 notificacion pago

/-- Quién fija el plazo máximo de las cuotas. -/
inductive RegimenDelPlazo where
  | general
  /-- Entidad financiera pública, con los meses de su normativa interna. -/
  | financieraPublica (maximoInterno : Nat)
  /-- Otra ley prevé un régimen distinto. -/
  | leyEspecial (maximo : Nat)
  deriving Repr, DecidableEq

/-- Art. 277: las cuotas van "en plazos que no excedan de veinte y cuatro meses contados desde la
fecha de notificación de la resolución", "salvo que haya previsto un régimen distinto en la ley". Las
entidades financieras públicas "podrán no atender el plazo máximo" y fijar "sus propios plazos
máximos de conformidad con la normativa interna". La Corte Constitucional desestimó la demanda contra
los veinticuatro meses en la sentencia 71-22-IN/26. -/
def mesesMaximos : RegimenDelPlazo → Nat
  | .general => 24
  | .financieraPublica m | .leyEspecial m => m

def plazoDeFacilidadesValido (r : RegimenDelPlazo) (meses : Nat) : Bool :=
  decide (meses ≤ mesesMaximos r)

example : plazoDeFacilidadesValido .general 24 = true ∧ plazoDeFacilidadesValido .general 25 = false :=
  by decide

/-- Art. 277: los créditos para desarrollo productivo agrícola, pecuario, silvícola, de pesca
artesanal y acuícola "podrán considerar un período de gracia mínimo de 12 meses". Si se concede
gracia, dura al menos eso (I-2021). -/
def graciaProductivaValida (mesesDeGracia : Nat) : Bool :=
  decide (mesesDeGracia = 0) || decide (12 ≤ mesesDeGracia)

/-! ## Art. 278: efectos -/

/-- Estado de la solicitud de facilidades. -/
inductive EstadoDeLaSolicitud where
  | enTramite
  | negada
  | concedida
  | incumplida
  deriving Repr, DecidableEq

/-- Art. 278: presentada la solicitud, "no se puede iniciar el procedimiento de ejecución coactiva o
se debe suspender hasta la resolución". Admitida, hay "suspensión del procedimiento administrativo
hasta la fecha de pago íntegro de la obligación". Si es desechada o si se infringe lo acordado, el
cobro sigue. -/
def cobroDetenido : EstadoDeLaSolicitud → Bool
  | .enTramite | .concedida => true
  | .negada | .incumplida => false

/-- Art. 278: concedidas las facilidades, se suspenden las medidas cautelares "siempre y cuando
existan otras garantías suficientes que cubran el monto total de la obligación". -/
def medidasSeSuspenden (e : EstadoDeLaSolicitud) (otrasGarantias obligacion : Nat) : Bool :=
  decide (e = .concedida) && decide (obligacion ≤ otrasGarantias)

/-- Art. 278: incumplido el convenio, el saldo se cobra "sin que pueda alegarse prescripción por
haberse suspendido el transcurso del tiempo por la concesión de facilidades de pago". Días que
cuentan para la prescripción. -/
def diasQueCuentanParaPrescribir (transcurridos conFacilidades : Nat) : Nat :=
  transcurridos - conFacilidades

example : diasQueCuentanParaPrescribir 1000 400 = 600 := by decide

end LeyesEcuador.COA
