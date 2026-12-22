import LeyesEcuador.Basico
import LeyesEcuador.CodigoTrabajo.ProteccionMenores
import LeyesEcuador.CodigoTrabajo.Capacidad

/-!
# Prevención de riesgos, higiene y seguridad (Código del Trabajo, Arts. 412, 415, 417, 419, 421, 429, 430, 431, 434 y 439)

Autor: Daniel Sánchez

Las cifras del Capítulo V del Título de los riesgos del trabajo: la ficha de
salud, la altura de los andamios, el peso máximo de la carga manual, la
vigencia del certificado médico de los pescadores, las dosis de suero
antiofídico, el botiquín, la enfermería y el servicio médico según el número de
trabajadores, el peso que se marca en los fardos, el reglamento de higiene y
las deformaciones estéticas. Un año tiene 365 días (I-02).

Quedan sin regla que se pueda calcular los demás artículos del capítulo
(410, 411, 412 salvo el numeral 5, 413, 416, 418, 420, 423, 424, 426 a 428,
432 y 433): declaran obligaciones sin cifra, describen trámites o dejan la
medida a la autoridad. Los Arts. 414, 425, 435 y 436 están en
`ComisionesYPrevencion.lean`. Los Arts. 437 y 438, con el cuadro de valoración
que Lexis no copia, están en `CuadroValorativo.lean` (I-193).

Las lecturas que el texto no fija son I-193 a I-199 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 412, numeral 5: ficha de salud -/

/-- Art. 412, numeral 5: la resistencia del trabajador a obtener la ficha de
salud "constituye justa causa para la terminación del contrato de trabajo,
siempre que hubieren decurrido treinta días desde la fecha en que se le
notificare al trabajador, por medio de la inspección del trabajo, para la
obtención de la ficha". Bastan los treinta días cumplidos (I-194). -/
def terminacionPorFichaDeSalud (resistencia : Bool) (diasDesdeNotificacion : Nat) : Bool :=
  resistencia && 30 ≤ diasDesdeNotificacion

/-- Sin resistencia no hay causa, pasen los días que pasen. -/
theorem sin_resistencia_no_hay_causa (d : Nat) :
    terminacionPorFichaDeSalud false d = false := rfl

/-- Con resistencia, la causa existe desde el día treinta y no antes. -/
example : terminacionPorFichaDeSalud true 29 = false ∧
    terminacionPorFichaDeSalud true 30 = true := by decide

/-! ## Art. 415: andamios -/

/-- Art. 415: "Los andamios de altura superior a tres metros" deben estar
provistos, "a cada lado, de un pasamano de defensa de noventa centímetros o más
de altura." Alturas en centímetros; el andamio de trescientos centímetros
exactos no la supera (I-195). -/
def andamioConforme (alturaCm pasamanoLadoACm pasamanoLadoBCm : Nat) : Bool :=
  alturaCm ≤ 300 || (90 ≤ pasamanoLadoACm && 90 ≤ pasamanoLadoBCm)

/-- Un andamio bajo no necesita pasamanos. -/
theorem andamio_bajo_sin_pasamano (alturaCm a b : Nat) (h : alturaCm ≤ 300) :
    andamioConforme alturaCm a b = true := by
  simp [andamioConforme, h]

/-- Un andamio alto con un solo lado protegido no cumple. -/
example : andamioConforme 400 90 0 = false := by decide

/-! ## Art. 417: carga manual -/

/-- Art. 417: "Queda prohibido el transporte manual" de "sacos, fardos o bultos
de cualquier naturaleza cuyo peso de carga sea superior a 175 libras." Y "se
podrán establecer límites máximos inferiores a 175 libras" por reglamento. Peso
permitido para quien carga, sin distinción de edad ni sexo. -/
def cargaManualPermitida (libras : Nat) (limiteReglamentario : Option Nat) : Bool :=
  libras ≤ 175 && (match limiteReglamentario with
    | none => true
    | some limite => libras ≤ limite)

/-- Un reglamento solo puede bajar el tope: con límite o sin él, nunca se
permite más de 175 libras. -/
theorem carga_nunca_pasa_175 (libras : Nat) (l : Option Nat)
    (h : cargaManualPermitida libras l = true) : libras ≤ 175 := by
  cases l <;> simp only [cargaManualPermitida, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega

/-- El tope general se suma al límite por sexo y edad de los menores y de las
mujeres: la carga debe respetar ambos (I-196). -/
def cargaManualPermitidaA (sexo : Sexo) (edad libras : Nat) : Bool :=
  cargaManualPermitida libras none && cargaPermitida sexo edad libras

/-- Quien carga conforme a la regla por sexo y edad y no pasa de 175 libras
cumple ambas. -/
theorem carga_a_cumple_ambas (s : Sexo) (e l : Nat)
    (h : cargaManualPermitidaA s e l = true) :
    l ≤ 175 ∧ cargaPermitida s e l = true := by
  simp only [cargaManualPermitidaA, cargaManualPermitida, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.2⟩

/-! ## Arts. 419 y 421: certificado médico de los pescadores -/

/-- Art. 419: "Ninguna persona podrá ser empleada a bordo de un barco de pesca,
en cualquier calidad, si no presenta un certificado médico que pruebe su
aptitud física para el trabajo marítimo en que vaya a ser empleado." -/
def puedeEmplearseEnBarcoDePesca (certificadoVigente : Bool) : Bool := certificadoVigente

/-- Art. 421: "En el caso de personas menores de 21 años, el certificado médico
será válido durante un año a partir de la fecha que fue expedido." Y "cuando se
trate de personas que hayan alcanzado la edad de 21 años el certificado médico
será válido por dos años." Días de validez según la edad al expedirse (I-197). -/
def validezDelCertificadoDias (edadAlExpedirse : Nat) : Nat :=
  if edadAlExpedirse < 21 then 365 else 2 * 365

/-- Art. 421: "Si el período de validez del certificado expirara durante una
travesía, el certificado seguirá siendo válido hasta el fin de la misma." -/
def certificadoVigente (edadAlExpedirse diasDesdeLaExpedicion : Nat)
    (expiraDuranteLaTravesia : Bool) : Bool :=
  diasDesdeLaExpedicion ≤ validezDelCertificadoDias edadAlExpedirse || expiraDuranteLaTravesia

/-- Los mayores de 21 años tienen el doble de validez que los menores. -/
theorem validez_doble_desde_21 (e : Nat) (h : 21 ≤ e) :
    validezDelCertificadoDias e = 2 * validezDelCertificadoDias 20 := by
  have : ¬ e < 21 := by omega
  simp [validezDelCertificadoDias, this]

/-- Un certificado de un menor de 21 años vencido al año solo sirve si la
travesía lo alcanzó. -/
example : certificadoVigente 20 366 false = false ∧ certificadoVigente 20 366 true = true := by
  decide

/-- Art. 422: "Los exámenes médicos exigidos por los artículos anteriores no
deberán ocasionar gasto alguno a los pescadores." Gasto que corre a cargo del
pescador por el examen. -/
def gastoDelPescadorPorExamen : Centavos := 0

/-! ## Art. 429: suero antiofídico -/

/-- Art. 429: los dueños o tenedores de propiedades agrícolas o de empresas con
trabajos al aire libre en zonas tropicales o subtropicales "están obligados a
disponer de no menos de seis dosis de suero antiofídico". -/
def suerosSuficientes (dosis : Nat) : Bool := 6 ≤ dosis

/-! ## Art. 430: botiquín, enfermería y servicio médico -/

/-- Qué debe tener el empleador según su número de trabajadores (Art. 430):
botiquín siempre; local de enfermería con "veinticinco o más trabajadores";
servicio médico permanente con "más de cien trabajadores". El número es el del
empleador (I-198). -/
structure ServiciosDeSalud where
  botiquin : Bool
  enfermeria : Bool
  servicioMedicoPermanente : Bool
  deriving Repr, DecidableEq

/-- Art. 430, numerales 1 y 2: "Todo empleador conservará en el lugar de trabajo
un botiquín". "Si el empleador tuviera veinticinco o más trabajadores,
dispondrá, además de un local destinado a enfermería". "El empleador que
tuviere más de cien trabajadores establecerá en el lugar de trabajo" un
"servicio médico permanente". -/
def serviciosRequeridos (trabajadores : Nat) : ServiciosDeSalud where
  botiquin := true
  enfermeria := 25 ≤ trabajadores
  servicioMedicoPermanente := 100 < trabajadores

/-- Quien debe tener servicio médico permanente debe tener también enfermería. -/
theorem servicio_medico_implica_enfermeria (n : Nat)
    (h : (serviciosRequeridos n).servicioMedicoPermanente = true) :
    (serviciosRequeridos n).enfermeria = true := by
  simp only [serviciosRequeridos, decide_eq_true_eq] at h ⊢
  omega

/-- Con cien trabajadores justos hay enfermería pero no servicio médico. -/
example : serviciosRequeridos 100 = ⟨true, true, false⟩ := by decide

/-! ## Art. 431: peso en los fardos -/

/-- Art. 431: quien remite o transporta por mar o vía navegable interior "está
obligado a marcar el peso bruto de todo fardo u objeto que tenga más de mil
kilogramos (una tonelada métrica)". -/
def debeMarcarElPeso (kilogramos : Nat) : Bool := 1000 < kilogramos

/-! ## Art. 434: reglamento de higiene y seguridad -/

/-- Art. 434: "En todo medio colectivo y permanente de trabajo que cuente con
más de diez trabajadores, los empleadores están obligados a elaborar" un
reglamento de higiene y seguridad. -/
def reglamentoDeHigieneObligatorio (trabajadores : Nat) : Bool := 10 < trabajadores

/-- Art. 434: el reglamento "será renovado cada dos años". Está vigente hasta
cumplirse los dos años de su aprobación (I-199). -/
def reglamentoDeHigieneVigente (diasDesdeLaAprobacion : Nat) : Bool :=
  diasDesdeLaAprobacion ≤ 2 * 365

/-- Entre once y veinticuatro trabajadores hay reglamento de higiene pero no
local de enfermería. -/
theorem reglamento_sin_enfermeria (n : Nat) (h1 : 11 ≤ n) (h2 : n ≤ 24) :
    reglamentoDeHigieneObligatorio n = true ∧ (serviciosRequeridos n).enfermeria = false := by
  simp only [reglamentoDeHigieneObligatorio, serviciosRequeridos, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

/-! ## Art. 439: deformaciones estéticas -/

/-- Art. 439: "Las deformaciones puramente estéticas, según su carácter, serán
indemnizadas sólo en el caso de que en alguna forma disminuyan la capacidad para
el trabajo de la persona lesionada". -/
def deformacionEsteticaIndemnizable (disminuyeLaCapacidad : Bool) : Bool := disminuyeLaCapacidad

end LeyesEcuador.CodigoTrabajo
