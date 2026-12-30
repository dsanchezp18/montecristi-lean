import LeyesEcuador.Basico

/-!
# Forma del fletamento y fletamento por tiempo (Código de Comercio, Arts. 940, 945, 947 y 950 a 962)

Autor: Daniel Sánchez

Los montos están en centavos; el tonelaje, en toneladas de registro bruto.
-/

namespace LeyesEcuador.CodigoComercio.Operaciones

/-! ## Forma y contenido (Arts. 940, 947 y 950) -/

/-- Art. 940: "El contrato de fletamento debe siempre celebrarse por escrito." y esa formalidad "no
se aplicará a los fletamentos de naves de menos de cincuenta toneladas de registro bruto." -/
def formaValida (porEscrito : Bool) (toneladasDeRegistroBruto : Nat) : Bool :=
  porEscrito || decide (toneladasDeRegistroBruto < 50)

example : formaValida false 49 = true ∧ formaValida false 50 = false := by decide

/-- Art. 947: el contrato escrito "debe expresar:" las letras a) a j); la k) admite "Cualquier otra
estipulación en que convengan los contratantes." -/
structure ContratoDeFletamento where
  nave : Bool
  banderaYMatricula : Bool
  partes : Bool
  objeto : Bool
  plazo : Bool
  capitan : Bool
  capacidad : Bool
  cargaYDescarga : Bool
  precio : Bool
  /-- Verdadero también si no se pactó indemnización por demora (I-4602). -/
  demora : Bool
  deriving Repr, DecidableEq

def expresaLoDelArt947 (c : ContratoDeFletamento) : Bool :=
  c.nave && c.banderaYMatricula && c.partes && c.objeto && c.plazo && c.capitan && c.capacidad &&
    c.cargaYDescarga && c.precio && c.demora

/-- Art. 950: "La omisión de buena fe en el contrato de uno o más de los requisitos precedentes no
afectará a la validez del contrato". La omisión de mala fe queda sin regla expresa (I-4400). -/
def omisionNoInvalida (omite buenaFe : Bool) : Bool := !omite || buenaFe

/-- Art. 950: "Si nada se expresare, el fletador podrá emplearla en cualquier actividad lícita acorde
a sus características técnicas." -/
def empleoPermitido (actividadExpresada : Option Nat) (actividad : Nat)
    (licita acordeALaNave : Bool) : Bool :=
  match actividadExpresada with
  | some a => actividad == a && licita && acordeALaNave
  | none => licita && acordeALaNave

/-! ## Subfletamento (Art. 945) -/

/-- Art. 945: puede subfletar "salvo prohibición expresa en el contrato". -/
def puedeSubfletar (prohibido : Bool) : Bool := !prohibido

/-- Art. 945: con fletes insolutos, el fletante acciona contra el subfletador "por la parte del flete
que estuviere aún pendiente de pago." Se toma el menor de lo que se le debe y lo que el subfletador
aún debe (I-4401). -/
def cobroDirectoAlSubfletador (insolutoAlFletante pendienteDelSubfletador : Nat) : Nat :=
  min insolutoAlFletante pendienteDelSubfletador

theorem subfletador_no_paga_dos_veces (i p : Nat) :
    cobroDirectoAlSubfletador i p ≤ p ∧ cobroDirectoAlSubfletador i p ≤ i :=
  ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-! ## Quién paga qué y quién responde (Arts. 951 a 955) -/

inductive Parte where
  | fletante
  | fletador
  deriving Repr, DecidableEq

inductive Gasto where
  | clasificacion
  | remuneracionesYAlimentos
  | seguroDeCascoYMaquinaria
  | reparacionesYRepuestos
  | gestionComercial
  deriving Repr, DecidableEq

/-- Art. 951: "La gestión náutica de la nave corresponde al fletante." Art. 952: paga "los gastos de
la gestión náutica de la nave". Art. 953: el fletador paga "los gastos relacionados o inherentes a la
gestión comercial de la nave." -/
def pagaEnElFletamentoPorTiempo : Gasto → Parte
  | .gestionComercial => .fletador
  | _ => .fletante

/-- Art. 954: el fletador "Responde hasta la culpa leve en el cumplimiento de sus obligaciones, salvo
que se hubiere estipulado otra cosa." -/
inductive Culpa where
  | grave
  | leve
  | levisima
  deriving Repr, DecidableEq

def respondeElFletador (estipulado : Option (List Culpa)) (c : Culpa) : Bool :=
  match estipulado with
  | some culpas => culpas.contains c
  | none => c != .levisima

example : respondeElFletador none .leve = true ∧ respondeElFletador none .levisima = false := by
  decide

/-- Art. 955: el fletante responde de los daños por mal estado y vicio oculto, "a menos que pruebe
que este último no pudo ser advertido empleando una debida diligencia." -/
def fletantePorElEstadoDeLaNave (malEstado vicioOculto pruebaQueNoPodiaAdvertirse : Bool) : Bool :=
  malEstado || (vicioOculto && !pruebaQueNoPodiaAdvertirse)

/-- Art. 955: responde de la culpa náutica, "pero no responde ante el fletador por las actuaciones
del capitán y tripulación en cumplimiento de instrucciones impartidas por el fletador". -/
def fletantePorElCapitan (culpaNautica siguioInstruccionesComerciales : Bool) : Bool :=
  culpaNautica && !siguioInstruccionesComerciales

/-! ## Flete (Arts. 956 a 960) -/

/-- Art. 957: terminación "transcurridos siete días o de acuerdo a los términos del contrato", desde
que el flete debió pagarse. El plazo pactado, si lo hay, desplaza al de siete días (I-4402). -/
def puedeTerminarPorFaltaDePago (plazoPactado : Option Nat) (diasDeAtraso : Nat)
    (comunicaPorEscrito : Bool) : Bool :=
  decide (plazoPactado.getD 7 ≤ diasDeAtraso) && comunicaPorEscrito

example : puedeTerminarPorFaltaDePago none 6 true = false ∧
    puedeTerminarPorFaltaDePago none 7 true = true := by decide

/-- Art. 958: quien termina puede cobrar el flete de las mercancías "hasta concurrencia de lo que el
fletador le adeudare por su respectivo flete." -/
def fleteQueRecibeElFletante (fletePendienteDeLaCarga deudaDelFletador : Nat) : Nat :=
  min fletePendienteDeLaCarga deudaDelFletador

/-- Art. 959: "No se devengará flete por el tiempo en que no sea posible utilizar comercialmente la
nave, salvo que sea por causas imputables al fletador." y "La paralización deberá exceder de
veinticuatro horas". Superadas, se descuenta toda la paralización (I-4403). -/
def horasSinFlete (horasParalizada : Nat) (imputableAlFletador : Bool) : Nat :=
  if !imputableAlFletador && decide (24 < horasParalizada) then horasParalizada else 0

example : horasSinFlete 24 false = 0 ∧ horasSinFlete 25 false = 25 ∧ horasSinFlete 25 true = 0 := by
  decide

/-- Art. 956: a falta de disposición, el flete "Se devengará desde el día en que la nave sea puesta
a disposición del fletador". Art. 960: perdida la nave y "salvo pacto en contrario, el precio del
flete se deberá hasta el día de la pérdida, inclusive." Días devengados. -/
def diasDeFlete (disposicion hasta : Nat) (perdida : Option Nat) : Nat :=
  (match perdida with
    | some p => min p hasta
    | none => hasta) + 1 - disposicion

example : diasDeFlete 1 30 (some 10) = 10 ∧ diasDeFlete 1 30 none = 30 := by decide

/-! ## Restitución (Arts. 961 y 962) -/

/-- Art. 961: se restituye en el lugar estipulado "y, en su defecto, en el puerto de domicilio del
fletante." -/
def puertoDeRestitucion (estipulado : Option Nat) (domicilioDelFletante : Nat) : Nat :=
  estipulado.getD domicilioDelFletante

/-- Art. 962: "el fletador pagará por cada día, durante los primeros quince días de retardo, una
indemnización igual al valor diario que correspondió al contrato"; después, "al menos, el doble de
ese valor diario." Es el mínimo, sin probar perjuicio mayor. -/
def indemnizacionPorRetardo (valorDiario dias : Nat) : Nat :=
  valorDiario * min dias 15 + 2 * valorDiario * (dias - 15)

example : indemnizacionPorRetardo (usd 100) 15 = usd 1500 ∧
    indemnizacionPorRetardo (usd 100) 20 = usd 2500 := by decide

theorem retardo_al_menos_el_valor_diario (v d : Nat) : v * d ≤ indemnizacionPorRetardo v d := by
  have h : v * d = v * min d 15 + v * (d - 15) := by
    rw [← Nat.mul_add]; congr 1; omega
  have h2 : v * (d - 15) ≤ 2 * v * (d - 15) := Nat.mul_le_mul_right _ (by omega)
  unfold indemnizacionPorRetardo; omega

end LeyesEcuador.CodigoComercio.Operaciones
