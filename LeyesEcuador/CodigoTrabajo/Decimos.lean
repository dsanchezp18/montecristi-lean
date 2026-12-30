import LeyesEcuador.CodigoTrabajo.Remuneraciones
import LeyesEcuador.CodigoTrabajo.Salarios
import LeyesEcuador.Acuerdos.SalarioBasico

/-!
# Décimo tercero y décimo cuarto: base, fechas y garantías (Código del Trabajo, Arts. 111 a 115)

Autor: Daniel Sánchez

`Remuneraciones.lean` calcula el décimo tercero (Art. 111) y el décimo cuarto
(Art. 113). Aquí van la base de cálculo del Art. 95, las fechas de pago
acumulado, quiénes lo reciben, a qué efectos no cuentan y a quiénes excluye
el Art. 115.

Una fecha se escribe como mes y día. El Art. 113 mide el décimo cuarto con la
remuneración básica unificada, referente que el Art. 130 prohíbe para
reajustar ingresos: ver I-94.

La ley de alivio por El Niño (R.O.-7S. 439, 30-XII-2026) quitó del Art. 112 los
aportes al IESS. Los décimos aportan por lo devengado desde el 1 de enero de
2027 (ver `LssPrestacionesYTransicion.lean`).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-- `(mes, dia)` no es posterior a `(limiteMes, limiteDia)` dentro del mismo
año. -/
def fechaNoPosterior (mes dia limiteMes limiteDia : Nat) : Bool :=
  mes < limiteMes || (mes == limiteMes && dia ≤ limiteDia)

/-! ## Art. 111: décima tercera remuneración -/

/-- Art. 111, inciso 2: "A pedido escrito de la trabajadora o el trabajador,
este valor podrá recibirse de forma acumulada, hasta el veinte y cuatro de
diciembre de cada año." -/
def decimoTerceroAcumuladoEnPlazo (mes dia : Nat) : Bool :=
  fechaNoPosterior mes dia 12 24

/-- Art. 111, inciso 3: "La remuneración a que se refiere el inciso anterior se
calculará de acuerdo a lo dispuesto en el artículo 95 de este Código." La base
es la remuneración del Art. 95 de cada mes. -/
def decimoTerceroSegunArt95 (mensuales : List Retribuciones) : Centavos :=
  decimoTerceroAcumulado (mensuales.map remuneracionArt95)

/-- El décimo tercero no incluye lo que el Art. 95 exceptúa: el décimo cuarto,
las utilidades ni el fondo de reserva mensual aumentan su base. -/
theorem decimo_tercero_sin_exceptuados (r : Retribuciones) (x : Centavos) :
    decimoTerceroSegunArt95 [{ r with decimoCuarta := x }] = decimoTerceroSegunArt95 [r] ∧
    decimoTerceroSegunArt95 [{ r with utilidadesLegales := x }] =
      decimoTerceroSegunArt95 [r] ∧
    decimoTerceroSegunArt95 [{ r with fondoDeReservaMensual := x }] =
      decimoTerceroSegunArt95 [r] :=
  ⟨rfl, rfl, rfl⟩

example : decimoTerceroAcumuladoEnPlazo 12 24 = true := by decide
example : decimoTerceroAcumuladoEnPlazo 12 25 = false := by decide
example : decimoTerceroAcumuladoEnPlazo 3 30 = true := by decide

/-! ## Art. 112: exclusión de la decimotercera remuneración -/

/-- Art. 112: "El goce de la decimotercera remuneración no se considerará como
parte de la remuneración anual para" cinco efectos: "la determinación del fondo
de reserva y Jubilación, ni para el pago de las indemnizaciones y vacaciones
prescritas en este Código, ni para el cálculo del impuesto a la renta del
trabajo." Hasta la reforma de diciembre de 2026 también excluía los aportes al
IESS. -/
def decimoTerceroComputaPara : Efecto → Bool
  | .aporteIess => true
  | _ => false

/-- De los seis efectos, el décimo tercero solo cuenta para los aportes al IESS. -/
theorem decimo_tercero_solo_para_aportes (e : Efecto) :
    decimoTerceroComputaPara e = true ↔ e = .aporteIess := by
  cases e <;> decide

/-- La remuneración del Art. 95, base de las indemnizaciones, ya lo excluye. -/
theorem decimo_tercero_fuera_de_indemnizaciones (r : Retribuciones) (x : Centavos) :
    remuneracionArt95 { r with decimoTercera := x } = remuneracionArt95 r := rfl

/-! ## Art. 113: décima cuarta remuneración -/

/-- Las regiones del Art. 113. -/
inductive Region where
  | costa
  | insular
  | sierra
  | amazonica
  deriving Repr, DecidableEq

/-- Art. 113, inciso 2: "A pedido escrito de la trabajadora o el trabajador,
este valor podrá recibirse de forma acumulada, hasta el 15 de marzo en las
regiones de la Costa e Insular, y hasta el 15 de agosto en las regiones de la
Sierra y Amazónica." Fecha límite como (mes, día). -/
def fechaLimiteDecimoCuarto : Region → Nat × Nat
  | .costa => (3, 15)
  | .insular => (3, 15)
  | .sierra => (8, 15)
  | .amazonica => (8, 15)

def decimoCuartoAcumuladoEnPlazo (r : Region) (mes dia : Nat) : Bool :=
  fechaNoPosterior mes dia (fechaLimiteDecimoCuarto r).1 (fechaLimiteDecimoCuarto r).2

/-- Quién cobra el décimo cuarto. -/
inductive Perceptor where
  | trabajador
  | jubiladoDelEmpleador
  | jubiladoDelIess
  | pensionistaDelSeguroMilitar
  | pensionistaDePolicia
  deriving Repr, DecidableEq

/-- Art. 113, inciso 3: "La bonificación a la que se refiere el inciso anterior
se pagará también a los jubilados por sus empleadores, a los jubilados del
IESS, pensionistas del Seguro Militar y de la Policía Nacional." -/
def percibeDecimoCuarto : Perceptor → Bool := fun _ => true

/-- Art. 113, inciso 4: "Si un trabajador, por cualquier causa, saliere o fuese
separado de su trabajo antes de las fechas mencionadas, recibirá la parte
proporcional de la décima cuarta remuneración al momento del retiro o
separación." La parte proporcional es la de los días trabajados (I-14). -/
def decimoCuartoAlSalir (salarioBasico : Centavos) (diasTrabajados : Nat) : Centavos :=
  decimoCuarto salarioBasico diasTrabajados

/-- Quien sale a los 180 días cobra la mitad del básico. -/
example : decimoCuartoAlSalir (usd 482) 180 = usd 241 := by decide

example : decimoCuartoAcumuladoEnPlazo .costa 3 15 = true := by decide
example : decimoCuartoAcumuladoEnPlazo .costa 3 16 = false := by decide
example : decimoCuartoAcumuladoEnPlazo .sierra 8 15 = true := by decide
example : decimoCuartoAcumuladoEnPlazo .sierra 8 16 = false := by decide
example : decimoCuartoAcumuladoEnPlazo .sierra 3 16 = true := by decide

/-- Con el básico de 2026 (acuerdo MDT-2025-195), un año completo da
US$ 482,00. -/
example : (Acuerdos.salarioBasico 2026).map (decimoCuarto · 360) = some (usd 482) := by
  decide

/-- Todos los perceptores cobran el décimo cuarto. -/
theorem todos_perciben (p : Perceptor) : percibeDecimoCuarto p = true := rfl

/-! ## Art. 114: garantía de la decimocuarta remuneración -/

/-- Art. 114: "La remuneración establecida en el artículo precedente gozará de
las mismas garantías señaladas en el artículo 112 de este Código." -/
def decimoCuartoComputaPara : Efecto → Bool := decimoTerceroComputaPara

/-- El décimo cuarto y el tercero cuentan para lo mismo: solo para los aportes. -/
theorem decimo_cuarto_como_tercero (e : Efecto) :
    decimoCuartoComputaPara e = decimoTerceroComputaPara e := rfl

/-! ## Art. 115: exclusión de operarios y aprendices -/

/-- Art. 115: "Quedan excluidos de las gratificaciones a las que se refiere
este parágrafo, los operarios y aprendices de artesanos." -/
def tieneDerechoADecimos (esOperarioOAprendizDeArtesano : Bool) : Bool :=
  !esOperarioOAprendizDeArtesano

theorem operario_de_artesano_sin_decimos : tieneDerechoADecimos true = false := rfl

end LeyesEcuador.CodigoTrabajo
