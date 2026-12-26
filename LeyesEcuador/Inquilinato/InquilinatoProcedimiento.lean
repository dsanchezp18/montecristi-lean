import LeyesEcuador.COGEP.Demanda
import LeyesEcuador.COOTAD.PredialMunicipal
import LeyesEcuador.Inquilinato.InquilinatoSubarriendo

/-!
# Juicio, apelación y prescripción (Ley de Inquilinato, Arts. 42, 47, 48, 50, 52, 53, 59 y 61)

Autor: Daniel Sánchez

Art. 50:

> Las acciones y derechos que esta Ley reconoce al arrendador y al arrendatario,
> derivados de las obligaciones y sanciones establecidas en esta Ley, prescriben en el plazo de
> dos años, contado desde que la respectiva obligación se hizo exigible.

El COGEP (R.O.-S. 506, 22-V-2015) no derogó la parte procesal de esta ley: la reescribió en sus
Arts. 19, 29, 42, 43, 45 a 48 y 51, y llevó las controversias al procedimiento sumario. La reforma
del R.O.-7S. 433, 21-XII-2026, derogó después los Arts. 43, 44, 54, 55, 57, 60 y 62. Aquí están las
reglas procesales que quedan.

Lean prueba que la cuantía de esta ley no pasa de la del COGEP, que el depósito judicial evita la
causal de falta de pago y que la prescripción es la misma para las dos partes.
-/

namespace LeyesEcuador.Inquilinato

open COGEP (Calendario enTermino semanaHabil Fecha ultimoDiaDelPlazo cuantiaDeArrendamiento)

/-! ## Art. 42: apelar cuando se deben pensiones -/

/-- Art. 42: la consignación previa no se exige "en contratos de arrendamiento cuyas pensiones
mensuales no excedan del veinte por ciento de la remuneración básica unificada". -/
def exentoDeConsignar (pension salarioBasico : Nat) : Bool :=
  decide (pension * 100 ≤ salarioBasico * 20)

/-- Con el salario básico de 2026, están exentos los arriendos de hasta US$ 96,40 al mes. -/
example : (Acuerdos.salarioBasico 2026).map (exentoDeConsignar 9640) = some true ∧
    (Acuerdos.salarioBasico 2026).map (exentoDeConsignar 9641) = some false := by decide

/-- Art. 42: el inquilino demandado por la letra a) del Art. 30 "no podrá apelar del fallo que le
condene, sin que previamente consigne el valor de las pensiones de arrendamiento que se hallare
adeudando a la fecha de expedición de la sentencia". Lectura literal, que la Corte
Constitucional condicionó. -/
def apelaSegunElTexto (porFaltaDePago exento : Bool) (adeudado consignadoAntes : Nat) : Bool :=
  !porFaltaDePago || exento || decide (adeudado ≤ consignadoAntes)

/-- Lo que consignó el inquilino después de la orden del tribunal: día y monto. -/
structure Consignacion where
  dia : Nat
  monto : Nat
  deriving Repr, DecidableEq

/-- Art. 42 con la condición de la sentencia 007-15-SCN-CC: la apelación se admite sin
consignar, el tribunal superior ordena consignar lo que fija la sentencia de primera instancia y
el recurso queda desierto si no se consigna en el término que da, de quince días como máximo. La
Corte dictó la condición para el inciso tercero de entonces; se aplica a la misma regla, hoy en
el inciso segundo (I-3321). Quien está exento no la necesita. -/
def apelacionSigue (cal : Calendario) (porFaltaDePago exento : Bool) (adeudado : Nat)
    (diasQueDaElTribunal orden : Nat) (c : Option Consignacion) : Bool :=
  !porFaltaDePago || exento ||
    c.any (fun c => decide (adeudado ≤ c.monto) &&
      enTermino cal (min 15 diasQueDaElTribunal) orden c.dia)

/-- Debe US$ 900. No consigna antes de apelar, lo que el texto castiga con perder el recurso; con
la condición de la Corte, consigna al décimo día hábil de la orden y el recurso sigue. -/
example : apelaSegunElTexto true false (usd 900) 0 = false ∧
    apelacionSigue (semanaHabil []) true false (usd 900) 15 0 (some ⟨14, usd 900⟩) = true ∧
    apelacionSigue (semanaHabil []) true false (usd 900) 15 0 (some ⟨22, usd 900⟩) = false ∧
    apelacionSigue (semanaHabil []) true false (usd 900) 15 0 none = false := by decide

/-- Consignar el mismo día de la orden mantiene el recurso. -/
example : apelacionSigue (semanaHabil []) true false (usd 900) 15 0 (some ⟨0, usd 900⟩) = true := by
  decide

/-- Fuera de la falta de pago, nadie consigna para apelar. -/
theorem otras_causales_sin_consignar (cal : Calendario) (e : Bool) (a d o : Nat)
    (c : Option Consignacion) :
    apelacionSigue cal false e a d o c = true ∧ apelaSegunElTexto false e a 0 = true := by
  simp [apelacionSigue, apelaSegunElTexto]

/-! ## Art. 47: documentos de la demanda -/

/-- Lo que el arrendador acompaña a su demanda. -/
structure Documentos where
  certificadoDelCanon : Bool
  declaratoriaDeInscripcion : Bool
  contratoRegistrado : Bool
  declaracionJuramentada : Bool
  deriving Repr, DecidableEq

/-- Art. 47: el arrendador "no podrá demandar al inquilino sin acompañar a su demanda el
certificado de fijación del canon otorgado por la Oficina de Registro de Arrendamientos o de la
declaratoria de inscripción a que se refiere el Art. 9", y adjunta "el contrato de arrendamiento
registrado o la respectiva declaración juramentada que se realizará en cualquier momento ante
Notario". -/
def demandaAdmisible (d : Documentos) : Bool :=
  (d.certificadoDelCanon || d.declaratoriaDeInscripcion) &&
    (d.contratoRegistrado || d.declaracionJuramentada)

/-- El arrendador de un contrato verbal, al que la autoridad no le ha dado el certificado, puede
demandar con la declaratoria de inscripción y su declaración juramentada. -/
example : demandaAdmisible ⟨false, true, false, true⟩ = true ∧
    demandaAdmisible ⟨false, false, true, true⟩ = false := by decide

/-! ## Art. 48: oposición al desahucio por demolición o por venta -/

inductive CasoDeOposicion where
  | demolicion
  | traspaso
  deriving Repr, DecidableEq

inductive Defensa where
  | localFueraDeLaDemolicion
  | masDeUnMesDesdeElTraspaso
  /-- Contrato por escrito y registrado, conforme al Art. 29. -/
  | contratoConformeAlArt29
  | excepcionPrevia
  | otra
  deriving Repr, DecidableEq

/-- Art. 48: en la demolición, la oposición solo puede fundarse "en el hecho de que el local
arrendado no esté comprendido en la parte del edificio cuya demolición ha sido autorizada". En el
traspaso, en "haber transcurrido más de un mes desde el traspaso de dominio o en haber celebrado
el contrato de arrendamiento conforme con el artículo 29". En los dos, "también se podrán deducir
excepciones previas". Con otra defensa "se procederá al lanzamiento". -/
def defensaAdmitida : CasoDeOposicion → Defensa → Bool
  | _, .excepcionPrevia => true
  | .demolicion, .localFueraDeLaDemolicion => true
  | .traspaso, .masDeUnMesDesdeElTraspaso => true
  | .traspaso, .contratoConformeAlArt29 => true
  | _, _ => false

/-- El Art. 48 admite oponer a la venta un contrato registrado ante notario (Art. 29); el Art. 31
solo respeta el de escritura pública inscrita en el Registro de la Propiedad. -/
theorem oposicion_mas_amplia_que_el_respeto :
    defensaAdmitida .traspaso .contratoConformeAlArt29 = true ∧
      respetadoPorElTitulo false false = false := by decide

/-- Qué contrato resiste la venta. El de escritura pública inscrita se respeta siempre (Art. 31). El
registrado ante notario resiste si el inquilino lo opone al desahucio (Art. 48): sin ese efecto, la
defensa que el artículo admite no serviría de nada (I-3322). -/
def resisteLaVenta (escrituraPublica inscrita conformeAlArt29 seOpuso : Bool) : Bool :=
  respetadoPorElTitulo escrituraPublica inscrita ||
    (conformeAlArt29 && seOpuso && defensaAdmitida .traspaso .contratoConformeAlArt29)

/-- El inquilino con contrato registrado ante notario que no se opone pierde esa protección; el de la
escritura inscrita no la pierde. -/
theorem quien_no_se_opone_pierde_la_defensa (n o : Bool) :
    resisteLaVenta false false true true = true ∧ resisteLaVenta false false true false = false ∧
      resisteLaVenta true true n o = true := by
  cases n <;> cases o <;> decide

/-! ## Arts. 19 y 50: prescripción -/

/-- Art. 50: las acciones de las dos partes "prescriben en el plazo de dos años, contado desde
que la respectiva obligación se hizo exigible". -/
def prescrita (exigibleDesde hoy : Fecha) : Bool := !dentroDeDosAnios exigibleDesde hoy

/-- El plazo del Art. 50 es el mismo con el que el Art. 19 deja reclamar lo cobrado en exceso: un
pago cuenta mientras su acción no ha prescrito. -/
theorem misma_prescripcion_que_el_exceso (fijado : Nat) (p : Pago) (hoy : Fecha) :
    devolucionExigible fijado [p] hoy =
      if prescrita p.fecha hoy then 0 else p.monto - fijado := by
  by_cases h : dentroDeDosAnios p.fecha hoy = true <;>
    simp [devolucionExigible, prescrita, h]

example : prescrita ⟨2027, 2, 1⟩ ⟨2029, 2, 1⟩ = false ∧
    prescrita ⟨2027, 2, 1⟩ ⟨2029, 2, 2⟩ = true := by decide

/-! ## Arts. 52 y 53: retención del local y depósito del canon -/

/-- Art. 52: "En ningún caso en que el arrendador deba al arrendatario una suma de dinero, ya sea
como indemnización o como devolución de lo pagado indebidamente, podrá éste ser desalojado del
local arrendado, sin que previamente se le pague." Para usar este derecho presenta "providencia
ejecutoriada recaída en el procedimiento previsto en el Art. 19, o prueba plena" de la deuda. -/
def puedeSerDesalojado (deudaDelArrendador pagado : Nat) (providenciaEjecutoriada pruebaPlena :
    Bool) : Bool :=
  decide (deudaDelArrendador ≤ pagado) || !(providenciaEjecutoriada || pruebaPlena)

example : puedeSerDesalojado (usd 500) 0 true false = false ∧
    puedeSerDesalojado (usd 500) (usd 500) true false = true ∧
    puedeSerDesalojado (usd 500) 0 false false = true := by decide

/-- Art. 53: "Si el arrendador rehusare o eludiere recibir la pensión de arrendamiento, el
inquilino podrá depositarlo ante el respectivo juez competente", y "El comprobante de depósito
será suficiente prueba para el arrendatario". Pensión que queda satisfecha. -/
def pensionSatisfecha (recibidaPorElArrendador depositadaAnteElJuez : Bool) : Bool :=
  recibidaPorElArrendador || depositadaAnteElJuez

/-- Art. 53: el juez hace notificar el depósito al arrendador "dentro de las cuarenta y ocho horas
subsiguientes". -/
def notificacionDelDepositoOportuna (horas : Nat) : Bool := decide (horas ≤ 48)

/-- Quien deposita todas las pensiones que el arrendador no quiere recibir no cae en la causal a)
del Art. 30. -/
theorem depositar_evita_la_causal (vencidas pagadas : Nat) :
    causalProcede (.faltaDePago (pensionesImpagas vencidas pagadas (vencidas - pagadas))) =
      false := pagar_antes_de_la_citacion (by omega)

/-! ## Art. 59: cuantía -/

/-- Art. 59: "la cuantía se regulará por el valor correspondiente a la pensión de seis meses, o
por lo que valga en el tiempo estipulado, si éste fuere menor". -/
def cuantiaDeInquilinato (pension mesesEstipulados : Nat) : Nat := pension * min 6 mesesEstipulados

/-- El Art. 144, numeral 3, del COGEP toma la pensión de un año. La cuantía de esta ley nunca la
pasa y es igual en los contratos de hasta seis meses. La reforma de 2026 dejó el Art. 59 como
estaba (I-3323). -/
theorem cuantia_no_pasa_de_la_del_cogep (pension meses : Nat) :
    cuantiaDeInquilinato pension meses ≤ cuantiaDeArrendamiento pension meses ∧
      (meses ≤ 6 → cuantiaDeInquilinato pension meses = cuantiaDeArrendamiento pension meses) := by
  constructor
  · exact Nat.mul_le_mul_left _ (by omega)
  · intro h
    have h1 : min 6 meses = meses := by omega
    have h2 : min 12 meses = meses := by omega
    simp only [cuantiaDeInquilinato, cuantiaDeArrendamiento, h1, h2]

/-- En un contrato de dos años con pensión de US$ 500, US$ 3 000 aquí y US$ 6 000 en el COGEP. -/
example : cuantiaDeInquilinato (usd 500) 24 = usd 3000 ∧
    cuantiaDeArrendamiento (usd 500) 24 = usd 6000 := by decide

/-! ## Art. 61: exoneración de impuestos prediales -/

/-- Art. 61: "Salvo lo dispuesto por leyes especiales", los edificios urbanos no pagan impuestos
prediales: "Esta exoneración durará cinco años desde que se hubiere terminado la construcción,
sin que sea extensiva al suelo sobre el que se ha edificado." Impuesto de un año, dados los años
completos desde que se terminó y, si una ley especial fija otra duración, sus años. -/
def impuestoPredial (delEdificio delSuelo aniosDesdeLaConstruccion : Nat)
    (aniosPorLeyEspecial : Option Nat) : Nat :=
  if aniosDesdeLaConstruccion < aniosPorLeyEspecial.getD 5 then delSuelo
  else delSuelo + delEdificio

/-- El suelo siempre paga. -/
theorem el_suelo_siempre_paga (e s a : Nat) (l : Option Nat) : s ≤ impuestoPredial e s a l := by
  unfold impuestoPredial
  split <;> omega

/-- El Art. 510 del COOTAD, posterior, regula la misma exención por casos y nunca da más de cinco
años. Se toma como la ley especial a la que el Art. 61 cede el paso (I-3324): una casa común
tiene dos años y no cinco. -/
theorem cootad_nunca_da_mas_de_cinco (c : COOTAD.CasoDeExencionTemporal) :
    COOTAD.aniosDeExencion c ≤ 5 := by
  cases c with
  | patrimonioFamiliar a => simp only [COOTAD.aniosDeExencion]; split <;> omega
  | _ => decide

example : impuestoPredial (usd 90) (usd 30) 3 none = usd 30 ∧
    impuestoPredial (usd 90) (usd 30) 3 (some (COOTAD.aniosDeExencion .otraViviendaOIndustria)) =
      usd 120 := by decide

end LeyesEcuador.Inquilinato
