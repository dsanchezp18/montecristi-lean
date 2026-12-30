import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos

/-!
# Procedimiento sancionador y multas ambientales (COAM, Arts. 303 a 315 y 321 a 332)

Autor: Daniel Sánchez

Art. 327:

> se aplicará una reducción del cincuenta por ciento al valor de la base de la multa

Los montos están en centavos y el salario básico unificado y la fracción básica del impuesto a la
renta entran como parámetros. Lean prueba que la multa crece con el grupo económico y con la
gravedad, y que queda entre la mitad y una vez y media de la base.
-/

namespace LeyesEcuador.CodigoAmbiente

open COGEP (Calendario enTermino)

/-! ## Arts. 303 a 305: cobro, acción del particular e imprescriptibilidad -/

/-- Art. 303: facilidades de pago "a petición de parte", "únicamente para cuantías que superen
tres salarios básicos unificados, previo al pago del treinta por ciento de la totalidad de lo
adeudado por el coactivado". -/
def puedeTenerFacilidades (salarioBasico deuda pagado : Centavos) (lasPide : Bool) : Bool :=
  lasPide && decide (3 * salarioBasico < deuda) && decide (porcentaje 30 deuda ≤ pagado)

/-- Art. 304: el juez condena al responsable "al pago de 10 a 50 salarios básicos unificados",
"a favor del accionante". -/
def condenaValida (salarioBasico monto : Centavos) : Bool :=
  decide (10 * salarioBasico ≤ monto) && decide (monto ≤ 50 * salarioBasico)

/-- Art. 305: las acciones por daño ambiental "serán imprescriptibles"; las del daño a las
personas o su patrimonio "se regirán por la ley de la materia". -/
def accionPrescrita (porDanoAPersonasOPatrimonio prescritaSegunSuLey : Bool) : Bool :=
  porDanoAPersonasOPatrimonio && prescritaSegunSuLey

theorem dano_ambiental_no_prescribe (p : Bool) : accionPrescrita false p = false := rfl

/-! ## Arts. 306 a 308: qué exonera -/

structure Defensa where
  cumpleLaAutorizacion : Bool
  fuerzaMayor : Bool
  /-- No podían prevenirse razonablemente o eran inevitables. -/
  imposibleDePrevenirOInevitable : Bool
  causadoPorTercero : Bool
  sinRelacionContractual : Bool
  noParticipo : Bool
  tomoPrecauciones : Bool
  conocioYNoActuo : Bool
  deriving Repr, DecidableEq

/-- Art. 307: la fuerza mayor exonera "únicamente de las sanciones administrativas", si el daño no
podía prevenirse o era inevitable. Art. 308: el tercero exonera si no hay relación contractual, el
operador no participó y tomó precauciones; no si "tenía conocimiento de los daños ambientales y no
actuó". -/
def exoneradoDeSancion (d : Defensa) : Bool :=
  (d.fuerzaMayor && d.imposibleDePrevenirOInevitable) ||
    (d.causadoPorTercero && d.sinRelacionContractual && d.noParticipo && d.tomoPrecauciones &&
      !d.conocioYNoActuo)

/-- Art. 306: cumplir las autorizaciones ambientales "no exonerará de la responsabilidad de
prevenir, evitar y reparar los daños ambientales causados". Tener la autorización no cambia el
resultado. -/
theorem autorizacion_no_exonera (d : Defensa) (x : Bool) :
    exoneradoDeSancion { d with cumpleLaAutorizacion := x } = exoneradoDeSancion d := rfl

/-! ## Arts. 309 y 313: medidas provisionales y prueba -/

/-- Art. 309: el procedimiento debe iniciarse "dentro del término de diez días siguientes a su
adopción, quedando de plano sin efecto, si vencido dicho término no se dio inicio al
procedimiento, o si el auto inicial no contiene un pronunciamiento expreso al respecto". El auto
puede extinguirlas, y "se extinguirán con la eficacia de la resolución administrativa que ponga fin
al procedimiento". -/
def medidaSigueVigente (cal : Calendario) (adopcion hoy : Nat) (inicio : Option Nat)
    (autoLaConfirmaOModifica resolucionEficaz : Bool) : Bool :=
  match inicio with
  | some i => !resolucionEficaz && enTermino cal 10 adopcion i && autoLaConfirmaOModifica
  | none => enTermino cal 10 adopcion hoy

/-- Art. 313: la prueba sobre el daño "recaerá sobre el operador", y "Para determinar la
responsabilidad del infractor se deberá establecer la relación de causalidad". -/
def hayResponsabilidad (operadorDesvirtuaElDano causalidadEstablecida : Bool) : Bool :=
  !operadorDesvirtuaElDano && causalidadEstablecida

/-! ## Art. 315: prácticas de subsistencia -/

/-- Art. 315: el uso de vida silvestre o productos forestales en prácticas de subsistencia,
culturales y ancestrales "cuyos fines no sean comerciales, no serán consideradas como
infracciones". -/
def exentoPorSubsistencia (deComunidad practicaDeSubsistencia finComercial : Bool) : Bool :=
  deComunidad && practicaDeSubsistencia && !finComercial

/-! ## Arts. 321 y 332: fauna urbana y decomiso -/

/-- Art. 321, numeral 2: "Obligación de prestar de 200 a 500 horas de servicio comunitario". -/
def horasValidas (horas : Nat) : Bool := decide (200 ≤ horas) && decide (horas ≤ 500)

inductive DestinoDelDecomiso where
  | reintroducirACostaDelInfractor
  | donar
  | sinDestinoFijado
  deriving Repr, DecidableEq

/-- Art. 332: las especies silvestres decomisadas, si es posible, "serán reintroducidas en su hábitat a
costa del infractor"; los productos maderables y no maderables, con resolución ejecutoriada, se donan
"de forma inmediata". El artículo no dice qué pasa en los demás casos. -/
def destinoDelDecomiso (especieViva reintroducible ejecutoriada : Bool) : DestinoDelDecomiso :=
  if especieViva then
    if reintroducible then .reintroducirACostaDelInfractor else .sinDestinoFijado
  else if ejecutoriada then .donar else .sinDestinoFijado

/-! ## Arts. 323 a 326: capacidad económica y base de la multa -/

inductive Grupo where
  | a
  | b
  | c
  | d
  deriving Repr, DecidableEq

/-- Art. 323: "Grupo D: cuyos ingresos brutos se encuentren en diez fracciones básicas gravadas
con tarifa cero para el impuesto a la renta de personas naturales, en adelante." Los límites se
repiten entre grupos; cada límite va al grupo superior (I-3911). Quien no debe declarar es del
grupo A. -/
def grupo (fraccionBasica ingresos : Centavos) (obligadoADeclarar : Bool) : Grupo :=
  if !obligadoADeclarar then .a
  else if ingresos < fraccionBasica then .a
  else if ingresos < 5 * fraccionBasica then .b
  else if ingresos < 10 * fraccionBasica then .c
  else .d

inductive Gravedad where
  | leve
  | grave
  | muyGrave
  deriving Repr, DecidableEq

/-- Décimos de salario básico. Art. 324, leves: 1; 1,5; 2 y 2,5. Art. 325, graves: 5, 15, 35 y
75. Art. 326, muy graves: 10, 50, 100 y 200. Art. 325: "Para el Grupo D, la base de la multa será
setenta y cinco salarios básicos unificados." Art. 326: "Para el Grupo D, la base de la multa será
doscientos salarios básicos unificados." -/
def decimosDeSalario : Gravedad → Grupo → Nat
  | .leve, .a => 10
  | .leve, .b => 15
  | .leve, .c => 20
  | .leve, .d => 25
  | .grave, .a => 50
  | .grave, .b => 150
  | .grave, .c => 350
  | .grave, .d => 750
  | .muyGrave, .a => 100
  | .muyGrave, .b => 500
  | .muyGrave, .c => 1000
  | .muyGrave, .d => 2000

/-- Art. 324: "Para el Grupo A, la base de la multa será un salario básico unificado." -/
def baseDeLaMulta (salarioBasico : Centavos) (g : Gravedad) (q : Grupo) : Centavos :=
  decimosDeSalario g q * salarioBasico / 10

theorem la_multa_crece_con_el_grupo (g : Gravedad) :
    decimosDeSalario g .a < decimosDeSalario g .b ∧
      decimosDeSalario g .b < decimosDeSalario g .c ∧
      decimosDeSalario g .c < decimosDeSalario g .d := by
  cases g <;> decide

theorem la_multa_crece_con_la_gravedad (q : Grupo) :
    decimosDeSalario .leve q < decimosDeSalario .grave q ∧
      decimosDeSalario .grave q < decimosDeSalario .muyGrave q := by
  cases q <;> decide

/-! ## Arts. 327 a 331: atenuantes, agravantes, pronto pago y reincidencia -/

inductive Atenuante where
  | reparacionInmediata (antesDelProcedimiento : Bool)
  | informoOportunamente
  | colaboro
  | sinSancionAnterior
  | entregoLosEspecimenes
  deriving Repr, DecidableEq

/-- Art. 329: cuál atenuante cuenta. El numeral 1 exige actuar "antes de que se inicie el
procedimiento sancionatorio". -/
def cuenta : Atenuante → Bool
  | .reparacionInmediata antes => antes
  | _ => true

/-- Art. 330: "Perpetrar la infracción para ocultar otra" y "Obtener provecho económico para sí
o un tercero" son dos de las cinco agravantes. -/
inductive Agravante where
  | reincidencia
  | ocultarOtra
  | rehuirResponsabilidad
  | variasDisposiciones
  | provechoEconomico
  deriving Repr, DecidableEq

/-- Art. 327: con atenuantes "se aplicará una reducción del cincuenta por ciento al valor de la
base de la multa"; con agravantes "se adicionará el cincuenta por ciento de tal valor". Varias de
una clase no se acumulan y las dos clases se compensan (I-3912). -/
def multa (base : Centavos) (atenuantes : List Atenuante) (agravantes : List Agravante) :
    Centavos :=
  let hayAtenuante := atenuantes.any cuenta
  let hayAgravante := !agravantes.isEmpty
  if hayAtenuante && !hayAgravante then base - porcentaje 50 base
  else if hayAgravante && !hayAtenuante then base + porcentaje 50 base
  else base

theorem multa_entre_la_mitad_y_uno_y_medio (b : Nat) (x : List Atenuante)
    (y : List Agravante) :
    b - porcentaje 50 b ≤ multa b x y ∧ multa b x y ≤ b + porcentaje 50 b := by
  unfold multa porcentaje
  simp only
  split
  · exact ⟨Nat.le_refl _, Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)⟩
  · split
    · exact ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _), Nat.le_refl _⟩
    · exact ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩

/-- Art. 328: pagada "dentro del plazo de quince días, una vez ejecutoriada la resolución", "una
reducción del diez por ciento del monto a pagar". -/
def aPagar (monto : Centavos) (diasDesdeEjecutoria : Nat) : Centavos :=
  if diasDesdeEjecutoria ≤ 15 then monto - porcentaje 10 monto else monto

/-- Con un salario de US$ 482, una infracción grave del grupo B cuesta US$ 7230; con una
agravante, US$ 10 845; pagada en quince días, US$ 9760,50. -/
example : baseDeLaMulta (usd 482) .grave .b = usd 7230 ∧
    multa (usd 7230) [] [.provechoEconomico] = usd 10845 ∧
    aPagar (usd 10845) 15 = 976050 := by decide

/-- Art. 331: hay reincidencia por "una infracción de la misma naturaleza en el plazo de tres
años, cuando así haya sido declarado por resolución firme y ejecutoriada". Años de 365 días. El
Art. 330 habla de "la misma infracción ambiental" (I-3913). -/
def esReincidente (mismaNaturaleza declaradaEnFirme : Bool) (diasDesdeLaAnterior : Nat) : Bool :=
  mismaNaturaleza && declaradaEnFirme && decide (diasDesdeLaAnterior ≤ 3 * 365)

end LeyesEcuador.CodigoAmbiente
