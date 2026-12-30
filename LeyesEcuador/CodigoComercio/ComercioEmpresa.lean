import LeyesEcuador.Basico

/-!
# Transferencia, arrendamiento y usufructo de la empresa (Código de Comercio, Arts. 375 a 396)

Autor: Daniel Sánchez

Los plazos de años y meses se cuentan en meses.
-/

namespace LeyesEcuador.CodigoComercio.Empresa

/-- Art. 377: "La enajenación constará en escritura pública." Art. 396: la del Art. 395 "se hará
constar en escritura pública." Art. 375: la transferencia debe estar "firmada por el enajenante y
un contador público autorizado." -/
def transferenciaEnForma (escritura firmaEnajenante firmaContador : Bool) : Bool :=
  escritura && firmaEnajenante && firmaContador

/-- Art. 381: el transferente responde de la falta de conformidad con el balance, "salvo que el
adquirente la conociera o no hubiera podido ignorarla en aquel momento." -/
def respondeDelBalance (faltaDeConformidad adquirenteConocia : Bool) : Bool :=
  faltaDeConformidad && !adquirenteConocia

/-- Art. 382: "En defecto de pacto la obligación de no competencia tendrá una duración de dos
años." En meses. -/
def duracionNoCompetencia (pactada : Option Nat) : Nat := pactada.getD 24

/-- Art. 382: la infracción da derecho a la cesación y a daños "que incluirán la ganancia obtenida
por el infractor." -/
def debidoPorCompetir (danos gananciaDelInfractor : Nat) : Nat := danos + gananciaDelInfractor

/-- Art. 382: no competir obliga "salvo pacto en contrario". -/
def compiteIlicitamente (mes : Nat) (pactada : Option Nat) (dispensado : Bool) : Bool :=
  !dispensado && decide (mes < duracionNoCompetencia pactada)

example : compiteIlicitamente 23 none false = true ∧ compiteIlicitamente 24 none false = false := by
  decide

/-- Art. 383: la responsabilidad del transferente cesa "trascurrido un año desde la fecha de la
inscripción de la enajenación en el Registro Mercantil", si se avisó a los acreedores, se publicó
el aviso y no hubo oposición en el término, que se entiende ser ese año (I-4112). -/
def sigueRespondiendoElTransferente (meses : Nat) (avisados publicado hayOposicion : Bool) : Bool :=
  !(decide (12 ≤ meses) && avisados && publicado && !hayOposicion)

theorem sin_aviso_no_cesa (m : Nat) (p o : Bool) :
    sigueRespondiendoElTransferente m false p o = true := by
  simp [sigueRespondiendoElTransferente]

/-- Art. 384: el derecho de los acreedores a oponerse y pedir garantías "sólo podrá ejercitarse
dentro de los dos meses siguientes a la fecha del registro". Meses completos. -/
def oposicionOportuna (mesesDesdeElRegistro : Nat) : Bool := decide (mesesDesdeElRegistro < 2)

/-- Art. 384: sin las garantías, "serán exigibles inclusive las obligaciones a plazo." -/
def obligacionAPlazoExigible (seOpuso garantizada vencida : Bool) : Bool :=
  vencida || (seOpuso && !garantizada)

/-- Art. 385: la otra parte puede dejar sin efecto el contrato comunicándolo "en el plazo de un mes
a contar del día en que hubiera recibido noticia de la transmisión"; no hay esa facultad "en las
transmisiones realizadas en el concurso de acreedores." El pacto en contrario del primer inciso
afecta a la subrogación, no a esta facultad. Meses completos. -/
def puedeSalirDelContrato (mesesDesdeLaNoticia : Nat) (enConcurso : Bool) : Bool :=
  decide (mesesDesdeLaNoticia < 1) && !enConcurso

/-- Art. 385: quien sale mantiene la relación "por un plazo de seis meses, salvo que el plazo
previsto de finalización del contrato sea anterior o por acuerdo de las partes." -/
def mesesQueDuraTodavia (hastaElFinal : Nat) (acuerdo : Option Nat) : Nat :=
  acuerdo.getD (min 6 hastaElFinal)

theorem no_mas_de_seis_sin_acuerdo (h : Nat) : mesesQueDuraTodavia h none ≤ 6 := by
  simp [mesesQueDuraTodavia]; omega

/-- Art. 386: "Las obligaciones que no consten en los libros de contabilidad o en documento de
enajenación continuarán a cargo del enajenante del establecimiento", salvo que el adquirente
actuara a sabiendas. Art. 395: "continuarán a cargo de quien transfiera el establecimiento." -/
def respondeElAdquirente (enLibrosODocumento aSabiendas : Bool) : Bool :=
  enLibrosODocumento || aSabiendas

/-- Art. 387: el transferente "será responsable de la legitimidad del crédito. No será responsable
de la solvencia del deudor, salvo pacto en contrario." -/
def respondePorElCredito (ilegitimo insolvente pactaSolvencia : Bool) : Bool :=
  ilegitimo || (insolvente && pactaSolvencia)

/-- Art. 389: "El arrendatario no podrá subarrendar total ni parcialmente la empresa arrendada sin
consentimiento del arrendador." -/
def puedeSubarrendar (consiente : Bool) : Bool := consiente

/-- Art. 390: "El arrendatario y el usufructuario no podrán disponer o enajenar los activos fijos
de la empresa", salvo que el arrendador o concedente lo faculte. -/
def puedeDisponer (esActivoFijo facultado : Bool) : Bool := !esActivoFijo || facultado

/-- Art. 391: con la explotación gravemente deteriorada el arrendador puede resolver, "siempre que
el arrendatario o el usufructuario no hubieran sido declarados en concurso de acreedores." -/
def puedeResolver (deterioroGrave enConcurso : Bool) : Bool := deterioroGrave && !enConcurso

/-- Art. 391: se responde por la pérdida de valor dolosa, y por la negligente "salvo pacto en
contrario". -/
def indemnizaDeterioro (doloso negligente pactoEnContrario : Bool) : Bool :=
  doloso || (negligente && !pactoEnContrario)

inductive Parte where
  | explota
  | dueno
  deriving Repr, DecidableEq

/-- Art. 392: "Los gastos ordinarios de la empresa serán de cuenta del arrendatario o del
usufructuario." Los extraordinarios son del arrendador o nudo propietario, salvo los de
"reparación de daños imputables al arrendatario o al usufructuario." -/
def quienPagaElGasto (ordinario reparaDanoImputable : Bool) : Parte :=
  if ordinario || reparaDanoImputable then .explota else .dueno

/-- Art. 392: el dueño que asume extraordinarios cobra "el interés legal de la cantidad invertida
devengado durante el arrendamiento o el usufructo." El interés es dato. -/
def debeElQueExplota (interesDevengado : Nat) (loAsumioElDueno : Bool) : Nat :=
  if loAsumioElDueno then interesDevengado else 0

/-- Art. 393: el arrendatario no puede competir "durante el tiempo que dure el arrendamiento o el
usufructo, sin consentimiento del arrendador o del nudo propietario". -/
def competenciaPermitida (vigente consentida : Bool) : Bool := !vigente || consentida

/-- Art. 394: "le corresponderán al arrendatario o al usufructuario, la parte proporcional de las
utilidades de la empresa al cierre del ejercicio", salvo pacto. La proporción es por días del
ejercicio (I-4113). -/
def utilidadDelSaliente (utilidades diasDeArriendo : Nat) : Nat :=
  utilidades * min diasDeArriendo 365 / 365

theorem no_pasa_de_las_utilidades (u d : Nat) : utilidadDelSaliente u d ≤ u := by
  unfold utilidadDelSaliente
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm 365]
  exact Nat.mul_le_mul_left u (Nat.min_le_right _ _)

/-- Art. 395: en la muerte, responden en sus cuotas los que "no se hubiesen acogido a tal
beneficio" de inventario. -/
def herederoRespondeConLoSuyo (beneficioDeInventario : Bool) : Bool := !beneficioDeInventario

end LeyesEcuador.CodigoComercio.Empresa
