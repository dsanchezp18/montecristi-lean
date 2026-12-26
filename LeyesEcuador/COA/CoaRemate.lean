import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.COGEP.EjecucionYRemate
import LeyesEcuador.COGEP.COGEPCitacionPruebaYEjecucion
import LeyesEcuador.CodigoTributario.Coactiva

/-!
# Remate, venta directa y pago (Código Orgánico Administrativo, Arts. 295, 301 a 321)

Autor: Daniel Sánchez

Cómo se vende lo embargado: aviso, depósito, base, preferencia entre posturas, quién no puede
comprar, qué pasa si no se paga y cómo se reparte el precio.

El COA copia buena parte del remate judicial del COGEP. Donde el texto es el mismo, el módulo usa la
definición del COGEP. La diferencia grande es la base: aquí baja antes y más.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

open CodigoTributario (Fecha)

/-! ## Arts. 295 y 309: cuándo hay venta directa -/

/-- Bien embargado, para escoger el procedimiento. -/
inductive BienEnVenta where
  /-- Semovientes, y si mantenerlos es oneroso. -/
  | semovientes (mantenimientoOneroso : Bool)
  /-- Fungible, de fácil descomposición o con fecha de expiración. -/
  | fungibleOPerecible
  | otro
  deriving Repr, DecidableEq

/-- Art. 295: la venta directa se emplea cuando "los bienes de los que se trate sean semovientes y el
costo de su mantenimiento resulte oneroso", sean "bienes fungibles o de artículos de fácil
descomposición o con fecha de expiración" y en cualquier bien "cuando en el remate no se haya
llegado a la realización del bien". -/
def procedeVentaDirecta (remateFracasado : Bool) : BienEnVenta → Bool
  | .semovientes oneroso => oneroso || remateFracasado
  | .fungibleOPerecible => true
  | .otro => remateFracasado

/-- Art. 309: "Si el valor ofrecido al contado no alcanza a cubrir el crédito de la o del
ejecutante, se procederá a la venta directa." -/
def ventaDirectaPorOfertaInsuficiente (ofrecidoAlContado credito : Nat) : Bool :=
  decide (ofrecidoAlContado < credito)

/-- Con un crédito de US$ 50.000, una oferta al contado de US$ 49.999 lleva a la venta directa; una
de US$ 50.000, no. -/
example : ventaDirectaPorOfertaInsuficiente (usd 49999) (usd 50000) = true ∧
    ventaDirectaPorOfertaInsuficiente (usd 50000) (usd 50000) = false := by decide

/-! ## Arts. 301 y 308: aviso y depósito -/

/-- Art. 301: el aviso se publica "con el término de por lo menos veinte días de anticipación a la
fecha del remate". -/
def avisoOportuno (diasHabilesDeAnticipacion : Nat) : Bool :=
  decide (20 ≤ diasHabilesDeAnticipacion)

/-- La anticipación es la del remate judicial (COGEP, Art. 399). -/
theorem aviso_como_en_juicio (d : Nat) : avisoOportuno d = COGEP.avisoDeRemateOportuno d := rfl

/-- Art. 301: quienes ofrecen entregan "el 10% de la postura realizada. Si la postura contempla el
pago a plazo, se entregará el 15% de la postura realizada." El ejecutor está "exento del depósito del
10%, salvo que en la audiencia única se hayan admitido tercerías coadyuvantes". Vale aunque su oferta
pase de su crédito (I-2026). -/
def depositoParaElRemate (esElEjecutor terceriasCoadyuvantes aPlazo : Bool) (oferta : Nat) : Nat :=
  if esElEjecutor && !terceriasCoadyuvantes then 0 else COGEP.depositoDePostura oferta aPlazo

example : depositoParaElRemate false false false (usd 80000) = usd 8000 ∧
    depositoParaElRemate false false true (usd 80000) = usd 12000 ∧
    depositoParaElRemate true false false (usd 80000) = 0 ∧
    depositoParaElRemate true true false (usd 80000) = usd 8000 := by decide

/-- Art. 308: los trabajadores pueden imputar la postura "al valor de su crédito sin consignar el
10%", "aunque haya tercería coadyuvante"; si el avalúo es "superior al valor del crédito materia de
la ejecución", se consigna el 10% "de lo que la oferta exceda al crédito". Es el texto del COGEP,
Art. 404, y se usa su definición. -/
def depositoConCredito (postor : COGEP.Postor) (tercerias aPlazo : Bool)
    (avaluo credito oferta : Nat) : Nat :=
  COGEP.depositoRequerido postor tercerias aPlazo avaluo credito oferta

/-- Quien trabajó para la empresa y ofrece US$ 7.000 con un crédito de US$ 5.000 deposita
US$ 200. -/
example : depositoConCredito .trabajador true false (usd 8000) (usd 5000) (usd 7000) = usd 200 := by
  decide

/-! ## Art. 302: base de las posturas -/

/-- Art. 302: las del primer señalamiento "no podrán ser inferiores al 100% del avalúo pericial
efectuado"; desde el segundo, no pueden ser "inferiores al 75%"; "En tercer señalamiento, se
realizará el remate sobre la base de la mitad del precio del avalúo." El artículo no prevé un cuarto;
aquí se queda en la mitad (I-2022). -/
def porcentajeDeLaBase (senalamiento : Nat) : Nat :=
  if senalamiento ≤ 1 then 100 else if senalamiento = 2 then 75 else 50

/-- La postura alcanza la base. Se compara sin redondear. -/
def alcanzaLaBase (avaluo oferta senalamiento : Nat) : Bool :=
  decide (avaluo * porcentajeDeLaBase senalamiento ≤ oferta * 100)

/-- Avalúo de US$ 100.000: el mínimo es de US$ 100.000, US$ 75.000 y US$ 50.000. -/
example : alcanzaLaBase (usd 100000) (usd 75000) 1 = false ∧
    alcanzaLaBase (usd 100000) (usd 75000) 2 = true ∧
    alcanzaLaBase (usd 100000) (usd 50000 - 1) 3 = false ∧
    alcanzaLaBase (usd 100000) (usd 50000) 3 = true := by decide

/-- La base administrativa nunca supera a la judicial del mismo señalamiento. -/
theorem base_no_mayor_que_la_judicial (n : Nat) :
    porcentajeDeLaBase n ≤ COGEP.porcentajeMinimoDePostura n := by
  simp only [porcentajeDeLaBase, COGEP.porcentajeMinimoDePostura]
  repeat' split
  all_goals omega

/-- Y toda postura que valdría ante un juzgado vale en la coactiva. -/
theorem postura_judicial_vale_en_coactiva (a o n : Nat)
    (h : COGEP.posturaAlcanzaLaBase a o n = true) : alcanzaLaBase a o n = true := by
  simp only [COGEP.posturaAlcanzaLaBase, alcanzaLaBase, decide_eq_true_eq] at *
  exact Nat.le_trans (Nat.mul_le_mul_left a (base_no_mayor_que_la_judicial n)) h

/-- En el segundo señalamiento un juzgado todavía exige el avalúo completo y la administración acepta
el 75 %. En el tercero son 75 % y 50 %. En tributos se empieza en el 75 %. -/
theorem tres_bases_distintas :
    (COGEP.porcentajeMinimoDePostura 2, porcentajeDeLaBase 2) = (100, 75) ∧
      (COGEP.porcentajeMinimoDePostura 3, porcentajeDeLaBase 3) = (75, 50) ∧
      (CodigoTributario.porcentajeDeBase 1, porcentajeDeLaBase 1) = (75, 100) := by decide

/-! ## Arts. 303, 306 y 307: plazo y preferencia -/

/-- Art. 303: en inmuebles no se admiten "plazos que excedan de cinco años contados desde el día del
remate, ni las que no ofrezcan el pago de, por lo menos, el interés legal". En muebles, "todo pago se
hará al contado", "a menos que el órgano ejecutor y la o el ejecutado convengan lo contrario". Es la
regla del COGEP, Art. 401. -/
def ofertaAPlazoAdmisible (inmueble : Bool) (mesesDePlazo tasaOfrecida tasaLegal : Nat)
    (convienen : Bool) : Bool :=
  COGEP.posturaAPlazoAdmisible inmueble mesesDePlazo tasaOfrecida tasaLegal convienen

/-- Una postura, con su orden de ingreso. -/
structure PosturaIngresada where
  ingreso : Nat
  esDelEjecutor : Bool
  deriving Repr, DecidableEq

/-- Art. 303: "De existir posturas iguales se preferirá la que se haya ingresado en primer lugar,
salvo que se trate de postura del órgano ejecutor." Entre dos posturas de igual valor, la del
ejecutor cede ante la otra aunque haya entrado antes (I-2023). -/
def sePrefiere (a b : PosturaIngresada) : Bool :=
  if a.esDelEjecutor = b.esDelEjecutor then decide (a.ingreso < b.ingreso) else !a.esDelEjecutor

example : sePrefiere ⟨2, false⟩ ⟨1, true⟩ = true ∧ sePrefiere ⟨2, false⟩ ⟨1, false⟩ = false := by
  decide

/-- Art. 306: la calificación "se notificará dentro de las cuarenta y ocho horas siguientes al de la
realización de la audiencia". -/
def horasParaNotificarLaCalificacionDePosturas : Nat := 48

/-! ## Arts. 304 y 310: quién no puede comprar y nulidad del remate -/

/-- Vínculo de quien ofrece con la ejecución. -/
structure VinculoConLaEjecucion where
  /-- Trabaja en la administración que cobra, o es abogada o procurador en el procedimiento. -/
  esServidorOAbogado : Bool
  /-- Intervino de cualquier otro modo en el procedimiento. -/
  intervino : Bool
  esTerceroCoadyuvante : Bool
  /-- Es cónyuge o conviviente de una persona prohibida. -/
  conyugeOConviviente : Bool
  /-- Grados de parentesco con una persona prohibida; `none` si no hay. -/
  consanguinidad : Option Nat
  afinidad : Option Nat
  deriving Repr, DecidableEq

/-- Art. 304: no pueden adquirir quienes "hayan intervenido en el procedimiento de ejecución, las y
los servidores públicos de la respectiva administración, así como sus cónyuges, convivientes y
parientes dentro del cuarto grado de consanguinidad y segundo de afinidad", ni quienes ejercen la
defensa o la procuración, ni en general quienes intervinieron, "salvo los terceros coadyuvantes". La
salvedad cubre solo la intervención: quien además trabaja en la administración sigue impedido. -/
def tieneProhibidoComprar (v : VinculoConLaEjecucion) : Bool :=
  v.esServidorOAbogado || (v.intervino && !v.esTerceroCoadyuvante) || v.conyugeOConviviente ||
    COGEP.parienteImpedido v.consanguinidad v.afinidad

/-- Un primo hermano está impedido; un pariente en quinto grado, no. La acreedora que intervino como
tercera coadyuvante puede comprar. -/
example : tieneProhibidoComprar ⟨false, false, false, false, some 4, none⟩ = true ∧
    tieneProhibidoComprar ⟨false, false, false, false, some 5, some 3⟩ = false ∧
    tieneProhibidoComprar ⟨false, true, true, false, none, none⟩ = false ∧
    tieneProhibidoComprar ⟨true, true, true, false, none, none⟩ = true := by decide

/-- Causas de nulidad del remate del Art. 310. -/
inductive CausaDeNulidadDelRemate where
  | diaDistinto
  | sinLaPublicidadOrdenada
  /-- Compró una persona prohibida; y si había otro postor admitido. -/
  | compradorProhibido (habiaOtroPostor : Bool)
  | colusion
  deriving Repr, DecidableEq

/-- Art. 310, número 3: vicia si la persona adjudicataria tiene prohibido intervenir, "siempre que no
haya otra u otro postor admitido". Las demás causas valen por sí solas. -/
def anulaElRemate : CausaDeNulidadDelRemate → Bool
  | .compradorProhibido habiaOtroPostor => !habiaOtroPostor
  | _ => true

/-- Art. 310: en los casos 1 y 2, "únicamente puede reclamarse con la impugnación del acto
administrativo de calificación definitiva". En los casos 3 y 4, "puede proponerse como acción
directa", "dentro de seis meses de efectuado el remate". -/
def nulidadOportuna (feriados : List Fecha) (c : CausaDeNulidadDelRemate) (remate reclamo : Fecha)
    (alImpugnarLaCalificacion : Bool) : Bool :=
  match c with
  | .diaDistinto | .sinLaPublicidadOrdenada => alImpugnarLaCalificacion
  | .compradorProhibido _ | .colusion => enPlazoDeMeses feriados remate 6 reclamo

example : nulidadOportuna [] .colusion ⟨2026, 1, 12⟩ ⟨2026, 7, 13⟩ false = true ∧
    nulidadOportuna [] .colusion ⟨2026, 1, 12⟩ ⟨2026, 7, 14⟩ false = false ∧
    nulidadOportuna [] .diaDistinto ⟨2026, 1, 12⟩ ⟨2026, 1, 20⟩ false = false := by decide

/-- Art. 305: las administraciones acreedoras tienen "derecho preferente para adjudicarse los bienes
ofrecidos en remate, a falta de posturas por el 100% del bien, caso contrario por el valor de la
mejor postura presentada". Sin posturas pagan el avalúo entero; con posturas igualan la mejor
(I-2029). -/
def precioParaLaAdministracion (avaluo : Nat) : List Nat → Nat
  | [] => avaluo
  | p :: ps => ps.foldl max p

/-- Un bien de US$ 100.000: sin posturas le cuesta US$ 100.000 y con una de US$ 75.000, US$ 75.000. -/
example : precioParaLaAdministracion (usd 100000) [] = usd 100000 ∧
    precioParaLaAdministracion (usd 100000) [usd 60000, usd 75000] = usd 75000 := by decide

/-! ## Arts. 311 a 313, 316, 317 y 318: después del remate -/

/-- Art. 311: el postor preferente consigna "Dentro del término de diez días de notificado el acto
administrativo de calificación de posturas". Art. 312: si no, quien sigue tiene "el término de diez
días". -/
def terminoParaConsignar : Nat := 10

/-- Es el término del COGEP, Art. 407. -/
theorem consignar_como_en_juicio : terminoParaConsignar = COGEP.terminoParaConsignarElPrecio := rfl

/-- Art. 313: la quiebra del remate es "la diferencia entre el precio aceptado por la o el postor
cuya oferta se declaró preferente y el ofrecido por la o el postor a quien se adjudique lo rematado".
Art. 312: el postor anterior la paga junto con las costas "con la cantidad que haya consignado al
tiempo de hacer la postura y si falta, con otros bienes". Da lo que sale del depósito y lo que se
cobra de otros bienes, como en el COGEP. -/
def cargoAlPostorIncumplido (deposito costas precioPreferente precioAdjudicado : Nat) : Nat × Nat :=
  COGEP.cargoAlPostorQueNoConsigna deposito costas precioPreferente precioAdjudicado

/-- Depositó US$ 8.000 por una oferta de US$ 80.000 y no pagó; se adjudicó en US$ 70.000, con
US$ 500 de costas. Pierde el depósito y debe US$ 2.500 más. -/
example : cargoAlPostorIncumplido (usd 8000) (usd 500) (usd 80000) (usd 70000) =
    (usd 8000, usd 2500) := by decide

/-- Art. 316: la calificación definitiva se dicta "dentro de los tres días siguientes a la
presentación de la postura única o del día señalado para la subasta", y se impugna ante el juzgado
"dentro de los tres días contados desde la fecha de su notificación". -/
def diasParaCalificarDefinitivamente : Nat := 3
def diasParaImpugnarLaCalificacion : Nat := 3

/-- Actos del cobro coactivo. -/
inductive ActoDeLaCoactiva where
  | requerimiento
  | medidaCautelar
  | embargo
  | calificacionDePosturas
  | adjudicacion
  deriving Repr, DecidableEq

/-- Art. 318: "Serán apelables exclusivamente el acto administrativo de admisión y calificación de
postura y el acto administrativo de adjudicación." Los demás solo se discuten en juicio, porque según
el Art. 263 "El único medio de impugnación" es "el ejercicio de la acción contenciosa ante los
tribunales competentes" (I-2024). -/
def apelableEnLaCoactiva : ActoDeLaCoactiva → Bool
  | .calificacionDePosturas | .adjudicacion => true
  | _ => false

/-- Art. 317: del precio se paga a la acreedora lo que se le deba "en concepto del principal de su
crédito, intereses, indemnizaciones y costas". Da lo que recibe la administración y el sobrante,
como en el COGEP, Art. 412. -/
def repartoDelRemate (precio principal intereses indemnizaciones costas : Nat) : Nat × Nat :=
  COGEP.repartoDelPrecio precio principal intereses indemnizaciones costas

/-- Art. 317: "El sobrante se entregará a la o al deudor, salvo que el órgano ejecutor haya ordenado
su retención, a solicitud de otro órgano ejecutor o juzgador." Lo que vuelve a la persona. -/
def sobranteParaElDeudor (sobrante : Nat) (retencionOrdenada : Bool) : Nat :=
  if retencionOrdenada then 0 else sobrante

/-- Un bien se remata en US$ 70.000 por una deuda de US$ 50.000. Los US$ 20.000 que sobran vuelven a
la persona, o se quedan retenidos si otro juzgado los pidió. -/
example : repartoDelRemate (usd 70000) (usd 45000) (usd 4000) 0 (usd 1000) =
      (usd 50000, usd 20000) ∧
    sobranteParaElDeudor (usd 20000) false = usd 20000 ∧
    sobranteParaElDeudor (usd 20000) true = 0 := by decide

/-! ## Arts. 319 a 321: venta directa y dación en pago -/

/-- Comprador en la venta directa. -/
inductive CompradorDirecto where
  | administracionPublica
  | personaJuridicaConFinSocial
  | tercero
  deriving Repr, DecidableEq

/-- Art. 319: se vende "según el orden de enunciación, por el 100% de la base del remate", primero a
"Otras administraciones públicas que requieran los bienes" y luego a "Personas jurídicas de derecho
privado, con finalidad social o pública". Art. 320: a terceros no se vende "a un valor inferior al
100% del avalúo de base". -/
def turnoDelComprador : CompradorDirecto → Nat
  | .administracionPublica => 1
  | .personaJuridicaConFinSocial => 2
  | .tercero => 3

def ventaDirectaValida (base precio : Nat) : Bool := decide (base ≤ precio)

/-- Art. 319: las entidades manifiestan su interés "dentro de cinco días". -/
def diasParaManifestarInteres : Nat := 5

/-- Art. 321: sin interesados, la administración puede "imputar el 75%" del "valor del bien a la
deuda" y quedárselo. Deuda que sigue pendiente. -/
def deudaTrasLaDacion (deuda valorDelBien : Nat) : Nat := deuda - porcentaje 75 valorDelBien

/-- Un terreno de US$ 40.000 borra US$ 30.000 de una deuda de US$ 50.000. -/
example : deudaTrasLaDacion (usd 50000) (usd 40000) = usd 20000 := by decide

/-- A quien debe le conviene que un tercero compre en venta directa: por la dación se le reconoce
menos de lo que esa venta tiene que pagar. -/
theorem dacion_reconoce_menos (deuda valor precio : Nat) (h : ventaDirectaValida valor precio = true) :
    deuda - precio ≤ deudaTrasLaDacion deuda valor := by
  simp only [ventaDirectaValida, decide_eq_true_eq] at h
  simp only [deudaTrasLaDacion, porcentaje]
  omega

end LeyesEcuador.COA
