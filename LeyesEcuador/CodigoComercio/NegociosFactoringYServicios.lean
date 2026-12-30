import LeyesEcuador.Basico

/-!
# Factoring, servicios mercantiles y operación logística (Código de Comercio, Arts. 667 a 686)

Autor: Daniel Sánchez

Los montos están en centavos y los plazos en días.

Lean prueba que, para el solicitante, desistir del contrato de servicios no ahorra nada del precio
pactado.
-/

namespace LeyesEcuador.CodigoComercio.Factoring

/-! ## Arts. 667 a 672: el factoring -/

structure Operacion where
  compañiaConEseObjeto : Bool
  adelantaFondos : Bool
  cedenTitulosOFacturas : Bool
  gestionaCobro : Bool
  financiaAlProveedor : Bool
  asumeInsolvencia : Bool
  deriving Repr, DecidableEq

/-- Art. 667: la compañía adelanta fondos a cambio de la cesión, "asumiendo el adquirente,
respecto de los créditos cedidos, al menos una de las obligaciones siguientes". Art. 672: "No
constituyen operaciones de factoring aquellas en que se encarga a un tercero la gestión de cobro
de títulos de crédito." -/
def esFactoring (o : Operacion) : Bool :=
  o.compañiaConEseObjeto && o.adelantaFondos && o.cedenTitulosOFacturas &&
    (o.gestionaCobro || o.financiaAlProveedor || o.asumeInsolvencia)

/-- Art. 672: el solo encargo de cobrar, sin fondos ni cesión, no es factoring. -/
theorem solo_cobrar_no_es_factoring (c : Bool) :
    esFactoring ⟨c, false, false, true, false, false⟩ = false := by
  cases c <;> decide

/-- Art. 668: "El contrato de factoring se otorgará por escrito; y constituyen documentos
esenciales de este contrato los títulos de crédito debidamente cedidos a favor del adquirente."
Además "se establecerán los montos y términos" del adelanto. -/
def contratoCompleto (porEscrito titulosCedidos montosYTerminos : Bool) : Bool :=
  porEscrito && titulosCedidos && montosYTerminos

/-- Art. 669: el cedente no responde por la identificación del deudor, "salvo que el adquirente
demuestre dolo en los datos proporcionados." -/
def cedenteRespondePorIdentificacion (doloDemostrado : Bool) : Bool := doloDemostrado

/-- Art. 670: las cauciones abiertas "quedarán limitadas al monto involucrado en la negociación de
factoring, más los intereses", y los gastos y honorarios si hay cobro judicial. -/
def topeDeCaucionAbierta (negociado intereses gastosYHonorarios : Centavos)
    (cobroJudicial : Bool) : Centavos :=
  negociado + intereses + if cobroJudicial then gastosYHonorarios else 0

/-- Art. 671: "Salvo pacto en contrario, las operaciones de factoring se entienden efectuadas sin
recurso". Quién pierde si el deudor es insolvente. -/
def pierdeElAdquirente (pactoEnContrario : Bool) : Bool := !pactoEnContrario

/-! ## Arts. 674 a 681: la prestación de servicios -/

/-- Art. 674: el título rige las obligaciones de resultados; en las de medios "se estará a las
disposiciones del Código Civil en el contrato de arrendamiento de servicios." -/
def rigeEsteTitulo (obligacionDeResultado : Bool) : Bool := obligacionDeResultado

/-- Art. 677: la retribución es exigible "en el caso de servicios continuos, en la forma y
períodos que éstas hayan establecido, o si fuere uno sólo, una vez que se haya cumplido." -/
def retribucionExigible (continuo venceElPeriodo cumplido : Bool) : Bool :=
  if continuo then venceElPeriodo else cumplido

/-- Art. 678: sin plazo pactado, en servicios que suelen tener uno, prestados "por dos o más
meses", se termina con notificación "con diez días de anticipación a su terminación". La
excepción final se lee como deducir una duración de la naturaleza del servicio (I-4301). -/
def terminaPorPreaviso (periodoPactado suelePactarse duracionDeducible : Bool)
    (mesesPrestados notificacion terminacion : Nat) : Bool :=
  !periodoPactado && suelePactarse && !duracionDeducible && decide (2 ≤ mesesPrestados) &&
    decide (notificacion + 10 ≤ terminacion)

/-- Art. 679: el solicitante que desiste debe "resarcir a su contraparte de todos los gastos en que
hubiera incurrido, así como pagar el precio de los servicios ya realizados más el precio de los
servicios pactados y que ya no llegarán a realizarse." -/
def pagoPorDesistir (gastos realizado pendiente : Centavos) : Centavos :=
  gastos + realizado + pendiente

/-- Desistir cuesta por lo menos el precio entero, se haya trabajado mucho o poco (I-4302). -/
theorem desistir_no_ahorra (gastos realizado pendiente : Nat) :
    realizado + pendiente ≤ pagoPorDesistir gastos realizado pendiente := by
  unfold pagoPorDesistir
  omega

/-- Art. 680: con "aviso previo de diez días" si cambian sustancialmente las condiciones
personales tenidas en cuenta, "salvo pacto en contrario." -/
def terminaPorCambioPersonal (cambioSustancial fueTenidaEnCuenta pactoEnContrario : Bool)
    (aviso terminacion : Nat) : Bool :=
  cambioSustancial && fueTenidaEnCuenta && !pactoEnContrario && decide (aviso + 10 ≤ terminacion)

/-- Art. 681: "El contrato se extinguirá por la muerte del prestador del servicio si fuere persona
natural; o, disolución, si jurídica." -/
def seExtingue (prestadorNatural muerto disuelto : Bool) : Bool :=
  if prestadorNatural then muerto else disuelto

/-! ## Arts. 684 y 686: la operación logística -/

/-- Art. 684: "En ambos casos el contrato deberá celebrarse por escrito, sin perjuicio de que
pueda acreditarse su existencia a través de mensaje de datos." -/
def seAcreditaLaExistencia (escrito mensajeDeDatos : Bool) : Bool := escrito || mensajeDeDatos

/-- Art. 686: si asume organización e inventarios, responde de pérdidas y retrasos "salvo que
acredite su ausencia de culpa, fuerza mayor o caso fortuito", mientras los productos estén bajo
su custodia. -/
def respondeElOperador (asumeInventarios enCustodia sinCulpa fuerzaMayor casoFortuito : Bool) :
    Bool :=
  asumeInventarios && enCustodia && !(sinCulpa || fuerzaMayor || casoFortuito)

end LeyesEcuador.CodigoComercio.Factoring
