/-!
# La prescripción en la actividad marítima (Código de Comercio, Arts. 1210 a 1215)

Autor: Daniel Sánchez

Los plazos están en meses completos. El día desde el que corren es dato.
-/

namespace LeyesEcuador.CodigoComercio.PrescripcionMaritima

inductive Accion where
  | cobroDePasajeOFlete
  | declaracionDeAveriaGruesa
  | cobroDeContribucion
  | perdidaDanoODemoraConConocimiento
  | repeticionDelDeclaradoResponsable
  | indemnizacionPorResolucionDelPasaje
  /-- Abordaje; `naveSeFue` si no pudo ser retenida ni demandada en aguas nacionales. -/
  | abordaje (naveSeFue : Bool)
  | otra
  deriving Repr, DecidableEq

/-- Art. 1210: pasaje y flete "prescriben en el plazo de un año". Art. 1211: la declaración de
avería gruesa, "en el plazo de seis meses". Art. 1212: la contribución, "en un año", igual que los
reclamos por pérdida, daño o demora con conocimiento de embarque. Art. 1213: "Prescriben en dos
años todas las demás acciones". Art. 1214: la repetición tiene "un plazo de doce meses", la
resolución del pasaje "el plazo de doce meses", y el abordaje "será de tres años, si la nave
responsable no pudo ser retenida o demandada". -/
def plazoEnMeses : Accion → Nat
  | .cobroDePasajeOFlete => 12
  | .declaracionDeAveriaGruesa => 6
  | .cobroDeContribucion => 12
  | .perdidaDanoODemoraConConocimiento => 12
  | .repeticionDelDeclaradoResponsable => 12
  | .indemnizacionPorResolucionDelPasaje => 12
  | .abordaje naveSeFue => if naveSeFue then 36 else 24
  | .otra => 24

def prescrita (a : Accion) (mesesCorridos : Nat) : Bool := decide (plazoEnMeses a ≤ mesesCorridos)

/-- Ningún plazo del capítulo pasa de tres años. -/
theorem hasta_tres_anos (a : Accion) : plazoEnMeses a ≤ 36 := by
  cases a with
  | abordaje b => cases b <;> decide
  | _ => decide

/-- Art. 1212: si la avería fue impugnada en su legitimidad, "el año correrá para el impugnante
desde la terminación del juicio". -/
def inicioDeLaContribucion (comunicacionDeLiquidacion : Nat) (finDelJuicio : Option Nat) : Nat :=
  finDelJuicio.getD comunicacionDeLiquidacion

/-- Art. 1214, letra c), numeral 3: en muerte posterior al desembarco se cuenta desde el
fallecimiento, "pero sin que el plazo total pueda exceder de tres años" desde el desembarco. Con
el plazo de dos años que la misma letra nombra. Meses desde el desembarco en que vence. -/
def venceMuertePosterior (mesesDelDesembarcoAlFallecimiento : Nat) : Nat :=
  min (mesesDelDesembarcoAlFallecimiento + 24) 36

theorem nunca_despues_de_tres_anos (m : Nat) : venceMuertePosterior m ≤ 36 :=
  Nat.min_le_right _ _

/-- Murió a los 18 meses del desembarco: la acción vence a los 36, no a los 42. -/
example : venceMuertePosterior 18 = 36 := by decide

/-- Hechos que abren el cómputo del Art. 1214. -/
inductive Contrato where
  | fletamentoACascoOTiempo
  | fletamentoPorViaje
  | transporteMaritimo
  | pasajeLesionesOEquipaje
  | pasajeMuerteEnElViaje
  | auxilio
  | repeticionDeAuxilios
  | repeticionDelDeclaradoResponsable
  | pasajeMuertePosterior
  | resolucionDelPasaje
  | abordaje
  deriving Repr, DecidableEq

inductive DesdeCuando where
  | vencimientoOInterrupcion
  | terminoPrevistoOResolucion
  | entregaOFinDeDescarga
  | desembarco
  | debidoDesembarco
  | finDeLasOperaciones
  | condenaOPagoVoluntario
  | fallecimiento
  | cancelacionOHechoImpeditivo
  | accidente
  deriving Repr, DecidableEq

/-- Art. 1214: en transporte, "desde el día en que termina la entrega de las mercancías"; en
auxilios, "desde el día en que las operaciones respectivas quedaron terminadas"; la repetición del
armador, "desde que hubieren sido condenados a pagar por sentencia firme o hayan pagado
voluntariamente". "En caso de abordaje, el plazo se contará desde la fecha del accidente." -/
def computo : Contrato → DesdeCuando
  | .fletamentoACascoOTiempo => .vencimientoOInterrupcion
  | .fletamentoPorViaje => .terminoPrevistoOResolucion
  | .transporteMaritimo => .entregaOFinDeDescarga
  | .pasajeLesionesOEquipaje => .desembarco
  | .pasajeMuerteEnElViaje => .debidoDesembarco
  | .auxilio => .finDeLasOperaciones
  | .repeticionDeAuxilios => .condenaOPagoVoluntario
  | .repeticionDelDeclaradoResponsable => .condenaOPagoVoluntario
  | .pasajeMuertePosterior => .fallecimiento
  | .resolucionDelPasaje => .cancelacionOHechoImpeditivo
  | .abordaje => .accidente

/-- Art. 1215: el plazo puede suspenderse "mediante declaración escrita de la persona a cuyo favor
corra, y continuará corriendo por el lapso que corresponda a contar de la fecha de la última
declaración". Falta por correr el saldo que quedaba (I-4508). Mes en que vence. -/
def venceTrasSuspension (plazo corridosAntes ultimaDeclaracion : Nat) : Nat :=
  ultimaDeclaracion + (plazo - corridosAntes)

/-- Plazo de 12 meses con 5 corridos y última declaración en el mes 20: vence en el 27. -/
example : venceTrasSuspension 12 5 20 = 27 := by decide

end LeyesEcuador.CodigoComercio.PrescripcionMaritima
