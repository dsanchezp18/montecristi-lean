import LeyesEcuador.Basico

/-!
# El seguro marítimo (Código de Comercio, Arts. 1168 a 1209)

Autor: Daniel Sánchez

Los montos están en centavos y los plazos en meses. Lean prueba que la indemnización de un
seguro insuficiente no pasa de la pérdida ni de la suma asegurada (Art. 1179).
-/

namespace LeyesEcuador.CodigoComercio.SegurosMaritimos

/-! ## Arts. 1169 a 1182: ámbito, interés y valor -/

/-- Art. 1169: las reglas "se aplicarán a falta de las estipulaciones de las partes, salvo en las
materias en que la norma sea expresamente imperativa". -/
def rigeLaRegla (normaImperativa hayEstipulacion : Bool) : Bool :=
  normaImperativa || !hayEstipulacion

/-- Art. 1174: "Puede tomar un seguro marítimo toda persona que tenga un interés económico" en que
el objeto no sufra daños. Art. 1175: "El asegurado debe justificar su interés asegurable en todo
momento, especialmente en la época en que ocurra la pérdida o daño". -/
def tieneDerechoPorInteres (interesAlContratar interesAlSiniestro : Bool) : Bool :=
  interesAlContratar && interesAlSiniestro

/-- Art. 1176: "Es nulo y de ningún valor el seguro contratado con posterioridad a la cesación de
los riesgos" si el asegurado conocía el siniestro "o el asegurador, de haber cesado los riesgos". -/
def esNulo (despuesDeCesarLosRiesgos aseguradoSabiaDelSiniestro aseguradorSabiaDelCese : Bool) :
    Bool :=
  despuesDeCesarLosRiesgos && (aseguradoSabiaDelSiniestro || aseguradorSabiaDelCese)

/-- Contratado a ciegas, sin que nadie supiera, no es nulo por esta causa. -/
example : esNulo true false false = false := by decide

/-- Art. 1178: el valor de la póliza "se reputará como el único verdadero para todos los efectos
del contrato" salvo fraude, "exceptuando la avaluación que se haga de la cosa asegurada, para el
solo efecto de determinar si el siniestro constituye o no pérdida total constructiva o
asimilada". -/
def valorQueRige (enPoliza real : Centavos) (fraude paraPerdidaConstructiva : Bool) : Centavos :=
  if fraude || paraPerdidaConstructiva then real else enPoliza

/-- Art. 1179: "No hallándose asegurado el íntegro valor de la cosa, el asegurador sólo estará
obligado a indemnizar el siniestro a prorrata entre la cantidad asegurada y la que no lo esté."
Las partes pueden pactar que el asegurado no soporte nada hasta la suma asegurada. El seguro "no
tendrá valor sino hasta concurrencia del verdadero valor del objeto asegurado". -/
def indemnizacion (suma valor perdida : Centavos) (primerRiesgo : Bool) : Centavos :=
  if valor ≤ suma ∨ primerRiesgo then min (min perdida suma) valor
  else perdida * suma / valor

/-- Con la pérdida dentro del valor, no se paga más que ella ni más que la suma asegurada. -/
theorem indemnizacion_acotada (s v p : Centavos) (r : Bool) (h : p ≤ v) :
    indemnizacion s v p r ≤ p ∧ indemnizacion s v p r ≤ s := by
  unfold indemnizacion
  split
  · exact ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
      Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)⟩
  · rename_i hc
    have hs : s ≤ v := Nat.le_of_lt (Nat.lt_of_not_le fun hv => hc (Or.inl hv))
    exact ⟨Nat.div_le_of_le_mul (by rw [Nat.mul_comm v p]; exact Nat.mul_le_mul_left p hs),
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right s h)⟩

/-- Casco de US$ 100.000 asegurado en US$ 60.000, daño de US$ 20.000: se pagan US$ 12.000; a
primer riesgo, US$ 20.000. -/
example : indemnizacion (usd 60000) (usd 100000) (usd 20000) false = usd 12000 ∧
    indemnizacion (usd 60000) (usd 100000) (usd 20000) true = usd 20000 := by decide

/-- Art. 1180: la suma "podrá comprender, además del valor de ellas en el puerto donde empieza la
expedición, todos los costos razonables" hasta el destino, y "podrá incrementarse hasta la
cantidad que razonablemente puede obtenerse de la venta de las cosas, si éstas llegaren sanas". -/
def sumaMaxima (valorEnOrigen costosYPrima ventaEsperada : Centavos) : Centavos :=
  max (valorEnOrigen + costosYPrima) ventaEsperada

/-- Art. 1181: en mercancías "no será necesaria la individualización precisa del asegurado"; en
naves no contratadas por el dueño, la póliza debe consignar "la relación o interés asegurable".
"En todo caso, se indicará la fecha y la hora en que empiezan a correr los riesgos". -/
structure Poliza where
  esDeNave : Bool
  contratadaPorElDueno : Bool
  indicaElAsegurado : Bool
  indicaElInteres : Bool
  indicaFechaYHora : Bool
  deriving Repr, DecidableEq

def polizaCompleta (p : Poliza) : Bool :=
  p.indicaFechaYHora && (!(p.esDeNave && !p.contratadaPorElDueno) || p.indicaElInteres)

/-! ## Arts. 1184 a 1192: qué se cubre -/

/-- Art. 1184: "Para obtener la indemnización de un siniestro, el asegurado deberá justificar" los
acontecimientos, el embarque "en su caso", el contrato y la pérdida. -/
def siniestroJustificado (acontecimientos requiereEmbarque embarque contrato perdida : Bool) :
    Bool :=
  acontecimientos && (!requiereEmbarque || embarque) && contrato && perdida

/-- Art. 1185: el asegurado puede ejercer la acción de avería "o del abandono, para exigir el pago
de la suma total asegurada, en los casos en que este libro o el contrato lo autorice". Art. 1186:
ambas van juntas "con tal que esta última se interponga subsidiariamente a la primera". -/
def demandaAdmisible (abandono averia abandonoAutorizado averiaSubsidiaria : Bool) : Bool :=
  (!abandono || abandonoAutorizado) && (!(abandono && averia) || averiaSubsidiaria) &&
    (abandono || averia)

/-- Art. 1187, letra a): se paga la contribución a la avería gruesa "salvo si ésta proviene de un
riesgo excluido por el seguro". -/
def cubreContribucion (excluidaExpresamente riesgoExcluido : Bool) : Bool :=
  !excluidaExpresamente && !riesgoExcluido

/-- Art. 1187, letra b): los gastos para evitar o reducir un daño cubierto "no pueden exceder al
valor de los daños evitados". -/
def gastosDeSalvaguarda (excluidosExpresamente danoCubierto : Bool) (gastos evitado : Centavos) :
    Centavos :=
  if !excluidosExpresamente && danoCubierto then min gastos evitado else 0

theorem gastos_hasta_lo_evitado (x c : Bool) (g e : Centavos) :
    gastosDeSalvaguarda x c g e ≤ e := by
  unfold gastosDeSalvaguarda
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- Art. 1188: responde por culpa o dolo del capitán o tripulación, pero "no será indemnizada la
pérdida o daño al casco que provenga de dolo del capitán, salvo estipulación expresa". -/
def cubreActoDelCapitan (casco doloDelCapitan estipulado : Bool) : Bool :=
  !(casco && doloDelCapitan) || estipulado

/-- Art. 1189: no responde por demora "a menos que expresamente así se estipule". Art. 1190:
"Salvo pacto en contrario" no responde por los fenómenos ordinarios ni por vicio propio.
Art. 1190: "el asegurador no es responsable por los fenómenos ordinarios de filtración, rotura o
descarga". -/
def cubreExclusionLegal (demora fenomenoOrdinarioOVicioPropio pactoDemora pactoOrdinarios : Bool) :
    Bool :=
  (!demora || pactoDemora) && (!fenomenoOrdinarioOVicioPropio || pactoOrdinarios)

/-- Art. 1191: con varias causas, responde "si la causa principal o determinante se encuentra
cubierta"; si no se puede establecer, o hay causas simultáneas, basta que una sea un riesgo
asegurado, "cualquiera que fueren las estipulaciones del contrato". -/
def cubreCausaConcurrente (principal : Option Bool) (algunaSimultaneaCubierta : Bool) : Bool :=
  match principal with
  | some cubierta => cubierta
  | none => algunaSimultaneaCubierta

/-! ## Arts. 1193 a 1198: pérdida total y parcial -/

inductive Perdida where
  | totalReal
  | totalConstructiva
  | parcial
  deriving Repr, DecidableEq

/-- Art. 1194: hay pérdida total real cuando el objeto "quede completamente destruido o de tal modo
dañado, que pierda definitivamente la aptitud para el fin a que está destinado" o el asegurado "sea
irremediablemente privado de él". Art. 1196, letra b): constructiva si el costo de reparar "exceda
al valor de esa nave, una vez reparada". Art. 1193: "Cualquier pérdida no comprendida en los
conceptos de pérdida total" es parcial. Art. 1196: también es constructiva cuando el objeto es
"razonablemente abandonado", como en la privación de recuperación improbable de la letra a). -/
def clasificar (destruidoOPrivado abandonoRazonable : Bool)
    (costoDeReparar valorReparada : Centavos) : Perdida :=
  if destruidoOPrivado then .totalReal
  else if abandonoRazonable || decide (valorReparada < costoDeReparar) then .totalConstructiva
  else .parcial

/-- Art. 1196, letra b): al estimar el costo "no se hará deducción alguna por contribuciones de
averías gruesa o común a esas reparaciones", pero se suman las futuras operaciones de salvamento y
contribuciones que afectarían a la nave. -/
def costoEstimadoDeReparacion (reparar salvamentoFuturo contribucionesFuturas : Centavos) :
    Centavos :=
  reparar + salvamentoFuturo + contribucionesFuturas

/-- Art. 1196, letra c): en la carga, cuando reparar y reexpedir "excedan al valor de ellas en la
fecha de arribo a su destino". -/
def cargaEnPerdidaConstructiva (reparar reexpedir valorAlArribo : Centavos) : Bool :=
  decide (valorAlArribo < reparar + reexpedir)

/-- Reparar por US$ 90.000 con un salvamento futuro de US$ 20.000 una nave que valdrá
US$ 100.000 es pérdida total constructiva. -/
example : clasificar false false (costoEstimadoDeReparacion (usd 90000) (usd 20000) 0)
    (usd 100000) = .totalConstructiva := by decide

/-- Art. 1195: sin noticias pasado el plazo razonable estipulado, "se presumirá su pérdida total
efectiva y la de su cargamento". Meses completos. -/
def sePresumePerdida (mesesSinNoticias plazoEstipulado : Nat) : Bool :=
  decide (plazoEstipulado ≤ mesesSinNoticias)

/-- Art. 1197: "Salvo estipulación en contrario, el seguro contra pérdida total cubre tanto la
pérdida total constructiva, como la real o efectiva." -/
def cubreSeguroDePerdidaTotal (p : Perdida) (soloReal : Bool) : Bool :=
  match p with
  | .totalReal => true
  | .totalConstructiva => !soloReal
  | .parcial => false

/-- Art. 1198: responde "por todos los siniestros" del período "hasta el monto del valor
asegurado". El tope se aplica al total del período (I-4506). Si una pérdida total sigue a un daño
parcial no reparado, "el asegurado sólo podrá exigir la indemnización de la pérdida total". -/
def pagoDelPeriodo (suma yaPagado parcialNoReparado : Centavos) (total : Option Centavos) :
    Centavos :=
  min (suma - yaPagado) (total.getD parcialNoReparado)

theorem no_pasa_de_la_suma (s y p : Centavos) (t : Option Centavos) (h : y ≤ s) :
    y + pagoDelPeriodo s y p t ≤ s :=
  Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) y)
    (Nat.le_of_eq (Nat.add_sub_cancel' h))

theorem la_total_absorbe_la_parcial (s y p q t : Centavos) :
    pagoDelPeriodo s y p (some t) = pagoDelPeriodo s y q (some t) := rfl

/-! ## Arts. 1199 a 1206: el abandono -/

/-- Art. 1200: en pérdida constructiva, "el plazo de tres meses desde que tuvo conocimiento
efectivo" para avisar por escrito. Art. 1201: el aviso no es necesario cuando el accidente
"imposibilite la adopción por parte del asegurador de medidas" para recuperar la cosa. Art. 1203:
el asegurador puede renunciar a exigirlo. Art. 1199: sin aviso no hay reclamo de pérdida total
(I-4507). -/
def puedeReclamarPerdidaTotalConstructiva (mesesDesdeElConocimiento : Nat) (avisoEscrito
    avisoInnecesario aseguradorRenuncia : Bool) : Bool :=
  avisoInnecesario || aseguradorRenuncia ||
    (avisoEscrito && decide (mesesDesdeElConocimiento ≤ 3))

/-- Art. 1200: el aviso debe indicar "en forma inequívoca la intención del abandono
incondicional". -/
def avisoValido (inequivoco incondicional : Bool) : Bool := inequivoco && incondicional

/-- Art. 1202: "El aviso de abandono interrumpe la prescripción". Meses corridos que cuentan. -/
def mesesDePrescripcion (corridos : Nat) (dioAviso : Bool) (desdeElAviso : Nat) : Nat :=
  if dioAviso then desdeElAviso else corridos

/-- Art. 1203: los efectos de la aceptación "se retrotraen a la fecha de recepción del aviso de
abandono o de la notificación de la demanda". -/
def efectosDesde (aceptacion : Nat) (aviso notificacionDeLaDemanda : Option Nat) : Nat :=
  (aviso.or notificacionDeLaDemanda).getD aceptacion

/-- Art. 1205: el abandono aceptado o declarado válido "transfiere al asegurador todos los derechos
y obligaciones"; antes, puede pagar la pérdida total "y rechazar la transferencia de la propiedad".
El resultado es si la propiedad pasa. -/
def pasaLaPropiedad (aceptado declaradoEnSentenciaFirme pagoRechazandoPropiedad : Bool) : Bool :=
  aceptado || (declaradoEnSentenciaFirme && !pagoRechazandoPropiedad)

/-- Art. 1206: la cosa abandonada responde por la suma asegurada "con preferencia a todo crédito",
salvo "los créditos sobre la nave indicados en este libro". -/
inductive Acreedor where
  | creditoDelLibroSobreLaNave
  | asegurado
  | otroPrivilegiado
  deriving Repr, DecidableEq

def rango : Acreedor → Nat
  | .creditoDelLibroSobreLaNave => 0
  | .asegurado => 1
  | .otroPrivilegiado => 2

theorem el_asegurado_va_antes_que_otros : rango .asegurado < rango .otroPrivilegiado := by decide

/-! ## Arts. 1207 a 1209: seguro de responsabilidad -/

/-- Art. 1207: el asegurado solo tiene derecho al reembolso "de la indemnización y gastos en que
incurriere" "cuando ya hubiere pagado la indemnización por
perjuicios a terceros", hasta la suma cubierta, que el Art. 1209 fija "por evento". -/
def reembolso (pagadoAlTercero gastos sumaPorEvento : Centavos) : Centavos :=
  if pagadoAlTercero = 0 then 0 else min (pagadoAlTercero + gastos) sumaPorEvento

theorem sin_pago_no_hay_reembolso (g s : Centavos) : reembolso 0 g s = 0 := rfl

/-- Art. 1209: cada evento tiene su propio límite, "Sea cual fuere el número de acontecimientos
ocurridos durante la vigencia". Cada evento es el pago al tercero y los gastos. -/
def reembolsoDeVarios (eventos : List (Centavos × Centavos)) (sumaPorEvento : Centavos) :
    Centavos :=
  (eventos.map (fun e => reembolso e.1 e.2 sumaPorEvento)).sum

/-- Dos abordajes de US$ 80 con límite de US$ 100 por evento: se pagan US$ 160. -/
example : reembolsoDeVarios [(usd 80, 0), (usd 80, 0)] (usd 100) = usd 160 := by decide

/-- Art. 1208: el tercero demanda directamente al asegurador solo si este dio garantía; no rige si
el asegurado puede limitar su responsabilidad "y el asegurador hubiere constituido el fondo
respectivo de limitación". -/
def accionDirecta (dioGarantia puedeLimitar constituyoFondo : Bool) : Bool :=
  dioGarantia && !(puedeLimitar && constituyoFondo)

/-- Art. 1208: el seguro de responsabilidad del armador por abordaje solo indemniza "en caso de
insuficiencia de la suma asegurada en la póliza del casco". -/
def excesoSobreElCasco (dano sumaDelCasco : Centavos) : Centavos := dano - sumaDelCasco

end LeyesEcuador.CodigoComercio.SegurosMaritimos
