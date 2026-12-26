import LeyesEcuador.COA.CoaTerminosYPlazos
import LeyesEcuador.CodigoTributario.Coactiva
import LeyesEcuador.CodigoTributario.CTribEjecucionRemate

/-!
# Ejecución forzosa y cobro coactivo (Código Orgánico Administrativo, Arts. 235 a 281)

Autor: Daniel Sánchez

Cómo hace cumplir la administración un acto que la persona no cumple por su cuenta, y los primeros
pasos del cobro de una deuda: título, requerimiento, orden de pago y medidas cautelares.

El Art. 281 se usa con el texto que puso la Corte Constitucional en la sentencia 40-21-IN/25. En
tributos rige el Código Tributario, y el módulo compara los tiempos de los dos.

Fuente: Código Orgánico Administrativo, R.O.-2S. 31, 7-VII-2017, texto consolidado de Ediciones
Legales con última reforma del 13-I-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.COA

/-! ## Arts. 235 a 241: ejecución forzosa -/

/-- Art. 235: la ejecución forzosa se emplea, "únicamente, cuando el destinatario del acto
administrativo no cumpla voluntariamente con la obligación derivada del mismo". Art. 236: se opta
"por el medio menos gravoso que sirva para cumplir un acto administrativo"; para entrar a un
domicilio se necesita "el consentimiento del mismo o la autorización judicial". -/
def ejecucionForzosaValida (cumplioVoluntariamente esElMenosGravoso entraAlDomicilio consiente
    autorizacionJudicial : Bool) : Bool :=
  !cumplioVoluntariamente && esElMenosGravoso &&
    (!entraAlDomicilio || consiente || autorizacionJudicial)

/-- Obligación que impone el acto. -/
inductive ObligacionDelActo where
  | dinero
  /-- De hacer, y si otra persona la puede cumplir. -/
  | hacer (puedeHacerloOtraPersona : Bool)
  | noHacerOSoportar
  deriving Repr, DecidableEq

/-- Art. 237: "El acto administrativo se ejecuta, únicamente, a través de los siguientes medios". -/
inductive MedioDeEjecucion where
  | sobreElPatrimonio
  | sustitutoria
  | multaCompulsoria
  | coaccionSobreLaPersona
  deriving Repr, DecidableEq

/-- Art. 238: si se debe dinero, "se seguirá el procedimiento de ejecución coactiva". Art. 239: la
sustitutoria es para "una obligación de hacer que pueda ser realizado por persona distinta de la
obligada". Art. 240: las multas compulsorias sirven "a efecto de exigir el cumplimiento del acto
administrativo", sin distinguir. Art. 241: la de "no hacer o de soportar" se ejecuta "por compulsión
directa en los casos en que la ley lo autorice". -/
def medioDisponible (leyAutorizaCompulsion : Bool) : ObligacionDelActo → MedioDeEjecucion → Bool
  | _, .multaCompulsoria => true
  | .dinero, .sobreElPatrimonio => true
  | .hacer otraPersona, .sustitutoria => otraPersona
  | .noHacerOSoportar, .coaccionSobreLaPersona => leyAutorizaCompulsion
  | _, _ => false

/-- Una deuda nunca se cobra con fuerza sobre la persona. -/
theorem deuda_sin_coaccion_personal (l : Bool) :
    medioDisponible l .dinero .coaccionSobreLaPersona = false := rfl

/-- Art. 239: la persona obligada paga "los gastos generados por esta actividad de ejecución, con un
recargo del 20% más el interés legal hasta la fecha del pago y la indemnización por los daños". -/
def cuentaDeLaSustitutoria (gastos interes indemnizacion : Nat) : Nat :=
  gastos + porcentaje 20 gastos + interes + indemnizacion

/-- Una demolición que le costó US$ 5.000 al municipio vuelve como US$ 6.000, más intereses y
daños. -/
example : cuentaDeLaSustitutoria (usd 5000) 0 0 = usd 6000 := by decide

/-! ## Arts. 261, 262, 264 y 265: quién cobra -/

/-- Art. 261: las entidades tienen la potestad coactiva "cuando esté previsto en la ley". Art. 262:
no se inicia "sino fundado en la orden de cobro, general o especial, legalmente transmitida por la
autoridad correspondiente". Art. 267: hace falta que venza el "tiempo previsto en este Código para
su pago voluntario". -/
def puedeIniciarseLaCoactiva (previstaEnLaLey hayOrdenDeCobro determinadaYExigible
    vencioElPagoVoluntario : Bool) : Bool :=
  previstaEnLaLey && hayOrdenDeCobro && determinadaYExigible && vencioElPagoVoluntario

/-- Art. 264: sin órgano ejecutor previsto, la competencia "le corresponden al órgano que ejerce la
tesorería"; sin órgano que emita las órdenes de cobro, será "responsable de la administración
financiera". Órgano ejecutor según las normas internas. -/
def organoEjecutor {α : Type} (previsto : Option α) (tesoreria : α) : α := previsto.getD tesoreria

/-- Órgano que liquida los intereses. -/
inductive QuienLiquida where
  | emisorDeLaOrden
  | organoEjecutor
  deriving Repr, DecidableEq

/-- Art. 265: el órgano que emite las órdenes de cobro liquida los intereses "hasta antes de la
emisión de la orden de cobro". "Una vez emitida la orden de cobro, le corresponde al órgano
ejecutor, la liquidación de los intereses devengados hasta la fecha de pago". -/
def quienLiquidaIntereses (dia ordenDeCobro : Nat) : QuienLiquida :=
  if dia < ordenDeCobro then .emisorDeLaOrden else .organoEjecutor

/-! ## Arts. 267 y 268: obligación y título -/

/-- Art. 267: la obligación es determinada "cuando se ha identificado a la o al deudor y se ha fijado
su medida, por lo menos, hasta quince días antes de la fecha de emisión de la correspondiente orden
de cobro". La liquidación llega hasta un día que no dista más de quince hábiles de la orden
(I-2018). -/
def esDeterminada (cal : COGEP.Calendario) (deudorIdentificado : Bool)
    (corteDeLaLiquidacion ordenDeCobro : Nat) : Bool :=
  deudorIdentificado && COGEP.enTermino cal 15 corteDeLaLiquidacion ordenDeCobro

/-- Modalidad de la obligación, con el día del hecho que la hace exigible. -/
inductive Exigibilidad where
  /-- Pura y simple o con condición resolutoria: notificación. -/
  | pura (notificacion : Nat)
  | aPlazo (vencimiento : Nat)
  /-- Condición suspensiva: cumplimiento o falla. -/
  | condicional (cumplimiento : Nat)
  deriving Repr, DecidableEq

/-- Art. 267: la obligación "es actualmente exigible desde el día siguiente a la fecha en que suceda"
la notificación, "El vencimiento del plazo" o "El cumplimiento o la falla de la condición". -/
def exigibleDesde : Exigibilidad → Nat
  | .pura d | .aPlazo d | .condicional d => d + 1

/-- Art. 268: "La falta de alguno de los requisitos previstos en este artículo causa la nulidad del
título de crédito." `presentes` son los números de los requisitos que el título cumple (1 a 8). El
número 8 lo cumple también el título electrónico autorizado "de manera previa dentro del
procedimiento administrativo pertinente". -/
def tituloDeCreditoNulo (presentes : List Nat) : Bool :=
  [1, 2, 3, 4, 5, 6, 7, 8].any fun r => !presentes.contains r

/-- En tributos, un título sin la fecha desde la que corren los intereses vale (Código Tributario,
Art. 150). Aquí esa fecha es también el número 6, y su falta anula el título. -/
theorem sin_fecha_de_intereses_nulo_aqui_y_valido_en_tributos :
    tituloDeCreditoNulo [1, 2, 3, 4, 5, 7, 8] = true ∧
      CodigoTributario.tituloNulo [1, 2, 3, 4, 5, 7] = false := by decide

/-! ## Arts. 269, 271, 272 y 279: requerimiento y orden de pago -/

/-- Art. 271: se requiere el pago voluntario "dentro diez días contados desde la fecha de su
notificación". Se cuentan como hábiles (I-2003). -/
def diasParaElPagoVoluntario : Nat := 10

def pagoVoluntarioATiempo (cal : COGEP.Calendario) (notificacion pago : Nat) : Bool :=
  COGEP.enTermino cal diasParaElPagoVoluntario notificacion pago

/-- Art. 269: el reclamo cabe "exclusivamente respecto a los requisitos del título de crédito o del
derecho de la administración para su emisión, dentro del término concedido para el pago
voluntario". -/
def reclamoContraElTituloProcede (cal : COGEP.Calendario) (sobreRequisitosODerechoAEmitir : Bool)
    (notificacion reclamo : Nat) : Bool :=
  sobreRequisitosODerechoAEmitir && pagoVoluntarioATiempo cal notificacion reclamo

/-- Art. 279: la orden de pago inmediato dispone que la persona deudora, sus garantes o ambos "paguen
la deuda o dimitan bienes dentro de tres días contados desde el siguiente al de la notificación". -/
def diasParaPagarODimitirBienes : Nat := 3

/-- Desde el primer aviso hasta el embargo hay trece días hábiles de espera. En tributos son
veintiocho: ocho para pagar el título y veinte para pagar o dimitir bienes. -/
theorem embargo_antes_que_en_tributos :
    diasParaElPagoVoluntario + diasParaPagarODimitirBienes = 13 ∧
      CodigoTributario.diasParaPagarElTitulo + CodigoTributario.diasParaPagarODimitir = 28 := by
  decide

/-- Art. 272: notificada la orden de cobro, el ejecutor "únicamente puede suspender el procedimiento
de ejecución coactiva si se ha concedido facilidades de pago o si la suspensión ha sido dispuesta
judicialmente". Los Arts. 278, 325 y 327 agregan la solicitud de facilidades en trámite, la tercería
con título y la demanda de excepciones con garantía.

Art. 325: la tercería con título no suspende si el ejecutor prefiere embargar otros bienes.
`terceriaConTituloSinOtrosBienes` es falso en ese caso.

Art. 269: hecho un reclamo sobre el título de crédito, la coactiva "se efectuará en razón del acto
administrativo que ponga fin al procedimiento". Mientras el reclamo está pendiente, el cobro espera
(I-2030). -/
def coactivaSuspendida (facilidadesConcedidas ordenJudicial facilidadesEnTramite
    terceriaConTituloSinOtrosBienes excepcionesConGarantia reclamoContraElTituloPendiente : Bool) :
    Bool :=
  facilidadesConcedidas || ordenJudicial || facilidadesEnTramite ||
    terceriaConTituloSinOtrosBienes || excepcionesConGarantia || reclamoContraElTituloPendiente

/-- Sin ninguno de esos seis motivos, el ejecutor no detiene el cobro. -/
theorem nada_mas_suspende :
    coactivaSuspendida false false false false false false = false := rfl

/-- Un reclamo pendiente contra el título de crédito basta para que el cobro espere. -/
example : coactivaSuspendida false false false false false true = true := by decide

/-! ## Art. 281: medidas cautelares -/

/-- Art. 281: el "monto máximo sobre el cual se podrá ordenar el secuestro, la retención o la
prohibición de enajenar bienes ascenderá al valor del saldo de la obligación". Lo que se retiene de
una cuenta bancaria. -/
def retencionEnCuenta (saldoEnCuenta saldoDeLaObligacion : Nat) : Nat :=
  min saldoEnCuenta saldoDeLaObligacion

/-- Art. 281: quien debe tiene que poder "acceder a la totalidad de los valores no retenidos". -/
def disponibleEnLaCuenta (saldoEnCuenta saldoDeLaObligacion : Nat) : Nat :=
  saldoEnCuenta - retencionEnCuenta saldoEnCuenta saldoDeLaObligacion

/-- Lo retenido y lo disponible suman la cuenta completa, y lo retenido no pasa de la deuda. -/
theorem retencion_no_excede_la_deuda (c d : Nat) :
    retencionEnCuenta c d ≤ d ∧ retencionEnCuenta c d + disponibleEnLaCuenta c d = c :=
  ⟨Nat.min_le_right c d, Nat.add_sub_of_le (Nat.min_le_left c d)⟩

/-- Una deuda de US$ 3.000 no bloquea una cuenta de US$ 10.000: quedan libres US$ 7.000. -/
example : disponibleEnLaCuenta (usd 10000) (usd 3000) = usd 7000 := by decide

/-- Art. 281, con el texto de la sentencia 40-21-IN/25: las medidas cesan con una póliza o garantía
bancaria, "incondicional y de cobro inmediato, por el valor reflejado en el título de crédito que
sustenta el procedimiento coactivo y los intereses devengados hasta la fecha de su emisión". -/
def cesanConGarantia (valorDelTitulo interesesHastaLaEmision garantia : Nat)
    (incondicionalYDeCobroInmediato : Bool) : Bool :=
  incondicionalYDeCobroInmediato && decide (valorDelTitulo + interesesHastaLaEmision ≤ garantia)

/-- La garantía ya no sube con el tiempo ni con las costas. Un título de US$ 10.000 con US$ 500 de
intereses se garantiza con US$ 10.500, aunque la deuda haya llegado a US$ 12.000. En tributos hay
que garantizar todo el saldo (Código Tributario, Art. 164). -/
theorem garantia_por_el_titulo_y_no_por_el_saldo :
    cesanConGarantia (usd 10000) (usd 500) (usd 10500) true = true ∧
      CodigoTributario.cesanLasMedidas (usd 12000) (usd 10500) = false := by decide

/-- Art. 281: si el avalúo de un bien basta, el ejecutor "no podrá disponer el secuestro o la
prohibición de enajenar de ningún otro bien"; si no, puede con otro "y así sucesivamente hasta
asegurar el pago de la obligación". Avalúos de los bienes que se secuestran, en el orden dado. -/
def bienesASecuestrar : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: _, 0 => []
  | avaluo :: resto, saldo + 1 => avaluo :: bienesASecuestrar resto (saldo + 1 - avaluo)

/-- Si el primer bien alcanza, es el único. -/
theorem un_bien_suficiente_es_el_unico (a : Nat) (r : List Nat) {s : Nat} (h : s ≤ a) (hs : 0 < s) :
    bienesASecuestrar (a :: r) s = [a] := by
  cases s with
  | zero => omega
  | succ n =>
    have h0 : n + 1 - a = 0 := by omega
    cases r <;> simp [bienesASecuestrar, h0]

/-- Si todos los bienes juntos cubren la deuda, los secuestrados también. -/
theorem los_secuestrados_cubren (bienes : List Nat) (s : Nat) (h : s ≤ bienes.sum) :
    s ≤ (bienesASecuestrar bienes s).sum := by
  induction bienes generalizing s with
  | nil => simpa [bienesASecuestrar] using h
  | cons a r ih =>
    cases s with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hr : n + 1 - a ≤ r.sum := by
        simp only [List.sum_cons] at h
        omega
      have := ih (n + 1 - a) hr
      simp only [bienesASecuestrar, List.sum_cons]
      omega

example : bienesASecuestrar [4000, 5000, 9000] 8000 = [4000, 5000] ∧
    bienesASecuestrar [9000, 4000, 5000] 8000 = [9000] := by decide

end LeyesEcuador.COA
