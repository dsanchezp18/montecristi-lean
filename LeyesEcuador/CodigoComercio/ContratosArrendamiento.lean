import LeyesEcuador.Basico

/-!
# Arrendamiento de locales y arrendamiento mercantil (Código de Comercio, Arts. 421 a 439)

Autor: Daniel Sánchez

Los montos están en centavos. Los plazos del arrendamiento mercantil se cuentan en años.

Lean prueba, entre otras cosas, que el leasing sin seguro contra todo riesgo no cumple la ley y que
ningún arrendamiento mercantil de inmueble de menos de cinco años es válido.
-/

namespace LeyesEcuador.CodigoComercio

namespace Arrendamiento

/-! ## Arts. 421 a 426: locales comerciales -/

/-- Lo que el contrato impone al arrendatario en materia de proveeduría. -/
inductive Imposicion where
  | venderMarcas
  | adquirirAProveedor
  | proveedorDeMantenimiento
  deriving Repr, DecidableEq

/-- Art. 421: "el arrendatario no podrá ser obligado a vender productos o prestar servicios de
determinadas marcas comerciales o adquirirlos a determinados proveedores". La prohibición alcanza
al mantenimiento, "salvo que así lo hubiesen decidido expresamente los contratantes". -/
def imposicionValida : Imposicion → (pactoExpreso : Bool) → Bool
  | .proveedorDeMantenimiento, pacto => pacto
  | _, _ => false

theorem marcas_nunca_se_imponen (p : Bool) :
    imposicionValida .venderMarcas p = false ∧ imposicionValida .adquirirAProveedor p = false :=
  ⟨rfl, rfl⟩

/-- Art. 421: "El arrendatario no podrá modificar el uso, rubro comercial, denominación y/o
marca, establecidos en el respectivo contrato de arrendamiento." -/
def cambioDeUsoPermitido (estaEnElContrato cambia : Bool) : Bool := !(estaEnElContrato && cambia)

/-- Art. 422: especificaciones que el contrato contiene "al menos". -/
structure Contenido where
  especificacionesFisicas : Bool
  destino : Bool
  duracion : Bool
  canon : Bool
  obligacionesDelArrendador : Bool
  obligacionesDelArrendatario : Bool
  deriving Repr, DecidableEq

/-- Art. 422: "El contrato de arrendamiento contendrá, al menos, las especificaciones físicas del
inmueble arrendado y de la edificación que lo contiene". Art. 425: "El contrato de arrendamiento
de locales comerciales se deberá otorgar por escrito." -/
def contratoCompleto (porEscrito : Bool) (c : Contenido) : Bool :=
  porEscrito && c.especificacionesFisicas && c.destino && c.duracion && c.canon &&
    c.obligacionesDelArrendador && c.obligacionesDelArrendatario

theorem sin_escrito_no_hay_contrato (c : Contenido) : contratoCompleto false c = false := by
  simp [contratoCompleto]

/-- Art. 423: "El arrendador no es responsable de la obtención de permisos o autorizaciones que se
requieran para el desarrollo de la actividad para la cual se toma en arriendo el local comercial,
salvo que las partes lo hayan acordado expresamente en el contrato." -/
def arrendadorRespondePorPermisos (acordadoExpresamente : Bool) : Bool := acordadoExpresamente

/-- Art. 424: "El arrendatario no podrá ceder el local arrendado si aquello no estuviese permitido
expresamente por el arrendador." -/
def puedeCederElLocal (permisoExpreso : Bool) : Bool := permisoExpreso

/-- Art. 426: se presume "la mala fe del arrendador en estos casos, salvo que demuestre que es el
arrendatario quien ha distorsionado el uso del local". Los casos son los contratos que, bajo el
título de local comercial, encierran uno de vivienda. -/
def presumeMalaFeDelArrendador (encubreVivienda distorsionoElArrendatario : Bool) : Bool :=
  encubreVivienda && !distorsionoElArrendatario

example : presumeMalaFeDelArrendador true false = true ∧
    presumeMalaFeDelArrendador true true = false := by decide

/-! ## Art. 427 y 428: cuándo hay arrendamiento mercantil -/

/-- Qué pasa si el arrendatario prorroga. -/
structure Prorroga where
  rentaOriginal : Centavos
  rentaDeProrroga : Centavos
  incluyeServicios : Bool
  deriving Repr, DecidableEq

/-- Art. 427, literal e, número 2: "Durante la prórroga la renta deberá ser inferior a la pactada
originalmente, a menos que el contrato incluya mantenimiento, suministro de partes, asistencia u
otros servicios." -/
def prorrogaValida (p : Prorroga) : Bool :=
  p.incluyeServicios || decide (p.rentaDeProrroga < p.rentaOriginal)

structure Leasing where
  porEscrito : Bool
  inscrito : Bool
  plazoForzosoAnios : Nat
  inmueble : Bool
  /-- Vida útil del bien, en años; importa solo para los muebles. -/
  vidaUtilAnios : Nat
  rentasDelPlazoForzoso : Centavos
  opcionDeCompra : Centavos
  precioDeAdquisicion : Centavos
  arrendadorEsPropietario : Bool
  ofreceLosCuatroDerechos : Bool
  seguroContraTodoRiesgo : Bool
  deriving Repr, DecidableEq

/-- Art. 427, literal c: "Que la renta a pagarse durante el plazo forzoso, más el precio señalado
a la opción de compra de qué se trata más adelante, excedan del precio en que el arrendador
adquirió el bien". -/
def cubreElPrecio (l : Leasing) : Bool :=
  decide (l.precioDeAdquisicion < l.rentasDelPlazoForzoso + l.opcionDeCompra)

/-- Art. 427, literal e, número 1: el precio de la opción "no será inferior al 20% del total de
rentas devengadas". Aquí las devengadas son las del plazo forzoso (I-4201). -/
def opcionSuficiente (rentasDevengadas opcion : Centavos) : Bool :=
  decide (rentasDevengadas * 20 ≤ opcion * 100)

/-- Art. 428: "El plazo forzoso en los contratos de arrendamiento mercantil de bienes inmuebles,
no podrá ser inferior a 5 años. En los demás bienes se entenderá que ha de coincidir con su lapso
de vida útil." -/
def plazoValido (l : Leasing) : Bool :=
  if l.inmueble then decide (5 ≤ l.plazoForzosoAnios)
  else decide (l.plazoForzosoAnios = l.vidaUtilAnios)

/-- Art. 427: "Se entenderá que existe arrendamiento mercantil de bienes muebles o inmuebles
cuando se cumplan los siguientes requisitos". Art. 438: "Es obligatorio que los bienes arrendados
estén cubiertos por un seguro contra todo riesgo." El seguro es una obligación aparte y no un
requisito de existencia, así que no entra aquí. -/
def hayArrendamientoMercantil (l : Leasing) : Bool :=
  l.porEscrito && l.inscrito && decide (0 < l.plazoForzosoAnios) && cubreElPrecio l &&
    l.arrendadorEsPropietario && l.ofreceLosCuatroDerechos &&
    opcionSuficiente l.rentasDelPlazoForzoso l.opcionDeCompra

/-- Art. 438: el leasing que existe cumple la ley solo con el seguro y con el plazo del Art. 428. -/
def cumpleLaLey (l : Leasing) : Bool :=
  hayArrendamientoMercantil l && plazoValido l && l.seguroContraTodoRiesgo

theorem inmueble_de_menos_de_cinco_anios (l : Leasing) (hi : l.inmueble = true)
    (h : l.plazoForzosoAnios < 5) : cumpleLaLey l = false := by
  have : ¬ 5 ≤ l.plazoForzosoAnios := by omega
  simp [cumpleLaLey, plazoValido, hi, this]

theorem sin_seguro_no_cumple (l : Leasing) (h : l.seguroContraTodoRiesgo = false) :
    cumpleLaLey l = false := by simp [cumpleLaLey, h]

/-- Un equipo comprado en US$ 10 000, arrendado cinco años por US$ 9 000 en rentas con opción de
US$ 1 800 (el 20 %), es leasing; con opción de US$ 1 000 ya no, porque queda bajo el 20 %. El
segundo equipo costó US$ 9 000, para que solo falle el 20 %. -/
example :
    cumpleLaLey ⟨true, true, 5, false, 5, usd 9000, usd 1800, usd 10000, true, true, true⟩ = true ∧
    cumpleLaLey ⟨true, true, 5, false, 5, usd 9000, usd 1000, usd 9000, true, true, true⟩
      = false := by decide

/-! ## Arts. 429 a 431: amortización, impuestos e importación -/

/-- Art. 429: "Las utilidades originadas en esos bienes con posterioridad a su amortización, se
considerarán ganancias ocasionales de capital." Los años de amortización son los del plazo forzoso
solo si el propietario los prefirió "a las normas generales". -/
def gananciaOcasional (anioDeLaUtilidad aniosDeAmortizacion utilidad : Nat) : Nat :=
  if aniosDeAmortizacion < anioDeLaUtilidad then utilidad else 0

example : gananciaOcasional 4 5 100 = 0 ∧ gananciaOcasional 6 5 100 = 100 := by decide

/-- Art. 430: "Cuando el arrendatario ejerciera la opción de compra por el valor residual, éste se
considerará la base imponible" de los impuestos que graven la transferencia del dominio. -/
def baseImponibleDeLaTransferencia (valorResidual _valorComercial : Centavos) : Centavos :=
  valorResidual

theorem base_no_depende_del_valor_comercial (r a b : Centavos) :
    baseImponibleDeLaTransferencia r a = baseImponibleDeLaTransferencia r b := rfl

/-! ## Arts. 432 a 437 y 439: derechos de las partes -/

/-- Art. 432: "Salvo pacto en contrario, el arrendador mercantil no responderá frente al
arrendatario por la evicción ni por los vicios ocultos de la cosa arrendada." -/
def respondePorEviccionOVicios (pactoEnContrario : Bool) : Bool := pactoEnContrario

/-- Grados de culpa. -/
inductive Culpa where
  | grave
  | leve
  | levisima
  deriving Repr, DecidableEq

/-- Art. 432: "el arrendador sí será responsable ante el arrendatario hasta de la culpa leve".
Se lee como la regla de las demás obligaciones del arrendador, sin tocar la exclusión de
evicción y vicios (I-4200). -/
def respondePorCulpa : Culpa → Bool
  | .levisima => false
  | _ => true

/-- Hechos que permiten recuperar la cosa. -/
inductive Causa where
  | incumplimiento
  | terminacionDePlazo
  | muerteODisolucion
  | embargoOProhibicionPorDeudas
  | otra
  deriving Repr, DecidableEq

/-- Art. 433: el arrendador puede "recuperar inmediatamente la cosa arrendada" por incumplimiento,
terminación de plazo, muerte o disolución, o embargo o prohibición de enajenar. Basta lo afirmado
en la demanda con el contrato "debidamente inscrito" y, cuando sea del caso, documentos públicos
del hecho. La sentencia es apelable "sólo en el efecto devolutivo" (I-4202). -/
def puedeRecuperar (c : Causa)
    (contratoInscrito haceFaltaPrueba hayDocumentoPublico : Bool) : Bool :=
  decide (c ≠ .otra) && contratoInscrito && (!haceFaltaPrueba || hayDocumentoPublico)

/-- Art. 434: "Los derechos del arrendatario mercantil sólo podrán ser transferidos con el
consentimiento del arrendador." -/
def transferenciaValida (consienteElArrendador : Bool) : Bool := consienteElArrendador

/-- Art. 434: "La muerte del arrendatario o su disolución darán derecho al arrendador a declarar
la terminación del contrato." -/
def puedeTerminarPorMuerte (murioODisuelto : Bool) : Bool := murioODisuelto

/-- Art. 435: el arrendador puede recuperar los bienes y "dichos bienes no entrarán a la masa del
concurso de acreedores, ni podrán ser objeto de convenio". Masa del concurso, bienes propios
más los arrendados. -/
def masaDelConcurso (bienesPropios _enLeasing : Centavos) : Centavos := bienesPropios

theorem leasing_fuera_de_la_masa (p a b : Centavos) :
    masaDelConcurso p a = masaDelConcurso p b := rfl

/-- Art. 436: se puede pactar la renta en divisas si el arrendador contrajo un crédito externo,
pero "No cabrá esta estipulación si el crédito externo no se encuentra registrado por el Banco
Central del Ecuador." -/
def rentaEnDivisasValida (hayCreditoExterno registradoEnElBanco : Bool) : Bool :=
  hayCreditoExterno && registradoEnElBanco

/-- Art. 439: "Todos los contratos de arrendamiento mercantil o leasing deberán ser inscritos en
el Registro Mercantil o Registro de la Propiedad con funciones y facultades de Registro Mercantil
del cantón en que las partes hayan determinado que se conservará el bien." -/
def inscripcionCorrecta (cantonDelRegistro cantonDelBien : Nat) : Bool :=
  decide (cantonDelRegistro = cantonDelBien)

end Arrendamiento

end LeyesEcuador.CodigoComercio
