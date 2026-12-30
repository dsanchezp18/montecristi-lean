import LeyesEcuador.Basico

/-!
# El contrato de agencia (Código de Comercio, Arts. 481 a 499)

Autor: Daniel Sánchez

Los montos están en centavos. La duración de la relación se cuenta en meses completos (I-4212).

Lean prueba, entre otras cosas, que sin justa causa la indemnización crece con la duración y que,
si el principal prueba la justa causa, el agente no la tiene.
-/

namespace LeyesEcuador.CodigoComercio

namespace Agencia

/-! ## Arts. 481 a 485: quién es agente y qué puede hacer -/

structure Encargado where
  esComerciante : Bool
  estableYPermanente : Bool
  porCuentaDelPrincipal : Bool
  relacionLaboral : Bool
  representanteDelPrincipal : Bool
  deriving Repr, DecidableEq

/-- Art. 481: el agente es "un empresario comerciante" que "asume de manera estable y permanente
el encargo". Art. 482: "No se considerarán como agentes a los representantes del principal y en
general, a cualquier persona con la que mantenga una relación laboral." -/
def esAgente (e : Encargado) : Bool :=
  e.esComerciante && e.estableYPermanente && e.porCuentaDelPrincipal && !e.relacionLaboral &&
    !e.representanteDelPrincipal

theorem con_relacion_laboral_no_hay_agencia (e : Encargado) (h : e.relacionLaboral = true) :
    esAgente e = false := by simp [esAgente, h]

/-- Art. 484: puede concluir los negocios "únicamente cuando tenga atribuida expresamente esta
facultad". -/
def puedeConcluir (atribuidaExpresamente : Bool) : Bool := atribuidaExpresamente

/-- Art. 484: "La actuación del agente por medio de un subagente requerirá en todos los casos
autorización expresa del principal." Autorizado, "el subagente responderá directamente ante el
principal" (I-4208). -/
def subagenteValido (autorizacionExpresa : Bool) : Bool := autorizacionExpresa

/-- Art. 485: en la zona exclusiva, "se podrá acordar la obligación del principal de pagar una
comisión al agente; ante la falta de acuerdo, no habrá obligación alguna respecto del agente". El
Art. 493 da la mitad por los actos sin su intervención (I-4611). -/
def comisionPorNegocioDirecto (acordada : Option Centavos) : Centavos := acordada.getD 0

/-- Art. 485: "el principal podrá servirse de uno o varios agentes en una misma zona y para el
mismo ramo de actividades o productos, salvo pacto en contrario". -/
def variosAgentesPermitidos (pactoDeExclusiva : Bool) : Bool := !pactoDeExclusiva

/-! ## Arts. 488 a 490: obligaciones y forma -/

/-- Art. 488, literal d: comunicar la aceptación o el rechazo "dentro del plazo no mayor a ocho
días" (I-4209). -/
def respuestaOportuna (diaDeLaOperacion diaDeLaRespuesta : Nat) : Bool :=
  decide (diaDeLaRespuesta ≤ diaDeLaOperacion + 8)

/-- Art. 489: "El contrato de agencia contendrá la especificación de las facultades que se
encargue al agente, el tiempo de duración y el territorio en que las deberá desarrollar; así
como, la forma y periodicidad de la retribución económica". Art. 490: "El contrato deberá
formalizarse por escrito y registrarse para su publicidad". -/
structure Contrato where
  porEscrito : Bool
  registrado : Bool
  facultades : Bool
  duracion : Bool
  territorio : Bool
  formaYPeriodicidad : Bool
  deriving Repr, DecidableEq

def contratoFormalizado (c : Contrato) : Bool :=
  c.porEscrito && c.registrado && c.facultades && c.duracion && c.territorio && c.formaYPeriodicidad

/-- Art. 490: "No será oponible a terceros de buena fe, la falta de un contrato debidamente
otorgado entre el principal y el agente." -/
def faltaDeContratoOponible (terceroDeBuenaFe : Bool) : Bool := !terceroDeBuenaFe

/-! ## Arts. 491 a 495: la remuneración -/

/-- Art. 491: lo pactado; "Ante un defecto del acuerdo, la retribución se fijará conforme los usos
de comercio del lugar donde el agente ejerza su actividad." Si no los hay, la razonable. -/
def retribucion (pactada delUso : Option Centavos) (razonable : Centavos) : Centavos :=
  pactada.getD (delUso.getD razonable)

/-- Art. 492: tiene derecho "cuando el acto u operación de comercio haya concluido como
consecuencia de su intervención profesional"; se entiende concluido cuando se puso en
consideración del principal (I-4210). Art. 493: sin su intervención, con exclusividad,
"a un cincuenta por ciento de la retribución"; los negocios que concierta el propio principal van
por el Art. 485 (I-4611). -/
def derechoDelAgente (retribucionPactada : Centavos) (puestaEnConsideracion conSuIntervencion
    tieneExclusividad : Bool) : Centavos :=
  if conSuIntervencion then (if puestaEnConsideracion then retribucionPactada else 0)
  else if tieneExclusividad then porcentaje 50 retribucionPactada else 0

theorem sin_intervencion_ni_exclusiva_nada (r : Centavos) (p : Bool) :
    derechoDelAgente r p false false = 0 := rfl

/-- Art. 494: casos en que hay retribución aunque el negocio no se lleve a cabo por causas
imputables al principal. -/
inductive Frustracion where
  | loEfectuaElPrincipal
  | enElTerritorioDelAgente
  | acuerdaNoConcluir
  | ninguna
  deriving Repr, DecidableEq

/-- Art. 494: "El agente tendrá derecho a su retribución económica aunque el negocio no se lleve a
cabo por causas imputables al principal" en los tres casos que enumera (I-4211). -/
def cobraPeseAFrustracion (imputableAlPrincipal : Bool) (f : Frustracion) : Bool :=
  imputableAlPrincipal && decide (f ≠ .ninguna)

/-- Art. 494: la ejecución parcial por muerte del agente o fin sin causa imputable a este da "la
retribución proporcional al negocio desarrollado que llegue a concretarse". -/
def retribucionProporcional (retribucionTotal concretado total : Nat) : Nat :=
  retribucionTotal * concretado / total

/-- Art. 495: a falta de disposición del contrato, se paga "al momento en que el agente hubiere
ejecutado el acto u operación de comercio que da derecho a la misma". -/
def diaDePago (pactado : Option Nat) (diaDeEjecucion : Nat) : Nat := pactado.getD diaDeEjecucion

/-! ## Arts. 496 a 499: terminación -/

/-- Art. 496: "Si en el contrato no se hubiere fijado una duración determinada se entenderá que ha
sido pactado por tiempo indefinido." -/
def indefinido (duracionFijada : Option Nat) : Bool := duracionFijada.isNone

/-- Art. 497: justas causas para terminar unilateralmente. -/
inductive JustaCausa where
  | incumplimiento
  | violacionDeLeyes
  | actoQueAfectaGravemente
  | quiebraOInsolvencia
  | liquidacionOCese
  deriving Repr, DecidableEq

/-- Art. 497: "La terminación por justa causa será demandada ante el juez competente", y la
suspensión de las actividades del agente se ordena "inmediatamente sin que pueda haber oposición
alguna a ello". -/
def seOrdenaSuspension (hayDemandaPorJustaCausa seSolicita : Bool) : Bool :=
  hayDemandaPorJustaCausa && seSolicita

/-- Art. 498: la indemnización es "equivalente al promedio de utilidades que le hubiese generado
la relación con el principal, multiplicado por el número de años que ésta hubiese durado, más su
respectiva fracción". Con la utilidad promedio anual y la duración en meses (I-4212). -/
def indemnizacion (promedioAnual meses : Nat) : Nat := promedioAnual * meses / 12

/-- Dos años y medio con US$ 1 000 de promedio anual: US$ 2 500. -/
example : indemnizacion (usd 1000) 30 = usd 2500 := by decide

theorem indemnizacion_crece_con_la_duracion (p a b : Nat) (h : a ≤ b) :
    indemnizacion p a ≤ indemnizacion p b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

/-- Quién termina y si prueba la justa causa. Art. 498: si el principal no demuestra la justa
causa, paga; si el agente termina sin ella, el principal tiene "los mismos derechos"; si la justa
causa es imputable al agente, "no tendrá el agente derecho a indemnización o pago alguno".
Art. 498: a la indemnización se suma "el resarcimiento de otros perjuicios". La justa causa
imputable al principal no la regula este artículo. Lo que recibe el agente y lo que recibe el
principal. -/
def alTerminar (terminaElPrincipal justaCausaProbada : Bool)
    (promedioAnual meses otrosPerjuicios : Nat) : Nat × Nat :=
  if justaCausaProbada then (0, 0)
  else if terminaElPrincipal then (indemnizacion promedioAnual meses + otrosPerjuicios, 0)
  else (0, indemnizacion promedioAnual meses + otrosPerjuicios)

theorem justa_causa_sin_indemnizacion (p m o : Nat) :
    alTerminar true true p m o = (0, 0) := rfl

/-- Art. 499: al terminar, el agente cobra "cualquier valor que estuviere pendiente de pagarse",
contando los contratos perfeccionados por su gestión "aun cuando ya no le corresponda
concluirlo". Se paga también si terminó por justa causa imputable al agente (I-4612). -/
def pendienteAlTerminar (yaPendiente porContratosPerfeccionados : Centavos) : Centavos :=
  yaPendiente + porContratosPerfeccionados

end Agencia

end LeyesEcuador.CodigoComercio
