import LeyesEcuador.CodigoComercio.ContratosDistribucion

/-!
# Franquicia y know-how (Código de Comercio, Arts. 561 a 584)

Autor: Daniel Sánchez

Lean prueba, entre otras cosas, que la franquicia sin retribución no está completa y que la
información del dominio público no se protege.
-/

namespace LeyesEcuador.CodigoComercio

namespace Franquicia

/-! ## Arts. 561 a 564: el contrato -/

/-- Art. 561: los términos "se entienden confidenciales para las partes y para las autoridades",
salvo disposición en contrario, salvo que una autoridad los requiera para sus fines y en
procesos judiciales o arbitrales (I-4224). -/
def puedeRevelar (disposicionEnContrario requeridaPorAutoridad enProceso : Bool) : Bool :=
  disposicionEnContrario || requeridaPorAutoridad || enProceso

/-- Art. 563: contenido mínimo, literales a) a j). -/
structure Contrato where
  porEscrito : Bool
  partes : Bool
  contenido : Bool
  duracion : Bool
  retribucion : Bool
  extincion : Bool
  territorio : Bool
  derechosOtorgados : Bool
  garantias : Bool
  confidencialidad : Bool
  otrosTerminos : Bool
  deriving Repr, DecidableEq

/-- Art. 561: "El contrato de franquicia se otorgará por escrito". Art. 562: "Es un elemento
esencial del contrato de franquicia que se determine la retribución económica en favor del
franquiciante". Art. 563: "El contrato de franquicia deberá comprender, al menos, lo
siguiente". -/
def completo (c : Contrato) : Bool :=
  c.porEscrito && c.partes && c.contenido && c.duracion && c.retribucion && c.extincion &&
    c.territorio && c.derechosOtorgados && c.garantias && c.confidencialidad && c.otrosTerminos

theorem sin_retribucion_incompleta (c : Contrato) (h : c.retribucion = false) :
    completo c = false := by simp [completo, h]

/-- Art. 563: "Serán nulas las cláusulas o pactos que tengan por objeto o efecto restringir la
competencia de manera injustificada". Art. 566: "serán nulas las imposiciones que se pacten en
razón de estos controles" con ese objeto o efecto. -/
def clausulaValida (restringeCompetencia justificada : Bool) : Bool :=
  !restringeCompetencia || justificada

/-- Art. 564: en duración y extinción se aplica la distribución "en todo aquello que no haya sido
regulado por las partes". Preaviso de una franquicia indefinida, en días (ver el Art. 547). -/
def preaviso (pactado : Option Nat) : Nat := pactado.getD 90

/-- Sin pacto, la franquicia termina a los noventa días, como la distribución. -/
theorem preaviso_de_distribucion (d : Nat) :
    d + preaviso none = Distribucion.diaDeTerminacion d := rfl

/-! ## Arts. 565, 566, 568 y 575: deberes -/

/-- Art. 565: el franquiciado debe reserva de lo que reciba "durante la etapa precontractual,
durante la ejecución del contrato e incluso después de la terminación del mismo". -/
inductive Etapa where
  | precontractual
  | ejecucion
  | posterior
  deriving Repr, DecidableEq

def debeReserva : Etapa → Bool
  | _ => true

/-- Art. 566: "Salvo disposición en contrario, el contrato de franquicia conlleva la autorización
para utilizar el nombre comercial, signos distintivos" y lo demás necesario. -/
def autorizaSignos (disposicionEnContrario : Bool) : Bool := !disposicionEnContrario

/-- Art. 567, literales a) a c): denominación o rótulo común, presentación uniforme y saber
hacer. -/
inductive Elemento where
  | denominacionComun
  | presentacionUniforme
  | saberHacer
  | noCompetencia
  | asistenciaContinua
  deriving Repr, DecidableEq

/-- Art. 568: en los literales a), b) y c) "el contrato de franquicia incluirá la licencia de uso
del derecho de que se trate". -/
def exigeLicencia : Elemento → Bool
  | .denominacionComun | .presentacionUniforme | .saberHacer => true
  | _ => false

/-- Art. 575: el franquiciado no puede modificar el modelo "sin la autorización expresa y por
escrito del franquiciante". -/
def puedeModificarElModelo (autorizacionExpresa porEscrito : Bool) : Bool :=
  autorizacionExpresa && porEscrito

/-! ## Arts. 579 a 582 y 584: la información no divulgada -/

structure Informacion where
  constaEnSoporte : Bool
  guardadaEnConfidencia : Bool
  dominioPublico : Bool
  evidenteParaUnTecnico : Bool
  debeDivulgarsePorLeyUOrden : Bool
  deriving Repr, DecidableEq

/-- Art. 579: debe guardarse "con carácter confidencial" y "deberá constar en documentos, medios
electrónicos o magnéticos". Art. 580: no se protege la que "Sea del dominio público", la
evidente para un técnico ni la que "Deba ser divulgada por disposición legal u orden
judicial". -/
def protegida (i : Informacion) : Bool :=
  i.constaEnSoporte && i.guardadaEnConfidencia && !i.dominioPublico && !i.evidenteParaUnTecnico &&
    !i.debeDivulgarsePorLeyUOrden

theorem dominio_publico_no_se_protege (i : Informacion) (h : i.dominioPublico = true) :
    protegida i = false := by simp [protegida, h]

/-- Art. 581: el licenciatario "tendrá la obligación de no divulgarla por ningún medio, salvo
pacto en contrario". -/
def puedeDivulgar (pactoEnContrario : Bool) : Bool := pactoEnContrario

/-- Art. 582: responden quienes actuaron contra los usos honestos usando, adquiriendo o
divulgando sin autorización, "asimismo, los que obtengan beneficios económicos de tales actos o
prácticas". Los dos primeros parámetros describen el acto, propio o ajeno, del que sale el
beneficio. -/
def responde (usoHonesto autorizado usoAdquirioODivulgo obtieneBeneficio : Bool) : Bool :=
  !usoHonesto && !autorizado && (usoAdquirioODivulgo || obtieneBeneficio)

/-- El licenciatario que gana con un uso honesto y autorizado no responde. -/
example : responde true true true true = false := by decide

/-- Art. 584, literal b: no otorgar licencias ni cederlas "sin autorización del licenciante".
Literal d: finalizado el plazo "deberá abstenerse en general de ostentar, o utilizar" el
know-how. -/
def licenciatarioPuedeUsar (contratoVigente : Bool) : Bool := contratoVigente

def puedeSublicenciar (autorizaElLicenciante contratoVigente : Bool) : Bool :=
  autorizaElLicenciante && contratoVigente

end Franquicia

end LeyesEcuador.CodigoComercio
