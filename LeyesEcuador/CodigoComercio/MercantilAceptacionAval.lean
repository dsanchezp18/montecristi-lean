import LeyesEcuador.Basico
import LeyesEcuador.COGEP.Terminos
import LeyesEcuador.CodigoComercio.MercantilVencimientoPago

/-!
# Aceptación y aval de la letra de cambio (Código de Comercio, Arts. 134 a 142, 144 y 145)

Autor: Daniel Sánchez

Dónde y hasta cuándo se presenta la letra, qué aceptación vale y a quién garantiza el aval. La
copia es la de la última reforma del 13-X-2025. Las fechas son las de COGEP.Terminos o números de
día.
-/

namespace LeyesEcuador.CodigoComercio

open COGEP (Fecha ultimoDiaDelPlazo)

/-- Art. 134: "La letra de cambio podrá ser, hasta el vencimiento, presentada para su aceptación al
girado, en el lugar de su domicilio, por el portador o aun por un simple poseedor." -/
def presentacionAAceptacionPosible (dia vencimiento : Nat) : Bool := decide (dia ≤ vencimiento)

example : presentacionAAceptacionPosible 31 30 = false := by decide

/-- Lo que el girador dispone sobre la aceptación (Art. 135). -/
structure ClausulaDeAceptacion where
  prohibePresentar : Bool
  domiciliada : Bool
  aCiertoPlazoDeVista : Bool
  deriving Repr, DecidableEq

/-- Art. 135: el girador "Podrá prohibir en la letra la presentación a la aceptación, a no ser que se
trate de una letra de cambio domiciliada o girada a cierto plazo de vista." -/
def prohibicionDePresentarVale (c : ClausulaDeAceptacion) : Bool :=
  c.prohibePresentar && !c.domiciliada && !c.aCiertoPlazoDeVista

/-- Art. 135: todo endosante puede exigir la presentación "a menos que el librador haya declarado que
dicha letra no está sujeta a aceptación." -/
def endosantePuedeExigirPresentacion (libradorDeclaroNoSujeta : Bool) : Bool :=
  !libradorDeclaroNoSujeta

example : prohibicionDePresentarVale ⟨true, false, true⟩ = false := by decide
example : prohibicionDePresentarVale ⟨true, false, false⟩ = true := by decide

/-- Art. 136: la letra a cierto plazo de vista "deberá ser presentada para su aceptación dentro de
seis meses de su fecha de emisión. El girador podrá abreviar este último plazo o estipular uno más
largo. Los endosantes podrán abreviar estos plazos." El plazo del girador va en meses; los
endosantes solo lo abrevian. -/
def plazoDeAceptacionEnMeses (delGirador : Option Nat) (delEndosante : Option Nat) : Nat :=
  let base := delGirador.getD 6
  match delEndosante with
  | some m => min m base
  | none => base

/-- Art. 136: el último día del plazo. Si no es hábil, se prorroga al siguiente hábil (Art. 181). -/
def ultimoDiaParaAceptacion (habil : Fecha → Bool) (emision : Fecha) (meses : Nat) : Fecha :=
  primeraFechaHabilDesde habil 30 (ultimoDiaDelPlazo emision meses)

theorem el_endosante_no_alarga (g : Option Nat) (m : Nat) :
    plazoDeAceptacionEnMeses g (some m) ≤ plazoDeAceptacionEnMeses g none := by
  simp only [plazoDeAceptacionEnMeses]
  exact Nat.min_le_right _ _

/-- Los seis meses acaban el domingo 28 de febrero de 2027 y se prorrogan al lunes. -/
example : ultimoDiaParaAceptacion (fun f => decide (f ≠ ⟨2027, 2, 28⟩)) ⟨2026, 8, 31⟩
    (plazoDeAceptacionEnMeses none none) = ⟨2027, 3, 1⟩ := by decide

/-- Art. 137: "El girado podrá pedir que se le haga una segunda presentación al día siguiente de la
primera. Los interesados no podrán alegar que no se accedió a su petición, sino en el caso de que
ésta se halle mencionada en el protesto." -/
def puedeAlegarseSegundaPresentacionNegada (constaEnElProtesto : Bool) : Bool := constaEnElProtesto

def diaDeSegundaPresentacion (primera : Nat) : Nat := primera + 1

/-- Art. 138: la aceptación se escribe en la letra con la palabra aceptada o equivalente y la firma
del girado; "La simple firma del girado puesta en la cara anterior de la letra equivaldrá a la
aceptación." -/
def hayAceptacion (firmaDelGirado conPalabra enLaCaraAnterior : Bool) : Bool :=
  firmaDelGirado && (conPalabra || enLaCaraAnterior)

example : hayAceptacion true false true = true := by decide
example : hayAceptacion false true true = false := by decide

/-- Art. 138: a cierto plazo de vista, o con plazo de presentación pactado, la aceptación "deberá
llevar la fecha en que se haya efectuado"; a falta de fecha el portador hace constar la omisión por
protesto para conservar sus recursos contra endosantes y girador. -/
def conservaRecursosSinFecha (exigeFecha conFecha protestoDeOmision : Bool) : Bool :=
  !exigeFecha || conFecha || protestoDeOmision

example : conservaRecursosSinFecha true false false = false := by decide

/-- Qué dice el girado al aceptar. -/
inductive RespuestaDelGirado where
  | pura (importe : Centavos)
  | parcial (importe : Centavos)
  | condicionada (importe : Centavos)
  | conOtraModificacion (importe : Centavos)
  deriving Repr, DecidableEq

/-- Art. 139: "La aceptación será incondicional, pero podrá limitarse a una parte del importe de la
letra. Cualquier otra modificación que la aceptación haga a los términos de la letra de cambio
equivaldrá a rehusar la aceptación. Sin embargo, el aceptante quedará obligado en los términos de
su aceptación." -/
def esAceptacionRehusada : RespuestaDelGirado → Bool
  | .condicionada _ | .conOtraModificacion _ => true
  | _ => false

/-- Art. 139: lo que obliga al aceptante, también si su aceptación equivale a rehusar. -/
def importeQueObligaAlAceptante (total : Centavos) : RespuestaDelGirado → Centavos
  | .pura _ => total
  | .parcial n | .condicionada n | .conOtraModificacion n => min n total

/-- Quien acepta todo y cambia otro término queda obligado por ese importe. -/
example : esAceptacionRehusada (.conOtraModificacion (usd 1000)) = true ∧
    importeQueObligaAlAceptante (usd 1000) (.conOtraModificacion (usd 1000)) = usd 1000 := by decide

theorem no_se_acepta_mas_que_la_letra (t : Centavos) (r : RespuestaDelGirado) :
    importeQueObligaAlAceptante t r ≤ t := by
  cases r <;> simp only [importeQueObligaAlAceptante]
  · exact Nat.le_refl _
  all_goals exact Nat.min_le_right _ _

/-- Art. 140: con un lugar de pago distinto del domicilio del girado y sin persona designada, la
aceptación la indica; "A falta de esta indicación, el aceptante se reputará obligado a pagar él mismo
en el lugar del pago." Devuelve quién paga; 0 es el aceptante. -/
def quienPagaEnLugarDistinto (indicadoEnLaAceptacion : Option Nat) : Nat :=
  indicadoEnLaAceptacion.getD 0

/-- Art. 141: "Por la aceptación, el girado se obliga a pagar la letra de cambio a su vencimiento. A
falta de pago, el portador, aun cuando él mismo sea el girador, tiene contra el aceptante una acción
directa". -/
def hayAccionDirectaContraElGirado (acepto vencida pagado _portadorEsElGirador : Bool) :
    Bool :=
  acepto && vencida && !pagado

theorem el_girador_portador_tambien_demanda (a v p : Bool) :
    hayAccionDirectaContraElGirado a v p true = hayAccionDirectaContraElGirado a v p false := rfl

/-- Art. 142: la aceptación tachada antes de entregar el documento "se considerará rehusada. Sin
embargo, el girado se obligará en los términos de su aceptación, si la hubiere testado después de
comunicar por escrito, al portador o a cualquiera de los signatarios, que ha aceptado la letra." -/
def aceptacionTachadaObliga (comunicoPorEscritoAntesDeTestar : Bool) : Bool :=
  comunicoPorEscritoAntesDeTestar

example : aceptacionTachadaObliga false = false := rfl

/-! ## Arts. 144 y 145: el aval -/

/-- Quiénes pueden haber firmado en la cara anterior. -/
inductive FirmanteEnElAnverso where
  | girado
  | girador
  | otro
  deriving Repr, DecidableEq

/-- Art. 144: se considera aval la sola firma en la cara anterior, "salvo cuando se trate de la firma
del girado o del girador." -/
def firmaEnElAnversoEsAval : FirmanteEnElAnverso → Bool
  | .otro => true
  | _ => false

/-- Art. 144: "El aval deberá indicar por cuenta de quien se da. A falta de esa indicación quedarán
garantizadas las obligaciones de todas las partes suscriptoras del título." -/
def avaladosDeLaLetra (porCuentaDe : Option Nat) (suscriptores : List Nat) : List Nat :=
  match porCuentaDe with
  | some p => [p]
  | none => suscriptores

example : avaladosDeLaLetra none [1, 2] = [1, 2] := rfl

/-- Art. 145: el avalista queda obligado como el avalado y "Su obligación será válida aun cuando la
obligación que haya garantizado fuere nula por cualquier causa que no sea vicio de forma." Entre
esta regla y la del Art. 94 rige, para la letra, la especial (I-4009). -/
def avalistaDeLaLetraObligado (avaladoNulo vicioDeForma : Bool) : Bool :=
  !avaladoNulo || !vicioDeForma

example : avalistaDeLaLetraObligado true false = true := by decide
example : avalistaDeLaLetraObligado true true = false := by decide

end LeyesEcuador.CodigoComercio
