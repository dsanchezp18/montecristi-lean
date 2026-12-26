import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.PropiedadHorizontal.HorizontalExpensas

/-!
# Pisos, bienes comunes y destrucción del edificio (Ley de Propiedad Horizontal, Arts. 1, 14 a 19 y dos innumerados)

Autor: Daniel Sánchez

Art. 14:

> Mientras exista el edificio, ninguno de los copropietarios podrá pedir la división del suelo ni
> de los demás bienes comunes.

Qué unidades pueden tener dueño propio, cuándo se rompe la indivisión, a dónde va el dinero del
seguro y qué debe llevar la escritura. Los montos están en centavos.

Lean prueba que, dañado el edificio, siempre se puede pedir la división o hay que reparar, y nunca
las dos cosas (Arts. 14 y 15), y que el reparto del seguro no pasa de lo que pagó la aseguradora
(Art. 18).
-/

namespace LeyesEcuador.PropiedadHorizontal

open Constitucion (alMenos)

/-! ## Art. 1: qué puede tener dueño propio -/

/-- Art. 1: los pisos, departamentos, locales y casas pueden ser de distintos dueños "cuando sean
independientes y tengan salida a una vía u otro espacio público directamente o a un espacio
condominial conectado y accesible desde un espacio público". El título también puede tomar como
unidad "los subsuelos y las buhardillas habitables"; se pide que sea habitable solo a la
buhardilla (I-3409). -/
def puedeTenerDuenoPropio (independiente salidaDirecta porEspacioCondominial : Bool)
    (esBuhardilla habitable : Bool) : Bool :=
  independiente && (salidaDirecta || porEspacioCondominial) && (!esBuhardilla || habitable)

example : puedeTenerDuenoPropio true false true false false = true ∧
    puedeTenerDuenoPropio true false false false false = false ∧
    puedeTenerDuenoPropio false true true false false = false := by decide

/-- Nombre de cada planta. -/
inductive Planta where
  | baja
  | piso (numero : Nat)
  | subsuelo (numero : Nat)
  deriving Repr, DecidableEq

/-- Art. 1: planta baja es "la que está a nivel de la calle a que tiene frente el edificio, o a la
calle de nivel más bajo cuando el edificio tenga frente a más de una calle, o del nivel del terreno
sobre el que esté construido el edificio". "Se denomina primer
piso al que queda inmediatamente encima de la planta baja". Los subsuelos toman "el número
ordinal, conforme se alejan de la planta baja". `n` cuenta desde la planta baja: 0, hacia arriba
los positivos y hacia abajo los negativos. -/
def nombreDeLaPlanta : Int → Planta
  | .ofNat 0 => .baja
  | .ofNat (n + 1) => .piso (n + 1)
  | .negSucc n => .subsuelo (n + 1)

/-- En un edificio de `plantas` plantas desde la calle, el último piso lleva un número menos. -/
theorem ultimo_piso (plantas : Nat) (h : 2 ≤ plantas) :
    nombreDeLaPlanta ((plantas - 1 : Nat) : Int) = .piso (plantas - 1) := by
  match plantas, h with
  | n + 2, _ => rfl

example : nombreDeLaPlanta 9 = .piso 9 ∧ nombreDeLaPlanta (-2) = .subsuelo 2 := by decide

/-- Art. 1: "Los entrepisos formarán parte de la planta a la que están adscritos y no podrán
considerarse como pisos independientes." Pisos que cuentan sobre la planta baja. -/
def pisosQueCuentan (plantasSobreLaBaja entrepisos : Nat) : Nat := plantasSobreLaBaja - entrepisos

/-! ## Innumerado tras el Art. 10: entrega de los espacios comunes -/

/-- innumerado-tras-10-1: el constructor y el promotor deben "terminar la construcción de todos los
espacios comunes de los inmuebles declarados en propiedad horizontal o constituidos en
condominio, antes de la entrega definitiva de la obra a los copropietarios". Con `true` por cada
espacio común terminado. -/
def puedeEntregarLaObra (espaciosComunesTerminados : List Bool) : Bool :=
  espaciosComunesTerminados.all id

example : puedeEntregarLaObra [true, true, false] = false := by decide

/-! ## Arts. 14 y 15: destrucción del edificio -/

/-- Estado del edificio. -/
structure Estado where
  valorAntes : Nat
  valorPerdido : Nat
  destruccionTotal : Bool
  /-- Una autoridad ordenó la demolición. El Art. 895 del Código Civil, al que remite la ley, no
  trata de demoliciones (I-3403). -/
  demolicionOrdenada : Bool
  deriving Repr, DecidableEq

/-- Art. 14: se puede pedir la división "Si el edificio se destruyere en su totalidad o se
deteriorare en una proporción que represente, a lo menos, las tres cuartas partes de su valor, o
se ordenare su demolición". -/
def puedePedirLaDivision (e : Estado) : Bool :=
  e.destruccionTotal || alMenos 3 4 e.valorPerdido e.valorAntes || e.demolicionOrdenada

/-- Art. 15: "Si la destrucción no fuere de tal gravedad, los copropietarios están obligados a
reparar el edificio". Sin daño no hay nada que reparar. -/
def obligadosAReparar (e : Estado) : Bool :=
  decide (0 < e.valorPerdido) && !puedePedirLaDivision e

/-- Si el edificio perdió parte de su valor, o hay división o hay obligación de reparar. No hay un
punto medio en el que el edificio dañado quede sin salida. -/
theorem dividir_o_reparar (e : Estado) (h : 0 < e.valorPerdido) :
    puedePedirLaDivision e ≠ obligadosAReparar e := by
  simp only [obligadosAReparar, h, decide_true, Bool.true_and]
  cases puedePedirLaDivision e <;> decide

/-- Un edificio intacto no obliga a reparar. -/
example : obligadosAReparar ⟨usd 1000000, 0, false, false⟩ = false := by decide

/-- Un edificio de US$ 1 000 000 que pierde US$ 749 999 se repara; con US$ 750 000 un solo dueño
puede pedir la división. -/
example : obligadosAReparar ⟨usd 1000000, usd 749999, false, false⟩ = true ∧
    puedePedirLaDivision ⟨usd 1000000, usd 750000, false, false⟩ = true := by decide

/-! ## Arts. 8 y 17: hipotecas después de la división o la reconstrucción -/

/-- Qué pasó con el edificio. -/
inductive Desenlace where
  | dividido
  | reconstruido
  deriving Repr, DecidableEq

/-- Art. 8: dividido el inmueble, "subsistirá la hipoteca o gravamen en la proporción respectiva".
Art. 17: reconstruido el edificio, "subsistirán las hipotecas en las mismas condiciones que
antes". Gravamen que queda sobre un propietario. -/
def gravamenQueSubsiste (d : Desenlace) (gravamen avaluo avaluoTotal : Nat) : Nat :=
  match d with
  | .dividido => gravamen * avaluo / avaluoTotal
  | .reconstruido => gravamen

/-! ## Arts. 16 y 18: seguros -/

/-- Art. 16: "Es obligatorio el seguro contra incendio y daños de ascensor de todo edificio regido
por esta Ley." El de ascensor se exige si hay ascensor (I-3406). -/
def seguroEnRegla (incendio ascensor tieneAscensor : Bool) : Bool :=
  incendio && (ascensor || !tieneAscensor)

/-- Art. 18: la indemnización va "en primer término a la reconstrucción del edificio en los casos
en que ésta sea procedente y salvo acuerdo unánime de los propietarios". Reconstruir procede
cuando el edificio puede ser reconstruido. -/
def vaALaReconstruccion (puedeReconstruirse : Bool) (acuerdanOtroDestino propietarios : Nat) :
    Bool :=
  puedeReconstruirse && decide (acuerdanOtroDestino < propietarios)

/-- Basta un propietario en desacuerdo para que el seguro se use en reconstruir. -/
theorem un_dueno_basta_para_reconstruir (n : Nat) :
    vaALaReconstruccion true n (n + 1) = true := by simp [vaALaReconstruccion]

/-- Propietario al repartir el seguro. -/
structure Partida where
  derecho : Nat
  creditoHipotecario : Nat
  deriving Repr, DecidableEq

/-- Art. 18: si no se reconstruye, el importe se distribuye entre los propietarios "en proporción
al derecho de cada cual", y "lo primero que se pagará con dicha indemnización son los créditos
hipotecarios, si los hubiere". La hipoteca de cada uno se paga con su parte y no con la de los
demás (I-3407). Lo que va a los acreedores y lo que recibe cada propietario. -/
def repartoDelSeguro (importe derechoTotal : Nat) (p : Partida) : Nat × Nat :=
  let parte := importe * p.derecho / derechoTotal
  (min parte p.creditoHipotecario, parte - p.creditoHipotecario)

/-- Lo que se paga al acreedor más lo que recibe el dueño es siempre la parte del dueño. -/
theorem acreedor_y_dueno_suman_la_parte (importe total : Nat) (p : Partida) :
    (repartoDelSeguro importe total p).1 + (repartoDelSeguro importe total p).2 =
      importe * p.derecho / total := by
  simp only [repartoDelSeguro]
  omega

/-- El reparto entero no pasa de lo que pagó el seguro. -/
theorem reparto_no_pasa_del_seguro (importe : Nat) (ps : List Partida) :
    let total := (ps.map (·.derecho)).sum
    (ps.map (fun p => (repartoDelSeguro importe total p).1 +
      (repartoDelSeguro importe total p).2)).sum ≤ importe := by
  intro total
  simp only [acreedor_y_dueno_suman_la_parte]
  have h := repartir_sum_le importe (ps.map (·.derecho))
  simpa [repartir, List.map_map, Function.comp_def] using h

/-- Seguro de US$ 200 000 entre dos dueños iguales. Quien debe US$ 70 000 al banco recibe
US$ 30 000; el otro, US$ 100 000. -/
example : repartoDelSeguro (usd 200000) 2 ⟨1, usd 70000⟩ = (usd 70000, usd 30000) ∧
    repartoDelSeguro (usd 200000) 2 ⟨1, 0⟩ = (0, usd 100000) := by decide

/-! ## Art. 19: qué lleva la escritura -/

/-- Lo que se inserta en la escritura de un piso o departamento. -/
structure Escritura where
  declaracionMunicipal : Bool
  copiaDelReglamento : Bool
  /-- Menciona la fecha y la notaría de la protocolización del reglamento. -/
  mencionaProtocolizacion : Bool
  /-- Menciona la sesión en que la institución vendedora lo aprobó. -/
  mencionaSesionDeAprobacion : Bool
  /-- El comprador declara que recibió el reglamento y conoce su contenido. -/
  declaracionDelComprador : Bool
  deriving Repr, DecidableEq

/-- Art. 19: no se autoriza ni inscribe la escritura "si no se inserta en ellas la copia auténtica
de la correspondiente declaración municipal y del Reglamento de Copropiedad". La copia del
reglamento se reemplaza mencionando su protocolización y, si vende una institución, la sesión
que lo aprobó, "así como por el hecho de insertar en la escritura una declaración expresa del
comprador". Se piden la mención y la declaración juntas (I-3408). -/
def escrituraAdmisible (vendeInstitucion : Bool) (e : Escritura) : Bool :=
  e.declaracionMunicipal &&
    (e.copiaDelReglamento ||
      (e.mencionaProtocolizacion && (!vendeInstitucion || e.mencionaSesionDeAprobacion) &&
        e.declaracionDelComprador))

/-- Nada reemplaza a la declaración municipal. -/
theorem sin_declaracion_municipal (v c p s d : Bool) :
    escrituraAdmisible v ⟨false, c, p, s, d⟩ = false := rfl

/-! ## Innumerado tras el Art. 23: sin fines de lucro -/

/-- innumerado-tras-23-1: se presume que la administración "no persigue fines de lucro si los
valores percibidos se hubieren invertido o utilizado en los gastos y necesidades comunes del
inmueble, salvo que se ejerciere alguna otra actividad económica". -/
def sinFinesDeLucro (percibido usadoEnGastosComunes : Nat) (otraActividadEconomica : Bool) : Bool :=
  decide (percibido ≤ usadoEnGastosComunes) && !otraActividadEconomica

example : sinFinesDeLucro (usd 5000) (usd 5000) false = true ∧
    sinFinesDeLucro (usd 5000) (usd 5000) true = false := by decide

end LeyesEcuador.PropiedadHorizontal
