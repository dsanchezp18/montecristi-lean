import LeyesEcuador.Basico
import LeyesEcuador.CodigoCivil.CivilServidumbres

/-!
# Expensas y cuotas (Ley de Propiedad Horizontal, Arts. 4, 5, 13, 15, 20, 22 y 23)

Autor: Daniel Sánchez

Art. 5:

> Cada propietario deberá contribuir a las expensas necesarias a la administración, conservación
> y reparación de los bienes comunes, así como al pago de la prima de seguro, en proporción al
> valor de su piso, departamento o local, sin perjuicio de las estipulaciones expresas de las
> partes.

El texto es la Codificación 2005-013, R.O. 119, 6-X-2005, con la reforma del R.O.-S. 543,
27-IX-2011. Los montos están en centavos y cada cuota se redondea hacia abajo (I-01).

Lean prueba que las cuotas nunca suman más que el gasto y que les falta a lo sumo un centavo por
propietario, que quien tiene un piso más valioso no paga menos y que nadie paga las escaleras de
otra torre.
-/

namespace LeyesEcuador.PropiedadHorizontal

/-! ## Arts. 4, 5 y 20: la proporción -/

/-- Planta en la que está la unidad. -/
inductive Nivel where
  | subsuelo
  | plantaBaja
  | alta
  deriving Repr, DecidableEq

/-- Piso, departamento o local. Art. 20: "Se tendrá como valor de cada piso, departamento o local,
el precio del avalúo municipal." -/
structure Unidad where
  avaluoMunicipal : Nat
  nivel : Nivel
  /-- Su dueño es condómino de las escaleras y los ascensores. -/
  condominoDeEscaleras : Bool
  /-- Número del bloque, torre o conjunto. -/
  bloque : Nat
  deriving Repr, DecidableEq

/-- Art. 4: "El derecho de cada propietario sobre el valor de los bienes comunes será proporcional
al valor del piso, departamento o local de su dominio." Parte de cada uno en bienes comunes que
valen `valorComun`. -/
def derechosEnLosBienesComunes (valorComun : Nat) (unidades : List Unidad) : List Nat :=
  repartir valorComun (unidades.map (·.avaluoMunicipal))

/-- Art. 5: cuota de cada propietario en un gasto común a todos, "en proporción al valor de su
piso, departamento o local", si las partes no estipularon otra cosa. -/
def cuotas (gasto : Nat) (unidades : List Unidad) : List Nat :=
  repartir gasto (unidades.map (·.avaluoMunicipal))

/-- Se paga en la misma proporción en la que se es dueño: Arts. 4 y 5. -/
theorem se_paga_como_se_es_dueno (monto : Nat) (u : List Unidad) :
    cuotas monto u = derechosEnLosBienesComunes monto u := rfl

/-- La regla del Código Civil para una casa con pisos de distintos dueños (Art. 895, numeral 1) da
las mismas cuotas. El Art. 5 agrega el seguro, la administración y las torres. -/
theorem cuotas_como_en_el_codigo_civil (gasto : Nat) (u : List Unidad) :
    cuotas gasto u =
      CodigoCivil.Servidumbres.contribuciones gasto (u.map (·.avaluoMunicipal)) := rfl

/-- Las cuotas nunca recaudan más que el gasto. -/
theorem cuotas_no_pasan_del_gasto (gasto : Nat) (u : List Unidad) :
    (cuotas gasto u).sum ≤ gasto := repartir_sum_le _ _

/-- Cada división hacia abajo pierde menos de una unidad. -/
theorem perdida_del_redondeo (gasto total : Nat) (ht : 0 < total) (pesos : List Nat) :
    gasto * pesos.sum ≤
      total * ((pesos.map (fun w => gasto * w / total)).sum + pesos.length) := by
  induction pesos with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := Nat.div_add_mod (gasto * w) total
    have hm := Nat.mod_lt (gasto * w) ht
    have e : total * (gasto * w / total + (ws.map (fun w => gasto * w / total)).sum +
        (ws.length + 1)) =
        total * (gasto * w / total) +
          total * ((ws.map (fun w => gasto * w / total)).sum + ws.length) + total := by
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    rw [e, Nat.mul_add]
    omega

/-- El redondeo deja sin cubrir a lo sumo un centavo por propietario. -/
theorem falta_hasta_un_centavo_por_dueno (gasto : Nat) (u : List Unidad)
    (h : 0 < (u.map (·.avaluoMunicipal)).sum) :
    gasto ≤ (cuotas gasto u).sum + u.length := by
  have hp := perdida_del_redondeo gasto _ h (u.map (·.avaluoMunicipal))
  rw [Nat.mul_comm gasto] at hp
  have := Nat.le_of_mul_le_mul_left hp h
  simpa [cuotas, repartir] using this

/-- Quien tiene la unidad más valiosa no paga menos. -/
theorem mas_valor_no_paga_menos (gasto total : Nat) {a b : Unidad}
    (h : a.avaluoMunicipal ≤ b.avaluoMunicipal) :
    gasto * a.avaluoMunicipal / total ≤ gasto * b.avaluoMunicipal / total :=
  Nat.div_le_div_right (Nat.mul_le_mul_left gasto h)

/-- Gasto mensual de US$ 1 000 entre departamentos de US$ 50 000, US$ 100 000 y US$ 150 000. -/
example : cuotas (usd 1000) [⟨usd 50000, .plantaBaja, true, 1⟩, ⟨usd 100000, .alta, true, 1⟩,
    ⟨usd 150000, .alta, true, 1⟩] = [16666, 33333, usd 500] := by decide

/-! ## Art. 5: escaleras y ascensores -/

/-- Art. 5: "El dueño o dueños del piso bajo, no siendo condóminos y los del subsuelo, cuando
tampoco lo sean, quedan exceptuados de contribuir al mantenimiento y reparación de escaleras y
ascensores." Se lee condóminos de las escaleras y los ascensores (I-3401). -/
def exentoDeEscaleras (u : Unidad) : Bool :=
  decide (u.nivel ≠ .alta) && !u.condominoDeEscaleras

/-- Cuotas en el mantenimiento de escaleras y ascensores: el gasto se reparte entre los demás. -/
def cuotasDeEscaleras (gasto : Nat) (unidades : List Unidad) : List Nat :=
  repartir gasto (unidades.map fun u => if exentoDeEscaleras u then 0 else u.avaluoMunicipal)

/-- El local de la planta baja que no es condómino de las escaleras no paga, y los dos pisos altos
cubren todo. -/
example : cuotasDeEscaleras (usd 300) [⟨usd 80000, .plantaBaja, false, 1⟩,
    ⟨usd 50000, .alta, true, 1⟩, ⟨usd 100000, .alta, true, 1⟩] = [0, usd 100, usd 200] := by decide

/-- Un piso alto siempre paga las escaleras, las use o no. -/
theorem piso_alto_no_esta_exento (a b : Nat) (c : Bool) :
    exentoDeEscaleras ⟨a, .alta, c, b⟩ = false := by simp [exentoDeEscaleras]

/-! ## Art. 5: varios bloques o torres -/

/-- Peso de una unidad en los gastos de un bloque: su avalúo si está en él; si no, nada. -/
def pesoEnElBloque (bloque : Nat) (u : Unidad) : Nat :=
  if u.bloque = bloque then u.avaluoMunicipal else 0

/-- Art. 5: con más de un bloque, torre o conjunto, "los bienes comunes se dividirán en bienes
comunes generales y bienes comunes individuales". Los individuales son aquellos "cuyo uso y goce
corresponden limitadamente a los copropietarios de cada bloque, torre o conjunto en particular".
Cuota de una unidad en los gastos de un bloque. -/
def cuotaEnElBloque (gastoDelBloque bloque : Nat) (unidades : List Unidad) (u : Unidad) : Nat :=
  gastoDelBloque * pesoEnElBloque bloque u / (unidades.map (pesoEnElBloque bloque)).sum

/-- Nadie paga los gastos individuales de otra torre. -/
theorem no_paga_otra_torre (gasto bloque : Nat) (us : List Unidad) (u : Unidad)
    (h : u.bloque ≠ bloque) : cuotaEnElBloque gasto bloque us u = 0 := by
  simp [cuotaEnElBloque, pesoEnElBloque, h]

/-- Peso de una unidad en las escaleras y los ascensores de un bloque. Las exentas no pesan. -/
def pesoEnLasEscaleras (bloque : Nat) (u : Unidad) : Nat :=
  if exentoDeEscaleras u then 0 else pesoEnElBloque bloque u

/-- Art. 5: entre los bienes individuales de cada bloque están "las escaleras y ascensores que son
utilizados por los copropietarios o usuarios de cada bloque". Cuota de una unidad en mantenerlos. -/
def cuotaEnLasEscaleras (gastoDeEscaleras bloque : Nat) (unidades : List Unidad) (u : Unidad) :
    Nat :=
  gastoDeEscaleras * pesoEnLasEscaleras bloque u / (unidades.map (pesoEnLasEscaleras bloque)).sum

/-- La exención del Art. 5 vale también con varias torres. -/
theorem exento_no_paga_escaleras (gasto bloque : Nat) (us : List Unidad) (u : Unidad)
    (h : exentoDeEscaleras u = true) : cuotaEnLasEscaleras gasto bloque us u = 0 := by
  simp [cuotaEnLasEscaleras, pesoEnLasEscaleras, h]

/-- Lo que paga una unidad: su parte en los gastos generales, su parte en los de su bloque y su
parte en las escaleras y los ascensores de su bloque. `gastoDelBloque` no incluye escaleras ni
ascensores, que van en `escalerasDelBloque`. -/
def cuotaTotal (gastoGeneral : Nat) (gastoDelBloque escalerasDelBloque : Nat → Nat)
    (unidades : List Unidad) (u : Unidad) : Nat :=
  gastoGeneral * u.avaluoMunicipal / (unidades.map (·.avaluoMunicipal)).sum +
    cuotaEnElBloque (gastoDelBloque u.bloque) u.bloque unidades u +
    cuotaEnLasEscaleras (escalerasDelBloque u.bloque) u.bloque unidades u

/-- Dos torres de dos departamentos iguales. Solo la segunda tiene ascensor, que cuesta US$ 200:
sus dueños pagan US$ 200 cada uno y los de la primera, US$ 100. -/
example :
    let us : List Unidad := [⟨usd 60000, .alta, true, 1⟩, ⟨usd 60000, .alta, true, 1⟩,
      ⟨usd 60000, .alta, true, 2⟩, ⟨usd 60000, .alta, true, 2⟩]
    us.map (cuotaTotal (usd 400) (fun _ => 0) (fun b => if b = 2 then usd 200 else 0) us) =
      [usd 100, usd 100, usd 200, usd 200] := by decide

/-- En una torre con un local en la planta baja que no es condómino de las escaleras y un
departamento alto del mismo avalúo, los dos comparten los US$ 100 de los accesos y solo el
departamento paga los US$ 200 del ascensor. -/
example :
    let us : List Unidad := [⟨usd 60000, .plantaBaja, false, 2⟩, ⟨usd 60000, .alta, true, 2⟩]
    us.map (cuotaTotal 0 (fun _ => usd 100) (fun _ => usd 200) us) = [usd 50, usd 250] := by decide

/-! ## Art. 13: cobro ejecutivo de las expensas -/

/-- Liquidación de expensas de un propietario. -/
structure Liquidacion where
  /-- La emitió el administrador o el presidente del condominio. -/
  emitidaPorAdministracion : Bool
  aprobadaEnAsamblea : Bool
  /-- La obligación es clara, determinada, líquida y pura. -/
  claraDeterminadaLiquidaPura : Bool
  expensasImpagas : Nat
  deriving Repr, DecidableEq

/-- Art. 13: la liquidación que emita "el Administrador o el Presidente del condominio, una vez
aprobada en asamblea general de copropietarios, tendrá el carácter de título ejecutivo". -/
def esTituloEjecutivo (l : Liquidacion) : Bool := l.emitidaPorAdministracion && l.aprobadaEnAsamblea

/-- Art. 13: "Se considerará que ha vencido el plazo cuando no se hubiere pagado dos o más
expensas." No pide que sean seguidas (I-3402). -/
def plazoVencido (l : Liquidacion) : Bool := decide (2 ≤ l.expensasImpagas)

/-- Art. 13: "para que las obligaciones sean exigibles en juicio ejecutivo, deberán ser claras,
determinadas, líquidas, puras y de plazo vencido". -/
def exigibleEnJuicioEjecutivo (l : Liquidacion) : Bool :=
  esTituloEjecutivo l && l.claraDeterminadaLiquidaPura && plazoVencido l

/-- Por una sola expensa impaga no hay juicio ejecutivo, aunque la asamblea la apruebe. -/
theorem una_expensa_no_basta (e a c : Bool) :
    exigibleEnJuicioEjecutivo ⟨e, a, c, 1⟩ = false := by
  cases e <;> cases a <;> cases c <;> rfl

/-- La firma del administrador sin la aprobación de la asamblea tampoco basta. -/
theorem sin_asamblea_no_hay_titulo {l : Liquidacion} (h : l.aprobadaEnAsamblea = false) :
    exigibleEnJuicioEjecutivo l = false := by
  simp [exigibleEnJuicioEjecutivo, esTituloEjecutivo, h]

/-! ## Art. 15: cuota para reparar -/

/-- Art. 15: cada propietario concurre a la reparación de los bienes comunes "con una suma de
dinero proporcional a los derechos que sobre ellos tenga". "Las reparaciones de cada piso,
departamento o local serán de cargo exclusivo del respectivo propietario". Lo que paga una
unidad: su parte en lo común más todo lo suyo. -/
def cuotaDeReparacion (reparacionComun reparacionPropia : Nat) (unidades : List Unidad)
    (u : Unidad) : Nat :=
  reparacionComun * u.avaluoMunicipal / (unidades.map (·.avaluoMunicipal)).sum + reparacionPropia

/-- Art. 15: la cuota acordada en asamblea es exigible ejecutivamente "y el administrador estará
obligado a cobrarla, so pena de responder de todo perjuicio". Perjuicio del que responde. -/
def respondeElAdministrador (acordadaEnAsamblea laCobro : Bool) (perjuicio : Nat) : Nat :=
  if acordadaEnAsamblea && !laCobro then perjuicio else 0

example : respondeElAdministrador true false (usd 800) = usd 800 ∧
    respondeElAdministrador false false (usd 800) = 0 := by decide

/-! ## Arts. 22 y 23: división de la hipoteca del edificio -/

/-- Art. 22: las instituciones financieras y los organismos de derecho público, o privado con
finalidad social, pueden dividir la hipoteca que tienen sobre el edificio "entre los diferentes pisos,
departamentos o locales que integran tales edificios, a prorrata del valor de cada uno de
ellos". -/
def hipotecaDividida (deuda : Nat) (unidades : List Unidad) : List Nat :=
  repartir deuda (unidades.map (·.avaluoMunicipal))

/-- Art. 23: hecha la división e inscrita, los dueños "serán responsables, exclusivamente, de las
obligaciones correspondientes a los respectivos gravámenes". Antes cada piso responde por toda la
deuda, porque la hipoteca es indivisible (Código Civil, Art. 2310). -/
def deudaQueGravaLaUnidad (deuda : Nat) (divididaEInscrita : Bool) (unidades : List Unidad)
    (u : Unidad) : Nat :=
  if divididaEInscrita then
    deuda * u.avaluoMunicipal / (unidades.map (·.avaluoMunicipal)).sum
  else deuda

/-- Las partes de la hipoteca dividida no suman más que la deuda. -/
theorem division_no_aumenta_la_deuda (deuda : Nat) (u : List Unidad) :
    (hipotecaDividida deuda u).sum ≤ deuda := repartir_sum_le _ _

/-- Deuda de la constructora de US$ 200 000 sobre cuatro departamentos iguales: dividida e
inscrita la hipoteca, cada uno responde por US$ 50 000; antes, por todo. -/
example :
    let u : Unidad := ⟨usd 80000, .alta, true, 1⟩
    deudaQueGravaLaUnidad (usd 200000) true [u, u, u, u] u = usd 50000 ∧
      deudaQueGravaLaUnidad (usd 200000) false [u, u, u, u] u = usd 200000 := by decide

end LeyesEcuador.PropiedadHorizontal
