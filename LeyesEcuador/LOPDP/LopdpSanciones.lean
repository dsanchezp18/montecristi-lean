import LeyesEcuador.Basico

/-!
# Inexactitud no imputable y multas por infracciones leves y graves (LOPDP, Arts. 10, 71 y 72)

Autor: Luis Reinoso

La Autoridad de Protección de Datos Personales multa en salarios básicos a los servidores
públicos y en un porcentaje del volumen de negocio a las entidades privadas y empresas públicas.
Aquí están los dos rangos de cada artículo y lo que se sigue de ellos: las escalas leve y grave
se tocan sin superponerse, la grave nunca es menor que la leve y ninguna multa a una entidad pasa
del 1 % de su volumen de negocio.

Dentro de cada rango, la Autoridad fija la multa con los presupuestos de proporcionalidad
(intencionalidad, reiteración, perjuicio y reincidencia); el modelo da el rango, no la cifra. Qué
es volumen de negocio lo dice el Art. 73; el modelo lo recibe como dato. Los porcentajes se
redondean hacia abajo al centavo (I-01).

Del Art. 10 está la única regla que se puede calcular: cuándo no se imputa al responsable que un dato
sea inexacto (letra h). Las demás letras enuncian principios.
-/

namespace LeyesEcuador.LOPDP

/-! ## Art. 10, letra h): inexactitud que no se imputa -/

/-- De dónde obtuvo el responsable el dato inexacto. -/
inductive OrigenDelDato where
  | titular
  /-- El dato es si las normas del sector permiten que un intermediario recoja los datos en nombre
  propio para transmitirlos al responsable. -/
  | intermediario (permitidoPorLasNormasDelSector : Bool)
  | registroPublico
  | otro
  deriving Repr, DecidableEq

/-- Art. 10, letra h): "Siempre que el responsable del tratamiento haya adoptado todas las medidas
razonables para que se supriman o rectifiquen sin dilación, no le será imputable la inexactitud de los
datos personales", si los datos inexactos "Hubiesen sido obtenidos por el responsable directamente del
titular", de un intermediario "en caso de que las normas aplicables al sector de actividad al que
pertenezca el responsable del tratamiento establecieran la posibilidad de intervención de un
intermediario", o si "Fuesen obtenidos de un registro público por el responsable." -/
def inexactitudNoImputable (medidasRazonables : Bool) (origen : OrigenDelDato) : Bool :=
  medidasRazonables &&
    match origen with
    | .titular | .registroPublico => true
    | .intermediario permitido => permitido
    | .otro => false

/-- Sin las medidas razonables, el origen del dato no exime. -/
theorem sin_medidas_se_imputa (o : OrigenDelDato) : inexactitudNoImputable false o = false := rfl

/-- Con las medidas tomadas, exime el registro público y no el intermediario que el sector no prevé. -/
example : inexactitudNoImputable true .registroPublico = true ∧
    inexactitudNoImputable true (.intermediario false) = false := by decide

/-! ## Arts. 71 y 72: multas -/

/-- Gravedad de la infracción: leve (Arts. 67 y 69) o grave (Arts. 68 y 70). -/
inductive Gravedad where
  | leve
  | grave
  deriving Repr, DecidableEq

/-- A quién se multa. -/
inductive Infractor where
  /-- "Servidores o funcionarios del sector público". -/
  | servidorPublico
  /-- "una entidad de derecho privado". -/
  | entidadPrivada
  /-- "una empresa pública". -/
  | empresaPublica
  deriving Repr, DecidableEq

/-- Un rango de multa en centavos, de `min` a `max`. Los campos son `Nat` y no `Centavos` para
que `omega` los vea. -/
structure RangoMulta where
  min : Nat
  max : Nat
  deriving Repr, DecidableEq

/-- Una fracción por mil, redondeada hacia abajo al centavo (I-01). -/
def porMil (m : Nat) (monto : Nat) : Nat := monto * m / 1000

/-- Una fracción mayor nunca da una multa menor. -/
theorem porMil_mono {m n : Nat} (h : m ≤ n) (v : Nat) : porMil m v ≤ porMil n v :=
  Nat.div_le_div_right (Nat.mul_le_mul_left v h)

/-- Art. 71, numeral 1: "serán sancionados con una multa de uno (1) a diez (10) salarios básicos
unificados del trabajador en general". Art. 72: "serán sancionados con una multa de entre 10 a
20 salarios básicos unificados del trabajador en general". `sbu` es el salario básico en
centavos. -/
def multaServidor (g : Gravedad) (sbu : Nat) : RangoMulta :=
  match g with
  | .leve => ⟨sbu, 10 * sbu⟩
  | .grave => ⟨10 * sbu, 20 * sbu⟩

/-- Art. 71, numeral 2: "se aplicará una multa de entre el 0.1% y el 0.7% calculada sobre su
volumen de negocio correspondiente al ejercicio económico inmediatamente anterior al de la
imposición de la multa". Art. 72, numeral 1: "se aplicará una multa de entre el 0.7% y el 1%
calculada sobre su volumen de negocios". -/
def multaEntidad (g : Gravedad) (volumenDeNegocio : Nat) : RangoMulta :=
  match g with
  | .leve => ⟨porMil 1 volumenDeNegocio, porMil 7 volumenDeNegocio⟩
  | .grave => ⟨porMil 7 volumenDeNegocio, porMil 10 volumenDeNegocio⟩

/-- El rango que corresponde a cada infractor. La empresa pública se multa como la entidad
privada: el numeral 2 del Art. 71 y el numeral 1 del Art. 72 las nombran juntas. -/
def multa (i : Infractor) (g : Gravedad) (sbu volumenDeNegocio : Nat) : RangoMulta :=
  match i with
  | .servidorPublico => multaServidor g sbu
  | _ => multaEntidad g volumenDeNegocio

/-- Cada rango va de menos a más. -/
theorem rango_ordenado (i : Infractor) (g : Gravedad) (sbu v : Nat) :
    (multa i g sbu v).min ≤ (multa i g sbu v).max := by
  cases i <;> cases g <;> simp only [multa, multaServidor, multaEntidad] <;>
    first | omega | (apply porMil_mono; decide)

/-- La escala grave empieza donde termina la leve: el tope leve es el piso grave. -/
theorem escalas_contiguas (i : Infractor) (sbu v : Nat) :
    (multa i .leve sbu v).max = (multa i .grave sbu v).min := by
  cases i <;> rfl

/-- Una infracción grave nunca tiene un piso menor que el de una leve. -/
theorem grave_no_menor (i : Infractor) (sbu v : Nat) :
    (multa i .leve sbu v).min ≤ (multa i .grave sbu v).min := by
  cases i <;> simp only [multa, multaServidor, multaEntidad] <;>
    first | omega | (apply porMil_mono; decide)

/-- Ninguna multa a una entidad privada o empresa pública pasa del 1 % de su volumen de
negocio. -/
theorem entidad_hasta_uno_por_ciento (g : Gravedad) (v : Nat) :
    (multaEntidad g v).max ≤ porcentaje 1 v := by
  have h10 : porMil 10 v ≤ porcentaje 1 v := by
    show v * 10 / 1000 ≤ v * 1 / 100
    omega
  cases g
  · exact Nat.le_trans (porMil_mono (by decide) v) h10
  · exact h10

/-- Con el salario básico de 2026 (USD 482; ver `Acuerdos.salarioBasico`), la multa grave de un
servidor público va de USD 4.820 a USD 9.640. -/
example : multaServidor .grave (usd 482) = ⟨usd 4820, usd 9640⟩ := rfl

/-- Una empresa con USD 1.000.000 de volumen de negocio arriesga entre USD 1.000 y USD 7.000 por
una infracción leve. -/
example : multaEntidad .leve (usd 1000000) = ⟨usd 1000, usd 7000⟩ := rfl

end LeyesEcuador.LOPDP
