import LeyesEcuador.Basico

/-!
# Multas y sanciones (Código del Trabajo, Arts. 520, 547, 588, 628, 629 y 632)

Autor: Daniel Sánchez

Los topes de las multas que imponen las autoridades del trabajo (Art. 628), los
que se aplican a quien no comparece ante un tribunal (Art. 520), la multa a un
inspector que se extralimita (Art. 547) y la multa por temeridad o mala fe en
un juicio, medida en remuneraciones básicas (Art. 588).

El Art. 628 conserva topes de 200 y 50 dólares. La Corte Nacional declaró en un
precedente obligatorio (Resolución 03-2017, R.O.-S. 962, 14-III-2017) que se
aplican las multas del Mandato Constituyente 8, Art. 7, medidas en salarios
básicos unificados. El modelo sigue el precedente (I-272) y guarda las cifras
del texto para compararlas.
-/

namespace LeyesEcuador.CodigoTrabajo


/-! ## Art. 628: topes generales -/

/-- Art. 628: "el Director Regional del Trabajo podrá imponer multas de hasta doscientos dólares de los Estados Unidos de América". Cifra del texto, desplazada (I-272). -/
def topeDelTextoDirectorRegional : Centavos := usd 200

/-- Art. 628: "Los jueces y los inspectores del trabajo podrán imponer multas hasta de cincuenta dólares de los Estados Unidos de América." Cifra del texto, desplazada (I-272). -/
def topeDelTextoJuezOInspector : Centavos := usd 50

/-- Multa del Director Regional cuando no hay sanción especial: de tres a veinte
salarios básicos (Mandato Constituyente 8, Art. 7; I-272). `sbu` es el salario
básico del año. -/
def multaMinimaDirectorRegional (sbu : Centavos) : Centavos := 3 * sbu

def multaMaximaDirectorRegional (sbu : Centavos) : Centavos := 20 * sbu

/-- Multa de los jueces y los inspectores: hasta tres salarios básicos (Mandato
Constituyente 8, Art. 7; I-272). -/
def multaMaximaJuezOInspector (sbu : Centavos) : Centavos := 3 * sbu

def multaDirectorRegionalValida (sbu monto : Centavos) : Bool :=
  decide (multaMinimaDirectorRegional sbu ≤ monto) &&
    decide (monto ≤ multaMaximaDirectorRegional sbu)

/-- En 2026 (US$ 482) el Director Regional multa entre US$ 1.446 y US$ 9.640. -/
example : multaMinimaDirectorRegional (usd 482) = usd 1446 ∧
    multaMaximaDirectorRegional (usd 482) = usd 9640 ∧
    multaDirectorRegionalValida (usd 482) (usd 200) = false := by decide

/-- La multa más baja del Director Regional es la más alta de un juez o un inspector. -/
theorem director_empieza_donde_acaba_el_juez (sbu : Centavos) :
    multaMinimaDirectorRegional sbu = multaMaximaJuezOInspector sbu := rfl

/-- El Director Regional puede imponer más que un juez o un inspector. -/
theorem director_puede_mas (sbu : Nat) (h : 0 < sbu) :
    multaMaximaJuezOInspector sbu < multaMaximaDirectorRegional sbu := by
  show 3 * sbu < 20 * sbu
  omega

/-- Las dos reglas no caben juntas: en 2026 el mínimo del precedente supera el
tope que dice el Art. 628. -/
theorem tope_del_texto_no_alcanza_el_minimo :
    topeDelTextoDirectorRegional < multaMinimaDirectorRegional (usd 482) := by
  decide

/-! ## Art. 520: comparecencia ante tribunales -/

/-- Art. 520: "pudiendo éstos imponer una multa en el monto previsto en el artículo 628 de este Código, para los inspectores de trabajo, si se tratare de tribunales de primera instancia, y en el monto previsto para el Director Regional del Trabajo, al tratarse de tribunales de segunda instancia". Los montos son los que hoy se aplican en lugar del Art. 628 (I-272). -/
def multaMaximaPorComparecencia (sbu : Centavos) (segundaInstancia : Bool) : Centavos :=
  if segundaInstancia then multaMaximaDirectorRegional sbu else multaMaximaJuezOInspector sbu

/-- Con el salario básico de 2026: US$ 9.640 en segunda instancia y US$ 1.446 en primera. -/
example : multaMaximaPorComparecencia (usd 482) true = usd 9640 ∧
    multaMaximaPorComparecencia (usd 482) false = usd 1446 := by decide

/-! ## Art. 547: inspector que se extralimita -/

/-- Art. 547: "serán sancionados por el Director Regional del Trabajo, con multa de cuatro dólares de los Estados Unidos de América, y además con la destitución, si actuaren con parcialidad o malicia." -/
def multaInspectorExtralimitado : Centavos := usd 4

/-- Art. 547: la destitución depende de la parcialidad o la malicia. -/
def destituirInspector (parcialidadOMalicia : Bool) : Bool := parcialidadOMalicia

/-! ## Art. 588: temeridad o mala fe -/

/-- Art. 588: "la o las sancionará con multa de cinco a veinte remuneraciones básicas mínimas unificadas del trabajador en general." El monto se mide en `rbmu`, la remuneración básica mínima unificada, que es un dato del año (límites incluidos). -/
def multaTemeridadValida (rbmu monto : Centavos) : Bool :=
  decide (5 * rbmu ≤ monto) && decide (monto ≤ 20 * rbmu)

/-- Art. 588: con la remuneración básica de 2026 (US$ 482), la multa va de
US$ 2.410 a US$ 9.640. -/
example : multaTemeridadValida (usd 482) (usd 2410) = true := by decide
example : multaTemeridadValida (usd 482) (usd 9640) = true := by decide
example : multaTemeridadValida (usd 482) (usd 2409) = false := by decide

/-- Art. 588: "Las costas judiciales y los honorarios de la defensa del trabajador, serán de cuenta del empleador demandado, siempre y cuando la sentencia favorezca total o parcialmente al trabajador." -/
def costasAlEmpleador (sentenciaFavorableAlTrabajador : Bool) : Bool :=
  sentenciaFavorableAlTrabajador

/-! ## Art. 629: recurso contra la multa -/

/-- Art. 629: "Cuando la multa haya sido impuesta por la Dirección Regional del Trabajo, el infractor no podrá interponer recurso alguno; mas, si hubiere sido impuesta por otra autoridad, se podrá apelar ante el Director Regional del Trabajo." -/
def multaApelable (impuestaPorDireccionRegional : Bool) : Bool := !impuestaPorDireccionRegional

/-! ## Art. 632: reincidencia -/

/-- Art. 632: "En caso de reincidencia en una misma infracción, la multa será aumentada en un tanto por ciento prudencial, o se impondrá el máximo." El máximo lo recibe como dato (I-3414). -/
def multaValidaEnReincidencia (anterior nueva maximo : Centavos) : Bool :=
  decide (nueva ≤ maximo) && (decide (anterior < nueva) || decide (nueva = maximo))

/-- Art. 632: el máximo siempre es una respuesta válida. -/
theorem maximo_es_valido (a m : Centavos) : multaValidaEnReincidencia a m m = true := by
  simp [multaValidaEnReincidencia]

/-- Art. 632: repetir la misma multa por debajo del máximo no vale. -/
example : multaValidaEnReincidencia (usd 100) (usd 100) (usd 200) = false := by decide

end LeyesEcuador.CodigoTrabajo
