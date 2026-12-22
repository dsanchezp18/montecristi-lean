import LeyesEcuador.Basico
import LeyesEcuador.CodigoTrabajo.IndemnizacionAccidente

/-!
# Cuadro valorativo de disminución de capacidad (Código del Trabajo, Arts. 437 y 438)

Autor: Daniel Sánchez

Los porcentajes con que se indemniza cada lesión permanente (Art. 371), los ajustes del propio
cuadro y la tabla de agudeza visual. El cuadro se toma de la codificación de 2005 (Registro
Oficial, Suplemento 167, páginas 48 a 54), porque la copia de Lexis no lo trae (I-193). Se
comparó con el de Ediciones Legales; las diferencias están en `docs/fuentes.md`.

Las lecturas que el texto no fija son I-1807 a I-1810 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 438: porcentajes por lesión -/

/-- Art. 438: "La disminución de capacidad para el trabajo se valorará según el cuadro siguiente".
Cada fila es (número de la lesión en el cuadro, mínimo, máximo), en porcentaje. Cuando el cuadro da
una sola cifra, el mínimo y el máximo son iguales (I-1807). Faltan los números que no fijan un
porcentaje: 140 a 142 y 169 son ajustes, 143 remite a otras lesiones, y 183 a 192 son la tabla de
agudeza visual. -/
def cuadroValorativo : List (Nat × Nat × Nat) := [
  -- Miembro superior: pérdidas
  (1, 65, 80), (2, 60, 75), (3, 55, 75), (4, 50, 65), (5, 50, 65), (6, 50, 60),
  (7, 40, 50), (8, 20, 30), (9, 15, 20), (10, 10, 10), (11, 10, 15), (12, 8, 12),
  (13, 6, 6), (14, 8, 8), (15, 6, 6), (16, 4, 4), (17, 1, 1), (18, 7, 7),
  (19, 5, 5), (20, 3, 3), (21, 1, 1),
  -- Miembro inferior: pérdidas
  (22, 65, 80), (23, 50, 70), (24, 50, 65), (25, 45, 60), (26, 30, 50), (27, 20, 35),
  (28, 10, 25), (29, 10, 25), (30, 3, 3), (31, 2, 2), (32, 1, 1), (33, 1, 1),
  -- Anquilosis del miembro superior
  (34, 8, 30), (35, 20, 30), (36, 25, 40), (37, 15, 25), (38, 30, 40), (39, 15, 40),
  -- Pulgar e índice
  (40, 5, 8), (41, 5, 10), (42, 2, 5), (43, 2, 5), (44, 4, 8), (45, 1, 2),
  (46, 5, 10), (47, 8, 12),
  -- Medio, anular y meñique
  (48, 3, 3), (49, 1, 1), (50, 8, 8), (51, 8, 8), (52, 2, 2), (53, 3, 3),
  (54, 1, 1), (55, 4, 4), (56, 5, 5),
  -- Anquilosis del miembro inferior
  (57, 10, 40), (58, 15, 55), (59, 40, 90), (60, 5, 15), (61, 10, 50), (62, 10, 35),
  (63, 5, 10), (64, 15, 30), (65, 20, 45), (66, 0, 1),
  -- Pseudoartrosis del miembro superior y de las falanges
  (67, 8, 35), (68, 5, 25), (69, 10, 45), (70, 5, 25), (71, 0, 5), (72, 10, 15),
  (73, 10, 30), (74, 10, 45), (75, 10, 20), (76, 10, 20), (77, 1, 5), (78, 4, 4),
  (79, 1, 1), (80, 8, 8), (81, 5, 5), (82, 2, 2),
  -- Pseudoartrosis del miembro inferior
  (83, 20, 60), (84, 10, 40), (85, 10, 40), (86, 10, 20), (87, 5, 10), (88, 10, 30),
  (89, 5, 15), (90, 4, 10), (91, 3, 5),
  -- Cicatrices retráctiles
  (92, 20, 40), (93, 15, 25), (94, 20, 40), (95, 5, 8), (96, 5, 10), (97, 10, 20),
  (98, 10, 25), (99, 10, 50),
  -- Flexión y extensión permanente de un dedo
  (100, 5, 10), (101, 3, 5), (102, 8, 12), (103, 3, 5), (104, 3, 8),
  -- Callos viciosos o malas consolidaciones
  (105, 5, 20), (106, 1, 5), (107, 5, 15), (108, 10, 20), (109, 5, 15), (110, 5, 15),
  (111, 5, 15), (112, 10, 40), (113, 5, 10), (114, 10, 20), (115, 15, 30), (116, 20, 40),
  (117, 40, 60), (118, 50, 75),
  -- Tibia, peroné y maleolares
  (119, 10, 20), (120, 30, 40), (121, 45, 60), (122, 15, 35), (123, 15, 35),
  -- Parálisis por lesiones de nervios periféricos
  (124, 50, 70), (125, 5, 10), (126, 10, 20), (127, 20, 30), (128, 20, 40), (129, 40, 70),
  (130, 20, 30), (131, 10, 20), (132, 30, 40), (133, 20, 40), (134, 30, 50), (135, 15, 25),
  (136, 15, 25), (137, 30, 50), (138, 20, 40), (139, 30, 40),
  -- Cráneo
  (144, 50, 70), (145, 30, 50), (146, 60, 80), (147, 60, 90), (148, 60, 80), (149, 10, 50),
  (150, 40, 60), (151, 10, 20), (152, 5, 20), (153, 0, 40), (154, 5, 10), (155, 30, 50),
  (156, 5, 30),
  -- Cara
  (157, 80, 90), (158, 40, 50), (159, 10, 20), (160, 0, 10), (161, 5, 25), (162, 40, 50),
  (163, 1, 5), (164, 10, 15), (165, 5, 10), (166, 15, 25), (167, 10, 15), (168, 15, 25),
  (170, 10, 20), (171, 0, 10), (172, 0, 5), (173, 0, 0), (174, 10, 20), (175, 10, 20),
  (176, 10, 25), (177, 10, 30),
  -- Ojos: extracción y campo visual
  (178, 45, 45), (179, 10, 10), (180, 10, 20), (181, 10, 15), (182, 50, 60),
  -- Hemianopsias y otras lesiones de los ojos
  (193, 10, 20), (194, 5, 10), (195, 20, 40), (196, 5, 10), (197, 40, 50), (198, 5, 10),
  (199, 10, 20), (200, 5, 10), (201, 10, 20), (202, 0, 10), (203, 0, 10), (204, 10, 20),
  -- Nariz
  (205, 0, 3), (206, 0, 10), (207, 10, 40),
  -- Oídos
  (208, 20, 20), (209, 60, 60), (210, 5, 10), (211, 15, 30), (212, 20, 40), (213, 20, 40),
  (214, 0, 5), (215, 3, 10),
  -- Columna vertebral
  (216, 10, 25), (217, 10, 25), (218, 70, 80),
  -- Laringe y tráquea
  (219, 5, 15), (220, 5, 10), (221, 40, 60), (222, 15, 40),
  -- Tórax
  (223, 1, 20), (224, 1, 60),
  -- Abdomen
  (225, 20, 60), (226, 15, 30), (227, 30, 50), (228, 1, 15), (229, 1, 20), (230, 10, 50),
  -- Aparato génito-urinario
  (231, 50, 80), (232, 50, 90), (233, 90, 90), (234, 20, 60), (235, 40, 60),
  -- Deformaciones estéticas
  (236, 10, 20)]

/-- El mínimo y el máximo de una lesión, si el cuadro los da. -/
def rangoDelCuadro (lesion : Nat) : Option (Nat × Nat) :=
  (cuadroValorativo.find? (fun fila => fila.1 == lesion)).map (fun fila => fila.2)

set_option maxRecDepth 20000 in
/-- Ninguna fila tiene el mínimo sobre el máximo, y ninguna pasa del noventa por ciento: el cuadro
no llega a la incapacidad absoluta. -/
theorem cuadro_bien_formado :
    cuadroValorativo.all (fun fila => fila.2.1 ≤ fila.2.2 && fila.2.2 ≤ 90) = true := by
  decide

set_option maxRecDepth 20000 in
/-- El número de cada lesión aparece una sola vez, en orden. -/
theorem cuadro_ordenado :
    (cuadroValorativo.zip cuadroValorativo.tail).all (fun p => p.1.1 < p.2.1) = true := by
  decide

/-- Art. 371: la indemnización por la lesión, con el porcentaje que el juez estima dentro del rango
del cuadro, o el máximo si hay tres o más hijos menores o hijas solteras. `none` si el cuadro no da
un rango para ese número. -/
def indemnizacionPorLesion (lesion : Nat) (remuneracionAnual : Centavos)
    (estimado hijosMenores hijasSolteras : Nat) : Option Centavos :=
  (rangoDelCuadro lesion).map (fun r =>
    indemnizacionPorDisminucion remuneracionAnual r.1 r.2 estimado hijosMenores hijasSolteras)

/-- La sordera completa bilateral (número 209) vale el sesenta por ciento de cuatro años de
sueldo: US$ 28 800 con US$ 12 000 al año, estime lo que estime el juez. -/
example : indemnizacionPorLesion 209 (usd 12000) 10 0 0 = some (usd 28800) := by decide

/-- La pérdida del pulgar solo (número 9) va del quince al veinte por ciento; con tres hijos
menores se paga el veinte. -/
example : indemnizacionPorLesion 9 (usd 12000) 15 0 0 = some (usd 7200) := by decide
example : indemnizacionPorLesion 9 (usd 12000) 15 3 0 = some (usd 9600) := by decide

example : rangoDelCuadro 143 = none := by decide

/-! ## Art. 438: ajustes del cuadro -/

/-- Los ajustes que trae el propio cuadro. -/
inductive AjusteDelCuadro where
  | ninguno
  /-- Nota tras el número 21 y número 140. -/
  | miembroMenosUtil
  /-- Número 169, en las lesiones del maxilar. -/
  | protesisConMejoria
  /-- Número 142: músicos, mecanógrafos y linotipistas, en los dedos medio, anular y meñique. -/
  | oficioDeLasManos
  deriving Repr, DecidableEq

/-- Art. 438: "Si el miembro lesionado es el menos útil, se reducirá la indemnización, calculada"
con la tabla, en un quince por ciento; "En caso de prótesis, con mejoría funcional comprobada", diez
por ciento menos (I-1807). Número 142: "En los músicos, mecanógrafos, linotipistas, la pérdida,
anquilosis, pseudoartrosis, parálisis, retracciones cicatriciales y rigideces de los dedos medio" y
los otros dos se aumenta hasta el doscientos por ciento, que se lee como el doble (I-1808). Da el
máximo que se puede pagar. -/
def indemnizacionAjustada (a : AjusteDelCuadro) (indemnizacion : Centavos) : Centavos :=
  match a with
  | .ninguno => indemnizacion
  | .miembroMenosUtil => porcentaje 85 indemnizacion
  | .protesisConMejoria => porcentaje 90 indemnizacion
  | .oficioDeLasManos => porcentaje 200 indemnizacion

/-- El ajuste por oficio es exactamente el doble. -/
theorem oficio_paga_hasta_el_doble (m : Nat) :
    indemnizacionAjustada .oficioDeLasManos m = 2 * m := by
  show ((m * 200 / 100 : Nat)) = (2 * m : Nat)
  omega

/-- Las dos reducciones nunca suben la indemnización, y la del miembro menos útil es la mayor. -/
theorem reducciones_ordenadas (m : Nat) :
    indemnizacionAjustada .miembroMenosUtil m ≤ indemnizacionAjustada .protesisConMejoria m
      ∧ indemnizacionAjustada .protesisConMejoria m ≤ m := by
  show (m * 85 / 100 : Nat) ≤ (m * 90 / 100 : Nat) ∧ (m * 90 / 100 : Nat) ≤ m
  omega

/-! ## Art. 438, números 183 a 192: agudeza visual -/

/-- Art. 438: "Disminución permanente de la agudeza visual cuando ya no puede ser mejorada con
anteojos". La visión del ojo afectado va en centésimas de la unidad; el resultado es (mínimo,
máximo) en porcentaje, con el otro ojo normal. La segunda columna es para la profesión que requiere
agudeza visual determinada. El cuadro no da valores intermedios (I-1809). -/
def perdidaPorAgudezaVisual (requiereAgudeza : Bool) (visionEnCentesimas : Nat) :
    Option (Nat × Nat) :=
  match visionEnCentesimas, requiereAgudeza with
  | 0, false => some (25, 25)
  | 0, true => some (35, 35)
  | 5, false => some (20, 25)
  | 5, true => some (30, 30)
  | 10, false => some (20, 20)
  | 10, true => some (25, 30)
  | 20, false => some (15, 15)
  | 20, true => some (20, 20)
  | 30, false => some (10, 10)
  | 30, true => some (15, 15)
  | 50, false => some (5, 5)
  | 50, true => some (10, 10)
  | 60, false => some (0, 0)
  | 60, true => some (15, 15)
  | 70, _ => some (0, 0)
  | 100, _ => some (0, 0)
  | _, _ => none

/-- Defecto del cuadro: en la profesión que requiere agudeza visual, quien conserva 0,6 recibe
quince por ciento y quien conserva 0,5, que ve menos, diez. Así lo imprimen el Registro Oficial de
2005 y Ediciones Legales. -/
theorem quien_ve_mas_recibe_mas :
    perdidaPorAgudezaVisual true 60 = some (15, 15)
      ∧ perdidaPorAgudezaVisual true 50 = some (10, 10) := ⟨rfl, rfl⟩

/-- Art. 438, número 191: si la disminución es bilateral, "se sumará el porcentaje de incapacidad
que corresponde a cada ojo, considerando como si el otro tuviera visión igual a la unidad". -/
def perdidaBilateral (requiereAgudeza : Bool) (ojoA ojoB : Nat) : Option (Nat × Nat) :=
  match perdidaPorAgudezaVisual requiereAgudeza ojoA,
      perdidaPorAgudezaVisual requiereAgudeza ojoB with
  | some a, some b => some (a.1 + b.1, a.2 + b.2)
  | _, _ => none

/-- Con un ojo en la unidad, la regla bilateral da lo mismo que la tabla. -/
theorem bilateral_con_un_ojo_normal (r : Bool) (v : Nat) :
    perdidaBilateral r v 100 = perdidaPorAgudezaVisual r v := by
  have h : perdidaPorAgudezaVisual r 100 = some (0, 0) := by cases r <;> rfl
  unfold perdidaBilateral
  rw [h]
  cases perdidaPorAgudezaVisual r v <;> simp

/-- La ceguera de los dos ojos suma cincuenta por ciento, o setenta si la profesión requiere
agudeza visual. -/
example : perdidaBilateral false 0 0 = some (50, 50) := by decide
example : perdidaBilateral true 0 0 = some (70, 70) := by decide

/-! ## Art. 437: modificación de los porcentajes -/

/-- Art. 437: los porcentajes del cuadro "podrán modificarse favorablemente al trabajador en la
misma proporción en que lo fueren por el Instituto Ecuatoriano de Seguridad Social". `antes` y
`despues` son el porcentaje del IESS para la misma lesión. Si el IESS lo baja, el del cuadro no
cambia (I-1810). -/
def porcentajeModificado (delCuadro antes despues : Nat) : Nat :=
  if antes < despues then delCuadro * despues / antes else delCuadro

/-- La modificación nunca perjudica al trabajador. -/
theorem modificacion_nunca_perjudica (p a d : Nat) (h : 0 < a) :
    p ≤ porcentajeModificado p a d := by
  unfold porcentajeModificado
  split
  · rename_i hlt
    rw [Nat.le_div_iff_mul_le h]
    exact Nat.mul_le_mul_left p (Nat.le_of_lt hlt)
  · exact Nat.le_refl p

example : porcentajeModificado 20 40 50 = 25 := by decide
example : porcentajeModificado 20 40 30 = 20 := by decide

end LeyesEcuador.CodigoTrabajo
