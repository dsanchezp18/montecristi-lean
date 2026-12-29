/-!
# Estructura y remisiones del Código del Trabajo (codificación de 2005)

Generado por `scripts/verificar_remisiones.py` a partir del R.O.-S. 167,
16-XII-2005. No editar a mano.

Chequeos de la página "Ecuador legislation MCP":

* Chequeo 3: la numeración no tiene saltos ni números repetidos.
* Chequeo 2: toda remisión interna apunta a un artículo que existe.
* Chequeo 6: remisiones sin número que hoy apuntan a otro artículo.
* Chequeo 1: qué artículos mencionan normas que estaban derogadas en una fecha.

Las fechas son números `AAAAMMDD`.
-/

namespace LeyesEcuador.CodigoTrabajo.Remisiones

/-- La codificación de 2005 tiene los artículos 1 a 637, sin huecos
ni duplicados. -/
def ultimoArticulo : Nat := 637

def existe (n : Nat) : Bool := 1 ≤ n && n ≤ ultimoArticulo

/-- Números de artículo de la codificación de 2005, ordenados de menor a
mayor y con sus repeticiones. Se ordenan porque en la página 54 del R.O. una
tabla ocupa las dos columnas y la extracción del texto lee los Arts. 440 y
441 antes que el 439. -/
def numeracion : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637]

-- `decide` compara 637 elementos, más de lo que permite la profundidad de
-- recursión por defecto.
set_option maxRecDepth 4000 in
/-- Chequeo 3: los números van de 1 a 637, sin saltos ni
números repetidos. -/
theorem numeracion_continua : numeracion = List.range' 1 ultimoArticulo := by decide

/-- Remisiones internas (artículo de origen, artículo citado). -/
def remisionesInternas : List (Nat × Nat) :=
  [(20, 18), (42, 38), (42, 122), (52, 628), (55, 47), (55, 49), (56, 52), (60, 55), (62, 52), (66, 93), (67, 65), (68, 52), (71, 95), (72, 74), (76, 71), (81, 117), (90, 42), (93, 65), (105, 628), (106, 633), (107, 97), (111, 95), (114, 112), (123, 122), (140, 138), (147, 134), (148, 628), (154, 14), (154, 172), (156, 148), (156, 628), (162, 42), (162, 45), (164, 161), (169, 172), (169, 173), (170, 169), (173, 52), (174, 14), (174, 153), (176, 179), (180, 14), (180, 14), (180, 172), (180, 173), (182, 172), (183, 172), (183, 173), (187, 172), (188, 185), (189, 181), (191, 187), (191, 188), (191, 173), (193, 185), (193, 188), (196, 95), (202, 200), (211, 200), (218, 216), (225, 474), (230, 476), (230, 477), (230, 478), (246, 40), (248, 233), (250, 169), (254, 256), (258, 252), (259, 252), (280, 126), (282, 279), (283, 276), (291, 286), (301, 294), (301, 40), (304, 302), (307, 10), (307, 316), (323, 82), (329, 172), (350, 353), (367, 369), (367, 370), (367, 371), (367, 372), (367, 373), (372, 374), (372, 385), (372, 398), (376, 363), (382, 369), (382, 377), (382, 379), (385, 374), (390, 95), (409, 406), (409, 539), (412, 628), (430, 365), (435, 628), (452, 172), (454, 452), (455, 452), (459, 452), (459, 447), (459, 456), (459, 447), (464, 459), (470, 476), (471, 497), (489, 469), (489, 502), (492, 628), (497, 472), (497, 479), (497, 488), (503, 172), (504, 497), (505, 499), (505, 500), (505, 501), (506, 498), (507, 513), (508, 514), (508, 514), (509, 503), (516, 172), (520, 628), (545, 542), (584, 609), (584, 610), (589, 621), (598, 405), (598, 406), (598, 407), (598, 409), (621, 172), (621, 173), (623, 621), (624, 184)]

def remisionesRotas : List (Nat × Nat) :=
  remisionesInternas.filter (fun r => !existe r.2)

/-- Chequeo 2: ninguna remisión interna de 2005 apunta a un artículo que no
existe. -/
theorem sin_remisiones_rotas : remisionesRotas = [] := by decide

/-- Chequeo 6, sobre el texto vigente: remisiones sin número ("el artículo
siguiente" o "anterior") que se rompieron. Cada una es (artículo que remite,
artículo al que hoy apunta, artículo al que apuntaba en 2005). -/
def remisionesSinNumeroRotas : List (String × String × String) :=
  [("153", "innumerado-tras-152.4-1", "152"), ("180", "181", "181")]

/-- Son dos: el Art. 153 apunta al innumerado que se insertó tras el 152.4, y
el Art. 180 apunta al 181, derogado. -/
theorem dos_remisiones_sin_numero_rotas :
    remisionesSinNumeroRotas.map (·.1) = ["153", "180"] := by decide

/-- Normas que el Código menciona y que hoy están derogadas. -/
inductive NormaDerogada where
  /-- Constitución Política de la República (1998). Derogada por Constitución de la República, R.O. 449. -/
  | constitucion1998
  /-- Ley Orgánica de la Función Judicial. Derogada por Código Orgánico de la Función Judicial, R.O.-S. 544. -/
  | leyFuncionJudicial
  /-- Ley Orgánica de Servicio Civil y Carrera Administrativa (LOSCCA). Derogada por Ley Orgánica del Servicio Público, R.O.-S. 294. -/
  | loscca
  /-- Código Penal. Derogada por Código Orgánico Integral Penal, R.O.-S. 180. -/
  | codigoPenal
  /-- Ley de Régimen Monetario y Banco del Estado. Derogada por Código Orgánico Monetario y Financiero, R.O.-S. 332. -/
  | leyRegimenMonetario
  /-- Código de Procedimiento Civil. Derogada por Código Orgánico General de Procesos, R.O.-S. 506. -/
  | codigoProcedimientoCivil
  /-- Ley de Casación. Derogada por Código Orgánico General de Procesos, R.O.-S. 506. -/
  | leyCasacion
  deriving Repr, DecidableEq

/-- Fecha de publicación de la norma que derogó a cada una. -/
def fechaDerogacion : NormaDerogada → Nat
  | .constitucion1998 => 20081020
  | .leyFuncionJudicial => 20090309
  | .loscca => 20101006
  | .codigoPenal => 20140210
  | .leyRegimenMonetario => 20140912
  | .codigoProcedimientoCivil => 20150522
  | .leyCasacion => 20150522

/-- Menciones en el texto de 2005 (artículo, norma). -/
def menciones : List (Nat × NormaDerogada) :=
  [(445, .constitucion1998), (514, .constitucion1998), (585, .constitucion1998), (637, .constitucion1998), (484, .leyFuncionJudicial), (565, .leyFuncionJudicial), (569, .leyFuncionJudicial), (97, .loscca), (118, .loscca), (536, .codigoPenal), (131, .leyRegimenMonetario), (491, .codigoProcedimientoCivil), (576, .codigoProcedimientoCivil), (583, .codigoProcedimientoCivil), (605, .codigoProcedimientoCivil), (630, .codigoProcedimientoCivil), (634, .codigoProcedimientoCivil), (637, .codigoProcedimientoCivil), (584, .leyCasacion)]

/-- Menciones a normas ya derogadas en la fecha `f`. -/
def mencionesDerogadas (f : Nat) : List (Nat × NormaDerogada) :=
  menciones.filter (fun m => fechaDerogacion m.2 ≤ f)

/-- Chequeo 1 al codificar: en diciembre de 2005 ninguna de estas normas
estaba derogada. -/
theorem limpio_al_codificar : mencionesDerogadas 20051216 = [] := by decide

/-- Chequeo 1 hoy: las 19 menciones apuntan a normas derogadas. Cuáles
siguen en el texto vigente está en `data/fallas/codigo-trabajo.csv`. -/
theorem derogadas_hoy : mencionesDerogadas 20261209 = menciones := by decide

end LeyesEcuador.CodigoTrabajo.Remisiones
