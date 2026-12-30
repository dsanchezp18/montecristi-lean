# Chequeos

## Citas de los archivos Lean

`scripts/comparar_citas.py` busca cada texto citado en los comentarios de
los archivos Lean (bloques "> ..." y frases entre comillas de cinco palabras
o más) en dos textos de cada norma: el vigente consolidado (Lexis; ver
`docs/fuentes.md`) y el original del Registro Oficial. Compara palabras: no
cuentan mayúsculas, puntuación, saltos de línea, pies de página ni las notas
de reforma que Lexis pone entre paréntesis. Cada cita se atribuye a la norma
donde aparece, porque algunos archivos del Código del Trabajo citan la
Constitución.

En el Código del Trabajo se distingue cada artículo con punto (152, 152.1 y
152.2) y cada innumerado. Para estos últimos, el comentario lleva el
identificador del ledger entre acentos graves, por ejemplo
`innumerado-tras-156-2`. En la Constitución, 77.1 sigue siendo el numeral 1
del artículo 77. El comparador escribe el CSV y devuelve un error si alguna
cita falta en el consolidado o está fuera de los artículos indicados.

El informe contiene 14.823 citas: 536 de la Constitución, 862 del Código
del Trabajo y 13.425 de las otras 37 leyes (el detalle por ley está en la
cobertura del README). Los controles de cobertura de las 39 normas
cruzan cada artículo formalizado con el módulo, la línea y los primeros
120 caracteres normalizados de la cita actual. La integración continua
usa el CSV del repositorio y textos ficticios. Para verificar el texto
completo hay que regenerar el CSV con los PDF al cambiar las citas o las
fuentes.

Las 1.795 citas del COPCI, el Código de Comercio y el Código del Ambiente se
compararon el 30-XII-2026 solo contra el texto vigente, no contra el original
del Registro Oficial. El comparador se corrió limitado a esas tres normas y sus
filas se agregaron al informe, porque no estaban los PDF de las demás.

El 30-XII-2026 se hizo una segunda revisión de esas tres leyes: los 90 módulos se leyeron contra el
texto completo de cada artículo. Los errores confirmados se corrigieron y las lecturas que no estaban
registradas son las I-4600 a I-4631, todas abiertas. El contrabando fraccionado (COPCI, Art. 191) no
se contrastó con el COIP vigente.

El 30-XII-2026 se agregaron las reformas de la ley de alivio por El Niño (R.O.-7S. 439). Las citas del
Código del Trabajo se compararon con la copia de Lexis. Las tres citas nuevas de la Ley de Seguridad
Social se compararon solo con la transcripción de `data/reformas/`, porque no estaba el PDF del
consolidado; las demás de esa ley no cambiaron.

El script también comprueba que cada cita esté dentro del artículo que
nombra su comentario (o, si el comentario no nombra ninguno, alguno de los
que nombra el encabezado del archivo). Para eso parte el texto vigente por
encabezados "Art. N.-", y descarta los que no siguen la numeración, como los
de las notas de Lexis que copian artículos de otras normas.

Varias normas tienen reformas que su consolidado no recoge, casi todas publicadas como imagen:
entre ellas el COOTAD, el Código Tributario, el COGEP, el COIP, el CONA, la LOES y la LOSNCP. La
lista completa son los archivos de `data/reformas/`, y el encabezado de cada uno dice de qué edición
sale. Los artículos que se citan están transcritos ahí, con su página. El
script quita del consolidado lo que dejó de regir y pone lo nuevo; si no encuentra el tramo
que debe quitar, o si el consolidado ya trae el artículo nuevo, se detiene. Esas citas se
apoyan en una transcripción revisada contra la imagen, no en un consolidado (ver
`docs/fuentes.md`).

El 24 de diciembre de 2026 se volvieron a bajar los consolidados de las 17 normas y se
compararon todas las citas; el 25, tras la revisión del código, se repitió la comparación:
7.936 de 7.936 en el texto vigente y en su artículo. Con las 53 citas de la Ley de Protección de Datos
son 7.989 de 7.989. La columna
`en_original` solo se llena para las normas cuyo texto original está en `data/texto/`; en las demás
queda vacía.

Desde el 25 de diciembre la comparación es por palabras enteras ("embargable" ya no pasa por
"inembargable") y no cuenta como ley las sentencias que Lexis copia tras cada artículo. Para los
Arts. 79 y 86 de la Constitución, `data/reformas/constitucion-2008.txt` quita el texto anterior a
2024, que Lexis conserva como cuerpo del artículo. El script avisa si un artículo del texto vigente
no tiene fila en su ledger.

La LRTI conservaba texto de la Ley de Fomento Ambiental, que perdió vigencia el 31 de diciembre de
2024 (ver `docs/fuentes.md`). `data/reformas/lrti.txt` lo quita. Diez de esos artículos eran el
impuesto a las botellas plásticas, que el proyecto formalizaba con la regla vencida; ahora está en
`ImpuestoBotellas/`, con el Decreto-Ley 877. Se compararon las demás citas de la LRTI con la ley de
2011 y ninguna otra depende de ella.

## Revisión del código

El 24 y el 25 de diciembre de 2026, 20 agentes leyeron los módulos, los scripts y la página contra
los textos legales, y otros 5 intentaron refutar cada hallazgo. De 228 hallazgos quedaron 221
confirmados, 6 dudosos y uno refutado. Los 221 están corregidos. Donde la corrección dependía de una
lectura del texto, la lectura quedó anotada en `docs/interpretaciones.md`. Los seis
dudosos y otras doce lecturas se decidieron el 25 de diciembre a pedido del titular. Siete decisiones
cambiaron el código: la reelección (I-267), las hermanas casadas (I-268), la compra de renuncia
obligatoria (I-917), la reincidencia en faltas leves (I-916), los tres meses de aportes para la atención
médica (I-826), la hipoteca frente a una entidad suspendida (I-1461) y el Art. 526.1 del COOTAD, que
salió del modelo porque está derogado (I-741).

## Revisión de vigencia

El 24 y el 25 de diciembre de 2026, nueve agentes buscaron en las 18 leyes artículos derogados,
sentencias que cambian una regla y reformas más nuevas que las copias. Los hallazgos confirmados están
corregidos. Las dieciséis lecturas que quedaron abiertas se decidieron el 25 de diciembre a pedido del
titular. Once cambiaron el código: la tortura y la libertad (I-269), la justicia indígena (I-270), la
caducidad de la prisión preventiva (I-271), las multas laborales (I-272), la rebaja de la jubilación
patronal (I-273), los términos ante el tribunal tributario (I-427), la prórroga del presupuesto de los
GAD (I-743), la adopción (I-1542), las servidumbres de agua (I-1543), los pasajes internacionales
(I-1623) y el tope del 5 % en los GAD (I-1722).

Cuando otra norma desplaza un artículo que sigue en el texto, el módulo conserva la regla del artículo,
lo dice en el comentario y agrega la que se aplica. Las normas de fuera de las 18 leyes no se citan entre
comillas, porque el verificador no las compara. Están en la última sección de `docs/fuentes.md`.

## Segunda revisión del código

El 26 de diciembre de 2026, 16 agentes compararon con el texto vigente los módulos de la LOPDP y de las
dieciséis leyes agregadas en diciembre, los archivos que cambiaron después de la primera revisión, las
decisiones registradas y la página. Otros 4 intentaron refutar cada hallazgo. De 157 hallazgos quedaron
150 confirmados, uno dudoso y 6 refutados. Los 150 están corregidos. El dudoso (pasaporte de emergencia,
Art. 154 de la LOMH) no se tocó.

Los cambios que alcanzan a más de una ley:

- **Actos del mismo día.** `enTermino` y `enPlazo` rechazaban el acto hecho el día de la notificación.
  Ahora lo aceptan (I-601). El mínimo de días, cuando la ley lo fija, se comprueba aparte.
- **Actos tardíos.** Varias definiciones recibían solo si el acto ocurrió. Ahora reciben el día, y el
  acto posterior al plazo no cuenta.
- **Mayoría simple de los integrantes.** En el Art. 27 de la ley de tránsito y en la remoción del Director
  Ejecutivo de la LOEI se cuenta sobre los integrantes y no sobre los votos emitidos (I-2203, I-2303).

La fila I-2710 pedía el 10 % de firmas también sin desacato; ahora aplica la escala del Art. 26 de la LOPC.
Las correcciones que dependen de una lectura del texto abrieron 23 filas, decididas el
mismo día a pedido del titular con la lectura que ya usaba el modelo:
I-1811, I-1927 a I-1929, I-2030, I-2031, I-2230, I-2231, I-2321, I-2322, I-2434, I-2435, I-2541 a I-2543,
I-2634, I-2824, I-3031, I-3127, I-3128 e I-3228 a I-3230.

## Ley de Protección de Datos Personales

Los cuatro primeros módulos son de Luis Reinoso (PR #19). El 25 de diciembre de 2026 se fusionaron con las
correcciones de la revisión: la condición que faltaba en el literal f del Art. 26, las excepciones al
aviso del Art. 46 y sus dos umbrales de riesgo, los días de inicio de los Arts. 43 y 46, los principios
que rigen los casos excluidos del Art. 2 y las comunicaciones anteriores a la obtención de los datos
(Art. 12).

El 26 de diciembre se leyeron los 54 artículos que faltaban: 39 tienen una regla que se puede calcular y
están en cinco módulos nuevos (`LopdpLegitimidad`, `LopdpDerechos`, `LopdpCrediticiosYSalud`,
`LopdpTransferencias` y `LopdpInfracciones`); los otros 15 se marcaron sin regla. Abrieron 18 lecturas, de la
I-1812 a la I-1829. No queda ningún artículo pendiente.

## Registro Oficial del 24 de noviembre al 24 de diciembre de 2026

El 26 de diciembre se revisaron las ediciones ordinarias, los suplementos y las ediciones constitucionales
publicados en esas fechas en busca de reformas a las leyes formalizadas. Solo hay dos, y ya estaban
incorporadas: la del COOTAD (R.O.-3S. 425, 9-XII-2026) y la de la Ley de Inquilinato (R.O.-7S. 433,
21-XII-2026). La reforma a la ley de diabetes (R.O.-6S. 433) solo cambia esa ley.

- **Impuesto a la renta de 2027.** La Resolución NAC-DGERCGC26-00000045 del SRI (R.O.-7S. 434, 22-XII-2026)
  trae las tablas, que se agregaron en `LrtiTablas2027.lean`.
- **Salario básico de 2027.** El Decreto Ejecutivo 538 (R.O.-3S. 419, 30-XI-2026) dispone que sea de US$ 500 y
  que el Ministerio emita el acuerdo. El acuerdo no aparece, así que `Acuerdos/SalarioBasico.lean` no tiene el
  dato. `PoliticaSalarial.lean` calcula qué resultaría del Art. 118 del Código del Trabajo sin consenso.
- **COIP y Código Monetario.** No aparecen las reformas que la prensa dio por aprobadas en diciembre.
- **Corte Constitucional.** La sentencia 171-21-JD/26 (R.O.-E.C. 372, 17-XII-2026) interpreta la LOPDP y se
  agregó a `LopdpDerechos.lean`. La 56-23-IN/26 (R.O.-E.C. 349, 24-XI-2026) desestimó la demanda contra los
  Arts. 264 y 291 del Código Orgánico de la Función Judicial, que siguen igual.

## Citas y reformas

Las citas aparecen palabra por palabra en el texto vigente, cada una en
el artículo que dice citar (`data/verificacion-citas.csv`). Ninguna quedó
desactualizada por una reforma. Las que vienen de reformas también aparecen en la edición oficial
de la reforma:

- 6 en la Ley Orgánica para la Justicia Laboral (R.O.-3S. 483, 2015):
  Arts. 15, 97, 111 y 113.
- 2 en la Ley 39 (R.O. 250, 2006): Arts. 134 y 136.
- 1 en la enmienda constitucional del R.O.-3S. 568, 2024: Art. 138 de la
  Constitución.
- 3 en el referéndum del 7-V-2011 (R.O.-S. 490, 13-VII-2011): Arts. 77.1 y
  179 de la Constitución.
- 1 en el referéndum del 4-II-2018: Art. 407, segundo inciso. El texto está
  en el Anexo 5 de la convocatoria (R.O.-2S. 135, 7-XII-2017) y el resultado
  en el R.O.-S. 180, 14-II-2018.
- 1 en el referéndum del 21-IV-2024: Art. 79, sustituido. El texto está en
  el Anexo 1 de la convocatoria (R.O.-S. 508, 29-II-2024) y el resultado en
  el R.O.-S. 554, 9-V-2024.

## Prueba de mutación del verificador

`scripts/mutar_citas.py` toma las citas de los módulos constitucionales que
aparecen en el texto vigente. Quita una palabra, invierte dos, inserta «no»,
corta el principio de una palabra o cambia un número cuando hay uno en el diccionario. Busca el texto alterado
en toda la Constitución.

Para cambiar la atribución parte del primer artículo citado que contiene la
frase. Elige el siguiente artículo existente que el comentario no nombra y
vuelve al primero al llegar al final. Si no hay otro, omite esa prueba. El
destino puede contener la misma frase. En ese caso la mutación sobrevive.

Al 25-XII-2026, el [informe](../data/mutacion-citas.csv)
registra 506 citas y 2.646 mutaciones. Se detectan 2.644 y sobreviven dos.

- Una frase del Art. 35 también aparece en el Art. 36.
- Al cambiar «tercera» por «cuarta» en una cita del Art. 129 se obtiene una
  frase del Art. 131. El control de artículo sí distingue esa atribución.

Para repetir la prueba con textos ficticios se usa
`python -m unittest discover -s scripts -p test_mutar_citas.py`. Para
regenerar el CSV con las fuentes locales se usa `python scripts/mutar_citas.py`.

## Texto vigente frente al Registro Oficial

`scripts/explicar_texto_vigente.py` comprueba que el texto vigente (copia de Lexis) sale del texto
publicado: el original de 2008 más las ediciones de reforma de `data/ediciones.csv`. Parte cada
artículo en tramos de seis palabras y busca cada tramo primero en el original y luego en las
reformas. Una palabra queda respaldada si algún tramo que la contiene está en una fuente. Se
ignoran tildes, espacios y números de numeral ("decreto ley" y "decretoley" cuentan igual), y se
cortan las notas y concordancias de Lexis. Resultado por artículo:
`data/texto-vigente-explicado.csv`.

| Estado | Artículos |
|--------|-----------|
| Igual al original de 2008 | 419 |
| Solo diferencias de forma (tildes, espacios) | 8: 38, 121, 140, 203, 273, 299, 322, 326 |
| Explicado por una reforma publicada | 15: 46, 77, 79, 86, 112, 138, 158, 179, 181, 205, 207, 233, 272, 312, 407 |
| Con una palabra sin fuente | 2: 11 y 73, donde el Registro Oficial de 2008 imprime "ei" por "el" |
| Con texto de las enmiendas anuladas de 2015 | 0 |

Lo que muestra:

- Los Arts. 114 y 144 figuran como reformados en 2018, pero su texto es el de 2008: el referéndum
  de 2018 volvió a la redacción original después de la enmienda de 2015 sobre la reelección.
- El Art. 180 aparece igual al original, pero al revés faltan 42 palabras de 2008: es el último
  inciso, derogado en 2011. Una derogación no deja texto nuevo que buscar.
- Lexis no consolida las reformas de 2024 a los Arts. 79, 86 y 158: deja el texto anterior como
  cuerpo del artículo y pone el vigente en una nota. En el Art. 158 la nota trae solo la
  instrucción ("añadiendo, después del segundo inciso") y el texto que se añade. El script toma el
  texto de la nota.
- Ninguna palabra del texto vigente sale solo de las enmiendas de 2015: Lexis no conserva texto
  anulado.

La búsqueda al revés (palabras de 2008 que ya no están) también marca títulos de capítulo que
Lexis coloca en otro lugar (Arts. 9, 34, 57, 94, 166, 219); no son cambios de texto.

## Reconstrucción del texto vigente

La comprobación anterior busca cada tramo en alguna fuente, pero no dice si las reformas, aplicadas
como manda el Registro Oficial, dan el texto vigente. `scripts/reconstruir_constitucion.py` las
aplica. Toma el texto de 2008 del PDF del Registro Oficial, leído columna por columna, y ejecuta en
orden de fecha las 22 operaciones de `data/reformas-constitucion.csv`. Cada operación sigue una
instrucción publicada ("el artículo 77 numeral 1 dirá", "agréguese un inciso tercero al artículo
112", "suprímase el último inciso del artículo 180"). Lleva anclas de texto: el tramo de 2008 que
cambia y el tramo de la edición de reforma que entra. El texto nuevo sale del Registro Oficial,
nunca de Lexis. Después compara cada artículo con Lexis, sin tildes ni espacios. Resultado:
`data/reconstruccion-constitucion.csv`. El texto reconstruido queda en `data/texto/`, que no se
commitea.

| Estado | Artículos |
|--------|-----------|
| Igual a Lexis | 440, entre ellos 16 de los 18 reformados |
| Coincide con la nota de Lexis | 2: 86 y 158 |
| Distinto | 2: 11 y 73, por la errata "ei" del Registro Oficial de 2008, que Lexis corrige |

Lo que muestra:

- Las reformas publicadas, aplicadas a la letra, explican todo el texto vigente salvo dos erratas.
- Art. 158: el texto que la enmienda de 2024 añade "después del segundo inciso" termina con el
  tercer inciso de 2008, sin la "y" antes de "con apego". Aplicada a la letra, el artículo queda
  con ese inciso dos veces (I-63). La nota de Lexis tampoco lo resuelve.
- Art. 138: en el Registro Oficial (Tercer Suplemento 568) las comillas del texto sustituto se
  cierran después de "mayoría absoluta". Los dos últimos incisos quedan fuera de las comillas,
  aunque antes de la disposición final. La reconstrucción los toma como parte del artículo, como
  Lexis (I-64).
- Art. 86: la enmienda de 2024 dice "enmiéndese el artículo 86 número 2", pero solo trae el
  encabezado del numeral, hasta "normas de procedimiento". La reconstrucción conserva los literales
  a) a e) de 2008 (I-65).
- Los Arts. 44 y 277, que la primera lectura del PDF mostraba distintos, eran cortes de columna
  mal ubicados. Con el corte en medio del espacio más ancho entre columnas coinciden.

## Plazos sin consecuencia escrita

`scripts/plazos_constitucion.py` busca en los 444 artículos cada plazo en horas, días o meses y
marca si el mismo artículo dice qué pasa al vencer ("se entenderá", "transcurrido", "en dicho
plazo"). También lista los umbrales de votación y de firmas (`data/umbrales-constitucion.csv`). Es
una búsqueda por patrones; el resultado se revisó a mano.

Encuentra 44 plazos en 27 artículos; 20 plazos, en 13 artículos, no tienen consecuencia escrita en
su artículo. Revisados uno por uno:

| Clase | Artículos | Comentario |
|-------|-----------|------------|
| Plazo de un órgano, sin consecuencia | 89, 106, 129, 130, 139, 148, 442 | 11 plazos. Ej.: el CNE convoca a referéndum en 15 días (Art. 106); la Corte dictamina en 30 (Art. 139, I-32); el CNE publica la reforma en 7 (Art. 442). |
| Calendario electoral | 143, 144 | Segunda vuelta en 45 días; posesión en 10 o 45. |
| No son plazos para actuar | 113, 123, 418, 441, 442 | Requisito de renuncia previa, duración de los recesos, espera mínima antes de ratificar un tratado, ventana entre debates. |

Donde el texto sí fija la consecuencia, es casi siempre a favor de quien no está obligado: si el
Presidente no objeta en 30 días, la ley se promulga (Art. 137); si la Asamblea no trata la
objeción parcial, se allana (Art. 138); si no trata un proyecto urgente, el Presidente lo promulga
como decreto-ley (Art. 140); si la Corte Nacional no se pronuncia, el criterio queda como
jurisprudencia (Art. 185).

## Remisiones de la Constitución

`scripts/remisiones_constitucion.py` busca en la Constitución las remisiones
a artículos por número y las leyes que nombra, en el texto de 2008 y en los
22 artículos que Lexis anota como reformados. Escribe
`data/remisiones/constitucion.csv`.

- Los Arts. 1 a 444 no se remiten a ningún otro artículo por su número: las
  remisiones son por materia ("la ley", "esta Constitución"). Tampoco las
  agregaron las reformas. No hay remisiones rotas que buscar.
- Nombran dos leyes. El Art. 229 dice "Código de Trabajo" y el Art. 326.16,
  "Código del Trabajo"; los dos se refieren al mismo código, vigente.
- El Régimen de Transición (Arts. 3, 8, 12 y 15, numerados desde 1) nombra
  tres leyes que ya están derogadas: la Ley Orgánica de Régimen Municipal
  (por el COOTAD, R.O.-S. 303, 2010) y la Ley Orgánica de Elecciones y la Ley
  Orgánica de Control del Gasto Electoral (por el Código de la Democracia,
  R.O.-S. 578, 2009). Son normas para las elecciones de 2009, ya cumplidas.
- Las citas entre artículos que aparecen en el texto de Lexis están en la
  jurisprudencia que Lexis copia (las interpretaciones de la Corte
  Constitucional de los Arts. 114, 130, 146, 148, 313, 315 y 316), no en la
  Constitución.

## Remisiones

Resultados de los chequeos 1 y 2 de la página de Notion "Ecuador legislation
MCP", corridos el 9 de diciembre de 2026 con
`scripts/verificar_remisiones.py`. El detalle está en
`data/fallas/codigo-trabajo.csv` y todas las remisiones encontradas en
`data/remisiones/codigo-trabajo-2005.csv`.

### Fuentes

- **Texto oficial:** la codificación de 2005 (R.O.-S. 167, 16-XII-2005),
  bajada del Registro Oficial.
- **Texto vigente:** la copia consolidada de Lexis publicada por SENADI
  (última reforma 9-IV-2026). Sirve solo para comparar: dice si una mención
  sigue en el texto de hoy y qué reformas tocaron cada artículo.
- **Derogaciones:** `data/derogaciones.csv`, llenado a mano con la norma que
  derogó a cada una y su Registro Oficial. Cuatro están confirmadas en los
  textos bajados: la Constitución de 1998 (disposición derogatoria de la
  Constitución de 2008), el Código de Procedimiento Civil y la Ley de Casación
  (COGEP, derogatorias primera y segunda) y el Código Penal (COIP,
  derogatoria primera). Las demás vienen de la cita del Registro Oficial y no se
  han revisado en el texto todavía.

### Estructura de 2005

La codificación tiene los artículos 1 a 637, sin huecos ni números
repetidos. Tiene 156 remisiones a artículos: 141 internas y 15 a otras
normas.

### Chequeo 2: remisiones internas a artículos que no existen

- **2005:** ninguna. Las 141 remisiones internas apuntan a artículos que
  existen. Lean lo prueba en `Remisiones.lean` (`sin_remisiones_rotas`).
- **2026:** ninguna remisión interna apunta a un artículo que no existe o
  que está derogado. Hay 19 artículos derogados (24 a 30, 146, 181, 186, 189,
  264, 269, 277, 311, 312, 560, 562 y 563) y nadie remite a ellos. El 266 se
  derogó en 2015 y su número se volvió a usar en 2025 para otro artículo.

El chequeo 2 mira números, no contenido. No detecta remisiones como la del
Art. 136 al Art. 119: el Art. 119 existe, pero desde 2015 trata de otra cosa.
Ese caso necesita el chequeo 5 o una revisión a mano.

### Chequeo 6: remisiones sin número

"El artículo siguiente", "anterior" o "precedente" apuntan a un vecino, y el
vecino cambia cuando una reforma deroga o inserta artículos. El chequeo toma el
vecino en el texto vigente y falla si está derogado, o si el artículo que
remite ya existía en 2005 y su vecino de entonces era otro. Hay dos fallas:

- **Art. 153:** "doce semanas que fija el artículo anterior". En 2005 era el
  152. En 2009 se insertaron los artículos 152.1 y siguientes, y hoy el
  anterior es el innumerado tras el 152.4, sobre licencia para tratar hijos
  con enfermedad degenerativa. El modelo usa la licencia del 152 (I-108).
- **Art. 180:** "en caso de terminación intempestiva del contrato, se estará a
  lo dispuesto en el artículo siguiente". El 181, que fijaba la indemnización
  del cincuenta por ciento de lo que faltaba del plazo, está derogado.

El chequeo no detecta remisiones en plural ("los artículos anteriores") ni un
vecino que se sustituyó por otro contenido con el mismo número.

### Chequeo 1: menciones a normas derogadas

El texto de 2005 menciona normas que luego fueron derogadas en 19 lugares.
Ninguna estaba derogada al codificar (Lean: `limpio_al_codificar`); hoy todas
lo están (`derogadas_hoy`). Las reformas posteriores corrigieron ocho. Siguen
once: nueve en artículos y dos en el cierre del Código.

| Artículo | Menciona | Derogada por |
|----------|----------|--------------|
| 97 | Ley Orgánica de Servicio Civil y Carrera Administrativa (LOSCCA) | LOSEP, R.O.-S. 294, 6-X-2010 |
| 131 | Ley de Régimen Monetario y Banco del Estado | Código Orgánico Monetario y Financiero, R.O.-S. 332, 12-IX-2014 |
| 445 | Constitución Política de la República | Constitución de 2008, R.O. 449, 20-X-2008 |
| 484 | Ley Orgánica de la Función Judicial | Código Orgánico de la Función Judicial, R.O.-S. 544, 9-III-2009 |
| 514 | Constitución Política, "artículo 118" (numeración de 1998) | Constitución de 2008, R.O. 449, 20-X-2008 |
| 536 | Código Penal | COIP, R.O.-S. 180, 10-II-2014 |
| 565 | Ley Orgánica de la Función Judicial | Código Orgánico de la Función Judicial, R.O.-S. 544, 9-III-2009 |
| 569 | Ley Orgánica de la Función Judicial | Código Orgánico de la Función Judicial, R.O.-S. 544, 9-III-2009 |
| 630 | Código de Procedimiento Civil | COGEP, R.O.-S. 506, 22-V-2015 |

Según las notas de la copia consolidada, los artículos 445, 484, 514, 536,
565 y 569 no tienen ninguna reforma, así que su texto vigente es el oficial
de 2005. Los artículos 97, 131 y 630 fueron reformados, pero la mención
sigue en el texto consolidado.

Las otras dos están después del Art. 637, en las disposiciones finales y la
lista de fuentes de la codificación, que en el texto de 2005 forman un solo
bloque con ese artículo: la Constitución Política y el Código de
Procedimiento Civil. Son referencias históricas a las normas que se
codificaron, no remisiones que se apliquen hoy.

Las ocho que se corrigieron: el Código de Procedimiento Civil en los
artículos 491, 576, 583, 605 y 634, la Ley de Casación en el 584 y la
Constitución Política en el 585, todas con el COGEP en 2015; y la LOSCCA en
el 118, con la Ley Orgánica para la Justicia Laboral en 2015.

### Chequeo 3: números de artículo repetidos

- **2005:** ninguno. Los números van de 1 a 637 sin saltos ni repeticiones;
  Lean lo prueba (`numeracion_continua`). La prueba no mira el orden: en la
  página 54 del R.O. una tabla ocupa las dos columnas y la extracción del
  texto lee los Arts. 440 y 441 antes que el 439.
- **2026:** el 266 aparece dos veces. Se derogó en 2015 y el número se
  volvió a usar en 2025 para "Recepción temprana de denuncias".

La copia de Lexis también imprime dos veces el Art. 459, pero la segunda es
su texto anterior a la Resolución 2 de la Corte Constitucional (R.O.-S. 40,
2018), copiado en una nota. Los scripts la saltan.

### Chequeo 4: artículos innumerados

El registro del Código del Trabajo incluye 15 filas de artículos sin número
propio, contando las distintas grafías del encabezado. Hay una después de
cada uno de los Arts. 16, 152.4, 154, 247, 268, 304 y 557, cinco después
del 156 y tres después del 346. El registro clasifica como derogadas las
de los Arts. 154 y 557. Se conservan sus posiciones.

`scripts/cobertura_codigo_trabajo.py` contrasta el orden de las 677 filas
con el índice del consolidado del 9 de abril de 2026. A los números 1 a 637
se añaden 25 artículos con punto y los 15 innumerados. Por ejemplo, el
innumerado tras el 16 precede al 16.1. Al cambiar de edición, hay que
contrastar los encabezados de la nueva fuente con `expected_articles` y
actualizar las excepciones si cambia la numeración. La comprobación diaria
se puede ejecutar sin los PDF.

### Chequeo 5: remisiones a la Constitución

Hay cuatro, para revisar a mano (`data/fallas/codigo-trabajo.csv`):

- Art. 514: "artículo 118 de la Constitución Política", con la numeración de
  1998 (también está en el chequeo 1).
- Las disposiciones del final del Código citan los artículos 139 y 160 de la
  Constitución Política, al describir cómo se hizo la codificación de 2005.
- Una disposición general agregada en 2009 cita el artículo 225 de la
  Constitución de 2008, que define el sector público. Corresponde.

### Límites

- Las remisiones se sacan del texto con patrones ("artículo 15", "arts. 14
  y 15", "artículos 115 al 120"). Una remisión es externa si la frase dice
  de qué otra norma es; si no lo dice, se cuenta como interna.
- La lista de normas derogadas es corta y está hecha a mano. Una norma
  derogada que no está en `data/derogaciones.csv` no aparece.
- "Seguro Social Obligatorio" no se cuenta: en los arts. 17 y 356 nombra el
  régimen del IESS, no la ley.


## Cobertura de la Constitución

`data/cobertura-constitucion.csv` clasifica los 444 artículos. Al cierre de la lectura completa: 140 formalizados, 200 sin regla y 104 pendientes (computables claros, por formalizar). Hoy: 286 formalizados, 158 sin regla y 0 pendientes. `scripts/cobertura_constitucion.py`
cuenta el ledger y confirma que cada formalizado aparece en el texto que cita
su módulo. Las citas de los módulos están en el texto vigente y ninguna
queda fuera de su artículo.

**Formalizados (286):** 1–2, 5–8, 11–12, 15, 18, 28, 35–38, 41–42, 46–47, 49–51, 53–54, 57, 61–68, 72–74, 76–77, 79–80, 84–94, 98–101, 103–110, 112–115, 117–140, 142–154, 157–162, 164–166, 168, 171–172, 174, 176, 179–190, 192–193, 195–196, 200, 202–203, 205–213, 215–216, 218–226, 228–233, 235–238, 240, 243–247, 249, 251–258, 261–264, 266–267, 269, 271, 273–274, 279–280, 286–301, 303, 305, 307–309, 311–313, 315–318, 322–323, 326–328, 330, 332, 339, 345, 348, 352–356, 360, 362, 364–366, 369–374, 376, 378–379, 384, 386, 389–390, 396–398, 401–402, 405, 407–408, 411, 417–420, 422, 424–426, 428–429, 431–438, 440–442, 444.

**Sin regla (158):** principios, declaraciones de derechos sin condición
computable, y los artículos que son solo organización o remisión a la ley.

**Reclasificados de pendiente a sin regla (16):**

- 17, 39, 43, 52, 57, 69, 81, 97: derechos o deberes declarativos, sin
  cifra ni condición computable. El Art. 39 no define la edad de los jóvenes.
- 125: delega en la ley el número y la composición de las comisiones.
- 199: el número de notarías y las tasas las fija el Consejo; sin cifra.
- 242, 272: organización territorial y criterios de distribución que fija la ley.
- 412: atribuciones de la autoridad del agua, sin condición computable.
- 443: la Corte califica qué procedimiento corresponde; sin condición computable.

Los Arts. 37, 147, 154, 212 y 219 estuvieron en esta lista y luego se
formalizaron: el 37 por la gratuidad de la salud y las rebajas, y las listas de
atribuciones con el mismo criterio que las competencias (261–264 y 267).


**Reclasificados de sin regla a formalizado (15), 24-XII-2026:** 5, 18, 41, 53, 54, 87, 99, 159,
161, 168, 223, 229, 322, 364 y 402. Se releyeron los 189 artículos sin regla contra el texto
vigente. Estos quince fijan una prohibición, una responsabilidad o una procedencia con una condición
que se puede comprobar, el mismo criterio de los Arts. 51, 76 y 91. Los otros 174 enuncian
principios, objetivos o deberes generales, o remiten a la ley. Las lecturas nuevas son I-260 a I-263,
decididas el mismo día a pedido del titular, junto con I-422 a I-425 e I-735 a I-740.

**Reclasificados de sin regla a formalizado (16), 29-XII-2026:** 1, 2, 12, 15, 50, 72, 73, 74, 85, 98, 158, 211, 317, 360, 384 y 386. Vienen de la
rama de revisión del 22-XII-2026, que se fusionó ese día.

**Interpretaciones abiertas nuevas:** I-25 a I-47, abiertas en ese
momento y decididas después (`docs/interpretaciones.md`). Cubren los Arts. 122, 133, 222, 224, 145, 146,
149, 136, 139, 434, 151, 152, 153, 160, 188, 180, 185, 207, 209, 231, 255, 203,
296, 356 y 68.

Al vaciar la lista de pendientes se agregaron I-48 a I-57 (Arts. 369, 371,
372, 373, 318, 411, 398, 35, 47, 101, 108 y 327), decididas después.

El 10 de diciembre de 2026 se decidieron las I-03 a I-60 a pedido del titular.
Tres decisiones cambiaron el modelo: el límite de reelección alcanza a la
Vicepresidencia (I-30), la vía disciplinaria no desplaza a la penal (I-36) y
la remisión al pleno se cuenta por sentencias (I-38).

**Corrección del divisor de artículos.** `comparar_citas.py` partía el texto
vigente de la Constitución aceptando cualquier "Art. N.-" dentro de un salto de
cinco. Las notas de jurisprudencia de Lexis ("Art. 148", "Art. 315") adelantaban
el conteo y absorbían los Arts. 147 y 314. Ahora la Constitución se parte en
secuencia estricta (N = anterior + 1), y los 444 artículos aparecen. Las 286
citas siguen en su artículo; cinco atribuciones se afinaron (por ejemplo, la cita
de 194 ya no se atribuye también a 183, 192, 196, 220 y 433). El Código del
Trabajo conserva la tolerancia de cinco.
