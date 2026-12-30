module
public import LBatch00
public import LBatch01
public import LBatch02
public import LBatch03
public import LBatch04
public import LBatch05
public import LBatch06
public import LBatch07
public import LBatch08
public import LBatch09
public import LBatch10
public import LBatch11
public import LBatch12
public import LBatch13
public import LBatch14
public import LBatch15
public import LBatch16
public import LBatch17
public import LBatch18
public import LBatch19
public import LBatch20
public import LBatch21
public import LBatch22
public import LBatch23
public import LBatch24
public import LBatch25
public import LBatch26
public import LBatch27
public import LBatch28
public import LBatch29
public import LBatch30
public import LBatch31
public import LBatch32
public import LBatch33
public import LBatch34
public import LBatch35
public import Metrics
public import Geometry1664

namespace CertificatCommun.Entier.G1664
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

def Tested (c : ZV 24) : Prop :=
  ∃ B : ZM 24, ∀ i, rowOK E T c (B i) i = true
private structure TestedList (l : List (ZV 24)) : Prop where
  valid : ∀ c ∈ l, Tested c
private theorem firstK : TestedList [] := ⟨by simp⟩
private theorem moreK {x : ZV 24} {xs : List (ZV 24)}
    (hx : Tested x) (t : TestedList xs) : TestedList (x :: xs) :=
  ⟨List.forall_mem_cons.mpr ⟨hx, t.valid⟩⟩
private theorem appendChecks {xs ys : List (ZV 24)}
    (hx : TestedList xs) (hy : TestedList ys) : TestedList (xs ++ ys) := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact hx.valid c h
  · exact hy.valid c h
private theorem piece0 : TestedList [c000, c001, c002, c003, c004, c005, c006, c007, c008, c009, c010, c011, c012, c013, c014, c015, c016, c017, c018, c019] :=
  (moreK cert000 (moreK cert001 (moreK cert002 (moreK cert003 (moreK cert004 (moreK cert005 (moreK cert006 (moreK cert007 (moreK cert008 (moreK cert009 (moreK cert010 (moreK cert011 (moreK cert012 (moreK cert013 (moreK cert014 (moreK cert015 (moreK cert016 (moreK cert017 (moreK cert018 (moreK cert019 firstK))))))))))))))))))))
private theorem piece1 : TestedList [c020, c021, c022, c023, c024, c025, c026, c027, c028, c029, c030, c031, c032, c033, c034, c035, c036, c037, c038, c039] :=
  (moreK cert020 (moreK cert021 (moreK cert022 (moreK cert023 (moreK cert024 (moreK cert025 (moreK cert026 (moreK cert027 (moreK cert028 (moreK cert029 (moreK cert030 (moreK cert031 (moreK cert032 (moreK cert033 (moreK cert034 (moreK cert035 (moreK cert036 (moreK cert037 (moreK cert038 (moreK cert039 firstK))))))))))))))))))))
private theorem piece2 : TestedList [c040, c041, c042, c043, c044, c045, c046, c047, c048, c049, c050, c051, c052, c053, c054, c055, c056, c057, c058, c059] :=
  (moreK cert040 (moreK cert041 (moreK cert042 (moreK cert043 (moreK cert044 (moreK cert045 (moreK cert046 (moreK cert047 (moreK cert048 (moreK cert049 (moreK cert050 (moreK cert051 (moreK cert052 (moreK cert053 (moreK cert054 (moreK cert055 (moreK cert056 (moreK cert057 (moreK cert058 (moreK cert059 firstK))))))))))))))))))))
private theorem piece3 : TestedList [c060, c061, c062, c063, c064, c065, c066, c067, c068, c069, c070, c071, c072, c073, c074, c075, c076, c077, c078, c079] :=
  (moreK cert060 (moreK cert061 (moreK cert062 (moreK cert063 (moreK cert064 (moreK cert065 (moreK cert066 (moreK cert067 (moreK cert068 (moreK cert069 (moreK cert070 (moreK cert071 (moreK cert072 (moreK cert073 (moreK cert074 (moreK cert075 (moreK cert076 (moreK cert077 (moreK cert078 (moreK cert079 firstK))))))))))))))))))))
private theorem piece4 : TestedList [c080, c081, c082, c083, c084, c085, c086, c087, c088, c089, c090, c091, c092, c093, c094, c095, c096, c097, c098, c099] :=
  (moreK cert080 (moreK cert081 (moreK cert082 (moreK cert083 (moreK cert084 (moreK cert085 (moreK cert086 (moreK cert087 (moreK cert088 (moreK cert089 (moreK cert090 (moreK cert091 (moreK cert092 (moreK cert093 (moreK cert094 (moreK cert095 (moreK cert096 (moreK cert097 (moreK cert098 (moreK cert099 firstK))))))))))))))))))))
private theorem piece5 : TestedList [c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119] :=
  (moreK cert100 (moreK cert101 (moreK cert102 (moreK cert103 (moreK cert104 (moreK cert105 (moreK cert106 (moreK cert107 (moreK cert108 (moreK cert109 (moreK cert110 (moreK cert111 (moreK cert112 (moreK cert113 (moreK cert114 (moreK cert115 (moreK cert116 (moreK cert117 (moreK cert118 (moreK cert119 firstK))))))))))))))))))))
private theorem piece6 : TestedList [c120, c121, c122, c123, c124, c125, c126, c127, c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139] :=
  (moreK cert120 (moreK cert121 (moreK cert122 (moreK cert123 (moreK cert124 (moreK cert125 (moreK cert126 (moreK cert127 (moreK cert128 (moreK cert129 (moreK cert130 (moreK cert131 (moreK cert132 (moreK cert133 (moreK cert134 (moreK cert135 (moreK cert136 (moreK cert137 (moreK cert138 (moreK cert139 firstK))))))))))))))))))))
private theorem piece7 : TestedList [c140, c141, c142, c143, c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159] :=
  (moreK cert140 (moreK cert141 (moreK cert142 (moreK cert143 (moreK cert144 (moreK cert145 (moreK cert146 (moreK cert147 (moreK cert148 (moreK cert149 (moreK cert150 (moreK cert151 (moreK cert152 (moreK cert153 (moreK cert154 (moreK cert155 (moreK cert156 (moreK cert157 (moreK cert158 (moreK cert159 firstK))))))))))))))))))))
private theorem piece8 : TestedList [c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179] :=
  (moreK cert160 (moreK cert161 (moreK cert162 (moreK cert163 (moreK cert164 (moreK cert165 (moreK cert166 (moreK cert167 (moreK cert168 (moreK cert169 (moreK cert170 (moreK cert171 (moreK cert172 (moreK cert173 (moreK cert174 (moreK cert175 (moreK cert176 (moreK cert177 (moreK cert178 (moreK cert179 firstK))))))))))))))))))))
private theorem piece9 : TestedList [c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191, c192, c193, c194, c195, c196, c197, c198, c199] :=
  (moreK cert180 (moreK cert181 (moreK cert182 (moreK cert183 (moreK cert184 (moreK cert185 (moreK cert186 (moreK cert187 (moreK cert188 (moreK cert189 (moreK cert190 (moreK cert191 (moreK cert192 (moreK cert193 (moreK cert194 (moreK cert195 (moreK cert196 (moreK cert197 (moreK cert198 (moreK cert199 firstK))))))))))))))))))))
private theorem piece10 : TestedList [c200, c201, c202, c203, c204, c205, c206, c207, c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219] :=
  (moreK cert200 (moreK cert201 (moreK cert202 (moreK cert203 (moreK cert204 (moreK cert205 (moreK cert206 (moreK cert207 (moreK cert208 (moreK cert209 (moreK cert210 (moreK cert211 (moreK cert212 (moreK cert213 (moreK cert214 (moreK cert215 (moreK cert216 (moreK cert217 (moreK cert218 (moreK cert219 firstK))))))))))))))))))))
private theorem piece11 : TestedList [c220, c221, c222, c223, c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239] :=
  (moreK cert220 (moreK cert221 (moreK cert222 (moreK cert223 (moreK cert224 (moreK cert225 (moreK cert226 (moreK cert227 (moreK cert228 (moreK cert229 (moreK cert230 (moreK cert231 (moreK cert232 (moreK cert233 (moreK cert234 (moreK cert235 (moreK cert236 (moreK cert237 (moreK cert238 (moreK cert239 firstK))))))))))))))))))))
private theorem piece12 : TestedList [c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255, c256, c257, c258, c259] :=
  (moreK cert240 (moreK cert241 (moreK cert242 (moreK cert243 (moreK cert244 (moreK cert245 (moreK cert246 (moreK cert247 (moreK cert248 (moreK cert249 (moreK cert250 (moreK cert251 (moreK cert252 (moreK cert253 (moreK cert254 (moreK cert255 (moreK cert256 (moreK cert257 (moreK cert258 (moreK cert259 firstK))))))))))))))))))))
private theorem piece13 : TestedList [c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271, c272, c273, c274, c275, c276, c277, c278, c279] :=
  (moreK cert260 (moreK cert261 (moreK cert262 (moreK cert263 (moreK cert264 (moreK cert265 (moreK cert266 (moreK cert267 (moreK cert268 (moreK cert269 (moreK cert270 (moreK cert271 (moreK cert272 (moreK cert273 (moreK cert274 (moreK cert275 (moreK cert276 (moreK cert277 (moreK cert278 (moreK cert279 firstK))))))))))))))))))))
private theorem piece14 : TestedList [c280, c281, c282, c283, c284, c285, c286, c287, c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299] :=
  (moreK cert280 (moreK cert281 (moreK cert282 (moreK cert283 (moreK cert284 (moreK cert285 (moreK cert286 (moreK cert287 (moreK cert288 (moreK cert289 (moreK cert290 (moreK cert291 (moreK cert292 (moreK cert293 (moreK cert294 (moreK cert295 (moreK cert296 (moreK cert297 (moreK cert298 (moreK cert299 firstK))))))))))))))))))))
private theorem piece15 : TestedList [c300, c301, c302, c303, c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319] :=
  (moreK cert300 (moreK cert301 (moreK cert302 (moreK cert303 (moreK cert304 (moreK cert305 (moreK cert306 (moreK cert307 (moreK cert308 (moreK cert309 (moreK cert310 (moreK cert311 (moreK cert312 (moreK cert313 (moreK cert314 (moreK cert315 (moreK cert316 (moreK cert317 (moreK cert318 (moreK cert319 firstK))))))))))))))))))))
private theorem piece16 : TestedList [c320, c321, c322, c323, c324, c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335, c336, c337, c338, c339] :=
  (moreK cert320 (moreK cert321 (moreK cert322 (moreK cert323 (moreK cert324 (moreK cert325 (moreK cert326 (moreK cert327 (moreK cert328 (moreK cert329 (moreK cert330 (moreK cert331 (moreK cert332 (moreK cert333 (moreK cert334 (moreK cert335 (moreK cert336 (moreK cert337 (moreK cert338 (moreK cert339 firstK))))))))))))))))))))
private theorem piece17 : TestedList [c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351, c352, c353, c354, c355, c356, c357, c358, c359] :=
  (moreK cert340 (moreK cert341 (moreK cert342 (moreK cert343 (moreK cert344 (moreK cert345 (moreK cert346 (moreK cert347 (moreK cert348 (moreK cert349 (moreK cert350 (moreK cert351 (moreK cert352 (moreK cert353 (moreK cert354 (moreK cert355 (moreK cert356 (moreK cert357 (moreK cert358 (moreK cert359 firstK))))))))))))))))))))
private theorem piece18 : TestedList [c360, c361, c362, c363, c364, c365, c366, c367, c368, c369, c370, c371, c372, c373, c374, c375, c376, c377, c378, c379] :=
  (moreK cert360 (moreK cert361 (moreK cert362 (moreK cert363 (moreK cert364 (moreK cert365 (moreK cert366 (moreK cert367 (moreK cert368 (moreK cert369 (moreK cert370 (moreK cert371 (moreK cert372 (moreK cert373 (moreK cert374 (moreK cert375 (moreK cert376 (moreK cert377 (moreK cert378 (moreK cert379 firstK))))))))))))))))))))
private theorem piece19 : TestedList [c380, c381, c382, c383, c384, c385, c386, c387, c388, c389, c390, c391, c392, c393, c394, c395, c396, c397, c398, c399] :=
  (moreK cert380 (moreK cert381 (moreK cert382 (moreK cert383 (moreK cert384 (moreK cert385 (moreK cert386 (moreK cert387 (moreK cert388 (moreK cert389 (moreK cert390 (moreK cert391 (moreK cert392 (moreK cert393 (moreK cert394 (moreK cert395 (moreK cert396 (moreK cert397 (moreK cert398 (moreK cert399 firstK))))))))))))))))))))
private theorem piece20 : TestedList [c400, c401, c402, c403, c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415, c416, c417, c418, c419] :=
  (moreK cert400 (moreK cert401 (moreK cert402 (moreK cert403 (moreK cert404 (moreK cert405 (moreK cert406 (moreK cert407 (moreK cert408 (moreK cert409 (moreK cert410 (moreK cert411 (moreK cert412 (moreK cert413 (moreK cert414 (moreK cert415 (moreK cert416 (moreK cert417 (moreK cert418 (moreK cert419 firstK))))))))))))))))))))
private theorem piece21 : TestedList [c420, c421, c422, c423, c424, c425, c426, c427, c428, c429, c430, c431, c432, c433, c434, c435, c436, c437, c438, c439] :=
  (moreK cert420 (moreK cert421 (moreK cert422 (moreK cert423 (moreK cert424 (moreK cert425 (moreK cert426 (moreK cert427 (moreK cert428 (moreK cert429 (moreK cert430 (moreK cert431 (moreK cert432 (moreK cert433 (moreK cert434 (moreK cert435 (moreK cert436 (moreK cert437 (moreK cert438 (moreK cert439 firstK))))))))))))))))))))
private theorem piece22 : TestedList [c440, c441, c442, c443, c444, c445, c446, c447, c448, c449, c450, c451, c452, c453, c454, c455, c456, c457, c458, c459] :=
  (moreK cert440 (moreK cert441 (moreK cert442 (moreK cert443 (moreK cert444 (moreK cert445 (moreK cert446 (moreK cert447 (moreK cert448 (moreK cert449 (moreK cert450 (moreK cert451 (moreK cert452 (moreK cert453 (moreK cert454 (moreK cert455 (moreK cert456 (moreK cert457 (moreK cert458 (moreK cert459 firstK))))))))))))))))))))
private theorem piece23 : TestedList [c460, c461, c462, c463, c464, c465, c466, c467, c468, c469, c470, c471, c472, c473, c474, c475, c476, c477, c478, c479] :=
  (moreK cert460 (moreK cert461 (moreK cert462 (moreK cert463 (moreK cert464 (moreK cert465 (moreK cert466 (moreK cert467 (moreK cert468 (moreK cert469 (moreK cert470 (moreK cert471 (moreK cert472 (moreK cert473 (moreK cert474 (moreK cert475 (moreK cert476 (moreK cert477 (moreK cert478 (moreK cert479 firstK))))))))))))))))))))
private theorem piece24 : TestedList [c480, c481, c482, c483, c484, c485, c486, c487, c488, c489, c490, c491, c492, c493, c494, c495, c496, c497, c498, c499] :=
  (moreK cert480 (moreK cert481 (moreK cert482 (moreK cert483 (moreK cert484 (moreK cert485 (moreK cert486 (moreK cert487 (moreK cert488 (moreK cert489 (moreK cert490 (moreK cert491 (moreK cert492 (moreK cert493 (moreK cert494 (moreK cert495 (moreK cert496 (moreK cert497 (moreK cert498 (moreK cert499 firstK))))))))))))))))))))
private theorem piece25 : TestedList [c500, c501, c502, c503, c504, c505, c506, c507, c508, c509, c510, c511, c512, c513, c514, c515, c516, c517, c518, c519] :=
  (moreK cert500 (moreK cert501 (moreK cert502 (moreK cert503 (moreK cert504 (moreK cert505 (moreK cert506 (moreK cert507 (moreK cert508 (moreK cert509 (moreK cert510 (moreK cert511 (moreK cert512 (moreK cert513 (moreK cert514 (moreK cert515 (moreK cert516 (moreK cert517 (moreK cert518 (moreK cert519 firstK))))))))))))))))))))
private theorem piece26 : TestedList [c520, c521, c522, c523, c524, c525, c526, c527, c528, c529, c530, c531, c532, c533, c534, c535, c536, c537, c538, c539] :=
  (moreK cert520 (moreK cert521 (moreK cert522 (moreK cert523 (moreK cert524 (moreK cert525 (moreK cert526 (moreK cert527 (moreK cert528 (moreK cert529 (moreK cert530 (moreK cert531 (moreK cert532 (moreK cert533 (moreK cert534 (moreK cert535 (moreK cert536 (moreK cert537 (moreK cert538 (moreK cert539 firstK))))))))))))))))))))
private theorem piece27 : TestedList [c540, c541, c542, c543, c544, c545, c546, c547, c548, c549, c550, c551, c552, c553, c554, c555, c556, c557, c558, c559] :=
  (moreK cert540 (moreK cert541 (moreK cert542 (moreK cert543 (moreK cert544 (moreK cert545 (moreK cert546 (moreK cert547 (moreK cert548 (moreK cert549 (moreK cert550 (moreK cert551 (moreK cert552 (moreK cert553 (moreK cert554 (moreK cert555 (moreK cert556 (moreK cert557 (moreK cert558 (moreK cert559 firstK))))))))))))))))))))
private theorem piece28 : TestedList [c560, c561, c562, c563, c564, c565, c566, c567, c568, c569, c570, c571, c572, c573, c574, c575, c576, c577, c578, c579] :=
  (moreK cert560 (moreK cert561 (moreK cert562 (moreK cert563 (moreK cert564 (moreK cert565 (moreK cert566 (moreK cert567 (moreK cert568 (moreK cert569 (moreK cert570 (moreK cert571 (moreK cert572 (moreK cert573 (moreK cert574 (moreK cert575 (moreK cert576 (moreK cert577 (moreK cert578 (moreK cert579 firstK))))))))))))))))))))
private theorem piece29 : TestedList [c580, c581, c582, c583, c584, c585, c586, c587, c588, c589, c590, c591, c592, c593, c594, c595, c596, c597, c598, c599] :=
  (moreK cert580 (moreK cert581 (moreK cert582 (moreK cert583 (moreK cert584 (moreK cert585 (moreK cert586 (moreK cert587 (moreK cert588 (moreK cert589 (moreK cert590 (moreK cert591 (moreK cert592 (moreK cert593 (moreK cert594 (moreK cert595 (moreK cert596 (moreK cert597 (moreK cert598 (moreK cert599 firstK))))))))))))))))))))
private theorem piece30 : TestedList [c600, c601, c602, c603, c604, c605, c606, c607, c608, c609, c610, c611, c612, c613, c614, c615, c616, c617, c618, c619] :=
  (moreK cert600 (moreK cert601 (moreK cert602 (moreK cert603 (moreK cert604 (moreK cert605 (moreK cert606 (moreK cert607 (moreK cert608 (moreK cert609 (moreK cert610 (moreK cert611 (moreK cert612 (moreK cert613 (moreK cert614 (moreK cert615 (moreK cert616 (moreK cert617 (moreK cert618 (moreK cert619 firstK))))))))))))))))))))
private theorem piece31 : TestedList [c620, c621, c622, c623, c624, c625, c626, c627, c628, c629, c630, c631, c632, c633, c634, c635, c636, c637, c638, c639] :=
  (moreK cert620 (moreK cert621 (moreK cert622 (moreK cert623 (moreK cert624 (moreK cert625 (moreK cert626 (moreK cert627 (moreK cert628 (moreK cert629 (moreK cert630 (moreK cert631 (moreK cert632 (moreK cert633 (moreK cert634 (moreK cert635 (moreK cert636 (moreK cert637 (moreK cert638 (moreK cert639 firstK))))))))))))))))))))
private theorem piece32 : TestedList [c640, c641, c642, c643, c644, c645, c646, c647, c648, c649, c650, c651, c652, c653, c654, c655, c656, c657, c658, c659] :=
  (moreK cert640 (moreK cert641 (moreK cert642 (moreK cert643 (moreK cert644 (moreK cert645 (moreK cert646 (moreK cert647 (moreK cert648 (moreK cert649 (moreK cert650 (moreK cert651 (moreK cert652 (moreK cert653 (moreK cert654 (moreK cert655 (moreK cert656 (moreK cert657 (moreK cert658 (moreK cert659 firstK))))))))))))))))))))
private theorem piece33 : TestedList [c660, c661, c662, c663, c664, c665, c666, c667, c668, c669, c670, c671, c672, c673, c674, c675, c676, c677, c678, c679] :=
  (moreK cert660 (moreK cert661 (moreK cert662 (moreK cert663 (moreK cert664 (moreK cert665 (moreK cert666 (moreK cert667 (moreK cert668 (moreK cert669 (moreK cert670 (moreK cert671 (moreK cert672 (moreK cert673 (moreK cert674 (moreK cert675 (moreK cert676 (moreK cert677 (moreK cert678 (moreK cert679 firstK))))))))))))))))))))
private theorem piece34 : TestedList [c680, c681, c682, c683, c684, c685, c686, c687, c688, c689, c690, c691, c692, c693, c694, c695, c696, c697, c698, c699] :=
  (moreK cert680 (moreK cert681 (moreK cert682 (moreK cert683 (moreK cert684 (moreK cert685 (moreK cert686 (moreK cert687 (moreK cert688 (moreK cert689 (moreK cert690 (moreK cert691 (moreK cert692 (moreK cert693 (moreK cert694 (moreK cert695 (moreK cert696 (moreK cert697 (moreK cert698 (moreK cert699 firstK))))))))))))))))))))
private theorem piece35 : TestedList [c700, c701, c702, c703, c704, c705, c706, c707, c708, c709, c710, c711, c712, c713, c714, c715, c716, c717, c718, c719] :=
  (moreK cert700 (moreK cert701 (moreK cert702 (moreK cert703 (moreK cert704 (moreK cert705 (moreK cert706 (moreK cert707 (moreK cert708 (moreK cert709 (moreK cert710 (moreK cert711 (moreK cert712 (moreK cert713 (moreK cert714 (moreK cert715 (moreK cert716 (moreK cert717 (moreK cert718 (moreK cert719 firstK))))))))))))))))))))
private def allL : List (ZV 24) := [c000, c001, c002, c003, c004, c005, c006, c007, c008, c009, c010, c011, c012, c013, c014, c015, c016, c017, c018, c019, c020, c021, c022, c023, c024, c025, c026, c027, c028, c029, c030, c031, c032, c033, c034, c035, c036, c037, c038, c039, c040, c041, c042, c043, c044, c045, c046, c047, c048, c049, c050, c051, c052, c053, c054, c055, c056, c057, c058, c059, c060, c061, c062, c063, c064, c065, c066, c067, c068, c069, c070, c071, c072, c073, c074, c075, c076, c077, c078, c079, c080, c081, c082, c083, c084, c085, c086, c087, c088, c089, c090, c091, c092, c093, c094, c095, c096, c097, c098, c099, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127, c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159, c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191, c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207, c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223, c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239, c240, c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255, c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271, c272, c273, c274, c275, c276, c277, c278, c279, c280, c281, c282, c283, c284, c285, c286, c287, c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303, c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319, c320, c321, c322, c323, c324, c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335, c336, c337, c338, c339, c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351, c352, c353, c354, c355, c356, c357, c358, c359, c360, c361, c362, c363, c364, c365, c366, c367, c368, c369, c370, c371, c372, c373, c374, c375, c376, c377, c378, c379, c380, c381, c382, c383, c384, c385, c386, c387, c388, c389, c390, c391, c392, c393, c394, c395, c396, c397, c398, c399, c400, c401, c402, c403, c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415, c416, c417, c418, c419, c420, c421, c422, c423, c424, c425, c426, c427, c428, c429, c430, c431, c432, c433, c434, c435, c436, c437, c438, c439, c440, c441, c442, c443, c444, c445, c446, c447, c448, c449, c450, c451, c452, c453, c454, c455, c456, c457, c458, c459, c460, c461, c462, c463, c464, c465, c466, c467, c468, c469, c470, c471, c472, c473, c474, c475, c476, c477, c478, c479, c480, c481, c482, c483, c484, c485, c486, c487, c488, c489, c490, c491, c492, c493, c494, c495, c496, c497, c498, c499, c500, c501, c502, c503, c504, c505, c506, c507, c508, c509, c510, c511, c512, c513, c514, c515, c516, c517, c518, c519, c520, c521, c522, c523, c524, c525, c526, c527, c528, c529, c530, c531, c532, c533, c534, c535, c536, c537, c538, c539, c540, c541, c542, c543, c544, c545, c546, c547, c548, c549, c550, c551, c552, c553, c554, c555, c556, c557, c558, c559, c560, c561, c562, c563, c564, c565, c566, c567, c568, c569, c570, c571, c572, c573, c574, c575, c576, c577, c578, c579, c580, c581, c582, c583, c584, c585, c586, c587, c588, c589, c590, c591, c592, c593, c594, c595, c596, c597, c598, c599, c600, c601, c602, c603, c604, c605, c606, c607, c608, c609, c610, c611, c612, c613, c614, c615, c616, c617, c618, c619, c620, c621, c622, c623, c624, c625, c626, c627, c628, c629, c630, c631, c632, c633, c634, c635, c636, c637, c638, c639, c640, c641, c642, c643, c644, c645, c646, c647, c648, c649, c650, c651, c652, c653, c654, c655, c656, c657, c658, c659, c660, c661, c662, c663, c664, c665, c666, c667, c668, c669, c670, c671, c672, c673, c674, c675, c676, c677, c678, c679, c680, c681, c682, c683, c684, c685, c686, c687, c688, c689, c690, c691, c692, c693, c694, c695, c696, c697, c698, c699, c700, c701, c702, c703, c704, c705, c706, c707, c708, c709, c710, c711, c712, c713, c714, c715, c716, c717, c718, c719]
private theorem checkedL : TestedList allL :=
  (appendChecks (appendChecks (appendChecks (appendChecks (appendChecks piece0 piece1) (appendChecks piece2 piece3)) (appendChecks (appendChecks piece4 piece5) (appendChecks piece6 (appendChecks piece7 piece8)))) (appendChecks (appendChecks (appendChecks piece9 piece10) (appendChecks piece11 piece12)) (appendChecks (appendChecks piece13 piece14) (appendChecks piece15 (appendChecks piece16 piece17))))) (appendChecks (appendChecks (appendChecks (appendChecks piece18 piece19) (appendChecks piece20 piece21)) (appendChecks (appendChecks piece22 piece23) (appendChecks piece24 (appendChecks piece25 piece26)))) (appendChecks (appendChecks (appendChecks piece27 piece28) (appendChecks piece29 piece30)) (appendChecks (appendChecks piece31 piece32) (appendChecks piece33 (appendChecks piece34 piece35))))))

theorem allRowsK : ∀ a, Tested (X a) := by
  intro a
  apply checkedL.valid
  have ha : a.val < allL.length := a.isLt
  change allL.getD a.val c000 ∈ allL
  rw [← List.getElem_eq_getD (h := ha)]
  exact List.getElem_mem ha
theorem lower_from_rows (C : Centres)
    (h1 : spaced C 20 20 = true) (h2 : geometry C = true)
    (h3 : ∀ a, Tested (C a)) :
    realised u v s 720 := by
  have H (i : Fin 720) : 10^160 < C i 5 ∧ ∀ b : Bool, good (reflected σ C (b,i)) :=
    of_decide_eq_true (every_eq _ h2 i)
  have sep := sepTwo C σ 20 20 5 (by decide +kernel) h1 (fun i => (H i).1)
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice h3
  apply placements V u v E s (reflected σ C) 5 6 4 14 13
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun i => ⟨((H i.2).2 i.1).1, ((H i.2).2 i.1).2.1⟩
  · exact fun i => ((H i.2).2 i.1).2.2
  · exact twice_roots E T C B σ reflection sep hB


/-- For the fixed squared lengths of graph 4894450217603, there are
at least 1440 regular injective placements up to direct Euclidean motions. -/
public theorem G1664_at_least_1440 : AtLeast u v metric 1440 :=
  physical_bound (lower_from_rows X lineK shapeK allRowsK)
end CertificatCommun.Entier.G1664
