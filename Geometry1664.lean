module
public import Lcenters


namespace CertificatCommun.Entier.G1664
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

-- Read the same constants as X as a list, so each kernel pass is linear.
private def centresK : List (ZV 24) := [c000, c001, c002, c003, c004, c005, c006, c007,
    c008, c009, c010, c011, c012, c013, c014, c015,
    c016, c017, c018, c019, c020, c021, c022, c023,
    c024, c025, c026, c027, c028, c029, c030, c031,
    c032, c033, c034, c035, c036, c037, c038, c039,
    c040, c041, c042, c043, c044, c045, c046, c047,
    c048, c049, c050, c051, c052, c053, c054, c055,
    c056, c057, c058, c059, c060, c061, c062, c063,
    c064, c065, c066, c067, c068, c069, c070, c071,
    c072, c073, c074, c075, c076, c077, c078, c079,
    c080, c081, c082, c083, c084, c085, c086, c087,
    c088, c089, c090, c091, c092, c093, c094, c095,
    c096, c097, c098, c099, c100, c101, c102, c103,
    c104, c105, c106, c107, c108, c109, c110, c111,
    c112, c113, c114, c115, c116, c117, c118, c119,
    c120, c121, c122, c123, c124, c125, c126, c127,
    c128, c129, c130, c131, c132, c133, c134, c135,
    c136, c137, c138, c139, c140, c141, c142, c143,
    c144, c145, c146, c147, c148, c149, c150, c151,
    c152, c153, c154, c155, c156, c157, c158, c159,
    c160, c161, c162, c163, c164, c165, c166, c167,
    c168, c169, c170, c171, c172, c173, c174, c175,
    c176, c177, c178, c179, c180, c181, c182, c183,
    c184, c185, c186, c187, c188, c189, c190, c191,
    c192, c193, c194, c195, c196, c197, c198, c199,
    c200, c201, c202, c203, c204, c205, c206, c207,
    c208, c209, c210, c211, c212, c213, c214, c215,
    c216, c217, c218, c219, c220, c221, c222, c223,
    c224, c225, c226, c227, c228, c229, c230, c231,
    c232, c233, c234, c235, c236, c237, c238, c239,
    c240, c241, c242, c243, c244, c245, c246, c247,
    c248, c249, c250, c251, c252, c253, c254, c255,
    c256, c257, c258, c259, c260, c261, c262, c263,
    c264, c265, c266, c267, c268, c269, c270, c271,
    c272, c273, c274, c275, c276, c277, c278, c279,
    c280, c281, c282, c283, c284, c285, c286, c287,
    c288, c289, c290, c291, c292, c293, c294, c295,
    c296, c297, c298, c299, c300, c301, c302, c303,
    c304, c305, c306, c307, c308, c309, c310, c311,
    c312, c313, c314, c315, c316, c317, c318, c319,
    c320, c321, c322, c323, c324, c325, c326, c327,
    c328, c329, c330, c331, c332, c333, c334, c335,
    c336, c337, c338, c339, c340, c341, c342, c343,
    c344, c345, c346, c347, c348, c349, c350, c351,
    c352, c353, c354, c355, c356, c357, c358, c359,
    c360, c361, c362, c363, c364, c365, c366, c367,
    c368, c369, c370, c371, c372, c373, c374, c375,
    c376, c377, c378, c379, c380, c381, c382, c383,
    c384, c385, c386, c387, c388, c389, c390, c391,
    c392, c393, c394, c395, c396, c397, c398, c399,
    c400, c401, c402, c403, c404, c405, c406, c407,
    c408, c409, c410, c411, c412, c413, c414, c415,
    c416, c417, c418, c419, c420, c421, c422, c423,
    c424, c425, c426, c427, c428, c429, c430, c431,
    c432, c433, c434, c435, c436, c437, c438, c439,
    c440, c441, c442, c443, c444, c445, c446, c447,
    c448, c449, c450, c451, c452, c453, c454, c455,
    c456, c457, c458, c459, c460, c461, c462, c463,
    c464, c465, c466, c467, c468, c469, c470, c471,
    c472, c473, c474, c475, c476, c477, c478, c479,
    c480, c481, c482, c483, c484, c485, c486, c487,
    c488, c489, c490, c491, c492, c493, c494, c495,
    c496, c497, c498, c499, c500, c501, c502, c503,
    c504, c505, c506, c507, c508, c509, c510, c511,
    c512, c513, c514, c515, c516, c517, c518, c519,
    c520, c521, c522, c523, c524, c525, c526, c527,
    c528, c529, c530, c531, c532, c533, c534, c535,
    c536, c537, c538, c539, c540, c541, c542, c543,
    c544, c545, c546, c547, c548, c549, c550, c551,
    c552, c553, c554, c555, c556, c557, c558, c559,
    c560, c561, c562, c563, c564, c565, c566, c567,
    c568, c569, c570, c571, c572, c573, c574, c575,
    c576, c577, c578, c579, c580, c581, c582, c583,
    c584, c585, c586, c587, c588, c589, c590, c591,
    c592, c593, c594, c595, c596, c597, c598, c599,
    c600, c601, c602, c603, c604, c605, c606, c607,
    c608, c609, c610, c611, c612, c613, c614, c615,
    c616, c617, c618, c619, c620, c621, c622, c623,
    c624, c625, c626, c627, c628, c629, c630, c631,
    c632, c633, c634, c635, c636, c637, c638, c639,
    c640, c641, c642, c643, c644, c645, c646, c647,
    c648, c649, c650, c651, c652, c653, c654, c655,
    c656, c657, c658, c659, c660, c661, c662, c663,
    c664, c665, c666, c667, c668, c669, c670, c671,
    c672, c673, c674, c675, c676, c677, c678, c679,
    c680, c681, c682, c683, c684, c685, c686, c687,
    c688, c689, c690, c691, c692, c693, c694, c695,
    c696, c697, c698, c699, c700, c701, c702, c703,
    c704, c705, c706, c707, c708, c709, c710, c711,
    c712, c713, c714, c715, c716, c717, c718, c719]

private theorem finishEvery {m : ℕ} (p : Fin m → Bool) (h : ∀ i, p i = true) :
    every p = true := List.all_eq_true.mpr (fun i _ => h i)

private def separatedK (a b : ZV 24) : Bool :=
  decide (a 20 + a 20 + 4 * 10^160 < b 20 + b 20)

private def chainK : List (ZV 24) → Bool
  | [] | [_] => true
  | a :: b :: t => separatedK a b && chainK (b :: t)

private theorem chainK_sound (l : List (ZV 24)) (h : chainK l = true)
    (n : ℕ) (hn : n + 1 < l.length) :
    separatedK (l.getD n c000) (l.getD (n + 1) c000) = true := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a t ih =>
    cases t with
    | nil => simp at hn
    | cons b t =>
      rw [chainK, Bool.and_eq_true] at h
      cases n with
      | zero => simpa only [List.getD_cons_zero, List.getD_cons_succ] using h.1
      | succ n =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih h.2 n (Nat.lt_of_succ_lt_succ hn)

private theorem allLinesK : chainK centresK = true := by decide +kernel

/-- Adjacent keys separate the 720 boxes before reflection. -/
public theorem lineK : spaced X 20 20 = true := by
  unfold spaced
  apply finishEvery
  intro i
  apply decide_eq_true
  have h : X i.castSucc 20 + X i.castSucc 20 + 4 * 10^160 <
           X i.succ 20 + X i.succ 20 :=
    of_decide_eq_true (chainK_sound centresK allLinesK i.val
      (show i.val + 1 < 720 from Nat.succ_lt_succ i.isLt))
  unfold key
  rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  omega

-- Reflection leaves the first coordinate of each vertex unchanged.
private theorem xUnchanged (C : ZV 24) (a : Fin 10) :
    iz (V a 0) (flip σ C) = iz (V a 0) C := by
  have hx : ∀ (i : Fin 10) j, V i 0 = some j → σ j = false := by decide +kernel
  cases h : V a 0 with
  | none => rfl
  | some j => simp [iz, flip, change, hx a j h]

private def shapeTestK (C : ZV 24) : Bool := decide (
  10^160 < C 5 ∧ 10^160 < C 14 ∧ 10^160 < C 13 ∧
  ∀ (a b : Fin 10), a < b → 2 * 10^160 < |iz (V a 0) C - iz (V b 0) C|)

private theorem shapeTestK_sound (C : ZV 24) (h : shapeTestK C = true) :
    10^160 < C 5 ∧ good C ∧ good (flip σ C) := by
  unfold shapeTestK at h
  obtain ⟨h5, h14, h13, hgap⟩ := of_decide_eq_true h
  have hn (a b : Fin 10) (hne : a ≠ b) :
      2 * 10^160 < |iz (V a 0) C - iz (V b 0) C| := by
    rcases lt_or_gt_of_ne hne with e|e
    · exact hgap a b e
    · rw [abs_sub_comm]
      exact hgap b a e
  refine ⟨h5, ⟨h14, h13, fun a b e => ⟨0, hn a b e⟩⟩, h14, h13, ?_⟩
  intro a b e
  exact ⟨0, by rw [xUnchanged, xUnchanged]; exact hn a b e⟩

-- Separate kernel reductions bound the memory used by definitional equality.
private structure GoodBlock (u : List (ZV 24)) : Prop where
  valid : u.all shapeTestK = true

private theorem joinShapes {u v : List (ZV 24)}
    (hu : GoodBlock u) (hv : GoodBlock v) : GoodBlock (u ++ v) := by
  constructor
  rw [List.all_append, hu.valid, hv.valid]
  rfl

private theorem block00 : GoodBlock
    [c000, c001, c002, c003, c004, c005, c006, c007,
     c008, c009, c010, c011, c012, c013, c014, c015] := ⟨by decide +kernel⟩

private theorem block01 : GoodBlock
    [c016, c017, c018, c019, c020, c021, c022, c023,
     c024, c025, c026, c027, c028, c029, c030, c031] := ⟨by decide +kernel⟩

private theorem block02 : GoodBlock
    [c032, c033, c034, c035, c036, c037, c038, c039,
     c040, c041, c042, c043, c044, c045, c046, c047] := ⟨by decide +kernel⟩

private theorem block03 : GoodBlock
    [c048, c049, c050, c051, c052, c053, c054, c055,
     c056, c057, c058, c059, c060, c061, c062, c063] := ⟨by decide +kernel⟩

private theorem block04 : GoodBlock
    [c064, c065, c066, c067, c068, c069, c070, c071,
     c072, c073, c074, c075, c076, c077, c078, c079] := ⟨by decide +kernel⟩

private theorem block05 : GoodBlock
    [c080, c081, c082, c083, c084, c085, c086, c087,
     c088, c089, c090, c091, c092, c093, c094, c095] := ⟨by decide +kernel⟩

private theorem block06 : GoodBlock
    [c096, c097, c098, c099, c100, c101, c102, c103,
     c104, c105, c106, c107, c108, c109, c110, c111] := ⟨by decide +kernel⟩

private theorem block07 : GoodBlock
    [c112, c113, c114, c115, c116, c117, c118, c119,
     c120, c121, c122, c123, c124, c125, c126, c127] := ⟨by decide +kernel⟩

private theorem block08 : GoodBlock
    [c128, c129, c130, c131, c132, c133, c134, c135,
     c136, c137, c138, c139, c140, c141, c142, c143] := ⟨by decide +kernel⟩

private theorem block09 : GoodBlock
    [c144, c145, c146, c147, c148, c149, c150, c151,
     c152, c153, c154, c155, c156, c157, c158, c159] := ⟨by decide +kernel⟩

private theorem block10 : GoodBlock
    [c160, c161, c162, c163, c164, c165, c166, c167,
     c168, c169, c170, c171, c172, c173, c174, c175] := ⟨by decide +kernel⟩

private theorem block11 : GoodBlock
    [c176, c177, c178, c179, c180, c181, c182, c183,
     c184, c185, c186, c187, c188, c189, c190, c191] := ⟨by decide +kernel⟩

private theorem block12 : GoodBlock
    [c192, c193, c194, c195, c196, c197, c198, c199,
     c200, c201, c202, c203, c204, c205, c206, c207] := ⟨by decide +kernel⟩

private theorem block13 : GoodBlock
    [c208, c209, c210, c211, c212, c213, c214, c215,
     c216, c217, c218, c219, c220, c221, c222, c223] := ⟨by decide +kernel⟩

private theorem block14 : GoodBlock
    [c224, c225, c226, c227, c228, c229, c230, c231,
     c232, c233, c234, c235, c236, c237, c238, c239] := ⟨by decide +kernel⟩

private theorem block15 : GoodBlock
    [c240, c241, c242, c243, c244, c245, c246, c247,
     c248, c249, c250, c251, c252, c253, c254, c255] := ⟨by decide +kernel⟩

private theorem block16 : GoodBlock
    [c256, c257, c258, c259, c260, c261, c262, c263,
     c264, c265, c266, c267, c268, c269, c270, c271] := ⟨by decide +kernel⟩

private theorem block17 : GoodBlock
    [c272, c273, c274, c275, c276, c277, c278, c279,
     c280, c281, c282, c283, c284, c285, c286, c287] := ⟨by decide +kernel⟩

private theorem block18 : GoodBlock
    [c288, c289, c290, c291, c292, c293, c294, c295,
     c296, c297, c298, c299, c300, c301, c302, c303] := ⟨by decide +kernel⟩

private theorem block19 : GoodBlock
    [c304, c305, c306, c307, c308, c309, c310, c311,
     c312, c313, c314, c315, c316, c317, c318, c319] := ⟨by decide +kernel⟩

private theorem block20 : GoodBlock
    [c320, c321, c322, c323, c324, c325, c326, c327,
     c328, c329, c330, c331, c332, c333, c334, c335] := ⟨by decide +kernel⟩

private theorem block21 : GoodBlock
    [c336, c337, c338, c339, c340, c341, c342, c343,
     c344, c345, c346, c347, c348, c349, c350, c351] := ⟨by decide +kernel⟩

private theorem block22 : GoodBlock
    [c352, c353, c354, c355, c356, c357, c358, c359,
     c360, c361, c362, c363, c364, c365, c366, c367] := ⟨by decide +kernel⟩

private theorem block23 : GoodBlock
    [c368, c369, c370, c371, c372, c373, c374, c375,
     c376, c377, c378, c379, c380, c381, c382, c383] := ⟨by decide +kernel⟩

private theorem block24 : GoodBlock
    [c384, c385, c386, c387, c388, c389, c390, c391,
     c392, c393, c394, c395, c396, c397, c398, c399] := ⟨by decide +kernel⟩

private theorem block25 : GoodBlock
    [c400, c401, c402, c403, c404, c405, c406, c407,
     c408, c409, c410, c411, c412, c413, c414, c415] := ⟨by decide +kernel⟩

private theorem block26 : GoodBlock
    [c416, c417, c418, c419, c420, c421, c422, c423,
     c424, c425, c426, c427, c428, c429, c430, c431] := ⟨by decide +kernel⟩

private theorem block27 : GoodBlock
    [c432, c433, c434, c435, c436, c437, c438, c439,
     c440, c441, c442, c443, c444, c445, c446, c447] := ⟨by decide +kernel⟩

private theorem block28 : GoodBlock
    [c448, c449, c450, c451, c452, c453, c454, c455,
     c456, c457, c458, c459, c460, c461, c462, c463] := ⟨by decide +kernel⟩

private theorem block29 : GoodBlock
    [c464, c465, c466, c467, c468, c469, c470, c471,
     c472, c473, c474, c475, c476, c477, c478, c479] := ⟨by decide +kernel⟩

private theorem block30 : GoodBlock
    [c480, c481, c482, c483, c484, c485, c486, c487,
     c488, c489, c490, c491, c492, c493, c494, c495] := ⟨by decide +kernel⟩

private theorem block31 : GoodBlock
    [c496, c497, c498, c499, c500, c501, c502, c503,
     c504, c505, c506, c507, c508, c509, c510, c511] := ⟨by decide +kernel⟩

private theorem block32 : GoodBlock
    [c512, c513, c514, c515, c516, c517, c518, c519,
     c520, c521, c522, c523, c524, c525, c526, c527] := ⟨by decide +kernel⟩

private theorem block33 : GoodBlock
    [c528, c529, c530, c531, c532, c533, c534, c535,
     c536, c537, c538, c539, c540, c541, c542, c543] := ⟨by decide +kernel⟩

private theorem block34 : GoodBlock
    [c544, c545, c546, c547, c548, c549, c550, c551,
     c552, c553, c554, c555, c556, c557, c558, c559] := ⟨by decide +kernel⟩

private theorem block35 : GoodBlock
    [c560, c561, c562, c563, c564, c565, c566, c567,
     c568, c569, c570, c571, c572, c573, c574, c575] := ⟨by decide +kernel⟩

private theorem block36 : GoodBlock
    [c576, c577, c578, c579, c580, c581, c582, c583,
     c584, c585, c586, c587, c588, c589, c590, c591] := ⟨by decide +kernel⟩

private theorem block37 : GoodBlock
    [c592, c593, c594, c595, c596, c597, c598, c599,
     c600, c601, c602, c603, c604, c605, c606, c607] := ⟨by decide +kernel⟩

private theorem block38 : GoodBlock
    [c608, c609, c610, c611, c612, c613, c614, c615,
     c616, c617, c618, c619, c620, c621, c622, c623] := ⟨by decide +kernel⟩

private theorem block39 : GoodBlock
    [c624, c625, c626, c627, c628, c629, c630, c631,
     c632, c633, c634, c635, c636, c637, c638, c639] := ⟨by decide +kernel⟩

private theorem block40 : GoodBlock
    [c640, c641, c642, c643, c644, c645, c646, c647,
     c648, c649, c650, c651, c652, c653, c654, c655] := ⟨by decide +kernel⟩

private theorem block41 : GoodBlock
    [c656, c657, c658, c659, c660, c661, c662, c663,
     c664, c665, c666, c667, c668, c669, c670, c671] := ⟨by decide +kernel⟩

private theorem block42 : GoodBlock
    [c672, c673, c674, c675, c676, c677, c678, c679,
     c680, c681, c682, c683, c684, c685, c686, c687] := ⟨by decide +kernel⟩

private theorem block43 : GoodBlock
    [c688, c689, c690, c691, c692, c693, c694, c695,
     c696, c697, c698, c699, c700, c701, c702, c703] := ⟨by decide +kernel⟩

private theorem block44 : GoodBlock
    [c704, c705, c706, c707, c708, c709, c710, c711,
     c712, c713, c714, c715, c716, c717, c718, c719] := ⟨by decide +kernel⟩

private theorem allShapesK : GoodBlock centresK :=
  (joinShapes
    (joinShapes
      (joinShapes
        (joinShapes
          (joinShapes block00 block01)
          (joinShapes block02 (joinShapes block03 block04)))
        (joinShapes
          (joinShapes block05 (joinShapes block06 block07))
          (joinShapes block08 (joinShapes block09 block10))))
      (joinShapes
        (joinShapes
          (joinShapes block11 block12)
          (joinShapes block13 (joinShapes block14 block15)))
        (joinShapes
          (joinShapes block16 (joinShapes block17 block18))
          (joinShapes block19 (joinShapes block20 block21)))))
    (joinShapes
      (joinShapes
        (joinShapes
          (joinShapes block22 block23)
          (joinShapes block24 (joinShapes block25 block26)))
        (joinShapes
          (joinShapes block27 (joinShapes block28 block29))
          (joinShapes block30 (joinShapes block31 block32))))
      (joinShapes
        (joinShapes
          (joinShapes block33 (joinShapes block34 block35))
          (joinShapes block36 (joinShapes block37 block38)))
        (joinShapes
          (joinShapes block39 (joinShapes block40 block41))
          (joinShapes block42 (joinShapes block43 block44))))))

/-- All frame, sign and vertex separation tests, including the reflected boxes. -/
public theorem shapeK : geometry X = true := by
  unfold geometry
  apply finishEvery
  intro i
  have hm : X i ∈ centresK := by
    have hl : i.val < centresK.length := i.isLt
    change centresK.getD i.val c000 ∈ centresK
    rw [← List.getElem_eq_getD (h := hl)]
    exact List.getElem_mem hl
  obtain ⟨h5, hx, hr⟩ := shapeTestK_sound _ (List.all_eq_true.mp allShapesK.valid _ hm)
  apply decide_eq_true
  refine ⟨h5, ?_⟩
  intro b
  cases b
  · exact hx
  · exact hr

end CertificatCommun.Entier.G1664
