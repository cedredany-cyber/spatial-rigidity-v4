module
public import KCenters


namespace CertificatCommun.Entier.G448
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

-- Read the same constants as X as a list, so each kernel pass is linear.
private def centresK : List (ZV 21) := [c000, c001, c002, c003, c004, c005, c006, c007,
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
    c200, c201, c202, c203, c204, c205, c206, c207]

private theorem finishEvery {m : ℕ} (p : Fin m → Bool) (h : ∀ i, p i = true) :
    every p = true := List.all_eq_true.mpr (fun i _ => h i)

private def separatedK (a b : ZV 21) : Bool :=
  decide (a 0 + a 3 + 4 * 10^160 < b 0 + b 3)

private def chainK : List (ZV 21) → Bool
  | [] | [_] => true
  | a :: b :: t => separatedK a b && chainK (b :: t)

private theorem chainK_sound (l : List (ZV 21)) (h : chainK l = true)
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

/-- Adjacent keys separate the 208 boxes before reflection. -/
public theorem lineK : spaced X 0 3 = true := by
  unfold spaced
  apply finishEvery
  intro i
  apply decide_eq_true
  have h : X i.castSucc 0 + X i.castSucc 3 + 4 * 10^160 <
           X i.succ 0 + X i.succ 3 :=
    of_decide_eq_true (chainK_sound centresK allLinesK i.val
      (show i.val + 1 < 208 from Nat.succ_lt_succ i.isLt))
  unfold key
  rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  omega

-- Reflection leaves the first coordinate of each vertex unchanged.
private theorem xUnchanged (C : ZV 21) (a : Fin 9) :
    iz (V a 0) (flip σ C) = iz (V a 0) C := by
  have hx : ∀ (i : Fin 9) j, V i 0 = some j → σ j = false := by decide +kernel
  cases h : V a 0 with
  | none => rfl
  | some j => simp [iz, flip, change, hx a j h]

private def shapeTestK (C : ZV 21) : Bool := decide (
  10^160 < C 8 ∧ 10^160 < C 11 ∧ 10^160 < C 10 ∧
  ∀ (a b : Fin 9), a < b → 2 * 10^160 < |iz (V a 0) C - iz (V b 0) C|)

private theorem shapeTestK_sound (C : ZV 21) (h : shapeTestK C = true) :
    10^160 < C 8 ∧ good C ∧ good (flip σ C) := by
  unfold shapeTestK at h
  obtain ⟨h8, h11, h10, hgap⟩ := of_decide_eq_true h
  have hn (a b : Fin 9) (hne : a ≠ b) :
      2 * 10^160 < |iz (V a 0) C - iz (V b 0) C| := by
    rcases lt_or_gt_of_ne hne with e|e
    · exact hgap a b e
    · rw [abs_sub_comm]
      exact hgap b a e
  refine ⟨h8, ⟨h11, h10, fun a b e => ⟨0, hn a b e⟩⟩, h11, h10, ?_⟩
  intro a b e
  exact ⟨0, by rw [xUnchanged, xUnchanged]; exact hn a b e⟩

-- Separate kernel reductions bound the memory used by definitional equality.
private structure GoodBlock (u : List (ZV 21)) : Prop where
  valid : u.all shapeTestK = true

private theorem joinShapes {u v : List (ZV 21)}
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

private theorem allShapesK : GoodBlock centresK :=
  (joinShapes
    (joinShapes (joinShapes block00 (joinShapes block01 block02)) (joinShapes block03 (joinShapes block04 block05)))
    (joinShapes (joinShapes block06 (joinShapes block07 block08))
    (joinShapes (joinShapes block09 block10) (joinShapes block11 block12))))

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
  obtain ⟨h8, hx, hr⟩ := shapeTestK_sound _ (List.all_eq_true.mp allShapesK.valid _ hm)
  apply decide_eq_true
  refine ⟨h8, ?_⟩
  intro b
  cases b
  · exact hx
  · exact hr

end CertificatCommun.Entier.G448
