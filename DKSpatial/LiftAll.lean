module

public import DKSpatial.LiftDefs
public import DKSpatial.PinInj
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-! Regularity of the lifted equations. Their first five rows eliminate
the five height velocities, leaving the ordinary pinned bar equations. -/
namespace Upper
open G160
noncomputable section

private def embed (q : Placement) : X := fun b =>
  ![q (freeNode b) 0, q (freeNode b) 1, q (freeNode b) 2,
    dot3 (q (freeNode b)) (q (freeNode b))]

private theorem free_block (i : Node) (hi : ¬ i.val < 3) : freeNode (blockOf i) = i := by
  apply Fin.ext
  simp only [freeNode, blockOf]
  omega

private theorem block_free (b : Bl) : blockOf (freeNode b) = b := by
  apply Fin.ext
  simp [freeNode, blockOf]

private theorem embed_axis (q : Placement) (b : Bl) (k : Ax) :
    embed q b k.castSucc = q (freeNode b) k := by
  fin_cases k <;> rfl

private theorem embed_point (a q : Placement) (ha : ∀ i, i.val < 3 → q i = a i) :
    point a (embed q) = q := by
  funext i k
  by_cases hi : i.val < 3
  · rw [point, ite_eq_left hi, ha i hi]
  · rw [point, ite_eq_right hi, embed_axis, free_block i hi]

private theorem embed_height (a q : Placement) (ha : ∀ i, i.val < 3 → q i = a i)
    (i : Node) : height a (embed q) i = dot3 (q i) (q i) := by
  by_cases hi : i.val < 3
  · rw [height, ite_eq_left hi, ha i hi]
  · rw [height, ite_eq_right hi]
    change dot3 (q (freeNode (blockOf i))) (q (freeNode (blockOf i))) = _
    rw [free_block i hi]

private theorem embed_zero (a q : Placement) (ha : ∀ i, i.val < 3 → q i = a i)
    (L : Fin 18 → ℝ) (hl : ∀ e, len q e = L e) : system a L (embed q) = 0 := by
  have he (e : Fin 18) : edgeEq a L e (embed q) = 0 := by
    simp only [edgeEq, embed_point a q ha, embed_height a q ha, ← hl, len, dot3]
    ring
  funext r
  unfold system
  split
  · exact sub_self _
  · exact he _

private def speed (v : X) (i : Node) (k : Ax) : ℝ :=
  if i.val < 3 then 0 else v (blockOf i) k.castSucc

private def rise (v : X) (i : Node) : ℝ :=
  if i.val < 3 then 0 else v (blockOf i) 3

private theorem fixed_speed (v : X) (i : Node) (hi : i.val < 3) : speed v i = 0 := by
  funext k
  exact ite_eq_left hi

private theorem free_speed (v : X) (b : Bl) (k : Ax) :
    speed v (freeNode b) k = v b k.castSucc := by
  rw [speed, ite_eq_right (by simp [freeNode]), block_free]

private def normRate (q : Placement) (b : Bl) (v : X) : ℝ :=
  v b 3 - 2 * dot3 (q (freeNode b)) (speed v (freeNode b))

private def edgeRate (q : Placement) (e : Fin 18) (v : X) : ℝ :=
  let i := (endpoints e).1
  let j := (endpoints e).2
  rise v i + rise v j - 2 * (dot3 (q i) (speed v j) + dot3 (q j) (speed v i))

private def HasRate (x : X) (f g : Fn) : Prop :=
  ∃ A : X →L[ℝ] ℝ, HasStrictFDerivAt f A x ∧ ∀ v, A v = g v

private theorem axis_deriv (x : X) (b : Bl) (k : Coord) :
    HasRate x (fun y => y b k) (fun v => v b k) := by
  let P : X →L[ℝ] (Coord → ℝ) := ContinuousLinearMap.proj b
  let Q : (Coord → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  exact ⟨Q.comp P, (Q.comp P).hasStrictFDerivAt, fun _ => rfl⟩

private theorem point_deriv (x : X) (a : Placement) (i : Node) (k : Ax) :
    HasRate x (fun y => point a y i k) (fun v => speed v i k) := by
  by_cases h : i.val < 3
  · simp only [point, speed, ite_eq_left h]
    exact ⟨0, hasStrictFDerivAt_const _ _, fun _ => rfl⟩
  · simp only [point, speed, ite_eq_right h]
    exact axis_deriv x _ _

private theorem height_deriv (x : X) (a : Placement) (i : Node) :
    HasRate x (fun y => height a y i) (fun v => rise v i) := by
  by_cases h : i.val < 3
  · simp only [height, rise, ite_eq_left h]
    exact ⟨0, hasStrictFDerivAt_const _ _, fun _ => rfl⟩
  · simp only [height, rise, ite_eq_right h]
    exact axis_deriv x _ _

private theorem norm_deriv (q : Placement) (b : Bl) :
    HasRate (embed q) (normEq b) (normRate q b) := by
  obtain ⟨_,h0,e0⟩ := axis_deriv (embed q) b 0
  obtain ⟨_,h1,e1⟩ := axis_deriv (embed q) b 1
  obtain ⟨_,h2,e2⟩ := axis_deriv (embed q) b 2
  obtain ⟨_,h3,e3⟩ := axis_deriv (embed q) b 3
  refine ⟨_, h3.sub (((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)), fun v => ?_⟩
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul, e0, e1, e2, e3, normRate, dot3, free_speed]
  simp [embed, Fin.castSucc]
  ring

private theorem dot_deriv (a q : Placement) (ha : ∀ i, i.val < 3 → q i = a i)
    (i j : Node) : HasRate (embed q) (fun y => dot3 (point a y i) (point a y j))
      (fun v => dot3 (q i) (speed v j) + dot3 (q j) (speed v i)) := by
  obtain ⟨_,h0,e0⟩ := point_deriv (embed q) a i 0
  obtain ⟨_,h1,e1⟩ := point_deriv (embed q) a i 1
  obtain ⟨_,h2,e2⟩ := point_deriv (embed q) a i 2
  obtain ⟨_,g0,d0⟩ := point_deriv (embed q) a j 0
  obtain ⟨_,g1,d1⟩ := point_deriv (embed q) a j 1
  obtain ⟨_,g2,d2⟩ := point_deriv (embed q) a j 2
  refine ⟨_, ((h0.mul g0).add (h1.mul g1)).add (h2.mul g2), fun v => ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul,
    e0, e1, e2, d0, d1, d2, dot3, embed_point a q ha]
  ring

private theorem edge_deriv (a q : Placement) (ha : ∀ i, i.val < 3 → q i = a i)
    (L : Fin 18 → ℝ) (e : Fin 18) : HasRate (embed q) (edgeEq a L e) (edgeRate q e) := by
  obtain ⟨_,hi,ei⟩ := height_deriv (embed q) a (endpoints e).1
  obtain ⟨_,hj,ej⟩ := height_deriv (embed q) a (endpoints e).2
  obtain ⟨_,hd,ed⟩ := dot_deriv a q ha (endpoints e).1 (endpoints e).2
  refine ⟨_, ((hi.add hj).sub (hd.const_mul 2)).sub_const (L e), fun v => ?_⟩
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul, ei, ej, ed, edgeRate]

private def rowRate (q : Placement) (r : EqI) : Fn :=
  if h : r.val < 5 then normRate q ⟨r.val,h⟩
  else edgeRate q ⟨r.val - 5, by omega⟩

private theorem row_deriv (a q : Placement) (ha : ∀ i, i.val < 3 → q i = a i)
    (L : Fin 18 → ℝ) (r : EqI) :
    HasRate (embed q) (fun y => system a L y r) (rowRate q r) := by
  by_cases h : r.val < 5
  · simp only [system, rowRate, dite_eq_left h]
    exact norm_deriv _ _
  · simp only [system, rowRate, dite_eq_right h]
    exact edge_deriv a q ha L _

private theorem rise_of_normRate (q : Placement) (v : X) (hn : ∀ b, normRate q b v = 0)
    (i : Node) : rise v i = 2 * dot3 (q i) (speed v i) := by
  by_cases hi : i.val < 3
  · simp [rise, hi, fixed_speed v i hi, dot3]
  · have hb := hn (blockOf i)
    rw [normRate, free_block i hi] at hb
    rw [rise, ite_eq_right hi]
    exact sub_eq_zero.mp hb

private theorem frame_of_rates (q : Placement) (v : X)
    (hn : ∀ b, normRate q b v = 0) (he : ∀ e : Fin 18, e.val < 15 → edgeRate q e v = 0)
    (e : Fin 18) : FrameRate q (speed v) (endpoints e).1 (endpoints e).2 = 0 := by
  by_cases h : e.val < 15
  · have hrate := he e h
    simp only [edgeRate, rise_of_normRate q v hn, dot3] at hrate
    unfold FrameRate
    linarith only [hrate]
  · have hfix (j : Fin 18) (hj : ¬ j.val < 15) :
        (endpoints j).1.val < 3 ∧ (endpoints j).2.val < 3 := by
      have hh : j = 15 ∨ j = 16 ∨ j = 17 := by omega
      rcases hh with rfl | rfl | rfl <;> decide
    obtain ⟨hi,hj⟩ := hfix e h
    simp [FrameRate, fixed_speed v _ hi, fixed_speed v _ hj]

private theorem vanish (q : Placement) (v : X) (hs : speed v = 0)
    (hn : ∀ b, normRate q b v = 0) : v = 0 := by
  funext b k
  have hc (j : Ax) : v b j.castSucc = 0 := by
    rw [← free_speed v b j, hs]
    rfl
  have hw := hn b
  simp [normRate, hs, dot3] at hw
  fin_cases k
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact hw

private theorem norm_rows (q : Placement) (v : X) (hz : ∀ r, rowRate q r v = 0)
    (b : Bl) : normRate q b v = 0 := by
  have h := hz ⟨b.val, by omega⟩
  rw [rowRate, dite_eq_left b.isLt] at h
  exact h

private theorem edge_rows (q : Placement) (v : X) (hz : ∀ r, rowRate q r v = 0)
    (e : Fin 18) (he : e.val < 15) : edgeRate q e v = 0 := by
  have h := hz ⟨e.val + 5, by omega⟩
  simp only [rowRate, Nat.not_lt_of_ge (Nat.le_add_left 5 e.val), dite_false,
    Nat.add_sub_cancel, Fin.eta] at h
  exact h

private theorem embed_regular (a q : Placement) (ha : ∀ i, i.val < 3 → q i = a i)
    (L : Fin 18 → ℝ) (hr : OntoRates q) :
    ∃ A : X →L[ℝ] Y, HasStrictFDerivAt (system a L) A (embed q) ∧ Function.Injective A := by
  have hd : ∀ r, ∃ A : X →L[ℝ] ℝ,
      HasStrictFDerivAt (fun y => system a L y r) A (embed q) ∧ ∀ v, A v = rowRate q r v :=
    row_deriv a q ha L
  choose D hD hrow using hd
  refine ⟨ContinuousLinearMap.pi D, hasStrictFDerivAt_pi.mpr hD, ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hz (r : EqI) : rowRate q r v = 0 := (hrow r v).symm.trans (congrFun hv r)
  have hn := norm_rows q v hz
  have hf := frame_of_rates q v hn (edge_rows q v hz)
  exact vanish q v (pinned_inj q hr (speed v) (fixed_speed v) hf) hn

/-- All 161 anchored placements give different roots, with regularity
required only for the first 160. -/
theorem lift_all (q : Fin 161 → Placement) (hi : Function.Injective q)
    (ha : ∀ i j, j.val < 3 → q i j = q 0 j) (L : Fin 18 → ℝ)
    (hl : ∀ i e, len (q i) e = L e)
    (hr : ∀ i : Fin 161, i.val < 160 → OntoRates (q i)) :
    ∃ p : Fin 161 → X, Function.Injective p ∧ (∀ i, system (q 0) L (p i) = 0) ∧
      (∀ i : Fin 161, i.val < 160 → ∃ A : X →L[ℝ] Y,
        HasStrictFDerivAt (system (q 0) L) A (p i) ∧ Function.Injective A) := by
  refine ⟨fun i => embed (q i), ?_, fun i => embed_zero _ _ (ha i) L (hl i),
    fun i h => embed_regular _ _ (ha i) L (hr i h)⟩
  intro i j h
  apply hi
  exact (embed_point (q 0) (q i) (ha i)).symm.trans
    ((congrArg (point (q 0)) h).trans (embed_point (q 0) (q j) (ha j)))

end
end Upper

