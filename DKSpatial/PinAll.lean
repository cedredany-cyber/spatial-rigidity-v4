module

public import DKSpatial.UpperGraph

@[expose] public section

/-!
A fixed labelled triangle can be chosen in common across a family of placements.
Every change of coordinates used here is orientation preserving. The triangle
is allowed to be degenerate.
-/

namespace G160

noncomputable section

private abbrev Pt := Ax → ℝ

private def dot (a x : Pt) : ℝ := a 0 * x 0 + a 1 * x 1 + a 2 * x 2

private def vol (x y z : Pt) : ℝ :=
  x 0 * (y 1 * z 2 - z 1 * y 2) -
  y 0 * (x 1 * z 2 - z 1 * x 2) +
  z 0 * (x 1 * y 2 - y 1 * x 2)

private def Rotation (F : Pt →ₗ[ℝ] Pt) : Prop :=
  (∀ x y, dot (F x) (F y) = dot x y) ∧
  (∀ x y z, vol (F x) (F y) (F z) = vol x y z)

private theorem axis_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega

private theorem dot_nz {a : Pt} (ha : a ≠ 0) : dot a a ≠ 0 := by
  intro h
  apply ha
  unfold dot at h
  funext k
  have h3 := axis_cases k
  rcases h3 with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;>
    nlinarith only [h, sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]

private theorem perp (x y : Pt) : ∃ a : Pt, a ≠ 0 ∧ dot a x = 0 ∧ dot a y = 0 := by
  let T : Pt →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun a => (dot a x, dot a y)
      map_add' := by
        intro a b
        apply Prod.ext <;> simp [dot] <;> ring
      map_smul' := by
        intro c b
        apply Prod.ext <;> simp [dot] <;> ring }
  have hn : ¬ Function.Injective T := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp [Module.finrank_prod, Pt, Ax] at hh
  rw [injective_iff_map_eq_zero] at hn
  obtain ⟨a,hta,ha⟩ := not_forall.mp hn |>.imp fun _ h => not_imp.mp h
  exact ⟨a, ha, congrArg Prod.fst hta, congrArg Prod.snd hta⟩

private def shift (a x : Pt) (u : ℝ) : Pt := fun i => x i - u * a i

private def reflect (a : Pt) : Pt →ₗ[ℝ] Pt where
  toFun x := shift a x (2 / dot a a * dot a x)
  map_add' x y := by
    funext k
    simp only [shift, dot, Pi.add_apply]
    ring
  map_smul' c x := by
    funext k
    simp only [shift, dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem reflect_fix {a x : Pt} (h : dot a x = 0) : reflect a x = x := by
  change shift a x (2 / dot a a * dot a x) = x
  funext i
  simp [shift, h]

private theorem reflect_swap {x y : Pt} (h : dot x x = dot y y) (hne : x ≠ y) :
    reflect (x - y) x = y := by
  let a := x - y
  have hh : 2 * dot a x = dot a a := by
    simp only [a, dot, Pi.sub_apply] at h ⊢
    linarith only [h]
  have hu : 2 / dot a a * dot a x = 1 := by
    rw [div_mul_eq_mul_div, hh, div_self (dot_nz (sub_ne_zero.mpr hne))]
  change shift a x (2 / dot a a * dot a x) = y
  rw [hu]
  funext i
  simp [shift, a]

private theorem shift_dot (a x y : Pt) (u v : ℝ) :
    dot (shift a x u) (shift a y v) =
      dot x y - u * dot a y - v * dot a x + u * v * dot a a := by
  unfold dot shift
  ring

private theorem reflect_dot {a : Pt} (ha : a ≠ 0) (x y : Pt) :
    dot (reflect a x) (reflect a y) = dot x y := by
  let c := 2 / dot a a
  change dot (shift a x (c * dot a x)) (shift a y (c * dot a y)) = _
  rw [shift_dot]
  have hc : c * dot a a = 2 := div_mul_cancel₀ _ (dot_nz ha)
  linarith only [congrArg (fun t => c * dot a x * dot a y * t) hc]

private theorem shift_vol (a x y z : Pt) (u v w : ℝ) :
    vol (shift a x u) (shift a y v) (shift a z w) =
      vol x y z - (u * vol a y z + v * vol x a z + w * vol x y a) := by
  unfold vol shift
  ring

private theorem vol_expand (a x y z : Pt) :
    dot a x * vol a y z + dot a y * vol x a z + dot a z * vol x y a =
    dot a a * vol x y z := by
  unfold dot vol
  ring

private theorem reflect_vol {a : Pt} (ha : a ≠ 0) (x y z : Pt) :
    vol (reflect a x) (reflect a y) (reflect a z) = -vol x y z := by
  let c := 2 / dot a a
  change vol (shift a x (c * dot a x)) (shift a y (c * dot a y)) (shift a z (c * dot a z)) = _
  rw [shift_vol, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_add, ← mul_add,
    vol_expand, ← mul_assoc, div_mul_cancel₀ _ (dot_nz ha)]
  ring

/-- The two reflections send x to y and fix z. The second plane contains
the target y as well as z, so the resulting map has determinant +1. -/
private theorem match_one (x y z : Pt) (hs : dot x x = dot y y) (hd : dot x z = dot y z) :
    ∃ F : Pt →ₗ[ℝ] Pt, Rotation F ∧ F x = y ∧ F z = z := by
  by_cases he : x = y
  · exact ⟨LinearMap.id, ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, he, rfl⟩
  have hn := sub_ne_zero.mpr he
  have hz : dot (x - y) z = 0 := by
    simp only [dot, Pi.sub_apply] at hd ⊢
    linarith only [hd]
  obtain ⟨a, ha, hay, haz⟩ := perp y z
  refine ⟨(reflect a).comp (reflect (x - y)), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v
    simp only [LinearMap.comp_apply, reflect_dot ha, reflect_dot hn]
  · intro u v w
    simp only [LinearMap.comp_apply, reflect_vol ha, reflect_vol hn, neg_neg]
  · rw [LinearMap.comp_apply, reflect_swap hs he, reflect_fix hay]
  · rw [LinearMap.comp_apply, reflect_fix hz, reflect_fix haz]

private theorem match_two (x y u v : Pt) (hx : dot x x = dot u u) (hy : dot y y = dot v v)
    (hxy : dot (x - y) (x - y) = dot (u - v) (u - v)) :
    ∃ F : Pt →ₗ[ℝ] Pt, Rotation F ∧ F x = u ∧ F y = v := by
  have hd : dot y x = dot v u := by
    simp only [dot, Pi.sub_apply] at hx hy hxy ⊢
    linarith only [hx, hy, hxy]
  obtain ⟨F, hF, fx, _⟩ := match_one x u 0 hx (by simp [dot])
  have hd' : dot (F y) u = dot v u := by
    calc dot (F y) u = dot (F y) (F x) := by rw [fx]
         _ = dot v u := (hF.1 _ _).trans hd
  obtain ⟨G, hG, gy, gu⟩ := match_one (F y) v u ((hF.1 _ _).trans hy) hd'
  refine ⟨G.comp F, ⟨?_, ?_⟩, ?_, gy⟩
  · intro a b
    simp only [LinearMap.comp_apply, hG.1, hF.1]
  · intro a b c
    simp only [LinearMap.comp_apply, hG.2, hF.2]
  · rw [LinearMap.comp_apply, fx, gu]

private def basisVec (j : Ax) : Pt := fun i => if i = j then 1 else 0

private theorem basis_dot (i j : Ax) : dot (basisVec i) (basisVec j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [dot, basisVec]

private theorem action (F : Pt →ₗ[ℝ] Pt) (x : Pt) (k : Ax) :
    F x k = F (basisVec 0) k * x 0 + F (basisVec 1) k * x 1 + F (basisVec 2) k * x 2 := by
  have hx : x = x 0 • basisVec 0 + x 1 • basisVec 1 + x 2 • basisVec 2 := by
    funext j
    have h3 := axis_cases j
    rcases h3 with rfl | rfl | rfl <;> simp [basisVec]
  conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem acts_directly {p q : Placement} {F : Pt →ₗ[ℝ] Pt} (hF : Rotation F)
    (h : ∀ i, F (p i - p 2) = q i - q 2) : DirectMotion p q := by
  refine ⟨fun k j => F (basisVec j) k, q 2 - F (p 2), ?_, ?_, ?_⟩
  · intro i j
    exact (hF.1 _ _).trans (basis_dot i j)
  · change vol (F (basisVec 0)) (F (basisVec 1)) (F (basisVec 2)) = 1
    rw [hF.2]
    norm_num [vol, basisVec]
  · intro i k
    have he := h i
    rw [map_sub] at he
    have hk := congrFun he k
    simp only [Pi.sub_apply] at hk ⊢
    rw [action F (p i) k] at hk
    linarith only [hk]

private theorem compare_rotations {p q : Placement} {F G : Pt →ₗ[ℝ] Pt}
    (hF : Rotation F) (hG : Rotation G)
    (h : ∀ i, F (p i - p 2) = G (q i - q 2)) : DirectMotion p q := by
  have hi : Function.Injective G := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hzero
    by_contra hn
    apply dot_nz hn
    rw [← hG.1, hzero]
    simp [dot]
  let e := LinearEquiv.ofBijective G ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let T := e.symm.toLinearMap.comp F
  have hT (x : Pt) : G (T x) = F x := e.apply_symm_apply (F x)
  apply acts_directly (F := T)
  · constructor
    · intro a b
      rw [← hG.1, hT, hT, hF.1]
    · intro a b c
      rw [← hG.2, hT, hT, hT, hF.2]
  · intro i
    apply hi
    rw [hT, h i]

private def centered (F : Pt →ₗ[ℝ] Pt) (p : Placement) : Placement := fun i => F (p i - p 2)

private theorem centered_sub (F : Pt →ₗ[ℝ] Pt) (p : Placement) (i j : Node) :
    centered F p i - centered F p j = F (p i - p j) := by
  unfold centered
  rw [← map_sub, sub_sub_sub_cancel_right]

private theorem len_dot (p : Placement) (e : Fin 18) :
    len p e = dot (p (endpoints e).1 - p (endpoints e).2)
                  (p (endpoints e).1 - p (endpoints e).2) := by
  simp only [len, dot, sq, Pi.sub_apply]

private theorem centered_len {F : Pt →ₗ[ℝ] Pt} (hF : Rotation F) (p : Placement) (e : Fin 18) :
    len (centered F p) e = len p e := by
  rw [len_dot, centered_sub, hF.1, ← len_dot]

private theorem centered_rates {F : Pt →ₗ[ℝ] Pt} (hF : Rotation F) {p : Placement}
    (hr : OntoRates p) : OntoRates (centered F p) := by
  intro g
  obtain ⟨v,hv⟩ := hr g
  refine ⟨centered F v, fun e => ?_⟩
  let i := (endpoints e).1
  let j := (endpoints e).2
  change dot (centered F p i - centered F p j) (centered F v i - centered F v j) = g e
  rw [centered_sub, centered_sub, hF.1]
  exact hv e

private theorem vertex_cases (j : Fin 8) (hj : j.val < 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega

private theorem align {p r : Placement} (hl : ∀ e, len p e = len r e) :
    ∃ F : Pt →ₗ[ℝ] Pt, Rotation F ∧ ∀ j : Node, j.val < 3 → centered F p j = r j - r 2 := by
  have he (e) := (len_dot p e).symm.trans ((hl e).trans (len_dot r e))
  have h01 := he 15
  have h02 := he 16
  have h12 := he 17
  rw [show endpoints 15 = (0, 1) from rfl] at h01
  rw [show endpoints 16 = (0, 2) from rfl] at h02
  rw [show endpoints 17 = (1, 2) from rfl] at h12
  obtain ⟨F, hF, f0, f1⟩ :=
    match_two (p 0 - p 2) (p 1 - p 2) (r 0 - r 2) (r 1 - r 2) h02 h12 (by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact h01)
  refine ⟨F, hF, fun j hj => ?_⟩
  rcases vertex_cases j hj with rfl | rfl | rfl
  · exact f0
  · exact f1
  · simp [centered]

/-- Pin all the placements to a common triangle by direct motions. The last
placement need not be regular, and the common triangle need not be noncollinear. -/
theorem pin_all (p : Fin 161 → Placement)
    (hi : ∀ i j, i ≠ j → ¬ DirectMotion (p i) (p j))
    (L : Fin 18 → ℝ) (hl : ∀ i e, len (p i) e = L e)
    (hr : ∀ i : Fin 161, i.val < 160 → OntoRates (p i)) :
    ∃ q : Fin 161 → Placement, Function.Injective q ∧
      (∀ i j, j.val < 3 → q i j = q 0 j) ∧
      (∀ i e, len (q i) e = L e) ∧ (∀ i : Fin 161, i.val < 160 → OntoRates (q i)) := by
  have ha (i : Fin 161) := align (p := p i) (r := p 0)
    (fun e => (hl i e).trans (hl 0 e).symm)
  choose F hF hp using ha
  refine ⟨fun i => centered (F i) (p i), ?_, ?_, ?_, ?_⟩
  · intro i j h
    by_contra hn
    exact hi i j hn (compare_rotations (hF i) (hF j) (congrFun h))
  · intro i j hj
    exact (hp i j hj).trans (hp 0 j hj).symm
  · intro i e
    exact (centered_len (hF i) _ _).trans (hl i e)
  · intro i h
    exact centered_rates (hF i) (hr i h)


private def matrixAction (M : Ax → Ax → ℝ) : Pt →ₗ[ℝ] Pt where
  toFun x k := M k 0 * x 0 + M k 1 * x 1 + M k 2 * x 2
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private def column (M : Ax → Ax → ℝ) (i : Ax) : Pt := fun k => M k i

private theorem matrixAction_dot_aux (M : Ax → Ax → ℝ) (x y : Pt) :
    dot (matrixAction M x) y =
      x 0 * dot (column M 0) y + x 1 * dot (column M 1) y + x 2 * dot (column M 2) y := by
  simp [dot, matrixAction, column]
  ring

private theorem matrixAction_dot (M : Ax → Ax → ℝ)
    (ho : ∀ i j, dot (column M i) (column M j) = if i = j then 1 else 0) (x y : Pt) :
    dot (matrixAction M x) (matrixAction M y) = dot x y := by
  have hh (i : Ax) : dot (column M i) (matrixAction M y) = y i := by
    have hc : dot (column M i) (matrixAction M y) = dot (matrixAction M y) (column M i) := by
      unfold dot
      ring
    rw [hc, matrixAction_dot_aux, ho, ho, ho]
    rcases axis_cases i with rfl | rfl | rfl <;> simp
  rw [matrixAction_dot_aux, hh, hh, hh]
  rfl

set_option maxHeartbeats 1500000 in
private theorem matrixAction_vol (M : Ax → Ax → ℝ) (x y z : Pt) :
    vol (matrixAction M x) (matrixAction M y) (matrixAction M z) =
    vol (column M 0) (column M 1) (column M 2) * vol x y z := by
  simp [vol, matrixAction, column]
  ring

private theorem rotation_of_direct {p q : Placement} (h : DirectMotion p q) :
    ∃ F : Pt →ₗ[ℝ] Pt, Rotation F ∧ ∀ i, F (p i - p 2) = q i - q 2 := by
  obtain ⟨M, t, ho, hd, he⟩ := h
  refine ⟨matrixAction M, ⟨matrixAction_dot M ho, ?_⟩, ?_⟩
  · intro x y z
    change vol (column M 0) (column M 1) (column M 2) = 1 at hd
    rw [matrixAction_vol, hd, one_mul]
  · intro i
    funext k
    simp only [matrixAction, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, he]
    ring

theorem DirectMotion.symm {p q : Placement} (h : DirectMotion p q) : DirectMotion q p := by
  obtain ⟨F, hF, hf⟩ := rotation_of_direct h
  have hid : Rotation LinearMap.id := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact compare_rotations hid hF (fun i => (hf i).symm)

theorem DirectMotion.trans {p q r : Placement} (h : DirectMotion p q) (g : DirectMotion q r) :
    DirectMotion p r := by
  obtain ⟨F, hF, hf⟩ := rotation_of_direct h
  obtain ⟨G, hG, hg⟩ := rotation_of_direct g
  apply acts_directly (F := G.comp F)
  · constructor
    · intro a b
      simp only [LinearMap.comp_apply, hG.1, hF.1]
    · intro a b c
      simp only [LinearMap.comp_apply, hG.2, hF.2]
  · intro i
    rw [LinearMap.comp_apply, hf, hg]


end
end G160
