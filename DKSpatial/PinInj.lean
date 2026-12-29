module

public import DKSpatial.UpperGraph

@[expose] public section

namespace G160

private abbrev Xyz := Ax → ℝ
private abbrev Param := Xyz × Xyz

/-- Translations and infinitesimal rotations in arbitrary coordinates. -/
private noncomputable def motion (p : Placement) : Param →ₗ[ℝ] Placement where
  toFun q i := ![q.1 0 + q.2 1 * p i 2 - q.2 2 * p i 1,
                 q.1 1 + q.2 2 * p i 0 - q.2 0 * p i 2,
                 q.1 2 + q.2 0 * p i 1 - q.2 1 * p i 0]
  map_add' q r := by
    funext i k
    fin_cases k <;> simp <;> ring
  map_smul' a q := by
    funext i k
    fin_cases k <;> simp <;> ring

private noncomputable def rates (p : Placement) : Placement →ₗ[ℝ] (Fin 18 → ℝ) where
  toFun v e := FrameRate p v (endpoints e).1 (endpoints e).2
  map_add' v w := by
    funext e
    simp only [FrameRate, Pi.add_apply]
    ring
  map_smul' a v := by
    funext e
    simp only [FrameRate, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem motion_flex (p : Placement) :
    (motion p).range ≤ (rates p).ker := by
  rintro _ ⟨q,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext e
  change FrameRate p (motion p q) (endpoints e).1 (endpoints e).2 = 0
  simp [FrameRate, motion]
  ring

/-- If a nonzero angular velocity fixes two points, their difference
    lies along its axis. -/
private theorem along_axis (p : Placement) (q : Param) (i j : Node)
    (hi : motion p q i = 0) (hj : motion p q j = 0) (hw : q.2 ≠ 0) :
    ∃ a : ℝ, ∀ k, p i k - p j k = a * q.2 k := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hw
  change q.2 l ≠ 0 at hl
  have ha := congrFun hi 0
  have hb := congrFun hi 1
  have hc := congrFun hi 2
  have hd := congrFun hj 0
  have he := congrFun hj 1
  have hf := congrFun hj 2
  simp [motion] at ha hb hc hd he hf
  refine ⟨(p i l - p j l) / q.2 l, fun k => ?_⟩
  apply mul_left_cancel₀ hl
  rw [← mul_assoc, mul_div_cancel₀ _ hl]
  fin_cases l <;> fin_cases k <;> simp <;> linarith only [ha,hb,hc,hd,he,hf]

private noncomputable def component (w x : Xyz) : ℝ :=
  w 0 * x 0 + w 1 * x 1 + w 2 * x 2

private theorem rate_along (p v : Placement) (i j : Node) (w : Xyz) (a : ℝ)
    (ha : ∀ k, p i k - p j k = a * w k) :
    FrameRate p v i j = a * (component w (v i) - component w (v j)) := by
  simp only [FrameRate, component, ha]
  ring

/-- Surjectivity on edge rates excludes a collinear base triangle. -/
private theorem motion_pinned (p : Placement) (hr : OntoRates p) (q : Param)
    (hq : ∀ i : Node, i.val < 3 → motion p q i = 0) : q = 0 := by
  have h0 := hq 0 (by decide)
  have h1 := hq 1 (by decide)
  have h2 := hq 2 (by decide)
  have hw : q.2 = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := along_axis p q 0 2 h0 h2 hn
    obtain ⟨b, hb⟩ := along_axis p q 1 2 h1 h2 hn
    obtain ⟨u, hu⟩ := hr (fun _ => 1)
    have h02 : FrameRate p u 0 2 = 1 := hu 16
    have h12 : FrameRate p u 1 2 = 1 := hu 17
    rw [rate_along p u 0 2 q.2 a ha] at h02
    rw [rate_along p u 1 2 q.2 b hb] at h12
    have na : a ≠ 0 := by intro e; simp [e] at h02
    have nb : b ≠ 0 := by intro e; simp [e] at h12
    obtain ⟨v, hv⟩ := hr (fun e => if e = 15 then 1 else 0)
    have k02 : FrameRate p v 0 2 = 0 := hv 16
    have k12 : FrameRate p v 1 2 = 0 := hv 17
    have k01 : FrameRate p v 0 1 = 1 := hv 15
    have hc (k : Ax) : p 0 k - p 1 k = (a - b) * q.2 k := by
      linarith only [ha k, hb k]
    rw [rate_along p v 0 2 q.2 a ha] at k02
    rw [rate_along p v 1 2 q.2 b hb] at k12
    rw [rate_along p v 0 1 q.2 (a-b) hc,
      sub_eq_zero.mp ((mul_eq_zero.mp k02).resolve_left na),
      sub_eq_zero.mp ((mul_eq_zero.mp k12).resolve_left nb)] at k01
    simp at k01
  refine Prod.ext ?_ hw
  funext k
  have h := congrFun h0 k
  fin_cases k <;> simpa [motion, hw] using h

/-- The kernel has dimension six, and the six independent trivial motions
    exhaust it. Fixing the first three vertices thus kills every flex. -/
theorem pinned_inj (p : Placement) (hr : OntoRates p) (v : Placement)
    (hv : ∀ i : Node, i.val < 3 → v i = 0)
    (he : ∀ e, FrameRate p v (endpoints e).1 (endpoints e).2 = 0) : v = 0 := by
  have hs : Function.Surjective (rates p) := by
    intro g
    obtain ⟨u,hu⟩ := hr g
    exact ⟨u, funext hu⟩
  have hi : Function.Injective (motion p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    exact motion_pinned p hr q (fun i _ => congrFun hq i)
  have hd : Module.finrank ℝ Placement = 24 := by
    rw [Module.finrank_pi_fintype]
    simp [Node, Ax]
  have hk := (rates p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, hd] at hk
  have eq : (motion p).range = (rates p).ker := by
    apply Submodule.eq_of_le_of_finrank_eq (motion_flex p)
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Param, Xyz, Ax, Module.finrank_prod] at hk ⊢
    omega
  have hmem : v ∈ (motion p).range := eq.symm ▸ (LinearMap.mem_ker.mpr (funext he))
  obtain ⟨q,rfl⟩ := hmem
  rw [motion_pinned p hr q hv, map_zero]

end G160
