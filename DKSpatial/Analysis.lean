module

public import DKSpatial.Fix
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! From the row inequalities to a regular root. No differentiability
    hypothesis is needed. The map J is a proposed linearization and must
    separately be identified with the pinned rigidity matrix. -/
namespace G160

local notation "V₁₅" => (Fin 15 → ℝ)

def InBox (c x : V₁₅) : Prop := ∀ j, |x j - c j| ≤ 1/2

/-- If the defect of a linear endomorphism is strictly contractive
in every coordinate, the endomorphism is injective. -/
theorem defect_injective (A : V₁₅ →ₗ[ℝ] V₁₅) (e : V₁₅)
    (hlt : ∀ i, e i < 1)
    (hdefect : ∀ v : V₁₅, ∀ i, |v i - A v i| ≤ e i * ‖v‖) :
    Function.Injective A := by
  intro u v huv
  by_contra huv'
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr huv')
  have small : ‖u - v‖ < ‖u - v‖ := by
    apply (pi_norm_lt_iff hn).2
    intro i
    have h := hdefect (u - v) i
    rw [map_sub, huv, sub_self, Pi.zero_apply, sub_zero] at h
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt h (mul_lt_of_lt_one_left hn (hlt i))
  exact (lt_irrefl _) small

/-- The box contains a zero, with injective proposed linearization.
The same coordinatewise error vector controls both tests. -/
theorem certify_box (c : V₁₅) (f : V₁₅ → V₁₅) (J : V₁₅ → V₁₅ →ₗ[ℝ] V₁₅)
    (B : V₁₅ →ₗ[ℝ] V₁₅) (e h : V₁₅)
    (he : ∀ i, 0 ≤ e i)
    (hmargin : ∀ i, h i + e i * (1/2) < 1/2)
    (hd : ∀ i, |B (f c) i| ≤ h i)
    (hstep : ∀ x y, InBox c x → InBox c y →
      ∀ i, |(x-y) i - B (f x - f y) i| ≤ e i * ‖x - y‖)
    (hJ : ∀ x, InBox c x → ∀ v : V₁₅, ∀ i, |v i - B (J x v) i| ≤ e i * ‖v‖) :
    ∃ x, InBox c x ∧ f x = 0 ∧ Function.Injective (J x) := by
  let T : V₁₅ → V₁₅ := fun x => x - B (f x)
  have hm (i : Fin 15) : |T c i - c i| + e i * (1/2) < 1/2 := by
    have hci : T c i - c i = - B (f c) i := by
      change c i - B (f c) i - c i = _
      linarith
    rw [hci, abs_neg]
    linarith only [hmargin i, hd i]
  have hl (x y : V₁₅) (hx : InBox c x) (hy : InBox c y) (i : Fin 15) :
      |T x i - T y i| ≤ e i * ‖x - y‖ := by
    change |x i - B (f x) i - (y i - B (f y) i)| ≤ _
    rw [sub_sub_sub_comm]
    simpa only [map_sub, Pi.sub_apply] using hstep x y hx hy i
  obtain ⟨x, hx, ht⟩ := box_fixed c T e he hm hl
  have hlt (i : Fin 15) : e i < 1 := by
    linarith only [hmargin i, hd i, abs_nonneg (B (f c) i)]
  have hinj := defect_injective (B.comp (J x)) e hlt (hJ x hx)
  have hJinj : Function.Injective (J x) := fun _ _ h => hinj (congrArg B h)
  have hsurj : Function.Surjective B := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj y
    exact ⟨J x z, hz⟩
  have hBinj : Function.Injective B := LinearMap.injective_iff_surjective.mpr hsurj
  refine ⟨x, hx, hBinj ?_, hJinj⟩
  rw [map_zero]
  change x - B (f x) = x at ht
  have hs := sub_eq_iff_eq_add.mp ht
  exact add_left_cancel (hs.symm.trans (add_zero x).symm)

end G160

