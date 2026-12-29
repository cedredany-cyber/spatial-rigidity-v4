module

public import DKSpatial.Edges
public import DKSpatial.Analysis
public import DKSpatial.MatrixBound
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace G160

local notation "V₁₅" => (Fin 15 → ℝ)
local notation "M₁₅" => (Fin 15 → Fin 15 → ℝ)

/-- The finite row test suffices once the two first-order remainder
    estimates have been verified on the original distance equations. -/
theorem matrix_root (c : V₁₅) (f : V₁₅ → V₁₅) (J : V₁₅ → M₁₅) (B : M₁₅)
    (test : ∀ i, |∑ k, B i k * (2 * f c k)| +
        (∑ j, |(if i=j then (10^40 : ℝ) else 0) - ∑ k, B i k * J c k j|) +
        6 * ∑ k, |B i k| < 10^40)
    (hstep : ∀ x y, InBox c x → InBox c y →
        ∀ k, |(f x - f y) k - ∑ j, J c k j * (x-y) j| ≤ 6 * ‖x - y‖)
    (hJ : ∀ x, InBox c x → ∀ v : V₁₅, ∀ k,
        |(rowMap (J x) v) k - ∑ j, J c k j * v j| ≤ 6 * ‖v‖) :
    ∃ x, InBox c x ∧ f x = 0 ∧ Function.Injective (rowMap (J x)) := by
  let e : V₁₅ := fun i =>
    ((∑ j, |(if i=j then (10^40 : ℝ) else 0) - ∑ k, B i k * J c k j|) +
       6 * ∑ k, |B i k|) / (10^40 : ℝ)
  let d : V₁₅ := fun i => |preMap B (f c) i|
  apply certify_box c f (fun x => rowMap (J x)) (preMap B) e d
  · intro i
    unfold e
    positivity
  · intro i
    have h := test i
    have twice : (∑ k, B i k * (2 * f c k)) = 2 * ∑ k, B i k * f c k := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [twice, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    change |(∑ k, B i k * f c k) / (10 ^ 40 : ℝ)| + e i * (1/2) < 1 / 2
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 40)]
    unfold e
    field_simp
    linarith only [h]
  · intro i
    exact le_rfl
  · intro x y hx hy i
    exact row_bound (B i) (J c) i (x-y) (f x-f y) (hstep x y hx hy)
  · intro x hx v i
    exact row_bound (B i) (J c) i v (rowMap (J x) v) (hJ x hx v)

theorem real_root (c : V ℝ) (B : Mat ℝ)
    (margin : ∀ i, |∑ k, B i k * raw c k| +
        (∑ j, |(if i=j then (10^40 : ℝ) else 0) - ∑ k, B i k * jac c k j|) +
        6 * (∑ k, |B i k|) < (10^40:ℝ)) :
    ∃ x, InBox c x ∧ f x = 0 ∧ Function.Injective (rowMap (jac x)) := by
  refine matrix_root c f jac B ?_ (f_err c) ?_
  · have eq (k : I) : 2 * f c k = raw c k := by unfold f; ring
    simpa only [eq] using margin
  · intro x hx v e
    exact jac_err c x hx v e

end G160
