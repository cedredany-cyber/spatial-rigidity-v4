module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace G160

theorem scalar_linear (a c u v : ℝ) (_hu : 0 ≤ u) (hv : |v| ≤ 2*u)
    (ha : |a - c| ≤ 1) : |a*v - c*v| ≤ 2*u := by
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul ha hv (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

theorem scalar_quadratic (a b c u : ℝ) (hu : 0 ≤ u)
    (ha : |a-c| ≤ 1) (hb : |b-c| ≤ 1) (hab : |a-b| ≤ 2*u) :
    |(a^2-b^2)/2 - c*(a-b)| ≤ 2*u := by
  have hm : |(a+b)/2 - c| ≤ 1 := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  rw [show (a^2-b^2)/2 = (a+b)/2 * (a-b) by ring]
  exact scalar_linear _ _ _ _ hu hab hm

theorem scalar_three (a b c u : ℝ) (ha : |a| ≤ 2*u)
    (hb : |b| ≤ 2*u) (hc : |c| ≤ 2*u) : |a+b+c| ≤ 6*u := by
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

end G160

