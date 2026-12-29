module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace G160

local notation "V" => Fin 15 → ℝ
local notation "M" => Fin 15 → Fin 15 → ℝ

def rowMap (A : M) : V →ₗ[ℝ] V where
  toFun v i := ∑ k, A i k * v k
  map_add' v w := by
    funext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' t v := by
    funext j
    simp [Finset.mul_sum, mul_left_comm]

noncomputable def preMap (A : M) : V →ₗ[ℝ] V where
  toFun v i := (∑ k, A i k * v k) / (10^40 : ℝ)
  map_add' v w := by
    funext j
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' t v := by
    funext j
    simp [← mul_div_assoc, Finset.mul_sum, mul_left_comm]

private theorem weighted_bound (a u : V) (r : ℝ) (hu : ∀ j, |u j| ≤ r) :
    |∑ j, a j * u j| ≤ (∑ j, |a j|) * r := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)

/-- Transfer an absolute error estimate on the unpreconditioned equations
    to one row of the candidate fixed point map. -/
theorem row_bound (b : V) (J : M) (i : Fin 15) (v w : V)
    (h : ∀ k, |w k - ∑ j, J k j * v j| ≤ 6 * ‖v‖) :
    |v i - (∑ k, b k * w k) / (10^40 : ℝ)| ≤
    ((∑ j, |(if i=j then (10^40 : ℝ) else 0) - ∑ k, b k * J k j|) +
       6 * ∑ k, |b k|) / (10^40 : ℝ) * ‖v‖ := by
  let D : ℝ := 10^40
  have hp : 0 < D := by unfold D; positivity
  let a : V := fun j => (if i=j then D else 0) - ∑ k, b k * J k j
  let u : V := fun k => w k - ∑ j, J k j * v j
  have ha : |∑ j, a j * v j| ≤ (∑ j, |a j|) * ‖v‖ := by
    apply weighted_bound
    intro j
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v j
  have hb : |∑ k, b k * u k| ≤ (∑ k, |b k|) * (6 * ‖v‖) :=
    weighted_bound b u _ h
  have hsum : (∑ j, (∑ k, b k * J k j) * v j) =
      ∑ k, b k * ∑ j, J k j * v j := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hid : (∑ j, a j * v j) - (∑ k, b k * u k) =
      D * v i - ∑ k, b k * w k := by
    simp only [a, u, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    simp [ite_mul]
  have eq : v i - (∑ k, b k * w k) / D =
      ((∑ j, a j * v j) - (∑ k, b k * u k)) / D := by
    rw [hid, sub_div, mul_div_cancel_left₀ _ hp.ne']
  change |v i - (∑ k, b k * w k) / D| ≤ ((∑ j, |a j|) + 6 * ∑ k, |b k|) / D * ‖v‖
  rw [eq, abs_div, abs_of_pos hp, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  refine ((abs_sub _ _).trans (add_le_add ha hb)).trans ?_
  exact le_of_eq (by ring)
end G160
