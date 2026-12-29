module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A coordinatewise Banach fixed-point criterion for the 15 pinned variables.
    The norm on the Cartesian product is the supremum norm. -/
namespace G160
open scoped NNReal
local notation "V₁₅" => (Fin 15 → ℝ)

theorem box_fixed_unique (c : V₁₅) (T : V₁₅ → V₁₅) (e : Fin 15 → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hm : ∀ i, |T c i - c i| + e i * (1/2) < 1/2)
    (hl : ∀ x y : V₁₅, (∀ j, |x j - c j| ≤ 1/2) → (∀ j, |y j - c j| ≤ 1/2) →
      ∀ i, |T x i - T y i| ≤ e i * ‖x - y‖) :
    ∃! x : V₁₅, (∀ j, |x j - c j| ≤ 1/2) ∧ T x = x := by
  let s := Metric.closedBall c (1/2)
  have hr : (0:ℝ) ≤ 1/2 := by linarith
  have hbox (x : V₁₅) : x ∈ s ↔ ∀ j, |x j - c j| ≤ 1/2 := by
    simp only [s, Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq]
  have hc : c ∈ s := Metric.mem_closedBall_self hr
  have hmap : Set.MapsTo T s s := by
    intro x hx
    apply (hbox _).2
    intro i
    have hu : ‖x - c‖ ≤ 1/2 := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hx
    have hv := (hl x c ((hbox x).1 hx) ((hbox _).1 hc) i).trans
      (mul_le_mul_of_nonneg_left hu (he i))
    have ht := dist_triangle (T x i) (T c i) (c i)
    simp only [Real.dist_eq] at ht
    linarith only [ht, hv, hm i]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  let K : ℝ≥0 := ⟨e k, he k⟩
  have hlt : K < 1 := by
    change e k < (1:ℝ)
    linarith only [hm k, abs_nonneg (T c k - c k)]
  have hcon : ContractingWith K (hmap.restrict T s s) := by
    refine ⟨hlt, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ e k * dist x.val y.val
    apply (dist_pi_le_iff (mul_nonneg (he k) dist_nonneg)).2
    intro i
    rw [Real.dist_eq, dist_eq_norm]
    exact (hl _ _ ((hbox _).1 x.property) ((hbox _).1 y.property) i).trans
      (mul_le_mul_of_nonneg_right (hk i (Finset.mem_univ _)) (norm_nonneg _))
  have hs : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨x, hx, ht, _⟩ := ContractingWith.exists_fixedPoint' hs hmap hcon hc (edist_ne_top _ _)
  refine ⟨x, ⟨(hbox _).1 hx, ht⟩, ?_⟩
  intro y hy
  have y' : y ∈ s := (hbox y).2 hy.1
  have hx' : Function.IsFixedPt (hmap.restrict T s s) ⟨x, hx⟩ := Subtype.ext ht
  have hy' : Function.IsFixedPt (hmap.restrict T s s) ⟨y, y'⟩ := Subtype.ext hy.2
  exact congrArg Subtype.val (hcon.fixedPoint_unique' hy' hx')

theorem box_fixed (c : V₁₅) (T : V₁₅ → V₁₅) (e : Fin 15 → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hm : ∀ i, |T c i - c i| + e i * (1/2) < 1/2)
    (hl : ∀ x y : V₁₅, (∀ j, |x j - c j| ≤ 1/2) → (∀ j, |y j - c j| ≤ 1/2) →
      ∀ i, |T x i - T y i| ≤ e i * ‖x - y‖) :
    ∃ x : V₁₅, (∀ j, |x j - c j| ≤ 1/2) ∧ T x = x :=
  (box_fixed_unique c T e he hm hl).exists

end G160
