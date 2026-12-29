module

public import DKSpatial.Base
public import DKSpatial.Scalar
public import DKSpatial.Analysis

@[expose] public section

/-! Exact linearization and uniform error bounds for the pinned bar equations. -/
namespace G160

private theorem hit_dot (v : V ℝ) (i : Node) (k : Ax) :
    (∑ j, hit i k j * v j) = vel v i k := by
  by_cases hi : i.val < 3
  · simp [hit, vel, hi]
  · simp [hit, vel, hi, ite_mul]

theorem jac_dot (c v : V ℝ) (e : I) :
    (∑ j, jac c e j * v j) =
      dif c e 0 * dv v e 0 + dif c e 1 * dv v e 1 + dif c e 2 * dv v e 2 := by
  have term (k : Ax) : (∑ j, dif c e k * coeff e k j * v j) =
      dif c e k * dv v e k := by
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [coeff, sub_mul, Finset.sum_sub_distrib, hit_dot, dv]
  simp only [jac, add_mul, Finset.sum_add_distrib, term]

private theorem pos_err (c x : V ℝ) (hx : InBox c x) (i : Node) (k : Ax) :
    |pos x i k - pos c i k| ≤ 1/2 := by
  by_cases h : i.val < 3
  · simp only [pos, ite_eq_left h, sub_self, abs_zero]
    norm_num
  · simpa only [pos, ite_eq_right h] using hx (idx i k)

private theorem dif_err (c x : V ℝ) (hx : InBox c x) (e : I) (k : Ax) :
    |dif x e k - dif c e k| ≤ 1 := by
  have hu := abs_le.mp (pos_err c x hx (bars e).1 k)
  have hv := abs_le.mp (pos_err c x hx (bars e).2.1 k)
  unfold dif
  rw [abs_le]
  constructor <;> linarith only [hu, hv]

private theorem vel_bound (v : V ℝ) (i : Node) (k : Ax) :
    |vel v i k| ≤ ‖v‖ := by
  by_cases h : i.val < 3
  · simp only [vel, ite_eq_left h, abs_zero]
    exact norm_nonneg _
  · rw [vel, ite_eq_right h, ← Real.norm_eq_abs]
    exact norm_le_pi_norm v _

private theorem dv_bound (v : V ℝ) (e : I) (k : Ax) :
    |dv v e k| ≤ 2 * ‖v‖ := by
  have hu := abs_le.mp (vel_bound v (bars e).1 k)
  have hv := abs_le.mp (vel_bound v (bars e).2.1 k)
  unfold dv
  rw [abs_le]
  constructor <;> linarith only [hu, hv]

private theorem pos_sub (x y : V ℝ) (i : Node) (k : Ax) :
    pos x i k - pos y i k = vel (x - y) i k := by
  by_cases h : i.val < 3 <;> simp [pos, vel, h]

private theorem dif_sub (x y : V ℝ) (e : I) (k : Ax) :
    dif x e k - dif y e k = dv (x - y) e k := by
  unfold dif dv
  rw [sub_sub_sub_comm, pos_sub, pos_sub]

theorem jac_err (c x : V ℝ) (hx : InBox c x) (v : V ℝ) (e : I) :
    |(∑ j, jac x e j * v j) - ∑ j, jac c e j * v j| ≤ 6 * ‖v‖ := by
  have h (k : Ax) := scalar_linear (dif x e k) (dif c e k) ‖v‖ (dv v e k)
    (norm_nonneg _) (dv_bound v e k) (dif_err c x hx e k)
  rw [jac_dot, jac_dot]
  convert scalar_three _ _ _ _ (h 0) (h 1) (h 2) using 2
  ring

theorem f_err (c x y : V ℝ) (hx : InBox c x) (hy : InBox c y) (e : I) :
    |(f x - f y) e - ∑ j, jac c e j * (x-y) j| ≤ 6 * ‖x - y‖ := by
  have h (k : Ax) := scalar_quadratic (dif x e k) (dif y e k) (dif c e k) ‖x-y‖
    (norm_nonneg _) (dif_err c x hx e k) (dif_err c y hy e k)
    (by rw [dif_sub]; exact dv_bound _ _ _)
  rw [jac_dot]
  simp only [Pi.sub_apply, f, raw, ← dif_sub]
  convert scalar_three _ _ _ _ (h 0) (h 1) (h 2) using 2
  ring

end G160

