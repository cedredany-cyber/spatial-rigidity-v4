module

public import DKSpatial.Base
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace G160

def sum15 (g : I → ℤ) : ℤ :=
  g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 +
  (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + g 14)))))))))))))

theorem sum15_eq (g : I → ℤ) : sum15 g = ∑ j : I, g j := by
  simp only [I, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def score (c b : V ℤ) (i : I) : ℤ :=
  |sum15 (fun k => b k * raw c k)| +
  sum15 (fun j => |(if i = j then (10^40 : ℤ) else 0) - sum15 (fun k => b k * jac c k j)|) +
  6 * sum15 (fun k => |b k|)

def test (c : V ℤ) (B : Mat ℤ) : Bool :=
  ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List I).all fun i => decide (score c (B i) i < 10^40)

theorem all_idx (c : V ℤ) (B : Mat ℤ) (h : test c B = true) (i : I) :
    score c (B i) i < 10^40 := by
  have hi : i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List I) := by
    fin_cases i <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

noncomputable def liftZ (c : V ℤ) : V ℝ := fun i => (c i : ℝ)
theorem cast_pos (c : V ℤ) (i : Node) (k : Ax) : ((pos c i k : ℤ) : ℝ) = pos (liftZ c) i k := by
  simp [pos, liftZ, apply_ite (Int.cast : ℤ → ℝ)]
theorem cast_dif (c : V ℤ) (i : I) (k : Ax) : ((dif c i k : ℤ) : ℝ) = dif (liftZ c) i k := by
  simp only [dif, Int.cast_sub, cast_pos]
theorem cast_coeff (i : I) (k : Ax) (j : I) :
    ((coeff i k j : ℤ) : ℝ) = coeff i k j := by
  simp [coeff, hit, apply_ite (Int.cast : ℤ → ℝ)]
theorem cast_raw (c : V ℤ) (e : I) : ((raw c e : ℤ) : ℝ) = raw (liftZ c) e := by
  simp only [raw, Int.cast_sub, Int.cast_add, Int.cast_pow, cast_dif,
    Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
theorem cast_jac (c : V ℤ) (e j : I) : ((jac c e j : ℤ) : ℝ) = jac (liftZ c) e j := by
  simp only [jac, Int.cast_add, Int.cast_mul, cast_dif, cast_coeff]
theorem lift_margin (c : V ℤ) (B : Mat ℤ) (h : test c B = true) (i : I) :
  |∑ k, (B i k : ℝ) * raw (liftZ c) k| +
  (∑ j, |(if i=j then (10^40 : ℝ) else 0) - ∑ k, (B i k : ℝ) * jac (liftZ c) k j|) +
  6 * (∑ k, |(B i k : ℝ)|) < (10^40:ℝ) := by
  have hm := (Int.cast_lt (R := ℝ)).mpr (all_idx c B h i)
  simpa only [score, sum15_eq, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_abs, Int.cast_sum, Int.cast_ofNat, Int.cast_zero, apply_ite (Int.cast : ℤ → ℝ),
    cast_raw, cast_jac] using hm
end G160
