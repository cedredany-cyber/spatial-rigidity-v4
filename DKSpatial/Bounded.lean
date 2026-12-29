module

public import DKSpatial.UpperBase

@[expose] public section

namespace Upper

theorem Bdd.mono {d e : Deg} {f : Fn} (hf : Bdd d f) (he : d ≤ e) : Bdd e f := by
  induction hf with
  | const _ r => exact .const _ r
  | add _ _ ih ik => exact .add (ih he) (ik he)
  | scale r _ ih => exact .scale r (ih he)
  | times b j h hle _ => exact .times b j h (hle.trans he)

theorem Bdd.mul {d e : Deg} {f g : Fn} (hf : Bdd d f) (hg : Bdd e g) :
    Bdd (d + e) (f * g) := by
  induction hf with
  | const d r => exact .scale r (hg.mono (by intro b; simp))
  | add _ _ ih ik =>
    rw [add_mul]
    exact .add ih ik
  | scale r _ ih =>
    rw [smul_mul_assoc]
    exact .scale r ih
  | times b j _ hle ih =>
    rw [mul_assoc]
    exact .times b j ih (by rw [add_right_comm]; exact add_le_add hle le_rfl)

theorem var_bdd (b : Bl) (j : Coord) : Bdd (wt b) (varF b j) := by
  have h : Bdd 0 (1 : Fn) := .const _ 1
  simpa only [mul_one] using Bdd.times (d := wt b) b j h (by simp)

theorem form_bdd (a : Fac) : Bdd (wt a.1) (form a) :=
  .add (.add (.add (.add (var_bdd a.1 0) (.scale (a.2 : ℝ) (var_bdd a.1 1)))
    (.scale ((a.2 : ℝ) ^ 2) (var_bdd a.1 2))) (.scale ((a.2 : ℝ) ^ 3) (var_bdd a.1 3)))
    (.const _ ((a.2 : ℝ) ^ 4))

end Upper
