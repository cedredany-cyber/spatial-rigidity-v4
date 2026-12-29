module

public import DKSpatial.Base

@[expose] public section

namespace G160

private def collapse (i j k : Node) : Node := if k = i then j else k

private def incompatible (i j : Node) (e f : Fin 18) : Prop :=
  (bars18 e).2.2 ≠ (bars18 f).2.2 ∧
   ((collapse i j (bars18 e).1 = collapse i j (bars18 f).1 ∧
     collapse i j (bars18 e).2.1 = collapse i j (bars18 f).2.1) ∨
    (collapse i j (bars18 e).1 = collapse i j (bars18 f).2.1 ∧
     collapse i j (bars18 e).2.1 = collapse i j (bars18 f).1))

private instance (i j : Node) (e f : Fin 18) : Decidable (incompatible i j e f) := by
  unfold incompatible
  infer_instance

/- Each pair of vertices is distinguished by two specified edges with
    unequal lengths and a common neighbour. -/
set_option maxHeartbeats 3000000 in
private theorem distinguished : ∀ i j : Node, i ≠ j →
    ∃ e f : Fin 18, incompatible i j e f := by
  decide +kernel

private def sq (a b : Ax → ℝ) : ℝ :=
  (a 0 - b 0)^2 + (a 1 - b 1)^2 + (a 2 - b 2)^2

private theorem sq_symm (a b : Ax → ℝ) : sq a b = sq b a := by
  unfold sq
  ring

theorem fits_injective {p : Node → Ax → ℝ} (h : Fits p) : Function.Injective p := by
  intro i j hij
  by_contra hn
  obtain ⟨e, f, hne, hpair⟩ := distinguished i j hn
  have preserve (k : Node) : p (collapse i j k) = p k := by
    unfold collapse
    split
    · subst k
      exact hij.symm
    · rfl
  have eq {a b : Node} (hab : collapse i j a = collapse i j b) : p a = p b :=
    (preserve a).symm.trans ((congrArg p hab).trans (preserve b))
  have hs : sq (p (bars18 e).1) (p (bars18 e).2.1) =
            sq (p (bars18 f).1) (p (bars18 f).2.1) := by
    rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [eq ha, eq hb]
    · rw [eq ha, eq hb, sq_symm]
  unfold sq at hs
  rw [h e, h f] at hs
  have hbad : ((bars18 e).2.2 : ℝ) = ((bars18 f).2.2 : ℝ) :=
    mul_right_cancel₀ (by norm_num : (1000000000000000000:ℝ) ≠ 0) hs
  apply hne
  exact_mod_cast hbad

end G160

