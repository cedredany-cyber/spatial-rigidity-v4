module

public import DKSpatial.Persist
public import DKSpatial.SystemDegree
public import DKSpatial.Transfer
public import DKSpatial.Split
public import DKSpatial.PinAll
public import DKSpatial.LiftAll

@[expose] public section

/-! A real, affine upper bound. Only the first 160 points have to be simple.
    The extra point is kept fixed during a translated perturbation. -/
namespace Upper
private theorem form_smooth (a : Fac) : ContDiff ℝ 1 (form a) := by
  have hc (j : Coord) : ContDiff ℝ 1 (varF a.1 j) :=
    (contDiff_apply ℝ (fun _ : Coord => ℝ) j).comp
      (contDiff_apply ℝ (fun _ : Bl => Coord → ℝ) a.1)
  exact ((((hc 0).add (contDiff_const.mul (hc 1))).add (contDiff_const.mul (hc 2))).add
    (contDiff_const.mul (hc 3))).add contDiff_const

theorem special_smooth : ContDiff ℝ 1 special := by
  have hr (r : Row) : ContDiff ℝ 1 (valR r) := by
    rcases r with ⟨a,_|b⟩
    · exact form_smooth a
    · exact (form_smooth a).mul (form_smooth b)
  exact contDiff_pi.mpr (fun i => hr (spec i))

theorem exclude_extra (F : X → Y) (hF : ∀ i, Bdd (degR (spec i)) (fun x => F x i))
    (p : Fin 161 → X) (hi : Function.Injective p) (hz : ∀ i, F (p i) = 0)
    (hr : ∀ i : Fin 161, i.val < 160 → ∃ A : X →L[ℝ] Y,
      HasStrictFDerivAt F A (p i) ∧ Function.Injective A) : False := by
  obtain ⟨z,hz'⟩ := special_zero
  obtain ⟨tests,hc,h⟩ := test_bound
  obtain ⟨s,hs,hh⟩ := transfer (fun x => F (x + (p 160 - z)))
    (fun i => (hF i).shift _) tests hc h
  obtain ⟨t,ht,q,hq,hq'⟩ := persistence_extra F special p hi hz hr special_smooth z hz' s hs
  exact hh t ht q hq hq'
end Upper

namespace G160

/-- For any squared lengths on the graph, 160 distinct regular classes
    leave no room for any other placement, even a singular one. -/
theorem no_extra (p : Fin 161 → Placement)
    (hi : ∀ i j, i ≠ j → ¬ DirectMotion (p i) (p j))
    (L : Fin 18 → ℝ) (hl : ∀ i e, len (p i) e = L e)
    (hr : ∀ i : Fin 161, i.val < 160 → OntoRates (p i)) : False := by
  obtain ⟨q,hq,ha,hql,hqr⟩ := pin_all p hi L hl hr
  obtain ⟨x,hx,hxl,hxr⟩ := Upper.lift_all q hq ha L hql hqr
  exact Upper.exclude_extra _ (Upper.system_bdd _ _) x hx hxl hxr

/-- Universal upper bound for regular real placements modulo direct motions. -/
theorem upper_bound (n : ℕ) (p : Fin n → Placement)
    (L : Fin 18 → ℝ) (hl : ∀ i e, len (p i) e = L e)
    (hr : ∀ i, OntoRates (p i))
    (hi : ∀ i j, i ≠ j → ¬ DirectMotion (p i) (p j)) : n ≤ 160 := by
  by_contra hn
  let f : Fin 161 → Fin n := fun i => ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
  exact no_extra (fun i => p (f i)) (fun i j h => hi _ _ (hf.ne h)) L
    (fun i => hl _) (fun i _ => hr _)

end G160
