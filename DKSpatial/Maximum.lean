module

public import DKSpatial.UpperBound

@[expose] public section

/-!
Sharp real count for the fixed labelled graph, modulo proper rigid motions.
Lengths vary freely in the upper bound. The lower bound, and the exhaustion
of all classes, use the same integer squared lengths as the original table.
-/
namespace G160

/-- Attainable sizes of separated regular families. The table of squared
    lengths is existentially quantified, and shared by the entire family. -/
def sizes : Set ℕ := {n | ∃ (L : Fin 18 → ℝ) (p : Fin n → Placement),
    (∀ e, 0 < L e) ∧ (∀ i, Function.Injective (p i)) ∧
    (∀ i e, len (p i) e = L e) ∧ (∀ i, OntoRates (p i)) ∧
    (∀ i j, i ≠ j → ¬ DirectMotion (p i) (p j))}

theorem maximum : IsGreatest sizes 160 := by
  constructor
  · obtain ⟨hg,p,hp,hs⟩ := principal
    refine ⟨fun e => ((bars18 e).2.2 : ℝ), p, ?_, fun i => (hp i).1, fun i => (hp i).2.1,
      fun i => (hp i).2.2.2.1, hs⟩
    intro e
    exact Nat.cast_pos.mpr (hg.2.2.2.1 e)
  · rintro n ⟨L,p,_,_,hl,hr,hi⟩
    exact upper_bound n p L hl hr hi

/-- Any real placement for this table has a unique class index, with no
    regularity, isolation or distinct-vertex assumption on that placement. -/
theorem exact_count :
    ∃ p : Fin 160 → Placement,
      (∀ a, MinimalFramework (p a)) ∧
      (∀ a b, a ≠ b → ¬ DirectMotion (p a) (p b)) ∧
      ∀ q : Placement, ExactLengths q → ∃! a, DirectMotion (p a) q := by
  obtain ⟨_,p,hp,hs⟩ := principal
  refine ⟨p,hp,hs,?_⟩
  intro q hq
  have hex : ∃ a, DirectMotion (p a) q := by
    by_contra hnone
    let r : Fin 161 → Placement := fun i =>
      if h : i.val < 160 then p ⟨i.val,h⟩ else q
    apply no_extra r _ (fun e => ((bars18 e).2.2 : ℝ))
    · intro i e
      dsimp [r]
      split
      · exact (hp _).2.1 e
      · exact hq e
    · intro i hi
      simp only [r, dite_eq_left hi]
      exact (hp _).2.2.2.1
    · intro i j hij hm
      dsimp [r] at hm
      split at hm <;> split at hm
      · exact hs _ _ (fun h => hij (Fin.ext (congrArg (fun x : Fin 160 => x.val) h))) hm
      · exact hnone ⟨_,hm⟩
      · exact hnone ⟨_,hm.symm⟩
      · omega
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,ha,fun b hb => ?_⟩
  by_contra hba
  exact hs b a hba (hb.trans ha.symm)

/-- Single audited entry point. -/
theorem certified :
    (Function.Bijective relabel ∧ (∀ e : Fin 18, (endpoints e).1 < (endpoints e).2) ∧
     Function.Injective endpoints ∧ (∀ e : Fin 18, 0 < (bars18 e).2.2) ∧
     (∀ i j : Node, hasBar i j ↔ indexedEdge 49724126 (relabel i) (relabel j) = true)) ∧
    IsGreatest sizes 160 ∧
    ∃ p : Fin 160 → Placement,
      (∀ a, MinimalFramework (p a)) ∧
      (∀ a b, a ≠ b → ¬ DirectMotion (p a) (p b)) ∧
      ∀ q : Placement, ExactLengths q → ∃! a, DirectMotion (p a) q :=
  ⟨principal.1, maximum, exact_count⟩

end G160
