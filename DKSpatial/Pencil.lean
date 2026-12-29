module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace Upper

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Linear functionals vanishing on a subspace detect membership in it. -/
theorem detect (H K : Submodule ℝ V)
    (h : ∀ u : V →ₗ[ℝ] ℝ, (∀ v ∈ K, u v = 0) → ∀ v ∈ H, u v = 0) : H ≤ K := by
  intro v hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff K v).mp
  intro u hu
  exact h u ((Submodule.mem_dualAnnihilator u).mp hu) v hv

/-- Choose witnesses on a basis of H and extend linearly to T. The pencil
    T + t I maps into R t + E, and is onto H except at finitely many t. -/
theorem pencil (H : Submodule ℝ V) [FiniteDimensional ℝ H]
    (R : ℝ → Submodule ℝ V) (E : Submodule ℝ V)
    (h : ∀ x ∈ H, ∃ y ∈ H, ∀ t : ℝ, y + t • x ∈ R t ⊔ E) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ t ∉ s, H ≤ R t ⊔ E := by
  let b := Module.Free.chooseBasis ℝ H
  have hb (i : Module.Free.ChooseBasisIndex ℝ H) :
      ∃ y : H, ∀ t : ℝ, (y : V) + t • (b i : V) ∈ R t ⊔ E := by
    obtain ⟨y, hy, hyt⟩ := h (b i) (b i).property
    exact ⟨⟨y, hy⟩, hyt⟩
  let T : Module.End ℝ H := b.constr ℝ fun i => (hb i).choose
  refine ⟨_, T.finite_hasEigenvalue.image (fun a => -a), ?_⟩
  intro t ht
  have he : ¬ T.HasEigenvalue (-t) := fun he => ht ⟨-t, he, neg_neg t⟩
  let F : Module.End ℝ H := T + t • 1
  have hsurj : Function.Surjective F := by
    apply LinearMap.surjective_of_injective
    rw [← LinearMap.ker_eq_bot]
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, not_ne_iff] at he
    have hf : F = T - (-t) • 1 := by
      ext x
      simp [F]
    rw [hf]
    exact he

  have hspan : Submodule.span ℝ (Set.range b) ≤
      (R t ⊔ E).comap (H.subtype.comp F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ↑(T (b i)) + t • (b i : V) ∈ R t ⊔ E
    rw [show T (b i) = (hb i).choose from b.constr_basis ℝ _ i]
    exact (hb i).choose_spec t
  rw [b.span_eq] at hspan
  intro x hx
  obtain ⟨z, hz⟩ := hsurj ⟨x, hx⟩
  have hz' : (F z : V) ∈ R t ⊔ E := hspan (Submodule.mem_top (x := z))
  rwa [hz] at hz'

end Upper
