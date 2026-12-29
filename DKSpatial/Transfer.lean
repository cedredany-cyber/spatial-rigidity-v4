module

public import DKSpatial.Space
public import DKSpatial.Special
public import DKSpatial.Pencil

@[expose] public section

namespace Upper
open Submodule

/-- All functions for which a linear pencil admits a witness. This is
    a subspace, so it suffices to find witnesses on generators. -/
private def admits (M : Submodule ℝ Fn) (R : ℝ → Submodule ℝ Fn)
    (E : Submodule ℝ Fn) : Submodule ℝ Fn where
  carrier := {x | ∃ y ∈ M, ∀ t : ℝ, y + t • x ∈ R t ⊔ E}
  zero_mem' := ⟨0, M.zero_mem, fun t => by simp⟩
  add_mem' := by
    rintro x z ⟨y, hy, hyt⟩ ⟨w, hw, hwt⟩
    refine ⟨y + w, M.add_mem hy hw, fun t => ?_⟩
    rw [smul_add, add_add_add_comm]
    exact (R t ⊔ E).add_mem (hyt t) (hwt t)
  smul_mem' := by
    rintro a x ⟨y, hy, hyt⟩
    refine ⟨a • y, M.smul_mem a hy, fun t => ?_⟩
    rw [smul_comm t a, ← smul_add]
    exact (R t ⊔ E).smul_mem a (hyt t)

/-- Relations obtained by multiplying each row by an admissible function. -/
private def rels (G : EqI → Fn) : Submodule ℝ Fn :=
  span ℝ {g | ∃ i e f, Bdd e f ∧ e + degR (spec i) ≤ (fun _ => 160) ∧ g = G i * f}

private theorem few_zeros (G : EqI → Fn) (E : Submodule ℝ Fn)
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E ≤ 160)
    (h : H (fun _ => 160) ≤ rels G ⊔ E)
    (q : Fin 161 → X) (hq : Function.Injective q)
    (hz : ∀ i j, G j (q i) = 0) : False := by
  let ev := LinearMap.funLeft ℝ ℝ q
  have hk : rels G ≤ ev.ker := by
    apply span_le.mpr
    rintro _ ⟨j, e, f, _, _, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change G j (q i) * f (q i) = 0
    rw [hz, zero_mul]
  have hs : E.map ev = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨f, hf, he⟩ := interpolate q hq g
    obtain ⟨r, hr, u, hu, rfl⟩ := mem_sup.mp (h hf)
    refine ⟨u, hu, ?_⟩
    have hg : ev (r + u) = g := funext he
    rwa [map_add, LinearMap.mem_ker.mp (hk hr), zero_add] at hg
  have hc := (Submodule.finrank_map_le ev E).trans hd
  rw [hs, finrank_top, Module.finrank_pi, Fintype.card_fin] at hc
  omega

/-- A spanning certificate for the special rows bounds the number of
    distinct common zeros along the pencil, outside finitely many parameters. -/
theorem transfer (F : X → Y) (hF : ∀ i, Bdd (degR (spec i)) (fun x => F x i))
    (tests : List Fn) (hc : tests.length = 160)
    (h : ∀ u : Fn →ₗ[ℝ] ℝ,
      (∀ i e f, Bdd e f → e + degR (spec i) ≤ (fun _ => 160) →
        u (valR (spec i) * f) = 0) →
      (∀ f ∈ tests, u f = 0) → ∀ f, Bdd (fun _ => 160) f → u f = 0) :
    ∃ s : Set ℝ, s.Finite ∧ ∀ t ∉ s, ∀ q : Fin 161 → X, Function.Injective q →
      (∀ i, F (q i) + t • special (q i) = 0) → False := by
  classical
  let E := span ℝ (tests.toFinset : Set Fn)
  let M := H (fun _ => 160)
  let G (t : ℝ) (i : EqI) : Fn := (fun x => F x i) + t • valR (spec i)
  let R (t : ℝ) := rels (G t)
  have hM : M ≤ rels (fun i => valR (spec i)) ⊔ E := by
    apply detect
    intro u hu
    apply h u
    · intro i e f hf hdeg
      exact hu _ (mem_sup_left (subset_span ⟨i, e, f, hf, hdeg, rfl⟩))
    · intro f hf
      exact hu _ (mem_sup_right (subset_span (List.mem_toFinset.mpr hf)))
  have ha : M ≤ admits M R E := by
    refine hM.trans (sup_le (span_le.mpr ?_) ?_)
    · rintro _ ⟨i, e, f, hf, hdeg, rfl⟩
      refine ⟨(fun x => F x i) * f, ((hF i).mul hf).mono ?_, fun t => ?_⟩
      · rwa [add_comm]
      · apply mem_sup_left
        apply subset_span
        refine ⟨i, e, f, hf, hdeg, ?_⟩
        simp only [G, add_mul, smul_mul_assoc]
    · intro f hf
      refine ⟨0, M.zero_mem, fun t => ?_⟩
      rw [zero_add]
      exact mem_sup_right (E.smul_mem t hf)
  have : FiniteDimensional ℝ M := Hfinite _
  have : FiniteDimensional ℝ E := by unfold E; infer_instance
  have hd : Module.finrank ℝ E ≤ 160 :=
    (finrank_span_finset_le_card tests.toFinset).trans
      (tests.toFinset_card_le.trans hc.le)
  obtain ⟨s, hs, ht⟩ := pencil M R E (fun f hf => ha hf)
  refine ⟨s, hs, fun t ht' q hq hz => ?_⟩
  exact few_zeros (G t) E hd (ht t ht') q hq (fun i j => congrFun (hz i) j)

end Upper
