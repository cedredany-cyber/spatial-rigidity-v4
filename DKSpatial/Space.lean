module

public import DKSpatial.Bounded

@[expose] public section

namespace Upper
open Submodule

/-- An upper bound obtained by forgetting which block supplied each factor. -/
private noncomputable def totalSpace : ℕ → Submodule ℝ Fn
  | 0 => ℝ ∙ (1 : Fn)
  | n+1 => (ℝ ∙ (1 : Fn)) ⊔ ⨆ b : Bl, ⨆ j : Coord,
      (totalSpace n).map (LinearMap.mulLeft ℝ (varF b j))

private theorem totalSpace_finite (n : ℕ) : FiniteDimensional ℝ (totalSpace n) := by
  induction n with
  | zero => rw [totalSpace]; infer_instance
  | succ n ih => rw [totalSpace]; infer_instance

private theorem mem_totalSpace {d : Deg} {f : Fn} (hf : Bdd d f) (n : ℕ)
    (hn : ∑ i, d i ≤ n) : f ∈ totalSpace n := by
  induction hf generalizing n with
  | const _ r =>
    have h : (fun _ : X => r) ∈ ℝ ∙ (1 : Fn) :=
      mem_span_singleton.mpr ⟨r, by ext; simp⟩
    cases n with
    | zero => exact h
    | succ n => rw [totalSpace]; exact mem_sup_left h
  | add _ _ ih ik => exact (totalSpace n).add_mem (ih n hn) (ik n hn)
  | scale r _ ih => exact (totalSpace n).smul_mem r (ih n hn)
  | @times d e b j f _ hle ih =>
    have h : (∑ i, (e i + wt b i)) ≤ n :=
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)).trans hn
    simp only [Finset.sum_add_distrib, wt, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [totalSpace]
      apply mem_sup_right
      apply mem_iSup_of_mem b
      apply mem_iSup_of_mem j
      exact ⟨f, ih n (by omega), rfl⟩

theorem Hfinite (d : Deg) : FiniteDimensional ℝ (H d) := by
  have := totalSpace_finite (∑ i, d i)
  apply Submodule.finiteDimensional_of_le (S₂ := totalSpace (∑ i, d i))
  exact fun _ hf => mem_totalSpace (d := d) hf _ le_rfl

/-- Normalize a coordinate separating two points. -/
private theorem separator (x y : X) (h : x ≠ y) :
    ∃ f : Fn, Bdd (fun _ => 1) f ∧ f x = 1 ∧ f y = 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  have hv : Bdd (fun _ => 1) (varF b j) :=
    (var_bdd b j).mono (by intro i; simp [wt]; split <;> simp)
  refine ⟨_, .scale (x b j - y b j)⁻¹ (.add hv (.const _ (-y b j))), ?_, ?_⟩
  · exact inv_mul_cancel₀ (sub_ne_zero.mpr hj)
  · simp [varF]

private theorem prod_separators {ι : Type} (s : Finset ι) (f : ι → Fn)
    (hf : ∀ i, Bdd (fun _ => 1) (f i)) :
    Bdd (fun _ => s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .const _ 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm]
    exact ih.mul (hf i)

private theorem lagrange {n : ℕ} (p : Fin (n+1) → X) (hi : Function.Injective p)
    (i : Fin (n+1)) :
    ∃ f : Fn, Bdd (fun _ => n) f ∧ f (p i) = 1 ∧ ∀ j, j ≠ i → f (p j) = 0 := by
  have hex (j : Fin (n+1)) :
      ∃ f : Fn, Bdd (fun _ => 1) f ∧ f (p i) = 1 ∧ (j ≠ i → f (p j) = 0) := by
    by_cases h : j = i
    · exact ⟨_, .const _ 1, rfl, fun hn => False.elim (hn h)⟩
    obtain ⟨f, hf, h1, h0⟩ := separator (p i) (p j) (hi.ne (Ne.symm h))
    exact ⟨f, hf, h1, fun _ => h0⟩
  choose q hq h1 h0 using hex
  refine ⟨∏ j ∈ Finset.univ.erase i, q j, ?_, ?_, ?_⟩
  · simpa only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel] using prod_separators (Finset.univ.erase i) q hq
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_one fun j _ => h1 j
  · intro j hj
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (h0 j hj)

theorem interpolate (p : Fin 161 → X) (hi : Function.Injective p) (g : Fin 161 → ℝ) :
    ∃ f : Fn, Bdd (fun _ => 160) f ∧ ∀ i, f (p i) = g i := by
  choose q hq h1 h0 using lagrange (n := 160) p hi
  refine ⟨∑ j, g j • q j, ?_, ?_⟩
  · exact (H (fun _ => 160)).sum_mem fun j _ => Bdd.scale (g j) (hq j)
  · intro i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [h1]
    · intro j _ hj
      simp [h0 j i hj.symm]
    · simp

end Upper
