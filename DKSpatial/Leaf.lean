module

public import DKSpatial.Bounded
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace Upper

private theorem balanced_of_le_four (l : List Fac) (hl : l.length = 20)
    (h : ∀ b : Bl, (l.map Prod.fst).count b ≤ 4) :
    ∀ b : Bl, (l.map Prod.fst).count b = 4 := by
  have total (m : List Bl) : ∑ b : Bl, m.count b = m.length := by
    induction m with
    | nil => simp
    | cons a m ih => simp [List.count_cons, Finset.sum_add_distrib, ih]
  have he : ∑ b : Bl, (l.map Prod.fst).count b = ∑ _ : Bl, (4 : ℕ) := by
    simp [total, hl, Bl]
  exact fun b => (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp he b (Finset.mem_univ _)

open Polynomial in
private theorem tag_poly_zero (l : List Fac) (hn : l.Nodup) (b : Bl)
    (p : Polynomial ℝ) (hev : ∀ t : ℕ, (b,t) ∈ l → p.eval (t : ℝ) = 0)
    (hdeg : p.natDegree < (l.map Prod.fst).count b) : p = 0 := by
  let m := l.filter (fun a => a.1 == b)
  have hm (i : Fin m.length) : m.get i ∈ l ∧ (m.get i).1 = b := by
    simpa only [beq_iff_eq] using List.mem_filter.mp (m.get_mem i)
  have hnd : m.Nodup := hn.filter _
  let f : Fin m.length → ℝ := fun i => ((m.get i).2 : ℝ)
  have hf : Function.Injective f := by
    intro i j hij
    exact hnd.get_inj_iff.mp
      (Prod.ext ((hm i).2.trans (hm j).2.symm) (Nat.cast_injective (R := ℝ) hij))
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf
  · intro i
    apply hev
    rw [← (hm i).2]
    exact (hm i).1
  · rw [Fintype.card_fin]
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at hdeg
    exact hdeg

open Polynomial in
private theorem leaf_step (l : List Fac) (hn : l.Nodup)
    (u : Fn →ₗ[ℝ] ℝ) (b : Bl) (f : Fn)
    (h : ∀ t : ℕ, (b,t) ∈ l → u (form (b,t) * f) = 0)
    (hc : 4 < (l.map Prod.fst).count b ∨ (3 < (l.map Prod.fst).count b ∧ u f = 0)) :
    u f = 0 ∧ ∀ j : Coord, u (varF b j * f) = 0 := by
  let a := fun j : Coord => u (varF b j * f)
  let q := C (a 0) + C (a 1) * Polynomial.X ^ 1 + C (a 2) * Polynomial.X ^ 2 +
    C (a 3) * Polynomial.X ^ 3
  let p := q + C (u f) * Polynomial.X ^ 4
  have hq : q.natDegree ≤ 3 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · simp
        · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have hp : p = 0 := by
    apply tag_poly_zero l hn b
    · intro t ht
      have hh := h t ht
      have hform : form (b,t) = varF b 0 + (t : ℝ) • varF b 1 + (t : ℝ)^2 • varF b 2 +
          (t : ℝ)^3 • varF b 3 + (t : ℝ)^4 • (1 : Fn) := by
        ext x
        simp [form, varF]
      rw [hform] at hh
      simp only [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul] at hh
      simpa only [p, q, a, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_one, mul_comm]
        using hh
    · rcases hc with h5 | ⟨h4, hf⟩
      · exact lt_of_le_of_lt (natDegree_add_le_of_degree_le (hq.trans (by decide : 3 ≤ 4))
          ((natDegree_C_mul_le _ _).trans (by simp))) h5
      · simpa [p, hf] using lt_of_le_of_lt hq h4
  constructor
  · simpa [p, q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] using
      congrArg (fun r : Polynomial ℝ => r.coeff 4) hp
  · intro j
    have hj := congrArg (fun r : Polynomial ℝ => r.coeff j.val) hp
    fin_cases j <;> simpa [p, q, a, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] using hj

/-- For a block with at least five tags the functional kills the entire
    budget. In the induction, factors from other blocks accumulate in g. -/
private theorem leaf_five (l : List Fac) (hn : l.Nodup) (d : Deg) (b : Bl)
    (hd : 1 ≤ d b) (u : Fn →ₗ[ℝ] ℝ)
    (hu : ∀ a ∈ l, ∀ e f, Bdd e f → e + wt a.1 ≤ d → u (form a * f) = 0)
    (h5 : 4 < (l.map Prod.fst).count b) : ∀ f, Bdd d f → u f = 0 := by
  have step {e : Deg} {f : Fn} (hf : Bdd e f) (he : e + wt b ≤ d) :
      u f = 0 ∧ ∀ j, u (varF b j * f) = 0 :=
    leaf_step l hn u b f (fun t ht => hu (b,t) ht e f hf he) (.inl h5)
  have aux {e : Deg} {f : Fn} (hf : Bdd e f) :
      ∀ {k : Deg} {g : Fn}, Bdd k g → k b = 0 → e + k ≤ d → u (f * g) = 0 := by
    induction hf with
    | const e r =>
      intro k g hg hk he
      have hkb : k + wt b ≤ d := by
        intro c
        by_cases hc : c = b
        · simpa [hc, wt, hk] using hd
        · simpa [wt, hc] using (Nat.le_add_left (k c) (e c)).trans (he c)
      change u (r • g) = 0
      rw [map_smul, (step hg hkb).1, smul_zero]
    | add _ _ ih ih' =>
      intro k g hg hk he
      rw [add_mul, map_add, ih hg hk he, ih' hg hk he, add_zero]
    | scale r _ ih =>
      intro k g hg hk he
      rw [smul_mul_assoc, map_smul, ih hg hk he, smul_zero]
    | @times e e' c j f hf hle ih =>
      intro k g hg hk he
      have hh : e' + wt c + k ≤ d := (add_le_add hle le_rfl).trans he
      by_cases hc : c = b
      · subst c
        rw [mul_assoc]
        rw [add_right_comm] at hh
        exact (step (hf.mul hg) hh).2 j
      · rw [mul_assoc, mul_left_comm]
        exact ih ((var_bdd c j).mul hg) (by simp [hk, wt, Ne.symm hc]) (by
          rw [← add_assoc]
          exact hh)
  intro f hf
  simpa only [mul_one] using aux hf (g := 1) (k := 0) (.const _ 1) rfl (by simp)

/-- The twenty distinct factors either use four tags in every block or at
    least five in one of them. -/
theorem leaf (l : List Fac) (hn : l.Nodup) (hl : l.length = 20) (d : Deg)
    (hd : ∀ b, 1 ≤ d b) (u : Fn →ₗ[ℝ] ℝ)
    (hu : ∀ a ∈ l, ∀ e f, Bdd e f → e + wt a.1 ≤ d → u (form a * f) = 0)
    (h1 : ((∀ b : Bl, (l.map Prod.fst).count b = 4) → u 1 = 0)) :
    ∀ f, Bdd d f → u f = 0 := by
  by_cases h5 : ∃ b : Bl, 4 < (l.map Prod.fst).count b
  · obtain ⟨b, hb⟩ := h5
    exact leaf_five l hn d b (hd b) u hu hb
  have h4 := balanced_of_le_four l hl (fun b => le_of_not_gt (fun h => h5 ⟨b,h⟩))
  have aux {e : Deg} {f : Fn} (hf : Bdd e f) (he : e ≤ d) : u f = 0 := by
    induction hf with
    | const _ r =>
      have hr : (fun _ : Upper.X => r) = r • (1 : Fn) := by ext; simp
      rw [hr, map_smul, h1 h4, smul_zero]
    | add _ _ ih ih' => rw [map_add, ih he, ih' he, add_zero]
    | scale r _ ih => rw [map_smul, ih he, smul_zero]
    | @times e e' b j f hf hle ih =>
      have hh := hle.trans he
      have hfd := ih (fun c => (Nat.le_add_right _ _).trans (hh c))
      exact (leaf_step l hn u b f (fun t ht => hu (b,t) ht _ _ hf hh)
        (.inr ⟨by rw [h4]; decide, hfd⟩)).2 j
  exact fun _ hf => aux hf le_rfl

end Upper
