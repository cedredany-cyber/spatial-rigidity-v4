module

public import DKSpatial.Leaf
public import DKSpatial.Special

@[expose] public section

/-!
Bound the dimension of polynomial functions modulo multiples of the equations
of the split system. A linear functional on the quotient by A*B induces a
functional modulo B by multiplication by A. Once this induced functional
vanishes, the original one descends to the quotient by A. We keep the block
degrees throughout, including in the overloaded leaves.
-/
namespace Upper
noncomputable section

private def kills (u : Fn →ₗ[ℝ] ℝ) (d : Deg) (a : Fn) (w : Deg) : Prop :=
  ∀ e f, Bdd e f → e + w ≤ d → u (a * f) = 0

private theorem pass_down {u : Fn →ₗ[ℝ] ℝ} {d : Deg} {a : Fn} {w : Deg}
    (h : kills u d a w) (b : Fac) (hb : wt b.1 ≤ d) :
    kills (u.comp (LinearMap.mulLeft ℝ (form b))) (d - wt b.1) a w := by
  intro e f hf he
  change u (form b * (a * f)) = 0
  rw [mul_left_comm]
  apply h _ _ ((form_bdd b).mul hf)
  rw [add_assoc, add_comm (wt _)]
  exact fun i => (le_tsub_iff_right (hb i)).mp (he i)

private theorem split_tests (rs : List Row) (l : List Fac)
    (hn : (l ++ rs.flatMap tags).Nodup) (hl : rs.length + l.length = 20)
    (d : Deg) (hd : ∀ b, rs.length + 1 ≤ d b) :
    ∃ tests : List Fn, tests.length = branches rs (l.map Prod.fst) ∧
      ∀ u : Fn →ₗ[ℝ] ℝ,
      (∀ a ∈ l, kills u d (form a) (wt a.1)) →
      (∀ r ∈ rs, kills u d (valR r) (degR r)) →
      (∀ f ∈ tests, u f = 0) → ∀ f, Bdd d f → u f = 0 := by
  induction rs generalizing l d with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil, List.length_nil, zero_add] at hn hl hd
    refine ⟨List.replicate (branches [] (l.map Prod.fst)) (1 : Fn), List.length_replicate, ?_⟩
    intro u hu _ ht
    apply leaf l hn hl d hd u hu
    intro hbal
    exact ht 1 (by simp [branches, hbal])
  | cons r rs ih =>
    rcases r with ⟨a, _|b⟩
    · change (l ++ a :: rs.flatMap tags).Nodup at hn
      obtain ⟨s,hs,us⟩ := ih (a::l) (List.perm_middle.nodup hn)
        (by simp only [List.length_cons] at hl ⊢; omega) d
        (by intro j; specialize hd j; simp only [List.length_cons] at hd; omega)
      refine ⟨s,hs,?_⟩
      intro u hl' hr ht
      apply us u _ (fun r h => hr r (List.mem_cons_of_mem _ h)) ht
      exact List.forall_mem_cons.mpr ⟨hr _ List.mem_cons_self,hl'⟩
    · change (l ++ a :: b :: rs.flatMap tags).Nodup at hn
      have hna : ((a::l) ++ rs.flatMap tags).Nodup :=
        List.perm_middle.nodup (hn.sublist (((List.Sublist.refl _).cons b |>.cons_cons a).append_left l))
      have hnb : ((b::l) ++ rs.flatMap tags).Nodup :=
        List.perm_middle.nodup (hn.sublist (((List.Sublist.refl _).cons a).append_left l))
      have ha : wt a.1 ≤ d := by
        intro j
        specialize hd j
        simp only [List.length_cons] at hd
        simp only [wt]
        split <;> omega
      obtain ⟨s,hs,us⟩ := ih (a::l) hna
        (by simp only [List.length_cons] at hl ⊢; omega) d
        (by intro j; specialize hd j; simp only [List.length_cons] at hd; omega)
      obtain ⟨t,ht,ut⟩ := ih (b::l) hnb
        (by simp only [List.length_cons] at hl ⊢; omega) (d - wt a.1)
        (by intro j; specialize hd j; simp only [List.length_cons] at hd
            simp only [Pi.sub_apply, wt]; split <;> omega)
      refine ⟨s ++ t.map (form a * ·), ?_, ?_⟩
      · rw [List.length_append, List.length_map, hs, ht]
        rfl
      intro u hu hr htest
      have hv : ∀ f, Bdd (d - wt a.1) f → u (form a * f) = 0 := by
        apply ut (u.comp (LinearMap.mulLeft ℝ (form a)))
        · refine List.forall_mem_cons.mpr ⟨?_,fun c h => pass_down (hu c h) a ha⟩
          intro e f hf he
          change u (form a * (form b * f)) = 0
          rw [← mul_assoc]
          apply hr _ List.mem_cons_self e f hf
          change e + (wt a.1 + wt b.1) ≤ d
          rw [add_comm (wt a.1), ← add_assoc]
          exact fun i => (le_tsub_iff_right (ha i)).mp (he i)
        · exact fun r h => pass_down (hr r (List.mem_cons_of_mem _ h)) a ha
        · intro f h
          exact htest _ (List.mem_append_right _ (List.mem_map_of_mem h))
      apply us u _ (fun r h => hr r (List.mem_cons_of_mem _ h))
        (fun f h => htest _ (List.mem_append_left _ h))
      refine List.forall_mem_cons.mpr ⟨?_,hu⟩
      intro e f hf he
      exact hv f (hf.mono (fun i => le_tsub_of_add_le_right (he i)))

theorem test_bound :
    ∃ tests : List Fn, tests.length = 160 ∧
    ∀ u : Fn →ₗ[ℝ] ℝ, (∀ i e f, Bdd e f → e + degR (spec i) ≤ (fun _ => 160) →
      u (valR (spec i) * f) = 0) → (∀ f ∈ tests, u f = 0) →
      ∀ f, Bdd (fun _ => 160) f → u f = 0 := by
  obtain ⟨s,hs,us⟩ := split_tests rows [] distinct_tags
    (by simp [rows_len]) (fun _ => 160) (by simp [rows_len])
  refine ⟨s, hs.trans count_branches, ?_⟩
  intro u hu ht
  apply us u (by simp) _ ht
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact hu i

end
end Upper
