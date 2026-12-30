module
public import Geometrie

@[expose] public section
namespace CertificatCommun.Entier
set_option maxHeartbeats 2400000
variable {n k m : ℕ}

def AtLeast (u v : Ext n k) (s : Fin n → ℝ) (N : ℕ) : Prop :=
  (∀ i, 0 < s i) ∧
  ∃ p : Fin N → Placement k,
    (∀ i, Function.Injective (p i)) ∧
    (∀ i e, dist2 u v (p i) e = s e) ∧
    (∀ i, Function.Surjective (rate u v (p i))) ∧
    (∀ i j, i ≠ j → ¬ Repere.DirectMotion (p i) (p j))

theorem scaled_result (u v : Ext n k) (s : ZV n) (D : ℝ) (hD : 0 < D)
    (h : realised u v s m) :
    AtLeast u v (fun e => (s e : ℝ) / D^2) (2*m) := by
  obtain ⟨hs,p,hi,hd,hr,hf⟩ := h
  let I : Fin (2*m) ≃ Bool × Fin m := Fintype.equivOfCardEq (by simp)
  have dn := ne_of_gt hD
  let q : Fin (2*m) → Placement k := fun i j r => p (I i) j r / D
  refine ⟨fun i => div_pos (Int.cast_pos.mpr (hs i)) (by positivity), q, ?_, ?_, ?_, ?_⟩
  · intro i j l he
    apply hi (I i)
    funext r
    have e := congrFun he r
    exact (div_left_inj₀ dn).mp e
  · intro i e
    change dist2 u v (q i) e = (s e : ℝ) / D^2
    rw [← hd (I i) e]
    simp only [dist2, q, ← sub_div, div_pow]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  · intro i y
    obtain ⟨w, hw⟩ := hr (I i) y
    refine ⟨fun j r => D * w j r, ?_⟩
    rw [← hw]
    funext e
    simp only [rate, q]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [← sub_div, ← mul_sub]
    field_simp
  · intro i j hij hm
    obtain ⟨A,t,ho,hdet,he⟩ := hm
    apply hf _ _ (I.injective.ne hij)
    refine ⟨A, fun r => D * t r, ho, hdet, ?_⟩
    intro l r
    have H := he l r
    simp only [q] at H
    field_simp at H
    linarith only [H]

theorem original_metric (u v : Ext n k) (s z : ZV n) (D Q : ℤ)
    (hD : 0 < D) (hq : 0 < Q) (eq : ∀ i, s i * Q = z i * D^2)
    (h : realised u v s m) :
    AtLeast u v (fun e => (z e : ℝ) / (Q : ℝ)) (2*m) := by
  have hd : (0 : ℝ) < D := Int.cast_pos.mpr hD
  have hq' : (0 : ℝ) < Q := Int.cast_pos.mpr hq
  have he : (fun i => (s i : ℝ) / (D : ℝ)^2) = (fun i => (z i : ℝ) / (Q : ℝ)) := by
    funext i
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    have e := congrArg (Int.cast : ℤ → ℝ) (eq i)
    simpa only [Int.cast_mul,Int.cast_pow] using e
  rw [← he]
  exact scaled_result u v s (D : ℝ) hd h

end CertificatCommun.Entier

