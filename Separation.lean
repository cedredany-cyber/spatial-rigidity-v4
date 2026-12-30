module
public import Finite
public import Geometrie
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace CertificatCommun.Entier
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {n m : ℕ}

-- Subtract the required spacing at every step.
def key (C : Fin (m+1) → ZV n) (j k : Fin n) (a : Fin (m+1)) : ℤ :=
  C a j + C a k - 4 * 10^160 * (a.val : ℤ)

def spaced (C : Fin (m+1) → ZV n) (j k : Fin n) : Bool :=
  every (fun a : Fin m => decide (key C j k a.castSucc < key C j k a.succ))

theorem spacing (C : Fin (m+1) → ZV n) (j k : Fin n) (h : spaced C j k = true)
    (a b : Fin (m+1)) (hne : a ≠ b) : ∃ t, 2 * 10^160 < |C a t - C b t| := by
  have hm : StrictMono (key C j k) :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => of_decide_eq_true (every_eq _ h i))
  by_contra ht
  push Not at ht
  have h₁ := abs_le.mp (ht j)
  have h₂ := abs_le.mp (ht k)
  rcases lt_or_gt_of_ne hne with e|e
  · have hh := hm e
    unfold key at hh
    omega
  · have hh := hm e
    unfold key at hh
    omega

theorem sepTwo (C : Fin (m+1) → ZV n) (σ : Fin n → Bool) (j k z : Fin n)
    (hz : σ z = true) (hs : spaced C j k = true)
    (hp : ∀ a, 10^160 < C a z) (u v : Bool × Fin (m+1)) (h : u ≠ v) :
    ∃ t, 2 * 10^160 < |reflected σ C u t - reflected σ C v t| := by
  rcases u with ⟨p,a⟩
  rcases v with ⟨q,b⟩
  by_cases e : p = q
  · subst q
    obtain ⟨t,ht⟩ := spacing C j k hs a b (by intro eq; apply h; rw [eq])
    refine ⟨t,?_⟩
    cases p <;> cases f : σ t <;> simp only [reflected,flip,change,f,Bool.false_eq_true,ite_true,ite_false] <;> try exact ht
    rw [neg_sub_neg,abs_sub_comm]
    exact ht
  · refine ⟨z,?_⟩
    have ha := hp a
    have hb := hp b
    cases p <;> cases q <;> simp [reflected,flip,change,hz] at e ⊢ <;>
      rw [lt_abs] <;> omega

end CertificatCommun.Entier

