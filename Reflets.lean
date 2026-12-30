module
/- Daniel Kanaan. Revision 3, derived from the formal companion v4 (10.5281/zenodo.25529634). -/
public import PontEntier

@[expose] public section
namespace CertificatCommun.Entier
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {n m : ℕ}

def change {α : Type} [Neg α] (t : Bool) (x : α) : α := if t then -x else x

def flip {α : Type} [Neg α] (σ : Fin n → Bool) (x : Fin n → α) : Fin n → α :=
 fun j => change (σ j) (x j)

def reflected {α : Type} [Neg α] (σ : Fin n → Bool) (C : Fin m → Fin n → α) :
    Bool × Fin m → Fin n → α :=
 fun a => if a.1 then flip σ (C a.2) else C a.2

def coherent (E : Edges n) (σ : Fin n → Bool) : Prop :=
 ∀ i r, ∃ t : Bool, ∀ j, E.left i r = some j ∨ E.right i r = some j → σ j = t

noncomputable section

theorem flip_flip (σ : Fin n → Bool) (x : RV n) :
    flip σ (flip σ x) = x := by
 funext i
 cases h : σ i <;> simp [flip,change,h]

theorem pick_flip (σ : Fin n → Bool) (p : Option (Fin n)) (t : Bool)
    (h : ∀ j, p = some j → σ j = t) (x : RV n) :
    pick p (flip σ x) = change t (pick p x) := by
 cases p with
 | none => cases t <;> simp [pick,change]
 | some k =>
   change change (σ k) (x k) = change t (x k)
   rw [h k rfl]

theorem forms_flip (E : Edges n) (σ : Fin n → Bool) (h : coherent E σ)
    (i : Fin n) (r : Fin 3) : ∃ t : Bool, ∀ x : RV n,
    forms E i r (flip σ x) = change t (forms E i r x) := by
 obtain ⟨t,ht⟩ := h i r
 refine ⟨t,?_⟩
 intro x
 unfold forms
 rw [LinearMap.sub_apply,LinearMap.sub_apply,pick_flip σ _ t (fun j hj => ht j (.inl hj)),
     pick_flip σ _ t (fun j hj => ht j (.inr hj))]
 cases t <;> simp [change]
 ring

theorem dist_flip (E : Edges n) (σ : Fin n → Bool) (h : coherent E σ)
    (T x : RV n) :
    distSys (forms E) T (flip σ x) = distSys (forms E) T x := by
 funext i
 unfold distSys
 have eq (r : Fin 3) :
     (forms E i r (flip σ x))^2 = (forms E i r x)^2 := by
   obtain ⟨t,ht⟩ := forms_flip E σ h i r
   rw [ht]
   cases t <;> simp [change]
 simp only [eq]

theorem lin_flip (E : Edges n) (σ : Fin n → Bool) (h : coherent E σ)
    (x v : RV n) :
    rowMap (jac E (flip σ x)) (flip σ v) = rowMap (jac E x) v := by
 funext i
 change (∑ j, jac E (flip σ x) i j * flip σ v j) = ∑ j, jac E x i j * v j
 rw [jac_dot,jac_dot]
 congr 1
 apply Finset.sum_congr rfl
 intro r _
 obtain ⟨t,ht⟩ := forms_flip E σ h i r
 rw [ht,ht]
 cases t <;> simp [change]

theorem rank_flip (E : Edges n) (σ : Fin n → Bool) (h : coherent E σ)
    (x : RV n) (hi : Function.Injective (rowMap (jac E x))) :
    Function.Injective (rowMap (jac E (flip σ x))) := by
 intro u v huv
 have e := lin_flip E σ h x (flip σ u)
 have f := lin_flip E σ h x (flip σ v)
 rw [flip_flip] at e f
 have eq := hi (e.symm.trans (huv.trans f))
 simpa only [flip_flip] using congrArg (flip σ) eq

theorem box_flip (C : ZV n) (σ : Fin n → Bool) (x : RV n)
    (h : InBox (scale C) x) : InBox (scale (flip σ C)) (flip σ x) := by
 intro j
 have a := h j
 unfold scale at a
 cases t : σ j
 · simpa only [scale,flip,change,t,Bool.false_eq_true,ite_false] using a
 · simp only [scale,flip,change,t,ite_true,Int.cast_neg,neg_div]
   rw [show -x j - -((C j : ℝ) / (2 * 10^160)) = -(x j - (C j : ℝ) / (2 * 10^160)) by ring,abs_neg]
   exact a

theorem twice_roots [NeZero n] (E : Edges n) (T : ZV n)
    (C : Fin m → ZV n) (B : Fin m → ZM n) (σ : Fin n → Bool)
    (hσ : coherent E σ)
    (hsep : ∀ a b, a ≠ b → ∃ j, 2 * 10^160 < |reflected σ C a j - reflected σ C b j|)
    (htest : ∀ a i, rowOK E T (C a) (B a i) i = true) :
    ∃ p : Bool × Fin m → RV n, Function.Injective p ∧
       ∀ a, InBox (scale (reflected σ C a)) (p a) ∧ distSys (forms E) (scale T) (p a) = 0 ∧
       Function.Injective (rowMap (jac E (p a))) := by
 have hs (a b : Fin m) (hne : a ≠ b) : ∃ j, 2 * 10^160 < |C a j - C b j| :=
   hsep (false,a) (false,b) (fun e => hne (congrArg Prod.snd e))
 obtain ⟨p,_,hp⟩ := integer_roots E T C B hs htest
 have hp' (a : Bool × Fin m) : InBox (scale (reflected σ C a)) (reflected σ p a) ∧
     distSys (forms E) (scale T) (reflected σ p a) = 0 ∧
     Function.Injective (rowMap (jac E (reflected σ p a))) := by
   rcases a with ⟨t,a⟩
   cases t with
   | false => exact hp a
   | true =>
     obtain ⟨ha,hb,hc⟩ := hp a
     exact ⟨box_flip (C a) σ (p a) ha, (dist_flip E σ hσ _ _).trans hb,
        rank_flip E σ hσ (p a) hc⟩
 refine ⟨reflected σ p,?_,hp'⟩
 intro a b hab
 by_contra hne
 exact separate _ _ (hsep a b hne) _ (hp' a).1 (hab.symm ▸ (hp' b).1)

end
end CertificatCommun.Entier
