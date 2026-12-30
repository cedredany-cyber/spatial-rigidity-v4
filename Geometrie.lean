module
/- Daniel Kanaan. Revision 3, derived from the formal companion v4 (10.5281/zenodo.25529634). -/
public import Physique
public import Repere

@[expose] public section
/- Déduction uniforme en coordonnées physiques.
   Les sommets et les arêtes portent des indices commençant à zéro. -/
namespace CertificatCommun.Entier
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n k m : ℕ}
abbrev Placement (k : ℕ) := Fin k → Fin 3 → ℝ
abbrev Cases (k n : ℕ) := Fin k → Fin 3 → Option (Fin n)
abbrev Ext (n k : ℕ) := Fin n → Fin k
def links (V : Cases k n) (u v : Ext n k) : Edges n :=
  ⟨fun i => V (u i), fun i => V (v i)⟩
noncomputable section
def placement (V : Cases k n) (x : RV n) : Placement k :=
  fun i r => pick (V i r) x
def dist2 (u v : Ext n k) (p : Placement k) (i : Fin n) : ℝ :=
  ∑ r, (p (u i) r - p (v i) r)^2
def rate (u v : Ext n k) (p w : Placement k) : RV n :=
  fun i => 2 * ∑ r, (p (u i) r - p (v i) r) * (w (u i) r - w (v i) r)
def realised (u v : Ext n k) (s : ZV n) (m : ℕ) : Prop :=
  (∀ i, 0 < s i) ∧
  ∃ p : Bool × Fin m → Placement k,
    (∀ i, Function.Injective (p i)) ∧
    (∀ i e, dist2 u v (p i) e = (s e : ℝ)) ∧
    (∀ i, Function.Surjective (rate u v (p i))) ∧
    (∀ i j, i ≠ j → ¬ Repere.DirectMotion (p i) (p j))
theorem placements [NeZero n] (V : Cases k n) (u v : Ext n k) (E : Edges n)
    (s : ZV n) (D : Bool × Fin m → ZV n) (a b c : Fin k) (l t : Fin n)
    (he : E = links V u v)
    (hs : ∀ i, 0 < s i)
    (hv : ∀ j, ∃ i r, V i r = some j)
    (hf : (∀ j, V a j = none) ∧ V b 0 = some l ∧ V b 1 = none ∧ V b 2 = none ∧
      V c 1 = some t ∧ V c 2 = none)
    (hpos : ∀ i, 10^160 < D i l ∧ 10^160 < D i t)
    (hgap : ∀ i j j', j ≠ j' → ∃ r, 2 * 10^160 < |iz (V j r) (D i) - iz (V j' r) (D i)|)
    (roots : ∃ p : Bool × Fin m → RV n, Function.Injective p ∧ ∀ i,
       InBox (scale (D i)) (p i) ∧ distSys (forms E) (scale (fun j => s j * 10^100)) (p i) = 0 ∧
       Function.Injective (rowMap (jac E (p i)))) :
    realised u v s m := by
  subst E
  obtain ⟨p,hp,h⟩ := roots
  let q := fun i => placement V (physical (p i))
  have hinj : Function.Injective q := by
    intro i j hq
    apply hp
    apply physical_inj
    funext l'
    obtain ⟨w,r,hwr⟩ := hv l'
    have h' := congrFun (congrFun hq w) r
    change pick (V w r) _ = pick (V w r) _ at h'
    rw [hwr] at h'
    exact h'
  have frame : ∀ i, Repere.FrameOK a b c (q i) := by
    intro i
    rcases hf with ⟨ha,hb,hb',hb'',hc,hc'⟩
    have pl := positive_coord _ _ (h i).1 l (hpos i).1
    have pt := positive_coord _ _ (h i).1 t (hpos i).2
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · funext r
      simp [q,placement,ha,pick]
    · simp [q,placement,hb,pick,pl]
    · simp [q,placement,hb',pick]
    · simp [q,placement,hb'',pick]
    · simp [q,placement,hc,pick,pt]
    · simp [q,placement,hc',pick]
  refine ⟨hs,q,?_,?_,?_,Repere.separated q frame hinj⟩
  · intro i j j' heq
    by_contra hn
    obtain ⟨r,hr⟩ := hgap i j j' hn
    exact no_collision _ _ (h i).1 _ _ hr (congrFun heq r)
  · intro i e
    exact physical_dist _ s _ (h i).2.1 e
  · intro i y
    obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective (h i).2.2 (fun j => 10^50 * y j)
    refine ⟨placement V w, ?_⟩
    funext j
    have hk := congrFun hw j
    rw [physical_lin] at hk
    exact mul_left_cancel₀ (by positivity : (10:ℝ)^50 ≠ 0) hk

end
end CertificatCommun.Entier
