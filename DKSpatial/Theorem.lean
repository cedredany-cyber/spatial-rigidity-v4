module

public import DKSpatial.MatrixRoot
public import DKSpatial.Numeric
public import DKSpatial.Collect
public import DKSpatial.Vertices
public import DKSpatial.Pinned
public import DKSpatial.FrameRank
public import DKSpatial.GraphIdentity

@[expose] public section

namespace G160

/-- All 15 equations in the fixed frame vanish and the reduced rigidity
matrix is injective. -/
def RegularRoot (x : V ℝ) : Prop :=
  f x = 0 ∧ Function.Injective (rowMap (jac x))

def HasRoot (c : V ℤ) : Prop :=
  ∃ x : V ℝ, InBox (liftZ c) x ∧ RegularRoot x

theorem certifies (c : V ℤ) (B : Mat ℤ) (h : test c B = true) : HasRoot c :=
  real_root (liftZ c) (fun i j => (B i j : ℝ)) (lift_margin c B h)

def AllRoots (L : List (V ℤ)) : Prop := ∀ a ∈ L, HasRoot a
theorem more {c : V ℤ} {B : Mat ℤ} {L : List (V ℤ)}
    (h : test c B = true) (hL : AllRoots L) : AllRoots (c :: L) :=
  List.forall_mem_cons.mpr ⟨certifies c B h, hL⟩
theorem empty : AllRoots [] := by simp [AllRoots]
theorem both {L R : List (V ℤ)} (hL : AllRoots L) (hR : AllRoots R) :
    AllRoots (L ++ R) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (hL c) (hR c)

/-- A placement with distinct vertices, all 18 prescribed distances,
infinitesimal rigidity, independent bar constraints, and loss of
infinitesimal rigidity after deleting any one bar. -/
def Realization (p : Node → Ax → ℝ) : Prop :=
  Function.Injective p ∧ Fits p ∧
  (∀ v, (∀ e, FrameEdge p v (endpoints e).1 (endpoints e).2) → FrameRigid p v) ∧
  (∀ g : Fin 18 → ℝ, ∃ v, ∀ e, FrameRate p v (endpoints e).1 (endpoints e).2 = g e) ∧
  (∀ d : Fin 18, ∃ v, (∀ e, e ≠ d → FrameEdge p v (endpoints e).1 (endpoints e).2) ∧
    ¬ FrameRigid p v)

theorem realize {x : V ℝ} (h : RegularRoot x) : Realization (pos x) := by
  have fit := pos_fits x h.1
  have rigid := pos_rigid x h.2
  exact ⟨fits_injective fit, fit, rigid, frame_rank (pos_frame x) endpoints rigid,
         frame_minimal (pos_frame x) endpoints rigid⟩

def AtLeast (n : ℕ) : Prop :=
  ∃ p : Fin n → Node → Ax → ℝ, (∀ a, Realization (p a)) ∧
    ∀ a b, a ≠ b → ¬ DirectMotion (p a) (p b)

theorem assemble {n : ℕ} (L : List (V ℤ)) (hlen : L.length = n)
    (hs : boxesSorted L = true) (hc : AllRoots L) : AtLeast n := by
  obtain ⟨x, inj, hr⟩ := collect_boxes L RegularRoot hlen hs hc
  refine ⟨fun i => pos (x i), fun i => realize (hr i), ?_⟩
  intro a b hab mot
  exact hab (inj (pos_injective (frame_unique (pos_frame _) (pos_frame _) mot)))
end G160
