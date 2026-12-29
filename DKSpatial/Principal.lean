module

public import DKSpatial.G160

@[expose] public section

/-! The result restated in the original units of the squared-length table.
    The integer grid in the certificate has 10^9 ticks per length unit. -/
namespace G160

abbrev Placement := Node → Ax → ℝ

noncomputable def original (p : Placement) : Placement :=
  fun i k => p i k / 1000000000

def ExactLengths (q : Placement) : Prop :=
  ∀ e : Fin 18, (q (endpoints e).1 0 - q (endpoints e).2 0)^2 +
                 (q (endpoints e).1 1 - q (endpoints e).2 1)^2 +
                 (q (endpoints e).1 2 - q (endpoints e).2 2)^2 =
                  ((bars18 e).2.2 : ℝ)

def MinimalFramework (p : Placement) : Prop :=
  Function.Injective p ∧ ExactLengths p ∧
  (∀ v, (∀ e, FrameEdge p v (endpoints e).1 (endpoints e).2) → FrameRigid p v) ∧
  (∀ g : Fin 18 → ℝ, ∃ v, ∀ e, FrameRate p v (endpoints e).1 (endpoints e).2 = g e) ∧
  (∀ d : Fin 18, ∃ v, (∀ e, e ≠ d → FrameEdge p v (endpoints e).1 (endpoints e).2) ∧
    ¬ FrameRigid p v)

theorem original_length {p : Placement} (h : Fits p) : ExactLengths (original p) := by
  intro e
  simp only [original, endpoints, ← sub_div, div_pow, ← add_div, h e]
  ring

theorem original_rate (p v : Placement) (i j : Node) :
    FrameRate (original p) v i j = FrameRate p v i j / 1000000000 := by
  unfold FrameRate original
  ring

theorem original_edge (p v : Placement) (i j : Node) :
    FrameEdge (original p) v i j ↔ FrameEdge p v i j := by
  change FrameRate (original p) v i j = 0 ↔ FrameRate p v i j = 0
  rw [original_rate, div_eq_zero_iff]
  norm_num

theorem original_rigid (p v : Placement) :
    FrameRigid (original p) v ↔ FrameRigid p v := by
  constructor
  · rintro ⟨x,y,z,t,h⟩
    refine ⟨x/1000000000, y/1000000000, z/1000000000, t, fun i => ?_⟩
    obtain ⟨a,b,c⟩ := h i
    simp only [a,b,c,original]
    exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨x,y,z,t,h⟩
    refine ⟨x*1000000000, y*1000000000, z*1000000000, t, fun i => ?_⟩
    obtain ⟨a,b,c⟩ := h i
    simp only [a,b,c,original]
    exact ⟨by ring, by ring, by ring⟩

theorem original_motion {p q : Placement} (h : DirectMotion (original p) (original q)) :
    DirectMotion p q := by
  obtain ⟨M,t,ho,hd,ha⟩ := h
  refine ⟨M, fun k => 1000000000 * t k, ho, hd, fun i k => ?_⟩
  have he := ha i k
  simp only [original] at he
  linarith only [he]

theorem original_framework {p : Placement} (h : Realization p) :
    MinimalFramework (original p) := by
  obtain ⟨inj, fit, rig, onto, minimal⟩ := h
  refine ⟨?_, original_length fit, ?_, ?_, ?_⟩
  · intro i j eq
    apply inj
    funext k
    have hh := congrFun eq k
    simp only [original] at hh
    linarith only [hh]
  · intro v hv
    exact (original_rigid p v).mpr (rig v (fun e => (original_edge p v _ _).mp (hv e)))
  · intro g
    obtain ⟨v,hv⟩ := onto (fun e => 1000000000 * g e)
    refine ⟨v, fun e => ?_⟩
    rw [original_rate,hv]
    ring
  · intro d
    obtain ⟨v,hv,nv⟩ := minimal d
    exact ⟨v, fun e he => (original_edge p v _ _).mpr (hv e he),
      fun hr => nv ((original_rigid p v).mp hr)⟩

/-- At least 160 labelled real frameworks with one common table of positive
squared lengths and no two related by a translation and proper rotation. -/
theorem principal :
    (Function.Bijective relabel ∧ (∀ e : Fin 18, (endpoints e).1 < (endpoints e).2) ∧
     Function.Injective endpoints ∧ (∀ e : Fin 18, 0 < (bars18 e).2.2) ∧
     (∀ i j : Node, hasBar i j ↔ indexedEdge 49724126 (relabel i) (relabel j) = true)) ∧
    ∃ p : Fin 160 → Placement, (∀ a, MinimalFramework (p a)) ∧
      ∀ a b, a ≠ b → ¬ DirectMotion (p a) (p b) := by
  obtain ⟨graph,p,hp,hsep⟩ := g160_verified
  exact ⟨graph,fun a => original (p a),fun a => original_framework (hp a),
    fun a b hab hm => hsep a b hab (original_motion hm)⟩

end G160
