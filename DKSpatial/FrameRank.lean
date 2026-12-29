module

public import DKSpatial.Frame
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
For 18 bars on 8 vertices with the prescribed noncollinear triangle, if every
infinitesimal flex is trivial then all 18 rates can be prescribed independently.
This proves row independence, and deleting any one bar leaves a nontrivial flex.
-/
namespace G160

local notation "MotionSpace" => (Fin 8 → Fin 3 → ℝ)
local notation "Outputs" => ((Fin 18 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ × ℝ)

/-- Derivative of one half the squared distance. -/
noncomputable def FrameRate (p v : MotionSpace) (i j : Fin 8) : ℝ :=
  (p i 0 - p j 0) * (v i 0 - v j 0) +
  (p i 1 - p j 1) * (v i 1 - v j 1) +
  (p i 2 - p j 2) * (v i 2 - v j 2)

/-- Six scalar observations remove the six trivial velocity parameters. -/
private noncomputable def augmented (p : MotionSpace) (f : Fin 18 → Fin 8 × Fin 8) :
    MotionSpace →ₗ[ℝ] Outputs where
  toFun v := (fun e => FrameRate p v (f e).1 (f e).2, v 2, v 0 1, v 0 2, v 1 2)
  map_add' v w := by
    refine Prod.ext ?_ rfl
    funext e
    change FrameRate p (v + w) (f e).1 (f e).2 =
      FrameRate p v (f e).1 (f e).2 + FrameRate p w (f e).1 (f e).2
    simp only [FrameRate, Pi.add_apply]
    ring
  map_smul' a v := by
    refine Prod.ext ?_ rfl
    funext e
    change FrameRate p (a • v) (f e).1 (f e).2 =
      a * FrameRate p v (f e).1 (f e).2
    simp only [FrameRate, Pi.smul_apply, smul_eq_mul]
    ring

private theorem augmented_inj {p : MotionSpace} (hp : FrameOK p)
    (f : Fin 18 → Fin 8 × Fin 8)
    (rigid : ∀ v, (∀ e, FrameEdge p v (f e).1 (f e).2) → FrameRigid p v) :
    Function.Injective (augmented p f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨p00,p01,p02,p10,p11,p12,p20,p21,p22⟩ := hp
  have he (e) : FrameEdge p v (f e).1 (f e).2 := congrFun (congrArg Prod.fst hv) e
  have z : v 2 = 0 := congrArg (fun z : Outputs => z.2.1) hv
  have y0 : v 0 1 = 0 := congrArg (fun z : Outputs => z.2.2.1) hv
  have z0 : v 0 2 = 0 := congrArg (fun z : Outputs => z.2.2.2.1) hv
  have z1 : v 1 2 = 0 := congrArg (fun z : Outputs => z.2.2.2.2) hv
  obtain ⟨wx,wy,wz,t,vel⟩ := rigid v he
  have trans := vel 2
  simp [z,p20,p21,p22] at trans
  have a := (vel 0).2
  have b := (vel 1).2.2
  simp only [p00,p01,p02,y0,z0] at a
  simp only [p10,p11,z1] at b
  obtain ⟨t0,t1,t2⟩ := trans
  have x : wx = 0 := by linarith only [b,t2]
  have y : wy = 0 := by linarith only [a.2,t2]
  have w : wz = 0 := by linarith only [a.1,t1]
  funext i k
  have vi := vel i
  simp [x,y,w,← t0,← t1,← t2] at vi
  have c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases c with rfl | rfl | rfl
  · exact vi.1
  · exact vi.2.1
  · exact vi.2.2

theorem frame_rank {p : MotionSpace} (hp : FrameOK p)
    (f : Fin 18 → Fin 8 × Fin 8)
    (rigid : ∀ v, (∀ e, FrameEdge p v (f e).1 (f e).2) → FrameRigid p v)
    (g : Fin 18 → ℝ) :
    ∃ v, ∀ e, FrameRate p v (f e).1 (f e).2 = g e := by
  have dim : Module.finrank ℝ MotionSpace = Module.finrank ℝ Outputs := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    (augmented_inj hp f rigid)
  obtain ⟨v,hv⟩ := surj (g,0,0,0,0)
  exact ⟨v,fun e => congrFun (congrArg Prod.fst hv) e⟩

theorem frame_minimal {p : MotionSpace} (hp : FrameOK p)
    (f : Fin 18 → Fin 8 × Fin 8)
    (rigid : ∀ v, (∀ e, FrameEdge p v (f e).1 (f e).2) → FrameRigid p v)
    (d : Fin 18) :
    ∃ v, (∀ e, e ≠ d → FrameEdge p v (f e).1 (f e).2) ∧ ¬ FrameRigid p v := by
  obtain ⟨v,hv⟩ := frame_rank hp f rigid (fun e => if e = d then 1 else 0)
  refine ⟨v, ?_, ?_⟩
  · intro e h
    change FrameRate p v (f e).1 (f e).2 = 0
    simpa [h] using hv e
  · rintro ⟨wx,wy,wz,t,vel⟩
    have q := hv d
    simp only [FrameRate, ite_true, vel (f d).1, vel (f d).2] at q
    linarith only [q]


end G160
