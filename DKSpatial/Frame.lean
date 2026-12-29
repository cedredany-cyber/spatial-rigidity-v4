module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
A fixed oriented triangle identifies at most one placement in each orbit of SE(3).
The edge conditions on that triangle also identify the angular velocity of a flex.
All coordinates here use grid units, with the three labelled vertices numbered 0,1,2.
-/

namespace G160

/-- The noncollinear triangle in the chosen coordinate frame. -/
def FrameOK (p : Fin 8 → Fin 3 → ℝ) : Prop :=
  p 0 0 = 595000000000 ∧ p 0 1 = 0 ∧ p 0 2 = 0 ∧
  p 1 0 = 0 ∧ p 1 1 = 768000000000 ∧ p 1 2 = 0 ∧
  p 2 0 = 0 ∧ p 2 1 = 0 ∧ p 2 2 = 0

/-- A common translation and a matrix with orthonormal columns and determinant +1.
Reflections are excluded. Both the determinant and matrix multiplication are explicit. -/
def DirectMotion (p q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∃ (M : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ),
    (∀ i j, M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j =
      if i = j then 1 else 0) ∧
    (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) = 1) ∧
    ∀ i k, q i k = t k + M k 0 * p i 0 + M k 1 * p i 1 + M k 2 * p i 2

private theorem three (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega

theorem frame_unique {p q : Fin 8 → Fin 3 → ℝ}
    (hp : FrameOK p) (hq : FrameOK q) (h : DirectMotion p q) : p = q := by
  obtain ⟨p00,p01,p02,p10,p11,p12,p20,p21,p22⟩ := hp
  obtain ⟨q00,q01,q02,q10,q11,q12,q20,q21,q22⟩ := hq
  obtain ⟨M,t,orth,det,act⟩ := h
  have tz (k : Fin 3) : t k = 0 := by
    have e := act 2 k
    simp only [p20,p21,p22,mul_zero,add_zero] at e
    rw [← e]
    rcases three k with rfl | rfl | rfl
    · exact q20
    · exact q21
    · exact q22
  have c0 (k : Fin 3) : q 0 k = M k 0 * 595000000000 := by
    simpa [tz,p00,p01,p02] using act 0 k
  have c1 (k : Fin 3) : q 1 k = M k 1 * 768000000000 := by
    simpa [tz,p10,p11,p12] using act 1 k
  have a00 : M 0 0 = 1 := by linarith only [c0 0, q00]
  have a10 : M 1 0 = 0 := by linarith only [c0 1, q01]
  have a20 : M 2 0 = 0 := by linarith only [c0 2, q02]
  have a01 : M 0 1 = 0 := by linarith only [c1 0, q10]
  have a11 : M 1 1 = 1 := by linarith only [c1 1, q11]
  have a21 : M 2 1 = 0 := by linarith only [c1 2, q12]
  have a02 : M 0 2 = 0 := by simpa [a00,a10,a20] using orth 0 2
  have a12 : M 1 2 = 0 := by simpa [a01,a11,a21] using orth 1 2
  have a22 : M 2 2 = 1 := by simpa [a00,a10,a20,a01,a11,a21] using det
  funext i k
  rw [act]
  rcases three k with rfl | rfl | rfl <;>
    simp [tz,a00,a10,a20,a01,a11,a21,a02,a12,a22]

/-- Vanishing first-order length change for a single bar. -/
def FrameEdge (p v : Fin 8 → Fin 3 → ℝ) (i j : Fin 8) : Prop :=
  (p i 0 - p j 0) * (v i 0 - v j 0) +
  (p i 1 - p j 1) * (v i 1 - v j 1) +
  (p i 2 - p j 2) * (v i 2 - v j 2) = 0

/-- The velocity is translation plus a common angular velocity crossed with position. -/
def FrameRigid (p v : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∃ wx wy wz : ℝ, ∃ t : Fin 3 → ℝ, ∀ i,
    v i 0 = t 0 + wy * p i 2 - wz * p i 1 ∧
    v i 1 = t 1 + wz * p i 0 - wx * p i 2 ∧
    v i 2 = t 2 + wx * p i 1 - wy * p i 0

theorem frame_rigid {p : Fin 8 → Fin 3 → ℝ} (hp : FrameOK p)
    (E : Fin 8 → Fin 8 → Prop) (h01 : E 0 1) (h02 : E 0 2) (h12 : E 1 2)
    (pinned : ∀ v : Fin 8 → Fin 3 → ℝ, v 0 = 0 → v 1 = 0 → v 2 = 0 →
      (∀ i j, E i j → FrameEdge p v i j) → v = 0)
    (v : Fin 8 → Fin 3 → ℝ) (flex : ∀ i j, E i j → FrameEdge p v i j) :
    FrameRigid p v := by
  obtain ⟨p00,p01,p02,p10,p11,p12,p20,p21,p22⟩ := hp
  have e01 := flex 0 1 h01
  have e02 := flex 0 2 h02
  have e12 := flex 1 2 h12
  simp only [FrameEdge,p00,p01,p02,p10,p11,p12,p20,p21,p22] at e01 e02 e12
  have vx : v 0 0 = v 2 0 := by linarith only [e02]
  have vy : v 1 1 = v 2 1 := by linarith only [e12]
  let wx := (v 1 2 - v 2 2) / 768000000000
  let wy := (v 2 2 - v 0 2) / 595000000000
  let wz := (v 0 1 - v 2 1) / 595000000000
  have hx : wx * 768000000000 = v 1 2 - v 2 2 :=
    div_mul_cancel₀ _ (by norm_num)
  have hy : wy * 595000000000 = v 2 2 - v 0 2 :=
    div_mul_cancel₀ _ (by norm_num)
  have hz : wz * 595000000000 = v 0 1 - v 2 1 :=
    div_mul_cancel₀ _ (by norm_num)
  have hz' : wz * 768000000000 = v 2 0 - v 1 0 := by
    linarith only [e01, vx, vy, hz]
  let w : Fin 8 → Fin 3 → ℝ := fun i k =>
    if k = 0 then v i 0 - (v 2 0 + wy * p i 2 - wz * p i 1)
    else if k = 1 then v i 1 - (v 2 1 + wz * p i 0 - wx * p i 2)
    else v i 2 - (v 2 2 + wx * p i 1 - wy * p i 0)
  have w0 (i) : w i 0 = v i 0 - (v 2 0 + wy * p i 2 - wz * p i 1) := rfl
  have w1 (i) : w i 1 = v i 1 - (v 2 1 + wz * p i 0 - wx * p i 2) := rfl
  have w2 (i) : w i 2 = v i 2 - (v 2 2 + wx * p i 1 - wy * p i 0) := rfl
  have b0 : w 0 = 0 := by
    funext k
    rcases three k with rfl | rfl | rfl <;>
      simp only [w0,w1,w2,p00,p01,p02,Pi.zero_apply,mul_zero] <;> linarith only [vx, hy, hz]
  have b1 : w 1 = 0 := by
    funext k
    rcases three k with rfl | rfl | rfl <;>
      simp only [w0,w1,w2,p10,p11,p12,Pi.zero_apply,mul_zero] <;> linarith only [vy, hx, hz']
  have b2 : w 2 = 0 := by
    funext k
    rcases three k with rfl | rfl | rfl <;> simp [w0,w1,w2,p20,p21,p22]
  have bE : ∀ i j, E i j → FrameEdge p w i j := by
    intro i j h
    have e := flex i j h
    unfold FrameEdge at e ⊢
    simp only [w0,w1,w2]
    linarith only [e]
  have zero := pinned w b0 b1 b2 bE
  refine ⟨wx,wy,wz,v 2,?_⟩
  intro i
  have z (k) : w i k = 0 := congrFun (congrFun zero i) k
  exact ⟨sub_eq_zero.mp ((w0 i).symm.trans (z 0)),
    sub_eq_zero.mp ((w1 i).symm.trans (z 1)), sub_eq_zero.mp ((w2 i).symm.trans (z 2))⟩


end G160
