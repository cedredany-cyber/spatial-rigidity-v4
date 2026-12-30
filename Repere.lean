module
/- Daniel Kanaan. Revision 3, derived from the formal companion v4 (10.5281/zenodo.25529634). -/
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
For any number of labelled points in three-dimensional Euclidean space,
the positive triangular frame selects at most one placement in each orbit
under translations and proper orthogonal maps. The definition of
`DirectMotion` uses the coordinate convention of G160.
-/

namespace Repere

/-- The anchor a is the origin. The anchor b is on the positive first
axis and c is in the open upper half of the first two coordinate axes. -/
def FrameOK {n : ℕ} (a b c : Fin n) (p : Fin n → Fin 3 → ℝ) : Prop :=
  p a = 0 ∧ 0 < p b 0 ∧ p b 1 = 0 ∧ p b 2 = 0 ∧ 0 < p c 1 ∧ p c 2 = 0

/-- A common translation and a matrix with orthonormal columns and determinant +1. -/
def DirectMotion {n : ℕ} (p q : Fin n → Fin 3 → ℝ) : Prop :=
  ∃ (M : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ),
    (∀ i j, M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j =
      if i = j then 1 else 0) ∧
    (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) = 1) ∧
    ∀ i k, q i k = t k + M k 0 * p i 0 + M k 1 * p i 1 + M k 2 * p i 2

private theorem positive_unit {d u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : v = d * u) (h2 : d * d = 1) : d = 1 := by
  have hh : (d - 1) * (d + 1) = 0 := by linarith only [h2]
  rcases mul_eq_zero.mp hh with hz | hz
  · exact sub_eq_zero.mp hz
  · have hd : d = -1 := by linarith only [hz]
    rw [hd] at h
    linarith only [h, hu, hv]

/-- Equality of edge lengths is not needed. The direct motion itself
is forced to be the identity by the three anchor constraints. -/
theorem frame_unique {n : ℕ} {a b c : Fin n} {p q : Fin n → Fin 3 → ℝ}
    (hp : FrameOK a b c p) (hq : FrameOK a b c q) (h : DirectMotion p q) :
    p = q := by
  obtain ⟨pa,pb0,pb1,pb2,pc1,pc2⟩ := hp
  obtain ⟨qa,qb0,qb1,qb2,qc1,qc2⟩ := hq
  obtain ⟨M,t,orth,det,act⟩ := h
  have tz (k : Fin 3) : t k = 0 := by
    simpa [pa,qa] using (act a k).symm
  have col (k : Fin 3) : q b k = M k 0 * p b 0 := by
    simpa [tz,pb1,pb2] using act b k
  have a10 : M 1 0 = 0 :=
    (mul_eq_zero.mp ((col 1).symm.trans qb1)).resolve_right pb0.ne'
  have a20 : M 2 0 = 0 :=
    (mul_eq_zero.mp ((col 2).symm.trans qb2)).resolve_right pb0.ne'
  have a00 : M 0 0 = 1 :=
    positive_unit pb0 qb0 (col 0) (by simpa [a10,a20] using orth 0 0)
  have a01 : M 0 1 = 0 := by simpa [a00,a10,a20] using orth 0 1
  have a02 : M 0 2 = 0 := by simpa [a00,a10,a20] using orth 0 2
  have a21 : M 2 1 = 0 := by
    have eq : M 2 1 * p c 1 = 0 := by simpa [tz,a20,pc2,qc2] using (act c 2).symm
    exact (mul_eq_zero.mp eq).resolve_right pc1.ne'
  have a11 : M 1 1 = 1 := by
    refine positive_unit pc1 qc1 ?_ ?_
    · simpa [tz,a10,pc2] using act c 1
    · simpa [a01,a21] using orth 1 1
  have a12 : M 1 2 = 0 := by simpa [a01,a11,a21] using orth 1 2
  have a22 : M 2 2 = 1 := by simpa [a00,a10,a20,a01,a11,a21] using det
  funext i k
  rw [act]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [tz,a00,a10,a20,a01,a11,a21,a02,a12,a22]

/-- Direct application to a family of pairwise distinct normalized placements. -/
theorem separated {n : ℕ} {a b c : Fin n} {ι : Type*}
    (p : ι → Fin n → Fin 3 → ℝ)
    (hp : ∀ i, FrameOK a b c (p i)) (hi : Function.Injective p)
    (i j : ι) (hne : i ≠ j) : ¬ DirectMotion (p i) (p j) :=
  fun h => hne (hi (frame_unique (hp i) (hp j) h))


end Repere
