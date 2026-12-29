module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Fin.VecNotation

/-!
# Sharp regular real count for the labelled graph G160

This is the maximum claim in Hexagon 2612.05997v2 with an independent explicit
length table from the v4 companion. A count uses one length assignment. Rotations
and translations are identified. Reflections do not belong to this group.

The upper bound uses regularity of the first 160 representatives. No regularity
is required of a putative additional class. The explicit witness below is not
one of the three tables S, E and F. No complex count, larger graph or asymptotic
growth claim is part of this statement.

The five local instance lemmas state that the dimensions 3 and 8 are nonzero.
They retain the names used by Lean for the same index literals in the
separate solution modules. Each proof is the standard successor instance.
-/

@[expose] public section

namespace G160

/-- Indices of the fifteen bars outside the initial triangle. -/
abbrev I := Fin 15

/-- Vertex labels, numbered from zero. -/
abbrev Node := Fin 8

/-- Cartesian coordinate indices. -/
abbrev Ax := Fin 3

/-- A labelled placement of eight points in real three-space. -/
abbrev Placement := Node → Ax → ℝ

/-- The fifteen bars outside the initial triangle, with squared lengths for the witness. -/
def bars : I → Node × Node × ℕ := ![
  (0,3,354026), (0,4,2631106), (0,5,2846869), (1,5,1799800), (1,6,609988),
  (1,7,2068300), (2,3,1), (2,6,20164), (3,4,2277081), (3,6,20165),
  (4,5,3446484), (4,6,2297245), (4,7,3818847), (5,7,4132292), (6,7,1232501)]

/-- The eighteen labelled bars with the witness squared lengths, including the triangle. -/
def bars18 (e : Fin 18) : Node × Node × ℕ :=
  if h : e.val < 15 then bars ⟨e.val,h⟩
  else if e.val = 15 then (0,1,943849)
  else if e.val = 16 then (0,2,354025) else (1,2,589824)

/-- Endpoint map for the ordered list of bars. -/
def endpoints (e : Fin 18) : Node × Node := ((bars18 e).1, (bars18 e).2.1)

section

/-- Literal indices in Fin 8 use the nonzero dimension 8. -/
@[local instance 2100] theorem relabel._proof_1 :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (7+1) := @Nat.instNeZeroSucc 7

/-- Map from the witness labelling to the reference labelling. -/
def relabel : Node → Node := ![4,6,2,1,7,3,5,0]

end

/-- Reading the upper triangle of an 8 by 8 adjacency matrix row by row,
    the first pair occupies the most significant of the 28 bits. -/
def indexedEdge (code : ℕ) (u v : Node) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  let skipped := a * (15 - a) / 2 + (b - a - 1)
  (u != v) && code.testBit (27 - skipped)

/-- Adjacency in the unordered graph obtained from the endpoint map. -/
def hasBar (i j : Node) : Prop :=
  ∃ e : Fin 18, endpoints e = (i,j) ∨ endpoints e = (j,i)

section

/-- Literal indices in Fin 3 use the nonzero dimension 3. -/
@[local instance 2100] theorem FrameOK._proof_2 :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2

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

end

local notation "MotionSpace" => (Fin 8 → Fin 3 → ℝ)

section

/-- Literal indices in Fin 3 use the nonzero dimension 3. -/
@[local instance 2100] theorem FrameRate._proof_1 :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2

/-- Derivative of one half the squared distance. -/
noncomputable def FrameRate (p v : MotionSpace) (i j : Fin 8) : ℝ :=
  (p i 0 - p j 0) * (v i 0 - v j 0) +
  (p i 1 - p j 1) * (v i 1 - v j 1) +
  (p i 2 - p j 2) * (v i 2 - v j 2)

end

section

/-- Literal indices in Fin 3 use the nonzero dimension 3. -/
@[local instance 2100] theorem len._proof_1 :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2

/-- Squared Euclidean distance across the indicated bar. -/
noncomputable def len (p : Placement) (e : Fin 18) : ℝ :=
  (p (endpoints e).1 0 - p (endpoints e).2 0)^2 +
  (p (endpoints e).1 1 - p (endpoints e).2 1)^2 +
  (p (endpoints e).1 2 - p (endpoints e).2 2)^2

end

/-- The rigidity matrix has full row rank, so arbitrary first derivatives can be prescribed. -/
def OntoRates (p : Placement) : Prop :=
  ∀ g : Fin 18 → ℝ, ∃ v : Placement, ∀ e, FrameRate p v (endpoints e).1 (endpoints e).2 = g e

section

/-- Literal indices in Fin 3 use the nonzero dimension 3. -/
@[local instance 2100] theorem ExactLengths._proof_1 :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ _) (2+1) := @Nat.instNeZeroSucc 2

/-- All eighteen squared distances equal the entries of the displayed witness table. -/
def ExactLengths (q : Placement) : Prop :=
  ∀ e : Fin 18, (q (endpoints e).1 0 - q (endpoints e).2 0)^2 +
                 (q (endpoints e).1 1 - q (endpoints e).2 1)^2 +
                 (q (endpoints e).1 2 - q (endpoints e).2 2)^2 =
                  ((bars18 e).2.2 : ℝ)

end

/-- Distinct points and exact lengths, only trivial infinitesimal motions, full row rank,
and a nontrivial infinitesimal motion after any one bar is deleted. -/
def MinimalFramework (p : Placement) : Prop :=
  Function.Injective p ∧ ExactLengths p ∧
  (∀ v, (∀ e, FrameEdge p v (endpoints e).1 (endpoints e).2) → FrameRigid p v) ∧
  (∀ g : Fin 18 → ℝ, ∃ v, ∀ e, FrameRate p v (endpoints e).1 (endpoints e).2 = g e) ∧
  (∀ d : Fin 18, ∃ v, (∀ e, e ≠ d → FrameEdge p v (endpoints e).1 (endpoints e).2) ∧
    ¬ FrameRigid p v)

/-- Attainable sizes of separated regular families. The table of squared
    lengths is existentially quantified, and shared by the entire family. -/
def sizes : Set ℕ := {n | ∃ (L : Fin 18 → ℝ) (p : Fin n → Placement),
    (∀ e, 0 < L e) ∧ (∀ i, Function.Injective (p i)) ∧
    (∀ i e, len (p i) e = L e) ∧ (∀ i, OntoRates (p i)) ∧
    (∀ i j, i ≠ j → ¬ DirectMotion (p i) (p j))}

/-- The displayed table defines exactly the graph of code 49724126. -/
theorem graph_identity : Function.Bijective relabel ∧
    (∀ e : Fin 18, (endpoints e).1 < (endpoints e).2) ∧
    Function.Injective endpoints ∧
    (∀ e : Fin 18, 0 < (bars18 e).2.2) ∧
    (∀ i j : Node, hasBar i j ↔ indexedEdge 49724126 (relabel i) (relabel j) = true) := by
  sorry

/-- A 161st inequivalent real placement is impossible if the first 160 are regular. -/
theorem no_extra (p : Fin 161 → Placement)
    (hi : ∀ i j, i ≠ j → ¬ DirectMotion (p i) (p j))
    (L : Fin 18 → ℝ) (hl : ∀ i e, len (p i) e = L e)
    (hr : ∀ i : Fin 161, i.val < 160 → OntoRates (p i)) : False := by
  sorry

/-- The greatest attainable number of distinct regular real classes is 160. -/
theorem maximum : IsGreatest sizes 160 := by
  sorry

/-- The stated integer table gives exactly 160 real classes, all minimally rigid. -/
theorem exact_count :
    ∃ p : Fin 160 → Placement,
      (∀ a, MinimalFramework (p a)) ∧
      (∀ a b, a ≠ b → ¬ DirectMotion (p a) (p b)) ∧
      ∀ q : Placement, ExactLengths q → ∃! a, DirectMotion (p a) q := by
  sorry

end G160
