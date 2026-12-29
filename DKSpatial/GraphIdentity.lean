module

public import DKSpatial.Base

@[expose] public section

/-!
The lookup table in Base is indexed by the order used in the distance equations.
Here the same table is compared, entry by entry, to the public graph encoding.
All vertex indices in this file are zero-based.
-/
namespace G160

/-- Map from the witness labelling to the reference labelling. -/
def relabel : Node → Node := ![4,6,2,1,7,3,5,0]

/-- Reading the upper triangle of an 8 by 8 adjacency matrix row by row,
    the first pair occupies the most significant of the 28 bits. -/
def indexedEdge (code : ℕ) (u v : Node) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  let skipped := a * (15 - a) / 2 + (b - a - 1)
  (u != v) && code.testBit (27 - skipped)

def hasBar (i j : Node) : Prop :=
  ∃ e : Fin 18, endpoints e = (i,j) ∨ endpoints e = (j,i)

theorem graph_identity : Function.Bijective relabel ∧
    (∀ e : Fin 18, (endpoints e).1 < (endpoints e).2) ∧
    Function.Injective endpoints ∧
    (∀ e : Fin 18, 0 < (bars18 e).2.2) ∧
    (∀ i j : Node, hasBar i j ↔ indexedEdge 49724126 (relabel i) (relabel j) = true) := by
  unfold Function.Bijective Function.Injective Function.Surjective hasBar
  decide +kernel

end G160
