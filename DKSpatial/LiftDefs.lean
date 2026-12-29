module

public import DKSpatial.UpperGraph

@[expose] public section

/-! Lift the five moving vertices into four coordinates each. The fourth
coordinate represents the squared norm. The triangle 0,1,2 stays fixed. -/
namespace Upper
open G160
noncomputable section

def freeNode (b : Bl) : Node := ⟨b.val + 3, by omega⟩
def blockOf (i : Node) : Bl := ⟨i.val - 3, by omega⟩

def dot3 (u v : Ax → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def point (a : Placement) (x : X) (i : Node) (k : Ax) : ℝ :=
  if i.val < 3 then a i k else x (blockOf i) k.castSucc

def height (a : Placement) (x : X) (i : Node) : ℝ :=
  if i.val < 3 then dot3 (a i) (a i) else x (blockOf i) 3

def normEq (b : Bl) (x : X) : ℝ :=
  x b 3 - (x b 0 * x b 0 + x b 1 * x b 1 + x b 2 * x b 2)

def edgeEq (a : Placement) (L : Fin 18 → ℝ) (e : Fin 18) (x : X) : ℝ :=
  let i := (endpoints e).1
  let j := (endpoints e).2
  height a x i + height a x j - 2 * dot3 (point a x i) (point a x j) - L e

def system (a : Placement) (L : Fin 18 → ℝ) (x : X) (r : EqI) : ℝ :=
  if h : r.val < 5 then normEq ⟨r.val,h⟩ x
  else edgeEq a L ⟨r.val - 5, by omega⟩ x

end
end Upper
