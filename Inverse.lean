module
public import Init

@[expose] public section

namespace FullV3

def inverseScale : Int := 10 ^ 240

-- GMP's integer division truncates toward zero, including for negative pivots.
def scalePivot (first : Nat) (v : Int) (row : Array Int) : Array Int := Id.run do
  let mut out := row
  for j in [first:row.size] do
    let x := out.getD j 0
    if x != 0 then
      out := out.setIfInBounds j (Int.tdiv (inverseScale * x) v)
  return out

def subtractPivot (first : Nat) (m : Int) (pivot row : Array Int) : Array Int :=
    Id.run do
  let mut out := row
  for j in [first:pivot.size] do
    let x := pivot.getD j 0
    if x != 0 then
      out := out.setIfInBounds j (out.getD j 0 - Int.tdiv (m * x) inverseScale)
  return out

/-- Fixed-point Gauss–Jordan candidate for (10^480) J⁻¹.
The caller checks the resulting matrix by exact integer inequalities.
A non-square input or a zero pivot returns the zero matrix of size J.size. -/
def candidate (J : Array (Array Int)) : Array (Array Int) := Id.run do
  let n := J.size
  let zeroRow := Array.replicate n (0 : Int)
  if J.any (fun row => row.size != n) then return Array.replicate n zeroRow
  let mut a := J
  let mut b := Array.ofFn (fun i : Fin n => zeroRow.setIfInBounds i.val inverseScale)
  for p in [:n] do
    let mut pivot := p
    let mut v := (a.getD p #[]).getD p 0
    for i in [p+1:n] do
      let x := (a.getD i #[]).getD p 0
      if x.natAbs > v.natAbs then
        pivot := i
        v := x
    if v == 0 then return Array.replicate n zeroRow
    if pivot != p then
      a := a.swapIfInBounds p pivot
      b := b.swapIfInBounds p pivot
    -- Columns through p on the left will never be read again after this step.
    a := a.modify p (scalePivot (p + 1) v)
    b := b.modify p (scalePivot 0 v)
    let ap := a.getD p #[]
    let bp := b.getD p #[]
    for i in [:n] do
      if i == p then continue
      let m := (a.getD i #[]).getD p 0
      if m == 0 then continue
      a := a.modify i (subtractPivot (p + 1) m ap)
      b := b.modify i (subtractPivot 0 m bp)
  return b

end FullV3

namespace FullV3
set_option exponentiation.threshold 1024
variable {n : Nat}
abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Vec n

def rd (a : Array Int) (i : Fin n) : Int := a.getD i.val 0
def matrd (a : Array (Array Int)) (i j : Fin n) : Int := (a.getD i.val #[]).getD j.val 0

def isum (f : Fin n → Int) : Int := ((List.finRange n).map f).sum
def nsum (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum
def test (F : Vec n) (J : Mat n) (b : Vec n) (i : Fin n) : Bool :=
  Nat.blt ((isum fun k => b k * F k).natAbs + 10^160 *
    ((nsum fun j => ((if i = j then 10^480 else 0) - isum (fun k => b k * J k j)).natAbs) +
    (24 * 10^160) * nsum (fun k => (b k).natAbs))) (10^160 * 10^480)

def testAll (f : Vec n) (j : Mat n) : Bool :=
  let fs := Array.ofFn f
  let js := Array.ofFn fun i => Array.ofFn (j i)
  let bs := candidate js
  (List.finRange n).all fun i => test (rd fs) (matrd js) (matrd bs i) i

def numbers (s : String) : Array Int :=
  (s.splitOn " ").toArray.map (fun x => x.toInt?.getD 0)

end FullV3

namespace FullV3
variable {n : Nat}
abbrev Slots (n : Nat) := Fin n → Fin 3 → Option (Fin n)

def val (p : Option (Fin n)) (x : Vec n) : Int := match p with
 | none => 0
 | some j => x j
def indicator (p : Option (Fin n)) (j : Fin n) : Int := if p = some j then 1 else 0
def df (l r : Slots n) (x : Vec n) (i : Fin n) (a : Fin 3) : Int :=
  val (l i a) x - val (r i a) x
def cf (l r : Slots n) (i : Fin n) (a : Fin 3) (j : Fin n) : Int :=
  indicator (l i a) j - indicator (r i a) j

def checkOne (l r : Slots n) (s x : Vec n) : Bool :=
  testAll (fun i => (isum (fun a => df l r x i a ^ 2)) - s i)
    (fun i j => 2 * isum (fun a => df l r x i a * cf l r i a j))

def runAll {m : Nat} (l r : Slots n) (s : Vec n) (c : Fin m → Vec n) : Bool :=
  (List.finRange m).all (fun i => checkOne l r s (c i))
end FullV3

