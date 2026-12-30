module
/- Daniel Kanaan. Revision 3, derived from the formal companion v4 (10.5281/zenodo.25529634). -/
public import Init

@[expose] public section
namespace Kanaan
abbrev Edge := Nat × Nat
def pairs (n : Nat) : List Edge :=
  (List.range n).flatMap (fun i =>
    (List.range (n-i-1)).map (fun j => (i+1, i+2+j)))
def code (n : Nat) (E : List Edge) : Nat :=
  (pairs n).foldl (fun c e => 2*c + if E.contains e then 1 else 0) 0
def send (p : List Nat) (e : Edge) : Edge :=
  let a := p[e.1]?.getD 0
  let b := p[e.2]?.getD 0
  (min a b, max a b)
def g160 : List Edge := [(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,6),(2,7),(2,8),
  (3,4),(3,7),(4,5),(4,7),(5,6),(5,7),(5,8),(6,8),(7,8)]
def g448 : List Edge := [(1,6),(1,7),(1,8),(1,9),(2,5),(2,7),(2,8),(2,9),
  (3,4),(3,5),(3,6),(3,9),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7),(7,9),(8,9)]
def g1664 : List Edge := [(1,4),(1,8),(1,9),(1,10),(2,5),(2,6),(2,7),(2,10),
  (3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),
  (6,7),(6,9),(8,10),(9,10)]
-- Tableau 2, Hexagon 2612.00798v1, indices de 0 à 9.
def table2 : List Edge := [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(4,5),(4,6),
  (5,1),(6,2),(5,7),(6,7),(0,7),(2,7),(4,8),(5,8),(6,8),(0,8),(1,8),(4,3),
  (4,9),(5,9),(6,9),(7,9)]
def map160 : List Nat := [0,5,7,3,2,8,4,6,1]
def map1664 : List Nat := [7,6,5,2,10,9,8,4,3,1]
def same {α : Type} [BEq α] (l r : List α) : Bool :=
  l.length == r.length && l.all r.contains && r.all l.contains
theorem encodings :
    same map160 [0,1,2,3,4,5,6,7,8] = true ∧
    code 8 (g160.map (send map160)) = 49724126 ∧
    code 9 g448 = 4076665507 ∧ code 10 g1664 = 4894450217603 ∧
    same map1664 [1,2,3,4,5,6,7,8,9,10] = true ∧
    same (table2.map (send map1664)) g1664 = true := by
  decide +kernel
end Kanaan
