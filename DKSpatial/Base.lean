module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace G160
abbrev I := Fin 15
abbrev Node := Fin 8
abbrev Ax := Fin 3
abbrev V (R : Type) := I → R
abbrev Mat (R : Type) := I → I → R

def bars : I → Node × Node × ℕ := ![
  (0,3,354026), (0,4,2631106), (0,5,2846869), (1,5,1799800), (1,6,609988),
  (1,7,2068300), (2,3,1), (2,6,20164), (3,4,2277081), (3,6,20165),
  (4,5,3446484), (4,6,2297245), (4,7,3818847), (5,7,4132292), (6,7,1232501)]
def bars18 (e : Fin 18) : Node × Node × ℕ :=
  if h : e.val < 15 then bars ⟨e.val,h⟩
  else if e.val = 15 then (0,1,943849)
  else if e.val = 16 then (0,2,354025) else (1,2,589824)
def endpoints (e : Fin 18) : Node × Node := ((bars18 e).1, (bars18 e).2.1)

def idx (i : Node) (k : Ax) : I := ⟨((i.val - 3)*3+k.val)%15, Nat.mod_lt _ (by decide)⟩
variable {R : Type} [CommRing R]
def pos (x : V R) (i : Node) (k : Ax) : R :=
  if i.val < 3 then
    if i.val = 0 ∧ k.val = 0 then 595000000000
    else if i.val = 1 ∧ k.val = 1 then 768000000000 else 0
  else x (idx i k)
def vel (v : V R) (i : Node) (k : Ax) : R :=
  if i.val < 3 then 0 else v (idx i k)
def hit (i : Node) (k : Ax) (j : I) : R :=
  if i.val < 3 then 0 else if idx i k = j then 1 else 0
def dif (x : V R) (e : I) (k : Ax) : R :=
  pos x (bars e).1 k - pos x (bars e).2.1 k
def dv (v : V R) (e : I) (k : Ax) : R :=
  vel v (bars e).1 k - vel v (bars e).2.1 k
def coeff (e : I) (k : Ax) (j : I) : R :=
  hit (bars e).1 k j - hit (bars e).2.1 k j
def raw (x : V R) (e : I) : R :=
  dif x e 0 ^ 2 + dif x e 1 ^ 2 + dif x e 2 ^ 2 - ((bars e).2.2 : R) * 1000000000000000000
def jac (x : V R) (e j : I) : R :=
  dif x e 0 * coeff e 0 j + dif x e 1 * coeff e 1 j + dif x e 2 * coeff e 2 j

noncomputable def f (x : V ℝ) (e : I) : ℝ := raw x e / 2
def Fits (p : Node → Ax → ℝ) : Prop :=
  ∀ e : Fin 18, (p (bars18 e).1 0 - p (bars18 e).2.1 0)^2 +
                 (p (bars18 e).1 1 - p (bars18 e).2.1 1)^2 +
                 (p (bars18 e).1 2 - p (bars18 e).2.1 2)^2 =
                  ((bars18 e).2.2 : ℝ) * 1000000000000000000
end G160
