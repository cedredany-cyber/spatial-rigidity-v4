module

public import DKSpatial.Base
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace Upper
abbrev Bl := Fin 5
abbrev Coord := Fin 4
abbrev X := Bl → Coord → ℝ
abbrev EqI := Fin 20
abbrev Y := EqI → ℝ
abbrev Deg := Bl → ℕ
abbrev Fn := X → ℝ
def wt (b : Bl) : Deg := fun c => if c = b then 1 else 0
noncomputable section
def varF (b : Bl) (j : Coord) : Fn := fun x => x b j
inductive Bdd : Deg → Fn → Prop
  | const (d : Deg) (r : ℝ) : Bdd d (fun _ => r)
  | add {d : Deg} {f g : Fn} (hf : Bdd d f) (hg : Bdd d g) : Bdd d (f + g)
  | scale {d : Deg} (r : ℝ) {f : Fn} (hf : Bdd d f) : Bdd d (r • f)
  | times {d e : Deg} (b : Bl) (j : Coord) {f : Fn} (hf : Bdd e f)
      (he : e + wt b ≤ d) : Bdd d (varF b j * f)
def H (d : Deg) : Submodule ℝ Fn where
  carrier := {f | Bdd d f}
  zero_mem' := Bdd.const d 0
  add_mem' := Bdd.add
  smul_mem' r _ h := Bdd.scale r h
abbrev Fac := Bl × ℕ
def form (a : Fac) : Fn := fun x =>
  x a.1 0 + (a.2 : ℝ)*x a.1 1 + (a.2 : ℝ)^2*x a.1 2 + (a.2 : ℝ)^3*x a.1 3 + (a.2 : ℝ)^4
end
end Upper
