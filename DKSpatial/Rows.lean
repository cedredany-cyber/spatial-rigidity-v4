module

public import DKSpatial.Bounded

@[expose] public section

namespace Upper
noncomputable section
abbrev Row := Fac × Option Fac
def tags (r : Row) : List Fac := r.1 :: r.2.toList
def valR (r : Row) : Fn := match r.2 with
  | none => form r.1
  | some a => form r.1 * form a
def degR (r : Row) : Deg := match r.2 with
  | none => wt r.1.1
  | some a => wt r.1.1 + wt a.1
def branches : List Row → List Bl → ℕ
  | [], bs => if ∀ b : Bl, bs.count b = 4 then 1 else 0
  | (a,none)::rows, bs => branches rows (a.1::bs)
  | (a,some b)::rows, bs => branches rows (a.1::bs) + branches rows (b.1::bs)
theorem valR_bdd (r : Row) : Bdd (degR r) (valR r) := by
  rcases r with ⟨a,_|b⟩
  · exact form_bdd a
  · exact (form_bdd a).mul (form_bdd b)
end
end Upper
