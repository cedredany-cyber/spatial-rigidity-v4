module

public import DKSpatial.Special
public import DKSpatial.LiftDefs

@[expose] public section

namespace Upper
open G160

private theorem bdd_sub {d : Deg} {f g : Fn} (hf : Bdd d f) (hg : Bdd d g) :
    Bdd d (f - g) := (H d).sub_mem hf hg

private def nodeWt (i : Node) : Deg := if i.val < 3 then 0 else wt (blockOf i)

private theorem point_bdd (a : Placement) (i : Node) (k : Ax) :
    Bdd (nodeWt i) (fun x => point a x i k) := by
  by_cases h : i.val < 3
  · simp only [point, h, ite_true]
    exact .const _ _
  · simp only [point, nodeWt, h, ite_false]
    exact var_bdd _ _

private theorem height_bdd (a : Placement) (i : Node) :
    Bdd (nodeWt i) (fun x => height a x i) := by
  by_cases h : i.val < 3
  · simp only [height, h, ite_true]
    exact .const _ _
  · simp only [height, nodeWt, h, ite_false]
    exact var_bdd _ _

private theorem normEq_bdd (b : Bl) : Bdd (wt b + wt b) (normEq b) := by
  have sq (j : Coord) := (var_bdd b j).mul (var_bdd b j)
  exact bdd_sub ((var_bdd b 3).mono (by intro i; simp)) (((sq 0).add (sq 1)).add (sq 2))

private theorem edgeEq_bdd (a : Placement) (L : Fin 18 → ℝ) (e : Fin 18) :
    Bdd (nodeWt (endpoints e).1 + nodeWt (endpoints e).2) (edgeEq a L e) := by
  let i := (endpoints e).1
  let j := (endpoints e).2
  have term (k : Ax) := (point_bdd a i k).mul (point_bdd a j k)
  have dots := ((term 0).add (term 1)).add (term 2)
  have heights : Bdd (nodeWt i + nodeWt j)
      ((fun x => height a x i) + (fun x => height a x j)) :=
    .add ((height_bdd a i).mono (by intro b; simp)) ((height_bdd a j).mono (by intro b; simp))
  exact bdd_sub (bdd_sub heights (.scale 2 dots)) (.const _ (L e))

private def sysDegree (i : EqI) : Deg :=
  if h : i.val < 5 then wt ⟨i.val, h⟩ + wt ⟨i.val, h⟩
  else
    let e : Fin 18 := ⟨i.val - 5, by omega⟩
    nodeWt (endpoints e).1 + nodeWt (endpoints e).2

private theorem degree_match : ∀ i : EqI, ∀ b : Bl, degR (spec i) b = sysDegree i b := by
  decide +kernel

theorem system_bdd (a : Placement) (L : Fin 18 → ℝ) (i : EqI) :
    Bdd (degR (spec i)) (fun x => system a L x i) := by
  rw [funext (degree_match i)]
  by_cases h : i.val < 5
  · simp only [system, sysDegree, dite_eq_left h]
    exact normEq_bdd _
  · simp only [system, sysDegree, dite_eq_right h]
    exact edgeEq_bdd _ _ _

private noncomputable def commonRoot : X := fun _ => ![0, -6, 11, -6]

private theorem commonRoot_form (a : Fac) (ha : a.2 < 4) : form a commonRoot = 0 := by
  rcases a with ⟨b, n⟩
  change n < 4 at ha
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [form, commonRoot]

private theorem commonRoot_row (r : Row) (hr : (tags r).any (fun a => a.2 < 4)) :
    valR r commonRoot = 0 := by
  rcases r with ⟨a, _|b⟩
  · exact commonRoot_form a (by simpa [tags] using hr)
  · simp only [valR, Pi.mul_apply, mul_eq_zero]
    simp [tags] at hr
    exact hr.imp (commonRoot_form a) (commonRoot_form b)

theorem special_zero : ∃ z, special z = 0 := by
  have h : ∀ i, (tags (spec i)).any (fun a => a.2 < 4) = true := by decide +kernel
  exact ⟨commonRoot, funext (fun i => commonRoot_row _ (h i))⟩

end Upper
