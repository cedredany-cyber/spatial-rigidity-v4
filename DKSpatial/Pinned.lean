module

public import DKSpatial.Base
public import DKSpatial.Frame
public import DKSpatial.MatrixBound
public import DKSpatial.Edges

@[expose] public section

/-! The 15 free Cartesian coordinates give a placement in a fixed triangle.
    An injective pinned derivative implies that all remaining flexes are rigid. -/
namespace G160

theorem pos_frame (x : V ℝ) : FrameOK (pos x) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pos_fits (x : V ℝ) (hx : f x = 0) : Fits (pos x) := by
  intro e
  by_cases h : e.val < 15
  · have hh := congrFun hx (⟨e.val,h⟩ : I)
    change raw x ⟨e.val,h⟩ / 2 = 0 at hh
    have hz : raw x ⟨e.val,h⟩ = 0 := (div_eq_zero_iff.mp hh).resolve_right (by norm_num)
    simp only [bars18, dite_eq_left h]
    exact sub_eq_zero.mp hz
  · have cases : e = 15 ∨ e = 16 ∨ e = 17 := by omega
    rcases cases with rfl | rfl | rfl <;> norm_num [bars18, pos, Fin.val_ofNat]

private def pack (v : Node → Ax → ℝ) (j : I) : ℝ :=
  v ⟨j.val / 3 + 3, by omega⟩ ⟨j.val % 3, by omega⟩

private theorem pack_pos (x : V ℝ) : pack (pos x) = x := by
  funext j
  fin_cases j <;> rfl

theorem pos_injective : Function.Injective (pos (R := ℝ)) := by
  intro x y heq
  exact (pack_pos x).symm.trans ((congrArg pack heq).trans (pack_pos y))

private theorem vel_pack (v : Node → Ax → ℝ)
    (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) : vel (pack v) = v := by
  funext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  all_goals funext k; fin_cases k <;> rfl

theorem pos_rigid (x : V ℝ) (hj : Function.Injective (rowMap (jac x)))
    (v : Node → Ax → ℝ) (hv : ∀ e : Fin 18, FrameEdge (pos x) v (endpoints e).1 (endpoints e).2) :
    FrameRigid (pos x) v := by
  let E (i j : Node) := ∃ e, endpoints e = (i,j)
  refine frame_rigid (pos_frame x) E ⟨15,rfl⟩ ⟨16,rfl⟩ ⟨17,rfl⟩ ?_ v ?_
  · intro w h0 h1 h2 hE
    have hw := vel_pack w h0 h1 h2
    have hzero : rowMap (jac x) (pack w) = 0 := by
      funext e
      change (∑ j, jac x e j * pack w j) = 0
      rw [jac_dot]
      simp only [dv, hw]
      apply hE (bars e).1 (bars e).2.1
      refine ⟨⟨e.val,by omega⟩,?_⟩
      simp only [endpoints, bars18, dite_eq_left e.isLt]
    have hz : pack w = 0 := hj (hzero.trans (map_zero _).symm)
    rw [← hw, hz]
    funext i k
    simp [vel]
  · intro i j h
    obtain ⟨e,he⟩ := h
    have hf := hv e
    rw [he] at hf
    exact hf

end G160
