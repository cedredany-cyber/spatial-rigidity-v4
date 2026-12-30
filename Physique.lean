module
/- Daniel Kanaan. Revision 3, derived from the formal companion v4 (10.5281/zenodo.25529634). -/
public import Reflets

@[expose] public section
namespace CertificatCommun.Entier
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {n m : ℕ}
noncomputable section

/-- La quantité « squares » contient les carrés physiques, avant multiplication par N². -/
def physical (x : RV n) : RV n := ((2 * 10^160 / 10^50 : ℝ) • x)
def linearPhysical (E : Edges n) (y v : RV n) : RV n :=
 fun i => 2 * ∑ r, forms E i r y * forms E i r v

theorem physical_inj : Function.Injective (physical (n := n)) := by
 intro u v h
 funext i
 have hi := congrFun h i
 change (2 * 10^160 / 10^50 : ℝ) * u i = (2 * 10^160 / 10^50 : ℝ) * v i at hi
 exact mul_left_cancel₀ (by positivity : (2 * 10^160 / 10^50 : ℝ) ≠ 0) hi

theorem physical_dist (E : Edges n) (s : ZV n) (x : RV n)
    (h : distSys (forms E) (scale (fun i => s i * 10^100)) x = 0)
    (i : Fin n) : (∑ r, (forms E i r (physical x))^2) = (s i : ℝ) := by
 have hi := congrFun h i
 simp only [distSys,scale,Pi.zero_apply,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hi
 simp only [physical,map_smul,smul_eq_mul,mul_pow,← Finset.mul_sum]
 linarith only [hi]

theorem physical_lin (E : Edges n) (x v : RV n) (i : Fin n) :
   (rowMap (jac E x) v) i = 10^50 * linearPhysical E (physical x) v i := by
 change (∑ j, jac E x i j * v j) = _
 rw [jac_dot]
 simp only [linearPhysical,physical,map_smul,smul_eq_mul,mul_assoc,← Finset.mul_sum]
 ring

theorem physical_rank (E : Edges n) (x : RV n)
    (h : Function.Injective (rowMap (jac E x))) :
    Function.Injective (linearPhysical E (physical x)) := by
 intro u v huv
 apply h
 funext i
 rw [physical_lin, physical_lin,huv]

theorem positive_coord (C : ZV n) (x : RV n) (hx : InBox (scale C) x)
    (j : Fin n) (hj : 10^160 < C j) : 0 < physical x j := by
 have hb := unscale_bound C x hx j
 have hc := (Int.cast_lt (R := ℝ)).mpr hj
 simp only [Int.cast_pow,Int.cast_ofNat] at hc
 rw [abs_le] at hb
 change 0 < (2 * 10^160 / 10^50 : ℝ) * x j
 apply mul_pos (by positivity)
 linarith

theorem unscale_slot (C : ZV n) (x : RV n) (hx : InBox (scale C) x)
    (j : Option (Fin n)) :
    |2 * 10^160 * pick j x - (iz j C : ℝ)| ≤ 10^160 := by
 cases j with
 | none => simp [pick,iz]
 | some k => exact unscale_bound C x hx k

theorem no_collision (C : ZV n) (x : RV n) (hx : InBox (scale C) x)
    (a b : Option (Fin n)) (h : 2 * 10^160 < |iz a C - iz b C|) :
    pick a (physical x) ≠ pick b (physical x) := by
 intro he
 simp only [physical,map_smul,smul_eq_mul] at he
 have he' := mul_left_cancel₀ (by positivity : (2 * 10^160 / 10^50 : ℝ) ≠ 0) he
 have ha := unscale_slot C x hx a
 have hb := unscale_slot C x hx b
 have hc := (Int.cast_lt (R := ℝ)).mpr h
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_abs,Int.cast_sub] at hc
 have ht := abs_sub_le (iz a C : ℝ) (2 * 10^160 * pick a x) (iz b C : ℝ)
 rw [abs_sub_comm (iz a C : ℝ) (2 * 10^160 * pick a x)] at ht
 rw [he'] at ha ht
 linarith only [ha,hb,hc,ht]

end
end CertificatCommun.Entier
