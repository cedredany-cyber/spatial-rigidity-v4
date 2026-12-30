module
/- Daniel Kanaan. Revision 3, derived from the formal companion v4 (10.5281/zenodo.25529634). -/
public import Contraction

@[expose] public section
/- Daniel Kanaan · 22 décembre 2026.
   Passage des tests sur entiers au théorème analytique de contraction.
   Une case « none » vaut zéro, les autres sont des coordonnées libres. -/
namespace CertificatCommun.Entier
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
abbrev ZV (n : ℕ) := Fin n → ℤ
abbrev ZM (n : ℕ) := Fin n → ZV n
abbrev RV (n : ℕ) := Fin n → ℝ
abbrev RM (n : ℕ) := Fin n → RV n
abbrev Slots (n : ℕ) := Fin n → Fin 3 → Option (Fin n)
structure Edges (n : ℕ) where
  left : Slots n
  right : Slots n
variable {n m : ℕ}
noncomputable section

def pick : Option (Fin n) → RV n →ₗ[ℝ] ℝ
 | none => 0
 | some j => LinearMap.proj j

def iz (p : Option (Fin n)) (x : ZV n) : ℤ := match p with
 | none => 0
 | some j => x j

def delta (p : Option (Fin n)) (j : Fin n) : ℤ := if p = some j then 1 else 0

def forms (E : Edges n) : Coord n := fun i r => pick (E.left i r) - pick (E.right i r)

def diff (E : Edges n) (C : ZV n) (i : Fin n) (r : Fin 3) : ℤ :=
 iz (E.left i r) C - iz (E.right i r) C

def coeff (E : Edges n) (i : Fin n) (r : Fin 3) (j : Fin n) : ℤ :=
 delta (E.left i r) j - delta (E.right i r) j

def residual (E : Edges n) (T C : ZV n) : ZV n :=
 fun i => (∑ r, diff E C i r ^ 2) - T i

def jacZ (E : Edges n) (C : ZV n) : ZM n :=
 fun i j => 2 * ∑ r, diff E C i r * coeff E i r j

def jac (E : Edges n) (x : RV n) : RM n :=
 fun i j => (4 * 10^160) * ∑ r, forms E i r x * (coeff E i r j : ℝ)

def scale (C : ZV n) : RV n := fun i => (C i : ℝ) / (2 * 10^160)
def liftM (B : ZM n) : RM n := fun i j => (B i j : ℝ)

theorem pick_le (p : Option (Fin n)) (x : RV n) : |pick p x| ≤ ‖x‖ := by
 cases p with
 | none => simp [pick]
 | some j =>
   change |x j| ≤ ‖x‖
   rw [← Real.norm_eq_abs]
   exact norm_le_pi_norm x j

theorem coord_le (E : Edges n) (i : Fin n) (r : Fin 3) (x : RV n) :
    |forms E i r x| ≤ 2 * ‖x‖ := by
 unfold forms
 rw [LinearMap.sub_apply, two_mul]
 exact (abs_sub _ _).trans (add_le_add (pick_le _ x) (pick_le _ x))

theorem delta_dot (p : Option (Fin n)) (v : RV n) :
    (∑ j, (delta p j : ℝ) * v j) = pick p v := by
 cases p with
 | none => simp [pick,delta]
 | some k => simp [pick,delta,ite_mul]

theorem coeff_dot (E : Edges n) (i : Fin n) (r : Fin 3) (v : RV n) :
    (∑ j, (coeff E i r j : ℝ) * v j) = forms E i r v := by
 simp only [coeff, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, delta_dot,
   forms, LinearMap.sub_apply]

theorem jac_dot (E : Edges n) (x v : RV n) (i : Fin n) :
    (∑ j, jac E x i j * v j) = (4 * 10^160) * ∑ r, forms E i r x * forms E i r v := by
 simp only [jac,mul_assoc,Finset.sum_mul]
 rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
 congr 2
 apply Finset.sum_congr rfl
 intro r _
 rw [← Finset.mul_sum,coeff_dot]

theorem pick_scale (p : Option (Fin n)) (C : ZV n) :
    pick p (scale C) = (iz p C : ℝ) / (2 * 10^160) := by
 cases p <;> simp [pick,iz,scale]

theorem forms_scale (E : Edges n) (C : ZV n) (i : Fin n) (r : Fin 3) :
    forms E i r (scale C) = (diff E C i r : ℝ) / (2 * 10^160) := by
 simp only [forms,LinearMap.sub_apply,pick_scale,diff,Int.cast_sub,sub_div]

theorem jac_scale (E : Edges n) (C : ZV n) (i j : Fin n) :
    jac E (scale C) i j = (jacZ E C i j : ℝ) := by
 simp only [jac,forms_scale,jacZ,Int.cast_mul,Int.cast_sum,Int.cast_ofNat,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro r _
 ring

theorem dist_scale (E : Edges n) (T C : ZV n) (i : Fin n) :
    2 * distSys (forms E) (scale T) (scale C) i = (residual E T C i : ℝ) / 10^160 := by
 change 2 * (2 * 10^160 * (∑ r, (forms E i r (scale C))^2) - (T i : ℝ)/(2*10^160)) = _
 simp only [residual,forms_scale,Int.cast_sub,Int.cast_sum,Int.cast_pow,div_pow]
 simp only [
  div_eq_mul_inv,← Finset.sum_mul]
 ring

end

def drift (E : Edges n) (T C b : ZV n) : ℤ := ∑ k, b k * residual E T C k
def defect (E : Edges n) (C b : ZV n) (i j : Fin n) : ℤ :=
    (if i = j then 10^480 else 0) - ∑ k, b k * jacZ E C k j

/-- Version indexée de la comparaison Nat.blt effectuée dans chaque lot. -/
def rowOK (E : Edges n) (T C b : ZV n) (i : Fin n) : Bool :=
 Nat.blt ((drift E T C b).natAbs + 10^160 *
    ((∑ j, (defect E C b i j).natAbs) + (24 * 10^160) * ∑ k, (b k).natAbs)) (10^160 * 10^480)

noncomputable section

theorem row_cast (E : Edges n) (T C b : ZV n) (i : Fin n) (h : rowOK E T C b i = true) :
    |(drift E T C b : ℝ)| + 10^160 * ((∑ j, |(defect E C b i j : ℝ)|) +
    (24 * 10^160) * ∑ k, |(b k : ℝ)|) < 10^160 * 10^480 := by
 rw [rowOK, Nat.blt_eq] at h
 have hz := (Nat.cast_lt (α := ℤ)).mpr h
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,Int.natCast_natAbs] at hz
 have hr := (Int.cast_lt (R := ℝ)).mpr hz
 simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,Int.cast_abs] using hr

theorem row_real (E : Edges n) (T C : ZV n) (B : ZM n) (i : Fin n)
    (h : rowOK E T C (B i) i = true) :
    |∑ k, liftM B i k * (2 * distSys (forms E) (scale T) (scale C) k)| +
      (∑ j, |(if i=j then (10^480 : ℝ) else 0) - ∑ k, liftM B i k * jac E (scale C) k j|) +
      (24 * 10^160) * ∑ k, |liftM B i k| < 10^480 := by
 have hd : (∑ k, liftM B i k * (2 * distSys (forms E) (scale T) (scale C) k)) =
       (drift E T C (B i) : ℝ) / 10^160 := by
   simp only [liftM,dist_scale,drift,Int.cast_sum,Int.cast_mul,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
 have he (j : Fin n) :
     (if i=j then (10^480 : ℝ) else 0) - (∑ k, liftM B i k * jac E (scale C) k j) =
       (defect E C (B i) i j : ℝ) := by
   simp only [liftM,jac_scale,defect,Int.cast_sub,Int.cast_ite,Int.cast_pow,
      Int.cast_ofNat,Int.cast_zero,Int.cast_sum,Int.cast_mul]
 simp only [hd,he,abs_div,abs_of_pos (by positivity : (0:ℝ)<10^160)]
 unfold liftM
 have hh := row_cast E T C (B i) i h
 linarith only [hh]

theorem unscale_bound (C : ZV n) (x : RV n) (h : InBox (scale C) x) (j : Fin n) :
    |2 * 10^160 * x j - (C j : ℝ)| ≤ 10^160 := by
 have ht := h j
 unfold scale at ht
 rw [abs_le] at ht ⊢
 constructor <;> linarith

theorem separate (C D : ZV n) (h : ∃ j, 2 * 10^160 < |C j - D j|)
    (x : RV n) (hx : InBox (scale C) x) (hy : InBox (scale D) x) : False := by
 obtain ⟨j,hj⟩ := h
 have ha := unscale_bound C x hx j
 have hb := unscale_bound D x hy j
 have hc := (Int.cast_lt (R := ℝ)).mpr hj
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_abs,Int.cast_sub] at hc
 have ht := abs_sub_le (C j : ℝ) (2 * 10^160 * x j) (D j : ℝ)
 rw [abs_sub_comm (C j : ℝ) (2 * 10^160 * x j)] at ht
 linarith only [ha,hb,hc,ht]

theorem integer_roots [NeZero n] (E : Edges n) (T : ZV n)
    (C : Fin m → ZV n) (B : Fin m → ZM n)
    (hsep : ∀ a b, a ≠ b → ∃ j, 2 * 10^160 < |C a j - C b j|)
    (htest : ∀ a i, rowOK E T (C a) (B a i) i = true) :
    ∃ p : Fin m → RV n, Function.Injective p ∧ ∀ a, InBox (scale (C a)) (p a) ∧
       distSys (forms E) (scale T) (p a) = 0 ∧ Function.Injective (rowMap (jac E (p a))) :=
 distance_roots (fun a => scale (C a)) (forms E) (scale T) (jac E)
   (fun a => liftM (B a)) (coord_le E) (jac_dot E)
   (fun a b hab => separate (C a) (C b) (hsep a b hab))
   (fun a i => row_real E T (C a) (B a) i (htest a i))

end
end CertificatCommun.Entier
