module
/- Daniel Kanaan. Revision 3, derived from the formal companion v4 (10.5281/zenodo.25529634). -/
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- Daniel Kanaan, 22 décembre 2026. Généralisation des quatre modules
   Fix, Analysis, MatrixBound et MatrixRoot de la preuve G160.
   Dimension variable, boîtes renormalisées, constante adaptée aux
   systèmes à 21, 24, 27 et 30 coordonnées. Le lien aux jeux de données est séparé. -/
namespace CertificatCommun
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
open scoped NNReal
variable {n : ℕ} [NeZero n]
local notation "Vd" => (Fin n → ℝ)
local notation "Md" => (Fin n → Fin n → ℝ)


theorem box_fixed_unique (c : Vd) (T : Vd → Vd) (e : Fin n → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hm : ∀ i, |T c i - c i| + e i * (1/2) < 1/2)
    (hl : ∀ x y : Vd, (∀ j, |x j - c j| ≤ 1/2) → (∀ j, |y j - c j| ≤ 1/2) →
      ∀ i, |T x i - T y i| ≤ e i * ‖x - y‖) :
    ∃! x : Vd, (∀ j, |x j - c j| ≤ 1/2) ∧ T x = x := by
  let s := Metric.closedBall c (1/2)
  have hr : (0:ℝ) ≤ 1/2 := by linarith
  have hbox (x : Vd) : x ∈ s ↔ ∀ j, |x j - c j| ≤ 1/2 := by
    simp only [s, Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq]
  have hc : c ∈ s := Metric.mem_closedBall_self hr
  have hmap : Set.MapsTo T s s := by
    intro x hx
    apply (hbox _).2
    intro i
    have hu : ‖x - c‖ ≤ 1/2 := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hx
    have hv := (hl x c ((hbox x).1 hx) ((hbox _).1 hc) i).trans
      (mul_le_mul_of_nonneg_left hu (he i))
    have ht := dist_triangle (T x i) (T c i) (c i)
    simp only [Real.dist_eq] at ht
    linarith only [ht, hv, hm i]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  let K : ℝ≥0 := ⟨e k, he k⟩
  have hlt : K < 1 := by
    change e k < (1:ℝ)
    linarith only [hm k, abs_nonneg (T c k - c k)]
  have hcon : ContractingWith K (hmap.restrict T s s) := by
    refine ⟨hlt, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ e k * dist x.val y.val
    apply (dist_pi_le_iff (mul_nonneg (he k) dist_nonneg)).2
    intro i
    rw [Real.dist_eq, dist_eq_norm]
    exact (hl _ _ ((hbox _).1 x.property) ((hbox _).1 y.property) i).trans
      (mul_le_mul_of_nonneg_right (hk i (Finset.mem_univ _)) (norm_nonneg _))
  have hs : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨x, hx, ht, _⟩ := ContractingWith.exists_fixedPoint' hs hmap hcon hc (edist_ne_top _ _)
  refine ⟨x, ⟨(hbox _).1 hx, ht⟩, ?_⟩
  intro y hy
  have y' : y ∈ s := (hbox y).2 hy.1
  have hx' : Function.IsFixedPt (hmap.restrict T s s) ⟨x, hx⟩ := Subtype.ext ht
  have hy' : Function.IsFixedPt (hmap.restrict T s s) ⟨y, y'⟩ := Subtype.ext hy.2
  exact congrArg Subtype.val (hcon.fixedPoint_unique' hy' hx')

theorem box_fixed (c : Vd) (T : Vd → Vd) (e : Fin n → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hm : ∀ i, |T c i - c i| + e i * (1/2) < 1/2)
    (hl : ∀ x y : Vd, (∀ j, |x j - c j| ≤ 1/2) → (∀ j, |y j - c j| ≤ 1/2) →
      ∀ i, |T x i - T y i| ≤ e i * ‖x - y‖) :
    ∃ x : Vd, (∀ j, |x j - c j| ≤ 1/2) ∧ T x = x :=
  (box_fixed_unique c T e he hm hl).exists




def InBox (c x : Vd) : Prop := ∀ j, |x j - c j| ≤ 1/2

omit [NeZero n] in
/-- If the defect of a linear endomorphism is strictly contractive
in every coordinate, the endomorphism is injective. -/
theorem defect_injective (A : Vd →ₗ[ℝ] Vd) (e : Vd)
    (hlt : ∀ i, e i < 1)
    (hdefect : ∀ v : Vd, ∀ i, |v i - A v i| ≤ e i * ‖v‖) :
    Function.Injective A := by
  intro u v huv
  by_contra huv'
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr huv')
  have small : ‖u - v‖ < ‖u - v‖ := by
    apply (pi_norm_lt_iff hn).2
    intro i
    have h := hdefect (u - v) i
    rw [map_sub, huv, sub_self, Pi.zero_apply, sub_zero] at h
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt h (mul_lt_of_lt_one_left hn (hlt i))
  exact (lt_irrefl _) small

/-- The box contains a zero, with injective proposed linearization.
The same coordinatewise error vector controls both tests. -/
theorem certify_box (c : Vd) (f : Vd → Vd) (J : Vd → Vd →ₗ[ℝ] Vd)
    (B : Vd →ₗ[ℝ] Vd) (e h : Vd)
    (he : ∀ i, 0 ≤ e i)
    (hmargin : ∀ i, h i + e i * (1/2) < 1/2)
    (hd : ∀ i, |B (f c) i| ≤ h i)
    (hstep : ∀ x y, InBox c x → InBox c y →
      ∀ i, |(x-y) i - B (f x - f y) i| ≤ e i * ‖x - y‖)
    (hJ : ∀ x, InBox c x → ∀ v : Vd, ∀ i, |v i - B (J x v) i| ≤ e i * ‖v‖) :
    ∃ x, InBox c x ∧ f x = 0 ∧ Function.Injective (J x) := by
  let T : Vd → Vd := fun x => x - B (f x)
  have hm (i : Fin n) : |T c i - c i| + e i * (1/2) < 1/2 := by
    have hci : T c i - c i = - B (f c) i := by
      change c i - B (f c) i - c i = _
      linarith
    rw [hci, abs_neg]
    linarith only [hmargin i, hd i]
  have hl (x y : Vd) (hx : InBox c x) (hy : InBox c y) (i : Fin n) :
      |T x i - T y i| ≤ e i * ‖x - y‖ := by
    change |x i - B (f x) i - (y i - B (f y) i)| ≤ _
    rw [sub_sub_sub_comm]
    simpa only [map_sub, Pi.sub_apply] using hstep x y hx hy i
  obtain ⟨x, hx, ht⟩ := box_fixed c T e he hm hl
  have hlt (i : Fin n) : e i < 1 := by
    linarith only [hmargin i, hd i, abs_nonneg (B (f c) i)]
  have hinj := defect_injective (B.comp (J x)) e hlt (hJ x hx)
  have hJinj : Function.Injective (J x) := fun _ _ h => hinj (congrArg B h)
  have hsurj : Function.Surjective B := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj y
    exact ⟨J x z, hz⟩
  have hBinj : Function.Injective B := LinearMap.injective_iff_surjective.mpr hsurj
  refine ⟨x, hx, hBinj ?_, hJinj⟩
  rw [map_zero]
  change x - B (f x) = x at ht
  have hs := sub_eq_iff_eq_add.mp ht
  exact add_left_cancel (hs.symm.trans (add_zero x).symm)




def rowMap (A : Md) : Vd →ₗ[ℝ] Vd where
  toFun v i := ∑ k, A i k * v k
  map_add' v w := by
    funext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' t v := by
    funext j
    simp [Finset.mul_sum, mul_left_comm]

noncomputable def preMap (A : Md) : Vd →ₗ[ℝ] Vd where
  toFun v i := (∑ k, A i k * v k) / (10^480 : ℝ)
  map_add' v w := by
    funext j
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' t v := by
    funext j
    simp [← mul_div_assoc, Finset.mul_sum, mul_left_comm]

omit [NeZero n] in
private theorem weighted_bound (a u : Vd) (r : ℝ) (hu : ∀ j, |u j| ≤ r) :
    |∑ j, a j * u j| ≤ (∑ j, |a j|) * r := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)

omit [NeZero n] in
/-- Transfer an absolute error estimate on the unpreconditioned equations
    to one row of the candidate fixed point map. -/
theorem row_bound (b : Vd) (J : Md) (i : Fin n) (v w : Vd)
    (h : ∀ k, |w k - ∑ j, J k j * v j| ≤ (24 * 10^160) * ‖v‖) :
    |v i - (∑ k, b k * w k) / (10^480 : ℝ)| ≤
    ((∑ j, |(if i=j then (10^480 : ℝ) else 0) - ∑ k, b k * J k j|) +
       (24 * 10^160) * ∑ k, |b k|) / (10^480 : ℝ) * ‖v‖ := by
  let D : ℝ := 10^480
  have hp : 0 < D := by unfold D; positivity
  let a : Vd := fun j => (if i=j then D else 0) - ∑ k, b k * J k j
  let u : Vd := fun k => w k - ∑ j, J k j * v j
  have ha : |∑ j, a j * v j| ≤ (∑ j, |a j|) * ‖v‖ := by
    apply weighted_bound
    intro j
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v j
  have hb : |∑ k, b k * u k| ≤ (∑ k, |b k|) * ((24 * 10^160) * ‖v‖) :=
    weighted_bound b u _ h
  have hsum : (∑ j, (∑ k, b k * J k j) * v j) =
      ∑ k, b k * ∑ j, J k j * v j := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hid : (∑ j, a j * v j) - (∑ k, b k * u k) =
      D * v i - ∑ k, b k * w k := by
    simp only [a, u, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    simp [ite_mul]
  have eq : v i - (∑ k, b k * w k) / D =
      ((∑ j, a j * v j) - (∑ k, b k * u k)) / D := by
    rw [hid, sub_div, mul_div_cancel_left₀ _ hp.ne']
  change |v i - (∑ k, b k * w k) / D| ≤ ((∑ j, |a j|) + (24 * 10^160) * ∑ k, |b k|) / D * ‖v‖
  rw [eq, abs_div, abs_of_pos hp, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  refine ((abs_sub _ _).trans (add_le_add ha hb)).trans ?_
  exact le_of_eq (by ring)



/-- The finite row test suffices once the two first-order remainder
    estimates have been verified on the original distance equations. -/
theorem matrix_root (c : Vd) (f : Vd → Vd) (J : Vd → Md) (B : Md)
    (test : ∀ i, |∑ k, B i k * (2 * f c k)| +
        (∑ j, |(if i=j then (10^480 : ℝ) else 0) - ∑ k, B i k * J c k j|) +
        (24 * 10^160) * ∑ k, |B i k| < 10^480)
    (hstep : ∀ x y, InBox c x → InBox c y →
        ∀ k, |(f x - f y) k - ∑ j, J c k j * (x-y) j| ≤ (24 * 10^160) * ‖x - y‖)
    (hJ : ∀ x, InBox c x → ∀ v : Vd, ∀ k,
        |(rowMap (J x) v) k - ∑ j, J c k j * v j| ≤ (24 * 10^160) * ‖v‖) :
    ∃ x, InBox c x ∧ f x = 0 ∧ Function.Injective (rowMap (J x)) := by
  let e : Vd := fun i =>
    ((∑ j, |(if i=j then (10^480 : ℝ) else 0) - ∑ k, B i k * J c k j|) +
       (24 * 10^160) * ∑ k, |B i k|) / (10^480 : ℝ)
  let d : Vd := fun i => |preMap B (f c) i|
  apply certify_box c f (fun x => rowMap (J x)) (preMap B) e d
  · intro i
    unfold e
    positivity
  · intro i
    have h := test i
    have twice : (∑ k, B i k * (2 * f c k)) = 2 * ∑ k, B i k * f c k := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [twice, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    change |(∑ k, B i k * f c k) / (10 ^ 480 : ℝ)| + e i * (1/2) < 1 / 2
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 480)]
    unfold e
    field_simp
    linarith only [h]
  · intro i
    exact le_rfl
  · intro x y hx hy i
    exact row_bound (B i) (J c) i (x-y) (f x-f y) (hstep x y hx hy)
  · intro x hx v i
    exact row_bound (B i) (J c) i v (rowMap (J x) v) (hJ x hx v)


-- Pour une famille de boîtes disjointes du même système.
theorem distinct_roots {m : ℕ} (c : Fin m → Vd) (f : Vd → Vd)
    (J : Vd → Md) (B : Fin m → Md)
    (disj : ∀ a b, a ≠ b → ∀ x, InBox (c a) x → ¬ InBox (c b) x)
    (test : ∀ a i, |∑ k, B a i k * (2 * f (c a) k)| +
        (∑ j, |(if i=j then (10^480 : ℝ) else 0) - ∑ k, B a i k * J (c a) k j|) +
        (24 * 10^160) * ∑ k, |B a i k| < 10^480)
    (hstep : ∀ a x y, InBox (c a) x → InBox (c a) y →
        ∀ k, |(f x - f y) k - ∑ j, J (c a) k j * (x-y) j| ≤ (24 * 10^160) * ‖x - y‖)
    (hJ : ∀ a x, InBox (c a) x → ∀ v : Vd, ∀ k,
        |(rowMap (J x) v) k - ∑ j, J (c a) k j * v j| ≤ (24 * 10^160) * ‖v‖) :
    ∃ p : Fin m → Vd, Function.Injective p ∧
        ∀ a, InBox (c a) (p a) ∧ f (p a) = 0 ∧ Function.Injective (rowMap (J (p a))) := by
  have hh := fun a => matrix_root (c a) f J (B a) (test a) (hstep a) (hJ a)
  let p := fun a => Classical.choose (hh a)
  have hp := fun a => Classical.choose_spec (hh a)
  refine ⟨p, ?_, hp⟩
  intro a b hab
  by_contra hne
  apply disj a b hne (p a) (hp a).1
  rw [hab]
  exact (hp b).1

omit [NeZero n] in
theorem scalar_linear (a c u v : ℝ) (_hu : 0 ≤ u) (hv : |v| ≤ 2*u)
    (ha : |a - c| ≤ 1) : |a*v - c*v| ≤ 2*u := by
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul ha hv (abs_nonneg _) zero_le_one).trans (by rw [one_mul])

omit [NeZero n] in
theorem scalar_quadratic (a b c u : ℝ) (hu : 0 ≤ u)
    (ha : |a-c| ≤ 1) (hb : |b-c| ≤ 1) (hab : |a-b| ≤ 2*u) :
    |(a^2-b^2)/2 - c*(a-b)| ≤ 2*u := by
  have hm : |(a+b)/2 - c| ≤ 1 := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  rw [show (a^2-b^2)/2 = (a+b)/2 * (a-b) by ring]
  exact scalar_linear _ _ _ _ hu hab hm

omit [NeZero n] in
theorem scalar_three (a b c u : ℝ) (ha : |a| ≤ 2*u)
    (hb : |b| ≤ 2*u) (hc : |c| ≤ 2*u) : |a+b+c| ≤ 6*u := by
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

-- En coordonnées où le rayon est 1/2, f = F(2 R x)/(2 R), R = 10^160.
abbrev Coord (n : ℕ) := Fin n → Fin 3 → ((Fin n → ℝ) →ₗ[ℝ] ℝ)
noncomputable def distSys (L : Coord n) (S : Vd) (x : Vd) : Vd :=
  fun i => (2 * 10^160) * (∑ j, (L i j x)^2) - S i

omit [NeZero n] in
theorem in_norm (x c : Vd) (h : InBox c x) : ‖x-c‖ ≤ (1:ℝ)/2 := by
  rw [← dist_eq_norm]
  exact (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/2)).mpr
    (by simpa only [Real.dist_eq, InBox] using h)

omit [NeZero n] in
theorem sum_three_bound (a : Fin 3 → ℝ) (u : ℝ) (h : ∀ i, |a i| ≤ 2*u) :
    |(4 * 10^160) * ∑ j, a j| ≤ (24 * 10^160) * u := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * 10^160)]
  have hs : |∑ j, a j| ≤ 6*u := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    norm_num at h1
    linarith
  exact (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 4 * 10^160)).trans
    (le_of_eq (by ring))

/-- The row test implies distinct regular roots in disjoint boxes for a
    common system of squared distances. J must represent its exact linearization. -/
theorem distance_roots {m : ℕ} (c : Fin m → Vd) (L : Coord n) (S : Vd)
    (J : Vd → Md) (B : Fin m → Md)
    (coord : ∀ i j x, |L i j x| ≤ 2 * ‖x‖)
    (linear : ∀ x v : Vd, ∀ i, (∑ j, J x i j * v j) =
       (4 * 10^160) * ∑ j, L i j x * L i j v)
    (disj : ∀ a b, a ≠ b → ∀ x, InBox (c a) x → ¬ InBox (c b) x)
    (test : ∀ a i, |∑ k, B a i k * (2 * distSys L S (c a) k)| +
        (∑ j, |(if i=j then (10^480 : ℝ) else 0) - ∑ k, B a i k * J (c a) k j|) +
        (24 * 10^160) * ∑ k, |B a i k| < 10^480) :
    ∃ p : Fin m → Vd, Function.Injective p ∧ ∀ a, InBox (c a) (p a) ∧
       distSys L S (p a) = 0 ∧ Function.Injective (rowMap (J (p a))) := by
  have bound (a : Fin m) (x : Vd) (hx : InBox (c a) x) (i : Fin n) (j : Fin 3) :
      |L i j x - L i j (c a)| ≤ 1 := by
    rw [← map_sub]
    exact (coord i j _).trans (by linarith only [in_norm _ _ hx])
  apply distinct_roots c _ J B disj test
  · intro a x y hx hy i
    rw [linear]
    let r : Fin 3 → ℝ := fun j =>
      ((L i j x)^2 - (L i j y)^2)/2 - L i j (c a) * (L i j x - L i j y)
    have h (j : Fin 3) : |r j| ≤ 2 * ‖x-y‖ :=
      scalar_quadratic _ _ _ _ (norm_nonneg _) (bound a x hx i j) (bound a y hy i j)
        (by rw [← map_sub]; exact coord i j _)
    have eq : (distSys L S x - distSys L S y) i -
        (4 * 10^160) * ∑ j, L i j (c a) * L i j (x-y) =
        (4 * 10^160) * ∑ j, r j := by
      simp only [distSys, Pi.sub_apply, r, map_sub, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      ring
    rw [eq]
    exact sum_three_bound r _ h
  · intro a x hx v i
    change |(∑ j, J x i j * v j) - ∑ j, J (c a) i j * v j| ≤ _
    rw [linear, linear, ← mul_sub, ← Finset.sum_sub_distrib]
    apply sum_three_bound
    intro j
    exact scalar_linear _ _ _ _ (norm_nonneg _) (coord i j v) (bound a x hx i j)
end CertificatCommun
