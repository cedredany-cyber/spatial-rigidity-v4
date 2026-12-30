module
public import Finite

@[expose] public section

namespace CertificatCommun.Entier.PairArithmetic
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

def pos : Int → Nat | Int.ofNat n => n | Int.negSucc _ => 0
def neg : Int → Nat | Int.ofNat _ => 0 | Int.negSucc n => Nat.succ n
def pp (x y : Int) := Nat.add (Nat.mul (pos x) (pos y)) (Nat.mul (neg x) (neg y))
def nn (x y : Int) := Nat.add (Nat.mul (pos x) (neg y)) (Nat.mul (neg x) (pos y))
def diffAbs (x y : Nat) := Nat.add (Nat.sub x y) (Nat.sub y x)

theorem split_int (x : ℤ) : (pos x : ℤ) - neg x = x := by
  cases x <;> simp only [pos, neg, Int.ofNat_eq_natCast] <;> omega

theorem pp_zero (x : ℤ) : pp x 0 = 0 := by
  change pos x * 0 + neg x * 0 = 0
  simp

theorem nn_zero (x : ℤ) : nn x 0 = 0 := by
  change pos x * 0 + neg x * 0 = 0
  simp

theorem mul_split (x y : ℤ) : (pp x y : ℤ) - nn x y = x * y := by
  change ((pos x * pos y + neg x * neg y : ℕ) : ℤ) -
    ((pos x * neg y + neg x * pos y : ℕ) : ℤ) = x * y
  simp only [Int.natCast_add, Int.natCast_mul]
  calc
    _ = ((pos x : ℤ) - neg x) * ((pos y : ℤ) - neg y) := by ring
    _ = _ := by rw [split_int, split_int]

theorem abs_split (x y : ℕ) : ((x:ℤ) - y).natAbs = diffAbs x y := by
  change ((x:ℤ) - y).natAbs = (x - y) + (y - x)
  omega

variable {n : ℕ}

theorem dot_split (b f : ZV n) :
    (∑ k, b k * f k) =
    ((∑ k, pp (b k) (f k) : ℕ) : ℤ) - ((∑ k, nn (b k) (f k) : ℕ) : ℤ) := by
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, mul_split]

theorem drift_split (E : Edges n) (T C b : ZV n) :
    (drift E T C b).natAbs =
    diffAbs (∑ k, pp (b k) (residual E T C k)) (∑ k, nn (b k) (residual E T C k)) := by
  rw [drift, dot_split, abs_split]

theorem defect_split (E : Edges n) (C b : ZV n) (i j : Fin n) :
    (defect E C b i j).natAbs =
    diffAbs ((if i = j then 10^480 else 0) + ∑ k, nn (b k) (jacZ E C k j))
      (∑ k, pp (b k) (jacZ E C k j)) := by
  unfold defect
  rw [dot_split b (fun k => jacZ E C k j), ← abs_split]
  simp only [Int.natCast_add, apply_ite Nat.cast, Int.natCast_pow, Nat.cast_ofNat, Int.natCast_zero]
  congr 1
  ring

def pairRow (E : Edges n) (T C b : ZV n) (i : Fin n) : Bool :=
  Nat.blt (diffAbs (∑ k, pp (b k) (residual E T C k)) (∑ k, nn (b k) (residual E T C k)) +
    10^160 * ((∑ j, diffAbs ((if i = j then 10^480 else 0) + ∑ k, nn (b k) (jacZ E C k j))
      (∑ k, pp (b k) (jacZ E C k j))) + (24 * 10^160) * ∑ k, (b k).natAbs)) (10^160 * 10^480)

theorem rowOK_pair (E : Edges n) (T C b : ZV n) (i : Fin n) :
    rowOK E T C b i = pairRow E T C b i := by
  simp only [rowOK, pairRow, drift_split, defect_split]

end CertificatCommun.Entier.PairArithmetic
