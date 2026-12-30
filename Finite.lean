module
public import PontEntier
public import Inverse

@[expose] public section

namespace CertificatCommun.Entier
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {n m : ℕ}

open FullV3

def every (p : Fin m → Bool) : Bool := (List.finRange m).all p

theorem every_eq (p : Fin m → Bool) (h : every p = true) (i : Fin m) : p i = true := by
  exact List.all_eq_true.mp h i (by simp)

theorem rd_eq (f : Vec n) : @rd n (Array.ofFn f) = f := by
  funext i
  simp [rd, Array.getD, i.isLt]

theorem matrd_eq (f : Mat n) : @matrd n (Array.ofFn fun i => Array.ofFn (f i)) = f := by
  funext i j
  simp [matrd, Array.getD, i.isLt, j.isLt]

theorem isum_eq (f : Fin n → Int) : isum f = ∑ i, f i := by
  simpa only [List.toFinset_finRange] using! (List.sum_toFinset f (List.nodup_finRange n)).symm

theorem nsum_eq (f : Fin n → Nat) : nsum f = ∑ i, f i := by
  simpa only [List.toFinset_finRange] using! (List.sum_toFinset f (List.nodup_finRange n)).symm

def cube (E : Edges n) (T C : ZV n) : Bool := testAll (residual E T C) (jacZ E C)

theorem cube_sound (E : Edges n) (T C : ZV n) (h : cube E T C = true) :
    ∃ B : ZM n, ∀ i, rowOK E T C (B i) i = true := by
  simp only [cube, testAll, rd_eq, matrd_eq, test, nsum_eq, isum_eq] at h
  exact ⟨matrd (candidate (Array.ofFn fun i => Array.ofFn (jacZ E C i))), every_eq _ h⟩

theorem many (E : Edges n) (T : ZV n) (C : Fin m → ZV n)
    (h : every (fun a => cube E T (C a)) = true) :
    ∃ B : Fin m → ZM n, ∀ a i, rowOK E T (C a) (B a i) i = true := by
  exact Classical.axiomOfChoice (fun a => cube_sound E T (C a) (every_eq _ h a))


theorem full_check (E : Edges n) (T : ZV n) (C : Fin m → ZV n)
    (h : FullV3.runAll E.left E.right T C = true) :
    every (fun a => cube E T (C a)) = true := by
  simp only [runAll, checkOne, isum_eq] at h
  exact h
end CertificatCommun.Entier

