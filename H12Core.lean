module
public import H12Pack
public import H12Geo
public import Metrics
@[expose] public section
namespace CertificatCommun.Entier.H12
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

structure TestedList (l : List (ZV 30)) : Prop where
  valid : ∀ c ∈ l, Tested c
theorem emptyK : TestedList [] := ⟨by simp⟩
theorem moreK {x : ZV 30} {xs : List (ZV 30)}
    (hx : Tested x) (t : TestedList xs) : TestedList (x :: xs) :=
  ⟨List.forall_mem_cons.mpr ⟨hx, t.valid⟩⟩
theorem appendChecks {xs ys : List (ZV 30)}
    (hx : TestedList xs) (hy : TestedList ys) : TestedList (xs ++ ys) := by
  constructor
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact hx.valid c h
  · exact hy.valid c h

/-- Only the length and two boundary coordinates cross module boundaries. -/
def Batch (n : ℕ) (a b : ℤ) : Prop :=
  ∃ (l : List (ZV 30)) (lo hi : ZV 30), l.length = n ∧ GeoBlock l lo hi ∧
    TestedList l ∧ lo 25 = a ∧ hi 25 = b

theorem join {n n' : ℕ} {a x y b : ℤ}
    (u : Batch n a x) (v : Batch n' y b) (h : x + 2 * 10^160 < y) :
    Batch (n + n') a b := by
  obtain ⟨l,la,lx,hl,gl,tl,ea,ex⟩ := u
  obtain ⟨r,ry,rb,hr,gr,tr,ey,eb⟩ := v
  exact ⟨l++r,la,rb,by rw [List.length_append, hl, hr],
    geoJoin gl gr (by rw [ex,ey]; exact h), appendChecks tl tr,ea,eb⟩

theorem lower_from_rows (C : Centres)
    (h1 : spaced C 25 25 = true) (h2 : geometry C = true)
    (h3 : ∀ a, Tested (C a)) :
    realised u v s 7424 := by
  have H (i : Fin 7424) : 10^160 < C i 5 ∧ ∀ b : Bool, good (reflected σ C (b,i)) :=
    of_decide_eq_true (every_eq _ h2 i)
  have sep := sepTwo C σ 25 25 5 (by decide +kernel) h1 (fun i => (H i).1)
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice h3
  apply placements V u v E s (reflected σ C) 5 6 4 14 13
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun i => ⟨((H i.2).2 i.1).1, ((H i.2).2 i.1).2.1⟩
  · exact fun i => ((H i.2).2 i.1).2.2
  · exact twice_roots E T C B σ reflection sep hB


theorem finish {a b : ℤ} (h : Batch 7424 a b) : AtLeast u v metric 14848 := by
  obtain ⟨l,lo,hi,len,hg,ht,_,_⟩ := h
  let C : Centres := fun i => l.getD i.val lo
  apply physical_bound
  apply lower_from_rows C (lineK hg len lo) (shapeK hg len lo)
  intro i
  apply ht.valid
  have he : i.val < l.length := len.symm ▸ i.isLt
  change l.getD i.val lo ∈ l
  rw [← List.getElem_eq_getD (h := he)]
  exact List.getElem_mem he
end CertificatCommun.Entier.H12
