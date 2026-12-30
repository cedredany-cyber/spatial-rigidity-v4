module
public import H12Theory

@[expose] public section
namespace CertificatCommun.Entier.H12
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/- The supplied x order is bijective by strict increase and finiteness. -/
def gx (C : ZV 30) (p : List (Fin 12)) (i : Fin 12) : ℤ :=
  iz (V (p.getD i.val 0) 0) C

def boxGeometry (C : ZV 30) (p : List (Fin 12)) : Bool :=
  decide (10^160 < C 5 ∧ 10^160 < C 14 ∧ 10^160 < C 13 ∧
    ∀ i : Fin 11, gx C p i.castSucc + 2 * 10^160 < gx C p i.succ)

theorem xUnchanged (C : ZV 30) (a : Fin 12) :
    iz (V a 0) (flip σ C) = iz (V a 0) C := by
  have hx : ∀ (i : Fin 12) j, V i 0 = some j → σ j = false := by decide +kernel
  cases h : V a 0 with
  | none => rfl
  | some j => simp [iz, flip, change, hx a j h]

theorem boxGeometry_sound (C : ZV 30) (p : List (Fin 12))
    (h : boxGeometry C p = true) : 10^160 < C 5 ∧ good C ∧ good (flip σ C) := by
  unfold boxGeometry at h
  obtain ⟨h5, h14, h13, hx⟩ := of_decide_eq_true h
  have hm : StrictMono (gx C p) := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    have := hx i
    omega)
  let f : Fin 12 → Fin 12 := fun i => p.getD i.val 0
  have hinj : Function.Injective f := by
    intro i j e
    apply hm.injective
    exact congrArg (fun a => iz (V a 0) C) e
  have hs : Function.Surjective f := Finite.surjective_of_injective hinj
  have ord (i j : Fin 12) (hij : i < j) :
      gx C p i + 2 * 10^160 < gx C p j := by
    let k : Fin 11 := ⟨i.val, by omega⟩
    have h₁ : k.castSucc = i := rfl
    have h₂ : k.succ ≤ j := hij
    have h₃ := hx k
    rw [h₁] at h₃
    exact lt_of_lt_of_le h₃ (hm.monotone h₂)
  have hn (a b : Fin 12) (hne : a ≠ b) :
      2 * 10^160 < |iz (V a 0) C - iz (V b 0) C| := by
    obtain ⟨i, rfl⟩ := hs a
    obtain ⟨j, rfl⟩ := hs b
    change 2 * 10^160 < |gx C p i - gx C p j|
    rw [lt_abs]
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (congrArg f e)) with e|e
    · have := ord i j e
      omega
    · have := ord j i e
      omega
  refine ⟨h5, ⟨h14, h13, fun a b e => ⟨0, hn a b e⟩⟩, h14, h13, ?_⟩
  intro a b e
  exact ⟨0, by rw [xUnchanged, xUnchanged]; exact hn a b e⟩

def geoShapes : List (ZV 30) → List (List (Fin 12)) → Bool
  | [], [] => true
  | x :: L, p :: P => boxGeometry x p && geoShapes L P
  | _, _ => false

theorem geoShapes_sound {L : List (ZV 30)} {P : List (List (Fin 12))}
    (h : geoShapes L P = true) :
    ∀ C ∈ L, 10^160 < C 5 ∧ good C ∧ good (flip σ C) := by
  induction L generalizing P with
  | nil => simp
  | cons c t ih =>
    cases P with
    | nil => simp [geoShapes] at h
    | cons p P =>
      rw [geoShapes, Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨boxGeometry_sound c p h.1, ih h.2⟩

def geoChain : List (ZV 30) → Bool
  | [] | [_] => true
  | a :: b :: t => decide (a 25 + 2 * 10^160 < b 25) && geoChain (b :: t)

theorem geoChain_sound (l : List (ZV 30)) (h : geoChain l = true)
    (n : ℕ) (hn : n + 1 < l.length) (d : ZV 30) :
    l.getD n d 25 + 2 * 10^160 < l.getD (n + 1) d 25 := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a t ih =>
    cases t with
    | nil => simp at hn
    | cons b t =>
      rw [geoChain, Bool.and_eq_true] at h
      cases n with
      | zero => simpa only [List.getD_cons_zero, List.getD_cons_succ] using
          of_decide_eq_true h.1
      | succ n =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih h.2 n (Nat.lt_of_succ_lt_succ hn)

theorem geoChain_append {L R : List (ZV 30)} {x y : ZV 30}
    (a : geoChain L = true) (b : geoChain R = true)
    (hx : L.getLast? = some x) (hy : R.head? = some y)
    (h : x 25 + 2 * 10^160 < y 25) : geoChain (L ++ R) = true := by
  induction L with
  | nil => exact b
  | cons c t ih =>
    cases t with
    | nil =>
      cases R with
      | nil => simp at hy
      | cons d r =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.some.injEq] at hy
        subst c d
        rw [List.singleton_append, geoChain, Bool.and_eq_true]
        exact ⟨decide_eq_true h, b⟩
    | cons d r =>
      rw [geoChain, Bool.and_eq_true] at a
      rw [List.cons_append, List.cons_append, geoChain, Bool.and_eq_true]
      exact ⟨a.1, ih a.2 hx⟩

def geoTest (L : List (ZV 30)) (P : List (List (Fin 12))) : Bool :=
  geoChain L && geoShapes L P

structure GeoBlock (L : List (ZV 30)) (lo hi : ZV 30) : Prop where
  first : L.head? = some lo
  last : L.getLast? = some hi
  spaced : geoChain L = true
  valid : ∀ C ∈ L, 10^160 < C 5 ∧ good C ∧ good (flip σ C)

theorem geoBlock {L : List (ZV 30)} {lo hi : ZV 30}
    (P : List (List (Fin 12))) (hlo : L.head? = some lo) (hhi : L.getLast? = some hi)
    (h : geoTest L P = true) : GeoBlock L lo hi := by
  rw [geoTest, Bool.and_eq_true] at h
  exact ⟨hlo, hhi, h.1, geoShapes_sound h.2⟩

theorem geoJoin {L R : List (ZV 30)} {lo x y hi : ZV 30}
    (a : GeoBlock L lo x) (b : GeoBlock R y hi)
    (h : x 25 + 2 * 10^160 < y 25) : GeoBlock (L ++ R) lo hi := by
  refine ⟨?_, ?_, geoChain_append a.spaced b.spaced a.last b.first h, ?_⟩
  · rw [List.head?_append, a.first]
    rfl
  · rw [List.getLast?_append, b.last]
    rfl
  · intro c hc
    rcases List.mem_append.mp hc with he|he
    · exact a.valid _ he
    · exact b.valid _ he

theorem lineK {L : List (ZV 30)} {lo hi : ZV 30}
    (a : GeoBlock L lo hi) (len : L.length = 7424) (d : ZV 30) :
    spaced (fun i : Fin 7424 => L.getD i.val d) 25 25 = true := by
  unfold spaced every
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have hn : i.val + 1 < L.length := by
    rw [len]
    exact Nat.succ_lt_succ i.isLt
  have h := geoChain_sound L a.spaced i.val hn d
  simp only [key, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  omega

theorem shapeK {L : List (ZV 30)} {lo hi : ZV 30}
    (a : GeoBlock L lo hi) (len : L.length = 7424) (d : ZV 30) :
    geometry (fun i => L.getD i.val d) = true := by
  unfold geometry every
  apply List.all_eq_true.mpr
  intro i _
  have hn : i.val < L.length := len.symm ▸ i.isLt
  have hm : L.getD i.val d ∈ L := by
    rw [← List.getElem_eq_getD (h := hn)]
    exact List.getElem_mem hn
  obtain ⟨h5, hx, hr⟩ := a.valid _ hm
  apply decide_eq_true
  refine ⟨h5, ?_⟩
  intro b
  cases b
  · exact hx
  · exact hr

#print axioms geoBlock
#print axioms geoJoin
#print axioms lineK
#print axioms shapeK
end CertificatCommun.Entier.H12

