module

public import DKSpatial.Analysis

@[expose] public section

/-! A coordinate projection separates the real solutions obtained in the boxes.
    Sorted centers suffice, so the certificate requires only adjacent checks. -/
namespace G160

local notation "V₁₅" => (Fin 15 → ℝ)

def projection (a : Fin 15 → ℤ) := a 2 + a 8

def boxOrdered (a b : Fin 15 → ℤ) : Prop := projection a + 2 < projection b

def orderedScan (a : Fin 15 → ℤ) : List (Fin 15 → ℤ) → Bool
  | [] => true
  | b::t => decide (projection a + 2 < projection b) && orderedScan b t

def boxesSorted : List (Fin 15 → ℤ) → Bool
  | [] => true
  | a::t => orderedScan a t

theorem orderedScan_sound (L : List (Fin 15 → ℤ)) (a : Fin 15 → ℤ)
    (h : orderedScan a L = true) : ∀ b ∈ L, boxOrdered a b := by
  induction L generalizing a with
  | nil => simp
  | cons c xs ih =>
    simp only [orderedScan, Bool.and_eq_true, decide_eq_true_eq] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · have h' := ih c h.2 b hb
      unfold boxOrdered at h' ⊢
      omega

theorem boxesSorted_sound (L : List (Fin 15 → ℤ))
    (h : boxesSorted L = true) : L.Pairwise boxOrdered := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    change orderedScan a xs = true at h
    apply List.pairwise_cons.mpr
    refine ⟨orderedScan_sound xs a h, ih ?_⟩
    cases xs with
    | nil => rfl
    | cons b ys =>
      simp only [orderedScan, Bool.and_eq_true] at h
      exact h.2

theorem boxOrdered_lt {a b : Fin 15 → ℤ} {x y : V₁₅}
    (hab : boxOrdered a b)
    (hx : InBox (fun i => (a i : ℝ)) x)
    (hy : InBox (fun i => (b i : ℝ)) y) :
    x 2 + x 8 < y 2 + y 8 := by
  have hh : ((projection a + 2 : ℤ) : ℝ) < (projection b : ℝ) := Int.cast_lt.mpr hab
  simp only [projection, Int.cast_add, Int.cast_ofNat] at hh
  linarith only [hh, (abs_le.mp (hx 2)).2, (abs_le.mp (hx 8)).2,
    (abs_le.mp (hy 2)).1, (abs_le.mp (hy 8)).1]

theorem collect_boxes {n : ℕ} (L : List (Fin 15 → ℤ)) (P : V₁₅ → Prop)
    (hlen : L.length = n)
    (hs : boxesSorted L = true)
    (hex : ∀ a ∈ L, ∃ x : V₁₅, InBox (fun i => (a i : ℝ)) x ∧ P x) :
    ∃ r : Fin n → V₁₅, Function.Injective r ∧ ∀ i, P (r i) := by
  subst n
  have hp := List.pairwise_iff_get.mp (boxesSorted_sound L hs)
  have he (i : Fin L.length) := hex _ (L.get_mem i)
  choose r hr using he
  have hlt : StrictMono (fun i => r i 2 + r i 8) :=
    fun i j h => boxOrdered_lt (hp i j h) (hr i).1 (hr j).1
  refine ⟨r, ?_, fun i => (hr i).2⟩
  intro i j h
  exact hlt.injective (congrArg (fun z : V₁₅ => z 2 + z 8) h)

end G160

