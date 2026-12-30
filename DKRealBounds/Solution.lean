module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import G448Kernel
public import G1664Kernel
public import H11Kernel
public import H12Kernel

/-!
# Lower bounds for regular real placements of labelled spatial graphs

Each statement certifies one graph code and one fixed table of rational squared
bar lengths. Translations and rotations are identified. A reflection may
therefore give another class. Bar crossings are allowed. The statements give
lower bounds, with no assertion of optimality or bounds on length ratios.
-/

@[expose] public section

namespace DKRealBounds

/-- Cartesian coordinates of the labelled vertices in real three-space. -/
abbrev Points (v : ℕ) := Fin v → Fin 3 → ℝ

variable {v m : ℕ}

/-- Two placements are related by a translation and an orthogonal matrix
with determinant +1, preserving all vertex labels. -/
def Direct (p q : Points v) : Prop :=
  ∃ (M : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ),
    (∀ i j, M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j =
      if i = j then 1 else 0) ∧
    (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) = 1) ∧
    ∀ i k, q i k = t k + M k 0 * p i 0 + M k 1 * p i 1 + M k 2 * p i 2

/-- Squared Euclidean length of the bar at index e. -/
noncomputable def square (a b : Fin m → Fin v) (p : Points v) (e : Fin m) : ℝ :=
  ∑ r, (p (a e) r - p (b e) r)^2

/-- Differential of the squared length map at p applied to velocities w. -/
noncomputable def differential (a b : Fin m → Fin v) (p w : Points v) : Fin m → ℝ :=
  fun e => 2 * ∑ r, (p (a e) r - p (b e) r) * (w (a e) r - w (b e) r)

/-- At least N pairwise inequivalent injective regular placements for
the same positive squared lengths s. Regularity means full row rank. -/
def Lower (a b : Fin m → Fin v) (s : Fin m → ℝ) (N : ℕ) : Prop :=
  (∀ e, 0 < s e) ∧
  ∃ p : Fin N → Points v,
    (∀ i, Function.Injective (p i)) ∧
    (∀ i e, square a b (p i) e = s e) ∧
    (∀ i, Function.Surjective (differential a b (p i))) ∧
    (∀ i j, i ≠ j → ¬ Direct (p i) (p j))

/-- The strict upper triangle of the adjacency matrix read row by row,
first entry most significant. Vertex labels in the tables start at zero. -/
def graphCode (a b : Fin m → Fin v) : ℕ :=
  let pairs := (List.range v).flatMap (fun i =>
    (List.range (v-i-1)).map (fun j => (i, i+1+j)))
  let edges := List.ofFn (fun e => ((a e).val, (b e).val))
  pairs.foldl (fun c e => 2*c + if edges.contains e then 1 else 0) 0

namespace G448

/-- Lower endpoint of each bar, in table order. -/
def left : Fin 21 → Fin 9 := fun i =>
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 6, 7].getD i.val 0

/-- Upper endpoint of each bar, in the same order. -/
def right : Fin 21 → Fin 9 := fun i =>
  [5, 6, 7, 8, 4, 6, 7, 8, 3, 4, 5, 8, 4, 5, 6, 7, 5, 7, 6, 8, 8].getD i.val 0

/-- Exact rational squared lengths, in the same order as both endpoints. -/
noncomputable def squaredLengths (i : Fin 21) : ℝ :=
  let numerators : List ℤ :=
   [29735967,
   742135,
   256294989108385557993,
   40924,
   7699722216669984787,
   7699722216667541794,
   263994711325052357652,
   7699722216666840583,
   3686238114434600376,
   3686238114436517385,
   3686238228449707041,
   3686238114436276604,
   909500,
   27395601,
   1598125,
   256294989108385200692,
   28304916,
   256294989108387528110,
   28994110,
   701211,
   256294989108385517069]
  ((numerators.getD i.val 0 : ℤ) : ℝ) / ((701211 : ℤ) : ℝ)

end G448

namespace G1664

/-- Lower endpoint of each bar, in table order. -/
def left : Fin 24 → Fin 10 := fun i =>
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 7, 8].getD i.val 0

/-- Upper endpoint of each bar, in the same order. -/
def right : Fin 24 → Fin 10 := fun i =>
  [3, 7, 8, 9, 4, 5, 6, 9, 5, 6, 7, 8, 9, 4, 6, 7, 8, 5, 6, 7, 6, 8, 9, 9].getD i.val 0

/-- Exact rational squared lengths, in the same order as both endpoints. -/
noncomputable def squaredLengths (i : Fin 24) : ℝ :=
  let numerators : List ℤ :=
   [5111846122555001,
   120364919096768,
   636554960311094027664212312293878,
   18143604,
   195068066650785049029487207287627,
   195068066417387535455468445096611,
   195068066417387304044130476432355,
   195068066417387519375273646350258,
   52312836766402170410575563359518237,
   52312836766402170192344205777419594,
   52312836766402170294886786793865060,
   52949391726541546973191386741248503,
   52312836766402170351210054077458688,
   9656982340607312583,
   222161847386937534,
   5231620867624035,
   636554960311094089944605919006999,
   9651868575024499804,
   9434818394184258314,
   9662212400738577500,
   217050591420335240,
   636554960311094084868421755836245,
   120364901464258,
   636554960311094027664543379569825]
  ((numerators.getD i.val 0 : ℤ) : ℝ) / ((5111255966159777 : ℤ) : ℝ)

end G1664

namespace H11

/-- Lower endpoint of each bar, in table order. -/
def left : Fin 27 → Fin 11 := fun i =>
  [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 7, 7, 8, 9].getD i.val 0

/-- Upper endpoint of each bar, in the same order. -/
def right : Fin 27 → Fin 11 := fun i =>
  [3, 8, 9, 10, 4, 5, 6, 9, 5, 6, 7, 8, 9, 4, 6, 7, 8, 10, 5, 6, 7, 6, 8, 9, 10, 9, 10].getD i.val 0

/-- Exact rational squared lengths, in the same order as both endpoints. -/
noncomputable def squaredLengths (i : Fin 27) : ℝ :=
  let numerators : List ℤ :=
   [100000000000389066465278204537624306061340409 * 10^276,
   25628490822933460899999999999610933534721795462375693938659591 * 10^276,
   389066465278204537624306061340409 * 10^276,
   64 * 10^280,
   31396163049294794470363243510267383162607889644911040460361 * 10^278,
   31396163008117245216138730159181241740316427225 * 10^290,
   31396163008117201362341691250910822540896569344 * 10^290,
   31396163008117241788255196611860241740316427225 * 10^290,
   791152873077916820696086236195071 * 10^306,
   7911528730779168166064234974993181524855605063493 * 10^290,
   791152873077916817854257971796728257593363714480977986148352 * 10^279,
   816781363900852468642199780426833563926477284152 * 10^291,
   7911528730779168196 * 10^320,
   1754611007927343501162231400710873057310460361 * 10^278,
   41887366896864724916958488083609 * 10^290,
   10244586947143367859944862468079616 * 10^286,
   25628490822933461 * 10^321,
   100000000000389066465278204537624306060700409 * 10^276,
   1753610493744804284206891400710873057310460361 * 10^278,
   1712723217301590828184581435221806816896460361 * 10^278,
   1755635155447066726592885886957681018910460361 * 10^278,
   40887366897154050915403750483609 * 10^290,
   256284908229334609 * 10^320,
   244586947143367859944862468079616 * 10^286,
   2445869471044612134170420143171853939299591 * 10^276,
   256284908229334609 * 10^320,
   389066465278204537624306060700409 * 10^276]
  ((numerators.getD i.val 0 : ℤ) : ℝ) / ((10^320 : ℤ) : ℝ)

end H11

namespace H12

/-- Lower endpoint of each bar, in table order. -/
def left : Fin 30 → Fin 12 := fun i =>
  [0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 7, 7, 7, 8, 9, 10].getD i.val 0

/-- Upper endpoint of each bar, in the same order. -/
def right : Fin 30 → Fin 12 := fun i =>
  [3, 8, 9, 10, 11, 4, 5, 6, 9, 5, 6, 7, 8, 9, 4, 6, 7, 8, 10, 5, 6, 7, 6, 8, 9, 10, 11, 9, 11, 11].getD i.val 0

/-- Exact rational squared lengths, in the same order as both endpoints. -/
noncomputable def squaredLengths (i : Fin 30) : ℝ :=
  let numerators : List ℤ :=
   [100000000000389066465278204537624306061340409 * 10^276,
   25628490822933460899999999999610933534721795462375693938659591 * 10^276,
   389066465278204537624306061340409 * 10^276,
   64 * 10^280,
   639999999999999999999999999999999999999999999999988201261116 * 10^222,
   31396163049294794470363243510267383162607889644911040460361 * 10^278,
   31396163008117245216138730159181241740316427225 * 10^290,
   31396163008117201362341691250910822540896569344 * 10^290,
   31396163008117241788255196611860241740316427225 * 10^290,
   791152873077916820696086236195071 * 10^306,
   7911528730779168166064234974993181524855605063493 * 10^290,
   791152873077916817854257971796728257593363714480977986148352 * 10^279,
   816781363900852468642199780426833563926477284152 * 10^291,
   7911528730779168196 * 10^320,
   1754611007927343501162231400710873057310460361 * 10^278,
   41887366896864724916958488083609 * 10^290,
   10244586947143367859944862468079616 * 10^286,
   25628490822933461 * 10^321,
   100000000000389066465278204537624306060700409 * 10^276,
   1753610493744804284206891400710873057310460361 * 10^278,
   1712723217301590828184581435221806816896460361 * 10^278,
   1755635155447066726592885886957681018910460361 * 10^278,
   40887366897154050915403750483609 * 10^290,
   256284908229334609 * 10^320,
   244586947143367859944862468079616 * 10^286,
   2445869471044612134170420143171853939299591 * 10^276,
   2445869471044612134170420143171853939299590999999999999999999999999999999999999999999988201261116 * 10^222,
   256284908229334609 * 10^320,
   389066465278204537624306060700409000000000000000000000000000000000000000000011798738884 * 10^222,
   11798738884 * 10^222]
  ((numerators.getD i.val 0 : ℤ) : ℝ) / ((10^320 : ℤ) : ℝ)

end H12

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- The 9-vertex graph with code 4076665507 has at least 416
regular real classes for the indicated 21 squared lengths. -/
theorem G448_at_least_416 :
    graphCode G448.left G448.right = 4076665507 ∧
    Lower G448.left G448.right G448.squaredLengths 416 := by
  refine ⟨by decide +kernel, ?_⟩
  exact CertificatCommun.Entier.G448.G448_at_least_416

/-- The 10-vertex graph with code 4894450217603 has at least 1440
regular real classes for the indicated 24 squared lengths. -/
theorem G1664_at_least_1440 :
    graphCode G1664.left G1664.right = 4894450217603 ∧
    Lower G1664.left G1664.right G1664.squaredLengths 1440 := by
  refine ⟨by decide +kernel, ?_⟩
  exact CertificatCommun.Entier.G1664.G1664_at_least_1440

/-- The 11-vertex graph with code 4757741092229149 has at least 4544
regular real classes for the indicated 27 squared lengths. -/
theorem H11_at_least_4544 :
    graphCode H11.left H11.right = 4757741092229149 ∧
    Lower H11.left H11.right H11.squaredLengths 4544 := by
  refine ⟨by decide +kernel, ?_⟩
  exact CertificatCommun.Entier.H11.H11_at_least_4544

/-- The 12-vertex graph with code 9771834600355791331 has at least 14848
regular real classes for the indicated 30 squared lengths. -/
theorem H12_at_least_14848 :
    graphCode H12.left H12.right = 9771834600355791331 ∧
    Lower H12.left H12.right H12.squaredLengths 14848 := by
  refine ⟨by decide +kernel, ?_⟩
  exact CertificatCommun.Entier.H12.H12_at_least_14848

end DKRealBounds

#print axioms DKRealBounds.G448_at_least_416
#print axioms DKRealBounds.G1664_at_least_1440
#print axioms DKRealBounds.H11_at_least_4544
#print axioms DKRealBounds.H12_at_least_14848
