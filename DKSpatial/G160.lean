module

public import DKSpatial.Batch00
public import DKSpatial.Batch01
public import DKSpatial.Batch02
public import DKSpatial.Batch03
public import DKSpatial.Batch04
public import DKSpatial.Batch05
public import DKSpatial.Batch06
public import DKSpatial.Batch07
public import DKSpatial.Batch08
public import DKSpatial.Batch09
public import DKSpatial.Theorem

@[expose] public section

namespace G160
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def group0 : List (V ℤ) := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
theorem covers0 : AllRoots group0 :=
  more pass0 ( more pass1 ( more pass2 ( more pass3 ( more pass4 ( more pass5 ( more pass6 ( more pass7 ( more pass8 ( more pass9 ( more pass10 ( more pass11 ( more pass12 ( more pass13 ( more pass14 ( more pass15 (empty))))))))))))))))
def group1 : List (V ℤ) := [c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]
theorem covers1 : AllRoots group1 :=
  more pass16 ( more pass17 ( more pass18 ( more pass19 ( more pass20 ( more pass21 ( more pass22 ( more pass23 ( more pass24 ( more pass25 ( more pass26 ( more pass27 ( more pass28 ( more pass29 ( more pass30 ( more pass31 (empty))))))))))))))))
def group2 : List (V ℤ) := [c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47]
theorem covers2 : AllRoots group2 :=
  more pass32 ( more pass33 ( more pass34 ( more pass35 ( more pass36 ( more pass37 ( more pass38 ( more pass39 ( more pass40 ( more pass41 ( more pass42 ( more pass43 ( more pass44 ( more pass45 ( more pass46 ( more pass47 (empty))))))))))))))))
def group3 : List (V ℤ) := [c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63]
theorem covers3 : AllRoots group3 :=
  more pass48 ( more pass49 ( more pass50 ( more pass51 ( more pass52 ( more pass53 ( more pass54 ( more pass55 ( more pass56 ( more pass57 ( more pass58 ( more pass59 ( more pass60 ( more pass61 ( more pass62 ( more pass63 (empty))))))))))))))))
def group4 : List (V ℤ) := [c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79]
theorem covers4 : AllRoots group4 :=
  more pass64 ( more pass65 ( more pass66 ( more pass67 ( more pass68 ( more pass69 ( more pass70 ( more pass71 ( more pass72 ( more pass73 ( more pass74 ( more pass75 ( more pass76 ( more pass77 ( more pass78 ( more pass79 (empty))))))))))))))))
def group5 : List (V ℤ) := [c80, c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95]
theorem covers5 : AllRoots group5 :=
  more pass80 ( more pass81 ( more pass82 ( more pass83 ( more pass84 ( more pass85 ( more pass86 ( more pass87 ( more pass88 ( more pass89 ( more pass90 ( more pass91 ( more pass92 ( more pass93 ( more pass94 ( more pass95 (empty))))))))))))))))
def group6 : List (V ℤ) := [c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111]
theorem covers6 : AllRoots group6 :=
  more pass96 ( more pass97 ( more pass98 ( more pass99 ( more pass100 ( more pass101 ( more pass102 ( more pass103 ( more pass104 ( more pass105 ( more pass106 ( more pass107 ( more pass108 ( more pass109 ( more pass110 ( more pass111 (empty))))))))))))))))
def group7 : List (V ℤ) := [c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127]
theorem covers7 : AllRoots group7 :=
  more pass112 ( more pass113 ( more pass114 ( more pass115 ( more pass116 ( more pass117 ( more pass118 ( more pass119 ( more pass120 ( more pass121 ( more pass122 ( more pass123 ( more pass124 ( more pass125 ( more pass126 ( more pass127 (empty))))))))))))))))
def group8 : List (V ℤ) := [c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143]
theorem covers8 : AllRoots group8 :=
  more pass128 ( more pass129 ( more pass130 ( more pass131 ( more pass132 ( more pass133 ( more pass134 ( more pass135 ( more pass136 ( more pass137 ( more pass138 ( more pass139 ( more pass140 ( more pass141 ( more pass142 ( more pass143 (empty))))))))))))))))
def group9 : List (V ℤ) := [c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159]
theorem covers9 : AllRoots group9 :=
  more pass144 ( more pass145 ( more pass146 ( more pass147 ( more pass148 ( more pass149 ( more pass150 ( more pass151 ( more pass152 ( more pass153 ( more pass154 ( more pass155 ( more pass156 ( more pass157 ( more pass158 ( more pass159 (empty))))))))))))))))
def centers : List (V ℤ) := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9
theorem covers : AllRoots centers :=
  both ( both ( both ( both ( both ( both ( both ( both ( both (covers0) covers1) covers2) covers3) covers4) covers5) covers6) covers7) covers8) covers9
theorem sorted_centers : boxesSorted centers = true := by decide +kernel
theorem center_count : centers.length = 160 := by decide +kernel

/-- At least 160 labelled, pairwise inequivalent, minimally infinitesimally
rigid real placements of the same bar framework in dimension three. -/
theorem lower_bound : AtLeast 160 := assemble centers center_count sorted_centers covers

theorem g160_verified :
    (Function.Bijective relabel ∧ (∀ e : Fin 18, (endpoints e).1 < (endpoints e).2) ∧
     Function.Injective endpoints ∧ (∀ e : Fin 18, 0 < (bars18 e).2.2) ∧
     (∀ i j : Node, hasBar i j ↔ indexedEdge 49724126 (relabel i) (relabel j) = true)) ∧
    ∃ p : Fin 160 → Node → Ax → ℝ, (∀ a, Realization (p a)) ∧
      ∀ a b, a ≠ b → ¬ DirectMotion (p a) (p b) :=
  ⟨graph_identity, lower_bound⟩

end G160
