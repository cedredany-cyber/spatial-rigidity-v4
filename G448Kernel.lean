module
public import KBatch00
public import KBatch01
public import KBatch02
public import KBatch03
public import KBatch04
public import KBatch05
public import KBatch06
public import KBatch07
public import KBatch08
public import KBatch09
public import KBatch10
public import KBatch11
public import KBatch12
public import KBatch13
public import KBatch14
public import KBatch15
public import Metrics
public import Geometry448

namespace CertificatCommun.Entier.G448
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def Tested (c : ZV 21) : Prop :=
  ∃ B : ZM 21, ∀ i, rowOK E T c (B i) i = true
private def TestedList (l : List (ZV 21)) : Prop :=
  ∀ i, Tested (l.getD i c000)
private theorem firstK : TestedList [] := by
  intro i
  simpa only [List.getD_nil] using (show Tested c000 from cert000)
private theorem moreK {x : ZV 21} {xs : List (ZV 21)}
    (hx : Tested x) (t : TestedList xs) : TestedList (x :: xs) := by
  intro i
  cases i with
  | zero => simpa only [List.getD_cons_zero] using hx
  | succ i => simpa only [List.getD_cons_succ] using t i
private theorem listsK : TestedList [c000, c001, c002, c003, c004, c005, c006, c007, c008, c009, c010, c011, c012, c013, c014, c015, c016, c017, c018, c019, c020, c021, c022, c023, c024, c025, c026, c027, c028, c029, c030, c031, c032, c033, c034, c035, c036, c037, c038, c039, c040, c041, c042, c043, c044, c045, c046, c047, c048, c049, c050, c051, c052, c053, c054, c055, c056, c057, c058, c059, c060, c061, c062, c063, c064, c065, c066, c067, c068, c069, c070, c071, c072, c073, c074, c075, c076, c077, c078, c079, c080, c081, c082, c083, c084, c085, c086, c087, c088, c089, c090, c091, c092, c093, c094, c095, c096, c097, c098, c099, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119, c120, c121, c122, c123, c124, c125, c126, c127, c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159, c160, c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191, c192, c193, c194, c195, c196, c197, c198, c199, c200, c201, c202, c203, c204, c205, c206, c207] :=
  (moreK cert000 (moreK cert001 (moreK cert002 (moreK cert003 (moreK cert004 (moreK cert005 (moreK cert006 (moreK cert007 (moreK cert008 (moreK cert009 (moreK cert010 (moreK cert011 (moreK cert012 (moreK cert013 (moreK cert014 (moreK cert015 (moreK cert016 (moreK cert017 (moreK cert018 (moreK cert019 (moreK cert020 (moreK cert021 (moreK cert022 (moreK cert023 (moreK cert024 (moreK cert025 (moreK cert026 (moreK cert027 (moreK cert028 (moreK cert029 (moreK cert030 (moreK cert031 (moreK cert032 (moreK cert033 (moreK cert034 (moreK cert035 (moreK cert036 (moreK cert037 (moreK cert038 (moreK cert039 (moreK cert040 (moreK cert041 (moreK cert042 (moreK cert043 (moreK cert044 (moreK cert045 (moreK cert046 (moreK cert047 (moreK cert048 (moreK cert049 (moreK cert050 (moreK cert051 (moreK cert052 (moreK cert053 (moreK cert054 (moreK cert055 (moreK cert056 (moreK cert057 (moreK cert058 (moreK cert059 (moreK cert060 (moreK cert061 (moreK cert062 (moreK cert063 (moreK cert064 (moreK cert065 (moreK cert066 (moreK cert067 (moreK cert068 (moreK cert069 (moreK cert070 (moreK cert071 (moreK cert072 (moreK cert073 (moreK cert074 (moreK cert075 (moreK cert076 (moreK cert077 (moreK cert078 (moreK cert079 (moreK cert080 (moreK cert081 (moreK cert082 (moreK cert083 (moreK cert084 (moreK cert085 (moreK cert086 (moreK cert087 (moreK cert088 (moreK cert089 (moreK cert090 (moreK cert091 (moreK cert092 (moreK cert093 (moreK cert094 (moreK cert095 (moreK cert096 (moreK cert097 (moreK cert098 (moreK cert099 (moreK cert100 (moreK cert101 (moreK cert102 (moreK cert103 (moreK cert104 (moreK cert105 (moreK cert106 (moreK cert107 (moreK cert108 (moreK cert109 (moreK cert110 (moreK cert111 (moreK cert112 (moreK cert113 (moreK cert114 (moreK cert115 (moreK cert116 (moreK cert117 (moreK cert118 (moreK cert119 (moreK cert120 (moreK cert121 (moreK cert122 (moreK cert123 (moreK cert124 (moreK cert125 (moreK cert126 (moreK cert127 (moreK cert128 (moreK cert129 (moreK cert130 (moreK cert131 (moreK cert132 (moreK cert133 (moreK cert134 (moreK cert135 (moreK cert136 (moreK cert137 (moreK cert138 (moreK cert139 (moreK cert140 (moreK cert141 (moreK cert142 (moreK cert143 (moreK cert144 (moreK cert145 (moreK cert146 (moreK cert147 (moreK cert148 (moreK cert149 (moreK cert150 (moreK cert151 (moreK cert152 (moreK cert153 (moreK cert154 (moreK cert155 (moreK cert156 (moreK cert157 (moreK cert158 (moreK cert159 (moreK cert160 (moreK cert161 (moreK cert162 (moreK cert163 (moreK cert164 (moreK cert165 (moreK cert166 (moreK cert167 (moreK cert168 (moreK cert169 (moreK cert170 (moreK cert171 (moreK cert172 (moreK cert173 (moreK cert174 (moreK cert175 (moreK cert176 (moreK cert177 (moreK cert178 (moreK cert179 (moreK cert180 (moreK cert181 (moreK cert182 (moreK cert183 (moreK cert184 (moreK cert185 (moreK cert186 (moreK cert187 (moreK cert188 (moreK cert189 (moreK cert190 (moreK cert191 (moreK cert192 (moreK cert193 (moreK cert194 (moreK cert195 (moreK cert196 (moreK cert197 (moreK cert198 (moreK cert199 (moreK cert200 (moreK cert201 (moreK cert202 (moreK cert203 (moreK cert204 (moreK cert205 (moreK cert206 (moreK cert207 firstK))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem allRowsK : ∀ a, Tested (X a) := fun a => listsK a.val
theorem lower_from_rows (C : Centres)
    (h1 : spaced C 0 3 = true) (h2 : geometry C = true)
    (h3 : ∀ a, Tested (C a)) :
    realised u v s 208 := by
  have H (i : Fin 208) : 10^160 < C i 8 ∧ ∀ b : Bool, good (reflected σ C (b,i)) :=
    of_decide_eq_true (every_eq _ h2 i)
  have sep := sepTwo C σ 0 3 8 (by decide +kernel) h1 (fun i => (H i).1)
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice h3
  apply placements V u v E s (reflected σ C) 3 5 4 11 10
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun i => ⟨((H i.2).2 i.1).1, ((H i.2).2 i.1).2.1⟩
  · exact fun i => ((H i.2).2 i.1).2.2
  · exact twice_roots E T C B σ reflection sep hB


/-- For the fixed squared lengths of graph 4076665507, there are
at least 416 regular injective placements up to direct Euclidean motions. -/
public theorem G448_at_least_416 : AtLeast u v metric 416 :=
  physical_bound (lower_from_rows X lineK shapeK allRowsK)
end CertificatCommun.Entier.G448
