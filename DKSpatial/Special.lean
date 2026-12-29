module

public import DKSpatial.Rows

@[expose] public section

namespace Upper
noncomputable section

/-- Two slots in one block for each norm, then one or two for each bar.
    The tags 0,1,2,3 in each block give one common zero. -/
def spec : EqI → Row := ![
  ((0,0),some (0,4)), ((1,0),some (1,4)), ((2,0),some (2,4)),
  ((3,0),some (3,4)), ((4,0),some (4,4)),
  ((0,1),none), ((1,1),none), ((2,1),none), ((2,2),none),
  ((3,1),none), ((4,1),none), ((0,2),none), ((3,2),none),
  ((0,3),some (1,5)), ((0,5),some (3,3)), ((1,2),some (2,5)),
  ((1,3),some (3,5)), ((1,6),some (4,2)), ((2,3),some (4,5)), ((3,6),some (4,3))]

def special (x : X) (i : EqI) : ℝ := valR (spec i) x
def rows : List Row := (List.finRange 20).map spec
theorem distinct_tags : (rows.flatMap tags).Nodup := by decide +kernel
theorem rows_len : rows.length = 20 := by simp [rows]
set_option maxHeartbeats 6000000 in
theorem count_branches : branches rows [] = 160 := by decide +kernel
end
end Upper
