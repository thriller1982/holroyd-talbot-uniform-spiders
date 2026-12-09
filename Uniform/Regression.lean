/- SPDX-License-Identifier: MIT -/
import Uniform.Theorem

namespace Uniform.Regression

theorem critical_depth_eight_in : InRange 6 8 9 := by
  rw [rankRange_iff_minimumRank (by decide : 0 < 6) (by decide : 0 < 8),
    ← ForestBudgets.rank_limit_exact]
  decide

theorem critical_depth_eight_above : ¬ InRange 6 8 10 := by
  rw [rankRange_iff_minimumRank (by decide : 0 < 6) (by decide : 0 < 8),
    ← ForestBudgets.rank_limit_exact]
  decide

theorem critical_long_arm_in : InRange 4 10 6 := by
  rw [rankRange_iff_minimumRank (by decide : 0 < 4) (by decide : 0 < 10),
    ← ForestBudgets.rank_limit_exact]
  decide

theorem critical_long_arm_above : ¬ InRange 4 10 7 := by
  rw [rankRange_iff_minimumRank (by decide : 0 < 4) (by decide : 0 < 10),
    ← ForestBudgets.rank_limit_exact]
  decide

theorem single_arm_centre_leaf : IsLeaf (.centre : Vertex 1 4) :=
  (centre_isLeaf_iff (by decide : 0 < 4)).mpr rfl

theorem critical_depth_eight_applies {F : VertexSet 6 8 → Prop}
    (hRank : ∀ A, F A → RankIndependent 9 A) (hMeet : Intersecting F)
    {z : Vertex 6 8} (hz : IsLeaf z) :
    familyCard F ≤ (vertexStar 9 z).items.length :=
  graph_holroydTalbot (by decide) (by decide) critical_depth_eight_in hRank hMeet hz

end Uniform.Regression
