module

/- SPDX-License-Identifier: MIT -/
public import Uniform.ShortArms
public import Uniform.DepthEightFinish
public import Uniform.LongBound

@[expose] public section

namespace Uniform

variable {m ell r : Nat}

/-- The non-strict Holroyd–Talbot bound for all uniform-arm spiders.
    The input is an arbitrary intersecting family of independent r-sets
    in the actual graph. The permissible interval includes its upper endpoint. -/
theorem graph_holroydTalbot (hm : 0 < m) (hl : 0 < ell) (range : InRange m ell r)
    {F : VertexSet m ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) {v : Vertex m ell} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  by_cases h : 5 ≤ ell
  · by_cases h8 : ell = 8
    · subst ell
      exact DepthEightFinish.depth_eight_star_bound hm range hMeet hRank hv
    · exact LongBound.long_star_bound hm h h8 range hMeet hRank hv
  · have cases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 := by omega
    rcases cases with hc | hc | hc | hc <;> subst ell
    · exact lengthOne_star_bound hm range F v
    · exact ShortArms.depthTwo_star_bound hm range hRank hMeet hv
    · exact ShortArms.depthThree_star_bound hm range hRank hMeet hv
    · exact ShortArms.depthFour_star_bound hm range hRank hMeet hv

/-- A leaf star is itself an intersecting rank family, and a leaf is a largest
    possible star centre. Together with graph_holroydTalbot it attains the bound. -/
theorem graph_leaf_star_attains (hm : 0 < m) (hl : 0 < ell) (range : InRange m ell r)
    {z : Vertex m ell} (hz : IsLeaf z) :
    Intersecting (starPredicate r z) ∧
      (∀ A, starPredicate r z A → RankIndependent r A) ∧
      ∀ v : Vertex m ell, (vertexStar r v).items.length ≤ (vertexStar r z).items.length := by
  refine ⟨star_intersecting z r, fun A hA => hA.1, ?_⟩
  intro v
  rw [← vertexStar_card]
  exact graph_holroydTalbot hm hl range (fun A hA => hA.1) (star_intersecting v r) hz

end Uniform
