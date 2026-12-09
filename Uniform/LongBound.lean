module

/- SPDX-License-Identifier: MIT -/
public import Uniform.CentrePacking
public import Uniform.ForestBudgets
public import Uniform.ForestErasure
public import Uniform.SpiderForest
public import Uniform.Boundary

@[expose] public section

namespace Uniform.LongBound

open PairSeat
open PairedEndpoint

variable {m n : Nat}

/-- Separate state completion bounds are valid at every admissible rank
    of every length at least five other than eight. -/
theorem long_list_bound {r : Nat} (h : 5 ≤ n+1) (hne : n+1 ≠ 8) (hr : 2 ≤ r)
    (range : 2 * r ≤ Arithmetic.rankLimit m (n+1)) (i : Fin m)
    (F : List (VertexSet m (n+1))) (hF : F.Nodup)
    (hRank : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Intersect A B) :
    F.length ≤ (vertexStar r (leaf i (Nat.zero_lt_succ n))).items.length := by
  let L : VertexSet m (n+1) → VertexSet m (n+1) :=
    fun A => CentrePacking.eraseCentre (trace (standardLabel (by omega : 3 ≤ n+1) true) A)
  obtain ⟨G,hG,hFG⟩ :=
    CentrePacking.long_family_to_centre_erased h i (by omega) range F hF hRank hMeet
  have hoff : count (forestRank m (n+1) r) (fun X => L (SpiderForest.ofOff X) ∈ G) ≤
      count (forestRank m (n+1) r) (fun X =>
        PathCounting.Has X (rightSite (Nat.zero_lt_succ n) i)) :=
    ForestErasure.forest_intersecting_bound (by omega) (by omega)
      (.inr (Arithmetic.centre_budget h range)) i (fun X => L (SpiderForest.ofOff X) ∈ G)
      (fun X Y hx hy hX hY => SpiderForest.standard_off_pulled_meets hx hy (hG.2.2 _ hX _ hY))
      (ForestBudgets.off_endBudget h range)
  have ho : n = 4 ∨ 5 * (r - 1) ≤ m * n + 3 := by
    simpa using ForestBudgets.on_slideBudget h hne range
  have hb : ForestBudgets.EndBudget m n (r - 1) := by
    simpa using ForestBudgets.on_endBudget h range
  have hon : count (forestRank m n (r-1)) (fun X => L (SpiderForest.ofOn X) ∈ G) ≤
      count (forestRank m n (r-1)) (fun X => PathCounting.Has X (rightSite (by omega) i)) :=
    ForestErasure.forest_intersecting_bound (by omega) (by omega) ho i (fun X => L (SpiderForest.ofOn X) ∈ G)
      (fun X Y hx hy hX hY => SpiderForest.standard_on_pulled_meets hx hy (hG.2.2 _ hX _ hY)) hb
  have H := Nat.add_le_add hoff hon
  rw [← SpiderForest.projected_mass_split (vertexSets m (n+1)) L (by omega : 1 ≤ r) hG.1,
    ← SpiderForest.leaf_star_split (by omega : 0 < n) (by omega : 1 ≤ r) i] at H
  exact Nat.le_trans hFG H

theorem long_star_bound {ell r : Nat} (hm : 0 < m) (h : 5 ≤ ell) (hne : ell ≠ 8)
    (range : InRange m ell r) {F : VertexSet m ell → Prop}
    (hI : Intersecting F) (hRank : ∀ A, F A → RankIndependent r A)
    {v : Vertex m ell} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  cases ell with
  | zero => omega
  | succ n =>
    have hr := range.1
    by_cases e : r = 1
    · subst r
      exact rankOne_intersecting_bound hI hRank v
    let i : Fin m := ⟨0,hm⟩
    apply armEnd_bound_to_every_leaf (Nat.zero_lt_succ n) i _ hv
    rw [familyCard,count_length]
    exact long_list_bound h hne (by omega) (ForestBudgets.range_budget hm (Nat.zero_lt_succ n) range)
      i _ (nodup_select (vertexSets m (n+1)).nodup _)
      (fun A hA => hRank A (mem_select.mp hA).2)
      (fun A hA B hB => hI (mem_select.mp hA).2 (mem_select.mp hB).2)

end Uniform.LongBound
