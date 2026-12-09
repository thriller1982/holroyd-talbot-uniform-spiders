module

/- SPDX-License-Identifier: MIT -/
public import Uniform.DepthEightProjection
public import Uniform.CentrePacking
public import Uniform.SpiderForest
public import Uniform.ForestBudgets
public import Uniform.DepthEightWeight
public import Uniform.Boundary

@[expose] public section

namespace Uniform.DepthEightFinish

open PairSeat
open DepthEight
open DepthEightJoint
open DepthEightProjection

variable {m : Nat}

theorem arm_label_matches {A : GraphSet m} (hA : Independent A)
    {x : Site m} (hx : Has A (vertex x)) :
    label (fun _ => False) (A .centre) (vertex x) =
      standardLabel (by decide : 3 ≤ 8) true (A .centre) (vertex x) := by
  classical
  rcases x with ⟨i,k⟩
  have hc : k.val ≠ 0 ∨ A .centre = false := by
    cases h : A .centre
    · exact .inr rfl
    · exact .inl (hA h hx)
  by_cases h0 : k.val = 0 <;> by_cases h1 : k.val = 1 <;> by_cases h6 : k.val = 6 <;>
      cases hon : A .centre
  all_goals simp_all [label,vertex,normalize,visible,rename,standardLabel,first]
  all_goals omega

theorem initial_projection {A : GraphSet m} (hA : Independent A) :
    project (fun _ => False) A =
      CentrePacking.eraseCentre (trace (standardLabel (by decide : 3 ≤ 8) true) A) := by
  apply vertexSet_ext
  intro v
  rw [CentrePacking.has_eraseCentre]
  by_cases hv : v = .centre
  · subst v
    exact ⟨fun h => False.elim (project_no_centre _ _ h), fun h => False.elim (h.1 rfl)⟩
  · constructor
    · intro h
      refine ⟨hv,(trace_has _ _ _).mpr ?_⟩
      obtain ⟨z,hz,he⟩ := (trace_has _ _ _).mp h
      cases z with
      | centre => simp [label] at he
      | arm i k =>
        have hmatch := arm_label_matches hA (x := (i,k)) hz
        exact ⟨.arm i k,hz,hmatch ▸ he⟩
    · rintro ⟨_,h⟩
      apply (trace_has _ _ _).mpr
      obtain ⟨z,hz,he⟩ := (trace_has _ _ _).mp h
      cases z with
      | centre => exact False.elim (hv (Option.some.inj he).symm)
      | arm i k =>
        have hmatch := arm_label_matches hA (x := (i,k)) hz
        exact ⟨.arm i k,hz,hmatch.symm ▸ he⟩

theorem initial_weight (r : Nat) (R : GraphSet m) :
    Erasure.completionWeight (rankObjects m 8 r) (project (fun _ => False)) R =
      Erasure.completionWeight (rankObjects m 8 r)
        (fun A => CentrePacking.eraseCentre (trace (standardLabel (by decide : 3 ≤ 8) true) A)) R := by
  unfold Erasure.completionWeight
  apply count_congr
  intro A hA
  rw [initial_projection (mem_rankObjects.mp hA).1]

theorem endpoints_visible (x : Site m) :
    visible interior x ↔ x.2.val = 0 ∨ x.2.val = 7 := by
  unfold visible interior
  have h := x.2.isLt
  omega


theorem finish_member {A : GraphSet m} (hA : Independent A) {x : Site m}
    (hx : x.2.val = 0 ∨ x.2.val = 7) :
    Has (project interior A) (vertex x) ↔
      Has (CentrePacking.eraseCentre (trace (standardLabel (by decide : 3 ≤ 8) true) A)) (vertex x) := by
  rw [← initial_projection hA, project_mem_inverse, project_mem_inverse]
  have hI := (endpoints_visible x).mpr hx
  have hv : visible (fun _ => False) x := by
    rcases hx with h|h <;> simp [visible,h]
  simp [hI,hv]

theorem off_meets_endpoints {X Y : PathCounting.Set (PairedEndpoint.ForestSite m 8)} {r : Nat}
    (hX : X ∈ PairedEndpoint.forestRank m 8 r) (hY : Y ∈ PairedEndpoint.forestRank m 8 r)
    (hi : Intersect (project interior (SpiderForest.ofOff X)) (project interior (SpiderForest.ofOff Y))) :
    (PairedEndpoint.forestEnds (by decide : 0 < 8) X).EndpointMeets
      (PairedEndpoint.forestEnds (by decide : 0 < 8) Y) := by
  obtain ⟨v,hv,hw⟩ := hi
  cases v with
  | centre => exact False.elim (project_no_centre _ _ hv)
  | arm i k =>
    let z : Site m := (i,k)
    have h1 := (SpiderForest.ofOff_rank hX).1
    have h2 := (SpiderForest.ofOff_rank hY).1
    have hz := (endpoints_visible z).mp ((project_mem_inverse _ _ z).mp hv).1
    have P := (finish_member h1 hz).mp hv
    have Q := (finish_member h2 hz).mp hw
    rcases hz with h0 | h7
    · have eq : vertex z = first i (by decide : 2 ≤ 8) := by
        exact congrArg (Vertex.arm i) (Fin.ext h0)
      rw [eq] at P Q
      exact ⟨.a i,
        (PairedEndpoint.forestEnds_left _ X i).mpr ((SpiderForest.erased_left_off rfl h1 i).mp P),
        (PairedEndpoint.forestEnds_left _ Y i).mpr ((SpiderForest.erased_left_off rfl h2 i).mp Q)⟩
    · have eq : vertex z = leaf i (by decide : 0 < 8) := by
        exact congrArg (Vertex.arm i) (Fin.ext h7)
      rw [eq] at P Q
      exact ⟨.leaf i,
        (PairedEndpoint.forestEnds_right _ X i).mpr ((SpiderForest.erased_right_off h1 i).mp P),
        (PairedEndpoint.forestEnds_right _ Y i).mpr ((SpiderForest.erased_right_off h2 i).mp Q)⟩

theorem on_meets_endpoints {X Y : PathCounting.Set (PairedEndpoint.ForestSite m 7)} {r : Nat}
    (hX : X ∈ PairedEndpoint.forestRank m 7 r) (hY : Y ∈ PairedEndpoint.forestRank m 7 r)
    (hi : Intersect (project interior (SpiderForest.ofOn X)) (project interior (SpiderForest.ofOn Y))) :
    (PairedEndpoint.forestEnds (by decide : 0 < 7) X).EndpointMeets
      (PairedEndpoint.forestEnds (by decide : 0 < 7) Y) := by
  obtain ⟨v,hv,hw⟩ := hi
  cases v with
  | centre => exact False.elim (project_no_centre _ _ hv)
  | arm i k =>
    let z : Site m := (i,k)
    have h1 := (SpiderForest.ofOn_rank hX).1
    have h2 := (SpiderForest.ofOn_rank hY).1
    have hz := (endpoints_visible z).mp ((project_mem_inverse _ _ z).mp hv).1
    have P := (finish_member h1 hz).mp hv
    have Q := (finish_member h2 hz).mp hw
    rcases hz with h0 | h7
    · have eq : vertex z = first i (by decide : 2 ≤ 8) := by
        exact congrArg (Vertex.arm i) (Fin.ext h0)
      rw [eq] at P Q
      exact ⟨.a i,
        (PairedEndpoint.forestEnds_left _ X i).mpr
          ((SpiderForest.erased_left_on (by decide) rfl h1 i).mp P),
        (PairedEndpoint.forestEnds_left _ Y i).mpr
          ((SpiderForest.erased_left_on (by decide) rfl h2 i).mp Q)⟩
    · have eq : vertex z = leaf i (by decide : 0 < 8) := by
        exact congrArg (Vertex.arm i) (Fin.ext h7)
      rw [eq] at P Q
      exact ⟨.leaf i,
        (PairedEndpoint.forestEnds_right _ X i).mpr ((SpiderForest.erased_right_on h1 i).mp P),
        (PairedEndpoint.forestEnds_right _ Y i).mpr ((SpiderForest.erased_right_on h2 i).mp Q)⟩

theorem endpoint_finish {r : Nat} (hr : 1 ≤ r)
    (hrange : 2 * r ≤ Arithmetic.rankLimit m 8) (i : Fin m) (G : List (GraphSet m))
    (hG : Erasure.WeightedGood Intersect (fun _ => True)
      (Erasure.completionWeight (rankObjects m 8 r) (project interior)) G) :
    total G (Erasure.completionWeight (rankObjects m 8 r) (project interior)) ≤
      (vertexStar r (leaf i (by decide : 0 < 8))).items.length := by
  rw [SpiderForest.projected_mass_split (vertexSets m 8) (project interior) hr hG.1,
    SpiderForest.leaf_star_split (by decide : 0 < 7) hr i]
  apply Nat.add_le_add
  · exact PairedEndpoint.forest_projected_bound (by decide : 4 ≤ 8) i
      (fun X => project interior (SpiderForest.ofOff X) ∈ G)
      (fun X Y hx hy hX hY => off_meets_endpoints hx hy (hG.2.2 _ hX _ hY))
      (ForestBudgets.off_endBudget (by decide) hrange)
  · exact PairedEndpoint.forest_projected_bound (by decide : 4 ≤ 7) i
      (fun X => project interior (SpiderForest.ofOn X) ∈ G)
      (fun X Y hx hy hX hY => on_meets_endpoints hx hy (hG.2.2 _ hX _ hY))
      (ForestBudgets.on_endBudget (by decide) hrange)


/-- Genuine fixed-leaf bound at arm length eight over the entire permissible
    interval of ranks at least two; the critical mixed-weight case is not
    replaced by separate state erasures. -/
theorem depth_eight_list_bound {r : Nat} (hr : 2 ≤ r)
    (range : 2 * r ≤ Arithmetic.rankLimit m 8) (i : Fin m)
    (F : List (GraphSet m)) (hF : F.Nodup) (hRank : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Intersect A B) :
    F.length ≤ (vertexStar r (leaf i (by decide : 0 < 8))).items.length := by
  obtain ⟨G,hG,hFG⟩ :=
    CentrePacking.long_family_to_centre_erased (by decide : 5 ≤ 8) i (by omega)
      range F hF hRank hMeet
  have he : Erasure.completionWeight (rankObjects m 8 r) (project (fun _ => False)) =
    Erasure.completionWeight (rankObjects m 8 r)
      (fun A => CentrePacking.eraseCentre (trace (standardLabel (by decide : 3 ≤ 8) true) A)) :=
    funext (initial_weight r)
  rw [← he] at hG hFG
  have mono (hidden : Site m → Prop) (hproper : ∀ x, hidden x → interior x)
      (y : Site m) (hy : interior y) (_ : ¬ hidden y)
      (hp : ∀ x, x.1 = y.1 → 2 ≤ x.2.val → x.2.val < y.2.val → hidden x)
      (R : GraphSet m) (hR : Has R (vertex y)) (hf : ¬ Has R (vertex (firstOf y))) :
      Erasure.completionWeight (rankObjects m 8 r) (project hidden) R ≤
        Erasure.completionWeight (rankObjects m 8 r) (project hidden)
          (slideTrace y (firstOf y) R) := by
    have hv : visible hidden (DepthEightWeight.firstLabel y) := by
      refine ⟨by simp [DepthEightWeight.firstLabel],by simp [DepthEightWeight.firstLabel],?_⟩
      intro hx
      have hh := (hproper _ hx).1
      change 2 ≤ 0 at hh
      omega
    exact DepthEightWeight.slide_completion_weight hy.1 hy.2 hp hv R hR hf
  obtain ⟨K,hK,hGK⟩ := remove_interiors hr (Arithmetic.depth_eight_rank range) mono
    (fun _ => False) (fun _ h => False.elim h) G hG
  exact Nat.le_trans hFG (Nat.le_trans hGK (endpoint_finish (by omega) range i K hK))

theorem depth_eight_star_bound {r : Nat} (hm : 0 < m) (range : InRange m 8 r)
    {F : GraphSet m → Prop} (hI : Intersecting F)
    (hRank : ∀ A, F A → RankIndependent r A)
    {v : Vertex m 8} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  have hr := range.1
  by_cases e : r = 1
  · subst r
    exact rankOne_intersecting_bound hI hRank v
  let i : Fin m := ⟨0,hm⟩
  apply armEnd_bound_to_every_leaf (by decide : 0 < 8) i _ hv
  rw [familyCard,count_length]
  have range' := ForestBudgets.range_budget hm (by decide : 0 < 8) range
  exact depth_eight_list_bound (by omega) range' i _ (nodup_select (vertexSets m 8).nodup _)
    (fun A hA => hRank A (mem_select.mp hA).2)
    (fun A hA B hB => hI (mem_select.mp hA).2 (mem_select.mp hB).2)

end Uniform.DepthEightFinish
