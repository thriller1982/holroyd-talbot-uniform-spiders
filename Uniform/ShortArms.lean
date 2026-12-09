module

/- SPDX-License-Identifier: MIT -/
public import Uniform.Compression
public import Uniform.Boundary
public import Uniform.PairedEndpoint
public import Uniform.CentreWeights
public import Uniform.SpiderForest

@[expose] public section

namespace Uniform.ShortArms
open PairSeat
open Uniform.Erasure

private theorem shared_missing {α β : Type} {labels : List β} {A B : α}
    (p : α → β → Prop) (r : Nat) (hl : 2*r < labels.length)
    (hA : count labels (p A) ≤ r) (hB : count labels (p B) ≤ r) :
    ∃ x ∈ labels, ¬ p A x ∧ ¬ p B x := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc : total labels (fun _ => 1) ≤ total labels (fun v =>
      indicator (p A v) + indicator (p B v)) := by
    apply total_mono
    intro v hv
    by_cases h : p A v
    · simp [indicator,h]
    · have h' : p B v := Classical.byContradiction (fun h' => hn ⟨v,hv,h,h'⟩)
      simp [indicator,h,h']
  rw [total_add,total_one] at hc
  change labels.length ≤ count labels (p A) + count labels (p B) at hc
  omega

/-- Stable shifts from the centre into available end labels suffice as soon
as every two centre-containing members have a common missing label.
This includes the self-pair, so no empty trace survives. -/
theorem stable_centre_erases {α ν : Type} (has : α → ν → Prop) (c : ν)
    (targets : List ν) (F : List α) (move : ν → α → α)
    (hI : ∀ A ∈ F, ∀ B ∈ F, Related has A B)
    (hm : ∀ v ∈ targets, ∀ A ∈ F, has A c → ¬ has A v →
      ∀ x, has (move v A) x ↔ x = v ∨ (x ≠ c ∧ has A x))
    (hs : ∀ v ∈ targets, Stable F (fun A => has A c ∧ ¬ has A v) (move v))
    (hroom : ∀ A ∈ F, ∀ B ∈ F, has A c → has B c →
      ∃ v ∈ targets, ¬ has A v ∧ ¬ has B v) :
    ∀ A ∈ F, ∀ B ∈ F, ∃ v, v ≠ c ∧ has A v ∧ has B v := by
  intro A hA B hB
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,hxA,hxB⟩ := hI A hA B hB
  have he : x = c := Classical.byContradiction (fun hh => hn ⟨x,hh,hxA,hxB⟩)
  subst x
  obtain ⟨v,hv,hvA,hvB⟩ := hroom A hA B hB hxA hxB
  have hMv := hs v hv A hA ⟨hxA,hvA⟩
  obtain ⟨y,hY,hYB⟩ := hI _ hMv _ hB
  rcases (hm v hv A hA hxA hvA y).mp hY with rfl | ⟨hny,hy⟩
  · exact hvB hYB
  · exact hn ⟨y,hny,hy,hYB⟩

private def twoLabel : Bool → Vertex m 2 → Option (Vertex m 2) :=
  fun _ x => match x with
    | .centre => some .centre
    | .arm i k => if k.val = 0 then none else some (.arm i k)

private theorem twoLabel_eq : (maskedLabel true : Bool → Vertex m 2 → Option (Vertex m 2)) =
    twoLabel := by
  funext b x
  cases x <;> simp [maskedLabel,twoLabel]

private def twoLeaf (i : Fin m) : Vertex m 2 := leaf i (by decide)

private theorem twoLeaf_inj {i j : Fin m} (h : twoLeaf i = twoLeaf j) : i = j := by
  cases h
  rfl

private theorem twoLabel_visible {v : Vertex m 2} :
    (∃ i, v = twoLeaf i) ∨ v = .centre ∨ (∀ b u, twoLabel b u ≠ some v) := by
  cases v with
  | centre => exact .inr (.inl rfl)
  | arm i k =>
    have h := k.isLt
    by_cases hk : k.val = 1
    · exact .inl ⟨i,congrArg (Vertex.arm i) (Fin.ext hk)⟩
    · have hk' : k.val = 0 := by omega
      refine .inr (.inr (fun b u hu => ?_))
      cases u with
      | centre => cases hu
      | arm j p =>
        by_cases hp : p.val = 0
        · simp [twoLabel,hp] at hu
        · simp [twoLabel,hp] at hu
          rcases hu with ⟨_,rfl⟩
          exact hp hk'

private theorem twoTrace_centre (A : VertexSet m 2) :
    GraphTrace twoLabel A .centre ↔ Has A .centre := by
  constructor
  · rintro ⟨v,hv,hEq⟩
    cases v with
    | centre => exact hv
    | arm i k => by_cases hk : k.val = 0 <;> simp [twoLabel,hk] at hEq
  · intro h
    exact ⟨.centre,h,rfl⟩

private theorem twoTrace_leaf (A : VertexSet m 2) (i : Fin m) :
    GraphTrace twoLabel A (twoLeaf i) ↔ Has A (twoLeaf i) := by
  constructor
  · rintro ⟨v,hv,hEq⟩
    cases v with
    | centre => cases hEq
    | arm j k =>
      by_cases hk : k.val = 0
      · simp [twoLabel,hk] at hEq
      · have he : Vertex.arm j k = twoLeaf i := by
          exact Option.some.inj (by simpa [twoLabel,hk] using hEq)
        exact he ▸ hv
  · intro h
    exact ⟨twoLeaf i,h,rfl⟩

private theorem twoLabel_visible_trace {A : VertexSet m 2} {v : Vertex m 2}
    (h : GraphTrace twoLabel A v) : v = .centre ∨ ∃ i, v = twoLeaf i := by
  rcases twoLabel_visible (v := v) with h' | h' | h'
  · exact .inr h'
  · exact .inl h'
  · obtain ⟨u,_,hu⟩ := h
    exact (h' _ _ hu).elim

private theorem twoTrace_leaf_count {A : VertexSet m 2} (hA : RankIndependent r A) :
    count (indices m) (fun i => GraphTrace twoLabel A (twoLeaf i)) + indicator (Has A .centre) ≤ r := by
  have hC := hA.2
  rw [card_arm_split] at hC
  have h : total (indices m) (fun i => indicator (GraphTrace twoLabel A (twoLeaf i))) ≤
      total (indices m) (fun i => count (indices 2) (fun k => Has A (Vertex.arm i k))) := by
    apply total_mono
    intro i _
    rw [indicator_congr (twoTrace_leaf A i)]
    unfold count
    simp [indices,total_map,twoLeaf,leaf]
  change count (indices m) (fun i => GraphTrace twoLabel A (twoLeaf i)) ≤
    total (indices m) (fun i => count (indices 2) (fun k => Has A (Vertex.arm i k))) at h
  omega

private theorem two_move_rank {A : VertexSet m 2} (hA : RankIndependent r A) (i : Fin m)
    (hc : Has A .centre) (hl : ¬ Has A (twoLeaf i)) :
    RankIndependent r (Exchange .centre (twoLeaf i) A) := by
  refine ⟨exchange_independent (by intro h; cases h) hc hl hA.1 ?_,
    (exchange_card _ _ A).trans hA.2⟩
  intro x h
  right
  have hx := (leaf_unique_neighbor i (by decide : 2 ≤ 2)).mp h
  rw [hx]
  intro hh
  exact hA.1 hh hc rfl

private theorem two_move_trace {A : VertexSet m 2} (i : Fin m)
    (hc : GraphTrace twoLabel A .centre) (hl : ¬ GraphTrace twoLabel A (twoLeaf i)) (x : Vertex m 2) :
    GraphTrace twoLabel (Exchange .centre (twoLeaf i) A) x ↔
      x = twoLeaf i ∨ (x ≠ .centre ∧ GraphTrace twoLabel A x) := by
  have hA := (twoTrace_centre A).mp hc
  have hB := fun h => hl ((twoTrace_leaf A i).mpr h)
  have he := exchange_has (by intro h; cases h) hA hB x
  rcases twoLabel_visible (v := x) with ⟨j,rfl⟩ | rfl | hno
  · simpa only [twoTrace_leaf] using he
  · simpa [twoTrace_centre] using he
  · have no (X : VertexSet m 2) : ¬ GraphTrace twoLabel X x := by
      rintro ⟨u,_,hu⟩
      exact hno _ _ hu
    have ne : x ≠ twoLeaf i := by
      intro hx
      subst x
      exact hno false (twoLeaf i) rfl
    simp [no,ne]

theorem depthTwo_leaf_projection {m r : Nat} {F : List (VertexSet m 2)}
    (hr : 2*r ≤ m) (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A) (hI : ∀ A ∈ F, ∀ B ∈ F, Intersect A B) :
    ∃ G : List (VertexSet m 2), G.Nodup ∧ F.length ≤ G.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧
      (∀ A ∈ G, ∀ B ∈ G, ∃ i, Has A (twoLeaf i) ∧ Has B (twoLeaf i)) := by
  obtain ⟨H,hH,hLen,hHR,hHI⟩ := leaf_phase (by decide : 2 ≤ 2) (indices m) (nodup_indices m)
    fullTrace (fun i _ => ⟨fullTrace_protected _, fullTrace_protected _⟩) hF hR
    (fun A hA B hB => by
      obtain ⟨v,hu,hv⟩ := hI A hA B hB
      exact ⟨v,(fullTrace_has A v).mpr hu,(fullTrace_has B v).mpr hv⟩)
  rw [leaf_phaseLabel_eq, twoLabel_eq] at hHI
  let w (_ : VertexSet m 2) : Nat := 1
  let bad (A : VertexSet m 2) : Nat := indicator (Has A .centre)
  obtain ⟨G,hG⟩ := weighted_optimum (vertexSets m 2) (Related (GraphTrace twoLabel))
    (RankIndependent r) w bad
  have hH' : WeightedGood (Related (GraphTrace twoLabel)) (RankIndependent r) w H :=
    ⟨hH,fun A hA => ⟨hHR A hA,by simp [w]⟩,hHI⟩
  have hW : total H w ≤ total G w := by
    by_cases h : total G w ≤ total H w
    · exact Nat.le_of_eq (hG.2 H hH' h).1
    · omega
  have hL : F.length ≤ G.length := by simpa [w,hLen] using hW
  have hs (i : Fin m) :
      Stable G (fun A => GraphTrace twoLabel A .centre ∧ ¬ GraphTrace twoLabel A (twoLeaf i))
        (Exchange .centre (twoLeaf i)) := by
    refine optimal_stable .centre (twoLeaf i) hG (fun _ _ => Iff.rfl)
      (fun A _ h => two_move_trace i h.1 h.2)
      (fun _ _ _ _ h => exchange_injective _ _ h)
      (fun A hA h => two_move_rank (hG.1.2.1 A hA).1 i
        ((twoTrace_centre A).mp h.1) (fun ha => h.2 ((twoTrace_leaf A i).mpr ha)))
      (fun _ _ _ => Nat.le_refl _) ?_
    intro A _ h
    have hc := (twoTrace_centre A).mp h.1
    have hd : ¬ Has (Exchange .centre (twoLeaf i) A) .centre := by
      intro hh
      have hh' := (two_move_trace i h.1 h.2 .centre).mp
        ((twoTrace_centre _).mpr hh)
      rcases hh' with e | ⟨e,_⟩
      · cases e
      · exact e rfl
    simp [bad,indicator,hc,hd]
  let targets := (indices m).map twoLeaf
  have hroom : ∀ A ∈ G, ∀ B ∈ G, GraphTrace twoLabel A .centre → GraphTrace twoLabel B .centre →
      ∃ v ∈ targets, ¬ GraphTrace twoLabel A v ∧ ¬ GraphTrace twoLabel B v := by
    intro A ha B hb hAc hBc
    have hA := twoTrace_leaf_count (hG.1.2.1 A ha).1
    have hB := twoTrace_leaf_count (hG.1.2.1 B hb).1
    simp only [indicator, if_pos ((twoTrace_centre A).mp hAc)] at hA
    simp only [indicator, if_pos ((twoTrace_centre B).mp hBc)] at hB
    have hm : 2*(r-1) < (indices m).length := by simp; omega
    have hAs : count (indices m) (fun i => GraphTrace twoLabel A (twoLeaf i)) ≤ r-1 := by omega
    have hBs : count (indices m) (fun i => GraphTrace twoLabel B (twoLeaf i)) ≤ r-1 := by omega
    obtain ⟨i,hi,hAi,hBi⟩ := shared_missing (fun X i => GraphTrace twoLabel X (twoLeaf i))
      (A := A) (B := B) (r-1) hm hAs hBs
    exact ⟨twoLeaf i,List.mem_map.mpr ⟨i,hi,rfl⟩,hAi,hBi⟩
  have her : ∀ A ∈ G, ∀ B ∈ G, ∃ v, v ≠ (Vertex.centre : Vertex m 2) ∧
      GraphTrace twoLabel A v ∧ GraphTrace twoLabel B v := by
    apply stable_centre_erases (GraphTrace twoLabel) .centre targets G (Exchange .centre)
    · exact hG.1.2.2
    · intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact fun _ _ hA hB => two_move_trace i hA hB
    · intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact hs i
    · exact hroom
  refine ⟨G,hG.1.1,hL,fun A hA => (hG.1.2.1 A hA).1,?_⟩
  intro A ha B hb
  obtain ⟨v,hv,hva,hvb⟩ := her A ha B hb
  rcases twoLabel_visible_trace hva with h | ⟨i,rfl⟩
  · exact (hv h).elim
  · exact ⟨i,(twoTrace_leaf A i).mp hva,(twoTrace_leaf B i).mp hvb⟩

open Uniform.PairedEndpoint

private noncomputable def rankUniverse (m ell r : Nat) : List (VertexSet m ell) :=
  select (vertexSets m ell).items (RankIndependent r)

private theorem rankUniverse_nodup (m ell r : Nat) : (rankUniverse m ell r).Nodup :=
  nodup_select (vertexSets m ell).nodup _

private theorem mem_rankUniverse {r : Nat} {A : VertexSet m ell} :
    A ∈ rankUniverse m ell r ↔ RankIndependent r A :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨(vertexSets m ell).full A,h⟩⟩

private theorem count_rankUniverse_star {m ell r : Nat} (v : Vertex m ell) :
    count (rankUniverse m ell r) (fun A => Has A v) = (vertexStar r v).items.length := by
  rw [← vertexStar_card, familyCard]
  unfold rankUniverse count
  rw [total_select]
  apply total_congr_on
  intro A _
  classical
  by_cases h : RankIndependent r A <;> by_cases he : Has A v <;>
    simp [indicator,starPredicate,h,he]

private theorem paired_fibre_star {m ell r : Nat} (j : Fin m) (v : Vertex m ell)
    (project : VertexSet m ell → Config m) (pPure : ∀ A, PairSeat.Pure (project A))
    (pStar : ∀ A, (project A).Has (.leaf j) ↔ Has A v)
    (G : List (VertexSet m ell)) (hG : G.Nodup) (hR : ∀ A ∈ G, RankIndependent r A)
    (hI : ∀ A ∈ G, ∀ B ∈ G, (project A).EndpointMeets (project B))
    (hLayer : ∀ A B : Config m, PairSeat.Pure A → B ∈ orbit A →
      completionWeight (rankUniverse m ell r) project B =
        completionWeight (rankUniverse m ell r) project A)
    (hHigh : ∀ A : Config m, PairSeat.Pure A → seats A < m →
      completionWeight (rankUniverse m ell r) project (complement A) ≤
        completionWeight (rankUniverse m ell r) project A) :
    G.length ≤ (vertexStar r v).items.length := by
  let U := rankUniverse m ell r
  let w := completionWeight U project
  let F := select (pureConfigs m) (fun a => ∃ A ∈ G, project A = a)
  have he (A : VertexSet m ell) (hA : A ∈ G) : project A ∈ F :=
    mem_select.mpr ⟨mem_pureConfigs.mpr (pPure A),A,hA,rfl⟩
  have hf : ∀ a ∈ F, ∀ b ∈ F, a.EndpointMeets b := by
    intro a ha b hb
    obtain ⟨A,hA,rfl⟩ := (mem_select.mp ha).2
    obtain ⟨B,hB,rfl⟩ := (mem_select.mp hb).2
    exact hI A hA B hB
  have h0 : G.length ≤ count U (fun A => project A ∈ F) := by
    rw [count_length]
    exact length_le_of_subset hG (fun A hA => mem_select.mpr ⟨mem_rankUniverse.mpr (hR A hA),he A hA⟩)
  have hfib (p : Config m → Prop) :
      count U (fun A => p (project A)) =
        total (pureConfigs m) (fun a => indicator (p a) * w a) := by
    rw [count_split_fibres (nodup_pureConfigs m) project
      (fun A _ => mem_pureConfigs.mpr (pPure A)) p, total_select]
    rfl
  rw [hfib] at h0
  have hb := weighted_endpoint_bound j F hf w hLayer hHigh
  refine Nat.le_trans h0 (Nat.le_trans hb ?_)
  rw [← hfib]
  have hc : count U (fun A => (project A).Has (.leaf j)) =
      count U (fun A => Has A v) := count_congr (fun A _ => pStar A)
  rw [hc,count_rankUniverse_star]
  exact Nat.le_refl _

private noncomputable def doubleTrace (X : VertexSet m 2) : Config m := by
  classical
  exact ⟨false, fun i => if Has X (twoLeaf i) then .ends else .empty⟩

private theorem doubleTrace_pure (X : VertexSet m 2) : PairSeat.Pure (doubleTrace X) := by
  refine ⟨rfl, ?_⟩
  apply count_zero
  intro i _
  by_cases h : Has X (twoLeaf i) <;> simp [doubleTrace,h,Arm.shape]

private theorem doubleTrace_leaf (X : VertexSet m 2) (i : Fin m) :
    (doubleTrace X).Has (.leaf i) ↔ Has X (twoLeaf i) := by
  by_cases h : Has X (twoLeaf i) <;> simp [doubleTrace,h,Config.Has,Arm.hasLeaf]

private theorem doubleTrace_meets {X Y : VertexSet m 2}
    (hi : ∃ i, Has X (twoLeaf i) ∧ Has Y (twoLeaf i)) :
    (doubleTrace X).EndpointMeets (doubleTrace Y) := by
  obtain ⟨i,hx,hy⟩ := hi
  exact ⟨.leaf i,(doubleTrace_leaf X i).mpr hx,(doubleTrace_leaf Y i).mpr hy⟩

private theorem doubleTrace_seats (X : VertexSet m 2) :
    seats (doubleTrace X) = 2 * count (indices m) (fun i => Has X (twoLeaf i)) := by
  unfold seats
  have hd : Profile (doubleTrace X) .double = count (indices m) (fun i => Has X (twoLeaf i)) := by
    apply count_congr
    intro i _
    by_cases h : Has X (twoLeaf i) <;> simp [doubleTrace,h,Arm.shape]
  have hs : Profile (doubleTrace X) .single = 0 := by
    apply count_zero
    intro i _
    by_cases h : Has X (twoLeaf i) <;> simp [doubleTrace,h,Arm.shape]
  simp [hd,hs]

private theorem doubleTrace_chart (e : Chart m) (X : VertexSet m 2) :
    doubleTrace ((mapArms e.perm.symm 2).pullback X) = e.apply (doubleTrace X) := by
  apply Config.eq_of_centre_arm (by rfl)
  intro i
  classical
  have ht : Has ((mapArms e.perm.symm 2).pullback X) (twoLeaf i) ↔
      Has X (twoLeaf (e.perm.inv i)) := Iff.rfl
  simp only [doubleTrace,Chart.apply]
  by_cases h : Has X (twoLeaf (e.perm.inv i))
  · rw [if_pos (ht.mpr h),if_pos h]
    cases e.flips i <;> rfl
  · rw [if_neg (fun hx => h (ht.mp hx)),if_neg h]
    cases e.flips i <;> rfl

private theorem rankUniverse_arm_perm (e : Bijection (Fin m)) (ell r : Nat) :
    ((rankUniverse m ell r).map (mapArms e ell).pullback).Perm (rankUniverse m ell r) := by
  let f := (mapArms e ell).pullback
  let g := (mapArms e.symm ell).pullback
  have hl (A : VertexSet m ell) : g (f A) = A := by
    funext v
    cases v with
    | centre => rfl
    | arm i k =>
      change A (.arm (e.f (e.inv i)) k) = A (.arm i k)
      rw [e.right]
  have hr (A : VertexSet m ell) : f (g A) = A := by
    funext v
    cases v with
    | centre => rfl
    | arm i k =>
      change A (.arm (e.inv (e.f i)) k) = A (.arm i k)
      rw [e.left]
  have hf : ∀ A, RankIndependent r (f A) ↔ RankIndependent r A := by
    intro A
    unfold RankIndependent
    exact and_congr ((mapArms e ell).pullback_independent A)
      (by rw [(mapArms e ell).pullback_card A])
  have hn : ((rankUniverse m ell r).map f).Nodup :=
    nodup_map_on _ (rankUniverse_nodup ..) (fun A _ B _ he => by
      have hh := congrArg g he
      rwa [hl,hl] at hh)
  apply perm_of_mem_iff hn (rankUniverse_nodup ..)
  intro A
  constructor
  · intro hm
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
    exact mem_rankUniverse.mpr ((hf B).mpr (mem_rankUniverse.mp hB))
  · intro hm
    refine List.mem_map.mpr ⟨g A,mem_rankUniverse.mpr ((hf (g A)).mp ?_),hr A⟩
    rw [hr A]
    exact mem_rankUniverse.mp hm

private theorem doubleWeight_layer {m r : Nat} {A B : Config m}
    (hp : PairSeat.Pure A) (hb : B ∈ orbit A) :
    completionWeight (rankUniverse m 2 r) doubleTrace B =
      completionWeight (rankUniverse m 2 r) doubleTrace A := by
  have hpB := pure_orbit hp hb
  have hP := layer_data (orbit_mem.mp hb).2
  obtain ⟨e,he⟩ := Chart.profile_transport (pure_independent hp) (pure_independent hpB)
    hP.1.symm (fun s => (hP.2 s).symm)
  unfold completionWeight count
  have hh := total_perm (rankUniverse_arm_perm e.perm.symm 2 r)
    (fun X => indicator (doubleTrace X = B))
  rw [total_map] at hh
  rw [← hh]
  apply total_congr_on
  intro X _
  apply indicator_congr
  rw [doubleTrace_chart, ← he]
  exact ⟨fun h => by simpa only [Chart.apply_symm] using congrArg e.symm.apply h,congrArg e.apply⟩

private theorem doubleWeight_high_zero {m r : Nat} (hr : 2*r ≤ m) {A : Config m}
    (h : m < seats A) :
    completionWeight (rankUniverse m 2 r) doubleTrace A = 0 := by
  unfold completionWeight
  apply count_zero
  intro X hX he
  have hc := twoTrace_leaf_count (mem_rankUniverse.mp hX)
  have hh : count (indices m) (fun i => Has X (twoLeaf i)) ≤ r := by
    have hc' : count (indices m) (fun i => Has X (twoLeaf i)) =
        count (indices m) (fun i => GraphTrace twoLabel X (twoLeaf i)) :=
      count_congr (fun i _ => (twoTrace_leaf X i).symm)
    omega
  rw [← he,doubleTrace_seats] at h
  omega

theorem depthTwo_star_bound_list {m r : Nat} {F : List (VertexSet m 2)}
    (hr : 2*r ≤ m) (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A) (hI : ∀ A ∈ F, ∀ B ∈ F, Intersect A B)
    (j : Fin m) :
    F.length ≤ (vertexStar r (leaf j (by decide : 0 < 2))).items.length := by
  obtain ⟨G,hG,hLen,hRG,hIG⟩ := depthTwo_leaf_projection hr hF hR hI
  refine Nat.le_trans hLen (paired_fibre_star j (twoLeaf j) doubleTrace
    doubleTrace_pure (fun A => doubleTrace_leaf A j) G hG hRG
    (fun A hA B hB => doubleTrace_meets (hIG A hA B hB))
    (fun _ _ hp hb => doubleWeight_layer hp hb) ?_)
  intro A hp hk
  have hh := complement_seats hp
  rw [doubleWeight_high_zero hr (by omega)]
  exact Nat.zero_le _

/-- Full result for depth 2, using the true graph rank condition and any leaf. -/
theorem depthTwo_star_bound {m r : Nat} (hm : 0 < m) (hr : InRange m 2 r)
    {F : VertexSet m 2 → Prop} (hR : ∀ A, F A → RankIndependent r A)
    (hI : Intersecting F) {v : Vertex m 2} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  classical
  let J := select (vertexSets m 2).items F
  have hJ : J.Nodup := nodup_select (vertexSets m 2).nodup _
  have hbound : 2*r ≤ m := by
    have he := hr.2
    obtain ⟨A,hA,hC⟩ := (minimumRank_exact hm (show 0 < 2 by decide)).1
    have hh := he A hA
    rw [hC, show (2 : Nat) = 3*0+2 from rfl, minimumRank_triples_two] at hh
    simpa using hh
  let j : Fin m := ⟨0,hm⟩
  have h := depthTwo_star_bound_list hbound hJ
    (fun A hA => hR A (mem_select.mp hA).2)
    (fun A hA B hB => hI (mem_select.mp hA).2 (mem_select.mp hB).2) j
  have hf : familyCard F = J.length := count_length _ _
  rw [hf,every_leaf_star_eq_end (by decide) hv j r]
  exact h

private theorem trace_count_le_rank {m ell r : Nat} {A : VertexSet m ell}
    (hA : RankIndependent r A) (hc : Has A .centre)
    (label : Bool → Vertex m ell → Option (Vertex m ell)) (targets : List (Vertex m ell))
    (hn : targets.Nodup) (hno : Vertex.centre ∉ targets)
    (hlabel : label (A .centre) .centre = some .centre) :
    count targets (GraphTrace label A) ≤ r-1 := by
  let chosen := select (vertices m ell).items (Has A)
  let hits := select targets (GraphTrace label A)
  have hc' : chosen.length = r := by
    rw [← count_length,← card_eq_count,hA.2]
  have hL : (some Vertex.centre :: hits.map some).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,nodup_map_on _ (nodup_select hn _) (fun _ _ _ _ h => Option.some.inj h)⟩
    intro he
    obtain ⟨v,hv,he⟩ := List.mem_map.mp he
    exact hno (Option.some.inj he ▸ (mem_select.mp hv).1)
  have hlen := length_le_of_subset hL (ys := chosen.map (label (A .centre))) (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_map.mpr ⟨.centre,mem_select.mpr ⟨(vertices m ell).full _,hc⟩,hlabel⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      obtain ⟨x,hx,he⟩ := (mem_select.mp hv).2
      exact List.mem_map.mpr ⟨x,mem_select.mpr ⟨(vertices m ell).full _,hx⟩,he⟩)
  simp only [List.length_cons,List.length_map,hc'] at hlen
  rw [count_length]
  change hits.length ≤ r-1
  omega

def shortEndpoint (h : 3 ≤ ell) (u : Fin m × Bool) : Vertex m ell :=
  if u.2 then leaf u.1 (by omega) else first u.1 (by omega)

private theorem shortEndpoint_injective (h : 3 ≤ ell) {u v : Fin m × Bool}
    (he : shortEndpoint h u = shortEndpoint h v) : u = v := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  apply Prod.ext
  · cases a <;> cases b <;> simp [shortEndpoint,first,leaf] at he <;> first | exact he | exact he.1
  · cases a <;> cases b <;> simp [shortEndpoint,first,leaf] at he ⊢ <;> omega

private theorem shortEndpoint_nocentre (h : 3 ≤ ell) (u : Fin m × Bool) :
    shortEndpoint h u ≠ .centre := by
  cases b : u.2 <;> simp [shortEndpoint,first,leaf,b]

theorem shortCentreErasure {m ell r : Nat} {F : List (VertexSet m ell)}
    (h : 3 ≤ ell) (hide : Bool) (hr : r ≤ m)
    (hF : F.Nodup) (hR : ∀ A ∈ F, RankIndependent r A)
    (hI : ∀ A ∈ F, ∀ B ∈ F, Related (GraphTrace (standardLabel h hide)) A B)
    (move : Vertex m ell → VertexSet m ell → VertexSet m ell)
    (hMoveR : ∀ u A, RankIndependent r A → GraphTrace (standardLabel h hide) A .centre →
      ¬ GraphTrace (standardLabel h hide) A (shortEndpoint h u) →
      RankIndependent r (move (shortEndpoint h u) A))
    (hMoveT : ∀ u A, RankIndependent r A → GraphTrace (standardLabel h hide) A .centre →
      ¬ GraphTrace (standardLabel h hide) A (shortEndpoint h u) →
      ∀ v, GraphTrace (standardLabel h hide) (move (shortEndpoint h u) A) v ↔
        v = shortEndpoint h u ∨ (v ≠ .centre ∧ GraphTrace (standardLabel h hide) A v))
    (hInj : ∀ u (A B : VertexSet m ell),
      GraphTrace (standardLabel h hide) A .centre →
      ¬ GraphTrace (standardLabel h hide) A (shortEndpoint h u) →
      GraphTrace (standardLabel h hide) B .centre →
      ¬ GraphTrace (standardLabel h hide) B (shortEndpoint h u) →
      move (shortEndpoint h u) A = move (shortEndpoint h u) B → A = B) :
    ∃ G : List (VertexSet m ell), G.Nodup ∧ F.length ≤ G.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧ (∀ A ∈ G, ∀ B ∈ G,
      ∃ v, v ≠ .centre ∧ GraphTrace (standardLabel h hide) A v ∧
        GraphTrace (standardLabel h hide) B v) := by
  let has := GraphTrace (standardLabel (m := m) h hide)
  have hc (A : VertexSet m ell) : has A .centre ↔ Has A .centre := by
    constructor
    · rintro ⟨x,hx,he⟩
      cases x with
      | centre => exact hx
      | arm i k =>
        by_cases hh : hide = true ∧ k.val = ell-2 <;> by_cases hk : k.val = 1 <;>
          cases hC : A .centre <;> simp [standardLabel,hh,hk,hC,first] at he
    · intro he
      exact ⟨.centre,he,rfl⟩
  let w (_ : VertexSet m ell) : Nat := 1
  let bad (A : VertexSet m ell) := indicator (Has A .centre)
  obtain ⟨G,hG⟩ := weighted_optimum (vertexSets m ell) (Related has) (RankIndependent r) w bad
  have hF' : WeightedGood (Related has) (RankIndependent r) w F :=
    ⟨hF,fun A hA => ⟨hR A hA,by simp [w]⟩,hI⟩
  have hW : total F w ≤ total G w := by
    by_cases h : total G w ≤ total F w
    · exact Nat.le_of_eq (hG.2 F hF' h).1
    · omega
  have hLen : F.length ≤ G.length := by simpa [w] using hW
  have hRg (A : VertexSet m ell) (ha : A ∈ G) := (hG.1.2.1 A ha).1
  let targets := (pairIndices m).map (shortEndpoint h)
  have htN : targets.Nodup := nodup_map_on _ (nodup_pairIndices m)
    (fun _ _ _ _ he => shortEndpoint_injective h he)
  have htc : (Vertex.centre : Vertex m ell) ∉ targets := by
    intro hm
    obtain ⟨u,_,he⟩ := List.mem_map.mp hm
    exact shortEndpoint_nocentre h u he
  refine ⟨G,hG.1.1,hLen,hRg,?_⟩
  apply stable_centre_erases has .centre targets G move hG.1.2.2
  · intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact fun A hA => hMoveT u A (hRg A hA)
  · intro v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    refine optimal_stable .centre (shortEndpoint h u) hG (fun _ _ => Iff.rfl)
      (fun A hA he => hMoveT u A (hRg A hA) he.1 he.2)
      (fun A B ha hb => hInj u A B ha.1 ha.2 hb.1 hb.2)
      (fun A hA he => hMoveR u A (hRg A hA) he.1 he.2)
      (fun _ _ _ => Nat.le_refl _) ?_
    intro A hA he
    have hcA := (hc A).mp he.1
    have hnA : ¬ Has (move (shortEndpoint h u) A) .centre := by
      intro hh
      rcases (hMoveT u A (hRg A hA) he.1 he.2 .centre).mp
          ((hc _).mpr hh) with he' | ⟨he',_⟩
      · exact shortEndpoint_nocentre h u he'.symm
      · exact he' rfl
    simp [bad,indicator,hcA,hnA]
  · intro A hA B hB hAc hBc
    have hAs := trace_count_le_rank (hRg A hA) ((hc A).mp hAc) (standardLabel h hide) targets htN htc rfl
    have hBs := trace_count_le_rank (hRg B hB) ((hc B).mp hBc) (standardLabel h hide) targets htN htc rfl
    have hLen : targets.length = 2*m := by simp [targets,length_pairIndices,Nat.mul_comm]
    have hr' : 0 < r := by
      have h := (hRg A hA).2
      rw [← centreOff_card (h := by omega) ((hc A).mp hAc)] at h
      omega
    exact shared_missing has (r-1) (by omega) hAs hBs

private theorem short_label_value {m ell : Nat} {b : Bool} (h : 3 ≤ ell)
    (_hh : b = true → 4 ≤ ell) (i : Fin m) (s : Bool) :
    standardLabel h b false (shortEndpoint h (i,s)) = some (shortEndpoint h (i,s)) := by
  cases s
  · exact CentreWeights.standard_first_off h b i
  · have hn : ¬ (b = true ∧ ell-1 = ell-2) := by omega
    have hne : ell-1 ≠ 1 := by omega
    simp [shortEndpoint,leaf,standardLabel,hn,hne]

private theorem short_same_trace {m ell : Nat} (h : 3 ≤ ell) (b : Bool)
    (hh : b = true → 4 ≤ ell) (A : VertexSet m ell) (hi : Independent A)
    (i : Fin m) (s : Bool) :
    GraphTrace (standardLabel h b) A (shortEndpoint h (i,s)) ↔ Has A
      (if A .centre = true ∧ s = false then second i (by omega) else shortEndpoint h (i,s)) := by
  let v := shortEndpoint h (i,s)
  let x := if A .centre = true ∧ s = false then second i (by omega) else v
  have hd : SpiderForest.standardDecode h (A .centre) v = x := by
    cases s
    · simp [v,x,SpiderForest.standardDecode,shortEndpoint,first]
    · have hne : ¬ (A .centre = true ∧ ell-1 = 0) := by omega
      simp [v,x,SpiderForest.standardDecode,shortEndpoint,leaf,hne]
  constructor
  · rintro ⟨y,hy,he⟩
    have he' := SpiderForest.standardDecode_correct hi hy he
    rw [hd] at he'
    change Has A x
    rw [he']
    exact hy
  · intro hx
    refine ⟨x,hx,?_⟩
    by_cases hc : A .centre = true
    · cases s
      · have hm : ¬ (b = true ∧ (1 : Nat) = ell-2) := by
          intro hbad
          have := hh hbad.1
          omega
        simp [x,v,shortEndpoint,standardLabel,hc,second,hm]
      · have hn : ¬ (b = true ∧ ell-1 = ell-2) := by omega
        have hne : ell-1 ≠ 1 := by omega
        simp [x,v,shortEndpoint,standardLabel,leaf,hc,hn,hne]
    · have he : A .centre = false := by cases hA : A .centre <;> simp_all
      simpa [x,v,hc,he] using short_label_value h hh i s

private theorem short_label_only {m ell : Nat} {b : Bool} (h : 3 ≤ ell)
    (hs : (ell = 3 ∧ b = false) ∨ (ell = 4 ∧ b = true))
    {A : VertexSet m ell} {v : Vertex m ell}
    (hv : GraphTrace (standardLabel h b) A v) (hn : v ≠ .centre) :
    ∃ u : Fin m × Bool, v = shortEndpoint h u := by
  obtain ⟨x,_,he⟩ := hv
  cases x with
  | centre => exact (hn (Option.some.inj he).symm).elim
  | arm i k =>
    have hlt := k.isLt
    by_cases hide : b = true ∧ k.val = ell-2
    · simp [standardLabel,hide] at he
    · by_cases hk : k.val = 1
      · by_cases hc : A .centre = true
        · have hm : ¬ (b = true ∧ (1 : Nat) = ell-2) := by simpa [hk] using hide
          exact ⟨(i,false),(Option.some.inj (by
            simpa [standardLabel,hm,hk,hc,shortEndpoint] using he)).symm⟩
        · simp [standardLabel,hide,hk,hc] at he
      · have he' : v = Vertex.arm i k := (Option.some.inj (by
          simpa [standardLabel,hide,hk] using he)).symm
        rw [he']
        by_cases h0 : k.val = 0
        · exact ⟨(i,false),congrArg (Vertex.arm i) (Fin.ext h0)⟩
        · have hv' : k.val = ell-1 := by rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at hide <;> omega
          exact ⟨(i,true),congrArg (Vertex.arm i) (Fin.ext hv')⟩

private noncomputable def targetThreeLeaf (i : Fin m) (A : VertexSet m 3) : VertexSet m 3 :=
  PathCounting.add (centreOff (by decide : 2 ≤ 3) A) (leaf i (by decide))

private theorem targetThreeLeaf_available {m : Nat} (i : Fin m) {A : VertexSet m 3}
    (hc : Has A .centre) (hI : Independent A)
    (hn : ¬ GraphTrace (standardLabel (by decide : 3 ≤ 3) false) A (leaf i (by decide))) :
    PathCounting.Available Edge (centreOff (by decide : 2 ≤ 3) A) (leaf i (by decide)) := by
  let D := centreOff (by decide : 2 ≤ 3) A
  let z : Vertex m 3 := leaf i (by decide)
  have noZ : ¬ Has D z := by
    intro hz
    have hh := (centreOff_other A i ⟨2,by decide⟩ (by decide)).mp hz
    exact hn ⟨z,hh,by cases hC : A .centre <;> rfl⟩
  have noB : ¬ Has D (second i (by decide)) := by
    intro hb
    exact hI ((centreOff_second A i).mp hb) hc rfl
  intro x hx
  refine ⟨?_,?_⟩
  · intro h
    change z = x at h
    exact noZ (h.symm ▸ hx)
  · intro he
    have he' := (leaf_unique_neighbor i (by decide : 2 ≤ 3)).mp (edge_symm.mp he)
    have he'' : x = second i (by decide) := he'
    exact noB (he'' ▸ hx)

private theorem targetThreeLeaf_rank {m r : Nat} (i : Fin m) {A : VertexSet m 3}
    (hc : Has A .centre) (hA : RankIndependent r A)
    (hn : ¬ GraphTrace (standardLabel (by decide : 3 ≤ 3) false) A (leaf i (by decide))) :
    RankIndependent r (targetThreeLeaf i A) := by
  have hav := targetThreeLeaf_available i hc hA.1 hn
  have hI : PathCounting.Independent (@Edge m 3) (centreOff (by decide) A) :=
    fun u v hu hv => centreOff_independent hc hA.1 hu hv
  have hi := PathCounting.independent_add (fun u v => @edge_symm m 3 u v) edge_irrefl hI hav
  refine ⟨fun {x y} => hi x y, ?_⟩
  rw [card_eq_count]
  change PathCounting.card (vertices m 3) (targetThreeLeaf i A) = r
  rw [targetThreeLeaf,PathCounting.card_add _ (PathCounting.available_not_mem hav)]
  change count (vertices m 3).items (Has (centreOff (by decide) A)) + 1 = r
  rw [← card_eq_count,centreOff_card hc,hA.2]

private theorem targetThreeLeaf_trace {m : Nat} (i : Fin m) {A : VertexSet m 3}
    (hc : Has A .centre) (hA : Independent A) :
    trace (standardLabel (by decide : 3 ≤ 3) false) (targetThreeLeaf i A) =
      PathCounting.add (PathCounting.del (trace (standardLabel (by decide : 3 ≤ 3) false) A) .centre)
        (leaf i (by decide)) := by
  unfold targetThreeLeaf
  rw [CentreWeights.standard_trace_off_add rfl (by intro h; cases h) (by rfl),
    CentreWeights.standard_trace_centreOff (fun h => by cases h) hc hA]
  rfl

private noncomputable def moveThree (v : Vertex m 3) (A : VertexSet m 3) : VertexSet m 3 :=
  match v with
  | .centre => A
  | .arm i k => if k.val = 0 then CentreWeights.targetFirst (by decide) i A
    else targetThreeLeaf i A

theorem depthThree_endpoint_projection {m r : Nat} {F : List (VertexSet m 3)}
    (hr : r ≤ m) (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A) (hI : ∀ A ∈ F, ∀ B ∈ F, Intersect A B) :
    ∃ G : List (VertexSet m 3), G.Nodup ∧ F.length ≤ G.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧ (∀ A ∈ G, ∀ B ∈ G,
      ∃ u : Fin m × Bool, GraphTrace (standardLabel (by decide) false) A (shortEndpoint (by decide) u) ∧
        GraphTrace (standardLabel (by decide) false) B (shortEndpoint (by decide) u)) := by
  obtain ⟨H,hH,hLen,hHR,hHI⟩ := standard_projection_exists (by decide : 3 ≤ 3) false
    (by intro h; cases h) hF hR hI
  have hm (A : VertexSet m 3) :
      GraphTrace (standardLabel (by decide) false) A .centre ↔ Has A .centre := by
    rw [← trace_has,CentreWeights.standard_centre_iff]
  have hRank (u : Fin m × Bool) (A : VertexSet m 3) (hA : RankIndependent r A)
      (hc : GraphTrace (standardLabel (by decide) false) A .centre)
      (hn : ¬ GraphTrace (standardLabel (by decide) false) A (shortEndpoint (by decide) u)) :
      RankIndependent r (moveThree (shortEndpoint (by decide) u) A) := by
    obtain ⟨i,s⟩ := u
    cases s
    · apply CentreWeights.targetFirst_rank (hide := false) (by intro h; cases h) i ((hm A).mp hc) hA
      exact fun ha => hn ((trace_has ..).mp ha)
    · exact targetThreeLeaf_rank i ((hm A).mp hc) hA hn
  have hTrace (u : Fin m × Bool) (A : VertexSet m 3) (hA : RankIndependent r A)
      (hc : GraphTrace (standardLabel (by decide) false) A .centre)
      (_ : ¬ GraphTrace (standardLabel (by decide) false) A (shortEndpoint (by decide) u)) (v : Vertex m 3) :
      GraphTrace (standardLabel (by decide) false) (moveThree (shortEndpoint (by decide) u) A) v ↔
        v = shortEndpoint (by decide) u ∨ (v ≠ .centre ∧ GraphTrace (standardLabel (by decide) false) A v) := by
    rw [← trace_has]
    obtain ⟨i,s⟩ := u
    cases s
    · change Has (trace (standardLabel (by decide : 3 ≤ 3) false)
          (CentreWeights.targetFirst (by decide) i A)) v ↔ _
      rw [CentreWeights.targetFirst_trace (by intro h; cases h) i ((hm A).mp hc) hA.1]
      unfold CentreWeights.shiftFirstLabel
      change PathCounting.Has (PathCounting.add _ _) v ↔ _
      rw [PathCounting.has_add]
      exact or_congr Iff.rfl (PathCounting.has_del.trans (and_congr_right (fun _ => trace_has ..)))
    · change Has (trace (standardLabel (by decide : 3 ≤ 3) false) (targetThreeLeaf i A)) v ↔ _
      rw [targetThreeLeaf_trace i ((hm A).mp hc) hA.1]
      change PathCounting.Has (PathCounting.add _ _) v ↔ _
      rw [PathCounting.has_add]
      exact or_congr Iff.rfl (PathCounting.has_del.trans (and_congr_right (fun _ => trace_has ..)))
  have hInject (u : Fin m × Bool) (A B : VertexSet m 3)
      (ha : GraphTrace (standardLabel (by decide) false) A .centre)
      (hna : ¬ GraphTrace (standardLabel (by decide) false) A (shortEndpoint (by decide) u))
      (hb : GraphTrace (standardLabel (by decide) false) B .centre)
      (hnb : ¬ GraphTrace (standardLabel (by decide) false) B (shortEndpoint (by decide) u))
      (he : moveThree (shortEndpoint (by decide) u) A = moveThree (shortEndpoint (by decide) u) B) :
      A = B := by
    have hrec (X : VertexSet m 3) (hc : GraphTrace (standardLabel (by decide) false) X .centre)
        (hn : ¬ GraphTrace (standardLabel (by decide) false) X (shortEndpoint (by decide) u)) :
        centreBack (by decide) (PathCounting.del (moveThree (shortEndpoint (by decide) u) X)
          (shortEndpoint (by decide) u)) = X := by
      have hh := (hm X).mp hc
      have hno : ¬ Has (centreOff (by decide) X) (shortEndpoint (by decide) u) := by
        intro hx
        obtain ⟨i,s⟩ := u
        cases s
        · have hhc : X .centre = true := hh
          exact hn ⟨second i (by decide), (centreOff_first X i).mp hx,by
            simp [shortEndpoint,standardLabel,second,hhc]⟩
        · exact hn ⟨leaf i (by decide), (centreOff_other X i ⟨2,by decide⟩ (by decide)).mp hx,by
            cases hC : X .centre <;> rfl⟩
      have hm' : moveThree (shortEndpoint (by decide) u) X =
          PathCounting.add (centreOff (by decide) X) (shortEndpoint (by decide) u) := by
        obtain ⟨i,s⟩ := u
        cases s <;> rfl
      rw [hm',PathCounting.del_add hno]
      exact centreOff_left hh
    have h₁ := hrec A ha hna
    have h₂ := hrec B hb hnb
    rw [he,h₂] at h₁
    exact h₁.symm
  obtain ⟨G,hG,hGL,hGR,hGM⟩ := shortCentreErasure (F := H) (by decide : 3 ≤ 3) false hr hH hHR hHI
    moveThree hRank hTrace hInject
  refine ⟨G,hG,hLen ▸ hGL,hGR,?_⟩
  intro A hA B hB
  obtain ⟨v,hv,ha,hb⟩ := hGM A hA B hB
  obtain ⟨u,rfl⟩ := short_label_only (by decide) (.inl ⟨rfl,rfl⟩) ha hv
  exact ⟨u,ha,hb⟩

private def pathFlip (n : Nat) (b : Bool) (x : Fin n) : Fin n :=
  if b then ⟨n-1-x.val, by have := x.isLt; omega⟩ else x

private theorem pathFlip_inv (b : Bool) (x : Fin n) :
    pathFlip n b (pathFlip n b x) = x := by
  cases b
  · rfl
  · apply Fin.ext
    have := x.isLt
    change n-1-(n-1-x.val) = x.val
    omega

private theorem pathFlip_adj (b : Bool) (x y : Fin n) :
    ((pathFlip n b x).val+1 = (pathFlip n b y).val ∨
      (pathFlip n b y).val+1 = (pathFlip n b x).val) ↔
      (x.val+1 = y.val ∨ y.val+1 = x.val) := by
  cases b
  · rfl
  · have := x.isLt
    have := y.isLt
    change (n-1-x.val+1 = n-1-y.val ∨ n-1-y.val+1 = n-1-x.val) ↔ _
    omega

private def chartSite (e : Chart m) (x : ForestSite m n) : ForestSite m n :=
  (e.perm.inv x.1,pathFlip n (e.flips x.1) x.2)

private theorem chartSite_inv (e : Chart m) (x : ForestSite m n) :
    chartSite e (chartSite e.symm x) = x := by
  change (e.perm.inv (e.perm.f x.1),
      pathFlip n (e.flips (e.perm.f x.1)) (pathFlip n (e.flips (e.perm.f x.1)) x.2)) = x
  rw [e.perm.left,pathFlip_inv]

private theorem chartSite_edge (e : Chart m) (x y : ForestSite m n) :
    forestEdge (chartSite e x) (chartSite e y) ↔ forestEdge x y := by
  change (e.perm.inv x.1 = e.perm.inv y.1 ∧ _) ↔ (x.1 = y.1 ∧ _)
  constructor
  · rintro ⟨he,h⟩
    have h' := e.perm.iinj he
    refine ⟨h',?_⟩
    have hh : e.flips x.1 = e.flips y.1 := congrArg e.flips h'
    change ((pathFlip n (e.flips x.1) x.2).val+1 = (pathFlip n (e.flips y.1) y.2).val ∨
      (pathFlip n (e.flips y.1) y.2).val+1 = (pathFlip n (e.flips x.1) x.2).val) at h
    rw [← hh] at h
    exact (pathFlip_adj _ _ _).mp h
  · rintro ⟨he,h⟩
    refine ⟨congrArg e.perm.inv he,?_⟩
    have hh : e.flips x.1 = e.flips y.1 := congrArg e.flips he
    change ((pathFlip n (e.flips x.1) x.2).val+1 = (pathFlip n (e.flips y.1) y.2).val ∨
      (pathFlip n (e.flips y.1) y.2).val+1 = (pathFlip n (e.flips x.1) x.2).val)
    rw [← hh]
    exact (pathFlip_adj _ _ _).mpr h

private def chartForest (e : Chart m) (A : PathCounting.Set (ForestSite m n)) :
    PathCounting.Set (ForestSite m n) := fun x => A (chartSite e x)

private theorem chartForest_inv (e : Chart m) (A : PathCounting.Set (ForestSite m n)) :
    chartForest e.symm (chartForest e A) = A := by
  funext x
  change A (chartSite e (chartSite e.symm x)) = A x
  rw [chartSite_inv]

private theorem chartForest_rank (m n q : Nat) (e : Chart m) {A : PathCounting.Set (ForestSite m n)}
    (hA : A ∈ forestRank m n q) : chartForest e A ∈ forestRank m n q := by
  obtain ⟨hi,hc⟩ := PathCounting.mem_rankList.mp hA
  apply PathCounting.mem_rankList.mpr
  refine ⟨?_,?_⟩
  · exact fun x y hx hy he => hi _ _ hx hy ((chartSite_edge e x y).mpr he)
  · change count (forestSites m n).items (fun x => PathCounting.Has A (chartSite e x)) = q
    rw [(forestSites m n).count_image (chartSite e) (chartSite e.symm)
      (by intro x; simpa only [Chart.symm_symm] using chartSite_inv e.symm x)
      (chartSite_inv e) (PathCounting.Has A)]
    exact hc

private theorem chartForest_perm (m n q : Nat) (e : Chart m) :
    ((forestRank m n q).map (chartForest e)).Perm (forestRank m n q) := by
  have hn := SpiderForest.forestRank_nodup m n q
  have hmap : ((forestRank m n q).map (chartForest e)).Nodup := by
    refine nodup_map_on _ hn ?_
    intro A _ B _ he
    have hh := congrArg (chartForest e.symm) he
    rwa [chartForest_inv,chartForest_inv] at hh
  apply perm_of_mem_iff hmap hn
  intro A
  constructor
  · intro hm
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
    exact chartForest_rank m n q e hB
  · intro hm
    refine List.mem_map.mpr ⟨chartForest e.symm A,chartForest_rank m n q e.symm hm,?_⟩
    simpa only [Chart.symm_symm] using chartForest_inv e.symm A

private theorem forestEnds_chart {m n : Nat} (hn : 0 < n) (e : Chart m)
    (X : PathCounting.Set (ForestSite m n)) :
    forestEnds hn (chartForest e X) = e.apply (forestEnds hn X) := by
  apply Config.eq_of_centre_arm (by rfl)
  intro i
  have hff : chartSite e (leftSite hn i) =
      if e.flips i then rightSite hn (e.perm.inv i) else leftSite hn (e.perm.inv i) := by
    cases h : e.flips i
    · simp [leftSite,chartSite,pathFlip,h]
    · simp [leftSite,rightSite,chartSite,pathFlip,h]
  have hft : chartSite e (rightSite hn i) =
      if e.flips i then leftSite hn (e.perm.inv i) else rightSite hn (e.perm.inv i) := by
    cases h : e.flips i
    · simp [rightSite,chartSite,pathFlip,h]
    · simp [leftSite,rightSite,chartSite,pathFlip,h]
  change clippedArm (PathCounting.Has X (chartSite e (leftSite hn i)))
      (PathCounting.Has X (chartSite e (rightSite hn i))) =
      (clippedArm (PathCounting.Has X (leftSite hn (e.perm.inv i)))
        (PathCounting.Has X (rightSite hn (e.perm.inv i)))).flipIf (e.flips i)
  rw [hff,hft]
  cases h : e.flips i
  · simp [Arm.flipIf,h]
  · classical
    by_cases hL : PathCounting.Has X (leftSite hn (e.perm.inv i)) <;>
      by_cases hR : PathCounting.Has X (rightSite hn (e.perm.inv i)) <;>
      simp [clippedArm,Arm.flipIf,Arm.flip,h,hL,hR]

private theorem forestEnds_weight_layer {m n q : Nat} (hn : 0 < n) {A B : Config m}
    (hA : PairSeat.Pure A) (hB : B ∈ orbit A) :
    completionWeight (forestRank m n q) (forestEnds hn) B =
      completionWeight (forestRank m n q) (forestEnds hn) A := by
  have hw := layer_data (orbit_mem.mp hB).2
  obtain ⟨e,he⟩ := Chart.profile_transport (pure_independent hA) (pure_independent (pure_orbit hA hB))
    hw.1.symm (fun s => (hw.2 s).symm)
  unfold completionWeight count
  have hh := total_perm (chartForest_perm m n q e) (fun X => indicator (forestEnds hn X = B))
  rw [total_map] at hh
  rw [← hh]
  apply total_congr_on
  intro X _
  apply indicator_congr
  rw [forestEnds_chart, ← he]
  exact ⟨fun h => by simpa only [Chart.apply_symm] using congrArg e.symm.apply h,congrArg e.apply⟩

private theorem forestEnds_seats_le {m n q : Nat} (hn : 2 ≤ n)
    {X : PathCounting.Set (ForestSite m n)} (hX : X ∈ forestRank m n q) :
    seats (forestEnds (by omega) X) ≤ q := by
  let f (z : Fin m × Bool) := if z.2 then rightSite (by omega : 0<n) z.1 else leftSite (by omega) z.1
  let P := select (pairIndices m) (fun u => ((forestEnds (by omega) X).arm u.1).hasEnd u.2)
  have hinj : ∀ a b, f a = f b → a = b := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    apply Prod.ext
    · cases a <;> cases b <;> have hh := congrArg (fun y : ForestSite m n => y.1) he <;> exact hh
    · have h := congrArg (fun y : ForestSite m n => y.2.val) he
      cases a <;> cases b <;> simp [f,leftSite,rightSite] at h ⊢ <;> omega
  have hg := length_le_of_subset
    (nodup_map_on f (nodup_select (nodup_pairIndices m) _) (fun a _ b _ he => hinj a b he))
    (xs := P.map f) (ys := select (forestSites m n).items (PathCounting.Has X)) (by
      intro x hx
      obtain ⟨⟨i,b⟩,h,rfl⟩ := List.mem_map.mp hx
      apply mem_select.mpr
      refine ⟨(forestSites m n).full _,?_⟩
      cases b
      · exact (forestEnds_left _ X i).mp (mem_select.mp h).2
      · exact (forestEnds_right _ X i).mp (mem_select.mp h).2)
  rw [List.length_map] at hg
  have H := (PathCounting.mem_rankList.mp hX).2
  change count (forestSites m n).items (PathCounting.Has X) = q at H
  rw [count_length] at H
  rw [H] at hg
  have hc : P.length = seats (forestEnds (by omega) X) := by
    unfold P
    rw [← count_length,count_endpoint_incidence]
    unfold seats
    omega
  exact hc ▸ hg

/-- A direct endpoint-star bound for every short completion forest (indeed
for n≥2) when q≤m. Uses concrete graph symmetries; the paired weights
need not be given by a polynomial or require n≥4. -/
theorem forest_small_rank_endpoint_bound {m n q : Nat} (hn : 2 ≤ n) (hq : q ≤ m) (j : Fin m)
    (F : PathCounting.Set (ForestSite m n) → Prop)
    (hI : ∀ X Y, X ∈ forestRank m n q → Y ∈ forestRank m n q →
      F X → F Y → (forestEnds (by omega) X).EndpointMeets (forestEnds (by omega) Y)) :
    count (forestRank m n q) F ≤ count (forestRank m n q)
      (fun X => PathCounting.Has X (rightSite (by omega) j)) := by
  have h0 : 0 < n := by omega
  let U := forestRank m n q
  let project : PathCounting.Set (ForestSite m n) → Config m := forestEnds h0
  let w := completionWeight U project
  let G := select (pureConfigs m) (fun A => ∃ X ∈ U, F X ∧ project X = A)
  have hi : ∀ A ∈ G, ∀ B ∈ G, A.EndpointMeets B := by
    intro A hA B hB
    obtain ⟨X,hX,hFX,rfl⟩ := (mem_select.mp hA).2
    obtain ⟨Y,hY,hFY,rfl⟩ := (mem_select.mp hB).2
    exact hI X Y hX hY hFX hFY
  have hsum (p : Config m → Prop) : count U (fun X => p (project X)) =
      total (pureConfigs m) (fun B => indicator (p B) * w B) := by
    rw [count_split_fibres (nodup_pureConfigs m) project
      (fun X _ => mem_pureConfigs.mpr (forestEnds_pure h0 X)) p,total_select]
    rfl
  have hmono : count U F ≤ count U (fun X => project X ∈ G) := by
    apply total_mono
    intro X hX
    classical
    by_cases h : F X
    · have hg : project X ∈ G :=
        mem_select.mpr ⟨mem_pureConfigs.mpr (forestEnds_pure h0 X),X,hX,h,rfl⟩
      simp [indicator,h,hg]
    · simp [indicator,h]
  have hstar : count U (fun X => (project X).Has (.leaf j)) =
      count U (fun X => PathCounting.Has X (rightSite h0 j)) :=
    count_congr (fun X _ => forestEnds_right h0 X j)
  have hg := weighted_endpoint_bound j G hi w
    (fun _ _ hp hb => forestEnds_weight_layer h0 hp hb) (by
      intro A hp hl
      have hh := complement_seats hp
      have hz : w (complement A) = 0 := by
        apply count_zero
        intro X hX h
        have hK := forestEnds_seats_le hn hX
        change forestEnds h0 X = complement A at h
        rw [h] at hK
        omega
      rw [hz]
      exact Nat.zero_le _)
  rw [hsum] at hmono
  rw [← hsum (fun A => A.Has (.leaf j)),hstar] at hg
  exact Nat.le_trans hmono hg

private theorem short_star_of_projection {m n r : Nat} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hrm : r ≤ m) (hide : Bool) (hh : hide = true → 4 ≤ n+1)
    (j : Fin m) (G : List (VertexSet m (n+1))) (hG : G.Nodup)
    (hRG : ∀ A ∈ G, RankIndependent r A)
    (hP : ∀ A ∈ G, ∀ B ∈ G, ∃ u : Fin m × Bool,
      GraphTrace (standardLabel (by omega : 3 ≤ n+1) hide) A (shortEndpoint (by omega) u) ∧
      GraphTrace (standardLabel (by omega : 3 ≤ n+1) hide) B (shortEndpoint (by omega) u)) :
    G.length ≤ (vertexStar r (leaf (ell := n+1) j (by omega))).items.length := by
  have hn' : 3 ≤ n+1 := by omega
  let L : Bool → Vertex m (n+1) → Option (Vertex m (n+1)) := standardLabel hn' hide
  let T := traceFamily L G
  have hTN : T.Nodup := nodup_select (vertexSets m (n+1)).nodup _
  have hTra : G.length ≤ total T (completionWeight (rankObjects m (n+1) r) (trace L)) :=
    (lift_to_trace_family r L G hG hRG (fun A hA B hB => by
      obtain ⟨u,ha,hb⟩ := hP A hA B hB
      exact ⟨shortEndpoint hn' u,ha,hb⟩)).2
  rw [SpiderForest.projected_mass_split (vertexSets m (n+1)) (trace L) hr hTN] at hTra
  rw [SpiderForest.leaf_star_split (by omega : 0 < n) hr j]
  have hT (A B : VertexSet m (n+1)) (hA : trace L A ∈ T) (hB : trace L B ∈ T) :
      ∃ u : Fin m × Bool, GraphTrace L A (shortEndpoint hn' u) ∧
        GraphTrace L B (shortEndpoint hn' u) := by
    obtain ⟨X,hX,eX⟩ := mem_traceFamily.mp hA
    obtain ⟨Y,hY,eY⟩ := mem_traceFamily.mp hB
    obtain ⟨u,hu,hv⟩ := hP X hX Y hY
    have hu' := (trace_has L X (shortEndpoint hn' u)).mpr hu
    have hv' := (trace_has L Y (shortEndpoint hn' u)).mpr hv
    rw [eX] at hu'
    rw [eY] at hv'
    exact ⟨u,(trace_has ..).mp hu',(trace_has ..).mp hv'⟩
  have hb₀ := forest_small_rank_endpoint_bound (m := m) (n := n+1) (q := r) (by omega) hrm j
    (fun X => trace L (SpiderForest.ofOff X) ∈ T) (by
      intro X Y hX hY hfX hfY
      have hIX := (SpiderForest.ofOff_rank hX).1
      have hIY := (SpiderForest.ofOff_rank hY).1
      obtain ⟨⟨i,s⟩,hTX,hTY⟩ := hT _ _ hfX hfY
      have hu := (short_same_trace hn' hide hh _ hIX i s).mp hTX
      have hv := (short_same_trace hn' hide hh _ hIY i s).mp hTY
      cases s
      · have hu' : PathCounting.Has X (leftSite (by omega) i) := hu
        have hv' : PathCounting.Has Y (leftSite (by omega) i) := hv
        exact ⟨.a i,(forestEnds_left _ X i).mpr hu',(forestEnds_left _ Y i).mpr hv'⟩
      · have hu' : PathCounting.Has X (rightSite (by omega) i) := hu
        have hv' : PathCounting.Has Y (rightSite (by omega) i) := hv
        exact ⟨.leaf i,(forestEnds_right _ X i).mpr hu',(forestEnds_right _ Y i).mpr hv'⟩)
  have hb₁ := forest_small_rank_endpoint_bound (m := m) (n := n) (q := r-1) hn (by omega) j
    (fun X => trace L (SpiderForest.ofOn X) ∈ T) (by
      intro X Y hX hY hfX hfY
      have hIX := (SpiderForest.ofOn_rank hX).1
      have hIY := (SpiderForest.ofOn_rank hY).1
      obtain ⟨⟨i,s⟩,hTX,hTY⟩ := hT _ _ hfX hfY
      have hu := (short_same_trace hn' hide hh _ hIX i s).mp hTX
      have hv := (short_same_trace hn' hide hh _ hIY i s).mp hTY
      cases s
      · have hu' : PathCounting.Has X (leftSite (by omega) i) := by exact hu
        have hv' : PathCounting.Has Y (leftSite (by omega) i) := by exact hv
        exact ⟨.a i,(forestEnds_left _ X i).mpr hu',(forestEnds_left _ Y i).mpr hv'⟩
      · have hu' : PathCounting.Has X (rightSite (by omega) i) := by
          have he : Has (SpiderForest.ofOn X) (leaf i (by omega)) := hu
          have hu := (SpiderForest.on_leaf (by omega : 0 < n) i).mpr he
          simpa only [SpiderForest.toOn_ofOn] using hu
        have hv' : PathCounting.Has Y (rightSite (by omega) i) := by
          have he : Has (SpiderForest.ofOn Y) (leaf i (by omega)) := hv
          have hv := (SpiderForest.on_leaf (by omega : 0 < n) i).mpr he
          simpa only [SpiderForest.toOn_ofOn] using hv
        exact ⟨.leaf i,(forestEnds_right _ X i).mpr hu',(forestEnds_right _ Y i).mpr hv'⟩)
  exact Nat.le_trans hTra (Nat.add_le_add hb₀ hb₁)

theorem depthThree_star_bound_list {m r : Nat} {F : List (VertexSet m 3)}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A) (hI : ∀ A ∈ F, ∀ B ∈ F, Intersect A B)
    (j : Fin m) :
    F.length ≤ (vertexStar r (leaf j (by decide : 0 < 3))).items.length := by
  obtain ⟨G,hG,hLen,hRG,hIG⟩ := depthThree_endpoint_projection hrm hF hR hI
  exact Nat.le_trans hLen (short_star_of_projection (n := 2) (by decide) hr hrm false
    (by intro h; cases h) j G hG hRG hIG)

theorem depthThree_star_bound {m r : Nat} (hm : 0 < m) (hr : InRange m 3 r)
    {F : VertexSet m 3 → Prop} (hR : ∀ A, F A → RankIndependent r A)
    (hI : Intersecting F) {v : Vertex m 3} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  classical
  let J := select (vertexSets m 3).items F
  have hJ : J.Nodup := nodup_select (vertexSets m 3).nodup _
  have hbound : r ≤ m := by
    obtain ⟨A,hA,hC⟩ := (minimumRank_exact hm (show 0 < 3 by decide)).1
    have hh := hr.2 A hA
    rw [hC, show (3 : Nat) = 3*1 from rfl, minimumRank_triples, Nat.mul_one] at hh
    omega
  let j : Fin m := ⟨0,hm⟩
  have h := depthThree_star_bound_list hr.1 hbound hJ
    (fun A hA => hR A (mem_select.mp hA).2)
    (fun A hA B hB => hI (mem_select.mp hA).2 (mem_select.mp hB).2) j
  have hf : familyCard F = J.length := count_length _ _
  rw [hf,every_leaf_star_eq_end (by decide) hv j r]
  exact h

private theorem four_right_centerOff_absent {m : Nat} (i : Fin m) {A : VertexSet m 4}
    (hn : ¬ GraphTrace (standardLabel (by decide : 3 ≤ 4) true) A (leaf i (by decide))) :
    ¬ Has (centreOff (by decide) A) (leaf i (by decide)) := by
  intro hz
  have hh := (centreOff_other A i ⟨3,by decide⟩ (by decide)).mp hz
  exact hn ⟨leaf i (by decide),hh,by cases hC : A .centre <;> rfl⟩

private def fourMiddleSwap (i : Fin m) (A : VertexSet m 4) : VertexSet m 4 :=
  Exchange (beforeLeaf i (by decide)) (second i (by decide)) A

private theorem four_middle_ne (i : Fin m) :
    (beforeLeaf (ell := 4) i (by decide)) ≠ second i (by decide) := by
  intro h
  cases h

private theorem four_middle_other {m : Nat} (i : Fin m) (A : VertexSet m 4)
    {v : Vertex m 4} (hB : v ≠ beforeLeaf i (by decide)) (hS : v ≠ second i (by decide)) :
    Has (fourMiddleSwap i A) v ↔ Has A v := by
  simp [fourMiddleSwap,Exchange,Has,Bijection.swap,hB,hS]

private theorem fourMiddleSwap_left {m : Nat} (i : Fin m) (A : VertexSet m 4) :
    Has (fourMiddleSwap i A) (beforeLeaf i (by decide)) ↔ Has A (second i (by decide)) := by
  simp [fourMiddleSwap,Exchange,Has,Bijection.swap,four_middle_ne]

private theorem fourMiddleSwap_right {m : Nat} (i : Fin m) (A : VertexSet m 4) :
    Has (fourMiddleSwap i A) (second i (by decide)) ↔ Has A (beforeLeaf i (by decide)) := by
  simp [fourMiddleSwap,Exchange,Has,Bijection.swap,Ne.symm (four_middle_ne i)]

private theorem fourMiddleSwap_independent {m : Nat} (i : Fin m) {A : VertexSet m 4}
    (hc : Has A .centre) (hI : Independent A) :
    Independent (fourMiddleSwap i (centreOff (by decide) A)) := by
  let D := centreOff (by decide : 2 ≤ 4) A
  let c : Vertex m 4 := beforeLeaf i (by decide)
  let b : Vertex m 4 := second i (by decide)
  have noB : ¬ Has D b := fun hb => hI ((centreOff_second A i).mp hb) hc rfl
  by_cases h : Has D c
  · have noA : ¬ Has D (first i (by decide)) := fun ha =>
      hI ((centreOff_first A i).mp ha)
        ((centreOff_other A i ⟨2,by decide⟩ (by decide)).mp h) ⟨rfl,.inl rfl⟩
    refine exchange_independent (four_middle_ne i) h noB (centreOff_independent hc hI) ?_
    intro x hE
    cases x with
    | centre => cases hE
    | arm j k =>
      have hk := k.isLt
      have hh : i = j ∧ (1+1 = k.val ∨ k.val+1 = 1) := hE
      obtain ⟨rfl,hk'⟩ := hh
      by_cases he : k.val = 2
      · exact .inl (congrArg (Vertex.arm i) (Fin.ext he))
      · have hk0 : k.val = 0 := by omega
        have he' : (Vertex.arm i k : Vertex m 4) = first i (by decide) :=
          congrArg (Vertex.arm i) (Fin.ext hk0)
        exact .inr (fun hs => noA (he' ▸ hs))
  · have e : fourMiddleSwap i D = D := by
      apply vertexSet_ext
      intro v
      by_cases hC : v = c
      · subst v
        exact (fourMiddleSwap_left i D).trans ⟨fun hb => (noB hb).elim,fun hc => (h hc).elim⟩
      · by_cases hB : v = b
        · subst v
          exact (fourMiddleSwap_right i D).trans ⟨fun hc => (h hc).elim,fun hb => (noB hb).elim⟩
        · exact four_middle_other i D hC hB
    rw [e]
    exact centreOff_independent hc hI

private theorem fourMiddleSwap_trace {m : Nat} (i : Fin m) {D : VertexSet m 4}
    (hc : D .centre = false) :
    trace (standardLabel (by decide : 3 ≤ 4) true) (fourMiddleSwap i D) =
      trace (standardLabel (by decide : 3 ≤ 4) true) D := by
  have hc' : (fourMiddleSwap i D) .centre = false := by
    simpa [fourMiddleSwap,Exchange,Bijection.swap,beforeLeaf,second] using hc
  have noC : standardLabel (m := m) (by decide : 3 ≤ 4) true false (beforeLeaf i (by decide)) = none := rfl
  have noB : standardLabel (m := m) (by decide : 3 ≤ 4) true false (second i (by decide)) = none := rfl
  apply vertexSet_ext
  intro x
  rw [trace_has,trace_has]
  constructor
  · rintro ⟨u,hu,he⟩
    rw [hc'] at he
    have hC : u ≠ beforeLeaf i (by decide) := by
      intro hh
      rw [hh,noC] at he
      cases he
    have hB : u ≠ second i (by decide) := by
      intro hh
      rw [hh,noB] at he
      cases he
    exact ⟨u,(four_middle_other i D hC hB).mp hu,hc.symm ▸ he⟩
  · rintro ⟨u,hu,he⟩
    rw [hc] at he
    have hC : u ≠ beforeLeaf i (by decide) := by
      intro hh
      rw [hh,noC] at he
      cases he
    have hB : u ≠ second i (by decide) := by
      intro hh
      rw [hh,noB] at he
      cases he
    exact ⟨u,(four_middle_other i D hC hB).mpr hu,hc'.symm ▸ he⟩

private noncomputable def targetFourLeaf (i : Fin m) (A : VertexSet m 4) : VertexSet m 4 :=
  PathCounting.add (fourMiddleSwap i (centreOff (by decide) A)) (leaf i (by decide))

private theorem targetFourLeaf_available {m : Nat} (i : Fin m) {A : VertexSet m 4}
    (hc : Has A .centre) (hI : Independent A)
    (hn : ¬ GraphTrace (standardLabel (by decide : 3 ≤ 4) true) A (leaf i (by decide))) :
    PathCounting.Available Edge (fourMiddleSwap i (centreOff (by decide) A)) (leaf i (by decide)) := by
  let D := centreOff (by decide : 2 ≤ 4) A
  let z : Vertex m 4 := leaf i (by decide)
  have noZ : ¬ Has (fourMiddleSwap i D) z := fun hz =>
    four_right_centerOff_absent i hn ((four_middle_other i D (by intro h; cases h) (by intro h; cases h)).mp hz)
  have noC : ¬ Has (fourMiddleSwap i D) (beforeLeaf i (by decide)) := fun h =>
    hI ((centreOff_second A i).mp ((fourMiddleSwap_left i D).mp h)) hc rfl
  intro x hx
  refine ⟨?_,?_⟩
  · intro h
    change z = x at h
    exact noZ (h.symm ▸ hx)
  · intro he
    have he' := (leaf_unique_neighbor i (by decide : 2 ≤ 4)).mp (edge_symm.mp he)
    exact noC (he' ▸ hx)

private theorem targetFourLeaf_rank {m r : Nat} (i : Fin m) {A : VertexSet m 4}
    (hc : Has A .centre) (hA : RankIndependent r A)
    (hn : ¬ GraphTrace (standardLabel (by decide : 3 ≤ 4) true) A (leaf i (by decide))) :
    RankIndependent r (targetFourLeaf i A) := by
  have hav := targetFourLeaf_available i hc hA.1 hn
  have hI : PathCounting.Independent (@Edge m 4) (fourMiddleSwap i (centreOff (by decide) A)) :=
    fun u v hu hv => fourMiddleSwap_independent i hc hA.1 hu hv
  have hi := PathCounting.independent_add (fun u v => @edge_symm m 4 u v) edge_irrefl hI hav
  refine ⟨fun {x y} => hi x y, ?_⟩
  rw [card_eq_count]
  change PathCounting.card (vertices m 4) (targetFourLeaf i A) = r
  rw [targetFourLeaf,PathCounting.card_add _ (PathCounting.available_not_mem hav)]
  change count (vertices m 4).items (Has (fourMiddleSwap i (centreOff (by decide) A))) + 1 = r
  rw [← card_eq_count,fourMiddleSwap,exchange_card,centreOff_card hc,hA.2]

private theorem targetFourLeaf_trace {m : Nat} (i : Fin m) {A : VertexSet m 4}
    (hc : Has A .centre) (hA : Independent A) :
    trace (standardLabel (by decide : 3 ≤ 4) true) (targetFourLeaf i A) =
      PathCounting.add (PathCounting.del (trace (standardLabel (by decide : 3 ≤ 4) true) A) .centre)
        (leaf i (by decide)) := by
  have hd : (fourMiddleSwap i (centreOff (by decide) A)) .centre = false := rfl
  unfold targetFourLeaf
  rw [CentreWeights.standard_trace_off_add hd (by intro h; cases h) (by rfl),
    fourMiddleSwap_trace i rfl, CentreWeights.standard_trace_centreOff (fun _ => by decide) hc hA]
  rfl

private theorem targetFourLeaf_recover {m : Nat} (i : Fin m) {A : VertexSet m 4}
    (hc : Has A .centre)
    (hn : ¬ GraphTrace (standardLabel (by decide : 3 ≤ 4) true) A (leaf i (by decide))) :
    centreBack (by decide) (fourMiddleSwap i (PathCounting.del (targetFourLeaf i A) (leaf i (by decide)))) = A := by
  have hn' : ¬ Has (fourMiddleSwap i (centreOff (by decide) A)) (leaf i (by decide)) := fun hz =>
    four_right_centerOff_absent i hn ((four_middle_other i _ (by intro h; cases h) (by intro h; cases h)).mp hz)
  rw [targetFourLeaf,PathCounting.del_add hn',fourMiddleSwap,fourMiddleSwap,exchange_involutive]
  exact centreOff_left hc

private noncomputable def moveFour (v : Vertex m 4) (A : VertexSet m 4) : VertexSet m 4 :=
  match v with
  | .centre => A
  | .arm i k => if k.val = 0 then CentreWeights.targetFirst (by decide) i A
    else targetFourLeaf i A

theorem depthFour_endpoint_projection {m r : Nat} {F : List (VertexSet m 4)}
    (hr : r ≤ m) (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A) (hI : ∀ A ∈ F, ∀ B ∈ F, Intersect A B) :
    ∃ G : List (VertexSet m 4), G.Nodup ∧ F.length ≤ G.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧ (∀ A ∈ G, ∀ B ∈ G,
      ∃ u : Fin m × Bool, GraphTrace (standardLabel (by decide) true) A (shortEndpoint (by decide) u) ∧
        GraphTrace (standardLabel (by decide) true) B (shortEndpoint (by decide) u)) := by
  obtain ⟨H,hH,hLen,hHR,hHI⟩ := standard_projection_exists (by decide : 3 ≤ 4) true
    (fun _ => by decide) hF hR hI
  have hm (A : VertexSet m 4) :
      GraphTrace (standardLabel (by decide) true) A .centre ↔ Has A .centre := by
    rw [← trace_has,CentreWeights.standard_centre_iff]
  have hRank (u : Fin m × Bool) (A : VertexSet m 4) (hA : RankIndependent r A)
      (hc : GraphTrace (standardLabel (by decide) true) A .centre)
      (hn : ¬ GraphTrace (standardLabel (by decide) true) A (shortEndpoint (by decide) u)) :
      RankIndependent r (moveFour (shortEndpoint (by decide) u) A) := by
    obtain ⟨i,s⟩ := u
    cases s
    · apply CentreWeights.targetFirst_rank (hide := true) (fun _ => by decide) i ((hm A).mp hc) hA
      exact fun ha => hn ((trace_has ..).mp ha)
    · exact targetFourLeaf_rank i ((hm A).mp hc) hA hn
  have hTrace (u : Fin m × Bool) (A : VertexSet m 4) (hA : RankIndependent r A)
      (hc : GraphTrace (standardLabel (by decide) true) A .centre)
      (_ : ¬ GraphTrace (standardLabel (by decide) true) A (shortEndpoint (by decide) u)) (v : Vertex m 4) :
      GraphTrace (standardLabel (by decide) true) (moveFour (shortEndpoint (by decide) u) A) v ↔
        v = shortEndpoint (by decide) u ∨ (v ≠ .centre ∧ GraphTrace (standardLabel (by decide) true) A v) := by
    rw [← trace_has]
    obtain ⟨i,s⟩ := u
    cases s
    · change Has (trace (standardLabel (by decide : 3 ≤ 4) true)
          (CentreWeights.targetFirst (by decide) i A)) v ↔ _
      rw [CentreWeights.targetFirst_trace (fun _ => by decide) i ((hm A).mp hc) hA.1]
      unfold CentreWeights.shiftFirstLabel
      change PathCounting.Has (PathCounting.add _ _) v ↔ _
      rw [PathCounting.has_add]
      exact or_congr Iff.rfl (PathCounting.has_del.trans (and_congr_right (fun _ => trace_has ..)))
    · change Has (trace (standardLabel (by decide : 3 ≤ 4) true) (targetFourLeaf i A)) v ↔ _
      rw [targetFourLeaf_trace i ((hm A).mp hc) hA.1]
      change PathCounting.Has (PathCounting.add _ _) v ↔ _
      rw [PathCounting.has_add]
      exact or_congr Iff.rfl (PathCounting.has_del.trans (and_congr_right (fun _ => trace_has ..)))
  have hInject (u : Fin m × Bool) (A B : VertexSet m 4)
      (ha : GraphTrace (standardLabel (by decide) true) A .centre)
      (hna : ¬ GraphTrace (standardLabel (by decide) true) A (shortEndpoint (by decide) u))
      (hb : GraphTrace (standardLabel (by decide) true) B .centre)
      (hnb : ¬ GraphTrace (standardLabel (by decide) true) B (shortEndpoint (by decide) u))
      (he : moveFour (shortEndpoint (by decide) u) A = moveFour (shortEndpoint (by decide) u) B) :
      A = B := by
    obtain ⟨i,s⟩ := u
    cases s
    · have hrec (X : VertexSet m 4) (hc : GraphTrace (standardLabel (by decide) true) X .centre)
          (hn : ¬ GraphTrace (standardLabel (by decide) true) X (shortEndpoint (by decide) (i,false))) :
          centreBack (by decide) (PathCounting.del (CentreWeights.targetFirst (by decide) i X)
            (first i (by decide))) = X := by
        have hno : ¬ Has (centreOff (by decide) X) (first i (by decide)) := by
          intro hx
          have hhc : X .centre = true := (hm X).mp hc
          exact hn ⟨second i (by decide), (centreOff_first X i).mp hx,by
              simp [shortEndpoint,standardLabel,second,hhc]⟩
        rw [CentreWeights.targetFirst,PathCounting.del_add hno]
        exact centreOff_left ((hm X).mp hc)
      have h₁ := hrec A ha hna
      have h₂ := hrec B hb hnb
      change CentreWeights.targetFirst (by decide) i A = CentreWeights.targetFirst (by decide) i B at he
      rw [he,h₂] at h₁
      exact h₁.symm
    · have h₁ := targetFourLeaf_recover i ((hm A).mp ha) hna
      have h₂ := targetFourLeaf_recover i ((hm B).mp hb) hnb
      change targetFourLeaf i A = targetFourLeaf i B at he
      rw [he,h₂] at h₁
      exact h₁.symm
  obtain ⟨G,hG,hGL,hGR,hGM⟩ := shortCentreErasure (F := H) (by decide : 3 ≤ 4) true hr hH hHR hHI
    moveFour hRank hTrace hInject
  refine ⟨G,hG,hLen ▸ hGL,hGR,?_⟩
  intro A hA B hB
  obtain ⟨v,hv,ha,hb⟩ := hGM A hA B hB
  obtain ⟨u,rfl⟩ := short_label_only (by decide) (.inr ⟨rfl,rfl⟩) ha hv
  exact ⟨u,ha,hb⟩

theorem depthFour_star_bound_list {m r : Nat} {F : List (VertexSet m 4)}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A) (hI : ∀ A ∈ F, ∀ B ∈ F, Intersect A B)
    (j : Fin m) :
    F.length ≤ (vertexStar r (leaf j (by decide : 0 < 4))).items.length := by
  obtain ⟨G,hG,hLen,hRG,hIG⟩ := depthFour_endpoint_projection hrm hF hR hI
  exact Nat.le_trans hLen (short_star_of_projection (n := 3) (by decide) hr hrm true
    (fun _ => by decide) j G hG hRG hIG)

theorem depthFour_star_bound {m r : Nat} (hm : 0 < m) (hr : InRange m 4 r)
    {F : VertexSet m 4 → Prop} (hR : ∀ A, F A → RankIndependent r A)
    (hI : Intersecting F) {v : Vertex m 4} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  classical
  let J := select (vertexSets m 4).items F
  have hJ : J.Nodup := nodup_select (vertexSets m 4).nodup _
  have hbound : r ≤ m := by
    obtain ⟨A,hA,hC⟩ := (minimumRank_exact hm (show 0 < 4 by decide)).1
    have hh := hr.2 A hA
    rw [hC, show (4 : Nat) = 3*1+1 from rfl, minimumRank_triples_one m 1 hm, Nat.mul_one] at hh
    omega
  let j : Fin m := ⟨0,hm⟩
  have h := depthFour_star_bound_list hr.1 hbound hJ
    (fun A hA => hR A (mem_select.mp hA).2)
    (fun A hA B hB => hI (mem_select.mp hA).2 (mem_select.mp hB).2) j
  have hf : familyCard F = J.length := count_length _ _
  rw [hf,every_leaf_star_eq_end (by decide) hv j r]
  exact h

#print axioms depthFour_star_bound
#print axioms depthThree_star_bound
#print axioms forest_small_rank_endpoint_bound
#print axioms depthThree_endpoint_projection
#print axioms shortCentreErasure
#print axioms depthTwo_star_bound
#print axioms stable_centre_erases
#print axioms depthTwo_leaf_projection

end Uniform.ShortArms
