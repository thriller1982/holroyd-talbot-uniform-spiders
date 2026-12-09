module

/- SPDX-License-Identifier: MIT -/
public import Uniform.TraceFibre
public import Uniform.PairedEndpoint

@[expose] public section

namespace Uniform.SpiderForest
open PairSeat
open PairedEndpoint

variable {m n : Nat}

def toOff (A : VertexSet m n) : PathCounting.Set (ForestSite m n) :=
  fun p => A (.arm p.1 p.2)

def ofOff (X : PathCounting.Set (ForestSite m n)) : VertexSet m n
  | .centre => false
  | .arm i k => X (i,k)

def toOn (A : VertexSet m (n+1)) : PathCounting.Set (ForestSite m n) :=
  fun p => A (.arm p.1 p.2.succ)

def ofOn (X : PathCounting.Set (ForestSite m n)) : VertexSet m (n+1)
  | .centre => true
  | .arm i k => Fin.cases false (fun j => X (i,j)) k

@[simp] theorem toOff_ofOff (X : PathCounting.Set (ForestSite m n)) :
    toOff (ofOff X) = X := rfl

theorem ofOff_toOff {A : VertexSet m n} (hc : A .centre = false) :
    ofOff (toOff A) = A := by
  funext v
  cases v with
  | centre => exact hc.symm
  | arm i k => rfl

@[simp] theorem toOn_ofOn (X : PathCounting.Set (ForestSite m n)) :
    toOn (ofOn X) = X := by
  funext p
  simp [toOn,ofOn]

theorem noFirst {A : VertexSet m (n+1)} (hc : Has A .centre) (hI : Independent A)
    (i : Fin m) : ¬ Has A (.arm i 0) := fun h =>
  hI h hc (show Edge (.arm i 0) .centre from rfl)

theorem ofOn_toOn {A : VertexSet m (n+1)} (hc : Has A .centre)
    (hI : Independent A) : ofOn (toOn A) = A := by
  funext v
  cases v with
  | centre => exact hc.symm
  | arm i k =>
    refine Fin.cases ?_ (fun j => ?_) k
    · change false = A (.arm i 0)
      have hn := noFirst hc hI i
      cases ha : A (.arm i 0)
      · rfl
      · exact False.elim (hn ha)
    · simp [ofOn,toOn]

theorem off_edge (p q : ForestSite m n) :
    forestEdge p q ↔ Edge (.arm p.1 p.2) (.arm q.1 q.2) := Iff.rfl

theorem on_edge (p q : ForestSite m n) :
    forestEdge p q ↔ Edge (.arm p.1 p.2.succ) (.arm q.1 q.2.succ) := by
  unfold forestEdge PathCounting.pathEdge
  change p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ↔
    p.1 = q.1 ∧ (p.2.val + 1 + 1 = q.2.val + 1 ∨ q.2.val + 1 + 1 = p.2.val + 1)
  simp

theorem toOff_independent {A : VertexSet m n} (hI : Independent A) :
    PathCounting.Independent forestEdge (toOff A) :=
  fun p q hp hq he => hI hp hq ((off_edge p q).mp he)

theorem toOn_independent {A : VertexSet m (n+1)} (hI : Independent A) :
    PathCounting.Independent forestEdge (toOn A) :=
  fun p q hp hq he => hI hp hq ((on_edge p q).mp he)

theorem ofOff_independent {X : PathCounting.Set (ForestSite m n)}
    (hi : PathCounting.Independent forestEdge X) : Independent (ofOff X) := by
  intro u v hu hv he
  cases u with
  | centre => contradiction
  | arm i k =>
    cases v with
    | centre => contradiction
    | arm j t => exact hi (i,k) (j,t) hu hv ((off_edge (i,k) (j,t)).mpr he)

private theorem zero_or_succ (x : Fin (n+1)) :
    x = 0 ∨ ∃ j : Fin n, x = j.succ :=
  Fin.cases (.inl rfl) (fun j => .inr ⟨j,rfl⟩) x

theorem ofOn_independent {X : PathCounting.Set (ForestSite m n)}
    (hi : PathCounting.Independent forestEdge X) : Independent (ofOn X) := by
  intro u v hu hv he
  cases u with
  | centre =>
    cases v with
    | centre => cases he
    | arm j t =>
      rcases zero_or_succ t with rfl | ⟨z,rfl⟩
      · contradiction
      · change z.val + 1 = 0 at he
        omega
  | arm i k =>
    rcases zero_or_succ k with rfl | ⟨p,rfl⟩
    · contradiction
    · cases v with
      | centre =>
        change p.val + 1 = 0 at he
        omega
      | arm j t =>
        rcases zero_or_succ t with rfl | ⟨q,rfl⟩
        · contradiction
        · have hp : PathCounting.Has X (i,p) := by
            simpa [Has,PathCounting.Has,ofOn] using hu
          have hq : PathCounting.Has X (j,q) := by
            simpa [Has,PathCounting.Has,ofOn] using hv
          exact hi (i,p) (j,q) hp hq ((on_edge (i,p) (j,q)).mpr he)

private theorem forest_card_sum (X : PathCounting.Set (ForestSite m n)) :
    PathCounting.card (forestSites m n) X =
      total (indices m) (fun i => count (indices n) (fun k => PathCounting.Has X (i,k))) := by
  exact total_countingPair _ _ _

theorem toOff_card {A : VertexSet m n} (hc : A .centre = false) :
    PathCounting.card (forestSites m n) (toOff A) = card A := by
  classical
  rw [card_arm_split, forest_card_sum]
  have hno : ¬ Has A .centre := by simp [Has,hc]
  simp [indicator,hno,toOff,PathCounting.Has,Has,hc]

theorem toOn_card {A : VertexSet m (n+1)} (hc : Has A .centre) (hI : Independent A) :
    PathCounting.card (forestSites m n) (toOn A) + 1 = card A := by
  classical
  rw [card_arm_split, forest_card_sum]
  have he (i : Fin m) :
      count (indices (n+1)) (fun k => Has A (.arm i k)) =
        count (indices n) (fun k => PathCounting.Has (toOn A) (i,k)) := by
    change indicator (Has A (.arm i 0)) +
      total ((indices n).map Fin.succ) (fun k => indicator (Has A (.arm i k))) = _
    have hz : indicator (Has A (.arm i 0)) = 0 := by simp [indicator,noFirst hc hI i]
    rw [total_map,hz,Nat.zero_add]
    rfl
  have hcent : indicator (Has A .centre) = 1 := by simp [indicator,hc]
  simp only [he,hcent,Nat.add_comm]

theorem toOff_rank {A : VertexSet m n} (hc : A .centre = false) {r : Nat} :
    toOff A ∈ forestRank m n r ↔ RankIndependent r A := by
  rw [forestRank, PathCounting.mem_rankList, toOff_card hc]
  constructor
  · intro ⟨hI,hr⟩
    exact ⟨(ofOff_toOff hc) ▸ ofOff_independent hI,hr⟩
  · exact fun ⟨hI,hr⟩ => ⟨toOff_independent hI,hr⟩

theorem toOn_rank {A : VertexSet m (n+1)} (hc : Has A .centre) (hI : Independent A) {r : Nat} (hrpos : 1 ≤ r) :
    toOn A ∈ forestRank m n (r-1) ↔ RankIndependent r A := by
  rw [forestRank, PathCounting.mem_rankList]
  have hs := toOn_card hc hI
  constructor
  · intro ⟨_,hr⟩
    exact ⟨hI,by omega⟩
  · exact fun ⟨_,hr⟩ => ⟨toOn_independent hI,by omega⟩

theorem ofOff_rank {X : PathCounting.Set (ForestSite m n)} {r : Nat}
    (hX : X ∈ forestRank m n r) : RankIndependent r (ofOff X) :=
  (toOff_rank rfl).mp hX

theorem ofOn_rank {X : PathCounting.Set (ForestSite m n)} {q : Nat}
    (hX : X ∈ forestRank m n q) : RankIndependent (q+1) (ofOn X) := by
  have hc : Has (ofOn X) .centre := rfl
  have hI := ofOn_independent ((PathCounting.mem_rankList.mp hX).1)
  refine ⟨hI, ?_⟩
  have eq := toOn_card hc hI
  rw [toOn_ofOn, (PathCounting.mem_rankList.mp hX).2] at eq
  exact eq.symm

theorem off_leaf {A : VertexSet m n} (hn : 0 < n) (i : Fin m) :
    PathCounting.Has (toOff A) (rightSite hn i) ↔ Has A (leaf i hn) := Iff.rfl

theorem on_leaf {A : VertexSet m (n+1)} (hn : 0 < n) (i : Fin m) :
    PathCounting.Has (toOn A) (rightSite hn i) ↔ Has A (leaf i (by omega)) := by
  have he : (rightSite hn i).2.succ = (⟨(n+1)-1,by omega⟩ : Fin (n+1)) := by
    apply Fin.ext
    change n-1+1 = (n+1)-1
    omega
  change Has A (.arm i (rightSite hn i).2.succ) ↔ Has A (leaf i (by omega))
  rw [he]
  rfl


noncomputable def stateObjects (r : Nat) (inside : Bool) : List (VertexSet m n) :=
  select (rankObjects m n r) (fun A => A .centre = inside)

theorem forestRank_nodup (m n r : Nat) : (forestRank m n r).Nodup :=
  nodup_select (PathCounting.setListing (forestSites m n)).nodup _

theorem off_objects_perm (r : Nat) :
    ((stateObjects (m := m) (n := n) r false).map toOff).Perm (forestRank m n r) := by
  refine perm_of_mem_iff ?_ (forestRank_nodup _ _ _) ?_
  · apply nodup_map_on _ (nodup_select (rankObjects_nodup _ _ _) _)
    intro A hA B hB he
    have ha := (mem_select.mp hA).2
    have hb := (mem_select.mp hB).2
    rw [← ofOff_toOff ha, ← ofOff_toOff hb, he]
  · intro X
    constructor
    · intro hX
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hX
      exact (toOff_rank (mem_select.mp hA).2).mpr (mem_rankObjects.mp (mem_select.mp hA).1)
    · intro hX
      exact List.mem_map.mpr ⟨ofOff X,mem_select.mpr
        ⟨mem_rankObjects.mpr (ofOff_rank hX),rfl⟩,toOff_ofOff X⟩

theorem on_objects_perm {r : Nat} (hr : 1 ≤ r) :
    ((stateObjects (m := m) (n := n+1) r true).map toOn).Perm (forestRank m n (r-1)) := by
  refine perm_of_mem_iff ?_ (forestRank_nodup _ _ _) ?_
  · apply nodup_map_on _ (nodup_select (rankObjects_nodup _ _ _) _)
    intro A hA B hB he
    have ha := mem_select.mp hA
    have hb := mem_select.mp hB
    rw [← ofOn_toOn ha.2 (mem_rankObjects.mp ha.1).1,
      ← ofOn_toOn hb.2 (mem_rankObjects.mp hb.1).1, he]
  · intro X
    constructor
    · intro hX
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hX
      have ha := mem_select.mp hA
      have hR := mem_rankObjects.mp ha.1
      exact (toOn_rank ha.2 hR.1 hr).mpr hR
    · intro hX
      have hA := ofOn_rank hX
      have he : r - 1 + 1 = r := by omega
      exact List.mem_map.mpr ⟨ofOn X,mem_select.mpr
        ⟨mem_rankObjects.mpr (he ▸ hA),rfl⟩,toOn_ofOn X⟩

theorem off_objects_card (r : Nat) :
    (stateObjects (m := m) (n := n) r false).length = (forestRank m n r).length := by
  simpa using (off_objects_perm (m := m) (n := n) r).length_eq

theorem on_objects_card {r : Nat} (hr : 1 ≤ r) :
    (stateObjects (m := m) (n := n+1) r true).length = (forestRank m n (r-1)).length := by
  simpa using (on_objects_perm (m := m) (n := n) hr).length_eq

/-- Exact on/off split for the actual leaf star into the two forest endpoint counts. -/
theorem leaf_star_split (hn : 0 < n) {r : Nat} (hr : 1 ≤ r) (i : Fin m) :
    (vertexStar r (leaf i (Nat.zero_lt_succ n))).items.length =
      count (forestRank m (n+1) r) (fun X => PathCounting.Has X ((@rightSite m (n+1) (Nat.zero_lt_succ n) i))) +
      count (forestRank m n (r-1)) (fun X => PathCounting.Has X (rightSite hn i)) := by
  classical
  let v : Vertex m (n+1) := leaf i (Nat.zero_lt_succ n)
  let R := rankObjects m (n+1) r
  have hc : (vertexStar r v).items.length = (select R (fun A => Has A v)).length := by
    rw [← vertexStar_card, familyCard]
    change count (vertexSets m (n+1)).items _ =
      (select (select (vertexSets m (n+1)).items (RankIndependent r)) (fun A => Has A v)).length
    rw [select_select_same, count_length]
    rfl
  have split := select_partition_card R (fun A => Has A v) (fun A => A .centre = false)
  have he (A : VertexSet m (n+1)) : (¬ A .centre = false) ↔ A .centre = true := by
    cases hb : A .centre <;> simp
  have split' : (select R (fun A => Has A v)).length =
      (select (stateObjects r false) (fun A => Has A v)).length +
      (select (stateObjects r true) (fun A => Has A v)).length := by
    have p0 : (fun A : VertexSet m (n+1) => Has A v ∧ A .centre = false) =
        (fun A => A .centre = false ∧ Has A v) := by funext A; exact propext and_comm
    have p1 : (fun A : VertexSet m (n+1) => Has A v ∧ ¬ A .centre = false) =
        (fun A => A .centre = true ∧ Has A v) := by
      funext A; exact propext ((and_congr_right (fun _ => he A)).trans and_comm)
    rw [p0,p1, ← select_select_same, ← select_select_same] at split
    exact split
  have h0 := total_perm (off_objects_perm (m := m) (n := n+1) r)
    (fun X => indicator (PathCounting.Has X ((@rightSite m (n+1) (Nat.zero_lt_succ n) i))))
  have h1 := total_perm (on_objects_perm (m := m) (n := n) hr)
    (fun X => indicator (PathCounting.Has X (rightSite hn i)))
  rw [total_map] at h0 h1
  have e0 (A : VertexSet m (n+1)) :
      indicator (PathCounting.Has (toOff A) ((@rightSite m (n+1) (Nat.zero_lt_succ n) i))) = indicator (Has A v) :=
    indicator_congr (off_leaf (Nat.zero_lt_succ n) i)
  have e1 (A : VertexSet m (n+1)) :
      indicator (PathCounting.Has (toOn A) (rightSite hn i)) = indicator (Has A v) :=
    indicator_congr (on_leaf hn i)
  simp only [e0] at h0
  simp only [e1] at h1
  rw [hc,split', ← count_length, ← count_length]
  change count (stateObjects r false) (fun A => Has A v) = _ at h0
  change count (stateObjects r true) (fun A => Has A v) = _ at h1
  rw [h0,h1]
  rfl


def NoncentralMeet (A B : VertexSet m n) : Prop :=
  ∃ v, v ≠ .centre ∧ Has A v ∧ Has B v

def ForestMeet (X Y : PathCounting.Set (ForestSite m n)) : Prop :=
  ∃ p, PathCounting.Has X p ∧ PathCounting.Has Y p

theorem off_meets_iff (A B : VertexSet m n) :
    ForestMeet (toOff A) (toOff B) ↔ NoncentralMeet A B := by
  constructor
  · rintro ⟨⟨i,k⟩,ha,hb⟩
    exact ⟨.arm i k, (by intro he; cases he),ha,hb⟩
  · rintro ⟨v,hv,ha,hb⟩
    cases v with
    | centre => exact False.elim (hv rfl)
    | arm i k => exact ⟨(i,k),ha,hb⟩

theorem on_meets_iff {A B : VertexSet m (n+1)}
    (hc : Has A .centre) (hI : Independent A) :
    ForestMeet (toOn A) (toOn B) ↔ NoncentralMeet A B := by
  constructor
  · rintro ⟨⟨i,k⟩,ha,hb⟩
    exact ⟨.arm i k.succ, (by intro he; cases he),ha,hb⟩
  · rintro ⟨v,hv,ha,hb⟩
    cases v with
    | centre => exact False.elim (hv rfl)
    | arm i k =>
      rcases zero_or_succ k with rfl | ⟨j,rfl⟩
      · exact False.elim (noFirst hc hI i ha)
      · exact ⟨(i,j),ha,hb⟩

noncomputable def standardDecode (h : 3 ≤ n) (inside : Bool) :
    Vertex m n → Vertex m n
  | .centre => .centre
  | .arm i k =>
    if inside = true ∧ k.val = 0 then second i (by omega) else .arm i k

theorem standardDecode_correct {h : 3 ≤ n} {hide : Bool}
    {A : VertexSet m n} (hI : Independent A) {u x : Vertex m n} (hu : Has A u)
    (hx : standardLabel h hide (A .centre) u = some x) :
    standardDecode h (A .centre) x = u := by
  cases u with
  | centre =>
    have he : x = .centre := (Option.some.inj hx).symm
    rw [he]
    rfl
  | arm i k =>
    by_cases hMask : hide = true ∧ k.val = n-2
    · simp [standardLabel,hMask] at hx
    · by_cases hk : k.val = 1
      · have hMask' : ¬ (hide = true ∧ (1 : Nat) = n-2) := by simpa [hk] using hMask
        by_cases hc : A .centre = true
        · have e : x = first i (by omega) := by
            have eh : some (first i (by omega)) = some x := by
              simpa [standardLabel,hMask',hk,hc] using hx
            exact (Option.some.inj eh).symm
          have kEq : k = (⟨1,by omega⟩ : Fin n) := Fin.ext hk
          rw [e,kEq]
          simp [standardDecode,hc,first,second]
        · simp [standardLabel,hMask',hk,hc] at hx
      · have ex : x = .arm i k := (Option.some.inj (by
            simpa [standardLabel,hMask,hk] using hx)).symm
        rw [ex]
        have hbad : ¬ (A .centre = true ∧ k.val = 0) := by
          intro ⟨hc,hk0⟩
          exact hI hu hc (show k.val = 0 from hk0)
        simp [standardDecode,hbad]

/-- Same-state trace intersections, after deleting the shared centre label,
give actual noncentral intersections, despite the first-label alias. -/
theorem standard_erased_meets {h : 3 ≤ n} {hide : Bool}
    {A B : VertexSet m n} (hA : Independent A) (hB : Independent B)
    (hc : A .centre = B .centre)
    (htr : Intersect (PathCounting.del (trace (standardLabel h hide) A) .centre)
                    (PathCounting.del (trace (standardLabel h hide) B) .centre)) :
    NoncentralMeet A B := by
  obtain ⟨x,hxA,hxB⟩ := htr
  obtain ⟨hxc,htA⟩ := PathCounting.has_del.mp hxA
  obtain ⟨_,htB⟩ := PathCounting.has_del.mp hxB
  obtain ⟨u,hu,huEq⟩ := (trace_has _ _ _).mp htA
  obtain ⟨v,hv,hvEq⟩ := (trace_has _ _ _).mp htB
  have heA := standardDecode_correct hA hu huEq
  have heB := standardDecode_correct hB hv hvEq
  rw [hc,heB] at heA
  refine ⟨u,?_ ,hu,heA ▸ hv⟩
  intro he
  rw [he] at huEq
  change some Vertex.centre = some x at huEq
  exact hxc (Option.some.inj huEq).symm


theorem left_off (A : VertexSet m n) (h : 2 ≤ n) (i : Fin m) :
    PathCounting.Has (toOff A) (leftSite (by omega) i) ↔ Has A (first i h) := Iff.rfl

theorem left_on (A : VertexSet m (n+1)) (h : 0 < n) (i : Fin m) :
    PathCounting.Has (toOn A) (leftSite h i) ↔ Has A (second i (by omega)) := Iff.rfl

private theorem standardLabel_leaf (h : 3 ≤ n) (hide inside : Bool) (i : Fin m) :
    standardLabel h hide inside (leaf i (by omega)) = some (leaf i (by omega)) := by
  have hn : n - 1 ≠ n - 2 := by omega
  have hk : n - 1 ≠ 1 := by omega
  simp [standardLabel,leaf,hn,hk]

private theorem standardDecode_leaf (h : 3 ≤ n) (inside : Bool) (i : Fin m) :
    standardDecode h inside (leaf i (by omega)) = leaf i (by omega) := by
  have hk : n - 1 ≠ 0 := by omega
  simp [standardDecode,leaf,hk]

private theorem erased_retained_has {h : 3 ≤ n} {hide : Bool}
    {A : VertexSet m n} (hI : Independent A)
    {u x : Vertex m n} (hx : x ≠ .centre)
    (enc : standardLabel h hide (A .centre) u = some x)
    (dec : standardDecode h (A .centre) x = u) :
    Has (PathCounting.del (trace (standardLabel h hide) A) .centre) x ↔ Has A u := by
  change PathCounting.Has (PathCounting.del (trace (standardLabel h hide) A) .centre) x ↔ _
  rw [PathCounting.has_del]
  constructor
  · intro ⟨_,ht⟩
    obtain ⟨v,hv,he⟩ := (trace_has _ _ _).mp ht
    have hu := (standardDecode_correct hI hv he).symm.trans dec
    exact hu ▸ hv
  · exact fun hu => ⟨hx,(trace_has _ _ _).mpr ⟨u,hu,enc⟩⟩

theorem erased_retains_leaf {h : 3 ≤ n} {hide : Bool}
    {A : VertexSet m n} (hI : Independent A) (i : Fin m) :
    Has (PathCounting.del (trace (standardLabel h hide) A) .centre) (leaf i (by omega)) ↔
      Has A (leaf i (by omega)) :=
  erased_retained_has hI (by intro eq; cases eq)
    (standardLabel_leaf h hide (A .centre) i) (standardDecode_leaf h (A .centre) i)

theorem erased_left_off {h : 3 ≤ n} {hide : Bool} {A : VertexSet m n}
    (hc : A .centre = false) (hI : Independent A) (i : Fin m) :
    Has (PathCounting.del (trace (standardLabel h hide) A) .centre) (first i (by omega)) ↔
      PathCounting.Has (toOff A) (leftSite (by omega) i) := by
  rw [left_off A (show 2 ≤ n by omega) i]
  apply erased_retained_has hI (by intro eq; cases eq)
  · have hn : n - 2 ≠ 0 := by omega
    simp [hc,standardLabel,first,Ne.symm hn]
  · simp [hc,standardDecode,first]

theorem erased_left_on {h : 3 ≤ n+1} {hide : Bool} {A : VertexSet m (n+1)}
    (hh : hide = true → 4 ≤ n+1) (hc : A .centre = true) (hI : Independent A) (i : Fin m) :
    Has (PathCounting.del (trace (standardLabel h hide) A) .centre) (first i (by omega)) ↔
      PathCounting.Has (toOn A) (leftSite (by omega) i) := by
  rw [left_on A (show 0 < n by omega) i]
  apply erased_retained_has hI (by intro eq; cases eq)
  · have hnot : ¬ (hide = true ∧ (1 : Nat) = n-1) := by
      intro he
      have := hh he.1
      omega
    simp [hc,standardLabel,second,hnot]
  · simp [hc,standardDecode,first,second]

theorem erased_right_off {h : 3 ≤ n} {hide : Bool} {A : VertexSet m n}
    (hI : Independent A) (i : Fin m) :
    Has (PathCounting.del (trace (standardLabel h hide) A) .centre) (leaf i (by omega)) ↔
      PathCounting.Has (toOff A) (rightSite (by omega) i) :=
  (erased_retains_leaf hI i).trans (off_leaf (by omega) i).symm

theorem erased_right_on {h : 3 ≤ n+1} {hide : Bool} {A : VertexSet m (n+1)}
    (hI : Independent A) (i : Fin m) :
    Has (PathCounting.del (trace (standardLabel h hide) A) .centre) (leaf i (by omega)) ↔
      PathCounting.Has (toOn A) (rightSite (by omega) i) :=
  (erased_retains_leaf hI i).trans (on_leaf (by omega) i).symm


theorem projected_mass_split {β : Type} (V : Listing β)
    (project : VertexSet m (n+1) → β) {r : Nat} (hr : 1 ≤ r)
    {G : List β} (hG : G.Nodup) :
    total G (Erasure.completionWeight (rankObjects m (n+1) r) project) =
      count (forestRank m (n+1) r) (fun X => project (ofOff X) ∈ G) +
      count (forestRank m n (r-1)) (fun X => project (ofOn X) ∈ G) := by
  classical
  let R := rankObjects m (n+1) r
  let p := fun A => project A ∈ G
  have hc : total G (Erasure.completionWeight R project) = (select R p).length :=
    (Erasure.completion_mass V R project hG).symm
  have spl := select_partition_card R p (fun A => A .centre = false)
  have he (A : VertexSet m (n+1)) : (¬ A .centre = false) ↔ A .centre = true := by
    cases hb : A .centre <;> simp
  have spl' : (select R p).length =
      (select (stateObjects r false) p).length + (select (stateObjects r true) p).length := by
    have p0 : (fun A : VertexSet m (n+1) => p A ∧ A .centre = false) =
        (fun A => A .centre = false ∧ p A) := by funext A; exact propext and_comm
    have p1 : (fun A : VertexSet m (n+1) => p A ∧ ¬ A .centre = false) =
        (fun A => A .centre = true ∧ p A) := by
      funext A; exact propext ((and_congr_right (fun _ => he A)).trans and_comm)
    rw [p0,p1, ← select_select_same, ← select_select_same] at spl
    exact spl
  have h0 := total_perm (off_objects_perm (m := m) (n := n+1) r)
    (fun X => indicator (p (ofOff X)))
  have h1 := total_perm (on_objects_perm (m := m) (n := n) hr)
    (fun X => indicator (p (ofOn X)))
  rw [total_map] at h0 h1
  have eq0 : total (stateObjects r false) (fun A => indicator (p (ofOff (toOff A)))) =
      count (stateObjects r false) p := by
    apply total_congr_on
    intro A ha
    rw [ofOff_toOff (mem_select.mp ha).2]
  have eq1 : total (stateObjects r true) (fun A => indicator (p (ofOn (toOn A)))) =
      count (stateObjects r true) p := by
    apply total_congr_on
    intro A ha
    obtain ⟨hAr,hc⟩ := mem_select.mp ha
    rw [ofOn_toOn hc (mem_rankObjects.mp hAr).1]
  rw [eq0] at h0
  rw [eq1] at h1
  rw [hc,spl', ← count_length, ← count_length, h0,h1]
  rfl

theorem standard_off_pulled_meets {r : Nat} {h : 3 ≤ n} {hide : Bool}
    {X Y : PathCounting.Set (ForestSite m n)}
    (hX : X ∈ forestRank m n r) (hY : Y ∈ forestRank m n r)
    (htr : Intersect (PathCounting.del (trace (standardLabel h hide) (ofOff X)) .centre)
                    (PathCounting.del (trace (standardLabel h hide) (ofOff Y)) .centre)) :
    ForestMeet X Y := by
  have hP := standard_erased_meets (ofOff_rank hX).1 (ofOff_rank hY).1 rfl htr
  simpa only [toOff_ofOff] using (off_meets_iff (ofOff X) (ofOff Y)).mpr hP

theorem standard_on_pulled_meets {q : Nat} {h : 3 ≤ n+1} {hide : Bool}
    {X Y : PathCounting.Set (ForestSite m n)}
    (hX : X ∈ forestRank m n q) (hY : Y ∈ forestRank m n q)
    (htr : Intersect (PathCounting.del (trace (standardLabel h hide) (ofOn X)) .centre)
                    (PathCounting.del (trace (standardLabel h hide) (ofOn Y)) .centre)) :
    ForestMeet X Y := by
  have hI := (ofOn_rank hX).1
  have hP := standard_erased_meets hI (ofOn_rank hY).1 rfl htr
  simpa only [toOn_ofOn] using (on_meets_iff (A := ofOn X) (B := ofOn Y) (show Has (ofOn X) .centre from rfl) hI).mpr hP
end Uniform.SpiderForest
