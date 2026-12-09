module

/- SPDX-License-Identifier: MIT -/
public import Uniform.PairedEndpoint
public import Uniform.Erasure

@[expose] public section

namespace Uniform.ErasurePath

open PairSeat
open Uniform.PathCounting
open Uniform.PairedEndpoint

variable {m n : Nat}

/-- Rotate indices 0 through k one position to the right, with k mapped to zero. -/
def rotateIndex (k : Fin n) (x : Fin n) : Fin n :=
  if h : x.val < k.val then ⟨x.val+1, by omega⟩
  else if x.val = k.val then ⟨0, by have := k.isLt; omega⟩ else x

theorem rotate_lt (k x : Fin n) (h : x.val < k.val) :
    (rotateIndex k x).val = x.val+1 := by simp [rotateIndex,h]

theorem rotate_eq (k x : Fin n) (h : x.val = k.val) :
    (rotateIndex k x).val = 0 := by
  have hh : ¬ x.val < k.val := by omega
  simp [rotateIndex,h,hh]

theorem rotate_gt (k x : Fin n) (h : k.val < x.val) : rotateIndex k x = x := by
  have h₁ : ¬ x.val < k.val := by omega
  have h₂ : x.val ≠ k.val := by omega
  simp [rotateIndex,h₁,h₂]

theorem rotateIndex_inj (k x y : Fin n) (h : rotateIndex k x = rotateIndex k y) :
    x = y := by
  apply Fin.ext
  have he := congrArg Fin.val h
  rcases Nat.lt_trichotomy x.val k.val with hx | hx | hx <;>
    rcases Nat.lt_trichotomy y.val k.val with hy | hy | hy
  all_goals
    first | rw [rotate_lt k x hx] at he | rw [rotate_eq k x hx] at he | rw [rotate_gt k x hx] at he
    first | rw [rotate_lt k y hy] at he | rw [rotate_eq k y hy] at he | rw [rotate_gt k y hy] at he
    omega

def rotateSite (i : Fin m) (k : Fin n) (x : ForestSite m n) : ForestSite m n :=
  if x.1 = i then (x.1,rotateIndex k x.2) else x

@[simp] theorem rotateSite_arm (i : Fin m) (k : Fin n) (x : ForestSite m n) :
    (rotateSite i k x).1 = x.1 := by simp [rotateSite]; split <;> rfl

theorem rotateSite_inj (i : Fin m) (k : Fin n) (x y : ForestSite m n)
    (h : rotateSite i k x = rotateSite i k y) : x = y := by
  have harm : x.1 = y.1 := by simpa only [rotateSite_arm] using congrArg Prod.fst h
  by_cases hx : x.1 = i
  · have hy : y.1 = i := harm.symm.trans hx
    apply Prod.ext harm
    exact rotateIndex_inj k _ _ (by simpa only [rotateSite,if_pos hx,if_pos hy] using congrArg Prod.snd h)
  · have hy : y.1 ≠ i := fun hh => hx (harm.trans hh)
    simpa only [rotateSite,if_neg hx,if_neg hy] using h

/-- This is an actual transformation on vertex sets, not a transformation
of endpoint labels. The target still carries the original forest vertices. -/
noncomputable def slide (i : Fin m) (k : Fin n) (A : Set (ForestSite m n)) :
    Set (ForestSite m n) := push (rotateSite i k) A

theorem slide_injective (i : Fin m) (k : Fin n) {A B : Set (ForestSite m n)}
    (h : slide i k A = slide i k B) : A = B := push_injective (rotateSite_inj i k) h

theorem slide_card (i : Fin m) (k : Fin n) (A : Set (ForestSite m n)) :
    card (forestSites m n) (slide i k A) = card (forestSites m n) A :=
  push_card _ _ (rotateSite_inj i k) A

theorem not_pred_of_independent {i : Fin m} {k x : Fin n}
    {A : Set (ForestSite m n)} (hA : Independent forestEdge A)
    (hk : Has A (i,k)) (hp : x.val + 1 = k.val) : ¬ Has A (i,x) :=
  fun hx => hA (i,x) (i,k) hx hk ⟨rfl,.inl hp⟩

/-- The selected prefix rotates into the old holes to the right. The only
point able to become adjacent to the new endpoint is the old endpoint,
which is assumed unselected. The old predecessor of k is also unselected. -/
theorem slide_independent {i : Fin m} {k : Fin n}
    {A : Set (ForestSite m n)} (hkpos : 2 ≤ k.val)
    (hA : Independent forestEdge A) (hk : Has A (i,k))
    (hzero : ¬ Has A (leftSite (by have := k.isLt; omega) i)) :
    Independent forestEdge (slide i k A) := by
  intro u v hu hv he
  obtain ⟨x,hx,rfl⟩ := has_push.mp hu
  obtain ⟨y,hy,rfl⟩ := has_push.mp hv
  obtain ⟨x₀,x₁⟩ := x
  obtain ⟨y₀,y₁⟩ := y
  have harm : x₀ = y₀ := by
    simpa only [rotateSite_arm] using he.1
  subst y₀
  by_cases hxi : x₀ = i
  · subst x₀
    have hne0 (z : Fin n) (hz : Has A (i,z)) : z.val ≠ 0 := by
      intro h
      apply hzero
      have hh : z = (leftSite (by have := k.isLt; omega) i).2 := Fin.ext h
      have he : (i,z) = leftSite (by have := k.isLt; omega) i := Prod.ext rfl hh
      rwa [he] at hz
    have hpred (z : Fin n) (hz : Has A (i,z)) : z.val + 1 ≠ k.val :=
      fun hp => not_pred_of_independent hA hk hp hz
    have hx0 := hne0 x₁ hx
    have hy0 := hne0 y₁ hy
    have hxp := hpred x₁ hx
    have hyp := hpred y₁ hy
    have hadj := he.2
    simp only [forestEdge,pathEdge,rotateSite,if_pos rfl] at hadj
    change (rotateIndex k x₁).val + 1 = (rotateIndex k y₁).val ∨
      (rotateIndex k y₁).val + 1 = (rotateIndex k x₁).val at hadj
    apply hA (i,x₁) (i,y₁) hx hy
    refine ⟨rfl,?_⟩
    change x₁.val+1 = y₁.val ∨ y₁.val+1 = x₁.val
    rcases Nat.lt_trichotomy x₁.val k.val with hxl | hxe | hxg <;>
      rcases Nat.lt_trichotomy y₁.val k.val with hyl | hye | hyg
    all_goals
      first | rw [rotate_lt k x₁ hxl] at hadj | rw [rotate_eq k x₁ hxe] at hadj | rw [rotate_gt k x₁ hxg] at hadj
      first | rw [rotate_lt k y₁ hyl] at hadj | rw [rotate_eq k y₁ hye] at hadj | rw [rotate_gt k y₁ hyg] at hadj
      omega
  · apply hA (x₀,x₁) (x₀,y₁) hx hy
    simpa [rotateSite,hxi] using he

theorem slide_rank {i : Fin m} {k : Fin n} {q : Nat}
    {A : Set (ForestSite m n)} (hkpos : 2 ≤ k.val)
    (hA : A ∈ forestRank m n q) (hk : Has A (i,k))
    (hzero : ¬ Has A (leftSite (by have := k.isLt; omega) i)) :
    slide i k A ∈ forestRank m n q := by
  have ha := mem_rankList.mp hA
  exact mem_rankList.mpr ⟨slide_independent hkpos ha.1 hk hzero, (slide_card i k A).trans ha.2⟩

/-- The mask erases the open initial segment of the processed arm.
This does not constrain the mask on untouched arms, or further to the right. -/
def PrefixErased (i : Fin m) (k : Fin n) (keep : ForestSite m n → Prop) : Prop :=
  ∀ x : Fin n, 0 < x.val → x.val < k.val → ¬ keep (i,x)

theorem rotateSite_before_first (i : Fin m) (k : Fin n) :
    rotateSite i k (i,k) = leftSite (by have := k.isLt; omega) i := by
  simp only [rotateSite, Prod.fst, if_true, leftSite]
  exact congrArg (fun x : Fin n => (i,x)) (Fin.ext (rotate_eq k k rfl))

theorem rank_trace_slide {i : Fin m} {k : Fin n} {q : Nat}
    {A : Set (ForestSite m n)} (hkpos : 2 ≤ k.val)
    (keep : ForestSite m n → Prop) (hkeep : PrefixErased i k keep)
    (hA : A ∈ forestRank m n q) (hk : Has A (i,k))
    (_hzero : ¬ Has A (leftSite (by have := k.isLt; omega) i))
    (x : ForestSite m n) (hx : keep x) :
    Has (slide i k A) x ↔
      x = leftSite (by have := k.isLt; omega) i ∨ (x ≠ (i,k) ∧ Has A x) := by
  let z := leftSite (n := n) (by have := k.isLt; omega) i
  have hpush (v : ForestSite m n) :
      Has (slide i k A) (rotateSite i k v) ↔ Has A v := by
    change Has (push (rotateSite i k) A) _ ↔ _
    rw [has_push]
    exact ⟨fun ⟨w,hw,he⟩ => rotateSite_inj i k w v he ▸ hw, fun hh => ⟨v,hh,rfl⟩⟩
  change _ ↔ x = z ∨ _
  by_cases hz : x = z
  · subst x
    have hh := (hpush (i,k)).mpr hk
    rw [rotateSite_before_first] at hh
    exact ⟨fun _ => .inl rfl, fun _ => hh⟩
  · by_cases hy : x = (i,k)
    · subst x
      let p : Fin n := ⟨k.val-1, by have := k.isLt; omega⟩
      have hp : p.val < k.val := by dsimp [p]; omega
      have hnext : p.val+1 = k.val := by dsimp [p]; omega
      have hmove : rotateSite i k (i,p) = (i,k) := by
        simp only [rotateSite, Prod.fst, if_true]
        exact congrArg (fun x : Fin n => (i,x)) (Fin.ext ((rotate_lt k p hp).trans hnext))
      have hno : ¬ Has (slide i k A) (i,k) := by
        rw [← hmove,hpush]
        exact not_pred_of_independent (mem_rankList.mp hA).1 hk hnext
      simp [hno, hz]
    · have hfixed : rotateSite i k x = x := by
        rcases x with ⟨a,b⟩
        by_cases ha : a = i
        · subst a
          have hb0 : b.val ≠ 0 := by
            intro hh
            apply hz
            exact Prod.ext rfl (Fin.ext hh)
          have hbk : b.val ≠ k.val := fun hh => hy (Prod.ext rfl (Fin.ext hh))
          have hgt : k.val < b.val := by
            by_cases hlt : b.val < k.val
            · exact False.elim (hkeep b (by omega) hlt hx)
            · omega
          simp [rotateSite,rotate_gt k b hgt]
        · simp [rotateSite,ha]
      have hh := hpush x
      rw [hfixed] at hh
      simpa [hz,hy] using hh

noncomputable def trace (keep : ForestSite m n → Prop) (A : Set (ForestSite m n)) :
    Set (ForestSite m n) := fun x => @ite Bool (keep x) (Classical.propDecidable _) (A x) false

theorem has_trace {keep : ForestSite m n → Prop} {A : Set (ForestSite m n)}
    {x : ForestSite m n} : Has (trace keep A) x ↔ keep x ∧ Has A x := by
  classical
  by_cases hx : keep x <;> simp [trace,Has,hx]

theorem trace_slide {i : Fin m} {k : Fin n} {q : Nat}
    {A : Set (ForestSite m n)} (hkpos : 2 ≤ k.val)
    (keep : ForestSite m n → Prop) (hkeep : PrefixErased i k keep)
    (hleft : keep (leftSite (by have := k.isLt; omega) i))
    (hA : A ∈ forestRank m n q) (hk : Has A (i,k))
    (hzero : ¬ Has A (leftSite (by have := k.isLt; omega) i)) :
    trace keep (slide i k A) = add (del (trace keep A) (i,k)) (leftSite (by have := k.isLt; omega) i) := by
  classical
  apply ext
  intro x
  rw [has_trace,has_add,has_del,has_trace]
  by_cases hx : keep x
  · rw [rank_trace_slide hkpos keep hkeep hA hk hzero x hx]
    simp only [hx,true_and]
  · have hh : x ≠ leftSite (by have := k.isLt; omega) i := fun e => hx (e.symm ▸ hleft)
    simp [hx,hh]

/-- Every completion of the old trace yields a distinct completion of the
shifted trace. Thus allowable left-endpoint shifts never lose weight. -/
theorem slide_completion_weight {i : Fin m} {k : Fin n} {q : Nat}
    {P : Set (ForestSite m n)} (hkpos : 2 ≤ k.val)
    (keep : ForestSite m n → Prop) (hkeep : PrefixErased i k keep)
    (hleft : keep (leftSite (by have := k.isLt; omega) i))
    (hk : Has P (i,k)) (hzero : ¬ Has P (leftSite (by have := k.isLt; omega) i)) :
    Uniform.Erasure.completionWeight (forestRank m n q) (trace keep) P ≤
      Uniform.Erasure.completionWeight (forestRank m n q) (trace keep)
        (add (del P (i,k)) (leftSite (by have := k.isLt; omega) i)) := by
  classical
  unfold Uniform.Erasure.completionWeight
  rw [count_length,count_length]
  let src := select (forestRank m n q) (fun A => trace keep A = P)
  have hn : (src.map (slide i k)).Nodup :=
    nodup_map_on _ (nodup_select (nodup_select (setListing (forestSites m n)).nodup _) _)
      (fun _ _ _ _ e => slide_injective i k e)
  have hs : ∀ B ∈ src.map (slide i k), B ∈
      select (forestRank m n q) (fun A => trace keep A =
        add (del P (i,k)) (leftSite (by have := k.isLt; omega) i)) := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    obtain ⟨hr,he⟩ := mem_select.mp hA
    have hk' : Has A (i,k) := by
      have hh := hk
      rw [← he] at hh
      exact (has_trace.mp hh).2
    have hzero' : ¬ Has A (leftSite (by have := k.isLt; omega) i) := by
      intro hh
      apply hzero
      rw [← he]
      exact has_trace.mpr ⟨hleft,hh⟩
    exact mem_select.mpr ⟨slide_rank hkpos hr hk' hzero', by
      rw [trace_slide hkpos keep hkeep hleft hr hk' hzero',he]⟩
  have hh := Uniform.Erasure.total_le_of_subset hn hs (fun _ => 1)
  rwa [total_one,total_one,List.length_map] at hh

/-- A replacement choice for a source containing y, avoiding the entire
bad-neighbour trace (which itself contains y). -/
def Candidate (A R : Set (ForestSite m n)) (y v : ForestSite m n) : Prop :=
  Available forestEdge (del A y) v ∧ ¬ Has R v

theorem candidate_budget {A R : Set (ForestSite m n)} {y : ForestSite m n} {q : Nat}
    (hy : Has A y) (hq : card (forestSites m n) A = q)
    (hR : card (forestSites m n) R ≤ q) :
    m*n+3 ≤ count (forestSites m n).items (Candidate A R y) + 4*q := by
  classical
  let U := forestSites m n
  have hdeg (x : ForestSite m n) :
      count U.items (fun v => v = x ∨ forestEdge x v) ≤ 3 := by
    exact pathEdge_degree U (fun p : ForestSite m n => (p.1,p.2.val))
      (fun a b e => Prod.ext (congrArg (fun p : Fin m × Nat => p.1) e)
        (Fin.ext (congrArg (fun p : Fin m × Nat => p.2) e))) x
  have h := availability_bound U forestEdge hdeg (del A y)
  have hc : count U.items (Available forestEdge (del A y)) ≤
      count U.items (Candidate A R y) + card U R := by
    unfold card count
    rw [← total_add]
    apply total_mono
    intro v _
    by_cases h₁ : Available forestEdge (del A y) v <;>
      by_cases h₂ : Has R v <;> simp [Candidate,indicator,h₁,h₂]
  have hlen : U.items.length = m*n := by
    simp [U,forestSites,Listing.prod,Listing.fin,length_indices]
  have hcard := card_del U hy
  rw [hlen] at h
  change card U R ≤ q at hR
  change card U A = q at hq
  change m*n+3 ≤ count U.items (Candidate A R y) + 4*q
  omega

noncomputable def replacement (A : Set (ForestSite m n)) (y v : ForestSite m n) :
    Set (ForestSite m n) := add (del A y) v

theorem replacement_rank {A R : Set (ForestSite m n)} {y v : ForestSite m n} {q : Nat}
    (hA : A ∈ forestRank m n q) (hy : Has A y) (hc : Candidate A R y v) :
    replacement A y v ∈ forestRank m n q := by
  have ha := mem_rankList.mp hA
  have hs : ∀ a b : ForestSite m n, forestEdge a b ↔ forestEdge b a :=
    pathEdge_symm _
  have hi : ∀ a : ForestSite m n, ¬ forestEdge a a := pathEdge_irrefl _
  have hed := card_del (forestSites m n) hy
  exact mem_rankList.mpr ⟨independent_add hs hi (independent_del ha.1) hc.1,
    (card_add _ (available_not_mem hc.1)).trans (hed.symm.trans ha.2)⟩

theorem replacement_recovers {A R : Set (ForestSite m n)} {y v : ForestSite m n}
    (hy : Has A y) (hc : Candidate A R y v) :
    add (del (replacement A y v) v) y = A := by
  rw [replacement,del_add (available_not_mem hc.1),add_del hy]

theorem replacement_trace {A R : Set (ForestSite m n)} {y v : ForestSite m n}
    (keep : ForestSite m n → Prop) (hR : Has R y)
    (hc : Candidate A R y v)
    (old : ∀ x, x ≠ y → Has (trace keep A) x → ¬ Has R x) :
    ¬ Has (trace keep (replacement A y v)) y ∧
    (∀ x, x ≠ y → Has (trace keep A) x → Has (trace keep (replacement A y v)) x) ∧
    (∀ x, Has (trace keep (replacement A y v)) x → ¬ Has R x) := by
  have hv : y ≠ v := fun h => hc.2 (h ▸ hR)
  refine ⟨?_,?_,?_⟩
  · intro h
    rcases has_add.mp (has_trace.mp h).2 with he | hd
    · exact hv he
    · exact (has_del.mp hd).1 rfl
  · intro x hx hh
    have hh' := has_trace.mp hh
    exact has_trace.mpr ⟨hh'.1, has_add.mpr (.inr (has_del.mpr ⟨hx,hh'.2⟩))⟩
  · intro x hx
    have hh := has_trace.mp hx
    rcases has_add.mp hh.2 with he | hd
    · exact he.symm ▸ hc.2
    · obtain ⟨hn,ha⟩ := has_del.mp hd
      exact old x hn (has_trace.mpr ⟨hh.1,ha⟩)

theorem trace_card_le (keep : ForestSite m n → Prop) (A : Set (ForestSite m n)) :
    card (forestSites m n) (trace keep A) ≤ card (forestSites m n) A := by
  unfold card count
  apply total_mono
  intro x _
  classical
  by_cases h : Has (trace keep A) x
  · have hh := (has_trace.mp h).2
    simp [indicator,h,hh]
  · simp [indicator,h]

def ReplacementEdge (y : ForestSite m n)
    (bad : Set (ForestSite m n) → Set (ForestSite m n))
    (A B : Set (ForestSite m n)) : Prop :=
  ∃ v, Candidate A (bad A) y v ∧ replacement A y v = B

/-- On equal-path forests, count legal replacements from the sources and
recover each source by deleting one selected vertex of the target. -/
theorem replacement_objects {q : Nat} {y : ForestSite m n}
    (sources : List (Set (ForestSite m n))) (uniq : sources.Nodup)
    (bad : Set (ForestSite m n) → Set (ForestSite m n))
    (hsrc : ∀ A ∈ sources, A ∈ forestRank m n q ∧ Has A y ∧
      card (forestSites m n) (bad A) ≤ q)
    (hq : 0 < q) (budget : 5*q ≤ m*n+3) :
    ∃ targets : List (Set (ForestSite m n)), targets.Nodup ∧
      sources.length ≤ targets.length ∧ ∀ B ∈ targets,
        B ∈ forestRank m n q ∧ ∃ A ∈ sources, ReplacementEdge y bad A B := by
  let targets := select (forestRank m n q) (fun B => ∃ A ∈ sources, ReplacementEdge y bad A B)
  have ht : targets.Nodup := nodup_select (nodup_select (setListing (forestSites m n)).nodup _) _
  refine ⟨targets,ht,?_,fun _ h => mem_select.mp h⟩
  apply Uniform.Capacity.card_le_of_matrix sources targets q hq
    (fun A B => indicator (ReplacementEdge y bad A B))
  · intro A hA
    obtain ⟨hr,hy,hbad⟩ := hsrc A hA
    let opts := select (forestSites m n).items (Candidate A (bad A) y)
    have hperm :
        (opts.map (replacement A y)).Perm (select targets (ReplacementEdge y bad A)) := by
      apply perm_of_mem_iff
      · apply nodup_map_on _ (nodup_select (forestSites m n).nodup _)
        intro v hv w _ e
        exact add_injective (del A y) (available_not_mem (mem_select.mp hv).2.1) e
      · exact nodup_select ht _
      · intro B
        constructor
        · intro h
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
          have hc : Candidate A (bad A) y v := (mem_select.mp hv).2
          have hrel : ReplacementEdge y bad A (replacement A y v) := ⟨v,hc,rfl⟩
          exact mem_select.mpr ⟨mem_select.mpr ⟨replacement_rank hr hy hc,A,hA,hrel⟩,hrel⟩
        · intro h
          obtain ⟨v,hc,he⟩ := (mem_select.mp h).2
          exact List.mem_map.mpr ⟨v,mem_select.mpr ⟨(forestSites m n).full _,hc⟩,he⟩
    have hh := hperm.length_eq
    rw [List.length_map, ← count_length, ← count_length] at hh
    have h := candidate_budget hy (mem_rankList.mp hr).2 hbad
    change q ≤ count targets (ReplacementEdge y bad A)
    omega
  · intro B hB
    let marked := select (forestSites m n).items (Has B)
    let predecessors := marked.map (fun v => add (del B v) y)
    have hsub : ∀ A ∈ select sources (fun A => ReplacementEdge y bad A B), A ∈ predecessors := by
      intro A hA
      obtain ⟨hmem,v,hcand,he⟩ := mem_select.mp hA
      have hh := replacement_recovers (hsrc A hmem).2.1 hcand
      rw [he] at hh
      have hv : Has B v := by
        rw [← he]
        exact has_add.mpr (.inl rfl)
      exact List.mem_map.mpr ⟨v,mem_select.mpr ⟨(forestSites m n).full _,hv⟩,hh⟩
    have hh := length_le_of_subset (nodup_select uniq _) hsub
    have hqB := (mem_rankList.mp (mem_select.mp hB).1).2
    change (select sources (fun A => ReplacementEdge y bad A B)).length ≤
      (marked.map _).length at hh
    rw [List.length_map] at hh
    change _ ≤ (select (forestSites m n).items (Has B)).length at hh
    rw [card,count_length] at hqB
    change count sources (fun A => ReplacementEdge y bad A B) ≤ q
    rw [count_length]
    exact Nat.le_trans hh (Nat.le_of_eq hqB)

/-- Concrete weighted exchange from a side X of a bad-edge component into
traces not containing y. This is condition (3) of the paper. -/
theorem replacement_exchange {q : Nat} {y : ForestSite m n}
    (keep : ForestSite m n → Prop) (X Y : List (Set (ForestSite m n))) (hX : X.Nodup)
    (qpos : 0 < q) (budget : 5*q ≤ m*n+3)
    (neighbour : ∀ P ∈ X, Has P y ∧
      ∃ R ∈ Y, Has R y ∧ card (forestSites m n) R ≤ q ∧
        ∀ x, x ≠ y → Has P x → ¬ Has R x) :
    ∃ J : List (Set (ForestSite m n)), J.Nodup ∧
      total X (Uniform.Erasure.completionWeight (forestRank m n q) (trace keep)) ≤
      total J (Uniform.Erasure.completionWeight (forestRank m n q) (trace keep)) ∧
      ∀ S ∈ J, (¬ Has S y ∧
        ∃ P ∈ X, ∃ R ∈ Y,
          (∀ x, x ≠ y → Has P x → Has S x) ∧ (∀ x, Has S x → ¬ Has R x)) ∧
        0 < Uniform.Erasure.completionWeight (forestRank m n q) (trace keep) S := by
  classical
  let src := select (forestRank m n q) (fun A => trace keep A ∈ X)
  have ex (A : Set (ForestSite m n)) (h : trace keep A ∈ X) :
      ∃ R ∈ Y, Has R y ∧ card (forestSites m n) R ≤ q ∧
        ∀ x, x ≠ y → Has (trace keep A) x → ¬ Has R x := (neighbour _ h).2
  let bad (A : Set (ForestSite m n)) := if h : trace keep A ∈ X then
    Classical.choose (ex A h) else A
  have bad_spec (A : Set (ForestSite m n)) (h : trace keep A ∈ X) :
      bad A ∈ Y ∧ Has (bad A) y ∧ card (forestSites m n) (bad A) ≤ q ∧
        ∀ x, x ≠ y → Has (trace keep A) x → ¬ Has (bad A) x := by
    simpa [bad,h] using Classical.choose_spec (ex A h)
  obtain ⟨targets,hn,hcount,htgt⟩ := replacement_objects src
    (nodup_select (nodup_select (setListing (forestSites m n)).nodup _) _) bad
    (fun A hA => by
      obtain ⟨hr,hp⟩ := mem_select.mp hA
      exact ⟨hr,(has_trace.mp (neighbour _ hp).1).2,(bad_spec A hp).2.2.1⟩)
    qpos budget
  refine Uniform.Erasure.exchange_from_completed_objects (setListing (forestSites m n))
    (forestRank m n q) targets (trace keep) hX hn (fun B hB => (htgt B hB).1)
    hcount _ ?_
  intro B hB
  obtain ⟨_,A,hA,v,hv,rfl⟩ := htgt B hB
  have hp := (mem_select.mp hA).2
  obtain ⟨hb,hy,_,havoid⟩ := bad_spec A hp
  obtain ⟨hno,hh,hd⟩ := replacement_trace keep hy hv havoid
  exact ⟨hno,trace keep A,hp,bad A,hb,hh,hd⟩

theorem positive_trace_card {q : Nat} {keep : ForestSite m n → Prop}
    {R : Set (ForestSite m n)}
    (hw : 0 < Uniform.Erasure.completionWeight (forestRank m n q) (trace keep) R) :
    card (forestSites m n) R ≤ q := by
  rw [Uniform.Erasure.completionWeight,count_length] at hw
  cases h : select (forestRank m n q) (fun A => trace keep A = R) with
  | nil => rw [h] at hw; exact False.elim (Nat.not_lt_zero _ hw)
  | cons A rest =>
    have hm : A ∈ select (forestRank m n q) (fun A => trace keep A = R) := by
      rw [h]; simp
    obtain ⟨hr,he⟩ := mem_select.mp hm
    rw [← he, ← (mem_rankList.mp hr).2]
    exact trace_card_le keep A

theorem trace_erase {keep : ForestSite m n → Prop} (y : ForestSite m n)
    (A : Set (ForestSite m n)) :
    del (trace keep A) y = trace (fun x => keep x ∧ x ≠ y) A := by
  apply ext
  intro x
  rw [has_del,has_trace,has_trace]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨b,a⟩,c⟩, fun ⟨⟨a,b⟩,c⟩ => ⟨b,a,c⟩⟩

open Uniform.Erasure in
/-- Eliminate a retained interior point from the projection and preserve
the attainable weight. All completion weights count genuine forest sets. -/
theorem erase_interior {q : Nat} {i : Fin m} {k : Fin n}
    (hk : 2 ≤ k.val) (qpos : 0 < q) (budget : 5*q ≤ m*n+3)
    (keep : ForestSite m n → Prop) (hkeep : PrefixErased i k keep)
    (hleft : keep (leftSite (by have := k.isLt; omega) i))
    (G : List (Set (ForestSite m n)))
    (hG : Uniform.Erasure.WeightedGood (Uniform.Erasure.Related Has) (fun _ => True)
      (Uniform.Erasure.completionWeight (forestRank m n q) (trace keep)) G) :
    ∃ H, Uniform.Erasure.WeightedGood (Uniform.Erasure.Related Has) (fun _ => True)
      (Uniform.Erasure.completionWeight (forestRank m n q) (trace (fun x => keep x ∧ x ≠ (i,k)))) H ∧
        total G (Uniform.Erasure.completionWeight (forestRank m n q) (trace keep)) ≤
        total H (Uniform.Erasure.completionWeight (forestRank m n q) (trace (fun x => keep x ∧ x ≠ (i,k)))) := by
  classical
  let y : ForestSite m n := (i,k)
  let a := leftSite (n := n) (by have := k.isLt; omega) i
  let U := setListing (forestSites m n)
  let w := completionWeight (forestRank m n q) (trace keep)
  let bad := fun P : Set (ForestSite m n) => indicator (Has P y)
  let eligible := fun P : Set (ForestSite m n) => Has P y ∧ ¬ Has P a
  let move := fun P : Set (ForestSite m n) => add (del P y) a
  let side := fun P : Set (ForestSite m n) => P a
  have hne : y ≠ a := by
    intro he
    have hh := congrArg (fun p : ForestSite m n => p.2.val) he
    change k.val = 0 at hh
    omega
  have hmove (P : Set (ForestSite m n)) (x : ForestSite m n) :
      Has (move P) x ↔ x = a ∨ (x ≠ y ∧ Has P x) := by
    rw [has_add,has_del]
  have hE (P : Set (ForestSite m n)) : eligible P ↔ Has P y ∧ ¬ Has P a := Iff.rfl
  have undo (P : Set (ForestSite m n)) (h : eligible P) : add (del (move P) a) y = P := by
    have ha : ¬ Has (del P y) a := fun e => h.2 (has_del.mp e).2
    change add (del (add (del P y) a) a) y = P
    rw [del_add ha,add_del h.1]
  obtain ⟨F,opt⟩ := weighted_optimum U (Related Has) (fun _ => True) w bad
  have hmax : total G w ≤ total F w := by
    apply Nat.le_of_not_gt
    intro hh
    have he := (opt.2 G hG (Nat.le_of_lt hh)).1
    omega
  have stable : Stable F eligible move := by
    apply optimal_stable y a opt (fun P _ => hE P) (fun P _ _ => hmove P)
    · intro P Q hp hq he
      rw [← undo P hp, ← undo Q hq, he]
    · intro _ _ _
      exact True.intro
    · intro P _ hp
      exact slide_completion_weight hk keep hkeep hleft hp.1 hp.2
    · intro P _ hp
      have hh : ¬ Has (move P) y := by simp [hmove,hne]
      simp [bad,indicator,hh,hp.1]
  have hcolor : ∀ P ∈ F, ∀ R ∈ F,
      ¬ Related Has (del P y) (del R y) → side P ≠ side R := by
    intro P hP R hR hdis he
    have hc := (erasure_conflict_bichromatic y a hne opt.1.2.2
      (fun B _ => hE B) (fun B _ _ => hmove B) (fun _ _ => has_del) stable hP hR hdis).2.2
    have he' : Has P a ↔ Has R a := by
      unfold Has
      change side P = true ↔ side R = true
      rw [he]
    by_cases h : Has R a
    · exact hc.mp (he'.mpr h) h
    · exact h (he'.mp (hc.mpr h))
  have hi : ∀ P ∈ F, ∀ R ∈ F, Related Has (del P y) (del R y) := by
    apply erasure_intersects_of_exchange Has F w (fun _ => True) y (fun P => del P y)
      side (fun _ _ => has_del) hcolor opt
    intro incident s
    let X := select F (fun P => (∃ R ∈ F, ¬ Related Has (del P y) (del R y)) ∧ side P = s)
    have hX : X.Nodup := nodup_select opt.1.1 _
    have hneigh : ∀ P ∈ X, Has P y ∧
        ∃ R ∈ F, Has R y ∧ card (forestSites m n) R ≤ q ∧
          ∀ x, x ≠ y → Has P x → ¬ Has R x := by
      intro P hP
      obtain ⟨hp,⟨R,hr,hd⟩,_⟩ := mem_select.mp hP
      obtain ⟨hy₁,hy₂,_⟩ := erasure_conflict_bichromatic y a hne opt.1.2.2
        (fun B _ => hE B) (fun B _ _ => hmove B) (fun _ _ => has_del) stable hp hr hd
      exact ⟨hy₁,R,hr,hy₂,positive_trace_card (opt.1.2.1 R hr).2,fun x hx hp hr =>
        hd ⟨x,has_del.mpr ⟨hx,hp⟩,has_del.mpr ⟨hx,hr⟩⟩⟩
    have witness (P : Set (ForestSite m n)) (hP : P ∈ X) :
        Has P y ∧ ∃ R ∈ F, Has R y ∧ card (forestSites m n) R ≤ q ∧
          ∀ x, x ≠ y → Has P x → ¬ Has R x := hneigh P hP
    obtain ⟨J,hJ,hW,hgood⟩ := replacement_exchange keep X F hX qpos budget witness
    refine ⟨J,hJ,hW,?_⟩
    intro S hS
    obtain ⟨⟨hn,P,hP,R,hR,hsub,hnull⟩,hwp⟩ := hgood S hS
    have hno : ¬ Related Has S R := fun ⟨v,hv,hrv⟩ => hnull v hv hrv
    have hbadER : ¬ Related Has (del P y) (del R y) := by
      intro hh
      obtain ⟨v,hv,hrv⟩ := hh
      obtain ⟨hna,hpa⟩ := has_del.mp hv
      exact hnull v (hsub v hna hpa) (has_del.mp hrv).2
    exact ⟨True.intro,hwp,hn,P,hP,fun x h => hsub x (has_del.mp h).1 (has_del.mp h).2,
      R,hR,hbadER,hno⟩
  obtain ⟨H,hH,hW⟩ := erasure_preserves_completion_mass U U
    (forestRank m n q) (trace keep) (erase := fun P => del P y) opt.1.1
    (Related Has) hi (fun P hP => (opt.1.2.1 P hP).2)
  have he : (fun P => del (trace keep P) y) = trace (fun x => keep x ∧ x ≠ y) :=
    funext (trace_erase y)
  rw [he] at hH hW
  exact ⟨H,hH,Nat.le_trans hmax hW⟩

open Uniform.Erasure in
/-- Erase the unique neighbour y of leaf a by stable compression.
Unlike interior erasure this needs no density condition. -/
theorem erase_leaf_neighbour {q : Nat} {y a : ForestSite m n}
    (hne : y ≠ a) (edgeOnly : ∀ x, forestEdge x a ↔ x = y)
    (keep : ForestSite m n → Prop) (hleft : keep a)
    (G : List (Set (ForestSite m n)))
    (hG : WeightedGood (Related Has) (fun _ => True)
      (completionWeight (forestRank m n q) (trace keep)) G) :
    ∃ H, WeightedGood (Related Has) (fun _ => True)
      (completionWeight (forestRank m n q) (trace (fun x => keep x ∧ x ≠ y))) H ∧
        total G (completionWeight (forestRank m n q) (trace keep)) ≤
        total H (completionWeight (forestRank m n q) (trace (fun x => keep x ∧ x ≠ y))) := by
  classical
  let U := setListing (forestSites m n)
  let w := completionWeight (forestRank m n q) (trace keep)
  let bad := fun P : Set (ForestSite m n) => indicator (Has P y)
  let eligible := fun P : Set (ForestSite m n) => Has P y ∧ ¬ Has P a
  let move := fun P : Set (ForestSite m n) => replacement P y a
  have hmove (P : Set (ForestSite m n)) (x : ForestSite m n) :
      Has (move P) x ↔ x = a ∨ (x ≠ y ∧ Has P x) := by
    change Has (add (del P y) a) x ↔ _
    rw [has_add,has_del]
  have hE (P : Set (ForestSite m n)) : eligible P ↔ Has P y ∧ ¬ Has P a := Iff.rfl
  have cand : ∀ (P : Set (ForestSite m n)), ¬ Has P a → Candidate P (fun _ => false) y a := by
    intro P hP
    refine ⟨?_,by simp [Has]⟩
    intro x h
    obtain ⟨hxy,hx⟩ := has_del.mp h
    exact ⟨fun he => hP (he ▸ hx), fun he => hxy ((edgeOnly x).mp he)⟩
  have pos_object {P : Set (ForestSite m n)} (hp : 0 < w P) :
      ∃ A ∈ forestRank m n q, trace keep A = P := by
    change 0 < count (forestRank m n q) (fun A => trace keep A = P) at hp
    rw [count_length] at hp
    cases he : select (forestRank m n q) (fun A => trace keep A = P) with
    | nil => rw [he] at hp; exact False.elim (Nat.not_lt_zero _ hp)
    | cons A rest =>
      have hh : A ∈ select (forestRank m n q) (fun A => trace keep A = P) := by rw [he]; simp
      exact ⟨A,mem_select.mp hh⟩
  have hweight (P : Set (ForestSite m n)) (hp : eligible P) : w P ≤ w (move P) := by
    change count (forestRank m n q) (fun A => trace keep A = P) ≤
      count (forestRank m n q) (fun A => trace keep A = move P)
    rw [count_length,count_length]
    let src := select (forestRank m n q) (fun A => trace keep A = P)
    let f := fun A => replacement A y a
    have facts {A : Set (ForestSite m n)} (ha : A ∈ src) :
        Has A y ∧ ¬ Has A a := by
      have hh := (mem_select.mp ha).2
      have hys := hp.1
      rw [← hh] at hys
      exact ⟨(has_trace.mp hys).2,fun e => hp.2 (hh ▸ has_trace.mpr ⟨hleft,e⟩)⟩
    have hn : (src.map f).Nodup := by
      apply nodup_map_on _ (nodup_select (nodup_select U.nodup _) _)
      intro A ha B hb he
      have h₁ := replacement_recovers (facts ha).1 (cand _ (facts ha).2)
      have h₂ := replacement_recovers (facts hb).1 (cand _ (facts hb).2)
      change replacement A y a = replacement B y a at he
      rw [he,h₂] at h₁
      exact h₁.symm
    have hsub : ∀ B ∈ src.map f, B ∈ select (forestRank m n q) (fun A => trace keep A = move P) := by
      intro B hB
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
      obtain ⟨hr,he⟩ := mem_select.mp hA
      obtain ⟨hy,ha⟩ := facts hA
      refine mem_select.mpr ⟨replacement_rank hr hy (cand _ ha),?_⟩
      change trace keep (replacement A y a) = move P
      apply ext
      intro x
      rw [hmove,has_trace,replacement,has_add,has_del,← he,has_trace]
      by_cases hx : x = a
      · subst x; simp [hleft]
      · simp only [hx,false_or]
        exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩, fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩
    have hh := length_le_of_subset hn hsub
    rwa [List.length_map] at hh
  obtain ⟨F,opt⟩ := weighted_optimum U (Related Has) (fun _ => True) w bad
  have hmax : total G w ≤ total F w := by
    apply Nat.le_of_not_gt
    intro hh
    have he := (opt.2 G hG (Nat.le_of_lt hh)).1
    omega
  have stable : Stable F eligible move := by
    apply optimal_stable y a opt (fun P _ => hE P) (fun P _ _ => hmove P)
    · intro P Q hp hq he
      have h₁ := replacement_recovers hp.1 (cand _ hp.2)
      have h₂ := replacement_recovers hq.1 (cand _ hq.2)
      change replacement P y a = replacement Q y a at he
      rw [he,h₂] at h₁
      exact h₁.symm
    · intro _ _ _
      exact True.intro
    · intro P _ hp
      exact hweight P hp
    · intro P _ hp
      have hh : ¬ Has (move P) y := by simp [hmove,hne]
      simp [bad,indicator,hh,hp.1]
  have hi : ∀ P ∈ F, ∀ R ∈ F, Related Has (del P y) (del R y) := by
    intro P hP R hR
    apply Classical.byContradiction
    intro hd
    obtain ⟨hp,hr,he⟩ := erasure_conflict_bichromatic y a hne opt.1.2.2
      (fun B _ => hE B) (fun B _ _ => hmove B) (fun _ _ => has_del) stable hP hR hd
    have excludes {S : Set (ForestSite m n)} (hs : S ∈ F) (hy : Has S y) :
        ¬ Has S a := by
      intro ha
      obtain ⟨A,hA,hproj⟩ := pos_object (opt.1.2.1 S hs).2
      rw [← hproj] at hy ha
      exact (mem_rankList.mp hA).1 y a (has_trace.mp hy).2 (has_trace.mp ha).2
        ((edgeOnly y).mpr rfl)
    exact excludes hP hp (he.mpr (excludes hR hr))
  obtain ⟨H,hH,hW⟩ := erasure_preserves_completion_mass U U
    (forestRank m n q) (trace keep) (erase := fun P => del P y) opt.1.1
    (Related Has) hi (fun P hP => (opt.1.2.1 P hP).2)
  have he : (fun P => del (trace keep P) y) = trace (fun x => keep x ∧ x ≠ y) :=
    funext (trace_erase y)
  rw [he] at hH hW
  exact ⟨H,hH,Nat.le_trans hmax hW⟩

end Uniform.ErasurePath
