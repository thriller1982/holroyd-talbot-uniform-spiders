module

/- SPDX-License-Identifier: MIT -/
public import Uniform.Model

@[expose] public section

namespace Uniform
open PairSeat

def closePath {n : Nat} (u v : Fin n) : Prop :=
  u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1

def PathDominates {n : Nat} (s : Fin n → Prop) : Prop :=
  ∀ u, ∃ v, s v ∧ closePath u v

def PathIndependent {n : Nat} (s : Fin n → Prop) : Prop :=
  ∀ u v, s u → s v → closePath u v → u = v

def ceilThird (n : Nat) : Nat := (n + 2) / 3

private theorem closePath_count {n : Nat} (v : Fin n) :
    count (indices n) (fun u => closePath u v) ≤ 3 := by
  let xs := select (indices n) (fun u => closePath u v)
  let f (u : Fin n) : Nat := u.val + 1 - v.val
  have hn : (xs.map f).Nodup := by
    refine nodup_map_on f (nodup_select (nodup_indices _) _) ?_
    intro u hu w hw h
    have hu' := (mem_select.mp hu).2
    have hw' := (mem_select.mp hw).2
    unfold closePath at hu' hw'
    apply Fin.ext
    dsimp [f] at h
    omega
  have hm : ∀ a ∈ xs.map f, a ∈ (indices 3).map Fin.val := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have hu' := (mem_select.mp hu).2
    unfold closePath at hu'
    have h : f u < 3 := by dsimp [f]; omega
    exact List.mem_map.mpr ⟨⟨f u, h⟩, mem_indices _, rfl⟩
  have h := length_le_of_subset hn hm
  simpa [count_length, xs] using h

theorem path_domination_lower {n : Nat} {s : Fin n → Prop}
    (hd : PathDominates s) : ceilThird n ≤ count (indices n) s := by
  classical
  let xs := select (indices n) s
  have hl : n ≤ total (indices n) (fun u => count xs (closePath u)) := by
    have hlen : total (indices n) (fun _ => 1) = n := by simp
    calc
      n = total (indices n) (fun _ => 1) := hlen.symm
      _ ≤ _ := by
        apply total_mono
        intro u _
        obtain ⟨v, hv, hc⟩ := hd u
        rw [count_length]
        have hm : v ∈ select xs (closePath u) :=
          mem_select.mpr ⟨mem_select.mpr ⟨mem_indices v, hv⟩, hc⟩
        cases hh : select xs (closePath u) with
        | nil => simp [hh] at hm
        | cons a l => simp
  unfold count at hl
  rw [total_comm] at hl
  have hu : total xs (fun v => count (indices n) (fun u => closePath u v)) ≤ xs.length * 3 := by
    rw [← total_const]
    exact total_mono (fun v _ => closePath_count v)
  rw [count_length]
  change ceilThird n ≤ xs.length
  unfold ceilThird
  change n ≤ total xs (fun v => count (indices n) (fun u => closePath u v)) at hl
  omega

def pathBlockPoint {n : Nat} (q : Fin (ceilThird n)) : Fin n :=
  ⟨min (3*q.val+1) (n-1), by
    have := q.isLt
    unfold ceilThird at this
    have h : 0 < n := by omega
    exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)⟩

def pathBlocks (n : Nat) (u : Fin n) : Prop :=
  ∃ q, pathBlockPoint q = u

private theorem block_separation {n : Nat} {p q : Fin (ceilThird n)}
    (h : p.val < q.val) : (pathBlockPoint p).val + 2 ≤ (pathBlockPoint q).val := by
  have hq := q.isLt
  unfold ceilThird at hq
  change min _ _ + 2 ≤ min _ _
  have hp : min (3*p.val+1) (n-1) ≤ 3*p.val+1 := Nat.min_le_left ..
  apply Nat.le_min.mpr
  omega

theorem pathBlocks_independent (n : Nat) : PathIndependent (pathBlocks n) := by
  rintro u v ⟨p, rfl⟩ ⟨q, rfl⟩ hc
  by_cases he : p.val = q.val
  · rw [Fin.ext he]
  · have hs : p.val < q.val ∨ q.val < p.val := by omega
    unfold closePath at hc
    rcases hs with h | h <;> have := block_separation h <;> omega

theorem pathBlocks_dominates (n : Nat) : PathDominates (pathBlocks n) := by
  intro u
  have hu := u.isLt
  let q : Fin (ceilThird n) := ⟨u.val / 3, by unfold ceilThird; omega⟩
  refine ⟨pathBlockPoint q, ⟨q, rfl⟩, ?_⟩
  change u.val ≤ min (3 * (u.val / 3) + 1) (n - 1) + 1 ∧
    min (3 * (u.val / 3) + 1) (n - 1) ≤ u.val + 1
  constructor
  · by_cases h : 3 * (u.val / 3) + 1 ≤ n - 1
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  · have := Nat.min_le_left (3 * (u.val / 3) + 1) (n - 1)
    omega

theorem pathBlocks_count (n : Nat) : count (indices n) (pathBlocks n) = ceilThird n := by
  rw [count_length]
  let xs := (indices (ceilThird n)).map pathBlockPoint
  have hn : xs.Nodup := by
    refine nodup_map_on _ (nodup_indices _) ?_
    intro p _ q _ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    by_cases he : p.val = q.val
    · exact he
    · have hs : p.val < q.val ∨ q.val < p.val := by omega
      rcases hs with hl | hl <;> have := block_separation hl <;> omega
  have hp := perm_of_mem_iff (nodup_select (nodup_indices n) (pathBlocks n)) hn (by
    intro v
    rw [mem_select, List.mem_map]
    exact ⟨fun ⟨_, q, h⟩ => ⟨q, mem_indices q, h⟩,
      fun ⟨q, _, h⟩ => ⟨mem_indices v, q, h⟩⟩)
  simpa [xs] using hp.length_eq


def pathTail {n : Nat} (s : Fin (n+1) → Prop) (i : Fin n) : Prop :=
  s i.succ

def pathPrefix {n : Nat} (head : Prop) (tail : Fin n → Prop) : Fin (n+1) → Prop :=
  Fin.cases head tail

theorem pathPrefix_head {n : Nat} (head : Prop) (tail : Fin n → Prop) :
    pathPrefix head tail 0 = head := rfl

theorem pathPrefix_tail {n : Nat} (head : Prop) (tail : Fin n → Prop) (i : Fin n) :
    pathPrefix head tail i.succ = tail i := by simp [pathPrefix]

theorem path_count_split {n : Nat} (s : Fin (n+1) → Prop) :
    count (indices (n+1)) s = indicator (s 0) + count (indices n) (pathTail s) := by
  simp [indices, count, pathTail, total_map]

theorem pathPrefix_count {n : Nat} (head : Prop) (s : Fin n → Prop) :
    count (indices (n+1)) (pathPrefix head s) = indicator head + count (indices n) s := by
  rw [path_count_split, pathPrefix_head]
  congr 1

theorem pathTail_independent {n : Nat} {s : Fin (n+1) → Prop} (hi : PathIndependent s) :
    PathIndependent (pathTail s) := by
  intro u v hu hv hc
  apply Fin.ext
  have hh : closePath u.succ v.succ := by
    unfold closePath at *
    simp only [Fin.val_succ]
    omega
  have h := congrArg Fin.val (hi _ _ hu hv hh)
  simp only [Fin.val_succ] at h
  omega

theorem path_forced_lower {n : Nat} {s : Fin (n+1) → Prop}
    (hi : PathIndependent s) (hd : PathDominates s) (h0 : s 0) :
    1 + ceilThird (n-1) ≤ count (indices (n+1)) s := by
  cases n with
  | zero =>
    rw [path_count_split]
    simp [ceilThird, indicator, h0]
  | succ n =>
    have h1 : ¬ s (Fin.succ 0) := by
      intro h1
      have hh : closePath (0 : Fin (n+2)) (Fin.succ 0) := by
        simp [closePath]
      have h := congrArg Fin.val (hi _ _ h0 h1 hh)
      simp at h
    have htail : PathDominates (pathTail (pathTail s)) := by
      intro u
      obtain ⟨v, hv, hc⟩ := hd u.succ.succ
      refine Fin.cases ?_ (fun w hw hc => ?_) v hv hc
      · intro _ h
        have hbad : u.val + 2 ≤ 1 := h.1
        omega
      · refine Fin.cases ?_ (fun w hw hc => ?_) w hw hc
        · intro hw _
          exact (h1 hw).elim
        · refine ⟨w, hw, ?_⟩
          unfold closePath at *
          simp only [Fin.val_succ] at hc
          omega
    rw [path_count_split, path_count_split]
    have h := path_domination_lower htail
    have h1' : ¬ pathTail s 0 := h1
    simp [indicator, h0, h1', Nat.succ_sub_one]
    exact h

def firstBlocks : (n : Nat) → Fin (n+1) → Prop
  | 0 => fun _ => True
  | n+1 => pathPrefix True (pathPrefix False (pathBlocks n))

theorem firstBlocks_first (n : Nat) : firstBlocks n 0 := by
  cases n <;> simp [firstBlocks, pathPrefix_head]

theorem firstBlocks_dom (n : Nat) : PathDominates (firstBlocks n) := by
  cases n with
  | zero =>
    intro i
    exact ⟨i, trivial, by unfold closePath; omega⟩
  | succ n =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨0, firstBlocks_first _, by unfold closePath; omega⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact ⟨0, firstBlocks_first _, by simp [closePath]⟩
      · obtain ⟨k, hk, hc⟩ := pathBlocks_dominates n j
        refine ⟨k.succ.succ, by simpa [firstBlocks, pathPrefix_tail] using hk, ?_⟩
        unfold closePath at *
        simp only [Fin.val_succ]
        omega

theorem firstBlocks_ind (n : Nat) : PathIndependent (firstBlocks n) := by
  cases n with
  | zero =>
    intro u v _ _ _
    apply Fin.ext
    have := u.isLt
    have := v.isLt
    omega
  | succ n =>
    have hbase : ∀ (k : Fin (n+1)), firstBlocks (n+1) k.succ →
        ∃ j : Fin n, k = j.succ ∧ pathBlocks n j := by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · change pathPrefix True (pathPrefix False (pathBlocks n)) (Fin.succ 0) → _
        rw [pathPrefix_tail, pathPrefix_head]
        exact False.elim
      · simp [firstBlocks, pathPrefix_tail]
    intro u v hu hv hc
    revert hu hc
    refine Fin.cases ?_ (fun k hu hc => ?_) u
    · intro _ hc
      revert hv hc
      refine Fin.cases (by intro _ _; rfl) (fun j hv hc => ?_) v
      obtain ⟨v, rfl, _⟩ := hbase j hv
      have hbad : v.val + 2 ≤ 1 := hc.2
      omega
    · obtain ⟨u, rfl, hu⟩ := hbase k hu
      revert hv hc
      refine Fin.cases ?_ (fun j hv hc => ?_) v
      · intro _ hc
        have hbad : u.val + 2 ≤ 1 := hc.1
        omega
      · obtain ⟨v, rfl, hv⟩ := hbase j hv
        have hclose : closePath u v := by
          unfold closePath at *
          simp only [Fin.val_succ] at hc
          omega
        rw [pathBlocks_independent n u v hu hv hclose]

theorem firstBlocks_count (n : Nat) :
    count (indices (n+1)) (firstBlocks n) = 1 + ceilThird (n-1) := by
  cases n with
  | zero => simp [firstBlocks, indices, count, indicator, ceilThird]
  | succ n => simp [firstBlocks, pathPrefix_count, pathBlocks_count, indicator]



def armPredicate {m n : Nat} (A : VertexSet m n) (i : Fin m) (k : Fin n) : Prop :=
  Has A (.arm i k)

private theorem card_split {m n : Nat} (A : VertexSet m n) :
    card A = indicator (Has A .centre) +
      total (indices m) (fun i => count (indices n) (armPredicate A i)) := by
  classical
  have hc : card A = count (vertices m n).items (Has A) := by
    rw [card, count_length]
    congr 1
    unfold select Has
    apply List.filter_congr
    intro v _
    cases h : A v <;> simp [h]
  rw [hc]
  unfold vertices
  simp [count, total_map, total_countingPair, armPredicate]

private theorem arm_independent {m n : Nat} {A : VertexSet m n} (h : Independent A)
    (i : Fin m) : PathIndependent (armPredicate A i) := by
  intro u v hu hv hc
  by_cases he : u.val = v.val
  · exact Fin.ext he
  · unfold closePath at hc
    exact (h hu hv (show Edge (.arm i u) (.arm i v) from ⟨rfl, by omega⟩)).elim

private theorem tail_dom_centre {m n : Nat} {A : VertexSet m (n+1)} (hd : Dominating A)
    (hi : Independent A) (ho : Has A .centre) (i : Fin m) :
    PathDominates (pathTail (armPredicate A i)) := by
  intro u
  rcases hd (.arm i u.succ) with hu | ⟨t, ht, he⟩
  · exact ⟨u, hu, by unfold closePath; omega⟩
  · cases t with
    | centre => simp [Edge] at he
    | arm j k =>
      obtain ⟨h, he⟩ := he
      subst j
      revert ht he
      refine Fin.cases ?_ (fun v he ht => ?_) k
      · intro _ ht
        exact (hi ho ht rfl).elim
      · exact ⟨v, ht, by unfold closePath; simp only [Fin.val_succ] at he; omega⟩

private theorem arm_dom_without_centre {m n : Nat} {A : VertexSet m (n+1)} (hd : Dominating A)
    (ho : ¬ Has A .centre) (i : Fin m) :
    PathDominates (armPredicate A i) := by
  intro u
  rcases hd (.arm i u) with hu | ⟨t, ht, he⟩
  · exact ⟨u, hu, by unfold closePath; omega⟩
  · cases t with
    | centre => exact (ho ht).elim
    | arm j v =>
      obtain ⟨h, he⟩ := he
      subst j
      exact ⟨v, ht, by unfold closePath; omega⟩

private theorem arm_first {m n : Nat} {A : VertexSet m (n+1)} (hd : Dominating A)
    (ho : ¬ Has A .centre) : ∃ i : Fin m, armPredicate A i 0 := by
  rcases hd .centre with h | ⟨t, ht, he⟩
  · exact (ho h).elim
  · cases t with
    | centre => exact (ho ht).elim
    | arm i k =>
      have h : k = 0 := Fin.ext he
      subst k
      exact ⟨i, ht⟩

private theorem forced_overhead (n : Nat) :
    1 + ceilThird (n-1) = ceilThird (n+1) + indicator ((n+1) % 3 = 0) := by
  classical
  unfold ceilThird
  by_cases h : (n+1) % 3 = 0 <;> simp [indicator, h] <;> omega

private theorem with_centre_lower {m n : Nat} {A : VertexSet m (n+1)} (hi : Independent A)
    (hd : Dominating A) (ho : Has A .centre) : 1 + m * ceilThird n ≤ card A := by
  rw [card_split]
  have hl (i : Fin m) : ceilThird n ≤ count (indices (n+1)) (armPredicate A i) := by
    have h0 : ¬ armPredicate A i 0 := fun h => hi ho h rfl
    have h := path_domination_lower (tail_dom_centre hd hi ho i)
    rw [path_count_split]
    simpa [indicator, h0] using h
  have h := total_mono (xs := indices m) (fun i _ => hl i)
  rw [total_const, length_indices] at h
  simp [indicator, ho]
  omega

private theorem without_centre_lower {m n : Nat} {A : VertexSet m (n+1)} (hi : Independent A)
    (hd : Dominating A) (ho : ¬ Has A .centre) :
    m * ceilThird (n+1) + indicator ((n+1) % 3 = 0) ≤ card A := by
  obtain ⟨special, hs⟩ := arm_first hd ho
  have hl (i : Fin m) := path_domination_lower (arm_dom_without_centre hd ho i)
  have he := path_forced_lower (arm_independent hi special) (arm_dom_without_centre hd ho special) hs
  rw [forced_overhead] at he
  let extra := indicator ((n+1) % 3 = 0)
  have ht := total_mono (xs := indices m)
    (f := fun i => ceilThird (n+1) + extra * indicator (i = special))
    (g := fun i => count (indices (n+1)) (armPredicate A i)) (by
      intro i _
      by_cases h : i = special
      · subst i
        simpa [indicator, extra] using he
      · simpa [indicator, h] using hl i)
  rw [total_add, total_const, length_indices] at ht
  simp only [Nat.mul_comm extra _] at ht
  rw [total_scale] at ht
  change m * ceilThird (n+1) + count (indices m) (fun i => i = special) * extra ≤ _ at ht
  rw [count_once (nodup_indices _) (mem_indices special), Nat.one_mul] at ht
  simpa [card_split, indicator, ho, extra] using ht

noncomputable def spiderOfPaths {m n : Nat} (centre : Prop) (s : Fin m → Fin n → Prop) : VertexSet m n :=
  ofPredicate (fun v => match v with | .centre => centre | .arm i k => s i k)

private theorem paths_centre_has {m n : Nat} (o : Prop) (s : Fin m → Fin n → Prop) :
    Has (spiderOfPaths o s) .centre ↔ o := ofPredicate_has _ _

private theorem paths_arm_has {m n : Nat} (o : Prop) (s : Fin m → Fin n → Prop)
    (i : Fin m) (k : Fin n) : Has (spiderOfPaths o s) (.arm i k) ↔ s i k :=
  ofPredicate_has _ _

private theorem paths_independent {m n : Nat} (o : Prop) (s : Fin m → Fin (n+1) → Prop)
    (h0 : o → ∀ i, ¬ s i 0) (hI : ∀ i, PathIndependent (s i)) :
    Independent (spiderOfPaths o s) := by
  intro v w hv hw he
  cases v with
  | centre =>
    cases w with
    | centre => exact he
    | arm i k =>
      have h : k = 0 := Fin.ext he
      subst k
      exact h0 ((paths_centre_has ..).mp hv) i ((paths_arm_has ..).mp hw)
  | arm i k =>
    cases w with
    | centre =>
      have h : k = 0 := Fin.ext he
      subst k
      exact h0 ((paths_centre_has ..).mp hw) i ((paths_arm_has ..).mp hv)
    | arm j t =>
      obtain ⟨he, ht⟩ := he
      subst j
      have h := congrArg Fin.val <| hI i k t ((paths_arm_has ..).mp hv) ((paths_arm_has ..).mp hw)
        (by unfold closePath; omega)
      omega

private theorem paths_card {m n : Nat} (o : Prop) (s : Fin m → Fin n → Prop) :
    card (spiderOfPaths o s) = indicator o +
      total (indices m) (fun i => count (indices n) (s i)) := by
  rw [card_split, indicator_congr (paths_centre_has ..)]
  congr 1
  apply total_congr_on
  intro i _
  exact count_congr (fun k _ => paths_arm_has o s i k)

private theorem excluded_paths_dom {m n : Nat} (s : Fin m → Fin (n+1) → Prop)
    (h0 : ∃ i, s i 0) (hD : ∀ i, PathDominates (s i)) :
    Dominating (spiderOfPaths False s) := by
  intro v
  cases v with
  | centre =>
    obtain ⟨i, hi⟩ := h0
    exact .inr ⟨.arm i 0, (paths_arm_has ..).mpr hi, rfl⟩
  | arm i k =>
    obtain ⟨t, ht, hc⟩ := hD i k
    by_cases h : t.val = k.val
    · have h' : t = k := Fin.ext h
      exact .inl ((paths_arm_has ..).mpr (h' ▸ ht))
    · exact .inr ⟨.arm i t, (paths_arm_has ..).mpr ht, ⟨rfl, by unfold closePath at hc; omega⟩⟩



private theorem chosen_paths_ind (n : Nat) :
    PathIndependent (pathPrefix False (pathBlocks n)) := by
  intro u v hu hv hc
  revert hu hc
  refine Fin.cases (by simp [pathPrefix_head]) (fun a ha hc => ?_) u
  revert hv hc
  refine Fin.cases (by simp [pathPrefix_head]) (fun b hb hc => ?_) v
  have ha' : pathBlocks n a := by simpa [pathPrefix_tail] using ha
  have hb' : pathBlocks n b := by simpa [pathPrefix_tail] using hb
  have hc' : closePath a b := by
    unfold closePath at *
    simp only [Fin.val_succ] at hc
    omega
  rw [pathBlocks_independent n a b ha' hb' hc']

private theorem chosen_paths_dom (m n : Nat) :
    Dominating (spiderOfPaths (m := m) True (fun _ => pathPrefix False (pathBlocks n))) := by
  intro v
  cases v with
  | centre => exact .inl ((paths_centre_has ..).mpr trivial)
  | arm i k =>
    refine Fin.cases (.inr ⟨.centre, (paths_centre_has ..).mpr trivial, rfl⟩) (fun k => ?_) k
    obtain ⟨j, hj, hc⟩ := pathBlocks_dominates n k
    have hh := (paths_arm_has True (fun (_ : Fin m) => pathPrefix False (pathBlocks n))
        i j.succ).mpr (by simpa [pathPrefix_tail] using hj)
    by_cases h : j.val = k.val
    · have h' : j = k := Fin.ext h
      exact .inl (h' ▸ hh)
    · exact .inr ⟨.arm i j.succ, hh, ⟨rfl, by
        unfold closePath at hc
        simp only [Fin.val_succ]
        omega⟩⟩

private theorem with_centre_witness (m n : Nat) :
    ∃ A : VertexSet m (n+1), MaximalIndependent A ∧ card A = 1 + m * ceilThird n := by
  let s (_ : Fin m) := pathPrefix False (pathBlocks n)
  refine ⟨spiderOfPaths True s, maximalIndependent_iff.mpr ⟨
    paths_independent True s (by intro _ _; simp [s, pathPrefix_head]) (fun _ => chosen_paths_ind n),
    chosen_paths_dom m n⟩, ?_⟩
  rw [paths_card]
  simp [s, pathPrefix_count, pathBlocks_count, indicator, total_const]

private theorem without_centre_witness (m n : Nat) (hm : 0 < m) :
    ∃ A : VertexSet m (n+1), MaximalIndependent A ∧
      card A = m * ceilThird (n+1) + indicator ((n+1) % 3 = 0) := by
  let special : Fin m := ⟨0, hm⟩
  let s (i : Fin m) (k : Fin (n+1)) :=
    if i = special then firstBlocks n k else pathBlocks (n+1) k
  have hi : ∀ i, PathIndependent (s i) := by
    intro i
    by_cases h : i = special
    · simpa [s, h] using firstBlocks_ind n
    · simpa [s, h] using pathBlocks_independent (n+1)
  have hd : ∀ i, PathDominates (s i) := by
    intro i
    by_cases h : i = special
    · simpa [s, h] using firstBlocks_dom n
    · simpa [s, h] using pathBlocks_dominates (n+1)
  refine ⟨spiderOfPaths False s, maximalIndependent_iff.mpr ⟨
    paths_independent False s (fun h => h.elim) hi,
    excluded_paths_dom s ⟨special, by simpa [s] using firstBlocks_first n⟩ hd⟩, ?_⟩
  rw [paths_card]
  let extra := indicator ((n+1) % 3 = 0)
  have he : ∀ i, count (indices (n+1)) (s i) =
      ceilThird (n+1) + indicator (i = special) * extra := by
    intro i
    by_cases h : i = special
    · subst i
      simpa [s, firstBlocks_count, indicator, extra] using forced_overhead n
    · simp [s, h, pathBlocks_count, indicator]
  rw [show total (indices m) (fun i => count (indices (n+1)) (s i)) =
       total (indices m) (fun i => ceilThird (n+1) + indicator (i = special) * extra) from
       total_congr_on (fun i _ => he i)]
  rw [total_add, total_const, length_indices, total_scale]
  change indicator False + (m * ceilThird (n+1) +
      count (indices m) (fun i => i = special) * extra) = _
  rw [count_once (nodup_indices _) (mem_indices special)]
  simp [extra, indicator]

noncomputable def minimumRank (m ell : Nat) : Nat :=
  min (1 + m * ceilThird (ell-1)) (m * ceilThird ell + indicator (ell % 3 = 0))

/-- The two alternatives are attained, and every maximal independent set lies
    in one of these alternatives, according as it contains the centre or not. -/
theorem minimumRank_exact {m ell : Nat} (hm : 0 < m) (hl : 0 < ell) :
    MinimumMaximalSize m ell (minimumRank m ell) := by
  cases ell with
  | zero => omega
  | succ n =>
    have hsplit : minimumRank m (n+1) =
        min (1 + m * ceilThird n) (m * ceilThird (n+1) + indicator ((n+1) % 3 = 0)) := rfl
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      by_cases h : 1 + m * ceilThird n ≤ m * ceilThird (n+1) + indicator ((n+1) % 3 = 0)
      · rw [Nat.min_eq_left h]
        exact with_centre_witness m n
      · rw [Nat.min_eq_right (by omega)]
        exact without_centre_witness m n hm
    · intro A hA
      obtain ⟨hi, hd⟩ := maximalIndependent_iff.mp hA
      rw [hsplit]
      by_cases h : Has A .centre
      · exact Nat.le_trans (Nat.min_le_left ..) (with_centre_lower hi hd h)
      · exact Nat.le_trans (Nat.min_le_right ..) (without_centre_lower hi hd h)

theorem minimumRank_length_one (m : Nat) (hm : 0 < m) : minimumRank m 1 = 1 := by
  have : ceilThird 0 = 0 := rfl
  simp [minimumRank, this, ceilThird, indicator, Nat.min_eq_left hm]

theorem rankRange_length_one_empty (hm : 0 < m) (r : Nat) : ¬ InRange m 1 r := by
  have h := minimumRank_exact hm (show 0 < 1 by omega)
  rw [inRange_iff h, minimumRank_length_one m hm]
  omega

theorem minimumRank_triples (m t : Nat) :
    minimumRank m (3*t) = m*t + 1 := by
  have ha : ceilThird (3*t-1) = t := by unfold ceilThird; omega
  have hb : ceilThird (3*t) = t := by unfold ceilThird; omega
  have he : (3*t) % 3 = 0 := by omega
  simp [minimumRank, ha, hb, indicator, he, Nat.add_comm]

theorem minimumRank_triples_one (m t : Nat) (hm : 0 < m) :
    minimumRank m (3*t+1) = m*t + 1 := by
  have ha : ceilThird (3*t+1-1) = t := by unfold ceilThird; omega
  have hb : ceilThird (3*t+1) = t+1 := by unfold ceilThird; omega
  have he : (3*t+1) % 3 ≠ 0 := by omega
  rw [minimumRank, ha, hb, Nat.mul_succ]
  simp [indicator, he]
  rw [Nat.min_eq_left (by omega)]
  omega

theorem minimumRank_triples_two (m t : Nat) :
    minimumRank m (3*t+2) = m*(t+1) := by
  have ha : ceilThird (3*t+2-1) = t+1 := by unfold ceilThird; omega
  have hb : ceilThird (3*t+2) = t+1 := by unfold ceilThird; omega
  have he : (3*t+2) % 3 ≠ 0 := by omega
  rw [minimumRank, ha, hb]
  simp [indicator, he]

/-- Exact, non-strict Holroyd–Talbot rank interval, for the graph model. -/
theorem rankRange_iff_minimumRank {m ell r : Nat} (hm : 0 < m) (hl : 0 < ell) :
    InRange m ell r ↔ 1 ≤ r ∧ r ≤ minimumRank m ell / 2 :=
  inRange_iff (minimumRank_exact hm hl)

/-- The upper endpoint is included for depth five. -/
theorem rankRange_length_five_exact {m r : Nat} (hm : 0 < m) :
    InRange m 5 r ↔ 1 ≤ r ∧ r ≤ m := by
  rw [rankRange_iff_minimumRank hm (by decide), minimumRank_triples_two m 1]
  omega

theorem rankRange_length_five_endpoint {m : Nat} (hm : 0 < m) :
    InRange m 5 m :=
  (rankRange_length_five_exact hm).mpr ⟨hm, Nat.le_refl _⟩

theorem rankRange_length_five_above {m : Nat} (hm : 0 < m) :
    ¬ InRange m 5 (m+1) := by
  rw [rankRange_length_five_exact hm]
  omega

#print axioms minimumRank_exact
#print axioms rankRange_iff_minimumRank

end Uniform

