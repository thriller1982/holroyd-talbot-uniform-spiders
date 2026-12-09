module

/- SPDX-License-Identifier: MIT -/
public import Uniform.Model
public import Uniform.Capacity

@[expose] public section

namespace Uniform.DepthEight

open PairSeat

abbrev Site (m : Nat) := Fin m × Fin 8

def vertex (x : Site m) : Vertex m 8 := .arm x.1 x.2

def Next (x y : Site m) : Prop := x.1 = y.1 ∧ x.2.val + 1 = y.2.val

theorem next_unique {x y z : Site m} (hy : Next x y) (hz : Next x z) : y = z :=
  Prod.ext (hy.1.symm.trans hz.1) (Fin.ext (hy.2.symm.trans hz.2))

theorem edge_iff_next {x y : Site m} : Edge (vertex x) (vertex y) ↔ Next x y ∨ Next y x := by
  change (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ↔ _
  constructor
  · rintro ⟨h, hxy | hyx⟩
    · exact .inl ⟨h, hxy⟩
    · exact .inr ⟨h.symm, hyx⟩
  · rintro (⟨h, e⟩ | ⟨h, e⟩)
    · exact ⟨h, .inl e⟩
    · exact ⟨h.symm, .inr e⟩

/-- All two-element choices, once each in the order of the input list. -/
def choices : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ choices xs

theorem mem_choices {xs : List α} {x y : α} (h : (x,y) ∈ choices xs) : x ∈ xs ∧ y ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [choices, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      cases e
      exact ⟨.head _, .tail _ hb⟩
    · exact ⟨.tail _ (ih h).1, .tail _ (ih h).2⟩

private theorem append_nodup {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (disj : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    have h := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    refine ⟨?_, ih h.2 (fun p hp => disj p (.tail a hp))⟩
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h.1 hm
    · exact disj a (.head xs) hm

theorem choices_unique {xs : List α} (h : xs.Nodup) : (choices xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hx := List.nodup_cons.mp h
    rw [choices]
    refine append_nodup (nodup_map_on _ hx.2 (fun a _ b _ e => congrArg Prod.snd e)) (ih hx.2) ?_
    intro p hp hq
    obtain ⟨a, _, e⟩ := List.mem_map.mp hp
    subst p
    exact hx.1 (mem_choices hq).1

theorem choices_orientation_unique {xs : List α} (h : xs.Nodup) (x y : α) :
    (x,y) ∈ choices xs → (y,x) ∉ choices xs := by
  induction xs with
  | nil => simp [choices]
  | cons a xs ih =>
    intro hxy hyx
    have ha := List.nodup_cons.mp h
    simp only [choices, List.mem_append] at hxy hyx
    rcases hxy with hxy | hxy <;> rcases hyx with hyx | hyx
    · obtain ⟨b,hb,eb⟩ := List.mem_map.mp hxy
      obtain ⟨c,hc,ec⟩ := List.mem_map.mp hyx
      have hy : a = y := congrArg Prod.fst ec
      have hby : b = y := congrArg Prod.snd eb
      exact ha.1 ((hby.trans hy.symm) ▸ hb)
    · obtain ⟨b,_,eb⟩ := List.mem_map.mp hxy
      have e : a = x := congrArg Prod.fst eb
      exact ha.1 (e.symm ▸ (mem_choices hyx).2)
    · obtain ⟨b,_,eb⟩ := List.mem_map.mp hyx
      have e : a = y := congrArg Prod.fst eb
      exact ha.1 (e.symm ▸ (mem_choices hxy).2)
    · exact ih ha.2 hxy hyx

theorem twice_choices_length (xs : List α) :
    2 * (choices xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [choices, List.length_append, List.length_map, List.length_cons]
    rw [Nat.mul_add, ih]
    cases ht : xs.length with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.add_sub_cancel]
      have h : (k + 1 + 1) * (k + 1) =
          2 * (k + 1) + (k + 1) * k := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      exact h.symm

noncomputable def goodPairs (xs : List (Site m)) : List (Site m × Site m) :=
  select (choices xs) (fun p => ¬ Edge (vertex p.1) (vertex p.2))

noncomputable def badPairs (xs : List (Site m)) : List (Site m × Site m) :=
  select (choices xs) (fun p => Edge (vertex p.1) (vertex p.2))

/-- Charge an adjacent pair to its shallower endpoint. -/
def shallow (p : Site m × Site m) : Site m :=
  if p.1.2.val < p.2.2.val then p.1 else p.2

theorem shallow_next {x y : Site m} (h : Next x y) : shallow (x,y) = x := by
  simp [shallow, show x.2.val < y.2.val by have := h.2; omega]

theorem shallow_next_rev {x y : Site m} (h : Next y x) : shallow (x,y) = y := by
  simp [shallow, show ¬ x.2.val < y.2.val by have := h.2; omega]

theorem badPairs_capacity {xs : List (Site m)} (hn : xs.Nodup) :
    (badPairs xs).length ≤ xs.length := by
  have hh : ∀ p ∈ badPairs xs, ∀ q ∈ badPairs xs, shallow p = shallow q → p = q := by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
    have hp' := mem_select.mp hp
    have hq' := mem_select.mp hq
    rcases edge_iff_next.mp hp'.2 with hxy | hyx <;>
      rcases edge_iff_next.mp hq'.2 with huv | hvu
    · rw [shallow_next hxy, shallow_next huv] at he
      change x = u at he
      subst u
      exact Prod.ext rfl (next_unique hxy huv)
    · rw [shallow_next hxy, shallow_next_rev hvu] at he
      change x = v at he
      subst v
      have hyu : y = u := next_unique hxy hvu
      subst u
      exact False.elim (choices_orientation_unique hn _ _ hp'.1 hq'.1)
    · rw [shallow_next_rev hyx, shallow_next huv] at he
      change y = u at he
      subst u
      have hxv : x = v := next_unique hyx huv
      subst v
      exact False.elim (choices_orientation_unique hn _ _ hp'.1 hq'.1)
    · rw [shallow_next_rev hyx, shallow_next_rev hvu] at he
      change y = v at he
      subst v
      exact Prod.ext (next_unique hyx hvu) rfl
  have hi := length_le_of_subset (nodup_map_on shallow (nodup_select (choices_unique hn) _) hh)
    (ys := xs) (by
      intro q hq
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := List.mem_map.mp hq
      have he := mem_choices (mem_select.mp hp).1
      unfold shallow
      split
      · exact he.1
      · exact he.2)
  simpa [badPairs] using hi

theorem choices_split_length (xs : List (Site m)) :
    (choices xs).length = (goodPairs xs).length + (badPairs xs).length := by
  classical
  unfold goodPairs badPairs
  rw [← count_length, ← count_length]
  unfold count
  rw [← total_add]
  calc
    (choices xs).length = total (choices xs) (fun _ => 1) := (total_one _).symm
    _ = _ := ?_
  apply total_congr_on
  intro p _
  by_cases hp : Edge (vertex p.1) (vertex p.2) <;> simp [indicator, hp]

/-- Concrete nonadjacent pair bound in the induced disjoint path graph.
It has exactly the integral shape used by the depth-eight source row. -/
theorem goodPairs_capacity {xs : List (Site m)} (hn : xs.Nodup) :
    xs.length * (xs.length - 3) ≤ 2 * (goodPairs xs).length := by
  have hb := badPairs_capacity hn
  have hp := twice_choices_length xs
  have hs := choices_split_length xs
  by_cases h : xs.length < 3
  · rw [show xs.length - 3 = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _
  · have hx : xs.length - 1 = (xs.length - 3) + 2 := by omega
    rw [hx, Nat.mul_add, Nat.mul_comm xs.length 2] at hp
    omega

/-- Available depth-eight positions before applying exclusion filters. -/
def sites (m : Nat) (on : Bool) : List (Site m) :=
  match on with
  | false => CountingPair (indices m) (indices 8)
  | true => (CountingPair (indices m) (indices 7)).map (fun p => (p.1, p.2.succ))

theorem sites_length (m : Nat) (on : Bool) :
    (sites m on).length = (if on then 7 else 8) * m := by
  cases on <;> simp [sites, length_countingPair, Nat.mul_comm]

theorem sites_unique (m : Nat) (on : Bool) : (sites m on).Nodup := by
  cases on
  · exact nodup_countingPair (nodup_indices _) (nodup_indices _)
  · apply nodup_map_on _ (nodup_countingPair (nodup_indices _) (nodup_indices _))
    rintro ⟨i,k⟩ _ ⟨j,l⟩ _ h
    have hij : i = j := congrArg Prod.fst h
    have hkl : k = l := Fin.ext (by
      have hh := congrArg (fun p : Site m => p.2.val) h
      change k.val + 1 = l.val + 1 at hh
      omega)
    exact Prod.ext hij hkl

def closedSites (x : Site m) : List (Site m) :=
  x :: ((if h : x.2.val = 0 then [] else [⟨x.1, ⟨x.2.val - 1, by omega⟩⟩]) ++
        (if h : x.2.val + 1 < 8 then [⟨x.1, ⟨x.2.val + 1, h⟩⟩] else []))

theorem closedSites_length (x : Site m) : (closedSites x).length ≤ 3 := by
  unfold closedSites
  simp only [List.length_cons, List.length_append]
  split <;> split <;> simp

theorem mem_closedSites {x y : Site m} (h : x = y ∨ Edge (vertex x) (vertex y)) :
    y ∈ closedSites x := by
  rcases h with rfl | he
  · exact .head _
  · unfold closedSites
    apply List.mem_cons.mpr
    apply Or.inr
    apply List.mem_append.mpr
    rcases edge_iff_next.mp he with hi | hj
    · right
      have hp : x.2.val + 1 < 8 := by rw [hi.2]; exact y.2.isLt
      rw [dif_pos hp]
      exact List.mem_singleton.mpr (Prod.ext hi.1.symm (Fin.ext hi.2.symm))
    · left
      have hp : ¬ x.2.val = 0 := by have := hj.2; omega
      rw [dif_neg hp]
      exact List.mem_singleton.mpr (Prod.ext hj.1 (Fin.ext (by change y.2.val = x.2.val - 1; have := hj.2; omega)))

def blocked (occupied forbidden : List (Site m)) (y : Site m) : List (Site m) :=
  occupied.flatMap closedSites ++ y :: forbidden

theorem blocked_length (occupied forbidden : List (Site m)) (y : Site m) :
    (blocked occupied forbidden y).length ≤ 3 * occupied.length + 1 + forbidden.length := by
  have hh : (occupied.flatMap closedSites).length ≤ 3 * occupied.length := by
    induction occupied with
    | nil => simp
    | cons x xs ih =>
      have := closedSites_length x
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  unfold blocked
  simp only [List.length_cons, List.length_append]
  omega

noncomputable def candidates (on : Bool) (occupied forbidden : List (Site m)) (y : Site m) :
    List (Site m) :=
  select (sites m on) (fun x => x ∉ blocked occupied forbidden y)

theorem candidates_unique (on : Bool) (occupied forbidden : List (Site m)) (y : Site m) :
    (candidates on occupied forbidden y).Nodup :=
  nodup_select (sites_unique m on) _

theorem candidates_lower (on : Bool) (occupied forbidden : List (Site m)) (y : Site m) :
    (if on then 7 else 8) * m ≤
      (candidates on occupied forbidden y).length + 3 * occupied.length + 1 + forbidden.length := by
  classical
  let base := sites m on
  let bad := blocked occupied forbidden y
  have hbad : (select base (fun x => x ∈ bad)).length ≤ bad.length :=
    length_le_of_subset (nodup_select (sites_unique m on) _) (fun _ hx => (mem_select.mp hx).2)
  have he : base.length = (candidates on occupied forbidden y).length +
      (select base (fun x => x ∈ bad)).length := by
    change base.length = (select base (fun x => x ∉ bad)).length +
      (select base (fun x => x ∈ bad)).length
    rw [← count_length, ← count_length]
    unfold count
    rw [← total_add]
    calc
      base.length = total base (fun _ => 1) := (total_one _).symm
      _ = _ := total_congr_on (fun x _ => by by_cases hx : x ∈ bad <;> simp [indicator, hx])
  have hs : base.length = (if on then 7 else 8) * m := sites_length m on
  have hb : bad.length ≤ 3 * occupied.length + 1 + forbidden.length :=
    blocked_length occupied forbidden y
  omega

theorem candidate_avoids {on : Bool} {occupied forbidden : List (Site m)} {x y : Site m}
    (hx : x ∈ candidates on occupied forbidden y) :
    x ≠ y ∧ x ∉ forbidden ∧ ∀ z ∈ occupied, x ≠ z ∧ ¬ Edge (vertex z) (vertex x) := by
  have hn := (mem_select.mp hx).2
  unfold blocked at hn
  refine ⟨fun h => hn (List.mem_append.mpr (.inr (h.symm ▸ List.mem_cons_self y forbidden))), ?_, ?_⟩
  · intro hm
    exact hn (List.mem_append.mpr (.inr (.tail _ hm)))
  · intro z hz
    refine ⟨?_, ?_⟩
    · intro he
      exact hn (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
        ⟨z,hz,mem_closedSites (.inl he.symm)⟩)))
    · intro he
      exact hn (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
        ⟨z,hz,mem_closedSites (.inr he)⟩)))

theorem predecessor_pairs_capacity {α β : Type} {target : List α} {predecessors : List β}
    (hd : predecessors.Nodup) (fingerprint : β → α × α)
    (legal : ∀ a ∈ predecessors, fingerprint a ∈ choices target)
    (recovers : ∀ a ∈ predecessors, ∀ b ∈ predecessors, fingerprint a = fingerprint b → a = b) :
    2 * predecessors.length ≤ target.length * (target.length - 1) := by
  have hh := length_le_of_subset (nodup_map_on fingerprint hd recovers) (ys := choices target)
    (fun p hp => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact legal a ha)
  rw [← twice_choices_length]
  exact Nat.mul_le_mul_left 2 (by simpa using hh)

theorem off_candidate_row {r : Nat} {occupied forbidden : List (Site m)} (y : Site m)
    (hO : occupied.length ≤ r - 1) (hF : forbidden.length ≤ r - 1) (hr : 1 ≤ r) :
    8 * m + 3 ≤ (candidates false occupied forbidden y).length + 4 * r := by
  have hh := candidates_lower false occupied forbidden y
  simp at hh
  omega

theorem on_candidate_row {r : Nat} {occupied forbidden : List (Site m)} (y : Site m)
    (hO : occupied.length ≤ r - 2) (hF : forbidden.length ≤ r - 1) (hr : 2 ≤ r) :
    7 * m + 6 ≤ (candidates true occupied forbidden y).length + 4 * r := by
  have hh := candidates_lower true occupied forbidden y
  simp at hh
  omega

theorem cross_candidate_row {r : Nat} {occupied forbidden : List (Site m)} (y : Site m)
    (hO : occupied.length ≤ r - 2) (hF : forbidden.length ≤ r - 1) (hr : 2 ≤ r) :
    8 * m + 6 ≤ (candidates false occupied forbidden y).length + 4 * r := by
  have hh := candidates_lower false occupied forbidden y
  simp at hh
  omega

/-- Swap the first two positions. Only the second position can be occupied
with the centre present. The same map reverses the rename in a target. -/
def rename (x : Site m) : Site m :=
  if x.2.val = 0 then ⟨x.1, ⟨1, by decide⟩⟩ else
  if x.2.val = 1 then ⟨x.1, ⟨0, by decide⟩⟩ else x

theorem rename_involution (x : Site m) : rename (rename x) = x := by
  by_cases h0 : x.2.val = 0
  · have hx : x = (x.1, (⟨0, by decide⟩ : Fin 8)) :=
      Prod.ext rfl (Fin.ext h0)
    calc
      rename (rename x) = (x.1, (⟨0, by decide⟩ : Fin 8)) := by
        have hi : rename x = (x.1, (⟨1, by decide⟩ : Fin 8)) := by simp [rename, h0]
        rw [hi]
        simp [rename]
      _ = x := hx.symm
  · by_cases h1 : x.2.val = 1
    · have hx : x = (x.1, (⟨1, by decide⟩ : Fin 8)) :=
        Prod.ext rfl (Fin.ext h1)
      calc
        rename (rename x) = (x.1, (⟨1, by decide⟩ : Fin 8)) := by
          have hi : rename x = (x.1, (⟨0, by decide⟩ : Fin 8)) := by simp [rename, h0, h1]
          rw [hi]
          simp [rename]
        _ = x := hx.symm
    · simp [rename, h0, h1]

theorem rename_injective {x z : Site m} (h : rename x = rename z) : x = z := by
  have hh := congrArg rename h
  simpa only [rename_involution] using hh

theorem rename_safe {x z : Site m} (hx : x.2.val ≠ 0) (hz : z.2.val ≠ 0)
    (ind : ¬ Edge (vertex x) (vertex z)) :
    ¬ Edge (vertex (rename x)) (vertex (rename z)) := by
  by_cases h1 : x.2.val = 1 <;> by_cases h2 : z.2.val = 1
  · simp [rename, hx, hz, h1, h2, vertex, Edge]
  · simp only [rename, hx, hz, h1, h2, if_true, if_false, vertex, Edge]
    intro h
    change x.1 = z.1 ∧ (0 + 1 = z.2.val ∨ z.2.val + 1 = 0) at h
    omega
  · simp only [rename, hx, hz, h1, h2, if_true, if_false, vertex, Edge]
    intro h
    change x.1 = z.1 ∧ (x.2.val + 1 = 0 ∨ 0 + 1 = x.2.val) at h
    omega
  · simpa [rename, hx, hz, h1, h2] using ind

/-- Turning a centre-on arm set into a centre-off arm set keeps pairwise
independence and cardinality before new vertices are inserted. -/
theorem rename_preserves {occ : List (Site m)} (hn : occ.Nodup)
    (h0 : ∀ x ∈ occ, x.2.val ≠ 0)
    (hind : ∀ x ∈ occ, ∀ z ∈ occ, ¬ Edge (vertex x) (vertex z)) :
    (occ.map rename).Nodup ∧ (occ.map rename).length = occ.length ∧
      (∀ x ∈ occ.map rename, ∀ z ∈ occ.map rename, ¬ Edge (vertex x) (vertex z)) := by
  refine ⟨nodup_map_on _ hn (fun _ _ _ _ => rename_injective), List.length_map _ _, ?_⟩
  intro x hx z hz
  obtain ⟨x0,hx0,hxe⟩ := List.mem_map.mp hx
  obtain ⟨z0,hz0,hze⟩ := List.mem_map.mp hz
  rw [← hxe, ← hze]
  exact rename_safe (h0 x0 hx0) (h0 z0 hz0) (hind x0 hx0 z0 hz0)

/-- Recovery ignores list order: deleting the two specified choices and
applying the involution recovers exactly the old occupied arm set. -/
theorem recover_cross {occ target : List (Site m)} {x z : Site m}
    (hx : x ∉ occ.map rename) (hz : z ∉ occ.map rename)
    (ht : ∀ v, v ∈ target ↔ v = x ∨ v = z ∨ v ∈ occ.map rename) (u : Site m) :
    u ∈ occ ↔ rename u ∈ target ∧ rename u ≠ x ∧ rename u ≠ z := by
  constructor
  · intro hm
    have hh : rename u ∈ occ.map rename := List.mem_map.mpr ⟨u, hm, rfl⟩
    exact ⟨(ht _).mpr (.inr (.inr hh)), fun e => hx (e ▸ hh), fun e => hz (e ▸ hh)⟩
  · rintro ⟨hm,hx',hz'⟩
    rcases (ht _).mp hm with h | h | h
    · exact False.elim (hx' h)
    · exact False.elim (hz' h)
    · obtain ⟨v,hv,he⟩ := List.mem_map.mp h
      exact rename_injective he ▸ hv

theorem choices_complete {xs : List α} {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (hne : x ≠ y) : (x,y) ∈ choices xs ∨ (y,x) ∈ choices xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mem_cons] at hx hy
    simp only [choices, List.mem_append]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact False.elim (hne rfl)
    · exact .inl (.inl (List.mem_map.mpr ⟨y,hy,rfl⟩))
    · exact .inr (.inl (List.mem_map.mpr ⟨x,hx,rfl⟩))
    · rcases ih hx hy with hl | hr
      · exact .inl (.inr hl)
      · exact .inr (.inr hr)

theorem choices_distinct {xs : List α} {x y : α} (hn : xs.Nodup)
    (h : (x,y) ∈ choices xs) : x ≠ y := by
  intro he
  subst y
  exact choices_orientation_unique hn _ _ h h

/-- Two legal candidate arm vertices can be inserted simultaneously into a
centre-off target. This statement concerns the actual depth-eight edges. -/
theorem insert_good_pair {occupied forbidden : List (Site m)} {x z y : Site m}
    (hn : occupied.Nodup)
    (hi : ∀ a ∈ occupied, ∀ b ∈ occupied, ¬ Edge (vertex a) (vertex b))
    (h : (x,z) ∈ goodPairs (candidates false occupied forbidden y)) :
    (x :: z :: occupied).Nodup ∧
      (∀ a ∈ x :: z :: occupied, ∀ b ∈ x :: z :: occupied, ¬ Edge (vertex a) (vertex b)) := by
  have hp := mem_select.mp h
  have hs := mem_choices hp.1
  have hne := choices_distinct (candidates_unique false occupied forbidden y) hp.1
  have hx := (candidate_avoids hs.1).2.2
  have hz := (candidate_avoids hs.2).2.2
  have hxn : x ∉ occupied := fun hm => (hx x hm).1 rfl
  have hzn : z ∉ occupied := fun hm => (hz z hm).1 rfl
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_cons.mpr ⟨hzn,hn⟩⟩
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact hne he
    · exact hxn hm
  · intro a ha b hb
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact edge_irrefl _
    · exact hp.2
    · exact fun he => (hx b hb).2 (edge_symm.mp he)
    · exact fun he => hp.2 (edge_symm.mp he)
    · exact edge_irrefl _
    · exact fun he => (hz b hb).2 (edge_symm.mp he)
    · exact (hx a ha).2
    · exact (hz a ha).2
    · exact hi a ha b hb

noncomputable def armSet (occ : List (Site m)) (on : Bool) : VertexSet m 8 :=
  ofPredicate (fun v =>
    match v with
    | .centre => on = true
    | .arm i k => (i,k) ∈ occ)

theorem armSet_card {occ : List (Site m)} (hn : occ.Nodup) (on : Bool) :
    card (armSet occ on) = occ.length + (if on then 1 else 0) := by
  classical
  have hp : (select (sites m false) (fun x => x ∈ occ)).Perm occ := by
    refine perm_of_mem_iff (nodup_select (sites_unique _ false) _) hn ?_
    intro x
    rw [mem_select]
    have hx : x ∈ sites m false := mem_countingPair.mpr ⟨mem_indices x.1, mem_indices x.2⟩
    simp [hx]
  have hcount : count (sites m false) (fun x => x ∈ occ) = occ.length := by
    rw [count_length, hp.length_eq]
  have hc : total (indices m) (fun i => count (indices 8) (fun k => Has (armSet occ on) (.arm i k))) =
      occ.length := by
    rw [← hcount]
    unfold count
    simp only [sites, total_countingPair]
    apply total_congr_on
    intro i _
    apply total_congr_on
    intro k _
    apply indicator_congr
    exact ofPredicate_has _ _
  have hcen : Has (armSet occ on) .centre ↔ on = true := ofPredicate_has _ _
  rw [card_arm_split, hc, indicator_congr hcen]
  cases on <;> simp [indicator, Nat.add_comm]

theorem armSet_independent {occ : List (Site m)} {on : Bool}
    (hi : ∀ a ∈ occ, ∀ b ∈ occ, ¬ Edge (vertex a) (vertex b))
    (h0 : on = true → ∀ x ∈ occ, x.2.val ≠ 0) :
    Independent (armSet occ on) := by
  intro u v hu hv
  have hU := (ofPredicate_has _ u).mp hu
  have hV := (ofPredicate_has _ v).mp hv
  cases u with
  | centre =>
    cases v with
    | centre => exact edge_irrefl _
    | arm j k => exact h0 hU (j,k) hV
  | arm i k =>
    cases v with
    | centre => exact h0 hV (i,k) hU
    | arm j l => exact hi (i,k) hU (j,l) hV

/-- All cross-state continuations for one edited centre-on source's
remaining arm set. The result gives actual graph rank, not merely a
candidate count. The caller still provides the forbidden-label list. -/
theorem cross_graph_row {r : Nat} {occ forbidden : List (Site m)} (y : Site m)
    (hr : 2 ≤ r) (hn : occ.Nodup) (hlen : occ.length = r - 2)
    (hF : forbidden.length ≤ r - 1)
    (h0 : ∀ a ∈ occ, a.2.val ≠ 0)
    (hi : ∀ a ∈ occ, ∀ b ∈ occ, ¬ Edge (vertex a) (vertex b)) :
    let rem := occ.map rename
    let cs := candidates false rem forbidden y
    let pairs := goodPairs cs
    8 * m + 6 ≤ cs.length + 4 * r ∧
    cs.length * (cs.length - 3) ≤ 2 * pairs.length ∧
    pairs.Nodup ∧
    (∀ x z, (x,z) ∈ pairs → RankIndependent r (armSet (x :: z :: rem) false)) := by
  dsimp only
  have hmap := rename_preserves hn h0 hi
  have hcs := candidates_unique false (occ.map rename) forbidden y
  refine ⟨cross_candidate_row y (by rw [hmap.2.1,hlen]; exact Nat.le_refl _) hF hr, goodPairs_capacity hcs,
    nodup_select (choices_unique hcs) _, ?_⟩
  intro x z hp
  have hadd := insert_good_pair hmap.1 hmap.2.2 hp
  refine ⟨armSet_independent hadd.2 (by intro h; contradiction), ?_⟩
  rw [armSet_card hadd.1]
  simp [hlen]
  omega

end Uniform.DepthEight

