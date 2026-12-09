module

/- SPDX-License-Identifier: MIT -/
public import Uniform.DepthEight

@[expose] public section

namespace Uniform.DepthEightJoint

open PairSeat
open DepthEight

abbrev GraphSet (m : Nat) := VertexSet m 8

noncomputable def occupied (A : GraphSet m) : List (Site m) :=
  select (sites m false) (fun x => Has A (vertex x))

theorem occupied_nodup (A : GraphSet m) : (occupied A).Nodup :=
  nodup_select (sites_unique _ false) _

theorem mem_occupied {A : GraphSet m} {x : Site m} :
    x ∈ occupied A ↔ Has A (vertex x) := by
  have hm : x ∈ sites m false := mem_countingPair.mpr ⟨mem_indices x.1, mem_indices x.2⟩
  simp [occupied, hm]

theorem source_armSet (A : GraphSet m) : armSet (occupied A) (A .centre) = A := by
  apply vertexSet_ext
  intro v
  cases v with
  | centre => exact ofPredicate_has _ _
  | arm i k => exact (ofPredicate_has _ _).trans mem_occupied

theorem occupied_card (A : GraphSet m) :
    card A = (occupied A).length + (if A .centre then 1 else 0) := by
  calc
    card A = card (armSet (occupied A) (A .centre)) := congrArg card (source_armSet A).symm
    _ = _ := armSet_card (occupied_nodup A) _

noncomputable def rest (y : Site m) (A : GraphSet m) : List (Site m) :=
  select (occupied A) (fun x => x ≠ y)

theorem mem_rest {y x : Site m} {A : GraphSet m} :
    x ∈ rest y A ↔ Has A (vertex x) ∧ x ≠ y := by
  rw [rest, mem_select, mem_occupied]

theorem rest_nodup (y : Site m) (A : GraphSet m) : (rest y A).Nodup :=
  nodup_select (occupied_nodup _) _

theorem rest_length {y : Site m} {A : GraphSet m} (hy : Has A (vertex y)) :
    (rest y A).length + 1 = (occupied A).length := by
  have hp := perm_of_mem_iff
    (List.nodup_cons.mpr ⟨(fun h => (mem_rest.mp h).2 rfl), rest_nodup y A⟩)
    (occupied_nodup A) (by
      intro x
      simp only [List.mem_cons, mem_rest, mem_occupied]
      constructor
      · rintro (rfl | h)
        · exact hy
        · exact h.1
      · intro hh
        by_cases he : x = y
        · exact Or.inl he
        · exact Or.inr ⟨hh,he⟩)
  simpa [Nat.add_comm] using hp.length_eq

theorem rest_independent {y : Site m} {A : GraphSet m} (h : Independent A) :
    ∀ x ∈ rest y A, ∀ z ∈ rest y A, ¬ Edge (vertex x) (vertex z) :=
  fun _ hx _ hz => h (mem_rest.mp hx).1 (mem_rest.mp hz).1

theorem rest_off0 {y : Site m} {A : GraphSet m} (h : Independent A) (hc : Has A .centre) :
    ∀ x ∈ rest y A, x.2.val ≠ 0 :=
  fun _ hx => h hc (mem_rest.mp hx).1

theorem position_of_on_site {x : Site m} (hx : x ∈ sites m true) : x.2.val ≠ 0 := by
  obtain ⟨⟨i,k⟩, _, he⟩ := List.mem_map.mp hx
  have hh := congrArg (fun z : Site m => z.2.val) he
  change k.val + 1 = x.2.val at hh
  omega

noncomputable def sameRow (y : Site m) (forbidden : List (Site m)) (A : GraphSet m) :
    List (Site m) := candidates (A .centre) (rest y A) forbidden y

noncomputable def sameTarget (y : Site m) (A : GraphSet m) (x : Site m) : GraphSet m :=
  armSet (x :: rest y A) (A .centre)

theorem same_target_mem {y : Site m} {A : GraphSet m} {x u : Site m} :
    Has (sameTarget y A x) (vertex u) ↔ u = x ∨ u ∈ rest y A :=
  (ofPredicate_has _ _).trans List.mem_cons

theorem same_target_state (y : Site m) (A : GraphSet m) (x : Site m) :
    sameTarget y A x .centre = A .centre := by
  have h : Has (sameTarget y A x) .centre ↔ Has A .centre := ofPredicate_has _ _
  unfold Has at h
  cases h1 : sameTarget y A x .centre <;> cases h2 : A .centre <;> simp_all

theorem same_row_count {r : Nat} {y : Site m} {A : GraphSet m} {Q : List (Site m)}
    (hr : 2 ≤ r) (hy : Has A (vertex y)) (hA : RankIndependent r A)
    (hQ : Q.length ≤ r - 1) :
    (if A .centre then 7 * m + 6 else 8 * m + 3) ≤ (sameRow y Q A).length + 4 * r := by
  have h := rest_length hy
  have hc := occupied_card A
  rw [hA.2] at hc
  unfold sameRow
  cases hs : A .centre
  · simp [hs] at hc ⊢
    exact off_candidate_row y (by omega) hQ (by omega)
  · simp [hs] at hc ⊢
    exact on_candidate_row y (by omega) hQ hr

theorem same_target_rank {r : Nat} {y : Site m} {A : GraphSet m} {Q : List (Site m)} {x : Site m}
    (hy : Has A (vertex y)) (hA : RankIndependent r A) (hx : x ∈ sameRow y Q A) :
    RankIndependent r (sameTarget y A x) := by
  have hz := (candidate_avoids hx).2.2
  have hn := List.nodup_cons.mpr ⟨(fun h => (hz x h).1 rfl), rest_nodup y A⟩
  constructor
  · apply armSet_independent
    · intro a ha b hb
      have hac := List.mem_cons.mp ha
      have hbc := List.mem_cons.mp hb
      rcases hac with ea | ha' <;> rcases hbc with eb | hb'
      · subst a; subst b; exact edge_irrefl _
      · subst a; exact fun he => (hz b hb').2 (edge_symm.mp he)
      · subst b; exact (hz a ha').2
      · exact rest_independent hA.1 a ha' b hb'
    · intro hOn a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have hm := (mem_select.mp hx).1
        rw [hOn] at hm
        exact position_of_on_site hm
      · exact rest_off0 hA.1 hOn a ha
  · unfold sameTarget
    rw [armSet_card hn, List.length_cons]
    have h := rest_length hy
    have hc := occupied_card A
    rw [hA.2] at hc
    omega

theorem same_fingerprint {y : Site m} {A B : GraphSet m} {Q R : List (Site m)} {x : Site m}
    (hAy : Has A (vertex y)) (hBy : Has B (vertex y))
    (hx : x ∈ sameRow y Q A) (hz : x ∈ sameRow y R B)
    (eq : sameTarget y A x = sameTarget y B x) : A = B := by
  have hh (u : Site m) : u ∈ rest y A ↔ u ∈ rest y B := by
    have hnA := (candidate_avoids hx).2.2
    have hnB := (candidate_avoids hz).2.2
    constructor
    · intro ha
      have ht : Has (sameTarget y A x) (vertex u) := same_target_mem.mpr (Or.inr ha)
      rw [eq] at ht
      rcases same_target_mem.mp ht with e | hb
      · exact False.elim ((hnA u ha).1 e.symm)
      · exact hb
    · intro hb
      have ht : Has (sameTarget y B x) (vertex u) := same_target_mem.mpr (Or.inr hb)
      rw [← eq] at ht
      rcases same_target_mem.mp ht with e | ha
      · exact False.elim ((hnB u hb).1 e.symm)
      · exact ha
  apply vertexSet_ext
  intro v
  cases v with
  | centre =>
    have he := congrArg (fun (S : GraphSet m) => S .centre) eq
    change sameTarget y A x .centre = sameTarget y B x .centre at he
    rw [same_target_state, same_target_state] at he
    unfold Has
    rw [he]
  | arm i k =>
    let u : Site m := (i,k)
    change Has A (vertex u) ↔ Has B (vertex u)
    by_cases h : u = y
    · rw [h]
      exact ⟨fun _ => hBy, fun _ => hAy⟩
    · simpa [mem_rest, h] using hh u

noncomputable def crossCandidates (y : Site m) (Q : List (Site m)) (A : GraphSet m) :
    List (Site m) := candidates false ((rest y A).map rename) Q y

noncomputable def crossRow (y : Site m) (Q : List (Site m)) (A : GraphSet m) :
    List (Site m × Site m) :=
  if A .centre then goodPairs (crossCandidates y Q A) else []

noncomputable def crossTarget (y : Site m) (A : GraphSet m) (p : Site m × Site m) :
    GraphSet m := armSet (p.1 :: p.2 :: (rest y A).map rename) false

theorem cross_target_state (y : Site m) (A : GraphSet m) (p : Site m × Site m) :
    crossTarget y A p .centre = false := by
  have hh : ¬ Has (crossTarget y A p) .centre := fun h =>
    Bool.false_ne_true ((ofPredicate_has _ _).mp h)
  cases h : crossTarget y A p .centre
  · rfl
  · exact False.elim (hh h)

theorem cross_target_mem {y : Site m} {A : GraphSet m} {p : Site m × Site m} {v : Site m} :
    Has (crossTarget y A p) (vertex v) ↔
      v = p.1 ∨ v = p.2 ∨ v ∈ (rest y A).map rename := by
  rw [crossTarget, armSet, ofPredicate_has]
  simp only [vertex, List.mem_cons]

theorem cross_row_nodup (y : Site m) (Q : List (Site m)) (A : GraphSet m) :
    (crossRow y Q A).Nodup := by
  unfold crossRow crossCandidates
  split
  · exact nodup_select (choices_unique (candidates_unique _ _ _ _)) _
  · exact List.nodup_nil

theorem cross_is_on {y : Site m} {Q : List (Site m)} {A : GraphSet m} {p : Site m × Site m}
    (hp : p ∈ crossRow y Q A) : A .centre = true := by
  by_cases h : A .centre = true
  · exact h
  · simp [crossRow, h] at hp

theorem cross_mem_pair {y : Site m} {Q : List (Site m)} {A : GraphSet m} {p : Site m × Site m}
    (hp : p ∈ crossRow y Q A) : p ∈ goodPairs (crossCandidates y Q A) := by
  simpa [crossRow, cross_is_on hp] using hp

theorem cross_graph {r : Nat} {y : Site m} {A : GraphSet m} {Q : List (Site m)}
    (hr : 2 ≤ r) (hy : Has A (vertex y)) (hA : RankIndependent r A)
    (hQ : Q.length ≤ r - 1) (hOn : A .centre = true) :
    8 * m + 6 ≤ (crossCandidates y Q A).length + 4 * r ∧
    (crossCandidates y Q A).length * ((crossCandidates y Q A).length - 3) ≤
      2 * (crossRow y Q A).length ∧
    (∀ p ∈ crossRow y Q A, RankIndependent r (crossTarget y A p)) := by
  have h := rest_length hy
  have hc := occupied_card A
  rw [hA.2, hOn] at hc
  simp at hc
  have hlen : (rest y A).length = r - 2 := by omega
  have hh := cross_graph_row y hr (rest_nodup _ _) hlen hQ (rest_off0 hA.1 hOn)
    (rest_independent hA.1)
  simp only at hh
  refine ⟨hh.1, ?_, ?_⟩
  · simpa [crossRow, hOn, crossCandidates] using hh.2.1
  · rintro ⟨x,z⟩ hp
    exact hh.2.2.2 x z (cross_mem_pair hp)

theorem cross_fingerprint_source {y : Site m} {A B : GraphSet m}
    {Q R : List (Site m)} {p q : Site m × Site m}
    (hAy : Has A (vertex y)) (hBy : Has B (vertex y))
    (hp : p ∈ crossRow y Q A) (hq : q ∈ crossRow y R B)
    (eq : crossTarget y A p = crossTarget y B q)
    (matchPair : p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)) : A = B := by
  have hmp := mem_choices (mem_select.mp (cross_mem_pair hp)).1
  have hmq := mem_choices (mem_select.mp (cross_mem_pair hq)).1
  have exclude {D : GraphSet m} {S : List (Site m)} {z : Site m}
      (hz : z ∈ crossCandidates y S D) : z ∉ (rest y D).map rename :=
    fun hw => ((candidate_avoids hz).2.2 z hw).1 rfl
  have hcom (v : Site m) : Has (crossTarget y A p) (vertex v) ↔
      v = p.1 ∨ v = p.2 ∨ v ∈ (rest y A).map rename := cross_target_mem
  have same (u : Site m) : u ∈ rest y A ↔ u ∈ rest y B := by
    have ha := recover_cross (target := occupied (crossTarget y A p))
      (exclude hmp.1) (exclude hmp.2) (fun v => mem_occupied.trans (hcom v)) u
    have hb := recover_cross (target := occupied (crossTarget y B q))
      (exclude hmq.1) (exclude hmq.2) (fun _ => mem_occupied.trans cross_target_mem) u
    rw [ha,hb,eq]
    rcases matchPair with rfl | ⟨h1,h2⟩
    · rfl
    · rw [h1,h2]
      exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩, fun h => ⟨h.1,h.2.2,h.2.1⟩⟩
  apply vertexSet_ext
  intro v
  cases v with
  | centre =>
    change A .centre = true ↔ B .centre = true
    simp [cross_is_on hp, cross_is_on hq]
  | arm i k =>
    let u : Site m := (i,k)
    change Has A (vertex u) ↔ Has B (vertex u)
    by_cases h : u = y
    · rw [h]
      exact ⟨fun _ => hBy, fun _ => hAy⟩
    · simpa [mem_rest,h] using same u

/-- The incidence matrix keeps count of each witness, even when two
distinct witnesses from one row lead to the same target. -/
noncomputable def incidence {α β γ : Type} (row : α → List γ)
    (target : α → γ → β) (a : α) (b : β) : Nat :=
  count (row a) (fun x => target a x = b)

private theorem row_total {α β γ : Type} {G : List β} (hG : G.Nodup)
    (row : α → List γ) (target : α → γ → β) (a : α)
    (hs : ∀ x ∈ row a, target a x ∈ G) :
    total G (incidence row target a) = (row a).length := by
  have hh := count_split_fibres hG (target a) hs (fun _ => True)
  have he : select G (fun _ => True) = G := by
    classical
    unfold select
    simp
  rw [he] at hh
  unfold incidence
  rw [← hh]
  simp [count, indicator]

noncomputable def column {α β γ : Type} (F : List α) (row : α → List γ)
    (target : α → γ → β) (b : β) : List (α × γ) :=
  F.flatMap (fun a => (select (row a) (fun x => target a x = b)).map (fun x => (a,x)))

theorem mem_column {α β γ : Type} {F : List α} {row : α → List γ} {target : α → γ → β}
    {a : α} {b : β} {x : γ} :
    (a,x) ∈ column F row target b ↔ a ∈ F ∧ x ∈ row a ∧ target a x = b := by
  unfold column
  rw [List.mem_flatMap]
  constructor
  · intro hm
    obtain ⟨a',ha',hh⟩ := hm
    obtain ⟨x',hx',ee⟩ := List.mem_map.mp hh
    cases ee
    exact ⟨ha',mem_select.mp hx'⟩
  · rintro ⟨ha,hx,he⟩
    exact ⟨a,ha,List.mem_map.mpr ⟨x,mem_select.mpr ⟨hx,he⟩,rfl⟩⟩

private theorem column_total {α β γ : Type} (F : List α) (row : α → List γ)
    (target : α → γ → β) (b : β) :
    (column F row target b).length = total F (fun a => incidence row target a b) := by
  induction F with
  | nil => rfl
  | cons a as ih =>
    change (((select (row a) (fun x => target a x = b)).map (fun x => (a,x))) ++
      column as row target b).length = _
    rw [List.length_append, List.length_map, ← count_length, ih]
    rfl

private theorem append_nodup_column {α : Type} {xs ys : List α} (nx : xs.Nodup) (ny : ys.Nodup)
    (separate : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact ny
  | cons a xs ih =>
    have h := List.nodup_cons.mp nx
    apply List.nodup_cons.mpr
    refine ⟨?_, ih h.2 (fun p hp => separate p (.tail a hp))⟩
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h.1 hm
    · exact separate a (.head _) hm

private theorem column_nodup {α β γ : Type} {F : List α} (hF : F.Nodup)
    (row : α → List γ) (target : α → γ → β) (b : β) (hn : ∀ a ∈ F, (row a).Nodup) :
    (column F row target b).Nodup := by
  induction F with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have hh := List.nodup_cons.mp hF
    change (((select (row a) (fun x => target a x = b)).map (fun x => (a,x))) ++
      column as row target b).Nodup
    refine append_nodup_column (nodup_map_on (fun x => (a,x)) (nodup_select (hn a (.head _)) _)
      (fun x _ y _ e => congrArg Prod.snd e)) (ih hh.2 (fun z hz => hn z (.tail _ hz))) ?_
    intro z hz hnz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact hh.1 (mem_column.mp hnz).1

private theorem column_bound {α β γ δ : Type} {F : List α} (hF : F.Nodup)
    (row : α → List γ) (target : α → γ → β) (b : β) (hr : ∀ a ∈ F, (row a).Nodup)
    (D : List δ) (f : α × γ → δ)
    (lands : ∀ c ∈ column F row target b, f c ∈ D)
    (unique : ∀ c ∈ column F row target b, ∀ e ∈ column F row target b, f c = f e → c = e) :
    total F (fun a => incidence row target a b) ≤ D.length := by
  rw [← column_total]
  have h := length_le_of_subset (nodup_map_on f (column_nodup hF row target b hr) unique)
    (ys := D) (fun k hk => by
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
      exact lands c hc)
  simpa using h

noncomputable def branch (on : Bool) (y : Site m) (Q : GraphSet m → List (Site m)) (A : GraphSet m) :
    List (Site m) := if A .centre = on then sameRow y (Q A) A else []

theorem mem_branch {on : Bool} {y : Site m} {Q : GraphSet m → List (Site m)}
    {A : GraphSet m} {x : Site m} :
    x ∈ branch on y Q A ↔ A .centre = on ∧ x ∈ sameRow y (Q A) A := by
  by_cases he : A .centre = on <;> simp [branch,he]

private theorem branch_nodup (on : Bool) (y : Site m) (Q : GraphSet m → List (Site m)) :
    ∀ A : GraphSet m, (branch on y Q A).Nodup := by
  intro A
  unfold branch
  split
  · exact candidates_unique _ _ _ _
  · exact List.nodup_nil

private theorem branch_support_source (on : Bool) (y : Site m)
    (Q : GraphSet m → List (Site m)) {A B : GraphSet m}
    (hne : A .centre ≠ on) :
    incidence (branch on y Q) (sameTarget y) A B = 0 := by
  simp [incidence,branch,hne,count]

private theorem branch_support_target (on : Bool) (y : Site m)
    (Q : GraphSet m → List (Site m)) {A B : GraphSet m}
    (hne : B .centre ≠ on) :
    incidence (branch on y Q) (sameTarget y) A B = 0 := by
  apply count_zero
  intro x hx he
  exact hne ((congrArg (fun (S : GraphSet m) => S .centre) he).symm.trans
    ((same_target_state _ _ _).trans (mem_branch.mp hx).1))

private theorem cross_support_source (y : Site m) (Q : GraphSet m → List (Site m))
    {A B : GraphSet m} (h : A .centre = false) :
    incidence (fun C => crossRow y (Q C) C) (crossTarget y) A B = 0 := by
  simp [incidence,crossRow,h,count]

private theorem cross_support_target (y : Site m) (Q : GraphSet m → List (Site m))
    {A B : GraphSet m} (h : B .centre = true) :
    incidence (fun C => crossRow y (Q C) C) (crossTarget y) A B = 0 := by
  apply count_zero
  intro p _ he
  have hh : crossTarget y A p .centre = B .centre := congrArg (fun (S : GraphSet m) => S .centre) he
  rw [cross_target_state,h] at hh
  contradiction

theorem same_column {y : Site m} {Q : GraphSet m → List (Site m)} {F : List (GraphSet m)}
    (hF : F.Nodup) (hy : ∀ A ∈ F, Has A (vertex y)) (on : Bool) (B : GraphSet m) :
    total F (fun a => incidence (branch on y Q) (sameTarget y) a B) ≤ (occupied B).length := by
  apply column_bound hF (branch on y Q) (sameTarget y) B (fun a _ => branch_nodup on y Q a)
    (occupied B) Prod.snd
  · rintro ⟨A,x⟩ he
    have hh := mem_column.mp he
    exact mem_occupied.mpr (hh.2.2 ▸ same_target_mem.mpr (.inl rfl))
  · rintro ⟨A,x⟩ he ⟨A',x'⟩ he' hf
    change x = x' at hf
    subst x'
    have h := mem_column.mp he
    have h' := mem_column.mp he'
    have ee := same_fingerprint (hy A h.1) (hy A' h'.1) (mem_branch.mp h.2.1).2
      (mem_branch.mp h'.2.1).2 (h.2.2.trans h'.2.2.symm)
    exact Prod.ext ee rfl

noncomputable def orient {α : Type} (D : List α) (p : α × α) : α × α := by
  classical
  exact if p ∈ choices D then p else (p.2,p.1)

theorem orient_legal {α : Type} {D : List α} {p : α × α}
    (h1 : p.1 ∈ D) (h2 : p.2 ∈ D) (hn : p.1 ≠ p.2) : orient D p ∈ choices D := by
  classical
  unfold orient
  split
  · assumption
  · rcases choices_complete h1 h2 hn with h | h
    · contradiction
    · exact h

theorem orient_eq_pair {α : Type} {D : List α} {p q : α × α} (e : orient D p = orient D q) :
    p = q ∨ (p.1 = q.2 ∧ p.2 = q.1) := by
  classical
  unfold orient at e
  split at e <;> split at e
  · exact .inl e
  · exact .inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · exact .inr ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
  · exact .inl (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem cross_column {y : Site m} {Q : GraphSet m → List (Site m)} {F : List (GraphSet m)}
    (hF : F.Nodup) (hy : ∀ A ∈ F, Has A (vertex y)) (B : GraphSet m) :
    2 * total F (fun a => incidence (fun C => crossRow y (Q C) C) (crossTarget y) a B) ≤
      (occupied B).length * ((occupied B).length - 1) := by
  rw [← twice_choices_length]
  apply Nat.mul_le_mul_left 2
  apply column_bound hF (fun C => crossRow y (Q C) C) (crossTarget y) B
    (fun a _ => cross_row_nodup y (Q a) a) (choices (occupied B))
    (fun c => orient (occupied B) c.2)
  · rintro ⟨A,p⟩ he
    have h := mem_column.mp he
    apply orient_legal
    · exact mem_occupied.mpr (h.2.2 ▸ cross_target_mem.mpr (.inl rfl))
    · exact mem_occupied.mpr (h.2.2 ▸ cross_target_mem.mpr (.inr (.inl rfl)))
    · exact choices_distinct (candidates_unique _ _ _ _) (mem_select.mp (cross_mem_pair h.2.1)).1
  · rintro ⟨A,p⟩ he ⟨A',p'⟩ he' hf
    have h := mem_column.mp he
    have h' := mem_column.mp he'
    have eqPairs := orient_eq_pair hf
    have eqS := cross_fingerprint_source (hy A h.1) (hy A' h'.1) h.2.1 h'.2.1
      (h.2.2.trans h'.2.2.symm) eqPairs
    subst A'
    rcases eqPairs with rfl | ⟨h1,h2⟩
    · rfl
    · have hrow := choices_orientation_unique (candidates_unique false ((rest y A).map rename) (Q A) y)
        p.1 p.2 (mem_select.mp (cross_mem_pair h.2.1)).1
      have hh := (mem_select.mp (cross_mem_pair h'.2.1)).1
      have e : p' = (p.2,p.1) := Prod.ext h2.symm h1.symm
      exact False.elim (hrow (e ▸ hh))

/-- Exactly the actual graph targets reached by one of the three allowed
streams. Both kinds of forbidden-site list can differ: the target
state changes which actual site realizes a retained trace label. -/
def Reached (y : Site m) (F : List (GraphSet m))
    (Q P : GraphSet m → List (Site m)) (B : GraphSet m) : Prop :=
  (∃ A ∈ F, ∃ x ∈ sameRow y (Q A) A, sameTarget y A x = B) ∨
  (∃ A ∈ F, ∃ p ∈ crossRow y (P A) A, crossTarget y A p = B)

/-- The three actual incidence streams of depth eight jointly inject by
capacity. Source families consist of rank-r graph independent sets
containing y. No row or column mass bounds are assumed. -/
theorem depth8_joint_card {r : Nat} {y : Site m} {F : List (GraphSet m)}
    (hr : 2 ≤ r) (range : 2 * r ≤ 3 * m) (hF : F.Nodup)
    (source_ok : ∀ A ∈ F, Has A (vertex y) ∧ RankIndependent r A)
    (Q P : GraphSet m → List (Site m))
    (hQ : ∀ A ∈ F, (Q A).length ≤ r - 1)
    (hP : ∀ A ∈ F, (P A).length ≤ r - 1) :
    ∃ G : List (GraphSet m), G.Nodup ∧ F.length ≤ G.length ∧
      ∀ B, B ∈ G ↔ Reached y F Q P B := by
  let G := select (vertexSets m 8).items (Reached y F Q P)
  have hG := nodup_select (vertexSets m 8).nodup (Reached y F Q P)
  have memG (B : GraphSet m) : B ∈ G ↔ Reached y F Q P B :=
    ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(vertexSets m 8).full B,h⟩⟩
  have rankG (B : GraphSet m) (hb : B ∈ G) : RankIndependent r B := by
    rcases (memG B).mp hb with ⟨A,hA,x,hx,rfl⟩ | ⟨A,hA,p,hp,rfl⟩
    · exact same_target_rank (source_ok A hA).1 (source_ok A hA).2 hx
    · exact (cross_graph hr (source_ok A hA).1 (source_ok A hA).2 (hP A hA)
        (cross_is_on hp)).2.2 p hp
  have hb (on : Bool) (a : GraphSet m) (ha : a ∈ F) :
      total G (incidence (branch on y Q) (sameTarget y) a) = (branch on y Q a).length :=
    row_total hG _ _ a (fun x hx => (memG _).mpr (.inl ⟨a,ha,x,(mem_branch.mp hx).2,rfl⟩))
  have hc (a : GraphSet m) (ha : a ∈ F) :
      total G (incidence (fun c => crossRow y (P c) c) (crossTarget y) a) =
        (crossRow y (P a) a).length :=
    row_total hG _ _ a (fun p hp => (memG _).mpr (.inr ⟨a,ha,p,hp,rfl⟩))
  have oc (b : GraphSet m) (hB : b ∈ G) :
      (occupied b).length + (if b .centre then 1 else 0) = r :=
    (occupied_card b).symm.trans (rankG b hB).2
  refine ⟨G, hG, ?_, memG⟩
  apply Capacity.depth8_card_le F G r m hr range (fun a => a .centre) (fun b => b .centre)
    (incidence (branch false y Q) (sameTarget y))
    (incidence (branch true y Q) (sameTarget y))
    (incidence (fun a => crossRow y (P a) a) (crossTarget y))
    (fun a => (crossCandidates y (P a) a).length)
  · intro a _ b _ h
    exact branch_support_source false y Q (fun he => Bool.false_ne_true (he.symm.trans h))
  · intro a _ b _ h
    exact branch_support_target false y Q (fun he => Bool.false_ne_true (he.symm.trans h))
  · intro a _ b _ h
    exact branch_support_source true y Q (fun he => Bool.false_ne_true (h.symm.trans he))
  · intro a _ b _ h
    exact branch_support_target true y Q (fun he => Bool.false_ne_true (h.symm.trans he))
  · intro a _ b _ h
    exact cross_support_source y P h
  · intro a _ b _ h
    exact cross_support_target y P h
  · intro a ha h
    rw [hb false a ha]
    simpa [branch,h] using same_row_count hr (source_ok a ha).1 (source_ok a ha).2 (hQ a ha)
  · intro a ha h
    rw [hb true a ha]
    simpa [branch,h] using same_row_count hr (source_ok a ha).1 (source_ok a ha).2 (hQ a ha)
  · intro a ha h
    exact (cross_graph hr (source_ok a ha).1 (source_ok a ha).2 (hP a ha) h).1
  · intro a ha h
    rw [hc a ha]
    exact (cross_graph hr (source_ok a ha).1 (source_ok a ha).2 (hP a ha) h).2.1
  · intro b hB h
    have hh := same_column (Q := Q) hF (fun a ha => (source_ok a ha).1) false b
    have hlen := oc b hB
    simp [h] at hlen
    exact hlen ▸ hh
  · intro b hB h
    have hh := same_column (Q := Q) hF (fun a ha => (source_ok a ha).1) true b
    have hlen := oc b hB
    simp [h] at hlen
    exact Nat.le_trans hh (by omega)
  · intro b hB h
    have hh := cross_column (Q := P) hF (fun a ha => (source_ok a ha).1) b
    have hlen := oc b hB
    simp [h] at hlen
    simpa [hlen] using hh

theorem same_target_no_y {y x : Site m} {A : GraphSet m} {Q : List (Site m)}
    (hx : x ∈ sameRow y Q A) : ¬ Has (sameTarget y A x) (vertex y) := by
  intro h
  rcases same_target_mem.mp h with e | e
  · exact (candidate_avoids hx).1 e.symm
  · exact (mem_rest.mp e).2 rfl

theorem cross_target_no_y {y : Site m} {p : Site m × Site m} {A : GraphSet m} {P : List (Site m)}
    (hy : 2 ≤ y.2.val) (hp : p ∈ crossRow y P A) :
    ¬ Has (crossTarget y A p) (vertex y) := by
  have hh := cross_mem_pair hp
  have hu := mem_choices (mem_select.mp hh).1
  have hy' : rename y = y := by
    have h0 : y.2.val ≠ 0 := by omega
    have h1 : y.2.val ≠ 1 := by omega
    simp [rename,h0,h1]
  intro hv
  rcases cross_target_mem.mp hv with e | e | e
  · exact (candidate_avoids hu.1).1 e.symm
  · exact (candidate_avoids hu.2).1 e.symm
  · obtain ⟨z,hz,he⟩ := List.mem_map.mp e
    rw [← hy'] at he
    exact (mem_rest.mp hz).2 (rename_injective he)

end Uniform.DepthEightJoint

