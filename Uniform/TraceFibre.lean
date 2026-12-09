module

public import Uniform.Compression

@[expose] public section

namespace Uniform
open PairSeat
open Erasure

variable {m ell : Nat}

/-- All graph objects of the proof, with no restriction on the centre state. -/
noncomputable def rankObjects (m ell r : Nat) : List (VertexSet m ell) :=
  select (vertexSets m ell).items (RankIndependent r)

theorem mem_rankObjects {r : Nat} {A : VertexSet m ell} :
    A ∈ rankObjects m ell r ↔ RankIndependent r A :=
  ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(vertexSets m ell).full A, h⟩⟩

theorem rankObjects_nodup (m ell r : Nat) : (rankObjects m ell r).Nodup :=
  nodup_select (vertexSets m ell).nodup _

/-- Encode the set of actual retained labels in the finite graph universe. -/
noncomputable def trace
    (label : Bool → Vertex m ell → Option (Vertex m ell)) (A : VertexSet m ell) :
    VertexSet m ell := ofPredicate (GraphTrace label A)

theorem trace_has (label : Bool → Vertex m ell → Option (Vertex m ell))
    (A : VertexSet m ell) (v : Vertex m ell) :
    Has (trace label A) v ↔ GraphTrace label A v := ofPredicate_has _ _

noncomputable def traceFamily
    (label : Bool → Vertex m ell → Option (Vertex m ell)) (F : List (VertexSet m ell)) :
    List (VertexSet m ell) :=
  select (vertexSets m ell).items (fun p => ∃ a ∈ F, trace label a = p)

theorem mem_traceFamily {label : Bool → Vertex m ell → Option (Vertex m ell)}
    {F : List (VertexSet m ell)} {p : VertexSet m ell} :
    p ∈ traceFamily label F ↔ ∃ a ∈ F, trace label a = p :=
  ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(vertexSets m ell).full p, h⟩⟩

/-- The actual compressed graph family is controlled by one weighted trace family. -/
theorem lift_to_trace_family (r : Nat)
    (label : Bool → Vertex m ell → Option (Vertex m ell)) (F : List (VertexSet m ell))
    (hn : F.Nodup) (hr : ∀ a ∈ F, RankIndependent r a)
    (hi : ∀ a ∈ F, ∀ b ∈ F, Related (GraphTrace label) a b) :
    WeightedGood Intersect (fun _ => True) (completionWeight (rankObjects m ell r) (trace label))
      (traceFamily label F) ∧
    F.length ≤ total (traceFamily label F) (completionWeight (rankObjects m ell r) (trace label)) := by
  classical
  have hp : (traceFamily label F).Nodup := nodup_select (vertexSets m ell).nodup _
  constructor
  · refine ⟨hp, ?_, ?_⟩
    · intro p h
      obtain ⟨a, ha, hp⟩ := mem_traceFamily.mp h
      refine ⟨trivial, ?_⟩
      have hw : a ∈ select (rankObjects m ell r) (fun b => trace label b = p) :=
        mem_select.mpr ⟨mem_rankObjects.mpr (hr a ha), hp⟩
      unfold completionWeight
      rw [count_length]
      exact List.length_pos_of_mem hw
    · intro p hp q hq
      obtain ⟨a, ha, rfl⟩ := mem_traceFamily.mp hp
      obtain ⟨b, hb, rfl⟩ := mem_traceFamily.mp hq
      obtain ⟨v, hva, hvb⟩ := hi a ha b hb
      exact ⟨v, (trace_has _ _ _).mpr hva, (trace_has _ _ _).mpr hvb⟩
  · rw [← completion_mass (vertexSets m ell) _ _ hp]
    exact length_le_of_subset hn (fun a ha =>
      mem_select.mpr ⟨mem_rankObjects.mpr (hr a ha), mem_traceFamily.mpr ⟨a, ha, rfl⟩⟩)

theorem select_select_same {α : Type} (xs : List α) (p q : α → Prop) :
    select (select xs p) q = select xs (fun x => p x ∧ q x) := by
  classical
  induction xs with
  | nil => simp [select]
  | cons a xs ih =>
    by_cases h : p a <;> by_cases k : q a <;> simp [select_cons, ih, h, k]

/-- Pulling a surviving fixed leaf label back to graph objects counts the actual leaf star. -/
theorem retained_star_pullback (r : Nat) (v : Vertex m ell)
    (label : Bool → Vertex m ell → Option (Vertex m ell))
    (h : ∀ A, RankIndependent r A → (Has (trace label A) v ↔ Has A v)) :
    (select (rankObjects m ell r) (fun A => Has (trace label A) v)).length =
      (vertexStar r v).items.length := by
  rw [rankObjects, select_select_same, ← count_length, ← vertexStar_card]
  apply count_congr
  intro A _
  constructor
  · intro ⟨hA, ht⟩
    exact ⟨hA, (h A hA).mp ht⟩
  · intro ⟨hA, hv⟩
    exact ⟨hA, (h A hA).mpr hv⟩


theorem select_partition_card {α : Type} (xs : List α) (p q : α → Prop) :
    (select xs p).length =
      (select xs (fun x => p x ∧ q x)).length +
      (select xs (fun x => p x ∧ ¬ q x)).length := by
  classical
  induction xs with
  | nil => simp [select]
  | cons a xs ih =>
    by_cases hp : p a <;> by_cases hq : q a <;>
      simp only [select_cons, hp, hq, not_true_eq_false, not_false_eq_true,
        and_true, and_false, false_and, if_true, if_false, List.length_cons] <;> omega

/-- All completions lying over an intersecting trace family, indexed by centre state. -/
noncomputable def traceObjects (r : Nat)
    (label : Bool → Vertex m ell → Option (Vertex m ell)) (F : List (VertexSet m ell))
    (inside : Bool) : List (VertexSet m ell) :=
  select (rankObjects m ell r) (fun A => trace label A ∈ F ∧ A .centre = inside)

/-- Exact split by centre state; neither state is discarded in the projection. -/
theorem trace_mass_split (r : Nat)
    (label : Bool → Vertex m ell → Option (Vertex m ell)) (F : List (VertexSet m ell))
    (hn : F.Nodup) :
    total F (completionWeight (rankObjects m ell r) (trace label)) =
      (traceObjects r label F true).length + (traceObjects r label F false).length := by
  rw [← completion_mass (vertexSets m ell) _ _ hn]
  have h := select_partition_card (rankObjects m ell r) (fun A => trace label A ∈ F)
    (fun A => A .centre = true)
  have he : (fun A : VertexSet m ell => trace label A ∈ F ∧ ¬ A .centre = true) =
      (fun A : VertexSet m ell => trace label A ∈ F ∧ A .centre = false) := by
    funext A
    cases hv : A .centre <;> simp [hv]
  rwa [he] at h

/-- Within either state, a trace intersection comes from a physical graph intersection
    whenever every retained label has a unique preimage in that state. -/
theorem traceObjects_intersect (r : Nat)
    (label : Bool → Vertex m ell → Option (Vertex m ell)) (F : List (VertexSet m ell))
    (inside : Bool)
    (hi : ∀ a ∈ F, ∀ b ∈ F, Intersect a b)
    (unique : ∀ u v x, label inside u = some x → label inside v = some x → u = v)
    {A B : VertexSet m ell} (ha : A ∈ traceObjects r label F inside)
    (hb : B ∈ traceObjects r label F inside) : Intersect A B := by
  obtain ⟨hl, hc⟩ := (mem_select.mp ha).2
  obtain ⟨hl', hc'⟩ := (mem_select.mp hb).2
  obtain ⟨x, hA, hB⟩ := hi _ hl _ hl'
  obtain ⟨u, hu, he⟩ := (trace_has _ _ _).mp hA
  obtain ⟨v, hv, he'⟩ := (trace_has _ _ _).mp hB
  have huv := unique u v x (hc ▸ he) (hc' ▸ he')
  exact ⟨u, hu, huv.symm ▸ hv⟩

end Uniform
