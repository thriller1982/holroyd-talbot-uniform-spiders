module

/-
SPDX-License-Identifier: MIT
Uniform spider graph, with one common centre and m arms of ell edges.
The arm indices have depth k + 1, so k = 0 is adjacent to the centre.
-/
public import Paired.Enumeration

@[expose] public section

namespace Uniform

open PairSeat

inductive Vertex (m ell : Nat) where
  | centre
  | arm (i : Fin m) (k : Fin ell)
  deriving DecidableEq

variable {m ell : Nat}

def Edge : Vertex m ell → Vertex m ell → Prop
  | .centre, .centre => False
  | .centre, .arm _ k => k.val = 0
  | .arm _ k, .centre => k.val = 0
  | .arm i k, .arm j t => i = j ∧ (k.val + 1 = t.val ∨ t.val + 1 = k.val)

theorem edge_symm {u v : Vertex m ell} : Edge u v ↔ Edge v u := by
  cases u <;> cases v <;> simp [Edge, eq_comm, or_comm]

theorem edge_irrefl (u : Vertex m ell) : ¬ Edge u u := by
  cases u with
  | centre => exact id
  | arm i k => simp [Edge]

def vertices (m ell : Nat) : Listing (Vertex m ell) where
  items := .centre :: (CountingPair (indices m) (indices ell)).map (fun p => .arm p.1 p.2)
  nodup := by
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on _ (nodup_countingPair (nodup_indices _) (nodup_indices _)) ?_⟩
    · simp
    · rintro ⟨i,k⟩ _ ⟨j,t⟩ _ h
      cases h
      rfl
  full := by
    intro v
    cases v with
    | centre => simp
    | arm i k =>
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(i,k),
        mem_countingPair.mpr ⟨mem_indices i, mem_indices k⟩, rfl⟩))

abbrev VertexSet (m ell : Nat) := Vertex m ell → Bool

def Has (A : VertexSet m ell) (v : Vertex m ell) : Prop := A v = true

noncomputable def ofPredicate (p : Vertex m ell → Prop) : VertexSet m ell := by
  classical
  exact fun v => decide (p v)

theorem ofPredicate_has (p : Vertex m ell → Prop) (v : Vertex m ell) :
    Has (ofPredicate p) v ↔ p v := by
  classical
  simp [Has, ofPredicate]

theorem vertexSet_ext {A B : VertexSet m ell} (h : ∀ v, Has A v ↔ Has B v) : A = B := by
  funext v
  have hv := h v
  unfold Has at hv
  cases ha : A v <;> cases hb : B v <;> simp_all

def vertexSets (m ell : Nat) : Listing (VertexSet m ell) :=
  let enc : Bool × (Fin m → Fin ell → Bool) → VertexSet m ell :=
    fun p v => match v with
      | .centre => p.1
      | .arm i k => p.2 i k
  let dec : VertexSet m ell → Bool × (Fin m → Fin ell → Bool) :=
    fun f => (f .centre, fun i k => f (.arm i k))
  (Listing.bool.prod ((Listing.bool.functions ell).functions m)).image enc dec
    (by rintro ⟨_,_⟩; rfl) (by intro f; funext v; cases v <;> rfl)

def Independent (A : VertexSet m ell) : Prop :=
  ∀ ⦃u v⦄, Has A u → Has A v → ¬ Edge u v

def card (A : VertexSet m ell) : Nat := ((vertices m ell).items.filter A).length

def Subset (A B : VertexSet m ell) : Prop := ∀ v, Has A v → Has B v

def MaximalIndependent (A : VertexSet m ell) : Prop :=
  Independent A ∧ ∀ B, Independent B → Subset A B → A = B

def MinimumMaximalSize (m ell q : Nat) : Prop :=
  (∃ A : VertexSet m ell, MaximalIndependent A ∧ card A = q) ∧
  ∀ A : VertexSet m ell, MaximalIndependent A → q ≤ card A

def InRange (m ell r : Nat) : Prop :=
  1 ≤ r ∧ ∀ A : VertexSet m ell, MaximalIndependent A → 2 * r ≤ card A

theorem inRange_iff {q r : Nat} (hq : MinimumMaximalSize m ell q) :
    InRange m ell r ↔ 1 ≤ r ∧ r ≤ q / 2 := by
  constructor
  · intro ⟨hr, h⟩
    obtain ⟨A, hA, hs⟩ := hq.1
    have := h A hA
    omega
  · intro ⟨hr, h⟩
    refine ⟨hr, fun A hA => ?_⟩
    have := hq.2 A hA
    omega

def RankIndependent (r : Nat) (A : VertexSet m ell) : Prop :=
  Independent A ∧ card A = r

def Intersect (A B : VertexSet m ell) : Prop := ∃ v, Has A v ∧ Has B v

def Intersecting (F : VertexSet m ell → Prop) : Prop :=
  ∀ ⦃A B⦄, F A → F B → Intersect A B

noncomputable def rankSets (m ell r : Nat) : Listing {A : VertexSet m ell // RankIndependent r A} :=
  (vertexSets m ell).subtype (RankIndependent r)

def starPredicate (r : Nat) (v : Vertex m ell) (A : VertexSet m ell) : Prop :=
  RankIndependent r A ∧ Has A v

noncomputable def vertexStar (r : Nat) (v : Vertex m ell) :
    Listing {A : VertexSet m ell // starPredicate r v A} :=
  (vertexSets m ell).subtype (starPredicate r v)

noncomputable def familyCard (F : VertexSet m ell → Prop) : Nat :=
  count (vertexSets m ell).items F

theorem vertexStar_card (r : Nat) (v : Vertex m ell) :
    familyCard (starPredicate r v) = (vertexStar r v).items.length := by
  simp [familyCard, vertexStar, Listing.subtype, count_length]

/-- End of an arm, at graph distance ell from the centre. -/
def leaf (i : Fin m) (h : 0 < ell) : Vertex m ell := .arm i ⟨ell - 1, by omega⟩

/-- Degree one; includes the centre exactly when there is one nonempty arm. -/
def IsLeaf (v : Vertex m ell) : Prop :=
  ∃ w, Edge v w ∧ ∀ t, Edge v t → t = w


@[simp] theorem vertex_count (m ell : Nat) :
    (vertices m ell).items.length = 1 + m * ell := by
  simp [vertices, Nat.add_comm]

theorem leaf_isLeaf (i : Fin m) (h : 0 < ell) : IsLeaf (leaf i h) := by
  unfold leaf
  by_cases h1 : ell = 1
  · subst ell
    refine ⟨.centre, rfl, ?_⟩
    intro t ht
    cases t with
    | centre => rfl
    | arm j k =>
      change i = j ∧ (0 + 1 = k.val ∨ k.val + 1 = 0) at ht
      have hk := k.isLt
      omega
  · refine ⟨.arm i ⟨ell - 2, by omega⟩, ⟨rfl, .inr (by change ell - 2 + 1 = ell - 1; omega)⟩, ?_⟩
    intro t ht
    cases t with
    | centre =>
      change ell - 1 = 0 at ht
      omega
    | arm j k =>
      change i = j ∧ ((ell - 1) + 1 = k.val ∨ k.val + 1 = ell - 1) at ht
      obtain ⟨rfl, hk⟩ := ht
      have hlt := k.isLt
      have he : k = (⟨ell - 2, by omega⟩ : Fin ell) := Fin.ext (by change k.val = ell - 2; omega)
      exact congrArg (Vertex.arm i) he

theorem centre_isLeaf_iff (h : 0 < ell) : IsLeaf (.centre : Vertex m ell) ↔ m = 1 := by
  constructor
  · rintro ⟨w, hw, hu⟩
    cases w with
    | centre => cases hw
    | arm i k =>
      have hml := i.isLt
      by_cases hm : m = 1
      · exact hm
      · have hm2 : 1 < m := by omega
        have e0 := hu (.arm ⟨0, by omega⟩ ⟨0,h⟩) rfl
        have e1 := hu (.arm ⟨1, hm2⟩ ⟨0,h⟩) rfl
        cases e1.trans e0.symm
  · rintro rfl
    refine ⟨.arm 0 ⟨0,h⟩, rfl, ?_⟩
    intro t ht
    cases t with
    | centre => cases ht
    | arm i k =>
      change k.val = 0 at ht
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      have hk : k = (⟨0,h⟩ : Fin ell) := Fin.ext ht
      rw [hi, hk]

theorem card_eq_count (A : VertexSet m ell) :
    card A = count (vertices m ell).items (Has A) := by
  classical
  rw [count_length]
  have h : (fun v => decide (Has A v)) = A := by
    funext v
    cases hv : A v <;> simp [Has, hv]
  simp [card, select, h]

theorem card_arm_split (A : VertexSet m ell) :
    card A = indicator (Has A .centre) +
      total (indices m) (fun i => count (indices ell) (fun k => Has A (.arm i k))) := by
  rw [card_eq_count]
  change indicator (Has A .centre) + total
    ((CountingPair (indices m) (indices ell)).map (fun p => Vertex.arm p.1 p.2))
    (fun v => indicator (Has A v)) = _
  rw [total_map, total_countingPair]
  rfl
def Dominating (A : VertexSet m ell) : Prop :=
  ∀ v, Has A v ∨ ∃ u, Has A u ∧ Edge u v

theorem maximalIndependent_iff {A : VertexSet m ell} :
    MaximalIndependent A ↔ Independent A ∧ Dominating A := by
  classical
  constructor
  · rintro ⟨hI, hM⟩
    refine ⟨hI, fun v => ?_⟩
    by_cases hv : Has A v
    · exact .inl hv
    · apply Or.inr
      apply Classical.byContradiction
      intro hno
      let B := ofPredicate (fun x => Has A x ∨ x = v)
      have hB (x) : Has B x ↔ Has A x ∨ x = v := ofPredicate_has _ _
      have hsub : Subset A B := fun x hx => (hB x).mpr (.inl hx)
      have hInd : Independent B := by
        intro u w hu hw he
        rcases (hB u).mp hu with hau | rfl <;> rcases (hB w).mp hw with haw | rfl
        · exact hI hau haw he
        · exact hno ⟨u, hau, he⟩
        · exact hno ⟨w, haw, edge_symm.mp he⟩
        · exact edge_irrefl _ he
      have he := hM B hInd hsub
      have hb := (hB v).mpr (.inr rfl)
      rw [← he] at hb
      exact hv hb
  · rintro ⟨hI, hD⟩
    refine ⟨hI, fun B hB hAB => ?_⟩
    apply vertexSet_ext
    intro v
    refine ⟨hAB v, fun hb => ?_⟩
    rcases hD v with ha | ⟨u, hu, he⟩
    · exact ha
    · exact False.elim (hB (hAB u hu) hb he)

theorem familyCard_star_mono {F : VertexSet m ell → Prop} {r : Nat} {v : Vertex m ell}
    (hF : ∀ A, F A → starPredicate r v A) :
    familyCard F ≤ (vertexStar r v).items.length := by
  classical
  rw [← vertexStar_card]
  apply total_mono
  intro A _
  by_cases h : F A
  · have hs := hF A h
    simp [indicator, h, hs]
  · simp [indicator, h]

end Uniform
