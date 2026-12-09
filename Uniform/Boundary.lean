module

/- SPDX-License-Identifier: MIT -/
public import Uniform.Rank

@[expose] public section

namespace Uniform
open PairSeat

variable {m ell r : Nat}

theorem rankOne_unique {A : VertexSet m ell} (h : card A = 1) {u v : Vertex m ell}
    (hu : Has A u) (hv : Has A v) : u = v := by
  by_cases he : u = v
  · exact he
  · have hd : [u,v].Nodup := by simp [he]
    have hc := length_le_of_subset hd (ys := select (vertices m ell).items (Has A)) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact mem_select.mpr ⟨(vertices m ell).full x, hx.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)⟩)
    rw [← count_length, ← card_eq_count, h] at hc
    simp at hc

theorem rankOne_intersecting_bound {F : VertexSet m ell → Prop}
    (hI : Intersecting F) (hr : ∀ A, F A → RankIndependent 1 A) (v : Vertex m ell) :
    familyCard F ≤ (vertexStar 1 v).items.length := by
  rw [← vertexStar_card]
  let S := ofPredicate (· = v)
  have hS (u : Vertex m ell) : Has S u ↔ u = v := ofPredicate_has _ _
  have hs : starPredicate 1 v S := by
    refine ⟨⟨?_, ?_⟩, (hS v).mpr rfl⟩
    · intro u w hu hw
      rw [(hS u).mp hu, (hS w).mp hw]
      exact edge_irrefl _
    · rw [card_eq_count, count_congr (fun u _ => hS u)]
      exact count_once (vertices m ell).nodup ((vertices m ell).full v)
  have hpositive : 1 ≤ familyCard (starPredicate 1 v) := by
    have hcnt := count_once (vertexSets m ell).nodup ((vertexSets m ell).full S)
    calc
      1 = count (vertexSets m ell).items (· = S) := hcnt.symm
      _ ≤ _ := by
        apply total_mono
        intro A _
        by_cases h : A = S
        · subst A
          simp [indicator, hs]
        · simp [indicator, h]
  by_cases hF : ∃ A, F A
  · obtain ⟨A, ha⟩ := hF
    obtain ⟨u, hu, _⟩ := hI ha ha
    have huB : ∀ B, F B → Has B u := by
      intro B hb
      obtain ⟨w, hwA, hwB⟩ := hI ha hb
      have h := rankOne_unique (hr A ha).2 hwA hu
      exact h ▸ hwB
    have he : ∀ B, F B → B = A := by
      intro B hb
      apply vertexSet_ext
      intro w
      exact ⟨fun h => (rankOne_unique (hr B hb).2 h (huB B hb)).symm ▸ hu,
        fun h => (rankOne_unique (hr A ha).2 h hu).symm ▸ huB B hb⟩
    have hbound : familyCard F ≤ 1 := by
      rw [familyCard, ← count_once (vertexSets m ell).nodup ((vertexSets m ell).full A)]
      apply total_mono
      intro B _
      by_cases h : F B
      · have hb := he B h
        simp only [indicator, if_pos h, if_pos hb]
        exact Nat.le_refl _
      · simp [indicator, h]
    omega
  · have hz : familyCard F = 0 := count_zero (fun A _ h => hF ⟨A,h⟩)
    simp [hz]

theorem lengthOne_star_bound (hm : 0 < m) (hr : InRange m 1 r)
    (F : VertexSet m 1 → Prop) (v : Vertex m 1) :
    familyCard F ≤ (vertexStar r v).items.length :=
  (rankRange_length_one_empty hm r hr).elim

structure SpiderAutomorphism (m ell : Nat) extends Bijection (Vertex m ell) where
  edge_iff : ∀ u v, Edge (f u) (f v) ↔ Edge u v

def SpiderAutomorphism.pullback (R : SpiderAutomorphism m ell) (A : VertexSet m ell) :
    VertexSet m ell := fun u => A (R.f u)

theorem SpiderAutomorphism.pullback_card (R : SpiderAutomorphism m ell) (A : VertexSet m ell) :
    card (R.pullback A) = card A := by
  simp only [card_eq_count]
  exact (vertices m ell).count_image R.f R.inv R.left R.right (Has A)

theorem SpiderAutomorphism.pullback_independent (R : SpiderAutomorphism m ell) (A : VertexSet m ell) :
    Independent (R.pullback A) ↔ Independent A := by
  constructor
  · intro h u v hu hv he
    have hu' : Has (R.pullback A) (R.inv u) := by
      change Has A (R.f (R.inv u))
      simpa only [R.right]
    have hv' : Has (R.pullback A) (R.inv v) := by
      change Has A (R.f (R.inv v))
      simpa only [R.right]
    apply h hu' hv'
    apply (R.edge_iff ..).mp
    simpa only [R.right] using he
  · intro h u v hu hv he
    exact h (show Has A (R.f u) from hu) (show Has A (R.f v) from hv)
      ((R.edge_iff ..).mpr he)

theorem SpiderAutomorphism.star_congr (R : SpiderAutomorphism m ell) (v : Vertex m ell) (r : Nat) :
    (vertexStar r v).items.length = (vertexStar r (R.f v)).items.length := by
  rw [← vertexStar_card, ← vertexStar_card]
  let G (A : VertexSet m ell) : VertexSet m ell := fun u => A (R.inv u)
  have hl (A : VertexSet m ell) : G (R.pullback A) = A := by
    funext u
    simp [G, SpiderAutomorphism.pullback, R.right]
  have hr (A : VertexSet m ell) : R.pullback (G A) = A := by
    funext u
    simp [G, SpiderAutomorphism.pullback, R.left]
  unfold familyCard
  rw [← (vertexSets m ell).count_image R.pullback G hl hr (starPredicate r v)]
  apply count_congr
  intro A _
  unfold starPredicate RankIndependent
  rw [R.pullback_card, R.pullback_independent]
  rfl

private def linearPos {ell : Nat} : Vertex 1 ell → Fin (ell+1)
  | .centre => 0
  | .arm _ k => k.succ

private def linearVertex {ell : Nat} (k : Fin (ell+1)) : Vertex 1 ell :=
  Fin.cases .centre (Vertex.arm 0) k

private theorem linearPos_vertex {ell : Nat} (k : Fin (ell+1)) :
    linearPos (linearVertex k) = k := by
  refine Fin.cases rfl (fun i => ?_) k
  simp [linearVertex, linearPos]

private theorem linearVertex_pos {ell : Nat} (v : Vertex 1 ell) :
    linearVertex (linearPos v) = v := by
  cases v with
  | centre => rfl
  | arm i k =>
    have hi : i = 0 := by
      have := i.isLt
      apply Fin.ext
      change i.val = 0
      omega
    subst i
    simp [linearPos, linearVertex]

private theorem linearPos_edge {ell : Nat} (u v : Vertex 1 ell) :
    Edge u v ↔ (linearPos u).val + 1 = (linearPos v).val ∨
      (linearPos v).val + 1 = (linearPos u).val := by
  cases u <;> cases v <;> simp only [Edge, linearPos, Fin.val_zero, Fin.val_succ]
  · decide
  · omega
  · omega
  · rename_i i k j t
    have hi := i.isLt
    have hj := j.isLt
    have he : i = j := Fin.ext (by omega)
    simp only [he, true_and]
    omega

private def mirror (k : Fin (ell+1)) : Fin (ell+1) := ⟨ell-k.val, by omega⟩

private theorem mirror_involutive (k : Fin (ell+1)) : mirror (mirror k) = k := by
  apply Fin.ext
  have := k.isLt
  change ell - (ell - k.val) = k.val
  omega

def singleArmReversal (ell : Nat) : SpiderAutomorphism 1 ell where
  f v := linearVertex (mirror (linearPos v))
  inv v := linearVertex (mirror (linearPos v))
  left v := by dsimp; rw [linearPos_vertex, mirror_involutive, linearVertex_pos]
  right v := by dsimp; rw [linearPos_vertex, mirror_involutive, linearVertex_pos]
  edge_iff u v := by
    rw [linearPos_edge, linearPos_edge u v, linearPos_vertex, linearPos_vertex]
    change ell - (linearPos u).val + 1 = ell - (linearPos v).val ∨
        ell - (linearPos v).val + 1 = ell - (linearPos u).val ↔ _
    have hu := (linearPos u).isLt
    have hv := (linearPos v).isLt
    omega

theorem centre_star_eq_end {ell : Nat} (h : 0 < ell) (r : Nat) :
    (vertexStar r (.centre : Vertex 1 ell)).items.length =
      (vertexStar r (leaf (0 : Fin 1) h)).items.length := by
  have hflip : (singleArmReversal ell).f (.centre : Vertex 1 ell) = leaf 0 h := by
    change linearVertex (mirror (linearPos .centre)) = leaf 0 h
    rw [← linearVertex_pos (leaf 0 h)]
    congr 1
    apply Fin.ext
    change ell - 0 = (ell - 1) + 1
    omega
  rw [← hflip]
  exact (singleArmReversal ell).star_congr .centre r

def mapArms (e : Bijection (Fin m)) (ell : Nat) : SpiderAutomorphism m ell where
  f v := match v with | .centre => .centre | .arm i k => .arm (e.f i) k
  inv v := match v with | .centre => .centre | .arm i k => .arm (e.inv i) k
  left v := by cases v with | centre => rfl | arm i k => exact congrArg (Vertex.arm · k) (e.left i)
  right v := by cases v with | centre => rfl | arm i k => exact congrArg (Vertex.arm · k) (e.right i)
  edge_iff u v := by
    cases u <;> cases v <;> try rfl
    rename_i i k j l
    change (e.f i = e.f j ∧ _) ↔ (i = j ∧ _)
    exact ⟨fun ⟨h,h'⟩ => ⟨e.finj h,h'⟩, fun ⟨h,h'⟩ => ⟨congrArg e.f h,h'⟩⟩

theorem end_star_eq_end {ell : Nat} (h : 0 < ell) (i j : Fin m) (r : Nat) :
    (vertexStar r (leaf i h)).items.length = (vertexStar r (leaf j h)).items.length := by
  let e := Bijection.swap i j
  have hswap : e.f i = j := by simp [e, Bijection.swap]
  have hflip : (mapArms e ell).f (leaf i h) = leaf j h := by
    unfold leaf
    change Vertex.arm (e.f i) _ = Vertex.arm j _
    rw [hswap]
  rw [← hflip]
  exact (mapArms e ell).star_congr (leaf i h) r

theorem leaf_arm_is_end {i : Fin m} {k : Fin ell} (h : 0 < ell)
    (hl : IsLeaf (.arm i k)) : (Vertex.arm i k) = leaf i h := by
  have hlt : k.val < ell := k.isLt
  by_cases hk : k.val = ell-1
  · exact congrArg (Vertex.arm i) (Fin.ext hk)
  · obtain ⟨w, _, hu⟩ := hl
    have hs : k.val + 1 < ell := by omega
    let j : Fin ell := ⟨k.val+1, hs⟩
    have hnext : Edge (.arm i k) (.arm i j) := ⟨rfl, .inl rfl⟩
    by_cases hz : k.val = 0
    · have hprev : Edge (.arm i k) .centre := hz
      have he := (hu _ hnext).trans (hu _ hprev).symm
      cases he
    · let q : Fin ell := ⟨k.val-1, by omega⟩
      have hprev : Edge (.arm i k) (.arm i q) := ⟨rfl, .inr (by change k.val-1+1=k.val; omega)⟩
      have he := (hu _ hnext).trans (hu _ hprev).symm
      let slot : Vertex m ell → Nat
        | .centre => 0
        | .arm _ p => p.val
      have hbad : j.val = q.val := congrArg slot he
      dsimp [j,q] at hbad
      omega

theorem every_leaf_star_eq_end {v : Vertex m ell} (h : 0 < ell)
    (hv : IsLeaf v) (i : Fin m) (r : Nat) :
    (vertexStar r v).items.length = (vertexStar r (leaf i h)).items.length := by
  cases v with
  | centre =>
    have hm := (centre_isLeaf_iff h).mp hv
    subst m
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact centre_star_eq_end h r
  | arm j k =>
    rw [leaf_arm_is_end h hv]
    exact end_star_eq_end h j i r

theorem armEnd_bound_to_every_leaf {F : VertexSet m ell → Prop} (h : 0 < ell)
    (i : Fin m) (hb : familyCard F ≤ (vertexStar r (leaf i h)).items.length)
    {v : Vertex m ell} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  rw [every_leaf_star_eq_end h hv i r]
  exact hb

theorem star_intersecting (v : Vertex m ell) (r : Nat) :
    Intersecting (starPredicate r v) := by
  intro A B hA hB
  exact ⟨v,hA.2,hB.2⟩

/-- An upper bound for all intersecting rank-r families proves the star maximum
    as well, because the star through any specified vertex is itself such a family. -/
theorem all_stars_below_bound (r : Nat) (N : Nat)
    (h : ∀ F : VertexSet m ell → Prop, Intersecting F →
      (∀ A, F A → RankIndependent r A) → familyCard F ≤ N)
    (v : Vertex m ell) : (vertexStar r v).items.length ≤ N := by
  rw [← vertexStar_card]
  exact h _ (star_intersecting v r) (fun _ hA => hA.1)

theorem all_stars_le_every_leaf (r : Nat) (h : 0 < ell) (i : Fin m)
    (hbound : ∀ F : VertexSet m ell → Prop, Intersecting F →
      (∀ A, F A → RankIndependent r A) →
      familyCard F ≤ (vertexStar r (leaf i h)).items.length)
    (v : Vertex m ell) {z : Vertex m ell} (hz : IsLeaf z) :
    (vertexStar r v).items.length ≤ (vertexStar r z).items.length := by
  rw [every_leaf_star_eq_end h hz i r]
  exact all_stars_below_bound r _ hbound v

#print axioms rankOne_intersecting_bound
#print axioms every_leaf_star_eq_end

end Uniform
