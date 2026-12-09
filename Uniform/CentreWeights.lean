module

/- SPDX-License-Identifier: MIT -/
public import Uniform.CentrePhase

@[expose] public section

namespace Uniform.CentreWeights
open PairSeat
open Uniform

variable {m ell : Nat}

theorem standard_centre_iff (h : 3 ≤ ell) (hide : Bool) (A : VertexSet m ell) :
    Has (trace (standardLabel h hide) A) .centre ↔ Has A .centre := by
  rw [trace_has]
  constructor
  · rintro ⟨x,hx,he⟩
    cases x with
    | centre => exact hx
    | arm i k =>
      by_cases hmask : hide = true ∧ k.val = ell - 2 <;>
        by_cases hk : k.val = 1 <;> by_cases hc : A .centre = true <;>
        simp [standardLabel, hmask, hk, hc, first] at he
  · exact fun hc => ⟨.centre,hc,rfl⟩

theorem standard_first_off (h : 3 ≤ ell) (hide : Bool) (i : Fin m) :
    standardLabel h hide false (first i (by omega)) = some (first i (by omega)) := by
  have hn : ¬ (hide = true ∧ (0 : Nat) = ell - 2) := by
    intro he
    have := he.2
    omega
  simp [standardLabel, first, hn]

theorem standard_trace_off_add {h : 3 ≤ ell} {hide : Bool}
    {D : VertexSet m ell} {x v : Vertex m ell}
    (hc : D .centre = false) (hx : x ≠ .centre)
    (hl : standardLabel h hide false x = some v) :
    trace (standardLabel h hide) (PathCounting.add D x) =
      PathCounting.add (trace (standardLabel h hide) D) v := by
  have hnew : (PathCounting.add D x) .centre = false := by
    classical
    simp [PathCounting.add, Ne.symm hx, hc]
  apply vertexSet_ext
  intro t
  rw [trace_has]
  change GraphTrace (standardLabel h hide) (PathCounting.add D x) t ↔
    PathCounting.Has (PathCounting.add (trace (standardLabel h hide) D) v) t
  rw [PathCounting.has_add]
  constructor
  · rintro ⟨y,hy,hyEq⟩
    rw [hnew] at hyEq
    have hy' : PathCounting.Has (PathCounting.add D x) y := hy
    rcases PathCounting.has_add.mp hy' with he | hy'
    · subst y
      exact .inl (Option.some.inj (hyEq.symm.trans hl))
    · exact .inr ((trace_has _ _ _).mpr ⟨y,hy',hc.symm ▸ hyEq⟩)
  · rintro (rfl | ht)
    · exact ⟨x, PathCounting.has_add.mpr (.inl rfl), hnew.symm ▸ hl⟩
    · obtain ⟨y,hy,he⟩ := (trace_has _ _ _).mp ht
      exact ⟨y,PathCounting.has_add.mpr (.inr hy),hnew.symm ▸ (hc ▸ he)⟩

theorem standard_trace_centreOff {h : 3 ≤ ell} {hide : Bool}
    (hh : hide = true → 4 ≤ ell)
    {A : VertexSet m ell} (hc : Has A .centre) (hI : Independent A) :
    trace (standardLabel h hide) (centreOff (by omega) A) =
      PathCounting.del (trace (standardLabel h hide) A) .centre := by
  apply vertexSet_ext
  intro v
  rw [trace_has]
  change GraphTrace _ _ _ ↔ PathCounting.Has (PathCounting.del _ _) _
  rw [PathCounting.has_del]
  by_cases hv : v = .centre
  · subst v
    have hn : ¬ Has (centreOff (by omega) A) .centre := fun hf => Bool.noConfusion hf
    rw [← trace_has, standard_centre_iff]
    simp [hn]
  · have eq := centreOff_standardTrace (h := h) (hideNeighbor := hide) hh hc hI hv
    rw [eq, ← trace_has]
    change Has (trace _ _) v ↔ v ≠ .centre ∧ Has (trace _ _) v
    simp [hv]

/-- At each source completion, inserting the first cell after removing the
centre is always legal when the common first label was missing. -/
theorem first_available {h : 3 ≤ ell} {hide : Bool}
    (hh : hide = true → 4 ≤ ell) (i : Fin m)
    {A : VertexSet m ell} (hc : Has A .centre) (hI : Independent A)
    (hn : ¬ Has (trace (standardLabel h hide) A) (first i (by omega))) :
    PathCounting.Available Edge (centreOff (by omega) A) (first i (by omega)) := by
  let D := centreOff (by omega : 2 ≤ ell) A
  let a := first i (by omega : 2 ≤ ell)
  have hcD : D .centre = false := rfl
  have hav : ¬ Has D a := by
    intro ha
    have hta : GraphTrace (standardLabel h hide) D a :=
      ⟨a,ha,hcD.symm ▸ standard_first_off h hide i⟩
    have hne : a ≠ .centre := by
      intro he
      change Vertex.arm i _ = Vertex.centre at he
      cases he
    exact hn ((trace_has _ _ _).mpr ((centreOff_standardTrace hh hc hI hne).mp hta))
  have has : ¬ Has D (second i (by omega)) :=
    fun ht => hI ((centreOff_second A i).mp ht) hc ((first_neighbors i (by omega)).mpr (.inl rfl))
  intro y hy
  refine ⟨?_, ?_⟩
  · intro he
    have he' : y = a := he.symm
    rw [he'] at hy
    exact hav hy
  · intro he
    rcases (first_neighbors i (by omega)).mp (edge_symm.mp he) with rfl | he
    · exact Bool.noConfusion hy
    · exact has (he ▸ hy)

noncomputable def targetFirst (h : 3 ≤ ell) (i : Fin m) (A : VertexSet m ell) :
    VertexSet m ell := PathCounting.add (centreOff (by omega) A) (first i (by omega))

theorem targetFirst_rank {h : 3 ≤ ell} {hide : Bool}
    (hh : hide = true → 4 ≤ ell) (i : Fin m)
    {A : VertexSet m ell} {r : Nat} (hc : Has A .centre) (hA : RankIndependent r A)
    (hn : ¬ Has (trace (standardLabel h hide) A) (first i (by omega))) :
    RankIndependent r (targetFirst h i A) := by
  have hD : PathCounting.Independent (@Edge m ell) (centreOff (by omega) A) :=
    fun u v hu hv => centreOff_independent hc hA.1 hu hv
  have ha := first_available hh i hc hA.1 hn
  have hi := PathCounting.independent_add (fun u v => @edge_symm m ell u v) edge_irrefl hD ha
  have hnA := PathCounting.available_not_mem ha
  refine ⟨fun {x y} => hi x y, ?_⟩
  rw [card_eq_count]
  change PathCounting.card (vertices m ell) (targetFirst h i A) = r
  rw [targetFirst, PathCounting.card_add _ hnA]
  change count (vertices m ell).items (Has (centreOff (by omega) A)) + 1 = r
  rw [← card_eq_count, centreOff_card hc, hA.2]

theorem targetFirst_recover {h : 3 ≤ ell} {hide : Bool}
    (hh : hide = true → 4 ≤ ell) (i : Fin m)
    {A : VertexSet m ell} (hc : Has A .centre) (hI : Independent A)
    (hn : ¬ Has (trace (standardLabel h hide) A) (first i (by omega))) :
    centreBack (by omega) (PathCounting.del (targetFirst h i A) (first i (by omega))) = A := by
  rw [targetFirst, PathCounting.del_add (PathCounting.available_not_mem (first_available hh i hc hI hn))]
  exact centreOff_left hc

noncomputable def shiftFirstLabel (h : 3 ≤ ell) (i : Fin m) (P : VertexSet m ell) :
    VertexSet m ell := PathCounting.add (PathCounting.del P .centre) (first i (by omega))

theorem targetFirst_trace {h : 3 ≤ ell} {hide : Bool}
    (hh : hide = true → 4 ≤ ell) (i : Fin m)
    {A : VertexSet m ell} (hc : Has A .centre) (hI : Independent A) :
    trace (standardLabel h hide) (targetFirst h i A) =
      shiftFirstLabel h i (trace (standardLabel h hide) A) := by
  unfold targetFirst shiftFirstLabel
  rw [standard_trace_off_add rfl (by intro eq; cases eq) (standard_first_off h hide i),
    standard_trace_centreOff hh hc hI]

theorem centre_first_weight_mono {h : 3 ≤ ell} {hide : Bool}
    (hh : hide = true → 4 ≤ ell) (i : Fin m) (r : Nat)
    {P : VertexSet m ell} (hc : Has P .centre) (hn : ¬ Has P (first i (by omega))) :
    Erasure.completionWeight (rankObjects m ell r) (trace (standardLabel h hide)) P ≤
      Erasure.completionWeight (rankObjects m ell r) (trace (standardLabel h hide))
        (shiftFirstLabel h i P) := by
  classical
  unfold Erasure.completionWeight
  rw [count_length,count_length]
  let F := select (rankObjects m ell r) (fun A => trace (standardLabel h hide) A = P)
  let G := select (rankObjects m ell r) (fun A =>
    trace (standardLabel h hide) A = shiftFirstLabel h i P)
  change F.length ≤ G.length
  have props (A : VertexSet m ell) (hm : A ∈ F) :
      RankIndependent r A ∧ Has A .centre ∧
        ¬ Has (trace (standardLabel h hide) A) (first i (by omega)) := by
    obtain ⟨hAr,he⟩ := mem_select.mp hm
    exact ⟨mem_rankObjects.mp hAr, (standard_centre_iff _ _ _).mp (he.symm ▸ hc), he.symm ▸ hn⟩
  have hmap : (F.map (targetFirst h i)).Nodup := by
    apply nodup_map_on _ (nodup_select (rankObjects_nodup _ _ _) _)
    intro A hAm B hBm he
    have ha := props A hAm
    have hb := props B hBm
    rw [← targetFirst_recover hh i ha.2.1 ha.1.1 ha.2.2,
      ← targetFirst_recover hh i hb.2.1 hb.1.1 hb.2.2, he]
  have sub : ∀ B ∈ F.map (targetFirst h i), B ∈ G := by
    intro B hBm
    obtain ⟨A,hAm,rfl⟩ := List.mem_map.mp hBm
    have ha := props A hAm
    exact mem_select.mpr ⟨mem_rankObjects.mpr (targetFirst_rank hh i ha.2.1 ha.1 ha.2.2),
      (targetFirst_trace hh i ha.2.1 ha.1.1).trans
        (congrArg (shiftFirstLabel h i) (mem_select.mp hAm).2)⟩
  simpa using length_le_of_subset hmap sub


theorem shiftFirstLabel_has {h : 3 ≤ ell} {i : Fin m}
    {P : VertexSet m ell} {x : Vertex m ell} :
    Has (shiftFirstLabel h i P) x ↔ x = first i (by omega) ∨ (x ≠ .centre ∧ Has P x) := by
  change PathCounting.Has (PathCounting.add (PathCounting.del P .centre) (first i (by omega))) x ↔ _
  rw [PathCounting.has_add, PathCounting.has_del]
  rfl

end Uniform.CentreWeights
