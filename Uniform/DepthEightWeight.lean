module

/- SPDX-License-Identifier: MIT -/
public import Uniform.DepthEightProjection
public import Uniform.PathCounting

@[expose] public section

namespace Uniform.DepthEightWeight

open DepthEight DepthEightJoint DepthEightProjection PairSeat

variable {m : Nat}

def firstLabel (y : Site m) : Site m := (y.1, ⟨0, by decide⟩)

def PrefixHidden (hidden : Site m → Prop) (y : Site m) : Prop :=
  ∀ x, x.1 = y.1 → 2 ≤ x.2.val → x.2.val < y.2.val → hidden x

def start (on : Bool) : Nat := if on then 1 else 0

def rotIndex (on : Bool) (k t : Fin 8) : Fin 8 :=
  if t.val = k.val then ⟨start on, by cases on <;> decide⟩ else
  if h : start on ≤ t.val ∧ t.val < k.val then ⟨t.val + 1, by omega⟩ else t

theorem rotVal (on : Bool) (k t : Fin 8) :
    (rotIndex on k t).val =
      if t.val = k.val then start on else
      if start on ≤ t.val ∧ t.val < k.val then t.val + 1 else t.val := by
  by_cases h : t.val = k.val
  · simp [rotIndex,h]
  · by_cases hh : start on ≤ t.val ∧ t.val < k.val <;> simp [rotIndex,h,hh]

theorem rotIndex_injective (on : Bool) {k a b : Fin 8} (hy : 2 ≤ k.val)
    (h : rotIndex on k a = rotIndex on k b) : a = b := by
  have H := congrArg Fin.val h
  rw [rotVal,rotVal] at H
  have hs : start on ≤ 1 := by cases on <;> decide
  apply Fin.ext
  split at H <;> split at H <;> try omega
  all_goals split at H <;> try omega
  all_goals split at H <;> omega

def rotSite (on : Bool) (y x : Site m) : Site m :=
  (x.1, if x.1 = y.1 then rotIndex on y.2 x.2 else x.2)

theorem rotSite_injective (on : Bool) {y x z : Site m} (hy : 2 ≤ y.2.val)
    (h : rotSite on y x = rotSite on y z) : x = z := by
  have hi := congrArg (fun q : Site m => q.1) h
  change x.1 = z.1 at hi
  have hk := congrArg Prod.snd h
  change (if x.1 = y.1 then rotIndex on y.2 x.2 else x.2) =
    (if z.1 = y.1 then rotIndex on y.2 z.2 else z.2) at hk
  rw [← hi] at hk
  by_cases he : x.1 = y.1
  · rw [if_pos he,if_pos he] at hk
    exact Prod.ext hi (rotIndex_injective on hy hk)
  · rw [if_neg he,if_neg he] at hk
    exact Prod.ext hi hk

def rotVertex (on : Bool) (y : Site m) : Vertex m 8 → Vertex m 8
  | .centre => .centre
  | .arm i k => vertex (rotSite on y (i,k))

theorem rotVertex_injective (on : Bool) {y : Site m} (hy : 2 ≤ y.2.val) :
    ∀ a b, rotVertex on y a = rotVertex on y b → a = b := by
  intro a b h
  cases a with
  | centre =>
    cases b with
    | centre => rfl
    | arm j k => exact False.elim (vertex_ne_centre _ h.symm)
  | arm i k =>
    cases b with
    | centre => exact False.elim (vertex_ne_centre _ h)
    | arm j l =>
      have he : rotSite on y (i,k) = rotSite on y (j,l) := vertex_injective h
      exact congrArg vertex (rotSite_injective on hy he)

noncomputable def slideCompletion (y : Site m) (A : GraphSet m) : GraphSet m :=
  PathCounting.push (rotVertex (A .centre) y) A

theorem slide_centre (y : Site m) (A : GraphSet m) :
    slideCompletion y A .centre = A .centre := by
  have hm : Has (slideCompletion y A) .centre ↔ Has A .centre := by
    refine ⟨?_, fun h => PathCounting.has_push.mpr ⟨.centre,h,rfl⟩⟩
    intro ht
    obtain ⟨u,hu,he⟩ := PathCounting.has_push.mp ht
    cases u with
    | centre => exact hu
    | arm i k => contradiction
  unfold Has at hm
  cases hs : slideCompletion y A .centre <;> cases ha : A .centre <;> simp_all

theorem slide_injective {y : Site m} (hy : 2 ≤ y.2.val) {A B : GraphSet m}
    (h : slideCompletion y A = slideCompletion y B) : A = B := by
  have hs := congrArg (fun (S : GraphSet m) => S .centre) h
  change slideCompletion y A .centre = slideCompletion y B .centre at hs
  rw [slide_centre,slide_centre] at hs
  unfold slideCompletion at h
  rw [← hs] at h
  exact PathCounting.push_injective (rotVertex_injective _ hy) h

theorem slide_card {y : Site m} (hy : 2 ≤ y.2.val) (A : GraphSet m) :
    card (slideCompletion y A) = card A := by
  rw [card_eq_count,card_eq_count]
  exact PathCounting.push_card _ _ (rotVertex_injective _ hy) A

theorem normFirst (on : Bool) (y : Site m) :
    normalize on (firstLabel y) = (y.1, ⟨start on, by cases on <;> decide⟩) := by
  cases on <;> rfl

theorem first_absent_depth {y x : Site m} {A : GraphSet m}
    (hfirst : ¬ Has A (vertex (normalize (A .centre) (firstLabel y))))
    (hxa : x.1 = y.1) (hx : Has A (vertex x)) : x.2.val ≠ start (A .centre) := by
  intro he
  apply hfirst
  rw [normFirst]
  have h : x = (y.1, ⟨start (A .centre), by cases h : A .centre <;> decide⟩) :=
    Prod.ext hxa (Fin.ext he)
  exact h ▸ hx

theorem depth_before_start_absent {A : GraphSet m} {x : Site m} (hi : Independent A)
    (hx : Has A (vertex x)) : start (A .centre) ≤ x.2.val := by
  cases h : A .centre
  · simp [start,h]
  · have hn : x.2.val ≠ 0 := hi h hx
    simp [start,h]
    omega

theorem no_predecessor {A : GraphSet m} {y x : Site m} (hi : Independent A)
    (hy : Has A (vertex y)) (hx : Has A (vertex x)) (hxa : x.1 = y.1) :
    x.2.val + 1 ≠ y.2.val :=
  fun e => hi hx hy (edge_iff_next.mpr (.inl ⟨hxa,e⟩))

theorem rot_arm_safe {A : GraphSet m} {y x z : Site m} (hi : Independent A)
    (hy : Has A (vertex y))
    (hf : ¬ Has A (vertex (normalize (A .centre) (firstLabel y))))
    (hx : Has A (vertex x)) (hz : Has A (vertex z)) :
    ¬ Edge (vertex (rotSite (A .centre) y x)) (vertex (rotSite (A .centre) y z)) := by
  intro he
  change x.1 = z.1 ∧ _ at he
  by_cases hx' : x.1 = y.1
  · have hz' : z.1 = y.1 := he.1.symm.trans hx'
    have hax := first_absent_depth hf hx' hx
    have haz := first_absent_depth hf hz' hz
    have hpx := no_predecessor hi hy hx hx'
    have hpz := no_predecessor hi hy hz hz'
    have hdx := depth_before_start_absent hi hx
    have hdz := depth_before_start_absent hi hz
    have hn := hi hx hz
    change ¬ (x.1 = z.1 ∧ (x.2.val + 1 = z.2.val ∨ z.2.val + 1 = x.2.val)) at hn
    simp only [rotSite, hx', hz', if_true, rotVal] at he
    split at he <;> split at he <;> try omega
    all_goals split at he <;> try omega
    all_goals split at he <;> omega
  · have hz' : z.1 ≠ y.1 := fun hh => hx' (he.1.trans hh)
    exact hi hx hz (by simpa only [rotSite,hx',hz',if_false, vertex,Edge] using he)

theorem rot_centre_safe {A : GraphSet m} {y x : Site m} (hi : Independent A)
    (hA : Has A .centre) (hx : Has A (vertex x)) :
    ¬ Edge .centre (vertex (rotSite (A .centre) y x)) := by
  have hn : x.2.val ≠ 0 := hi hA hx
  change (rotSite (A .centre) y x).2.val ≠ 0
  have hOn : A .centre = true := hA
  unfold rotSite
  split
  · rw [rotVal,hOn]
    simp only [start, if_true]
    split <;> try omega
    split <;> omega
  · exact hn

theorem slide_independent {A : GraphSet m} {y : Site m} (hi : Independent A)
    (hy : Has A (vertex y))
    (hf : ¬ Has A (vertex (normalize (A .centre) (firstLabel y)))) :
    Independent (slideCompletion y A) := by
  intro x z hx hz
  obtain ⟨x₀,hx₀,rfl⟩ := PathCounting.has_push.mp hx
  obtain ⟨z₀,hz₀,rfl⟩ := PathCounting.has_push.mp hz
  cases x₀ with
  | centre =>
    cases z₀ with
    | centre => exact edge_irrefl _
    | arm i j => exact rot_centre_safe (x := (i,j)) hi hx₀ hz₀
  | arm i j =>
    cases z₀ with
    | centre => exact fun he => rot_centre_safe (x := (i,j)) hi hz₀ hx₀ (edge_symm.mp he)
    | arm k l => exact rot_arm_safe (x := (i,j)) (z := (k,l)) hi hy hf hx₀ hz₀

theorem rot_at_y (on : Bool) (y : Site m) :
    normalize on (rotSite on y y) = firstLabel y := by
  have he : rotSite on y y = normalize on (firstLabel y) := by
    rw [normFirst]
    simp [rotSite,rotIndex]
  rw [he,normalize_involutive]

theorem rotated_visible {hidden : Site m → Prop} {A : GraphSet m} {y x : Site m}
    (_upper : y.2.val ≤ 5) (hPrefix : PrefixHidden hidden y)
    (hi : Independent A) (hy : Has A (vertex y))
    (hf : ¬ Has A (vertex (normalize (A .centre) (firstLabel y))))
    (hx : Has A (vertex x)) (hxy : x ≠ y) :
    normalize (A .centre) (rotSite (A .centre) y x) = normalize (A .centre) x ∨
    (¬ visible hidden (normalize (A .centre) (rotSite (A .centre) y x)) ∧
      ¬ visible hidden (normalize (A .centre) x)) := by
  by_cases ha : x.1 = y.1
  · have hk : x.2.val ≠ y.2.val := fun h => hxy (Prod.ext ha (Fin.ext h))
    by_cases hm : start (A .centre) ≤ x.2.val ∧ x.2.val < y.2.val
    · have hp := no_predecessor hi hy hx ha
      have hh := first_absent_depth hf ha hx
      have hx1 : 1 ≤ x.2.val := by cases h : A .centre <;> simp [h,start] at * <;> omega
      have hz : (rotSite (A .centre) y x).2.val = x.2.val + 1 := by
        simp [rotSite,ha,rotVal,hk,hm]
      have ht : 2 ≤ (rotSite (A .centre) y x).2.val := by omega
      have zNorm := normalize_interior (A .centre) ht
      right
      rw [zNorm]
      refine ⟨fun h => h.2.2 (hPrefix _ ha ht (by omega)), ?_⟩
      by_cases hx2 : 2 ≤ x.2.val
      · rw [normalize_interior (A .centre) hx2]
        exact fun h => h.2.2 (hPrefix _ ha hx2 hm.2)
      · have hv : x.2.val = 1 := by omega
        have hOn : A .centre = false := by cases h : A .centre <;> simp [h,start,hv] at *
        rw [hOn]
        exact fun h => h.1 hv
    · left
      congr 1
      have hR : (rotSite (A .centre) y x).2 = x.2 := by simp [rotSite,ha,rotIndex,hk,hm]
      exact Prod.ext rfl hR
  · left
    congr 1
    simp [rotSite,ha]

theorem slide_project {hidden : Site m → Prop} {A : GraphSet m} {y : Site m}
    (lower : 2 ≤ y.2.val) (upper : y.2.val ≤ 5) (hPrefix : PrefixHidden hidden y)
    (vFirst : visible hidden (firstLabel y)) (hi : Independent A)
    (hy : Has (project hidden A) (vertex y))
    (hf : ¬ Has (project hidden A) (vertex (firstLabel y))) :
    project hidden (slideCompletion y A) =
      slideTrace y (firstLabel y) (project hidden A) := by
  have hyA := ((project_mem_inverse hidden A y).mp hy).2
  rw [normalize_interior _ lower] at hyA
  have hfA : ¬ Has A (vertex (normalize (A .centre) (firstLabel y))) :=
    fun h => hf ((project_mem_inverse hidden A _).mpr ⟨vFirst,h⟩)
  apply vertexSet_ext
  intro v
  cases v with
  | centre =>
    rw [slideTrace_has]
    constructor
    · exact fun h => False.elim (project_no_centre hidden _ h)
    · rintro (he | h)
      · exact False.elim (vertex_ne_centre _ he.symm)
      · exact False.elim (project_no_centre hidden A h.2)
  | arm i k =>
    let u : Site m := (i,k)
    change Has (project hidden (slideCompletion y A)) (vertex u) ↔
      Has (slideTrace y (firstLabel y) (project hidden A)) (vertex u)
    rw [slideTrace_has]
    constructor
    · intro hu
      obtain ⟨hVisible,z,hz,e⟩ := (project_mem hidden _ u).mp hu
      obtain ⟨w,hw,zh⟩ := PathCounting.has_push.mp hz
      cases w with
      | centre => exact False.elim (vertex_ne_centre _ zh.symm)
      | arm j l =>
        let x : Site m := (j,l)
        change Has A (vertex x) at hw
        have hrot : rotSite (A .centre) y x = z := vertex_injective zh
        rw [← hrot,slide_centre] at e
        by_cases he : x = y
        · rw [he,rot_at_y] at e
          exact .inl (congrArg vertex e.symm)
        · rcases rotated_visible upper hPrefix hi hyA hfA hw he with hsame | hhidden
          · have huw : normalize (A .centre) x = u := hsame.symm.trans e
            refine .inr ⟨?_,(project_mem hidden A u).mpr ⟨hVisible,x,hw,huw⟩⟩
            intro eq
            apply he
            apply normalize_injective (on := A .centre)
            exact huw.trans ((vertex_injective eq).trans (normalize_interior _ lower).symm)
          · exact False.elim (hhidden.1 (e.symm ▸ hVisible))
    · rintro (eq | ⟨hne,hu⟩)
      · have e := vertex_injective eq
        rw [e]
        refine (project_mem hidden _ _).mpr ⟨vFirst, rotSite (A .centre) y y, ?_, ?_⟩
        · exact PathCounting.has_push.mpr ⟨vertex y, hyA, rfl⟩
        · rw [slide_centre,rot_at_y]
      · obtain ⟨hv,x,hx,he⟩ := (project_mem hidden A u).mp hu
        have hxy : x ≠ y := by
          intro h
          apply hne
          rw [h,normalize_interior _ lower] at he
          exact congrArg vertex he.symm
        rcases rotated_visible upper hPrefix hi hyA hfA hx hxy with hh | hh
        · refine (project_mem hidden _ u).mpr ⟨hv, rotSite (A .centre) y x, ?_, ?_⟩
          · exact PathCounting.has_push.mpr ⟨vertex x,hx,rfl⟩
          · rw [slide_centre,hh,he]
        · exact False.elim (hh.2 (he.symm ▸ hv))

theorem slide_completion {hidden : Site m → Prop} {A : GraphSet m} {y : Site m} {r : Nat}
    (lower : 2 ≤ y.2.val) (upper : y.2.val ≤ 5) (hPrefix : PrefixHidden hidden y)
    (vFirst : visible hidden (firstLabel y)) (hi : RankIndependent r A)
    (hy : Has (project hidden A) (vertex y))
    (hf : ¬ Has (project hidden A) (vertex (firstLabel y))) :
    RankIndependent r (slideCompletion y A) ∧ slideCompletion y A .centre = A .centre ∧
      project hidden (slideCompletion y A) =
        slideTrace y (firstLabel y) (project hidden A) := by
  have hAy := ((project_mem_inverse hidden A y).mp hy).2
  rw [normalize_interior _ lower] at hAy
  have hAf : ¬ Has A (vertex (normalize (A .centre) (firstLabel y))) :=
    fun h => hf ((project_mem_inverse hidden A _).mpr ⟨vFirst,h⟩)
  exact ⟨⟨slide_independent hi.1 hAy hAf, (slide_card lower A).trans hi.2⟩,
    slide_centre y A, slide_project lower upper hPrefix vFirst hi.1 hy hf⟩

theorem slide_completion_weight {m r : Nat} {hidden : Site m → Prop} {y : Site m}
    (lower : 2 ≤ y.2.val) (upper : y.2.val ≤ 5) (hPrefix : PrefixHidden hidden y)
    (vFirst : visible hidden (firstLabel y))
    (R : GraphSet m) (hR : Has R (vertex y)) (hF : ¬ Has R (vertex (firstLabel y))) :
    Erasure.completionWeight (rankObjects m 8 r) (project hidden) R ≤
      Erasure.completionWeight (rankObjects m 8 r) (project hidden)
        (slideTrace y (firstLabel y) R) := by
  let L := select (rankObjects m 8 r) (fun A => project hidden A = R)
  let T := select (rankObjects m 8 r) (fun A => project hidden A = slideTrace y (firstLabel y) R)
  change count (rankObjects m 8 r) (fun A => project hidden A = R) ≤
    count (rankObjects m 8 r) (fun A => project hidden A = slideTrace y (firstLabel y) R)
  rw [count_length,count_length]
  have hn : (L.map (slideCompletion y)).Nodup := nodup_map_on _
    (nodup_select (rankObjects_nodup m 8 r) _) (by
      intro A _ B _ he
      exact slide_injective lower he)
  have incl : ∀ a ∈ L.map (slideCompletion y), a ∈ T := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi,he⟩ := mem_select.mp hA
    have h := slide_completion lower upper hPrefix vFirst (mem_rankObjects.mp hi)
      (he.symm ▸ hR) (he.symm ▸ hF)
    apply mem_select.mpr
    refine ⟨mem_rankObjects.mpr h.1, ?_⟩
    rw [h.2.2,he]
  have hh := length_le_of_subset hn incl
  simpa only [List.length_map] using hh

end Uniform.DepthEightWeight

