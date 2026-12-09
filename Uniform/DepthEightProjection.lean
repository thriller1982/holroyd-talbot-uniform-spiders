module

/- SPDX-License-Identifier: MIT -/
public import Uniform.DepthEightJoint
public import Uniform.TraceFibre
public import Uniform.PathCounting

@[expose] public section

namespace Uniform.DepthEightProjection

open PairSeat
open DepthEight
open DepthEightJoint

variable {m : Nat}

def normalize (on : Bool) (x : Site m) : Site m :=
  if on then rename x else x

theorem normalize_involutive (on : Bool) (x : Site m) :
    normalize on (normalize on x) = x := by
  cases on <;> simp [normalize,rename_involution]

theorem normalize_injective {on : Bool} {x y : Site m}
    (h : normalize on x = normalize on y) : x = y := by
  have hh := congrArg (normalize on) h
  simpa only [normalize_involutive] using hh

theorem normalize_interior (on : Bool) {y : Site m} (hy : 2 ≤ y.2.val) :
    normalize on y = y := by
  cases on <;> simp [normalize,rename,show y.2.val ≠ 0 by omega,show y.2.val ≠ 1 by omega]

theorem vertex_injective {x y : Site m} (h : vertex x = vertex y) : x = y := by
  rcases x with ⟨i,k⟩
  rcases y with ⟨j,l⟩
  cases h
  rfl

theorem vertex_ne_centre (x : Site m) : vertex x ≠ .centre := by
  cases x
  simp [vertex]

def visible (hidden : Site m → Prop) (x : Site m) : Prop :=
  x.2.val ≠ 1 ∧ x.2.val ≠ 6 ∧ ¬ hidden x

noncomputable def label (hidden : Site m → Prop) (on : Bool) :
    Vertex m 8 → Option (Vertex m 8) := by
  classical
  exact fun v => match v with
    | .centre => none
    | .arm i k =>
      let x := normalize on (i,k)
      if visible hidden x then some (vertex x) else none

noncomputable def project (hidden : Site m → Prop) (A : GraphSet m) : GraphSet m :=
  trace (label hidden) A

theorem project_no_centre (hidden : Site m → Prop) (A : GraphSet m) :
    ¬ Has (project hidden A) .centre := by
  classical
  intro H
  obtain ⟨p,_,h⟩ := (trace_has _ _ _).mp H
  cases p with
  | centre => simp [label] at h
  | arm i k =>
    have h' : (if visible hidden (normalize (A .centre) (i,k))
        then some (vertex (normalize (A .centre) (i,k))) else none) = some .centre := h
    split at h'
    · exact vertex_ne_centre _ (Option.some.inj h')
    · contradiction

theorem project_mem (hidden : Site m → Prop) (A : GraphSet m) (x : Site m) :
    Has (project hidden A) (vertex x) ↔
      visible hidden x ∧ ∃ u, Has A (vertex u) ∧ normalize (A .centre) u = x := by
  classical
  constructor
  · intro hx
    obtain ⟨p,hp,h⟩ := (trace_has _ _ _).mp hx
    cases p with
    | centre => simp [label] at h
    | arm i k =>
      have hm : (if visible hidden (normalize (A .centre) (i,k))
          then some (vertex (normalize (A .centre) (i,k))) else none) = some (vertex x) := h
      split at hm
      · rename_i hVisible
        have hEq := vertex_injective (Option.some.inj hm)
        exact ⟨hEq ▸ hVisible, (i,k), hp, hEq⟩
      · contradiction
  · rintro ⟨hv,u,hu,he⟩
    apply (trace_has _ _ _).mpr
    refine ⟨vertex u,hu,?_⟩
    rcases u with ⟨i,k⟩
    change (if visible hidden (normalize (A .centre) (i,k))
      then some (vertex (normalize (A .centre) (i,k))) else none) = _
    simp [he,hv]

theorem project_mem_inverse (hidden : Site m → Prop) (A : GraphSet m) (x : Site m) :
    Has (project hidden A) (vertex x) ↔
      visible hidden x ∧ Has A (vertex (normalize (A .centre) x)) := by
  rw [project_mem]
  constructor
  · rintro ⟨hv,u,hu,he⟩
    have H := congrArg (normalize (A .centre)) he
    rw [normalize_involutive] at H
    exact ⟨hv,H ▸ hu⟩
  · rintro ⟨hv,hu⟩
    exact ⟨hv,_,hu,normalize_involutive _ _⟩

/-- All insertions that could make the new trace meet the selected old
    neighbour are excluded, with the erased label itself left out. -/
noncomputable def forbidden (on : Bool) (y : Site m) (R : GraphSet m) : List (Site m) :=
  select (sites m on) (fun x => normalize on x ≠ y ∧ Has R (vertex (normalize on x)))

theorem forbidden_card {r : Nat} {B : GraphSet m} {y : Site m}
    (hy : 2 ≤ y.2.val) (hay : Has (project hidden B) (vertex y)) (hB : RankIndependent r B)
    (on : Bool) : (forbidden on y (project hidden B)).length ≤ r - 1 := by
  classical
  have Bhas : Has B (vertex y) := by
    have hn := (project_mem_inverse hidden B y).mp hay
    simpa [normalize_interior (B .centre) hy] using hn.2
  let f := fun x : Site m => normalize (B .centre) (normalize on x)
  let F := forbidden on y (project hidden B)
  have hn : (F.map f).Nodup := nodup_map_on f (nodup_select (sites_unique _ _) _)
    (fun _ _ _ _ h => normalize_injective (normalize_injective h))
  have hs : ∀ a ∈ F.map f, a ∈ rest y B := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have H := (mem_select.mp hx).2
    have hp := (project_mem_inverse hidden B (normalize on x)).mp H.2
    have hny : f x ≠ y := by
      intro he
      apply H.1
      apply normalize_injective (on := B .centre)
      exact he.trans (normalize_interior (B .centre) hy).symm
    exact mem_rest.mpr ⟨hp.2,hny⟩
  have H := length_le_of_subset hn hs
  rw [List.length_map] at H
  have hr := rest_length Bhas
  have CB := occupied_card B
  rw [hB.2] at CB
  change F.length ≤ r - 1
  cases he : B .centre <;> simp [he] at CB <;> omega


noncomputable def eraseAt (y : Site m) (P : GraphSet m) : GraphSet m :=
  PathCounting.del P (vertex y)

theorem erase_has (y : Site m) (P : GraphSet m) (v : Vertex m 8) :
    Has (eraseAt y P) v ↔ v ≠ vertex y ∧ Has P v := PathCounting.has_del

def GoodTarget (y : Site m) (U R T : GraphSet m) : Prop :=
  ¬ Has T (vertex y) ∧ (∀ v, Has (eraseAt y U) v → Has T v) ∧ ¬ Intersect T R

theorem same_quality (hidden : Site m → Prop) {y : Site m} (hy : 2 ≤ y.2.val)
    {A R : GraphSet m} {x : Site m}
    (bad : ¬ Intersect (eraseAt y (project hidden A)) (eraseAt y R))
    (hx : x ∈ sameRow y (forbidden (A .centre) y R) A) :
    GoodTarget y (project hidden A) R (project hidden (sameTarget y A x)) := by
  let B := sameTarget y A x
  have hc : B .centre = A .centre := same_target_state y A x
  have noY : ¬ Has (project hidden B) (vertex y) := by
    intro h
    have H := (project_mem_inverse hidden B y).mp h
    exact same_target_no_y hx (by simpa only [normalize_interior _ hy] using H.2)
  refine ⟨noY,?_,?_⟩
  · intro v hv
    have H := (erase_has y _ _).mp hv
    cases v with
    | centre => exact False.elim (project_no_centre hidden A H.2)
    | arm i k =>
      let z : Site m := (i,k)
      change vertex z ≠ vertex y ∧ Has (project hidden A) (vertex z) at H
      obtain ⟨hv, hP⟩ := (project_mem_inverse hidden A z).mp H.2
      have hz : normalize (A .centre) z ≠ y := by
        intro he
        apply H.1
        exact congrArg vertex (normalize_injective (he.trans (normalize_interior _ hy).symm))
      refine (project_mem_inverse hidden B z).mpr ⟨hv,?_⟩
      rw [hc]
      exact same_target_mem.mpr (.inr (mem_rest.mpr ⟨hP,hz⟩))
  · rintro ⟨v,hv,hR⟩
    cases v with
    | centre => exact project_no_centre hidden B hv
    | arm i k =>
      let z : Site m := (i,k)
      change Has (project hidden B) (vertex z) at hv
      have hzy : z ≠ y := fun he => noY (he ▸ hv)
      obtain ⟨hvis,hz⟩ := (project_mem_inverse hidden B z).mp hv
      rw [hc] at hz
      rcases same_target_mem.mp hz with he | ho
      · have hs : x ∈ sites m (A .centre) := (mem_select.mp hx).1
        have hzn : normalize (A .centre) x = z := by
          rw [← he, normalize_involutive]
        exact (candidate_avoids hx).2.1 (mem_select.mpr
          ⟨hs,hzn ▸ hzy,hzn ▸ hR⟩)
      · have ha : Has (project hidden A) (vertex z) :=
          (project_mem_inverse hidden A z).mpr ⟨hvis,(mem_rest.mp ho).1⟩
        have hn : vertex z ≠ vertex y := fun he => hzy (vertex_injective he)
        exact bad ⟨vertex z,(erase_has y _ _).mpr ⟨hn,ha⟩,(erase_has y _ _).mpr ⟨hn,hR⟩⟩

theorem cross_quality (hidden : Site m → Prop) {y : Site m} (hy : 2 ≤ y.2.val)
    {A R : GraphSet m} {p : Site m × Site m}
    (bad : ¬ Intersect (eraseAt y (project hidden A)) (eraseAt y R))
    (hp : p ∈ crossRow y (forbidden false y R) A) :
    GoodTarget y (project hidden A) R (project hidden (crossTarget y A p)) := by
  let B := crossTarget y A p
  have hA := cross_is_on hp
  have hc : B .centre = false := cross_target_state y A p
  have noY : ¬ Has (project hidden B) (vertex y) := by
    intro h
    have H := (project_mem_inverse hidden B y).mp h
    exact cross_target_no_y hy hp (by simpa only [hc,normalize_interior _ hy] using H.2)
  refine ⟨noY,?_,?_⟩
  · intro v hv
    have H := (erase_has y _ _).mp hv
    cases v with
    | centre => exact False.elim (project_no_centre hidden A H.2)
    | arm i k =>
      let z : Site m := (i,k)
      change vertex z ≠ vertex y ∧ Has (project hidden A) (vertex z) at H
      obtain ⟨hv, hP⟩ := (project_mem_inverse hidden A z).mp H.2
      have hz : normalize (A .centre) z ≠ y := by
        intro he
        apply H.1
        exact congrArg vertex (normalize_injective (he.trans (normalize_interior _ hy).symm))
      refine (project_mem_inverse hidden B z).mpr ⟨hv,?_⟩
      rw [hc]
      change Has B (vertex z)
      have hh : normalize true z ∈ rest y A := by
        rw [← hA]
        exact mem_rest.mpr ⟨hP,hz⟩
      apply cross_target_mem.mpr
      refine .inr (.inr (List.mem_map.mpr ⟨normalize true z,hh,?_⟩))
      exact normalize_involutive true z
  · rintro ⟨v,hv,hR⟩
    cases v with
    | centre => exact project_no_centre hidden B hv
    | arm i k =>
      let z : Site m := (i,k)
      change Has (project hidden B) (vertex z) at hv
      have hzy : z ≠ y := fun he => noY (he ▸ hv)
      obtain ⟨hvis,hz⟩ := (project_mem_inverse hidden B z).mp hv
      rw [hc] at hz
      change Has B (vertex z) at hz
      have hu := mem_choices (mem_select.mp (cross_mem_pair hp)).1
      have hforb (u : Site m) (he : u = z)
          (hm : u ∈ crossCandidates y (forbidden false y R) A) : False := by
        subst u
        exact (candidate_avoids hm).2.1 (mem_select.mpr ⟨(mem_select.mp hm).1,hzy,hR⟩)
      rcases cross_target_mem.mp hz with he | he | ho
      · exact hforb _ he.symm hu.1
      · exact hforb _ he.symm hu.2
      · obtain ⟨u,hu,he⟩ := List.mem_map.mp ho
        have eq : u = normalize true z := by
          have he' : normalize true u = z := he
          have H := congrArg (normalize true) he'
          simpa only [normalize_involutive] using H
        have hp' : Has A (vertex (normalize (A .centre) z)) := by
          rw [hA, ← eq]
          exact (mem_rest.mp hu).1
        have ha : Has (project hidden A) (vertex z) :=
          (project_mem_inverse hidden A z).mpr ⟨hvis,hp'⟩
        have hn : vertex z ≠ vertex y := fun he => hzy (vertex_injective he)
        exact bad ⟨vertex z,(erase_has y _ _).mpr ⟨hn,ha⟩,(erase_has y _ _).mpr ⟨hn,hR⟩⟩


/-- The actual weighted exchange combining all three depth-eight streams.
    Neither forbidden-site bounds nor a flow cap is assumed. -/
theorem incident_exchange {r : Nat} (hr : 2 ≤ r) (range : 2 * r ≤ 3 * m)
    (hidden : Site m → Prop) {y : Site m} (hy : 2 ≤ y.2.val)
    (F X : List (GraphSet m)) (hX : X.Nodup)
    (hi : ∀ P ∈ F, ∀ R ∈ F, Intersect P R)
    (hpos : ∀ P ∈ F, 0 < Erasure.completionWeight (rankObjects m 8 r) (project hidden) P)
    (hx : ∀ P ∈ X, P ∈ F ∧ ∃ R ∈ F, ¬ Intersect (eraseAt y P) (eraseAt y R)) :
    let w := Erasure.completionWeight (rankObjects m 8 r) (project hidden)
    ∃ J : List (GraphSet m), J.Nodup ∧ total X w ≤ total J w ∧
      ∀ C ∈ J, True ∧ 0 < w C ∧ ¬ Has C (vertex y) ∧
        ∃ P ∈ X, (∀ v, Has (eraseAt y P) v → Has C v) ∧
          ∃ R ∈ F, ¬ Intersect (eraseAt y P) (eraseAt y R) ∧ ¬ Intersect C R := by
  classical
  let L := project hidden
  let E := rankObjects m 8 r
  let U := select E (fun A => L A ∈ X)
  let Bad := fun P : GraphSet m => ∃ R ∈ F, ¬ Intersect (eraseAt y P) (eraseAt y R)
  let chooseR := fun P : GraphSet m => if hB : Bad P then Classical.choose hB else P
  have choose_bad {P : GraphSet m} (hp : P ∈ X) :
      chooseR P ∈ F ∧ ¬ Intersect (eraseAt y P) (eraseAt y (chooseR P)) := by
    have H : Bad P := (hx P hp).2
    simpa [chooseR,H] using Classical.choose_spec H
  have source_mem {A : GraphSet m} (ha : A ∈ U) :
      RankIndependent r A ∧ L A ∈ X :=
    ⟨mem_rankObjects.mp (mem_select.mp ha).1,(mem_select.mp ha).2⟩
  have both_y {P R : GraphSet m} (hI : Intersect P R)
      (hB : ¬ Intersect (eraseAt y P) (eraseAt y R)) : Has P (vertex y) ∧ Has R (vertex y) := by
    obtain ⟨v,hp,hr'⟩ := hI
    by_cases hv : v = vertex y
    · subst v
      exact ⟨hp,hr'⟩
    · exact False.elim (hB ⟨v,(erase_has y _ _).mpr ⟨hv,hp⟩,
        (erase_has y _ _).mpr ⟨hv,hr'⟩⟩)
  have source_ok (A : GraphSet m) (ha : A ∈ U) :
      Has A (vertex y) ∧ RankIndependent r A := by
    have hm := source_mem ha
    have hR := choose_bad hm.2
    have hp := both_y (hi _ (hx _ hm.2).1 _ hR.1) hR.2
    have H := (project_mem_inverse hidden A y).mp hp.1
    exact ⟨by simpa only [normalize_interior _ hy] using H.2,hm.1⟩
  let Q := fun A => forbidden (A .centre) y (chooseR (L A))
  let P := fun A => forbidden false y (chooseR (L A))
  have small (A : GraphSet m) (ha : A ∈ U) (on : Bool) :
      (forbidden on y (chooseR (L A))).length ≤ r - 1 := by
    have hm := source_mem ha
    let R := chooseR (L A)
    have hR := choose_bad hm.2
    have hhR : Has R (vertex y) :=
      (both_y (hi _ (hx _ hm.2).1 _ hR.1) hR.2).2
    have hp := hpos R hR.1
    unfold Erasure.completionWeight at hp
    rw [count_length] at hp
    obtain ⟨B,hB⟩ : ∃ B, B ∈ select E (fun a => L a = R) := by
      cases he : select E (fun a => L a = R) with
      | nil =>
        change 0 < (select E (fun a => L a = R)).length at hp
        rw [he] at hp
        exact False.elim (Nat.not_lt_zero _ hp)
      | cons B rest => exact ⟨B, by simp⟩
    obtain ⟨hBE,hEq⟩ := mem_select.mp hB
    change (forbidden on y R).length ≤ r - 1
    rw [← hEq]
    have hby : Has (L B) (vertex y) := hEq.symm ▸ hhR
    exact forbidden_card hy hby (mem_rankObjects.mp hBE) on
  obtain ⟨G,hG,hlen,hgo⟩ := depth8_joint_card hr range
    (nodup_select (rankObjects_nodup m 8 r) _) source_ok Q P
    (fun A hA => small A hA (A .centre)) (fun A hA => small A hA false)
  let Good := fun C : GraphSet m => ¬ Has C (vertex y) ∧
    ∃ V ∈ X, (∀ v, Has (eraseAt y V) v → Has C v) ∧
      ∃ R ∈ F, ¬ Intersect (eraseAt y V) (eraseAt y R) ∧ ¬ Intersect C R
  have actual (B : GraphSet m) (hb : B ∈ G) :
      RankIndependent r B ∧ Good (L B) := by
    rcases (hgo B).mp hb with ⟨A,ha,x,hx',rfl⟩ | ⟨A,ha,p,hp,rfl⟩
    · have hm := source_mem ha
      have hbad := choose_bad hm.2
      have H := same_quality hidden hy hbad.2 hx'
      exact ⟨same_target_rank (source_ok A ha).1 hm.1 hx',
        H.1,_,hm.2,H.2.1,_,hbad.1,hbad.2,H.2.2⟩
    · have hm := source_mem ha
      have hbad := choose_bad hm.2
      have H := cross_quality hidden hy hbad.2 hp
      exact ⟨(cross_graph hr (source_ok A ha).1 hm.1 (small A ha false)
        (cross_is_on hp)).2.2 p hp, H.1,_,hm.2,H.2.1,_,hbad.1,hbad.2,H.2.2⟩
  obtain ⟨J,hJ,hbound,hgood⟩ := Erasure.exchange_from_completed_objects (vertexSets m 8)
    E G L hX hG (fun B hB => mem_rankObjects.mpr (actual B hB).1)
    hlen Good (fun B hB => (actual B hB).2)
  exact ⟨J, hJ, hbound, fun C hC => ⟨trivial,(hgood C hC).2,(hgood C hC).1⟩⟩


/-- Erasing a newly hidden label from a trace is exactly replacing the mask in
    the underlying graph projection; the objects and rank are unchanged. -/
theorem project_hide_more (hidden : Site m → Prop) (y : Site m) (A : GraphSet m) :
    project (fun x => hidden x ∨ x = y) A = eraseAt y (project hidden A) := by
  apply vertexSet_ext
  intro v
  cases v with
  | centre =>
    rw [erase_has]
    have hn := project_no_centre hidden A
    have hm := project_no_centre (fun x => hidden x ∨ x = y) A
    exact ⟨fun h => False.elim (hm h),fun h => False.elim (hn h.2)⟩
  | arm i k =>
    let z : Site m := (i,k)
    change Has (project (fun x => hidden x ∨ x = y) A) (vertex z) ↔ Has (eraseAt y (project hidden A)) (vertex z)
    rw [erase_has, project_mem_inverse, project_mem_inverse]
    constructor
    · rintro ⟨⟨h1,h6,hn⟩,hp⟩
      have hy : z ≠ y := fun he => hn (.inr he)
      exact ⟨fun he => hy (vertex_injective he),⟨h1,h6, fun he => hn (.inl he)⟩,hp⟩
    · rintro ⟨hne,⟨h1,h6,hn⟩,hp⟩
      exact ⟨⟨h1,h6,fun he => he.elim hn (fun hz => hne (congrArg vertex hz))⟩,hp⟩

noncomputable def slideTrace (y a : Site m) (R : GraphSet m) : GraphSet m :=
  PathCounting.add (eraseAt y R) (vertex a)

theorem slideTrace_has (y a : Site m) (R : GraphSet m) (v : Vertex m 8) :
    Has (slideTrace y a R) v ↔ v = vertex a ∨ (v ≠ vertex y ∧ Has R v) := by
  change PathCounting.Has (PathCounting.add (PathCounting.del R (vertex y)) (vertex a)) v ↔ _
  rw [PathCounting.has_add,PathCounting.has_del]
  rfl

/-- Single interior erasure step. The only input still needed from the prefix
    geometry is the monotonicity of the one-site trace move. The exchange is
    already instantiated on the three actual graph-object streams. -/
theorem step {r : Nat} (hr : 2 ≤ r) (range : 2 * r ≤ 3 * m)
    (hidden : Site m → Prop) {y a : Site m} (hy : 2 ≤ y.2.val) (hne : y ≠ a)
    (weight_mono : ∀ R, Has R (vertex y) → ¬ Has R (vertex a) →
      Erasure.completionWeight (rankObjects m 8 r) (project hidden) R ≤
        Erasure.completionWeight (rankObjects m 8 r) (project hidden) (slideTrace y a R))
    (F : List (GraphSet m))
    (hF : Erasure.WeightedGood Intersect (fun _ => True)
      (Erasure.completionWeight (rankObjects m 8 r) (project hidden)) F) :
    ∃ G : List (GraphSet m),
      Erasure.WeightedGood Intersect (fun _ => True)
        (Erasure.completionWeight (rankObjects m 8 r) (project (fun x => hidden x ∨ x = y))) G ∧
      total F (Erasure.completionWeight (rankObjects m 8 r) (project hidden)) ≤
        total G (Erasure.completionWeight (rankObjects m 8 r) (project (fun x => hidden x ∨ x = y))) := by
  classical
  let L := project hidden
  let E := rankObjects m 8 r
  let w := Erasure.completionWeight E L
  let bad := fun R : GraphSet m => indicator (Has R (vertex y))
  let eligible := fun R : GraphSet m => Has R (vertex y) ∧ ¬ Has R (vertex a)
  let move := slideTrace y a
  obtain ⟨H,hopt⟩ := Erasure.weighted_optimum (vertexSets m 8)
    (Erasure.Related (@Has m 8)) (fun _ => True) w bad
  have hw : total F w ≤ total H w := by
    by_cases hle : total F w ≤ total H w
    · exact hle
    · exact False.elim (hle (Nat.le_of_eq (hopt.2 F hF (by omega)).1))
  have ha : vertex y ≠ vertex a := fun e => hne (vertex_injective e)
  have shape (R : GraphSet m) (v : Vertex m 8) :
      Has (move R) v ↔ v = vertex a ∨ (v ≠ vertex y ∧ Has R v) :=
    slideTrace_has y a R v
  have inj (R S : GraphSet m) (hR : eligible R) (hS : eligible S)
      (he : move R = move S) : R = S := by
    apply vertexSet_ext
    intro v
    by_cases hv : v = vertex y
    · subst v
      exact ⟨fun _ => hS.1,fun _ => hR.1⟩
    · by_cases hv' : v = vertex a
      · subst v
        exact ⟨fun z => False.elim (hR.2 z),fun z => False.elim (hS.2 z)⟩
      · have hP : Has (move R) v ↔ Has R v := by
          simp [shape,hv,hv']
        have hQ : Has (move S) v ↔ Has S v := by
          simp [shape,hv,hv']
        rw [he] at hP
        exact hP.symm.trans hQ
  have stable : Erasure.Stable H eligible move := by
    refine Erasure.optimal_stable (has := @Has m 8) (vertex y) (vertex a) hopt
      (fun _ _ => Iff.rfl) (fun P _ _ v => shape P v) inj
      (fun _ _ _ => trivial) ?_ ?_
    · intro P _ hP
      exact weight_mono P hP.1 hP.2
    · intro P _ hP
      have hno : ¬ Has (move P) (vertex y) := by
        rw [shape]
        simp [ha]
      simp [bad,indicator,hno,hP.1]
  let side := fun P : GraphSet m => decide (Has P (vertex a))
  have color (P : GraphSet m) (hp : P ∈ H) (R : GraphSet m) (hR : R ∈ H)
      (hbad : ¬ Intersect (eraseAt y P) (eraseAt y R)) : side P ≠ side R := by
    have HC := Erasure.erasure_conflict_bichromatic (has := @Has m 8)
      (vertex y) (vertex a) ha hopt.1.2.2 (fun _ _ => Iff.rfl)
      (fun Q _ _ v => shape Q v) (erase_has y) stable hp hR hbad
    by_cases hx : Has P (vertex a)
    · have hno := HC.2.2.mp hx
      simp [side,hx,hno]
    · have hy' : Has R (vertex a) := Classical.byContradiction fun hy' => hx (HC.2.2.mpr hy')
      simp [side,hx,hy']
  have pos : ∀ P ∈ H, 0 < w P := fun P hp => (hopt.1.2.1 P hp).2
  have after : ∀ P ∈ H, ∀ R ∈ H, Intersect (eraseAt y P) (eraseAt y R) := by
    refine Erasure.erasure_intersects_of_exchange (@Has m 8) H w (fun _ => True)
      (vertex y) (eraseAt y) side (erase_has y) color hopt ?_
    intro incident s
    let X := select H (fun a => (∃ b ∈ H, ¬ Intersect (eraseAt y a) (eraseAt y b)) ∧ side a = s)
    exact incident_exchange hr range hidden hy H X (nodup_select hopt.1.1 _)
      hopt.1.2.2 pos
      (fun A ha => ⟨(mem_select.mp ha).1,(mem_select.mp ha).2.1⟩)
  obtain ⟨G,hG,hbound⟩ := Erasure.erasure_preserves_completion_mass (vertexSets m 8)
    (vertexSets m 8) E L (eraseAt y) hopt.1.1 Intersect after pos
  have he : (fun A => eraseAt y (L A)) = project (fun x => hidden x ∨ x = y) := by
    funext A
    exact (project_hide_more hidden y A).symm
  rw [he] at hG hbound
  exact ⟨G,hG,Nat.le_trans hw hbound⟩


def interior (x : Site m) : Prop := 2 ≤ x.2.val ∧ x.2.val ≤ 5

def firstOf (y : Site m) : Site m := (y.1, ⟨0, by decide⟩)

noncomputable def remaining (hidden : Site m → Prop) : List (Site m) :=
  select (sites m false) (fun x => interior x ∧ ¬ hidden x)

theorem mem_remaining {hidden : Site m → Prop} {x : Site m} :
    x ∈ remaining hidden ↔ interior x ∧ ¬ hidden x :=
  ⟨fun h => (mem_select.mp h).2,
    fun h => mem_select.mpr ⟨mem_countingPair.mpr ⟨mem_indices x.1,mem_indices x.2⟩,h⟩⟩

theorem remaining_nodup (hidden : Site m → Prop) : (remaining hidden).Nodup :=
  nodup_select (sites_unique _ _) _

theorem remaining_shorter {hidden : Site m → Prop} {y : Site m}
    (hy : y ∈ remaining hidden) :
    (remaining (fun x => hidden x ∨ x = y)).length + 1 = (remaining hidden).length := by
  classical
  have hn : (y :: remaining (fun x => hidden x ∨ x = y)).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => (mem_remaining.mp hm).2 (.inr rfl), remaining_nodup _⟩
  have hp := perm_of_mem_iff hn (remaining_nodup hidden) (fun x => by
    simp only [List.mem_cons,mem_remaining]
    constructor
    · rintro (rfl | ⟨hI,hN⟩)
      · exact mem_remaining.mp hy
      · exact ⟨hI,fun h => hN (.inl h)⟩
    · rintro ⟨hI,hN⟩
      by_cases h : x = y
      · exact .inl h
      · exact .inr ⟨hI,fun he => he.elim hN h⟩)
  exact hp.length_eq

/-- Iterate interior erasure in increasing depth, ensuring that the masked
    strict prefix of the active arm is already erased. -/
theorem remove_interiors {r : Nat} (hr : 2 ≤ r) (range : 2 * r ≤ 3 * m)
    (mono : ∀ hidden : Site m → Prop, (∀ x, hidden x → interior x) →
      ∀ y, interior y → ¬ hidden y →
        (∀ x, x.1 = y.1 → 2 ≤ x.2.val → x.2.val < y.2.val → hidden x) →
        ∀ R, Has R (vertex y) → ¬ Has R (vertex (firstOf y)) →
          Erasure.completionWeight (rankObjects m 8 r) (project hidden) R ≤
            Erasure.completionWeight (rankObjects m 8 r) (project hidden) (slideTrace y (firstOf y) R))
    (hidden : Site m → Prop) (hproper : ∀ x, hidden x → interior x)
    (F : List (GraphSet m))
    (hF : Erasure.WeightedGood Intersect (fun _ => True)
      (Erasure.completionWeight (rankObjects m 8 r) (project hidden)) F) :
    ∃ G : List (GraphSet m),
      Erasure.WeightedGood Intersect (fun _ => True)
        (Erasure.completionWeight (rankObjects m 8 r) (project interior)) G ∧
      total F (Erasure.completionWeight (rankObjects m 8 r) (project hidden)) ≤
        total G (Erasure.completionWeight (rankObjects m 8 r) (project interior)) := by
  classical
  let W := fun L : Site m → Prop => Erasure.completionWeight (rankObjects m 8 r) (project L)
  have ih (n : Nat) : ∀ (hidden : Site m → Prop), (remaining hidden).length = n →
      (∀ x, hidden x → interior x) → ∀ F, Erasure.WeightedGood Intersect (fun _ => True) (W hidden) F →
      ∃ G, Erasure.WeightedGood Intersect (fun _ => True) (W interior) G ∧
        total F (W hidden) ≤ total G (W interior) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H hh hH F hF
      by_cases he : remaining H = []
      · have hall : H = interior := by
          funext x
          apply propext
          refine ⟨hH x,fun hI => ?_⟩
          apply Classical.byContradiction
          intro hN
          have hm := mem_remaining.mpr ⟨hI,hN⟩
          rw [he] at hm
          exact List.not_mem_nil x hm
        subst H
        exact ⟨F,hF,Nat.le_refl _⟩
      · obtain ⟨y,hy,least⟩ := exists_least_int (remaining H) he (fun x => (x.2.val : Int))
        obtain ⟨hI,hN⟩ := mem_remaining.mp hy
        have hp (x : Site m) (_ : x.1 = y.1) (h2 : 2 ≤ x.2.val) (hk : x.2.val < y.2.val) :
            H x := by
          apply Classical.byContradiction
          intro hN
          have hm : x ∈ remaining H := mem_remaining.mpr ⟨⟨h2, by have := hI.2; omega⟩,hN⟩
          have hle := least x hm
          omega
        have hn : y ≠ firstOf y := by
          intro hy
          have h2 := hI.1
          have H := congrArg (fun x : Site m => x.2.val) hy
          change y.2.val = 0 at H
          omega
        obtain ⟨K,hK,hFK⟩ := step hr range H hI.1 hn (mono H hH y hI hN hp) F hF
        let H' := fun x => H x ∨ x = y
        have hp' : ∀ x, H' x → interior x :=
          fun x hx => hx.elim (hH x) (fun he => he.symm ▸ hI)
        have hshort : (remaining H').length + 1 = (remaining H).length := remaining_shorter hy
        have hlt : (remaining H').length < n := by omega
        obtain ⟨G,hG,hKG⟩ := ih (remaining H').length hlt H' rfl hp' K hK
        exact ⟨G,hG,Nat.le_trans hFK hKG⟩
  exact ih (remaining hidden).length hidden rfl hproper F hF

end Uniform.DepthEightProjection
