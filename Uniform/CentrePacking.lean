module

/- SPDX-License-Identifier: MIT -/
public import Uniform.CentrePhase
public import Uniform.CentreWeights
public import Uniform.Arithmetic

@[expose] public section

namespace Uniform.CentrePacking

open PairSeat
open Uniform.CentrePhase

variable {m ell : Nat}

noncomputable def eraseCentre (P : VertexSet m ell) : VertexSet m ell :=
  PathCounting.del P .centre

theorem has_eraseCentre (P : VertexSet m ell) (v : Vertex m ell) :
    Has (eraseCentre P) v ↔ v ≠ .centre ∧ Has P v := PathCounting.has_del

theorem onlyCentre_intersection {P R : VertexSet m ell}
    (hi : Intersect P R) (hn : ¬ Intersect (eraseCentre P) (eraseCentre R)) :
    Has P .centre ∧ Has R .centre := by
  obtain ⟨v,hp,hr⟩ := hi
  by_cases hv : v = .centre
  · subst v
    exact ⟨hp,hr⟩
  · exact False.elim (hn ⟨v, (has_eraseCentre P v).mpr ⟨hv,hp⟩,
      (has_eraseCentre R v).mpr ⟨hv,hr⟩⟩)

theorem position_ne_centre (x : Site m ell) : position x ≠ .centre := by
  cases x
  simp [position]

theorem standardLabel_centre_iff (h : 3 ≤ ell) (hide : Bool) (c : Bool)
    (u : Vertex m ell) :
    standardLabel h hide c u = some .centre ↔ u = .centre := by
  cases u with
  | centre => simp [standardLabel]
  | arm i k =>
    simp only [standardLabel]
    split <;> try simp
    split <;> try simp
    all_goals simp [first]

theorem trace_standard_centre (h : 3 ≤ ell) (hide : Bool) (A : VertexSet m ell) :
    Has (trace (standardLabel h hide) A) .centre ↔ Has A .centre := by
  rw [trace_has]
  constructor
  · rintro ⟨v,hv,he⟩
    have := (standardLabel_centre_iff h hide _ v).mp he
    simpa [this] using hv
  · intro hc
    exact ⟨.centre,hc,(standardLabel_centre_iff h hide _ _).mpr rfl⟩

/-- In the centre-free branch every retained vertex carries its own label. -/
theorem off_label_fixed (h : 3 ≤ ell) (hide : Bool) {u v : Vertex m ell}
    (he : standardLabel h hide false u = some v) : u = v := by
  cases u with
  | centre =>
    simpa [standardLabel] using he
  | arm i k =>
    simp only [standardLabel] at he
    split at he
    · cases he
    · split at he
      · simp at he
      · exact Option.some.inj he

noncomputable def blockedSites (R : VertexSet m ell) : List (Site m ell) :=
  select (armSites m ell).items (fun x => Has R (position x))

/-- The excluded sites of a bad trace are at most the r−1 physical noncentre
    vertices of any completion. Use the exact centre-off transport to count them. -/
theorem blockedSites_le {r : Nat} (h : 3 ≤ ell) (hide : Bool) (hh : hide = true → 4 ≤ ell)
    {A : VertexSet m ell} (hc : Has A .centre) (hA : RankIndependent r A) :
    (blockedSites (trace (standardLabel h hide) A)).length ≤ r - 1 := by
  let D := centreOff (by omega : 2 ≤ ell) A
  have hoff : D .centre = false := rfl
  have eq := (centreOff_card (h := (by omega : 2 ≤ ell)) hc).trans hA.2
  have size := armsOf_off_card (A := D) hoff
  have hn : (blockedSites (trace (standardLabel h hide) A)).Nodup :=
    nodup_select (armSites m ell).nodup _
  have sub (x : Site m ell) (hx : x ∈ blockedSites (trace (standardLabel h hide) A)) :
      x ∈ select (armSites m ell).items (PathCounting.Has (armsOf D)) := by
    have htx := (trace_has _ _ _).mp (mem_select.mp hx).2
    have htd : GraphTrace (standardLabel h hide) D (position x) :=
      (centreOff_standardTrace (h := h) hh hc hA.1 (position_ne_centre x)).mpr htx
    obtain ⟨u,hu,hl⟩ := htd
    rw [hoff] at hl
    have he := off_label_fixed h hide hl
    have hmem : Has D (position x) := he ▸ hu
    exact mem_select.mpr ⟨(armSites m ell).full x, hmem⟩
  have hle := length_le_of_subset hn sub
  rw [← count_length (armSites m ell).items (PathCounting.Has (armsOf D))] at hle
  change _ ≤ PathCounting.card (armSites m ell) (armsOf D) at hle
  rw [size] at hle
  change Uniform.card D + 1 = r at eq
  omega

/-- The replacement retains all noncentral labels of the source and acquires
    no label from its selected bad neighbour. -/
theorem target_retains_avoids (h : 3 ≤ ell) (hide : Bool) (hh : hide = true → 4 ≤ ell)
    {A R : VertexSet m ell} (hc : Has A .centre) (hi : Independent A)
    (bad : ¬ Intersect (eraseCentre (trace (standardLabel h hide) A)) (eraseCentre R))
    {x : Site m ell} (hx : x ∈ candidates (centreOff (by omega) A) (blockedSites R)) :
    let T := trace (standardLabel h hide) (target (by omega) (A,x))
    ¬ Has T .centre ∧
      (∀ v, Has (eraseCentre (trace (standardLabel h hide) A)) v → Has T v) ∧
      ¬ Intersect T R := by
  let D := centreOff (by omega : 2 ≤ ell) A
  let B := target (by omega : 2 ≤ ell) (A,x)
  let L := standardLabel (m := m) h hide
  have hD : D .centre = false := rfl
  have hB : B .centre = false := by
    classical
    change PathCounting.add D (position x) .centre = false
    simp [PathCounting.add, Ne.symm (position_ne_centre x), hD]
  change ¬ Has (trace L B) .centre ∧ _ ∧ _
  have hnoc : ¬ Has (trace L B) .centre := by
    rw [trace_standard_centre]
    simp [Has,hB]
  refine ⟨hnoc, ?_, ?_⟩
  · intro v hv
    obtain ⟨hne,ha⟩ := (has_eraseCentre _ _).mp hv
    have hd := (centreOff_standardTrace (h := h) hh hc hi hne).mpr
      ((trace_has _ _ _).mp ha)
    obtain ⟨u,hu,huv⟩ := hd
    change L (D .centre) u = some v at huv
    have hul : Has B u := PathCounting.has_add.mpr (.inr hu)
    apply (trace_has _ _ _).mpr
    refine ⟨u,hul,?_⟩
    change L (B .centre) u = some v
    simpa only [hB,hD] using huv
  · rintro ⟨v,hv,hR⟩
    have hne : v ≠ .centre := fun e => hnoc (e ▸ hv)
    obtain ⟨u,hu,huv⟩ := (trace_has _ _ _).mp hv
    change L (B .centre) u = some v at huv
    rw [hB] at huv
    rcases (PathCounting.has_add (a := D) (v := position x) (x := u)).mp hu with he | hmem
    · have hp : position x = v := he.symm.trans (off_label_fixed h hide huv)
      exact (mem_select.mp hx).2.2
        (mem_select.mpr ⟨(armSites m ell).full x,hp.symm ▸ hR⟩)
    · have hvD : GraphTrace L D v := ⟨u,hmem,by simpa [hD] using huv⟩
      have hvA := (centreOff_standardTrace (h := h) hh hc hi hne).mp hvD
      exact bad ⟨v,(has_eraseCentre _ v).mpr ⟨hne,(trace_has _ _ _).mpr hvA⟩,
        (has_eraseCentre R v).mpr ⟨hne,hR⟩⟩


/-- The selected incident side has at least its full weight in legal
    replacement traces. The opposite-side witness may depend on the input. -/
theorem incident_exchange {r : Nat} (h : 3 ≤ ell) (hide : Bool) (hh : hide = true → 4 ≤ ell)
    (hr : 1 ≤ r) (budget : 5 * r - 4 ≤ m * ell)
    (F X : List (VertexSet m ell)) (hX : X.Nodup)
    (hi : ∀ P ∈ F, ∀ R ∈ F, Intersect P R)
    (hpos : ∀ P ∈ F, 0 < Erasure.completionWeight (rankObjects m ell r)
      (trace (standardLabel h hide)) P)
    (hx : ∀ P ∈ X, P ∈ F ∧ ∃ R ∈ F, ¬ Intersect (eraseCentre P) (eraseCentre R)) :
    let w := Erasure.completionWeight (rankObjects m ell r) (trace (standardLabel h hide))
    ∃ J : List (VertexSet m ell), J.Nodup ∧ total X w ≤ total J w ∧
      ∀ C ∈ J, True ∧ 0 < w C ∧ ¬ Has C .centre ∧
        ∃ P ∈ X, (∀ v, Has (eraseCentre P) v → Has C v) ∧
          ∃ R ∈ F, ¬ Intersect (eraseCentre P) (eraseCentre R) ∧ ¬ Intersect C R := by
  classical
  let L := standardLabel (m := m) h hide
  let E := rankObjects m ell r
  let U := select E (fun A => trace L A ∈ X)
  let Bad := fun P : VertexSet m ell =>
    ∃ R ∈ F, ¬ Intersect (eraseCentre P) (eraseCentre R)
  let chooseR := fun P : VertexSet m ell =>
    if hB : Bad P then Classical.choose hB else P
  have choose_bad {P : VertexSet m ell} (hp : P ∈ X) :
      chooseR P ∈ F ∧ ¬ Intersect (eraseCentre P) (eraseCentre (chooseR P)) := by
    have H : Bad P := (hx P hp).2
    simpa [chooseR,H] using Classical.choose_spec H
  have source_mem {A : VertexSet m ell} (ha : A ∈ U) :
      RankIndependent r A ∧ trace L A ∈ X :=
    ⟨mem_rankObjects.mp (mem_select.mp ha).1,(mem_select.mp ha).2⟩
  have source_ok (A : VertexSet m ell) (ha : A ∈ U) :
      Has A .centre ∧ RankIndependent r A := by
    have hm := source_mem ha
    have hR := choose_bad hm.2
    have hp := onlyCentre_intersection (hi _ (hx _ hm.2).1 _ hR.1) hR.2
    exact ⟨(trace_standard_centre h hide A).mp hp.1, hm.1⟩
  let banned := fun A => blockedSites (chooseR (trace L A))
  have small (A : VertexSet m ell) (ha : A ∈ U) : (banned A).length ≤ r - 1 := by
    have hm := source_mem ha
    let P := trace L A
    let R := chooseR P
    have hR := choose_bad hm.2
    have hhR : Has R .centre :=
      (onlyCentre_intersection (hi _ (hx _ hm.2).1 _ hR.1) hR.2).2
    have hp := hpos R hR.1
    unfold Erasure.completionWeight at hp
    rw [count_length] at hp
    obtain ⟨B,hB⟩ : ∃ B, B ∈ select E (fun a => trace L a = R) := by
      cases he : select E (fun a => trace L a = R) with
      | nil =>
        change 0 < (select E (fun a => trace L a = R)).length at hp
        rw [he] at hp
        exact False.elim (Nat.not_lt_zero _ hp)
      | cons B rest => exact ⟨B, by simp⟩
    obtain ⟨hBE,hEq⟩ := mem_select.mp hB
    have hbc : Has B .centre := (trace_standard_centre h hide B).mp (hEq.symm ▸ hhR)
    change (blockedSites R).length ≤ r - 1
    rw [← hEq]
    exact blockedSites_le h hide hh hbc (mem_rankObjects.mp hBE)
  obtain ⟨G,hG,hlen,hgo⟩ := centre_replacement_card (by omega : 2 ≤ ell) hr
    (nodup_select (rankObjects_nodup m ell r) _) source_ok banned small budget
  let Good := fun C : VertexSet m ell => ¬ Has C .centre ∧
    ∃ P ∈ X, (∀ v, Has (eraseCentre P) v → Has C v) ∧
      ∃ R ∈ F, ¬ Intersect (eraseCentre P) (eraseCentre R) ∧ ¬ Intersect C R
  have gen (B : VertexSet m ell) (hb : B ∈ G) : Good (trace L B) := by
    obtain ⟨A,ha,x,hx',he,_,_⟩ := hgo B hb
    have hm := source_mem ha
    have hbad := choose_bad hm.2
    have H := target_retains_avoids h hide hh (source_ok A ha).1 hm.1.1 hbad.2 hx'
    subst B
    exact ⟨H.1,_,hm.2,H.2.1,_,hbad.1,hbad.2,H.2.2⟩
  obtain ⟨J,hJ,hbound,hgood⟩ := Erasure.exchange_from_completed_objects (vertexSets m ell)
    E G (trace L) hX hG (fun B hB => by
      obtain ⟨_,_,_,_,_,H,_⟩ := hgo B hB
      exact mem_rankObjects.mpr H)
    hlen Good gen
  refine ⟨J,hJ,hbound,?_⟩
  intro C hC
  exact ⟨trivial,(hgood C hC).2,(hgood C hC).1⟩

/-- All bad-neighbour conflicts are impossible at an optimum for which one
    first-site shift has been stabilized. Its stability is proved separately. -/
theorem erase_optimal_centre {r : Nat} (h : 3 ≤ ell) (hide : Bool)
    (hh : hide = true → 4 ≤ ell) (hr : 1 ≤ r) (budget : 5 * r - 4 ≤ m * ell)
    (F : List (VertexSet m ell))
    (hopt : Erasure.Optimal (Erasure.Related (@Has m ell)) (fun _ => True)
      (Erasure.completionWeight (rankObjects m ell r) (trace (standardLabel h hide)))
      (fun P => indicator (Has P .centre)) F)
    (side : VertexSet m ell → Bool)
    (hcolor : ∀ P ∈ F, ∀ R ∈ F, ¬ Intersect (eraseCentre P) (eraseCentre R) → side P ≠ side R) :
    ∃ G : List (VertexSet m ell),
      Erasure.WeightedGood Intersect (fun _ => True)
        (Erasure.completionWeight (rankObjects m ell r)
          (fun A => eraseCentre (trace (standardLabel h hide) A))) G ∧
      total F (Erasure.completionWeight (rankObjects m ell r) (trace (standardLabel h hide))) ≤
        total G (Erasure.completionWeight (rankObjects m ell r)
          (fun A => eraseCentre (trace (standardLabel h hide) A))) := by
  classical
  let E := rankObjects m ell r
  let f := trace (standardLabel (m := m) h hide)
  let w := Erasure.completionWeight E f
  have hpos : ∀ P ∈ F, 0 < w P := fun P hp => (hopt.1.2.1 P hp).2
  have her : ∀ a ∈ F, ∀ b ∈ F, Intersect (eraseCentre a) (eraseCentre b) := by
    refine Erasure.erasure_intersects_of_exchange (@Has m ell) F w (fun _ => True) .centre
      eraseCentre side has_eraseCentre hcolor hopt ?_
    intro incident s
    let X := select F (fun a => (∃ b ∈ F, ¬ Intersect (eraseCentre a) (eraseCentre b)) ∧ side a = s)
    exact incident_exchange h hide hh hr budget F X (nodup_select hopt.1.1 _)
      hopt.1.2.2 hpos
      (fun A ha => ⟨(mem_select.mp ha).1,(mem_select.mp ha).2.1⟩)
  exact Erasure.erasure_preserves_completion_mass (vertexSets m ell) (vertexSets m ell)
    E f eraseCentre hopt.1.1 Intersect her hpos


/-- The concrete centre of the long-armed spider can be erased before a
    weighted endpoint argument. No colouring or exchange is an input. -/
theorem long_centre_erasure {r : Nat} (h : 5 ≤ ell) (i : Fin m) (hr : 1 ≤ r)
    (budget : 5 * r - 4 ≤ m * ell) (F : List (VertexSet m ell))
    (hf : Erasure.WeightedGood Intersect (fun _ => True)
      (Erasure.completionWeight (rankObjects m ell r) (trace (standardLabel (by omega) true))) F) :
    ∃ G : List (VertexSet m ell),
      Erasure.WeightedGood Intersect (fun _ => True)
        (Erasure.completionWeight (rankObjects m ell r)
          (fun A => eraseCentre (trace (standardLabel (by omega) true) A))) G ∧
      total F (Erasure.completionWeight (rankObjects m ell r) (trace (standardLabel (by omega) true))) ≤
        total G (Erasure.completionWeight (rankObjects m ell r)
          (fun A => eraseCentre (trace (standardLabel (by omega) true) A))) := by
  classical
  let L := standardLabel (m := m) (by omega : 3 ≤ ell) true
  let w := Erasure.completionWeight (rankObjects m ell r) (trace L)
  let bad := fun P : VertexSet m ell => indicator (Has P .centre)
  obtain ⟨H,hopt⟩ := Erasure.weighted_optimum (vertexSets m ell)
    (Erasure.Related (@Has m ell)) (fun _ => True) w bad
  have hw : total F w ≤ total H w := by
    by_cases hle : total F w ≤ total H w
    · exact hle
    · exact False.elim (hle (Nat.le_of_eq (hopt.2 F hf (by omega)).1))
  let a := first (ell := ell) i (by omega)
  have ha : a ≠ .centre := by simp [a,first]
  let eligible := fun P : VertexSet m ell => Has P .centre ∧ ¬ Has P a
  let move := CentreWeights.shiftFirstLabel (by omega : 3 ≤ ell) i
  have hmove (P : VertexSet m ell) (v : Vertex m ell) :
      Has (move P) v ↔ v = a ∨ (v ≠ .centre ∧ Has P v) :=
    CentreWeights.shiftFirstLabel_has
  have inj (P Q : VertexSet m ell) (hp : eligible P) (hq : eligible Q)
      (he : move P = move Q) : P = Q := by
    apply vertexSet_ext
    intro v
    by_cases hc : v = .centre
    · subst v
      exact ⟨fun _ => hq.1,fun _ => hp.1⟩
    · by_cases hv : v = a
      · subst v
        exact ⟨fun z => False.elim (hp.2 z),fun z => False.elim (hq.2 z)⟩
      · have hP : Has (move P) v ↔ Has P v := by
          simp [hmove,hv,hc]
        have hQ : Has (move Q) v ↔ Has Q v := by
          simp [hmove,hv,hc]
        rw [he] at hP
        exact hP.symm.trans hQ
  have first_stable : Erasure.Stable H eligible move := by
    refine Erasure.optimal_stable (has := @Has m ell) .centre a hopt
      (fun _ _ => Iff.rfl) (fun P _ _ v => hmove P v) inj
      (fun _ _ _ => trivial) ?_ ?_
    · intro P _ hP
      exact CentreWeights.centre_first_weight_mono (h := (by omega : 3 ≤ ell))
        (hide := true) (by omega) i r hP.1 hP.2
    · intro P _ hP
      have hno : ¬ Has (move P) .centre := by
        rw [hmove]
        simp [Ne.symm ha]
      simp [bad,indicator,hno,hP.1]
  let side := fun P : VertexSet m ell => decide (Has P a)
  have color (P : VertexSet m ell) (hp : P ∈ H) (R : VertexSet m ell) (hR : R ∈ H)
      (hbad : ¬ Intersect (eraseCentre P) (eraseCentre R)) : side P ≠ side R := by
    have H := Erasure.erasure_conflict_bichromatic (has := @Has m ell)
      .centre a (Ne.symm ha) hopt.1.2.2 (fun _ _ => Iff.rfl)
      (fun Q _ _ v => hmove Q v) has_eraseCentre first_stable hp hR hbad
    by_cases hx : Has P a
    · have hy := H.2.2.mp hx
      simp [side,hx,hy]
    · have hy : Has R a := Classical.byContradiction fun hy => hx (H.2.2.mpr hy)
      simp [side,hx,hy]
  obtain ⟨G,hG,hbound⟩ := erase_optimal_centre (by omega : 3 ≤ ell) true (by omega)
    hr budget H hopt side color
  exact ⟨G,hG,Nat.le_trans hw hbound⟩


/-- The full reduction for spider families with arm length at least five,
    at every admissible rank: actual graph family → centre-erased weighted family. -/
theorem long_family_to_centre_erased {r : Nat} (h : 5 ≤ ell) (i : Fin m) (hr : 1 ≤ r)
    (rankOK : 2 * r ≤ Arithmetic.rankLimit m ell)
    (F : List (VertexSet m ell)) (hF : F.Nodup)
    (hRank : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Intersect A B) :
    ∃ G : List (VertexSet m ell),
      Erasure.WeightedGood Intersect (fun _ => True)
        (Erasure.completionWeight (rankObjects m ell r)
          (fun A => eraseCentre (trace (standardLabel (by omega) true) A))) G ∧
      F.length ≤ total G (Erasure.completionWeight (rankObjects m ell r)
          (fun A => eraseCentre (trace (standardLabel (by omega) true) A))) := by
  obtain ⟨B,hB,hlen,hbRank,hbMeet⟩ :=
    standard_projection_exists (by omega : 3 ≤ ell) true (by omega) hF hRank hMeet
  obtain ⟨hg,hw⟩ := lift_to_trace_family r (standardLabel (by omega : 3 ≤ ell) true)
    B hB hbRank hbMeet
  have hb := Arithmetic.centre_budget h rankOK
  obtain ⟨G,hG,hbound⟩ := long_centre_erasure h i hr (by omega) _ hg
  rw [hlen] at hw
  exact ⟨G,hG,Nat.le_trans hw hbound⟩

end Uniform.CentrePacking
