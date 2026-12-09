module

public import Paired.FullCircle

@[expose] public section

namespace PairSeat
open Config Circle

noncomputable def clippedArm (left right : Prop) : Arm := by
  classical
  exact if left then (if right then .ends else .a) else (if right then .leaf else .empty)

theorem clippedArm_end (l r : Prop) (b : Bool) :
    (clippedArm l r).hasEnd b ↔ if b then r else l := by
  classical
  by_cases hl : l <;> by_cases hr : r <;> cases b <;>
    simp [clippedArm,Arm.hasEnd,Arm.hasA,Arm.hasLeaf,hl,hr]

theorem clippedArm_double (l r : Prop) :
    (clippedArm l r).shape = .double ↔ l ∧ r := by
  classical
  by_cases hl : l <;> by_cases hr : r <;> simp [clippedArm,Arm.shape,hl,hr]

theorem clippedArm_notMiddle (l r : Prop) :
    (clippedArm l r).shape ≠ .middle := by
  classical
  by_cases hl : l <;> by_cases hr : r <;> simp [clippedArm,Arm.shape,hl,hr]

noncomputable def fullSample (t : Fin m) (a : Fin (2*m)) (k : Nat) : Config m :=
  ⟨false, fun i => clippedArm (Contains a k (fullLocation t i false))
    (Contains a k (fullLocation t i true))⟩

theorem fullSample_end (t : Fin m) (a : Fin (2*m)) (k : Nat) (i : Fin m) (side : Bool) :
    ((fullSample t a k).arm i).hasEnd side ↔ Contains a k (fullLocation t i side) := by
  rw [fullSample,clippedArm_end]
  cases side <;> rfl

theorem fullLocation_count (t : Fin m) (p : Fin (2*m) → Prop) :
    count (pairIndices m) (fun u => p (fullLocation t u.1 u.2)) = count (indices (2*m)) p := by
  let f (u : Fin m × Bool) := fullLocation t u.1 u.2
  have hp : ((pairIndices m).map f).Perm (indices (2*m)) := by
    have hn : ((pairIndices m).map f).Nodup := by
      apply nodup_map_on _ (nodup_pairIndices m)
      intro u _ v _ h
      have hh := fullLocation_injective t h
      exact Prod.ext hh.1 hh.2
    apply perm_of_mem_iff hn (nodup_indices _)
    intro z
    refine ⟨fun _ => mem_indices z, fun _ => ?_⟩
    obtain ⟨i,b,he⟩ := fullLocation_surjective t z
    exact List.mem_map.mpr ⟨(i,b),mem_countingPair.mpr ⟨mem_indices i,Listing.bool.full b⟩,he⟩
  change total (pairIndices m) (fun u => (fun a => indicator (p a)) (f u)) = _
  rw [← total_map (pairIndices m) f (fun a => indicator (p a))]
  exact total_perm hp _

theorem fullSample_profile (t : Fin m) (a : Fin (2*m)) {d s : Nat}
    (hk : 2*d+s ≤ m) (ht : 2*t.val+1 ≤ m)
    (hs : s = 2*t.val+1 ∨ (s = 2*t.val ∧ parity a = false)) :
    Profile (fullSample t a (2*d+s)) .double = d ∧
    Profile (fullSample t a (2*d+s)) .single = s ∧
    Profile (fullSample t a (2*d+s)) .middle = 0 := by
  let k := 2*d+s
  let B := fullSample t a k
  have hD₀ : Profile B .double =
      count (indices m) (fun i => distance a (interleave i false) + (2*t.val+1) < k) := by
    unfold Profile
    apply count_congr
    intro i _
    change (clippedArm (Contains a k (fullLocation t i false))
      (Contains a k (fullLocation t i true))).shape = .double ↔ _
    exact (clippedArm_double _ _).trans (fullLocation_pair t i a hk ht)
  have hD : Profile B .double = d := by
    rw [hD₀]
    have repr := (interleave_cell a).symm
    cases hp : parity a
    · rw [hp] at repr
      have hC : count (indices m) (fun i =>
          distance a (interleave i false) + (2*t.val+1) < k) =
          count (indices m) (Contains (cell a) d) := by
        apply count_congr
        intro i _
        have hd := (congrArg (fun z => distance z (interleave i false)) repr).trans
          (distance_interleave_even (cell a) i)
        change distance a (interleave i false) + (2*t.val+1) < 2*d+s ↔ _
        rw [hd]
        unfold Contains
        rcases hs with hs | ⟨hs,_⟩ <;> omega
      exact hC.trans (count_arc _ (by omega))
    · rw [hp] at repr
      have hs' : s = 2*t.val+1 := by
        rcases hs with hs | ⟨_,hs⟩
        · exact hs
        · simp [hp] at hs
      have hC : count (indices m) (fun i =>
          distance a (interleave i false) + (2*t.val+1) < k) =
          count (indices m) (Contains (nextCell (cell a)) d) := by
        apply count_congr
        intro i _
        have hd := (congrArg (fun z => distance z (interleave i false)) repr).trans
          (distance_interleave_odd (cell a) i)
        change distance a (interleave i false) + (2*t.val+1) < 2*d+s ↔ _
        rw [hd]
        unfold Contains
        omega
      exact hC.trans (count_arc _ (by omega))
  have hM : Profile B .middle = 0 := by
    unfold Profile
    exact count_zero (fun i _ h => clippedArm_notMiddle _ _ h)
  have hE : count (pairIndices m) (fun u => (B.arm u.1).hasEnd u.2) = k := by
    calc
      _ = count (pairIndices m) (fun u => Contains a k (fullLocation t u.1 u.2)) :=
        count_congr (fun u _ => fullSample_end t a k u.1 u.2)
      _ = count (indices (2*m)) (Contains a k) := fullLocation_count t _
      _ = k := count_arc a (by unfold k; omega)
  rw [count_endpoint_incidence,hD] at hE
  have hS : Profile B .single = s := by
    change Profile B .single + d*2 = 2*d+s at hE
    omega
  exact ⟨hD,hS,hM⟩

theorem fullSample_mem {A : Config m} (t : Fin m) (a : Fin (2*m))
    (hA : Pure A) (hk : seats A ≤ m) (ht : 2*t.val+1 ≤ m)
    (hs : Profile A .single = 2*t.val+1 ∨
      (Profile A .single = 2*t.val ∧ parity a = false)) :
    fullSample t a (seats A) ∈ orbit A := by
  let d := Profile A .double
  let s := Profile A .single
  have he : seats A = 2*d+s := by unfold seats d s; omega
  rw [he] at hk ⊢
  have h := fullSample_profile t a hk ht hs
  exact orbit_mem.mpr ⟨(by intro h; cases h),
    layer_eq hA.1.symm h.1 h.2.1 (h.2.2.trans hA.2.symm)⟩

theorem fullSample_odd_local (t : Fin m) {k : Nat} (hk : 0 < k) (hm : k ≤ m)
    (p : Fin (2*m) → Prop)
    (h : ∀ a b, p a → p b → EndMeet (fullSample t a k) (fullSample t b k)) :
    count (indices (2*m)) p ≤ k := by
  rw [count_length]
  apply count_intervals (nodup_select (nodup_indices (2*m)) p) hk (by omega)
  intro a ha b hb
  obtain ⟨i,side,h₁,h₂⟩ := h a b (mem_select.mp ha).2 (mem_select.mp hb).2
  exact ⟨fullLocation t i side,(fullSample_end _ _ _ _ _).mp h₁,(fullSample_end _ _ _ _ _).mp h₂⟩

theorem fullSample_even_local (t : Fin m) {q : Nat} (hq : 0 < q) (hm : 2*q ≤ m)
    (p : Fin m → Prop)
    (h : ∀ a b, p a → p b → EndMeet
      (fullSample t (interleave a false) (2*q)) (fullSample t (interleave b false) (2*q))) :
    count (indices m) p ≤ q := by
  rw [count_length]
  apply count_intervals (nodup_select (nodup_indices m) p) hq hm
  intro a ha b hb
  obtain ⟨i,side,h₁,h₂⟩ := h a b (mem_select.mp ha).2 (mem_select.mp hb).2
  let z := fullLocation t i side
  have hz₁ : Contains (interleave a false) (2*q) z := (fullSample_end _ _ _ _ _).mp h₁
  have hz₂ : Contains (interleave b false) (2*q) z := (fullSample_end _ _ _ _ _).mp h₂
  rw [← interleave_cell z] at hz₁ hz₂
  exact ⟨cell z,(interleave_block _ _ _ _).mp hz₁,(interleave_block _ _ _ _).mp hz₂⟩

/-- Full endpoint range: every intersecting matched-endpoint layer with at
most as many selected endpoints as pairs is bounded by the fixed leaf slice. -/
theorem full_paired_bound {F : List (Config m)} {A : Config m}
    (hA : A ∈ F) (hp : Pure A) (hm : seats A ≤ m)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    count (orbit A) (fun B => B ∈ F) ≤ count (orbit A) (fun B => B.Has (.leaf j)) := by
  let d := Profile A .double
  let s := Profile A .single
  let k := seats A
  have he : k = 2*d+s := by unfold k seats d s; omega
  have hk : 0 < k := by
    have hh := nonzero_endpoints (hinter A hA A hA)
    unfold k seats
    omega
  have hs : (2*m) * count (orbit A) (fun B => B.Has (.leaf j)) = k * (orbit A).length := by
    have h := orbit_unrooted_star A hp.1 j
    simpa [k,seats,Nat.mul_comm] using h
  have hz : 0 < 2*m := by have := j.isLt; omega
  apply Nat.le_of_mul_le_mul_left ?_ hz
  rw [hs]
  by_cases hd : d = 0
  · have hks : k = s := by omega
    have mem (u : Fin m × Bool) : singleSample s 0 u.1 u.2 ∈ orbit A := by
      rw [singleSample, ← hp.1]
      apply profile_template_mem u.1 s 0 0 0 _ (by omega) (by omega) (by omega)
        (by omega) (by omega) hp.2.symm
      rw [hp.1]
      intro h
      cases h
    have h := orbit_sampling A (pairIndices m) (fun i => singleSample s 0 i.1 i.2) s
      (fun i _ => mem i) (fun B => B ∈ F)
      (fun g => single_sample_bound (by omega) (by omega) _ (fun i l hi hl =>
        Chart.endpoint_witness g rfl (hinter _ hi _ hl)))
    simpa only [length_pairIndices,hks] using h
  · have hm' : k ≤ m := hm
    let t : Fin m := ⟨s/2, by omega⟩
    have ht : 2*t.val+1 ≤ m := by change 2*(s/2)+1 ≤ m; omega
    by_cases hodd : s % 2 = 1
    · have hshift : s = 2*t.val+1 := by change s = 2*(s/2)+1; omega
      have h := orbit_sampling A (indices (2*m)) (fun a => fullSample t a k) k
        (fun a _ => fullSample_mem t a hp hm ht (.inl hshift)) (fun B => B ∈ F)
        (fun g => fullSample_odd_local t hk hm _ (fun a b ha hb =>
          Chart.endpoint_witness g rfl (hinter _ ha _ hb)))
      simpa only [length_indices] using h
    · have hshift : s = 2*t.val := by change s = 2*(s/2); omega
      have hq : 2*(k/2) = k := by omega
      have h := orbit_sampling A (indices m)
        (fun a => fullSample t (interleave a false) (2*(k/2))) (k/2)
        (fun a _ => by rw [hq]; exact fullSample_mem t _ hp hm ht (.inr ⟨hshift,parity_interleave _ _⟩))
        (fun B => B ∈ F)
        (fun g => fullSample_even_local t (by omega) (by omega) _ (fun a b ha hb =>
          Chart.endpoint_witness g rfl (hinter _ ha _ hb)))
      rw [length_indices] at h
      have hh := Nat.mul_le_mul_left 2 h
      simpa only [← Nat.mul_assoc,hq] using hh

theorem full_paired_ratio {F : List (Config m)} {A : Config m}
    (hA : A ∈ F) (hp : Pure A) (hm : seats A ≤ m)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    (2*m) * count (orbit A) (fun B => B ∈ F) ≤ (orbit A).length * seats A := by
  have h := Nat.mul_le_mul_left (2*m) (full_paired_bound hA hp hm hinter j)
  rw [orbit_unrooted_star A hp.1 j] at h
  simpa [seats, Nat.mul_comm] using h

end PairSeat
