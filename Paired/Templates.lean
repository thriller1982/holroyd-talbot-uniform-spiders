module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Seats
public import Paired.Symmetry

@[expose] public section

namespace PairSeat
open Config Circle

def template (rooted : Bool) (i : Fin m) (t b start stop : Nat) (colour : Fin m → Bool) : Config m :=
  ⟨rooted, fun j =>
    let u := distance i j
    if u < t then
      if start ≤ u ∧ u < stop then .ends else if colour j then .leaf else .a
    else if u < t+b then .b else .empty⟩

theorem template_ends (rooted : Bool) (i : Fin m) (t b start stop : Nat)
    (colour : Fin m → Bool) (j : Fin m) (side : Bool) :
    ((template rooted i t b start stop colour).arm j).hasEnd side ↔
      Contains i t j ∧ ((start ≤ distance i j ∧ distance i j < stop) ∨ colour j = side) := by
  unfold template Contains
  by_cases h : distance i j < t <;> by_cases he : start ≤ distance i j ∧ distance i j < stop <;>
    by_cases hm : distance i j < t+b <;> cases hs : colour j <;> cases side <;>
    simp [h, he, hm, hs, Arm.hasEnd, Arm.hasA, Arm.hasLeaf]

theorem template_independent (i : Fin m) (t b : Nat) :
    (template true i t b 0 0 (fun _ => true)).Independent := by
  intro _ j
  simp only [template]
  by_cases ht : distance i j < t <;> by_cases hb : distance i j < t+b <;>
    simp [ht, hb, Arm.hasA]

theorem template_profile (rooted : Bool) (i : Fin m) (t b start stop : Nat)
    (colour : Fin m → Bool) (hs : start ≤ stop) (ht : stop ≤ t) (hm : t+b ≤ m) :
    Profile (template rooted i t b start stop colour) .empty = m-(t+b) ∧
    Profile (template rooted i t b start stop colour) .middle = b ∧
    Profile (template rooted i t b start stop colour) .single = t-(stop-start) ∧
    Profile (template rooted i t b start stop colour) .double = stop-start := by
  let A := template rooted i t b start stop colour
  have local_shape (j : Fin m) (s : Shape) : (A.arm j).shape = s ↔
    match s with
    | .empty => ¬ Contains i (t+b) j
    | .middle => t ≤ distance i j ∧ distance i j < t+b
    | .single => Contains i t j ∧ ¬ (start ≤ distance i j ∧ distance i j < stop)
    | .double => start ≤ distance i j ∧ distance i j < stop := by
    have hv (h : distance i j < stop) : distance i j < t := by omega
    have hv' (h : distance i j < t) : distance i j < t+b := by omega
    cases s <;> by_cases hp : distance i j < t <;> by_cases hb : distance i j < t+b <;>
      by_cases hh : start ≤ distance i j ∧ distance i j < stop <;> cases hc : colour j <;>
      simp [A, template, Contains, Arm.shape, hp, hb, hh, hc] <;> omega
  have hD := count_band i hs (show stop ≤ m by omega)
  have hB := count_band i (show t ≤ t+b by omega) hm
  have hT := count_arc i (show t ≤ m by omega)
  have hTB := count_arc i hm
  have hS := count_intersection_complement (indices m) (Contains i t)
    (fun j => start ≤ distance i j ∧ distance i j < stop) (fun j _ h =>
      show distance i j < t from by omega)
  have hE := count_intersection_complement (indices m) (fun _ => True) (Contains i (t+b)) (fun _ _ _ => trivial)
  have hTrue : count (indices m) (fun _ => True) = m := by simp [count, indicator]
  rw [hTrue] at hE
  simp only [true_and] at hE
  have identify (s : Shape) : Profile A s = count (indices m) (fun j =>
    match s with
    | .empty => ¬ Contains i (t+b) j
    | .middle => t ≤ distance i j ∧ distance i j < t+b
    | .single => Contains i t j ∧ ¬ (start ≤ distance i j ∧ distance i j < stop)
    | .double => start ≤ distance i j ∧ distance i j < stop) :=
    count_congr (fun j _ => local_shape j s)
  change Profile A .empty = _ ∧ Profile A .middle = _ ∧ Profile A .single = _ ∧ Profile A .double = _
  rw [identify .empty, identify .middle, identify .single, identify .double]
  simp only at *
  omega

def rootSample (k b : Nat) (i : Fin m) : Config m := template true i k b 0 0 (fun _ => true)

def singleSample (k b : Nat) (i : Fin m) (side : Bool) : Config m :=
  template false i k b 0 0 (fun j => if i.val ≤ j.val then side else !side)

def mixedSample (d s b : Nat) (i : Fin m) (side : Bool) : Config m :=
  if side then template false i (d+s) b s (d+s) (fun _ => true)
  else template false i (d+s) b 0 d (fun _ => false)

theorem rootSample_ends (k b : Nat) (i p : Fin m) (side : Bool) :
    ((rootSample k b i).arm p).hasEnd side ↔ Contains i k p ∧ side = true := by
  rw [rootSample, template_ends]
  simp

theorem singleSample_ends {k : Nat} (hk : k ≤ m) (b : Nat) (i p : Fin m) (u v : Bool) :
    ((singleSample k b i u).arm p).hasEnd v ↔ Contains (seat i u) k (seat p v) := by
  rw [singleSample, template_ends, doubled_arc hk]
  by_cases h : i.val ≤ p.val <;> simp [h, eq_comm]

theorem mixedSample_ends (d s b : Nat) (i p : Fin m) (side : Bool) :
    (((mixedSample d s b i false).arm p).hasEnd side ↔ Positive d s i p side) ∧
    (((mixedSample d s b i true).arm p).hasEnd side ↔ Negative d s i p side) := by
  constructor
  · simp only [mixedSample, Bool.false_eq_true, if_false, template_ends, Positive]
    simp [Contains, eq_comm]
  · simp only [mixedSample, if_true, template_ends, Negative]
    unfold Contains
    cases side <;> simp <;> omega

def pairIndices (m : Nat) : List (Fin m × Bool) := CountingPair (indices m) Listing.bool.items

theorem nodup_pairIndices (m : Nat) : (pairIndices m).Nodup :=
  nodup_countingPair (nodup_indices m) Listing.bool.nodup

@[simp] theorem length_pairIndices (m : Nat) : (pairIndices m).length = 2 * m := by
  simp [pairIndices, Listing.bool, Nat.mul_comm]

theorem count_pairIndices (p : Fin m × Bool → Prop) :
    count (pairIndices m) p = count (indices m) (fun i => p (i,false)) +
      count (indices m) (fun i => p (i,true)) := by
  unfold count pairIndices
  rw [total_countingPair, total_comm]
  simp [Listing.bool]

def EndMeet (A B : Config m) : Prop := ∃ i side, (A.arm i).hasEnd side ∧ (B.arm i).hasEnd side

theorem endMeet_of_endpoint {A B : Config m} (h : A.EndpointMeets B) : EndMeet A B := by
  obtain ⟨v, hA, hB⟩ := h
  cases v with
  | centre => exact False.elim hA
  | b _ => exact False.elim hA
  | a i => exact ⟨i, false, hA, hB⟩
  | leaf i => exact ⟨i, true, hA, hB⟩

theorem root_sample_bound {k b : Nat} (hk : 0 < k) (hm : 2*k ≤ m) (p : Fin m → Prop)
    (h : ∀ i j, p i → p j → EndMeet (rootSample k b i) (rootSample k b j)) :
    count (indices m) p ≤ k := by
  rw [count_length]
  apply count_intervals (nodup_select (nodup_indices m) _) hk hm
  intro i hi j hj
  obtain ⟨x, side, h₁, h₂⟩ := h i j (mem_select.mp hi).2 (mem_select.mp hj).2
  exact ⟨x, ((rootSample_ends _ _ _ _ _).mp h₁).1, ((rootSample_ends _ _ _ _ _).mp h₂).1⟩

theorem single_sample_bound {k b : Nat} (hk : 0 < k) (hm : k ≤ m) (p : Fin m × Bool → Prop)
    (h : ∀ i j, p i → p j → EndMeet (singleSample k b i.1 i.2) (singleSample k b j.1 j.2)) :
    count (pairIndices m) p ≤ k := by
  rw [count_length]
  let seatOf (i : Fin m × Bool) := seat i.1 i.2
  have hn := nodup_map_on seatOf (nodup_select (nodup_pairIndices m) p)
    (fun i _ j _ he => by
      have h := seat_injective he
      exact Prod.ext h.1 h.2)
  have hc := count_intervals hn hk (show 2*k ≤ 2*m by omega) (by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    obtain ⟨z, side, h₁, h₂⟩ := h i j (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨seat z side, (singleSample_ends hm _ _ _ _ _).mp h₁,
      (singleSample_ends hm _ _ _ _ _).mp h₂⟩)
  simpa only [List.length_map] using hc

theorem mixed_sample_bound {d s b : Nat} (hd : 0 < d) (hm : 2*(2*d+s) ≤ m+1)
    (p : Fin m × Bool → Prop)
    (h : ∀ i j, p i → p j → EndMeet (mixedSample d s b i.1 i.2) (mixedSample d s b j.1 j.2)) :
    count (pairIndices m) p ≤ 2*d+s := by
  rw [count_pairIndices, count_length, count_length]
  apply paired_template_bound hd hm (nodup_select (nodup_indices m) _) (nodup_select (nodup_indices m) _)
  · intro i hi j hj
    obtain ⟨z, side, h₁, h₂⟩ := h (i,false) (j,false) (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨z, side, (mixedSample_ends _ _ _ _ _ _).1.mp h₁, (mixedSample_ends _ _ _ _ _ _).1.mp h₂⟩
  · intro i hi j hj
    obtain ⟨z, side, h₁, h₂⟩ := h (i,true) (j,true) (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨z, side, (mixedSample_ends _ _ _ _ _ _).2.mp h₁, (mixedSample_ends _ _ _ _ _ _).2.mp h₂⟩
  · intro i hi j hj
    obtain ⟨z, side, h₁, h₂⟩ := h (i,false) (j,true) (mem_select.mp hi).2 (mem_select.mp hj).2
    exact ⟨z, side, (mixedSample_ends _ _ _ _ _ _).1.mp h₁, (mixedSample_ends _ _ _ _ _ _).2.mp h₂⟩

end PairSeat
