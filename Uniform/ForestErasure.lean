module

/- SPDX-License-Identifier: MIT -/
public import Uniform.ErasurePath

@[expose] public section

namespace Uniform.ForestErasure

open PairSeat
open Uniform.PathCounting
open Uniform.PairedEndpoint
open Uniform.ErasurePath
open Uniform.Erasure

variable {m n : Nat}

def IsEndpoint (x : ForestSite m n) : Prop := x.2.val = 0 ∨ x.2.val + 1 = n

/-- Process the right neighbour first, then vertices from left to right.
Ties between different arms are harmless. -/
def priority (n : Nat) (k : Fin n) : Nat := if k.val + 2 = n then 0 else k.val + 1

theorem priority_lt {d k : Fin n} (h : d.val < k.val) (hk : k.val+2 ≠ n) :
    priority n d < priority n k := by
  classical
  by_cases hd : d.val+2 = n <;> simp [priority,hk,hd] <;> omega

theorem endpointLeft {n : Nat} (hn : 0 < n) (i : Fin m) :
    IsEndpoint (leftSite hn i) := .inl rfl

theorem endpointRight {n : Nat} (hn : 0 < n) (i : Fin m) :
    IsEndpoint (rightSite hn i) := .inr (by simp [rightSite]; omega)

theorem left_neighbour (hn : 4 ≤ n) (i : Fin m) (x : ForestSite m n) :
    forestEdge x (leftSite (by omega) i) ↔ x = (i,⟨1,by omega⟩) := by
  change (x.1 = i ∧ (x.2.val+1=0 ∨ 1=x.2.val)) ↔ x=(i,⟨1,by omega⟩)
  constructor
  · intro ⟨h₁,h₂⟩
    exact Prod.ext h₁ (Fin.ext (by change x.2.val = 1; omega))
  · rintro rfl
    exact ⟨rfl,.inr rfl⟩

theorem right_neighbour (hn : 4 ≤ n) (i : Fin m) (x : ForestSite m n) :
    forestEdge x (rightSite (by omega) i) ↔ x = (i,⟨n-2,by omega⟩) := by
  change (x.1 = i ∧ (x.2.val+1=n-1 ∨ (n-1)+1=x.2.val)) ↔ x=(i,⟨n-2,by omega⟩)
  constructor
  · intro ⟨h₁,h₂⟩
    exact Prod.ext h₁ (Fin.ext (by change x.2.val = n-2; have := x.2.isLt; omega))
  · rintro rfl
    exact ⟨rfl,.inl (by change n-2+1 = n-1; omega)⟩

theorem measure_drop (keep : ForestSite m n → Prop) (y : ForestSite m n) (hy : keep y) :
    count (forestSites m n).items (fun x => keep x ∧ x ≠ y) <
      count (forestSites m n).items keep := by
  classical
  let L := (forestSites m n).items
  have he (x : ForestSite m n) :
      indicator (keep x) = indicator (keep x ∧ x ≠ y) + indicator (x = y) := by
    by_cases h : x = y
    · subst x; simp [indicator,hy]
    · simp [indicator,h]
  have hh : count L keep = count L (fun x => keep x ∧ x ≠ y) + count L (fun x => x = y) := by
    unfold count
    rw [total_congr_on (fun x _ => he x),total_add]
  rw [count_once (forestSites m n).nodup ((forestSites m n).full y)] at hh
  change count L (fun x => keep x ∧ x ≠ y) < count L keep
  omega

theorem least_nat (p : Nat → Prop) (n : Nat) (h : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hex : ∃ k, k < n ∧ p k
    · obtain ⟨k,hk,hp⟩ := hex
      exact ih k hk hp
    · exact ⟨n,h,fun k hk => Nat.le_of_not_gt (fun he => hex ⟨k,he,hk⟩)⟩

noncomputable def traceWeight (m n q : Nat) (keep : ForestSite m n → Prop) :=
  completionWeight (forestRank m n q) (trace keep)

abbrev TraceGood {m n : Nat} (w : Set (ForestSite m n) → Nat) (G : List (Set (ForestSite m n))) :=
  WeightedGood (Related Has) (fun _ => True) w G

/-- Remove all nonendpoint labels. Leaf-neighbour removal is valid without
the density budget, so n=4 requires no budget. -/
theorem erase_to_endpoints {q : Nat} (hn : 4 ≤ n) (hq : 0 < q)
    (budget : n = 4 ∨ 5*q ≤ m*n+3)
    (measure : Nat) (keep : ForestSite m n → Prop)
    (hcount : count (forestSites m n).items keep = measure)
    (hk : ∀ x, IsEndpoint x → keep x)
    (G : List (Set (ForestSite m n))) (hG : TraceGood (traceWeight m n q keep) G) :
    ∃ H, TraceGood (traceWeight m n q IsEndpoint) H ∧
      total G (traceWeight m n q keep) ≤ total H (traceWeight m n q IsEndpoint) := by
  classical
  induction measure using Nat.strongRecOn generalizing keep G with
  | ind measure ih =>
    by_cases more : ∃ x, keep x ∧ ¬ IsEndpoint x
    · obtain ⟨x,hx,hxne⟩ := more
      let p := fun d => ∃ x : ForestSite m n, keep x ∧ ¬ IsEndpoint x ∧ priority n x.2 = d
      obtain ⟨a,⟨y,hy,hyne,hprio⟩,hmin⟩ :=
        least_nat p (priority n x.2) ⟨x,hx,hxne,rfl⟩
      rcases y with ⟨i,k⟩
      let keep' := fun x => keep x ∧ x ≠ (i,k)
      have hd : count (forestSites m n).items keep' < measure := hcount ▸ measure_drop keep (i,k) hy
      have hk' : ∀ x, IsEndpoint x → keep' x :=
        fun x hh => ⟨hk x hh,fun e => hyne (e ▸ hh)⟩
      have step : ∃ H, TraceGood (traceWeight m n q keep') H ∧
          total G (traceWeight m n q keep) ≤ total H (traceWeight m n q keep') := by
        by_cases hright : k.val + 2 = n
        · have e : k = (⟨n-2,by omega⟩ : Fin n) := Fin.ext (by change k.val = n-2; omega)
          have hed : ∀ x : ForestSite m n, forestEdge x (rightSite (by omega) i) ↔ x = (i,k) := by
            intro x
            exact (right_neighbour hn i x).trans ⟨fun h => h.trans (congrArg (fun t => (i,t)) e.symm),
              fun h => h.trans (congrArg (fun t => (i,t)) e)⟩
          have hne : (i,k) ≠ rightSite (by omega) i := fun e => hyne (e.symm ▸ endpointRight _ i)
          exact erase_leaf_neighbour hne hed keep (hk _ (endpointRight _ i)) G hG
        · by_cases hleft : k.val = 1
          · have e : k = (⟨1,by omega⟩ : Fin n) := Fin.ext hleft
            have hed : ∀ x : ForestSite m n, forestEdge x (leftSite (by omega) i) ↔ x = (i,k) := by
              intro x
              exact (left_neighbour hn i x).trans ⟨fun h => h.trans (congrArg (fun t => (i,t)) e.symm),
                fun h => h.trans (congrArg (fun t => (i,t)) e)⟩
            have hne : (i,k) ≠ leftSite (by omega) i := fun e => hyne (e.symm ▸ endpointLeft _ i)
            exact erase_leaf_neighbour hne hed keep (hk _ (endpointLeft _ i)) G hG
          · have hnot0 : k.val ≠ 0 := fun h => hyne (.inl h)
            have hnotLast : k.val+1 ≠ n := fun h => hyne (.inr h)
            have hk2 : 2 ≤ k.val := by omega
            have hb : 5*q ≤ m*n+3 := by
              rcases budget with h | h
              · have := k.isLt; omega
              · exact h
            have hprefix : PrefixErased i k keep := by
              intro d hd hlt hkeep
              have hdne : ¬ IsEndpoint (i,d) := by
                intro hh
                rcases hh with he | he
                · change d.val = 0 at he
                  omega
                · change d.val+1 = n at he
                  have := k.isLt
                  omega
              have hh := hmin (priority n d) ⟨(i,d),hkeep,hdne,rfl⟩
              have hlt' := priority_lt hlt hright
              change priority n k = a at hprio
              omega
            exact erase_interior hk2 hq hb keep hprefix (hk _ (endpointLeft _ i)) G hG
      obtain ⟨H,hH,hw⟩ := step
      obtain ⟨K,hK,hwK⟩ := ih _ hd keep' rfl hk' H hH
      exact ⟨K,hK,Nat.le_trans hw hwK⟩
    · have hEq : keep = IsEndpoint := by
        funext x
        apply propext
        exact ⟨fun hx => Classical.byContradiction (fun h => more ⟨x,hx,h⟩), hk x⟩
      subst keep
      exact ⟨G,hG,Nat.le_refl _⟩

theorem trace_all (A : Set (ForestSite m n)) : trace (fun _ => True) A = A := by
  apply ext
  intro x
  simp [has_trace]

theorem endpoint_meets_of_trace (hn : 0 < n) {A B : Set (ForestSite m n)}
    (hi : Related Has (trace IsEndpoint A) (trace IsEndpoint B)) :
    (forestEnds hn A).EndpointMeets (forestEnds hn B) := by
  obtain ⟨x,ha,hb⟩ := hi
  obtain ⟨he,hA⟩ := has_trace.mp ha
  have hB := (has_trace.mp hb).2
  rcases x with ⟨i,k⟩
  rcases he with hk | hk
  · have eq : (i,k) = leftSite hn i := Prod.ext rfl (Fin.ext hk)
    rw [eq] at hA hB
    exact ⟨.a i,(forestEnds_left hn A i).mpr hA,(forestEnds_left hn B i).mpr hB⟩
  · have eq : (i,k) = rightSite hn i := Prod.ext rfl (Fin.ext (by
      change k.val = n-1
      change k.val+1 = n at hk
      omega))
    rw [eq] at hA hB
    exact ⟨.leaf i,(forestEnds_right hn A i).mpr hA,(forestEnds_right hn B i).mpr hB⟩

/-- Section 4: an arbitrary intersecting family of actual independent
q-sets in disjoint equal paths is at most the star at a specified right endpoint. -/
theorem forest_intersecting_bound {q : Nat} (hn : 4 ≤ n) (hq : 0 < q)
    (erasureBudget : n=4 ∨ 5*q ≤ m*n+3) (j : Fin m)
    (F : Set (ForestSite m n) → Prop)
    (hi : ∀ A B, A ∈ forestRank m n q → B ∈ forestRank m n q → F A → F B → Related Has A B)
    (endpointBudget : ∀ k, k < m → 2*m-k ≤ q → 4*(q-k-1)+1 ≤ m*(n-2)-k) :
    count (forestRank m n q) F ≤ count (forestRank m n q) (fun A => Has A (rightSite (by omega) j)) := by
  let U := setListing (forestSites m n)
  let orig := forestRank m n q
  let G := select orig F
  have hNor : orig.Nodup := nodup_select U.nodup _
  have hg : G.Nodup := nodup_select hNor _
  have gGood : TraceGood (traceWeight m n q (fun _ => True)) G := by
    refine ⟨hg,?_,?_⟩
    · intro A hA
      obtain ⟨hAr,_⟩ := mem_select.mp hA
      refine ⟨True.intro,?_⟩
      change 0 < count orig (fun B => trace (fun _ => True) B = A)
      have he : count orig (fun B => trace (fun _ => True) B = A) = count orig (fun B => B = A) :=
        count_congr (fun B _ => by rw [trace_all])
      rw [he,count_once hNor hAr]
      exact Nat.zero_lt_one
    · intro A hA B hB
      exact hi A B (mem_select.mp hA).1 (mem_select.mp hB).1 (mem_select.mp hA).2 (mem_select.mp hB).2
  obtain ⟨H,hH,hW⟩ := erase_to_endpoints hn hq erasureBudget _ (fun _ => True) rfl
    (fun _ _ => True.intro) G gGood
  have hG : total G (traceWeight m n q (fun _ => True)) = count orig F := by
    unfold traceWeight
    rw [← completion_mass U orig (trace (fun _ => True)) hg, ← count_length]
    exact count_congr (fun A hA => by
      rw [trace_all]
      exact ⟨fun h => (mem_select.mp h).2,fun hh => mem_select.mpr ⟨hA,hh⟩⟩)
  have hHM : total H (traceWeight m n q IsEndpoint) =
      count orig (fun A => trace IsEndpoint A ∈ H) := by
    unfold traceWeight
    rw [← completion_mass U orig (trace IsEndpoint) hH.1, ← count_length]
  have hfinal := forest_projected_bound hn j (fun A => trace IsEndpoint A ∈ H)
    (fun A B _ _ ha hb => endpoint_meets_of_trace (by omega) (hH.2.2 _ ha _ hb)) endpointBudget
  rw [hG,hHM] at hW
  exact Nat.le_trans hW hfinal

end Uniform.ForestErasure
