module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Layer

@[expose] public section

namespace PairSeat
open Config Circle

theorem incidence_balance (O : List α) (U : List β) (p : α → β → Prop) (k f : Nat)
    (hO : ∀ a ∈ O, count U (p a) = k)
    (hU : ∀ b ∈ U, count O (fun a => p a b) = f) :
    U.length * f = O.length * k := by
  have ho := total_congr_on (xs := O) (f := fun a => count U (p a)) (g := fun _ => k) hO
  have hu := total_congr_on (xs := U) (f := fun b => count O (fun a => p a b)) (g := fun _ => f) hU
  rw [total_const] at ho hu
  exact hu.symm.trans ((total_comm O U (fun a b => indicator (p a b))).symm.trans ho)

theorem orbit_endpoint_count (A : Config m) (i j : Fin m) (side : Bool)
    (hc : A.centre = false ∨ side = true) :
    count (orbit A) (fun B => (B.arm i).hasEnd side) = count (orbit A) (fun B => B.Has (.leaf j)) := by
  let g : Chart m := ⟨Bijection.swap j i, fun _ => !side⟩
  have hinv : g.perm.inv j = i := by
    change (Bijection.swap j i).f j = i
    exact Bijection.swap_first j i
  rw [← orbit_reindex A g (fun B => B.Has (.leaf j))]
  apply count_congr
  intro B hB
  have hcentre := (layer_data (orbit_mem.mp hB).2).1
  change (B.arm i).hasEnd side ↔ ((g.apply B).arm j).hasEnd true
  change (B.arm i).hasEnd side ↔ ((B.arm (g.perm.inv j)).flipIf
    (if B.centre then false else !side)).hasEnd true
  rw [flipIf_end, hinv, hcentre]
  rcases hc with hnc | hs
  · cases side <;> simp [hnc]
  · subst side
    cases A.centre <;> rfl

theorem orbit_unrooted_star (A : Config m) (hc : A.centre = false) (j : Fin m) :
    (2*m) * count (orbit A) (fun B => B.Has (.leaf j)) =
      (orbit A).length * (Profile A .single + Profile A .double * 2) := by
  have h := incidence_balance (orbit A) (pairIndices m)
    (fun B u => (B.arm u.1).hasEnd u.2) (Profile A .single + Profile A .double * 2)
    (count (orbit A) (fun B => B.Has (.leaf j)))
    (fun B hB => by
      have hdata := (layer_data (orbit_mem.mp hB).2).2
      rw [count_endpoint_incidence, hdata .single, hdata .double])
    (fun u _ => orbit_endpoint_count A u.1 j u.2 (.inl hc))
  simpa only [length_pairIndices] using h

theorem orbit_rooted_star (A : Config m) (hc : A.centre = true) (j : Fin m) :
    m * count (orbit A) (fun B => B.Has (.leaf j)) = (orbit A).length * Profile A .single := by
  have h := incidence_balance (orbit A) (indices m) (fun B i => B.Has (.leaf i)) (Profile A .single)
    (count (orbit A) (fun B => B.Has (.leaf j)))
    (fun B hB => by
      have hdata := layer_data (orbit_mem.mp hB).2
      rw [count_rooted_leaves (orbit_mem.mp hB).1 (hdata.1.trans hc), hdata.2 .single])
    (fun i _ => orbit_endpoint_count A i j true (.inr rfl))
  simpa only [length_indices] using h

theorem orbit_sampling (A : Config m) (T : List τ) (f : τ → Config m) (k : Nat)
    (hO : ∀ t ∈ T, f t ∈ orbit A) (p : Config m → Prop)
    (hlocal : ∀ g : Chart m, count T (fun t => p (g.apply (f t))) ≤ k) :
    T.length * count (orbit A) p ≤ k * (orbit A).length := by
  have hn : 0 < (Chart.listing m).items.length := by
    have hm := (Chart.listing m).full Chart.identity
    cases he : (Chart.listing m).items.length
    · rw [PairSeat.list_nil_of_length_zero he] at hm
      cases hm
    · omega
  apply sample_bound (orbit_nodup A) hn (fun (g : Chart m) t => g.apply (f t))
    (fun g _ t ht => orbit_chart g (hO t ht)) _ p k (fun g _ => hlocal g)
  intro t _ B hB C hC
  have hb := orbit_mem.mp hB
  have hc := orbit_mem.mp hC
  have hd := layer_data (hb.2.trans hc.2.symm)
  obtain ⟨g, hg⟩ := Chart.profile_transport hb.1 hc.1 hd.1 hd.2
  exact Chart.uniform g hg

theorem profile_template_mem {A : Config m} (i : Fin m) (t b start stop : Nat)
    (colour : Fin m → Bool) (hs : start ≤ stop) (ht : stop ≤ t) (hm : t+b ≤ m)
    (hD : stop-start = Profile A .double) (hS : t-(stop-start) = Profile A .single)
    (hB : b = Profile A .middle) (hind : (template A.centre i t b start stop colour).Independent) :
    template A.centre i t b start stop colour ∈ orbit A := by
  have hp := template_profile A.centre i t b start stop colour hs ht hm
  exact orbit_mem.mpr ⟨hind, layer_eq rfl (hp.2.2.2.trans hD) (hp.2.2.1.trans hS) (hp.2.1.trans hB)⟩

theorem orbit_ekr {F : List (Config m)} {A : Config m} (hA : A ∈ F)
    {r : Nat} (hr : A.rank = r) (ha : A.Independent) (hm : 2*r ≤ m+1)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    count (orbit A) (fun B => B ∈ F) ≤ count (orbit A) (fun B => B.Has (.leaf j)) := by
  let d := Profile A .double
  let s := Profile A .single
  let b := Profile A .middle
  have hp : Profile A .empty + b + s + d = m := profile_sum A
  have hR : A.centre.toNat + (b+s+d*2) = r := (rank_profile A).symm.trans hr
  have hpos : 0 < s+d*2 := nonzero_endpoints (hinter A hA A hA)
  have hz : 0 < m := Nat.zero_lt_of_lt j.isLt
  by_cases hc : A.centre = true
  · have hd : d = 0 := rooted_double ha hc
    have hRc : 1 + (b+s+d*2) = r := by simpa [hc, Bool.toNat] using hR
    have hmem (i : Fin m) : rootSample s b i ∈ orbit A := by
      suffices h : template A.centre i s b 0 0 (fun _ => true) ∈ orbit A by
        simpa only [hc, rootSample] using h
      apply profile_template_mem i s b 0 0 (fun _ => true) (by omega) (by omega) (by omega)
        (by omega) (by omega) rfl
      rw [hc]
      exact template_independent _ _ _
    have h := orbit_sampling A (indices m) (rootSample s b) s (fun i _ => hmem i) (fun B => B ∈ F)
      (fun g => root_sample_bound (by omega) (by omega) _ (fun i l hi hl => by
        apply Chart.endpoint_witness g (A := rootSample s b i) (B := rootSample s b l) rfl
        exact hinter _ hi _ hl))
    have hstar := orbit_rooted_star A hc j
    rw [length_indices, Nat.mul_comm s] at h
    change m * count (orbit A) (fun B => B.Has (.leaf j)) = (orbit A).length * s at hstar
    rw [← hstar] at h
    exact Nat.le_of_mul_le_mul_left h hz
  · have hfalse : A.centre = false := Bool.eq_false_iff.mpr hc
    have hRc : b+s+d*2 = r := by simpa [hfalse, Bool.toNat] using hR
    have hstar := orbit_unrooted_star A hfalse j
    change (2*m) * count (orbit A) (fun B => B.Has (.leaf j)) = (orbit A).length * (s+d*2) at hstar
    suffices h : (2*m) * count (orbit A) (fun B => B ∈ F) ≤ (s+d*2) * (orbit A).length by
      rw [Nat.mul_comm (s+d*2), ← hstar] at h
      exact Nat.le_of_mul_le_mul_left h (by omega)
    by_cases hd : d = 0
    · have hmem (i : Fin m × Bool) : singleSample s b i.1 i.2 ∈ orbit A := by
        rw [singleSample, ← hfalse]
        apply profile_template_mem i.1 s b 0 0 _ (by omega) (by omega) (by omega)
          (by omega) (by omega) rfl
        rw [hfalse]
        intro he
        cases he
      have h := orbit_sampling A (pairIndices m) (fun i => singleSample s b i.1 i.2) s
        (fun i _ => hmem i) (fun B => B ∈ F)
        (fun g => single_sample_bound (by omega) (by omega) _ (fun i l hi hl => by
          apply Chart.endpoint_witness g (A := singleSample s b i.1 i.2) (B := singleSample s b l.1 l.2) rfl
          exact hinter _ hi _ hl))
      simpa only [length_pairIndices, hd, Nat.zero_mul, Nat.add_zero] using h
    · have hmem (i : Fin m × Bool) : mixedSample d s b i.1 i.2 ∈ orbit A := by
        cases hi : i.2 <;> simp only [mixedSample, hi, Bool.false_eq_true, if_false, if_true]
        · suffices h : template A.centre i.1 (d+s) b 0 d (fun _ => false) ∈ orbit A by
            simpa only [hfalse] using h
          apply profile_template_mem i.1 (d+s) b 0 d _ (by omega) (by omega) (by omega)
            (by omega) (by omega) rfl
          rw [hfalse]; intro he; cases he
        · suffices h : template A.centre i.1 (d+s) b s (d+s) (fun _ => true) ∈ orbit A by
            simpa only [hfalse] using h
          apply profile_template_mem i.1 (d+s) b s (d+s) _ (by omega) (by omega) (by omega)
            (by omega) (by omega) rfl
          rw [hfalse]; intro he; cases he
      have h := orbit_sampling A (pairIndices m) (fun i => mixedSample d s b i.1 i.2) (2*d+s)
        (fun i _ => hmem i) (fun B => B ∈ F)
        (fun g => mixed_sample_bound (by omega) (by omega) _ (fun i l hi hl => by
          have hcentre (u : Fin m × Bool) : (mixedSample d s b u.1 u.2).centre = false := by
            cases hu : u.2 <;> simp [mixedSample, hu, template]
          apply Chart.endpoint_witness g (A := mixedSample d s b i.1 i.2) (B := mixedSample d s b l.1 l.2)
            ((hcentre i).trans (hcentre l).symm)
          exact hinter _ hi _ hl))
      simpa only [length_pairIndices, Nat.mul_comm 2 d, Nat.add_comm (d*2) s] using h

end PairSeat
