module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Templates

@[expose] public section

namespace PairSeat
open Config

def Arm.endSize : Arm → Nat
  | .ends => 2
  | .a | .leaf => 1
  | _ => 0

theorem profile_sum (A : Config m) :
    Profile A .empty + Profile A .middle + Profile A .single + Profile A .double = m := by
  unfold Profile count
  rw [← total_add, ← total_add, ← total_add]
  calc
    _ = total (indices m) (fun _ => 1) := by
      apply total_congr_on
      intro i _
      classical
      cases he : A.arm i <;> simp [he, indicator, Arm.shape]
    _ = m := (total_one (indices m)).trans (length_indices m)

theorem rank_profile (A : Config m) :
    A.rank = A.centre.toNat + (Profile A .middle + Profile A .single + Profile A .double * 2) := by
  unfold rank Profile count
  apply congrArg (fun z => A.centre.toNat + z)
  rw [← total_scale, ← total_add, ← total_add]
  apply total_congr_on
  intro i _
  classical
  cases he : A.arm i <;> simp [he, indicator, Arm.shape, Arm.size]

theorem endsize_profile (A : Config m) :
    total (indices m) (fun i => (A.arm i).endSize) = Profile A .single + Profile A .double * 2 := by
  unfold Profile count
  rw [← total_scale, ← total_add]
  apply total_congr_on
  intro i _
  classical
  cases he : A.arm i <;> simp [he, indicator, Arm.shape, Arm.endSize]

theorem count_endpoint_incidence (A : Config m) :
    count (pairIndices m) (fun i => (A.arm i.1).hasEnd i.2) = Profile A .single + Profile A .double * 2 := by
  rw [count_pairIndices, ← endsize_profile]
  unfold count
  rw [← total_add]
  apply total_congr_on
  intro i _
  classical
  cases he : A.arm i <;> simp [he, indicator, Arm.hasEnd, Arm.hasA, Arm.hasLeaf, Arm.endSize]

theorem rooted_double {A : Config m} (h : A.Independent) (hc : A.centre = true) :
    Profile A .double = 0 := by
  apply count_zero
  intro i _ hd
  have ha := h hc i
  cases he : A.arm i <;> simp [he, Arm.shape, Arm.hasA] at ha hd

theorem count_rooted_leaves {A : Config m} (h : A.Independent) (hc : A.centre = true) :
    count (indices m) (fun i => A.Has (.leaf i)) = Profile A .single := by
  apply count_congr
  intro i _
  have ha := h hc i
  cases he : A.arm i <;> simp [Has, he, Arm.shape, Arm.hasA, Arm.hasLeaf] at ha ⊢

theorem nonzero_endpoints {A : Config m} (h : A.EndpointMeets A) :
    0 < Profile A .single + Profile A .double * 2 := by
  obtain ⟨i, side, hi, _⟩ := endMeet_of_endpoint h
  rw [← count_endpoint_incidence, count_length]
  have hm : (i,side) ∈ select (pairIndices m) (fun p => (A.arm p.1).hasEnd p.2) :=
    mem_select.mpr ⟨mem_countingPair.mpr ⟨mem_indices i, Listing.bool.full side⟩, hi⟩
  cases he : (select (pairIndices m) (fun p => (A.arm p.1).hasEnd p.2)).length
  · have hh := PairSeat.list_nil_of_length_zero he
    rw [hh] at hm
    cases hm
  · omega

theorem chart_rank (g : Chart m) (A : Config m) : (g.apply A).rank = A.rank := by
  simp only [rank_profile, Chart.apply_centre, Chart.apply_profile]

def Arm.listing : Listing Arm where
  items := [.empty, .a, .b, .leaf, .ends]
  nodup := by decide
  full := by intro x; cases x <;> decide

def Config.listing (m : Nat) : Listing (Config m) :=
  (Listing.bool.prod (Arm.listing.functions m)).image
    (fun p => ⟨p.1,p.2⟩) (fun a => (a.centre,a.arm)) (fun _ => rfl) (fun _ => rfl)

abbrev Layer (m : Nat) := Bool × (Fin (m+1) × (Fin (m+1) × Fin (m+1)))

def layerListing (m : Nat) : Listing (Layer m) :=
  Listing.bool.prod ((Listing.fin (m+1)).prod ((Listing.fin (m+1)).prod (Listing.fin (m+1))))

theorem profile_bound (A : Config m) (s : Shape) : Profile A s ≤ m := by
  unfold Profile
  rw [count_length]
  exact Nat.le_trans List.filter_sublist.length_le (Nat.le_of_eq (length_indices m))

noncomputable def layer (A : Config m) : Layer m :=
  (A.centre, ⟨Profile A .double, Nat.lt_succ_of_le (profile_bound A _)⟩,
    ⟨Profile A .single, Nat.lt_succ_of_le (profile_bound A _)⟩,
    ⟨Profile A .middle, Nat.lt_succ_of_le (profile_bound A _)⟩)

theorem layer_eq {A B : Config m} (hc : A.centre = B.centre)
    (hd : Profile A .double = Profile B .double)
    (hs : Profile A .single = Profile B .single)
    (hb : Profile A .middle = Profile B .middle) : layer A = layer B := by
  apply Prod.ext hc
  apply Prod.ext (Fin.ext hd)
  exact Prod.ext (Fin.ext hs) (Fin.ext hb)

theorem layer_data {A B : Config m} (h : layer A = layer B) :
    A.centre = B.centre ∧ ∀ s, Profile A s = Profile B s := by
  have hc := congrArg (fun l : Layer m => l.1) h
  have hd := congrArg (fun l : Layer m => l.2.1.val) h
  have hs := congrArg (fun l : Layer m => l.2.2.1.val) h
  have hb := congrArg (fun l : Layer m => l.2.2.2.val) h
  change Profile A .double = Profile B .double at hd
  change Profile A .single = Profile B .single at hs
  change Profile A .middle = Profile B .middle at hb
  refine ⟨hc, fun s => ?_⟩
  cases s
  · have hA := profile_sum A
    have hB := profile_sum B
    omega
  · exact hb
  · exact hs
  · exact hd

theorem chart_layer (g : Chart m) (A : Config m) : layer (g.apply A) = layer A :=
  layer_eq (Chart.apply_centre _ _) (Chart.apply_profile _ _ _) (Chart.apply_profile _ _ _)
    (Chart.apply_profile _ _ _)

noncomputable def orbit (A : Config m) : List (Config m) :=
  select (Config.listing m).items (fun B => B.Independent ∧ layer B = layer A)

theorem orbit_mem {A B : Config m} : B ∈ orbit A ↔ B.Independent ∧ layer B = layer A := by
  rw [orbit, mem_select]
  exact ⟨And.right, fun h => ⟨(Config.listing m).full B, h⟩⟩

theorem orbit_nodup (A : Config m) : (orbit A).Nodup := nodup_select (Config.listing m).nodup _

theorem orbit_chart {A B : Config m} (g : Chart m) (hb : B ∈ orbit A) : g.apply B ∈ orbit A :=
  orbit_mem.mpr ⟨g.apply_independent (orbit_mem.mp hb).1, (chart_layer g B).trans (orbit_mem.mp hb).2⟩

theorem orbit_reindex (A : Config m) (g : Chart m) (p : Config m → Prop) :
    count (orbit A) (fun B => p (g.apply B)) = count (orbit A) p := by
  have hinj : ∀ B ∈ orbit A, ∀ C ∈ orbit A, g.apply B = g.apply C → B = C := by
    intro B _ C _ he
    have h := congrArg g.symm.apply he
    simpa only [Chart.apply_symm] using h
  have hp := perm_of_mem_iff (nodup_map_on _ (orbit_nodup A) hinj) (orbit_nodup A) (by
    intro B
    constructor
    · intro h
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h
      exact orbit_chart g hC
    · intro h
      have hB : g.apply (g.symm.apply B) = B := by
        simpa only [Chart.symm_symm] using Chart.apply_symm g.symm B
      exact List.mem_map.mpr ⟨g.symm.apply B, orbit_chart g.symm h, hB⟩)
  unfold count
  rw [← total_map (orbit A) g.apply (fun B => indicator (p B))]
  exact total_perm hp _

end PairSeat
