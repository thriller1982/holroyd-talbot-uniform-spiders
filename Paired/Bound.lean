module

public import Paired.OrbitCounting

@[expose] public section

namespace PairSeat

/-- Inputs with only the two endpoints of each pair. The auxiliary centre and
middle state of the reused sampling model are not present. -/
def Pure (A : Config m) : Prop :=
  A.centre = false ∧ Profile A .middle = 0

noncomputable def seats (A : Config m) : Nat := Profile A .single + 2 * Profile A .double

theorem pure_independent {A : Config m} (h : Pure A) : A.Independent := by
  intro hc
  have hn := h.1
  simp [hn] at hc

theorem pure_rank {A : Config m} (h : Pure A) : A.rank = seats A := by
  simp [rank_profile, h.1, h.2, Bool.toNat, seats, Nat.mul_comm]

/-- Every intersecting family of pure paired-seat configurations in a layer
is at most the fixed leaf slice of that layer. -/
theorem pure_paired_bound {F : List (Config m)} {A : Config m}
    (hA : A ∈ F) (hp : Pure A) (hm : 2 * seats A ≤ m + 1)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    count (orbit A) (fun B => B ∈ F) ≤
      count (orbit A) (fun B => B.Has (.leaf j)) :=
  orbit_ekr hA (pure_rank hp) (pure_independent hp) hm hinter j

theorem pure_paired_ratio {F : List (Config m)} {A : Config m}
    (hA : A ∈ F) (hp : Pure A) (hm : 2 * seats A ≤ m + 1)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    (2*m) * count (orbit A) (fun B => B ∈ F) ≤ (orbit A).length * seats A := by
  have h := Nat.mul_le_mul_left (2*m) (pure_paired_bound hA hp hm hinter j)
  rw [orbit_unrooted_star A hp.1 j] at h
  simpa [seats, Nat.mul_comm] using h

end PairSeat

