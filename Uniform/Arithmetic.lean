module

/- SPDX-License-Identifier: MIT -/
public import Init

@[expose] public section

namespace Uniform.Arithmetic

def ceilThird (n : Nat) : Nat := (n + 2) / 3

/-- The two independent-domination cases, with and without the centre. -/
def rankLimit (m ell : Nat) : Nat :=
  min (1 + m * ceilThird (ell - 1))
    (m * ceilThird ell + if ell % 3 = 0 then 1 else 0)

theorem rank_le_centre_case {m ell r : Nat} (h : 2 * r ≤ rankLimit m ell) :
    2 * r ≤ 1 + m * ceilThird (ell - 1) :=
  Nat.le_trans h (Nat.min_le_left _ _)

theorem rank_limit_mod_zero (m t : Nat) (ht : 1 ≤ t) :
    rankLimit m (3 * t) = m * t + 1 := by
  have ha : ceilThird (3 * t - 1) = t := by unfold ceilThird; omega
  have hb : ceilThird (3 * t) = t := by unfold ceilThird; omega
  have hz : (3 * t) % 3 = 0 := by omega
  simp [rankLimit, ha, hb, hz, Nat.add_comm]

theorem rank_limit_mod_one (m t : Nat) (hm : 1 ≤ m) :
    rankLimit m (3 * t + 1) = m * t + 1 := by
  have ha : ceilThird ((3 * t + 1) - 1) = t := by unfold ceilThird; omega
  have hb : ceilThird (3 * t + 1) = t + 1 := by unfold ceilThird; omega
  have hz : (3 * t + 1) % 3 ≠ 0 := by omega
  rw [rankLimit, ha, hb, if_neg hz, Nat.add_zero, Nat.mul_add, Nat.mul_one,
    Nat.min_eq_left (by omega), Nat.add_comm]

theorem rank_limit_mod_two (m t : Nat) :
    rankLimit m (3 * t + 2) = m * (t + 1) := by
  have ha : ceilThird ((3 * t + 2) - 1) = t + 1 := by unfold ceilThird; omega
  have hb : ceilThird (3 * t + 2) = t + 1 := by unfold ceilThird; omega
  have hz : (3 * t + 2) % 3 ≠ 0 := by omega
  rw [rankLimit, ha, hb, if_neg hz, Nat.add_zero]
  exact Nat.min_eq_right (by omega)

theorem depth_one_rank_empty {m r : Nat} (hr : 1 ≤ r)
    (h : 2 * r ≤ rankLimit m 1) : False := by
  have hc := rank_le_centre_case h
  change 2 * r ≤ 1 + m * 0 at hc
  omega

theorem depth_two_rank {m r : Nat} (h : 2 * r ≤ rankLimit m 2) : 2 * r ≤ m := by
  have he := rank_limit_mod_two m 0
  change rankLimit m 2 = m * 1 at he
  rw [he, Nat.mul_one] at h
  exact h

theorem depth_three_four_rank {m ell r : Nat} (hell : 3 ≤ ell ∧ ell ≤ 4)
    (h : 2 * r ≤ rankLimit m ell) : r ≤ m := by
  have hc := rank_le_centre_case h
  have hceil : ceilThird (ell - 1) = 1 := by unfold ceilThird; omega
  rw [hceil, Nat.mul_one] at hc
  omega

theorem short_depth_rank {m ell r : Nat} (hell : 5 ≤ ell ∧ ell ≤ 7)
    (h : 2 * r ≤ rankLimit m ell) : r ≤ m := by
  have hc := rank_le_centre_case h
  have hceil : ceilThird (ell - 1) = 2 := by unfold ceilThird; omega
  rw [hceil, Nat.mul_comm m 2] at hc
  omega

theorem depth_eight_rank {m r : Nat} (h : 2 * r ≤ rankLimit m 8) :
    2 * r ≤ 3 * m := by
  have hc := Nat.le_trans h (Nat.min_le_right
    (1 + m * ceilThird (8 - 1))
    (m * ceilThird 8 + if 8 % 3 = 0 then 1 else 0))
  change 2 * r ≤ m * 3 + 0 at hc
  omega

theorem long_path_ceiling {n : Nat} (hn : 8 ≤ n) : 5 * ceilThird n ≤ 2 * n := by
  unfold ceilThird
  omega

theorem endpoint_ceiling {n : Nat} (hn : 8 ≤ n) : 2 * ceilThird n + 2 ≤ n := by
  unfold ceilThird
  omega

/-- Doubled version of the centre-present long-path budget. -/
theorem long_present_budget {m ell r : Nat} (hell : 9 ≤ ell)
    (h : 2 * r ≤ rankLimit m ell) : 10 * r ≤ 2 * (m * (ell - 1)) + 5 := by
  have hc := rank_le_centre_case h
  have hp : 5 * (m * ceilThird (ell - 1)) ≤ 2 * (m * (ell - 1)) := by
    rw [Nat.mul_left_comm 5 m, Nat.mul_left_comm 2 m]
    exact Nat.mul_le_mul_left m (long_path_ceiling (n := ell - 1) (by omega))
  omega

/-- Common budget for centre erasure and the centre-absent path branch. -/
theorem centre_budget {m ell r : Nat} (hell : 5 ≤ ell)
    (h : 2 * r ≤ rankLimit m ell) : 5 * r ≤ m * ell + 3 := by
  by_cases hs : ell ≤ 7
  · have hr := short_depth_rank ⟨hell, hs⟩ h
    have hp := Nat.mul_le_mul_left m hell
    omega
  by_cases h8 : ell = 8
  · subst ell
    have hr := depth_eight_rank h
    omega
  have hp := long_present_budget (by omega) h
  have hm := Nat.mul_le_mul_left m (Nat.sub_le ell 1)
  omega

/-- The separate centre-present branch is sufficient away from depth eight. -/
theorem separate_present_budget {m ell r : Nat} (hell : 6 ≤ ell) (h8 : ell ≠ 8)
    (h : 2 * r ≤ rankLimit m ell) : 5 * (r - 1) ≤ m * (ell - 1) + 3 := by
  by_cases hs : ell ≤ 7
  · have hr := short_depth_rank (by omega) h
    have hp := Nat.mul_le_mul_left m (show 5 ≤ ell - 1 by omega)
    omega
  have hp := long_present_budget (by omega) h
  omega

/-- In the centre-absent branch, bounding by the centre case suffices. -/
theorem endpoint_rank_absent {m ell r : Nat} (h : 2 * r ≤ rankLimit m ell) :
    4 * r ≤ 2 * (m * ceilThird ell) + 2 := by
  have hc := rank_le_centre_case h
  have hceil : ceilThird (ell - 1) ≤ ceilThird ell := by unfold ceilThird; omega
  have hp := Nat.mul_le_mul_left m hceil
  omega

theorem endpoint_rank_present {m ell r : Nat} (h : 2 * r ≤ rankLimit m ell) :
    4 * (r - 1) ≤ 2 * (m * ceilThird (ell - 1)) + 2 := by
  have hc := rank_le_centre_case h
  omega

/-- Additive form of (5), avoiding truncated subtraction in the comparison. -/
theorem endpoint_budget_long {m n q k : Nat} (hn : 8 ≤ n)
    (hq : 4 * q ≤ 2 * (m * ceilThird n) + 2) :
    4 * q + 1 ≤ m * (n - 2) + 3 * k + 3 := by
  have hc : 2 * ceilThird n ≤ n - 2 := by
    have h := endpoint_ceiling hn
    omega
  have hp : 2 * (m * ceilThird n) ≤ m * (n - 2) := by
    rw [Nat.mul_left_comm 2 m]
    exact Nat.mul_le_mul_left m hc
  omega

theorem endpoint_budget_seven {m r k : Nat} (hr : 2 * r ≤ 3 * m)
    (hk : 2 * m ≤ (r - 1) + k) :
    4 * (r - 1) + 1 ≤ 5 * m + 3 * k + 3 := by omega

/-- The numerical hypotheses on the complementary layer allow the paper's (5). -/
theorem endpoint_budget_sub {m n q k : Nat} (h : 4 * q ≤ m * (n - 2) + 3 * k + 3)
    (hk : k ≤ m * (n - 2)) : 4 * (q - k) - 3 ≤ m * (n - 2) - k := by omega

/-- Arithmetic behind injections and same-state capacities at depth eight. -/
theorem depth_eight_candidates {m r : Nat} (h : 2 * r ≤ 3 * m) :
    4 * r ≤ 3 * (8 * m - 4 * r + 3) ∧
    2 * r + 18 ≤ 3 * (7 * m - 4 * r + 6) ∧
    4 * r + 18 ≤ 3 * (8 * m - 4 * r + 6) := by omega

theorem depth_eight_absent_flow {m r a : Nat} (h : 2 * r ≤ 3 * m)
    (ha : 8 * m - 4 * r + 3 ≤ a) :
    4 * r * (r - 1) ≤ 3 * (r - 1) * a := by
  have hlin : 4 * r ≤ 3 * a := by
    have hc := (depth_eight_candidates h).1
    omega
  calc
    4 * r * (r - 1) ≤ (3 * a) * (r - 1) := Nat.mul_le_mul_right _ hlin
    _ = 3 * (r - 1) * a := by ac_rfl

/-- In the centre-present branch, outgoing capacity is sufficient as soon
as the lower bound on twice the number of crossing pairs is available. -/
theorem depth_eight_present_flow {m r a p pairs : Nat} (h : 2 * r ≤ 3 * m)
    (ha : 7 * m - 4 * r + 6 ≤ a) (hp : 8 * m - 4 * r + 6 ≤ p)
    (hpair : p * (p - 3) ≤ 2 * pairs) :
    4 * r * (r - 1) ≤ 4 * r * a + 2 * pairs := by
  have hlinA : 2 * r ≤ 3 * a := by
    have hc := (depth_eight_candidates h).2.1
    omega
  have hlinP : 4 * r ≤ 3 * (p - 3) := by
    have hc := (depth_eight_candidates h).2.2
    omega
  have hrp : r ≤ p := by omega
  have hA : 8 * (r * r) ≤ 3 * (4 * r * a) := calc
    8 * (r * r) = (4 * r) * (2 * r) := by
      change (4 * 2) * (r * r) = (4 * r) * (2 * r)
      ac_rfl
    _ ≤ (4 * r) * (3 * a) := Nat.mul_le_mul_left _ hlinA
    _ = 3 * (4 * r * a) := by ac_rfl
  have hPairs : 4 * (r * r) ≤ 3 * (2 * pairs) := calc
    4 * (r * r) = r * (4 * r) := by ac_rfl
    _ ≤ p * (3 * (p - 3)) := Nat.mul_le_mul hrp hlinP
    _ = 3 * (p * (p - 3)) := by ac_rfl
    _ ≤ 3 * (2 * pairs) := Nat.mul_le_mul_left _ hpair
  have hCap : 4 * r * (r - 1) ≤ 4 * (r * r) := calc
    _ ≤ (4 * r) * r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by ac_rfl
  omega

/-- First even-arm witness where the direct seven-point-path budget fails. -/
theorem separate_present_obstruction :
    2 * 27 ≤ rankLimit 18 8 ∧ 7 * 18 < 5 * (27 - 1) - 3 := by decide

end Uniform.Arithmetic
