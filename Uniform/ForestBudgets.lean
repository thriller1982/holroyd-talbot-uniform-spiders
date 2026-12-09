module

/- SPDX-License-Identifier: MIT -/
public import Uniform.Arithmetic
public import Uniform.Rank

@[expose] public section

namespace Uniform.ForestBudgets

open Arithmetic

def EndBudget (m n q : Nat) : Prop :=
  ∀ k, k < m → 2 * m - k ≤ q → 4 * (q - k - 1) + 1 ≤ m * (n - 2) - k

theorem endBudget_sparse {m n q : Nat} (h : q ≤ m) : EndBudget m n q := by
  intro k hk hq
  omega

theorem endBudget_from_additive {m n q : Nat} (hn : 3 ≤ n)
    (h : ∀ k, k < m → 2 * m - k ≤ q → 4 * q ≤ m * (n - 2) + 3 * k + 3) :
    EndBudget m n q := by
  intro k hk ht
  have h₀ := h k hk ht
  have h₁ : k ≤ m * (n - 2) := Nat.le_trans (Nat.le_of_lt hk) (by
    calc
      m = m * 1 := (Nat.mul_one _).symm
      _ ≤ m * (n - 2) := Nat.mul_le_mul_left _ (by omega))
  omega

theorem off_endBudget {m ell r : Nat} (h : 5 ≤ ell)
    (range : 2 * r ≤ rankLimit m ell) : EndBudget m ell r := by
  by_cases hlo : ell ≤ 7
  · exact endBudget_sparse (short_depth_rank ⟨h,hlo⟩ range)
  · apply endBudget_from_additive (by omega)
    intro k _ _
    have hb := endpoint_budget_long (n := ell) (k := k) (by omega) (endpoint_rank_absent range)
    omega

theorem on_endBudget {m ell r : Nat} (h : 5 ≤ ell)
    (range : 2 * r ≤ rankLimit m ell) : EndBudget m (ell - 1) (r - 1) := by
  by_cases hlo : ell ≤ 7
  · have hb := short_depth_rank ⟨h,hlo⟩ range
    exact endBudget_sparse (by omega)
  · by_cases h8 : ell = 8
    · subst ell
      apply endBudget_from_additive (by omega)
      intro k hk ht
      have hr := depth_eight_rank range
      have hb := endpoint_budget_seven (k := k) hr (by omega)
      change 4 * (r - 1) ≤ m * 5 + 3 * k + 3
      rw [Nat.mul_comm m 5]
      omega
    · apply endBudget_from_additive (by omega)
      intro k _ _
      have hb := endpoint_budget_long (n := ell - 1) (k := k) (by omega) (endpoint_rank_present range)
      omega

theorem on_slideBudget {m ell r : Nat} (h : 5 ≤ ell) (ne : ell ≠ 8)
    (range : 2 * r ≤ rankLimit m ell) : ell - 1 = 4 ∨ 5 * (r - 1) ≤ m * (ell - 1) + 3 := by
  by_cases h5 : ell = 5
  · omega
  · exact .inr (separate_present_budget (by omega) ne range)

theorem rank_limit_exact (m ell : Nat) : Arithmetic.rankLimit m ell = Uniform.minimumRank m ell := by
  classical
  by_cases he : ell % 3 = 0 <;>
    simp [Arithmetic.rankLimit,Uniform.minimumRank,PairSeat.indicator,he,
      Arithmetic.ceilThird,Uniform.ceilThird]

theorem range_budget {m ell r : Nat} (hm : 0 < m) (hl : 0 < ell)
    (range : InRange m ell r) : 2 * r ≤ Arithmetic.rankLimit m ell := by
  rw [rank_limit_exact]
  have H := (rankRange_iff_minimumRank hm hl).mp range
  omega

end Uniform.ForestBudgets
