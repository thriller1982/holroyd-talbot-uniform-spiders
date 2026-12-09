module

/- SPDX-License-Identifier: MIT -/
public import Paired.Counting

@[expose] public section

namespace Uniform.Capacity

open PairSeat

/-- Finite weighted transfer: the matrix entries may encode parallel
transformations. Its row and column conditions refer to the same matrix. -/
theorem card_le_of_matrix {α β : Type} (sources : List α) (targets : List β)
    (K : Nat) (positive : 0 < K) (mass : α → β → Nat)
    (rows : ∀ a ∈ sources, K ≤ total targets (mass a))
    (columns : ∀ b ∈ targets, total sources (fun a => mass a b) ≤ K) :
    sources.length ≤ targets.length := by
  have hr := total_mono (f := fun _ => K)
    (g := fun a => total targets (mass a)) rows
  have hc := total_mono (f := fun b => total sources (fun a => mass a b))
    (g := fun _ => K) columns
  rw [total_const, total_comm sources targets mass] at hr
  rw [total_const] at hc
  apply Nat.le_of_mul_le_mul_left (c := K) _ positive
  simpa only [Nat.mul_comm K] using Nat.le_trans hr hc

/-- Each list entry is one episode, so repeated endpoints are allowed.
An episode may be given an arbitrary integral mass. -/
noncomputable def fibreMass {ι σ : Type} (edges : List ι)
    (endpoint : ι → σ) (weight : ι → Nat) (a : σ) : Nat :=
  total edges (fun e => indicator (endpoint e = a) * weight e)

theorem endpoint_total {ι σ : Type} {objects : List σ} (unique : objects.Nodup)
    (edges : List ι) (endpoint : ι → σ) (weight : ι → Nat)
    (covered : ∀ e ∈ edges, endpoint e ∈ objects) :
    total objects (fibreMass edges endpoint weight) = total edges weight := by
  unfold fibreMass
  rw [total_comm]
  apply total_congr_on
  intro e he
  rw [total_scale, ← count]
  have heq : count objects (fun x => endpoint e = x) = count objects (fun x => x = endpoint e) :=
    count_congr fun _ _ => eq_comm
  rw [heq, count_once unique (covered e he), Nat.one_mul]

theorem card_le_of_transfer {ι α β : Type} {sources : List α} {targets : List β}
    (source_unique : sources.Nodup) (target_unique : targets.Nodup)
    (edges : List ι) (source : ι → α) (target : ι → β) (weight : ι → Nat)
    (source_mem : ∀ e ∈ edges, source e ∈ sources)
    (target_mem : ∀ e ∈ edges, target e ∈ targets)
    (K : Nat) (positive : 0 < K)
    (row : ∀ a ∈ sources, K ≤ fibreMass edges source weight a)
    (column : ∀ b ∈ targets, fibreMass edges target weight b ≤ K) :
    sources.length ≤ targets.length := by
  have hl := total_mono (f := fun _ => K) row
  have hu := total_mono (g := fun _ => K) column
  rw [total_const, endpoint_total source_unique edges source weight source_mem] at hl
  rw [total_const, endpoint_total target_unique edges target weight target_mem] at hu
  apply Nat.le_of_mul_le_mul_left (c := K) _ positive
  simpa only [Nat.mul_comm K] using Nat.le_trans hl hu

/-- Integral scale for the depth-eight transfer; the three numerators
correspond to off→off, on→on, and on→off. -/
def depth8K (r : Nat) : Nat := 4 * (r * (r - 1))

theorem depth8K_pos {r : Nat} (hr : 2 ≤ r) : 0 < depth8K r := by
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))

theorem depth8_row_off {m r a : Nat} (hrange : 2 * r ≤ 3 * m)
    (ha : 8 * m + 3 ≤ a + 4 * r) :
    depth8K r ≤ 3 * (r - 1) * a := by
  have hh : 4 * r ≤ 3 * a := by omega
  have h := Nat.mul_le_mul_right (r - 1) hh
  simpa [depth8K, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- `2*c ≥ p*(p-3)` is the integral form of the nonadjacent-pair
lower bound. It is an incidence hypothesis, not a graph lemma. -/
theorem depth8_row_on {m r b p c : Nat} (hr : 2 ≤ r) (hrange : 2 * r ≤ 3 * m)
    (hb : 7 * m + 6 ≤ b + 4 * r)
    (hp : 8 * m + 6 ≤ p + 4 * r)
    (hc : p * (p - 3) ≤ 2 * c) :
    depth8K r ≤ 4 * r * b + 2 * c := by
  have hb' : 2 * (r - 1) ≤ 3 * b := by omega
  have hp' : 4 * r ≤ 3 * p := by omega
  have hpr : r - 1 ≤ p - 3 := by omega
  have hm := Nat.mul_le_mul_left (4 * r) hb'
  have hn := Nat.mul_le_mul hp' hpr
  have ho := Nat.mul_le_mul_left 3 hc
  have hs : 2 * depth8K r ≤ 3 * (4 * r * b) := by
    simpa [depth8K, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
  have ht : depth8K r ≤ 3 * (2 * c) := by
    calc
      depth8K r = (4 * r) * (r - 1) := by simp [depth8K, Nat.mul_assoc]
      _ ≤ (3 * p) * (p - 3) := hn
      _ = 3 * (p * (p - 3)) := by simp [Nat.mul_assoc]
      _ ≤ 3 * (2 * c) := ho
  omega

theorem depth8_column_off {r a c : Nat} (ha : a ≤ r)
    (hc : 2 * c ≤ r * (r - 1)) :
    3 * (r - 1) * a + 2 * c ≤ depth8K r := by
  have h := Nat.mul_le_mul_left (3 * (r - 1)) ha
  have he : 3 * (r - 1) * a ≤ 3 * (r * (r - 1)) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  unfold depth8K
  omega

theorem depth8_column_on {r b : Nat} (hb : b ≤ r - 1) :
    4 * r * b ≤ depth8K r := by
  simpa [depth8K, Nat.mul_assoc] using Nat.mul_le_mul_left (4 * r) hb

/-- Sections 4 and 5 both use this replacement bound. The parameter
`offset` is respectively 3 or 4; the inequalities are in additive
form so no argument can exploit truncated subtraction. -/
theorem card_le_of_replacement {α β : Type} (sources : List α) (targets : List β)
    (n q offset : Nat) (hq : 0 < q) (size : 5 * q ≤ n + offset)
    (inc : α → β → Nat)
    (rows : ∀ a ∈ sources, n + offset ≤ total targets (inc a) + 4 * q)
    (columns : ∀ b ∈ targets, total sources (fun a => inc a b) ≤ q) :
    sources.length ≤ targets.length :=
  card_le_of_matrix sources targets q hq inc (fun a ha => by
    have := rows a ha
    omega) columns

/-- All three depth-eight streams occur in one matrix. The row/column
equalities below follow from the stream support hypotheses; the
candidate and predecessor inequalities remain incidence obligations. -/
theorem depth8_card_le {α β : Type} (sources : List α) (targets : List β)
    (r m : Nat) (hr : 2 ≤ r) (range : 2 * r ≤ 3 * m)
    (sOn : α → Bool) (tOn : β → Bool)
    (off same cross : α → β → Nat) (pairs : α → Nat)
    (offS : ∀ a ∈ sources, ∀ b ∈ targets, sOn a = true → off a b = 0)
    (offT : ∀ a ∈ sources, ∀ b ∈ targets, tOn b = true → off a b = 0)
    (sameS : ∀ a ∈ sources, ∀ b ∈ targets, sOn a = false → same a b = 0)
    (sameT : ∀ a ∈ sources, ∀ b ∈ targets, tOn b = false → same a b = 0)
    (crossS : ∀ a ∈ sources, ∀ b ∈ targets, sOn a = false → cross a b = 0)
    (crossT : ∀ a ∈ sources, ∀ b ∈ targets, tOn b = true → cross a b = 0)
    (rowOff : ∀ a ∈ sources, sOn a = false → 8 * m + 3 ≤ total targets (off a) + 4 * r)
    (rowSame : ∀ a ∈ sources, sOn a = true → 7 * m + 6 ≤ total targets (same a) + 4 * r)
    (rowPairs : ∀ a ∈ sources, sOn a = true → 8 * m + 6 ≤ pairs a + 4 * r)
    (rowCross : ∀ a ∈ sources, sOn a = true →
      pairs a * (pairs a - 3) ≤ 2 * total targets (cross a))
    (colOff : ∀ b ∈ targets, tOn b = false → total sources (fun a => off a b) ≤ r)
    (colSame : ∀ b ∈ targets, tOn b = true → total sources (fun a => same a b) ≤ r - 1)
    (colCross : ∀ b ∈ targets, tOn b = false →
      2 * total sources (fun a => cross a b) ≤ r * (r - 1)) :
    sources.length ≤ targets.length := by
  let mass a b := off a b * (3 * (r - 1)) + same a b * (4 * r) + cross a b * 2
  have zero {γ : Type} (xs : List γ) (f : γ → Nat) (hz : ∀ x ∈ xs, f x = 0) :
      total xs f = 0 := by
    rw [total_congr_on hz, total_const, Nat.mul_zero]
  apply card_le_of_matrix sources targets (depth8K r) (depth8K_pos hr) mass
  · intro a ha
    unfold mass
    rw [total_add, total_add, total_scale, total_scale, total_scale]
    cases hs : sOn a
    · rw [zero targets (same a) (fun b hb => sameS a ha b hb hs),
        zero targets (cross a) (fun b hb => crossS a ha b hb hs)]
      simpa [Nat.mul_comm] using depth8_row_off range (rowOff a ha hs)
    · rw [zero targets (off a) (fun b hb => offS a ha b hb hs)]
      simpa [Nat.mul_comm] using depth8_row_on hr range (rowSame a ha hs)
        (rowPairs a ha hs) (rowCross a ha hs)
  · intro b hb
    unfold mass
    rw [total_add, total_add, total_scale, total_scale, total_scale]
    cases ht : tOn b
    · rw [zero sources (fun a => same a b) (fun a ha => sameT a ha b hb ht)]
      simpa [Nat.mul_comm] using depth8_column_off (colOff b hb ht) (colCross b hb ht)
    · rw [zero sources (fun a => off a b) (fun a ha => offT a ha b hb ht),
        zero sources (fun a => cross a b) (fun a ha => crossT a ha b hb ht)]
      simpa [Nat.mul_comm] using depth8_column_on (colSame b hb ht)

end Uniform.Capacity

