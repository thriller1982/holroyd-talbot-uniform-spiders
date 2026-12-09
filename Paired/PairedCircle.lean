module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Circle

@[expose] public section

namespace PairSeat
namespace Circle

theorem small_dvd_zero {n : Nat} {z : Int} (hlo : -(n : Int) < z)
    (hhi : z < n) (hd : (n : Int) ∣ z) : z = 0 := by
  by_cases hp : 0 < z
  · have := Int.le_of_dvd hp hd
    omega
  · by_cases hn : z < 0
    · have hp' : 0 < -z := by omega
      have := Int.le_of_dvd hp' (Int.dvd_neg.mpr hd)
      omega
    · omega

theorem distance_congr (a b : Fin n) :
    (n : Int) ∣ (distance a b : Int) - ((b.val : Int) - a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold distance
  split
  · rw [show ((b.val - a.val : Nat) : Int) - ((b.val : Int) - a.val) = 0 by omega]
    exact Int.dvd_zero _
  · rw [show ((n + b.val - a.val : Nat) : Int) - ((b.val : Int) - a.val) = n by omega]
    exact Int.dvd_refl _

def BoundedDifference (a b : Fin n) (lo hi : Int) : Prop :=
  ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ (n : Int) ∣ z - ((b.val : Int) - a.val)

/-- A short cyclic difference interval bounds the combined size of its two nonempty sides. -/
theorem cross_interval_bound {X Y : List (Fin n)} (hx : X.Nodup) (hy : Y.Nodup)
    (hxne : X ≠ []) (hyne : Y ≠ []) {lo hi : Int}
    (hshort : 2 * (hi - lo) < n)
    (hd : ∀ a ∈ X, ∀ b ∈ Y, BoundedDifference a b lo hi) :
    X.length + Y.length ≤ (hi - lo + 2).toNat := by
  classical
  have hxatt : X.attach ≠ [] := by
    intro he
    apply hxne
    apply PairSeat.list_nil_of_length_zero
    rw [← List.length_attach (l := X), he]
    rfl
  have hyatt : Y.attach ≠ [] := by
    intro he
    apply hyne
    apply PairSeat.list_nil_of_length_zero
    rw [← List.length_attach (l := Y), he]
    rfl
  let TX := {a // a ∈ X}
  let TY := {b // b ∈ Y}
  obtain ⟨x₀, _, _⟩ := exists_least_int X.attach hxatt (fun _ => 0)
  obtain ⟨y₀, _, _⟩ := exists_least_int Y.attach hyatt (fun _ => 0)
  let off (a : TX) (b : TY) : Int := Classical.choose (hd _ a.property _ b.property)
  have spec (a : TX) (b : TY) : lo ≤ off a b ∧ off a b ≤ hi ∧
      (n : Int) ∣ off a b - ((b.val.val : Int) - a.val.val) :=
    Classical.choose_spec (hd _ a.property _ b.property)
  let LX (a : TX) : Int := off x₀ y₀ - off a y₀
  let LY (b : TY) : Int := off x₀ b
  have congrX (a : TX) : (n : Int) ∣ LX a - ((a.val.val : Int) - x₀.val.val) := by
    have h := Int.dvd_sub (spec x₀ y₀).2.2 (spec a y₀).2.2
    unfold LX
    rw [show off x₀ y₀ - off a y₀ - ((a.val.val : Int) - x₀.val.val) =
      (off x₀ y₀ - ((y₀.val.val : Int) - x₀.val.val)) -
      (off a y₀ - ((y₀.val.val : Int) - a.val.val)) by omega]
    exact h
  have injX (a a' : TX) (h : LX a = LX a') : a = a' := by
    have hdvd := Int.dvd_sub (congrX a) (congrX a')
    rw [show (LX a - ((a.val.val : Int) - x₀.val.val)) -
        (LX a' - ((a'.val.val : Int) - x₀.val.val)) = (a'.val.val : Int) - a.val.val by omega] at hdvd
    have ha := a.val.isLt
    have ha' := a'.val.isLt
    have he := small_dvd_zero (by omega) (by omega) hdvd
    exact Subtype.ext (Fin.ext (by omega))
  have injY (b b' : TY) (h : LY b = LY b') : b = b' := by
    have hdvd := Int.dvd_sub (spec x₀ b).2.2 (spec x₀ b').2.2
    change off x₀ b = off x₀ b' at h
    rw [show (off x₀ b - ((b.val.val : Int) - x₀.val.val)) -
        (off x₀ b' - ((b'.val.val : Int) - x₀.val.val)) = (b'.val.val : Int) - b.val.val by omega] at hdvd
    have hb := b.val.isLt
    have hb' := b'.val.isLt
    have he := small_dvd_zero (by omega) (by omega) hdvd
    exact Subtype.ext (Fin.ext (by omega))
  have diff (a : TX) (b : TY) : LY b - LX a = off a b := by
    have he := Int.dvd_sub (Int.dvd_sub (spec x₀ b).2.2 (congrX a)) (spec a b).2.2
    rw [show (off x₀ b - ((b.val.val : Int) - x₀.val.val)) -
        (LX a - ((a.val.val : Int) - x₀.val.val)) -
        (off a b - ((b.val.val : Int) - a.val.val)) = LY b - LX a - off a b by
      unfold LY; omega] at he
    have h₁ := spec x₀ b
    have h₂ := spec x₀ y₀
    have h₃ := spec a y₀
    have h₄ := spec a b
    dsimp [LY, LX] at he ⊢
    have hz := small_dvd_zero (by omega) (by omega) he
    omega
  obtain ⟨a₀, _, amin⟩ := exists_least_int X.attach hxatt LX
  obtain ⟨b₀, hb₀, bmin⟩ := exists_least_int Y.attach hyatt LY
  let enc (a : TX) (b : TY) : Nat := (LY b - LX a - lo).toNat
  have enc_value (a : TX) (b : TY) : (enc a b : Int) = LY b - LX a - lo := by
    have hh := (spec a b).1
    rw [← diff] at hh
    exact Int.toNat_of_nonneg (by omega)
  have enc_bound (a : TX) (b : TY) : enc a b < (hi - lo + 1).toNat := by
    have hh := (spec a b).2.1
    have hl := (spec a b).1
    have he := enc_value a b
    rw [diff] at he
    omega
  let A := X.attach.map (fun a => enc a b₀)
  let B := (Y.attach.erase b₀).map (fun b => enc a₀ b)
  have dA : A.Nodup := nodup_map_on _ (nodup_attach hx) (fun a _ a' _ he => by
    have h₁ := enc_value a b₀
    have h₂ := enc_value a' b₀
    exact injX a a' (by omega))
  have dB : B.Nodup := nodup_map_on _ ((nodup_attach hy).erase _) (fun b _ b' _ he => by
    have h₁ := enc_value a₀ b
    have h₂ := enc_value a₀ b'
    exact injY b b' (by omega))
  have dAB : (A ++ B).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨dA, dB, ?_⟩
    intro u hu v hv he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    have hne := ((nodup_attach hy).mem_erase_iff.mp hb).1
    have hge := amin a ha
    have hgt : LY b₀ < LY b := by
      have h := bmin b (List.mem_attach _ _)
      have hn : LY b ≠ LY b₀ := fun he => hne (injY _ _ he)
      omega
    have h₁ := enc_value a b₀
    have h₂ := enc_value a₀ b
    omega
  have hn := length_le_of_subset dAB (ys := List.range (hi - lo + 1).toNat) (fun x hx => by
    apply List.mem_range.mpr
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact enc_bound a b₀
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact enc_bound a₀ b)
  simp only [A, B, List.length_append, List.length_map, List.length_erase_of_mem hb₀,
    List.length_attach, List.length_range] at hn
  have hpos : 0 < Y.length := by
    cases h : Y.length
    · exact False.elim (hyne (PairSeat.list_nil_of_length_zero h))
    · omega
  have hlo := (spec x₀ y₀).1
  have hhi := (spec x₀ y₀).2.1
  have hlx : X.attach.length = X.length := List.length_attach
  omega

def Positive (d s : Nat) (i p : Fin n) (side : Bool) : Prop :=
  Contains i (d + s) p ∧ (Contains i d p ∨ side = false)

def Negative (d s : Nat) (i p : Fin n) (side : Bool) : Prop :=
  Contains i (d + s) p ∧ (s ≤ distance i p ∨ side = true)

theorem template_cross {a b : Fin n} {d s : Nat}
    (h : ∃ p side, Positive d s a p side ∧ Negative d s b p side) :
    BoundedDifference a b (1 - ((d + s : Nat) : Int)) ((d : Int) - 1) := by
  obtain ⟨p, side, ⟨hP, hP'⟩, ⟨hM, hM'⟩⟩ := h
  refine ⟨(distance a p : Int) - distance b p, ?_, ?_, ?_⟩
  · unfold Contains at hP hM
    omega
  · unfold Contains at hP hM hP'
    cases side <;> simp at hP' hM' <;> omega
  · have hh := Int.dvd_sub (distance_congr a p) (distance_congr b p)
    rw [show (distance a p : Int) - distance b p - ((b.val : Int) - a.val) =
      ((distance a p : Int) - ((p.val : Int) - a.val)) -
      ((distance b p : Int) - ((p.val : Int) - b.val)) by omega]
    exact hh

theorem paired_template_bound {d s : Nat} (hd : 0 < d) (hn : 2 * (2 * d + s) ≤ n + 1)
    {X Y : List (Fin n)} (hx : X.Nodup) (hy : Y.Nodup)
    (hP : ∀ a ∈ X, ∀ b ∈ X, ∃ p side, Positive d s a p side ∧ Positive d s b p side)
    (hM : ∀ a ∈ Y, ∀ b ∈ Y, ∃ p side, Negative d s a p side ∧ Negative d s b p side)
    (hC : ∀ a ∈ X, ∀ b ∈ Y, ∃ p side, Positive d s a p side ∧ Negative d s b p side) :
    X.length + Y.length ≤ 2 * d + s := by
  have hbound : 2 * (d + s) ≤ n := by omega
  by_cases hxne : X = []
  · subst X
    have h := count_intervals hy (h := d + s) (by omega) hbound (fun a ha b hb => by
      obtain ⟨p, _, hm₁, hm₂⟩ := hM a ha b hb
      exact ⟨p, hm₁.1, hm₂.1⟩)
    simp only [List.length_nil, Nat.zero_add]
    omega
  · by_cases hyne : Y = []
    · subst Y
      have h := count_intervals hx (h := d + s) (by omega) hbound (fun a ha b hb => by
        obtain ⟨p, _, hp₁, hp₂⟩ := hP a ha b hb
        exact ⟨p, hp₁.1, hp₂.1⟩)
      simp only [List.length_nil, Nat.add_zero]
      omega
    · have h := cross_interval_bound hx hy hxne hyne (by omega)
        (fun a ha b hb => template_cross (hC a ha b hb))
      omega

end Circle
end PairSeat
