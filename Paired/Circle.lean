module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Finite

@[expose] public section

namespace PairSeat
namespace Circle

/-- Forward distance. The comparisons expose only linear arithmetic to the kernel proof. -/
def distance (a b : Fin n) : Nat :=
  if a.val ≤ b.val then b.val - a.val else n + b.val - a.val

def Contains (a : Fin n) (h : Nat) (x : Fin n) : Prop := distance a x < h

def Intersects (a b : Fin n) (u v : Nat) : Prop := ∃ x, Contains a u x ∧ Contains b v x

theorem distance_self (a : Fin n) : distance a a = 0 := by simp [distance]

theorem distance_lt (a b : Fin n) : distance a b < n := by
  have ha := a.isLt
  have hb := b.isLt
  unfold distance
  split <;> omega

theorem distance_inj_right {a x y : Fin n} (h : distance a x = distance a y) : x = y := by
  apply Fin.ext
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  unfold distance at h
  split at h <;> split at h <;> omega

theorem distance_inj_left {a x y : Fin n} (h : distance x a = distance y a) : x = y := by
  apply Fin.ext
  have ha := a.isLt
  have hx := x.isLt
  have hy := y.isLt
  unfold distance at h
  split at h <;> split at h <;> omega

theorem distance_add (a b c : Fin n) :
    distance a b + distance b c = distance a c ∨
    distance a b + distance b c = n + distance a c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold distance
  split <;> split <;> split <;> omega

theorem intersects_implies {a b : Fin n} {u v : Nat} (h : Intersects a b u v) :
    distance a b < u ∨ distance b a < v := by
  obtain ⟨x, hx, hy⟩ := h
  have ha := a.isLt
  have hb := b.isLt
  have hxx := x.isLt
  unfold Contains at hx hy
  unfold distance at hx hy ⊢
  split at hx <;> split at hy <;> split <;> split <;> omega

theorem count_intervals {xs : List (Fin n)} (hn : xs.Nodup) {h : Nat}
    (hh : 0 < h) (hbound : 2 * h ≤ n)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, Intersects a b h h) : xs.length ≤ h := by
  classical
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    let ys := a :: xs
    have hstart : ∀ x ∈ ys, distance a x < h ∨ distance x a < h :=
      fun x hx => intersects_implies (hi a (.head _) x hx)
    let code (x : Fin n) : Nat :=
      if distance a x < h then distance a x else h - distance x a
    have hb (x : Fin n) (hx : x ∈ ys) : code x < h := by
      unfold code
      split
      · assumption
      · rename_i hn
        have hr := (hstart x hx).resolve_left hn
        have hp : distance x a ≠ 0 := by
          intro he
          have hxa := distance_inj_left (a := a) (he.trans (distance_self a).symm)
          subst x
          exact hn (by simpa [distance_self] using hh)
        omega
    have opposite (x y : Fin n) (hx : x ∈ ys) (hy : y ∈ ys)
        (hxf : distance a x < h) (hyr : ¬ distance a y < h)
        (he : distance a x = h - distance y a) : False := by
      have hya := (hstart y hy).resolve_left hyr
      have hxy := intersects_implies (hi x hx y hy)
      have hdx := distance_lt y x
      have hdy := distance_lt x y
      have hd := distance_add y a x
      have heq : distance y x = h := by omega
      have hs := distance_add x y x
      rw [distance_self, heq] at hs
      omega
    have hcode (x y : Fin n) (hx : x ∈ ys) (hy : y ∈ ys) (he : code x = code y) : x = y := by
      unfold code at he
      split at he <;> rename_i hhx <;> split at he <;> rename_i hhy
      · exact distance_inj_right he
      · exact False.elim (opposite x y hx hy hhx hhy he)
      · exact False.elim (opposite y x hy hx hhy hhx he.symm)
      · have hx' := (hstart x hx).resolve_left hhx
        have hy' := (hstart y hy).resolve_left hhy
        exact distance_inj_left (a := a) (by omega)
    have hm := nodup_map_on code hn (fun x hx y hy => hcode x y hx hy)
    have hlen := length_le_of_subset hm (ys := List.range h) (fun u hu => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact List.mem_range.mpr (hb x hx))
    simpa using hlen

end Circle
end PairSeat
