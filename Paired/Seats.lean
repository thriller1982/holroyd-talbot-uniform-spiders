module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Enumeration
public import Paired.PairedCircle

@[expose] public section

namespace PairSeat
namespace Circle

def atDistance (a u : Fin n) : Fin n :=
  ⟨if a.val + u.val < n then a.val + u.val else a.val + u.val - n, by
    have ha := a.isLt
    have hu := u.isLt
    split <;> omega⟩

theorem distance_atDistance (a u : Fin n) : distance a (atDistance a u) = u.val := by
  have ha := a.isLt
  have hu := u.isLt
  simp only [distance, atDistance]
  split <;> split <;> omega

def rotation (a : Fin n) : Bijection (Fin n) :=
  ⟨atDistance a, fun j => ⟨distance a j, distance_lt a j⟩,
    fun u => Fin.ext (distance_atDistance a u),
    fun _ => distance_inj_right (distance_atDistance _ _)⟩

theorem count_prefix {n k : Nat} (h : k ≤ n) :
    count (indices n) (fun i => i.val < k) = k := by
  rw [count_length]
  let inc (i : Fin k) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  have hp := perm_of_mem_iff (nodup_select (nodup_indices n) _) 
    (nodup_map_on inc (nodup_indices k) (fun a _ b _ he =>
      Fin.ext (congrArg (fun x : Fin n => x.val) he))) (by
      intro i
      constructor
      · intro hi
        exact List.mem_map.mpr ⟨⟨i.val, (mem_select.mp hi).2⟩, mem_indices _, rfl⟩
      · intro hi
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
        exact mem_select.mpr ⟨mem_indices _, j.isLt⟩)
  simpa using hp.length_eq

theorem count_arc (a : Fin n) {k : Nat} (h : k ≤ n) :
    count (indices n) (Contains a k) = k := by
  let e := rotation a
  have he := (Listing.fin n).count_image e.f e.inv e.left e.right (Contains a k)
  change count (indices n) (fun i => Contains a k (e.f i)) = count (indices n) (Contains a k) at he
  rw [← he]
  calc
    _ = count (indices n) (fun i => i.val < k) := by
      apply count_congr
      intro i _
      simp [Contains, e, rotation, distance_atDistance]
    _ = k := count_prefix h

theorem count_intersection_complement (xs : List α) (p q : α → Prop)
    (h : ∀ a ∈ xs, q a → p a) :
    count xs (fun a => p a ∧ ¬ q a) + count xs q = count xs p := by
  classical
  have h' := total_add xs (fun a => indicator (p a ∧ ¬ q a)) (fun a => indicator (q a))
  unfold count
  rw [← h']
  apply total_congr_on
  intro a ha
  by_cases hp : p a <;> by_cases hq : q a <;> simp [indicator, hp, hq]
  exact False.elim (hp (h a ha hq))

theorem count_band (a : Fin n) {u v : Nat} (h : u ≤ v) (hn : v ≤ n) :
    count (indices n) (fun x => u ≤ distance a x ∧ distance a x < v) = v-u := by
  have hh := count_intersection_complement (indices n) (Contains a v) (Contains a u)
    (fun x _ hx => Nat.lt_of_lt_of_le hx h)
  rw [count_arc a (Nat.le_trans h hn), count_arc a hn] at hh
  have he : count (indices n) (fun x => u ≤ distance a x ∧ distance a x < v) =
      count (indices n) (fun x => Contains a v x ∧ ¬ Contains a u x) := by
    apply count_congr
    intro x _
    unfold Contains
    omega
  omega

def seat (a : Fin n) (side : Bool) : Fin (2*n) :=
  ⟨if side then n + a.val else a.val, by have := a.isLt; cases side <;> simp <;> omega⟩

theorem seat_injective {a b : Fin n} {u v : Bool} (he : seat a u = seat b v) : a = b ∧ u = v := by
  have hv := congrArg Fin.val he
  have ha := a.isLt
  have hb := b.isLt
  cases u <;> cases v <;> simp [seat] at hv <;> (try omega) <;> exact ⟨Fin.ext (by omega), rfl⟩

theorem doubled_arc {n k : Nat} (hk : k ≤ n) {a p : Fin n} {u v : Bool} :
    Contains (seat a u) k (seat p v) ↔
      Contains a k p ∧ (if a.val ≤ p.val then v = u else v = !u) := by
  have ha := a.isLt
  have hp := p.isLt
  cases u <;> cases v <;> by_cases h : a.val ≤ p.val <;>
    simp [Contains, distance, seat, h] <;> (try split) <;> simp_all <;> omega

end Circle
end PairSeat
