module

public import Paired.Bound

@[expose] public section

namespace PairSeat
namespace Circle

/-- Two consecutive positions per cell, with the first position even. -/
def interleave (a : Fin n) (side : Bool) : Fin (2*n) :=
  ⟨2*a.val + (if side then 1 else 0), by
    have := a.isLt
    cases side <;> simp <;> omega⟩

def cell (p : Fin (2*n)) : Fin n :=
  ⟨p.val/2, by have := p.isLt; omega⟩

def parity (p : Fin (2*n)) : Bool := p.val % 2 == 1

@[simp] theorem cell_interleave (a : Fin n) (side : Bool) :
    cell (interleave a side) = a := by
  apply Fin.ext
  cases side <;> simp [cell,interleave] <;> omega

@[simp] theorem parity_interleave (a : Fin n) (side : Bool) :
    parity (interleave a side) = side := by
  cases side <;> simp [parity,interleave,Nat.mul_add_mod] <;> omega

theorem interleave_cell (p : Fin (2*n)) : interleave (cell p) (parity p) = p := by
  apply Fin.ext
  by_cases h : p.val % 2 = 1 <;> simp [interleave,cell,parity,h] <;> omega

def fullLocation (t i : Fin n) : Bool → Fin (2*n)
  | false => interleave i false
  | true => interleave (atDistance i t) true

theorem atDistance_comm (a b : Fin n) :
    atDistance a b = atDistance b a := by
  apply Fin.ext
  simp [atDistance,Nat.add_comm]

theorem fullLocation_injective (t : Fin n) {i j : Fin n} {u v : Bool}
    (h : fullLocation t i u = fullLocation t j v) : i = j ∧ u = v := by
  cases u <;> cases v
  · have hh := congrArg cell h
    simpa [fullLocation] using hh
  · have hh := congrArg parity h
    simp [fullLocation] at hh
  · have hh := congrArg parity h
    simp [fullLocation] at hh
  · have hh := congrArg cell h
    have he : atDistance i t = atDistance j t := by simpa [fullLocation] using hh
    rw [atDistance_comm i t, atDistance_comm j t] at he
    have hinv := congrArg (rotation t).inv he
    change (rotation t).inv ((rotation t).f i) = (rotation t).inv ((rotation t).f j) at hinv
    exact ⟨by simpa only [(rotation t).left] using hinv,rfl⟩

theorem fullLocation_surjective (t : Fin n) (p : Fin (2*n)) :
    ∃ i side, fullLocation t i side = p := by
  cases hs : parity p
  · exact ⟨cell p,false,by simpa only [fullLocation,hs] using interleave_cell p⟩
  · let i := (rotation t).inv (cell p)
    have hi : atDistance i t = cell p := calc
      _ = atDistance t i := atDistance_comm _ _
      _ = cell p := (rotation t).right _
    refine ⟨i,true,?_⟩
    rw [fullLocation,hi,← hs,interleave_cell]

theorem fullLocation_step (t i : Fin n) :
    distance (fullLocation t i false) (fullLocation t i true) = 2*t.val+1 := by
  have ht := t.isLt
  have hi := i.isLt
  simp only [fullLocation,distance,interleave,atDistance,Bool.false_eq_true,if_false,if_true,Nat.add_zero]
  split <;> split <;> omega

theorem fullLocation_pair (t i : Fin n) (a : Fin (2*n)) {k : Nat}
    (hk : k ≤ n) (ht : 2*t.val+1 ≤ n) :
    Contains a k (fullLocation t i false) ∧ Contains a k (fullLocation t i true) ↔
      distance a (interleave i false) + (2*t.val+1) < k := by
  have he := distance_add a (fullLocation t i false) (fullLocation t i true)
  rw [fullLocation_step] at he
  change distance a (interleave i false) + (2*t.val+1) =
      distance a (fullLocation t i true) ∨ distance a (interleave i false) + (2*t.val+1) =
      2*n + distance a (fullLocation t i true) at he
  change (distance a (interleave i false) < k ∧ distance a (fullLocation t i true) < k) ↔ _
  constructor
  · intro h
    -- If the arc contains both endpoints this far apart, the backward
    -- orientation is a priori possible when the offset is long.
    have hi := t.isLt
    rcases he with he | he
    · omega
    · omega
  · intro h
    rcases he with he | he <;> omega

theorem distance_interleave_even (a i : Fin n) :
    distance (interleave a false) (interleave i false) = 2 * distance a i := by
  have ha := a.isLt
  have hi := i.isLt
  simp only [distance, interleave,Bool.false_eq_true,if_false,Nat.add_zero]
  split <;> split <;> omega

theorem interleave_block (a i : Fin n) (side : Bool) (q : Nat) :
    Contains (interleave a false) (2*q) (interleave i side) ↔ Contains a q i := by
  have ha := a.isLt
  have hi := i.isLt
  cases side <;> simp only [Contains,distance,interleave,Bool.false_eq_true,if_false,if_true,Nat.add_zero] <;>
    split <;> split <;> omega

def nextCell (a : Fin n) : Fin n :=
  ⟨if a.val + 1 < n then a.val + 1 else 0, by
    have := a.isLt
    split <;> omega⟩

theorem distance_next_even (a : Fin n) :
    distance (interleave a true) (interleave (nextCell a) false) = 1 := by
  have ha := a.isLt
  simp only [distance,interleave,nextCell,Bool.false_eq_true,if_false,if_true,Nat.add_zero]
  split <;> split <;> omega

theorem distance_interleave_odd (a i : Fin n) :
    distance (interleave a true) (interleave i false) =
      1 + 2 * distance (nextCell a) i := by
  have he := distance_add (interleave a true) (interleave (nextCell a) false) (interleave i false)
  rw [distance_next_even, distance_interleave_even] at he
  have hi := distance_lt (nextCell a) i
  rcases he with he | he <;> omega

end Circle
end PairSeat
