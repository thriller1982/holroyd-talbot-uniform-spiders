module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Finite

@[expose] public section

namespace PairSeat

/-- The five independent states of the path on an arm after removing the centre. -/
inductive Arm where
  | empty | a | b | leaf | ends
  deriving DecidableEq, Repr

inductive Vertex (m : Nat) where
  | centre
  | a (i : Fin m)
  | b (i : Fin m)
  | leaf (i : Fin m)
  deriving DecidableEq, Repr

def Edge : Vertex m → Vertex m → Prop
  | .centre, .a _ => True
  | .a _, .centre => True
  | .a i, .b j => i = j
  | .b i, .a j => i = j
  | .b i, .leaf j => i = j
  | .leaf i, .b j => i = j
  | _, _ => False

def Arm.hasA : Arm → Prop
  | .a | .ends => True
  | _ => False

def Arm.hasLeaf : Arm → Prop
  | .leaf | .ends => True
  | _ => False

def Arm.size : Arm → Nat
  | .empty => 0
  | .ends => 2
  | _ => 1

def Arm.leafCount : Arm → Nat
  | .leaf | .ends => 1
  | _ => 0

structure Config (m : Nat) where
  centre : Bool
  arm : Fin m → Arm

namespace Config

def Has (A : Config m) : Vertex m → Prop
  | .centre => A.centre = true
  | .a i => (A.arm i).hasA
  | .b i => A.arm i = .b
  | .leaf i => (A.arm i).hasLeaf

def Independent (A : Config m) : Prop :=
  A.centre = true → ∀ i, ¬ (A.arm i).hasA

def rank (A : Config m) : Nat :=
  A.centre.toNat + total (indices m) (fun i => (A.arm i).size)

def leaves (A : Config m) : Nat := total (indices m) (fun i => (A.arm i).leafCount)

def Meets (A B : Config m) : Prop := ∃ v, A.Has v ∧ B.Has v

def Endpoint (A : Config m) : Vertex m → Prop
  | .a i => (A.arm i).hasA
  | .leaf i => (A.arm i).hasLeaf
  | _ => False

def EndpointMeets (A B : Config m) : Prop := ∃ v, A.Endpoint v ∧ B.Endpoint v

theorem independent_iff_edge (A : Config m) :
    A.Independent ↔ ∀ u v, A.Has u → A.Has v → ¬ Edge u v := by
  constructor
  · intro h u v hu hv he
    cases u <;> cases v <;> simp only [Edge] at he
    · exact h hu _ hv
    · exact h hv _ hu
    · subst_vars
      simp only [Has] at hu hv
      simp [hv, Arm.hasA] at hu
    · subst_vars
      simp only [Has] at hu hv
      simp [hu, Arm.hasA] at hv
    · subst_vars
      simp only [Has] at hu hv
      simp [hu, Arm.hasLeaf] at hv
    · subst_vars
      simp only [Has] at hu hv
      simp [hv, Arm.hasLeaf] at hu
  · intro h hc i ha
    exact h .centre (.a i) hc ha trivial

def update (A : Config m) (i : Fin m) (s : Arm) : Config m :=
  ⟨A.centre, fun j => if j = i then s else A.arm j⟩

@[simp] theorem update_at (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).arm i = s := by simp [update]

@[simp] theorem update_other (A : Config m) (i j : Fin m) (s : Arm) (h : j ≠ i) :
    (A.update i s).arm j = A.arm j := by simp [update, h]

theorem update_rank (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).rank + (A.arm i).size = A.rank + s.size := by
  have h := total_replace (f := fun j => (A.update i s |>.arm j).size)
    (g := fun j => (A.arm j).size) (nodup_indices m) (mem_indices i)
    (fun j hj => congrArg Arm.size (A.update_other i j s hj))
  simp only [update_at] at h
  unfold rank
  change A.centre.toNat + _ + _ = A.centre.toNat + _ + _
  omega

theorem update_leaves (A : Config m) (i : Fin m) (s : Arm) :
    (A.update i s).leaves + (A.arm i).leafCount = A.leaves + s.leafCount := by
  simpa only [leaves, update_at] using
    (total_replace (f := fun j => (A.update i s |>.arm j).leafCount)
      (g := fun j => (A.arm j).leafCount) (nodup_indices m) (mem_indices i)
      (fun j hj => congrArg Arm.leafCount (A.update_other i j s hj)))

theorem eq_of_centre_arm {A B : Config m} (hc : A.centre = B.centre)
    (ha : ∀ i, A.arm i = B.arm i) : A = B := by
  cases A; cases B
  cases hc; cases funext ha
  rfl

def ofSet (S : Vertex m → Prop) [DecidablePred S] : Config m :=
  ⟨decide (S .centre), fun i =>
    if S (.b i) then .b
    else if S (.a i) then if S (.leaf i) then .ends else .a
    else if S (.leaf i) then .leaf else .empty⟩

theorem has_ofSet (S : Vertex m → Prop) [DecidablePred S]
    (hS : ∀ u v, S u → S v → ¬ Edge u v) (v : Vertex m) :
    (ofSet S).Has v ↔ S v := by
  cases v with
  | centre => simp [Has, ofSet]
  | a i =>
    by_cases hb : S (.b i)
    · have ha : ¬ S (.a i) := fun h => hS (.a i) (.b i) h hb rfl
      simp [Has, ofSet, hb, ha, Arm.hasA]
    · by_cases ha : S (.a i) <;> by_cases hl : S (.leaf i) <;>
        simp [Has, ofSet, hb, ha, hl, Arm.hasA]
  | b i =>
    by_cases hb : S (.b i) <;> by_cases ha : S (.a i) <;>
      by_cases hl : S (.leaf i) <;> simp [Has, ofSet, hb, ha, hl]
  | leaf i =>
    by_cases hb : S (.b i)
    · have hl : ¬ S (.leaf i) := fun h => hS (.b i) (.leaf i) hb h rfl
      simp [Has, ofSet, hb, hl, Arm.hasLeaf]
    · by_cases ha : S (.a i) <;> by_cases hl : S (.leaf i) <;>
        simp [Has, ofSet, hb, ha, hl, Arm.hasLeaf]

end Config
end PairSeat
