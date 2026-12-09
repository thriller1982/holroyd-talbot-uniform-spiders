module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Model
public import Paired.Enumeration

@[expose] public section

namespace PairSeat
open Config

inductive Shape where
  | empty | middle | single | double
  deriving DecidableEq

def Arm.shape : Arm → Shape
  | .empty => .empty
  | .b => .middle
  | .a | .leaf => .single
  | .ends => .double

def Arm.flip : Arm → Arm
  | .a => .leaf
  | .leaf => .a
  | other => other

def Arm.flipIf (b : Bool) (state : Arm) : Arm := if b then state.flip else state

def Arm.hasEnd (state : Arm) (side : Bool) : Prop := if side then state.hasLeaf else state.hasA

@[simp] theorem flipIf_shape (b : Bool) (state : Arm) : (state.flipIf b).shape = state.shape := by
  cases state <;> cases b <;> rfl

theorem flipIf_end (b side : Bool) (state : Arm) :
    (state.flipIf b).hasEnd side ↔ state.hasEnd (b ^^ side) := by
  cases state <;> cases b <;> cases side <;> rfl

theorem flipIf_comp (state : Arm) (b c : Bool) :
    (state.flipIf c).flipIf b = state.flipIf (b ^^ c) := by
  cases state <;> cases b <;> cases c <;> rfl

noncomputable def Profile (A : Config m) (s : Shape) : Nat :=
  count (indices m) (fun i => (A.arm i).shape = s)

structure Chart (m : Nat) where
  perm : Bijection (Fin m)
  flips : Fin m → Bool

namespace Chart

def identity : Chart m := ⟨Bijection.identity, fun _ => false⟩

def symm (e : Chart m) : Chart m := ⟨e.perm.symm, fun i => e.flips (e.perm.f i)⟩

def compose (e g : Chart m) : Chart m :=
  ⟨e.perm.compose g.perm, fun i => e.flips i ^^ g.flips (e.perm.inv i)⟩

theorem compose_symm (e g : Chart m) : e.symm.compose (e.compose g) = g := by
  cases g with
  | mk gp gf =>
    have hp := Bijection.compose_symm e.perm gp
    have hf : (fun i => e.flips (e.perm.f i) ^^
        (e.flips (e.perm.f i) ^^ gf (e.perm.inv (e.perm.f i)))) = gf := by
      funext i
      rw [e.perm.left]
      cases e.flips (e.perm.f i) <;> cases gf i <;> rfl
    unfold compose symm
    change (Chart.mk (e.perm.symm.compose (e.perm.compose gp)) (fun i =>
      e.flips (e.perm.f i) ^^ (e.flips (e.perm.f i) ^^ gf (e.perm.inv (e.perm.f i))))) = Chart.mk gp gf
    rw [hp, hf]

theorem symm_symm (e : Chart m) : e.symm.symm = e := by
  cases e with
  | mk p f =>
    have hp : p.symm.symm = p := by cases p; rfl
    have hf : (fun i => f (p.f (p.inv i))) = f := funext (fun i => by rw [p.right])
    change Chart.mk p.symm.symm (fun i => f (p.f (p.inv i))) = Chart.mk p f
    rw [hp, hf]

noncomputable def listing (m : Nat) : Listing (Chart m) :=
  ((Bijection.finListing m).prod (Listing.bool.functions m)).image
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.perm,c.flips)) (fun _ => rfl) (fun _ => rfl)

def apply (e : Chart m) (A : Config m) : Config m :=
  ⟨A.centre, fun i => (A.arm (e.perm.inv i)).flipIf (if A.centre then false else e.flips i)⟩

@[simp] theorem apply_centre (e : Chart m) (A : Config m) : (e.apply A).centre = A.centre := rfl

theorem apply_compose (e g : Chart m) (A : Config m) :
    (e.compose g).apply A = e.apply (g.apply A) := by
  refine eq_of_centre_arm (show ((e.compose g).apply A).centre = (e.apply (g.apply A)).centre from rfl) ?_
  intro i
  change (A.arm (g.perm.inv (e.perm.inv i))).flipIf
      (if A.centre then false else e.flips i ^^ g.flips (e.perm.inv i)) =
    ((A.arm (g.perm.inv (e.perm.inv i))).flipIf (if A.centre then false else g.flips (e.perm.inv i))).flipIf
      (if A.centre then false else e.flips i)
  rw [flipIf_comp]
  cases A.centre <;> rfl

theorem apply_symm (e : Chart m) (A : Config m) : e.symm.apply (e.apply A) = A := by
  refine eq_of_centre_arm (show (e.symm.apply (e.apply A)).centre = A.centre from rfl) ?_
  intro i
  change ((A.arm (e.perm.inv (e.perm.f i))).flipIf (if A.centre then false else e.flips (e.perm.f i))).flipIf
    (if A.centre then false else e.flips (e.perm.f i)) = A.arm i
  rw [e.perm.left, flipIf_comp]
  cases A.centre <;> cases e.flips (e.perm.f i) <;> rfl

theorem apply_independent (e : Chart m) {A : Config m} (h : A.Independent) : (e.apply A).Independent := by
  intro hcentre i
  change A.centre = true at hcentre
  simpa [apply, hcentre, Arm.flipIf] using h hcentre (e.perm.inv i)

theorem apply_profile (e : Chart m) (A : Config m) (s : Shape) : Profile (e.apply A) s = Profile A s := by
  have h := (Listing.fin m).count_image e.perm.inv e.perm.f e.perm.right e.perm.left
    (fun i => (A.arm i).shape = s)
  unfold Profile
  change count (indices m) (fun i => (A.arm (e.perm.inv i)).shape = s) =
    count (indices m) (fun i => (A.arm i).shape = s) at h
  rw [← h]
  apply count_congr
  intro i _
  simp [apply]

theorem profile_transport {A B : Config m} (ha : A.Independent) (hb : B.Independent)
    (hc : A.centre = B.centre) (h : ∀ s, Profile A s = Profile B s) : ∃ e : Chart m, e.apply A = B := by
  obtain ⟨p, hp⟩ := finColourTransport (fun i => (B.arm i).shape) (fun i => (A.arm i).shape)
    (fun s => (h s).symm)
  let e : Chart m := ⟨p.symm, fun i => decide (A.arm (p.f i) ≠ B.arm i)⟩
  refine ⟨e, eq_of_centre_arm hc (fun i => ?_)⟩
  have hs := hp i
  have hai : A.centre = true → ¬ (A.arm (p.f i)).hasA := fun ht => ha ht _
  have hbi : A.centre = true → ¬ (B.arm i).hasA := fun ht => hb (hc.symm ▸ ht) _
  change (A.arm (p.f i)).flipIf
    (if A.centre then false else decide (A.arm (p.f i) ≠ B.arm i)) = B.arm i
  cases he : A.centre <;> cases hA : A.arm (p.f i) <;> cases hB : B.arm i <;>
    simp [he, hA, hB, Arm.shape, Arm.hasA, Arm.flipIf, Arm.flip] at hs hai hbi ⊢

theorem uniform {A B C : Config m} (e : Chart m) (he : e.apply B = C) :
    count (listing m).items (fun g => g.apply A = B) =
      count (listing m).items (fun g => g.apply A = C) := by
  have h := (listing m).count_image (fun g => e.compose g) (fun g => e.symm.compose g)
    (compose_symm e) (fun g => by simpa only [symm_symm] using compose_symm e.symm g)
    (fun g => g.apply A = C)
  rw [← h]
  apply count_congr
  intro g _
  rw [apply_compose, ← he]
  exact ⟨congrArg e.apply, fun h => by
    have h' := congrArg e.symm.apply h
    simpa only [apply_symm] using h'⟩

theorem endpoint_witness {A B : Config m} (e : Chart m) (hc : A.centre = B.centre)
    (hm : (e.apply A).EndpointMeets (e.apply B)) :
    ∃ i side, (A.arm i).hasEnd side ∧ (B.arm i).hasEnd side := by
  obtain ⟨v, hA, hB⟩ := hm
  cases v with
  | centre => exact False.elim hA
  | b _ => exact False.elim hA
  | a i =>
    change ((e.apply A).arm i).hasEnd false at hA
    change ((e.apply B).arm i).hasEnd false at hB
    simp only [apply, flipIf_end, ← hc] at hA hB
    exact ⟨e.perm.inv i, _, hA, hB⟩
  | leaf i =>
    change ((e.apply A).arm i).hasEnd true at hA
    change ((e.apply B).arm i).hasEnd true at hB
    simp only [apply, flipIf_end, ← hc] at hA hB
    exact ⟨e.perm.inv i, _, hA, hB⟩

end Chart
end PairSeat
