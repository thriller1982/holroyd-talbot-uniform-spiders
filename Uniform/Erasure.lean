module

/- SPDX-License-Identifier: MIT -/
/- Finite shift and weight lemmas adapted from holroyd-talbot-depth5 (MIT), thriller1982. -/
public import Paired.Enumeration

@[expose] public section

namespace Uniform.Erasure
open PairSeat

def Related (has : α → ν → Prop) (A B : α) : Prop := ∃ v, has A v ∧ has B v

def Stable (F : List α) (eligible : α → Prop) (move : α → α) : Prop :=
  ∀ A ∈ F, eligible A → move A ∈ F

noncomputable def imageAt (F : List α) (eligible : α → Prop) (move : α → α) (A : α) : α := by
  classical
  exact if eligible A ∧ move A ∉ F then move A else A

noncomputable def shift (F : List α) (eligible : α → Prop) (move : α → α) : List α :=
  F.map (imageAt F eligible move)

theorem shift_nodup {F : List α} {eligible : α → Prop} {move : α → α}
    (hF : F.Nodup) (hinj : ∀ A B, eligible A → eligible B → move A = move B → A = B) :
    (shift F eligible move).Nodup := by
  classical
  apply nodup_map_on _ hF
  intro A hA B hB he
  simp only [imageAt] at he
  split at he <;> rename_i ha <;> split at he <;> rename_i hb
  · exact hinj A B ha.1 hb.1 he
  · exact False.elim (ha.2 (he ▸ hB))
  · exact False.elim (hb.2 (he.symm ▸ hA))
  · exact he

theorem shift_valid {F : List α} {valid eligible : α → Prop} {move : α → α}
    (hv : ∀ A ∈ F, valid A) (hm : ∀ A ∈ F, eligible A → valid (move A)) :
    ∀ A ∈ shift F eligible move, valid A := by
  intro B hB
  rcases List.mem_map.mp hB with ⟨A,hA,rfl⟩
  unfold imageAt
  split
  · rename_i h; exact hm A hA h.1
  · exact hv A hA

theorem shift_mass {F : List α} {eligible : α → Prop} {move : α → α} (w : α → Nat)
    (hm : ∀ A ∈ F, eligible A → w A ≤ w (move A)) :
    total F w ≤ total (shift F eligible move) w := by
  rw [shift, total_map]
  apply total_mono
  intro A hA
  unfold imageAt
  split
  · rename_i h; exact hm A hA h.1
  · exact Nat.le_refl _

theorem shift_potential {F : List α} {eligible : α → Prop} {move : α → α} (bad : α → Nat)
    (hn : ¬ Stable F eligible move)
    (hm : ∀ A ∈ F, eligible A → bad (move A) < bad A) :
    total (shift F eligible move) bad < total F bad := by
  classical
  rw [shift, total_map]
  apply total_lt
  · intro A hA
    unfold imageAt
    split
    · rename_i h; exact Nat.le_of_lt (hm A hA h.1)
    · exact Nat.le_refl _
  · have hh : ∃ A ∈ F, eligible A ∧ move A ∉ F := by
      apply Classical.byContradiction
      intro hl
      apply hn
      intro A hA he
      apply Classical.byContradiction
      intro hno
      exact hl ⟨A,hA,he,hno⟩
    obtain ⟨A,hA,he,hnm⟩ := hh
    exact ⟨A,hA,by simpa [imageAt, he, hnm] using hm A hA he⟩

theorem shift_intersects {has : α → ν → Prop} {F : List α}
    {eligible : α → Prop} {move : α → α} (src dst : ν)
    (hF : ∀ A ∈ F, ∀ B ∈ F, Related has A B)
    (hE : ∀ A ∈ F, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v)) :
    ∀ A ∈ shift F eligible move, ∀ B ∈ shift F eligible move, Related has A B := by
  classical
  have one {A B : α} (hA : A ∈ F) (hB : B ∈ F) (he : eligible A)
      (hs : eligible B → move B ∈ F) : Related has (move A) B := by
    by_cases hdst : has B dst
    · exact ⟨dst,(hmove A hA he dst).mpr (.inl rfl),hdst⟩
    by_cases hsrc : has B src
    · have hBE := (hE B hB).mpr ⟨hsrc, hdst⟩
      obtain ⟨v,hvA,hvB⟩ := hF A hA (move B) (hs hBE)
      rcases (hmove B hB hBE v).mp hvB with h | h
      · exact False.elim ((hE A hA).mp he |>.2 (h ▸ hvA))
      · exact ⟨v,(hmove A hA he v).mpr (.inr ⟨h.1,hvA⟩),h.2⟩
    · obtain ⟨v,hvA,hvB⟩ := hF A hA B hB
      exact ⟨v,(hmove A hA he v).mpr (.inr ⟨fun h => hsrc (h ▸ hvB),hvA⟩),hvB⟩
  intro F1 hF1 F2 hF2
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hF1
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hF2
  simp only [imageAt]
  split <;> rename_i ha <;> split <;> rename_i hb
  · exact ⟨dst,(hmove A hA ha.1 dst).mpr (.inl rfl),(hmove B hB hb.1 dst).mpr (.inl rfl)⟩
  · exact one hA hB ha.1 (fun h => Classical.byContradiction fun hn => hb ⟨h,hn⟩)
  · obtain ⟨v,hvB,hvA⟩ := one hB hA hb.1
      (fun h => Classical.byContradiction fun hn => ha ⟨h,hn⟩)
    exact ⟨v,hvA,hvB⟩
  · exact hF A hA B hB

/-- Iterate possibly different shifts while a natural-valued potential decreases. -/
theorem stabilize {good : List α → Prop} {closed : List α → Prop} (w bad : α → Nat)
    (hstep : ∀ F, good F → ¬ closed F →
      ∃ G, good G ∧ total F w ≤ total G w ∧ total G bad < total F bad)
    {F : List α} (hF : good F) :
    ∃ G, good G ∧ closed G ∧ total F w ≤ total G w := by
  let motive : Nat → Prop := fun n => ∀ H, total H bad = n → good H →
    ∃ G, good G ∧ closed G ∧ total H w ≤ total G w
  have all (n : Nat) : motive n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H hh hg
      by_cases hc : closed H
      · exact ⟨H,hg,hc,Nat.le_refl _⟩
      · obtain ⟨J,hJ,hwt,hdec⟩ := hstep H hg hc
        obtain ⟨G,hG,hC,hW⟩ := ih (total J bad) (hh ▸ hdec) J rfl hJ
        exact ⟨G,hG,hC,Nat.le_trans hwt hW⟩
  exact all (total F bad) F rfl hF


/-- Admissibility for a finite nonnegative weighted intersection problem. -/
def WeightedGood {α : Type} (inter : α → α → Prop) (valid : α → Prop)
    (w : α → Nat) (F : List α) : Prop :=
  F.Nodup ∧ (∀ a ∈ F, valid a ∧ 0 < w a) ∧ (∀ a ∈ F, ∀ b ∈ F, inter a b)

private theorem attain_bounded_nat (p : Nat → Prop) (hzero : p 0) (N : Nat)
    (hb : ∀ n, p n → n ≤ N) : ∃ n, p n ∧ ∀ k, p k → k ≤ n := by
  induction N with
  | zero => exact ⟨0, hzero, hb⟩
  | succ N ih =>
    classical
    by_cases h : p (N + 1)
    · exact ⟨N + 1, h, hb⟩
    · apply ih
      intro k hk
      have hle := hb k hk
      have hne : k ≠ N + 1 := fun e => h (e ▸ hk)
      omega

private theorem le_total_of_mem {xs : List α} {a : α} (ha : a ∈ xs) (w : α → Nat) :
    w a ≤ total xs w := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ha with e | h
    · rw [e]; omega
    · have h' := ih h
      omega

/-- Finite admissible families have a maximum total integer weight. -/
theorem weighted_maximum {α : Type} (U : Listing α) (inter : α → α → Prop)
    (valid : α → Prop) (w : α → Nat) :
    ∃ F, WeightedGood inter valid w F ∧
      ∀ F', WeightedGood inter valid w F' → total F' w ≤ total F w := by
  let p := fun n => ∃ F, WeightedGood inter valid w F ∧ total F w = n
  have hzero : p 0 := ⟨[], by simp [WeightedGood], rfl⟩
  have hb (n : Nat) (hn : p n) : n ≤ U.items.length * total U.items w := by
    obtain ⟨F, hF, rfl⟩ := hn
    have hc := length_le_of_subset hF.1 (fun a _ => U.full a)
    have hw : total F w ≤ total F (fun _ => total U.items w) :=
      total_mono fun a _ => le_total_of_mem (U.full a) w
    rw [total_const] at hw
    exact Nat.le_trans hw (Nat.mul_le_mul_right _ hc)
  obtain ⟨n, ⟨F, hF, rfl⟩, h⟩ := attain_bounded_nat p hzero _ hb
  exact ⟨F, hF, fun G hG => h _ ⟨G, hG, rfl⟩⟩

/-- Partition the total mass of a list into a selected part and its complement. -/
private theorem total_partition (F : List α) (p : α → Prop) (w : α → Nat) :
    total (select F p) w + total (select F (fun a => ¬ p a)) w = total F w := by
  classical
  rw [total_select, total_select, ← total_add]
  apply total_congr_on
  intro a _
  by_cases h : p a <;> simp [indicator, h]

private theorem same_other_bool {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Every maximum admissible family already has intersecting erasures if conflicts
are bichromatic and deletion strictly increases weight. The union of the heavier
side of all nonisolated conflict vertices and its erasures replaces the lighter side. -/
theorem erase_meets_of_maximum {α : Type} (F : List α) (w : α → Nat)
    (inter : α → α → Prop) (has : α → Prop) (erase : α → α)
    (side : α → Bool) (valid : α → Prop)
    (hF : WeightedGood inter valid w F)
    (hsym : ∀ a b, inter a b → inter b a)
    (hnot : ∀ a, ¬ has (erase a))
    (hfixed : ∀ a, ¬ has a → erase a = a)
    (hreduce : ∀ a b, ¬ has b → inter a b → inter (erase a) b)
    (hmon : ∀ a b, inter a (erase b) → inter a b)
    (hinj : ∀ a b, has a → has b → erase a = erase b → a = b)
    (hervalid : ∀ a ∈ F, has a → valid (erase a))
    (hbichrom : ∀ a ∈ F, ∀ b ∈ F, ¬ inter (erase a) (erase b) → side a ≠ side b)
    (hstrict : ∀ a ∈ F, has a → w a < w (erase a))
    (hmax : ∀ F', WeightedGood inter valid w F' → total F' w ≤ total F w) :
    ∀ a ∈ F, ∀ b ∈ F, inter (erase a) (erase b) := by
  classical
  intro a ha b hb
  apply Classical.byContradiction
  intro hab
  let incident := fun x => ∃ y ∈ F, ¬ inter (erase x) (erase y)
  let bucket := fun s : Bool => select F (fun x => incident x ∧ side x = s)
  have hside := hbichrom a ha b hb hab
  have hinA : incident a := ⟨b, hb, hab⟩
  have hinB : incident b := ⟨a, ha, fun hh => hab (hsym _ _ hh)⟩
  have mem_bucket {s : Bool} {x : α} : x ∈ bucket s ↔ x ∈ F ∧ incident x ∧ side x = s :=
    mem_select
  have live {x : α} (hx : x ∈ F) (hi : incident x) : has x := by
    apply Classical.byContradiction
    intro hh
    obtain ⟨y, hy, he⟩ := hi
    have H := hreduce y x hh (hF.2.2 y hy x hx)
    apply he
    rw [hfixed x hh]
    exact hsym _ _ H
  have no_old {x : α} (hi : incident x) : erase x ∉ F := by
    intro hx
    obtain ⟨y, hy, he⟩ := hi
    exact he (hsym _ _ (hreduce y (erase x) (hnot x) (hF.2.2 y hy _ hx)))
  have nonempty (s : Bool) : ∃ x, x ∈ bucket s := by
    by_cases h : side a = s
    · exact ⟨a, mem_bucket.mpr ⟨ha, hinA, h⟩⟩
    · have hb' : side b = s := same_other_bool hside h
      exact ⟨b, mem_bucket.mpr ⟨hb, hinB, hb'⟩⟩
  have exchange (s t : Bool) (hst : s ≠ t) (hheavy : total (bucket t) w ≤ total (bucket s) w) :
      False := by
    let X := bucket s
    let Y := bucket t
    let K := select F (fun x => ¬ (incident x ∧ side x = t))
    let J := X.map erase ++ K
    have hx {x : α} (h : x ∈ X) := mem_bucket.mp h
    have hk {x : α} : x ∈ K ↔ x ∈ F ∧ ¬ (incident x ∧ side x = t) := mem_select
    have hXn : X.Nodup := nodup_select hF.1 _
    have hKn : K.Nodup := nodup_select hF.1 _
    have hN : J.Nodup := by
      apply List.pairwise_append.mpr
      refine ⟨nodup_map_on erase hXn ?_, hKn, ?_⟩
      · intro x hₓ y hᵧ e
        exact hinj x y (live (hx hₓ).1 (hx hₓ).2.1) (live (hx hᵧ).1 (hx hᵧ).2.1) e
      · intro x hx' y hy e
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx'
        exact no_old (hx hz).2.1 (e ▸ (hk.mp hy).1)
    have hnew {x : α} (hx' : x ∈ X) : valid (erase x) ∧ 0 < w (erase x) := by
      obtain ⟨hxF, hxi, _⟩ := hx hx'
      have hl := live hxF hxi
      exact ⟨hervalid x hxF hl, Nat.zero_lt_of_lt (hstrict x hxF hl)⟩
    have cross {x y : α} (hx' : x ∈ X) (hy' : y ∈ K) : inter (erase x) y := by
      obtain ⟨hxf, _, hxs⟩ := hx hx'
      obtain ⟨hyf, hyk⟩ := hk.mp hy'
      apply Classical.byContradiction
      intro H
      have H' : ¬ inter (erase x) (erase y) := fun h => H (hmon _ _ h)
      have hyi : incident y := ⟨x, hxf, fun h => H' (hsym _ _ h)⟩
      have hxy := hbichrom x hxf y hyf H'
      have hyt : side y = t := same_other_bool (hxs ▸ hxy) hst
      exact hyk ⟨hyi, hyt⟩
    have hJ : WeightedGood inter valid w J := by
      refine ⟨hN, ?_, ?_⟩
      · intro x hx'
        rcases List.mem_append.mp hx' with h | h
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
          exact hnew hz
        · exact hF.2.1 _ (hk.mp h).1
      · intro x hx' y hy'
        rcases List.mem_append.mp hx' with h | h
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
          rcases List.mem_append.mp hy' with h' | h'
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h'
            apply Classical.byContradiction
            intro H
            exact hbichrom z (hx hz).1 u (hx hu).1 H ((hx hz).2.2.trans (hx hu).2.2.symm)
          · exact cross hz h'
        · rcases List.mem_append.mp hy' with h' | h'
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h'
            exact hsym _ _ (cross hu h)
          · exact hF.2.2 x (hk.mp h).1 y (hk.mp h').1
    have hgain : total X w < total (X.map erase) w := by
      rw [total_map]
      have hgt (x : α) (h : x ∈ X) := hstrict x (hx h).1 (live (hx h).1 (hx h).2.1)
      obtain ⟨x, hx'⟩ := nonempty s
      exact total_lt (fun x h => Nat.le_of_lt (hgt x h)) ⟨x, hx', hgt x hx'⟩
    have hpart : total Y w + total K w = total F w := total_partition F _ w
    have hJw := hmax J hJ
    change total (X.map erase ++ K) w ≤ total F w at hJw
    rw [total_append] at hJw
    change total Y w ≤ total X w at hheavy
    omega
  by_cases H : total (bucket false) w ≤ total (bucket true) w
  · exact exchange true false (by decide) H
  · exact exchange false true (by decide) (by omega)

/-- Restricting to a duplicate-free subcollection cannot increase Nat weight. -/
theorem total_le_of_subset {α : Type} {xs ys : List α} (hd : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) (w : α → Nat) : total xs w ≤ total ys w := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have hm := hsub a (.head xs)
    have hnd := List.nodup_cons.mp hd
    have hh := ih hnd.2 (ys := ys.erase a) (fun b hb => by
      have hne : b ≠ a := fun e => hnd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (.tail a hb)))
    rw [total_perm (List.perm_cons_erase hm) w, total_cons, total_cons]
    exact Nat.add_le_add_left hh _

/-- Decompose exact integer weight into disjoint fibres over an image enumeration. -/
theorem total_split_weighted_fibres {α β : Type} {F : List α} {O : List β}
    (ho : O.Nodup) (f : α → β) (hf : ∀ a ∈ F, f a ∈ O) (w : α → Nat) :
    total F w = total O (fun b => total (select F (fun a => b = f a)) w) := by
  symm
  calc
    _ = total O (fun b => total F (fun a => indicator (b = f a) * w a)) :=
      total_congr_on (fun b _ => total_select F (fun a => b = f a) w)
    _ = total F (fun a => total O (fun b => indicator (b = f a) * w a)) :=
      total_comm O F _
    _ = total F w := by
      apply total_congr_on
      intro a ha
      rw [total_scale]
      change count O (fun b => b = f a) * w a = w a
      rw [count_once ho (hf a ha)]
      simp

/-- Bound projected mass by all possible fibres in a finite universe. -/
theorem total_projected_mass_le {α β : Type} (U : Listing α)
    {F : List α} {O : List β} (hF : F.Nodup) (ho : O.Nodup)
    (f : α → β) (hf : ∀ a ∈ F, f a ∈ O) (w : α → Nat) :
    total F w ≤ total O (fun b => total (select U.items (fun a => b = f a)) w) := by
  rw [total_split_weighted_fibres ho f hf w]
  apply total_mono
  intro b _
  exact total_le_of_subset (nodup_select hF _) (fun a ha =>
    mem_select.mpr ⟨U.full a, (mem_select.mp ha).2⟩) w

/-- Drop zero contributions without changing mass or admissibility conditions. -/
theorem weighted_positive_filter {α : Type} (inter : α → α → Prop) (valid : α → Prop)
    (w : α → Nat) (F : List α) (hF : F.Nodup)
    (hv : ∀ a ∈ F, valid a) (hi : ∀ a ∈ F, ∀ b ∈ F, inter a b) :
    WeightedGood inter valid w (select F (fun a => 0 < w a)) ∧
      total (select F (fun a => 0 < w a)) w = total F w := by
  classical
  constructor
  · exact ⟨nodup_select hF _, (fun a h => ⟨hv a (mem_select.mp h).1,(mem_select.mp h).2⟩),
      fun a ha b hb => hi a (mem_select.mp ha).1 b (mem_select.mp hb).1⟩
  · rw [total_select]
    apply total_congr_on
    intro a _
    by_cases h : 0 < w a
    · simp [indicator,h]
    · have hzero : w a = 0 := by omega
      simp [indicator,hzero]


/-- A maximum-weight family chosen to have minimum potential among all maximizers. -/
def Optimal (inter : α → α → Prop) (valid : α → Prop) (w bad : α → Nat) (F : List α) : Prop :=
  WeightedGood inter valid w F ∧
  ∀ G, WeightedGood inter valid w G → total F w ≤ total G w →
    total G w = total F w ∧ total F bad ≤ total G bad

theorem weighted_optimum {α : Type} (U : Listing α) (inter : α → α → Prop)
    (valid : α → Prop) (w bad : α → Nat) :
    ∃ F, Optimal inter valid w bad F := by
  obtain ⟨H, hg, hm⟩ := weighted_maximum U inter valid w
  let p := fun n => ∃ G, WeightedGood inter valid w G ∧ total G w = total H w ∧ total G bad = n
  have least (n : Nat) (hn : p n) : ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hl : ∃ j, j < n ∧ p j
      · obtain ⟨j, hj, hp⟩ := hl
        exact ih j hj hp
      · exact ⟨n, hn, fun j hp => by
          apply Classical.byContradiction
          intro hh
          exact hl ⟨j, by omega, hp⟩⟩
  obtain ⟨k, ⟨F, hF, hw, hbad⟩, h⟩ := least _ ⟨H, hg, rfl, rfl⟩
  refine ⟨F, hF, ?_⟩
  intro G hG hGe
  have he : total G w = total H w := Nat.le_antisymm (hm G hG) (hw ▸ hGe)
  exact ⟨he.trans hw.symm, hbad.symm ▸ h _ ⟨G, hG, he, rfl⟩⟩

theorem optimal_stable {α ν : Type} {has : α → ν → Prop}
    {valid eligible : α → Prop} {move : α → α} {w bad : α → Nat} {F : List α}
    (src dst : ν) (opt : Optimal (Related has) valid w bad F)
    (hE : ∀ A ∈ F, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v))
    (hinj : ∀ A B, eligible A → eligible B → move A = move B → A = B)
    (hv : ∀ A ∈ F, eligible A → valid (move A))
    (hm : ∀ A ∈ F, eligible A → w A ≤ w (move A))
    (hb : ∀ A ∈ F, eligible A → bad (move A) < bad A) :
    Stable F eligible move := by
  classical
  apply Classical.byContradiction
  intro hn
  have hg : WeightedGood (Related has) valid w (shift F eligible move) := by
    refine ⟨shift_nodup opt.1.1 hinj, ?_, shift_intersects src dst opt.1.2.2 hE hmove⟩
    exact shift_valid opt.1.2.1 (fun A hA hEa => ⟨hv A hA hEa,
      Nat.lt_of_lt_of_le (opt.1.2.1 A hA).2 (hm A hA hEa)⟩)
  have hc := (opt.2 _ hg (shift_mass w hm)).2
  have hd := shift_potential bad hn hb
  omega

/-- Stable shifting gives a two-coloring of each disjoint-erasure pair.
    The self-pair case is included. -/
theorem erasure_conflict_bichromatic {α ν : Type} {has : α → ν → Prop}
    {F : List α} {eligible : α → Prop} {move erase : α → α} (src dst : ν)
    (hne : src ≠ dst) (hF : ∀ A ∈ F, ∀ B ∈ F, Related has A B)
    (hE : ∀ A ∈ F, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v))
    (herase : ∀ A v, has (erase A) v ↔ v ≠ src ∧ has A v)
    (hs : Stable F eligible move) {A B : α} (hA : A ∈ F) (hB : B ∈ F)
    (hbad : ¬ Related has (erase A) (erase B)) :
    has A src ∧ has B src ∧ (has A dst ↔ ¬ has B dst) := by
  classical
  have hno {v : ν} (hv : v ≠ src) (ha : has A v) (hb : has B v) : False :=
    hbad ⟨v, (herase A v).mpr ⟨hv, ha⟩, (herase B v).mpr ⟨hv, hb⟩⟩
  obtain ⟨v, ha, hb⟩ := hF A hA B hB
  have e : v = src := Classical.byContradiction fun hv => hno hv ha hb
  have hsa : has A src := e ▸ ha
  have hsb : has B src := e ▸ hb
  refine ⟨hsa, hsb, fun ha hb => hno hne.symm ha hb, ?_⟩
  intro hbd
  apply Classical.byContradiction
  intro had
  have he : eligible A := (hE A hA).mpr ⟨hsa, had⟩
  obtain ⟨u, hma, hbu⟩ := hF (move A) (hs A hA he) B hB
  rcases (hmove A hA he u).mp hma with hd | ⟨hu, hua⟩
  · exact hbd (hd ▸ hbu)
  · exact hno hu hua hbu

/-- Aggregate all nonisolated conflict vertices by color. An exchange may
    replace the lighter bucket by any new admissible family whose members
    extend a trimmed heavy-bucket trace and avoid one conflict neighbor. -/
theorem erasure_intersects_of_exchange {α ν : Type} (has : α → ν → Prop)
    (F : List α) (w : α → Nat) (valid : α → Prop) (src : ν) (erase : α → α)
    (side : α → Bool)
    (herase : ∀ A v, has (erase A) v ↔ v ≠ src ∧ has A v)
    (hcolor : ∀ A ∈ F, ∀ B ∈ F, ¬ Related has (erase A) (erase B) → side A ≠ side B)
    (hopt : Optimal (Related has) valid w (fun A => indicator (has A src)) F)
    (hgen : let incident := fun A => ∃ B ∈ F, ¬ Related has (erase A) (erase B)
            ∀ s : Bool, let X := select F (fun A => incident A ∧ side A = s)
            ∃ J : List α, J.Nodup ∧ total X w ≤ total J w ∧
              ∀ C ∈ J, valid C ∧ 0 < w C ∧ ¬ has C src ∧
                ∃ A ∈ X, (∀ v, has (erase A) v → has C v) ∧
                  ∃ B ∈ F, ¬ Related has (erase A) (erase B) ∧ ¬ Related has C B) :
    ∀ A ∈ F, ∀ B ∈ F, Related has (erase A) (erase B) := by
  classical
  intro A hA B hB
  apply Classical.byContradiction
  intro hbad
  have sym {a b : α} : Related has a b → Related has b a := by
    rintro ⟨v, h₁, h₂⟩
    exact ⟨v, h₂, h₁⟩
  let incident := fun a => ∃ b ∈ F, ¬ Related has (erase a) (erase b)
  let bucket := fun s : Bool => select F (fun A => incident A ∧ side A = s)
  let bad := fun C => indicator (has C src)
  have both {a b : α} (ha : a ∈ F) (hb : b ∈ F)
      (hn : ¬ Related has (erase a) (erase b)) : has a src ∧ has b src := by
    obtain ⟨v, hv₁, hv₂⟩ := hopt.1.2.2 a ha b hb
    have e : v = src := Classical.byContradiction fun h =>
      hn ⟨v, (herase a v).mpr ⟨h, hv₁⟩, (herase b v).mpr ⟨h, hv₂⟩⟩
    exact ⟨e ▸ hv₁, e ▸ hv₂⟩
  have nonempty (s : Bool) : ∃ a, a ∈ bucket s := by
    by_cases h : side A = s
    · exact ⟨A, mem_select.mpr ⟨hA, ⟨B,hB,hbad⟩, h⟩⟩
    · exact ⟨B, mem_select.mpr ⟨hB, ⟨A,hA,fun hh => hbad (sym hh)⟩,
        same_other_bool (hcolor A hA B hB hbad) h⟩⟩
  have contradiction (s t : Bool) (hst : s ≠ t)
      (hwt : total (bucket t) w ≤ total (bucket s) w) : False := by
    let X := bucket s
    let Y := bucket t
    let K := select F (fun a => ¬ (incident a ∧ side a = t))
    obtain ⟨J, hJn, hJweight, hJ⟩ := hgen s
    change total X w ≤ total J w at hJweight
    have info {c : α} (hc : c ∈ J) := hJ c hc
    have fresh {c : α} (hc : c ∈ J) : c ∉ F := by
      intro hcf
      obtain ⟨a, _, _, b, hbf, _, hnb⟩ := (info hc).2.2.2
      exact hnb (hopt.1.2.2 c hcf b hbf)
    have hx {a : α} (ha : a ∈ X) : a ∈ F ∧ incident a ∧ side a = s := mem_select.mp ha
    have hk {a : α} (ha : a ∈ K) : a ∈ F ∧ ¬ (incident a ∧ side a = t) := mem_select.mp ha
    have cross {c a : α} (hc : c ∈ J) (ha : a ∈ K) : Related has c a := by
      obtain ⟨b, hb, hsub, _⟩ := (info hc).2.2.2
      apply Classical.byContradiction
      intro hna
      have htrim : ¬ Related has (erase b) (erase a) := by
        rintro ⟨v, hvb, hva⟩
        exact hna ⟨v, hsub v hvb, ((herase a v).mp hva).2⟩
      have hba := hcolor b (hx hb).1 a (hk ha).1 htrim
      have hsta : s ≠ side a := (hx hb).2.2 ▸ hba
      exact (hk ha).2 ⟨⟨b, (hx hb).1, fun h => htrim (sym h)⟩,
        same_other_bool hsta hst⟩
    have newNew {c d : α} (hc : c ∈ J) (hd : d ∈ J) : Related has c d := by
      obtain ⟨a, ha, hsub₁, _⟩ := (info hc).2.2.2
      obtain ⟨b, hb, hsub₂, _⟩ := (info hd).2.2.2
      have hrel : Related has (erase a) (erase b) := Classical.byContradiction fun hn =>
        hcolor a (hx ha).1 b (hx hb).1 hn ((hx ha).2.2.trans (hx hb).2.2.symm)
      obtain ⟨v, h₁, h₂⟩ := hrel
      exact ⟨v, hsub₁ v h₁, hsub₂ v h₂⟩
    have hG : WeightedGood (Related has) valid w (J ++ K) := by
      refine ⟨List.pairwise_append.mpr ⟨hJn, nodup_select hopt.1.1 _, ?_⟩, ?_, ?_⟩
      · intro c hc d hd e
        exact fresh hc (e ▸ (hk hd).1)
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact ⟨(info h).1, (info h).2.1⟩
        · exact hopt.1.2.1 a (hk h).1
      · intro a ha b hb
        rcases List.mem_append.mp ha with h₁ | h₁ <;> rcases List.mem_append.mp hb with h₂ | h₂
        · exact newNew h₁ h₂
        · exact cross h₁ h₂
        · exact sym (cross h₂ h₁)
        · exact hopt.1.2.2 a (hk h₁).1 b (hk h₂).1
    have hpart : total Y w + total K w = total F w := total_partition F _ w
    have hwtG : total F w ≤ total (J ++ K) w := by
      rw [total_append, ← hpart]
      change total Y w ≤ total X w at hwt
      omega
    have hpartbad : total Y bad + total K bad = total F bad := total_partition F _ bad
    have hJbad : total J bad = 0 := by
      calc
        total J bad = total J (fun _ => 0) := total_congr_on (fun c hc => by
          simp [bad, indicator, (info hc).2.2.1])
        _ = 0 := by rw [total_const]; simp
    have hYbad : 0 < total Y bad := by
      obtain ⟨a, ha⟩ := nonempty t
      obtain ⟨haf, ⟨b, hbf, hn⟩, _⟩ :
          a ∈ F ∧ incident a ∧ side a = t := mem_select.mp ha
      have h := le_total_of_mem ha bad
      have e : bad a = 1 := by simp [bad, indicator, (both haf hbf hn).1]
      change bad a ≤ total Y bad at h
      omega
    have hz := (hopt.2 _ hG hwtG).2
    change total F bad ≤ total (J ++ K) bad at hz
    rw [total_append] at hz
    omega
  by_cases h : total (bucket false) w ≤ total (bucket true) w
  · exact contradiction true false (by decide) h
  · exact contradiction false true (by decide) (by omega)

/-- Passing to the erased image loses no total mass when erased traces receive
    the sum of all old-fibre weights, not just those in the chosen family. -/
theorem erasure_preserves_mass {α β : Type} (U : Listing α) (V : Listing β)
    {F : List α} (hF : F.Nodup) (erase : α → β) (w : α → Nat) (inter : β → β → Prop)
    (hi : ∀ a ∈ F, ∀ b ∈ F, inter (erase a) (erase b))
    (hpos : ∀ a ∈ F, 0 < w a) :
    ∃ G : List β, WeightedGood inter (fun _ => True)
      (fun b => total (select U.items (fun a => b = erase a)) w) G ∧
      total F w ≤ total G (fun b => total (select U.items (fun a => b = erase a)) w) := by
  let G := select V.items (fun b => ∃ a ∈ F, erase a = b)
  have hn : G.Nodup := nodup_select V.nodup _
  refine ⟨G, ⟨hn, ?_, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨a, ha, e⟩ := (mem_select.mp hb).2
    have hm : a ∈ select U.items (fun a => b = erase a) :=
      mem_select.mpr ⟨U.full a, e.symm⟩
    exact ⟨True.intro, Nat.lt_of_lt_of_le (hpos a ha) (le_total_of_mem hm w)⟩
  · intro b hb c hc
    obtain ⟨a, ha, e⟩ := (mem_select.mp hb).2
    obtain ⟨d, hd, f⟩ := (mem_select.mp hc).2
    simpa only [e, f] using hi a ha d hd
  · exact total_projected_mass_le U hF hn erase (fun a ha =>
      mem_select.mpr ⟨V.full _, a, ha, rfl⟩) w

noncomputable def completionWeight (objects : List α) (project : α → β) (b : β) : Nat :=
  count objects (fun a => project a = b)

theorem completion_mass (V : Listing β) (objects : List α)
    (project : α → β) {X : List β} (hn : X.Nodup) :
    (select objects (fun a => project a ∈ X)).length =
      total X (completionWeight objects project) := by
  rw [← count_length,
    count_split_fibres V.nodup project (fun a _ => V.full (project a)) (fun b => b ∈ X)]
  exact total_perm (perm_of_mem_iff (nodup_select V.nodup _) hn (fun b =>
    ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨V.full b, h⟩⟩)) _

/-- Distinct objects of sufficient cardinality give valid replacement traces.
    Different objects projecting to the same trace are counted in its fibre,
    while the replacement trace list itself is duplicate-free. -/
theorem exchange_from_completed_objects (V : Listing β) (objects targets : List α)
    (project : α → β) {X : List β} (hx : X.Nodup)
    (ht : targets.Nodup) (hsub : ∀ a ∈ targets, a ∈ objects)
    (hcard : (select objects (fun a => project a ∈ X)).length ≤ targets.length)
    (good : β → Prop) (hg : ∀ a ∈ targets, good (project a)) :
    ∃ J : List β, J.Nodup ∧ total X (completionWeight objects project) ≤
      total J (completionWeight objects project) ∧
       ∀ b ∈ J, good b ∧ 0 < completionWeight objects project b := by
  let J := select V.items (fun b => ∃ a ∈ targets, project a = b)
  have hn : J.Nodup := nodup_select V.nodup _
  have hcover (a : α) (ha : a ∈ targets) : project a ∈ J :=
    mem_select.mpr ⟨V.full _, a, ha, rfl⟩
  have hlength : (select targets (fun a => project a ∈ J)).length = targets.length := by
    exact (perm_of_mem_iff (nodup_select ht _) ht (fun a =>
      ⟨fun h => (mem_select.mp h).1, fun h => mem_select.mpr ⟨h, hcover a h⟩⟩)).length_eq
  refine ⟨J, hn, ?_, ?_⟩
  · rw [← completion_mass V objects project hx]
    apply Nat.le_trans hcard
    rw [← hlength, completion_mass V targets project hn]
    apply total_mono
    intro b _
    simp only [completionWeight, count_length]
    exact length_le_of_subset (nodup_select ht _) (fun a ha =>
      mem_select.mpr ⟨hsub a (mem_select.mp ha).1, (mem_select.mp ha).2⟩)
  · intro b hb
    obtain ⟨a, ha, he⟩ := (mem_select.mp hb).2
    have hm : a ∈ select objects (fun c => project c = b) :=
      mem_select.mpr ⟨hsub a ha, he⟩
    refine ⟨he ▸ hg a ha, ?_⟩
    rw [completionWeight, count_length]
    have h := length_le_of_subset (by simp : [a].Nodup)
      (fun c hc => by
        have hca : c = a := by simpa using hc
        exact hca.symm ▸ hm)
    simpa using h

/-- The completion count after erasing labels is the sum of the old
    completion counts over exactly the traces having that erased image. -/
theorem completionWeight_erase (V : Listing β) (objects : List α)
    (project : α → β) (erase : β → γ) (c : γ) :
    completionWeight objects (fun a => erase (project a)) c =
      total (select V.items (fun b => c = erase b)) (completionWeight objects project) := by
  unfold completionWeight
  calc
    count objects (fun a => erase (project a) = c) =
        count objects (fun a => c = erase (project a)) := count_congr (fun _ _ => eq_comm)
    _ = _ := count_split_fibres V.nodup project
      (fun a _ => V.full (project a)) (fun b => c = erase b)

/-- A family with intersecting erased images can be transferred to the final
    projection weights without assuming the erasure map is injective. -/
theorem erasure_preserves_completion_mass (U : Listing β) (V : Listing γ)
    (objects : List α) (project : α → β) (erase : β → γ)
    {F : List β} (hn : F.Nodup) (inter : γ → γ → Prop)
    (hi : ∀ a ∈ F, ∀ b ∈ F, inter (erase a) (erase b))
    (hpos : ∀ a ∈ F, 0 < completionWeight objects project a) :
    ∃ G : List γ, WeightedGood inter (fun _ => True)
      (completionWeight objects (fun a => erase (project a))) G ∧
      total F (completionWeight objects project) ≤
        total G (completionWeight objects (fun a => erase (project a))) := by
  obtain ⟨G, hg, hw⟩ :=
    erasure_preserves_mass U V hn erase (completionWeight objects project) inter hi hpos
  have he : completionWeight objects (fun a => erase (project a)) =
      (fun c => total (select U.items (fun b => c = erase b)) (completionWeight objects project)) :=
    funext (completionWeight_erase U objects project erase)
  exact ⟨G, he.symm ▸ hg, he.symm ▸ hw⟩

end Uniform.Erasure
