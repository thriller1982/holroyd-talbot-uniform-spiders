module
public import Init

@[expose] public section


/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/


namespace PairSeat

/-- A list of length zero is empty. -/
theorem list_nil_of_length_zero {xs : List α} (h : xs.length = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a xs => simp at h

/-- A duplicate-free enumeration of the individual arms. -/
def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ

theorem mem_indices (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [indices]
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j, ih j, rfl⟩))

@[simp] theorem length_indices (n : Nat) : (indices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [indices, ih]

theorem nodup_map_on (f : α → β) {xs : List α} (hd : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hd.2 (fun x hx y hy => hi x (.tail a hx) y (.tail a hy))⟩
    intro hf
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hf
    have hab := hi b (.tail a hb) a (.head xs) he
    exact hd.1 (hab ▸ hb)

theorem nodup_indices (n : Nat) : (indices n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [indices, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, he⟩ := List.mem_map.mp h
      have hv := congrArg Fin.val he
      change j.val + 1 = 0 at hv
      exact Nat.noConfusion hv
    · exact nodup_map_on Fin.succ ih (fun a _ b _ h => Fin.ext (by
        have hv := congrArg Fin.val h
        change a.val + 1 = b.val + 1 at hv
        exact Nat.succ.inj hv))

def total (xs : List α) (weight : α → Nat) : Nat :=
  (xs.map weight).sum

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_map (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem total_mono {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [total_cons]
    exact Nat.add_le_add (h x (.head xs)) (ih fun y hy => h y (.tail x hy))

theorem total_lt {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) (hstrict : ∃ x ∈ xs, f x < g x) :
    total xs f < total xs g := by
  induction xs with
  | nil => obtain ⟨_, hx, _⟩ := hstrict; cases hx
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (.tail x hy)
    obtain ⟨y, hy, hs⟩ := hstrict
    simp only [total_cons]
    rcases List.mem_cons.mp hy with he | hy
    · subst y
      have := total_mono ht
      omega
    · have htail := ih ht ⟨y, hy, hs⟩
      have hhead := h x (.head xs)
      omega

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

@[simp] theorem total_one (xs : List α) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih, List.length_cons]; omega

theorem total_replace [DecidableEq α] {xs : List α} {i : α}
    (hn : xs.Nodup) (hi : i ∈ xs) {f g : α → Nat}
    (he : ∀ j, j ≠ i → f j = g j) :
    total xs f + g i = total xs g + f i := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
    simp only [total_cons]
    by_cases h : x = i
    · subst x
      have e : total xs f = total xs g := Nat.le_antisymm
        (total_mono fun j hj => Nat.le_of_eq (he j (fun h => hx (h ▸ hj))))
        (total_mono fun j hj => Nat.le_of_eq (he j (fun h => hx (h ▸ hj))).symm)
      omega
    · have hh := he x h
      have hmem := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      have ht := ih hxs hmem
      omega

theorem perm_of_mem_iff {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons a ys => cases (h a).mpr (.head ys)
  | cons a xs ih =>
    have hp := List.perm_cons_erase ((h a).mp (.head xs))
    apply (List.Perm.cons a (ih (List.nodup_cons.mp hx).2 (hy.erase a) ?_)).trans hp.symm
    intro b
    rw [hy.mem_erase_iff]
    constructor
    · intro hb
      exact ⟨fun e => (List.nodup_cons.mp hx).1 (e ▸ hb), (h b).mp (.tail a hb)⟩
    · rintro ⟨hne, hb⟩
      exact (List.mem_cons.mp ((h b).mpr hb)).resolve_left hne

theorem length_le_of_subset {xs ys : List α} (hx : xs.Nodup)
    (hs : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have hm := hs a (.head xs)
    have hd := List.nodup_cons.mp hx
    have hl := ih hd.2 (ys := ys.erase a) (fun b hb => by
      have hne : b ≠ a := fun e => hd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hs b (.tail a hb)))
    have hy := (List.perm_cons_erase hm).length_eq
    simp only [List.length_cons] at hy ⊢
    omega

theorem total_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_const (xs : List α) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem total_comm (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total_nil]
    rw [total_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [total_cons, ih]
    exact (total_add ys (f x) (fun y => total xs (fun a => f a y))).symm

theorem total_congr_on {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_mono fun x hx => Nat.le_of_eq (h x hx))
    (total_mono fun x hx => Nat.le_of_eq (h x hx).symm)

theorem nodup_attach {xs : List α} (h : xs.Nodup) : xs.attach.Nodup := by
  have hm : (xs.attach.map Subtype.val).Nodup := by simpa using h
  exact List.Pairwise.of_map Subtype.val (fun a b he e => he (congrArg Subtype.val e)) hm

theorem exists_least_int (xs : List α) (h : xs ≠ []) (f : α → Int) :
    ∃ a ∈ xs, ∀ b ∈ xs, f a ≤ f b := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons a xs ih =>
    by_cases hn : xs = []
    · subst xs
      refine ⟨a, .head _, fun b hb => ?_⟩
      have he : b = a := by simpa using hb
      rw [he]
      exact Int.le_refl _
    · obtain ⟨c, hc, hmin⟩ := ih hn
      by_cases he : f a ≤ f c
      · exact ⟨a, .head _, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Int.le_refl _
          · exact Int.le_trans he (hmin b hb)⟩
      · exact ⟨c, .tail _ hc, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact hmin b hb⟩

end PairSeat


/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/


namespace PairSeat

noncomputable def indicator (p : Prop) : Nat := by
  classical exact if p then 1 else 0

noncomputable def select (xs : List α) (p : α → Prop) : List α := by
  classical exact xs.filter (fun x => decide (p x))

@[simp] theorem mem_select {xs : List α} {p : α → Prop} {x : α} :
    x ∈ select xs p ↔ x ∈ xs ∧ p x := by
  classical simp [select]

theorem nodup_select {xs : List α} (hd : xs.Nodup) (p : α → Prop) : (select xs p).Nodup := by
  classical exact List.filter_sublist.nodup hd

theorem select_cons (a : α) (xs : List α) (p : α → Prop) :
    select (a :: xs) p = @ite _ (p a) (Classical.propDecidable _) (a :: select xs p) (select xs p) := by
  classical
  by_cases h : p a <;> simp [select, h]

noncomputable def count (xs : List α) (p : α → Prop) : Nat := total xs (fun x => indicator (p x))

theorem count_length (xs : List α) (p : α → Prop) : count xs p = (select xs p).length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [select_cons]
    change indicator (p a) + count xs p = _
    rw [ih]
    by_cases h : p a <;> simp [indicator, h] <;> omega

theorem indicator_congr {p q : Prop} (h : p ↔ q) : indicator p = indicator q := by
  rw [propext h]

theorem count_congr {xs : List α} {p q : α → Prop} (h : ∀ x ∈ xs, p x ↔ q x) :
    count xs p = count xs q := total_congr_on fun x hx => indicator_congr (h x hx)

theorem count_once {xs : List α} (hd : xs.Nodup) (hx : x ∈ xs) :
    count xs (fun y => y = x) = 1 := by
  rw [count_length]
  have h := perm_of_mem_iff (nodup_select hd _) (by simp : [x].Nodup) (by
    intro y
    rw [mem_select]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨And.right, fun e => ⟨e.symm ▸ hx, e⟩⟩)
  exact h.length_eq

theorem count_zero {xs : List α} {p : α → Prop} (h : ∀ x ∈ xs, ¬ p x) : count xs p = 0 := by
  have he : count xs p = total xs (fun _ => 0) :=
    total_congr_on fun x hx => by classical simp [indicator, h x hx]
  rw [he, total_const, Nat.mul_zero]

theorem total_scale (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

theorem total_select (xs : List α) (p : α → Prop) (f : α → Nat) :
    total (select xs p) f = total xs (fun x => indicator (p x) * f x) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [select_cons]
    change total _ f = indicator (p x) * f x + total xs (fun x => indicator (p x) * f x)
    rw [← ih]
    by_cases h : p x <;> simp [indicator, h]

theorem count_split_fibres {O : List β} (hn : O.Nodup) {G : List α}
    (f : α → β) (hO : ∀ a ∈ G, f a ∈ O) (p : β → Prop) :
    count G (fun a => p (f a)) = total (select O p) (fun b => count G (fun a => f a = b)) := by
  rw [total_select]
  have hh : total O (fun b => indicator (p b) * count G (fun a => f a = b)) =
      total O (fun b => total G (fun a => indicator (p b) * indicator (f a = b))) := by
    apply total_congr_on
    intro b _
    unfold count
    simp only [Nat.mul_comm (indicator (p b)), ← total_scale]
  rw [hh, total_comm]
  apply total_congr_on
  intro a ha
  by_cases hp : p (f a)
  · have he : total O (fun b => indicator (p b) * indicator (f a = b)) =
        count O (fun b => b = f a) := by
      apply total_congr_on
      intro b _
      classical
      by_cases e : b = f a
      · subst b; simp [indicator, hp]
      · simp [indicator, e, Ne.symm e]
    rw [he, count_once hn (hO a ha)]
    classical simp [indicator, hp]
  · have he : total O (fun b => indicator (p b) * indicator (f a = b)) =
        total O (fun _ => 0) := by
      apply total_congr_on
      intro b _
      classical
      by_cases e : b = f a
      · subst b; simp [indicator, hp]
      · simp [indicator, Ne.symm e]
    rw [he, total_const, Nat.mul_zero]
    classical simp [indicator, hp]

/-- Finite double counting with any number of preimages per template, constant across its orbit. -/
theorem sample_bound {G : List γ} {T : List τ} {O : List α} (hO : O.Nodup)
    (hG : 0 < G.length) (sample : γ → τ → α)
    (hb : ∀ g ∈ G, ∀ t ∈ T, sample g t ∈ O)
    (hu : ∀ t ∈ T, ∀ a ∈ O, ∀ b ∈ O,
      count G (fun g => sample g t = a) = count G (fun g => sample g t = b))
    (p : α → Prop) (k : Nat)
    (hl : ∀ g ∈ G, count T (fun t => p (sample g t)) ≤ k) :
    T.length * count O p ≤ k * O.length := by
  classical
  cases O with
  | nil => simp [count]
  | cons a os =>
    let O := a :: os
    let fibre (t : τ) := count G (fun g => sample g t = a)
    have hmain (t : τ) (ht : t ∈ T) (q : α → Prop) :
        count G (fun g => q (sample g t)) = count O q * fibre t := by
      rw [count_split_fibres hO (fun g => sample g t) (fun g hg => hb g hg t ht), count_length O q]
      rw [← total_const (select O q) (fibre t)]
      apply total_congr_on
      intro b hmem
      exact hu t ht b (mem_select.mp hmem).1 a (.head os)
    have hsize (t : τ) (ht : t ∈ T) : G.length = O.length * fibre t := by
      have h := hmain t ht (fun _ => True)
      simp [count, indicator, total_one] at h
      exact h
    have hmass (t : τ) (ht : t ∈ T) :
        count G (fun g => p (sample g t)) * O.length = count O p * G.length := by
      rw [hmain t ht p, hsize t ht]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hcollapse := total_congr_on (xs := T) (fun t ht => hmass t ht)
    rw [total_scale, total_const] at hcollapse
    have hcomm : total T (fun t => count G (fun g => p (sample g t))) =
        total G (fun g => count T (fun t => p (sample g t))) :=
      total_comm T G (fun t g => indicator (p (sample g t)))
    rw [hcomm] at hcollapse
    have hle := total_mono (f := fun g => count T (fun t => p (sample g t)))
      (g := fun _ => k) hl
    rw [total_const] at hle
    have hm := Nat.mul_le_mul_right O.length hle
    rw [hcollapse] at hm
    apply Nat.le_of_mul_le_mul_left (c := G.length) _ hG
    change G.length * (T.length * count O p) ≤ G.length * (k * O.length)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

end PairSeat


/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/


namespace PairSeat

structure Listing (α : Type) where
  items : List α
  nodup : items.Nodup
  full : ∀ a, a ∈ items

def CountingPair (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_countingPair {xs : List α} {ys : List β} {a : α} {b : β} :
    (a,b) ∈ CountingPair xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  constructor
  · intro hm
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp he
    cases he
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact List.mem_flatMap.mpr ⟨a, hx, List.mem_map.mpr ⟨b, hy, rfl⟩⟩

theorem nodup_countingPair {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (CountingPair xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have hd := List.nodup_cons.mp hx
    change (ys.map (fun y => (a,y)) ++ CountingPair xs ys).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_on _ hy (fun x _ y _ h => congrArg Prod.snd h), ih hd.2, ?_⟩
    intro p hp q hq h
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    subst q
    exact hd.1 (mem_countingPair.mp hq).1

theorem total_append (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem total_countingPair (xs : List α) (ys : List β) (f : α × β → Nat) :
    total (CountingPair xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change total (ys.map (fun y => (a,y)) ++ CountingPair xs ys) f = _
    simp [total_append, total_map, ih]

@[simp] theorem length_countingPair (xs : List α) (ys : List β) :
    (CountingPair xs ys).length = xs.length * ys.length := by
  rw [← total_one (CountingPair xs ys), total_countingPair]
  simp [total_const]

def Listing.prod (A : Listing α) (B : Listing β) : Listing (α × β) :=
  ⟨CountingPair A.items B.items, nodup_countingPair A.nodup B.nodup,
    fun (a,b) => mem_countingPair.mpr ⟨A.full a, B.full b⟩⟩

def Listing.image (A : Listing α) (f : α → β) (g : β → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ b, f (g b) = b) : Listing β :=
  ⟨A.items.map f, nodup_map_on f A.nodup (fun a _ b _ he => by
      simpa only [hleft] using congrArg g he),
    fun b => List.mem_map.mpr ⟨g b, A.full _, hright b⟩⟩

def Listing.fin (n : Nat) : Listing (Fin n) := ⟨indices n, nodup_indices n, mem_indices⟩

def Listing.bool : Listing Bool where
  items := [false, true]
  nodup := by decide
  full := by intro b; cases b <;> decide

def Listing.functions (A : Listing α) (n : Nat) : Listing (Fin n → α) :=
  Nat.rec (motive := fun n => Listing (Fin n → α))
    { items := [fun x => Fin.elim0 x]
      nodup := by simp
      full := fun f => List.mem_cons.mpr (.inl (funext fun x => Fin.elim0 x)) }
    (fun n old => (A.prod old).image
      (fun p => Fin.cases p.1 p.2) (fun f => (f 0, fun j => f j.succ))
      (fun p => Prod.ext (by simp) (funext (fun j => by simp)))
      (fun f => funext (Fin.cases (by simp) (fun i => by simp))))
    n

noncomputable def Listing.subtype (A : Listing α) (p : α → Prop) : Listing {a // p a} where
  items := (select A.items p).attach.map (fun a => ⟨a.val, (mem_select.mp a.property).2⟩)
  nodup := nodup_map_on _ (nodup_attach (nodup_select A.nodup p)) (fun a _ b _ h =>
    Subtype.ext (congrArg (fun x : {x // p x} => x.val) h))
  full := fun a => by
    let b : {x // x ∈ select A.items p} := ⟨a.val, mem_select.mpr ⟨A.full a.val, a.property⟩⟩
    exact List.mem_map.mpr ⟨b, List.mem_attach _ _, Subtype.ext rfl⟩

theorem Listing.perm_image (A : Listing α) (f g : α → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ a, f (g a) = a) :
    (A.items.map f).Perm A.items :=
  perm_of_mem_iff (A.image f g hleft hright).nodup A.nodup
    (fun a => ⟨fun _ => A.full a, fun _ => (A.image f g hleft hright).full a⟩)

theorem Listing.count_image (A : Listing α) (f g : α → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ a, f (g a) = a) (p : α → Prop) :
    count A.items (fun a => p (f a)) = count A.items p := by
  unfold count
  rw [← total_map A.items f (fun a => indicator (p a))]
  exact total_perm (A.perm_image f g hleft hright) _

structure Bijection (α : Type) where
  f : α → α
  inv : α → α
  left : ∀ a, inv (f a) = a
  right : ∀ a, f (inv a) = a

namespace Bijection

def identity : Bijection α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Bijection α) : Bijection α := ⟨e.inv, e.f, e.right, e.left⟩

def compose (a b : Bijection α) : Bijection α :=
  ⟨fun x => a.f (b.f x), fun x => b.inv (a.inv x),
    fun _ => by simp [a.left, b.left], fun _ => by simp [b.right, a.right]⟩

theorem finj (e : Bijection α) {a b : α} (h : e.f a = e.f b) : a = b := by
  simpa only [e.left] using congrArg e.inv h

theorem iinj (e : Bijection α) {a b : α} (h : e.inv a = e.inv b) : a = b := e.symm.finj h

theorem ext_pair {a b : Bijection α} (h : a.f = b.f) (h' : a.inv = b.inv) : a = b := by
  cases a; cases b; cases h; cases h'; rfl

theorem compose_symm (e a : Bijection α) : e.symm.compose (e.compose a) = a := by
  apply ext_pair <;> funext x <;> simp [compose, symm, e.left]

def swap [DecidableEq α] (a b : α) : Bijection α := by
  let f := fun x => if x = a then b else if x = b then a else x
  have inv : ∀ x, f (f x) = x := by
    intro x
    by_cases hab : a = b
    · subst b; by_cases hx : x = a <;> simp [f, hx]
    · by_cases hx : x = a
      · subst x; simp [f, Ne.symm hab]
      · by_cases hy : x = b <;> simp [f, hx, hy]
  exact ⟨f, f, inv, inv⟩

@[simp] theorem swap_first [DecidableEq α] (a b : α) : (swap a b).f a = b := by
  simp [swap]

def extend (e : Bijection (Fin n)) : Bijection (Fin (n + 1)) :=
  ⟨Fin.cases 0 (fun i => (e.f i).succ), Fin.cases 0 (fun i => (e.inv i).succ),
    Fin.cases (by simp) (fun i => by simp [e.left]),
    Fin.cases (by simp) (fun i => by simp [e.right])⟩

noncomputable def finListing (n : Nat) : Listing (Bijection (Fin n)) :=
  let F := (Listing.fin n).functions n
  let valid (p : (Fin n → Fin n) × (Fin n → Fin n)) :=
    (∀ a, p.2 (p.1 a) = a) ∧ (∀ a, p.1 (p.2 a) = a)
  ((F.prod F).subtype valid).image
    (fun p => ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩)
    (fun e => ⟨(e.f,e.inv), ⟨e.left,e.right⟩⟩)
    (fun p => by cases p; rfl) (fun e => by cases e; rfl)

end Bijection

theorem finColourTransport {α : Type} {n : Nat} (f g : Fin n → α)
    (h : ∀ c, count (indices n) (fun a => f a = c) = count (indices n) (fun a => g a = c)) :
    ∃ B : Bijection (Fin n), ∀ a, g (B.f a) = f a := by
  classical
  induction n with
  | zero => exact ⟨Bijection.identity, fun a => Fin.elim0 a⟩
  | succ n ih =>
    have hex : ∃ a : Fin (n+1), g a = f 0 := by
      apply Classical.byContradiction
      intro hn
      have hzero := count_zero (xs := indices (n+1)) (p := fun a => g a = f 0)
        (fun a _ he => hn ⟨a, he⟩)
      have hpos := h (f 0)
      rw [hzero] at hpos
      change indicator (f 0 = f 0) + _ = 0 at hpos
      simp [indicator] at hpos
    obtain ⟨a₀, ha₀⟩ := hex
    let e := Bijection.swap (0 : Fin (n+1)) a₀
    let g' := fun a => g (e.f a)
    have hfirst : g' 0 = f 0 := by simpa [g', e] using ha₀
    have hcounts (c : α) : count (indices n) (fun a => f a.succ = c) =
        count (indices n) (fun a => g' a.succ = c) := by
      have he := (Listing.fin (n+1)).count_image e.f e.inv e.left e.right (fun a => g a = c)
      change count (indices (n+1)) (fun a => g' a = c) = _ at he
      have hc := (h c).trans he.symm
      change indicator (f 0 = c) + total ((indices n).map Fin.succ) (fun a => indicator (f a = c)) =
        indicator (g' 0 = c) + total ((indices n).map Fin.succ) (fun a => indicator (g' a = c)) at hc
      rw [hfirst, total_map, total_map] at hc
      exact Nat.add_left_cancel hc
    obtain ⟨E, hE⟩ := ih (fun i => f i.succ) (fun i => g' i.succ) hcounts
    refine ⟨e.compose E.extend, Fin.cases ?_ (fun i => ?_)⟩
    · exact hfirst
    · simpa [Bijection.compose, Bijection.extend, g'] using hE i
end PairSeat


/-
SPDX-License-Identifier: MIT
Uniform spider graph, with one common centre and m arms of ell edges.
The arm indices have depth k + 1, so k = 0 is adjacent to the centre.
-/


namespace Uniform

open PairSeat

inductive Vertex (m ell : Nat) where
  | centre
  | arm (i : Fin m) (k : Fin ell)
  deriving DecidableEq

variable {m ell : Nat}

def Edge : Vertex m ell → Vertex m ell → Prop
  | .centre, .centre => False
  | .centre, .arm _ k => k.val = 0
  | .arm _ k, .centre => k.val = 0
  | .arm i k, .arm j t => i = j ∧ (k.val + 1 = t.val ∨ t.val + 1 = k.val)

theorem edge_symm {u v : Vertex m ell} : Edge u v ↔ Edge v u := by
  cases u <;> cases v <;> simp [Edge, eq_comm, or_comm]

theorem edge_irrefl (u : Vertex m ell) : ¬ Edge u u := by
  cases u with
  | centre => exact id
  | arm i k => simp [Edge]

def vertices (m ell : Nat) : Listing (Vertex m ell) where
  items := .centre :: (CountingPair (indices m) (indices ell)).map (fun p => .arm p.1 p.2)
  nodup := by
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on _ (nodup_countingPair (nodup_indices _) (nodup_indices _)) ?_⟩
    · simp
    · rintro ⟨i,k⟩ _ ⟨j,t⟩ _ h
      cases h
      rfl
  full := by
    intro v
    cases v with
    | centre => simp
    | arm i k =>
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(i,k),
        mem_countingPair.mpr ⟨mem_indices i, mem_indices k⟩, rfl⟩))

abbrev VertexSet (m ell : Nat) := Vertex m ell → Bool

def Has (A : VertexSet m ell) (v : Vertex m ell) : Prop := A v = true

noncomputable def ofPredicate (p : Vertex m ell → Prop) : VertexSet m ell := by
  classical
  exact fun v => decide (p v)

theorem ofPredicate_has (p : Vertex m ell → Prop) (v : Vertex m ell) :
    Has (ofPredicate p) v ↔ p v := by
  classical
  simp [Has, ofPredicate]

theorem vertexSet_ext {A B : VertexSet m ell} (h : ∀ v, Has A v ↔ Has B v) : A = B := by
  funext v
  have hv := h v
  unfold Has at hv
  cases ha : A v <;> cases hb : B v <;> simp_all

def vertexSets (m ell : Nat) : Listing (VertexSet m ell) :=
  let enc : Bool × (Fin m → Fin ell → Bool) → VertexSet m ell :=
    fun p v => match v with
      | .centre => p.1
      | .arm i k => p.2 i k
  let dec : VertexSet m ell → Bool × (Fin m → Fin ell → Bool) :=
    fun f => (f .centre, fun i k => f (.arm i k))
  (Listing.bool.prod ((Listing.bool.functions ell).functions m)).image enc dec
    (by rintro ⟨_,_⟩; rfl) (by intro f; funext v; cases v <;> rfl)

def Independent (A : VertexSet m ell) : Prop :=
  ∀ ⦃u v⦄, Has A u → Has A v → ¬ Edge u v

def card (A : VertexSet m ell) : Nat := ((vertices m ell).items.filter A).length

def Subset (A B : VertexSet m ell) : Prop := ∀ v, Has A v → Has B v

def MaximalIndependent (A : VertexSet m ell) : Prop :=
  Independent A ∧ ∀ B, Independent B → Subset A B → A = B

def MinimumMaximalSize (m ell q : Nat) : Prop :=
  (∃ A : VertexSet m ell, MaximalIndependent A ∧ card A = q) ∧
  ∀ A : VertexSet m ell, MaximalIndependent A → q ≤ card A

def InRange (m ell r : Nat) : Prop :=
  1 ≤ r ∧ ∀ A : VertexSet m ell, MaximalIndependent A → 2 * r ≤ card A

theorem inRange_iff {q r : Nat} (hq : MinimumMaximalSize m ell q) :
    InRange m ell r ↔ 1 ≤ r ∧ r ≤ q / 2 := by
  constructor
  · intro ⟨hr, h⟩
    obtain ⟨A, hA, hs⟩ := hq.1
    have := h A hA
    omega
  · intro ⟨hr, h⟩
    refine ⟨hr, fun A hA => ?_⟩
    have := hq.2 A hA
    omega

def RankIndependent (r : Nat) (A : VertexSet m ell) : Prop :=
  Independent A ∧ card A = r

def Intersect (A B : VertexSet m ell) : Prop := ∃ v, Has A v ∧ Has B v

def Intersecting (F : VertexSet m ell → Prop) : Prop :=
  ∀ ⦃A B⦄, F A → F B → Intersect A B

noncomputable def rankSets (m ell r : Nat) : Listing {A : VertexSet m ell // RankIndependent r A} :=
  (vertexSets m ell).subtype (RankIndependent r)

def starPredicate (r : Nat) (v : Vertex m ell) (A : VertexSet m ell) : Prop :=
  RankIndependent r A ∧ Has A v

noncomputable def vertexStar (r : Nat) (v : Vertex m ell) :
    Listing {A : VertexSet m ell // starPredicate r v A} :=
  (vertexSets m ell).subtype (starPredicate r v)

noncomputable def familyCard (F : VertexSet m ell → Prop) : Nat :=
  count (vertexSets m ell).items F

theorem vertexStar_card (r : Nat) (v : Vertex m ell) :
    familyCard (starPredicate r v) = (vertexStar r v).items.length := by
  simp [familyCard, vertexStar, Listing.subtype, count_length]

/-- End of an arm, at graph distance ell from the centre. -/
def leaf (i : Fin m) (h : 0 < ell) : Vertex m ell := .arm i ⟨ell - 1, by omega⟩

/-- Degree one; includes the centre exactly when there is one nonempty arm. -/
def IsLeaf (v : Vertex m ell) : Prop :=
  ∃ w, Edge v w ∧ ∀ t, Edge v t → t = w


@[simp] theorem vertex_count (m ell : Nat) :
    (vertices m ell).items.length = 1 + m * ell := by
  simp [vertices, Nat.add_comm]

theorem leaf_isLeaf (i : Fin m) (h : 0 < ell) : IsLeaf (leaf i h) := by
  unfold leaf
  by_cases h1 : ell = 1
  · subst ell
    refine ⟨.centre, rfl, ?_⟩
    intro t ht
    cases t with
    | centre => rfl
    | arm j k =>
      change i = j ∧ (0 + 1 = k.val ∨ k.val + 1 = 0) at ht
      have hk := k.isLt
      omega
  · refine ⟨.arm i ⟨ell - 2, by omega⟩, ⟨rfl, .inr (by change ell - 2 + 1 = ell - 1; omega)⟩, ?_⟩
    intro t ht
    cases t with
    | centre =>
      change ell - 1 = 0 at ht
      omega
    | arm j k =>
      change i = j ∧ ((ell - 1) + 1 = k.val ∨ k.val + 1 = ell - 1) at ht
      obtain ⟨rfl, hk⟩ := ht
      have hlt := k.isLt
      have he : k = (⟨ell - 2, by omega⟩ : Fin ell) := Fin.ext (by change k.val = ell - 2; omega)
      exact congrArg (Vertex.arm i) he

theorem centre_isLeaf_iff (h : 0 < ell) : IsLeaf (.centre : Vertex m ell) ↔ m = 1 := by
  constructor
  · rintro ⟨w, hw, hu⟩
    cases w with
    | centre => cases hw
    | arm i k =>
      have hml := i.isLt
      by_cases hm : m = 1
      · exact hm
      · have hm2 : 1 < m := by omega
        have e0 := hu (.arm ⟨0, by omega⟩ ⟨0,h⟩) rfl
        have e1 := hu (.arm ⟨1, hm2⟩ ⟨0,h⟩) rfl
        cases e1.trans e0.symm
  · rintro rfl
    refine ⟨.arm 0 ⟨0,h⟩, rfl, ?_⟩
    intro t ht
    cases t with
    | centre => cases ht
    | arm i k =>
      change k.val = 0 at ht
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      have hk : k = (⟨0,h⟩ : Fin ell) := Fin.ext ht
      rw [hi, hk]

theorem card_eq_count (A : VertexSet m ell) :
    card A = count (vertices m ell).items (Has A) := by
  classical
  rw [count_length]
  have h : (fun v => decide (Has A v)) = A := by
    funext v
    cases hv : A v <;> simp [Has, hv]
  simp [card, select, h]

theorem card_arm_split (A : VertexSet m ell) :
    card A = indicator (Has A .centre) +
      total (indices m) (fun i => count (indices ell) (fun k => Has A (.arm i k))) := by
  rw [card_eq_count]
  change indicator (Has A .centre) + total
    ((CountingPair (indices m) (indices ell)).map (fun p => Vertex.arm p.1 p.2))
    (fun v => indicator (Has A v)) = _
  rw [total_map, total_countingPair]
  rfl
def Dominating (A : VertexSet m ell) : Prop :=
  ∀ v, Has A v ∨ ∃ u, Has A u ∧ Edge u v

theorem maximalIndependent_iff {A : VertexSet m ell} :
    MaximalIndependent A ↔ Independent A ∧ Dominating A := by
  classical
  constructor
  · rintro ⟨hI, hM⟩
    refine ⟨hI, fun v => ?_⟩
    by_cases hv : Has A v
    · exact .inl hv
    · apply Or.inr
      apply Classical.byContradiction
      intro hno
      let B := ofPredicate (fun x => Has A x ∨ x = v)
      have hB (x) : Has B x ↔ Has A x ∨ x = v := ofPredicate_has _ _
      have hsub : Subset A B := fun x hx => (hB x).mpr (.inl hx)
      have hInd : Independent B := by
        intro u w hu hw he
        rcases (hB u).mp hu with hau | rfl <;> rcases (hB w).mp hw with haw | rfl
        · exact hI hau haw he
        · exact hno ⟨u, hau, he⟩
        · exact hno ⟨w, haw, edge_symm.mp he⟩
        · exact edge_irrefl _ he
      have he := hM B hInd hsub
      have hb := (hB v).mpr (.inr rfl)
      rw [← he] at hb
      exact hv hb
  · rintro ⟨hI, hD⟩
    refine ⟨hI, fun B hB hAB => ?_⟩
    apply vertexSet_ext
    intro v
    refine ⟨hAB v, fun hb => ?_⟩
    rcases hD v with ha | ⟨u, hu, he⟩
    · exact ha
    · exact False.elim (hB (hAB u hu) hb he)

theorem familyCard_star_mono {F : VertexSet m ell → Prop} {r : Nat} {v : Vertex m ell}
    (hF : ∀ A, F A → starPredicate r v A) :
    familyCard F ≤ (vertexStar r v).items.length := by
  classical
  rw [← vertexStar_card]
  apply total_mono
  intro A _
  by_cases h : F A
  · have hs := hF A h
    simp [indicator, h, hs]
  · simp [indicator, h]

end Uniform

namespace Uniform
variable {m ell r : Nat}

/-- The non-strict Holroyd–Talbot bound for all uniform-arm spiders.
    The input is an arbitrary intersecting family of independent r-sets
    in the actual graph. The permissible interval includes its upper endpoint. -/
theorem graph_holroydTalbot (hm : 0 < m) (hl : 0 < ell) (range : InRange m ell r)
    {F : VertexSet m ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) {v : Vertex m ell} (hv : IsLeaf v) :
    familyCard F ≤ (vertexStar r v).items.length := by
  sorry
end Uniform
