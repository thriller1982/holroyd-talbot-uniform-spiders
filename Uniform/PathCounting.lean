module

/- SPDX-License-Identifier: MIT -/
public import Paired.Enumeration
public import Uniform.Capacity

@[expose] public section

namespace Uniform.PathCounting
open PairSeat

variable {V : Type}

abbrev Set (V : Type) := V → Bool

def Has (a : Set V) (x : V) : Prop := a x = true

noncomputable def card (U : Listing V) (a : Set V) : Nat :=
  count U.items (Has a)

def Independent (edge : V → V → Prop) (a : Set V) : Prop :=
  ∀ x y, Has a x → Has a y → ¬ edge x y

noncomputable def add (a : Set V) (v : V) : Set V :=
  fun x => @ite Bool (x = v) (Classical.propDecidable _) true (a x)

noncomputable def del (a : Set V) (v : V) : Set V :=
  fun x => @ite Bool (x = v) (Classical.propDecidable _) false (a x)

theorem has_add {a : Set V} {v x : V} : Has (add a v) x ↔ x = v ∨ Has a x := by
  classical
  by_cases h : x = v <;> simp [Has, add, h]

theorem has_del {a : Set V} {v x : V} : Has (del a v) x ↔ x ≠ v ∧ Has a x := by
  classical
  by_cases h : x = v <;> simp [Has, del, h]

theorem ext {a b : Set V} (h : ∀ x, Has a x ↔ Has b x) : a = b := by
  funext x
  specialize h x
  unfold Has at h
  cases ha : a x <;> cases hb : b x <;> simp_all

theorem del_add {a : Set V} {v : V} (hv : ¬ Has a v) : del (add a v) v = a := by
  apply ext
  intro x
  rw [has_del, has_add]
  by_cases h : x = v
  · subst x; simp [hv]
  · simp [h]

theorem add_del {a : Set V} {v : V} (hv : Has a v) : add (del a v) v = a := by
  apply ext
  intro x
  rw [has_add, has_del]
  by_cases h : x = v
  · subst x; simp [hv]
  · simp [h]

theorem card_add (U : Listing V) {a : Set V} {v : V} (hv : ¬ Has a v) :
    card U (add a v) = card U a + 1 := by
  have he (x : V) : indicator (Has (add a v) x) =
      indicator (Has a x) + indicator (x = v) := by
    classical
    by_cases h : x = v
    · subst x
      have hh : Has (add a v) v := has_add.mpr (.inl rfl)
      simp [indicator, hh, hv]
    · have hh : Has (add a v) x ↔ Has a x := by simp [has_add,h]
      rw [indicator_congr hh]
      simp [indicator,h]
  unfold card count
  rw [total_congr_on (fun x _ => he x), total_add]
  change card U a + count U.items (fun x => x = v) = card U a + 1
  rw [count_once U.nodup (U.full v)]

theorem card_del (U : Listing V) {a : Set V} {v : V} (hv : Has a v) :
    card U a = card U (del a v) + 1 := by
  rw [← card_add U (a := del a v) (v := v) (by simp [has_del]), add_del hv]

def Available (edge : V → V → Prop) (a : Set V) (x : V) : Prop :=
  ∀ y, Has a y → x ≠ y ∧ ¬ edge y x

theorem independent_del {edge : V → V → Prop} {a : Set V} {v : V}
    (hi : Independent edge a) : Independent edge (del a v) :=
  fun x y hx hy => hi x y (has_del.mp hx).2 (has_del.mp hy).2

theorem independent_add {edge : V → V → Prop}
    (hs : ∀ x y, edge x y ↔ edge y x) (hi₀ : ∀ x, ¬ edge x x)
    {a : Set V} {v : V} (hi : Independent edge a) (hv : Available edge a v) :
    Independent edge (add a v) := by
  intro x y hx hy
  rcases has_add.mp hx with hex | hxx
  · subst x
    rcases has_add.mp hy with hey | hyy
    · subst y; exact hi₀ _
    · exact fun h => (hv y hyy).2 ((hs _ _).mp h)
  · rcases has_add.mp hy with hey | hyy
    · subst y; exact (hv x hxx).2
    · exact hi x y hxx hyy

theorem available_not_mem {edge : V → V → Prop} {a : Set V} {v : V}
    (hv : Available edge a v) : ¬ Has a v := fun h => (hv v h).1 rfl

theorem available_del {edge : V → V → Prop} {a : Set V} {v : V}
    (hi : Independent edge a) (hv : Has a v) : Available edge (del a v) v := by
  intro y hy
  exact ⟨Ne.symm (has_del.mp hy).1, hi y v (has_del.mp hy).2 hv⟩

/-- Count closed-neighborhood obstructions by incidence, allowing overlaps. -/
theorem availability_bound (U : Listing V) (edge : V → V → Prop)
    (degree : ∀ y, count U.items (fun x => x = y ∨ edge y x) ≤ 3) (a : Set V) :
    U.items.length ≤ count U.items (Available edge a) + 3 * card U a := by
  classical
  let obstruction := fun y x => indicator (Has a y) * indicator (x = y ∨ edge y x)
  have hc : total U.items (fun _ => 1) ≤ total U.items (fun x =>
      indicator (Available edge a x) + total U.items (fun y => obstruction y x)) := by
    apply total_mono
    intro x _
    by_cases hx : Available edge a x
    · simp [indicator, hx]
    · have hbad : ∃ y, Has a y ∧ (x = y ∨ edge y x) := by
        apply Classical.byContradiction
        intro h
        apply hx
        intro y hy
        exact ⟨fun he => h ⟨y,hy,.inl he⟩, fun he => h ⟨y,hy,.inr he⟩⟩
      obtain ⟨y,hy,hyx⟩ := hbad
      have h₁ : count U.items (fun z => z = y) ≤ total U.items (fun z => obstruction z x) := by
        apply total_mono
        intro z _
        by_cases hz : z = y
        · subst z; simp [indicator, obstruction, hy, hyx]
        · simp [indicator, hz]
      rw [count_once U.nodup (U.full y)] at h₁
      omega
  rw [total_one, total_add, ← count, total_comm U.items U.items (fun x y => obstruction y x)] at hc
  have hobs : total U.items (fun y => total U.items (obstruction y)) ≤
      total U.items (fun y => indicator (Has a y) * 3) := by
    apply total_mono
    intro y _
    have ht : total U.items (obstruction y) =
        indicator (Has a y) * count U.items (fun x => x = y ∨ edge y x) := by
      unfold obstruction count
      simp only [Nat.mul_comm (indicator (Has a y)), total_scale]
    rw [ht]
    exact Nat.mul_le_mul_left _ (degree y)
  rw [total_scale, ← count, ← card] at hobs
  change U.items.length ≤ count U.items (Available edge a) +
    total U.items (fun y => total U.items (obstruction y)) at hc
  omega

noncomputable def rankList (U : Listing V) (E : Listing (Set V))
    (edge : V → V → Prop) (j : Nat) : List (Set V) :=
  select E.items (fun a => Independent edge a ∧ card U a = j)

theorem mem_rankList {U : Listing V} {E : Listing (Set V)}
    {edge : V → V → Prop} {j : Nat} {a : Set V} :
    a ∈ rankList U E edge j ↔ Independent edge a ∧ card U a = j := by
  constructor
  · intro hm
    exact (mem_select.mp hm).2
  · intro h
    exact mem_select.mpr ⟨E.full a,h⟩

def Incidence (edge : V → V → Prop) (a b : Set V) : Prop :=
  ∃ x, Available edge a x ∧ add a x = b

theorem add_injective (a : Set V) {x y : V} (hx : ¬ Has a x)
    (he : add a x = add a y) : x = y := by
  have hh : Has (add a x) x := has_add.mpr (.inl rfl)
  rw [he] at hh
  exact (has_add.mp hh).resolve_right hx

theorem del_injective (a : Set V) {x y : V} (hx : Has a x)
    (he : del a x = del a y) : x = y := by
  apply Classical.byContradiction
  intro hn
  have hh : Has (del a y) x := has_del.mpr ⟨hn,hx⟩
  rw [← he] at hh
  exact (has_del.mp hh).1 rfl

/-- Adding a point around a generic degree-two graph: count each edge
of the adjacent-rank incidence graph once from each side. -/
theorem rankList_mono (U : Listing V) (E : Listing (Set V))
    (edge : V → V → Prop)
    (symm : ∀ x y, edge x y ↔ edge y x) (irrefl : ∀ x, ¬ edge x x)
    (degree : ∀ y, count U.items (fun x => x = y ∨ edge y x) ≤ 3)
    {j : Nat} (hj : 4 * j + 1 ≤ U.items.length) :
    (rankList U E edge j).length ≤ (rankList U E edge (j+1)).length := by
  classical
  refine Uniform.Capacity.card_le_of_matrix (rankList U E edge j) (rankList U E edge (j+1))
    (j+1) (by omega) (fun a b => indicator (Incidence edge a b)) ?_ ?_
  · intro a ha
    obtain ⟨hi,hj₀⟩ := mem_rankList.mp ha
    change j+1 ≤ count (rankList U E edge (j+1)) (Incidence edge a)
    let avail := select U.items (Available edge a)
    have hperm :
        (avail.map (add a)).Perm
          (select (rankList U E edge (j+1)) (Incidence edge a)) := by
      apply perm_of_mem_iff
      · exact nodup_map_on _ (nodup_select U.nodup _) (fun x hx y _ he =>
          add_injective a (available_not_mem (mem_select.mp hx).2) he)
      · exact nodup_select (nodup_select E.nodup _) _
      · intro b
        constructor
        · intro hb
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
          have hv : Available edge a x := (mem_select.mp hx).2
          exact mem_select.mpr ⟨mem_rankList.mpr
            ⟨independent_add symm irrefl hi hv, by rw [card_add U (available_not_mem hv), hj₀]⟩,
            ⟨x,hv,rfl⟩⟩
        · intro hb
          obtain ⟨x,hv,he⟩ := (mem_select.mp hb).2
          exact List.mem_map.mpr ⟨x,mem_select.mpr ⟨U.full _,hv⟩,he⟩
    have hl := hperm.length_eq
    rw [List.length_map, ← count_length, ← count_length] at hl
    have h := availability_bound U edge degree a
    rw [hj₀] at h
    omega
  · intro b hb
    obtain ⟨hi,hj₁⟩ := mem_rankList.mp hb
    change count (rankList U E edge j) (fun a => Incidence edge a b) ≤ j+1
    let selected := select U.items (Has b)
    have hperm :
        (selected.map (del b)).Perm
          (select (rankList U E edge j) (fun a => Incidence edge a b)) := by
      apply perm_of_mem_iff
      · exact nodup_map_on _ (nodup_select U.nodup _) (fun x hx y _ he =>
          del_injective b (mem_select.mp hx).2 he)
      · exact nodup_select (nodup_select E.nodup _) _
      · intro a
        constructor
        · intro ha
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
          have hv : Has b x := (mem_select.mp hx).2
          exact mem_select.mpr ⟨mem_rankList.mpr ⟨independent_del (v := x) hi, by
            have hc := card_del U hv
            omega⟩, ⟨x,available_del hi hv,add_del hv⟩⟩
        · intro ha
          obtain ⟨x,hv,he⟩ := (mem_select.mp ha).2
          have hx : Has b x := by rw [← he]; exact has_add.mpr (.inl rfl)
          have he' : del b x = a := by rw [← he, del_add (available_not_mem hv)]
          exact List.mem_map.mpr ⟨x,mem_select.mpr ⟨U.full _,hx⟩,he'⟩
    have hl := hperm.length_eq
    rw [List.length_map, ← count_length, ← count_length] at hl
    rw [← hl]
    exact Nat.le_of_eq hj₁

theorem count_le_one_of_unique (U : Listing V) (p : V → Prop)
    (hu : ∀ a b, p a → p b → a = b) : count U.items p ≤ 1 := by
  classical
  by_cases h : ∃ a,p a
  · obtain ⟨a,ha⟩ := h
    have hc : count U.items p = count U.items (fun x => x = a) := by
      apply count_congr
      intro x _
      exact ⟨fun hx => hu x a hx ha, fun he => he.symm ▸ ha⟩
    rw [hc,count_once U.nodup (U.full a)]
    exact Nat.le_refl _
  · rw [count_zero (fun x _ hx => h ⟨x,hx⟩)]
    exact Nat.zero_le _

/-- Coordinates assign each vertex its arm/component and position.
Taking an induced subgraph, including unequal surviving arm intervals, keeps the bound. -/
def pathEdge (coord : V → α × Nat) (x y : V) : Prop :=
  (coord x).1 = (coord y).1 ∧
    ((coord x).2 + 1 = (coord y).2 ∨ (coord y).2 + 1 = (coord x).2)

theorem pathEdge_symm (coord : V → α × Nat) (x y : V) :
    pathEdge coord x y ↔ pathEdge coord y x := by
  unfold pathEdge
  rw [eq_comm (a := (coord x).1), or_comm]

theorem pathEdge_irrefl (coord : V → α × Nat) (x : V) : ¬ pathEdge coord x x := by
  simp [pathEdge]

theorem pathEdge_degree (U : Listing V) (coord : V → α × Nat)
    (inj : ∀ a b, coord a = coord b → a = b) (y : V) :
    count U.items (fun x => x = y ∨ pathEdge coord y x) ≤ 3 := by
  let L := fun x => (coord y).1 = (coord x).1 ∧ (coord x).2 + 1 = (coord y).2
  let R := fun x => (coord y).1 = (coord x).1 ∧ (coord y).2 + 1 = (coord x).2
  have hL : count U.items L ≤ 1 := by
    apply count_le_one_of_unique
    intro a b ha hb
    apply inj
    exact Prod.ext (ha.1.symm.trans hb.1) (Nat.add_right_cancel (ha.2.trans hb.2.symm))
  have hR : count U.items R ≤ 1 := by
    apply count_le_one_of_unique
    intro a b ha hb
    apply inj
    exact Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)
  have hc : count U.items (fun x => x = y ∨ pathEdge coord y x) ≤
      total U.items (fun x => indicator (x = y) + indicator (L x) + indicator (R x)) := by
    apply total_mono
    intro x _
    classical
    by_cases h : x = y ∨ pathEdge coord y x
    · rcases h with he | ⟨he,h⟩
      · simp [indicator, he] <;> omega
      · rcases h with h | h
        · have hh : R x := ⟨he,h⟩
          have one : indicator (R x) = 1 := if_pos hh
          rw [one]
          simp [indicator, pathEdge, he, h] <;> omega
        · have hh : L x := ⟨he,h⟩
          have one : indicator (L x) = 1 := if_pos hh
          rw [one]
          simp [indicator, pathEdge, he, h] <;> omega
    · simp [indicator,h]
  rw [total_add,total_add] at hc
  change _ ≤ (count U.items (fun x => x = y) + count U.items L) + count U.items R at hc
  rw [count_once U.nodup (U.full y)] at hc
  omega

theorem pathRankList_mono (U : Listing V) (E : Listing (Set V)) (coord : V → α × Nat)
    (inj : ∀ a b, coord a = coord b → a = b) {j : Nat} (hj : 4 * j + 1 ≤ U.items.length) :
    (rankList U E (pathEdge coord) j).length ≤ (rankList U E (pathEdge coord) (j+1)).length :=
  rankList_mono U E (pathEdge coord) (pathEdge_symm coord) (pathEdge_irrefl coord)
    (pathEdge_degree U coord inj) hj

theorem pathRankList_mono_interval (U : Listing V) (E : Listing (Set V)) (coord : V → α × Nat)
    (inj : ∀ a b, coord a = coord b → a = b) {lo hi : Nat}
    (hlo : lo ≤ hi) (hN : 4 * (hi-1) + 1 ≤ U.items.length) :
    (rankList U E (pathEdge coord) lo).length ≤ (rankList U E (pathEdge coord) hi).length := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    subst lo
    exact Nat.le_refl _
  | succ hi ih =>
    by_cases h : lo = hi + 1
    · subst lo
      exact Nat.le_refl _
    · have h' : lo ≤ hi := by omega
      exact Nat.le_trans (ih h' (by omega)) (pathRankList_mono U E coord inj (by omega))

variable {W : Type}

/-- Zero-fill extension along an induced embedding of completion graphs. -/
noncomputable def push (f : V → W) (a : Set V) : Set W :=
  fun y => @decide (∃ x, Has a x ∧ f x = y) (Classical.propDecidable _)

theorem has_push {f : V → W} {a : Set V} {y : W} :
    Has (push f a) y ↔ ∃ x, Has a x ∧ f x = y := by
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem push_injective {f : V → W} (inj : ∀ a b, f a = f b → a = b)
    {a b : Set V} (he : push f a = push f b) : a = b := by
  have hh (A : Set V) (x : V) : Has (push f A) (f x) ↔ Has A x := by
    rw [has_push]
    exact ⟨fun ⟨y,hy,he⟩ => inj y x he ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩
  apply ext
  intro x
  rw [← hh a x, ← hh b x, he]

theorem push_card (U : Listing V) (Z : Listing W)
    {f : V → W} (inj : ∀ a b, f a = f b → a = b) (a : Set V) :
    card Z (push f a) = card U a := by
  have h : ((select U.items (Has a)).map f).Perm (select Z.items (Has (push f a))) := by
    apply perm_of_mem_iff
    · exact nodup_map_on _ (nodup_select U.nodup _) (fun x _ y _ => inj x y)
    · exact nodup_select Z.nodup _
    · intro y
      simp only [List.mem_map, mem_select, U.full, Z.full, true_and, has_push]
  unfold card
  rw [count_length,count_length]
  simpa only [List.length_map] using h.length_eq.symm

theorem rankList_le_embedding (U : Listing V) (Z : Listing W)
    (E : Listing (Set V)) (F : Listing (Set W)) (edge : V → V → Prop)
    (edge' : W → W → Prop) {f : V → W} (inj : ∀ a b, f a = f b → a = b)
    (reflect : ∀ x y, edge' (f x) (f y) → edge x y) (q : Nat) :
    (rankList U E edge q).length ≤ (rankList Z F edge' q).length := by
  let src := rankList U E edge q
  let target := rankList Z F edge' q
  have hnodup : (src.map (push f)).Nodup :=
    nodup_map_on _ (nodup_select E.nodup _) (fun _ _ _ _ he => push_injective inj he)
  have hsub : ∀ b ∈ src.map (push f), b ∈ target := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hi,hq⟩ := mem_rankList.mp ha
    apply mem_rankList.mpr
    refine ⟨?_, (push_card U Z inj a).trans hq⟩
    intro x y hx hy he
    obtain ⟨x₀,hx₀,rfl⟩ := has_push.mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := has_push.mp hy
    exact hi x₀ y₀ hx₀ hy₀ (reflect _ _ he)
  have hperm : (src.map (push f)).Perm
      (select target (fun b => b ∈ src.map (push f))) := by
    apply perm_of_mem_iff hnodup (nodup_select (nodup_select F.nodup _) _)
    intro b
    exact ⟨fun h => mem_select.mpr ⟨hsub b h,h⟩, fun h => (mem_select.mp h).2⟩
  have hlen := hperm.length_eq
  rw [List.length_map, ← count_length] at hlen
  have hu : count target (fun b => b ∈ src.map (push f)) ≤ total target (fun _ => 1) := by
    apply total_mono
    intro b _
    classical
    by_cases h : b ∈ src.map (push f) <;> simp [indicator,h]
  rw [total_one, ← hlen] at hu
  exact hu

theorem get_unique {xs : List V} (hd : xs.Nodup) {a b : Fin xs.length}
    (h : xs.get a = xs.get b) : a = b := by
  induction xs with
  | nil => exact Fin.elim0 a
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp hd
    refine Fin.cases ?_ (fun a' => ?_) a h <;> clear h
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro _; rfl
      · intro hh
        have hg : x = xs.get b' := hh
        exact False.elim (hnd.1 (List.mem_iff_get.mpr ⟨b',hg.symm⟩))
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro hh
        have hg : xs.get a' = x := hh
        exact False.elim (hnd.1 (List.mem_iff_get.mpr ⟨a',hg⟩))
      · intro hh
        exact congrArg Fin.succ (ih hnd.2 hh)

noncomputable def indexOf (U : Listing V) (x : V) : Fin U.items.length :=
  Classical.choose (List.mem_iff_get.mp (U.full x))

theorem get_indexOf (U : Listing V) (x : V) : U.items.get (indexOf U x) = x :=
  Classical.choose_spec (List.mem_iff_get.mp (U.full x))

theorem indexOf_get (U : Listing V) (i : Fin U.items.length) :
    indexOf U (U.items.get i) = i := get_unique U.nodup (get_indexOf U _)

/-- Enumerate every genuine Boolean vertex set on an arbitrary finite vertex list. -/
noncomputable def setListing (U : Listing V) : Listing (Set V) :=
  ((Listing.bool).functions U.items.length).image
    (fun s x => s (indexOf U x))
    (fun s i => s (U.items.get i))
    (fun s => funext (fun i => congrArg s (indexOf_get U i)))
    (fun s => funext (fun x => congrArg s (get_indexOf U x)))

/-- The forest whose component i is a path on w(i) vertices. The ambient
width n is only a capacity bound; zero-length components are permitted. -/
abbrev PathVertices (m n : Nat) (w : Fin m → Nat) :=
  {p : Fin m × Fin n // p.2.val < w p.1}

noncomputable def pathVertices (m n : Nat) (w : Fin m → Nat) :
    Listing (PathVertices m n w) :=
  ((Listing.fin m).prod (Listing.fin n)).subtype (fun p => p.2.val < w p.1)

def pathCoord {m n : Nat} {w : Fin m → Nat} (x : PathVertices m n w) : Fin m × Nat :=
  (x.val.1,x.val.2.val)

theorem pathCoord_inj {m n : Nat} {w : Fin m → Nat}
    (a b : PathVertices m n w) (h : pathCoord a = pathCoord b) : a = b :=
  Subtype.ext (Prod.ext (congrArg (fun p : Fin m × Nat => p.1) h)
    (Fin.ext (congrArg (fun p : Fin m × Nat => p.2) h)))

noncomputable def pathRankList (m n : Nat) (w : Fin m → Nat) (q : Nat) :
    List (Set (PathVertices m n w)) :=
  rankList (pathVertices m n w) (setListing (pathVertices m n w)) (pathEdge pathCoord) q

theorem pathRankList_lengths_mono {m n : Nat} {w w' : Fin m → Nat}
    (hw : ∀ i, w i ≤ w' i) (q : Nat) :
    (pathRankList m n w q).length ≤ (pathRankList m n w' q).length := by
  let f : PathVertices m n w → PathVertices m n w' := fun p => ⟨p.val,Nat.lt_of_lt_of_le p.property (hw _)⟩
  apply rankList_le_embedding (pathVertices m n w) (pathVertices m n w')
    (setListing (pathVertices m n w)) (setListing (pathVertices m n w'))
    (pathEdge pathCoord) (pathEdge pathCoord) (f := f) _ _ q
  · intro a b h
    exact Subtype.ext (congrArg (fun p : PathVertices m n w' => p.val) h)
  · intro x y he
    exact he

theorem pathRankList_ranks_mono {m n : Nat} {w : Fin m → Nat} {lo hi : Nat}
    (hlo : lo ≤ hi) (hN : 4 * (hi-1) + 1 ≤ (pathVertices m n w).items.length) :
    (pathRankList m n w lo).length ≤ (pathRankList m n w hi).length :=
  pathRankList_mono_interval _ _ _ pathCoord_inj hlo hN

theorem count_indices_initial (n t : Nat) :
    count (indices n) (fun x => x.val < t) = min n t := by
  induction n generalizing t with
  | zero => simp [indices,count]
  | succ n ih =>
    cases t with
    | zero =>
      rw [count_zero (fun x _ hx => Nat.not_lt_zero _ hx)]
      exact (Nat.min_zero _).symm
    | succ t =>
      change indicator ((0 : Fin (n+1)).val < t+1) +
        total ((indices n).map Fin.succ) (fun x => indicator (x.val < t+1)) = min (n+1) (t+1)
      rw [total_map]
      have h : total (indices n) (fun x => indicator (x.succ.val < t+1)) =
          count (indices n) (fun x => x.val < t) := by
        apply count_congr
        intro x _
        exact Nat.succ_lt_succ_iff
      rw [h,ih]
      have hhead : indicator ((0 : Fin (n+1)).val < t+1) = 1 := if_pos (by simp)
      rw [hhead]
      omega

theorem pathVertices_length (m n : Nat) (w : Fin m → Nat)
    (bound : ∀ i, w i ≤ n) :
    (pathVertices m n w).items.length = total (indices m) w := by
  simp only [pathVertices, Listing.subtype, List.length_map, List.length_attach, ← count_length]
  change count (CountingPair (indices m) (indices n)) (fun p => p.2.val < w p.1) = _
  unfold count
  rw [total_countingPair]
  apply total_congr_on
  intro i _
  change count (indices n) (fun x => x.val < w i) = w i
  rw [count_indices_initial, Nat.min_eq_right (bound i)]

theorem pathForest_completion_compare {m n : Nat} {small large : Fin m → Nat} {lo hi : Nat}
    (embed : ∀ i, small i ≤ large i) (bound : ∀ i, large i ≤ n) (ranks : lo ≤ hi)
    (budget : 4 * (hi-1)+1 ≤ total (indices m) large) :
    (pathRankList m n small lo).length ≤ (pathRankList m n large hi).length := by
  apply Nat.le_trans (pathRankList_lengths_mono embed lo)
  exact pathRankList_ranks_mono ranks (by simpa only [pathVertices_length m n large bound] using budget)

end Uniform.PathCounting
