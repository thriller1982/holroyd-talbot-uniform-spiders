module

/- SPDX-License-Identifier: MIT -/
public import Uniform.TraceFibre
public import Uniform.PathCounting

@[expose] public section

namespace Uniform.CentrePhase
open PairSeat
open Uniform

variable {m ell : Nat}

abbrev Site (m ell : Nat) := Fin m × Fin ell

def armSites (m ell : Nat) : Listing (Site m ell) :=
  (Listing.fin m).prod (Listing.fin ell)

theorem armSites_length (m ell : Nat) :
    (armSites m ell).items.length = m * ell := by
  change (CountingPair (indices m) (indices ell)).length = m * ell
  have he (n : Nat) : (indices n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [indices, ih]
  calc
    _ = total (CountingPair (indices m) (indices ell)) (fun _ => 1) := by
      rw [total_const, Nat.mul_one]
    _ = _ := by
      rw [total_countingPair]
      simp [total_const, he]

def position (s : Site m ell) : Vertex m ell := .arm s.1 s.2

def coords (s : Site m ell) : Fin m × Nat := (s.1, s.2.val)

theorem coords_injective {s t : Site m ell} (h : coords s = coords t) : s = t := by
  exact Prod.ext (congrArg (fun q : Fin m × Nat => q.1) h) (Fin.ext (congrArg (fun q : Fin m × Nat => q.2) h))

theorem pathEdge_iff (s t : Site m ell) :
    PathCounting.pathEdge coords s t ↔ Edge (position s) (position t) := Iff.rfl

def armsOf (A : VertexSet m ell) (s : Site m ell) : Bool := A (position s)

theorem armsOf_off_card {A : VertexSet m ell} (hc : A .centre = false) :
    PathCounting.card (armSites m ell) (armsOf A) = Uniform.card A := by
  classical
  rw [card_eq_count]
  unfold PathCounting.card
  change count (CountingPair (indices m) (indices ell)) (PathCounting.Has (armsOf A)) =
    count (.centre :: (CountingPair (indices m) (indices ell)).map position) (Has A)
  change _ = indicator (Has A .centre) + total ((CountingPair (indices m) (indices ell)).map position) (fun v => indicator (Has A v))
  rw [total_map]
  rw [show indicator (Has A .centre) = 0 by simp [Has, hc, indicator], Nat.zero_add]
  rfl

/-- Count actual noncentral replacement vertices after excluding the bad neighbor’s
    visible labels. The budget for that exclusion is supplied as a vertex list. -/
noncomputable def candidates (D : VertexSet m ell) (excluded : List (Site m ell)) :
    List (Site m ell) :=
  select (armSites m ell).items (fun x =>
    PathCounting.Available (PathCounting.pathEdge coords) (armsOf D) x ∧ x ∉ excluded)

theorem count_excluded_le {α : Type} (U : Listing α) (excluded : List α) :
    count U.items (fun x => x ∈ excluded) ≤ excluded.length := by
  classical
  induction excluded with
  | nil =>
    rw [count_zero (fun x _ => by simp)]
    simp
  | cons w ws ih =>
    have h : count U.items (fun x => x ∈ w :: ws) ≤
        count U.items (fun x => x = w) + count U.items (fun x => x ∈ ws) := by
      unfold count
      rw [← total_add]
      apply total_mono
      intro x _
      by_cases hx : x = w <;> by_cases hy : x ∈ ws <;>
        simp [indicator, List.mem_cons, hx, hy]
    rw [count_once U.nodup (U.full w)] at h
    simp only [List.length_cons]
    omega

theorem candidates_lower (D : VertexSet m ell) (hc : D .centre = false)
    (excluded : List (Site m ell)) :
    m * ell ≤ (candidates D excluded).length + 3 * Uniform.card D + excluded.length := by
  classical
  let U := armSites m ell
  let available := PathCounting.Available (PathCounting.pathEdge coords) (armsOf D)
  have he := PathCounting.availability_bound U (PathCounting.pathEdge coords)
    (PathCounting.pathEdge_degree U coords (fun _ _ => coords_injective)) (armsOf D)
  have hs : count U.items available ≤
      count U.items (fun x => available x ∧ x ∉ excluded) +
      count U.items (fun x => x ∈ excluded) := by
    unfold count
    rw [← total_add]
    apply total_mono
    intro x _
    by_cases h : available x <;> by_cases k : x ∈ excluded <;> simp [indicator, h, k]
  have hx := count_excluded_le U excluded
  have hcard := armsOf_off_card hc
  change m * ell ≤ (candidates D excluded).length + 3 * Uniform.card D + excluded.length
  change (armSites m ell).items.length ≤ count U.items available +
    3 * PathCounting.card (armSites m ell) (armsOf D) at he
  rw [armSites_length, hcard] at he
  have ht : count U.items (fun x => available x ∧ x ∉ excluded) =
    (candidates D excluded).length := count_length _ _
  omega


theorem candidate_available {D : VertexSet m ell} (hc : D .centre = false)
    {excluded : List (Site m ell)} {x : Site m ell} (hx : x ∈ candidates D excluded) :
    PathCounting.Available Edge D (position x) := by
  have ha := (mem_select.mp hx).2.1
  intro v hv
  cases v with
  | centre => simp [Has, hc, PathCounting.Has] at hv
  | arm i k =>
    have hv' : PathCounting.Has (armsOf D) (i,k) := hv
    have hh := ha (i,k) hv'
    refine ⟨?_, fun he => hh.2 ((pathEdge_iff (i,k) x).mpr he)⟩
    intro he
    rcases x with ⟨j,t⟩
    simp [position] at he
    exact hh.1 (Prod.ext he.1 he.2)

theorem centre_replacement_row {A : VertexSet m ell} {r : Nat} (h : 2 ≤ ell)
    (hc : Has A .centre) (hA : RankIndependent r A) (hr : 1 ≤ r)
    (excluded : List (Site m ell)) (he : excluded.length ≤ r - 1)
    (budget : 5 * r - 4 ≤ m * ell) :
    let D := centreOff h A
    r ≤ (candidates D excluded).length ∧
    ∀ x ∈ candidates D excluded,
      let T := PathCounting.add D (position x)
      RankIndependent r T ∧ T .centre = false ∧
      centreBack h (PathCounting.del T (position x)) = A := by
  let D := centreOff h A
  have hc' : D .centre = false := rfl
  have hcD : Uniform.card D + 1 = r := by
    exact (centreOff_card (h := h) hc).trans hA.2
  have hl := candidates_lower D hc' excluded
  constructor
  · change r ≤ (candidates D excluded).length
    omega
  · intro x hx
    let T := PathCounting.add D (position x)
    have hxv := candidate_available hc' hx
    have hne := PathCounting.available_not_mem hxv
    have hD : PathCounting.Independent (@Edge m ell) D :=
      fun u v hu hv => centreOff_independent (h := h) hc hA.1 (u := u) (v := v) hu hv
    have hTT : PathCounting.Independent (@Edge m ell) T :=
      PathCounting.independent_add (fun u v => @edge_symm m ell u v) edge_irrefl hD hxv
    have hT : Independent T := fun {u v} hu hv => hTT u v hu hv
    have htc : Uniform.card T = r := by
      rw [card_eq_count]
      change PathCounting.card (vertices m ell) T = r
      rw [show T = PathCounting.add D (position x) from rfl, PathCounting.card_add _ hne]
      change count (vertices m ell).items (Has D) + 1 = r
      rwa [← card_eq_count]
    have hcv : Vertex.centre ≠ position x := by cases x; simp [position]
    have htemp : T .centre = false := by
      classical
      simp [T, PathCounting.add, hcv, hc']
    refine ⟨⟨hT, htc⟩, htemp, ?_⟩
    rw [PathCounting.del_add hne]
    exact centreOff_left hc


/-- The extra site is the column fingerprint: at a fixed target it determines the source.
    In particular, different ways to choose a bad neighbor do not multiply a column. -/
theorem centre_replacement_fingerprint {A B : VertexSet m ell} {r : Nat} (h : 2 ≤ ell)
    (hcA : Has A .centre) (hcB : Has B .centre) (hA : RankIndependent r A)
    (hB : RankIndependent r B) (hr : 1 ≤ r)
    {XA XB : List (Site m ell)} (hXA : XA.length ≤ r - 1) (hXB : XB.length ≤ r - 1)
    (budget : 5 * r - 4 ≤ m * ell) {x : Site m ell}
    (hx : x ∈ candidates (centreOff h A) XA)
    (hy : x ∈ candidates (centreOff h B) XB)
    (he : PathCounting.add (centreOff h A) (position x) =
      PathCounting.add (centreOff h B) (position x)) : A = B := by
  have ha := (centre_replacement_row h hcA hA hr XA hXA budget).2 x hx
  have hb := (centre_replacement_row h hcB hB hr XB hXB budget).2 x hy
  rw [← ha.2.2, ← hb.2.2, he]

/-- Every distinct candidate in a row gives a distinct target independent set. -/
theorem centre_replacement_row_distinct {A : VertexSet m ell} (h : 2 ≤ ell)
    {excluded : List (Site m ell)} {x y : Site m ell}
    (hx : x ∈ candidates (centreOff h A) excluded)
    (he : PathCounting.add (centreOff h A) (position x) =
      PathCounting.add (centreOff h A) (position y)) : x = y := by
  have hno := PathCounting.available_not_mem (candidate_available (D := centreOff h A) rfl hx)
  have he' := PathCounting.add_injective (centreOff h A) hno he
  rcases x with ⟨i,k⟩
  rcases y with ⟨j,t⟩
  cases he'
  rfl


abbrev Transition (m ell : Nat) := VertexSet m ell × Site m ell

noncomputable def target (h : 2 ≤ ell) (e : Transition m ell) : VertexSet m ell :=
  PathCounting.add (centreOff h e.1) (position e.2)

private theorem length_const_fibre {ι α : Type} (es : List ι) (f : ι → α) (a : α) :
    Capacity.fibreMass es f (fun _ => 1) a = (select es (fun e => f e = a)).length := by
  classical
  unfold Capacity.fibreMass
  rw [← total_select, total_const, Nat.mul_one]

/-- Every distinct source object has enough distinct legal completions.  Across
    sources, an actual new-set vertex is the unique fingerprint for each arrival. -/
theorem centre_replacement_card {r : Nat} (h : 2 ≤ ell) (hr : 1 ≤ r)
    {F : List (VertexSet m ell)} (hF : F.Nodup)
    (source_ok : ∀ A ∈ F, Has A .centre ∧ RankIndependent r A)
    (excluded : VertexSet m ell → List (Site m ell))
    (small : ∀ A ∈ F, (excluded A).length ≤ r - 1)
    (budget : 5 * r - 4 ≤ m * ell) :
    ∃ G : List (VertexSet m ell), G.Nodup ∧ F.length ≤ G.length ∧
      ∀ B ∈ G, ∃ A ∈ F, ∃ x ∈ candidates (centreOff h A) (excluded A),
        B = target h (A,x) ∧ RankIndependent r B ∧ B .centre = false := by
  classical
  let es : List (Transition m ell) := select (CountingPair F (armSites m ell).items)
    (fun e => e.2 ∈ candidates (centreOff h e.1) (excluded e.1))
  have hes : es.Nodup := nodup_select (nodup_countingPair hF (armSites m ell).nodup) _
  have memEs (A : VertexSet m ell) (x : Site m ell) :
      (A,x) ∈ es ↔ A ∈ F ∧ x ∈ candidates (centreOff h A) (excluded A) := by
    constructor
    · intro he
      exact ⟨(mem_countingPair.mp (mem_select.mp he).1).1, (mem_select.mp he).2⟩
    · intro he
      exact mem_select.mpr ⟨mem_countingPair.mpr ⟨he.1, (armSites m ell).full x⟩, he.2⟩
  let G := select (vertexSets m ell).items (fun B => ∃ e ∈ es, target h e = B)
  have hG : G.Nodup := nodup_select (vertexSets m ell).nodup _
  have Gmem (e : Transition m ell) (he : e ∈ es) : target h e ∈ G :=
    mem_select.mpr ⟨(vertexSets m ell).full _, e, he, rfl⟩
  refine ⟨G, hG, ?_, ?_⟩
  · apply Capacity.card_le_of_transfer hF hG es Prod.fst (target h) (fun _ => 1)
      (fun e he => (memEs e.1 e.2 |>.mp he).1) Gmem r hr
    · intro A hA
      rw [length_const_fibre]
      let row := candidates (centreOff h A) (excluded A)
      have hrw := (centre_replacement_row h (source_ok A hA).1 (source_ok A hA).2
        hr (excluded A) (small A hA) budget).1
      refine Nat.le_trans hrw ?_
      let f : Site m ell → Transition m ell := fun x => (A,x)
      have hn : (row.map f).Nodup := nodup_map_on f (nodup_select (armSites m ell).nodup _)
        (fun _ _ _ _ he => congrArg (fun e : Transition m ell => e.2) he)
      have hlen := length_le_of_subset hn (ys := select es (fun e => e.1 = A))
        (fun e he => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
          exact mem_select.mpr ⟨(memEs A x).mpr ⟨hA,hx⟩,rfl⟩)
      simpa using hlen
    · intro B hB
      rw [length_const_fibre]
      let col := select es (fun e => target h e = B)
      have hB' : RankIndependent r B := by
        obtain ⟨e, he, eq⟩ := (mem_select.mp hB).2
        rcases e with ⟨A,x⟩
        obtain ⟨ha, hx⟩ := (memEs A x).mp he
        have HH := (centre_replacement_row h (source_ok A ha).1 (source_ok A ha).2
          hr (excluded A) (small A ha) budget).2 x hx
        exact eq ▸ HH.1
      let f : Transition m ell → Vertex m ell := fun e => position e.2
      have hn : (col.map f).Nodup := by
        apply nodup_map_on f (nodup_select hes _)
        rintro ⟨A,x⟩ ha ⟨B',y⟩ hb hxy
        have hxy' : x = y := by
          rcases x with ⟨i,k⟩
          rcases y with ⟨j,t⟩
          cases hxy
          rfl
        subst y
        obtain ⟨hA,hx⟩ := (memEs A x).mp (mem_select.mp ha).1
        obtain ⟨hB,hx'⟩ := (memEs B' x).mp (mem_select.mp hb).1
        have he := (mem_select.mp ha).2.trans (mem_select.mp hb).2.symm
        have he' := centre_replacement_fingerprint h (source_ok A hA).1 (source_ok B' hB).1
          (source_ok A hA).2 (source_ok B' hB).2 hr (small A hA) (small B' hB) budget hx hx' he
        subst B'
        rfl
      have hlen := length_le_of_subset hn (ys := select (vertices m ell).items (Has B))
        (fun v hv => by
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
          have hm : Has (target h e) (position e.2) := PathCounting.has_add.mpr (.inl rfl)
          exact mem_select.mpr ⟨(vertices m ell).full _, (mem_select.mp he).2 ▸ hm⟩)
      rw [List.length_map] at hlen
      have heq : (select (vertices m ell).items (Has B)).length = r := by
        calc
          _ = count (vertices m ell).items (Has B) := (count_length _ _).symm
          _ = Uniform.card B := (card_eq_count B).symm
          _ = r := hB'.2
      exact Nat.le_trans hlen (Nat.le_of_eq heq)
  · intro B hb
    obtain ⟨e, he, rfl⟩ := (mem_select.mp hb).2
    rcases e with ⟨A,x⟩
    obtain ⟨ha,hx⟩ := (memEs A x).mp he
    have H := (centre_replacement_row h (source_ok A ha).1 (source_ok A ha).2
      hr (excluded A) (small A ha) budget).2 x hx
    exact ⟨A,ha,x,hx,rfl,H.1,H.2.1⟩

end Uniform.CentrePhase
