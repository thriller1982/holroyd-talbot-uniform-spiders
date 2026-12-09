/- SPDX-License-Identifier: MIT -/
import Uniform.SpiderForest

namespace Uniform.LeafFormula

open PairSeat
open PathCounting (Set add del has_add has_del)
open PairedEndpoint (ForestSite forestSites forestEdge forestRank rightSite)

variable {m n : Nat}

/-- Removing the fixed right endpoint and its possible predecessor shortens
    precisely its own path by two, truncated at zero. -/
def residualLengths (n : Nat) (i : Fin m) (j : Fin m) : Nat :=
  if j = i then n - 2 else n

theorem forest_leaf_count (hn : 0 < n) (i : Fin m) (q : Nat) :
    count (forestRank m n (q+1)) (fun X => PathCounting.Has X (rightSite hn i)) =
      (PathCounting.pathRankList m n (residualLengths n i) q).length := by
  classical
  let V := PathCounting.PathVertices m n (residualLengths n i)
  let U := PathCounting.pathVertices m n (residualLengths n i)
  let f : V → ForestSite m n := Subtype.val
  let z := rightSite hn i
  let edge : V → V → Prop := PathCounting.pathEdge PathCounting.pathCoord
  let extend : Set V → Set (ForestSite m n) := fun Y => add (PathCounting.push f Y) z
  let restrict : Set (ForestSite m n) → Set V := fun X u => X (f u)
  let S := PathCounting.pathRankList m n (residualLengths n i) q
  let T := select (forestRank m n (q+1)) (fun X => PathCounting.Has X z)
  have hf (u v : V) (he : f u = f v) : u = v := Subtype.ext he
  have hedge (u v : V) : forestEdge (f u) (f v) ↔ edge u v := Iff.rfl
  have hfar (u : V) : f u ≠ z ∧ ¬ forestEdge (f u) z := by
    have hu := u.property
    constructor
    · intro he
      have ha : u.val.1 = i := congrArg Prod.fst he
      have hb : u.val.2.val = n-1 := congrArg (fun x : ForestSite m n => x.2.val) he
      have hu' : u.val.2.val < n-2 := by simpa [residualLengths, ha] using hu
      omega
    · intro he
      change u.val.1 = i ∧ (u.val.2.val + 1 = n-1 ∨ (n-1)+1 = u.val.2.val) at he
      have hu' : u.val.2.val < n-2 := by simpa [residualLengths, he.1] using hu
      omega
  have hallowed {x : ForestSite m n} (hz : x ≠ z) (he : ¬ forestEdge x z) :
      x.2.val < residualLengths n i x.1 := by
    by_cases hh : x.1 = i
    · simp [residualLengths,hh]
      have hlast : x.2.val ≠ n-1 := by
        intro e
        exact hz (Prod.ext hh (Fin.ext e))
      have hprev : x.2.val + 1 ≠ n-1 := by
        intro e
        exact he ⟨hh, Or.inl e⟩
      have hlt := x.2.isLt
      omega
    · simp [residualLengths, hh]
  have hnov (Y : Set V) : ¬ PathCounting.Has (PathCounting.push f Y) z := by
    intro hz
    obtain ⟨u, _, he⟩ := PathCounting.has_push.mp hz
    exact (hfar u).1 he
  have hinj (Y Z : Set V) (he : extend Y = extend Z) : Y = Z := by
    have e := congrArg (fun X => del X z) he
    change del (add (PathCounting.push f Y) z) z = del (add (PathCounting.push f Z) z) z at e
    rw [PathCounting.del_add (hnov Y), PathCounting.del_add (hnov Z)] at e
    exact PathCounting.push_injective hf e
  have hcard (Y : Set V) :
      PathCounting.card (forestSites m n) (extend Y) = PathCounting.card U Y + 1 := by
    unfold extend
    rw [PathCounting.card_add _ (hnov Y), PathCounting.push_card U _ hf]
  have hS (Y : Set V) : Y ∈ S ↔ PathCounting.Independent edge Y ∧ PathCounting.card U Y = q :=
    PathCounting.mem_rankList
  have hT (X : Set (ForestSite m n)) :
      X ∈ T ↔ (PathCounting.Independent forestEdge X ∧
        PathCounting.card (forestSites m n) X = q+1) ∧ PathCounting.Has X z := by
    rw [mem_select]
    exact and_congr_left (fun _ => PathCounting.mem_rankList)
  have hExt (Y : Set V) (hI : PathCounting.Independent edge Y) :
      PathCounting.Independent forestEdge (extend Y) := by
    apply PathCounting.independent_add
      (PathCounting.pathEdge_symm _) (PathCounting.pathEdge_irrefl _)
    · intro a b ha hb he
      obtain ⟨v,hv,rfl⟩ := PathCounting.has_push.mp ha
      obtain ⟨u,hu,rfl⟩ := PathCounting.has_push.mp hb
      exact hI v u hv hu ((hedge v u).mp he)
    · intro a ha
      obtain ⟨u,_,rfl⟩ := PathCounting.has_push.mp ha
      exact ⟨(hfar u).1.symm, (hfar u).2⟩
  have hEq {X : Set (ForestSite m n)} (hI : PathCounting.Independent forestEdge X)
      (hz : PathCounting.Has X z) : extend (restrict X) = X := by
    apply PathCounting.ext
    intro a
    change PathCounting.Has (add (PathCounting.push f (restrict X)) z) a ↔ _
    rw [has_add]
    constructor
    · intro h
      rcases h with e | hp
      · exact e.symm ▸ hz
      · obtain ⟨u, hu, rfl⟩ := PathCounting.has_push.mp hp
        exact hu
    · intro ha
      by_cases h : a = z
      · exact Or.inl h
      · exact Or.inr (PathCounting.has_push.mpr ⟨⟨a,hallowed h (hI a z ha hz)⟩,ha,rfl⟩)
  have nodupRank (L : Listing (Set V)) :
      (PathCounting.rankList U L edge q).Nodup := nodup_select L.nodup _
  have hnS : S.Nodup := nodupRank _
  have hnT : T.Nodup := nodup_select
    (nodup_select (PathCounting.setListing (forestSites m n)).nodup _) _
  have hp : (S.map extend).Perm T := by
    apply perm_of_mem_iff (nodup_map_on _ hnS (fun a _ b _ => hinj a b)) hnT
    intro X
    rw [List.mem_map, hT]
    constructor
    · rintro ⟨Y,HY,rfl⟩
      obtain ⟨hI,hC⟩ := (hS Y).mp HY
      exact ⟨⟨hExt Y hI, (hcard Y).trans (congrArg (fun n => n+1) hC)⟩,has_add.mpr (.inl rfl)⟩
    · rintro ⟨⟨hI,hC⟩, hz⟩
      let Y := restrict X
      have hE : extend Y = X := hEq hI hz
      refine ⟨Y, (hS Y).mpr ⟨?_, ?_⟩, hE⟩
      · intro a b ha hb he
        exact hI (f a) (f b) ha hb ((hedge a b).mpr he)
      · have hc := hcard Y
        rw [hE,hC] at hc
        omega
  rw [count_length]
  simpa only [List.length_map] using hp.length_eq.symm

theorem forest_leaf_count_zero (hn : 0 < n) (i : Fin m) :
    count (forestRank m n 0) (fun X => PathCounting.Has X (rightSite hn i)) = 0 := by
  apply count_zero
  intro X hx hX
  have hC := (PathCounting.mem_rankList.mp hx).2
  have hdel := PathCounting.card_del (forestSites m n) hX
  omega

/-- Exact residual-forest version of the leaf-star formula. The center-on
    summand vanishes at rank one, as required by the negative-degree convention. -/
theorem leaf_star_residual (hn : 0 < n) (i : Fin m) (r : Nat) (hr : 1 ≤ r) :
    (Uniform.vertexStar r (Uniform.leaf i (Nat.zero_lt_succ n))).items.length =
      (PathCounting.pathRankList m (n+1) (residualLengths (n+1) i) (r-1)).length +
      if 2 ≤ r then
        (PathCounting.pathRankList m n (residualLengths n i) (r-2)).length
      else 0 := by
  rw [SpiderForest.leaf_star_split hn hr i]
  cases r with
  | zero => omega
  | succ k =>
    rw [forest_leaf_count (Nat.zero_lt_succ n) i k]
    cases k with
    | zero => simp [forest_leaf_count_zero hn i]
    | succ k =>
      rw [if_pos (by omega : 2 ≤ k+1+1)]
      rw [show (k+1+1)-1 = k+1 from by omega, forest_leaf_count hn i k]
      rfl

/- The coefficient calculation uses arm words over an ambient Fin n, with
   every position beyond the specified path length forced to be absent. -/

private def armEdge {n : Nat} (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private def armValid {n : Nat} (k : Nat) (A : Set (Fin n)) : Prop :=
  PathCounting.Independent armEdge A ∧ ∀ x, PathCounting.Has A x → x.val < k

private noncomputable def armWords (n : Nat) : Listing (Set (Fin n)) :=
  PathCounting.setListing (Listing.fin n)

private noncomputable def armSize {n : Nat} (A : Set (Fin n)) : Nat :=
  PathCounting.card (Listing.fin n) A

/-- Count the independent q-sets in the initial k sites of one path. -/
noncomputable def pathCoeff (n k q : Nat) : Nat :=
  count (armWords n).items (fun A => armValid k A ∧ armSize A = q)

private noncomputable def armTable (m n : Nat) : Listing (Fin m → Set (Fin n)) :=
  (armWords n).functions m

private noncomputable def tableRank {m n : Nat} (A : Fin m → Set (Fin n)) : Nat :=
  total (indices m) (fun i => armSize (A i))

private def tableValid {m n : Nat} (w : Fin m → Nat) (A : Fin m → Set (Fin n)) : Prop :=
  ∀ i, armValid (w i) (A i)

private noncomputable def tableCoeff {m n : Nat} (w : Fin m → Nat) (q : Nat) : Nat :=
  count (armTable m n).items (fun A => tableValid w A ∧ tableRank A = q)

private theorem tableRank_succ {m n : Nat} (a : Set (Fin n)) (A : Fin m → Set (Fin n)) :
    tableRank (Fin.cases a A) = armSize a + tableRank A := by
  unfold tableRank
  change armSize (Fin.cases a A 0) +
    total ((indices m).map Fin.succ) (fun i => armSize (Fin.cases a A i)) = _
  rw [total_map]
  simp

private theorem tableValid_succ {m n : Nat} (w : Fin (m+1) → Nat)
    (a : Set (Fin n)) (A : Fin m → Set (Fin n)) :
    tableValid w (Fin.cases a A) ↔ armValid (w 0) a ∧
      tableValid (fun i : Fin m => w i.succ) A := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h.1
    · simpa using h.2 j

private theorem tableCoeff_succ {m n : Nat} (w : Fin (m+1) → Nat) (q : Nat) :
    tableCoeff (n := n) w q =
      total (indices (q+1)) (fun k => pathCoeff n (w 0) k.val *
        tableCoeff (n := n) (fun i : Fin m => w i.succ) (q-k.val)) := by
  classical
  let L := (armWords n).items
  let T := (armTable m n).items
  let tail := fun i : Fin m => w i.succ
  let K := q+1
  let O := Listing.fin K
  let p (a : Set (Fin n)) := armValid (w 0) a ∧ armSize a ≤ q
  let LL := select L p
  let rk (a : Set (Fin n)) := if h : armSize a ≤ q then
    (⟨armSize a, by omega⟩ : Fin K) else 0
  have hrk {a : Set (Fin n)} (ha : armSize a ≤ q) : (rk a).val = armSize a := by
    simp [rk, ha]
  have hrk_eq {a : Set (Fin n)} {k : Fin K} (ha : armSize a ≤ q) :
      rk a = k ↔ armSize a = k.val := by
    rw [← hrk ha]
    exact ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  unfold tableCoeff
  change count ((CountingPair L T).map (fun c => Fin.cases c.1 c.2))
    (fun A => tableValid w A ∧ tableRank A = q) = _
  unfold count
  rw [total_map, total_countingPair]
  have row (a : Set (Fin n)) : total T (fun A => indicator
      (tableValid w (Fin.cases a A) ∧ tableRank (Fin.cases a A) = q)) =
      indicator (p a) * tableCoeff (n := n) tail (q-armSize a) := by
    by_cases h : p a
    · rw [show indicator (p a) = 1 by simp only [indicator, if_pos h], Nat.one_mul]
      apply count_congr
      intro A _
      rw [tableValid_succ, tableRank_succ]
      change (armValid (w 0) a ∧ tableValid tail A) ∧ armSize a + tableRank A = q
        ↔ tableValid tail A ∧ tableRank A = q-armSize a
      have ha := h.1
      have hb := h.2
      constructor
      · intro hh
        exact ⟨hh.1.2, by omega⟩
      · intro hh
        exact ⟨⟨ha,hh.1⟩,by omega⟩
    · rw [show indicator (p a) = 0 by simp only [indicator, if_neg h], Nat.zero_mul]
      apply count_zero
      intro A _ hA
      rw [tableValid_succ, tableRank_succ] at hA
      exact h ⟨hA.1.1, by omega⟩
  change total L (fun a => total T (fun A => indicator
      (tableValid w (Fin.cases a A) ∧ tableRank (Fin.cases a A) = q))) = _
  rw [total_congr_on (fun a _ => row a), ← total_select]
  change total LL (fun a => tableCoeff (n := n) tail (q-armSize a)) = _
  rw [Erasure.total_split_weighted_fibres O.nodup rk (fun a _ => O.full (rk a))]
  apply total_congr_on
  intro k _
  have he (a : Set (Fin n)) :
      a ∈ select LL (fun a => k = rk a) ↔ a ∈ select L (fun a => armValid (w 0) a ∧ armSize a = k.val) := by
    simp only [LL, mem_select]
    constructor
    · intro ⟨⟨ha, hp⟩, hk⟩
      exact ⟨ha,hp.1,(hrk_eq hp.2).mp hk.symm⟩
    · intro ⟨ha,hv,hk⟩
      have hq : armSize a ≤ q := by have := k.isLt; omega
      exact ⟨⟨ha,hv,hq⟩,((hrk_eq hq).mpr hk).symm⟩
  have perm := perm_of_mem_iff (nodup_select (nodup_select (armWords n).nodup _) _)
    (nodup_select (armWords n).nodup _) he
  rw [total_perm perm]
  have hh : total (select L (fun a => armValid (w 0) a ∧ armSize a = k.val))
      (fun a => tableCoeff (n := n) tail (q-armSize a)) =
      total (select L (fun a => armValid (w 0) a ∧ armSize a = k.val))
      (fun _ => tableCoeff (n := n) tail (q-k.val)) := by
    apply total_congr_on
    intro a ha
    rw [(mem_select.mp ha).2.2]
  rw [hh,total_const, ← count_length]
  rfl

private noncomputable def toTable {m n : Nat} {w : Fin m → Nat}
    (X : Set (PathCounting.PathVertices m n w)) (i : Fin m) (x : Fin n) : Bool :=
  if h : x.val < w i then X ⟨(i,x),h⟩ else false

private theorem toTable_has {m n : Nat} {w : Fin m → Nat}
    {X : Set (PathCounting.PathVertices m n w)} {i : Fin m} {x : Fin n} :
    PathCounting.Has (toTable X i) x ↔
      ∃ h : x.val < w i, PathCounting.Has X ⟨(i,x),h⟩ := by
  classical
  by_cases h : x.val < w i <;> simp [PathCounting.Has, toTable, h]

private theorem table_rank_eq {m n : Nat} {w : Fin m → Nat}
    (X : Set (PathCounting.PathVertices m n w)) :
    tableRank (toTable X) = PathCounting.card (PathCounting.pathVertices m n w) X := by
  let f : PathCounting.PathVertices m n w → ForestSite m n := Subtype.val
  have hf (a b : PathCounting.PathVertices m n w) (h : f a = f b) : a = b := Subtype.ext h
  rw [← PathCounting.push_card (PathCounting.pathVertices m n w) (forestSites m n) hf X]
  unfold tableRank PathCounting.card count
  change _ = total (CountingPair (indices m) (indices n))
    (fun p => indicator (PathCounting.Has (PathCounting.push f X) p))
  rw [total_countingPair]
  apply total_congr_on
  intro i _
  apply total_congr_on
  intro j _
  apply indicator_congr
  rw [toTable_has, PathCounting.has_push]
  constructor
  · intro ⟨h,hX⟩
    exact ⟨⟨(i,j),h⟩,hX,rfl⟩
  · rintro ⟨⟨⟨i',j'⟩,h⟩, hX, he⟩
    change (i',j') = (i,j) at he
    cases he
    exact ⟨h, hX⟩

private theorem table_valid_iff {m n : Nat} {w : Fin m → Nat}
    (X : Set (PathCounting.PathVertices m n w)) :
    tableValid w (toTable X) ↔
      PathCounting.Independent (PathCounting.pathEdge PathCounting.pathCoord) X := by
  constructor
  · intro h a b ha hb he
    obtain ⟨⟨i,j⟩,hj⟩ := a
    obtain ⟨⟨i',j'⟩,hj'⟩ := b
    change i = i' ∧ armEdge j j' at he
    obtain ⟨rfl, e⟩ := he
    exact (h i).1 j j' (toTable_has.mpr ⟨hj,ha⟩) (toTable_has.mpr ⟨hj',hb⟩) e
  · intro h i
    refine ⟨?_, fun j hj => (toTable_has.mp hj).1⟩
    intro a b ha hb he
    obtain ⟨h₁,ha'⟩ := toTable_has.mp ha
    obtain ⟨h₂,hb'⟩ := toTable_has.mp hb
    exact h ⟨(i,a),h₁⟩ ⟨(i,b),h₂⟩ ha' hb' ⟨rfl,he⟩

private theorem tableCoeff_eq_pathRankList {m n : Nat} (w : Fin m → Nat) (q : Nat) :
    tableCoeff (n := n) w q = (PathCounting.pathRankList m n w q).length := by
  classical
  let U := PathCounting.pathVertices m n w
  let S := PathCounting.pathRankList m n w q
  let T := select (armTable m n).items (fun A => tableValid w A ∧ tableRank A = q)
  let inv (A : Fin m → Set (Fin n)) (x : PathCounting.PathVertices m n w) := A x.val.1 x.val.2
  have left (X : Set (PathCounting.PathVertices m n w)) : inv (toTable X) = X := by
    funext x
    simp [inv, toTable, x.property]
  have right (A : Fin m → Set (Fin n)) (h : tableValid w A) : toTable (inv A) = A := by
    funext i j
    by_cases hj : j.val < w i
    · simp [toTable, inv, hj]
    · have hnot : ¬ PathCounting.Has (A i) j := fun hh => hj ((h i).2 j hh)
      have hb : A i j = false := by cases hval : A i j <;> simp_all [PathCounting.Has]
      simp [toTable, hj, hb]
  have hSn : S.Nodup := nodup_select (PathCounting.setListing U).nodup _
  have hTn : T.Nodup := nodup_select (armTable m n).nodup _
  have hop : (S.map toTable).Perm T := by
    apply perm_of_mem_iff (nodup_map_on _ hSn (fun a _ b _ he => by
      simpa only [left] using congrArg inv he)) hTn
    intro A
    rw [List.mem_map, mem_select]
    constructor
    · rintro ⟨X,hXS,rfl⟩
      obtain ⟨hI,hC⟩ := PathCounting.mem_rankList.mp hXS
      exact ⟨(armTable m n).full _, (table_valid_iff X).mpr hI, (table_rank_eq X).trans hC⟩
    · rintro ⟨_,hA,hq⟩
      let X := inv A
      have e : toTable X = A := right A hA
      refine ⟨X,PathCounting.mem_rankList.mpr ⟨?_,?_⟩,e⟩
      · exact (table_valid_iff X).mp (e.symm ▸ hA)
      · rw [← table_rank_eq X, e, hq]
  rw [tableCoeff,count_length]
  simpa only [List.length_map] using hop.length_eq.symm

/-- Coefficients multiply by convolution. This recursion computes the
    coefficient of a product of the independence polynomials of the arms. -/
noncomputable def forestCoeff (n : Nat) : (m : Nat) → (Fin m → Nat) → Nat → Nat
  | 0, _, q => if q = 0 then 1 else 0
  | m+1, w, q =>
      total (indices (q+1)) (fun k => pathCoeff n (w 0) k.val *
        forestCoeff n m (fun i => w i.succ) (q-k.val))

private theorem tableCoeff_eq_forestCoeff (n m : Nat) (w : Fin m → Nat) (q : Nat) :
    tableCoeff (n := n) w q = forestCoeff n m w q := by
  classical
  induction m generalizing q with
  | zero =>
    change indicator (tableValid w (fun x => Fin.elim0 x) ∧ tableRank (fun x => Fin.elim0 x) = q) + 0 = _
    have hv : tableValid w (fun x => Fin.elim0 x : Fin 0 → Set (Fin n)) := fun i => Fin.elim0 i
    change indicator (tableValid w (fun x => Fin.elim0 x) ∧ 0 = q) + 0 = _
    simp [indicator, hv, forestCoeff, eq_comm]
  | succ m ih =>
    rw [tableCoeff_succ]
    unfold forestCoeff
    exact total_congr_on (fun k _ => by rw [ih])

theorem forestCoeff_eq_rank (n m : Nat) (w : Fin m → Nat) (q : Nat) :
    forestCoeff n m w q = (PathCounting.pathRankList m n w q).length :=
  (tableCoeff_eq_forestCoeff n m w q).symm.trans (tableCoeff_eq_pathRankList w q)

/-- Equation (1) for the actual spider leaf star, with [x^q] computed as
    ordinary finite convolution of actual path independence coefficients. -/
theorem leaf_star_coeff (hn : 0 < n) (i : Fin m) (r : Nat) (hr : 1 ≤ r) :
    (Uniform.vertexStar r (Uniform.leaf i (Nat.zero_lt_succ n))).items.length =
      forestCoeff (n+1) m (residualLengths (n+1) i) (r-1) +
      if 2 ≤ r then forestCoeff n m (residualLengths n i) (r-2) else 0 := by
  simp only [forestCoeff_eq_rank]
  exact leaf_star_residual hn i r hr

/-- Padding a k-site path with forced absences does not change any coefficient. -/
theorem pathCoeff_eq_path (n k q : Nat) (hk : k ≤ n) :
    pathCoeff n k q =
      (PathCounting.rankList (Listing.fin k) (armWords k) armEdge q).length := by
  let f (x : Fin k) : Fin n := ⟨x.val, Nat.lt_of_lt_of_le x.isLt hk⟩
  let inv (A : Set (Fin n)) (x : Fin k) := A (f x)
  let S := PathCounting.rankList (Listing.fin k) (armWords k) armEdge q
  let T := select (armWords n).items (fun A => armValid k A ∧ armSize A = q)
  have hf (a b : Fin k) (h : f a = f b) : a = b := Fin.ext (congrArg (fun x : Fin n => x.val) h)
  have edge_f (a b : Fin k) : armEdge (f a) (f b) ↔ armEdge a b := Iff.rfl
  have hc (X : Set (Fin k)) : armSize (PathCounting.push f X) = armSize X :=
    PathCounting.push_card _ _ hf X
  have recover (A : Set (Fin n)) (hv : armValid k A) : PathCounting.push f (inv A) = A := by
    apply PathCounting.ext
    intro x
    rw [PathCounting.has_push]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x.val,hv.2 x hx⟩,hx,Fin.ext rfl⟩
  have hnS : S.Nodup := nodup_select (armWords k).nodup _
  have hnT : T.Nodup := nodup_select (armWords n).nodup _
  have hp : (S.map (PathCounting.push f)).Perm T := by
    apply perm_of_mem_iff (nodup_map_on _ hnS (fun a _ b _ he =>
      PathCounting.push_injective hf he)) hnT
    intro A
    rw [List.mem_map, mem_select]
    constructor
    · rintro ⟨X,hXS,rfl⟩
      obtain ⟨hI,hC⟩ := PathCounting.mem_rankList.mp hXS
      refine ⟨(armWords n).full _, ⟨?_, ?_⟩, (hc X).trans hC⟩
      · intro a b ha hb he
        obtain ⟨u,hu,rfl⟩ := PathCounting.has_push.mp ha
        obtain ⟨v,hv,rfl⟩ := PathCounting.has_push.mp hb
        exact hI u v hu hv ((edge_f u v).mp he)
      · intro a ha
        obtain ⟨u,_,rfl⟩ := PathCounting.has_push.mp ha
        exact u.isLt
    · rintro ⟨_,hA,hC⟩
      refine ⟨inv A, PathCounting.mem_rankList.mpr ⟨?_, ?_⟩, recover A hA⟩
      · intro a b ha hb he
        exact hA.1 (f a) (f b) ha hb ((edge_f a b).mpr he)
      · have h := hc (inv A)
        rw [recover A hA, hC] at h
        exact h.symm
  rw [pathCoeff,count_length]
  simpa only [List.length_map] using hp.length_eq.symm

/-- Coefficient of the independence polynomial of the k-vertex path. -/
noncomputable def pathPolynomial (k q : Nat) : Nat :=
  (PathCounting.rankList (Listing.fin k) (armWords k) armEdge q).length

/-- Coefficient of the product of path independence polynomials, with the
    empty product equal to one. The order of the arm indices is fixed. -/
noncomputable def pathPolynomialProduct : (m : Nat) → (Fin m → Nat) → Nat → Nat
  | 0, _, q => if q = 0 then 1 else 0
  | m+1, w, q =>
      total (indices (q+1)) (fun k => pathPolynomial (w 0) k.val *
        pathPolynomialProduct m (fun i => w i.succ) (q-k.val))

theorem forestCoeff_eq_polynomialProduct (n m : Nat) (w : Fin m → Nat)
    (hw : ∀ i, w i ≤ n) (q : Nat) :
    forestCoeff n m w q = pathPolynomialProduct m w q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    unfold forestCoeff pathPolynomialProduct
    apply total_congr_on
    intro k _
    rw [pathCoeff_eq_path n (w 0) _ (hw 0), ih _ (fun i => hw i.succ)]
    rfl

theorem residualLengths_le (n : Nat) (i j : Fin m) : residualLengths n i j ≤ n := by
  unfold residualLengths
  split <;> omega

/-- Equation (1), with a genuine product of path independence polynomials:
    the selected arm contributes the shortened factor, all other arms the
    common full factor. It applies to every specified arm leaf. -/
theorem leaf_star_formula (hn : 0 < n) (i : Fin m) (r : Nat) (hr : 1 ≤ r) :
    (Uniform.vertexStar r (Uniform.leaf i (Nat.zero_lt_succ n))).items.length =
      pathPolynomialProduct m (residualLengths (n+1) i) (r-1) +
      if 2 ≤ r then pathPolynomialProduct m (residualLengths n i) (r-2) else 0 := by
  rw [leaf_star_coeff hn i r hr]
  simp only [forestCoeff_eq_polynomialProduct _ _ _ (residualLengths_le _ i)]


end Uniform.LeafFormula
