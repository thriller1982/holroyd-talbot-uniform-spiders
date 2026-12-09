module

/-
SPDX-License-Identifier: MIT
Rank-preserving exchanges for the uniform-spider graph.
-/
public import Uniform.Model
public import Uniform.Erasure

@[expose] public section

namespace Uniform
open PairSeat

variable {m ell : Nat}

def Exchange (u v : Vertex m ell) (A : VertexSet m ell) : VertexSet m ell :=
  fun x => A ((Bijection.swap u v).f x)

theorem exchange_involutive (u v : Vertex m ell) (A : VertexSet m ell) :
    Exchange u v (Exchange u v A) = A := by
  funext x
  exact congrArg A ((Bijection.swap u v).left x)

theorem exchange_injective (u v : Vertex m ell) {A B : VertexSet m ell}
    (h : Exchange u v A = Exchange u v B) : A = B := by
  rw [← exchange_involutive u v A, ← exchange_involutive u v B, h]

theorem exchange_card (u v : Vertex m ell) (A : VertexSet m ell) :
    card (Exchange u v A) = card A := by
  rw [card_eq_count, card_eq_count]
  exact (vertices m ell).count_image _ _ (Bijection.swap u v).left
    (Bijection.swap u v).right (Has A)

theorem exchange_has {u v : Vertex m ell} {A : VertexSet m ell}
    (huv : u ≠ v) (hu : Has A u) (hv : ¬ Has A v) (x : Vertex m ell) :
    Has (Exchange u v A) x ↔ x = v ∨ (x ≠ u ∧ Has A x) := by
  classical
  by_cases hx : x = u
  · subst x
    simp [Exchange, Has, Bijection.swap, huv]
    simpa [Has] using hv
  · by_cases hy : x = v
    · subst x
      simp [Exchange, Has, Bijection.swap, hx]
      exact hu
    · simp [Exchange, Has, Bijection.swap, hx, hy]

/-- Every new neighbor of the inserted point was either removed or forbidden. -/
theorem exchange_independent {u v : Vertex m ell} {A : VertexSet m ell}
    (huv : u ≠ v) (hu : Has A u) (hv : ¬ Has A v) (hI : Independent A)
    (hN : ∀ x, Edge v x → x = u ∨ ¬ Has A x) :
    Independent (Exchange u v A) := by
  intro x y hx hy he
  rcases (exchange_has huv hu hv x).mp hx with rfl | ⟨hxu,hxA⟩ <;>
    rcases (exchange_has huv hu hv y).mp hy with rfl | ⟨hyu,hyA⟩
  · exact edge_irrefl _ he
  · rcases hN y he with h | h
    · exact hyu h
    · exact h hyA
  · rcases hN x (edge_symm.mp he) with h | h
    · exact hxu h
    · exact h hxA
  · exact hI hxA hyA he

def beforeLeaf (i : Fin m) (h : 2 ≤ ell) : Vertex m ell := .arm i ⟨ell - 2, by omega⟩

theorem leaf_unique_neighbor (i : Fin m) (h : 2 ≤ ell) {x : Vertex m ell} :
    Edge (leaf i (by omega)) x ↔ x = beforeLeaf i h := by
  constructor
  · intro hx
    cases x with
    | centre =>
      change ell - 1 = 0 at hx
      omega
    | arm j k =>
      change i = j ∧ (ell - 1 + 1 = k.val ∨ k.val + 1 = ell - 1) at hx
      obtain ⟨rfl, hk⟩ := hx
      have ht := k.isLt
      exact congrArg (Vertex.arm i) (Fin.ext (by change k.val = ell - 2; omega))
  · rintro rfl
    change i = i ∧ (ell - 1 + 1 = ell - 2 ∨ ell - 2 + 1 = ell - 1)
    exact ⟨rfl, .inr (by omega)⟩

theorem beforeLeaf_ne_leaf (i : Fin m) (h : 2 ≤ ell) :
    beforeLeaf i h ≠ leaf i (by omega) := by
  intro he
  have hn := (leaf_unique_neighbor i h).mpr rfl
  rw [he] at hn
  exact edge_irrefl _ hn

theorem exchange_to_leaf {r : Nat} {A : VertexSet m ell}
    (i : Fin m) (h : 2 ≤ ell) (hA : RankIndependent r A)
    (hb : Has A (beforeLeaf i h)) :
    RankIndependent r (Exchange (beforeLeaf i h) (leaf i (by omega)) A) := by
  have hl : ¬ Has A (leaf i (by omega)) := fun hi =>
    hA.1 hi hb ((leaf_unique_neighbor i h).mpr rfl)
  exact ⟨exchange_independent (beforeLeaf_ne_leaf i h) hb hl hA.1
    (fun x hx => .inl ((leaf_unique_neighbor i h).mp hx)),
    (exchange_card _ _ A).trans hA.2⟩

def first (i : Fin m) (h : 2 ≤ ell) : Vertex m ell := .arm i ⟨0, by omega⟩

def second (i : Fin m) (h : 2 ≤ ell) : Vertex m ell := .arm i ⟨1, by omega⟩

theorem first_neighbors (i : Fin m) (h : 2 ≤ ell) {x : Vertex m ell} :
    Edge (first i h) x ↔ x = .centre ∨ x = second i h := by
  constructor
  · intro hx
    cases x with
    | centre => exact .inl rfl
    | arm j k =>
      change i = j ∧ (0 + 1 = k.val ∨ k.val + 1 = 0) at hx
      obtain ⟨rfl, hk⟩ := hx
      exact .inr (congrArg (Vertex.arm i) (Fin.ext (by change k.val = 1; omega)))
  · intro hx
    rcases hx with rfl | rfl
    · rfl
    · exact ⟨rfl, .inl rfl⟩

theorem second_ne_first (i : Fin m) (h : 2 ≤ ell) :
    second i h ≠ first i h := by
  intro he
  have hn := (first_neighbors i h).mpr (.inr rfl)
  rw [he] at hn
  exact edge_irrefl _ hn

theorem exchange_to_first {r : Nat} {A : VertexSet m ell}
    (i : Fin m) (h : 2 ≤ ell) (hA : RankIndependent r A)
    (hc : ¬ Has A .centre) (hb : Has A (second i h)) :
    RankIndependent r (Exchange (second i h) (first i h) A) := by
  have ha : ¬ Has A (first i h) := fun hi =>
    hA.1 hi hb ((first_neighbors i h).mpr (.inr rfl))
  have hN : ∀ x, Edge (first i h) x → x = second i h ∨ ¬ Has A x := by
    intro x hx
    rcases (first_neighbors i h).mp hx with rfl | hx
    · exact .inr hc
    · exact .inl hx
  exact ⟨exchange_independent (second_ne_first i h) hb ha hA.1 hN,
    (exchange_card _ _ A).trans hA.2⟩


/-- Erase the source label, renaming it to the destination on selected objects.
The selection may record an unchanged tag, for example membership of the centre. -/
def movedTrace {α ν : Type} (old : α → ν → Prop) (rename : α → Prop)
    (src dst : ν) (A : α) (x : ν) : Prop :=
  x ≠ src ∧ (old A x ∨ (x = dst ∧ rename A ∧ old A src))

/-- The same elementary compression step works for leaf-neighbor erasure and
for the joint centre/no-centre projection. The renamed side is not moved. -/
theorem shift_movedTrace_intersects {α ν : Type} {F : List α}
    {old : α → ν → Prop} {rename eligible : α → Prop} {move : α → α}
    {src dst : ν} (hsd : src ≠ dst)
    (hF : ∀ A ∈ F, ∀ B ∈ F, Erasure.Related old A B)
    (hE : ∀ A ∈ F, eligible A ↔ ¬ rename A ∧ old A src)
    (hdisj : ∀ A ∈ F, old A src → ¬ old A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ x,
      old (move A) x ↔ x = dst ∨ (x ≠ src ∧ old A x))
    :
    ∀ A ∈ Erasure.shift F eligible move, ∀ B ∈ Erasure.shift F eligible move,
      Erasure.Related (movedTrace old rename src dst) A B := by
  classical
  intro I hI J hJ
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hI
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hJ
  let T := Erasure.imageAt F eligible move
  have keep (C : α) (hm : C ∈ F) {x : ν} (hne : x ≠ src) (hx : old C x) :
      movedTrace old rename src dst (T C) x := by
    refine ⟨hne, .inl ?_⟩
    unfold T Erasure.imageAt
    split
    · rename_i h
      exact (hmove C hm h.1 x).mpr (.inr ⟨hne,hx⟩)
    · exact hx
  have at_dst (C : α) (hm : C ∈ F) (hx : old C src)
      (h : rename C ∨ (eligible C ∧ move C ∉ F)) :
      movedTrace old rename src dst (T C) dst := by
    refine ⟨Ne.symm hsd, ?_⟩
    unfold T Erasure.imageAt
    split
    · rename_i ht
      exact .inl ((hmove C hm ht.1 dst).mpr (.inl rfl))
    · rename_i hf
      rcases h with hr | ht
      · exact .inr ⟨rfl, hr, hx⟩
      · exact False.elim (hf ht)
  have retained (C D : α) (hC : C ∈ F) (hD : D ∈ F)
      (hc : old C src) (hd : old D src)
      (hf : ¬ (rename C ∨ (eligible C ∧ move C ∉ F))) :
      Erasure.Related (movedTrace old rename src dst) (T C) (T D) := by
    have hcE := (hE C hC).mpr ⟨fun h => hf (.inl h), hc⟩
    have hcM : move C ∈ F :=
      Classical.byContradiction fun h => hf (.inr ⟨hcE,h⟩)
    obtain ⟨x,hxD,hxM⟩ := hF D hD _ hcM
    rcases (hmove C hC hcE x).mp hxM with rfl | ⟨hne,hxC⟩
    · exact False.elim (hdisj D hD hd hxD)
    · exact ⟨x,keep C hC hne hxC,keep D hD hne hxD⟩
  change Erasure.Related (movedTrace old rename src dst) (T A) (T B)
  obtain ⟨x,hxA,hxB⟩ := hF A hA B hB
  by_cases hx : x = src
  · subst x
    by_cases h1 : rename A ∨ (eligible A ∧ move A ∉ F)
    · by_cases h2 : rename B ∨ (eligible B ∧ move B ∉ F)
      · exact ⟨dst,at_dst A hA hxA h1,at_dst B hB hxB h2⟩
      · obtain ⟨v,hvB,hvA⟩ := retained B A hB hA hxB hxA h2
        exact ⟨v,hvA,hvB⟩
    · exact retained A B hA hB hxA hxB h1
  · exact ⟨x,keep A hA hx hxA,keep B hB hx hxB⟩


/-- A fixed graph-to-label map for each centre state. Multiple erased vertices
are allowed, but active exchange endpoints must be labels with unique preimage. -/
def GraphTrace (label : Bool → Vertex m ell → Option (Vertex m ell))
    (A : VertexSet m ell) (x : Vertex m ell) : Prop :=
  ∃ y, Has A y ∧ label (A .centre) y = some x

def ProtectedLabel (label : Bool → Vertex m ell → Option (Vertex m ell))
    (p : Vertex m ell) : Prop :=
  ∀ c y, label c y = some p ↔ y = p

theorem protected_trace {label : Bool → Vertex m ell → Option (Vertex m ell)}
    {p : Vertex m ell} (hp : ProtectedLabel label p) (A : VertexSet m ell) :
    GraphTrace label A p ↔ Has A p := by
  constructor
  · rintro ⟨y,hy,hyp⟩
    exact (hp _ _).mp hyp ▸ hy
  · exact fun h => ⟨p,h,(hp _ _).mpr rfl⟩

theorem exchange_graphTrace {label : Bool → Vertex m ell → Option (Vertex m ell)}
    {src dst : Vertex m ell} {A : VertexSet m ell} (hsd : src ≠ dst)
    (hsc : src ≠ .centre) (hdc : dst ≠ .centre)
    (hs : ProtectedLabel label src) (hd : ProtectedLabel label dst)
    (hAs : Has A src) (hAd : ¬ Has A dst) (v : Vertex m ell) :
    GraphTrace label (Exchange src dst A) v ↔
      v = dst ∨ (v ≠ src ∧ GraphTrace label A v) := by
  have hc : Exchange src dst A .centre = A .centre := by
    simp [Exchange, Bijection.swap, Ne.symm hsc, Ne.symm hdc]
  unfold GraphTrace
  rw [hc]
  constructor
  · rintro ⟨y,hy,hyv⟩
    rcases (exchange_has hsd hAs hAd y).mp hy with hyD | ⟨hne,hA⟩
    · subst y
      have hlabel := (hd (A .centre) dst).mpr rfl
      exact .inl (Option.some.inj (hyv.symm.trans hlabel))
    · have hneVs : v ≠ src := by
        intro he
        subst v
        exact hne ((hs _ _).mp hyv)
      exact .inr ⟨hneVs,y,hA,hyv⟩
  · rintro (hvD | ⟨hne,y,hy,hyv⟩)
    · subst v
      exact ⟨dst,(exchange_has hsd hAs hAd dst).mpr (.inl rfl), (hd _ _).mpr rfl⟩
    · have hys : y ≠ src := by
        intro he
        subst y
        exact hne (Option.some.inj (hyv.symm.trans ((hs _ _).mpr rfl)))
      exact ⟨y,(exchange_has hsd hAs hAd y).mpr (.inr ⟨hys,hy⟩),hyv⟩

/-- The actual centre-free second-to-first shift followed by the simultaneous
erasure/renaming of its source label. The preprojection can be any earlier
graph-to-label projection that has not touched this arm's two first labels. -/
theorem first_shift_project (i : Fin m) (h : 2 ≤ ell) (r : Nat)
    (label : Bool → Vertex m ell → Option (Vertex m ell))
    (ha : ProtectedLabel label (first i h)) (hb : ProtectedLabel label (second i h))
    {F : List (VertexSet m ell)} (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Erasure.Related (GraphTrace label) A B) :
    let E := fun A : VertexSet m ell => ¬ Has A .centre ∧ Has A (second i h)
    let G := Erasure.shift F E (Exchange (second i h) (first i h))
    G.Nodup ∧ G.length = F.length ∧ (∀ A ∈ G, RankIndependent r A) ∧
      ∀ A ∈ G, ∀ B ∈ G, Erasure.Related
        (movedTrace (GraphTrace label) (fun C => Has C .centre) (second i h) (first i h)) A B := by
  dsimp only
  refine ⟨Erasure.shift_nodup hF (fun A B _ _ he => exchange_injective _ _ he),
    (by simp [Erasure.shift]), Erasure.shift_valid hR (fun A hm he => exchange_to_first i h (hR A hm) he.1 he.2), ?_⟩
  apply shift_movedTrace_intersects (second_ne_first i h) hMeet
  · intro A _
    rw [protected_trace hb]
  · intro A hm hs hd
    exact (hR A hm).1 ((protected_trace ha A).mp hd) ((protected_trace hb A).mp hs)
      ((first_neighbors i h).mpr (.inr rfl))
  · intro A hm he v
    have hf : ¬ Has A (first i h) := fun haa =>
      (hR A hm).1 haa he.2 ((first_neighbors i h).mpr (.inr rfl))
    exact exchange_graphTrace (second_ne_first i h) (by intro eq; cases eq)
      (by intro eq; cases eq) hb ha he.2 hf v

/-- Move a leaf's neighbor out of its old trace. This works also at length two;
other protected or already erased labels are left as they were. -/
theorem leaf_shift_project (i : Fin m) (h : 2 ≤ ell) (r : Nat)
    (label : Bool → Vertex m ell → Option (Vertex m ell))
    (ha : ProtectedLabel label (leaf i (by omega))) (hb : ProtectedLabel label (beforeLeaf i h))
    {F : List (VertexSet m ell)} (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Erasure.Related (GraphTrace label) A B) :
    let E := fun A : VertexSet m ell => Has A (beforeLeaf i h)
    let G := Erasure.shift F E (Exchange (beforeLeaf i h) (leaf i (by omega)))
    G.Nodup ∧ G.length = F.length ∧ (∀ A ∈ G, RankIndependent r A) ∧
      ∀ A ∈ G, ∀ B ∈ G, Erasure.Related
        (movedTrace (GraphTrace label) (fun _ => False) (beforeLeaf i h) (leaf i (by omega))) A B := by
  dsimp only
  refine ⟨Erasure.shift_nodup hF (fun A B _ _ he => exchange_injective _ _ he),
    (by simp [Erasure.shift]), Erasure.shift_valid hR (fun A hm he => exchange_to_leaf i h (hR A hm) he), ?_⟩
  apply shift_movedTrace_intersects (beforeLeaf_ne_leaf i h) hMeet
  · intro A _
    rw [protected_trace hb]
    simp
  · intro A hm hs hd
    exact (hR A hm).1 ((protected_trace ha A).mp hd) ((protected_trace hb A).mp hs)
      ((leaf_unique_neighbor i h).mpr rfl)
  · intro A hm he v
    have hf : ¬ Has A (leaf i (by omega)) := fun haa =>
      (hR A hm).1 haa he ((leaf_unique_neighbor i h).mpr rfl)
    exact exchange_graphTrace (beforeLeaf_ne_leaf i h) (by intro eq; cases eq)
      (by intro eq; cases eq) hb ha he hf v


/-- Relabel the source only; every other incoming label is kept. -/
noncomputable def relabelTrace (label : Bool → Vertex m ell → Option (Vertex m ell))
    (rename : Bool → Prop) (src dst : Vertex m ell) :
    Bool → Vertex m ell → Option (Vertex m ell) := by
  classical
  exact fun c y =>
    if label c y = some src then
      if rename c then some dst else none
    else label c y

theorem relabelTrace_correct
    (label : Bool → Vertex m ell → Option (Vertex m ell))
    (rename : Bool → Prop) {src dst : Vertex m ell} (hsd : src ≠ dst)
    (A : VertexSet m ell) (x : Vertex m ell) :
    GraphTrace (relabelTrace label rename src dst) A x ↔
      movedTrace (GraphTrace label) (fun B => rename (B .centre)) src dst A x := by
  classical
  unfold GraphTrace relabelTrace movedTrace
  constructor
  · rintro ⟨y,hy,hyEq⟩
    split at hyEq
    · rename_i hSrc
      split at hyEq
      · rename_i hR
        have hx := (Option.some.inj hyEq).symm
        exact ⟨hx ▸ Ne.symm hsd, .inr ⟨hx,hR,y,hy,hSrc⟩⟩
      · cases hyEq
    · rename_i hNotSrc
      refine ⟨fun h => hNotSrc (h ▸ hyEq), .inl ⟨y,hy,hyEq⟩⟩
  · rintro ⟨hne, ⟨y,hy,hyx⟩ | ⟨rfl,hR,y,hy,hyx⟩⟩
    · have hnot : label (A .centre) y ≠ some src := fun h =>
        hne (Option.some.inj (hyx.symm.trans h))
      exact ⟨y,hy,by simp [hnot,hyx,hne]⟩
    · exact ⟨y,hy,by simp [hyx,hR]⟩

theorem relabelTrace_preserves_protected
    {label : Bool → Vertex m ell → Option (Vertex m ell)} {p src dst : Vertex m ell}
    (hp : ProtectedLabel label p) (hps : p ≠ src) (hpd : p ≠ dst)
    (rename : Bool → Prop) :
    ProtectedLabel (relabelTrace label rename src dst) p := by
  classical
  intro c y
  by_cases h : label c y = some src
  · have hy : y ≠ p := fun e => hps (Option.some.inj (((hp c y).mpr e).symm.trans h))
    by_cases hR : rename c
    · simp [relabelTrace, h, hR, hy, Ne.symm hpd]
    · simp [relabelTrace, h, hR, hy]
  · simpa [relabelTrace, h] using hp c y

def fullTrace (_ : Bool) (x : Vertex m ell) : Option (Vertex m ell) := some x

theorem fullTrace_protected (p : Vertex m ell) :
    ProtectedLabel fullTrace p := by
  intro c y
  simp [fullTrace]

theorem fullTrace_has (A : VertexSet m ell) (p : Vertex m ell) :
    GraphTrace fullTrace A p ↔ Has A p := protected_trace (fullTrace_protected p) A


/-- Execute all point-compression stages in a prescribed order. Earlier source
labels never interfere with a later stage on another arm. -/
noncomputable def phaseLabel {ι : Type}
    (src dst : ι → Vertex m ell) (rename : Bool → Prop)
    (label : Bool → Vertex m ell → Option (Vertex m ell)) : List ι →
      Bool → Vertex m ell → Option (Vertex m ell)
  | [] => label
  | i :: is => phaseLabel src dst rename (relabelTrace label rename (src i) (dst i)) is

theorem phase_shift {ι : Type} (src dst : ι → Vertex m ell) (rename : Bool → Prop)
    (r : Nat)
    (hsame : ∀ i, src i ≠ dst i)
    (hdiff : ∀ i j, i ≠ j →
      src j ≠ src i ∧ src j ≠ dst i ∧ dst j ≠ src i ∧ dst j ≠ dst i)
    (step : ∀ i label, ProtectedLabel label (src i) → ProtectedLabel label (dst i) →
      ∀ F : List (VertexSet m ell), F.Nodup →
      (∀ A ∈ F, RankIndependent r A) →
      (∀ A ∈ F, ∀ B ∈ F, Erasure.Related (GraphTrace label) A B) →
      ∃ G : List (VertexSet m ell), G.Nodup ∧ G.length = F.length ∧
        (∀ A ∈ G, RankIndependent r A) ∧ (∀ A ∈ G, ∀ B ∈ G,
          Erasure.Related (movedTrace (GraphTrace label)
            (fun C => rename (C .centre)) (src i) (dst i)) A B))
    (is : List ι) (his : is.Nodup)
    (label : Bool → Vertex m ell → Option (Vertex m ell))
    (hlabel : ∀ i ∈ is, ProtectedLabel label (src i) ∧ ProtectedLabel label (dst i))
    {F : List (VertexSet m ell)} (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Erasure.Related (GraphTrace label) A B) :
    ∃ G : List (VertexSet m ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧
      ∀ A ∈ G, ∀ B ∈ G, Erasure.Related
        (GraphTrace (phaseLabel src dst rename label is)) A B := by
  induction is generalizing label F with
  | nil => exact ⟨F,hF,rfl,hR,hMeet⟩
  | cons i is ih =>
    have hfirst := hlabel i (.head _)
    obtain ⟨G,hG,hGlen,hGR,hGM⟩ := step i label hfirst.1 hfirst.2 F hF hR hMeet
    let L := relabelTrace label rename (src i) (dst i)
    have hL (j : ι) (hj : j ∈ is) :
        ProtectedLabel L (src j) ∧ ProtectedLabel L (dst j) := by
      have hji : i ≠ j := fun he => (List.nodup_cons.mp his).1 (he.symm ▸ hj)
      obtain ⟨h1,h2,h3,h4⟩ := hdiff i j hji
      have old := hlabel j (.tail _ hj)
      exact ⟨relabelTrace_preserves_protected old.1 h1 h2 rename,
        relabelTrace_preserves_protected old.2 h3 h4 rename⟩
    have meetL (A : VertexSet m ell) (hmA : A ∈ G) (B : VertexSet m ell) (hmB : B ∈ G) :
        Erasure.Related (GraphTrace L) A B := by
      obtain ⟨x,hxA,hxB⟩ := hGM A hmA B hmB
      exact ⟨x,(relabelTrace_correct label rename (hsame i) A x).mpr hxA,
        (relabelTrace_correct label rename (hsame i) B x).mpr hxB⟩
    obtain ⟨J,hJ,hJlen,hJR,hJM⟩ := ih (List.nodup_cons.mp his).2 L hL hG hGR meetL
    exact ⟨J,hJ,hJlen.trans hGlen,hJR,hJM⟩

private theorem arm_ne_other {i j : Fin m} (hn : i ≠ j) (k t : Fin ell) :
    Vertex.arm j k ≠ Vertex.arm i t := by
  intro he
  cases he
  exact hn rfl

theorem leaf_phase {r : Nat} (h : 2 ≤ ell) (arms : List (Fin m)) (hArms : arms.Nodup)
    (label : Bool → Vertex m ell → Option (Vertex m ell))
    (hlabel : ∀ i ∈ arms, ProtectedLabel label (beforeLeaf i h) ∧
      ProtectedLabel label (leaf i (by omega)))
    {F : List (VertexSet m ell)} (hF : F.Nodup) (hR : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Erasure.Related (GraphTrace label) A B) :
    ∃ G : List (VertexSet m ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧ ∀ A ∈ G, ∀ B ∈ G,
      Erasure.Related (GraphTrace
        (phaseLabel (fun i => beforeLeaf i h) (fun i => leaf i (by omega))
          (fun _ => False) label arms)) A B := by
  refine phase_shift (fun i => beforeLeaf i h) (fun i => leaf i (by omega))
    (fun _ => False) r (fun i => beforeLeaf_ne_leaf i h) ?_ ?_ arms hArms label hlabel hF hR hMeet
  · intro i j hij
    exact ⟨arm_ne_other hij _ _, arm_ne_other hij _ _, arm_ne_other hij _ _, arm_ne_other hij _ _⟩
  · intro i L hs hd X hx hr hm
    exact ⟨_, leaf_shift_project i h r L hd hs hx hr hm⟩

theorem first_phase {r : Nat} (h : 2 ≤ ell) (arms : List (Fin m)) (hArms : arms.Nodup)
    (label : Bool → Vertex m ell → Option (Vertex m ell))
    (hlabel : ∀ i ∈ arms, ProtectedLabel label (second i h) ∧ ProtectedLabel label (first i h))
    {F : List (VertexSet m ell)} (hF : F.Nodup) (hR : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Erasure.Related (GraphTrace label) A B) :
    ∃ G : List (VertexSet m ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧ ∀ A ∈ G, ∀ B ∈ G,
      Erasure.Related (GraphTrace
        (phaseLabel (fun i => second i h) (fun i => first i h)
          (fun c => c = true) label arms)) A B := by
  refine phase_shift (fun i => second i h) (fun i => first i h)
    (fun c => c = true) r (fun i => second_ne_first i h) ?_ ?_ arms hArms label hlabel hF hR hMeet
  · intro i j hij
    exact ⟨arm_ne_other hij _ _, arm_ne_other hij _ _, arm_ne_other hij _ _, arm_ne_other hij _ _⟩
  · intro i L hs hd X hx hr hm
    exact ⟨_, first_shift_project i h r L hd hs hx hr hm⟩


/-- Simultaneously exchange depths one and two on every arm, and drop the centre.
The input for this transport contains the centre, so no first point is present. -/
def headSwap (h : 2 ≤ ell) : Bijection (Fin ell) :=
  Bijection.swap (⟨0, by omega⟩ : Fin ell) ⟨1, by omega⟩

def centreOff (h : 2 ≤ ell) (A : VertexSet m ell) : VertexSet m ell
  | .centre => false
  | .arm i k => A (.arm i ((headSwap h).f k))

def centreBack (h : 2 ≤ ell) (D : VertexSet m ell) : VertexSet m ell
  | .centre => true
  | .arm i k => D (.arm i ((headSwap h).f k))

theorem centreOff_left {h : 2 ≤ ell} {A : VertexSet m ell} (hc : Has A .centre) :
    centreBack h (centreOff h A) = A := by
  funext v
  cases v with
  | centre => exact hc.symm
  | arm i k =>
    change A (.arm i ((headSwap h).inv ((headSwap h).f k))) = _
    rw [(headSwap h).left]

theorem centreOff_card {h : 2 ≤ ell} {A : VertexSet m ell} (hc : Has A .centre) :
    card (centreOff h A) + 1 = card A := by
  classical
  rw [card_arm_split, card_arm_split]
  have hnc : ¬ Has (centreOff h A) .centre := fun hf => Bool.noConfusion hf
  have hw (i : Fin m) :
      count (indices ell) (fun k => Has (centreOff h A) (.arm i k)) =
        count (indices ell) (fun k => Has A (.arm i k)) :=
    (Listing.fin ell).count_image _ _ (headSwap h).left (headSwap h).right
      (fun k => Has A (.arm i k))
  simp [hw, indicator, hnc, hc, Nat.add_comm]

theorem centreOff_first {h : 2 ≤ ell} (A : VertexSet m ell) (i : Fin m) :
    Has (centreOff h A) (first i h) ↔ Has A (second i h) := by
  change Has A (.arm i ((headSwap h).f ⟨0, by omega⟩)) ↔ Has A (second i h)
  simp [headSwap, second]

theorem centreOff_second {h : 2 ≤ ell} (A : VertexSet m ell) (i : Fin m) :
    Has (centreOff h A) (second i h) ↔ Has A (first i h) := by
  have hn : (⟨1, by omega⟩ : Fin ell) ≠ ⟨0, by omega⟩ := by
    intro he
    have := congrArg Fin.val he
    contradiction
  change Has A (.arm i ((headSwap h).f ⟨1, by omega⟩)) ↔ Has A (first i h)
  simp [headSwap, first, Bijection.swap, hn]

theorem centreOff_other {h : 2 ≤ ell} (A : VertexSet m ell) (i : Fin m) (k : Fin ell)
    (hk : 2 ≤ k.val) : Has (centreOff h A) (.arm i k) ↔ Has A (.arm i k) := by
  have h0 : k ≠ (⟨0, by omega⟩ : Fin ell) := by
    intro he
    rw [he] at hk
    contradiction
  have h1 : k ≠ (⟨1, by omega⟩ : Fin ell) := by
    intro he
    rw [he] at hk
    contradiction
  change Has A (.arm i ((headSwap h).f k)) ↔ Has A (.arm i k)
  simp [headSwap, Bijection.swap, h0, h1]

theorem centreOff_independent {h : 2 ≤ ell} {A : VertexSet m ell}
    (hc : Has A .centre) (hI : Independent A) :
    Independent (centreOff h A) := by
  have noFirst (i : Fin m) : ¬ Has A (first i h) :=
    fun ha => hI ha hc ((first_neighbors i h).mpr (.inl rfl))
  have noSecond (i : Fin m) : ¬ Has (centreOff h A) (second i h) :=
    fun ha => noFirst i ((centreOff_second A i).mp ha)
  intro x y hx hy he
  cases x with
  | centre => contradiction
  | arm i k =>
    cases y with
    | centre => contradiction
    | arm j t =>
      change i = j ∧ (k.val + 1 = t.val ∨ t.val + 1 = k.val) at he
      obtain ⟨rfl,hadj⟩ := he
      have hk : 2 ≤ k.val := by
        by_cases hl : 2 ≤ k.val
        · exact hl
        · apply False.elim
          by_cases h0 : k.val = 0
          · have ht1 : t = (⟨1, by omega⟩ : Fin ell) := Fin.ext (by change t.val = 1; omega)
            rw [ht1] at hy
            exact noSecond i hy
          · have hk1 : k = (⟨1, by omega⟩ : Fin ell) := Fin.ext (by change k.val = 1; omega)
            rw [hk1] at hx
            exact noSecond i hx
      have ht : 2 ≤ t.val := by
        by_cases hl : 2 ≤ t.val
        · exact hl
        · apply False.elim
          have ht1 : t = (⟨1, by omega⟩ : Fin ell) := Fin.ext (by change t.val = 1; omega)
          rw [ht1] at hy
          exact noSecond i hy
      exact hI ((centreOff_other A i k hk).mp hx) ((centreOff_other A i t ht).mp hy)
        ⟨rfl,hadj⟩


theorem phaseLabel_unchanged {ι : Type} (src dst : ι → Vertex m ell)
    (rename : Bool → Prop) (xs : List ι)
    (L : Bool → Vertex m ell → Option (Vertex m ell)) (c : Bool) (x : Vertex m ell)
    (h : ∀ i ∈ xs, L c x ≠ some (src i)) :
    phaseLabel src dst rename L xs c x = L c x := by
  induction xs generalizing L with
  | nil => rfl
  | cons i xs ih =>
    have he : relabelTrace L rename (src i) (dst i) c x = L c x := by
      simp [relabelTrace, h i (.head _)]
    rw [phaseLabel, ih _ (fun j hj => he.symm ▸ h j (.tail _ hj)), he]

theorem phaseLabel_hit {ι : Type} (src dst : ι → Vertex m ell)
    (rename : Bool → Prop) (xs : List ι)
    (L : Bool → Vertex m ell → Option (Vertex m ell)) (c : Bool) (x : Vertex m ell)
    (i : ι) (hi : i ∈ xs) (hn : xs.Nodup) (hs : L c x = some (src i))
    (hsrc : ∀ j, j ≠ i → src j ≠ src i)
    (hdst : ∀ j, j ≠ i → dst i ≠ src j) :
    phaseLabel src dst rename L xs c x =
      @ite _ (rename c) (Classical.propDecidable _) (some (dst i)) none := by
  classical
  induction xs generalizing L with
  | nil => cases hi
  | cons j xs ih =>
    by_cases hj : j = i
    · subst j
      have hnext (j : ι) (hj : j ∈ xs) :
          relabelTrace L rename (src i) (dst i) c x ≠ some (src j) := by
        have hne : j ≠ i := fun e => (List.nodup_cons.mp hn).1 (e ▸ hj)
        by_cases hR : rename c
        · simpa [relabelTrace, hs, hR] using hdst j hne
        · simp [relabelTrace, hs, hR]
      rw [phaseLabel, phaseLabel_unchanged src dst rename xs _ c x hnext]
      simp [relabelTrace, hs]
    · have hnot : L c x ≠ some (src j) := fun he =>
        hsrc j hj (Option.some.inj (he.symm.trans hs))
      have ht : i ∈ xs := by
        rcases List.mem_cons.mp hi with he | hm
        · exact False.elim (hj he.symm)
        · exact hm
      rw [phaseLabel]
      apply ih _ ht (List.nodup_cons.mp hn).2
      simp [relabelTrace, hnot, hs, Ne.symm (hsrc j hj)]

/-- At every remaining label the chosen centre status gives a unique point.
The second point of an arm represents the first in the centre-present branch. -/
noncomputable def standardLabel (h : 3 ≤ ell) (hideNeighbor : Bool) :
    Bool → Vertex m ell → Option (Vertex m ell)
  | _, .centre => some .centre
  | c, .arm i k =>
    if hideNeighbor = true ∧ k.val = ell - 2 then none
    else if k.val = 1 then
      if c = true then some (first i (by omega)) else none
    else some (.arm i k)

theorem centreOff_standardTrace {h : 3 ≤ ell} {hideNeighbor : Bool}
    (hh : hideNeighbor = true → 4 ≤ ell)
    {A : VertexSet m ell} (hc : Has A .centre) (hI : Independent A)
    {v : Vertex m ell} (hv : v ≠ .centre) :
    GraphTrace (standardLabel h hideNeighbor) (centreOff (by omega) A) v ↔
      GraphTrace (standardLabel h hideNeighbor) A v := by
  have ha (i : Fin m) : ¬ Has A (first i (by omega)) :=
    fun hu => hI hu hc ((first_neighbors i (by omega)).mpr (.inl rfl))
  have hk0 : ∀ k : Fin ell, k.val = 0 → ¬ (hideNeighbor = true ∧ k.val = ell - 2) := by
    intro k he hx
    have := hh hx.1
    omega
  have hk1 : ∀ k : Fin ell, k.val = 1 → ¬ (hideNeighbor = true ∧ k.val = ell - 2) := by
    intro k he hx
    have := hh hx.1
    omega
  have hc' : A .centre = true := hc
  have hd' : centreOff (by omega : 2 ≤ ell) A .centre = false := rfl
  unfold GraphTrace
  rw [hc', hd']
  constructor
  · rintro ⟨x,hx,hxv⟩
    cases x with
    | centre => contradiction
    | arm i k =>
      by_cases h0 : k.val = 0
      · have hk : k = (⟨0, by omega⟩ : Fin ell) := Fin.ext h0
        have h' : Has (centreOff (by omega) A) (first i (by omega)) := by
          unfold first
          rwa [hk] at hx
        have hm := (centreOff_first _ i).mp h'
        refine ⟨second i (by omega), hm, ?_⟩
        have e0 : ¬ (hideNeighbor = true ∧ (0 : Nat) = ell - 2) :=
          hk0 ⟨0, by omega⟩ rfl
        have e1 : ¬ (hideNeighbor = true ∧ (1 : Nat) = ell - 2) :=
          hk1 ⟨1, by omega⟩ rfl
        rw [hk] at hxv
        simpa [standardLabel, first, second, e0,e1] using hxv
      · by_cases h1 : k.val = 1
        · have hk : k = (⟨1, by omega⟩ : Fin ell) := Fin.ext h1
          have h' : Has (centreOff (by omega) A) (second i (by omega)) := by
            unfold second
            rwa [hk] at hx
          exact False.elim (ha i ((centreOff_second _ i).mp h'))
        · refine ⟨.arm i k, (centreOff_other _ i k (by omega)).mp hx, ?_⟩
          simpa [standardLabel, h1] using hxv
  · rintro ⟨x,hx,hxv⟩
    cases x with
    | centre => exact False.elim (hv (Option.some.inj hxv).symm)
    | arm i k =>
      by_cases h0 : k.val = 0
      · have hk : k = (⟨0, by omega⟩ : Fin ell) := Fin.ext h0
        have h' : Has A (first i (by omega)) := by
          unfold first
          rwa [hk] at hx
        exact False.elim (ha i h')
      · by_cases h1 : k.val = 1
        · have hk : k = (⟨1, by omega⟩ : Fin ell) := Fin.ext h1
          have h' : Has A (second i (by omega)) := by
            unfold second
            rwa [hk] at hx
          refine ⟨first i (by omega), (centreOff_first _ i).mpr h', ?_⟩
          have e0 : ¬ (hideNeighbor = true ∧ (0 : Nat) = ell - 2) :=
            hk0 ⟨0, by omega⟩ rfl
          have e1 : ¬ (hideNeighbor = true ∧ (1 : Nat) = ell - 2) :=
            hk1 ⟨1, by omega⟩ rfl
          rw [hk] at hxv
          simpa [standardLabel, first, second, e0,e1] using hxv
        · refine ⟨.arm i k, (centreOff_other _ i k (by omega)).mpr hx, ?_⟩
          simpa [standardLabel, h1] using hxv



noncomputable def maskedLabel (hideNeighbor : Bool) :
    Bool → Vertex m ell → Option (Vertex m ell)
  | _, .centre => some .centre
  | _, .arm i k =>
    if hideNeighbor = true ∧ k.val = ell - 2 then none else some (.arm i k)

theorem leaf_phaseLabel_eq (h : 2 ≤ ell) :
    phaseLabel (fun i : Fin m => beforeLeaf i h) (fun i => leaf i (by omega))
      (fun _ => False) fullTrace (indices m) = maskedLabel true := by
  funext c x
  cases x with
  | centre =>
    apply phaseLabel_unchanged
    intro i _ he
    cases (Option.some.inj he : Vertex.centre = beforeLeaf i h)
  | arm i k =>
    by_cases hk : k.val = ell - 2
    · have hEq : k = (⟨ell - 2, by omega⟩ : Fin ell) := Fin.ext hk
      have hh := phaseLabel_hit (fun j => beforeLeaf j h) (fun j => leaf j (by omega))
        (fun _ => False) (indices m) fullTrace c (.arm i k) i (mem_indices i) (nodup_indices m)
        (by rw [hEq]; rfl) (fun j hji => arm_ne_other hji.symm _ _)
        (fun j hji => arm_ne_other hji _ _)
      simpa [maskedLabel,hk] using hh
    · rw [phaseLabel_unchanged]
      · simp [fullTrace, maskedLabel, hk]
      · intro j _ he
        let hbad (v : Vertex m ell) : Nat := match v with
          | .centre => 0
          | .arm _ p => p.val
        exact hk (congrArg hbad (Option.some.inj he))

theorem masked_protected_first (h : 3 ≤ ell) (hideNeighbor : Bool)
    (hh : hideNeighbor = true → 4 ≤ ell) (i : Fin m) :
    ProtectedLabel (maskedLabel hideNeighbor) (first i (by omega) : Vertex m ell) := by
  intro c x
  have hn : ¬ (hideNeighbor = true ∧ (0 : Nat) = ell - 2) := by
    intro he
    have := hh he.1
    omega
  cases x with
  | centre => simp [maskedLabel, first]
  | arm j k =>
    by_cases ha : hideNeighbor = true ∧ k.val = ell - 2
    · have ht : ¬ Vertex.arm j k = (first i (by omega) : Vertex m ell) := by
        intro he
        let val (v : Vertex m ell) : Nat := match v with
          | .centre => 0
          | .arm _ p => p.val
        have hk : k.val = 0 := congrArg val he
        exact hn ⟨ha.1,hk.symm.trans ha.2⟩
      simp [maskedLabel,ha,ht]
    · simp [maskedLabel,ha]

theorem masked_protected_second (h : 3 ≤ ell) (hideNeighbor : Bool)
    (hh : hideNeighbor = true → 4 ≤ ell) (i : Fin m) :
    ProtectedLabel (maskedLabel hideNeighbor) (second i (by omega) : Vertex m ell) := by
  intro c x
  have hn : ¬ (hideNeighbor = true ∧ (1 : Nat) = ell - 2) := by
    intro he
    have := hh he.1
    omega
  cases x with
  | centre => simp [maskedLabel, second]
  | arm j k =>
    by_cases ha : hideNeighbor = true ∧ k.val = ell - 2
    · have ht : ¬ Vertex.arm j k = (second i (by omega) : Vertex m ell) := by
        intro he
        let val (v : Vertex m ell) : Nat := match v with
          | .centre => 0
          | .arm _ p => p.val
        have hk : k.val = 1 := congrArg val he
        exact hn ⟨ha.1,hk.symm.trans ha.2⟩
      simp [maskedLabel,ha,ht]
    · simp [maskedLabel,ha]

theorem first_phaseLabel_eq (h : 3 ≤ ell) (hideNeighbor : Bool)
    (hh : hideNeighbor = true → 4 ≤ ell) :
    phaseLabel (fun i : Fin m => second i (by omega)) (fun i => first i (by omega))
      (fun c => c = true) (maskedLabel hideNeighbor) (indices m) =
        standardLabel h hideNeighbor := by
  funext c x
  cases x with
  | centre =>
    apply phaseLabel_unchanged
    intro i _ he
    have heq := (masked_protected_second h hideNeighbor hh i c _).mp he
    cases heq
  | arm i k =>
    by_cases hk : k.val = 1
    · have hEq : k = (⟨1, by omega⟩ : Fin ell) := Fin.ext hk
      have ha : ¬ (hideNeighbor = true ∧ k.val = ell - 2) := by
        intro he
        have := hh he.1
        omega
      have hhit := phaseLabel_hit
        (fun j => second j (by omega)) (fun j => first j (by omega))
        (fun z => z = true) (indices m) (maskedLabel hideNeighbor) c (.arm i k)
        i (mem_indices i) (nodup_indices m)
        ((masked_protected_second h hideNeighbor hh i c (.arm i k)).mpr (by rw [hEq]; rfl))
        (fun j hji => arm_ne_other hji.symm _ _) (fun j hji => arm_ne_other hji _ _)
      have ha1 : ¬ (hideNeighbor = true ∧ (1 : Nat) = ell - 2) := by simpa [hk] using ha
      cases c <;> simpa [standardLabel,ha1,hk] using hhit
    · rw [phaseLabel_unchanged]
      · simp [standardLabel,maskedLabel,hk]
      · intro j _ he
        have hX := (masked_protected_second h hideNeighbor hh j c _).mp he
        let val (v : Vertex m ell) : Nat := match v with
          | .centre => 0
          | .arm _ p => p.val
        exact hk (congrArg val hX)

theorem standard_projection_exists {r : Nat} (h : 3 ≤ ell) (hideNeighbor : Bool)
    (hh : hideNeighbor = true → 4 ≤ ell)
    {F : List (VertexSet m ell)} (hF : F.Nodup)
    (hR : ∀ A ∈ F, RankIndependent r A)
    (hMeet : ∀ A ∈ F, ∀ B ∈ F, Intersect A B) :
    ∃ G : List (VertexSet m ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧ ∀ A ∈ G, ∀ B ∈ G,
      Erasure.Related (GraphTrace (standardLabel h hideNeighbor)) A B := by
  have initMeet (A : VertexSet m ell) (hmA : A ∈ F) (B : VertexSet m ell) (hmB : B ∈ F) :
      Erasure.Related (GraphTrace fullTrace) A B := by
    obtain ⟨v,hvA,hvB⟩ := hMeet A hmA B hmB
    exact ⟨v,(fullTrace_has A v).mpr hvA,(fullTrace_has B v).mpr hvB⟩
  have prelim : ∃ J : List (VertexSet m ell), J.Nodup ∧ J.length = F.length ∧
      (∀ A ∈ J, RankIndependent r A) ∧ ∀ A ∈ J, ∀ B ∈ J,
      Erasure.Related (GraphTrace (maskedLabel hideNeighbor)) A B := by
    cases hideNeighbor
    · have hL : (maskedLabel false : Bool → Vertex m ell → Option (Vertex m ell)) = fullTrace := by
        funext c v
        cases v <;> simp [maskedLabel, fullTrace]
      rw [hL]
      exact ⟨F,hF,rfl,hR,initMeet⟩
    · obtain ⟨J,hJ,hLen,hJR,hJM⟩ := leaf_phase (by omega) (indices m) (nodup_indices m)
        fullTrace (fun i _ => ⟨fullTrace_protected _, fullTrace_protected _⟩) hF hR initMeet
      rw [leaf_phaseLabel_eq] at hJM
      exact ⟨J,hJ,hLen,hJR,hJM⟩
  obtain ⟨J,hJ,hLen,hJR,hJM⟩ := prelim
  obtain ⟨G,hG,hGL,hGR,hGM⟩ := first_phase (by omega) (indices m) (nodup_indices m)
    (maskedLabel hideNeighbor)
    (fun i _ => ⟨masked_protected_second h hideNeighbor hh i, masked_protected_first h hideNeighbor hh i⟩)
    hJ hJR hJM
  rw [first_phaseLabel_eq h hideNeighbor hh] at hGM
  exact ⟨G,hG,hGL.trans hLen,hGR,hGM⟩

end Uniform
