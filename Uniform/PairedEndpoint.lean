module

/- SPDX-License-Identifier: MIT -/
public import Paired.FullBound
public import Uniform.PathCounting

@[expose] public section

namespace Uniform.PairedEndpoint
open PairSeat

variable {m : Nat}

/-- Integer version of the normalized complementary-layer inequality. -/
theorem weighted_pair {a b s t w z : Nat}
    (hs : a ≤ s) (hm : a + b ≤ s + t) (hw : z ≤ w) :
    w*a + z*b ≤ w*s + z*t := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hw
  subst w
  simp only [Nat.add_mul]
  have h₁ := Nat.mul_le_mul_left z hm
  have h₂ := Nat.mul_le_mul_left d hs
  rw [Nat.mul_add, Nat.mul_add] at h₁
  omega

def flipArm : Arm → Arm
  | .empty => .ends
  | .ends => .empty
  | .a => .leaf
  | .leaf => .a
  | .b => .b

@[simp] theorem flipArm_flip (s : Arm) : flipArm (flipArm s) = s := by
  cases s <;> rfl

def complement (A : Config m) : Config m := ⟨A.centre, fun i => flipArm (A.arm i)⟩

@[simp] theorem complement_complement (A : Config m) : complement (complement A) = A := by
  exact Config.eq_of_centre_arm (A := complement (complement A)) (B := A) rfl
    (fun i => flipArm_flip (A.arm i))

theorem complement_profile (A : Config m) :
    Profile (complement A) .empty = Profile A .double ∧
    Profile (complement A) .double = Profile A .empty ∧
    Profile (complement A) .single = Profile A .single ∧
    Profile (complement A) .middle = Profile A .middle := by
  unfold Profile
  refine ⟨count_congr (fun i _ => ?_), count_congr (fun i _ => ?_),
    count_congr (fun i _ => ?_), count_congr (fun i _ => ?_)⟩ <;>
      cases h : A.arm i <;> simp [complement, flipArm, Arm.shape, h]

theorem pure_complement {A : Config m} (hp : Pure A) : Pure (complement A) :=
  ⟨hp.1, (complement_profile A).2.2.2.trans hp.2⟩

theorem complement_seats {A : Config m} (hp : Pure A) :
    seats A + seats (complement A) = 2*m := by
  have h := profile_sum A
  have he := hp.2
  unfold seats
  rw [(complement_profile A).2.1, (complement_profile A).2.2.1]
  omega

theorem pure_not_b {A : Config m} (hp : Pure A) (i : Fin m) : A.arm i ≠ .b := by
  intro h
  have hi : i ∈ select (indices m) (fun j => (A.arm j).shape = .middle) :=
    mem_select.mpr ⟨mem_indices i, by simp [h,Arm.shape]⟩
  have e := hp.2
  rw [Profile, count_length] at e
  rw [PairSeat.list_nil_of_length_zero e] at hi
  cases hi

theorem complement_endpoint {A : Config m} (hp : Pure A) (v : PairSeat.Vertex m)
    (hv : (∃ i, v = .a i) ∨ ∃ i, v = .leaf i) :
    (complement A).Endpoint v ↔ ¬ A.Endpoint v := by
  rcases hv with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have hb := pure_not_b hp i
    cases h : A.arm i <;> simp_all [complement, flipArm, Config.Endpoint, Arm.hasA]
  · have hb := pure_not_b hp i
    cases h : A.arm i <;> simp_all [complement, flipArm, Config.Endpoint, Arm.hasLeaf]

theorem complement_disjoint {A : Config m} (hp : Pure A) :
    ¬ A.EndpointMeets (complement A) := by
  rintro ⟨v,hv,hw⟩
  cases v with
  | centre => exact hv
  | b _ => exact hv
  | a i => exact (complement_endpoint hp _ (.inl ⟨i,rfl⟩)).mp hw hv
  | leaf i => exact (complement_endpoint hp _ (.inr ⟨i,rfl⟩)).mp hw hv

theorem pure_orbit {A B : Config m} (hp : Pure A) (hb : B ∈ orbit A) : Pure B := by
  have h := layer_data (orbit_mem.mp hb).2
  exact ⟨h.1.trans hp.1, (h.2 _).trans hp.2⟩

theorem orbit_seats {A B : Config m} (hb : B ∈ orbit A) : seats B = seats A := by
  have h := layer_data (orbit_mem.mp hb).2
  simp [seats, h.2 .single, h.2 .double]

theorem complement_sameLayer {A B : Config m} (h : layer A = layer B) :
    layer (complement A) = layer (complement B) := by
  have hh := layer_data h
  apply layer_eq (A := complement A) (B := complement B) hh.1
  · rw [(complement_profile A).2.1, (complement_profile B).2.1, hh.2 .empty]
  · rw [(complement_profile A).2.2.1, (complement_profile B).2.2.1, hh.2 .single]
  · rw [(complement_profile A).2.2.2, (complement_profile B).2.2.2, hh.2 .middle]

theorem complement_orbit {A B : Config m} (hp : Pure A) (hb : B ∈ orbit A) :
    complement B ∈ orbit (complement A) :=
  orbit_mem.mpr ⟨pure_independent (pure_complement (pure_orbit hp hb)),
    complement_sameLayer (orbit_mem.mp hb).2⟩

theorem complement_orbit_perm {A : Config m} (hp : Pure A) :
    ((orbit A).map complement).Perm (orbit (complement A)) := by
  have hn : ((orbit A).map complement).Nodup := by
    refine nodup_map_on _ (orbit_nodup A) ?_
    intro B _ C _ hh
    simpa using congrArg complement hh
  apply perm_of_mem_iff hn (orbit_nodup _)
  · intro B
    refine ⟨?_, ?_⟩
    · intro hb
      obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hb
      exact complement_orbit hp hC
    · intro hb
      have hh := complement_orbit (pure_complement hp) hb
      rw [complement_complement] at hh
      exact List.mem_map.mpr ⟨complement B,hh,complement_complement B⟩

theorem complement_orbit_count {A : Config m} (hp : Pure A) (p : Config m → Prop) :
    count (orbit (complement A)) p = count (orbit A) (fun B => p (complement B)) := by
  unfold count
  rw [← total_map (orbit A) complement (fun B => indicator (p B))]
  exact (total_perm (complement_orbit_perm hp) _).symm

theorem endpoint_low_layer {A : Config m} (hp : Pure A) (hk : seats A ≤ m)
    {F : List (Config m)}
    (hi : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    count (orbit A) (fun B => B ∈ F) ≤ count (orbit A) (fun B => B.Has (.leaf j)) := by
  let G := select F (fun B => B ∈ orbit A)
  by_cases he : ∃ B, B ∈ G
  · obtain ⟨B,hB⟩ := he
    have hm := (mem_select.mp hB).2
    have hF := full_paired_bound (F := G) hB (pure_orbit hp hm)
      (by rw [orbit_seats hm]; exact hk)
      (fun C hc D hd => hi C (mem_select.mp hc).1 D (mem_select.mp hd).1) j
    have heq : orbit B = orbit A := by
      unfold orbit
      rw [(orbit_mem.mp hm).2]
    rw [heq] at hF
    have heq2 : count (orbit A) (fun B => B ∈ F) = count (orbit A) (fun B => B ∈ G) :=
      count_congr (fun B hB => ⟨fun h => mem_select.mpr ⟨h,hB⟩, fun h => (mem_select.mp h).1⟩)
    rwa [heq2]
  · rw [count_zero (fun B hB hf => he ⟨B,mem_select.mpr ⟨hf,hB⟩⟩)]
    exact Nat.zero_le _

theorem complement_count_capacity {A : Config m} (hp : Pure A)
    {F : List (Config m)} (hi : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) :
    count (orbit A) (fun B => B ∈ F) + count (orbit (complement A)) (fun B => B ∈ F)
      ≤ (orbit A).length := by
  rw [complement_orbit_count hp]
  unfold count
  rw [← total_add, ← total_one]
  apply total_mono
  intro B hB
  have hn := complement_disjoint (pure_orbit hp hB)
  classical
  by_cases h : B ∈ F <;> by_cases h' : complement B ∈ F <;> simp [indicator,h,h']
  exact False.elim (hn (hi B h _ h'))

theorem complement_count_star {A : Config m} (hp : Pure A) (j : Fin m) :
    count (orbit A) (fun B => B.Has (.leaf j)) +
      count (orbit (complement A)) (fun B => B.Has (.leaf j)) = (orbit A).length := by
  rw [complement_orbit_count hp]
  unfold count
  rw [← total_add, ← total_one]
  apply total_congr_on
  intro B hB
  have he := complement_endpoint (pure_orbit hp hB) _ (.inr ⟨j,rfl⟩)
  change (complement B).Has (.leaf j) ↔ ¬ B.Has (.leaf j) at he
  classical
  by_cases h : B.Has (.leaf j) <;> simp [indicator,h,he]

/-- Concrete paired-circle and complement layers: no positivity, nonempty
family, or positive low-rank assumptions are imposed here. -/
theorem complement_weighted_layer {A : Config m} (hp : Pure A) (hk : seats A ≤ m)
    {F : List (Config m)} (hi : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C)
    (j : Fin m) {wl wh : Nat} (hw : wh ≤ wl) :
    wl * count (orbit A) (fun B => B ∈ F) +
      wh * count (orbit (complement A)) (fun B => B ∈ F) ≤
    wl * count (orbit A) (fun B => B.Has (.leaf j)) +
      wh * count (orbit (complement A)) (fun B => B.Has (.leaf j)) := by
  apply weighted_pair (endpoint_low_layer hp hk hi j) _ hw
  rw [complement_count_star hp j]
  exact complement_count_capacity hp hi

private theorem total_grouped {α β : Type} (xs : List α) (K : Listing β)
    (key : α → β) (f : α → Nat) :
    total xs f = total K.items (fun k => total (select xs (fun x => key x = k)) f) := by
  have he : total K.items (fun k => total (select xs (fun x => key x = k)) f) =
      total K.items (fun k => total xs (fun x => indicator (key x = k) * f x)) :=
    total_congr_on (fun k _ => total_select xs _ f)
  rw [he, total_comm]
  symm
  apply total_congr_on
  intro x _
  rw [total_scale]
  change count K.items (fun k => key x = k) * f x = f x
  have hm : count K.items (fun k => key x = k) = count K.items (fun k => k = key x) :=
    count_congr (fun _ _ => eq_comm)
  rw [hm, count_once K.nodup (K.full _), Nat.one_mul]

private theorem total_layer_mono (xs : List (Config m)) (hn : xs.Nodup)
    (hPure : ∀ A ∈ xs, Pure A)
    (hClosed : ∀ A ∈ xs, ∀ B ∈ orbit A, B ∈ xs)
    {f g : Config m → Nat}
    (h : ∀ A ∈ xs, total (orbit A) f ≤ total (orbit A) g) :
    total xs f ≤ total xs g := by
  rw [total_grouped xs (layerListing m) layer f, total_grouped xs (layerListing m) layer g]
  apply total_mono
  intro l _
  let Y := select xs (fun A => layer A = l)
  change total Y f ≤ total Y g
  cases hY : Y with
  | nil => simp
  | cons A ys =>
    have ha : A ∈ Y := by rw [hY]; exact .head _
    have ⟨hm,he⟩ := mem_select.mp ha
    have H := h A hm
    have hp : Y.Perm (orbit A) := by
      apply perm_of_mem_iff (nodup_select hn _) (orbit_nodup A)
      intro B
      constructor
      · intro hb
        obtain ⟨hb,hk⟩ := mem_select.mp hb
        exact orbit_mem.mpr ⟨pure_independent (hPure B hb), hk.trans he.symm⟩
      · intro hb
        exact mem_select.mpr ⟨hClosed A hm B hb, (orbit_mem.mp hb).2.trans he⟩
    rw [← hY, total_perm hp f, total_perm hp g]
    exact H

noncomputable def cut (m : Nat) (p : Nat → Prop) : List (Config m) :=
  select (Config.listing m).items (fun A => Pure A ∧ p (seats A))

private theorem mem_cut {p : Nat → Prop} {A : Config m} :
    A ∈ cut m p ↔ Pure A ∧ p (seats A) :=
  ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(Config.listing m).full A,h⟩⟩

private theorem cut_nodup (p : Nat → Prop) : (cut m p).Nodup :=
  nodup_select (Config.listing m).nodup _

private theorem cut_orbit {p : Nat → Prop} {A B : Config m}
    (ha : A ∈ cut m p) (hb : B ∈ orbit A) : B ∈ cut m p := by
  have ⟨hp,hr⟩ := mem_cut.mp ha
  exact mem_cut.mpr ⟨pure_orbit hp hb, orbit_seats hb ▸ hr⟩

private theorem cut_total_split (m : Nat) (f : Config m → Nat) :
    total (cut m (fun _ => True)) f = total (cut m (· < m)) f +
      total (cut m (· = m)) f + total (cut m (m < ·)) f := by
  unfold cut
  simp only [total_select, ← total_add]
  apply total_congr_on
  intro A _
  classical
  by_cases hp : Pure A
  · rcases Nat.lt_trichotomy (seats A) m with ht | he | ht
    · simp [indicator,hp,ht, Nat.ne_of_lt ht, Nat.not_lt_of_ge (Nat.le_of_lt ht)]
    · simp [indicator,hp,he]
    · simp [indicator,hp,ht, (Nat.ne_of_lt ht).symm, Nat.not_lt_of_ge (Nat.le_of_lt ht)]
  · simp [indicator,hp]

private theorem low_complement_high (m : Nat) :
    ((cut m (· < m)).map complement).Perm (cut m (m < ·)) := by
  have hn : ((cut m (· < m)).map complement).Nodup := by
    refine nodup_map_on _ (cut_nodup _) ?_
    intro A _ B _ he
    simpa using congrArg complement he
  apply perm_of_mem_iff hn (cut_nodup _)
  intro A
  constructor
  · intro hm
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hm
    have ⟨hp,hl⟩ := mem_cut.mp hB
    have he := complement_seats hp
    exact mem_cut.mpr ⟨pure_complement hp, by omega⟩
  · intro h
    obtain ⟨hp,hh⟩ := mem_cut.mp h
    have he := complement_seats hp
    exact List.mem_map.mpr ⟨complement A,
      mem_cut.mpr ⟨pure_complement hp, by omega⟩, complement_complement A⟩

/-- All configurations of the paired endpoint universe (the auxiliary
centre and the middle positions are not included). -/
noncomputable def pureConfigs (m : Nat) : List (Config m) :=
  cut m (fun _ => True)

theorem mem_pureConfigs {A : Config m} : A ∈ pureConfigs m ↔ Pure A :=
  ⟨fun h => (mem_cut.mp h).1, fun h => mem_cut.mpr ⟨h,trivial⟩⟩

theorem nodup_pureConfigs (m : Nat) : (pureConfigs m).Nodup := cut_nodup _

private theorem orbit_constant_weight {A : Config m} (w : Config m → Nat)
    (hc : ∀ B ∈ orbit A, w B = w A) (p : Config m → Prop) :
    total (orbit A) (fun B => indicator (p B) * w B) =
      w A * count (orbit A) p := by
  have he : total (orbit A) (fun B => indicator (p B) * w B) =
      total (orbit A) (fun B => indicator (p B) * w A) :=
    total_congr_on (fun B hB => by rw [hc B hB])
  rw [he, total_scale]
  exact Nat.mul_comm ..

/-- Global weighted endpoint bound. A weight may depend on the pair profile;
the only comparison is that a strict low layer is not lighter than its high
complement. The central size layer is used once, never paired with itself. -/
theorem weighted_endpoint_bound (j : Fin m) (F : List (Config m))
    (hi : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (w : Config m → Nat)
    (hc : ∀ A B : Config m, PairSeat.Pure A → B ∈ orbit A → w B = w A)
    (hw : ∀ A : Config m, PairSeat.Pure A → seats A < m → w (complement A) ≤ w A) :
    total (pureConfigs m) (fun B => indicator (B ∈ F) * w B) ≤
      total (pureConfigs m) (fun B => indicator (B.Has (.leaf j)) * w B) := by
  let f (B : Config m) := indicator (B ∈ F) * w B
  let g (B : Config m) := indicator (B.Has (.leaf j)) * w B
  change total (cut m (fun _ => True)) f ≤ total (cut m (fun _ => True)) g
  have hl : total (cut m (· < m)) (fun B => f B + f (complement B)) ≤
      total (cut m (· < m)) (fun B => g B + g (complement B)) := by
    refine total_layer_mono _ (cut_nodup _) (fun A hA => (mem_cut.mp hA).1)
      (fun A ha _ hb => cut_orbit ha hb) ?_
    intro A ha
    have ⟨hp,hh⟩ := mem_cut.mp ha
    simp only [total_add]
    change total (orbit A) (fun B => indicator (B ∈ F) * w B) +
      total (orbit A) (fun B => indicator (complement B ∈ F) * w (complement B)) ≤
      total (orbit A) (fun B => indicator (B.Has (.leaf j)) * w B) +
      total (orbit A) (fun B => indicator ((complement B).Has (.leaf j)) * w (complement B))
    rw [orbit_constant_weight w (hc A · hp ·),
      orbit_constant_weight (fun B => w (complement B))
        (fun B hb => hc _ _ (pure_complement hp) (complement_orbit hp hb)),
      orbit_constant_weight w (hc A · hp ·),
      orbit_constant_weight (fun B => w (complement B))
        (fun B hb => hc _ _ (pure_complement hp) (complement_orbit hp hb))]
    rw [← complement_orbit_count hp (fun B => B ∈ F),
      ← complement_orbit_count hp (fun B => B.Has (.leaf j))]
    exact complement_weighted_layer hp (Nat.le_of_lt hh) hi j (hw A hp hh)
  have he : total (cut m (· = m)) f ≤ total (cut m (· = m)) g := by
    refine total_layer_mono _ (cut_nodup _) (fun A hA => (mem_cut.mp hA).1)
      (fun A ha _ hb => cut_orbit ha hb) ?_
    intro A ha
    have ⟨hp,hh⟩ := mem_cut.mp ha
    change total (orbit A) (fun B => indicator (B ∈ F) * w B) ≤
      total (orbit A) (fun B => indicator (B.Has (.leaf j)) * w B)
    rw [orbit_constant_weight w (hc A · hp ·), orbit_constant_weight w (hc A · hp ·)]
    exact Nat.mul_le_mul_left _ (endpoint_low_layer hp (Nat.le_of_eq hh) hi j)
  rw [cut_total_split m f, cut_total_split m g]
  simp only [total_add, ← total_map] at hl
  have hf := total_perm (low_complement_high m) f
  have hg := total_perm (low_complement_high m) g
  omega

open Uniform.PathCounting

/-- Sorted completion forest lengths after fixing d complete and s single
endpoint pairs. Double pairs are first, then single pairs, then empty arms. -/
noncomputable def normalLengths (m n d s : Nat) (i : Fin m) : Nat :=
  n - 2 - indicator (i.val < d+s) - indicator (i.val < d)

theorem normalLengths_bound (m n d s : Nat) (i : Fin m) :
    normalLengths m n d s i ≤ n := by unfold normalLengths; omega

theorem normalLengths_total {m n d s : Nat} (hn : 4 ≤ n) (hds : d+s ≤ m) :
    total (indices m) (normalLengths m n d s) = m*(n-2) - (2*d+s) := by
  have H : total (indices m) (fun i => (normalLengths m n d s i +
      indicator (i.val < d+s)) + indicator (i.val < d)) = m*(n-2) := by
    calc
      _ = total (indices m) (fun _ => n-2) := by
        apply total_congr_on
        intro i _
        classical
        by_cases h : i.val < d+s <;> by_cases he : i.val < d <;>
          simp [normalLengths, indicator, h, he] <;> omega
      _ = _ := by rw [total_const,length_indices]
  simp only [total_add] at H
  change total (indices m) (normalLengths m n d s) +
    count (indices m) (fun i => i.val < d+s) + count (indices m) (fun i => i.val < d) = _ at H
  rw [count_indices_initial, count_indices_initial, Nat.min_eq_right hds,
    Nat.min_eq_right (by omega : d ≤ m)] at H
  omega

theorem normalLengths_mono {m n d e s : Nat} (hde : d ≤ e) (i : Fin m) :
    normalLengths m n e s i ≤ normalLengths m n d s i := by
  suffices hi : ∀ a b, a ≤ b →
      indicator (i.val < a) ≤ indicator (i.val < b) by
    have := hi d e hde
    have := hi (d+s) (e+s) (by omega)
    unfold normalLengths
    omega
  intro a b hab
  classical
  by_cases ha : i.val < a
  · have hb : i.val < b := by omega
    simp [indicator,ha,hb]
  · simp [indicator,ha]

/-- Relation (4), expressed as an exact independent-set count in its
completion forest rather than with a coefficient notation. -/
noncomputable def endpointWeight (n q : Nat) (A : Config m) : Nat := by
  classical
  exact if seats A ≤ q then
    (pathRankList m n (normalLengths m n (Profile A .double) (Profile A .single))
      (q-seats A)).length else 0

theorem endpointWeight_layer {A B : Config m} (h : B ∈ orbit A) (n q : Nat) :
    endpointWeight n q B = endpointWeight n q A := by
  have hc := (layer_data (orbit_mem.mp h).2).2
  unfold endpointWeight
  by_cases hh : seats A ≤ q
  · have hb : seats B ≤ q := by rwa [orbit_seats h]
    rw [if_pos hb, if_pos hh, hc .double, hc .single, orbit_seats h]
  · have hb : ¬ seats B ≤ q := by rwa [orbit_seats h]
    rw [if_neg hb, if_neg hh]

theorem endpointWeight_complement {A : Config m} (hp : PairSeat.Pure A)
    {n q : Nat} (hn : 4 ≤ n) (hk : seats A < m)
    (hb : seats (complement A) ≤ q →
      m*(n-2) - seats A ≥ 4*(q-seats A-1)+1) :
    endpointWeight n q (complement A) ≤ endpointWeight n q A := by
  have hs := complement_seats hp
  have hP := profile_sum A
  have hom := hp.2
  have hsc : seats A = 2 * Profile A .double + Profile A .single := by unfold seats; omega
  have hd : Profile A .double ≤ Profile (complement A) .double := by
    rw [(complement_profile A).2.1]
    omega
  by_cases he : seats (complement A) ≤ q
  · have hh : seats A ≤ q := by omega
    have hbudget := hb he
    have hd' : Profile A .double + Profile A .single ≤ m := by omega
    have htotal := normalLengths_total (m := m) (d := Profile A .double)
      (s := Profile A .single) hn hd'
    rw [← hsc] at htotal
    unfold endpointWeight
    rw [if_pos he, if_pos hh, (complement_profile A).2.2.1]
    exact pathForest_completion_compare (normalLengths_mono hd) (fun i => normalLengths_bound ..)
      (by omega) (by rwa [htotal])
  · simp [endpointWeight,he]

/-- Endpoint-layer theorem for the actual forest completion counts. Its only
numerical obligation is the budget (5) at low profiles with an active
high complement; at all other profiles, no assumption is needed. -/
theorem weighted_path_endpoints {n q : Nat} (hn : 4 ≤ n) (j : Fin m)
    (F : List (Config m)) (hi : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C)
    (budget : ∀ k, k < m → 2*m-k ≤ q → 4*(q-k-1)+1 ≤ m*(n-2)-k) :
    total (pureConfigs m) (fun B => indicator (B ∈ F) * endpointWeight n q B) ≤
      total (pureConfigs m) (fun B => indicator (B.Has (.leaf j)) * endpointWeight n q B) := by
  refine weighted_endpoint_bound j F hi _ (fun A B _ hb => endpointWeight_layer hb n q)
    (fun A hp hk => endpointWeight_complement hp hn hk ?_)
  intro hh
  have he := complement_seats hp
  exact budget _ hk (by omega)

def armCompletionLength (n : Nat) (s : Arm) : Nat :=
  match s.shape with
  | .double => n-4
  | .single => n-3
  | _ => n-2

private def sortedConfig (m d s : Nat) : Config m :=
  ⟨false, fun i => if i.val < d then .ends else if i.val < d+s then .a else .empty⟩

private theorem sortedConfig_profile {m d s : Nat} (hds : d+s ≤ m) :
    Profile (sortedConfig m d s) .double = d ∧
    Profile (sortedConfig m d s) .single = s ∧
    Profile (sortedConfig m d s) .middle = 0 := by
  have hd : Profile (sortedConfig m d s) .double = d := by
    unfold Profile
    rw [count_congr (q := fun i : Fin m => i.val < d) (by
      intro i _
      by_cases h : i.val < d <;> by_cases he : i.val < d+s <;>
        simp [sortedConfig, h, he, Arm.shape])]
    rw [count_indices_initial, Nat.min_eq_right (by omega)]
  have he : count (indices m) (fun i => (sortedConfig m d s |>.arm i).shape = .double ∨
      (sortedConfig m d s |>.arm i).shape = .single) = d+s := by
    rw [count_congr (q := fun i : Fin m => i.val < d+s) (by
      intro i _
      by_cases h : i.val < d <;> by_cases he : i.val < d+s <;>
        simp [sortedConfig, h, he, Arm.shape] <;> omega)]
    rw [count_indices_initial, Nat.min_eq_right hds]
  have hsplit : count (indices m) (fun i => (sortedConfig m d s |>.arm i).shape = .double ∨
      (sortedConfig m d s |>.arm i).shape = .single) =
      Profile (sortedConfig m d s) .double + Profile (sortedConfig m d s) .single := by
    unfold Profile count
    rw [← total_add]
    apply total_congr_on
    intro i _
    classical
    cases hh : (sortedConfig m d s |>.arm i).shape <;> simp [indicator,hh]
  have hm : Profile (sortedConfig m d s) .middle = 0 := by
    unfold Profile
    apply count_zero
    intro i _
    by_cases h : i.val < d <;> by_cases he : i.val < d+s <;>
      simp [sortedConfig, h, he, Arm.shape]
  exact ⟨hd,by omega,hm⟩

private theorem sortedConfig_lengths {m n d s : Nat} (hn : 4 ≤ n) (i : Fin m) :
    armCompletionLength n ((sortedConfig m d s).arm i) = normalLengths m n d s i := by
  classical
  by_cases h : i.val < d <;> by_cases he : i.val < d+s <;>
    simp [armCompletionLength, sortedConfig, normalLengths, indicator, h, he, Arm.shape] <;> omega

private theorem pathRankList_arm_transport_le {m n q : Nat} {u v : Fin m → Nat}
    (p : Bijection (Fin m)) (hp : ∀ i, u i ≤ v (p.f i)) :
    (pathRankList m n u q).length ≤ (pathRankList m n v q).length := by
  let f (x : PathVertices m n u) : PathVertices m n v :=
    ⟨(p.f x.val.1,x.val.2),Nat.lt_of_lt_of_le x.property (hp _)⟩
  apply rankList_le_embedding (pathVertices m n u) (pathVertices m n v)
    (setListing (pathVertices m n u)) (setListing (pathVertices m n v))
    (pathEdge pathCoord) (pathEdge pathCoord) (f := f) _ _ q
  · intro a b h
    apply Subtype.ext
    have H := congrArg Subtype.val h
    have h₁ : a.val.1 = b.val.1 := p.finj (congrArg Prod.fst H)
    have h₂ : (f a).val.2 = (f b).val.2 := congrArg Prod.snd H
    exact Prod.ext h₁ h₂
  · intro a b h
    exact ⟨p.finj h.1,h.2⟩

theorem pathRankList_arm_transport {m n q : Nat} {u v : Fin m → Nat}
    (p : Bijection (Fin m)) (hp : ∀ i, v (p.f i) = u i) :
    (pathRankList m n u q).length = (pathRankList m n v q).length := by
  apply Nat.le_antisymm (pathRankList_arm_transport_le p (fun i => Nat.le_of_eq (hp i).symm))
  apply pathRankList_arm_transport_le p.symm
  intro i
  have h := hp (p.inv i)
  rw [p.right] at h
  exact Nat.le_of_eq h

theorem endpointWeight_unsorted {n q : Nat} (hn : 4 ≤ n) {A : Config m}
    (hA : PairSeat.Pure A) (hq : seats A ≤ q) :
    endpointWeight n q A =
      (pathRankList m n (fun i => armCompletionLength n (A.arm i)) (q-seats A)).length := by
  let d := Profile A .double
  let s := Profile A .single
  have hds : d+s ≤ m := by have := profile_sum A; unfold d s; omega
  let B := sortedConfig m d s
  have hB := sortedConfig_profile hds
  have hP : ∀ S, Profile A S = Profile B S := by
    intro S
    cases S with
    | empty =>
      have hsumA := profile_sum A
      have hsumB := profile_sum B
      have h2 := hA.2
      have ⟨h3,h4,h5⟩ := hB
      change Profile B .double = Profile A .double at h3
      change Profile B .single = Profile A .single at h4
      change Profile B .middle = 0 at h5
      omega
    | double => exact hB.1.symm
    | single => exact hB.2.1.symm
    | middle => exact hA.2.trans hB.2.2.symm
  obtain ⟨p,hp⟩ := finColourTransport (fun i => (A.arm i).shape) (fun i => (B.arm i).shape)
    (fun S => hP S)
  unfold endpointWeight
  rw [if_pos hq]
  symm
  apply pathRankList_arm_transport p
  intro i
  rw [← sortedConfig_lengths hn (p.f i)]
  unfold armCompletionLength
  rw [hp i]

abbrev ForestSite (m n : Nat) := Fin m × Fin n

def forestSites (m n : Nat) : Listing (ForestSite m n) :=
  (Listing.fin m).prod (Listing.fin n)

def forestEdge (u v : ForestSite m n) : Prop :=
  pathEdge (fun p : ForestSite m n => (p.1,p.2.val)) u v

noncomputable def forestRank (m n q : Nat) : List (Set (ForestSite m n)) :=
  rankList (forestSites m n) (setListing (forestSites m n)) forestEdge q

def leftSite {m n : Nat} (hn : 0 < n) (i : Fin m) : ForestSite m n :=
  (i,⟨0,hn⟩)

def rightSite {m n : Nat} (hn : 0 < n) (i : Fin m) : ForestSite m n :=
  (i,⟨n-1,by omega⟩)

noncomputable def forestEnds {m n : Nat} (hn : 0 < n)
    (X : Set (ForestSite m n)) : Config m :=
  ⟨false, fun i => clippedArm (Has X (leftSite hn i)) (Has X (rightSite hn i))⟩

theorem forestEnds_pure {m n : Nat} (hn : 0 < n) (X : Set (ForestSite m n)) :
    PairSeat.Pure (forestEnds hn X) := by
  refine ⟨rfl, ?_⟩
  apply count_zero
  intro i _
  exact clippedArm_notMiddle _ _

theorem forestEnds_left {m n : Nat} (hn : 0 < n)
    (X : Set (ForestSite m n)) (i : Fin m) :
    ((forestEnds hn X).arm i).hasA ↔ Has X (leftSite hn i) :=
  clippedArm_end _ _ false

theorem forestEnds_right {m n : Nat} (hn : 0 < n)
    (X : Set (ForestSite m n)) (i : Fin m) :
    ((forestEnds hn X).arm i).hasLeaf ↔ Has X (rightSite hn i) :=
  clippedArm_end _ _ true

private theorem pureEnds_ext {A B : Config m} (hA : PairSeat.Pure A) (hB : PairSeat.Pure B)
    (hl : ∀ i, (A.arm i).hasA ↔ (B.arm i).hasA)
    (hr : ∀ i, (A.arm i).hasLeaf ↔ (B.arm i).hasLeaf) : A = B := by
  apply Config.eq_of_centre_arm (hA.1.trans hB.1.symm)
  intro i
  have ha := pure_not_b hA i
  have hb := pure_not_b hB i
  have he := hl i
  have hf := hr i
  cases h₁ : A.arm i <;> cases h₂ : B.arm i <;>
    simp_all [Arm.hasA,Arm.hasLeaf]

def fixedEndpoint (A : Config m) (x : ForestSite m n) : Prop :=
  (x.2.val = 0 ∧ (A.arm x.1).hasA) ∨ (x.2.val = n-1 ∧ (A.arm x.1).hasLeaf)

noncomputable def permitted {m n : Nat} (A : Config m) (x : ForestSite m n) : Prop :=
  1 + indicator ((A.arm x.1).hasA) ≤ x.2.val ∧
    x.2.val + (1 + indicator ((A.arm x.1).hasLeaf)) < n

private theorem endpointSlot_count {m n : Nat} (hn : 2 ≤ n) (A : Config m) :
    count (forestSites m n).items (fixedEndpoint A) = seats A := by
  let f (z : Fin m × Bool) := if z.2 then rightSite (by omega : 0 < n) z.1
    else leftSite (by omega : 0 < n) z.1
  let xs := select (pairIndices m) (fun u => (A.arm u.1).hasEnd u.2)
  have hinj : ∀ a b, f a = f b → a = b := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h₁ : i = j := by cases a <;> cases b <;> exact congrArg Prod.fst he
    apply Prod.ext h₁
    have h₂ := congrArg (fun x : ForestSite m n => x.2.val) he
    cases a <;> cases b <;> simp [f,leftSite,rightSite] at h₂ ⊢ <;> omega
  have hp : (select (forestSites m n).items (fixedEndpoint A)).Perm (xs.map f) := by
    apply perm_of_mem_iff (nodup_select (forestSites m n).nodup _)
      (nodup_map_on _ (nodup_select (nodup_pairIndices m) _) (fun a _ b _ he => hinj a b he))
    intro x
    rw [mem_select, List.mem_map]
    constructor
    · rintro ⟨_,he⟩
      rcases he with ⟨hz,ha⟩ | ⟨hz,hl⟩
      · exact ⟨(x.1,false), mem_select.mpr
          ⟨mem_countingPair.mpr ⟨mem_indices _,Listing.bool.full _⟩,ha⟩,
          Prod.ext rfl (Fin.ext hz.symm)⟩
      · exact ⟨(x.1,true), mem_select.mpr
          ⟨mem_countingPair.mpr ⟨mem_indices _,Listing.bool.full _⟩,hl⟩,
          Prod.ext rfl (Fin.ext hz.symm)⟩
    · rintro ⟨⟨i,b⟩,hb,rfl⟩
      refine ⟨(forestSites m n).full _, ?_⟩
      cases b
      · exact .inl ⟨rfl,(mem_select.mp hb).2⟩
      · exact .inr ⟨rfl,(mem_select.mp hb).2⟩
  rw [count_length, hp.length_eq, List.length_map]
  change (select (pairIndices m) (fun u => (A.arm u.1).hasEnd u.2)).length = _
  rw [← count_length, count_endpoint_incidence]
  unfold seats
  omega

private theorem fixed_not_permitted {m n : Nat} {A : Config m} {x : ForestSite m n}
    (h : fixedEndpoint A x) : ¬ permitted A x := by
  unfold fixedEndpoint at h
  unfold permitted
  obtain ⟨hz,_⟩ | ⟨hz,_⟩ := h <;> omega

private theorem fixed_independent {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    {x y : ForestSite m n} (hx : fixedEndpoint A x) (hy : fixedEndpoint A y) :
    ¬ forestEdge x y := by
  intro h
  have he := h.2
  rcases hx with ⟨hx,_⟩ | ⟨hx,_⟩ <;> rcases hy with ⟨hy,_⟩ | ⟨hy,_⟩ <;>
    change x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val at he <;> omega

private theorem fixed_permitted_not_edge {m n : Nat} {A : Config m}
    {x y : ForestSite m n} (hx : fixedEndpoint A x) (hy : permitted A y) :
    ¬ forestEdge x y := by
  intro h
  have hi : x.1 = y.1 := h.1
  have he : x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val := h.2
  classical
  rcases hx with ⟨hx,hL⟩ | ⟨hx,hR⟩
  · have hh : (A.arm y.1).hasA := hi ▸ hL
    have hl := hy.1
    simp [indicator,hh] at hl
    omega
  · have hh : (A.arm y.1).hasLeaf := hi ▸ hR
    have hr := hy.2
    have := x.2.isLt
    simp [indicator,hh] at hr
    omega

private theorem permitted_iff_interior {m n : Nat} (hn : 4 ≤ n) {A : Config m}
    {X : Set (ForestSite m n)} (hA : forestEnds (by omega) X = A)
    (hI : Independent forestEdge X)
    {x : ForestSite m n} (hx : Has X x) :
    fixedEndpoint A x ∨ permitted A x := by
  have hL : (A.arm x.1).hasA ↔ Has X (leftSite (by omega : 0<n) x.1) :=
    hA ▸ forestEnds_left _ X x.1
  have hR : (A.arm x.1).hasLeaf ↔ Has X (rightSite (by omega : 0<n) x.1) :=
    hA ▸ forestEnds_right _ X x.1
  by_cases hz : x.2.val = 0
  · have he : x = leftSite (by omega : 0<n) x.1 := Prod.ext rfl (Fin.ext hz)
    exact .inl (.inl ⟨hz,hL.mpr (he ▸ hx)⟩)
  by_cases hi : x.2.val = n-1
  · have he : x = rightSite (by omega : 0<n) x.1 := Prod.ext rfl (Fin.ext hi)
    exact .inl (.inr ⟨hi,hR.mpr (he ▸ hx)⟩)
  right
  classical
  have hlt := x.2.isLt
  unfold permitted
  constructor
  · by_cases h : (A.arm x.1).hasA
    · have he : x.2.val ≠ 1 := fun e => hI _ _ (hL.mp h) hx ⟨rfl,.inl e.symm⟩
      simp [indicator,h]
      omega
    · simp [indicator,h]
      omega
  · by_cases h : (A.arm x.1).hasLeaf
    · have he : x.2.val+1 ≠ n-1 := fun e => hI _ _ hx (hR.mp h) ⟨rfl,.inl e⟩
      simp [indicator,h]
      omega
    · simp [indicator,h]
      omega

private theorem fixed_of_ends {m n : Nat} (hn : 4 ≤ n) {A : Config m}
    {X : Set (ForestSite m n)} (hA : forestEnds (by omega) X = A)
    {x : ForestSite m n} (h : fixedEndpoint A x) : Has X x := by
  rcases h with ⟨h,hL⟩ | ⟨h,hR⟩
  · have he : x = leftSite (by omega : 0<n) x.1 := Prod.ext rfl (Fin.ext h)
    have h' : (A.arm x.1).hasA ↔ Has X (leftSite (by omega : 0<n) x.1) := hA ▸ forestEnds_left _ X x.1
    exact he.symm ▸ h'.mp hL
  · have he : x = rightSite (by omega : 0<n) x.1 := Prod.ext rfl (Fin.ext h)
    have h' : (A.arm x.1).hasLeaf ↔ Has X (rightSite (by omega : 0<n) x.1) := hA ▸ forestEnds_right _ X x.1
    exact he.symm ▸ h'.mp hR

private noncomputable def lowerOffset {m : Nat} (A : Config m) (i : Fin m) : Nat :=
  1 + indicator ((A.arm i).hasA)

private theorem permitted_offset {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (x : ForestSite m n) :
    permitted A x ↔ lowerOffset A x.1 ≤ x.2.val ∧
      x.2.val - lowerOffset A x.1 < armCompletionLength n (A.arm x.1) := by
  classical
  cases h : A.arm x.1 <;>
    simp [permitted,lowerOffset,indicator,armCompletionLength,Arm.shape,Arm.hasA,Arm.hasLeaf,h] <;> omega

private theorem completionLength_valid {m n : Nat} (hn : 4 ≤ n) (A : Config m) (i : Fin m) :
    armCompletionLength n (A.arm i) + lowerOffset A i ≤ n := by
  classical
  cases h : A.arm i <;>
    simp [armCompletionLength,lowerOffset,indicator,Arm.shape,Arm.hasA,h] <;> omega

private abbrev Remainder (m n : Nat) (A : Config m) :=
  PathVertices m n (fun i => armCompletionLength n (A.arm i))

private noncomputable def embedRemainder {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (x : Remainder m n A) : ForestSite m n :=
  (x.val.1, ⟨x.val.2.val + lowerOffset A x.val.1, by
    have h := completionLength_valid hn A x.val.1
    have hx : x.val.2.val < armCompletionLength n (A.arm x.val.1) := x.property
    omega⟩)

private theorem embedRemainder_injective {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (x y : Remainder m n A) (he : embedRemainder hn A x = embedRemainder hn A y) :
    x = y := by
  have h1 := congrArg (fun p : ForestSite m n => p.1) he
  change x.val.1 = y.val.1 at h1
  have h2 := congrArg (fun p : ForestSite m n => p.2.val) he
  change x.val.2.val + lowerOffset A x.val.1 = y.val.2.val + lowerOffset A y.val.1 at h2
  rw [h1] at h2
  exact Subtype.ext (Prod.ext h1 (Fin.ext (by omega)))

private theorem embedRemainder_edge {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (x y : Remainder m n A) :
    forestEdge (embedRemainder hn A x) (embedRemainder hn A y) ↔ pathEdge pathCoord x y := by
  change (x.val.1 = y.val.1 ∧
      (x.val.2.val + lowerOffset A x.val.1 + 1 = y.val.2.val + lowerOffset A y.val.1 ∨
      y.val.2.val + lowerOffset A y.val.1 + 1 = x.val.2.val + lowerOffset A x.val.1)) ↔
      (x.val.1 = y.val.1 ∧ (x.val.2.val + 1 = y.val.2.val ∨ y.val.2.val + 1 = x.val.2.val))
  constructor <;> rintro ⟨he,h⟩ <;> refine ⟨he,?_⟩ <;> rw [he] at * <;> omega

private theorem embed_permitted {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (x : ForestSite m n) : permitted A x ↔ ∃ z, embedRemainder hn A z = x := by
  constructor
  · intro hx
    obtain ⟨hl,hu⟩ := (permitted_offset hn A x).mp hx
    let y : Fin n := ⟨x.2.val-lowerOffset A x.1, by have := x.2.isLt; omega⟩
    exact ⟨⟨(x.1,y),hu⟩, Prod.ext rfl (Fin.ext (by
      change x.2.val - lowerOffset A x.1 + lowerOffset A x.1 = x.2.val
      omega))⟩
  · rintro ⟨z,rfl⟩
    apply (permitted_offset hn A _).mpr
    change lowerOffset A z.val.1 ≤ z.val.2.val + lowerOffset A z.val.1 ∧
      z.val.2.val + lowerOffset A z.val.1 - lowerOffset A z.val.1 <
      armCompletionLength n (A.arm z.val.1)
    have hz : z.val.2.val < armCompletionLength n (A.arm z.val.1) := z.property
    omega

private noncomputable def extendRemainder {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (S : Set (Remainder m n A)) : Set (ForestSite m n) := by
  classical
  exact fun x => @decide (fixedEndpoint A x ∨ Has (push (embedRemainder hn A) S) x) (Classical.propDecidable _)

private theorem has_extend {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (S : Set (Remainder m n A)) (x : ForestSite m n) :
    Has (extendRemainder hn A S) x ↔ fixedEndpoint A x ∨
      Has (push (embedRemainder hn A) S) x := by
  classical
  unfold extendRemainder Has
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem extendRemainder_card {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (S : Set (Remainder m n A)) :
    card (forestSites m n) (extendRemainder hn A S) = seats A +
      card (pathVertices m n (fun i => armCompletionLength n (A.arm i))) S := by
  have hU : card (forestSites m n) (extendRemainder hn A S) =
      count (forestSites m n).items (fun x => fixedEndpoint A x ∨
        Has (push (embedRemainder hn A) S) x) :=
    count_congr (fun x _ => has_extend hn A S x)
  have he : count (forestSites m n).items (fun x => fixedEndpoint A x ∨
        Has (push (embedRemainder hn A) S) x) =
      count (forestSites m n).items (fixedEndpoint A) +
        card (forestSites m n) (push (embedRemainder hn A) S) := by
    unfold card count
    rw [← total_add]
    apply total_congr_on
    intro x _
    classical
    by_cases h : fixedEndpoint A x
    · have hp : ¬ Has (push (embedRemainder hn A) S) x := by
        intro hx
        obtain ⟨z,_,he⟩ := has_push.mp hx
        exact fixed_not_permitted h ((embed_permitted hn A x).mpr ⟨z,he⟩)
      simp [indicator,h,hp]
    · simp [indicator,h]
  rw [hU, he, endpointSlot_count (by omega : 2 ≤ n),
    push_card _ _ (embedRemainder_injective hn A)]

private theorem extendRemainder_independent {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    {S : Set (Remainder m n A)} (hI : Independent (pathEdge pathCoord) S) :
    Independent forestEdge (extendRemainder hn A S) := by
  intro x y hx hy he
  rcases (has_extend hn A S x).mp hx with h₁ | h₁ <;> rcases (has_extend hn A S y).mp hy with h₂ | h₂
  · exact fixed_independent hn A h₁ h₂ he
  · obtain ⟨z,_,rfl⟩ := has_push.mp h₂
    exact fixed_permitted_not_edge h₁ ((embed_permitted hn A _).mpr ⟨z,rfl⟩) he
  · obtain ⟨z,_,rfl⟩ := has_push.mp h₁
    have hf : forestEdge y (embedRemainder hn A z) := (pathEdge_symm _ _ _).mp he
    exact fixed_permitted_not_edge h₂ ((embed_permitted hn A _).mpr ⟨z,rfl⟩) hf
  · obtain ⟨u,hu,rfl⟩ := has_push.mp h₁
    obtain ⟨v,hv,rfl⟩ := has_push.mp h₂
    exact hI _ _ hu hv ((embedRemainder_edge hn A _ _).mp he)

private theorem extendRemainder_ends {m n : Nat} (hn : 4 ≤ n) {A : Config m}
    (hA : PairSeat.Pure A) (S : Set (Remainder m n A)) :
    forestEnds (by omega) (extendRemainder hn A S) = A := by
  have hn0 : 0 < n := by omega
  apply pureEnds_ext (forestEnds_pure hn0 _) hA
  · intro i
    rw [forestEnds_left, has_extend]
    change fixedEndpoint A (leftSite (by omega : 0 < n) i) ∨ Has (push (embedRemainder hn A) S) (leftSite (by omega : 0 < n) i) ↔
      (A.arm i).hasA
    have hp : ¬ Has (push (embedRemainder hn A) S) (leftSite (by omega : 0 < n) i) := by
      intro hx
      obtain ⟨z,_,hz⟩ := has_push.mp hx
      have hh := ((embed_permitted hn A _).mpr ⟨z,hz⟩).1
      change 1 + indicator ((A.arm i).hasA) ≤ 0 at hh
      omega
    have hn' : 0 ≠ n-1 := by omega
    rw [or_iff_left hp]
    simp [fixedEndpoint,leftSite,hn']
  · intro i
    rw [forestEnds_right, has_extend]
    change fixedEndpoint A (rightSite (by omega : 0 < n) i) ∨ Has (push (embedRemainder hn A) S) (rightSite (by omega : 0 < n) i) ↔
      (A.arm i).hasLeaf
    have hp : ¬ Has (push (embedRemainder hn A) S) (rightSite (by omega : 0 < n) i) := by
      intro hx
      obtain ⟨z,_,hz⟩ := has_push.mp hx
      have hh := ((embed_permitted hn A _).mpr ⟨z,hz⟩).2
      change n-1 + (1+indicator ((A.arm i).hasLeaf)) < n at hh
      omega
    have hn' : n-1 ≠ 0 := by omega
    rw [or_iff_left hp]
    simp [fixedEndpoint,rightSite,hn']

private noncomputable def restrictRemainder {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (X : Set (ForestSite m n)) : Set (Remainder m n A) :=
  fun z => X (embedRemainder hn A z)

private theorem restrict_extend {m n : Nat} (hn : 4 ≤ n) (A : Config m)
    (S : Set (Remainder m n A)) : restrictRemainder hn A (extendRemainder hn A S) = S := by
  apply Uniform.PathCounting.ext
  intro z
  change Has (extendRemainder hn A S) (embedRemainder hn A z) ↔ _
  rw [has_extend]
  constructor
  · rintro (he | h)
    · exact (fixed_not_permitted he ((embed_permitted hn A _).mpr ⟨z,rfl⟩)).elim
    · obtain ⟨y,hy,he⟩ := has_push.mp h
      rw [← embedRemainder_injective hn A y z he]
      exact hy
  · intro h
    exact .inr (has_push.mpr ⟨z,h,rfl⟩)

private theorem extend_restrict {m n : Nat} (hn : 4 ≤ n) {A : Config m}
    (X : Set (ForestSite m n)) (hi : Independent forestEdge X)
    (he : forestEnds (by omega) X = A) :
    extendRemainder hn A (restrictRemainder hn A X) = X := by
  apply Uniform.PathCounting.ext
  intro x
  rw [has_extend]
  constructor
  · rintro (hf | hp)
    · exact fixed_of_ends hn he hf
    · obtain ⟨z,hz,rfl⟩ := has_push.mp hp
      exact hz
  · intro h
    rcases permitted_iff_interior hn he hi h with hf | hp
    · exact .inl hf
    · obtain ⟨z,rfl⟩ := (embed_permitted hn A x).mp hp
      exact .inr (has_push.mpr ⟨z,h,rfl⟩)

theorem forest_fibre_card {m n q : Nat} (hn : 4 ≤ n) {A : Config m}
    (hA : PairSeat.Pure A) :
    count (forestRank m n q) (fun X => forestEnds (by omega) X = A) =
      endpointWeight n q A := by
  classical
  let xs := select (forestRank m n q) (fun X => forestEnds (by omega) X = A)
  have hx : ∀ X ∈ xs, Independent forestEdge X ∧ card (forestSites m n) X = q ∧
      forestEnds (by omega) X = A := by
    intro X hX
    obtain ⟨hr,he⟩ := mem_select.mp hX
    obtain ⟨hi,hc⟩ := mem_rankList.mp hr
    exact ⟨hi,hc,he⟩
  by_cases hk : seats A ≤ q
  · rw [endpointWeight_unsorted hn hA hk, count_length]
    let ys := pathRankList m n (fun i => armCompletionLength n (A.arm i)) (q-seats A)
    have hp : (ys.map (extendRemainder hn A)).Perm xs := by
      have hyn : ys.Nodup := nodup_select (setListing _).nodup _
      have hxn : xs.Nodup := nodup_select (nodup_select (setListing _).nodup _) _
      have hmap : (ys.map (extendRemainder hn A)).Nodup := by
        refine nodup_map_on _ hyn ?_
        intro B _ C _ h
        have h' := congrArg (restrictRemainder hn A) h
        simpa only [restrict_extend] using h'
      apply perm_of_mem_iff hmap hxn
      · intro X
        constructor
        · intro hX
          obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hX
          obtain ⟨hI,hC⟩ := mem_rankList.mp hY
          refine mem_select.mpr ⟨mem_rankList.mpr ⟨extendRemainder_independent hn A hI,?_⟩,
            extendRemainder_ends hn hA Y⟩
          rw [extendRemainder_card, hC]
          omega
        · intro hX
          obtain ⟨hI,hC,hE⟩ := hx X hX
          let Y := restrictRemainder hn A X
          have hEX : extendRemainder hn A Y = X := extend_restrict hn X hI hE
          refine List.mem_map.mpr ⟨Y, mem_rankList.mpr ⟨?_,?_⟩,hEX⟩
          · intro a b ha hb he
            exact hI _ _ ha hb ((embedRemainder_edge hn A _ _).mpr he)
          · have h := extendRemainder_card hn A Y
            rw [hEX,hC] at h
            omega
    simpa only [List.length_map] using hp.length_eq.symm
  · unfold endpointWeight
    rw [if_neg hk, count_length]
    change xs.length = 0
    cases he : xs with
    | nil => rfl
    | cons X Xs =>
      have hX : X ∈ xs := by rw [he]; exact .head _
      obtain ⟨hI,hC,hE⟩ := hx X hX
      have h := extendRemainder_card hn A (restrictRemainder hn A X)
      rw [extend_restrict hn X hI hE, hC] at h
      omega

theorem forest_fibre_sum {m n q : Nat} (hn : 4 ≤ n) (p : Config m → Prop) :
    count (forestRank m n q) (fun X => p (forestEnds (by omega) X)) =
      total (pureConfigs m) (fun A => indicator (p A) * endpointWeight n q A) := by
  let project : Set (ForestSite m n) → Config m := forestEnds (by omega)
  change count (forestRank m n q) (fun X => p (project X)) = _
  rw [count_split_fibres (nodup_pureConfigs m) project
    (fun X _ => mem_pureConfigs.mpr (forestEnds_pure (by omega) X)) p]
  rw [total_select]
  apply total_congr_on
  intro A hA
  rw [forest_fibre_card hn (mem_pureConfigs.mp hA)]

/-- Rank-q independent families whose traces on the two ends of each path
already intersect are bounded by the fixed right-end star. This consumes
concrete path objects and does not assume any cardinality formula. -/
theorem forest_projected_bound {m n q : Nat} (hn : 4 ≤ n) (j : Fin m)
    (F : Set (ForestSite m n) → Prop)
    (hI : ∀ X Y, X ∈ forestRank m n q → Y ∈ forestRank m n q →
      F X → F Y → (forestEnds (by omega) X).EndpointMeets (forestEnds (by omega) Y))
    (budget : ∀ k, k < m → 2*m-k ≤ q → 4*(q-k-1)+1 ≤ m*(n-2)-k) :
    count (forestRank m n q) F ≤
      count (forestRank m n q) (fun X => Has X (rightSite (by omega) j)) := by
  let p (A : Config m) := ∃ X ∈ forestRank m n q, F X ∧ forestEnds (by omega) X = A
  let G := select (pureConfigs m) p
  have hG : ∀ A ∈ G, ∀ B ∈ G, A.EndpointMeets B := by
    intro A hA B hB
    obtain ⟨X,hX,hFX,rfl⟩ := (mem_select.mp hA).2
    obtain ⟨Y,hY,hFY,rfl⟩ := (mem_select.mp hB).2
    exact hI X Y hX hY hFX hFY
  have hGF (A : Config m) (hA : PairSeat.Pure A) : A ∈ G ↔ p A :=
    ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨mem_pureConfigs.mpr hA,h⟩⟩
  have hmono : count (forestRank m n q) F ≤
      count (forestRank m n q) (fun X => p (forestEnds (by omega) X)) := by
    unfold count
    apply total_mono
    intro X hX
    classical
    by_cases h : F X
    · have hp : p (forestEnds (by omega) X) := ⟨X,hX,h,rfl⟩
      simp [indicator,h,hp]
    · simp [indicator,h]
  have hfst := forest_fibre_sum (q := q) hn p
  have hstar : count (forestRank m n q) (fun X => Has X (rightSite (by omega) j)) =
      total (pureConfigs m) (fun A => indicator (A.Has (.leaf j)) * endpointWeight n q A) := by
    rw [← forest_fibre_sum (q := q) hn (fun A => A.Has (.leaf j))]
    exact count_congr (fun X _ => (forestEnds_right _ X j).symm)
  have hineq := weighted_path_endpoints hn j G hG budget
  rw [hfst] at hmono
  rw [hstar]
  refine Nat.le_trans hmono ?_
  have hcong : total (pureConfigs m) (fun A => indicator (A ∈ G) * endpointWeight n q A) =
      total (pureConfigs m) (fun A => indicator (p A) * endpointWeight n q A) := by
    apply total_congr_on
    intro A HA
    rw [indicator_congr (hGF A (mem_pureConfigs.mp HA))]
  rwa [hcong] at hineq

#print axioms forest_projected_bound
#print axioms forest_fibre_card
#print axioms complement_weighted_layer
#print axioms weighted_path_endpoints
#print axioms weighted_endpoint_bound

end Uniform.PairedEndpoint
