import LeapsInBounds.Statements.FiniteUnions
import LeapsInBounds.Proofs.MulticolorRamseyRecurrence
import LeapsInBounds.Proofs.FiniteUnionsExchange
import Mathlib.Tactic

/-!
# Two chains for five colors

A color has a shared budget on two disjoint flags. With only one unit
of slack, one of the two middle sets in each complementary pair has a
fixed histogram. Its predecessors have a common heavy color. The exchange
obstruction rules out the resulting labels.
-/

namespace LeapsInBounds.Proofs.FiniteUnionsTwoChains

open LeapsInBounds Finset FiniteUnionsExchange

variable {n d : ℕ}

abbrev Subsets (n : ℕ) := Finset (Fin n)
abbrev Coloring (n : ℕ) := Subsets n → Fin 5

variable {c : Coloring n} {A B X Y Z : Subsets n}

theorem noPair (hc : ¬ FiniteUnions.HasMonoUnions 2 5 n c)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Disjoint X Y)
    (h : c X = c Y) (h' : c X = c (X ∪ Y)) : False := by
  apply hc
  refine ⟨![X, Y], ?_, ?_, c X, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact hd
    · exact hd.symm
  · intro I hI
    have hI' : I = {0} ∨ I = {1} ∨ I = {0, 1} := by revert I; decide
    rcases hI' with rfl | rfl | rfl
    · simp
    · simpa using h.symm
    · simpa using h'.symm

theorem noTriangle (hc : ¬ FiniteUnions.HasMonoUnions 2 5 n c)
    (hx : X ⊂ Y) (hy : Y ⊂ Z)
    (h : c (Y \ X) = c (Z \ X)) (h' : c (Y \ X) = c (Z \ Y)) : False := by
  have hu : (Y \ X) ∪ (Z \ Y) = Z \ X := by
    ext z
    simp only [mem_union, mem_sdiff]
    have hxy : z ∈ X → z ∈ Y := fun hz => hx.1 hz
    have hyz : z ∈ Y → z ∈ Z := fun hz => hy.1 hz
    tauto
  exact noPair hc (sdiff_nonempty.mpr hx.2) (sdiff_nonempty.mpr hy.2)
    (disjoint_left.mpr fun _ hu' hv => (mem_sdiff.mp hv).2 (mem_sdiff.mp hu').1)
    h' (hu.symm ▸ h : c (Y \ X) = c ((Y \ X) ∪ (Z \ Y)))

/-- A flag visits every nonempty rank once, starting with rank one. -/
def Flag (A : Subsets n) (p : ℕ → Subsets n) : Prop :=
  (∀ j < A.card, p j ⊆ A ∧ (p j).card = j + 1) ∧
  (∀ i j, i < j → j < A.card → p i ⊂ p j)

variable {p q : ℕ → Subsets n}

def hits (c : Coloring n) (A : Subsets n) (p : ℕ → Subsets n) (i : Fin 5) :=
  (range A.card).filter fun j => c (p j) = i

def count (c : Coloring n) (A : Subsets n) (p : ℕ → Subsets n) (i : Fin 5) :=
  (hits c A p i).card

theorem total (c : Coloring n) (A : Subsets n) (p : ℕ → Subsets n) :
    ∑ i, count c A p i = A.card := by
  simp only [count, hits, card_filter]
  rw [sum_comm]
  simp

theorem left_chain {i : ℕ} (hp : Flag A p) (hi : i < A.card) :
    A \ p i ⊂ A ∧ A \ (A \ p i) = p i := by
  obtain ⟨h, h'⟩ := hp.1 i hi
  constructor
  · refine ⟨sdiff_subset, ?_⟩
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (p i).card)
    exact fun hh => (mem_sdiff.mp (hh (h hx))).2 hx
  · ext x
    simp only [mem_sdiff]
    have hx : x ∈ p i → x ∈ A := fun h' => h h'
    tauto

theorem right_chain {i : ℕ} (hd : Disjoint A B) (hq : Flag B q) (hi : i < B.card) :
    A ⊂ A ∪ q i ∧ (A ∪ q i) \ A = q i := by
  obtain ⟨h, h'⟩ := hq.1 i hi
  constructor
  · refine ⟨subset_union_left, ?_⟩
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (q i).card)
    exact fun hh => disjoint_left.mp hd (hh (mem_union_right A hx)) (h hx)
  · ext x
    simp only [mem_sdiff, mem_union]
    have hx : x ∈ A → x ∈ q i → False := fun ha hq' => disjoint_left.mp hd ha (h hq')
    tauto

/-- Each neighbor of the middle set is represented by a signed index. -/
def flank (A : Subsets n) (p q : ℕ → Subsets n) (x : ℤ) :=
  if x < 0 then A \ p (-x-1).toNat else A ∪ q (x-1).toNat

def neighbors (c : Coloring n) (A B : Subsets n) (p q : ℕ → Subsets n) (i : Fin 5) :=
  ((hits c A p i).image fun j : ℕ => -((j : ℤ)+1)) ∪
  ((hits c B q i).image fun j : ℕ => (j : ℤ)+1)

theorem neighbors_card (c : Coloring n) (A B : Subsets n) (p q : ℕ → Subsets n) (i : Fin 5) :
    (neighbors c A B p q i).card = count c A p i + count c B q i := by
  unfold neighbors count
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · intro j k h
    dsimp at h
    omega
  · intro j k h
    dsimp at h
    omega
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, _, hj⟩ := mem_image.mp hx
    obtain ⟨k, _, hk⟩ := mem_image.mp hy
    omega

variable {i : Fin 5} {x y : ℤ}

theorem neighbor_spec (hx : x ∈ neighbors c A B p q i) :
    (x < 0 ∧ (-x-1).toNat < A.card ∧ c (p (-x-1).toNat) = i) ∨
    (0 < x ∧ (x-1).toNat < B.card ∧ c (q (x-1).toNat) = i) := by
  rcases mem_union.mp hx with h | h
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    left
    rw [show (- -((j:ℤ)+1)-1).toNat = j by omega]
    exact ⟨by omega, mem_range.mp h₁, h₂⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    exact Or.inr ⟨by omega, by simpa using mem_range.mp h₁, by simpa using h₂⟩

theorem left_mono (hp : Flag A p) {j k : ℕ} (hl : j < k) (hk : k < A.card) :
    A \ p k ⊂ A \ p j := by
  have h := hp.2 j k hl hk
  have hs := (hp.1 k hk).1
  refine ⟨fun z hz => ?_, fun h' => h.2 ?_⟩
  · obtain ⟨ha, hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨ha, fun hj => hn (h.1 hj)⟩
  · intro z hz
    by_contra hn
    exact (mem_sdiff.mp (h' (mem_sdiff.mpr ⟨hs hz, hn⟩))).2 hz

theorem right_mono (hd : Disjoint A B) (hq : Flag B q)
    {j k : ℕ} (hl : j < k) (hk : k < B.card) : A ∪ q j ⊂ A ∪ q k := by
  have h := hq.2 j k hl hk
  have hs := (hq.1 k hk).1
  refine ⟨union_subset_union (Subset.refl A) h.1, fun h' => h.2 ?_⟩
  intro z hz
  rcases mem_union.mp (h' (mem_union_right A hz)) with ha | hj
  · exact False.elim (disjoint_left.mp hd ha (hs hz))
  · exact hj

theorem flank_mono (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q)
    (hx : x ∈ neighbors c A B p q i) (hy : y ∈ neighbors c A B p q i)
    (h : x < y) : flank A p q x ⊂ flank A p q y := by
  unfold flank
  rcases neighbor_spec hx with ⟨hx, hx', _⟩ | ⟨hx, hx', _⟩ <;>
    rcases neighbor_spec hy with ⟨hy, hy', _⟩ | ⟨hy, hy', _⟩
  · rw [ite_eq_left hx, ite_eq_left hy]
    exact left_mono hp (by omega) hx'
  · rw [ite_eq_left hx, ite_eq_right (not_lt.mpr hy.le)]
    exact ((left_chain hp hx').1).trans (right_chain hd hq hy').1
  · omega
  · rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_right (not_lt.mpr hy.le)]
    exact right_mono hd hq (by omega) hy'

theorem incident (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q)
    (hx : x ∈ neighbors c A B p q i) :
    (flank A p q x ⊂ A ∧ c (A \ flank A p q x) = i) ∨
    (A ⊂ flank A p q x ∧ c (flank A p q x \ A) = i) := by
  unfold flank
  rcases neighbor_spec hx with ⟨hx, hx', he⟩ | ⟨hx, hx', he⟩
  · rw [ite_eq_left hx]
    obtain ⟨hl, hl'⟩ := left_chain hp hx'
    exact Or.inl ⟨hl, by rwa [hl']⟩
  · rw [ite_eq_right (not_lt.mpr hx.le)]
    obtain ⟨hl, hl'⟩ := right_chain hd hq hx'
    exact Or.inr ⟨hl, by rwa [hl']⟩

/-- In the chain of differences through the middle vertex A, the induced
coloring on its i-neighbors avoids i. -/
theorem cap {m : ℕ} (hr : MulticolorRamsey.UpperBound 4 (m+1))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 5 n c)
    (hd : Disjoint A B) (hp : Flag A p) (hq : Flag B q) (i : Fin 5) :
    count c A p i + count c B q i ≤ m := by
  rw [← neighbors_card]
  by_contra! hn
  let col (x y : ℤ) := c (flank A p q y \ flank A p q x)
  have havoid : ∀ x ∈ neighbors c A B p q i, ∀ y ∈ neighbors c A B p q i,
      x < y → col x y ≠ i := by
    intro x hx y hy h e
    have hxy := flank_mono hd hp hq hx hy h
    unfold col at e
    rcases incident hd hp hq hx with ⟨hl, hl'⟩ | ⟨hl, hl'⟩ <;>
      rcases incident hd hp hq hy with ⟨hr, hr'⟩ | ⟨hr, hr'⟩
    · exact noTriangle hc hxy hr (e.trans hl'.symm) (e.trans hr'.symm)
    · exact noTriangle hc hl hr (hl'.trans e.symm) (hl'.trans hr'.symm)
    · exact hr.2 ((hl.trans hxy).1)
    · exact noTriangle hc hl hxy (hl'.trans hr'.symm) (hl'.trans e.symm)
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h₁, h₂⟩ :=
    MulticolorRamseyRecurrence.exists_triangle_of_avoid (by decide) hr _ hn col i havoid
  exact noTriangle hc (flank_mono hd hp hq hx hy hxy) (flank_mono hd hp hq hy hz hyz) h₁ h₂

def Flat (c : Coloring n) (A : Subsets n) :=
  ∀ p q, Flag A p → Flag A q → ∀ i, count c A p i = count c A q i

theorem excess (h : ¬ Flat c A) :
    ∃ p q, Flag A p ∧ Flag A q ∧
      A.card < ∑ i, max (count c A p i) (count c A q i) := by
  unfold Flat at h
  push Not at h
  obtain ⟨p, q, hp, hq, i, hi⟩ := h
  have aux (r s : ℕ → Subsets n) (hrs : count c A r i < count c A s i) :
      A.card < ∑ j, max (count c A r j) (count c A s j) := by
    calc
      _ = ∑ j, count c A r j := (total ..).symm
      _ < _ := sum_lt_sum (fun _ _ => le_max_left ..)
        ⟨i, mem_univ _, hrs.trans_le (le_max_right ..)⟩
  rcases lt_or_gt_of_ne hi with h' | h'
  · exact ⟨p, q, hp, hq, aux p q h'⟩
  · exact ⟨q, p, hq, hp, aux q p h'⟩

/-- There is only one unit of slack across all five colors. -/
theorem flat_one (hr : MulticolorRamsey.UpperBound 4 (2*d+1+1))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 5 n c)
    (hd : Disjoint A B) (hs : A.card + B.card = 10*d+4) : Flat c A ∨ Flat c B := by
  by_contra! h
  obtain ⟨p, p', hp, hp', ha⟩ := excess h.1
  obtain ⟨q, q', hq, hq', hb⟩ := excess h.2
  have bound : (∑ i, max (count c A p i) (count c A p' i)) +
      (∑ i, max (count c B q i) (count c B q' i)) ≤ ∑ _i : Fin 5, (2*d+1) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h₁ := cap hr hc hd hp hq i
    have h₂ := cap hr hc hd hp hq' i
    have h₃ := cap hr hc hd hp' hq i
    have h₄ := cap hr hc hd hp' hq' i
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

def extend (X A : Subsets n) (p : ℕ → Subsets n) (j : ℕ) :=
  if j < X.card then p j else A

theorem flag_extend (ha : X ⊆ A) (he : X.card + 1 = A.card) (hp : Flag X p) :
    Flag A (extend X A p) := by
  constructor
  · intro j hj
    unfold extend
    split
    · rename_i h
      exact ⟨(hp.1 j h).1.trans ha, (hp.1 j h).2⟩
    · exact ⟨Subset.refl A, by omega⟩
  · intro j k hj hk
    have h : j < X.card := by omega
    unfold extend
    rw [ite_eq_left h]
    split
    · exact hp.2 _ _ hj (by assumption)
    · obtain ⟨hjx, hjc⟩ := hp.1 j h
      exact ⟨hjx.trans ha, fun hh => by have := card_le_card hh; omega⟩

theorem flag_exists (A : Subsets n) : ∃ p, Flag A p := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp [Flag]⟩
  | @insert a A ha ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, flag_extend (subset_insert a A) (card_insert_of_notMem ha).symm hp⟩

theorem count_extend (c : Coloring n) (he : X.card + 1 = A.card)
    (p : ℕ → Subsets n) (i : Fin 5) :
    count c A (extend X A p) i = count c X p i + if c A = i then 1 else 0 := by
  simp only [count, hits, card_filter, ← he, sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [extend, ite_eq_left (mem_range.mp hj)]
  · simp [extend]

/-- Use all predecessors, so the palette is intrinsic to the set. -/
def Heavy (c : Coloring n) (A : Subsets n) (d : ℕ) (i : Fin 5) :=
  ∀ X ⊆ A, X.card + 1 = A.card → ∀ p, Flag X p → d < count c X p i

theorem heavy_iff (hf : Flat c A) (ha : X ⊆ A) (he : X.card + 1 = A.card)
    (hp : Flag X p) : Heavy c A d i ↔ d < count c X p i := by
  refine ⟨fun h => h X ha he p hp, ?_⟩
  intro h Y hy hey q hq
  have e := hf _ _ (flag_extend ha he hp) (flag_extend hy hey hq) i
  rw [count_extend c he, count_extend c hey] at e
  omega

theorem heavy_exists (hf : Flat c A) (ha : A.card = 5*d+2) :
    ∃ i, Heavy c A d i := by
  obtain ⟨X, hx, hcx⟩ := exists_subset_card_eq (show 5*d+1 ≤ A.card by omega)
  obtain ⟨p, hp⟩ := flag_exists X
  by_contra! h
  have bound : ∑ i, count c X p i ≤ ∑ _i : Fin 5, d := by
    apply sum_le_sum
    intro i _
    exact le_of_not_gt fun h' => h i ((heavy_iff hf hx (by omega) hp).2 h')
  rw [total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

noncomputable def palette (c : Coloring n) (d : ℕ) (A : Subsets n) : Finset (Fin 5) := by
  classical
  exact univ.filter fun i => Flat c A ∧ Heavy c A d i

theorem mem_palette : i ∈ palette c d A ↔ Flat c A ∧ Heavy c A d i := by
  classical
  simp [palette]

noncomputable def select (s : Finset (Fin 5)) :=
  if h : s.Nonempty then (s.min' h).val + 1 else 0

theorem select_ne (hf : Flat c A) (ha : A.card = 5*d+2) : select (palette c d A) ≠ 0 := by
  have h : (palette c d A).Nonempty := by
    obtain ⟨i, hi⟩ := heavy_exists hf ha
    exact ⟨i, mem_palette.mpr ⟨hf, hi⟩⟩
  simp [select, h]

theorem select_spec {s : Finset (Fin 5)} (hs : select s ≠ 0) :
    ∃ i ∈ s, select s = i.val + 1 := by
  unfold select at hs ⊢
  split
  · rename_i h
    exact ⟨_, min'_mem s h, rfl⟩
  · rename_i h
    simp [h] at hs

theorem select_flat (hs : select (palette c d A) ≠ 0) : Flat c A := by
  obtain ⟨i, hi, _⟩ := select_spec hs
  exact (mem_palette.mp hi).1

theorem same_label (ha : A.card = 5*d+2) (hb : B.card = 5*d+2)
    (hn : Near (5*d+2) A B)
    (sa : select (palette c d A) ≠ 0) (sb : select (palette c d B) ≠ 0) :
    select (palette c d A) = select (palette c d B) := by
  have hf := select_flat sa
  have hg := select_flat sb
  unfold Near at hn
  have hu := card_union_add_card_inter A B
  obtain ⟨X, hx, hcx⟩ := exists_subset_card_eq (show 5*d+1 ≤ (A ∩ B).card by omega)
  obtain ⟨p, hp⟩ := flag_exists X
  apply congrArg select
  ext i
  rw [mem_palette, mem_palette,
    heavy_iff hf (hx.trans inter_subset_left) (by omega) hp,
    heavy_iff hg (hx.trans inter_subset_right) (by omega) hp]
  simp [hf, hg]

theorem apart_label (hr : MulticolorRamsey.UpperBound 4 (2*d+1+1))
    (hc : ¬ FiniteUnions.HasMonoUnions 2 5 n c)
    (ha : A.card = 5*d+2) (hb : B.card = 5*d+2) (hi : (A ∩ B).card ≤ 1)
    (sa : select (palette c d A) ≠ 0) (sb : select (palette c d B) ≠ 0) :
    select (palette c d A) ≠ select (palette c d B) := by
  intro e
  obtain ⟨i, hm, ei⟩ := select_spec sa
  obtain ⟨j, hn, ej⟩ := select_spec sb
  have hij : j = i := Fin.ext (by omega)
  subst j
  have hsize : 5*d+1 ≤ (A \ B).card := by
    rw [card_sdiff, inter_comm B A]
    omega
  obtain ⟨X, hx, hcx⟩ := exists_subset_card_eq hsize
  obtain ⟨Y, hy, hcy⟩ := exists_subset_card_eq (show 5*d+1 ≤ B.card by omega)
  obtain ⟨p, hp⟩ := flag_exists X
  obtain ⟨q, hq⟩ := flag_exists Y
  have hd : Disjoint X Y :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hx h)).2 (hy h')
  have hl := (mem_palette.mp hm).2 X (hx.trans sdiff_subset) (by omega) p hp
  have hk := (mem_palette.mp hn).2 Y hy (by omega) q hq
  have := cap hr hc hd hp hq i
  omega

theorem of_four_colors (d : ℕ) (hr : MulticolorRamsey.UpperBound 4 (2*d+2)) :
    FiniteUnions.UpperBound 2 5 (10*d+4) := by
  intro c
  by_contra hc
  have hn : Fintype.card (Fin (10*d+4)) = 2*(5*d+2) := by
    rw [Fintype.card_fin]
    omega
  apply obstruction hn (fun A => select (palette c d A))
  · intro A ha
    have hb := layer_compl hn ha
    have hs : A.card + Aᶜ.card = 10*d+4 := by rw [ha.2, hb.2]; omega
    rcases flat_one hr hc disjoint_compl_right hs with h | h
    · exact Or.inl (select_ne h ha.2)
    · exact Or.inr (select_ne h hb.2)
  · intro A B ha hb h sa sb
    exact same_label ha.2 hb.2 h sa sb
  · intro A B ha hb h sa sb
    exact apart_label hr hc ha.2 hb.2 h sa sb

/-- The unconditional bound, using the existing Lean proof of R₄(3) ≤ 66. -/
theorem upper_5_324 : FiniteUnions.UpperBound 2 5 324 :=
  of_four_colors 32 MulticolorRamseyRecurrence.upper_4_66

/-- Specialization at 60, with the four-color Ramsey hypothesis explicit. -/
theorem of_upper_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    FiniteUnions.UpperBound 2 5 294 :=
  of_four_colors 29 h

end LeapsInBounds.Proofs.FiniteUnionsTwoChains
