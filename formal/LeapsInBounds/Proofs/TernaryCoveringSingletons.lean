module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# At least 7844 words are needed to cover the ternary eleven-cube

On a four-face Q let g be the number of codewords. Each of its low
three-dimensional slices has zero or one codeword. Project the words of
Q onto that slice, collapsing points already covered internally to a
single value, and write p for the number of distinct outputs.

* Score an empty slice by 16p − 54. The eight incident four-faces
  supply at least 27 outputs in total.
* Score a singleton slice by 12p − 43 + f, where f counts words in Q
  at distance four from the singleton. Here there are at least 28
  outputs in total, and the eight antipodes force at least eight
  distance-four words across those four-faces.

Both sums are nonnegative. So is the sum of the debits obtained by
grouping parallel four-faces into triples within five-faces. We prove
the local inequality score + 5 · debit ≤ 290g − 1040 by counting forced
agreements and losses of projection. A small table indexed by counts
of singleton directions is checked by kernel reduction. Summation
gives 290|C| ≥ 1040 · 3⁷ = 290 · 7843 + 10.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringSingletons

/-! ## Definitions

A low slice contains at most one word of the code. The map to a slice
identifies projected points already covered by its own codeword with
one distinguished value. The drop in cardinality is the local loss.
-/

section

abbrev I := Fin 11
abbrev A := Fin 3
abbrev W := I → A

/-- All words of the face agree outside its four free coordinates. -/
def Inside (F : Finset I) (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, i ∉ F → x i = y i

def slice (S : Finset W) (i : I) (a : A) : Finset W :=
  S.filter fun w => w i = a

def low (S : Finset W) (i : I) : Finset A :=
  univ.filter fun a => (slice S i a).card ≤ 1

def output (S : Finset W) (i : I) (a : A) (x : W) : Option W :=
  let p := Function.update x i a
  if ∃ u ∈ slice S i a, hammingDist p u ≤ 1 then none else some p

def loss (S : Finset W) (i : I) (a : A) : ℤ :=
  (S.card : ℤ) - (S.image (output S i a)).card

/-- Words whose four free symbols all differ from the designated word. -/
def far (S : Finset W) (x : W) : Finset W :=
  S.filter fun y => hammingDist y x = 4

def unitScore (S : Finset W) (i : I) (a : A) : ℤ :=
  if (slice S i a).card = 0 then 16 * ((S.image (output S i a)).card : ℤ) - 54 else
    12 * ((S.image (output S i a)).card : ℤ) - 43 +
    ∑ u ∈ slice S i a, ((far S u).card : ℤ)

def score (S : Finset W) (i : I) : ℤ :=
  ∑ a ∈ low S i, unitScore S i a

/-- Balancing term for a four-face as a layer in a five-face. -/
def debit (g : ℕ) : ℤ :=
  if g ≤ 3 then 27 * (g : ℤ) - 103 else 42 * (g : ℤ) - 154

@[simp] theorem mem_slice {x : W} {S : Finset W} {i : I} {a : A} :
    x ∈ slice S i a ↔ x ∈ S ∧ x i = a := mem_filter

@[simp] theorem mem_low {S : Finset W} {i : I} {a : A} :
    a ∈ low S i ↔ (slice S i a).card ≤ 1 := by simp [low]

theorem slice_sum (S : Finset W) (i : I) : ∑ a, (slice S i a).card = S.card := by
  simpa [slice] using sum_card_fiberwise_eq_card_filter S univ (fun w => w i)

theorem output_self {x : W} {S : Finset W} {i : I} {a : A}
    (hx : x ∈ S) (ha : x i = a) : output S i a x = none := by
  unfold output
  dsimp only
  rw [ite_eq_left]
  refine ⟨x, mem_slice.mpr ⟨hx, ha⟩, ?_⟩
  simp [← ha]

theorem loss_nonneg (S : Finset W) (i : I) (a : A) : 0 ≤ loss S i a := by
  have h : (S.image (output S i a)).card ≤ S.card := card_image_le
  unfold loss
  omega

theorem loss_on {T S : Finset W} {i : I} {a : A} {b : ℕ} (h : T ⊆ S)
    (hT : (T.image (output S i a)).card ≤ b) :
    (T.card : ℤ) - b ≤ loss S i a := by
  have tr := card_sdiff_add_card_eq_card h
  have c : (S.image (output S i a)).card ≤
      (T.image (output S i a)).card + (S \ T).card := by
    have hu : S = T ∪ (S \ T) := (union_sdiff_of_subset h).symm
    calc
      _ = ((T.image (output S i a)) ∪ ((S \ T).image (output S i a))).card :=
        congrArg card (by rw [← image_union, ← hu])
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  unfold loss
  omega

end

section

variable {S T : Finset W} {i j k l : I} {a : A}

/-- If the displayed data determine an output on T, there are no more
outputs than possible data values. -/
theorem account {β γ : Type} [DecidableEq β] [DecidableEq γ]
    {X : Finset W} {D : Finset β} {f : W → γ} (p : W → β)
    (hp : ∀ x ∈ X, p x ∈ D)
    (hf : ∀ x ∈ X, ∀ y ∈ X, p x = p y → f x = f y) :
    (X.image f).card ≤ D.card := by
  classical
  let rep (z : γ) : W := if h : z ∈ X.image f then (mem_image.mp h).choose else default
  have spec (z : γ) (hz : z ∈ X.image f) : rep z ∈ X ∧ f (rep z) = z := by
    simpa only [rep, dite_eq_left hz] using (mem_image.mp hz).choose_spec
  apply card_le_card_of_injOn (fun z => p (rep z))
  · exact fun z hz => hp _ (spec z hz).1
  · intro v hv w hw he
    exact (spec v hv).2.symm.trans ((hf _ (spec v hv).1 _ (spec w hw).1 he).trans (spec w hw).2)

theorem same_out (h : Inside {i, j, k, l} S) (hi : T ⊆ S)
    (x : W) (hx : x ∈ T) (y : W) (hy : y ∈ T)
    (hj : x j = y j) (hk : x k = y k) (hl : x l = y l) :
    output S i a x = output S i a y := by
  have e : Function.update x i a = Function.update y i a := by
    funext z
    by_cases he : z = i
    · simp [he]
    rw [Function.update_of_ne he, Function.update_of_ne he]
    by_cases h₁ : z = j
    · exact h₁.symm ▸ hj
    by_cases h₂ : z = k
    · exact h₂.symm ▸ hk
    by_cases h₃ : z = l
    · exact h₃.symm ▸ hl
    exact h _ (hi hx) _ (hi hy) z (by simp [he, h₁, h₂, h₃])
  simp only [output, e]

theorem low_cap (hg : 4 ≤ S.card) (i : I) : (low S i).card ≤ 2 := by
  have el : (low S i).card ≤ 3 := by simpa using (card_le_univ (low S i))
  by_contra! bad
  have h : low S i = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have he : S.card ≤ ∑ _ : A, 1 := by
    rw [← slice_sum S i]
    exact sum_le_sum fun u _ => mem_low.mp (by rw [h]; simp)
  simp at he
  omega

end

section

def missing (S : Finset W) (i : I) : Finset A :=
  univ.filter fun z => (slice S i z).card = 0

theorem missing_low (S : Finset W) (i : I) : missing S i ⊆ low S i := by
  intro z hz
  rw [mem_low, (mem_filter.mp hz).2]
  decide

theorem empty_le (S : Finset W) (i : I) : (missing S i).card ≤ (low S i).card :=
  card_le_card (missing_low S i)

theorem few_words (S : Finset W) (i : I) :
    6 ≤ S.card + (low S i).card + (missing S i).card := by
  have z : ∑ _ : A, 2 ≤ ∑ a : A, ((slice S i a).card +
      (if (slice S i a).card ≤ 1 then 1 else 0) +
      (if (slice S i a).card = 0 then 1 else 0)) := by
    apply sum_le_sum
    intro a _
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, slice_sum, ← sum_filter, ← sum_filter] at z
  simpa [low, missing] using z

theorem filter_missing (S : Finset W) (i : I) :
    (low S i).filter (fun z => (slice S i z).card = 0) = missing S i := by
  ext z
  rw [mem_filter, mem_low, missing, mem_filter]
  simp only [mem_univ, true_and]
  omega

def few (S : Finset W) (i : I) : Finset W := S.filter fun x => x i ∈ low S i

theorem few_card (S : Finset W) (i : I) :
    (few S i).card = (low S i).card - (missing S i).card := by
  have h : ∑ z ∈ low S i, ((slice S i z).card +
      (if (slice S i z).card = 0 then 1 else 0)) = ∑ _ ∈ low S i, 1 := by
    apply sum_congr rfl
    intro z hz
    have := mem_low.mp hz
    split <;> omega
  rw [sum_add_distrib, ← sum_filter, filter_missing] at h
  unfold slice at h
  rw [sum_card_fiberwise_eq_card_filter S (low S i) (fun w => w i)] at h
  simp only [sum_const, smul_eq_mul, mul_one] at h
  unfold few
  omega

def thin (F : Finset I) (S : Finset W) (x : W) : Finset I :=
  F.filter fun i => x i ∈ low S i

def major (F : Finset I) (S : Finset W) : Finset I :=
  F.filter fun i => (low S i).card = 2

def countLow (F : Finset I) (S : Finset W) : ℕ :=
  ∑ i ∈ F, (low S i).card

def singles (F : Finset I) (S : Finset W) : ℕ :=
  ∑ x ∈ S, (thin F S x).card

def drops (F : Finset I) (S : Finset W) : ℤ :=
  ∑ i ∈ F, ∑ a ∈ low S i, loss S i a

def group (F : Finset I) (S : Finset W) (b : ℕ) : Finset W :=
  S.filter fun x => (thin F S x).card = b

def core (F : Finset I) (S : Finset W) : Finset W := group F S 0

end

/-! ## Local penalties

At a singleton layer containing x, every other word at distance at
most two maps to the distinguished value. This pays for the repeated
agreements with x in the sum of the four layer sizes. -/

section

variable {S : Finset W} {F : Finset I} {x y : W} {i : I}

def near (S : Finset W) (x : W) : Finset W :=
  S.filter fun y => hammingDist y x ≤ 2

def partners (S : Finset W) (i : I) (x : W) : ℕ :=
  (slice S i (x i)).card - 1

def mass (F : Finset I) (S : Finset W) (x : W) : ℕ :=
  ∑ i ∈ F, partners S i x

def pressure (F : Finset I) (S : Finset W) : ℕ :=
  ∑ x ∈ S, (thin F S x).card * mass F S x

theorem self_slice (hx : x ∈ S) (i : I) :
    0 < (slice S i (x i)).card :=
  card_pos.mpr ⟨x,mem_slice.mpr ⟨hx,rfl⟩⟩

theorem dist_eq (h : Inside F S) (hx : x ∈ S) (hy : y ∈ S) :
    hammingDist y x + (F.filter fun i => y i = x i).card = F.card := by
  have e : hammingDist y x = (F.filter fun i => y i ≠ x i).card := by
    unfold hammingDist
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hi => ⟨by by_contra hd; exact hi (h y hy x hx i hd),hi⟩,And.right⟩
  rw [e,add_comm]
  exact card_filter_add_card_filter_not (s:=F) (fun i => y i = x i)

theorem near_loss (hx : x ∈ S) (hl : x i ∈ low S i) :
    ((near S x).card : ℤ) - 1 ≤ loss S i (x i) := by
  have sub : near S x ⊆ S := filter_subset _ _
  apply loss_on (b:=1) sub
  apply card_le_one_iff.mpr
  have zn (y : W) (hy : y ∈ near S x) : output S i (x i) y = none := by
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    by_cases he : y = x
    · subst y; exact output_self hx rfl
    have hi : y i ≠ x i := fun h => he (card_le_one_iff.mp (mem_low.mp hl)
      (mem_slice.mpr ⟨hy,h⟩) (mem_slice.mpr ⟨hx,rfl⟩))
    have h1 : hammingDist (Function.update y i (x i)) x ≤ 1 := by
      let B := univ.filter fun j => y j ≠ x j
      have hm : i ∈ B := mem_filter.mpr ⟨mem_univ _,hi⟩
      have hu : hammingDist (Function.update y i (x i)) x ≤ (B.erase i).card := by
        apply card_le_card
        intro j hj
        have hj' := (mem_filter.mp hj).2
        have hn : j ≠ i := by rintro rfl; simp at hj'
        rw [Function.update_of_ne hn] at hj'
        exact mem_erase.mpr ⟨hn, mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
      change B.card ≤ 2 at hd
      rw [card_erase_of_mem hm] at hu
      omega
    unfold output
    dsimp only
    rw [ite_eq_left]
    exact ⟨x,mem_slice.mpr ⟨hx,rfl⟩,h1⟩
  intro v w hv hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  exact (zn y hy).trans (zn z hz).symm

theorem mass_pairs (h : Inside F S) (hf : F.card = 4) (hx : x ∈ S) :
    mass F S x + 4 + (far S x).card ≤ S.card + 2 * (near S x).card + 1 := by
  have e : mass F S x + 4 = ∑ y ∈ S, (F.filter fun i => y i = x i).card := by
    have hc : 4 = ∑ _ ∈ F, 1 := by simp [hf]
    rw [mass, hc, ← sum_add_distrib]
    calc
      _ = ∑ i ∈ F, ∑ y ∈ S, if y i = x i then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact Nat.sub_add_cancel (self_slice hx i)
      _ = _ := by rw [sum_comm]; simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have ht : (∑ y ∈ S, ((F.filter fun i => y i = x i).card +
      (if hammingDist y x = 4 then 1 else 0))) ≤
      ∑ y ∈ S, (1 + (if hammingDist y x ≤ 2 then 2 else 0) +
        (if y = x then 1 else 0)) := by
    apply sum_le_sum
    intro y hy
    have he := dist_eq h hx hy
    by_cases hxy : y = x
    · subst y; simp [hf]
    have hd : hammingDist y x ≠ 0 := by simpa using hxy
    simp only [ite_eq_right hxy]
    split_ifs <;> omega
  rw [sum_add_distrib, ← e, ← sum_filter, sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter] at ht
  have he : (S.filter fun y => y = x) = {x} := by ext y; simp; grind
  simpa [far,near,he,mul_comm] using ht

end

section

variable {S : Finset W} {F : Finset I}

theorem by_word (S : Finset W) (F : Finset I) (w : W → ℕ) :
    (∑ i ∈ F, ∑ a ∈ low S i, ∑ x ∈ slice S i a, w x) =
      ∑ x ∈ S, (thin F S x).card * w x := by
  unfold slice
  have e (i : I) := sum_fiberwise_eq_sum_filter S (low S i) (fun w => w i) w
  simp only [e]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

theorem singles_count (S : Finset W) (F : Finset I) :
    (∑ i ∈ F, ∑ a ∈ low S i, (slice S i a).card) = singles F S := by
  simpa [singles] using by_word S F (fun _ => 1)

theorem singles_few (S : Finset W) (F : Finset I) :
    (∑ i ∈ F, (few S i).card) = singles F S := by
  rw [← singles_count]
  exact sum_congr rfl fun i _ => (sum_card_fiberwise_eq_card_filter S (low S i) (fun w => w i)).symm

theorem low_bound (h : Inside F S) (hf : F.card = 4)
    (i : I) (a : A) (ha : a ∈ low S i) :
    unitScore S i a + 10 * loss S i a + (↑(∑ x ∈ slice S i a, mass F S x) : ℤ) ≤
      16 * S.card - 54 - (3 * S.card - 10) * (slice S i a).card := by
  have hx := loss_nonneg S i a
  rw [unitScore]
  by_cases he : (slice S i a).card = 0
  · rw [ite_eq_left he, card_eq_zero.mp he]
    simp only [sum_empty, card_empty]
    unfold loss at *
    omega
  rw [ite_eq_right he]
  obtain ⟨x,hx'⟩ := card_eq_one.mp (show (slice S i a).card = 1 by
    have := mem_low.mp ha; omega)
  obtain ⟨hm,hi⟩ := mem_slice.mp (show x ∈ slice S i a by simp [hx'])
  rw [hx',sum_singleton,sum_singleton,card_singleton,Nat.cast_one,mul_one]
  have hm' := mass_pairs h hf hm
  have hl := near_loss hm (show x i ∈ low S i by rwa [hi])
  rw [hi] at hl
  unfold loss at *
  omega

theorem low_total (h : Inside F S) (hf : F.card = 4) :
    (∑ i ∈ F, score S i) + 10 * drops F S + pressure F S ≤
      (countLow F S : ℤ) * (16 * S.card - 54) -
      (3 * S.card - 10) * singles F S := by
  have ht := sum_le_sum (s:=F) fun i _ =>
    sum_le_sum (s:=low S i) fun a ha => low_bound h hf i a ha
  generalize 16 * (S.card : ℤ) - 54 = z at ht ⊢
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_sub_distrib] at ht
  rw [by_word, singles_count] at ht
  simp only [sum_const, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum] at ht
  exact ht

theorem drops_nn (S : Finset W) (F : Finset I) : 0 ≤ drops F S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => loss_nonneg _ _ _

theorem drops_ge (S : Finset W) {F : Finset I} {i : I} (hi : i ∈ F)
    {a : A} (ha : a ∈ low S i) :
    loss S i a ≤ drops F S :=
  calc
    _ ≤ ∑ z ∈ low S i, loss S i z := single_le_sum (fun z _ => loss_nonneg S i z) ha
    _ ≤ ∑ j ∈ F, ∑ z ∈ low S j, loss S j z := single_le_sum
      (f:=fun j => ∑ z ∈ low S j, loss S j z)
      (fun j _ => sum_nonneg fun z _ => loss_nonneg S j z) hi

/-- A word with another word at distance at most two loses at least
one projection in every direction where it occurs alone. -/
theorem charge_drops {q : W → ℕ} (hsmall : ∀ x ∈ S, q x ≤ 1)
    (hnear : ∀ x ∈ S, q x = 1 → 2 ≤ (near S x).card) (F : Finset I) :
    (↑(∑ x ∈ S, (thin F S x).card * q x) : ℤ) ≤ drops F S := by
  rw [← by_word, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro a ha
  have hl := loss_nonneg S i a
  by_cases he : (slice S i a).card = 0
  · simpa [card_eq_zero.mp he] using hl
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (slice S i a).card = 1 by
    have := mem_low.mp ha; omega)
  obtain ⟨hm,hi⟩ := mem_slice.mp (show x ∈ slice S i a by simp [hx])
  rw [hx,sum_singleton]
  have hq := hsmall x hm
  by_cases h1 : q x = 1
  · have := hnear x hm h1
    have hb := near_loss hm (show x i ∈ low S i by rwa [hi])
    rw [hi] at hb
    omega
  omega

end

/-! ## Heavy symbols and forced agreements

An axis is called major when two of its three layers are low. Its
remaining layer contains at least g − 2 of the g words. -/

section

variable {S : Finset W} {F : Finset I} {i : I} {x y : W}

def heavy (S : Finset W) (i : I) := univ \ low S i

theorem heavy_card (S : Finset W) (i : I) :
    (heavy S i).card = 3 - (low S i).card := by
  rw [heavy,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem only_heavy (h : (low S i).card = 2)
    (hx : x i ∉ low S i) (hy : y i ∉ low S i) : x i = y i := by
  have hc := heavy_card S i
  exact card_le_one_iff.mp (show (heavy S i).card ≤ 1 by omega)
    (mem_sdiff.mpr ⟨mem_univ _,hx⟩) (mem_sdiff.mpr ⟨mem_univ _,hy⟩)

theorem major_bound (h : (low S i).card = 2) (hx : x i ∉ low S i) :
    S.card ≤ (slice S i (x i)).card + (few S i).card := by
  have hs : S ⊆ slice S i (x i) ∪ few S i := by
    intro y hy
    by_cases hm : y i ∈ low S i
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy,hm⟩))
    exact mem_union.mpr (.inl (mem_slice.mpr ⟨hy,only_heavy h hm hx⟩))
  exact (card_le_card hs).trans (card_union_le _ _)

def minMass (g m b : ℕ) := 4 - b + (g - 4) * (m - b)

theorem mass_min (hf : F.card = 4) (S : Finset W) (x : W) :
    minMass S.card (major F S).card (thin F S x).card ≤ mass F S x := by
  let U := F \ thin F S x
  let V := major F S \ thin F S x
  have hu : U.card = 4 - (thin F S x).card := by
    rw [show U = F \ thin F S x from rfl, card_sdiff_of_subset
      (show thin F S x ⊆ F from filter_subset _ _),hf]
  have hv : (major F S).card - (thin F S x).card ≤ V.card := le_card_sdiff _ _
  have ub : U ⊆ F := sdiff_subset
  have vb : V ⊆ F := fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).1
  have h : (∑ i ∈ F, ((if i ∈ U then 1 else 0) +
      (if i ∈ V then S.card - 4 else 0))) ≤ mass F S x := by
    apply sum_le_sum
    intro i hi
    by_cases he : i ∈ U
    · have hl : x i ∉ low S i := fun hm =>
        (mem_sdiff.mp he).2 (mem_filter.mpr ⟨hi,hm⟩)
      have hs : 1 < (slice S i (x i)).card := Nat.lt_of_not_ge (mt mem_low.mpr hl)
      rw [ite_eq_left he]
      unfold partners
      split
      · rename_i hV
        have he' := (mem_filter.mp (mem_sdiff.mp hV).1).2
        have h1 := major_bound he' hl
        rw [few_card,he'] at h1
        omega
      omega
    have hm : i ∉ V := fun hV => he (mem_sdiff.mpr ⟨hi,(mem_sdiff.mp hV).2⟩)
    simp [he,hm]
  have hU : F.filter (fun i => i ∈ U) = U := filter_mem_eq_inter.trans (inter_eq_right.mpr ub)
  have hV : F.filter (fun i => i ∈ V) = V := filter_mem_eq_inter.trans (inter_eq_right.mpr vb)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter,hU,hV,sum_const,sum_const,
    smul_eq_mul, smul_eq_mul, mul_one,hu,mul_comm V.card] at h
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _).trans h

theorem common (h : Inside F S) (hf : F.card = 4) (hx : x ∈ S) (hy : y ∈ S)
    (ht : (thin F S x).card + (thin F S y).card + 2 ≤ (major F S).card) :
    hammingDist y x ≤ 2 := by
  have h1 : major F S ⊆ (thin F S x ∪ thin F S y) ∪ (F.filter fun i => y i = x i) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    by_cases hi' : i ∈ thin F S x ∪ thin F S y
    · exact mem_union_left _ hi'
    simp only [mem_union,not_or,thin,mem_filter,hi,true_and] at hi'
    exact mem_union_right _ (mem_filter.mpr ⟨hi,only_heavy he hi'.2 hi'.1⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_union_le (thin F S x) (thin F S y)
  have h4 := dist_eq h hx hy
  omega

theorem mass_near (h : Inside F S) (hf : F.card = 4) (hx : x ∈ S)
    (h1 : S.card ≤ minMass S.card (major F S).card (thin F S x).card) :
    2 ≤ (near S x).card := by
  have := mass_min hf S x
  have := mass_pairs h hf hx
  omega

end

/-! ## Counting the core

A core word lies in a heavy layer in all four directions. Projecting
these words onto three axes may force a loss even in an empty layer.
-/

section

variable {S : Finset W} {F : Finset I} {x : W} {i j k l : I}

theorem core_heavy (hx : x ∈ core F S) (hi : i ∈ F) :
    x i ∈ heavy S i := by
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  intro hl
  have he := card_eq_zero.mp (mem_filter.mp hx).2
  have : i ∈ thin F S x := mem_filter.mpr ⟨hi,hl⟩
  simp [he] at this

theorem core_size (h : Inside {i,j,k,l} S) :
    (core {i,j,k,l} S).card ≤ (3 - (low S i).card) * (3 - (low S j).card) *
      (3 - (low S k).card) * (3 - (low S l).card) := by
  rw [← heavy_card,← heavy_card,← heavy_card,← heavy_card,← card_product,
      ← card_product,← card_product]
  apply card_le_card_of_injOn (fun x : W => (((x i,x j),x k),x l))
  · intro x hx
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨core_heavy hx (by simp),core_heavy hx (by simp)⟩,
      core_heavy hx (by simp)⟩,core_heavy hx (by simp)⟩
  · intro x hx y hy he
    simp only [Prod.mk.injEq] at he
    funext z
    by_cases hm : z ∈ ({i,j,k,l} : Finset I)
    · simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl
      · exact he.1.1.1
      · exact he.1.1.2
      · exact he.1.2
      · exact he.2
    exact h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z hm

theorem core_drop (h : Inside {i,j,k,l} S) (hi : 0 < (low S i).card) :
    (core {i,j,k,l} S).card ≤ (drops {i,j,k,l} S).toNat +
      (3 - (low S j).card) * (3 - (low S k).card) * (3 - (low S l).card) := by
  obtain ⟨a,ha⟩ := card_pos.mp hi
  have hs : core {i,j,k,l} S ⊆ S := filter_subset _ _
  have hb : ((core {i,j,k,l} S).image (output S i a)).card ≤
      ((heavy S j ×ˢ heavy S k) ×ˢ heavy S l).card := by
    apply account (fun x => ((x j,x k),x l))
    · intro x hx
      exact mem_product.mpr ⟨mem_product.mpr
        ⟨core_heavy hx (by simp),core_heavy hx (by simp)⟩,core_heavy hx (by simp)⟩
    · intro x hx y hy he
      simp only [Prod.mk.injEq] at he
      exact same_out h hs _ hx _ hy he.1.1 he.1.2 he.2
  rw [card_product, card_product,heavy_card,heavy_card,heavy_card] at hb
  have ht := (loss_on hs hb).trans
    (drops_ge S (show i ∈ ({i,j,k,l} : Finset I) by simp) ha)
  omega

theorem singles_size (S : Finset W) (hf : F.card = 4) :
    singles F S ≤ countLow F S ∧ 24 + singles F S ≤ 4 * S.card + 2 * countLow F S := by
  have h1 (i : I) : (few S i).card ≤ (low S i).card := by rw [few_card];omega
  have h2 (i : I) : 6 + (few S i).card ≤ S.card + 2 * (low S i).card := by
    have := few_words S i
    have := empty_le S i
    rw [few_card]
    omega
  have hh := sum_le_sum (s:=F) (fun i _ => h2 i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    hf,← mul_sum] at hh
  rw [← singles_few,countLow]
  exact ⟨sum_le_sum fun i _ => h1 i,hh⟩

end

section

def possible (g L m n r : ℕ) : Prop :=
  (g ≤ 3 ∧ L + m = 12 ∧ n ≤ 1 ∧ (m < 4 → n = 0)) ∨
  (4 ≤ g ∧ ((L = 6 ∧ m = 2 ∧ n ≤ 4 ∧ n ≤ r + 2) ∨
    (L = 6 ∧ m = 3 ∧ n ≤ 3 ∧ 6 ≤ g) ∨
    (L = 7 ∧ m = 3 ∧ n ≤ 2 ∧ n ≤ r + 1) ∨
    (L = 8 ∧ m = 4 ∧ n ≤ 1)))

instance (g L m n r : ℕ) : Decidable (possible g L m n r) := by
  unfold possible; infer_instance

def tag (a : ℕ) := if a = 2 then 1 else 0

def room (a b c : ℕ) := (3 - a) * (3 - b) * (3 - c)

def cut (a b c d : ℕ) := if 0 < a then room b c d else 81

def limited (a b c d : ℕ) :=
  min (min (cut a b c d) (cut b a c d)) (min (cut c a b d) (cut d a b c))

def dataCheck (a b c d : ℕ) : Prop :=
  let L := a + b + c + d
  let m := tag a + tag b + tag c + tag d
  let n := room a b c * (3 - d)
  let t := limited a b c d
  let z := min (min a b) (min c d)
  let w := max (max a b) (max c d)
  (2 ≤ z → L + m = 12 ∧ n ≤ 1 ∧ (m < 4 → n = 0)) ∧
  (w ≤ 2 → 6 ≤ L → (L = 6 ∧ m = 2 ∧ n ≤ 4 ∧ t ≤ 2) ∨
    (L = 6 ∧ m = 3 ∧ n ≤ 3 ∧ z = 0) ∨
    (L = 7 ∧ m = 3 ∧ n ≤ 2 ∧ t ≤ 1) ∨
    (L = 8 ∧ m = 4 ∧ n ≤ 1))

set_option synthInstance.maxSize 1024 in
instance (a b c d : ℕ) : Decidable (dataCheck a b c d) := by
  dsimp only [dataCheck]; infer_instance

set_option maxHeartbeats 1200000 in
theorem boxes : ((List.range 4).all fun a => (List.range 4).all fun b =>
    (List.range 4).all fun c => (List.range 4).all fun d =>
    decide (dataCheck a b c d)) = true := by
  decide +kernel

theorem boxes_apply (a b c d g n r : ℕ)
    (hf : ∀ x ∈ [a,b,c,d], x ≤ 3 ∧ 6 ≤ g + 2*x ∧ (4 ≤ g → x ≤ 2))
    (hs : 6 ≤ a + b + c + d)
    (hn : n ≤ room a b c * (3 - d))
    (hr : n ≤ r + limited a b c d) :
    possible g (a+b+c+d) (tag a + tag b + tag c + tag d) n r := by
  have ha := hf a (by simp)
  have hb := hf b (by simp)
  have hc := hf c (by simp)
  have hd := hf d (by simp)
  have e := boxes
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at e
  have H := e a (by omega) b (by omega) c (by omega) d (by omega)
  unfold dataCheck at H
  dsimp only at H
  by_cases h : g ≤ 3
  · have hh := H.1 (by omega)
    exact Or.inl ⟨h,hh.1,hn.trans hh.2.1, fun hm => Nat.eq_zero_of_le_zero
      (hn.trans (hh.2.2 hm).le)⟩
  refine Or.inr ⟨by omega,?_⟩
  have hw := H.2 (by omega) hs
  rcases hw with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3⟩
  · exact Or.inl ⟨h1,h2,hn.trans h3,Nat.le_trans hr (Nat.add_le_add_left h4 _)⟩
  · exact Or.inr (Or.inl ⟨h1,h2,hn.trans h3,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1,h2,hn.trans h3,Nat.le_trans hr (Nat.add_le_add_left h4 _)⟩))
  exact Or.inr (Or.inr (Or.inr ⟨h1,h2,hn.trans h3⟩))

end

section

variable {S : Finset W} {F : Finset I} {i j k l : I}

theorem one_cut (h : Inside F S) (hf : F = {i,j,k,l}) :
    (core F S).card ≤ (drops F S).toNat +
      cut (low S i).card (low S j).card (low S k).card (low S l).card := by
  subst F
  unfold cut
  split
  · exact core_drop h (by assumption)
  suffices (core {i,j,k,l} S).card ≤ 81 by omega
  exact (core_size h).trans (show _ ≤ 3 * 3 * 3 * 3 from
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      (Nat.sub_le _ _)) (Nat.sub_le _ _))

theorem major_count (F : Finset I) (S : Finset W) :
    (major F S).card = ∑ i ∈ F, tag (low S i).card := by
  simp only [tag, ← sum_filter, major, sum_const, smul_eq_mul, mul_one]

theorem four_boxes (h : Inside F S) (hf : F.card = 4) (hl : 6 ≤ countLow F S) :
    possible S.card (countLow F S) (major F S).card (core F S).card (drops F S).toNat := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨j,k,l,hjk,hjl,hkl,h₁⟩ := card_eq_three.mp
    (show (F.erase i).card = 3 by rw [card_erase_of_mem hi, hf])
  have h₂ : F = {i,j,k,l} := by rw [← h₁,insert_erase hi]
  have h₃ : i ∉ ({j,k,l} : Finset I) := by rw [← h₁]; simp
  have h₄ : j ∉ ({k,l} : Finset I) := by simp [hjk,hjl]
  have h5 (q : I → ℕ) : (∑ t ∈ F, q t) = q i + q j + q k + q l := by
    rw [h₂,sum_insert h₃,sum_insert h₄,sum_pair hkl, ← add_assoc, ← add_assoc]
  have hl' (t : I) : (low S t).card ≤ 3 ∧ 6 ≤ S.card + 2*(low S t).card ∧
      (4 ≤ S.card → (low S t).card ≤ 2) := by
    have hb := empty_le S t
    have hw := few_words S t
    exact ⟨by simpa using (card_le_univ (low S t)),by omega,fun hg => low_cap hg t⟩
  rw [major_count,countLow,h5,h5]
  apply boxes_apply
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> apply hl'
  · rwa [countLow,h5] at hl
  · rw [h₂] at h ⊢
    exact core_size h
  · have ax (a b c : ℕ) : a + min b c = min (a+b) (a+c) := by omega
    rw [limited, ax, ax, ax]
    refine le_min (le_min (one_cut h h₂) (one_cut h ?_))
      (le_min (one_cut h ?_) (one_cut h ?_))
    all_goals rw [h₂]; ext x; simp only [mem_insert,mem_singleton]; tauto

end

section

variable {S : Finset W} {F : Finset I}

/-- Counts classified by how many singleton layers contain a word. -/
theorem counts (hf : F.card = 4) (w : ℕ → ℕ) (S : Finset W) :
    (∑ x ∈ S, w (thin F S x).card) =
      (core F S).card * w 0 + (group F S 1).card * w 1 +
      (group F S 2).card * w 2 + (group F S 3).card * w 3 + (group F S 4).card * w 4 := by
  let B := ({0,1,2,3,4} : Finset ℕ)
  have he : S.filter (fun x => (thin F S x).card ∈ B) = S := by
    apply filter_true_of_mem
    intro x _
    have hs : (thin F S x).card ≤ F.card := card_le_card (filter_subset _ _)
    simp only [B,mem_insert,mem_singleton]
    omega
  have ht := sum_fiberwise_eq_sum_filter S B (fun x => (thin F S x).card)
    (fun x => w (thin F S x).card)
  rw [he] at ht
  have hb : ∀ b, (∑ x ∈ group F S b, w (thin F S x).card) = (group F S b).card * w b := by
    intro b
    calc
      _ = ∑ _ ∈ group F S b, w b := sum_congr rfl fun _ hx => congrArg w (mem_filter.mp hx).2
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [← ht]
  change (∑ b ∈ B, ∑ x ∈ group F S b, w (thin F S x).card) = _
  simp only [hb]
  rw [show B = {0,1,2,3,4} from rfl, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_pair (by decide), ← add_assoc, ← add_assoc, ← add_assoc]
  rfl

def forced (g m n i b : ℕ) : ℕ :=
  if 0 < b ∧ (g ≤ minMass g m b ∨ (0 < n ∧ b + 2 ≤ m) ∨
      (b = 1 ∧ 2 ≤ i ∧ m = 4)) then 1 else 0

theorem forced_near (h : Inside F S) (hf : F.card = 4) {x : W} (hx : x ∈ S)
    (hq : forced S.card (major F S).card (core F S).card (group F S 1).card
      (thin F S x).card = 1) :
    2 ≤ (near S x).card := by
  unfold forced at hq
  split at hq
  · rename_i he
    have two (y : W) (hy : y ∈ S) (hd : x ≠ y)
        (ht : (thin F S x).card + (thin F S y).card + 2 ≤ (major F S).card) :
        2 ≤ (near S x).card := by
      have h1 : x ∈ near S x := mem_filter.mpr ⟨hx, by simp⟩
      have h2 : y ∈ near S x := mem_filter.mpr ⟨hy, common h hf hx hy ht⟩
      by_contra! hc
      exact hd (card_le_one_iff.mp (by omega : (near S x).card ≤ 1) h1 h2)
    obtain ⟨hb,h1|⟨hn,hl⟩|⟨hb1,hi,hm⟩⟩ := he
    · exact mass_near h hf hx h1
    · obtain ⟨y,hy⟩ := card_pos.mp hn
      obtain ⟨hy,h0⟩ := mem_filter.mp hy
      exact two y hy (fun e => by subst y; omega) (by omega)
    have hw : x ∈ group F S 1 := mem_filter.mpr ⟨hx,hb1⟩
    have hx' := card_erase_of_mem hw
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < ((group F S 1).erase x).card)
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    obtain ⟨hy,hy1⟩ := mem_filter.mp hy
    exact two y hy (Ne.symm hyx) (by omega)
  omega

def forcedDrops (g m n i j : ℕ) :=
  i * forced g m n i 1 + j * (2 * forced g m n i 2)

theorem force_bound (h : Inside F S) (hf : F.card = 4) :
    forcedDrops S.card (major F S).card (core F S).card
      (group F S 1).card (group F S 2).card ≤ (drops F S).toNat := by
  let w := forced S.card (major F S).card (core F S).card (group F S 1).card
  have hq : ∀ x ∈ S, w (thin F S x).card ≤ 1 :=
    fun _ _ => by unfold w forced; split <;> omega
  have sub := charge_drops (q:=fun x => w (thin F S x).card) hq
    (fun _ hx => forced_near h hf hx) F
  have hh := counts hf (fun b => b * w b) S
  rw [hh] at sub
  simp only [zero_mul, mul_zero,zero_add,one_mul] at sub
  unfold forcedDrops
  dsimp only [w] at sub
  omega

end

/-! ## One strict contribution

If four words have no core and every axis is major, an empty layer
forces some word in a layer of size at least three. That word has a
singleton direction, so the strict contribution survives summation. -/

section

variable {S : Finset W} {F : Finset I}

theorem strict_mass (hf : F.card = 4) (hg : S.card = 4) (hm : (major F S).card = 4)
    (he : singles F S < countLow F S) :
    ∃ x ∈ S, minMass S.card (major F S).card (thin F S x).card < mass F S x := by
  have ha : major F S = F := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hex : ∃ i ∈ F, (few S i).card < (low S i).card := by
    by_contra! bad
    rw [← singles_few,countLow] at he
    exact (not_le.mpr he) (sum_le_sum bad)
  obtain ⟨i,hi,hs⟩ := hex
  have h2 := (mem_filter.mp (show i ∈ major F S by rwa [ha])).2
  have hx : ∃ x ∈ S, x i ∉ low S i := by
    by_contra! bad
    have hall : few S i = S := filter_true_of_mem bad
    rw [hall] at hs
    omega
  obtain ⟨x,hx,hl⟩ := hx
  refine ⟨x,hx,?_⟩
  have hp := major_bound h2 hl
  have hb : (∑ j ∈ F, if x j ∈ low S j then 0 else 1) < mass F S x := by
    apply sum_lt_sum
    · intro j _
      have hh : x j ∉ low S j → 1 < (slice S j (x j)).card :=
        fun hn => Nat.lt_of_not_ge (mt mem_low.mpr hn)
      unfold partners
      split
      · omega
      rename_i hn
      exact Nat.le_sub_of_add_le (hh hn)
    exact ⟨i,hi,by rw [ite_eq_right hl]; unfold partners; omega⟩
  have ht : (∑ j ∈ F, if x j ∈ low S j then 0 else 1) + (thin F S x).card = 4 := by
    have h : (thin F S x).card = ∑ j ∈ F, if x j ∈ low S j then 1 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one];rfl
    rw [h,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ F, 1 := sum_congr rfl fun _ _ => by split <;> decide
      _ = _ := by simp [hf]
  simp only [minMass,hg,Nat.sub_self,zero_mul,add_zero]
  omega

def demandMass (g m i j k : ℕ) :=
  i * minMass g m 1 + j * (2 * minMass g m 2) + k * (3 * minMass g m 3)

def extra (g L m n B : ℕ) :=
  if g = 4 ∧ m = 4 ∧ n = 0 ∧ B < L then 1 else 0

theorem pressure_bound (hf : F.card = 4) (S : Finset W) :
    demandMass S.card (major F S).card (group F S 1).card (group F S 2).card
      (group F S 3).card +
    extra S.card (countLow F S) (major F S).card (core F S).card (singles F S) ≤
    pressure F S := by
  let p (x : W) := (thin F S x).card * minMass S.card (major F S).card (thin F S x).card
  have hh (x : W) (_ : x ∈ S) :
      p x ≤ (thin F S x).card * mass F S x := Nat.mul_le_mul_left _ (mass_min hf S x)
  have hp : (∑ x ∈ S, p x) + extra S.card (countLow F S) (major F S).card
      (core F S).card (singles F S) ≤ pressure F S := by
    unfold extra
    split
    · rename_i he
      obtain ⟨hg,hm,hn,hb⟩ := he
      obtain ⟨x,hx,ht⟩ := strict_mass hf hg hm hb
      have hw : 0 < (thin F S x).card := by
        by_contra! hh'
        have : x ∈ core F S := mem_filter.mpr ⟨hx,by omega⟩
        simp [card_eq_zero.mp hn] at this
      exact sum_lt_sum hh ⟨x,hx,Nat.mul_lt_mul_of_pos_left ht hw⟩
    rw [add_zero]
    exact sum_le_sum hh
  have ht := counts hf (fun b => b * minMass S.card (major F S).card b) S
  unfold p at hp
  rw [ht] at hp
  simp only [zero_mul,mul_zero,zero_add,one_mul] at hp
  unfold demandMass
  omega

end

/-! ## Small integer table

The tuple (n,i,j,k,l) counts words with zero to four singleton axes.
The weights of the last four entries add to B, which cannot exceed L.
Only 904 rows are generated. All comparisons reduce in the kernel.
-/

section

def required (L m n : ℕ) : ℕ :=
  if L = 6 ∧ m = 2 then n - 2 else if L = 7 ∧ m = 3 then n - 1 else 0

def rowBound (g L B r p : ℕ) : Prop :=
  (L : ℤ) * (16 * g - 54) - (3 * g - 10) * B - 10 * r - p +
    5 * debit g ≤ 290 * g - 1040

instance (g L B r p : ℕ) : Decidable (rowBound g L B r p) := by
  unfold rowBound; infer_instance

def entry (L m n i j k l : ℕ) : Prop :=
  let g := n + i + j + k + l
  let B := i + 2*j + 3*k + 4*l
  let r := max (required L m n) (forcedDrops g m n i j)
  let p := demandMass g m i j k + extra g L m n B
  possible g L m n r → 24 + B ≤ 4*g + 2*L → rowBound g L B r p

instance (L m n i j k l : ℕ) : Decidable (entry L m n i j k l) := by
  dsimp only [entry]; infer_instance

def patterns : List (ℕ × ℕ × ℕ) :=
  [(6,2,4),(6,3,3),(7,3,2),(8,4,1),(9,3,0),(10,2,0),(11,1,0),(12,0,0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked :
    (patterns.all fun v =>
      (List.range (v.2.2 + 1)).all fun n =>
      (List.range (v.1 / 4 + 1)).all fun l =>
      (List.range ((v.1 - 4*l) / 3 + 1)).all fun k =>
      (List.range ((v.1 - 4*l - 3*k) / 2 + 1)).all fun j =>
      (List.range (v.1 - 4*l - 3*k - 2*j + 1)).all fun i =>
        decide (entry v.1 v.2.1 n i j k l)) = true := by
  decide +kernel

theorem pattern_mem {g L m n r : ℕ} (hp : possible g L m n r) (hm : m ≤ 4) :
    ∃ t, (L,m,t) ∈ patterns ∧ n ≤ t := by
  rcases hp with ⟨_,he,hn,h0⟩|⟨_,ha⟩
  · have hh : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · have : L = 12 := by omega
      exact ⟨0,by rw [this]; decide, (h0 (by decide)).le⟩
    · have : L = 11 := by omega
      exact ⟨0,by rw [this]; decide, (h0 (by decide)).le⟩
    · have : L = 10 := by omega
      exact ⟨0,by rw [this]; decide, (h0 (by decide)).le⟩
    · have : L = 9 := by omega
      exact ⟨0,by rw [this]; decide, (h0 (by decide)).le⟩
    have : L = 8 := by omega
    exact ⟨1,by rw [this]; decide, hn⟩
  rcases ha with ⟨rfl,rfl,h,_⟩|⟨rfl,rfl,h,_⟩|⟨rfl,rfl,h,_⟩|⟨rfl,rfl,h⟩
  · exact ⟨4,by decide,h⟩
  · exact ⟨3,by decide,h⟩
  · exact ⟨2,by decide,h⟩
  exact ⟨1,by decide,h⟩

theorem required_ok {g L m n r : ℕ} (hp : possible g L m n r) (hm : m ≤ 4) (q : ℕ) :
    required L m n ≤ r ∧ possible g L m n (max (required L m n) q) := by
  rcases hp with he|⟨hg,ha⟩
  · refine ⟨?_,Or.inl he⟩
    have := he.2.1
    unfold required
    split_ifs <;> omega
  rcases ha with ⟨rfl,rfl,h,h'⟩|⟨rfl,rfl,h,h'⟩|⟨rfl,rfl,h,h'⟩|⟨rfl,rfl,h⟩
  · have h1 : required 6 2 n = n - 2 := rfl
    exact ⟨by omega, Or.inr ⟨hg,Or.inl ⟨rfl,rfl,h,by omega⟩⟩⟩
  · exact ⟨Nat.zero_le r, Or.inr ⟨hg,Or.inr (Or.inl ⟨rfl,rfl,h,h'⟩)⟩⟩
  · have h1 : required 7 3 n = n - 1 := rfl
    exact ⟨by omega, Or.inr ⟨hg,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,h,by omega⟩))⟩⟩
  exact ⟨Nat.zero_le r,Or.inr ⟨hg,Or.inr (Or.inr (Or.inr ⟨rfl,rfl,h⟩))⟩⟩

theorem selected {g L m n i j k l B r p : ℕ}
    (hp : possible g L m n r) (hm : m ≤ 4)
    (hs : B ≤ L) (hf : 24 + B ≤ 4*g + 2*L)
    (hg : g = n + i + j + k + l) (hb : B = i + 2*j + 3*k + 4*l)
    (hq : forcedDrops g m n i j ≤ r)
    (ht : demandMass g m i j k + extra g L m n B ≤ p) :
    rowBound g L B r p := by
  obtain ⟨t,hv,hn⟩ := pattern_mem hp hm
  have h := checked
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have h' := h (L,m,t) hv n (by change n < t+1;omega)
  dsimp only at h'
  have hc := h' l (by omega) k (by omega) j (by omega) i (by omega)
  dsimp only [entry] at hc
  rw [← hg, ← hb] at hc
  have he := required_ok hp hm (forcedDrops g m n i j)
  have hh := hc he.2 hf
  unfold rowBound at hh ⊢
  omega

end

section

theorem face_bound (F : Finset I) (S : Finset W) (hf : F.card = 4) (h : Inside F S) :
    (∑ i ∈ F, score S i) + 5 * debit S.card ≤ 290 * S.card - 1040 := by
  have hb := low_total h hf
  have hr := drops_nn S F
  by_cases hL : 6 ≤ countLow F S
  · have hn := counts hf (fun _ => 1) S
    simp only [sum_const, smul_eq_mul, mul_one] at hn
    have ht := counts hf (fun b => b) S
    change singles F S = _ at ht
    simp only [mul_zero,zero_add,mul_one] at ht
    rw [mul_comm _ 2, mul_comm _ 3, mul_comm _ 4] at ht
    have hm : (major F S).card ≤ 4 := (card_le_card (filter_subset _ _)).trans hf.le
    obtain ⟨hs,he⟩ := singles_size S hf
    have hu := selected (four_boxes h hf hL) hm hs he hn ht
      (force_bound h hf) (pressure_bound hf S)
    unfold rowBound at hu
    rw [Int.toNat_of_nonneg hr] at hu
    omega
  have hg : 4 ≤ S.card := by
    by_contra! bad
    have ha : (∑ _ ∈ F, 2) ≤ countLow F S := by
      apply sum_le_sum
      intro i _
      have := few_words S i
      have := empty_le S i
      omega
    rw [sum_const, hf, smul_eq_mul] at ha
    omega
  have ht : (countLow F S : ℤ) * (16 * S.card - 54) ≤ 5 * (16 * (S.card : ℤ) - 54) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have he : 0 ≤ (3 * (S.card : ℤ) - 10) * singles F S :=
    mul_nonneg (by omega) (by omega)
  rw [debit,ite_eq_right (by omega : ¬ S.card ≤ 3)]
  omega

end

/-! ## Counting incident faces

A face is represented by its set of free coordinates and any word on it.
The representation has constant multiplicity for each dimension.
-/

section

def tile (F : Finset I) (x : W) : Finset W :=
  univ.filter fun y => ∀ j, j ∉ F → y j = x j

theorem mem_tile {F : Finset I} {x y : W} :
    y ∈ tile F x ↔ ∀ j, j ∉ F → y j = x j := by
  simp [tile]

theorem tile_card (F : Finset I) (x : W) : (tile F x).card = 3 ^ F.card := by
  let f : (↥F → A) → W := fun v j => if h : j ∈ F then v ⟨j, h⟩ else x j
  have hinj : Function.Injective f := by
    intro v w h
    funext j
    simpa [f, j.property] using congrFun h j.val
  have h : tile F x = univ.image f := by
    ext y
    rw [mem_tile, mem_image]
    constructor
    · intro hy
      refine ⟨fun j => y j.val, mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ F
      · simp [f, hj]
      · simp [f, hj, hy j hj]
    · rintro ⟨v, _, rfl⟩ j hj
      simp [f, hj]
  rw [h, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_coe]
  simp [A]

def sectionCode (C : Finset W) (F : Finset I) (x : W) : Finset W :=
  C.filter fun c => c ∈ tile F x

theorem mem_section {C : Finset W} {F : Finset I} {x c : W} :
    c ∈ sectionCode C F x ↔ c ∈ C ∧ ∀ j, j ∉ F → c j = x j := by
  rw [sectionCode, mem_filter, mem_tile]

theorem section_inside (C : Finset W) (F : Finset I) (x : W) :
    Inside F (sectionCode C F x) := by
  intro c hc d hd j hj
  exact ((mem_section.mp hc).2 j hj).trans ((mem_section.mp hd).2 j hj).symm

theorem section_swap {i : I} {F : Finset I} (hi : i ∈ F)
    (C : Finset W) (x : W) (a : A) :
    sectionCode C F (Function.update x i a) = sectionCode C F x := by
  ext c
  rw [mem_section, mem_section]
  have e : ∀ j, j ∉ F → Function.update x i a j = x j :=
    fun j hj => Function.update_of_ne (fun (h : j = i) => hj (h.symm ▸ hi)) _ _
  constructor <;> rintro ⟨hc, h⟩
  · exact ⟨hc, fun j hj => (h j hj).trans (e j hj)⟩
  · exact ⟨hc, fun j hj => (h j hj).trans (e j hj).symm⟩

theorem section_slice (C : Finset W) (x : W) {J : Finset I} {i : I}
    (hi : i ∉ J) :
    slice (sectionCode C (insert i J) x) i (x i) = sectionCode C J x := by
  ext c
  rw [mem_slice, mem_section, mem_section]
  constructor
  · rintro ⟨⟨hc, h⟩, he⟩
    refine ⟨hc, fun j hj => ?_⟩
    by_cases e : j = i
    · exact e.symm ▸ he
    · exact h j (by simp [e, hj])
  · rintro ⟨hc, h⟩
    exact ⟨⟨hc, fun j hj => h j (fun he => hj (mem_insert_of_mem he))⟩, h i hi⟩

theorem section_sum (C : Finset W) (F : Finset I) :
    ∑ x : W, (sectionCode C F x).card = C.card * 3 ^ F.card := by
  have h (x c : W) : c ∈ tile F x ↔ x ∈ tile F c := by
    rw [mem_tile, mem_tile]
    exact ⟨fun e j hj => (e j hj).symm, fun e j hj => (e j hj).symm⟩
  simp only [sectionCode, card_filter]
  rw [sum_comm]
  have eq (c : W) : ∑ x : W, (if c ∈ tile F x then 1 else 0) = 3 ^ F.card := by
    conv_lhs => arg 2; ext x; simp only [h x c]
    rw [← card_filter, filter_mem_eq_inter, univ_inter, tile_card]
  simp only [eq, sum_const, smul_eq_mul]

/-- The closed radius-one ball using only directions in J. -/
def smallBall (J : Finset I) (u : W) : Finset W :=
  insert u (J.biUnion fun i => (univ.erase (u i)).image (Function.update u i))

theorem ball_bound (J : Finset I) (u : W) :
    (smallBall J u).card ≤ 2 * J.card + 1 := by
  apply (card_insert_le _ _).trans
  have h : (J.biUnion fun i => (univ.erase (u i)).image (Function.update u i)).card
      ≤ ∑ _ ∈ J, 2 := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [A]
  simp only [sum_const, smul_eq_mul] at h
  omega

theorem unique_change {y u : W} (hd : hammingDist y u ≤ 1)
    {i : I} (hi : y i ≠ u i) : ∀ j, j ≠ i → y j = u j := by
  intro j hj
  by_contra h
  exact hj (card_le_one_iff.mp hd (mem_filter.mpr ⟨mem_univ j, h⟩)
    (mem_filter.mpr ⟨mem_univ i, hi⟩))

theorem in_ball {J : Finset I} {x y u : W}
    (hy : y ∈ tile J x) (hu : u ∈ tile J x)
    (hd : hammingDist y u ≤ 1) : y ∈ smallBall J u := by
  by_cases he : y = u
  · exact mem_insert.mpr (.inl he)
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext he)
  have hiJ : i ∈ J := by
    by_contra h
    exact hi (((mem_tile.mp hy) i h).trans ((mem_tile.mp hu) i h).symm)
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i, hiJ, mem_image.mpr
    ⟨y i, mem_erase.mpr ⟨hi, mem_univ _⟩, ?_⟩⟩))
  funext j
  by_cases hj : j = i
  · simp [hj]
  · exact (Function.update_of_ne hj _ _).trans (unique_change hd hi j hj).symm

def oldPoints (C : Finset W) (J : Finset I) (x : W) : Finset W :=
  (sectionCode C J x).biUnion (smallBall J)

theorem old_bound (C : Finset W) (J : Finset I) (x : W) :
    (oldPoints C J x).card ≤ (sectionCode C J x).card * (2 * J.card + 1) := by
  unfold oldPoints
  apply card_biUnion_le.trans
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := sectionCode C J x) (fun u _ => ball_bound J u))

def projected (C : Finset W) (J : Finset I) (x : W) (i : I) : Finset (Option W) :=
  let S := sectionCode C (insert i J) x
  S.image (output S i (x i))

def fresh (C : Finset W) (J : Finset I) (x : W) (i : I) : Finset (Option W) :=
  (projected C J x i).erase none

theorem fresh_bound (C : Finset W) {J : Finset I} (x : W) {i : I}
    (hi : i ∉ J) (hm : (sectionCode C J x).card ≤ 1) :
    (fresh C J x i).card + (sectionCode C J x).card ≤ (projected C J x i).card := by
  unfold fresh
  by_cases h : (sectionCode C J x).Nonempty
  · have hpos := card_pos.mpr h
    obtain ⟨u, hu⟩ := h
    rw [← section_slice C x hi, mem_slice] at hu
    have he : none ∈ projected C J x i :=
      mem_image.mpr ⟨u, hu.1, output_self hu.1 hu.2⟩
    have hne := card_pos.mpr ⟨none, he⟩
    rw [card_erase_of_mem he]
    omega
  · have he : (sectionCode C J x).card = 0 := by
      rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
      exact h
    rw [he, Nat.add_zero]
    exact card_le_card (erase_subset _ _)

/-- A point not covered internally must come from changing one of the
fixed coordinates. Its projection is then a fresh point. -/
theorem fresh_cover {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) (J : Finset I) (x : W) :
    (tile J x).image some ⊆ (oldPoints C J x).image some ∪
      (univ \ J).biUnion (fresh C J x) := by
  intro p hp
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
  by_cases hold : y ∈ oldPoints C J x
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨y, hold, rfl⟩))
  have outside : ¬ ∃ u ∈ sectionCode C J x, hammingDist y u ≤ 1 := by
    rintro ⟨u, hu, hd⟩
    exact hold (mem_biUnion.mpr ⟨u, hu, in_ball hy (mem_filter.mp hu).2 hd⟩)
  obtain ⟨c, hc, hd⟩ := cov y
  have hne : y ≠ c := by
    intro he
    subst c
    exact outside ⟨y, mem_filter.mpr ⟨hc, hy⟩, hd⟩
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext hne)
  have hm : ∀ j, j ∉ J → j ≠ i → c j = x j :=
    fun j hj hji => (unique_change hd hi j hji).symm.trans (mem_tile.mp hy j hj)
  have hiJ : i ∉ J := by
    intro h
    apply outside
    refine ⟨c, mem_section.mpr ⟨hc, fun j hj => hm j hj ?_⟩, hd⟩
    exact fun e => hj (e.symm ▸ h)
  have hQ : c ∈ sectionCode C (insert i J) x := by
    refine mem_section.mpr ⟨hc, fun j hj => hm j ?_ ?_⟩
    · exact fun he => hj (mem_insert_of_mem he)
    · exact fun he => hj (mem_insert.mpr (.inl he))
  have update_eq : Function.update c i (x i) = y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (Function.update_self _ _ _).trans (mem_tile.mp hy i hiJ).symm
    · exact (Function.update_of_ne hj _ _).trans (unique_change hd hi j hj).symm
  refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hiJ⟩,
    mem_erase.mpr ⟨by simp, mem_image.mpr ⟨c, hQ, ?_⟩⟩⟩))
  simp only [output, update_eq, section_slice C x hiJ, outside, ↓reduceIte]

theorem fixed_directions {J : Finset I} (hJ : J.card = 3) :
    (univ \ J).card = 8 := by
  rw [card_sdiff_of_subset (subset_univ _), hJ, card_univ]
  simp [I]

theorem projected_sum {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) {J : Finset I} (hJ : J.card = 3)
    (x : W) (hm : (sectionCode C J x).card ≤ 1) :
    27 + (sectionCode C J x).card ≤ (∑ i ∈ univ \ J, (projected C J x i).card) := by
  have hb := (card_le_card (fresh_cover cov J x)).trans (card_union_le _ _)
  rw [card_image_of_injective _ (Option.some_injective W),
      card_image_of_injective _ (Option.some_injective W), tile_card, hJ] at hb
  have ho := old_bound C J x
  rw [hJ] at ho
  have hsum : (∑ i ∈ univ \ J, ((fresh C J x i).card + (sectionCode C J x).card)) ≤
      ∑ i ∈ univ \ J, (projected C J x i).card :=
    sum_le_sum fun _ hi => fresh_bound C x (mem_sdiff.mp hi).2 hm
  rw [sum_add_distrib, sum_const, fixed_directions hJ, smul_eq_mul] at hsum
  have hbi : ((univ \ J).biUnion (fresh C J x)).card ≤
      ∑ i ∈ univ \ J, (fresh C J x i).card := card_biUnion_le
  omega

/-- Antipodes of a codeword on the three free coordinates. -/
def opposite (J : Finset I) (x u : W) : Finset W :=
  (tile J x).filter fun y => ∀ j ∈ J, y j ≠ u j

theorem opposite_bound {J : Finset I} (hJ : J.card = 3) (x u : W) :
    8 ≤ (opposite J x u).card := by
  let D (i : I) := (univ : Finset A).erase (u i)
  have hd (i : I) : Fintype.card (↥(D i)) = 2 := by
    rw [Fintype.card_coe]
    dsimp [D]
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [A]
  let e (i : I) := (Fintype.equivFinOfCardEq (hd i)).symm
  let p (v : ↥J → Fin 2) : W := fun i => if h : i ∈ J then e i (v ⟨i,h⟩) else x i
  have hc : (univ : Finset (↥J → Fin 2)).card = 8 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, hJ, Fintype.card_fin]
    decide
  rw [← hc]
  apply card_le_card_of_injOn p
  · intro v _
    change p v ∈ opposite J x u
    rw [opposite, mem_filter, mem_tile]
    refine ⟨fun i hi => by simp [p, hi], ?_⟩
    intro i hi
    simpa only [p, dite_eq_left hi] using (mem_erase.mp (e i (v ⟨i,hi⟩)).property).1
  · intro v _ w _ he
    funext i
    apply (e i.val).injective
    apply Subtype.ext
    simpa only [p, dite_eq_left i.property] using congrFun he i.val

end

section

theorem far_sum {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {J : Finset I} (hJ : J.card = 3) {x u : W} (hu : sectionCode C J x = {u}) :
    8 ≤ ∑ i ∈ univ \ J, (far (sectionCode C (insert i J) x) u).card := by
  let D (i : I) := far (sectionCode C (insert i J) x) u
  let P (i : I) := (D i).image (fun c => Function.update c i (x i))
  have sub : opposite J x u ⊆ (univ \ J).biUnion P := by
    intro y hy
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    have outside : ¬ ∃ v ∈ sectionCode C J x, hammingDist y v ≤ 1 := by
      rintro ⟨v,hv,hd⟩
      rw [hu, mem_singleton] at hv
      subst v
      have hl : J.card ≤ hammingDist y u :=
        card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,ht j hj⟩
      omega
    obtain ⟨c, hc, hd⟩ := cov y
    have hne : y ≠ c := by
      intro he
      subst c
      exact outside ⟨y, mem_filter.mpr ⟨hc, hy⟩, hd⟩
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext hne)
    have hm : ∀ j, j ∉ J → j ≠ i → c j = x j :=
      fun j hj hji => (unique_change hd hi j hji).symm.trans (mem_tile.mp hy j hj)
    have hiJ : i ∉ J := by
      intro h
      apply outside
      refine ⟨c, mem_section.mpr ⟨hc, fun j hj => hm j hj ?_⟩, hd⟩
      exact fun e => hj (e.symm ▸ h)
    have hQ : c ∈ sectionCode C (insert i J) x := by
      refine mem_section.mpr ⟨hc, fun j hj => hm j ?_ ?_⟩
      · exact fun he => hj (mem_insert_of_mem he)
      · exact fun he => hj (mem_insert.mpr (.inl he))
    have update_eq : Function.update c i (x i) = y := by
      funext j
      by_cases hj : j = i
      · subst j
        exact (Function.update_self _ _ _).trans (mem_tile.mp hy i hiJ).symm
      · exact (Function.update_of_ne hj _ _).trans (unique_change hd hi j hj).symm
    refine mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _,hiJ⟩,
      mem_image.mpr ⟨c,mem_filter.mpr ⟨hQ, ?_⟩,update_eq⟩⟩
    have hu' := (mem_section.mp (show u ∈ sectionCode C J x by simp [hu])).2
    have he : (univ.filter fun j => c j ≠ u j) = insert i J := by
      ext j
      rw [mem_filter, mem_insert]
      simp only [mem_univ, true_and]
      by_cases hj : j = i
      · subst j
        rw [hu' i hiJ, ← mem_tile.mp hy i hiJ]
        exact iff_of_true (Ne.symm hi) (.inl rfl)
      by_cases hmem : j ∈ J
      · rw [← unique_change hd hi j hj]
        exact iff_of_true (ht j hmem) (.inr hmem)
      simp [hj,hmem,hm j hmem hj,hu' j hmem]
    rw [hammingDist, he, card_insert_of_notMem hiJ, hJ]
  exact (opposite_bound hJ x u).trans ((card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))

def charge (S : Finset W) (i : I) (a : A) : ℤ :=
  if (slice S i a).card ≤ 1 then unitScore S i a else 0

theorem score_eq (S : Finset W) (i : I) :
    score S i = ∑ a, charge S i a := by
  rw [score, low, sum_filter]
  rfl

/-- Empty sections need 27 distinct projected points in total. A
singleton needs 28, and its eight antipodes require distance-four words. -/
theorem charge_sum {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {J : Finset I} (hJ : J.card = 3) (x : W) :
    0 ≤ ∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i) := by
  have e : (∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i)) =
      ∑ i ∈ univ \ J, (if (sectionCode C J x).card ≤ 1 then
        if (sectionCode C J x).card = 0 then 16 * ((projected C J x i).card : ℤ) - 54 else
          12 * ((projected C J x i).card : ℤ) - 43 +
            ∑ u ∈ sectionCode C J x, ((far (sectionCode C (insert i J) x) u).card : ℤ)
        else 0) := by
    apply sum_congr rfl
    intro i hi
    simp only [charge, unitScore, section_slice C x (mem_sdiff.mp hi).2, projected]
  rw [e]
  by_cases hm : (sectionCode C J x).card ≤ 1
  · have hp := projected_sum cov hJ x hm
    simp only [ite_eq_left hm]
    by_cases he : (sectionCode C J x).card = 0
    · simp only [ite_eq_left he]
      rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_const, fixed_directions hJ,
        nsmul_eq_mul]
      omega
    obtain ⟨u,hu⟩ := card_eq_one.mp (show (sectionCode C J x).card = 1 by omega)
    have hd := far_sum cov hJ hu
    simp only [ite_eq_right he]
    simp only [hu, sum_singleton]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_const,
      fixed_directions hJ, nsmul_eq_mul, ← Nat.cast_sum]
    omega
  simp [hm]

def swapSymbol (i : I) : W × A ≃ W × A where
  toFun t := (Function.update t.1 i t.2, t.1 i)
  invFun t := (Function.update t.1 i t.2, t.1 i)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

/-- Swapping a root symbol with the slice label leaves the four-face
unchanged. Consequently every root-indexed summand occurs three times. -/
theorem score_sum (C : Finset W) {F : Finset I} {i : I} (hi : i ∈ F) :
    ∑ x : W, score (sectionCode C F x) i =
      3 * ∑ x : W, charge (sectionCode C F x) i (x i) := by
  have e := (swapSymbol i).sum_comp
    (fun t : W × A => charge (sectionCode C F t.1) i t.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [swapSymbol, Equiv.coe_fn_mk, section_swap hi, sum_const, card_univ,
    nsmul_eq_mul, ← score_eq] at e
  rw [mul_sum]
  simpa [A] using e.symm

def directions (d : ℕ) : Finset (Finset I) := powersetCard d univ

theorem mem_directions {d : ℕ} {F : Finset I} :
    F ∈ directions d ↔ F.card = d := by
  simp [directions]

set_option maxRecDepth 4096 in
/-- Count incidences by either a four-face with one free direction marked,
or a three-face with one fixed direction marked. -/
theorem reindex (f : Finset I → I → ℤ) :
    (∑ F ∈ directions 4, ∑ i ∈ F, f F i) =
      ∑ J ∈ directions 3, ∑ i ∈ univ \ J, f (insert i J) i := by
  rw [sum_sigma' (σ := fun _ => I), sum_sigma' (σ := fun _ => I)]
  refine sum_bij' (fun t _ => ⟨t.1.erase t.2, t.2⟩)
    (fun t _ => ⟨insert t.2 t.1, t.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨F, i⟩ ht
    obtain ⟨hF, hi⟩ := mem_sigma.mp ht
    refine mem_sigma.mpr ⟨mem_directions.mpr ?_, mem_sdiff.mpr ⟨mem_univ _, notMem_erase _ _⟩⟩
    simp [card_erase_of_mem hi, mem_directions.mp hF]
  · rintro ⟨J, i⟩ ht
    obtain ⟨hJ, hi⟩ := mem_sigma.mp ht
    refine mem_sigma.mpr ⟨mem_directions.mpr ?_, mem_insert_self _ _⟩
    simp [card_insert_of_notMem (mem_sdiff.mp hi).2, mem_directions.mp hJ]
  · rintro ⟨F, i⟩ ht
    simp only [insert_erase (mem_sigma.mp ht).2]
  · rintro ⟨J, i⟩ ht
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp ht).2).2]
  · rintro ⟨F, i⟩ ht
    simp only [insert_erase (mem_sigma.mp ht).2]

theorem scores_nonneg {C : Finset W} (cov : CoveringCode.IsCovering 1 C) :
    0 ≤ ∑ F ∈ directions 4, ∑ x : W, ∑ i ∈ F, score (sectionCode C F x) i := by
  have h : (∑ F ∈ directions 4, ∑ x : W, ∑ i ∈ F, score (sectionCode C F x) i) =
      ∑ F ∈ directions 4, ∑ i ∈ F, ∑ x : W, score (sectionCode C F x) i := by
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [h, reindex]
  apply sum_nonneg
  intro J hJ
  have hs : (∑ i ∈ univ \ J, ∑ x : W, score (sectionCode C (insert i J) x) i) =
      3 * ∑ i ∈ univ \ J, ∑ x : W, charge (sectionCode C (insert i J) x) i (x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => score_sum C (mem_insert_self _ _)
  rw [hs, sum_comm]
  exact mul_nonneg (by decide) (sum_nonneg fun x _ => charge_sum cov (mem_directions.mp hJ) x)

end

/-! ## Parallel layers through an additional direction

For the seven incident five-faces, pass a charge from each large layer
to the layers with at most three words. The three bills within one
five-face sum to a nonnegative number. -/

section

theorem outside_bound (C : Finset W) {F : Finset I} {i : I} (hi : i ∉ F) (x : W) :
    (fresh C F x i).card + (sectionCode C F x).card ≤
      (sectionCode C (insert i F) x).card := by
  let S := sectionCode C (insert i F) x
  have sub : sectionCode C F x ⊆ S := by
    rw [← section_slice C x hi]
    exact filter_subset _ _
  have h : fresh C F x i ⊆ (S \ sectionCode C F x).image (output S i (x i)) := by
    intro v hv
    obtain ⟨hne,hv⟩ := mem_erase.mp hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨c, mem_sdiff.mpr ⟨hc, ?_⟩, rfl⟩
    intro he
    rw [← section_slice C x hi] at he
    exact hne (output_self hc (mem_slice.mp he).2)
  have he := card_sdiff_add_card_eq_card sub
  exact (Nat.add_le_add_right ((card_le_card h).trans card_image_le) _).trans he.le

theorem seven_axes {F : Finset I} (hf : F.card = 4) : (univ \ F).card = 7 := by
  rw [card_sdiff_of_subset (subset_univ _), hf, card_univ]
  simp [I]

theorem demand {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {F : Finset I} (hf : F.card = 4) (x : W) :
    81 ≤ 2 * (sectionCode C F x).card +
      ∑ i ∈ univ \ F, (sectionCode C (insert i F) x).card := by
  have hb := (card_le_card (fresh_cover cov F x)).trans (card_union_le _ _)
  rw [card_image_of_injective _ (Option.some_injective W),
      card_image_of_injective _ (Option.some_injective W), tile_card, hf] at hb
  have ho := old_bound C F x
  rw [hf] at ho
  have t := sum_le_sum (s := univ \ F)
    (fun i hi => outside_bound C (mem_sdiff.mp hi).2 x)
  rw [sum_add_distrib, sum_const, seven_axes hf, smul_eq_mul] at t
  have hc : ((univ \ F).biUnion (fresh C F x)).card ≤
      ∑ i ∈ univ \ F, (fresh C F x i).card := card_biUnion_le
  omega

def bill (g z : ℕ) : ℤ :=
  if g ≤ 3 then 140 + 21 * (g : ℤ) - 21 * z else 42 * (g : ℤ) - 154

/-- Here z is the size of the whole five-face. -/
theorem three_bills (a b c z : ℕ) (h : a + b + c = z) :
    0 ≤ bill a z + bill b z + bill c z := by
  unfold bill
  split_ifs <;> omega

def layerBill (S : Finset W) (i : I) (a : A) : ℤ :=
  bill (slice S i a).card S.card

theorem combined_bill (S : Finset W) (i : I) : 0 ≤ ∑ a, layerBill S i a := by
  have h := slice_sum S i
  have e : (univ : Finset A) = {0, 1, 2} := by decide
  rw [e, sum_insert (by decide), sum_pair (by decide), ← add_assoc] at h ⊢
  exact three_bills _ _ _ _ h

theorem bill_total (C : Finset W) (x : W) {F : Finset I} (hf : F.card = 4)
    (cov : CoveringCode.IsCovering 1 C) :
    (∑ i ∈ univ \ F, layerBill (sectionCode C (insert i F) x) i (x i))
      ≤ 7 * debit (sectionCode C F x).card := by
  have h : (∑ i ∈ univ \ F, layerBill (sectionCode C (insert i F) x) i (x i)) =
      ∑ i ∈ univ \ F, bill (sectionCode C F x).card (sectionCode C (insert i F) x).card :=
    sum_congr rfl fun _ hi => by rw [layerBill, section_slice C x (mem_sdiff.mp hi).2]
  rw [h]
  have ht := demand cov hf x
  by_cases hsmall : (sectionCode C F x).card ≤ 3
  · simp only [debit, bill, hsmall, ↓reduceIte]
    rw [sum_sub_distrib, sum_const, seven_axes hf, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum]
    omega
  simp only [debit, bill, hsmall, ↓reduceIte]
  rw [sum_const, seven_axes hf, nsmul_eq_mul]
  omega

theorem bill_nonneg (C : Finset W) {F : Finset I} {i : I} (hi : i ∈ F) :
    0 ≤ ∑ x : W, layerBill (sectionCode C F x) i (x i) := by
  have e := (swapSymbol i).sum_comp
    (fun t : W × A => layerBill (sectionCode C F t.1) i t.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [swapSymbol, Equiv.coe_fn_mk, section_swap hi, sum_const, card_univ,
    nsmul_eq_mul] at e
  rw [← mul_sum] at e
  have hb := sum_nonneg (s := (univ : Finset W))
    (fun x _ => combined_bill (sectionCode C F x) i)
  change (3 : ℤ) * _ = _ at e
  omega

theorem debit_nonneg {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {F : Finset I} (hf : F.card = 4) :
    0 ≤ ∑ x : W, debit (sectionCode C F x).card := by
  have h := sum_le_sum (s := (univ : Finset W)) (fun x _ => bill_total C x hf cov)
  rw [sum_comm, ← mul_sum] at h
  have hn := sum_nonneg (s := univ \ F)
    (fun i _ => bill_nonneg C (F := insert i F) (mem_insert_self _ _))
  omega

end

public theorem lower_11_1 : LeapsInBounds.CoveringCode.LowerBound 3 11 1 7844 := by
  intro C cov
  have hb : 0 ≤ ∑ F ∈ directions 4, ∑ x : W, ((∑ i ∈ F, score (sectionCode C F x) i)
      + 5 * debit (sectionCode C F x).card) := by
    simp only [sum_add_distrib]
    apply add_nonneg (scores_nonneg cov)
    apply sum_nonneg
    intro F hF
    rw [← mul_sum]
    exact mul_nonneg (by decide) (debit_nonneg cov (mem_directions.mp hF))
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W, (290 * ((sectionCode C F x).card : ℤ) - 1040) :=
    hb.trans (sum_le_sum fun F hF =>
      sum_le_sum fun x _ => face_bound F _ (mem_directions.mp hF) (section_inside C F x))
  have hw : (univ : Finset W).card = 177147 := by
    rw [card_univ, Fintype.card_fun]
    simp [I, A]
  have hF : (directions 4).card = 330 := by
    rw [directions, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W, (290 * ((sectionCode C F x).card : ℤ) - 1040)) =
      ∑ _ ∈ directions 4, (290 * ((C.card : ℤ) * 81) - 177147 * 1040) := by
    apply sum_congr rfl
    intro F h
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, section_sum, mem_directions.mp h,
      sum_const, hw, nsmul_eq_mul]
    simp
  rw [e, sum_const, hF, nsmul_eq_mul] at hu
  omega

end LeapsInBounds.Proofs.TernaryCoveringSingletons
