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
# At least 2859 words are needed to cover the ternary ten-cube

For each four-face Q, let g count its codewords. Two counts on
different dimensions contribute a score and a debit for Q. Both
have nonnegative sum over the four-faces.

* Fix a three-face with zero or one codeword. In each incident
  four-face, project the codewords onto the three-face, identifying
  all points already covered internally with a single output.
  The seven projection sizes p sum to at least 27. Score 7p − 27
  per incidence, doubled for the empty three-face.
* A four-face with at most three words must receive many external
  hits. For each of its six fixed coordinates, compare its demand
  with the two parallel four-faces in that five-face. Grouping the
  three bills gives a nonnegative total per triple.

The key local bound is score + 22 · debit ≤ 126g − 494. For g = 4
we count agreements between pairs of words. For g ≥ 5 we use
the capacities of the projected layers. Summing the bound gives
126|C| ≥ 494 · 3⁶, hence |C| ≥ 2859.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringParallelFaces

/-! ## Definitions

A low slice contains at most one word of the code. The map to a slice
identifies projected points already covered by its own codeword with
one distinguished value. The drop in cardinality is the local loss.
-/

section

abbrev I := Fin 10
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

def score (S : Finset W) (i : I) : ℤ :=
  ∑ a ∈ low S i,
    ((1 + if (slice S i a).card = 0 then (1 : ℤ) else 0) *
     (7 * ((S.card : ℤ) - loss S i a) - 27))

/-- A four-face with fewer than four words has to borrow from parallel faces. -/
def debit (g : ℕ) : ℤ :=
  if g ≤ 3 then 3 * (g : ℤ) - 11 else
    2 * max ((g : ℤ) - 4) (2 * g - 10)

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

end

/-! ## Loss and coordinate projections

The same capacity is used in all directions. We bound a loss either
by collisions of projections or by counting words whose projections
already lie in a ball inside a slice.
-/

section

variable {S T : Finset W} {i j k l : I} {a b c d : A}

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

def load (S : Finset W) (i : I) : ℤ :=
  ((low S i).card : ℤ) + (missing S i).card

theorem score_le {S : Finset W} {i : I} {q : ℤ}
    (h : ∀ a ∈ low S i, ((S.image (output S i a)).card : ℤ) ≤ q) :
    score S i ≤ load S i * (7 * q - 27) := by
  have t : score S i ≤ ∑ a ∈ low S i,
      ((7 * q - 27) + if (slice S i a).card = 0 then 7 * q - 27 else 0) := by
    apply sum_le_sum
    intro a ha
    have := h a ha
    unfold loss
    split <;> omega
  rw [sum_add_distrib, ← sum_filter, filter_missing, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← add_mul] at t
  exact t

theorem score_base (S : Finset W) (i : I) :
    score S i ≤ load S i * (7 * S.card - 27) :=
  score_le fun _ _ => by exact_mod_cast card_image_le

end

/-! ## The sizes of the projections

An axis has profile (l,e) if l of its three layers have at most one
word and e have no words. In a face with at least four words at
least one layer has two or more words. This gives six possible
profiles. The weight of the axis is l + e.
-/

section

abbrev Profile := ℕ × ℕ

def profiles : List Profile :=
  [(0,0), (1,0), (1,1), (2,0), (2,1), (2,2)]

def shape (S : Finset W) (i : I) : Profile :=
  ((low S i).card, (missing S i).card)

def weight (x : Profile) : ℕ := x.1 + x.2

def capacity (x y z : Profile) : ℕ :=
  (3 - x.1) * (3 - y.1) * (3 - z.1) +
    (x.1 - x.2) + (y.1 - y.2) + (z.1 - z.2)

def contribution (x y z t : Profile) : ℕ := weight x * capacity y z t

def total (x y z t : Profile) : ℕ := weight x + weight y + weight z + weight t

def capSum (x y z t : Profile) : ℕ :=
  contribution x y z t + contribution y x z t + contribution z x y t + contribution t x y z

def ranges (k q : ℕ) : Prop :=
  k ≤ 5 ∨ k = 6 ∧ q ≤ 90 ∨ 7 ≤ k ∧ k ≤ 8 ∧ q ≤ 72 ∨
  9 ≤ k ∧ k ≤ 11 ∧ q ≤ 60 ∨ 12 ≤ k ∧ q ≤ 52

local instance (k q : ℕ) : Decidable (ranges k q) := by unfold ranges; infer_instance

set_option maxHeartbeats 2000000 in
/-- Six profiles per direction. The check uses only natural number
arithmetic, and reduces in the kernel. -/
theorem profile_check :
    (profiles.all fun x => profiles.all fun y => profiles.all fun z =>
      profiles.all fun t => decide (ranges (total x y z t) (capSum x y z t))) = true := by
  decide +kernel

theorem shape_mem {S : Finset W} (hg : 4 ≤ S.card) (i : I) : shape S i ∈ profiles := by
  have h := low_cap hg i
  have f := empty_le S i
  simp only [shape, profiles, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

theorem table {S : Finset W} (hg : 4 ≤ S.card) (i j k l : I) :
    ranges (total (shape S i) (shape S j) (shape S k) (shape S l))
      (capSum (shape S i) (shape S j) (shape S k) (shape S l)) := by
  have h := profile_check
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h _ (shape_mem hg i) _ (shape_mem hg j) _ (shape_mem hg k) _ (shape_mem hg l)

end

section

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

/-- Outside the product of the heavy layers, each of the three
remaining axes accounts for at most one word per singleton layer. -/
theorem projection {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S) (a : A) :
    (S.image (output S i a)).card ≤ capacity (shape S j) (shape S k) (shape S l) := by
  let f := output S i a
  let E := few S j ∪ few S k ∪ few S l
  let X := S \ E
  let H (t : I) := univ \ low S t
  have hs : X ⊆ S := sdiff_subset
  have main : (X.image f).card ≤ ((H j ×ˢ H k) ×ˢ H l).card := by
    apply account (fun x => ((x j, x k), x l))
    · intro x hx
      obtain ⟨hxS, hn⟩ := mem_sdiff.mp hx
      simp only [E, mem_union, few, mem_filter, hxS, true_and, not_or] at hn
      simpa [H] using hn
    · intro x hx y hy he
      simp only [Prod.mk.injEq] at he
      exact same_out h hs x hx y hy he.1.1 he.1.2 he.2
  have hw (t : I) : (H t).card = 3 - (low S t).card := by
    rw [show H t = univ \ low S t by rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    simp [A]
  rw [card_product, card_product, hw, hw, hw] at main
  have sub : S.image f ⊆ X.image f ∪ E.image f := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    by_cases he : x ∈ E
    · exact mem_union.mpr (.inr (mem_image_of_mem f he))
    exact mem_union.mpr (.inl (mem_image_of_mem f (mem_sdiff.mpr ⟨hx,he⟩)))
  have e : E.card ≤ (few S j).card + (few S k).card + (few S l).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [few_card, few_card, few_card] at e
  have z := (card_le_card sub).trans (card_union_le _ _)
  have u : (E.image f).card ≤ E.card := card_image_le
  change (S.image f).card ≤ _
  simp only [capacity, shape]
  omega

theorem axis_bound {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S) :
    score S i + 27 * load S i ≤
      7 * (contribution (shape S i) (shape S j) (shape S k) (shape S l) : ℤ) := by
  have e := score_le (S := S) (i := i)
    (q := (capacity (shape S j) (shape S k) (shape S l) : ℤ))
    (fun a _ => by exact_mod_cast projection h a)
  rw [contribution, Nat.cast_mul]
  have z : (weight (shape S i) : ℤ) = load S i := by simp [load, shape, weight]
  rw [z]
  rw [mul_sub, mul_left_comm, mul_comm (load S i) 27] at e
  omega

theorem linear_estimate (k q : ℕ) (g v : ℤ) (h : 5 ≤ g)
    (r : ranges k q) (a : v ≤ k * (7 * g - 27)) (b : v + 27 * k ≤ 7 * q) :
    v ≤ 126 * g - 494 - 44 * max (g - 4) (2 * g - 10) := by
  have aux (d : ℤ) (hd : (k : ℤ) ≤ d) : v ≤ d * (7 * g - 27) :=
    a.trans (mul_le_mul_of_nonneg_right hd (by omega))
  rcases r with h₅ | ⟨h₆,_⟩ | ⟨_,h₈,hq⟩ | ⟨_,h₁₁,hq⟩ | ⟨_,hq⟩
  · have := aux 5 (by omega)
    omega
  · have := aux 6 (by omega)
    omega
  · have := aux 8 (by omega)
    omega
  · have := aux 11 (by omega)
    omega
  · omega

end

/-! ## Four words in the four-face

The only tight small case is g = 4. If a low projection has a
collision it loses at least seven. Otherwise every pair agrees in
at most two coordinates, and in at most one if either word belongs
to a singleton layer. We count agreements in two ways.
-/

section

variable {S : Finset W} {F : Finset I}

def separated (F : Finset I) (S : Finset W) : Prop :=
  ∀ i ∈ F, ∀ a ∈ low S i, Set.InjOn (output S i a) (S : Set W)

def agreement (F : Finset I) (x y : W) : ℤ :=
  ((F.filter fun i => x i = y i).card : ℤ)

def isolated (F : Finset I) (S : Finset W) (x : W) : Prop :=
  ∃ i ∈ F, (slice S i (x i)).card = 1

theorem diff_size (hf : F.card = 4) (x y : W) :
    agreement F x y + (F.filter fun i => x i ≠ y i).card = 4 := by
  have e := card_filter_add_card_filter_not (s := F) (fun i => x i = y i)
  rw [hf] at e
  unfold agreement
  exact_mod_cast e

theorem agree_two (hf : F.card = 4) (h : Inside F S) (hg : S.card = 4)
    (sep : separated F S) {x y : W} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    agreement F x y ≤ 2 := by
  by_contra! bad
  have hh := diff_size hf x y
  have he : (F.filter fun i => x i ≠ y i).card ≤ 1 := by omega
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext hne)
  have hif : i ∈ F := by
    by_contra hai
    exact hi (h x hx y hy i hai)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (low S i).card by
    have := few_words S i
    have := empty_le S i
    omega)
  have hu : Function.update x i a = Function.update y i a := by
    funext j
    by_cases hij : j = i
    · simp [hij]
    rw [Function.update_of_ne hij, Function.update_of_ne hij]
    by_cases hj : j ∈ F
    · by_contra hb
      exact hij (card_le_one_iff.mp he (mem_filter.mpr ⟨hj,hb⟩) (mem_filter.mpr ⟨hif,hi⟩))
    exact h x hx y hy j hj
  exact hne (sep i hif a ha hx hy (by simp only [output,hu]))

theorem agree_one (hf : F.card = 4) (h : Inside F S) (sep : separated F S)
    {x y : W} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (iso : isolated F S x) : agreement F x y ≤ 1 := by
  obtain ⟨i,hi,he⟩ := iso
  have hk : x i ≠ y i := fun e => hne (card_le_one_iff.mp he.le
    (mem_slice.mpr ⟨hx,rfl⟩) (mem_slice.mpr ⟨hy,e.symm⟩))
  by_contra! bad
  have hh := diff_size hf x y
  have hd : hammingDist (Function.update y i (x i)) x ≤ 1 := by
    have sub : hammingDist (Function.update y i (x i)) x ≤
        ((F.filter fun j => x j ≠ y j).erase i).card := by
      apply card_le_card
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      have hji : j ≠ i := by rintro rfl; simp at hj
      rw [Function.update_of_ne hji] at hj
      have jf : j ∈ F := by by_contra hc; exact hj (h y hy x hx j hc)
      exact mem_erase.mpr ⟨hji,mem_filter.mpr ⟨jf,hj.symm⟩⟩
    rw [card_erase_of_mem (mem_filter.mpr ⟨hi,hk⟩)] at sub
    omega
  have out : output S i (x i) y = none := by
    unfold output
    dsimp only
    rw [ite_eq_left]
    exact ⟨x,mem_slice.mpr ⟨hx,rfl⟩,hd⟩
  exact hne (sep i hi (x i) (mem_low.mpr he.le) hx hy ((output_self hx rfl).trans out.symm))

def mass (F : Finset I) (S : Finset W) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S, agreement F x y

theorem mass_le (hf : F.card = 4) (h : Inside F S) (hg : S.card = 4)
    (sep : separated F S) : mass F S ≤ 40 := by
  have e : mass F S ≤ ∑ x ∈ S, ∑ y ∈ S, (2 + if y = x then 2 else (0 : ℤ)) := by
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    split
    · have := diff_size hf x y; omega
    exact agree_two hf h hg sep hx hy (by tauto)
  simp [sum_add_distrib, sum_ite_eq', hg] at e
  exact e

theorem mass_strict (hf : F.card = 4) (h : Inside F S) (hg : S.card = 4)
    (sep : separated F S) {z : W} (hz : z ∈ S) (iso : isolated F S z) :
    mass F S ≤ 34 := by
  have e : mass F S ≤ ∑ x ∈ S, ∑ y ∈ S,
      (2 - (if x = z then 1 else (0 : ℤ)) - (if y = z then 1 else 0) +
       (if y = x then 2 else 0) + (if y = z then (if x = z then 2 else 0) else 0)) := by
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    by_cases yx : y = x
    · subst y
      by_cases xz : x = z <;> simp [agreement, hf, xz]
    by_cases xz : x = z
    · subst x
      simpa [yx] using agree_one hf h sep hz hy (Ne.symm yx) iso
    by_cases yz : y = z
    · subst y
      have hh := agree_one hf h sep hz hx yx iso
      have he : agreement F z x = agreement F x z := by
        simp only [agreement, eq_comm]
      rw [he] at hh
      simpa [xz,yx] using hh
    simpa [xz,yz,yx] using agree_two hf h hg sep hx hy (Ne.symm yx)
  simp [sum_add_distrib, sum_sub_distrib, sum_ite_eq', hz, hg] at e
  exact e

end

section

def squares (S : Finset W) (i : I) : ℤ :=
  ∑ a : A, ((slice S i a).card : ℤ) * (slice S i a).card

theorem squares_eq (S : Finset W) (i : I) :
    squares S i = ∑ x ∈ S, ∑ y ∈ S, (if x i = y i then 1 else (0 : ℤ)) := by
  have e (x : W) :
      (∑ y ∈ S, (if x i = y i then 1 else (0 : ℤ))) = ((slice S i (x i)).card : ℤ) := by
    simp only [slice, eq_comm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp only [e]
  have he : (∑ a : A, ∑ _ ∈ slice S i a, ((slice S i a).card : ℤ)) =
      ∑ x ∈ S, ((slice S i (x i)).card : ℤ) := by
    simp only [slice]
    conv_lhs =>
      arg 2
      ext a
      rw [sum_filter]
    rw [sum_comm]
    simp
  simpa only [squares,sum_const,nsmul_eq_mul] using he

theorem mass_eq (F : Finset I) (S : Finset W) : mass F S = ∑ i ∈ F, squares S i := by
  have h (x y : W) : agreement F x y = ∑ i ∈ F, (if x i = y i then 1 else (0 : ℤ)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp only [mass, h, squares_eq]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

theorem square_bound (n : ℕ) (hn : n ≤ 4) :
    4 * ((if n ≤ 1 then (1 : ℤ) else 0) + (if n = 0 then (1 : ℤ) else 0)) =
      (n : ℤ) * n - 6 * n + 8 + (n % 2 : ℕ) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

theorem squares_lower {S : Finset W} (hg : S.card = 4) (i : I) (t : ℤ) (ht : 0 ≤ t)
    (one : ∀ a : A, (slice S i a).card = 1 → 2 ≤ t) :
    4 * load S i ≤ squares S i + t := by
  have h := slice_sum S i
  have hs : ∑ a : A, 4 * ((if (slice S i a).card ≤ 1 then (1 : ℤ) else 0) +
      (if (slice S i a).card = 0 then (1 : ℤ) else 0)) =
      ∑ a : A, (((slice S i a).card : ℤ) * (slice S i a).card - 6 * (slice S i a).card
        + 8 + ((slice S i a).card % 2 : ℕ)) := by
    refine sum_congr rfl (fun a _ => square_bound _ ?_)
    rw [← hg]
    exact card_filter_le _ _
  rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, sum_add_distrib, sum_add_distrib,
      sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, h, hg, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
  change 4 * load S i = squares S i - 6 * (4 : ℕ) + (3 : ℕ) * 8 +
    ∑ a : A, (((slice S i a).card % 2 : ℕ) : ℤ) at hs
  have hp : (∑ a : A, (((slice S i a).card % 2 : ℕ) : ℤ)) ≤ t := by
    have e : (univ : Finset A) = {0, 1, 2} := by decide
    rw [e, sum_insert (by decide), sum_pair (by decide)] at h ⊢
    have h₀ := one 0
    have h₁ := one 1
    have h₂ := one 2
    omega
  omega

theorem separated_weight {F : Finset I} {S : Finset W} (hf : F.card = 4)
    (h : Inside F S) (hg : S.card = 4) (sep : separated F S) :
    (∑ i ∈ F, load S i) ≤ 10 := by
  by_cases he : ∃ z ∈ S, isolated F S z
  · obtain ⟨z,hz,hs⟩ := he
    have u := mass_strict hf h hg sep hz hs
    rw [mass_eq] at u
    have ht := sum_le_sum (s := F) fun i _ =>
      squares_lower hg i 2 (by decide) (fun _ _ => le_rfl)
    rw [← mul_sum, sum_add_distrib, sum_const,hf,nsmul_eq_mul] at ht
    omega
  have eq (i : I) (hi : i ∈ F) (a : A) (ha : (slice S i a).card = 1) : 2 ≤ (0 : ℤ) := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (slice S i a).card by omega)
    rw [mem_slice] at hz
    exact (he ⟨z,hz.1,i,hi,by rw [hz.2]; exact ha⟩).elim
  have ht := sum_le_sum (s := F) (fun i hi => squares_lower hg i 0 le_rfl (eq i hi))
  have u := mass_le hf h hg sep
  rw [mass_eq] at u
  simp only [← mul_sum, add_zero] at ht
  omega

end

section

variable {S : Finset W} {F : Finset I}

theorem collision {i : I} {a : A} (hg : S.card = 4) (ha : a ∈ low S i)
    (hh : ¬Set.InjOn (output S i a) (S : Set W)) : score S i ≤ load S i - 7 := by
  have hl : 1 ≤ loss S i a := by
    have e : (S.image (output S i a)).card < S.card :=
      lt_of_le_of_ne card_image_le (fun he => hh (card_image_iff.mp he))
    unfold loss
    omega
  have h : score S i ≤ ∑ b ∈ low S i,
      ((1 + if (slice S i b).card = 0 then (1 : ℤ) else 0) - if b = a then 7 else 0) := by
    apply sum_le_sum
    intro b _
    by_cases he : b = a
    · subst b
      simp only [↓reduceIte]
      split <;> omega
    have := loss_nonneg S i b
    simp only [he, ↓reduceIte]
    split <;> omega
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left ha, ← sum_filter,
      filter_missing, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
  exact h

theorem four_bound (hf : F.card = 4) (h : Inside F S) (hg : S.card = 4) :
    ∑ i ∈ F, score S i ≤ 10 := by
  have hs (i : I) : score S i ≤ load S i := by
    simpa [hg] using score_base S i
  by_cases e : separated F S
  · exact (sum_le_sum fun i _ => hs i).trans (separated_weight hf h hg e)
  unfold separated at e
  push Not at e
  obtain ⟨i,hi,a,ha,hbad⟩ := e
  have hw (j : I) : load S j ≤ 4 := by
    have := low_cap hg.ge j
    have := empty_le S j
    unfold load
    omega
  have t : ∑ j ∈ F, score S j ≤ ∑ j ∈ F, ((4 : ℤ) - if j = i then 7 else 0) := by
    apply sum_le_sum
    intro j _
    split
    · subst j
      have := collision hg ha hbad
      have := hw i
      omega
    exact (hs j).trans (by simpa using hw j)
  rw [sum_sub_distrib, sum_const, hf, nsmul_eq_mul, sum_ite_eq', ite_eq_left hi] at t
  omega

theorem large_bound {i j k l : I} (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card) :
    score S i + score S j + score S k + score S l + 22 * debit S.card ≤
      126 * S.card - 494 := by
  have e := table (S := S) (by omega) i j k l
  let b := total (shape S i) (shape S j) (shape S k) (shape S l)
  have he : (b : ℤ) = load S i + load S j + load S k + load S l := by
    simp only [b, total, weight, shape, load, Nat.cast_add]
  have f := axis_bound h
  have x := axis_bound (S:=S) (i:=j) (j:=i) (k:=k) (l:=l)
    (by rw [insert_comm j i]; exact h)
  have y := axis_bound (S:=S) (i:=k) (j:=i) (k:=j) (l:=l)
    (by rw [insert_comm k i, insert_comm k j]; exact h)
  have z := axis_bound (S:=S) (i:=l) (j:=i) (k:=j) (l:=k)
    (by rw [insert_comm l i, insert_comm l j, pair_comm l k]; exact h)
  have u := linear_estimate b _ S.card (score S i + score S j + score S k + score S l)
    (by omega) e (by
      rw [he, add_mul,add_mul,add_mul]
      exact add_le_add (add_le_add (add_le_add (score_base _ _) (score_base _ _))
        (score_base _ _)) (score_base _ _))
    (by rw [he]; simp only [capSum, Nat.cast_add]; omega)
  rw [debit, ite_eq_right (by omega : ¬S.card ≤ 3)]
  omega

theorem small_bound (hf : F.card = 4) (hg : S.card ≤ 3) :
    (∑ i ∈ F, score S i) + 22 * debit S.card ≤ 126 * S.card - 494 := by
  have hs : (∑ i ∈ F, score S i) ≤ ∑ _ ∈ F,
      (6 - (S.card : ℤ)) * (7 * S.card - 27) := by
    apply sum_le_sum
    intro i _
    refine (score_base S i).trans (mul_le_mul_of_nonpos_right ?_ (by omega))
    have := few_words S i
    unfold load
    omega
  rw [sum_const,hf,nsmul_eq_mul] at hs
  rw [debit, ite_eq_left hg]
  have e : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases e with h|h|h|h <;> rw [h] at hs ⊢ <;> norm_num at hs ⊢ <;> omega

theorem face_bound (F : Finset I) (S : Finset W) (hf : F.card = 4) (h : Inside F S) :
    (∑ i ∈ F, score S i) + 22 * debit S.card ≤ 126 * S.card - 494 := by
  by_cases a : S.card ≤ 3
  · exact small_bound hf a
  by_cases b : S.card = 4
  · have he := four_bound hf h b
    rw [b]
    norm_num [debit]
    omega
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨j,k,l,hjk,hjl,hkl,h₁⟩ := card_eq_three.mp
    (show (F.erase i).card = 3 by rw [card_erase_of_mem hi, hf])
  have h₂ : F = {i,j,k,l} := by rw [← h₁,insert_erase hi]
  have h₃ : i ∉ ({j,k,l} : Finset I) := by rw [← h₁]; simp
  have h₄ : j ∉ ({k,l} : Finset I) := by simp [hjk,hjl]
  rw [h₂,sum_insert h₃,sum_insert h₄,sum_pair hkl, ← add_assoc, ← add_assoc]
  rw [h₂] at h
  exact large_bound h (by omega)

end

/-! ## Counting incident faces

In the following counts, a face is represented by its set of free coordinates and any word on it.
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
six fixed coordinates. Its projection is then a fresh point. -/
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
    (univ \ J).card = 7 := by
  rw [card_sdiff_of_subset (subset_univ _), hJ, card_univ]
  simp [I]

theorem projected_sum {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) {J : Finset I} (hJ : J.card = 3)
    (x : W) (hm : (sectionCode C J x).card ≤ 1) :
    27 ≤ (∑ i ∈ univ \ J, (projected C J x i).card) := by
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

/-- A single summand of the face score, including the zero contribution
of a slice containing more than one codeword. -/
def charge (S : Finset W) (i : I) (a : A) : ℤ :=
  if (slice S i a).card ≤ 1 then
    (1 + if (slice S i a).card = 0 then (1 : ℤ) else 0) *
    (7 * ((S.image (output S i a)).card : ℤ) - 27) else 0

theorem score_eq (S : Finset W) (i : I) :
    score S i = ∑ a, charge S i a := by
  rw [score, low, sum_filter]
  apply sum_congr rfl
  intro a _
  unfold charge loss
  split_ifs <;> norm_num

theorem charge_sum {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {J : Finset I} (hJ : J.card = 3) (x : W) :
    0 ≤ ∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i) := by
  have e : (∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i)) =
      ∑ i ∈ univ \ J, (if (sectionCode C J x).card ≤ 1 then
        (1 + if (sectionCode C J x).card = 0 then (1 : ℤ) else 0) *
        (7 * ((projected C J x i).card : ℤ) - 27) else 0) := by
    apply sum_congr rfl
    intro i hi
    simp only [charge, section_slice C x (mem_sdiff.mp hi).2, projected]
  rw [e]
  by_cases hm : (sectionCode C J x).card ≤ 1
  · have hp := projected_sum cov hJ x hm
    by_cases he : (sectionCode C J x).card = 0
    all_goals
      simp only [ite_eq_left hm]
      simp only [he, ↓reduceIte]
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_const,
        fixed_directions hJ, nsmul_eq_mul]
      omega
  · simp [hm]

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

/-! ## Demand through a fifth coordinate

For a fixed four-face, count its own balls and the contributions of
words from the other layers of the six incident five-faces. Then
charge the deficit only for layers with at most three words. A
larger layer of size g can be charged at most g − 4 if one of its
partners is small, and at most 2g − 10 if both are small.
-/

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

theorem six_axes {F : Finset I} (hf : F.card = 4) : (univ \ F).card = 6 := by
  rw [card_sdiff_of_subset (subset_univ _), hf, card_univ]
  simp [I]

theorem demand {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {F : Finset I} (hf : F.card = 4) (x : W) :
    81 ≤ 3 * (sectionCode C F x).card +
      ∑ i ∈ univ \ F, (sectionCode C (insert i F) x).card := by
  have hb := (card_le_card (fresh_cover cov F x)).trans (card_union_le _ _)
  rw [card_image_of_injective _ (Option.some_injective W),
      card_image_of_injective _ (Option.some_injective W), tile_card, hf] at hb
  have ho := old_bound C F x
  rw [hf] at ho
  have t := sum_le_sum (s := univ \ F)
    (fun i hi => outside_bound C (mem_sdiff.mp hi).2 x)
  rw [sum_add_distrib, sum_const, six_axes hf, smul_eq_mul] at t
  have hc : ((univ \ F).biUnion (fresh C F x)).card ≤
      ∑ i ∈ univ \ F, (fresh C F x i).card := card_biUnion_le
  omega

def bill (g z : ℕ) : ℤ :=
  if g ≤ 3 then 8 + (g : ℤ) - z else max ((g : ℤ) - 4) (2 * g - 10)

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
      ≤ 3 * debit (sectionCode C F x).card := by
  have h : (∑ i ∈ univ \ F, layerBill (sectionCode C (insert i F) x) i (x i)) =
      ∑ i ∈ univ \ F, bill (sectionCode C F x).card (sectionCode C (insert i F) x).card :=
    sum_congr rfl fun _ hi => by rw [layerBill, section_slice C x (mem_sdiff.mp hi).2]
  rw [h]
  have ht := demand cov hf x
  by_cases hsmall : (sectionCode C F x).card ≤ 3
  · simp only [debit, bill, hsmall, ↓reduceIte]
    rw [sum_sub_distrib, sum_const, six_axes hf, nsmul_eq_mul, ← Nat.cast_sum]
    omega
  simp only [debit, bill, hsmall, ↓reduceIte]
  rw [sum_const, six_axes hf, nsmul_eq_mul]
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

public theorem lower_10_1 : LeapsInBounds.CoveringCode.LowerBound 3 10 1 2859 := by
  intro C cov
  have hb : 0 ≤ ∑ F ∈ directions 4, ∑ x : W, ((∑ i ∈ F, score (sectionCode C F x) i)
      + 22 * debit (sectionCode C F x).card) := by
    simp only [sum_add_distrib]
    apply add_nonneg (scores_nonneg cov)
    apply sum_nonneg
    intro F hF
    rw [← mul_sum]
    exact mul_nonneg (by decide) (debit_nonneg cov (mem_directions.mp hF))
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W, (126 * ((sectionCode C F x).card : ℤ) - 494) :=
    hb.trans (sum_le_sum fun F hF =>
      sum_le_sum fun x _ => face_bound F _ (mem_directions.mp hF) (section_inside C F x))
  have hw : (univ : Finset W).card = 59049 := by
    rw [card_univ, Fintype.card_fun]
    simp [I, A]
  have hF : (directions 4).card = 210 := by
    rw [directions, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W, (126 * ((sectionCode C F x).card : ℤ) - 494)) =
      ∑ _ ∈ directions 4, (126 * ((C.card : ℤ) * 81) - 59049 * 494) := by
    apply sum_congr rfl
    intro F h
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, section_sum, mem_directions.mp h,
      sum_const, hw, nsmul_eq_mul]
    simp
  rw [e, sum_const, hF, nsmul_eq_mul] at hu
  omega

end LeapsInBounds.Proofs.TernaryCoveringParallelFaces
