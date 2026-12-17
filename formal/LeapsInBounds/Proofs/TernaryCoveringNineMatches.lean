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
# At least 1070 words are needed to cover the ternary nine-cube

A three-face is low if it contains zero or one codeword. Project the
words of each incident four-face onto it, coalescing all projections
covered by a codeword of the three-face into a single output. Write p
for the number of distinct outputs. Give each incidence the score
4p − 18 for an empty three-face or 3p − 13 for a singleton.

The six incident four-faces give total score at least zero for each
low three-face: they must cover 27 or at least 20 points externally,
respectively, and for a singleton the internal word gives one more
output in each of the six faces.

Conversely the score of a four-face containing g words is at most
20g − 88. The nontrivial cases have at least two directions with two
low slices each. We bound duplicate outputs by considering a central
plane, or a line and words with just one deviation from that line.
Summing gives 20|C| ≥ 88 · 3⁵. No search or numerical oracle is used.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringNineMatches

/-! ## Definitions

A low slice contains at most one word of the code. The map to a slice
identifies projected points already covered by its own codeword with
one distinguished value. The drop in cardinality is the local loss.
-/

section

abbrev I := Fin 9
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
    ((3 + if (slice S i a).card = 0 then (1 : ℤ) else 0) *
      ((S.card : ℤ) - 5 - loss S i a) + 2)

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

theorem out_near {u x : W} {S : Finset W} {i j : I} {a : A}
    (hu : u ∈ S) (ui : u i = a)
    (he : ∀ t, t ≠ i → t ≠ j → x t = u t) : output S i a x = none := by
  unfold output
  dsimp only
  rw [ite_eq_left]
  refine ⟨u, mem_slice.mpr ⟨hu, ui⟩, ?_⟩
  apply (card_le_card (t := ({j} : Finset I)) ?_).trans
  · simp
  intro z hz
  simp only [mem_filter, mem_univ, true_and] at hz
  simp only [mem_singleton]
  by_contra hj
  apply hz
  by_cases h : z = i
  · simp [h, ui]
  · simpa [h] using he z h hj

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

theorem out_agree (h : Inside {i, j, k, l} S) {x u : W}
    (hx : x ∈ S) (hu : u ∈ S) (ui : u i = a)
    (hk : x k = u k) (hl : x l = u l) : output S i a x = none := by
  apply out_near (j:=j) hu ui
  intro t h₁ h₂
  by_cases e : t = k
  · exact e.symm ▸ hk
  by_cases f : t = l
  · exact f.symm ▸ hl
  exact h _ hx _ hu t (by simp [e, f, h₁, h₂])

theorem low_cap (hg : 5 ≤ S.card) (i : I) : (low S i).card ≤ 2 := by
  have el : (low S i).card ≤ 3 := by simpa using (card_le_univ (low S i))
  by_contra! bad
  have h : low S i = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have he : S.card ≤ ∑ _ : A, 1 := by
    rw [← slice_sum S i]
    exact sum_le_sum fun u _ => mem_low.mp (by rw [h]; simp)
  simp at he
  omega

/-- In a direction with two low layers, the heavy symbol is unique. -/
theorem main_value (hi : (low S i).card = 2) :
    ∃ a, low S i = univ.erase a := by
  obtain ⟨a, ha⟩ : ∃ a : A, a ∉ low S i := by
    by_contra! bad
    have hh : low S i = univ := eq_univ_of_forall bad
    simp [hh] at hi
  refine ⟨a, eq_of_subset_of_card_le (fun x hx =>
    mem_erase.mpr ⟨by rintro rfl; exact ha hx, mem_univ _⟩) ?_⟩
  simp [hi]

theorem slice_partition (S : Finset W) (i : I) (a : A) :
    (slice S i a).card + (S.filter fun x => x i ≠ a).card = S.card :=
  card_filter_add_card_filter_not _

def cost (S : Finset W) (i : I) : ℤ :=
  ∑ z ∈ low S i, loss S i z

theorem cost_nonneg (S : Finset W) (i : I) : 0 ≤ cost S i :=
  sum_nonneg fun _ _ => loss_nonneg _ _ _

theorem same_word (h : Inside {i, j, k, l} S) {x y : W} (hx : x ∈ S) (hy : y ∈ S)
    (ei : x i = y i) (ej : x j = y j) (ek : x k = y k) (el : x l = y l) :
    x = y := by
  funext t
  by_cases a : t = i
  · exact a.symm ▸ ei
  by_cases b : t = j
  · exact b.symm ▸ ej
  by_cases c : t = k
  · exact c.symm ▸ ek
  by_cases d : t = l
  · exact d.symm ▸ el
  exact h x hx y hy t (by simp [a, b, c, d])

end

/-! ## Occupied layers and the score in one direction -/

section

variable {S : Finset W} {i j k l : I} {a b c : A}

def missing (S : Finset W) (i : I) : Finset A :=
  univ.filter fun z => (slice S i z).card = 0

def occupied (S : Finset W) (i : I) : Finset A :=
  univ \ missing S i

theorem missing_low (S : Finset W) (i : I) : missing S i ⊆ low S i := by
  intro z hz
  rw [mem_low, (mem_filter.mp hz).2]
  decide

theorem empty_le (S : Finset W) (i : I) : (missing S i).card ≤ (low S i).card :=
  card_le_card (missing_low S i)

theorem occurrence {x : W} (hx : x ∈ S) (i : I) : x i ∈ occupied S i := by
  have he : 0 < (slice S i (x i)).card := card_pos.mpr ⟨x, mem_slice.mpr ⟨hx, rfl⟩⟩
  exact mem_sdiff.mpr ⟨mem_univ _, fun h => he.ne' (mem_filter.mp h).2⟩

theorem capacity (S : Finset W) (i : I) :
    (occupied S i).card + (missing S i).card = 3 := by
  simpa [occupied] using card_sdiff_add_card_eq_card (subset_univ (missing S i))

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

theorem outside (hi : low S i = univ.erase a) :
    (S.filter fun x => x i ≠ a).card + (missing S i).card = 2 := by
  have h : ∑ z ∈ low S i, ((slice S i z).card +
      (if (slice S i z).card = 0 then 1 else 0)) = ∑ _ ∈ low S i, 1 := by
    apply sum_congr rfl
    intro z hz
    have := mem_low.mp hz
    split <;> omega
  rw [sum_add_distrib, ← sum_filter] at h
  rw [filter_missing] at h
  unfold slice at h
  rw [sum_card_fiberwise_eq_card_filter S (low S i) (fun w => w i)] at h
  simpa [hi] using h

/-- Count all losses with the smaller of the two weights. -/
theorem score_le (S : Finset W) (i : I) :
    score S i ≤ (3 * ((low S i).card : ℤ) + (missing S i).card) * (S.card - (5 : ℤ))
      + 2 * (low S i).card - 3 * cost S i := by
  have h : score S i ≤ ∑ z ∈ low S i, ((3 * ((S.card : ℤ) - 5) +
      (if (slice S i z).card = 0 then (S.card : ℤ) - 5 else 0)) +
      2 - 3 * loss S i z) := by
    apply sum_le_sum
    intro z _
    have := loss_nonneg S i z
    split <;> norm_num <;> omega
  refine h.trans (le_of_eq ?_)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter]
  rw [filter_missing, ← mul_sum, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, cost]
  ring

theorem small_score (hg : S.card ≤ 4) (i : I) :
    score S i ≤ 5 * (S.card : ℤ) - 22 := by
  have h := score_le S i
  have hf := few_words S i
  have he := empty_le S i
  have hc := cost_nonneg S i
  have hcase : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcase with H|H|H|H|H <;> rw [H] at h <;> norm_num at h <;> omega

theorem light_score (hg : 5 ≤ S.card) (h : (low S i).card ≤ 1) :
    score S i ≤ 4 * ((S.card : ℤ) - 5) + 2 := by
  have he := empty_le S i
  have m := mul_le_mul_of_nonneg_right
    (show 3 * ((low S i).card : ℤ) + (missing S i).card ≤ 4 by omega)
    (show 0 ≤ (S.card : ℤ) - 5 by omega)
  have := score_le S i
  have := cost_nonneg S i
  omega

theorem regular_score (hg : 5 ≤ S.card) (i : I) :
    score S i ≤ 8 * ((S.card : ℤ) - 5) + 4 := by
  have he := empty_le S i
  have hl := low_cap hg i
  have m := mul_le_mul_of_nonneg_right
    (show 3 * ((low S i).card : ℤ) + (missing S i).card ≤ 8 by omega)
    (show 0 ≤ (S.card : ℤ) - 5 by omega)
  have := score_le S i
  have := cost_nonneg S i
  omega

end

/-! ## Two directions with two low slices

If there are at most five low slices the unweighted estimate is
enough. For six slices we use both directions transverse to a common
plane. Empty layers reduce the number of possible projection values.
-/

section

variable {S : Finset W} {i j k l : I} {a b c : A}

/-- Sum the four one-direction bounds and collect like terms. -/
theorem collect (S : Finset W) (i j k l : I) (r e : ℤ)
    (hr : ((low S i).card : ℤ) + (low S j).card + (low S k).card + (low S l).card = r)
    (he : ((missing S i).card : ℤ) + (missing S j).card + (missing S k).card +
      (missing S l).card = e) :
    score S i + score S j + score S k + score S l ≤
    (3 * r + e) * ((S.card : ℤ) - 5) + 2 * r - 3 * (cost S i + cost S j + cost S k + cost S l) := by
  subst r e
  refine (add_le_add (add_le_add (add_le_add (score_le S i)
    (score_le S j)) (score_le S k)) (score_le S l)).trans (le_of_eq ?_)
  ring

def centre (S : Finset W) (i : I) (a : A) (j : I) (b : A) : Finset W :=
  S.filter fun x => x i = a ∧ x j = b

@[simp] theorem mem_centre {x : W} :
    x ∈ centre S i a j b ↔ x ∈ S ∧ x i = a ∧ x j = b := mem_filter

theorem centre_comm (S : Finset W) (i : I) (a : A) (j : I) (b : A) :
    centre S i a j b = centre S j b i a := by
  ext; simp [and_comm]

theorem centre_partition (S : Finset W) (i : I) (a : A) (j : I) (b : A) :
    (centre S i a j b).card + ((slice S j b).filter fun x => x i ≠ a).card
      = (slice S j b).card := by
  have ht : centre S i a j b = (slice S j b).filter fun x => x i = a := by
    ext; simp [and_assoc, and_comm]
  rw [ht]
  exact card_filter_add_card_filter_not _

theorem plane_size (hi : low S i = univ.erase a) (hj : low S j = univ.erase b) :
    S.card + (missing S i).card + (missing S j).card ≤ (centre S i a j b).card + 4 := by
  have h := outside hi
  have h' := outside hj
  have u := slice_partition S j b
  have v := centre_partition S i a j b
  have w : ((slice S j b).filter fun x => x i ≠ a).card ≤
      (S.filter fun x => x i ≠ a).card := by
    apply card_le_card
    intro t ht
    simp at ht ⊢
    exact ⟨ht.1.1, ht.2⟩
  omega

theorem plane_cost (h : Inside {k, i, j, l} S) (a b : A)
    (hk : (low S k).card = 1) :
    ((centre S i a j b).card : ℤ) - 3 + (missing S l).card ≤ cost S k := by
  obtain ⟨u, hu⟩ := card_eq_one.mp hk
  let P := centre S i a j b
  have sub : P ⊆ S := fun _ ht => (mem_centre.mp ht).1
  have hp : (P.image (output S k u)).card ≤ (occupied S l).card := by
    apply account (fun x => x l) (fun _ hx => occurrence (sub hx) l)
    intro x hx y hy he
    obtain ⟨_, xi, xj⟩ := mem_centre.mp hx
    obtain ⟨_, yi, yj⟩ := mem_centre.mp hy
    exact same_out h sub x hx y hy (xi.trans yi.symm) (xj.trans yj.symm) he
  have q : ((centre S i a j b).card : ℤ) - (occupied S l).card ≤ loss S k u :=
    loss_on sub hp
  have := capacity S l
  rw [cost, hu, sum_singleton]
  omega

theorem double_case (h : Inside {i, j, k, l} S) (hg : 5 ≤ S.card)
    (hi : (low S i).card = 2) (hj : (low S j).card = 2)
    (hk : (low S k).card ≤ 1) (hl : (low S l).card ≤ 1) :
    score S i + score S j + score S k + score S l ≤ 20 * (S.card : ℤ) - 88 := by
  let e := ((missing S i).card : ℤ) + (missing S j).card + (missing S k).card +
    (missing S l).card
  let r := ((low S i).card : ℤ) + (low S j).card + (low S k).card + (low S l).card
  have er : e ≤ r := by
    unfold e r
    have := empty_le S i
    have := empty_le S j
    have := empty_le S k
    have := empty_le S l
    omega
  have hr : r ≤ 6 := by unfold r; omega
  have ds := collect S i j k l r e rfl rfl
  have ci := cost_nonneg S i
  have cj := cost_nonneg S j
  have ck := cost_nonneg S k
  have cl := cost_nonneg S l
  by_cases he : 3 * r + e ≤ 20
  · have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ (S.card : ℤ) - 5 by omega)
    omega
  have hm := mul_le_mul_of_nonneg_right (show 3 * r + e ≤ 24 by omega)
    (show 0 ≤ (S.card : ℤ) - 5 by omega)
  have hr' : r = 6 := by omega
  unfold r at hr'
  obtain ⟨a, ha⟩ := main_value hi
  obtain ⟨b, hb⟩ := main_value hj
  have hk' : Inside {k, i, j, l} S := by
    simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have hl' : Inside {l, i, j, k} S := by
    simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have hp := plane_size ha hb
  have pc := plane_cost hk' a b (by omega)
  have pd := plane_cost hl' a b (by omega)
  have := empty_le S k
  have := empty_le S l
  have ee : 3 ≤ e := by omega
  unfold e at ee
  omega

end

/-! ## Three or more directions with two low slices

Write q for the number of words on the line where all three
distinguished coordinates take their heavy values. Words differing
from this line in just direction i have distinct low symbols in that
direction. Each of their corresponding losses counts all q words on
the line, and the other words departing only in direction i.
-/

section

variable {S T : Finset W} {i j k l : I} {a b c d : A}

def axis (i : I) (a : A) (j : I) (b : A) (k : I) (c : A) : W → Prop :=
  fun x => x i = a ∧ x j = b ∧ x k = c

instance (x : W) : Decidable (axis i a j b k c x) := by unfold axis; infer_instance

def line (S : Finset W) (i : I) (a : A) (j : I) (b : A) (k : I) (c : A) : Finset W :=
  S.filter (axis i a j b k c)

@[simp] theorem mem_line {x : W} :
    x ∈ line S i a j b k c ↔ x ∈ S ∧ x i = a ∧ x j = b ∧ x k = c := mem_filter

theorem line_inj (h : Inside {i, j, k, l} S) :
    Set.InjOn (fun x : W => x l) ↑(line S i a j b k c) := by
  intro x hx y hy e
  obtain ⟨hx, xi, xj, xk⟩ := mem_line.mp hx
  obtain ⟨hy, yi, yj, yk⟩ := mem_line.mp hy
  exact same_word h hx hy (xi.trans yi.symm) (xj.trans yj.symm) (xk.trans yk.symm) e

theorem line_size (h : Inside {i, j, k, l} S) (a b c : A) :
    (line S i a j b k c).card + (missing S l).card ≤ 3 := by
  have hs : (line S i a j b k c).image (fun x => x l) ⊆ occupied S l := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact occurrence (mem_line.mp hx).1 l
  have hc := card_le_card hs
  rw [card_image_of_injOn (line_inj h)] at hc
  have := capacity S l
  omega

theorem line_cost (h : Inside {l, i, j, k} S) (a b c : A) :
    ((low S l).card : ℤ) * ((line S i a j b k c).card - (1 : ℤ)) ≤ cost S l := by
  let L := line S i a j b k c
  have hs : L ⊆ S := fun _ hx => (mem_line.mp hx).1
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro z _
  have he : (L.image (output S l z)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨_, ui, uj, uk⟩ := mem_line.mp hu
    obtain ⟨_, vi, vj, vk⟩ := mem_line.mp hv
    exact same_out h hs u hu v hv (ui.trans vi.symm) (uj.trans vj.symm) (uk.trans vk.symm)
  simpa [L] using loss_on hs he

def single (S : Finset W) (i : I) (a : A) (j : I) (b : A) (k : I) (c : A) : Finset W :=
  S.filter fun x => x i ≠ a ∧ x j = b ∧ x k = c

@[simp] theorem mem_single {x : W} :
    x ∈ single S i a j b k c ↔ x ∈ S ∧ x i ≠ a ∧ x j = b ∧ x k = c := mem_filter

theorem single_cost (h : Inside {i, j, k, l} S) (hi : low S i = univ.erase a) (b c : A) :
    let q := ((line S i a j b k c).card : ℤ)
    let s := ((single S i a j b k c).card : ℤ)
    s * q ≤ cost S i ∧ 2 * (s - 1) ≤ cost S i := by
  let P := centre S j b k c
  let R := single S i a j b k c
  let L := line S i a j b k c
  have eq : L.card + R.card = P.card := by
    have h₁ : L = P.filter (fun x => x i = a) := by
      ext; simp [L, P, and_assoc, and_comm]
    have h₂ : R = P.filter (fun x => x i ≠ a) := by
      ext; simp [R, P, and_assoc, and_left_comm, and_comm]
    rw [h₁, h₂]
    exact card_filter_add_card_filter_not _
  let f := fun x : W => x i
  have hil : ∀ x ∈ R, x i ∈ low S i := by
    intro x hx
    rw [hi]
    exact mem_erase.mpr ⟨(mem_single.mp hx).2.1, mem_univ _⟩
  have inj : Set.InjOn f ↑R := by
    intro x hx y hy e
    exact card_le_one_iff.mp (mem_low.mp (hil x hx))
      (mem_slice.mpr ⟨(mem_single.mp hx).1, rfl⟩)
      (mem_slice.mpr ⟨(mem_single.mp hy).1, Eq.symm e⟩)
  have sub : R.image f ⊆ low S i := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact hil _ hx
  have size := card_le_card sub
  rw [card_image_of_injOn inj, hi] at size
  simp at size
  have bound : ∀ x ∈ R, (P.card : ℤ) - 1 ≤ loss S i (f x) := by
    intro x hx
    obtain ⟨hs, _, xj, xk⟩ := mem_single.mp hx
    have h' : Inside {i, l, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have ho : (P.image (output S i (f x))).card ≤ 1 := by
      have he : ∀ z ∈ P.image (output S i (f x)), z = none := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        obtain ⟨hy, yj, yk⟩ := mem_centre.mp hy
        exact out_agree h' hy hs rfl (yj.trans xj.symm) (yk.trans xk.symm)
      exact card_le_one_iff.mpr fun {_ _} hu hv => (he _ hu).trans (he _ hv).symm
    simpa using loss_on (S:=S) (fun y hy => (mem_centre.mp hy).1) ho
  have price : (R.card : ℤ) * (P.card - (1 : ℤ)) ≤ cost S i := by
    calc
      _ = ∑ _ ∈ R, ((P.card : ℤ) - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ R, loss S i (f x) := sum_le_sum bound
      _ = ∑ z ∈ R.image f, loss S i z := by rw [sum_image inj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => loss_nonneg _ _ _
  change (R.card : ℤ) * L.card ≤ cost S i ∧ 2 * ((R.card : ℤ) - 1) ≤ cost S i
  have cases : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases cases with H|H|H <;> rw [H] at price ⊢ <;> norm_num at price ⊢ <;> omega

/-- Count the coordinates off their main symbols. A word off the line
is counted at least twice unless it leaves in a single direction. -/
theorem departures (hi : low S i = univ.erase a) (hj : low S j = univ.erase b)
    (hk : low S k = univ.erase c) :
    let q := (line S i a j b k c).card
    let s := (single S i a j b k c).card + (single S j b i a k c).card +
      (single S k c i a j b).card
    let e := (missing S i).card + (missing S j).card + (missing S k).card
    S.card + e ≤ q + 6 ∧ 2 * S.card + e ≤ 2 * q + 6 + s := by
  let u := fun (r : I) (d : A) (x : W) => if x r ≠ d then 1 else 0
  have hu (r : I) (d : A) : ∑ x ∈ S, u r d x = (S.filter fun x => x r ≠ d).card := by
    unfold u
    rw [← sum_filter]
    simp
  let z := fun x => u i a x + u j b x + u k c x
  have hz : ∑ x ∈ S, z x = (S.filter fun x => x i ≠ a).card +
      (S.filter fun x => x j ≠ b).card + (S.filter fun x => x k ≠ c).card := by
    simp only [z, sum_add_distrib, hu]
  let v := fun (r : I) (d : A) (t : I) (e : A) (m : I) (f : A) (x : W) =>
    if x r ≠ d ∧ x t = e ∧ x m = f then 1 else 0
  have hv (r t m : I) (d e f : A) :
      ∑ x ∈ S, v r d t e m f x = (single S r d t e m f).card := by
    simp [v, single]
  let w := fun x => if axis i a j b k c x then 1 else 0
  have hw : ∑ x ∈ S, w x = (line S i a j b k c).card := by
    simp [w, line]
  have cnt : ∑ _ ∈ S, 1 ≤ ∑ x ∈ S, (w x + z x) := by
    apply sum_le_sum
    intro x _
    by_cases h₁ : x i = a <;> by_cases h₂ : x j = b <;> by_cases h₃ : x k = c <;>
      simp [w, z, u, axis, h₁, h₂, h₃]
  have cnt' : ∑ _ ∈ S, 2 ≤ ∑ x ∈ S,
      (2 * w x + z x + v i a j b k c x + v j b i a k c x + v k c i a j b x) := by
    apply sum_le_sum
    intro x _
    by_cases h₁ : x i = a <;> by_cases h₂ : x j = b <;> by_cases h₃ : x k = c <;>
      simp [w, z, u, v, axis, h₁, h₂, h₃]
  simp only [sum_add_distrib, ← mul_sum, hw, hz, hv, sum_const, smul_eq_mul] at cnt cnt'
  have := outside hi
  have := outside hj
  have := outside hk
  dsimp only
  omega

end

/-! ## The local inequality

With three distinguished directions, g is at most nine. The following
small arithmetic lemma separates the counting argument from the two
bounded integer variables g and q.
-/

section

set_option maxHeartbeats 800000 in
theorem triples_arithmetic {g q s e r v t u : ℤ}
    (hg : 5 ≤ g) (hq : 0 ≤ q) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hr : 0 ≤ r) (hrr : r ≤ 2) (hv : 0 ≤ v) (hvr : v ≤ r)
    (hqv : q + v ≤ 3) (hge : g + e ≤ q + 6)
    (hgs : 2 * g + e ≤ 2 * q + 6 + s)
    (ht : s * q ≤ t) (htt : 2 * (s - 3) ≤ t)
    (hu : r * (q - 1) ≤ u) (huu : 0 ≤ u) :
    (3 * (6 + r) + (e + v)) * (g - 5) + 2 * (6 + r) - 3 * (t + u) ≤ 20 * g - 88 := by
  have gs : g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 := by omega
  have qs : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases gs with H|H|H|H|H <;> subst g <;> rcases qs with H|H|H|H <;>
    subst q <;> norm_num at ht hu ⊢ <;> omega

theorem triple_case {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S)
    (hg : 5 ≤ S.card) (hi : (low S i).card = 2)
    (hj : (low S j).card = 2) (hk : (low S k).card = 2) :
    score S i + score S j + score S k + score S l ≤ 20 * (S.card : ℤ) - 88 := by
  obtain ⟨a, ha⟩ := main_value hi
  obtain ⟨b, hb⟩ := main_value hj
  obtain ⟨c, hc⟩ := main_value hk
  have h₁ : Inside {j, i, k, l} S := by
    simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₂ : Inside {k, i, j, l} S := by
    simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₃ : Inside {l, i, j, k} S := by
    simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have e₁ : line S i a j b k c = line S j b i a k c := by
    ext; simp [and_left_comm]
  have e₂ : line S i a j b k c = line S k c i a j b := by
    ext; simp [and_assoc, and_comm]
  have ci := single_cost h ha b c
  have cj := single_cost h₁ hb a c
  have ck := single_cost h₂ hc a b
  dsimp only at ci cj ck
  rw [← e₁] at cj
  rw [← e₂] at ck
  have de := departures ha hb hc
  dsimp only at de
  have sz := line_size h a b c
  have hl := low_cap hg l
  have hv := empty_le S l
  let s := ((single S i a j b k c).card : ℤ) + (single S j b i a k c).card +
    (single S k c i a j b).card
  let e := ((missing S i).card : ℤ) + (missing S j).card + (missing S k).card
  refine (collect S i j k l (6 + (low S l).card) (e + (missing S l).card)
    (by omega) rfl).trans ?_
  apply triples_arithmetic (s:=s) (q:=((line S i a j b k c).card : ℤ))
  · omega
  · omega
  · unfold s; omega
  · unfold e; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold e; omega
  · unfold e s; omega
  · simp only [s, add_mul]
    omega
  · unfold s; omega
  · exact line_cost h₃ a b c
  · exact cost_nonneg S l

end

/-! ## Assembly of the local estimate -/

section

theorem two_heavy {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S)
    (hg : 5 ≤ S.card) (hi : (low S i).card = 2) (hj : (low S j).card = 2) :
    score S i + score S j + score S k + score S l ≤ 20 * (S.card : ℤ) - 88 := by
  by_cases ek : (low S k).card = 2
  · exact triple_case h hg hi hj ek
  by_cases el : (low S l).card = 2
  · have hl : Inside {i, j, l, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have z := triple_case hl hg hi hj el
    omega
  have ku := low_cap hg k
  have lu := low_cap hg l
  exact double_case h hg hi hj (by omega) (by omega)

theorem four_scores {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S)
    (hg : 5 ≤ S.card) (hi : (low S i).card = 2) :
    score S i + score S j + score S k + score S l ≤ 20 * (S.card : ℤ) - 88 := by
  by_cases ej : (low S j).card = 2
  · exact two_heavy h hg hi ej
  by_cases ek : (low S k).card = 2
  · have hh : Inside {i, k, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have p := two_heavy hh hg hi ek
    omega
  by_cases el : (low S l).card = 2
  · have hh : Inside {i, l, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have p := two_heavy hh hg hi el
    omega
  have hj := low_cap hg j
  have hk := low_cap hg k
  have hl := low_cap hg l
  have di := regular_score hg i
  have dj := light_score hg (i:=j) (by omega)
  have dk := light_score hg (i:=k) (by omega)
  have dl := light_score hg (i:=l) (by omega)
  omega

theorem face_bound (F : Finset I) (S : Finset W) (hc : F.card = 4) (h : Inside F S) :
    ∑ i ∈ F, score S i ≤ 20 * (S.card : ℤ) - 88 := by
  by_cases heavy : 5 ≤ S.card ∧ ∃ i ∈ F, (low S i).card = 2
  · obtain ⟨hg, i, hi, he⟩ := heavy
    obtain ⟨j, k, l, hjk, hjl, hkl, h₁⟩ := card_eq_three.mp
      (show (F.erase i).card = 3 by rw [card_erase_of_mem hi, hc])
    have h₂ : F = {i, j, k, l} := by rw [← h₁, insert_erase hi]
    have h₃ : i ∉ ({j, k, l} : Finset I) := by rw [← h₁]; simp
    have h₄ : j ∉ ({k, l} : Finset I) := by simp [hjk, hjl]
    rw [h₂, sum_insert h₃, sum_insert h₄, sum_pair hkl, ← add_assoc, ← add_assoc]
    rw [h₂] at h
    exact four_scores h hg he
  have hs : ∀ i ∈ F, score S i ≤ 5 * (S.card : ℤ) - 22 := by
    intro i hi
    by_cases hg : S.card ≤ 4
    · exact small_score hg i
    have he : (low S i).card ≠ 2 := fun e => heavy ⟨by omega, i, hi, e⟩
    have hb := low_cap (show 5 ≤ S.card by omega) i
    have := light_score (S:=S) (i:=i) (by omega) (by omega)
    omega
  have hsum := sum_le_sum hs
  rw [sum_const, hc, nsmul_eq_mul] at hsum
  omega

end

/-! ## Counting incident faces

A face is represented by its set of free coordinates and any word on it.
The representation has constant multiplicity for each dimension.
-/

section

private def tile (F : Finset I) (x : W) : Finset W :=
  univ.filter fun y => ∀ j, j ∉ F → y j = x j

private theorem mem_tile {F : Finset I} {x y : W} :
    y ∈ tile F x ↔ ∀ j, j ∉ F → y j = x j := by
  simp [tile]

private theorem tile_card (F : Finset I) (x : W) : (tile F x).card = 3 ^ F.card := by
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

private def sectionCode (C : Finset W) (F : Finset I) (x : W) : Finset W :=
  C.filter fun c => c ∈ tile F x

private theorem mem_section {C : Finset W} {F : Finset I} {x c : W} :
    c ∈ sectionCode C F x ↔ c ∈ C ∧ ∀ j, j ∉ F → c j = x j := by
  rw [sectionCode, mem_filter, mem_tile]

private theorem section_inside (C : Finset W) (F : Finset I) (x : W) :
    Inside F (sectionCode C F x) := by
  intro c hc d hd j hj
  exact ((mem_section.mp hc).2 j hj).trans ((mem_section.mp hd).2 j hj).symm

private theorem section_swap {i : I} {F : Finset I} (hi : i ∈ F)
    (C : Finset W) (x : W) (a : A) :
    sectionCode C F (Function.update x i a) = sectionCode C F x := by
  ext c
  rw [mem_section, mem_section]
  have e : ∀ j, j ∉ F → Function.update x i a j = x j :=
    fun j hj => Function.update_of_ne (fun (h : j = i) => hj (h.symm ▸ hi)) _ _
  constructor <;> rintro ⟨hc, h⟩
  · exact ⟨hc, fun j hj => (h j hj).trans (e j hj)⟩
  · exact ⟨hc, fun j hj => (h j hj).trans (e j hj).symm⟩

private theorem section_slice (C : Finset W) (x : W) {J : Finset I} {i : I}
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

private theorem section_sum (C : Finset W) (F : Finset I) :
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
private def smallBall (J : Finset I) (u : W) : Finset W :=
  insert u (J.biUnion fun i => (univ.erase (u i)).image (Function.update u i))

private theorem ball_bound {J : Finset I} (hJ : J.card = 3) (u : W) :
    (smallBall J u).card ≤ 7 := by
  apply (card_insert_le _ _).trans
  have h : (J.biUnion fun i => (univ.erase (u i)).image (Function.update u i)).card
      ≤ ∑ _ ∈ J, 2 := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [A]
  simp only [sum_const, hJ, smul_eq_mul] at h
  omega

private theorem unique_change {y u : W} (hd : hammingDist y u ≤ 1)
    {i : I} (hi : y i ≠ u i) : ∀ j, j ≠ i → y j = u j := by
  intro j hj
  by_contra h
  exact hj (card_le_one_iff.mp hd (mem_filter.mpr ⟨mem_univ j, h⟩)
    (mem_filter.mpr ⟨mem_univ i, hi⟩))

private theorem in_ball {J : Finset I} {x y u : W}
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

private def oldPoints (C : Finset W) (J : Finset I) (x : W) : Finset W :=
  (sectionCode C J x).biUnion (smallBall J)

private theorem old_bound (C : Finset W) {J : Finset I} (hJ : J.card = 3) (x : W) :
    (oldPoints C J x).card ≤ (sectionCode C J x).card * 7 := by
  unfold oldPoints
  apply card_biUnion_le.trans
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := sectionCode C J x) (fun u _ => ball_bound hJ u))

private def projected (C : Finset W) (J : Finset I) (x : W) (i : I) : Finset (Option W) :=
  let S := sectionCode C (insert i J) x
  S.image (output S i (x i))

private def fresh (C : Finset W) (J : Finset I) (x : W) (i : I) : Finset (Option W) :=
  (projected C J x i).erase none

private theorem fresh_bound (C : Finset W) {J : Finset I} (x : W) {i : I}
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
private theorem fresh_cover {C : Finset W}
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

private theorem fixed_directions {J : Finset I} (hJ : J.card = 3) :
    (univ \ J).card = 6 := by
  rw [card_sdiff_of_subset (subset_univ _), hJ, card_univ]
  simp [I]

private theorem projected_sum {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) {J : Finset I} (hJ : J.card = 3)
    (x : W) (hm : (sectionCode C J x).card ≤ 1) :
    27 ≤ (∑ i ∈ univ \ J, (projected C J x i).card) + (sectionCode C J x).card := by
  have hb := (card_le_card (fresh_cover cov J x)).trans (card_union_le _ _)
  rw [card_image_of_injective _ (Option.some_injective W),
      card_image_of_injective _ (Option.some_injective W), tile_card, hJ] at hb
  have ho := old_bound C hJ x
  have hsum : (∑ i ∈ univ \ J, ((fresh C J x i).card + (sectionCode C J x).card)) ≤
      ∑ i ∈ univ \ J, (projected C J x i).card :=
    sum_le_sum fun _ hi => fresh_bound C x (mem_sdiff.mp hi).2 hm
  rw [sum_add_distrib, sum_const, fixed_directions hJ, smul_eq_mul] at hsum
  have hbi : ((univ \ J).biUnion (fresh C J x)).card ≤
      ∑ i ∈ univ \ J, (fresh C J x i).card := card_biUnion_le
  omega

/-- A single summand of the face score, including the zero contribution
of a slice containing more than one codeword. -/
private def charge (S : Finset W) (i : I) (a : A) : ℤ :=
  if (slice S i a).card ≤ 1 then
    (3 + if (slice S i a).card = 0 then (1 : ℤ) else 0) *
    (((S.image (output S i a)).card : ℤ) - 5) + 2 else 0

private theorem score_eq (S : Finset W) (i : I) :
    score S i = ∑ a, charge S i a := by
  rw [score, low, sum_filter]
  apply sum_congr rfl
  intro a _
  unfold charge loss
  split_ifs <;> norm_num

private theorem charge_sum {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {J : Finset I} (hJ : J.card = 3) (x : W) :
    0 ≤ ∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i) := by
  have e : (∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i)) =
      ∑ i ∈ univ \ J, (if (sectionCode C J x).card ≤ 1 then
        (3 + if (sectionCode C J x).card = 0 then (1 : ℤ) else 0) *
        (((projected C J x i).card : ℤ) - 5) + 2 else 0) := by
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
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← Nat.cast_sum, sum_const,
        sum_const, fixed_directions hJ, nsmul_eq_mul, nsmul_eq_mul]
      omega
  · simp [hm]

private def swapSymbol (i : I) : W × A ≃ W × A where
  toFun t := (Function.update t.1 i t.2, t.1 i)
  invFun t := (Function.update t.1 i t.2, t.1 i)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

/-- Swapping a root symbol with the slice label leaves the four-face
unchanged. Consequently every root-indexed summand occurs three times. -/
private theorem score_sum (C : Finset W) {F : Finset I} {i : I} (hi : i ∈ F) :
    ∑ x : W, score (sectionCode C F x) i =
      3 * ∑ x : W, charge (sectionCode C F x) i (x i) := by
  have e := (swapSymbol i).sum_comp
    (fun t : W × A => charge (sectionCode C F t.1) i t.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [swapSymbol, Equiv.coe_fn_mk, section_swap hi, sum_const, card_univ,
    nsmul_eq_mul, ← score_eq] at e
  rw [mul_sum]
  simpa [A] using e.symm

private def directions (d : ℕ) : Finset (Finset I) := powersetCard d univ

private theorem mem_directions {d : ℕ} {F : Finset I} :
    F ∈ directions d ↔ F.card = d := by
  simp [directions]

set_option maxRecDepth 4096 in
/-- Count incidences by either a four-face with one free direction marked,
or a three-face with one fixed direction marked. -/
private theorem reindex (f : Finset I → I → ℤ) :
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

private theorem scores_nonneg {C : Finset W} (cov : CoveringCode.IsCovering 1 C) :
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
public theorem lower_9_1 : LeapsInBounds.CoveringCode.LowerBound 3 9 1 1070 := by
  intro C cov
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W, (20 * ((sectionCode C F x).card : ℤ) - 88) :=
    (scores_nonneg cov).trans (sum_le_sum fun F hF =>
      sum_le_sum fun x _ => face_bound F _ (mem_directions.mp hF) (section_inside C F x))
  have hw : (univ : Finset W).card = 19683 := by
    rw [card_univ, Fintype.card_fun]
    simp [I, A]
  have hF : (directions 4).card = 126 := by
    rw [directions, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W, (20 * ((sectionCode C F x).card : ℤ) - 88)) =
      ∑ _ ∈ directions 4, (20 * ((C.card : ℤ) * 81) - 19683 * 88) := by
    apply sum_congr rfl
    intro F h
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, section_sum, mem_directions.mp h,
      sum_const, hw, nsmul_eq_mul]
    simp
  rw [e, sum_const, hF, nsmul_eq_mul] at hu
  omega

end

end LeapsInBounds.Proofs.TernaryCoveringNineMatches
