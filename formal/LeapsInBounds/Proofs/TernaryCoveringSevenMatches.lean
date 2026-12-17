module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# At least 162 words are needed to cover the ternary seven-cube

A three-face with at most one codeword is called low, as in the argument
of Haas (2007). Consider the four four-faces containing a low three-face.
Project each of their codes onto the three-face, identifying all points
already covered internally with a single value. The sum of the four
image sizes is at least 24. Indeed, if there is an internal word, its
ball accounts for at most seven points, and all four images include
the distinguished value. If there is none, all 27 points must appear.

Subtract six from each image size. The sum over all low slices in a
four-face with g words is at most 4(g − 6), by the local inequality
`face_bound`. The key is to charge losses when a direction has two low
slices. The common heavy layers of two such directions have little
room for distinct projections. In the case of just one such direction,
failure would force a binary kernel of size four with full projections.

Double counting now gives nonnegative average g − 6, hence at least
6 × 27 = 162 words. We work with finite sets throughout.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringSevenMatches

/-! ## Basic definitions

A low slice contains at most one word of the code. The map to a slice
identifies projected points already covered by its own codeword with
one distinguished value. The drop in cardinality is the local loss.
-/

section

abbrev I := Fin 7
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
  ∑ a ∈ low S i, ((S.card : ℤ) - 6 - loss S i a)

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

/-! ## Projection bounds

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

theorem collapse {u : W} (hu : u ∈ S) (ui : u i = a) (h : T ⊆ S)
    (hm : u ∉ T) (hc : ∀ x ∈ T, output S i a x = none) :
    (T.card : ℤ) ≤ loss S i a := by
  have hb : ((insert u T).image (output S i a)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    have he : ∀ z ∈ (insert u T).image (output S i a), z = none := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      rcases mem_insert.mp hx with rfl|hxt
      · exact output_self hu ui
      · exact hc x hxt
    exact fun _ _ h₁ h₂ => (he _ h₁).trans (he _ h₂).symm
  have ha := loss_on (insert_subset hu h) hb
  rw [card_insert_of_notMem hm] at ha
  omega

theorem loss_pair {x u : W} (hu : u ∈ S) (ui : u i = a) (hx : x ∈ S)
    (hne : u ≠ x) (hc : output S i a x = none) :
    1 ≤ loss S i a := by
  have h := collapse (T:={x}) hu ui (by simpa using hx)
    (by simpa using hne) (by simpa using hc)
  simpa using h

theorem low_cap (hg : 6 < S.card) (i : I) : (low S i).card ≤ 2 := by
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

theorem outside_cap (hi : low S i = univ.erase a) :
    (S.filter fun x => x i ≠ a).card ≤ 2 := by
  have h : ∑ z ∈ low S i, (slice S i z).card ≤ ∑ _ ∈ low S i, 1 :=
    sum_le_sum fun _ hz => mem_low.mp hz
  unfold slice at h
  rw [sum_card_fiberwise_eq_card_filter S (low S i) (fun w => w i)] at h
  simpa [hi] using h

theorem slice_partition (S : Finset W) (i : I) (a : A) :
    (slice S i a).card + (S.filter fun x => x i ≠ a).card = S.card :=
  card_filter_add_card_filter_not _

theorem score_expand (S : Finset W) (i : I) :
    score S i = (low S i).card * ((S.card : ℤ) - 6) -
      ∑ z ∈ low S i, loss S i z := by
  simp [score, sum_sub_distrib, mul_sub]

theorem score_le (S : Finset W) (i : I) :
    score S i ≤ (low S i).card * ((S.card : ℤ) - 6) := by
  rw [score_expand]
  exact sub_le_self _ (sum_nonneg fun z _ => loss_nonneg S i z)

theorem project_three (h : Inside {i, j, k, l} S)
    (hT : T ⊆ S) (hs : ∀ x ∈ T, x j = b ∧ x k = c) (a : A) :
    (T.card : ℤ) - 3 ≤ loss S i a := by
  apply loss_on hT
  have hbound : (T.image (output S i a)).card ≤ (univ : Finset A).card :=
    account (fun x => x l) (fun _ _ => mem_univ _) fun x hx y hy he =>
      same_out h hT x hx y hy ((hs x hx).1.trans (hs y hy).1.symm)
        ((hs x hx).2.trans (hs y hy).2.symm) he
  simpa using hbound

end

/-! ## Two concentrated directions

Keep the common part of two heavy layers. The other low layers cost
at most one unit each. In the boundary case the two exceptional words
in each heavy direction provide two further losses.
-/

section

variable {S T : Finset W} {i j k l : I} {a b c : A}

theorem third (a b x y : A) (h : a ≠ b) (h₁ : x ≠ a) (h₂ : x ≠ b)
    (h₃ : y ≠ a) (h₄ : y ≠ b) : x = y := by
  revert a b x y
  decide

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

theorem centre_bound (hi : low S i = univ.erase a) (hj : low S j = univ.erase b) :
    S.card ≤ (centre S i a j b).card + 4 := by
  have h := outside_cap hi
  have h' := outside_cap hj
  have u := slice_partition S j b
  have v := centre_partition S i a j b
  have w : ((slice S j b).filter fun x => x i ≠ a).card ≤
      (S.filter fun x => x i ≠ a).card := by
    apply card_le_card
    intro t ht
    simp at ht ⊢
    exact ⟨ht.1.1, ht.2⟩
  omega

theorem near_count (h : Inside {i, j, k, l} S)
    {u : W} (hu : u ∈ S) (hi : u i ≠ a) (hj : u j = b) :
    (((centre S i a j b).filter fun x => x k = u k ∨ x l = u l).card : ℤ)
      ≤ loss S i (u i) := by
  refine collapse hu rfl (fun x hx => (mem_centre.mp (mem_filter.mp hx).1).1)
    (by simp [hi]) ?_
  intro x hx
  obtain ⟨hx, e⟩ := mem_filter.mp hx
  obtain ⟨hs, _, xj⟩ := mem_centre.mp hx
  rcases e with e|e
  · have hm : Inside {i, l, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    exact out_agree hm hs hu rfl (xj.trans hj.symm) e
  · have hm : Inside {i, k, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    exact out_agree hm hs hu rfl (xj.trans hj.symm) e

theorem two_near (h : Inside {i, j, k, l} S) (ht : 3 ≤ (centre S i a j b).card)
    {u v : W} (hu : u ∈ S) (hv : v ∈ S) (hne : u i ≠ v i)
    (hui : u i ≠ a) (hvi : v i ≠ a) (huj : u j = b) (hvj : v j = b) :
    2 ≤ loss S i (u i) + loss S i (v i) := by
  have huv : u ≠ v := fun e => hne (congrFun e i)
  have hm : Inside {i, l, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have hn : Inside {i, k, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₀ := hvj.trans huj.symm
  by_cases hk : v k = u k
  · have l₁ := loss_pair hu rfl hv huv (out_agree hm hv hu rfl h₀ hk)
    have l₂ := loss_pair hv rfl hu huv.symm (out_agree hm hu hv rfl h₀.symm hk.symm)
    omega
  by_cases hl : v l = u l
  · have l₁ := loss_pair hu rfl hv huv (out_agree hn hv hu rfl h₀ hl)
    have l₂ := loss_pair hv rfl hu huv.symm (out_agree hn hu hv rfl h₀.symm hl.symm)
    omega
  let core := centre S i a j b
  let N := fun z : W => core.filter fun x => x k = z k ∨ x l = z l
  have h₁ : ((N u).card : ℤ) ≤ loss S i (u i) := near_count h hu hui huj
  have h₂ : ((N v).card : ℤ) ≤ loss S i (v i) := near_count h hv hvi hvj
  have h₃ : (core \ (N u ∪ N v)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hxx, hx⟩ := mem_sdiff.mp hx
    obtain ⟨hyy, hy⟩ := mem_sdiff.mp hy
    simp only [N, mem_union, mem_filter, hxx, hyy, true_and, not_or] at hx hy
    have hx' := hx
    have hy' := hy
    have hx := mem_centre.mp hxx
    have hy := mem_centre.mp hyy
    funext z
    have hd : x i = y i := hx.2.1.trans hy.2.1.symm
    have he : x j = y j := hx.2.2.trans hy.2.2.symm
    by_cases zi : z = i
    · exact zi.symm ▸ hd
    by_cases zj : z = j
    · exact zj.symm ▸ he
    by_cases zk : z = k
    · subst z
      exact third (v k) (u k) _ _ hk hx'.2.1 hx'.1.1 hy'.2.1 hy'.1.1
    by_cases zl : z = l
    · subst z
      exact third (v l) (u l) _ _ hl hx'.2.2 hx'.1.2 hy'.2.2 hy'.1.2
    exact h x hx.1 y hy.1 z (by simp [zi, zj, zk, zl])
  have h₄ : N u ∪ N v ⊆ core := union_subset (filter_subset _ _) (filter_subset _ _)
  have h₅ := card_sdiff_add_card_eq_card h₄
  have h₆ := card_union_le (N u) (N v)
  change 3 ≤ core.card at ht
  omega

theorem double_bonus (h : Inside {i, j, k, l} S)
    (hi : low S i = univ.erase a) (hj : low S j = univ.erase b)
    (ht : 3 ≤ (centre S i a j b).card)
    (h4 : S.card = (centre S i a j b).card + 4) :
    score S i ≤ 2 * ((S.card : ℤ) - 6) - 2 := by
  let X := (slice S j b).filter fun x => x i ≠ a
  have hsub : X ⊆ (S.filter fun x => x i ≠ a) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_slice.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have hX : X.card = 2 := by
    have t₁ := outside_cap hj
    have t₂ := slice_partition S j b
    have t₃ := centre_partition S i a j b
    have t₄ := (card_le_card hsub).trans (outside_cap hi)
    change _ + X.card = _ at t₃
    omega
  obtain ⟨u, v, huv, hX⟩ := card_eq_two.mp hX
  have hu : u ∈ X := by simp [hX]
  have hv : v ∈ X := by simp [hX]
  obtain ⟨hun, hui⟩ := mem_filter.mp hu
  obtain ⟨hvn, hvi⟩ := mem_filter.mp hv
  obtain ⟨hu, huj⟩ := mem_slice.mp hun
  obtain ⟨hv, hvj⟩ := mem_slice.mp hvn
  have uLow : u i ∈ low S i := by rw [hi]; simp [hui]
  have vLow : v i ∈ low S i := by rw [hi]; simp [hvi]
  have hdiff : u i ≠ v i := by
    intro e
    have eq := card_le_one_iff.mp (mem_low.mp uLow)
      (mem_slice.mpr ⟨hu, rfl⟩) (mem_slice.mpr ⟨hv, e.symm⟩)
    exact huv eq
  have ht' := two_near h ht hu hv hdiff hui hvi huj hvj
  have e : low S i = {u i, v i} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset uLow (singleton_subset_iff.mpr vLow)
    · simp [hi, hdiff]
  unfold score
  rw [e, sum_pair hdiff]
  omega

theorem low_score_cap (hg : 6 < S.card)
    (h : Inside {k, i, j, l} S) {n : ℤ} (hn : 0 ≤ n)
    (ht : (S.card : ℤ) ≤ (centre S i a j b).card + 3 + n) :
    score S k ≤ 2 * n := by
  have hle : ∀ u ∈ low S k, (S.card : ℤ) - 6 - loss S k u ≤ n := by
    intro u _
    have p := project_three h (T:=centre S i a j b) (b:=a) (c:=b)
       (fun _ hx => (mem_centre.mp hx).1) (fun _ hx => (mem_centre.mp hx).2) u
    omega
  calc
    _ ≤ ∑ _ ∈ low S k, n := sum_le_sum hle
    _ = (low S k).card * n := by simp
    _ ≤ 2 * n := mul_le_mul_of_nonneg_right (by exact_mod_cast low_cap hg k) hn

theorem double_case (h : Inside {i, j, k, l} S)
    (hg : 6 < S.card) (hi : (low S i).card = 2) (hj : (low S j).card = 2) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 6) := by
  obtain ⟨a, ha⟩ := main_value hi
  obtain ⟨b, hb⟩ := main_value hj
  have hk : Inside {k, i, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have hl : Inside {l, i, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have ht := centre_bound ha hb
  by_cases h3 : S.card ≤ (centre S i a j b).card + 3
  · have t₁ := score_le S i
    have t₂ := score_le S j
    rw [hi] at t₁
    rw [hj] at t₂
    have t₃ := low_score_cap (a:=a) (b:=b) hg hk (n:=0) (by decide) (by omega)
    have t₄ := low_score_cap (a:=a) (b:=b) hg hl (n:=0) (by decide) (by omega)
    norm_num at t₁ t₂ t₃ t₄
    omega
  have h' : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have t₁ := double_bonus h ha hb (by omega) (by omega)
  have t₂ := double_bonus h' hb ha (by rw [centre_comm]; omega) (by rw [centre_comm]; omega)
  have t₃ := low_score_cap (a:=a) (b:=b) hg hk (n:=1) (by decide) (by omega)
  have t₄ := low_score_cap (a:=a) (b:=b) hg hl (n:=1) (by decide) (by omega)
  omega

end

/-! ## The binary kernel

If a word on the heavy layer uses just one of the other three exceptional
symbols, projecting onto that exception yields at most four outputs.
Otherwise at most one word there lies outside a binary three-cube.
-/

section

variable {S T : Finset W} {i j k l : I} {a b c d : A}

theorem loss_of_one (h : Inside {j, i, k, l} S)
    (hk : c ∈ low S k) (hl : d ∈ low S l) {u : W} (hu : u ∈ S)
    (h₁ : u i = a) (h₂ : u j = b) (h₃ : u k ≠ c) (h₄ : u l ≠ d) :
    ((slice S i a).card : ℤ) - 4 ≤ loss S j b := by
  let T := (slice S i a).filter fun x => x k ≠ c ∧ x l ≠ d
  have sub : T ⊆ S := fun _ hx => (mem_slice.mp (mem_filter.mp hx).1).1
  have size : (slice S i a).card ≤ T.card + 2 := by
    have hh : slice S i a ⊆ T ∪ (slice S k c ∪ slice S l d) := by
      intro x hx
      have xs := (mem_slice.mp hx).1
      by_cases hkc : x k = c
      · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_slice.mpr ⟨xs, hkc⟩))))
      by_cases hld : x l = d
      · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_slice.mpr ⟨xs, hld⟩))))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx, hkc, hld⟩))
    have he := (card_le_card hh).trans (card_union_le _ _)
    have hg := card_union_le (slice S k c) (slice S l d)
    have kl := mem_low.mp hk
    have ll := mem_low.mp hl
    omega
  have far (x : W) (hx : x ∈ T) (ox : output S j b x ≠ none) :
      x i = a ∧ x k ≠ c ∧ x l ≠ d ∧ x k ≠ u k ∧ x l ≠ u l := by
    obtain ⟨hxs, hk', hl'⟩ := mem_filter.mp hx
    obtain ⟨hs, hi⟩ := mem_slice.mp hxs
    have h' : Inside {j, l, i, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have h'' : Inside {j, k, i, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    exact ⟨hi, hk', hl', fun e => ox (out_agree h' hs hu h₂ (hi.trans h₁.symm) e),
      fun e => ox (out_agree h'' hs hu h₂ (hi.trans h₁.symm) e)⟩
  have one : ((T.image (output S j b)).erase none).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro v w hv hw
    obtain ⟨vn, hm⟩ := mem_erase.mp hv
    obtain ⟨wn, hn⟩ := mem_erase.mp hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
    obtain ⟨xi, xk, xl, ek, el⟩ := far x hx vn
    obtain ⟨yi, yk, yl, fk, fl⟩ := far y hy wn
    exact same_out h sub x hx y hy (xi.trans yi.symm)
      (third (u k) c _ _ h₃ ek xk fk yk) (third (u l) d _ _ h₄ el xl fl yl)
  have two : (T.image (output S j b)).card ≤ 2 := by
    rw [card_erase_eq_ite] at one
    split at one <;> omega
  have he' := loss_on sub two
  omega

def kernel (S : Finset W) (i : I) (a : A) (j : I) (b : A)
    (k : I) (c : A) (l : I) (d : A) : Finset W :=
  (slice S i a).filter fun x => x j ≠ b ∧ x k ≠ c ∧ x l ≠ d

@[simp] theorem mem_kernel {x : W} :
    x ∈ kernel S i a j b k c l d ↔ x ∈ S ∧ x i = a ∧ x j ≠ b ∧ x k ≠ c ∧ x l ≠ d := by
  simp [kernel, and_assoc]

theorem kernel_sub : kernel S i a j b k c l d ⊆ S :=
  fun _ hx => (mem_kernel.mp hx).1

theorem kernel_bound (h : Inside {j, i, k, l} S)
    (ht : T ⊆ S) (hq : ∀ x ∈ T, x i = a ∧ x k ≠ c ∧ x l ≠ d)
    (b : A) :
    (T.card : ℤ) - 4 ≤ loss S j b := by
  let P : Finset (A × A) := (univ.erase c) ×ˢ (univ.erase d)
  have hm : (T.image (output S j b)).card ≤ P.card := by
    refine account (fun w => (w k, w l)) ?_ ?_
    · intro x hx
      obtain ⟨_, hn, hf⟩ := hq x hx
      simp [P, hn, hf]
    · intro x hx y hy he
      exact same_out h ht x hx y hy ((hq x hx).1.trans (hq y hy).1.symm)
        (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hp : P.card = 4 := by simp [P, card_product]
  rw [hp] at hm
  exact loss_on ht hm

theorem find_pair (h : Inside {j, i, k, l} S)
    (ht : T ⊆ S) (hq : ∀ x ∈ T, x i = a ∧ x k ≠ c ∧ x l ≠ d)
    (hcnt : T.card = 4) (hzero : loss S j b = 0) {p q : A}
    (hp : p ≠ c) (hr : q ≠ d) :
    ∃ x ∈ T, x k = p ∧ x l = q := by
  by_contra! bad
  let P : Finset (A × A) := ((univ.erase c) ×ˢ (univ.erase d)).erase (p, q)
  have hm : (T.image (output S j b)).card ≤ P.card := by
    refine account (fun w => (w k, w l)) ?_ ?_
    · intro x hx
      obtain ⟨_, hn, hf⟩ := hq x hx
      exact mem_erase.mpr ⟨fun e => bad x hx (congrArg Prod.fst e)
        (congrArg Prod.snd e), by simp [hn, hf]⟩
    · intro x hx y hy he
      exact same_out h ht x hx y hy ((hq x hx).1.trans (hq y hy).1.symm)
        (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hp' : P.card = 3 := by
    unfold P
    rw [card_erase_of_mem (by simp [hp, hr])]
    simp [card_product]
  rw [hp'] at hm
  have hc := loss_on ht hm
  omega

end

/-! ## One concentrated direction

If the inequality fails, the large slice has at most one word outside
the binary kernel. The size constraints then force a kernel of four
words with all three pairwise projections full. Every word off the
large slice must use at least two exceptional symbols too. This gives
a second word where there can be at most one.
-/

section

variable {S : Finset W} {i j k l : I} {a b c d : A}

def rare (x : W) (j : I) (b : A) (k : I) (c : A) (l : I) (d : A) : Prop :=
  (x j = b ∧ x k = c) ∨ (x j = b ∧ x l = d) ∨ (x k = c ∧ x l = d)

theorem rare_unique (hj : b ∈ low S j) (hk : c ∈ low S k) (hl : d ∈ low S l)
    {u v : W} (hu : u ∈ S) (hv : v ∈ S)
    (h₁ : rare u j b k c l d) (h₂ : rare v j b k c l d) : u = v := by
  have eq {p : I} {r : A} (he : r ∈ low S p) (hp : u p = r) (hr : v p = r) : u = v :=
    card_le_one_iff.mp (mem_low.mp he) (mem_slice.mpr ⟨hu, hp⟩) (mem_slice.mpr ⟨hv, hr⟩)
  rcases h₁ with ⟨e, f⟩|⟨e, f⟩|⟨e, f⟩ <;> rcases h₂ with ⟨g, m⟩|⟨g, m⟩|⟨g, m⟩ <;>
    first | exact eq hj e g | exact eq hk e g | exact eq hk f g |
      exact eq hk e m |
      exact eq hl f m

/-- All three exceptional directions have lost less than the excess
over six. Hence a word on the large layer but off the kernel must
use at least two exceptional symbols. -/
theorem large_rare (h : Inside {i, j, k, l} S)
    (hj : b ∈ low S j) (hk : c ∈ low S k) (hl : d ∈ low S l)
    (tj : loss S j b < ((slice S i a).card : ℤ) - 4)
    (tk : loss S k c < ((slice S i a).card : ℤ) - 4)
    (tl : loss S l d < ((slice S i a).card : ℤ) - 4)
    {x : W} (hx : x ∈ slice S i a) (hn : x ∉ kernel S i a j b k c l d) :
    rare x j b k c l d := by
  have h₁ : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₂ : Inside {k, i, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₃ : Inside {l, i, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  obtain ⟨hs, hi⟩ := mem_slice.mp hx
  by_cases e : x j = b
  · by_cases f : x k = c
    · exact .inl ⟨e, f⟩
    by_cases g : x l = d
    · exact .inr (.inl ⟨e, g⟩)
    exact (tj.not_ge (loss_of_one h₁ hk hl hs hi e f g)).elim
  by_cases f : x k = c
  · by_cases g : x l = d
    · exact .inr (.inr ⟨f, g⟩)
    exact (tk.not_ge (loss_of_one h₂ hj hl hs hi f e g)).elim
  by_cases g : x l = d
  · exact (tl.not_ge (loss_of_one h₃ hj hk hs hi g e f)).elim
  exact (hn (mem_kernel.mpr ⟨hs, hi, e, f, g⟩)).elim

theorem outside_pair {T : Finset W} (h : Inside {j, i, k, l} S)
    (ht : T ⊆ S) (hq : ∀ x ∈ T, x i = a ∧ x k ≠ c ∧ x l ≠ d)
    (hcnt : T.card = 4) (hzero : loss S j b = 0) {w : W}
    (hw : w ∈ S) (hi : w i ≠ a) (he : loss S i (w i) = 0)
    (hk : w k ≠ c) (hl : w l ≠ d) : False := by
  obtain ⟨x, hx, ex, fx⟩ := find_pair h ht hq hcnt hzero hk hl
  have e : w ≠ x := fun e => hi ((congrFun e i).trans (hq x hx).1)
  have h' : Inside {i, j, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have hf := loss_pair hw rfl (ht hx) e (out_agree h' (ht hx) hw rfl ex fx)
  omega

theorem single_case (h : Inside {i, j, k, l} S)
    (hg : 6 < S.card) (hi : (low S i).card = 2)
    (hj : (low S j).card = 1) (hk : (low S k).card = 1) (hl : (low S l).card = 1) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 6) := by
  obtain ⟨a, ha⟩ := main_value hi
  obtain ⟨b, hb⟩ := card_eq_one.mp hj
  obtain ⟨c, hc⟩ := card_eq_one.mp hk
  obtain ⟨d, hd⟩ := card_eq_one.mp hl
  have bj : b ∈ low S j := hb.symm ▸ mem_singleton_self _
  have ck : c ∈ low S k := hc.symm ▸ mem_singleton_self _
  have dl : d ∈ low S l := hd.symm ▸ mem_singleton_self _
  by_contra! big
  rw [score_expand, score_expand, score_expand, score_expand, hi, hj, hk, hl, hb, hc, hd] at big
  simp only [sum_singleton, Nat.cast_one, Nat.cast_ofNat, one_mul] at big
  have p₁ : 0 ≤ ∑ z ∈ low S i, loss S i z := sum_nonneg fun _ _ => loss_nonneg _ _ _
  have p₂ := loss_nonneg S j b
  have p₃ := loss_nonneg S k c
  have p₄ := loss_nonneg S l d
  have oh := outside_cap ha
  have sh := slice_partition S i a
  let T := kernel S i a j b k c l d
  have ht : T ⊆ S := kernel_sub
  have rh : ∀ u ∈ slice S i a, u ∉ T → rare u j b k c l d :=
    fun _ hu hn => large_rare h bj ck dl (by omega) (by omega) (by omega) hu hn
  have hdif : (slice S i a \ T).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨xt, xn⟩ := mem_sdiff.mp hx
    obtain ⟨yt, yn⟩ := mem_sdiff.mp hy
    exact rare_unique bj ck dl (mem_slice.mp xt).1 (mem_slice.mp yt).1 (rh x xt xn) (rh y yt yn)
  have st : T ⊆ slice S i a := fun _ hx => (mem_filter.mp hx).1
  have tc := card_sdiff_add_card_eq_card st
  have h₁ : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₂ : Inside {k, i, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₃ : Inside {l, i, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have hq₁ : ∀ x ∈ T, x i = a ∧ x k ≠ c ∧ x l ≠ d := by
    intro x hx
    obtain ⟨_, x₁, _, x₃, x₄⟩ := mem_kernel.mp hx
    exact ⟨x₁, x₃, x₄⟩
  have hq₂ : ∀ x ∈ T, x i = a ∧ x j ≠ b ∧ x l ≠ d := by
    intro x hx
    obtain ⟨_, x₁, x₂, _, x₄⟩ := mem_kernel.mp hx
    exact ⟨x₁, x₂, x₄⟩
  have hq₃ : ∀ x ∈ T, x i = a ∧ x j ≠ b ∧ x k ≠ c := by
    intro x hx
    obtain ⟨_, x₁, x₂, x₃, _⟩ := mem_kernel.mp hx
    exact ⟨x₁, x₂, x₃⟩
  have t₁ := kernel_bound h₁ ht hq₁ b
  have t₂ := kernel_bound h₂ ht hq₂ c
  have t₃ := kernel_bound h₃ ht hq₃ d
  have hq : T.card = 4 := by omega
  have z₁ : loss S j b = 0 := by omega
  have z₂ : loss S k c = 0 := by omega
  have z₃ : loss S l d = 0 := by omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (slice S i a \ T).card by omega)
  obtain ⟨us, un⟩ := mem_sdiff.mp hu
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (S.filter fun x => x i ≠ a).card by omega)
  obtain ⟨ws, wn⟩ := mem_filter.mp hw
  have wlow : w i ∈ low S i := by rw [ha]; simp [wn]
  have le := single_le_sum (f:=fun z => loss S i z) (fun _ _ => loss_nonneg S i _) wlow
  have zw : loss S i (w i) = 0 := by
    have wo := loss_nonneg S i (w i)
    omega
  have wr : rare w j b k c l d := by
    by_cases e : w j = b
    · by_cases f : w k = c
      · exact .inl ⟨e, f⟩
      by_cases g : w l = d
      · exact .inr (.inl ⟨e, g⟩)
      exact (outside_pair h₁ ht hq₁ hq z₁ ws wn zw f g).elim
    by_cases f : w k = c
    · by_cases g : w l = d
      · exact .inr (.inr ⟨f, g⟩)
      exact (outside_pair h₂ ht hq₂ hq z₂ ws wn zw e g).elim
    exact (outside_pair h₃ ht hq₃ hq z₃ ws wn zw e f).elim
  have eq := rare_unique bj ck dl ws (mem_slice.mp us).1 wr (rh u us un)
  exact wn ((congrFun eq i).trans (mem_slice.mp us).2)

end

/-! ## The local inequality
-/

section

theorem small_score {S : Finset W} (hg : S.card ≤ 6) (i : I) :
    score S i ≤ (S.card : ℤ) - 6 := by
  apply (score_le S i).trans
  by_cases he : (low S i).card = 0
  · have hh : ∑ _ : A, 2 ≤ ∑ a, (slice S i a).card := by
      apply sum_le_sum
      intro a _
      by_contra! e
      have ha : a ∈ low S i := mem_low.mpr (by omega)
      simp [card_eq_zero.mp he] at ha
    rw [slice_sum] at hh
    simp at hh
    rw [he]
    simp only [Nat.cast_zero, zero_mul]
    omega
  have hn : (1 : ℤ) ≤ (low S i).card := by omega
  simpa using mul_le_mul_of_nonpos_right hn (show (S.card : ℤ) - 6 ≤ 0 by omega)

theorem four_scores {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S)
    (hg : 6 < S.card) (hi : (low S i).card = 2) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 6) := by
  by_cases ej : (low S j).card = 2
  · exact double_case h hg hi ej
  by_cases ek : (low S k).card = 2
  · have hh : Inside {i, k, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have p := double_case hh hg hi ek
    omega
  by_cases el : (low S l).card = 2
  · have hh : Inside {i, l, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have p := double_case hh hg hi el
    omega
  have hj := low_cap hg j
  have hk := low_cap hg k
  have hl := low_cap hg l
  by_cases ee : (low S j).card = 1 ∧ (low S k).card = 1 ∧ (low S l).card = 1
  · exact single_case h hg hi ee.1 ee.2.1 ee.2.2
  have he : ((low S i).card : ℤ) + (low S j).card + (low S k).card + (low S l).card ≤ 4 := by omega
  have hs := mul_le_mul_of_nonneg_right he (show 0 ≤ (S.card : ℤ) - 6 by omega)
  simp only [add_mul] at hs
  exact (add_le_add (add_le_add (add_le_add (score_le S i) (score_le S j))
    (score_le S k)) (score_le S l)).trans hs

theorem face_bound (F : Finset I) (S : Finset W) (hc : F.card = 4) (h : Inside F S) :
    ∑ i ∈ F, score S i ≤ 4 * ((S.card : ℤ) - 6) := by
  by_cases heavy : 6 < S.card ∧ ∃ i ∈ F, (low S i).card = 2
  · obtain ⟨hg, i, hi, he⟩ := heavy
    obtain ⟨j, k, l, hjk, hjl, hkl, h₁⟩ := card_eq_three.mp
      (show (F.erase i).card = 3 by rw [card_erase_of_mem hi, hc])
    have h₂ : F = {i, j, k, l} := by rw [← h₁, insert_erase hi]
    have h₃ : i ∉ ({j, k, l} : Finset I) := by rw [← h₁]; simp
    have h₄ : j ∉ ({k, l} : Finset I) := by simp [hjk, hjl]
    rw [h₂, sum_insert h₃, sum_insert h₄, sum_pair hkl, ← add_assoc, ← add_assoc]
    rw [h₂] at h
    exact four_scores h hg he
  have hs : ∀ i ∈ F, score S i ≤ (S.card : ℤ) - 6 := by
    intro i hi
    by_cases hg : S.card ≤ 6
    · exact small_score hg i
    have he : (low S i).card ≠ 2 := fun e => heavy ⟨by omega, i, hi, e⟩
    have hb := low_cap (show 6 < S.card by omega) i
    have hn : ((low S i).card : ℤ) ≤ 1 := by omega
    exact (score_le S i).trans (by
      simpa using mul_le_mul_of_nonneg_right hn (show 0 ≤ (S.card : ℤ) - 6 by omega))
  simpa [hc, mul_sub] using sum_le_sum hs

end

/-! ## Double counting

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
four fixed coordinates. Its projection is then a fresh point. -/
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
    (univ \ J).card = 4 := by
  rw [card_sdiff_of_subset (subset_univ _), hJ, card_univ]
  simp [I]

private theorem projected_sum {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) {J : Finset I} (hJ : J.card = 3)
    (x : W) (hm : (sectionCode C J x).card ≤ 1) :
    24 ≤ ∑ i ∈ univ \ J, (projected C J x i).card := by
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
  if (slice S i a).card ≤ 1 then ((S.image (output S i a)).card : ℤ) - 6 else 0

private theorem score_eq (S : Finset W) (i : I) :
    score S i = ∑ a, charge S i a := by
  rw [score, low, sum_filter]
  apply sum_congr rfl
  intro a _
  unfold charge loss
  split <;> omega

private theorem charge_sum {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {J : Finset I} (hJ : J.card = 3) (x : W) :
    0 ≤ ∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i) := by
  have e : (∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i)) =
      ∑ i ∈ univ \ J, (if (sectionCode C J x).card ≤ 1 then
        ((projected C J x i).card : ℤ) - 6 else 0) := by
    apply sum_congr rfl
    intro i hi
    simp only [charge, section_slice C x (mem_sdiff.mp hi).2, projected]
  rw [e]
  by_cases hm : (sectionCode C J x).card ≤ 1
  · simp only [hm, ↓reduceIte, sum_sub_distrib, ← Nat.cast_sum, sum_const,
      fixed_directions hJ, nsmul_eq_mul]
    have := projected_sum cov hJ x hm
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

/-- The local score bound on every four-dimensional face implies that
a ternary radius-one cover in dimension seven has at least 162 words. -/
theorem from_faces
    (loc : ∀ (F : Finset I) (S : Finset W), F.card = 4 → Inside F S →
      ∑ i ∈ F, score S i ≤ 4 * ((S.card : ℤ) - 6)) :
    LeapsInBounds.CoveringCode.LowerBound 3 7 1 162 := by
  intro C cov
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W, 4 * (((sectionCode C F x).card : ℤ) - 6) :=
    (scores_nonneg cov).trans (sum_le_sum fun F hF =>
      sum_le_sum fun x _ => loc F _ (mem_directions.mp hF) (section_inside C F x))
  have hw : (univ : Finset W).card = 2187 := by
    rw [card_univ, Fintype.card_fun]
    simp [I, A]
  have hF : (directions 4).card = 35 := by
    rw [directions, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W, 4 * (((sectionCode C F x).card : ℤ) - 6)) =
      ∑ _ ∈ directions 4, 4 * ((C.card : ℤ) * 81 - 2187 * 6) := by
    apply sum_congr rfl
    intro F h
    rw [← mul_sum, sum_sub_distrib, ← Nat.cast_sum, section_sum, mem_directions.mp h,
      sum_const, hw, nsmul_eq_mul]
    simp
  rw [e, sum_const, hF, nsmul_eq_mul] at hu
  omega

end

/-- Lower bound for the seven-match football pools problem. -/
public theorem lower_7_1 : LeapsInBounds.CoveringCode.LowerBound 3 7 1 162 :=
  from_faces face_bound

end LeapsInBounds.Proofs.TernaryCoveringSevenMatches
