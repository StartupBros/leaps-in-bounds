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
# At least 406 words are needed to cover the ternary eight-cube

A three-face with at most one codeword is called low. For each of its
five incident four-faces, project all codewords in that four-face onto
the three-face. Collapse projected points covered by its own codeword
(if present) to a single value. The sum of image sizes is at least 25.
With one internal word, at most seven points are covered internally
and the collapsed value occurs five times. Without one, the images
must cover all 27 points.

Subtract five per image. In a four-face with g words the sum over low
slices is at most 4(g − 5), by `face_bound`. The proof considers the
number of directions with two low slices. With one such direction we
thin to an injective set of projections. With two we charge collisions
on a central plane, and with three or more we count along a line.

Double counting gives at least 405 words. Equality would force exactly
five codewords on every four-face, no empty slices and no collisions
on low slices. This limits the covering multiplicity to three. An
independent quadratic inequality for the radius-one ball operator
excludes this case. Both parts use only integer arithmetic.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringEightMatches

/-! ## Definitions

A low slice contains at most one word of the code. The map to a slice
identifies projected points already covered by its own codeword with
one distinguished value. The drop in cardinality is the local loss.
-/

section

abbrev I := Fin 8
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
  ∑ a ∈ low S i, ((S.card : ℤ) - 5 - loss S i a)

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

theorem low_cap (hg : 5 < S.card) (i : I) : (low S i).card ≤ 2 := by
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
    score S i = (low S i).card * ((S.card : ℤ) - 5) -
      ∑ z ∈ low S i, loss S i z := by
  simp [score, sum_sub_distrib, mul_sub]

theorem score_le (S : Finset W) (i : I) :
    score S i ≤ (low S i).card * ((S.card : ℤ) - 5) := by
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

theorem third (a b x y : A) (h : a ≠ b) (h₁ : x ≠ a) (h₂ : x ≠ b)
    (h₃ : y ≠ a) (h₄ : y ≠ b) : x = y := by
  revert a b x y
  decide

def cost (S : Finset W) (i : I) : ℤ :=
  ∑ z ∈ low S i, loss S i z

theorem cost_nonneg (S : Finset W) (i : I) : 0 ≤ cost S i :=
  sum_nonneg fun _ _ => loss_nonneg _ _ _

theorem cost_ge {z : A} (h : z ∈ low S i) : loss S i z ≤ cost S i :=
  single_le_sum (f:=fun z => loss S i z) (fun _ _ => loss_nonneg _ _ _) h

theorem cost_eq (S : Finset W) (i : I) :
    score S i = (low S i).card * ((S.card : ℤ) - 5) - cost S i :=
  score_expand S i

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

/-! ## Thinning to one representative per output

Keep a single representative per output. Successive thinnings cost
at most the sum of the original losses. Throughout this section the
output maps are defined using the original, unthinned code.
-/

section

variable {S T : Finset W} {i j k l : I} {a b c d : A}

def Separate (S T : Finset W) (i : I) : Prop :=
  ∀ z ∈ low S i, Set.InjOn (output S i z) ↑T

theorem thin_one (ht : T ⊆ S) (i : I) (z : A) :
    ∃ U ⊆ T, Set.InjOn (output S i z) ↑U ∧ (T.card : ℤ) ≤ U.card + loss S i z := by
  classical
  let f := output S i z
  let Z := T.image f
  let rep (v : Option W) : W := if h : v ∈ Z then (mem_image.mp h).choose else default
  have spec (v : Option W) (hv : v ∈ Z) : rep v ∈ T ∧ f (rep v) = v := by
    simpa only [rep, dite_eq_left hv] using (mem_image.mp hv).choose_spec
  refine ⟨Z.image rep, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact (spec v hv).1
  · intro x hx y hy e
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    exact congrArg rep ((spec v hv).2.symm.trans (e.trans (spec w hw).2))
  · have hin : Set.InjOn rep ↑Z := by
      intro v hv w hw e
      exact (spec v hv).2.symm.trans ((congrArg f e).trans (spec w hw).2)
    rw [card_image_of_injOn hin]
    have he : (T.card : ℤ) - Z.card ≤ loss S i z := loss_on ht le_rfl
    omega

theorem thin_dir (ht : T ⊆ S) (i : I) :
    ∃ U ⊆ T, Separate S U i ∧ (T.card : ℤ) ≤ U.card + cost S i := by
  unfold Separate cost
  generalize low S i = Z
  induction Z using Finset.induction_on with
  | empty => exact ⟨T, Subset.rfl,(by simp), by simp⟩
  | @insert z Z hn ih =>
    obtain ⟨U, hu, hi, hc⟩ := ih
    obtain ⟨V, hv, hj, hd⟩ := thin_one (hu.trans ht) i z
    refine ⟨V, hv.trans hu,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hj
      · exact (hi w hw).mono hv
    · rw [sum_insert hn]
      omega

theorem thin_four (i j k l : I) (S : Finset W) :
    ∃ T ⊆ S, Separate S T i ∧ Separate S T j ∧ Separate S T k ∧ Separate S T l ∧
    (S.card : ℤ) ≤ T.card + cost S i + cost S j + cost S k + cost S l := by
  obtain ⟨A, ha, h₁, m₁⟩ := thin_dir (S:=S) (T:=S) Subset.rfl i
  obtain ⟨B, hb, h₂, m₂⟩ := thin_dir ha j
  obtain ⟨C, hc, h₃, m₃⟩ := thin_dir (hb.trans ha) k
  obtain ⟨T, ht, h₄, m₄⟩ := thin_dir (hc.trans (hb.trans ha)) l
  exact ⟨T, ht.trans (hc.trans (hb.trans ha)),
    fun z hz => (h₁ z hz).mono (ht.trans (hc.trans hb)),
    fun z hz => (h₂ z hz).mono (ht.trans hc),
    fun z hz => (h₃ z hz).mono ht, h₄, by omega⟩

theorem sep_far (h : Inside {j, i, k, l} S) (ht : T ⊆ S)
    (hj : Separate S T j) {x y : W} (hx : x ∈ T) (hy : y ∈ T)
    (ex : x j ∈ low S j) (ek : x k = y k) (el : x l = y l) :
    x = y :=
  hj (x j) ex hx hy ((output_self (ht hx) rfl).trans
    (out_agree h (ht hy) (ht hx) rfl ek.symm el.symm).symm)

end

/-! ## Two-coordinate projections

After thinning, projections onto any two of the other three coordinates
are injective. On the large layer a word using any exceptional symbol
must disagree with all its neighbours in each of the three positions.
-/

section

variable {S T H : Finset W} {i j k l : I} {a b c d : A}

def PairInj (T : Finset W) (k l : I) : Prop :=
  ∀ {x y : W}, x ∈ T → y ∈ T → x k = y k → x l = y l → x = y

theorem proj_inj (h : Inside {i, j, k, l} S) (ht : T ⊆ S)
    (hi : low S i = univ.erase a) (hj : b ∈ low S j)
    (si : Separate S T i) (sj : Separate S T j) : PairInj T k l := by
  intro x y hx hy hk hl
  have h₁ : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  by_cases e : x i ≠ a
  · exact sep_far h ht si hx hy (by rw [hi]; simp [e]) hk hl
  by_cases f : y i ≠ a
  · exact (sep_far h ht si hy hx (by rw [hi]; simp [f]) hk.symm hl.symm).symm
  have ei := (not_ne_iff.mp e).trans (not_ne_iff.mp f).symm
  exact sj b hj hx hy (same_out h₁ ht x hx y hy ei hk hl)

theorem four_pairs (inj : PairInj T k l) (ht : H ⊆ T)
    (hs : ∀ x ∈ H, x k ≠ c ∧ x l ≠ d) : H.card ≤ 4 := by
  let P : Finset (A × A) := (univ.erase c) ×ˢ (univ.erase d)
  have hm : H.card ≤ P.card := by
    apply card_le_card_of_injOn (fun x => (x k, x l))
    · intro x hx
      obtain ⟨h₁, h₂⟩ := hs _ hx
      simp [P, h₁, h₂]
    · intro x hx y hy e
      exact inj (ht hx) (ht hy) (congrArg Prod.fst e) (congrArg Prod.snd e)
  simpa [P, card_product] using hm

theorem only_low (ht : T ⊆ S) (hk : c ∈ low S k) {x y : W}
    (hx : x ∈ T) (hy : y ∈ T) (he : x k = c) (hf : y k = c) : x = y :=
  card_le_one_iff.mp (mem_low.mp hk)
    (mem_slice.mpr ⟨ht hx, he⟩) (mem_slice.mpr ⟨ht hy, hf⟩)

theorem never_two (ht : T ⊆ S) (hg : 6 ≤ T.card)
    (hk : c ∈ low S k) (hl : d ∈ low S l) (inj : PairInj T k l)
    {x : W} (hx : x ∈ T) (he : x k = c) (hf : x l = d) : False := by
  have hc : (T.erase x).card ≤ 4 := by
    apply four_pairs (c:=c) (d:=d) inj (erase_subset _ _)
    intro y hy
    obtain ⟨ne, hy⟩ := mem_erase.mp hy
    exact ⟨fun e => ne (only_low ht hk hy hx e he), fun e => ne (only_low ht hl hy hx e hf)⟩
  rw [card_erase_of_mem hx] at hc
  omega

def Flag (x : W) (j : I) (b : A) (k : I) (c : A) (l : I) (d : A) : Prop :=
  x j = b ∨ x k = c ∨ x l = d

theorem isolated_j (h : Inside {j, i, k, l} S) (ht : T ⊆ S) (sj : Separate S T j)
    {x y : W} (hx : x ∈ T) (hy : y ∈ T) (ei : x i = y i) (ex : x j ∈ low S j)
    (ne : x ≠ y) : x k ≠ y k ∧ x l ≠ y l := by
  have h₁ : Inside {j, l, i, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₂ : Inside {j, k, i, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  exact ⟨fun e => ne (sep_far h₁ ht sj hx hy ex ei e),
    fun e => ne (sep_far h₂ ht sj hx hy ex ei e)⟩

theorem isolated (h : Inside {i, j, k, l} S) (ht : T ⊆ S)
    (hj : b ∈ low S j) (hk : c ∈ low S k) (hl : d ∈ low S l)
    (sj : Separate S T j) (sk : Separate S T k) (sl : Separate S T l)
    {x y : W} (hx : x ∈ T) (hy : y ∈ T) (ei : x i = y i)
    (ex : Flag x j b k c l d) (ne : x ≠ y) :
    x j ≠ y j ∧ x k ≠ y k ∧ x l ≠ y l := by
  rcases ex with e|e|e
  · have h₁ : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    exact ⟨fun f => ne (only_low ht hj hx hy e (f.symm.trans e)),
      isolated_j h₁ ht sj hx hy ei (e.symm ▸ hj) ne⟩
  · have h₂ : Inside {k, i, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have v := isolated_j h₂ ht sk hx hy ei (e.symm ▸ hk) ne
    exact ⟨v.1, fun f => ne (only_low ht hk hx hy e (f.symm.trans e)), v.2⟩
  · have h₃ : Inside {l, i, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    have v := isolated_j h₃ ht sl hx hy ei (e.symm ▸ hl) ne
    exact ⟨v.1, v.2, fun f => ne (only_low ht hl hx hy e (f.symm.trans e))⟩

theorem avoid_two (inj : PairInj T k l) (hs : H ⊆ T) {r s : A}
    (ec : r ≠ c) (ed : s ≠ d)
    (far : ∀ x ∈ H, r ≠ x k ∧ c ≠ x k ∧ s ≠ x l ∧ d ≠ x l) : H.card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨xr, xc, xs, xd⟩ := far _ hx
  obtain ⟨yr, yc, ys, yd⟩ := far _ hy
  exact inj (hs hx) (hs hy) (third r c _ _ ec xr.symm xc.symm yr.symm yc.symm)
    (third s d _ _ ed xs.symm xd.symm ys.symm yd.symm)

theorem no_flag (inj : PairInj T k l) (hs : H ⊆ T) (sz : 4 ≤ H.card)
    (diff : ∀ x ∈ H, ∀ y ∈ H, Flag x j b k c l d → x ≠ y →
      x k ≠ y k ∧ x l ≠ y l)
    {x : W} (hx : x ∈ H) (e : x j = b) (ec : x k ≠ c) (ed : x l ≠ d) : False := by
  have ux : Flag x j b k c l d := .inl e
  have un (y : W) (hy : y ∈ H.erase x) : ¬Flag y j b k c l d := by
    intro uy
    have ey := hy
    obtain ⟨ne, hy⟩ := mem_erase.mp hy
    have f := diff x hx y hy ux ne.symm
    have hl : ((H.erase x).erase y).card ≤ 1 := by
      apply avoid_two inj ((erase_subset _ _).trans ((erase_subset _ _).trans hs)) f.1 f.2
      intro z hz
      obtain ⟨zy, hz⟩ := mem_erase.mp hz
      obtain ⟨zx, hz⟩ := mem_erase.mp hz
      have fx := diff x hx z hz ux zx.symm
      have fy := diff y hy z hz uy zy.symm
      exact ⟨fx.1, fy.1, fx.2, fy.2⟩
    rw [card_erase_of_mem ey, card_erase_of_mem hx] at hl
    omega
  have hl : (H.erase x).card ≤ 1 := by
    apply avoid_two inj ((erase_subset _ _).trans hs) ec ed
    intro y hy
    have t := un y hy
    obtain ⟨ne, hy⟩ := mem_erase.mp hy
    have f := diff x hx y hy ux ne.symm
    exact ⟨f.1, fun e => t (.inr (.inl e.symm)), f.2, fun e => t (.inr (.inr e.symm))⟩
  rw [card_erase_of_mem hx] at hl
  omega

theorem full_pair (inj : PairInj T k l) (hs : H ⊆ T) (sz : 4 ≤ H.card)
    (ok : ∀ x ∈ H, x k ≠ c ∧ x l ≠ d) {y : W} (hy : y ∈ T) (hn : y ∉ H)
    (e : y k ≠ c) (f : y l ≠ d) : False := by
  have hb : (insert y H).card ≤ 4 := by
    apply four_pairs (c:=c) (d:=d) inj (insert_subset hy hs)
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨e, f⟩
    · exact ok x hx
  rw [card_insert_of_notMem hn] at hb
  omega

end

/-! ## One concentrated direction
-/

section

variable {S T : Finset W} {i j k l : I} {a b c d : A}

theorem small_thin (h : Inside {i, j, k, l} S) (ht : T ⊆ S)
    (hi : low S i = univ.erase a)
    (hj : b ∈ low S j) (hk : c ∈ low S k) (hl : d ∈ low S l)
    (si : Separate S T i) (sj : Separate S T j) (sk : Separate S T k)
    (sl : Separate S T l) : T.card ≤ 5 := by
  by_contra! hg
  have hg' : 6 ≤ T.card := hg
  let H := slice T i a
  have hs : H ⊆ T := fun _ hx => (mem_slice.mp hx).1
  have sz : 4 ≤ H.card := by
    have he : T.filter (fun x => x i ≠ a) ⊆ S.filter (fun x => x i ≠ a) := by
      intro x hx
      obtain ⟨hx, ne⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨ht hx, ne⟩
    have hc := (card_le_card he).trans (outside_cap hi)
    have hz := slice_partition T i a
    change H.card + _ = _ at hz
    omega
  have h₂ : Inside {i, k, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₃ : Inside {i, l, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have p₁ : PairInj T k l := proj_inj h ht hi hj si sj
  have p₂ : PairInj T j l := proj_inj h₂ ht hi hk si sk
  have p₃ : PairInj T j k := proj_inj h₃ ht hi hl si sl
  have t₁ {x : W} (hx : x ∈ T) := @never_two S T k l c d ht hg' hk hl p₁ x hx
  have t₂ {x : W} (hx : x ∈ T) := @never_two S T j l b d ht hg' hj hl p₂ x hx
  have t₃ {x : W} (hx : x ∈ T) := @never_two S T j k b c ht hg' hj hk p₃ x hx
  have df (x : W) (hx : x ∈ H) (y : W) (hy : y ∈ H) :=
    isolated h ht hj hk hl sj sk sl (hs hx) (hs hy)
      ((mem_slice.mp hx).2.trans (mem_slice.mp hy).2.symm)
  have ok : ∀ x ∈ H, x j ≠ b ∧ x k ≠ c ∧ x l ≠ d := by
    intro x hx
    have xt := hs hx
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact no_flag p₁ hs sz (fun u hu v hv e ne => (df u hu v hv e ne).2)
        hx e (t₃ xt e) (t₂ xt e)
    · apply no_flag p₂ hs sz _ hx e (fun f => t₃ xt f e) (t₁ xt e)
      intro u hu v hv he ne
      have eq := df u hu v hv (by simpa only [Flag, or_left_comm] using he) ne
      exact ⟨eq.1, eq.2.2⟩
    · apply no_flag p₃ hs sz _ hx e (fun f => t₂ xt f e) (fun f => t₁ xt f e)
      intro u hu v hv he ne
      have eq := df u hu v hv (by simpa only [Flag, or_comm, or_left_comm, or_assoc] using he) ne
      exact ⟨eq.1, eq.2.1⟩
  have o₁ : ∀ x ∈ H, x k ≠ c ∧ x l ≠ d := fun x hx => (ok x hx).2
  have o₂ : ∀ x ∈ H, x j ≠ b ∧ x l ≠ d := fun x hx => ⟨(ok x hx).1,(ok x hx).2.2⟩
  have o₃ : ∀ x ∈ H, x j ≠ b ∧ x k ≠ c := fun x hx => ⟨(ok x hx).1,(ok x hx).2.1⟩
  have cap := four_pairs p₁ hs o₁
  obtain ⟨y, hy, hn⟩ := exists_mem_notMem_of_card_lt_card (show H.card < T.card by omega)
  by_cases e : y j = b
  · exact full_pair p₁ hs sz o₁ hy hn (t₃ hy e) (t₂ hy e)
  by_cases f : y k = c
  · exact full_pair p₂ hs sz o₂ hy hn e (t₁ hy f)
  exact full_pair p₃ hs sz o₃ hy hn e f

theorem single_case (h : Inside {i, j, k, l} S)
    (hi : (low S i).card = 2)
    (hj : (low S j).card = 1) (hk : (low S k).card = 1) (hl : (low S l).card = 1) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 5) := by
  obtain ⟨a, ha⟩ := main_value hi
  obtain ⟨b, hb⟩ := card_eq_one.mp hj
  obtain ⟨c, hc⟩ := card_eq_one.mp hk
  obtain ⟨d, hd⟩ := card_eq_one.mp hl
  obtain ⟨T, ht, si, sj, sk, sl, hm⟩ := thin_four i j k l S
  have he := small_thin h ht ha (b:=b) (c:=c) (d:=d) (by simp [hb])
    (by simp [hc]) (by simp [hd]) si sj sk sl
  rw [cost_eq, cost_eq, cost_eq, cost_eq, hi, hj, hk, hl]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul]
  omega

end

/-! ## Two concentrated directions

Fix their main symbols. The central plane misses at most four words.
When exactly four are outside it, both directions contain two isolated
symbols, and these give an extra loss on top of the projection bound.
-/

section

variable {S T : Finset W} {i j k l : I} {a b c d : A}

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

theorem two_near (h : Inside {i, j, k, l} S) {n : ℤ} (hn : n ≤ 2)
    (ht : n + 1 ≤ ((centre S i a j b).card : ℤ))
    {u v : W} (hu : u ∈ S) (hv : v ∈ S) (hne : u i ≠ v i)
    (hui : u i ≠ a) (hvi : v i ≠ a) (huj : u j = b) (hvj : v j = b) :
    n ≤ loss S i (u i) + loss S i (v i) := by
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
  change n + 1 ≤ (core.card : ℤ) at ht
  omega

theorem double_bonus (h : Inside {i, j, k, l} S)
    (hi : low S i = univ.erase a) (hj : low S j = univ.erase b)
    {n : ℤ} (hn : n ≤ 2)
    (ht : n + 1 ≤ ((centre S i a j b).card : ℤ))
    (h4 : S.card = (centre S i a j b).card + 4) :
    score S i ≤ 2 * ((S.card : ℤ) - 5) - n := by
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
  have ht' := two_near h hn ht hu hv hdiff hui hvi huj hvj
  have e : low S i = {u i, v i} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset uLow (singleton_subset_iff.mpr vLow)
    · simp [hi, hdiff]
  unfold score
  rw [e, sum_pair hdiff]
  omega

theorem plane_bound (h : Inside {k, i, j, l} S) (a b : A)
    (hc : (low S k).card ≤ 1) (n : ℤ) (hn : 0 ≤ n)
    (hn' : (S.card : ℤ) ≤ (centre S i a j b).card + 2 + n) : score S k ≤ n := by
  have hle : ∀ u ∈ low S k, (S.card : ℤ) - 5 - loss S k u ≤ n := by
    intro u _
    have p := project_three h (T:=centre S i a j b) (b:=a) (c:=b)
      (fun _ hx => (mem_centre.mp hx).1) (fun _ hx => (mem_centre.mp hx).2) u
    omega
  calc
    _ ≤ ∑ _ ∈ low S k, n := sum_le_sum hle
    _ = (low S k).card * n := by simp
    _ ≤ n := by simpa using mul_le_mul_of_nonneg_right (show ((low S k).card : ℤ) ≤ 1 by omega) hn

theorem one_outside (hi : low S i = univ.erase a)
    (h3 : S.card = (centre S i a j b).card + 3) :
    ∃ u ∈ S, u i = a ∧ u j ≠ b := by
  have hz := centre_partition S j b i a
  rw [centre_comm] at hz
  have hm := slice_partition S i a
  have hc := outside_cap hi
  obtain ⟨x, hx⟩ := card_pos.mp
    (show 0 < ((slice S i a).filter fun x => x j ≠ b).card by omega)
  simpa [and_assoc] using (show ∃ u, u ∈ (slice S i a).filter fun x => x j ≠ b from ⟨x, hx⟩)

theorem plane_three (h : Inside {i, j, k, l} S) (hg : 5 < S.card)
    (hi : low S i = univ.erase a) (hj : low S j = univ.erase b)
    (hk : (low S k).card ≤ 1) (hl : (low S l).card ≤ 1)
    (h3 : S.card = (centre S i a j b).card + 3)
    {u v : W} (hu : u ∈ S) (hv : v ∈ S)
    (hui : u i ≠ a) (hvj : v j ≠ b) (huj : u j = b) (hvi : v i = a)
    (ne : u k ≠ v k) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 5) := by
  let Q := centre S i a j b
  let N := fun w : W => Q.filter fun x => x k = w k ∨ x l = w l
  let R := Q \ (N u ∪ N v)
  have ht : Q ⊆ S := fun x hx => (mem_centre.mp hx).1
  have rt : R ⊆ S := sdiff_subset.trans ht
  have h₁ : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₂ : Inside {k, i, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₃ : Inside {l, i, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have lu : u i ∈ low S i := by rw [hi]; simp [hui]
  have lv : v j ∈ low S j := by rw [hj]; simp [hvj]
  have hci : (N u).card ≤ cost S i := (near_count h hu hui huj).trans (cost_ge lu)
  have hcj : (N v).card ≤ cost S j := by
    have z := (near_count h₁ hv hvj hvi).trans (cost_ge lv)
    rw [centre_comm] at z
    exact z
  have sum : (Q.card : ℤ) ≤ R.card + cost S i + cost S j := by
    have h₄ : N u ∪ N v ⊆ Q := union_subset (filter_subset _ _) (filter_subset _ _)
    have h₅ : R.card + (N u ∪ N v).card = Q.card := card_sdiff_add_card_eq_card h₄
    have h₆ := card_union_le (N u) (N v)
    omega
  have avoid (x : W) (hx : x ∈ R) :
      x i = a ∧ x j = b ∧ x k ≠ u k ∧ x k ≠ v k ∧ x l ≠ u l := by
    obtain ⟨hQ, hn⟩ := mem_sdiff.mp hx
    have h₄ : x ∉ N u := fun e => hn (mem_union.mpr (.inl e))
    have h₅ : x ∉ N v := fun e => hn (mem_union.mpr (.inr e))
    exact ⟨(mem_centre.mp hQ).2.1,(mem_centre.mp hQ).2.2,
      fun e => h₄ (mem_filter.mpr ⟨hQ, Or.inl e⟩),
      fun e => h₅ (mem_filter.mpr ⟨hQ, Or.inl e⟩),
      fun e => h₄ (mem_filter.mpr ⟨hQ, Or.inr e⟩)⟩
  have eq (x : W) (hx : x ∈ R) (y : W) (hy : y ∈ R) :
      x i = y i ∧ x j = y j ∧ x k = y k := by
    obtain ⟨xi, xj, xu, xv, _⟩ := avoid x hx
    obtain ⟨yi, yj, yu, yv, _⟩ := avoid y hy
    exact ⟨xi.trans yi.symm, xj.trans yj.symm, third (u k) (v k) _ _ ne xu xv yu yv⟩
  have sk := plane_bound h₂ a b hk 1 (by omega) (by omega)
  have si : (low S i).card = 2 := by simp [hi]
  have sj : (low S j).card = 2 := by simp [hj]
  rw [cost_eq, cost_eq, si, sj]
  simp only [Nat.cast_ofNat]
  change S.card = Q.card + 3 at h3
  by_cases el : (low S l).card = 1
  · obtain ⟨d, ed⟩ := card_eq_one.mp el
    have nr : (R.image (output S l d)).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro v w hv hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
      obtain ⟨e, f, g⟩ := eq x hx y hy
      exact same_out h₃ rt x hx y hy e f g
    have hr := loss_on rt nr
    have sl : score S l = (S.card:ℤ) - 5 - loss S l d := by simp [score, ed]
    omega
  have rr : R.card ≤ 2 := by
    have hm : R.card ≤ ((univ : Finset A).erase (u l)).card := by
      apply card_le_card_of_injOn fun x => x l
      · exact fun x hx => mem_erase.mpr ⟨(avoid _ hx).2.2.2.2, mem_univ _⟩
      intro x hx y hy e
      obtain ⟨f, g, q⟩ := eq x hx y hy
      exact same_word h (rt hx) (rt hy) f g q e
    simpa using hm
  have sl : score S l = 0 := by
    simp [score, card_eq_zero.mp (show (low S l).card = 0 by omega)]
  omega

theorem double_case (h : Inside {i, j, k, l} S) (hg : 5 < S.card)
    (hi : (low S i).card = 2) (hj : (low S j).card = 2)
    (hk : (low S k).card ≤ 1) (hl : (low S l).card ≤ 1) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 5) := by
  obtain ⟨a, ha⟩ := main_value hi
  obtain ⟨b, hb⟩ := main_value hj
  have h₁ : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₂ : Inside {k, i, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₃ : Inside {l, i, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have hq := centre_bound ha hb
  by_cases small : S.card ≤ (centre S i a j b).card + 2
  · have t₁ := score_le S i
    have t₂ := score_le S j
    rw [hi] at t₁
    rw [hj] at t₂
    norm_num at t₁ t₂
    have sk := plane_bound h₂ a b hk 0 (by decide) (by omega)
    have sl := plane_bound h₃ a b hl 0 (by decide) (by omega)
    omega
  by_cases h3 : S.card = (centre S i a j b).card + 3
  · obtain ⟨v, hv, hvi, hvj⟩ := one_outside ha h3
    obtain ⟨u, hu, huj, hui⟩ := one_outside (j:=i) (b:=a) hb (by rw [centre_comm]; exact h3)
    by_cases e : u k ≠ v k
    · exact plane_three h hg ha hb hk hl h3 hu hv hui hvj huj hvi e
    by_cases f : u l ≠ v l
    · have hm : Inside {i, j, l, k} S := by
        simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
      have p := plane_three hm hg ha hb hl hk h3 hu hv hui hvj huj hvi f
      omega
    have ne : u ≠ v := fun w => hui ((congrFun w i).trans hvi)
    have lu : u i ∈ low S i := by rw [ha]; simp [hui]
    have lv : v j ∈ low S j := by rw [hb]; simp [hvj]
    have ek := not_ne_iff.mp e
    have el := not_ne_iff.mp f
    have li := (loss_pair hu rfl hv ne (out_agree h hv hu rfl ek.symm el.symm)).trans (cost_ge lu)
    have lj := (loss_pair hv rfl hu ne.symm (out_agree h₁ hu hv rfl ek el)).trans (cost_ge lv)
    have sk := plane_bound h₂ a b hk 1 (by decide) (by omega)
    have sl := plane_bound h₃ a b hl 1 (by decide) (by omega)
    rw [cost_eq, cost_eq, hi, hj]
    simp only [Nat.cast_ofNat]
    omega
  by_cases he : S.card = 6
  · have si := double_bonus h ha hb (n:=1) (by decide) (by omega) (by omega)
    have sj := double_bonus h₁ hb ha (n:=1) (by decide)
      (by rw [centre_comm]; omega) (by rw [centre_comm]; omega)
    have sk := score_le S k
    have sl := score_le S l
    rw [he] at sk sl
    norm_num at sk sl
    omega
  have si := double_bonus h ha hb (n:=2) (by decide) (by omega) (by omega)
  have sj := double_bonus h₁ hb ha (n:=2) (by decide)
    (by rw [centre_comm]; omega) (by rw [centre_comm]; omega)
  have sk := plane_bound h₂ a b hk 2 (by decide) (by omega)
  have sl := plane_bound h₃ a b hl 2 (by decide) (by omega)
  omega

end

/-! ## At least three concentrated directions

The common line of three heavy layers contains q ≤ 3 words. For
each other word, charge its losses in the exceptional coordinates
and a small fixed amount per exception. There are at most six
exceptions in total. A word with one exception sees the whole line.
When the line is full a word with two exceptions sees a word on it.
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

def fee (S : Finset W) (B : ℤ) (i : I) (a : A) (x : W) : ℤ :=
  if x i = a then 0 else 2 * loss S i (x i) + B

theorem fee_sum (hi : low S i = univ.erase a) {B : ℤ} (hb : 0 ≤ B) :
    ∑ x ∈ S, fee S B i a x ≤ 2 * cost S i + 2 * B := by
  let R := S.filter fun x => x i ≠ a
  let f := fun x : W => x i
  have hf : Set.InjOn f ↑R := by
    intro x hx y hy e
    have le : x i ∈ low S i := by rw [hi]; simp [(mem_filter.mp hx).2]
    exact card_le_one_iff.mp (mem_low.mp le)
      (mem_slice.mpr ⟨(mem_filter.mp hx).1, rfl⟩)
      (mem_slice.mpr ⟨(mem_filter.mp hy).1, Eq.symm e⟩)
  have hs : R.image f ⊆ low S i := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [hi]
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2, mem_univ _⟩
  calc
    _ = ∑ x ∈ R, (2 * loss S i (x i) + B) := by
      unfold R
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases e : x i = a <;> simp [fee, e]
    _ = ∑ z ∈ R.image f, (2 * loss S i z + B) := by rw [sum_image hf]
    _ ≤ ∑ z ∈ low S i, (2 * loss S i z + B) := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro z _ _
      have := loss_nonneg S i z
      omega
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const]
      simp [cost, hi]

theorem line_inj (h : Inside {i, j, k, l} S) :
    Set.InjOn (fun x : W => x l) ↑(line S i a j b k c) := by
  intro x hx y hy e
  obtain ⟨hx, xi, xj, xk⟩ := mem_line.mp hx
  obtain ⟨hy, yi, yj, yk⟩ := mem_line.mp hy
  exact same_word h hx hy (xi.trans yi.symm) (xj.trans yj.symm) (xk.trans yk.symm) e

theorem line_size (h : Inside {i, j, k, l} S) (a b c : A) :
    (line S i a j b k c).card ≤ 3 := by
  have hq := card_le_univ ((line S i a j b k c).image fun x => x l)
  rw [card_image_of_injOn (line_inj h)] at hq
  simpa using hq

theorem line_hits (h : Inside {i, j, k, l} S)
    (hc : (line S i a j b k c).card = 3) (d : A) :
    ∃ u ∈ line S i a j b k c, u l = d := by
  have he : (line S i a j b k c).image (fun x => x l) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn (line_inj h), hc]; simp)
  exact mem_image.mp (by rw [he]; simp)

theorem full_loss (h : Inside {i, j, k, l} S) (hc : (line S i a j b k c).card = 3)
    {x : W} (hx : x ∈ S) (ei : x i ≠ a) (e : x j = b ∨ x k = c) :
    1 ≤ loss S i (x i) := by
  obtain ⟨u, hu, el⟩ := line_hits h hc (x l)
  obtain ⟨us, ui, uj, uk⟩ := mem_line.mp hu
  have ne : x ≠ u := fun e => ei ((congrFun e i).trans ui)
  apply loss_pair hx rfl us ne
  rcases e with ej | ek
  · have hm : Inside {i, k, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
    exact out_agree hm us hx rfl (uj.trans ej.symm) el
  · exact out_agree h us hx rfl (uk.trans ek.symm) el

theorem solo_loss (h : Inside {i, j, k, l} S) (hj : low S j = univ.erase b)
    (hk : low S k = univ.erase c) {x : W}
    (hx : x ∈ S) (ei : x i ≠ a) (ej : x j = b) (ek : x k = c) :
    max ((S.card : ℤ) - 5) (line S i a j b k c).card ≤ loss S i (x i) := by
  let P := centre S j b k c
  have xp : x ∈ P := mem_centre.mpr ⟨hx, ej, ek⟩
  have hq : insert x (line S i a j b k c) ⊆ P := by
    refine insert_subset xp ?_
    exact fun u hu => mem_centre.mpr ⟨(mem_line.mp hu).1,(mem_line.mp hu).2.2⟩
  have e : x ∉ line S i a j b k c := by simp [ei]
  have hz := card_le_card hq
  rw [card_insert_of_notMem e] at hz
  have h₁ : Inside {i, l, j, k} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have ht : ((P.erase x).card : ℤ) ≤ loss S i (x i) := by
    apply collapse hx rfl (fun y hy => (mem_centre.mp (mem_erase.mp hy).2).1) (notMem_erase _ _)
    intro y hy
    obtain ⟨hs, yj, yk⟩ := mem_centre.mp (mem_erase.mp hy).2
    exact out_agree h₁ hs hx rfl (yj.trans ej.symm) (yk.trans ek.symm)
  have hp : S.card ≤ P.card + 4 := centre_bound hj hk
  rw [card_erase_of_mem xp] at ht
  omega

theorem fee_nonneg (S : Finset W) {B : ℤ} (hb : 0 ≤ B) (i : I) (a : A) (x : W) :
    0 ≤ fee S B i a x := by
  have h := loss_nonneg S i (x i)
  unfold fee
  split <;> omega

theorem axis_spend (h : Inside {i, j, k, l} S)
    (hj : low S j = univ.erase b) (hk : low S k = univ.erase c)
    {x : W} (hx : x ∈ S) (ei : x i ≠ a) {A₀ B : ℤ}
    (one : A₀ ≤ 2 * max ((S.card : ℤ) - 5) ((line S i a j b k c).card : ℤ) + B)
    (two : 2 * B < A₀ → (line S i a j b k c).card = 3 ∧ A₀ ≤ 2 * B + 4) :
    B ≤ fee S B i a x ∧
    (x j = b → x k = c → A₀ ≤ fee S B i a x) ∧
    (x j = b ∨ x k = c → A₀ ≤ 2 * fee S B i a x) := by
  have hn := loss_nonneg S i (x i)
  rw [fee, ite_eq_right ei]
  refine ⟨by omega,?_,?_⟩
  · intro ej ek
    have hm := solo_loss h hj hk hx ei ej ek
    omega
  · intro e
    by_cases ht : 2 * B < A₀
    · obtain ⟨hf, ha⟩ := two ht
      have hm := full_loss h hf hx ei e
      omega
    omega

theorem spend_point (h : Inside {i, j, k, l} S)
    (hi : low S i = univ.erase a) (hj : low S j = univ.erase b)
    (hk : low S k = univ.erase c) {A₀ B : ℤ} (hb : 0 ≤ B) (cap : A₀ ≤ 3 * B)
    (one : A₀ ≤ 2 * max ((S.card : ℤ) - 5) ((line S i a j b k c).card : ℤ) + B)
    (two : 2 * B < A₀ → (line S i a j b k c).card = 3 ∧ A₀ ≤ 2 * B + 4)
    (x : W) (hx : x ∈ S) :
    (if axis i a j b k c x then 0 else A₀) ≤
      fee S B i a x + fee S B j b x + fee S B k c x := by
  have h₁ : Inside {j, i, k, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have h₂ : Inside {k, i, j, l} S := by
      simpa only [Inside, mem_insert, mem_singleton, or_left_comm, or_assoc, or_comm] using h
  have e₁ : line S i a j b k c = line S j b i a k c := by
    ext; simp [and_left_comm]
  have e₂ : line S i a j b k c = line S k c i a j b := by
    ext; simp [and_assoc, and_comm]
  have ci (e : x i ≠ a) := axis_spend h hj hk hx e one two
  have cj (e : x j ≠ b) := axis_spend h₁ hi hk hx e (e₁ ▸ one) (e₁ ▸ two)
  have ck (e : x k ≠ c) := axis_spend h₂ hi hj hx e (e₂ ▸ one) (e₂ ▸ two)
  have n₁ := fee_nonneg S hb i a x
  have n₂ := fee_nonneg S hb j b x
  have n₃ := fee_nonneg S hb k c x
  by_cases g : axis i a j b k c x
  · rw [ite_eq_left g]
    omega
  rw [ite_eq_right g]
  by_cases u : x i = a
  · by_cases v : x j = b
    · have w : x k ≠ c := fun e => g ⟨u, v, e⟩
      have := (ck w).2.1 u v
      omega
    by_cases w : x k = c
    · have := (cj v).2.1 u w
      omega
    have t := (cj v).2.2 (.inl u)
    have s := (ck w).2.2 (.inl u)
    omega
  by_cases v : x j = b
  · by_cases w : x k = c
    · have := (ci u).2.1 v w
      omega
    have t := (ci u).2.2 (.inl v)
    have s := (ck w).2.2 (.inr v)
    omega
  by_cases w : x k = c
  · have t := (ci u).2.2 (.inr w)
    have s := (cj v).2.2 (.inr w)
    omega
  have t := (ci u).1
  have s := (cj v).1
  have r := (ck w).1
  omega

theorem spend_total (h : Inside {i, j, k, l} S)
    (hi : low S i = univ.erase a) (hj : low S j = univ.erase b)
    (hk : low S k = univ.erase c) {A₀ B : ℤ} (hb : 0 ≤ B) (cap : A₀ ≤ 3 * B)
    (one : A₀ ≤ 2 * max ((S.card : ℤ) - 5) ((line S i a j b k c).card : ℤ) + B)
    (two : 2 * B < A₀ → (line S i a j b k c).card = 3 ∧ A₀ ≤ 2 * B + 4) :
    ((S.card : ℤ) - (line S i a j b k c).card) * A₀ ≤
      2 * (cost S i + cost S j + cost S k) + 6 * B := by
  have he := sum_le_sum (s:=S) (spend_point h hi hj hk hb cap one two)
  have f : (∑ x ∈ S, if axis i a j b k c x then 0 else A₀) =
      ((S.card : ℤ) - (line S i a j b k c).card) * A₀ := by
    calc
      _ = ∑ x ∈ S, (A₀ - if axis i a j b k c x then A₀ else 0) := by
        apply sum_congr rfl
        intro x _
        split <;> simp
      _ = _ := by
        rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
          sub_mul]
        rfl
  rw [f, sum_add_distrib, sum_add_distrib] at he
  have h₁ := fee_sum hi hb
  have h₂ := fee_sum hj hb
  have h₃ := fee_sum hk hb
  omega

theorem triple_case (h : Inside {i, j, k, l} S) (hg : 5 < S.card)
    (hi : (low S i).card = 2) (hj : (low S j).card = 2) (hk : (low S k).card = 2) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 5) := by
  obtain ⟨a, ha⟩ := main_value hi
  obtain ⟨b, hb⟩ := main_value hj
  obtain ⟨c, hc⟩ := main_value hk
  have sz := line_size h a b c
  have tot : 4 * ((S.card : ℤ) - 5) ≤ cost S i + cost S j + cost S k := by
    by_cases e3 : (line S i a j b k c).card = 3
    · have r := spend_total h ha hb hc (A₀:=9) (B:=3)
        (by decide) (by decide) (by omega) (by omega)
      omega
    by_cases e2 : 2 ≤ max ((S.card : ℤ) - 5) ((line S i a j b k c).card : ℤ)
    · have r := spend_total h ha hb hc (A₀:=8) (B:=4)
        (by decide) (by decide) (by omega) (by omega)
      omega
    have r := spend_total h ha hb hc (A₀:=4) (B:=2)
      (by decide) (by decide) (by omega) (by omega)
    omega
  have sl : score S l ≤ 2 * ((S.card : ℤ) - 5) :=
    (score_le S l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast low_cap hg l) (by omega))
  rw [cost_eq, cost_eq, cost_eq, hi, hj, hk]
  simp only [Nat.cast_ofNat]
  omega

end

/-! ## The local estimate
-/

section

theorem two_heavy {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S)
    (hg : 5 < S.card) (hi : (low S i).card = 2) (hj : (low S j).card = 2) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 5) := by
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

theorem small_score {S : Finset W} (hg : S.card ≤ 5) (i : I) :
    score S i ≤ (S.card : ℤ) - 5 := by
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
    omega
  have hn : (1 : ℤ) ≤ (low S i).card := by omega
  simpa using mul_le_mul_of_nonpos_right hn (show (S.card : ℤ) - 5 ≤ 0 by omega)

theorem four_scores {S : Finset W} {i j k l : I} (h : Inside {i, j, k, l} S)
    (hg : 5 < S.card) (hi : (low S i).card = 2) :
    score S i + score S j + score S k + score S l ≤ 4 * ((S.card : ℤ) - 5) := by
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
  by_cases ee : (low S j).card = 1 ∧ (low S k).card = 1 ∧ (low S l).card = 1
  · exact single_case h hi ee.1 ee.2.1 ee.2.2
  have he : ((low S i).card : ℤ) + (low S j).card + (low S k).card + (low S l).card ≤ 4 := by omega
  have hs := mul_le_mul_of_nonneg_right he (show 0 ≤ (S.card : ℤ) - 5 by omega)
  simp only [add_mul] at hs
  exact (add_le_add (add_le_add (add_le_add (score_le S i) (score_le S j))
    (score_le S k)) (score_le S l)).trans hs

theorem face_bound (F : Finset I) (S : Finset W) (hc : F.card = 4) (h : Inside F S) :
    ∑ i ∈ F, score S i ≤ 4 * ((S.card : ℤ) - 5) := by
  by_cases heavy : 5 < S.card ∧ ∃ i ∈ F, (low S i).card = 2
  · obtain ⟨hg, i, hi, he⟩ := heavy
    obtain ⟨j, k, l, hjk, hjl, hkl, h₁⟩ := card_eq_three.mp
      (show (F.erase i).card = 3 by rw [card_erase_of_mem hi, hc])
    have h₂ : F = {i, j, k, l} := by rw [← h₁, insert_erase hi]
    have h₃ : i ∉ ({j, k, l} : Finset I) := by rw [← h₁]; simp
    have h₄ : j ∉ ({k, l} : Finset I) := by simp [hjk, hjl]
    rw [h₂, sum_insert h₃, sum_insert h₄, sum_pair hkl, ← add_assoc, ← add_assoc]
    rw [h₂] at h
    exact four_scores h hg he
  have hs : ∀ i ∈ F, score S i ≤ (S.card : ℤ) - 5 := by
    intro i hi
    by_cases hg : S.card ≤ 5
    · exact small_score hg i
    have he : (low S i).card ≠ 2 := fun e => heavy ⟨by omega, i, hi, e⟩
    have hb := low_cap (show 5 < S.card by omega) i
    have hn : ((low S i).card : ℤ) ≤ 1 := by omega
    exact (score_le S i).trans (by
      simpa using mul_le_mul_of_nonneg_right hn (show 0 ≤ (S.card : ℤ) - 5 by omega))
  simpa [hc, mul_sub] using sum_le_sum hs

end

/-! ## An integer quadratic inequality

For each coordinate, summing over its three values has eigenvalues 0 and 3.
We split the quadratic form into the two corresponding terms over the
integers, with no division. The resulting scalar inequality only concerns
integers congruent to 2 modulo 3.
-/

section

private def lineSum (i : I) (f : W → ℤ) (x : W) : ℤ :=
  ∑ a : A, f (Function.update x i a)

private theorem line_twice (i : I) (f : W → ℤ) (x : W) :
    lineSum i (lineSum i f) x = 3 * lineSum i f x := by
  simp [lineSum, A]

private theorem line_comm {i j : I} (h : i ≠ j) (f : W → ℤ) (x : W) :
    lineSum i (lineSum j f) x = lineSum j (lineSum i f) x := by
  simp only [lineSum]
  rw [sum_comm]
  simp only [Function.update_comm h]

private def exchange (i : I) : W × A ≃ W × A where
  toFun t := (Function.update t.1 i t.2, t.1 i)
  invFun t := (Function.update t.1 i t.2, t.1 i)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

private theorem line_adjoint (i : I) (f g : W → ℤ) :
    ∑ x, lineSum i f x * g x = ∑ x, f x * lineSum i g x := by
  have e := (exchange i).sum_comp
    (fun t : W × A => f t.1 * g (Function.update t.1 i t.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simpa [exchange, lineSum, sum_mul, mul_sum] using e

private def remainder (i : I) (f : W → ℤ) (x : W) : ℤ :=
  3 * f x - lineSum i f x

private theorem orthogonal (i : I) (f g : W → ℤ) :
    ∑ x, lineSum i f x * remainder i g x = 0 := by
  rw [line_adjoint]
  have h (x : W) : lineSum i (remainder i g) x = 0 := by
    simp only [lineSum, remainder, sum_sub_distrib, ← mul_sum]
    exact sub_eq_zero.mpr (line_twice i g x).symm
  simp [h]

private def energy (f g : W → ℤ) : ℤ :=
  ∑ x, (g x * g x - f x * g x - 2 * (f x * f x))

private theorem energy_split (i : I) (f g : W → ℤ) :
    9 * energy f g = energy (lineSum i f) (lineSum i g) +
      energy (remainder i f) (remainder i g) := by
  have h : 9 * energy f g = energy (lineSum i f) (lineSum i g) +
        energy (remainder i f) (remainder i g) +
        2 * ∑ x, lineSum i g x * remainder i g x -
        ∑ x, lineSum i f x * remainder i g x -
        ∑ x, lineSum i g x * remainder i f x -
        4 * ∑ x, lineSum i f x * remainder i f x := by
    unfold energy
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold remainder
    ring
  simpa only [orthogonal, mul_zero, add_zero, sub_zero] using h

private def partialBall (J : Finset I) (n : ℤ) (f : W → ℤ) (x : W) : ℤ :=
  (∑ j ∈ J, lineSum j f x) + (3 * n + 2) * f x

private theorem split_line {i : I} {J : Finset I} (hi : i ∉ J) (n : ℤ) (f : W → ℤ) :
    lineSum i (partialBall (insert i J) n f) = partialBall J (n + 1) (lineSum i f) := by
  funext x
  have h : (∑ a : A, ∑ j ∈ J, lineSum j f (Function.update x i a)) =
      ∑ j ∈ J, lineSum j (lineSum i f) x := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    exact line_comm (fun e : i = j => hi (e.symm ▸ hj)) f x
  unfold partialBall
  rw [lineSum]
  simp only [sum_insert hi, sum_add_distrib, ← mul_sum, h]
  have h2 : (∑ a : A, lineSum i f (Function.update x i a)) = 3 * lineSum i f x :=
    line_twice i f x
  rw [h2]
  change 3 * lineSum i f x + _ + (3 * n + 2) * lineSum i f x = _
  ring

private theorem split_remainder {i : I} {J : Finset I} (hi : i ∉ J) (n : ℤ) (f : W → ℤ) :
    remainder i (partialBall (insert i J) n f) =
      partialBall J n (remainder i f) := by
  funext x
  have h (j : I) : lineSum j (remainder i f) x =
      3 * lineSum j f x - lineSum j (lineSum i f) x := by
    simp only [lineSum, remainder, sum_sub_distrib, ← mul_sum]
  rw [remainder, split_line hi]
  simp only [partialBall, sum_insert hi, h, sum_sub_distrib, ← mul_sum, remainder]
  ring

private theorem positive_energy (J : Finset I) (n : ℤ) (f : W → ℤ) :
    0 ≤ energy f (partialBall J n f) := by
  induction J using Finset.induction_on generalizing n f with
  | empty =>
    apply sum_nonneg
    intro x _
    have h : 0 ≤ n * (n + 1) := by
      by_cases hn : 0 ≤ n
      · exact mul_nonneg hn (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simp only [partialBall, sum_empty, zero_add]
    convert mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ 9 by decide) h) (mul_self_nonneg (f x))
      using 1
    ring
  | @insert i J hi ih =>
    have h := energy_split i f (partialBall (insert i J) n f)
    rw [split_line hi, split_remainder hi] at h
    have h₀ := ih (n + 1) (lineSum i f)
    have h₁ := ih n (remainder i f)
    omega

private def indicator (C : Finset W) (x : W) : ℤ := if x ∈ C then 1 else 0

private def multiplicity (C : Finset W) (x : W) : ℤ :=
  (C.filter fun c => hammingDist x c ≤ 1).card

private theorem indicator_sum (C : Finset W) :
    ∑ x, indicator C x = (C.card : ℤ) := by
  simp [indicator]

private theorem indicator_eq (C : Finset W) (x : W) :
    indicator C x = ∑ c ∈ C, if x = c then 1 else 0 := by
  simp [indicator, sum_ite_eq]

private theorem count_change (x c : W) :
    (∑ i : I, ∑ a : A, if Function.update x i a = c then (1 : ℤ) else 0) =
      (if hammingDist x c ≤ 1 then 1 else 0) + 7 * (if x = c then 1 else 0) := by
  by_cases he : x = c
  · subst c
    have h (i : I) (a : A) : Function.update x i a = x ↔ a = x i := by
      constructor
      · intro e
        simpa using congrFun e i
      · rintro rfl
        simp
    simp [h, I]
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext he)
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [sum_eq_single_of_mem (c i) (mem_univ _)]
    · have h : Function.update x i (c i) = c ↔ hammingDist x c ≤ 1 := by
        constructor
        · intro e
          apply (card_le_card (t := ({i} : Finset I)) ?_).trans
          · simp
          intro j hj
          rw [mem_singleton]
          by_contra hji
          exact (mem_filter.mp hj).2 ((Function.update_of_ne hji _ _).symm.trans (congrFun e j))
        · intro hd
          funext j
          by_cases hji : j = i
          · simp [hji]
          · rw [Function.update_of_ne hji]
            by_contra hj
            exact hji (card_le_one_iff.mp hd (mem_filter.mpr ⟨mem_univ _, hj⟩)
              (mem_filter.mpr ⟨mem_univ _, hi⟩))
      simp [h, he]
    · intro a _ ha
      have hne : Function.update x i a ≠ c := by
        intro e
        exact ha ((Function.update_self i a x).symm.trans (congrFun e i))
      simp [hne]
  · intro j _ hji
    apply sum_eq_zero
    intro a _
    have hne : Function.update x j a ≠ c := by
      intro e
      exact hi ((Function.update_of_ne hji.symm _ _).symm.trans (congrFun e i))
    simp [hne]

private theorem ball_indicator (C : Finset W) (x : W) :
    partialBall univ (-3) (indicator C) x = multiplicity C x := by
  have h : (∑ i, lineSum i (indicator C) x) = multiplicity C x + 7 * indicator C x := by
    simp only [lineSum, indicator_eq]
    calc
      _ = ∑ c ∈ C, ∑ i : I, ∑ a : A,
          if Function.update x i a = c then (1 : ℤ) else 0 := by
        rw [sum_comm (s := C)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        simp only [count_change, sum_add_distrib, ← mul_sum]
        simp only [sum_boole, multiplicity]
  rw [partialBall, h]
  ring

private theorem multiplicity_sum (C : Finset W) :
    ∑ x, multiplicity C x = 17 * C.card := by
  have h (i : I) : ∑ x, lineSum i (indicator C) x = 3 * C.card := by
    have e := line_adjoint i (indicator C) (fun _ => 1)
    simpa [lineSum, A, ← mul_sum, indicator_sum, mul_comm] using e
  simp only [← ball_indicator, partialBall, sum_add_distrib, ← mul_sum, indicator_sum]
  rw [sum_comm]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private def shifted (C : Finset W) (x : W) : ℤ := 16 * indicator C x - 1

private theorem ball_shifted (C : Finset W) (x : W) :
    partialBall univ (-3) (shifted C) x = 16 * multiplicity C x - 17 := by
  have h (i : I) : lineSum i (shifted C) x = 16 * lineSum i (indicator C) x - 3 := by
    simp [lineSum, shifted, sum_sub_distrib, ← mul_sum, A]
  rw [← ball_indicator]
  simp only [partialBall, h, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, shifted]
  ring

private theorem pointwise_bound {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : 1 ≤ b) (hu : b ≤ 3) :
    (16 * b - 17) * (16 * b - 17) - (16 * a - 1) * (16 * b - 17) -
      2 * ((16 * a - 1) * (16 * a - 1)) ≤ 496 * b - 432 * a - 498 := by
  have h : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl | rfl <;> rcases h with rfl | rfl | rfl <;> decide

/-- A cover of multiplicity at most three needs at least 409 codewords. -/
theorem bounded_multiplicity (C : Finset W)
    (cov : CoveringCode.IsCovering 1 C)
    (hmax : ∀ x : W, (C.filter fun c => hammingDist x c ≤ 1).card ≤ 3) :
    409 ≤ C.card := by
  have h : 0 ≤ ∑ x, (496 * multiplicity C x - 432 * indicator C x - 498) := by
    apply (positive_energy univ (-3) (shifted C)).trans
    apply sum_le_sum
    intro x _
    rw [ball_shifted, shifted]
    apply pointwise_bound
    · unfold indicator
      split <;> simp
    · obtain ⟨c, hc, hd⟩ := cov x
      have hp : 0 < (C.filter fun u => hammingDist x u ≤ 1).card :=
        card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, hd⟩⟩
      unfold multiplicity
      omega
    · have := hmax x
      unfold multiplicity
      omega
  have hw : (univ : Finset W).card = 6561 := by
    rw [card_univ, Fintype.card_fun]
    simp [I, A]
  simp only [← mul_sum, sum_sub_distrib, multiplicity_sum, indicator_sum,
    sum_const, hw, nsmul_eq_mul] at h
  omega

theorem spectral_contradiction (C : Finset W)
    (cov : CoveringCode.IsCovering 1 C) (hC : C.card = 405)
    (hmax : ∀ x : W, (C.filter fun c => hammingDist x c ≤ 1).card ≤ 3) : False := by
  have := bounded_multiplicity C cov hmax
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
five fixed coordinates. Its projection is then a fresh point. -/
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
    (univ \ J).card = 5 := by
  rw [card_sdiff_of_subset (subset_univ _), hJ, card_univ]
  simp [I]

private theorem projected_sum {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) {J : Finset I} (hJ : J.card = 3)
    (x : W) (hm : (sectionCode C J x).card ≤ 1) :
    25 ≤ ∑ i ∈ univ \ J, (projected C J x i).card := by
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
  if (slice S i a).card ≤ 1 then ((S.image (output S i a)).card : ℤ) - 5 else 0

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
        ((projected C J x i).card : ℤ) - 5 else 0) := by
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

/-- The local score bound on every four-dimensional face implies that
a ternary radius-one cover in dimension eight has at least 405 words. -/
theorem from_faces
    (loc : ∀ (F : Finset I) (S : Finset W), F.card = 4 → Inside F S →
      ∑ i ∈ F, score S i ≤ 4 * ((S.card : ℤ) - 5)) :
    LeapsInBounds.CoveringCode.LowerBound 3 8 1 405 := by
  intro C cov
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W, 4 * (((sectionCode C F x).card : ℤ) - 5) :=
    (scores_nonneg cov).trans (sum_le_sum fun F hF =>
      sum_le_sum fun x _ => loc F _ (mem_directions.mp hF) (section_inside C F x))
  have hw : (univ : Finset W).card = 6561 := by
    rw [card_univ, Fintype.card_fun]
    simp [I, A]
  have hF : (directions 4).card = 70 := by
    rw [directions, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W, 4 * (((sectionCode C F x).card : ℤ) - 5)) =
      ∑ _ ∈ directions 4, 4 * ((C.card : ℤ) * 81 - 6561 * 5) := by
    apply sum_congr rfl
    intro F h
    rw [← mul_sum, sum_sub_distrib, ← Nat.cast_sum, section_sum, mem_directions.mp h,
      sum_const, hw, nsmul_eq_mul]
    simp
  rw [e, sum_const, hF, nsmul_eq_mul] at hu
  omega

/-! ## Consequences of equality in the global face count -/

private def LocalBound : Prop :=
  ∀ (F : Finset I) (S : Finset W), F.card = 4 → Inside F S →
    ∑ i ∈ F, score S i ≤ 4 * ((S.card : ℤ) - 5)

private def faceScore (C : Finset W) (F : Finset I) (x : W) : ℤ :=
  ∑ i ∈ F, score (sectionCode C F x) i

private def faceBound (C : Finset W) (F : Finset I) (x : W) : ℤ :=
  4 * (((sectionCode C F x).card : ℤ) - 5)

private theorem total_bound_eq_zero {C : Finset W} (hC : C.card = 405)
    {F : Finset I} (hF : F.card = 4) :
    ∑ x, faceBound C F x = 0 := by
  have hw : (univ : Finset W).card = 6561 := by
    rw [card_univ, Fintype.card_fun]
    simp [I, A]
  unfold faceBound
  rw [← mul_sum, sum_sub_distrib, ← Nat.cast_sum, section_sum, hF,
    sum_const, hw, nsmul_eq_mul, hC]
  decide

private theorem equality_scores (loc : LocalBound) {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) (hC : C.card = 405) :
    (∑ F ∈ directions 4, ∑ x, faceScore C F x) = 0 ∧
    ∀ F : Finset I, F.card = 4 → ∀ x, faceScore C F x = faceBound C F x := by
  have h (F : Finset I) (hF : F ∈ directions 4) (x : W) (_ : x ∈ univ) :
      faceScore C F x ≤ faceBound C F x :=
    loc F _ (mem_directions.mp hF) (section_inside C F x)
  have h0 : (∑ F ∈ directions 4, ∑ x, faceBound C F x) = 0 :=
    sum_eq_zero fun _ hF => total_bound_eq_zero hC (mem_directions.mp hF)
  have h1 (F : Finset I) (hF : F ∈ directions 4) :
      ∑ x, faceScore C F x ≤ ∑ x, faceBound C F x := sum_le_sum (h F hF)
  have h2 := le_antisymm (sum_le_sum h1) (h0.symm ▸ scores_nonneg cov)
  refine ⟨h2.trans h0, fun F hF x => ?_⟩
  have hf := mem_directions.mpr hF
  exact (sum_eq_sum_iff_of_le (h F hf)).mp
    ((sum_eq_sum_iff_of_le h1).mp h2 F hf) x (mem_univ x)

private def sliceCharge (C : Finset W) (J : Finset I) (x : W) : ℤ :=
  ∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i)

private theorem equality_charges {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hz : (∑ F ∈ directions 4, ∑ x, faceScore C F x) = 0)
    {J : Finset I} (hJ : J.card = 3) (x : W) : sliceCharge C J x = 0 := by
  have e : (∑ F ∈ directions 4, ∑ x, faceScore C F x) =
      3 * ∑ K ∈ directions 3, ∑ y, sliceCharge C K y := by
    have h : (∑ F ∈ directions 4, ∑ x, faceScore C F x) =
        ∑ F ∈ directions 4, ∑ i ∈ F, ∑ x, score (sectionCode C F x) i :=
      sum_congr rfl (fun _ _ => sum_comm)
    rw [h, reindex, mul_sum]
    apply sum_congr rfl
    intro K _
    unfold sliceCharge
    rw [sum_comm (s := univ), mul_sum]
    exact sum_congr rfl fun _ _ => score_sum C (mem_insert_self _ _)
  have z : (∑ K ∈ directions 3, ∑ y, sliceCharge C K y) = 0 := by omega
  have h (K : Finset I) (hk : K ∈ directions 3) (y : W) (_ : y ∈ univ) :
      0 ≤ sliceCharge C K y := charge_sum cov (mem_directions.mp hk) y
  have t := (sum_eq_zero_iff_of_nonneg (fun K hk => sum_nonneg (h K hk))).mp z
  have hj := mem_directions.mpr hJ
  exact (sum_eq_zero_iff_of_nonneg (h J hj)).mp (t J hj) x (mem_univ _)

/-- For an empty three-face there is no internal contribution, and all
27 projected words are needed. This gives strict positive charge. -/
private theorem no_empty {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hz : (∑ F ∈ directions 4, ∑ x, faceScore C F x) = 0)
    {J : Finset I} (hJ : J.card = 3) (x : W) : (sectionCode C J x).Nonempty := by
  rw [← card_pos]
  by_contra! hempty
  have hb := (card_le_card (fresh_cover cov J x)).trans (card_union_le _ _)
  rw [card_image_of_injective _ (Option.some_injective W),
      card_image_of_injective _ (Option.some_injective W), tile_card, hJ] at hb
  have ho := old_bound C hJ x
  have hbi : ((univ \ J).biUnion (fresh C J x)).card ≤
      ∑ i ∈ univ \ J, (projected C J x i).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_le_card (erase_subset _ _))
  have e : sliceCharge C J x =
      ∑ i ∈ univ \ J, (((projected C J x i).card : ℤ) - 5) := by
    apply sum_congr rfl
    intro i hi
    have hm : (sectionCode C J x).card ≤ 1 := by omega
    simp only [charge, section_slice C x (mem_sdiff.mp hi).2, projected, hm, ↓reduceIte]
  rw [equality_charges cov hz hJ x, sum_sub_distrib, ← Nat.cast_sum, sum_const,
    fixed_directions hJ, nsmul_eq_mul] at e
  omega

private theorem all_symbols {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hz : (∑ F ∈ directions 4, ∑ x, faceScore C F x) = 0)
    {F : Finset I} (hF : F.card = 4) (x : W) {i : I} (hi : i ∈ F) (a : A) :
    (slice (sectionCode C F x) i a).Nonempty := by
  have he : (F.erase i).card = 3 := by simp [card_erase_of_mem hi, hF]
  have h := no_empty cov hz he (Function.update x i a)
  rw [← section_slice C _ (notMem_erase i F), insert_erase hi, section_swap hi,
    Function.update_self] at h
  exact h

private theorem many_low {S : Finset W} {i : I}
    (h : ∀ a, (slice S i a).Nonempty) (hs : S.card < 5) :
    2 ≤ (low S i).card := by
  have ha (a : A) (_ : a ∈ univ) :
      2 ≤ (slice S i a).card + (if a ∈ low S i then 1 else 0) := by
    have hp := card_pos.mpr (h a)
    simp only [mem_low]
    split <;> omega
  have hsum := sum_le_sum ha
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
    slice_sum, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] at hsum
  omega

private theorem at_least_five {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hz : (∑ F ∈ directions 4, ∑ x, faceScore C F x) = 0)
    {F : Finset I} (hF : F.card = 4) (x : W)
    (he : faceScore C F x = faceBound C F x) : 5 ≤ (sectionCode C F x).card := by
  by_contra! hs
  let S := sectionCode C F x
  have h (i : I) (hi : i ∈ F) : score S i ≤ 2 * ((S.card : ℤ) - 5) := by
    have hk : 2 ≤ (low S i).card := many_low (all_symbols cov hz hF x hi) hs
    calc
      _ ≤ ∑ _ ∈ low S i, ((S.card : ℤ) - 5) :=
        sum_le_sum (fun a _ => sub_le_self _ (loss_nonneg S i a))
      _ = ((low S i).card : ℤ) * ((S.card : ℤ) - 5) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonpos_right (by omega) (by unfold S; omega)
  have hu := sum_le_sum h
  rw [sum_const, hF, nsmul_eq_mul] at hu
  change (∑ i ∈ F, score S i) = 4 * ((S.card : ℤ) - 5) at he
  change S.card < 5 at hs
  omega

private theorem five_words {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hC : C.card = 405) (hz : (∑ F ∈ directions 4, ∑ x, faceScore C F x) = 0)
    {F : Finset I} (hF : F.card = 4) (he : ∀ x, faceScore C F x = faceBound C F x)
    (x : W) : (sectionCode C F x).card = 5 := by
  have hn (y : W) (_ : y ∈ univ) : 0 ≤ faceBound C F y := by
    have := at_least_five cov hz hF y (he y)
    unfold faceBound
    omega
  have hh := (sum_eq_zero_iff_of_nonneg hn).mp (total_bound_eq_zero hC hF) x (mem_univ _)
  unfold faceBound at hh
  omega

private theorem low_injective {S : Finset W} {F : Finset I} (hS : S.card = 5)
    (h : (∑ i ∈ F, score S i) = 0) {i : I} (hi : i ∈ F) {a : A} (ha : a ∈ low S i) :
    Set.InjOn (output S i a) ↑S := by
  have hn (j : I) (b : A) (_ : b ∈ low S j) :
      (S.card : ℤ) - 5 - loss S j b ≤ 0 := by
    have := loss_nonneg S j b
    omega
  have hi' := (sum_eq_zero_iff_of_nonpos (fun j _ => sum_nonpos (hn j))).mp h i hi
  have ht := (sum_eq_zero_iff_of_nonpos (hn i)).mp hi' a ha
  apply card_image_iff.mp
  unfold loss at ht
  omega

private theorem third_letter (a b : A) : ∃ c : A, c ≠ a ∧ c ≠ b := by
  have h : ({a, b} : Finset A).card < (univ : Finset A).card := by
    apply (card_insert_le _ _).trans_lt
    simp [A]
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨c, by simpa using hc⟩

private theorem near_direction (x c : W) (hd : hammingDist x c ≤ 1) :
    ∃ i : I, ∀ j, j ≠ i → c j = x j := by
  by_cases he : x = c
  · exact ⟨0, fun _ _ => by rw [he]⟩
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext he)
  exact ⟨i, fun j hj => (unique_change hd hi j hj).symm⟩

/-- Four words near x would fit into a single four-face S with one
remaining word z. In each free direction a symbol different from both
those of x and z has to occur. This uses all four directions exactly
once. The corresponding singleton projection then has a collision. -/
private theorem no_four_near {S T : Finset W} {F : Finset I} (x : W)
    (d : W → I) (hd : ∀ c ∈ T, ∀ j, j ≠ d c → c j = x j)
    (hT : T.card = 4) (hF : F.card = 4) (hS : S.card = 5) (ht : T ⊆ S)
    (hall : ∀ i ∈ F, ∀ a, (slice S i a).Nonempty)
    (hs : (∑ i ∈ F, score S i) = 0) : False := by
  have hdiff : (S \ T).card = 1 := by rw [card_sdiff_of_subset ht, hT, hS]
  obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
  have belongs {u : W} (hu : u ∈ S) (i : I) (h : u i ≠ z i) : u ∈ T := by
    by_contra hv
    have e : u ∈ S \ T := mem_sdiff.mpr ⟨hu, hv⟩
    rw [hz, mem_singleton] at e
    exact h (congrFun e i)
  have forced {u : W} (hu : u ∈ T) (i : I) (h : u i ≠ x i) : d u = i := by
    by_contra he
    exact h (hd u hu i (Ne.symm he))
  have hsub : F ⊆ T.image d := by
    intro i hi
    obtain ⟨a, hax, haz⟩ := third_letter (x i) (z i)
    obtain ⟨u, hu⟩ := hall i hi a
    obtain ⟨hus, he⟩ := mem_slice.mp hu
    have hut := belongs hus i (he.symm ▸ haz)
    exact mem_image.mpr ⟨u, hut, forced hut i (he.symm ▸ hax)⟩
  have hinj : Set.InjOn d ↑T := by
    apply card_image_iff.mp
    have h := card_le_card hsub
    exact le_antisymm card_image_le (by omega)
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨a, hax, haz⟩ := third_letter (x i) (z i)
  have single {u : W} (hu : u ∈ slice S i a) : u ∈ T ∧ d u = i := by
    obtain ⟨hus, he⟩ := mem_slice.mp hu
    have hut := belongs hus i (he.symm ▸ haz)
    exact ⟨hut, forced hut i (he.symm ▸ hax)⟩
  have ha : a ∈ low S i := by
    rw [mem_low, card_le_one_iff]
    intro u v hu hv
    exact hinj (single hu).1 (single hv).1 ((single hu).2.trans (single hv).2.symm)
  obtain ⟨u, hu⟩ := hall i hi a
  obtain ⟨hut, hdu⟩ := single hu
  obtain ⟨hus, hua⟩ := mem_slice.mp hu
  obtain ⟨v, hvt, hvu⟩ := exists_mem_ne (show 1 < T.card by omega) u
  have e : output S i a v = none := by
    apply out_near (j := d v) hus hua
    intro j hji hjv
    exact (hd v hvt j hjv).trans (hd u hut j (hdu.symm ▸ hji)).symm
  exact hvu (low_injective hS hs hi ha (ht hvt) hus (e.trans (output_self hus hua).symm))

private theorem equality_multiplicity (loc : LocalBound) {C : Finset W}
    (cov : CoveringCode.IsCovering 1 C) (hC : C.card = 405) (x : W) :
    (C.filter fun c => hammingDist x c ≤ 1).card ≤ 3 := by
  obtain ⟨hz, he⟩ := equality_scores loc cov hC
  by_contra! h
  obtain ⟨T, _, ht, hT⟩ := exists_subsuperset_card_eq
    (empty_subset (C.filter fun c => hammingDist x c ≤ 1)) (n := 4) (by simp) h
  have e (c : W) : ∃ i : I, c ∈ T → ∀ j, j ≠ i → c j = x j := by
    by_cases hc : c ∈ T
    · obtain ⟨i, hi⟩ := near_direction x c (mem_filter.mp (ht hc)).2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun hu => (hc hu).elim⟩
  choose d hd using e
  have hle : (T.image d).card ≤ 4 := card_image_le.trans hT.le
  obtain ⟨F, hf, _, hF⟩ := exists_subsuperset_card_eq (subset_univ _) hle (by simp [I])
  have hS := five_words cov hC hz hF (he F hF) x
  have hsub : T ⊆ sectionCode C F x := by
    intro c hc
    have hdc : d c ∈ F := hf (mem_image_of_mem d hc)
    refine mem_section.mpr ⟨(mem_filter.mp (ht hc)).1, fun j hj => hd c hc j ?_⟩
    exact fun hji => hj (hji.symm ▸ hdc)
  apply no_four_near x d hd hT hF hS hsub (fun _ hi => all_symbols cov hz hF x hi)
  change faceScore C F x = 0
  rw [he F hF, faceBound, hS]
  decide

/-- Equality in the face bound forces multiplicity at most three, ruled
out by the quadratic inequality for the ball operator. -/
theorem from_faces_strict
    (loc : ∀ (F : Finset I) (S : Finset W), F.card = 4 → Inside F S →
      ∑ i ∈ F, score S i ≤ 4 * ((S.card : ℤ) - 5)) :
    LeapsInBounds.CoveringCode.LowerBound 3 8 1 406 := by
  intro C cov
  have h := from_faces loc C cov
  by_contra! ht
  have hC : C.card = 405 := by omega
  exact spectral_contradiction C cov hC (equality_multiplicity loc cov hC)

end

/-- Lower bound for the eight-match football pools problem. -/
public theorem lower_8_1 : LeapsInBounds.CoveringCode.LowerBound 3 8 1 406 :=
  from_faces_strict face_bound

end LeapsInBounds.Proofs.TernaryCoveringEightMatches
