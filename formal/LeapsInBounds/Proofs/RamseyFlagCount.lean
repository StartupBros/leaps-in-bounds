module

public import LeapsInBounds.Proofs.RamseyEdgeCounting
import all LeapsInBounds.Proofs.RamseyCounting
import all LeapsInBounds.Proofs.RamseyEdgeCounting
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting over ordered quadruples

A function `g` of the colors among four points, summed over all ordered quadruples of distinct
points of a coloring, is at most `0` for several families of `g`: the degrees, the common
neighbors and the edge bounds of the smaller cells, and minus a sum of squares. If some
nonnegative combination of these is positive on every coloring of four points without a
forbidden clique, after summing over the `24` orders, then no coloring of `n ≥ 4` points exists
(`bound_of_quadruples`).

This is the flag algebra method (Razborov 2007) with the smaller Ramsey numbers as further
constraints. Counting in neighborhoods with such caps goes back to Goodman (1959) and Graver and
Yackel (1968); certificates of this kind for single three-color cells are in L. Dauth,
*Neighbourhood counting and new bounds for small three-colour Ramsey numbers* (preprint, 2026).
-/

namespace LeapsInBounds.Proofs.RamseyCounting

open Finset

public section

variable {r n : ℕ} {V : Type} [DecidableEq V] {col : V → V → Fin r} {S : Finset V}

/-- The colors among four points. -/
abbrev Pattern (r : ℕ) := Fin 4 → Fin 4 → Fin r

def pattern (col : V → V → Fin r) (q : Fin 4 → V) : Pattern r := fun a b => col (q a) (q b)

/-- The ordered quadruples of distinct points of `S`. -/
def quads (S : Finset V) : Finset (Fin 4 → V) :=
  (Fintype.piFinset fun _ => S).filter Function.Injective

/-- The sum of `g` over the ordered quadruples. -/
def over (col : V → V → Fin r) (S : Finset V) (g : Pattern r → ℤ) : ℤ :=
  ∑ q ∈ quads S, g (pattern col q)

lemma mem_quads {q : Fin 4 → V} : q ∈ quads S ↔ (∀ i, q i ∈ S) ∧ Function.Injective q := by
  simp [quads]

/-- Reordering the four points permutes the quadruples. -/
lemma over_reorder (σ : Equiv.Perm (Fin 4)) (g : Pattern r → ℤ) :
    over col S (fun x => g fun a b => x (σ a) (σ b)) = over col S g := by
  unfold over
  refine sum_bij' (fun q _ => q ∘ σ) (fun q _ => q ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_quads] at hq ⊢
    exact ⟨fun i => hq.1 _, hq.2.comp σ.injective⟩
  · intro q hq
    rw [mem_quads] at hq ⊢
    exact ⟨fun i => hq.1 _, hq.2.comp σ.symm.injective⟩
  · intro q _
    funext i
    simp
  · intro q _
    funext i
    simp
  · intro q _
    rfl

/-- No clique on `k c` of the four points has all its sides of color `c`. -/
@[expose] def Allowed (k : Fin r → ℕ) (x : Pattern r) : Prop :=
  ∀ c, ∀ T : Finset (Fin 4), T.card = k c → ¬ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → x a b = c

lemma allowed_pattern {k : Fin r → ℕ} (free : Free col S k) {q : Fin 4 → V} (hq : q ∈ quads S) :
    Allowed k (pattern col q) := by
  intro c T hT hmono
  rw [mem_quads] at hq
  refine free c (T.image q) (fun v hv => ?_) (by rw [card_image_of_injective _ hq.2, hT])
    fun x hx y hy hxy => ?_
  · obtain ⟨a, _, rfl⟩ := mem_image.1 hv
    exact hq.1 a
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact hmono a ha b hb fun e => hxy (by rw [e])

lemma quads_nonempty (h : 4 ≤ #S) : (quads S).Nonempty := by
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq h
  obtain ⟨f⟩ : Nonempty (Fin 4 ≃ T) := ⟨(T.equivFinOfCardEq hcard).symm⟩
  refine ⟨fun i => (f i).1, mem_quads.2 ⟨fun i => hT (f i).2, fun a b e => ?_⟩⟩
  exact f.injective (Subtype.ext e)

/-- A combination that is positive on every allowed coloring of four points, summed over the
orders, has a positive sum. -/
lemma over_pos {k : Fin r → ℕ} (sym : ∀ x y, col x y = col y x) (free : Free col S k)
    (h4 : 4 ≤ #S) (g : Pattern r → ℤ)
    (pos : ∀ x : Pattern r, (∀ a b, x a b = x b a) → Allowed k x →
      0 < ∑ σ : Equiv.Perm (Fin 4), g fun a b => x (σ a) (σ b)) : 0 < over col S g := by
  have h : 0 < ∑ σ : Equiv.Perm (Fin 4), over col S (fun x => g fun a b => x (σ a) (σ b)) := by
    unfold over
    rw [sum_comm]
    exact sum_pos (fun q hq => pos _ (fun a b => sym _ _) (allowed_pattern free hq)) (quads_nonempty h4)
  simp only [over_reorder, sum_const, nsmul_eq_mul] at h
  exact pos_of_mul_pos_right h (Int.natCast_nonneg _)

/-- A cell is impossible on `n ≥ 4` points if a function of four points is positive on the
allowed colorings and has a sum `≤ 0` in every coloring without forbidden cliques. -/
theorem bound_of_quadruples {k : Fin r → ℕ} (h4 : 4 ≤ n) (g : Pattern r → ℤ)
    (pos : ∀ x : Pattern r, (∀ a b, x a b = x b a) → Allowed k x →
      0 < ∑ σ : Equiv.Perm (Fin 4), g fun a b => x (σ a) (σ b))
    (le : ∀ (V : Type) [DecidableEq V] (col : V → V → Fin r), (∀ x y, col x y = col y x) →
      ∀ S : Finset V, #S = n → Free col S k → over col S g ≤ 0) : Bound k n := by
  intro V _ col sym S₀ hS₀
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hS₀
  by_contra none
  have free : Free col S k := fun c T hT ht hm => none ⟨c, T, hT.trans hS, ht, hm⟩
  exact absurd (le V col sym S hcard free) (not_le.2 (over_pos sym free (hcard ▸ h4) g pos))

/-! ### Sums of quadruples as nested sums -/

/-- The points of `S` other than three given ones. -/
def others (S : Finset V) (u v w : V) : Finset V := ((S.erase u).erase v).erase w

lemma card_others {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) : #(others S u v w) = #S - 3 := by
  rw [others, card_erase_of_mem, card_erase_of_mem, card_erase_of_mem hu]
  · omega
  · exact mem_erase.2 ⟨uv.symm, hv⟩
  · exact mem_erase.2 ⟨vw.symm, mem_erase.2 ⟨uw.symm, hw⟩⟩

lemma sum_quads (f : V → V → V → V → ℤ) :
    ∑ q ∈ quads S, f (q 0) (q 1) (q 2) (q 3) =
      ∑ u ∈ S, ∑ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v, ∑ z ∈ others S u v w, f u v w z := by
  rw [sum_sigma' S (fun u => S.erase u), sum_sigma', sum_sigma']
  refine sum_bij' (fun q _ => ⟨⟨⟨q 0, q 1⟩, q 2⟩, q 3⟩) (fun p _ => ![p.1.1.1, p.1.1.2, p.1.2, p.2])
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_quads] at hq
    obtain ⟨mem, inj⟩ := hq
    have ne : ∀ a b : Fin 4, a ≠ b → q a ≠ q b := fun a b h e => h (inj e)
    simp only [others, mem_sigma, mem_erase]
    exact ⟨⟨⟨mem 0, ne 1 0 (by decide), mem 1⟩, ne 2 1 (by decide), ne 2 0 (by decide), mem 2⟩,
      ne 3 2 (by decide), ne 3 1 (by decide), ne 3 0 (by decide), mem 3⟩
  · rintro ⟨⟨⟨u, v⟩, w⟩, z⟩ h
    simp only [others, mem_sigma, mem_erase] at h
    obtain ⟨⟨⟨hu, vu, hv⟩, wv, wu, hw⟩, zw, zv, zu, hz⟩ := h
    refine mem_quads.2 ⟨fun i => ?_, fun a b e => ?_⟩
    · fin_cases i
      exacts [hu, hv, hw, hz]
    · fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd e vu.symm | exact absurd e vu | exact absurd e wu.symm | exact absurd e wu
        | exact absurd e zu.symm | exact absurd e zu | exact absurd e wv.symm | exact absurd e wv
        | exact absurd e zv.symm | exact absurd e zv | exact absurd e zw.symm | exact absurd e zw
  · intro q _
    funext i
    fin_cases i <;> rfl
  · rintro ⟨⟨⟨u, v⟩, w⟩, z⟩ _
    rfl
  · intro q _
    rfl

/-! ### The first family: a degree row -/

/-- If, for every triple of the wanted colors, at most `M` of the other points are joined to the
first point in color `i`, the row of the fourth point has a sum `≤ 0`. -/
theorem over_degree_le (a b c i : Fin r) (M : ℤ)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
      col u v = a → col u w = b → col v w = c →
      (#((others S u v w).filter fun z => col u z = i) : ℤ) ≤ M) :
    over col S (fun x => if x 0 1 = a ∧ x 0 2 = b ∧ x 1 2 = c then
      ((#S : ℤ) - 3) * (if x 0 3 = i then 1 else 0) - M else 0) ≤ 0 := by
  unfold over pattern
  rw [sum_quads fun u v w z => if col u v = a ∧ col u w = b ∧ col v w = c then
    ((#S : ℤ) - 3) * (if col u z = i then 1 else 0) - M else 0]
  refine sum_nonpos fun u hu => sum_nonpos fun v hv => sum_nonpos fun w hw => ?_
  obtain ⟨vu, hv'⟩ := mem_erase.1 hv
  obtain ⟨wv, hw'⟩ := mem_erase.1 hw
  obtain ⟨wu, hw''⟩ := mem_erase.1 hw'
  by_cases hc : col u v = a ∧ col u w = b ∧ col v w = c
  · have count := h u hu v hv' w hw'' vu.symm wu.symm wv.symm hc.1 hc.2.1 hc.2.2
    have size : (#(others S u v w) : ℤ) = (#S : ℤ) - 3 := by
      have h3 : 3 ≤ #S := by
        have : #{u, v, w} ≤ #S := card_le_card (by simp [insert_subset_iff, hu, hv', hw''])
        rwa [card_insert_of_notMem (by simp [vu.symm, wu.symm]), card_pair wv.symm] at this
      rw [card_others hu hv' hw'' vu.symm wu.symm wv.symm]
      omega
    simp only [ite_eq_left hc]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_boole, size]
    have h0 : (0 : ℤ) ≤ (#S : ℤ) - 3 := size ▸ Int.natCast_nonneg _
    have := mul_le_mul_of_nonneg_left count h0
    linarith
  · simp only [ite_eq_right hc, sum_const_zero, le_refl]

/-! ### The second family: a lower degree row -/

/-- If, for every triple of the wanted colors, at least `M` of the other points are joined to the
first point in color `i`, the reversed row has a sum `≤ 0`. -/
theorem over_degree_ge (a b c i : Fin r) (M : ℤ)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
      col u v = a → col u w = b → col v w = c →
      M ≤ (#((others S u v w).filter fun z => col u z = i) : ℤ)) :
    over col S (fun x => if x 0 1 = a ∧ x 0 2 = b ∧ x 1 2 = c then
      M - ((#S : ℤ) - 3) * (if x 0 3 = i then 1 else 0) else 0) ≤ 0 := by
  unfold over pattern
  rw [sum_quads fun u v w z => if col u v = a ∧ col u w = b ∧ col v w = c then
    M - ((#S : ℤ) - 3) * (if col u z = i then 1 else 0) else 0]
  refine sum_nonpos fun u hu => sum_nonpos fun v hv => sum_nonpos fun w hw => ?_
  obtain ⟨vu, hv'⟩ := mem_erase.1 hv
  obtain ⟨wv, hw'⟩ := mem_erase.1 hw
  obtain ⟨wu, hw''⟩ := mem_erase.1 hw'
  by_cases hc : col u v = a ∧ col u w = b ∧ col v w = c
  · have count := h u hu v hv' w hw'' vu.symm wu.symm wv.symm hc.1 hc.2.1 hc.2.2
    have size : (#(others S u v w) : ℤ) = (#S : ℤ) - 3 := by
      have h3 : 3 ≤ #S := by
        have : #{u, v, w} ≤ #S := card_le_card (by simp [insert_subset_iff, hu, hv', hw''])
        rwa [card_insert_of_notMem (by simp [vu.symm, wu.symm]), card_pair wv.symm] at this
      rw [card_others hu hv' hw'' vu.symm wu.symm wv.symm]
      omega
    simp only [ite_eq_left hc]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_boole, size]
    have h0 : (0 : ℤ) ≤ (#S : ℤ) - 3 := size ▸ Int.natCast_nonneg _
    have := mul_le_mul_of_nonneg_left count h0
    linarith
  · simp only [ite_eq_right hc, sum_const_zero, le_refl]

/-! ### The squares -/

/-- The identity behind both moment matrices. -/
lemma sum_sq (E : Finset V) (y : V → ℤ) (v0 : ℤ) :
    ∑ w ∈ E, ∑ z ∈ E.erase w,
        (v0 ^ 2 * #E + 2 * v0 * y w * #E + ((#E : ℤ) - 1) * (y w * y z) + y w ^ 2) =
      ((#E : ℤ) - 1) * (v0 * #E + ∑ w ∈ E, y w) ^ 2 := by
  have inner : ∀ w ∈ E, ∑ z ∈ E.erase w,
      (v0 ^ 2 * #E + 2 * v0 * y w * #E + ((#E : ℤ) - 1) * (y w * y z) + y w ^ 2) =
      ((#E : ℤ) - 1) * (v0 ^ 2 * #E + 2 * v0 * #E * y w + (∑ z ∈ E, y z) * y w) := by
    intro w hw
    have hc : ((#(E.erase w) : ℕ) : ℤ) = (#E : ℤ) - 1 := by
      rw [card_erase_of_mem hw]
      have := card_pos.2 ⟨w, hw⟩
      omega
    have he : ∑ z ∈ E.erase w, y z = (∑ z ∈ E, y z) - y w := by
      rw [← sum_erase_add E y hw]
      ring
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, sum_const,
      ← mul_sum, ← mul_sum, he]
    simp only [nsmul_eq_mul, hc]
    ring
  rw [sum_congr rfl inner, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum,
    ← mul_sum, nsmul_eq_mul]
  ring

lemma sum_sq_nonneg (E : Finset V) (y : V → ℤ) (v0 : ℤ) :
    0 ≤ ∑ w ∈ E, ∑ z ∈ E.erase w,
      (v0 ^ 2 * #E + 2 * v0 * y w * #E + ((#E : ℤ) - 1) * (y w * y z) + y w ^ 2) := by
  rw [sum_sq]
  rcases E.eq_empty_or_nonempty with h | h
  · simp [h]
  · refine mul_nonneg ?_ (sq_nonneg _)
    have := card_pos.2 h
    omega

/-- The moment matrix of an edge of color `c`: the basis is `n - 2` and, for each pair of colors,
the number of other points joined to the two ends in these colors. -/
theorem over_square_edge (c : Fin r) (v0 : ℤ) (y : Fin r → Fin r → ℤ) :
    0 ≤ over col S (fun x => if x 0 1 = c then
      v0 ^ 2 * ((#S : ℤ) - 2) + 2 * v0 * y (x 0 2) (x 1 2) * ((#S : ℤ) - 2) +
        ((#S : ℤ) - 3) * (y (x 0 2) (x 1 2) * y (x 0 3) (x 1 3)) + y (x 0 2) (x 1 2) ^ 2
      else 0) := by
  unfold over pattern
  rw [sum_quads fun u v w z => if col u v = c then
    v0 ^ 2 * ((#S : ℤ) - 2) + 2 * v0 * y (col u w) (col v w) * ((#S : ℤ) - 2) +
      ((#S : ℤ) - 3) * (y (col u w) (col v w) * y (col u z) (col v z)) +
      y (col u w) (col v w) ^ 2 else 0]
  refine sum_nonneg fun u hu => sum_nonneg fun v hv => ?_
  obtain ⟨vu, hv'⟩ := mem_erase.1 hv
  by_cases hc : col u v = c
  swap
  · simp only [ite_eq_right hc, sum_const_zero, le_refl]
  have size : (#((S.erase u).erase v) : ℤ) = (#S : ℤ) - 2 := by
    rw [card_erase_of_mem hv, card_erase_of_mem hu]
    have : #{u, v} ≤ #S := card_le_card (by simp [insert_subset_iff, hu, hv'])
    rw [card_pair vu.symm] at this
    omega
  have h := sum_sq_nonneg ((S.erase u).erase v) (fun w => y (col u w) (col v w)) v0
  rw [size, show (#S : ℤ) - 2 - 1 = (#S : ℤ) - 3 by ring] at h
  simpa only [ite_eq_left hc, others] using h

/-- The moment matrix of a point: the basis is `n - 1` and the degrees. -/
theorem over_square_vertex (v0 : ℤ) (y : Fin r → ℤ) (h4 : 3 ≤ #S) :
    0 ≤ over col S (fun x => v0 ^ 2 * ((#S : ℤ) - 1) + 2 * v0 * y (x 0 1) * ((#S : ℤ) - 1) +
      ((#S : ℤ) - 2) * (y (x 0 1) * y (x 0 2)) + y (x 0 1) ^ 2) := by
  unfold over pattern
  rw [sum_quads fun u v w _ => v0 ^ 2 * ((#S : ℤ) - 1) + 2 * v0 * y (col u v) * ((#S : ℤ) - 1) +
    ((#S : ℤ) - 2) * (y (col u v) * y (col u w)) + y (col u v) ^ 2]
  refine sum_nonneg fun u hu => ?_
  have size : (#(S.erase u) : ℤ) = (#S : ℤ) - 1 := by
    rw [card_erase_of_mem hu]
    omega
  have fourth : ∀ v ∈ S.erase u, ∀ w ∈ (S.erase u).erase v, ∀ t : ℤ,
      ∑ _z ∈ others S u v w, t = ((#S : ℤ) - 3) * t := by
    intro v hv w hw t
    obtain ⟨vu, hv'⟩ := mem_erase.1 hv
    obtain ⟨wv, hw'⟩ := mem_erase.1 hw
    obtain ⟨wu, hw''⟩ := mem_erase.1 hw'
    rw [sum_const, nsmul_eq_mul, card_others hu hv' hw'' vu.symm wu.symm wv.symm]
    congr 1
    omega
  rw [sum_congr rfl fun v hv => sum_congr rfl fun w hw => fourth v hv w hw _]
  simp only [← mul_sum]
  refine mul_nonneg (by omega) ?_
  have h := sum_sq_nonneg (S.erase u) (fun v => y (col u v)) v0
  rwa [size, show (#S : ℤ) - 1 - 1 = (#S : ℤ) - 2 by ring] at h

/-! ### The third family: common neighbors -/

/-- A row about the fourth point: for every triple of the wanted colors at most `M` of the other
points satisfy `Q`, a condition on their colors to the first two points. -/
theorem over_row_le (a b c : Fin r) (Q : Fin r → Fin r → Prop) [DecidableRel Q] (M : ℤ)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
      col u v = a → col u w = b → col v w = c →
      (#((others S u v w).filter fun z => Q (col u z) (col v z)) : ℤ) ≤ M) :
    over col S (fun x => if x 0 1 = a ∧ x 0 2 = b ∧ x 1 2 = c then
      ((#S : ℤ) - 3) * (if Q (x 0 3) (x 1 3) then 1 else 0) - M else 0) ≤ 0 := by
  unfold over pattern
  rw [sum_quads fun u v w z => if col u v = a ∧ col u w = b ∧ col v w = c then
    ((#S : ℤ) - 3) * (if Q (col u z) (col v z) then 1 else 0) - M else 0]
  refine sum_nonpos fun u hu => sum_nonpos fun v hv => sum_nonpos fun w hw => ?_
  obtain ⟨vu, hv'⟩ := mem_erase.1 hv
  obtain ⟨wv, hw'⟩ := mem_erase.1 hw
  obtain ⟨wu, hw''⟩ := mem_erase.1 hw'
  by_cases hc : col u v = a ∧ col u w = b ∧ col v w = c
  · have count := h u hu v hv' w hw'' vu.symm wu.symm wv.symm hc.1 hc.2.1 hc.2.2
    have size : (#(others S u v w) : ℤ) = (#S : ℤ) - 3 := by
      have h3 : 3 ≤ #S := by
        have : #{u, v, w} ≤ #S := card_le_card (by simp [insert_subset_iff, hu, hv', hw''])
        rwa [card_insert_of_notMem (by simp [vu.symm, wu.symm]), card_pair wv.symm] at this
      rw [card_others hu hv' hw'' vu.symm wu.symm wv.symm]
      omega
    simp only [ite_eq_left hc]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_boole, size]
    have h0 : (0 : ℤ) ≤ (#S : ℤ) - 3 := size ▸ Int.natCast_nonneg _
    have := mul_le_mul_of_nonneg_left count h0
    linarith
  · simp only [ite_eq_right hc, sum_const_zero, le_refl]

/-- The common neighbors of the ends of a pair of color `c`: at most `C` points are joined to the
first end in color `i` and to the second in color `j`. -/
theorem over_codegree (c i j a b : Fin r) (C : ℕ)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → col u v = c →
      #(((S.erase u).erase v).filter fun w => col u w = i ∧ col v w = j) ≤ C) :
    over col S (fun x => if x 0 1 = c ∧ x 0 3 = a ∧ x 1 3 = b then
      ((#S : ℤ) - 3) * (if x 0 2 = i ∧ x 1 2 = j then 1 else 0) -
        ((C : ℤ) - if a = i ∧ b = j then 1 else 0) else 0) ≤ 0 := by
  -- exchange the third and the fourth point
  rw [← over_reorder (Equiv.swap 2 3)]
  have e0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have e1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have e2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have e3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  simp only [e0, e1, e2, e3]
  refine over_row_le c a b (fun p q => p = i ∧ q = j) _ fun u hu v hv w hw uv uw vw huv huw hvw => ?_
  have all := h u hu v hv uv huv
  have eq : (others S u v w).filter (fun z => col u z = i ∧ col v z = j) =
      (((S.erase u).erase v).filter fun z => col u z = i ∧ col v z = j).erase w := by
    rw [others, filter_erase]
  rw [eq]
  by_cases hab : a = i ∧ b = j
  · have mem : w ∈ ((S.erase u).erase v).filter fun z => col u z = i ∧ col v z = j := by
      refine mem_filter.2 ⟨mem_erase.2 ⟨vw.symm, mem_erase.2 ⟨uw.symm, hw⟩⟩, ?_⟩
      exact ⟨huw.trans hab.1, hvw.trans hab.2⟩
    have pos := card_pos.2 ⟨w, mem⟩
    rw [card_erase_of_mem mem, ite_eq_left hab]
    omega
  · have := card_erase_le (a := w)
      (s := ((S.erase u).erase v).filter fun z => col u z = i ∧ col v z = j)
    rw [ite_eq_right hab]
    omega

end

/-! ### The fourth family: the edge bounds of the smaller cells -/

section
variable {V : Type} [DecidableEq V] {col : V → V → Fin 3} {S : Finset V}

/-- A line `D · 2 e_j ≤ m (A + B m)` of the cell `k - e_i`, used in the neighborhoods of color
`i`. -/
theorem over_line {k : Fin 3 → ℕ} (sym : ∀ x y, col x y = col y x) (free : Free col S k)
    {i j : Fin 3} (hk : 1 ≤ k i) {A B D : ℤ} (line : Line (Function.update k i (k i - 1)) j A B D)
    (h4 : 3 ≤ #S) :
    over col S (fun x => D * ((#S : ℤ) - 2) * (if x 0 1 = i ∧ x 0 2 = i ∧ x 1 2 = j then 1 else 0)
      - (A + B) * (if x 0 1 = i then 1 else 0)
      - B * ((#S : ℤ) - 2) * (if x 0 1 = i ∧ x 0 2 = i then 1 else 0)) ≤ 0 := by
  unfold over pattern
  rw [sum_quads fun u v w _ => D * ((#S : ℤ) - 2) *
      (if col u v = i ∧ col u w = i ∧ col v w = j then 1 else 0)
    - (A + B) * (if col u v = i then 1 else 0)
    - B * ((#S : ℤ) - 2) * (if col u v = i ∧ col u w = i then 1 else 0)]
  refine sum_nonpos fun u hu => ?_
  set N := nbhd col S i u with hN
  have hNS : N = (S.erase u).filter fun v => col u v = i := by
    ext v
    simp only [hN, nbhd, mem_filter, mem_erase, ne_comm (a := u)]
    tauto
  have fourth : ∀ v ∈ S.erase u, ∀ w ∈ (S.erase u).erase v, ∀ t : ℤ,
      ∑ _z ∈ others S u v w, t = ((#S : ℤ) - 3) * t := by
    intro v hv w hw t
    obtain ⟨vu, hv'⟩ := mem_erase.1 hv
    obtain ⟨wv, hw'⟩ := mem_erase.1 hw
    obtain ⟨wu, hw''⟩ := mem_erase.1 hw'
    rw [sum_const, nsmul_eq_mul, card_others hu hv' hw'' vu.symm wu.symm wv.symm]
    congr 1
    omega
  rw [sum_congr rfl fun v hv => sum_congr rfl fun w hw => fourth v hv w hw _]
  simp only [← mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (by omega) ?_
  -- the third point
  have third : ∀ v ∈ S.erase u, ∑ w ∈ (S.erase u).erase v,
      (D * ((#S : ℤ) - 2) * (if col u v = i ∧ col u w = i ∧ col v w = j then 1 else 0)
        - (A + B) * (if col u v = i then 1 else 0)
        - B * ((#S : ℤ) - 2) * (if col u v = i ∧ col u w = i then 1 else 0)) =
      ((#S : ℤ) - 2) * (if col u v = i then
        D * #(nbhd col N j v) - (A + B) - B * ((#N : ℤ) - 1) else 0) := by
    intro v hv
    have size : (#((S.erase u).erase v) : ℤ) = (#S : ℤ) - 2 := by
      rw [card_erase_of_mem hv, card_erase_of_mem hu]
      omega
    by_cases c : col u v = i
    swap
    · simp [c]
    have vN : v ∈ N := by
      rw [hNS]
      exact mem_filter.2 ⟨hv, c⟩
    have e1 : (((S.erase u).erase v).filter fun w => col u w = i ∧ col v w = j) =
        nbhd col N j v := by
      ext w
      simp only [hNS, nbhd, mem_filter, mem_erase, ne_comm (a := v)]
      tauto
    have e2 : (((S.erase u).erase v).filter fun w => col u w = i) = N.erase v := by
      ext w
      simp only [hNS, mem_filter, mem_erase]
      tauto
    have pos := card_pos.2 ⟨v, vN⟩
    simp only [c, true_and, ite_true]
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_boole, e1, e2, size,
      card_erase_of_mem vN]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 pos.ne')]
    ring
  rw [sum_congr rfl third, ← mul_sum, ← sum_filter, ← hNS]
  refine mul_nonpos_of_nonneg_of_nonpos (by omega) ?_
  have child := line V col sym N (free_nbhd sym free hk hu)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  linarith

end

end LeapsInBounds.Proofs.RamseyCounting
