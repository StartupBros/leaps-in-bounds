module

public import LeapsInBounds.Proofs.RamseyCounting
import all LeapsInBounds.Proofs.RamseyCounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramsey upper bounds from the number of edges of each color

Each cell carries, besides its bound `R(k) ≤ N`, linear bounds on the number of edges of each
color in the colorings without the forbidden cliques (`Line`). For three colors, with
`d_i` the degrees of a point `v` and `e_j(i)` the number of edges of color `j` among its
neighbors of color `i`, the sum over `v` of `d_a d_b - 2 e_b(a) - 2 e_a(b)` is the number of
rainbow triangles, the same for the three pairs `a ≠ b`. With weights of nonnegative total
this and the bounds of the smaller cells give a quadratic `F` with `0 ≤ ∑ v, F (d v)`. So a
cell is impossible on `n` points if `F < 0` on all degree vectors, and it gets a new edge bound
if `K d_c + F ≤ A + B n` on all of them. Both are checked with a tangent plane of the concave
quadratic (`quad_eq`, `quad_le`). Two colors are the case of an absent third color.

The counting is not new: Goodman (1959), Graver and Yackel (1968), and for three colors
L. Dauth, *Neighbourhood counting and new bounds for small three-colour Ramsey numbers*
(preprint, 2026), which uses the same identities and supporting lines.
-/

namespace LeapsInBounds.Proofs.RamseyCounting

open Finset

public section

variable {r n N : ℕ} {k : Fin r → ℕ}

/-- In every coloring of the pairs of a set `S` without the forbidden cliques, `D` times twice
the number of edges of color `c` is at most `#S (A + B #S)`. -/
def Line (k : Fin r → ℕ) (c : Fin r) (A B D : ℤ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (col : V → V → Fin r), (∀ x y, col x y = col y x) →
    ∀ S : Finset V, Free col S k →
      D * ∑ v ∈ S, (#(nbhd col S c v) : ℤ) ≤ #S * (A + B * #S)

theorem Line.trivial (c : Fin r) : Line k c (-1) 1 1 := by
  intro V _ col _ S _
  have h : ∀ v ∈ S, (#(nbhd col S c v) : ℤ) ≤ (#S : ℤ) - 1 := by
    intro v hv
    have : #(nbhd col S c v) < #S :=
      card_lt_card ⟨filter_subset _ _, fun h => (mem_filter.1 (h hv)).2.1 rfl⟩
    omega
  have := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at this
  linarith

theorem Line.weaken {c : Fin r} {A B D A' B' D' : ℤ} (h : Line k c A B D) (hD : 0 < D)
    (hD' : 0 ≤ D') (hA : A * D' ≤ A' * D) (hB : B * D' ≤ B' * D) : Line k c A' B' D' := by
  intro V _ col sym S free
  have h1 := mul_le_mul_of_nonneg_left (h V col sym S free) hD'
  have h2 : (0 : ℤ) ≤ #S := Int.natCast_nonneg _
  have h3 := mul_le_mul_of_nonneg_right hA h2
  have h4 := mul_le_mul_of_nonneg_right hB (mul_nonneg h2 h2)
  refine le_of_mul_le_mul_left ?_ hD
  linarith

theorem Line.perm {c : Fin r} {A B D : ℤ} (σ : Equiv.Perm (Fin r)) (h : Line (k ∘ σ) c A B D) :
    Line k (σ c) A B D := by
  intro V _ col sym S free
  have e : ∀ v, nbhd (fun x y => σ.symm (col x y)) S c v = nbhd col S (σ c) v := by
    intro v
    refine filter_congr fun w _ => ?_
    rw [Equiv.symm_apply_eq]
  have := h V (fun x y => σ.symm (col x y)) (fun x y => by simp only [sym x y]) S
    (fun c' T hT hc hm => free (σ c') T hT hc fun x hx y hy hxy => by
      rw [← hm x hx y hy hxy, Equiv.apply_symm_apply])
  simpa only [e] using this

theorem Line.zero (c : Fin r) : Line k c 0 0 0 := by
  intro V _ col _ S _
  simp

/-- The degrees are below the Ramsey number of the smaller cell. -/
theorem Line.cap {c : Fin r} {m : ℕ} (hk : 1 ≤ k c)
    (h : Bound (Function.update k c (k c - 1)) (m + 1)) : Line k c m 0 1 := by
  intro V _ col sym S free
  have h' : ∀ v ∈ S, (#(nbhd col S c v) : ℤ) ≤ m := fun v hv => by
    exact_mod_cast Nat.le_of_lt_succ (card_nbhd sym free hk h hv)
  have := sum_le_sum h'
  rw [sum_const, nsmul_eq_mul] at this
  linarith

/-- A cell with a forbidden clique on at most one point has no colorings of a nonempty set. -/
theorem Line.empty (i c : Fin r) (hi : k i ≤ 1) (A B D : ℤ) : Line k c A B D := by
  intro V _ col _ S free
  have : S = ∅ := by
    by_contra h
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (s := S) (n := k i)
      (le_trans hi (card_pos.2 (nonempty_iff_ne_empty.2 h)))
    exact free i T hT hcard fun x hx y hy ne =>
      absurd (card_le_one.1 (hcard ▸ hi) x hx y hy) ne
  simp [this]

theorem Line.conv {c : Fin r} {A B D A' B' D' : ℤ} (h : Line k c A B D) (a : A = A') (b : B = B')
    (d : D = D') : Line k c A' B' D' := by
  subst a b d
  exact h

/-- Two colors are three colors with the first one absent. -/
theorem Bound.drop {s t : ℕ} (h : Bound ![2, s, t] n) : Bound ![s, t] n := by
  intro V _ col sym S hS
  obtain ⟨c, T, hT, hcard, hmono⟩ :=
    h V (fun x y => (col x y).succ) (fun x y => by simp only [sym x y]) S hS
  revert hcard hmono
  refine Fin.cases ?_ (fun j => ?_) c
  · intro hcard hmono
    have h2 : #T = 2 := hcard
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    exact absurd (hmono x (by simp) y (by simp) hxy) (Fin.succ_ne_zero _)
  · intro hcard hmono
    exact ⟨j, T, hT, by simpa using hcard, fun a ha b hb hab =>
      Fin.succ_injective _ (hmono a ha b hb hab)⟩

/-! ### The three identities -/

section
variable {V : Type} [DecidableEq V] {col : V → V → Fin 3} {S : Finset V}

/-- Ordered triples of distinct points whose sides have the colors `a`, `b`, `c`. -/
def tri (col : V → V → Fin 3) (S : Finset V) (a b c : Fin 3) : ℕ :=
  ∑ v ∈ S, ∑ u ∈ S, ∑ w ∈ S,
    if (v ≠ u ∧ col v u = a) ∧ (v ≠ w ∧ col v w = b) ∧ (u ≠ w ∧ col u w = c) then 1 else 0

lemma tri_swap (sym : ∀ x y, col x y = col y x) (a b c : Fin 3) :
    tri col S a b c = tri col S b a c := by
  unfold tri
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => if_congr ?_ rfl rfl
  rw [sym w u, ne_comm (a := w) (b := u)]
  tauto

lemma tri_turn (sym : ∀ x y, col x y = col y x) (a b c : Fin 3) :
    tri col S a b c = tri col S a c b := by
  unfold tri
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ =>
    if_congr ?_ rfl rfl
  rw [sym v u, ne_comm (a := v) (b := u)]
  tauto

/-- Ordered pairs of color `j` among the neighbors of `v` of color `i`. -/
def pairs (col : V → V → Fin 3) (S : Finset V) (j i : Fin 3) (v : V) : ℕ :=
  ∑ u ∈ nbhd col S i v, #(nbhd col (nbhd col S i v) j u)

lemma sum_pairs (j i : Fin 3) : ∑ v ∈ S, pairs col S j i v = tri col S i i j := by
  refine sum_congr rfl fun v _ => ?_
  unfold pairs
  have e : ∀ u, #(nbhd col (nbhd col S i v) j u) =
      ∑ w ∈ S, if (v ≠ w ∧ col v w = i) ∧ (u ≠ w ∧ col u w = j) then 1 else 0 := by
    intro u
    rw [nbhd, nbhd, filter_filter, card_filter]
  simp only [e]
  rw [nbhd, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with h
  · exact sum_congr rfl fun w _ => if_congr (by tauto) rfl rfl
  · exact (sum_eq_zero fun w _ => ite_eq_right fun g => h g.1).symm

lemma sum_deg_mul {a b : Fin 3} (hab : a ≠ b) :
    ∑ v ∈ S, #(nbhd col S a v) * #(nbhd col S b v) = ∑ c, tri col S a b c := by
  unfold tri
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := univ), nbhd, nbhd, card_filter, card_filter, sum_mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun w _ => ?_
  by_cases h1 : v ≠ u ∧ col v u = a
  · by_cases h2 : v ≠ w ∧ col v w = b
    · have h3 : u ≠ w := fun e => hab (by rw [← h1.2, e, h2.2])
      simp only [h1, h2, h3, and_self, ite_true, ne_eq, not_false_eq_true, true_and, mul_one,
        sum_ite_eq, mem_univ]
    · simp only [h2, false_and, and_false, ite_false, sum_const_zero, mul_zero]
  · simp only [h1, false_and, ite_false, sum_const_zero, zero_mul]

/-- The number of the neighbors of color `i`, counted by the color of the pairs among them. -/
lemma sum_pairs_colors (i : Fin 3) (v : V) :
    (∑ j, (pairs col S j i v : ℤ)) =
      #(nbhd col S i v) * ((#(nbhd col S i v) : ℤ) - 1) := by
  unfold pairs
  push_cast
  rw [sum_comm]
  have e : ∀ u ∈ nbhd col S i v, (∑ j, (#(nbhd col (nbhd col S i v) j u) : ℤ)) =
      (#(nbhd col S i v) : ℤ) - 1 := by
    intro u hu
    have h := sum_card_nbhd (col := col) hu
    have h' : 1 ≤ #(nbhd col S i v) := card_pos.2 ⟨u, hu⟩
    have : ∑ j, #(nbhd col (nbhd col S i v) j u) + 1 = #(nbhd col S i v) := by omega
    have := congrArg (fun m : ℕ => (m : ℤ)) this
    push_cast at this
    omega
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]

lemma free_nbhd {k : Fin 3 → ℕ} (sym : ∀ x y, col x y = col y x) (free : Free col S k)
    {i : Fin 3} (hk : 1 ≤ k i) {v : V} (hv : v ∈ S) :
    Free col (nbhd col S i v) (Function.update k i (k i - 1)) := by
  intro c T hT hcard hmono
  have hTS : T ⊆ S := hT.trans (filter_subset _ _)
  by_cases e : c = i
  · subst c
    rw [Function.update_self] at hcard
    obtain ⟨h1, h2⟩ := extend sym hT hmono
    exact free i (insert v T) (insert_subset hv hTS) (by omega) h2
  · rw [Function.update_of_ne e] at hcard
    exact free c T hTS hcard hmono

/-- The sum over the points of the weighted defects is `(L₀₁ + L₀₂ + L₁₂)` times the number of
rainbow triangles. -/
lemma sum_defects_nonneg (sym : ∀ x y, col x y = col y x) (L01 L02 L12 : ℤ)
    (hL : 0 ≤ L01 + L02 + L12) :
    0 ≤ ∑ v ∈ S,
      (L01 * ((#(nbhd col S 0 v) : ℤ) * #(nbhd col S 1 v) - pairs col S 1 0 v
          - pairs col S 0 1 v)
        + L02 * ((#(nbhd col S 0 v) : ℤ) * #(nbhd col S 2 v) - pairs col S 2 0 v
          - pairs col S 0 2 v)
        + L12 * ((#(nbhd col S 1 v) : ℤ) * #(nbhd col S 2 v) - pairs col S 2 1 v
          - pairs col S 1 2 v)) := by
  have key : ∀ a b : Fin 3, a ≠ b →
      (∑ v ∈ S, ((#(nbhd col S a v) : ℤ) * #(nbhd col S b v) - pairs col S b a v
        - pairs col S a b v)) =
      (∑ c, (tri col S a b c : ℤ)) - tri col S a a b - tri col S b b a := by
    intro a b hab
    have h1 := congrArg (fun m : ℕ => (m : ℤ)) (sum_deg_mul (col := col) (S := S) hab)
    have h2 := congrArg (fun m : ℕ => (m : ℤ)) (sum_pairs (col := col) (S := S) b a)
    have h3 := congrArg (fun m : ℕ => (m : ℤ)) (sum_pairs (col := col) (S := S) a b)
    push_cast at h1 h2 h3
    rw [sum_sub_distrib, sum_sub_distrib, h1, h2, h3]
  have e01 := key 0 1 (by decide)
  have e02 := key 0 2 (by decide)
  have e12 := key 1 2 (by decide)
  rw [Fin.sum_univ_three] at e01 e02 e12
  -- every count is one with sides `a a b`, or the rainbow one
  have s1 : tri col S 0 1 0 = tri col S 0 0 1 := tri_turn sym _ _ _
  have s2 : tri col S 0 1 1 = tri col S 1 1 0 := by rw [tri_swap sym, tri_turn sym]
  have s3 : tri col S 0 2 0 = tri col S 0 0 2 := tri_turn sym _ _ _
  have s4 : tri col S 0 2 2 = tri col S 2 2 0 := by rw [tri_swap sym, tri_turn sym]
  have s5 : tri col S 0 2 1 = tri col S 0 1 2 := tri_turn sym _ _ _
  have s6 : tri col S 1 2 0 = tri col S 0 1 2 := by rw [tri_turn sym, tri_swap sym]
  have s7 : tri col S 1 2 1 = tri col S 1 1 2 := tri_turn sym _ _ _
  have s8 : tri col S 1 2 2 = tri col S 2 2 1 := by rw [tri_swap sym, tri_turn sym]
  rw [s1, s2] at e01
  rw [s3, s4, s5] at e02
  rw [s6, s7, s8] at e12
  have f01 : (∑ v ∈ S, ((#(nbhd col S 0 v) : ℤ) * #(nbhd col S 1 v) - pairs col S 1 0 v
      - pairs col S 0 1 v)) = tri col S 0 1 2 := by rw [e01]; ring
  have f02 : (∑ v ∈ S, ((#(nbhd col S 0 v) : ℤ) * #(nbhd col S 2 v) - pairs col S 2 0 v
      - pairs col S 0 2 v)) = tri col S 0 1 2 := by rw [e02]; ring
  have f12 : (∑ v ∈ S, ((#(nbhd col S 1 v) : ℤ) * #(nbhd col S 2 v) - pairs col S 2 1 v
      - pairs col S 1 2 v)) = tri col S 0 1 2 := by rw [e12]; ring
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, f01, f02, f12]
  have := mul_nonneg hL (Int.natCast_nonneg (tri col S 0 1 2))
  linarith

end

/-! ### The quadratic of a cell -/

/-- The data of one application of the counting: a common denominator `D`, the weights `L` of the
three identities, the multipliers `M i`, `P i j`, and for the color `j` in the neighborhood of
color `i` a line `A i j`, `B i j` of denominator `D * P i j`. -/
structure Weights where
  D : ℤ
  A : Fin 3 → Fin 3 → ℤ
  B : Fin 3 → Fin 3 → ℤ
  L01 : ℤ
  L02 : ℤ
  L12 : ℤ
  M : Fin 3 → ℤ
  P : Fin 3 → Fin 3 → ℤ

namespace Weights

variable (w : Weights)

/-- The weight of the edges of color `j` in the neighborhood of color `i`. -/
@[expose] def weight (i j : Fin 3) : ℤ :=
  ![![0, w.L01, w.L02], ![w.L01, 0, w.L12], ![w.L02, w.L12, 0]] i j

@[expose] def Valid : Prop :=
  0 ≤ w.D ∧ 0 ≤ w.L01 + w.L02 + w.L12 ∧ ∀ i j, 0 ≤ w.P i j ∧ w.M i - w.weight i j ≤ w.P i j

instance : Decidable w.Valid := by unfold Valid; infer_instance

/-- The coefficient of `d i ^ 2`. -/
@[expose] def q (i : Fin 3) : ℤ := -(w.D * w.M i) + ∑ j, w.B i j

/-- The coefficient of `d i`. -/
@[expose] def l (i : Fin 3) : ℤ := w.D * w.M i + ∑ j, w.A i j

@[expose] def F (d0 d1 d2 : ℤ) : ℤ :=
  w.q 0 * d0 ^ 2 + w.q 1 * d1 ^ 2 + w.q 2 * d2 ^ 2 + w.l 0 * d0 + w.l 1 * d1 + w.l 2 * d2 +
    w.D * w.L01 * (d0 * d1) + w.D * w.L02 * (d0 * d2) + w.D * w.L12 * (d1 * d2)

end Weights

/-- The sum of `F` over the points of a coloring is nonnegative. -/
lemma sum_F_nonneg {k : Fin 3 → ℕ} (w : Weights) (hw : w.Valid) (hk : ∀ i, 1 ≤ k i)
    (lines : ∀ i j, Line (Function.update k i (k i - 1)) j (w.A i j) (w.B i j) (w.D * w.P i j))
    {V : Type} [DecidableEq V] (col : V → V → Fin 3) (sym : ∀ x y, col x y = col y x)
    (S : Finset V) (free : Free col S k) :
    0 ≤ ∑ v ∈ S, w.F #(nbhd col S 0 v) #(nbhd col S 1 v) #(nbhd col S 2 v) := by
  obtain ⟨hD, hL, hP⟩ := hw
  have h0 := sum_defects_nonneg (col := col) (S := S) sym _ _ _ hL
  refine le_trans (mul_nonneg hD h0) ?_
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  -- the pairs of color `j` among the neighbors of color `i`
  have ub : ∀ i j, w.D * w.P i j * (pairs col S j i v : ℤ) ≤
      #(nbhd col S i v) * (w.A i j + w.B i j * #(nbhd col S i v)) := by
    intro i j
    have := lines i j V col sym _ (free_nbhd sym free (hk i) hv)
    unfold pairs
    push_cast
    exact this
  have lb : ∀ i, w.D * w.M i *
        (#(nbhd col S i v) * ((#(nbhd col S i v) : ℤ) - 1)) -
        ∑ j, #(nbhd col S i v) * (w.A i j + w.B i j * #(nbhd col S i v)) ≤
      w.D * ∑ j, w.weight i j * pairs col S j i v := by
    intro i
    rw [← sum_pairs_colors (col := col) (S := S) i v, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have h1 := ub i j
    have h2 := mul_le_mul_of_nonneg_right (hP i j).2
      (mul_nonneg hD (Int.natCast_nonneg (pairs col S j i v)))
    linarith
  have a0 := lb 0
  have a1 := lb 1
  have a2 := lb 2
  have w0 : ∀ f : Fin 3 → ℤ, ∑ j, w.weight 0 j * f j = w.L01 * f 1 + w.L02 * f 2 := by
    intro f
    simp [Fin.sum_univ_three, Weights.weight]
  have w1 : ∀ f : Fin 3 → ℤ, ∑ j, w.weight 1 j * f j = w.L01 * f 0 + w.L12 * f 2 := by
    intro f
    simp [Fin.sum_univ_three, Weights.weight]
  have w2 : ∀ f : Fin 3 → ℤ, ∑ j, w.weight 2 j * f j = w.L02 * f 0 + w.L12 * f 1 := by
    intro f
    simp [Fin.sum_univ_three, Weights.weight]
  rw [w0] at a0
  rw [w1] at a1
  rw [w2] at a2
  simp only [Weights.F, Weights.q, Weights.l, Fin.sum_univ_three] at a0 a1 a2 ⊢
  linarith

/-- A cell is impossible on `n` points if `F < 0` on every degree vector. -/
theorem bound_of_neg {k : Fin 3 → ℕ} (w : Weights) (hw : w.Valid) (hk : ∀ i, 1 ≤ k i)
    {cap : Fin 3 → ℕ} (caps : ∀ i, Bound (Function.update k i (k i - 1)) (cap i + 1))
    (lines : ∀ i j, Line (Function.update k i (k i - 1)) j (w.A i j) (w.B i j) (w.D * w.P i j))
    (hn : 1 ≤ n)
    (neg : ∀ d0 d1 d2 : ℤ, 0 ≤ d0 → d0 ≤ cap 0 → 0 ≤ d1 → d1 ≤ cap 1 → 0 ≤ d2 → d2 ≤ cap 2 →
      d0 + d1 + d2 = (n : ℤ) - 1 → w.F d0 d1 d2 < 0) : Bound k n := by
  intro V _ col sym S₀ hS₀
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hS₀
  by_contra none
  have free : Free col S k := fun c T hT ht hm => none ⟨c, T, hT.trans hS, ht, hm⟩
  have h := sum_F_nonneg w hw hk lines col sym S free
  have h' : ∀ v ∈ S, w.F #(nbhd col S 0 v) #(nbhd col S 1 v) #(nbhd col S 2 v) < 0 := by
    intro v hv
    have c : ∀ i, #(nbhd col S i v) ≤ cap i := fun i =>
      Nat.le_of_lt_succ (card_nbhd sym free (hk i) (caps i) hv)
    have t := sum_card_nbhd (col := col) hv
    rw [Fin.sum_univ_three, hcard] at t
    have c0 := c 0
    have c1 := c 1
    have c2 := c 2
    exact neg _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hne : S.Nonempty := card_pos.1 (by omega)
  have := sum_lt_sum_of_nonempty hne h'
  rw [sum_const_zero] at this
  omega

/-- A new edge bound of a cell with `R(k) ≤ N`. -/
theorem line_of_le {k : Fin 3 → ℕ} (w : Weights) (hw : w.Valid) (hk : ∀ i, 1 ≤ k i)
    {cap : Fin 3 → ℕ} (caps : ∀ i, Bound (Function.update k i (k i - 1)) (cap i + 1))
    (lines : ∀ i j, Line (Function.update k i (k i - 1)) j (w.A i j) (w.B i j) (w.D * w.P i j))
    (bound : Bound k N) (c : Fin 3) (A B K : ℤ)
    (le : ∀ d0 d1 d2 : ℤ, 0 ≤ d0 → d0 ≤ cap 0 → 0 ≤ d1 → d1 ≤ cap 1 → 0 ≤ d2 → d2 ≤ cap 2 →
      d0 + d1 + d2 ≤ (N : ℤ) - 2 →
      K * ![d0, d1, d2] c + w.F d0 d1 d2 ≤ A + B * (1 + d0 + d1 + d2)) : Line k c A B K := by
  intro V _ col sym S free
  have small : #S < N := by
    by_contra! h
    obtain ⟨c', T, hT, hc, hm⟩ := bound V col sym S h
    exact free c' T hT hc hm
  have h := sum_F_nonneg w hw hk lines col sym S free
  have h' : ∀ v ∈ S, K * (#(nbhd col S c v) : ℤ) +
      w.F #(nbhd col S 0 v) #(nbhd col S 1 v) #(nbhd col S 2 v) ≤ A + B * #S := by
    intro v hv
    have cp : ∀ i, #(nbhd col S i v) ≤ cap i := fun i =>
      Nat.le_of_lt_succ (card_nbhd sym free (hk i) (caps i) hv)
    have t := sum_card_nbhd (col := col) hv
    rw [Fin.sum_univ_three] at t
    have pos : 0 < #S := card_pos.2 ⟨v, hv⟩
    have c0 := cp 0
    have c1 := cp 1
    have c2 := cp 2
    have e : (1 : ℤ) + #(nbhd col S 0 v) + #(nbhd col S 1 v) + #(nbhd col S 2 v) = #S := by
      omega
    have := le _ _ _ (Int.natCast_nonneg _) (by omega : (#(nbhd col S 0 v) : ℤ) ≤ cap 0)
      (Int.natCast_nonneg _) (by omega : (#(nbhd col S 1 v) : ℤ) ≤ cap 1)
      (Int.natCast_nonneg _) (by omega : (#(nbhd col S 2 v) : ℤ) ≤ cap 2) (by omega)
    rw [e] at this
    have pick : ![(#(nbhd col S 0 v) : ℤ), #(nbhd col S 1 v), #(nbhd col S 2 v)] c =
        #(nbhd col S c v) := by
      fin_cases c <;> rfl
    rwa [pick] at this
  have := sum_le_sum h'
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at this
  linarith

/-! ### Concave quadratics on a box with a bounded sum -/

lemma psd2 {a b c x y : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  rcases ha.lt_or_eq with ha' | ha'
  · have e : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
        (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    have : 0 ≤ 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
      rw [e]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by omega) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right this (by omega)
  · have hb : b = 0 := by
      have : b ^ 2 ≤ 0 := by rw [← ha'] at h; simpa using h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    rw [← ha', hb]
    simpa using mul_nonneg hc (sq_nonneg y)

/-- The quadratic form of `f` is `≤ 0` on all of `ℤ³`. -/
@[expose] def Concave (q0 q1 q2 c01 c02 c12 : ℤ) : Prop :=
  q0 ≤ 0 ∧ q1 ≤ 0 ∧ q2 ≤ 0 ∧ c01 ^ 2 ≤ 4 * q0 * q1 ∧ c02 ^ 2 ≤ 4 * q0 * q2 ∧
    c12 ^ 2 ≤ 4 * q1 * q2 ∧
    4 * q0 * q1 * q2 + c01 * c02 * c12 - q0 * c12 ^ 2 - q1 * c02 ^ 2 - q2 * c01 ^ 2 ≤ 0

/-- The quadratic form is `≤ 0` on the plane `x₀ + x₁ + x₂ = 0`. -/
@[expose] def ConcaveOnPlane (q0 q1 q2 c01 c02 c12 : ℤ) : Prop :=
  q0 + q2 - c02 ≤ 0 ∧ q1 + q2 - c12 ≤ 0 ∧
    (2 * q2 + c01 - c02 - c12) ^ 2 ≤ 4 * (q0 + q2 - c02) * (q1 + q2 - c12)

instance (q0 q1 q2 c01 c02 c12 : ℤ) : Decidable (Concave q0 q1 q2 c01 c02 c12) := by
  unfold Concave; infer_instance

instance (q0 q1 q2 c01 c02 c12 : ℤ) : Decidable (ConcaveOnPlane q0 q1 q2 c01 c02 c12) := by
  unfold ConcaveOnPlane; infer_instance

lemma Concave.form {q0 q1 q2 c01 c02 c12 : ℤ} (h : Concave q0 q1 q2 c01 c02 c12) (x y z : ℤ) :
    q0 * x ^ 2 + q1 * y ^ 2 + q2 * z ^ 2 + c01 * x * y + c02 * x * z + c12 * y * z ≤ 0 := by
  obtain ⟨h0, h1, h2, m01, m02, m12, det⟩ := h
  rcases h0.lt_or_eq with h0' | h0'
  · have rest := psd2 (a := 4 * q0 * q1 - c01 ^ 2) (b := 4 * q0 * c12 - 2 * c01 * c02)
      (c := 4 * q0 * q2 - c02 ^ 2) (x := y) (y := z) (by omega) (by omega) (by
        have e : (4 * q0 * c12 - 2 * c01 * c02) ^ 2 =
            4 * (4 * q0 * q1 - c01 ^ 2) * (4 * q0 * q2 - c02 ^ 2) + (-(16 * q0)) *
              (4 * q0 * q1 * q2 + c01 * c02 * c12 - q0 * c12 ^ 2 - q1 * c02 ^ 2 -
                q2 * c01 ^ 2) := by ring
        rw [e]
        have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ -(16 * q0) by omega) det
        omega)
    have e : 4 * q0 * (q0 * x ^ 2 + q1 * y ^ 2 + q2 * z ^ 2 + c01 * x * y + c02 * x * z +
          c12 * y * z) = (2 * q0 * x + c01 * y + c02 * z) ^ 2 +
        ((4 * q0 * q1 - c01 ^ 2) * y ^ 2 + (4 * q0 * c12 - 2 * c01 * c02) * y * z +
          (4 * q0 * q2 - c02 ^ 2) * z ^ 2) := by ring
    have pos := add_nonneg (sq_nonneg (2 * q0 * x + c01 * y + c02 * z)) rest
    rw [← e] at pos
    by_contra! hpos
    have := mul_neg_of_neg_of_pos (show 4 * q0 < 0 by omega) hpos
    omega
  · have z01 : c01 = 0 := by
      have : c01 ^ 2 ≤ 0 := by rw [h0'] at m01; simpa using m01
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have z02 : c02 = 0 := by
      have : c02 ^ 2 ≤ 0 := by rw [h0'] at m02; simpa using m02
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have := psd2 (a := -q1) (b := -c12) (c := -q2) (x := y) (y := z) (by omega) (by omega)
      (by rw [show 4 * -q1 * -q2 = 4 * q1 * q2 by ring, neg_sq]; exact m12)
    rw [h0', z01, z02]
    linarith

lemma ConcaveOnPlane.form {q0 q1 q2 c01 c02 c12 : ℤ} (h : ConcaveOnPlane q0 q1 q2 c01 c02 c12)
    {x y z : ℤ} (e : x + y + z = 0) :
    q0 * x ^ 2 + q1 * y ^ 2 + q2 * z ^ 2 + c01 * x * y + c02 * x * z + c12 * y * z ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := psd2 (a := -(q0 + q2 - c02)) (b := -(2 * q2 + c01 - c02 - c12))
    (c := -(q1 + q2 - c12)) (x := x) (y := y) (by omega) (by omega) (by
      rw [show 4 * -(q0 + q2 - c02) * -(q1 + q2 - c12) =
        4 * (q0 + q2 - c02) * (q1 + q2 - c12) by ring, neg_sq]
      exact h3)
  have ez : z = -x - y := by omega
  rw [ez]
  linarith

/-- The tangent plane at the point `P / m`, maximized over the box with the multiplier `Λ`.
The result bounds `m²` times the quadratic. -/
@[expose] def tangent (c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s P0 P1 P2 Λ m : ℤ) : ℤ :=
  let G0 := m * l0 + 2 * q0 * P0 + c01 * P1 + c02 * P2
  let G1 := m * l1 + 2 * q1 * P1 + c01 * P0 + c12 * P2
  let G2 := m * l2 + 2 * q2 * P2 + c02 * P0 + c12 * P1
  m ^ 2 * c + m * (l0 * P0 + l1 * P1 + l2 * P2) +
    q0 * P0 ^ 2 + q1 * P1 ^ 2 + q2 * P2 ^ 2 + c01 * P0 * P1 + c02 * P0 * P2 + c12 * P1 * P2 +
    max ((G0 - Λ) * -P0) ((G0 - Λ) * (m * cap0 - P0)) +
    max ((G1 - Λ) * -P1) ((G1 - Λ) * (m * cap1 - P1)) +
    max ((G2 - Λ) * -P2) ((G2 - Λ) * (m * cap2 - P2)) +
    Λ * (m * s - (P0 + P1 + P2))

private lemma side {g x lo hi : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi) : g * x ≤ max (g * lo) (g * hi) := by
  rcases le_total 0 g with h | h
  · exact le_trans (mul_le_mul_of_nonneg_left h2 h) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_left h1 h) (le_max_left _ _)

lemma le_tangent {c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s P0 P1 P2 Λ m d0 d1 d2 : ℤ}
    (hm : 0 ≤ m) (h0 : 0 ≤ d0) (h0' : d0 ≤ cap0) (h1 : 0 ≤ d1) (h1' : d1 ≤ cap1) (h2 : 0 ≤ d2)
    (h2' : d2 ≤ cap2)
    (form : q0 * (m * d0 - P0) ^ 2 + q1 * (m * d1 - P1) ^ 2 + q2 * (m * d2 - P2) ^ 2 +
      c01 * (m * d0 - P0) * (m * d1 - P1) + c02 * (m * d0 - P0) * (m * d2 - P2) +
      c12 * (m * d1 - P1) * (m * d2 - P2) ≤ 0)
    (sum : Λ * (m * (d0 + d1 + d2) - (P0 + P1 + P2)) ≤ Λ * (m * s - (P0 + P1 + P2))) :
    m ^ 2 * (c + l0 * d0 + l1 * d1 + l2 * d2 + q0 * d0 ^ 2 + q1 * d1 ^ 2 + q2 * d2 ^ 2 +
        c01 * (d0 * d1) + c02 * (d0 * d2) + c12 * (d1 * d2)) ≤
      tangent c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s P0 P1 P2 Λ m := by
  have box : ∀ {d cap P G : ℤ}, 0 ≤ d → d ≤ cap →
      (G - Λ) * (m * d - P) ≤ max ((G - Λ) * -P) ((G - Λ) * (m * cap - P)) := by
    intro d cap P G a b
    have h3 := mul_nonneg hm a
    have h4 := mul_le_mul_of_nonneg_left b hm
    exact side (by omega) (by omega)
  have b0 := box (P := P0) (G := m * l0 + 2 * q0 * P0 + c01 * P1 + c02 * P2) h0 h0'
  have b1 := box (P := P1) (G := m * l1 + 2 * q1 * P1 + c01 * P0 + c12 * P2) h1 h1'
  have b2 := box (P := P2) (G := m * l2 + 2 * q2 * P2 + c02 * P0 + c12 * P1) h2 h2'
  unfold tangent
  dsimp only
  linarith

/-- `F < 0` on the box with sum `s`, from a tangent plane at a point of the plane. -/
theorem quad_eq {c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s d0 d1 d2 : ℤ}
    (P0 P1 P2 Λ m : ℤ)
    (cert : 0 < m ∧ P0 + P1 + P2 = m * s ∧ ConcaveOnPlane q0 q1 q2 c01 c02 c12 ∧
      tangent c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s P0 P1 P2 Λ m < 0)
    (h0 : 0 ≤ d0) (h0' : d0 ≤ cap0) (h1 : 0 ≤ d1) (h1' : d1 ≤ cap1) (h2 : 0 ≤ d2)
    (h2' : d2 ≤ cap2) (hs : d0 + d1 + d2 = s) :
    c + l0 * d0 + l1 * d1 + l2 * d2 + q0 * d0 ^ 2 + q1 * d1 ^ 2 + q2 * d2 ^ 2 +
      c01 * (d0 * d1) + c02 * (d0 * d2) + c12 * (d1 * d2) < 0 := by
  obtain ⟨hm, hP, conc, neg⟩ := cert
  have e : (m * d0 - P0) + (m * d1 - P1) + (m * d2 - P2) = 0 := by
    have : m * (d0 + d1 + d2) = m * s := by rw [hs]
    linarith
  have := le_tangent (c := c) (l0 := l0) (l1 := l1) (l2 := l2) (s := s) (Λ := Λ) (P0 := P0) (P1 := P1) (P2 := P2)
    hm.le h0 h0' h1 h1' h2 h2' (conc.form e) (by rw [hs])
  have h := lt_of_le_of_lt this neg
  by_contra! hf
  have := mul_nonneg (sq_nonneg m) hf
  omega

/-- `F ≤ 0` on the box with sum at most `s`. -/
theorem quad_le {c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s d0 d1 d2 : ℤ}
    (P0 P1 P2 Λ m : ℤ)
    (cert : 0 < m ∧ 0 ≤ Λ ∧ Concave q0 q1 q2 c01 c02 c12 ∧
      tangent c l0 l1 l2 q0 q1 q2 c01 c02 c12 cap0 cap1 cap2 s P0 P1 P2 Λ m ≤ 0)
    (h0 : 0 ≤ d0) (h0' : d0 ≤ cap0) (h1 : 0 ≤ d1) (h1' : d1 ≤ cap1) (h2 : 0 ≤ d2)
    (h2' : d2 ≤ cap2) (hs : d0 + d1 + d2 ≤ s) :
    c + l0 * d0 + l1 * d1 + l2 * d2 + q0 * d0 ^ 2 + q1 * d1 ^ 2 + q2 * d2 ^ 2 +
      c01 * (d0 * d1) + c02 * (d0 * d2) + c12 * (d1 * d2) ≤ 0 := by
  obtain ⟨hm, hΛ, conc, le⟩ := cert
  have := le_tangent (c := c) (l0 := l0) (l1 := l1) (l2 := l2) (s := s) (Λ := Λ) (P0 := P0) (P1 := P1) (P2 := P2)
    hm.le h0 h0' h1 h1' h2 h2' (conc.form _ _ _) (by
      have := mul_le_mul_of_nonneg_left hs hm.le
      exact mul_le_mul_of_nonneg_left (by omega) hΛ)
  have h := le_trans this le
  by_contra! hf
  have := mul_pos (pow_pos hm 2) hf
  omega

end

end LeapsInBounds.Proofs.RamseyCounting
