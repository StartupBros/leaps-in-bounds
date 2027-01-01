module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DegreeDiameterMoorePoly
public import Mathlib.Algebra.Polynomial.Derivative
import LeapsInBounds.Proofs.DegreeDiameterMoore
import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import LeapsInBounds.Proofs.DegreeDiameterDamerellSpectral
import LeapsInBounds.Proofs.DegreeDiameterDamerellFinal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial

/-!
# `N(d, k) ≤ M(d, k) - 2` for odd `d` and `k ≥ 3`, by Damerell's argument

Damerell (1973) and Bannai and Ito (1973) proved that there are no Moore graphs of
degree `d ≥ 3` and diameter `k ≥ 3`. We follow Damerell's proof, as presented in
P. Steller's master's thesis (University of Delaware, 2020), chapter 5, one pair
`(d, k)` at a time, for 29 pairs with `d` odd.

Let `M = 1 + d ∑_{j<k} (d-1)^j`. A graph of maximum degree `d`, diameter `k` and order
`n = M` is `d`-regular, its adjacency matrix `A` is a root of `(X - d) F` for
`F = ∑_{i ≤ k} Gp d i`, and the traces of `A⁰, …, Aᵏ` are known (`DegreeDiameterMooreGraph`).
For a root `λ` of `F`, the number `m` of eigenvalues equal to `λ` then satisfies
`m (λ - d) F'(λ) = n Φ(λ)` for an explicit polynomial `Φ` (`DegreeDiameterDamerellSpectral`).
For each `(d, k)` we check the polynomial identity
`Φ(λ) N(λ) - d (λ² - 4(d-1)) (λ - d) F'(λ) = S(λ) F(λ)`, where
`N(λ) = (2k+1)λ² + (d-2)λ - 2d(k(d-1) + k + d - 1)`. At a simple root `λ ≠ d` of `F`, it gives
Damerell's formula `m N(λ) = n d (λ² - 4(d-1))`. We also locate `k` roots of `F` between
points where it changes sign, one of them strictly between two consecutive integers and
inside `(-2√(d-1), 2√(d-1))`. That root is simple and irrational, and `false_of_multiplicity`
shows that Damerell's formula cannot hold for it. Where Steller locates the roots in general,
through a trigonometric form of `F`, we check the sign changes and the bound `λ² < 4(d-1)`
numerically for each pair.

A graph of order `M - 1` is `d`-regular as well (`degree_eq`). That is impossible when `d` is
odd: then `M - 1 = d ∑_{j<k} (d-1)^j` is odd, as `d - 1` is even, while a regular graph of
odd degree has an even number of vertices.
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterDamerell

open Polynomial Finset SimpleGraph

/-- The coefficients of `F = ∑_{i ≤ k} Gp d i`. -/
def fco (d k j : ℕ) : ℤ := ∑ i ∈ range (k + 1), gco d i j

/-! ### The functions of `λ` in Damerell's argument -/

/-- `F(λ)`. -/
noncomputable def Fv (d k : ℕ) (l : ℝ) : ℝ := ∑ j ∈ range (k + 1), (fco d k j : ℝ) * l ^ j

/-- `F'(λ)`. -/
noncomputable def Fd (d k : ℕ) (l : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), (fco d k j : ℝ) * (j * l ^ (j - 1))

/-- `Φ(λ) = ∑ᵢ fᵢ ∑_{a<i} λ^(i-1-a) (c_{a+1} - d c_a)`, where `fᵢ = fco d k i` and
`c_a = cf d a 0`. For a Moore graph with adjacency matrix `A` on `n` vertices,
`c_a = tr(Aᵃ) / n` for `a ≤ k`, so `Φ(λ) = tr(p(A)) / n` for the polynomial
`p = (X - d) (F - F(λ)) / (X - λ)`. -/
noncomputable def Phi (d k : ℕ) (l : ℝ) : ℝ :=
  ∑ i ∈ range (k + 1), (fco d k i : ℝ) * ∑ a ∈ range i,
    l ^ (i - 1 - a) * ((cf d (a + 1) 0 : ℝ) - d * cf d a 0)

/-- `N(λ) = (2k+1)λ² + (q-1)λ - 2(q+1)(kq+k+q)`, with `q = d - 1`: the denominator in
Damerell's formula `m = n d (λ² - 4q) / N(λ)` for the multiplicity `m` of an eigenvalue `λ`
of a Moore graph on `n` vertices. -/
noncomputable def Nq (d k : ℕ) (l : ℝ) : ℝ :=
  (2 * k + 1) * l ^ 2 + ((d : ℝ) - 2) * l - 2 * d * (k * ((d : ℝ) - 1) + k + ((d : ℝ) - 1))

lemma sum_Gp_eq (d k : ℕ) :
    ∑ i ∈ range (k + 1), Gp d i = ∑ j ∈ range (k + 1), C (fco d k j : ℝ) * X ^ j := by
  rw [sum_congr rfl fun i hi => Gp_eq d i (k + 1) (mem_range.mp hi), sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, ← map_sum, fco]
  push_cast
  rfl

/-! ### Roots -/

lemma exists_root_between (F : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : F.eval a * F.eval b < 0) : ∃ x ∈ Set.Ioo a b, F.eval x = 0 := by
  have hc : ContinuousOn (fun x => F.eval x) (Set.Icc a b) := (Polynomial.continuous F).continuousOn
  rcases lt_or_gt_of_ne (show F.eval a ≠ 0 by rintro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < F.eval b := by nlinarith
    exact intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
  · have hb : F.eval b < 0 := by nlinarith
    exact intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩

/-- A nonzero polynomial of degree at most `k` with `k` distinct roots has only simple
roots. -/
lemma derivative_ne_zero {F : ℝ[X]} (hF : F ≠ 0) {k : ℕ} (hdeg : F.natDegree ≤ k)
    (r : Fin k → ℝ) (hr : Function.Injective r) (hroot : ∀ j, F.IsRoot (r j)) (j : Fin k) :
    ¬ F.derivative.IsRoot (r j) := by
  classical
  intro hd
  have h2 : 1 < F.rootMultiplicity (r j) :=
    (one_lt_rootMultiplicity_iff_isRoot hF).mpr ⟨hroot j, hd⟩
  have hsub : univ.image r ⊆ F.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    simpa [Multiset.mem_toFinset, mem_roots hF] using hroot i
  have hcount : ∑ x ∈ univ.image r, F.roots.count x ≤ ∑ x ∈ F.roots.toFinset, F.roots.count x :=
    sum_le_sum_of_subset hsub
  rw [Multiset.toFinset_sum_count_eq, sum_image (fun a _ b _ h => hr h)] at hcount
  have hge : ∑ i : Fin k, F.roots.count (r i) ≥ k + 1 := by
    rw [← sum_erase_add _ _ (mem_univ j)]
    have : ∀ i ∈ univ.erase j, 1 ≤ F.roots.count (r i) := fun i _ => by
      rw [count_roots]; exact (rootMultiplicity_pos hF).mpr (hroot i)
    have h1 := sum_le_sum this
    simp only [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    rw [count_roots]
    omega
  have := F.card_roots'
  omega

/-! ### The main argument -/

variable {d k : ℕ}

lemma Fv_eq_eval (l : ℝ) :
    Fv d k l = (∑ j ∈ range (k + 1), C (fco d k j : ℝ) * X ^ j).eval l := by
  simp [Fv, eval_finsetSum]

lemma Fd_eq_eval (l : ℝ) :
    Fd d k l = (∑ j ∈ range (k + 1), C (fco d k j : ℝ) * X ^ j).derivative.eval l := by
  simp only [Fd, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- Damerell's theorem for one pair `(d, k)`, with `d` odd: `N(d, k) ≤ M(d, k) - 2`, given
the data checked for that pair. -/
theorem upper_of_data (hd3 : 3 ≤ d) (hk3 : 3 ≤ k) (hodd : d % 2 = 1)
    (hmonic : fco d k k = 1) (S : ℝ → ℝ)
    (hS : ∀ l, Phi d k l * Nq d k l - d * (l ^ 2 - 4 * (d - 1)) * (l - d) * Fd d k l =
      S l * Fv d k l)
    (s : ℕ → ℝ) (hs : ∀ j < k, s j < s (j + 1))
    (hsign : ∀ j < k, Fv d k (s j) * Fv d k (s (j + 1)) < 0)
    (j₀ : ℕ) (hj₀ : j₀ < k) (t : ℤ) (ht₁ : (t : ℝ) ≤ s j₀) (ht₂ : s (j₀ + 1) ≤ t + 1)
    (hb₁ : s j₀ ^ 2 ≤ 4 * (d - 1)) (hb₂ : s (j₀ + 1) ^ 2 ≤ 4 * (d - 1)) :
    DegreeDiameter.UpperBound d k (1 + d * ∑ j ∈ range k, (d - 1) ^ j - 2) := by
  intro m G ⟨hdeg0, hdiam0⟩
  classical
  have hM := DegreeDiameterMoore.upper d k m G ⟨hdeg0, hdiam0⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hdeg (w : Fin m) : G.degree w ≤ d := by
    refine le_trans (le_of_eq ?_) (hdeg0 w)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hconn : G.Connected := ⟨fun u v => (hdiam0 u v).choose.reachable⟩
  have hdiam (u v : Fin m) : G.dist u v ≤ k := by
    obtain ⟨p, hp⟩ := hdiam0 u v
    exact (dist_le p).trans hp
  set Ss := ∑ j ∈ range k, (d - 1) ^ j with hSs
  have hS3 : d ≤ Ss := by
    have : ∑ j ∈ range 2, (d - 1) ^ j ≤ Ss :=
      sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    simp [sum_range_succ] at this
    omega
  have hSodd : Ss % 2 = 1 := by
    have hev : Even (d - 1) := by rw [Nat.even_iff]; omega
    have : Even (∑ j ∈ range (k - 1), (d - 1) ^ (j + 1)) :=
      Finset.even_sum _ fun j _ => hev.pow_of_ne_zero (by omega)
    rw [hSs, show k = k - 1 + 1 by omega, sum_range_succ', pow_zero]
    rw [Nat.even_iff] at this
    omega
  by_contra hlt
  push Not at hlt
  have hdS : 9 ≤ d * Ss := Nat.mul_le_mul (by omega : 3 ≤ d) (by omega : 3 ≤ Ss)
  rcases (show m = d * Ss ∨ m = 1 + d * Ss by omega) with h1 | h1
  · -- order `M - 1`: regular of odd degree on an odd number of vertices
    have hreg (v : Fin m) : G.degree v = d :=
      degree_eq hconn hdeg hdiam (show 1 + d * Ss < Fintype.card (Fin m) + Ss by
        rw [Fintype.card_fin]; omega) v
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have : (m * d) % 2 = 1 := by
      rw [h1, Nat.mul_mod, Nat.mul_mod d, hodd, hSodd]
    omega
  -- order `M`: a Moore graph
  have hcard : Fintype.card (Fin m) = 1 + d * Ss := by rw [Fintype.card_fin, h1]
  set A := G.adjMatrix ℝ with hAdef
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  have hP := aeval_moore_poly hconn hdeg hdiam hcard (by omega) (by omega)
  rw [sum_Gp_eq] at hP
  set Fp : ℝ[X] := ∑ j ∈ range (k + 1), C (fco d k j : ℝ) * X ^ j with hFp
  -- `k` roots of `F`, one in each interval
  have hmono : ∀ a b, a ≤ b → b ≤ k → s a ≤ s b := by
    intro a b hab hb
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with h | h
      · exact (ih (by omega) (by omega)).trans (hs b (by omega)).le
      · rw [h]
  have hroots : ∀ j : Fin k, ∃ x ∈ Set.Ioo (s j) (s (j + 1)), Fp.eval x = 0 := fun j =>
    exists_root_between Fp (hs j j.2) (by rw [← Fv_eq_eval, ← Fv_eq_eval]; exact hsign j j.2)
  choose r hr hr0 using hroots
  have hrinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := hmono (i + 1) j (by omega) (by omega)
      have := (hr i).2; have := (hr j).1; linarith
    · have := hmono (j + 1) i (by omega) (by omega)
      have := (hr j).2; have := (hr i).1; linarith
  set l := r ⟨j₀, hj₀⟩ with hl
  have hlI := hr ⟨j₀, hj₀⟩
  rw [← hl] at hlI
  have hlroot : Fv d k l = 0 := by rw [Fv_eq_eval]; exact hr0 _
  have hFp0 : Fp ≠ 0 := by
    intro h0
    have := hsign 0 (by omega)
    rw [Fv_eq_eval, Fv_eq_eval, ← hFp, h0] at this
    simp at this
  have hFdeg : Fp.natDegree ≤ k := by
    rw [hFp]
    exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
  have hsimple : Fd d k l ≠ 0 := by
    rw [Fd_eq_eval]
    exact derivative_ne_zero hFp0 hFdeg r hrinj (fun j => hr0 j) ⟨j₀, hj₀⟩
  -- the bounds on `λ`
  have hl2 : l ^ 2 < 4 * ((d : ℝ) - 1) := by
    rcases le_or_gt 0 l with h | h <;> nlinarith [hlI.1, hlI.2]
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hld : l - d ≠ 0 := by intro h; nlinarith
  -- the multiplicity of `λ`
  obtain ⟨m', hm'⟩ := multiplicity_relation hA (d : ℝ) (fun j => (fco d k j : ℝ)) k hP l
    (by simpa [Fv] using hlroot)
  have hrhs : ∑ i ∈ range (k + 1), (fco d k i : ℝ) * ∑ a ∈ range i,
      l ^ (i - 1 - a) * ((A ^ (a + 1)).trace - d * (A ^ a).trace) = m * Phi d k l := by
    rw [Phi, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hi' := mem_range.mp hi
    have ha' := mem_range.mp ha
    rw [trace_adj_pow hconn hdeg hdiam hcard (by omega) (by omega),
      trace_adj_pow hconn hdeg hdiam hcard (by omega) (by omega), Fintype.card_fin]
    ring
  rw [hrhs] at hm'
  have hfd : (m' : ℝ) * Nq d k l = m * d * (l ^ 2 - 4 * (d - 1)) := by
    have h := hS l
    rw [hlroot, mul_zero] at h
    have : ((m' : ℝ) * Nq d k l - m * d * (l ^ 2 - 4 * (d - 1))) * ((l - d) * Fd d k l) = 0 := by
      have e : (m' : ℝ) * ((l - d) * Fd d k l) = m * Phi d k l := by
        simpa [Fd] using hm'
      linear_combination Nq d k l * e + (m : ℝ) * h
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' (mul_ne_zero hld hsimple)
  -- `λ` is an irrational algebraic integer
  set FZ : ℤ[X] := ∑ j ∈ range (k + 1), C (fco d k j) * X ^ j with hFZ
  have hFZmonic : FZ.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one k
    · exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hj; omega)
    · rw [hFZ, finsetSum_coeff]
      simp [hmonic]
  have haeval : ∀ x : ℝ, aeval x FZ = Fv d k x := by
    intro x; simp [hFZ, Fv]
  have hint : IsIntegral ℤ l := ⟨FZ, hFZmonic, by rw [← aeval_def, haeval, hlroot]⟩
  have hirr : l ∉ Set.range ((↑) : ℚ → ℝ) := by
    rintro ⟨q, hq⟩
    have hq0 : aeval q FZ = 0 := by
      have : ((aeval q FZ : ℚ) : ℝ) = aeval (q : ℝ) FZ := by
        rw [hFZ]; simp
      rw [hq, haeval, hlroot] at this
      exact_mod_cast this
    obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic hFZmonic hq0
    have hzl : (z : ℝ) = l := by rw [← hq, ← hz]; simp
    have h1 : (t : ℝ) < z := by rw [hzl]; linarith [hlI.1]
    have h2 : (z : ℝ) < t + 1 := by rw [hzl]; linarith [hlI.2]
    have h1' : t < z := by exact_mod_cast h1
    have h2' : z < t + 1 := by exact_mod_cast h2
    omega
  apply false_of_multiplicity (q := d - 1) (k := k) (m := m') (n := m) (by omega) hk3 hm hint
    hirr (by push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; linarith)
  push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
  rw [Nq] at hfd
  linear_combination hfd

/-! ### Certificates, one per constant

For each pair, `fco` and `cf` are evaluated by `decide`; `S` is the left side of the identity
divided by `F`; the points `s j` are odd multiples of `1/8` between which `F` changes sign;
and the root between `s j₀` and `s (j₀ + 1)` lies in `(t, t + 1)` for an integer `t`, with
`s j₀² ≤ 4(d-1)` and `s (j₀ + 1)² ≤ 4(d-1)`. A Python script found the data; Lean checks
all of it. -/

theorem upper_5_3 : DegreeDiameter.UpperBound 5 3 104 := by
  have hf0 : fco 5 3 0 = -4 := by decide
  have hf1 : fco 5 3 1 = -8 := by decide
  have hf2 : fco 5 3 2 = 1 := by decide
  have hf3 : fco 5 3 3 = 1 := by decide
  have hc0 : cf 5 0 0 = 1 := by decide
  have hc1 : cf 5 1 0 = 0 := by decide
  have hc2 : cf 5 2 0 = 5 := by decide
  have hc3 : cf 5 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 5 3 l = -4 - 8 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 5) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 150 + 45 * l - 15 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-27 / 8, -25 / 8, -3 / 8, 23 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_5_4 : DegreeDiameter.UpperBound 5 4 424 := by
  have hf0 : fco 5 4 0 = 16 := by decide
  have hf1 : fco 5 4 1 = -8 := by decide
  have hf2 : fco 5 4 2 = -12 := by decide
  have hf3 : fco 5 4 3 = 1 := by decide
  have hf4 : fco 5 4 4 = 1 := by decide
  have hc0 : cf 5 0 0 = 1 := by decide
  have hc1 : cf 5 1 0 = 0 := by decide
  have hc2 : cf 5 2 0 = 5 := by decide
  have hc3 : cf 5 3 0 = 0 := by decide
  have hc4 : cf 5 4 0 = 45 := by decide
  have hF : ∀ l : ℝ, Fv 5 4 l = 16 - 8 * l - 12 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 5) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 200 + 60 * l - 20 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-29 / 8, -27 / 8, -11 / 8, 9 / 8, 27 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_5_8 : DegreeDiameter.UpperBound 5 8 109224 := by
  have hf0 : fco 5 8 0 = 256 := by decide
  have hf1 : fco 5 8 1 = -256 := by decide
  have hf2 : fco 5 8 2 = -640 := by decide
  have hf3 : fco 5 8 3 = 160 := by decide
  have hf4 : fco 5 8 4 = 240 := by decide
  have hf5 : fco 5 8 5 = -24 := by decide
  have hf6 : fco 5 8 6 = -28 := by decide
  have hf7 : fco 5 8 7 = 1 := by decide
  have hf8 : fco 5 8 8 = 1 := by decide
  have hc0 : cf 5 0 0 = 1 := by decide
  have hc1 : cf 5 1 0 = 0 := by decide
  have hc2 : cf 5 2 0 = 5 := by decide
  have hc3 : cf 5 3 0 = 0 := by decide
  have hc4 : cf 5 4 0 = 45 := by decide
  have hc5 : cf 5 5 0 = 0 := by decide
  have hc6 : cf 5 6 0 = 485 := by decide
  have hc7 : cf 5 7 0 = 0 := by decide
  have hc8 : cf 5 8 0 = 5725 := by decide
  have hF : ∀ l : ℝ, Fv 5 8 l = 256 - 256 * l - 640 * l ^ 2 + 160 * l ^ 3 + 240 * l ^ 4 -
      24 * l ^ 5 - 28 * l ^ 6 + l ^ 7 + l ^ 8 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    push_cast; ring
  have h := upper_of_data (d := 5) (k := 8) (by norm_num) (by norm_num) (by norm_num) hf8
    (fun l => 400 + 120 * l - 40 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
      push_cast; ring)
    (fun j => ([-31 / 8, -29 / 8, -25 / 8, -17 / 8, -7 / 8, 5 / 8, 15 / 8, 25 / 8,
        31 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_7_3 : DegreeDiameter.UpperBound 7 3 300 := by
  have hf0 : fco 7 3 0 = -6 := by decide
  have hf1 : fco 7 3 1 = -12 := by decide
  have hf2 : fco 7 3 2 = 1 := by decide
  have hf3 : fco 7 3 3 = 1 := by decide
  have hc0 : cf 7 0 0 = 1 := by decide
  have hc1 : cf 7 1 0 = 0 := by decide
  have hc2 : cf 7 2 0 = 7 := by decide
  have hc3 : cf 7 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 7 3 l = -6 - 12 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 7) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 294 + 105 * l - 21 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-31 / 8, -29 / 8, -3 / 8, 27 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_7_4 : DegreeDiameter.UpperBound 7 4 1812 := by
  have hf0 : fco 7 4 0 = 36 := by decide
  have hf1 : fco 7 4 1 = -12 := by decide
  have hf2 : fco 7 4 2 = -18 := by decide
  have hf3 : fco 7 4 3 = 1 := by decide
  have hf4 : fco 7 4 4 = 1 := by decide
  have hc0 : cf 7 0 0 = 1 := by decide
  have hc1 : cf 7 1 0 = 0 := by decide
  have hc2 : cf 7 2 0 = 7 := by decide
  have hc3 : cf 7 3 0 = 0 := by decide
  have hc4 : cf 7 4 0 = 91 := by decide
  have hF : ∀ l : ℝ, Fv 7 4 l = 36 - 12 * l - 18 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 7) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 392 + 140 * l - 28 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-35 / 8, -33 / 8, -15 / 8, 11 / 8, 31 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_7_6 : DegreeDiameter.UpperBound 7 6 65316 := by
  have hf0 : fco 7 6 0 = -216 := by decide
  have hf1 : fco 7 6 1 = 108 := by decide
  have hf2 : fco 7 6 2 = 216 := by decide
  have hf3 : fco 7 6 3 = -24 := by decide
  have hf4 : fco 7 6 4 = -30 := by decide
  have hf5 : fco 7 6 5 = 1 := by decide
  have hf6 : fco 7 6 6 = 1 := by decide
  have hc0 : cf 7 0 0 = 1 := by decide
  have hc1 : cf 7 1 0 = 0 := by decide
  have hc2 : cf 7 2 0 = 7 := by decide
  have hc3 : cf 7 3 0 = 0 := by decide
  have hc4 : cf 7 4 0 = 91 := by decide
  have hc5 : cf 7 5 0 = 0 := by decide
  have hc6 : cf 7 6 0 = 1435 := by decide
  have hF : ∀ l : ℝ, Fv 7 6 l = -216 + 108 * l + 216 * l ^ 2 - 24 * l ^ 3 - 30 * l ^ 4 + l ^ 5 +
      l ^ 6 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
    push_cast; ring
  have h := upper_of_data (d := 7) (k := 6) (by norm_num) (by norm_num) (by norm_num) hf6
    (fun l => 588 + 210 * l - 42 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      push_cast; ring)
    (fun j => ([-37 / 8, -35 / 8, -25 / 8, -9 / 8, 7 / 8, 25 / 8, 35 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_9_3 : DegreeDiameter.UpperBound 9 3 656 := by
  have hf0 : fco 9 3 0 = -8 := by decide
  have hf1 : fco 9 3 1 = -16 := by decide
  have hf2 : fco 9 3 2 = 1 := by decide
  have hf3 : fco 9 3 3 = 1 := by decide
  have hc0 : cf 9 0 0 = 1 := by decide
  have hc1 : cf 9 1 0 = 0 := by decide
  have hc2 : cf 9 2 0 = 9 := by decide
  have hc3 : cf 9 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 9 3 l = -8 - 16 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 9) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 486 + 189 * l - 27 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-35 / 8, -33 / 8, -3 / 8, 31 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_9_4 : DegreeDiameter.UpperBound 9 4 5264 := by
  have hf0 : fco 9 4 0 = 64 := by decide
  have hf1 : fco 9 4 1 = -16 := by decide
  have hf2 : fco 9 4 2 = -24 := by decide
  have hf3 : fco 9 4 3 = 1 := by decide
  have hf4 : fco 9 4 4 = 1 := by decide
  have hc0 : cf 9 0 0 = 1 := by decide
  have hc1 : cf 9 1 0 = 0 := by decide
  have hc2 : cf 9 2 0 = 9 := by decide
  have hc3 : cf 9 3 0 = 0 := by decide
  have hc4 : cf 9 4 0 = 153 := by decide
  have hF : ∀ l : ℝ, Fv 9 4 l = 64 - 16 * l - 24 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 9) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 648 + 252 * l - 36 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-39 / 8, -37 / 8, -17 / 8, 13 / 8, 37 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_9_8 : DegreeDiameter.UpperBound 9 8 21570704 := by
  have hf0 : fco 9 8 0 = 4096 := by decide
  have hf1 : fco 9 8 1 = -2048 := by decide
  have hf2 : fco 9 8 2 = -5120 := by decide
  have hf3 : fco 9 8 3 = 640 := by decide
  have hf4 : fco 9 8 4 = 960 := by decide
  have hf5 : fco 9 8 5 = -48 := by decide
  have hf6 : fco 9 8 6 = -56 := by decide
  have hf7 : fco 9 8 7 = 1 := by decide
  have hf8 : fco 9 8 8 = 1 := by decide
  have hc0 : cf 9 0 0 = 1 := by decide
  have hc1 : cf 9 1 0 = 0 := by decide
  have hc2 : cf 9 2 0 = 9 := by decide
  have hc3 : cf 9 3 0 = 0 := by decide
  have hc4 : cf 9 4 0 = 153 := by decide
  have hc5 : cf 9 5 0 = 0 := by decide
  have hc6 : cf 9 6 0 = 3177 := by decide
  have hc7 : cf 9 7 0 = 0 := by decide
  have hc8 : cf 9 8 0 = 73017 := by decide
  have hF : ∀ l : ℝ, Fv 9 8 l = 4096 - 2048 * l - 5120 * l ^ 2 + 640 * l ^ 3 + 960 * l ^ 4 -
      48 * l ^ 5 - 56 * l ^ 6 + l ^ 7 + l ^ 8 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    push_cast; ring
  have h := upper_of_data (d := 9) (k := 8) (by norm_num) (by norm_num) (by norm_num) hf8
    (fun l => 1296 + 504 * l - 72 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
      push_cast; ring)
    (fun j => ([-43 / 8, -41 / 8, -35 / 8, -23 / 8, -9 / 8, 7 / 8, 23 / 8, 35 / 8,
        43 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_9_10 : DegreeDiameter.UpperBound 9 10 1380525200 := by
  have hf0 : fco 9 10 0 = -32768 := by decide
  have hf1 : fco 9 10 1 = 20480 := by decide
  have hf2 : fco 9 10 2 = 61440 := by decide
  have hf3 : fco 9 10 3 = -10240 := by decide
  have hf4 : fco 9 10 4 = -17920 := by decide
  have hf5 : fco 9 10 5 = 1344 := by decide
  have hf6 : fco 9 10 6 = 1792 := by decide
  have hf7 : fco 9 10 7 = -64 := by decide
  have hf8 : fco 9 10 8 = -72 := by decide
  have hf9 : fco 9 10 9 = 1 := by decide
  have hf10 : fco 9 10 10 = 1 := by decide
  have hc0 : cf 9 0 0 = 1 := by decide
  have hc1 : cf 9 1 0 = 0 := by decide
  have hc2 : cf 9 2 0 = 9 := by decide
  have hc3 : cf 9 3 0 = 0 := by decide
  have hc4 : cf 9 4 0 = 153 := by decide
  have hc5 : cf 9 5 0 = 0 := by decide
  have hc6 : cf 9 6 0 = 3177 := by decide
  have hc7 : cf 9 7 0 = 0 := by decide
  have hc8 : cf 9 8 0 = 73017 := by decide
  have hc9 : cf 9 9 0 = 0 := by decide
  have hc10 : cf 9 10 0 = 1785609 := by decide
  have hF : ∀ l : ℝ, Fv 9 10 l = -32768 + 20480 * l + 61440 * l ^ 2 - 10240 * l ^ 3 -
      17920 * l ^ 4 + 1344 * l ^ 5 + 1792 * l ^ 6 - 64 * l ^ 7 - 72 * l ^ 8 + l ^ 9 + l ^ 10 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
        hf9, hf10]
    push_cast; ring
  have h := upper_of_data (d := 9) (k := 10) (by norm_num) (by norm_num) (by norm_num) hf10
    (fun l => 1620 + 630 * l - 90 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hf9, hf10, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
      push_cast; ring)
    (fun j => ([-45 / 8, -43 / 8, -37 / 8, -29 / 8, -19 / 8, -7 / 8, 7 / 8, 19 / 8, 29 / 8,
        39 / 8, 45 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_11_3 : DegreeDiameter.UpperBound 11 3 1220 := by
  have hf0 : fco 11 3 0 = -10 := by decide
  have hf1 : fco 11 3 1 = -20 := by decide
  have hf2 : fco 11 3 2 = 1 := by decide
  have hf3 : fco 11 3 3 = 1 := by decide
  have hc0 : cf 11 0 0 = 1 := by decide
  have hc1 : cf 11 1 0 = 0 := by decide
  have hc2 : cf 11 2 0 = 11 := by decide
  have hc3 : cf 11 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 11 3 l = -10 - 20 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 11) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 726 + 297 * l - 33 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-39 / 8, -37 / 8, -3 / 8, 35 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_11_4 : DegreeDiameter.UpperBound 11 4 12220 := by
  have hf0 : fco 11 4 0 = 100 := by decide
  have hf1 : fco 11 4 1 = -20 := by decide
  have hf2 : fco 11 4 2 = -30 := by decide
  have hf3 : fco 11 4 3 = 1 := by decide
  have hf4 : fco 11 4 4 = 1 := by decide
  have hc0 : cf 11 0 0 = 1 := by decide
  have hc1 : cf 11 1 0 = 0 := by decide
  have hc2 : cf 11 2 0 = 11 := by decide
  have hc3 : cf 11 3 0 = 0 := by decide
  have hc4 : cf 11 4 0 = 231 := by decide
  have hF : ∀ l : ℝ, Fv 11 4 l = 100 - 20 * l - 30 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 11) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 968 + 396 * l - 44 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-43 / 8, -41 / 8, -17 / 8, 13 / 8, 41 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_11_5 : DegreeDiameter.UpperBound 11 5 122220 := by
  have hf0 : fco 11 5 0 = 100 := by decide
  have hf1 : fco 11 5 1 = 300 := by decide
  have hf2 : fco 11 5 2 = -30 := by decide
  have hf3 : fco 11 5 3 = -40 := by decide
  have hf4 : fco 11 5 4 = 1 := by decide
  have hf5 : fco 11 5 5 = 1 := by decide
  have hc0 : cf 11 0 0 = 1 := by decide
  have hc1 : cf 11 1 0 = 0 := by decide
  have hc2 : cf 11 2 0 = 11 := by decide
  have hc3 : cf 11 3 0 = 0 := by decide
  have hc4 : cf 11 4 0 = 231 := by decide
  have hc5 : cf 11 5 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 11 5 l = 100 + 300 * l - 30 * l ^ 2 - 40 * l ^ 3 + l ^ 4 + l ^ 5 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5]
    push_cast; ring
  have h := upper_of_data (d := 11) (k := 5) (by norm_num) (by norm_num) (by norm_num) hf5
    (fun l => 1210 + 495 * l - 55 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hc0, hc1, hc2, hc3, hc4, hc5]
      push_cast; ring)
    (fun j => ([-45 / 8, -43 / 8, -27 / 8, -1 / 8, 25 / 8, 45 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_11_10 : DegreeDiameter.UpperBound 11 10 12222222220 := by
  have hf0 : fco 11 10 0 = -100000 := by decide
  have hf1 : fco 11 10 1 = 50000 := by decide
  have hf2 : fco 11 10 2 = 150000 := by decide
  have hf3 : fco 11 10 3 = -20000 := by decide
  have hf4 : fco 11 10 4 = -35000 := by decide
  have hf5 : fco 11 10 5 = 2100 := by decide
  have hf6 : fco 11 10 6 = 2800 := by decide
  have hf7 : fco 11 10 7 = -80 := by decide
  have hf8 : fco 11 10 8 = -90 := by decide
  have hf9 : fco 11 10 9 = 1 := by decide
  have hf10 : fco 11 10 10 = 1 := by decide
  have hc0 : cf 11 0 0 = 1 := by decide
  have hc1 : cf 11 1 0 = 0 := by decide
  have hc2 : cf 11 2 0 = 11 := by decide
  have hc3 : cf 11 3 0 = 0 := by decide
  have hc4 : cf 11 4 0 = 231 := by decide
  have hc5 : cf 11 5 0 = 0 := by decide
  have hc6 : cf 11 6 0 = 5951 := by decide
  have hc7 : cf 11 7 0 = 0 := by decide
  have hc8 : cf 11 8 0 = 170071 := by decide
  have hc9 : cf 11 9 0 = 0 := by decide
  have hc10 : cf 11 10 0 = 5178591 := by decide
  have hF : ∀ l : ℝ, Fv 11 10 l = -100000 + 50000 * l + 150000 * l ^ 2 - 20000 * l ^ 3 -
      35000 * l ^ 4 + 2100 * l ^ 5 + 2800 * l ^ 6 - 80 * l ^ 7 - 90 * l ^ 8 + l ^ 9 + l ^ 10 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
        hf9, hf10]
    push_cast; ring
  have h := upper_of_data (d := 11) (k := 10) (by norm_num) (by norm_num) (by norm_num) hf10
    (fun l => 2420 + 990 * l - 110 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hf9, hf10, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
      push_cast; ring)
    (fun j => ([-49 / 8, -45 / 8, -43 / 8, -33 / 8, -21 / 8, -7 / 8, 7 / 8, 21 / 8, 33 / 8,
        43 / 8, 49 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    1 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_13_3 : DegreeDiameter.UpperBound 13 3 2040 := by
  have hf0 : fco 13 3 0 = -12 := by decide
  have hf1 : fco 13 3 1 = -24 := by decide
  have hf2 : fco 13 3 2 = 1 := by decide
  have hf3 : fco 13 3 3 = 1 := by decide
  have hc0 : cf 13 0 0 = 1 := by decide
  have hc1 : cf 13 1 0 = 0 := by decide
  have hc2 : cf 13 2 0 = 13 := by decide
  have hc3 : cf 13 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 13 3 l = -12 - 24 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 13) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 1014 + 429 * l - 39 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-43 / 8, -41 / 8, -3 / 8, 39 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_13_4 : DegreeDiameter.UpperBound 13 4 24504 := by
  have hf0 : fco 13 4 0 = 144 := by decide
  have hf1 : fco 13 4 1 = -24 := by decide
  have hf2 : fco 13 4 2 = -36 := by decide
  have hf3 : fco 13 4 3 = 1 := by decide
  have hf4 : fco 13 4 4 = 1 := by decide
  have hc0 : cf 13 0 0 = 1 := by decide
  have hc1 : cf 13 1 0 = 0 := by decide
  have hc2 : cf 13 2 0 = 13 := by decide
  have hc3 : cf 13 3 0 = 0 := by decide
  have hc4 : cf 13 4 0 = 325 := by decide
  have hF : ∀ l : ℝ, Fv 13 4 l = 144 - 24 * l - 36 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 13) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 1352 + 572 * l - 52 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-47 / 8, -45 / 8, -19 / 8, 15 / 8, 45 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_13_6 : DegreeDiameter.UpperBound 13 6 3528888 := by
  have hf0 : fco 13 6 0 = -1728 := by decide
  have hf1 : fco 13 6 1 = 432 := by decide
  have hf2 : fco 13 6 2 = 864 := by decide
  have hf3 : fco 13 6 3 = -48 := by decide
  have hf4 : fco 13 6 4 = -60 := by decide
  have hf5 : fco 13 6 5 = 1 := by decide
  have hf6 : fco 13 6 6 = 1 := by decide
  have hc0 : cf 13 0 0 = 1 := by decide
  have hc1 : cf 13 1 0 = 0 := by decide
  have hc2 : cf 13 2 0 = 13 := by decide
  have hc3 : cf 13 3 0 = 0 := by decide
  have hc4 : cf 13 4 0 = 325 := by decide
  have hc5 : cf 13 5 0 = 0 := by decide
  have hc6 : cf 13 6 0 = 9997 := by decide
  have hF : ∀ l : ℝ, Fv 13 6 l = -1728 + 432 * l + 864 * l ^ 2 - 48 * l ^ 3 - 60 * l ^ 4 +
      l ^ 5 + l ^ 6 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
    push_cast; ring
  have h := upper_of_data (d := 13) (k := 6) (by norm_num) (by norm_num) (by norm_num) hf6
    (fun l => 2028 + 858 * l - 78 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      push_cast; ring)
    (fun j => ([-51 / 8, -49 / 8, -35 / 8, -13 / 8, 11 / 8, 35 / 8, 51 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_13_8 : DegreeDiameter.UpperBound 13 8 508160184 := by
  have hf0 : fco 13 8 0 = 20736 := by decide
  have hf1 : fco 13 8 1 = -6912 := by decide
  have hf2 : fco 13 8 2 = -17280 := by decide
  have hf3 : fco 13 8 3 = 1440 := by decide
  have hf4 : fco 13 8 4 = 2160 := by decide
  have hf5 : fco 13 8 5 = -72 := by decide
  have hf6 : fco 13 8 6 = -84 := by decide
  have hf7 : fco 13 8 7 = 1 := by decide
  have hf8 : fco 13 8 8 = 1 := by decide
  have hc0 : cf 13 0 0 = 1 := by decide
  have hc1 : cf 13 1 0 = 0 := by decide
  have hc2 : cf 13 2 0 = 13 := by decide
  have hc3 : cf 13 3 0 = 0 := by decide
  have hc4 : cf 13 4 0 = 325 := by decide
  have hc5 : cf 13 5 0 = 0 := by decide
  have hc6 : cf 13 6 0 = 9997 := by decide
  have hc7 : cf 13 7 0 = 0 := by decide
  have hc8 : cf 13 8 0 = 341653 := by decide
  have hF : ∀ l : ℝ, Fv 13 8 l = 20736 - 6912 * l - 17280 * l ^ 2 + 1440 * l ^ 3 + 2160 * l ^ 4 -
      72 * l ^ 5 - 84 * l ^ 6 + l ^ 7 + l ^ 8 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    push_cast; ring
  have h := upper_of_data (d := 13) (k := 8) (by norm_num) (by norm_num) (by norm_num) hf8
    (fun l => 2704 + 1144 * l - 104 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
      push_cast; ring)
    (fun j => ([-53 / 8, -51 / 8, -43 / 8, -29 / 8, -11 / 8, 9 / 8, 27 / 8, 43 / 8,
        53 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_15_3 : DegreeDiameter.UpperBound 15 3 3164 := by
  have hf0 : fco 15 3 0 = -14 := by decide
  have hf1 : fco 15 3 1 = -28 := by decide
  have hf2 : fco 15 3 2 = 1 := by decide
  have hf3 : fco 15 3 3 = 1 := by decide
  have hc0 : cf 15 0 0 = 1 := by decide
  have hc1 : cf 15 1 0 = 0 := by decide
  have hc2 : cf 15 2 0 = 15 := by decide
  have hc3 : cf 15 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 15 3 l = -14 - 28 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 15) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 1350 + 585 * l - 45 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-45 / 8, -43 / 8, -3 / 8, 41 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_15_4 : DegreeDiameter.UpperBound 15 4 44324 := by
  have hf0 : fco 15 4 0 = 196 := by decide
  have hf1 : fco 15 4 1 = -28 := by decide
  have hf2 : fco 15 4 2 = -42 := by decide
  have hf3 : fco 15 4 3 = 1 := by decide
  have hf4 : fco 15 4 4 = 1 := by decide
  have hc0 : cf 15 0 0 = 1 := by decide
  have hc1 : cf 15 1 0 = 0 := by decide
  have hc2 : cf 15 2 0 = 15 := by decide
  have hc3 : cf 15 3 0 = 0 := by decide
  have hc4 : cf 15 4 0 = 435 := by decide
  have hF : ∀ l : ℝ, Fv 15 4 l = 196 - 28 * l - 42 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 15) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 1800 + 780 * l - 60 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-51 / 8, -49 / 8, -21 / 8, 17 / 8, 49 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_15_7 : DegreeDiameter.UpperBound 15 7 121630964 := by
  have hf0 : fco 15 7 0 = -2744 := by decide
  have hf1 : fco 15 7 1 = -10976 := by decide
  have hf2 : fco 15 7 2 = 1176 := by decide
  have hf3 : fco 15 7 3 = 1960 := by decide
  have hf4 : fco 15 7 4 = -70 := by decide
  have hf5 : fco 15 7 5 = -84 := by decide
  have hf6 : fco 15 7 6 = 1 := by decide
  have hf7 : fco 15 7 7 = 1 := by decide
  have hc0 : cf 15 0 0 = 1 := by decide
  have hc1 : cf 15 1 0 = 0 := by decide
  have hc2 : cf 15 2 0 = 15 := by decide
  have hc3 : cf 15 3 0 = 0 := by decide
  have hc4 : cf 15 4 0 = 435 := by decide
  have hc5 : cf 15 5 0 = 0 := by decide
  have hc6 : cf 15 6 0 = 15555 := by decide
  have hc7 : cf 15 7 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 15 7 l = -2744 - 10976 * l + 1176 * l ^ 2 + 1960 * l ^ 3 - 70 * l ^ 4 -
      84 * l ^ 5 + l ^ 6 + l ^ 7 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
    push_cast; ring
  have h := upper_of_data (d := 15) (k := 7) (by norm_num) (by norm_num) (by norm_num) hf7
    (fun l => 3150 + 1365 * l - 105 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      push_cast; ring)
    (fun j => ([-57 / 8, -45 / 8, -43 / 8, -23 / 8, -1 / 8, 23 / 8, 43 / 8,
        57 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    1 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_17_3 : DegreeDiameter.UpperBound 17 3 4640 := by
  have hf0 : fco 17 3 0 = -16 := by decide
  have hf1 : fco 17 3 1 = -32 := by decide
  have hf2 : fco 17 3 2 = 1 := by decide
  have hf3 : fco 17 3 3 = 1 := by decide
  have hc0 : cf 17 0 0 = 1 := by decide
  have hc1 : cf 17 1 0 = 0 := by decide
  have hc2 : cf 17 2 0 = 17 := by decide
  have hc3 : cf 17 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 17 3 l = -16 - 32 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 17) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 1734 + 765 * l - 51 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-49 / 8, -5 / 8, -3 / 8, 45 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    1 (by norm_num) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_17_4 : DegreeDiameter.UpperBound 17 4 74272 := by
  have hf0 : fco 17 4 0 = 256 := by decide
  have hf1 : fco 17 4 1 = -32 := by decide
  have hf2 : fco 17 4 2 = -48 := by decide
  have hf3 : fco 17 4 3 = 1 := by decide
  have hf4 : fco 17 4 4 = 1 := by decide
  have hc0 : cf 17 0 0 = 1 := by decide
  have hc1 : cf 17 1 0 = 0 := by decide
  have hc2 : cf 17 2 0 = 17 := by decide
  have hc3 : cf 17 3 0 = 0 := by decide
  have hc4 : cf 17 4 0 = 561 := by decide
  have hF : ∀ l : ℝ, Fv 17 4 l = 256 - 32 * l - 48 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 17) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 2312 + 1020 * l - 68 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-55 / 8, -53 / 8, -21 / 8, 19 / 8, 51 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_17_8 : DegreeDiameter.UpperBound 17 8 4867629600 := by
  have hf0 : fco 17 8 0 = 65536 := by decide
  have hf1 : fco 17 8 1 = -16384 := by decide
  have hf2 : fco 17 8 2 = -40960 := by decide
  have hf3 : fco 17 8 3 = 2560 := by decide
  have hf4 : fco 17 8 4 = 3840 := by decide
  have hf5 : fco 17 8 5 = -96 := by decide
  have hf6 : fco 17 8 6 = -112 := by decide
  have hf7 : fco 17 8 7 = 1 := by decide
  have hf8 : fco 17 8 8 = 1 := by decide
  have hc0 : cf 17 0 0 = 1 := by decide
  have hc1 : cf 17 1 0 = 0 := by decide
  have hc2 : cf 17 2 0 = 17 := by decide
  have hc3 : cf 17 3 0 = 0 := by decide
  have hc4 : cf 17 4 0 = 561 := by decide
  have hc5 : cf 17 5 0 = 0 := by decide
  have hc6 : cf 17 6 0 = 22865 := by decide
  have hc7 : cf 17 7 0 = 0 := by decide
  have hc8 : cf 17 8 0 = 1037425 := by decide
  have hF : ∀ l : ℝ, Fv 17 8 l = 65536 - 16384 * l - 40960 * l ^ 2 + 2560 * l ^ 3 +
      3840 * l ^ 4 - 96 * l ^ 5 - 112 * l ^ 6 + l ^ 7 + l ^ 8 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    push_cast; ring
  have h := upper_of_data (d := 17) (k := 8) (by norm_num) (by norm_num) (by norm_num) hf8
    (fun l => 4624 + 2040 * l - 136 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
      push_cast; ring)
    (fun j => ([-61 / 8, -59 / 8, -49 / 8, -33 / 8, -11 / 8, 11 / 8, 31 / 8, 49 / 8,
        61 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_19_3 : DegreeDiameter.UpperBound 19 3 6516 := by
  have hf0 : fco 19 3 0 = -18 := by decide
  have hf1 : fco 19 3 1 = -36 := by decide
  have hf2 : fco 19 3 2 = 1 := by decide
  have hf3 : fco 19 3 3 = 1 := by decide
  have hc0 : cf 19 0 0 = 1 := by decide
  have hc1 : cf 19 1 0 = 0 := by decide
  have hc2 : cf 19 2 0 = 19 := by decide
  have hc3 : cf 19 3 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 19 3 l = -18 - 36 * l + l ^ 2 + l ^ 3 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3]
    push_cast; ring
  have h := upper_of_data (d := 19) (k := 3) (by norm_num) (by norm_num) (by norm_num) hf3
    (fun l => 2166 + 969 * l - 57 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hc0, hc1,
          hc2, hc3]
      push_cast; ring)
    (fun j => ([-51 / 8, -49 / 8, -3 / 8, 47 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_19_4 : DegreeDiameter.UpperBound 19 4 117324 := by
  have hf0 : fco 19 4 0 = 324 := by decide
  have hf1 : fco 19 4 1 = -36 := by decide
  have hf2 : fco 19 4 2 = -54 := by decide
  have hf3 : fco 19 4 3 = 1 := by decide
  have hf4 : fco 19 4 4 = 1 := by decide
  have hc0 : cf 19 0 0 = 1 := by decide
  have hc1 : cf 19 1 0 = 0 := by decide
  have hc2 : cf 19 2 0 = 19 := by decide
  have hc3 : cf 19 3 0 = 0 := by decide
  have hc4 : cf 19 4 0 = 703 := by decide
  have hF : ∀ l : ℝ, Fv 19 4 l = 324 - 36 * l - 54 * l ^ 2 + l ^ 3 + l ^ 4 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4]
    push_cast; ring
  have h := upper_of_data (d := 19) (k := 4) (by norm_num) (by norm_num) (by norm_num) hf4
    (fun l => 2888 + 1292 * l - 76 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hc0,
          hc1, hc2, hc3, hc4]
      push_cast; ring)
    (fun j => ([-57 / 8, -25 / 8, 17 / 8, 19 / 8, 55 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    2 (by norm_num) (2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_19_6 : DegreeDiameter.UpperBound 19 6 38013660 := by
  have hf0 : fco 19 6 0 = -5832 := by decide
  have hf1 : fco 19 6 1 = 972 := by decide
  have hf2 : fco 19 6 2 = 1944 := by decide
  have hf3 : fco 19 6 3 = -72 := by decide
  have hf4 : fco 19 6 4 = -90 := by decide
  have hf5 : fco 19 6 5 = 1 := by decide
  have hf6 : fco 19 6 6 = 1 := by decide
  have hc0 : cf 19 0 0 = 1 := by decide
  have hc1 : cf 19 1 0 = 0 := by decide
  have hc2 : cf 19 2 0 = 19 := by decide
  have hc3 : cf 19 3 0 = 0 := by decide
  have hc4 : cf 19 4 0 = 703 := by decide
  have hc5 : cf 19 5 0 = 0 := by decide
  have hc6 : cf 19 6 0 = 32167 := by decide
  have hF : ∀ l : ℝ, Fv 19 6 l = -5832 + 972 * l + 1944 * l ^ 2 - 72 * l ^ 3 - 90 * l ^ 4 +
      l ^ 5 + l ^ 6 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6]
    push_cast; ring
  have h := upper_of_data (d := 19) (k := 6) (by norm_num) (by norm_num) (by norm_num) hf6
    (fun l => 4332 + 1938 * l - 114 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
      push_cast; ring)
    (fun j => ([-63 / 8, -61 / 8, -43 / 8, -17 / 8, 15 / 8, 43 / 8, 61 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_19_9 : DegreeDiameter.UpperBound 19 9 221695677468 := by
  have hf0 : fco 19 9 0 = 104976 := by decide
  have hf1 : fco 19 9 1 = 524880 := by decide
  have hf2 : fco 19 9 2 = -58320 := by decide
  have hf3 : fco 19 9 3 = -116640 := by decide
  have hf4 : fco 19 9 4 = 4860 := by decide
  have hf5 : fco 19 9 5 = 6804 := by decide
  have hf6 : fco 19 9 6 = -126 := by decide
  have hf7 : fco 19 9 7 = -144 := by decide
  have hf8 : fco 19 9 8 = 1 := by decide
  have hf9 : fco 19 9 9 = 1 := by decide
  have hc0 : cf 19 0 0 = 1 := by decide
  have hc1 : cf 19 1 0 = 0 := by decide
  have hc2 : cf 19 2 0 = 19 := by decide
  have hc3 : cf 19 3 0 = 0 := by decide
  have hc4 : cf 19 4 0 = 703 := by decide
  have hc5 : cf 19 5 0 = 0 := by decide
  have hc6 : cf 19 6 0 = 32167 := by decide
  have hc7 : cf 19 7 0 = 0 := by decide
  have hc8 : cf 19 8 0 = 1639567 := by decide
  have hc9 : cf 19 9 0 = 0 := by decide
  have hF : ∀ l : ℝ, Fv 19 9 l = 104976 + 524880 * l - 58320 * l ^ 2 - 116640 * l ^ 3 +
      4860 * l ^ 4 + 6804 * l ^ 5 - 126 * l ^ 6 - 144 * l ^ 7 + l ^ 8 + l ^ 9 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
    push_cast; ring
  have h := upper_of_data (d := 19) (k := 9) (by norm_num) (by norm_num) (by norm_num) hf9
    (fun l => 6498 + 2907 * l - 171 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hf9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
      push_cast; ring)
    (fun j => ([-65 / 8, -57 / 8, -43 / 8, -41 / 8, -21 / 8, -1 / 8, 21 / 8, 39 / 8, 55 / 8,
        65 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    2 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

theorem upper_19_10 : DegreeDiameter.UpperBound 19 10 3990522194460 := by
  have hf0 : fco 19 10 0 = -1889568 := by decide
  have hf1 : fco 19 10 1 = 524880 := by decide
  have hf2 : fco 19 10 2 = 1574640 := by decide
  have hf3 : fco 19 10 3 = -116640 := by decide
  have hf4 : fco 19 10 4 = -204120 := by decide
  have hf5 : fco 19 10 5 = 6804 := by decide
  have hf6 : fco 19 10 6 = 9072 := by decide
  have hf7 : fco 19 10 7 = -144 := by decide
  have hf8 : fco 19 10 8 = -162 := by decide
  have hf9 : fco 19 10 9 = 1 := by decide
  have hf10 : fco 19 10 10 = 1 := by decide
  have hc0 : cf 19 0 0 = 1 := by decide
  have hc1 : cf 19 1 0 = 0 := by decide
  have hc2 : cf 19 2 0 = 19 := by decide
  have hc3 : cf 19 3 0 = 0 := by decide
  have hc4 : cf 19 4 0 = 703 := by decide
  have hc5 : cf 19 5 0 = 0 := by decide
  have hc6 : cf 19 6 0 = 32167 := by decide
  have hc7 : cf 19 7 0 = 0 := by decide
  have hc8 : cf 19 8 0 = 1639567 := by decide
  have hc9 : cf 19 9 0 = 0 := by decide
  have hc10 : cf 19 10 0 = 89258599 := by decide
  have hF : ∀ l : ℝ, Fv 19 10 l = -1889568 + 524880 * l + 1574640 * l ^ 2 - 116640 * l ^ 3 -
      204120 * l ^ 4 + 6804 * l ^ 5 + 9072 * l ^ 6 - 144 * l ^ 7 - 162 * l ^ 8 + l ^ 9 +
      l ^ 10 := by
    intro l
    simp only [Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
        hf9, hf10]
    push_cast; ring
  have h := upper_of_data (d := 19) (k := 10) (by norm_num) (by norm_num) (by norm_num) hf10
    (fun l => 7220 + 3230 * l - 190 * l ^ 2)
    (by
      intro l
      simp only [Phi, Nq, Fd, Fv, sum_range_succ, sum_range_zero, hf0, hf1, hf2, hf3, hf4, hf5,
          hf6, hf7, hf8, hf9, hf10, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
      push_cast; ring)
    (fun j => ([-67 / 8, -65 / 8, -57 / 8, -45 / 8, -29 / 8, -11 / 8, 9 / 8, 29 / 8, 45 / 8,
        57 / 8, 67 / 8] : List ℝ).getD j 0)
    (by intro j hj; interval_cases j <;> norm_num)
    (by intro j hj; interval_cases j <;> norm_num [hF])
    0 (by norm_num) (-9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [sum_range_succ] using h

end LeapsInBounds.Proofs.DegreeDiameterDamerell
