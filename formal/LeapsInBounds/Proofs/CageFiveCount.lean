module

public import LeapsInBounds.Proofs.CageWindowBase
public import LeapsInBounds.Proofs.RegularWindowPoly
import Mathlib.Tactic

/-!
# Girth 5: counting the positive eigenvalues of `2A + 1`

`G` is `d`-regular of girth 5 on `n = d² + 1 + e` vertices and `B = farMat G 2` the 0/1 matrix of the
pairs at distance more than 2, so that `A² + A - (d-1) = J - B`. On the vectors with sum zero an
eigenvalue `x` of `A` and the eigenvalue `u = d - 1 - x - x²` of `B` satisfy `|u| ≤ e`, so `x` lies in
one of two short windows, left or right of `-1/2`. Let `p` be the number of the `n - 1` eigenvalues in
the right window.

* The sums of `u^j` and `x u^j`, `j ≤ 3`, over these eigenvalues are `tr B^j - e^j` and
  `tr (A B^j) - d e^j` (`moments`). Here `tr B = tr A = tr (A B) = 0` and `tr B² = e n`.
* `τ = tr (A B²)`, `θ = tr B³`, `ψ = tr (A B³)` are not negative, `τ + θ ≤ (e² - e) n` (`tau_theta`),
  and `τ ≤ 6 n` for `e = 4` (`CageFiveTree`).
* A combination `P` of the `u^j` and `x u^j` that is at most `w` on the right window and at most `0`
  on the left one gives `∑ P ≤ w p`, and the left side is bounded below by the traces (`cert_bound`).
  Two certificates, `w = 1` and `w = -1`, leave no integer for `p` (`no_excess_of_certs`).

That `p` is an integer is what excludes these orders; the parity of the difference of the numbers of
positive and negative eigenvalues of `2A + 1` is the same condition.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageFiveCount

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectTwo
  LeapsInBounds.Proofs.RegularDefectOne LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d e : ℕ}

local notation "Am" => SimpleGraph.adjMatrix ℝ
local notation "Bm" => farMat

/-! ### The matrix equation, entry by entry -/

theorem gpoly_two (x : ℝ) : (Gpoly d 2).eval x = 1 + x + (x * x - d) := by
  simp [Gpoly, sum_range_succ, wp]

theorem matrix_eq (h : Excess G d 2 e) :
    1 + G.adjMatrix ℝ + (G.adjMatrix ℝ * G.adjMatrix ℝ - (d : ℝ) • (1 : Matrix V V ℝ)) =
      ones ℝ - farMat G 2 := by
  have := aeval_Gpoly_cage h
  simp only [Gpoly, sum_range_succ, sum_range_zero, wp, map_add, map_sub, map_mul, map_one, aeval_X,
    aeval_C, zero_add, ite_true, mul_one, Algebra.algebraMap_eq_smul_one] at this
  exact this

theorem entry (h : Excess G d 2 e) {x y : V} (hxy : x ≠ y) :
    ∑ z, G.adjMatrix ℝ x z * G.adjMatrix ℝ z y + G.adjMatrix ℝ x y + farMat G 2 x y = 1 := by
  have := congrFun (congrFun (matrix_eq h) x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero,
    Matrix.mul_apply, ones, Matrix.of_apply] at this
  linear_combination this

theorem adj_nonneg (x y : V) : 0 ≤ G.adjMatrix ℝ x y := by
  rw [adjMatrix_apply]; split_ifs <;> norm_num

theorem adj_one {x y : V} (h : G.Adj x y) : G.adjMatrix ℝ x y = 1 := by
  rw [adjMatrix_apply, ite_eq_left h]

/-- `A + B ≤ 1` entrywise. -/
theorem add_le_one (h : Excess G d 2 e) (x y : V) : G.adjMatrix ℝ x y + farMat G 2 x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [farMat, far_self]
  · have := entry h hxy
    have p : 0 ≤ ∑ z, G.adjMatrix ℝ x z * G.adjMatrix ℝ z y :=
      sum_nonneg fun z _ => mul_nonneg (adj_nonneg x z) (adj_nonneg z y)
    linarith

theorem no_triangle (h : Excess G d 2 e) {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (ac : G.Adj a c) : False := by
  have := entry h ac.ne
  have p : G.adjMatrix ℝ a b * G.adjMatrix ℝ b c ≤ ∑ z, G.adjMatrix ℝ a z * G.adjMatrix ℝ z c :=
    single_le_sum (f := fun z => G.adjMatrix ℝ a z * G.adjMatrix ℝ z c)
      (fun z _ => mul_nonneg (adj_nonneg a z) (adj_nonneg z c)) (mem_univ b)
  rw [adj_one ab, adj_one bc] at p
  rw [adj_one ac] at this
  have := farMat_nonneg (G := G) (D := 2) a c
  linarith

theorem no_square (h : Excess G d 2 e) {a b c f : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cf : G.Adj c f) (fa : G.Adj f a) (ac : a ≠ c) (bf : b ≠ f) : False := by
  have := entry h ac
  have p : ∑ z ∈ {b, f}, G.adjMatrix ℝ a z * G.adjMatrix ℝ z c ≤
      ∑ z, G.adjMatrix ℝ a z * G.adjMatrix ℝ z c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun z _ _ => mul_nonneg (adj_nonneg a z) (adj_nonneg z c)
  rw [sum_pair bf, adj_one ab, adj_one bc, adj_one fa.symm, adj_one cf.symm] at p
  have q := farMat_nonneg (G := G) (D := 2) a c
  have r := adj_nonneg (G := G) a c
  linarith

/-! ### The traces -/

variable (G) in
noncomputable def tau : ℝ := (G.adjMatrix ℝ * (farMat G 2 * farMat G 2)).trace

variable (G) in
noncomputable def theta : ℝ := (farMat G 2 * (farMat G 2 * farMat G 2)).trace

variable (G) in
noncomputable def psi : ℝ := (G.adjMatrix ℝ * (farMat G 2 * (farMat G 2 * farMat G 2))).trace

theorem bb_nonneg (x y : V) : 0 ≤ (farMat G 2 * farMat G 2) x y := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg (farMat_nonneg x z) (farMat_nonneg z y)

theorem tau_nonneg : 0 ≤ tau G := tr_mul_nonneg adj_nonneg bb_nonneg

theorem theta_nonneg : 0 ≤ theta G := tr_mul_nonneg farMat_nonneg bb_nonneg

theorem psi_nonneg : 0 ≤ psi G := by
  refine tr_mul_nonneg adj_nonneg fun x y => ?_
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ => mul_nonneg (farMat_nonneg x z) (bb_nonneg z y)

theorem trace_far : (farMat G 2).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, farMat, far_self]

theorem trace_adj_far : (G.adjMatrix ℝ * farMat G 2).trace = 0 := by
  have := s1_zero (G := G) (D := 2) (i := 1) (by norm_num)
  have w : walkMat G ℝ 1 = G.adjMatrix ℝ := by
    ext x y
    simp [walkMat, walkNum_one, adjMatrix_apply]
  rwa [s1, w] at this

theorem trace_far_sq (h : Excess G d 2 e) :
    (farMat G 2 * farMat G 2).trace = e * Fintype.card V := by
  rw [tr_mul_eq]
  have : ∀ x, ∑ y, farMat G 2 x y * farMat G 2 y x = e := fun x => by
    rw [← farMat_row h x]
    exact sum_congr rfl fun y _ => by rw [farMat_symm y x, farMat_sq]
  simp only [this, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem tau_theta (h : Excess G d 2 e) :
    tau G + theta G ≤ ((e : ℝ) ^ 2 - e) * Fintype.card V := by
  have split : tau G + theta G = ((G.adjMatrix ℝ + farMat G 2) * Tc G 2 e).trace := by
    have a : (G.adjMatrix ℝ).trace = 0 := G.trace_adjMatrix ℝ
    rw [tau, theta, ← trace_add, ← Matrix.add_mul, Tc, Matrix.mul_sub, trace_sub, Matrix.mul_smul,
      trace_smul, Matrix.mul_one, trace_add, a, trace_far]
    simp
  rw [split, tr_mul_eq]
  have r : ∀ x, ∑ y, (G.adjMatrix ℝ + farMat G 2) x y * Tc G 2 e y x ≤ (e : ℝ) ^ 2 - e := fun x => by
    rw [← Tc_row h x]
    refine sum_le_sum fun y _ => ?_
    rw [Tc_symm x y]
    exact mul_le_of_le_one_left (Tc_nonneg h x y) (add_le_one h x y)
  refine (sum_le_sum fun x _ => r x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### The spectrum -/

theorem spectrum (h : Excess G d 2 e) : ∃ (l : V → ℝ) (i0 : V),
    (∀ k, k ≠ i0 → |(Gpoly d 2).eval (l k)| ≤ e) ∧ ∀ (p : ℝ[X]) (j : ℕ),
      ∑ k ∈ univ.erase i0, p.eval (l k) * (Gpoly d 2).eval (l k) ^ j =
        (aeval (G.adjMatrix ℝ) p * (ones ℝ - farMat G 2) ^ j).trace -
          p.eval (d : ℝ) * (Fintype.card V - e) ^ j := by
  have hA : (G.adjMatrix ℝ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix
  set l := hA.eigenvalues with hl
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have : Nonempty V := h.conn.nonempty
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos (α := V)
  -- `G(d) = n - e`
  have gd : (Gpoly d 2).eval (d : ℝ) = n - e := by
    obtain ⟨x⟩ := this
    have e1 := congrFun (congrFun (aeval_mul_ones h.regular (Gpoly d 2)) x) x
    rw [aeval_Gpoly_cage h] at e1
    have e2 : (((ones ℝ : Matrix V V ℝ) - farMat G 2) * (ones ℝ : Matrix V V ℝ)) x x =
        n - e := by
      rw [Matrix.mul_apply]
      simp only [Matrix.sub_apply, ones, Matrix.of_apply, mul_one, sum_sub_distrib, farMat_row h,
        sum_const, card_univ, nsmul_eq_mul, hn]
    rw [e2] at e1
    simpa [ones] using e1.symm
  -- there is an eigenvalue `d`
  obtain ⟨i0, hi0⟩ : ∃ i0, l i0 = d := by
    by_contra hc
    push Not at hc
    set one : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => (1 : ℝ)) with hone
    have perp : ∀ k, inner ℝ (hA.eigenvectorBasis k) one = 0 := by
      intro k
      have := sum_eq_zero_of_eigen h.regular (hA.mulVec_eigenvectorBasis k) (hc k)
      simpa [PiLp.inner_apply, hone] using this
    have h1 := hA.eigenvectorBasis.sum_inner_mul_inner one one
    rw [sum_eq_zero fun k _ => by rw [perp k, mul_zero]] at h1
    have h2 : inner ℝ one one = n := by
      simp [hone, hn, EuclideanSpace.norm_sq_eq]
    linarith
  -- and only one
  have uniq : ∀ k, k ≠ i0 → l k ≠ d := by
    intro k hk c
    have con : ∀ j, l j = d → ∀ x y, hA.eigenvectorBasis j x = hA.eigenvectorBasis j y := by
      intro j hj x y
      have eig := hA.mulVec_eigenvectorBasis j
      rw [← hl, hj] at eig
      exact const_of_eigen h.conn h.regular eig x y
    obtain ⟨x⟩ := this
    have orth : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis i0) = 0 :=
      hA.eigenvectorBasis.orthonormal.inner_eq_zero hk
    have e1 : inner ℝ (hA.eigenvectorBasis k) (hA.eigenvectorBasis i0) =
        n * (hA.eigenvectorBasis k x * hA.eigenvectorBasis i0 x) := by
      rw [PiLp.inner_apply, sum_congr rfl (g := fun _ =>
        hA.eigenvectorBasis k x * hA.eigenvectorBasis i0 x) (fun y _ => by
          rw [con k c y x, con i0 hi0 y x]; simp [mul_comm])]
      rw [sum_const, card_univ, nsmul_eq_mul, hn]
    have zero : ∀ j, l j = d → hA.eigenvectorBasis j x = 0 → False := by
      intro j hj hz
      exact hA.eigenvectorBasis.orthonormal.ne_zero j (by ext y; simpa [con j hj y x] using hz)
    rw [e1] at orth
    rcases mul_eq_zero.mp ((mul_eq_zero.mp orth).resolve_left hn0.ne') with hz | hz
    · exact zero k c hz
    · exact zero i0 hi0 hz
  refine ⟨l, i0, fun k hk => abs_Gpoly_le_cage h hA k (uniq k hk), fun p j => ?_⟩
  have E := trace_aeval_eigenvalues hA (p * Gpoly d 2 ^ j)
  simp only [eval_mul, eval_pow] at E
  rw [sum_erase_eq_sub (mem_univ i0), ← E, hi0, gd, map_mul, map_pow, aeval_Gpoly_cage h]

/-- The sums over the eigenvalues other than `d`. -/
def Moments (G : SimpleGraph V) [DecidableRel G.Adj] (d e : ℕ) (l : V → ℝ) (i0 : V) : Prop :=
  (∀ k, k ≠ i0 → |(d : ℝ) - 1 - l k - l k ^ 2| ≤ (e : ℝ)) ∧ ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℝ,
    ∑ k ∈ univ.erase i0, (a0 + a1 * (d - 1 - l k - l k ^ 2) + a2 * (d - 1 - l k - l k ^ 2) ^ 2 +
        a3 * (d - 1 - l k - l k ^ 2) ^ 3 + l k * (b0 + b1 * (d - 1 - l k - l k ^ 2) +
        b2 * (d - 1 - l k - l k ^ 2) ^ 2 + b3 * (d - 1 - l k - l k ^ 2) ^ 3)) =
      a0 * (Fintype.card V - 1) - a1 * e + a2 * (e * Fintype.card V - e ^ 2) +
        a3 * (theta G - e ^ 3) - b0 * d - b1 * (d * e) + b2 * (tau G - d * e ^ 2) +
        b3 * (psi G - d * e ^ 3)

theorem moments (h : Excess G d 2 e) : ∃ l i0, Moments G d e l i0 := by
  obtain ⟨l, i0, hb, S⟩ := spectrum h
  refine ⟨l, i0, fun k hk => ?_, ?_⟩
  · have := hb k hk
    rw [gpoly_two, ← abs_neg] at this
    rwa [show (d : ℝ) - 1 - l k - l k ^ 2 = -(1 + l k + (l k * l k - d)) by ring]
  obtain ⟨jj, bj, jb⟩ := products_cage h
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set J : Matrix V V ℝ := ones ℝ with hJ
  set B := farMat G 2 with hB
  set A := G.adjMatrix ℝ with hA
  have aj : A * J = (d : ℝ) • J := by
    have := aeval_mul_ones h.regular (X : ℝ[X])
    rwa [aeval_X, eval_X] at this
  have tj : J.trace = n := tr_J
  have ta : A.trace = 0 := G.trace_adjMatrix ℝ
  have tb : B.trace = 0 := trace_far
  have tab : (A * B).trace = 0 := trace_adj_far
  have tbb : (B * B).trace = e * n := trace_far_sq h
  have p2 : (J - B) ^ 2 = (n - 2 * e) • J + B * B := by
    rw [pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, jj, jb, bj]
    module
  have p3 : (J - B) ^ 3 = (n ^ 2 - 3 * n * e + 3 * e ^ 2) • J - B * (B * B) := by
    have jbb : J * (B * B) = ((e : ℝ) ^ 2) • J := by
      rw [← Matrix.mul_assoc, jb, Matrix.smul_mul, jb, smul_smul, pow_two]
    rw [pow_succ', p2, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      jj, bj, jbb]
    module
  have s0 := S 1 0
  have s1 := S 1 1
  have s2 := S 1 2
  have s3 := S 1 3
  have x0 := S X 0
  have x1 := S X 1
  have x2 := S X 2
  have x3 := S X 3
  simp only [map_one, aeval_X, eval_one, eval_X, one_mul, pow_zero, _root_.mul_one, pow_one] at s0 s1 s2 s3 x0 x1 x2 x3
  rw [trace_one] at s0
  rw [trace_sub, tj, tb] at s1
  rw [p2, trace_add, trace_smul, tj, tbb, smul_eq_mul] at s2
  rw [p3, trace_sub, trace_smul, tj, smul_eq_mul] at s3
  rw [ta] at x0
  rw [Matrix.mul_sub, aj, trace_sub, trace_smul, tj, tab, smul_eq_mul] at x1
  rw [p2, Matrix.mul_add, Matrix.mul_smul, aj, trace_add, trace_smul, trace_smul, tj, smul_eq_mul,
    smul_eq_mul] at x2
  rw [p3, Matrix.mul_sub, Matrix.mul_smul, aj, trace_sub, trace_smul, trace_smul, tj, smul_eq_mul,
    smul_eq_mul] at x3
  have th : theta G = (B * (B * B)).trace := rfl
  have ta' : tau G = (A * (B * B)).trace := rfl
  have ps : psi G = (A * (B * (B * B))).trace := rfl
  rw [← th] at s3
  rw [← ta'] at x2
  rw [← ps] at x3
  intro a0 a1 a2 a3 b0 b1 b2 b3
  have expand : ∀ k, (a0 + a1 * (d - 1 - l k - l k ^ 2) + a2 * (d - 1 - l k - l k ^ 2) ^ 2 +
        a3 * (d - 1 - l k - l k ^ 2) ^ 3 + l k * (b0 + b1 * (d - 1 - l k - l k ^ 2) +
        b2 * (d - 1 - l k - l k ^ 2) ^ 2 + b3 * (d - 1 - l k - l k ^ 2) ^ 3)) =
      a0 * 1 - a1 * (Gpoly d 2).eval (l k) + a2 * (Gpoly d 2).eval (l k) ^ 2 -
        a3 * (Gpoly d 2).eval (l k) ^ 3 + b0 * l k - b1 * (l k * (Gpoly d 2).eval (l k)) +
        b2 * (l k * (Gpoly d 2).eval (l k) ^ 2) - b3 * (l k * (Gpoly d 2).eval (l k) ^ 3) := by
    intro k
    rw [gpoly_two]
    ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [s0, s1, s2, s3, x0, x1, x2, x3]
  ring

/-! ### Certificates -/

def horner (U : List ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: q => padd [c] (pmul U (horner U q))

theorem peval_horner (U : List ℤ) (x : ℝ) : ∀ q, peval (horner U q) x = peval q (peval U x)
  | [] => rfl
  | c :: q => by
    rw [horner, peval_padd, peval_pmul, peval_horner U x q]
    simp [peval]

/-- A certificate: `P = ∑ a_j u^j + x ∑ b_j u^j` with `u = d - 1 - x - x²`, scaled by `W`, and the
multipliers `m` of `τ + θ ≤ (e² - e) n` and `t` of `τ ≤ T n`. -/
structure Ct where
  W : ℤ
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  b0 : ℤ
  b1 : ℤ
  b2 : ℤ
  b3 : ℤ
  m : ℤ
  t : ℤ

def Ct.poly (c : Ct) (d : ℕ) : List ℤ :=
  padd (horner [(d : ℤ) - 1, -1, -1] [c.a0, c.a1, c.a2, c.a3])
    (0 :: horner [(d : ℤ) - 1, -1, -1] [c.b0, c.b1, c.b2, c.b3])

/-- `P ≤ w W` on the right window `[lo/DW, hi/DW]`, `P ≤ 0` on its mirror image, and the signs. -/
def Ct.ok (c : Ct) (d : ℕ) (DW lo hi w : ℤ) : Bool :=
  decide (0 < c.W) && (decide (0 ≤ c.b3) && (decide (0 ≤ c.m) && (decide (0 ≤ c.t) &&
    (decide (0 ≤ c.a3 + c.m) && (decide (0 ≤ c.b2 + c.m + c.t) &&
      (checkOn DW lo hi (padd [w * c.W] (pscale (-1) (c.poly d))) &&
        checkOn DW (-DW - hi) (-DW - lo) (pscale (-1) (c.poly d))))))))

/-- The lower bound for `∑ P`; `n = d² + 1 + e`. -/
def Ct.low (c : Ct) (d e T : ℕ) : ℤ :=
  c.a0 * (d ^ 2 + e) - c.a1 * e + c.a2 * (e * (d ^ 2 + 1 + e) - e ^ 2) - c.a3 * e ^ 3 -
    d * (c.b0 + c.b1 * e + c.b2 * e ^ 2 + c.b3 * e ^ 3) -
    (c.m * (e ^ 2 - e) + c.t * T) * (d ^ 2 + 1 + e)

def winOk (d e : ℕ) (DW lo hi : ℤ) : Bool :=
  decide (0 < DW) && (decide (lo < hi) && (decide (-DW < 2 * lo) &&
    (decide (lo ^ 2 + lo * DW - (d - 1) * DW ^ 2 ≤ -e * DW ^ 2) &&
      decide (e * DW ^ 2 ≤ hi ^ 2 + hi * DW - (d - 1) * DW ^ 2))))

theorem windows {DW lo hi : ℤ} (hw : winOk d e DW lo hi = true) {x : ℝ}
    (hx : |(d : ℝ) - 1 - x - x ^ 2| ≤ (e : ℝ)) (pos : -(1 / 2) ≤ x) :
    (lo : ℝ) / DW ≤ x ∧ x ≤ (hi : ℝ) / DW := by
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨h0, h1, h2, h3, h4⟩ := hw
  have h0' : (0 : ℝ) < DW := by exact_mod_cast h0
  have h2' : -(DW : ℝ) < 2 * lo := by exact_mod_cast h2
  have h1' : (lo : ℝ) < hi := by exact_mod_cast h1
  have h3' : (lo : ℝ) ^ 2 + lo * DW - (d - 1) * DW ^ 2 ≤ -e * DW ^ 2 := by exact_mod_cast h3
  have h4' : (e : ℝ) * DW ^ 2 ≤ hi ^ 2 + hi * DW - (d - 1) * DW ^ 2 := by exact_mod_cast h4
  obtain ⟨u1, u2⟩ := abs_le.mp hx
  have k1 : -(e : ℝ) * DW ^ 2 ≤ (d - 1 - x - x ^ 2) * DW ^ 2 :=
    mul_le_mul_of_nonneg_right u1 (by positivity)
  have k2 : (d - 1 - x - x ^ 2) * DW ^ 2 ≤ (e : ℝ) * DW ^ 2 :=
    mul_le_mul_of_nonneg_right u2 (by positivity)
  have p' : -(DW : ℝ) ≤ 2 * (x * DW) := by nlinarith
  constructor
  · rw [div_le_iff₀ h0']
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < x * DW + lo + DW by linarith)]
  · rw [le_div_iff₀ h0']
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < x * DW + hi + DW by linarith)]

theorem cert_bound (h : Excess G d 2 e) {l : V → ℝ} {i0 : V} (M : Moments G d e l i0) {T : ℕ}
    (hT : tau G ≤ T * Fintype.card V) {DW lo hi : ℤ} (hw : winOk d e DW lo hi = true) (c : Ct) (w : ℤ)
    (hc : c.ok d DW lo hi w = true) :
    (c.low d e T : ℝ) ≤ w * c.W * #((univ.erase i0).filter fun k => -(1 / 2) ≤ l k) := by
  obtain ⟨bd, S⟩ := M
  simp only [Ct.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hW, hb3, hm, ht, ha3, hb2, cR, cL⟩ := hc
  have val : ∀ x : ℝ, peval (c.poly d) x = c.a0 + c.a1 * (d - 1 - x - x ^ 2) +
      c.a2 * (d - 1 - x - x ^ 2) ^ 2 + c.a3 * (d - 1 - x - x ^ 2) ^ 3 + x * (c.b0 +
      c.b1 * (d - 1 - x - x ^ 2) + c.b2 * (d - 1 - x - x ^ 2) ^ 2 +
      c.b3 * (d - 1 - x - x ^ 2) ^ 3) := fun x => by
    simp only [Ct.poly, peval_padd, peval_horner, peval]
    push_cast
    ring
  have hw' := hw
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq] at hw'
  obtain ⟨h0, h1, -, -, -⟩ := hw'
  have h0' : (DW : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have each : ∀ k ∈ univ.erase i0,
      peval (c.poly d) (l k) ≤ if -(1 / 2) ≤ l k then (w * c.W : ℝ) else 0 := by
    intro k hk
    have b := bd k (ne_of_mem_erase hk)
    split_ifs with pos
    · obtain ⟨r1, r2⟩ := windows hw b pos
      have := checkOn_sound h0 h1 cR (l k) r1 r2
      rw [peval_padd, peval_pscale] at this
      simp only [peval] at this
      push_cast at this
      linarith
    · push Not at pos
      have b' : |(d : ℝ) - 1 - (-1 - l k) - (-1 - l k) ^ 2| ≤ (e : ℝ) := by
        rwa [show (d : ℝ) - 1 - (-1 - l k) - (-1 - l k) ^ 2 = d - 1 - l k - l k ^ 2 by ring]
      obtain ⟨r1, r2⟩ := windows hw b' (by linarith)
      have := checkOn_sound (a := -DW - hi) (b := -DW - lo) h0 (by omega) cL (l k)
        (by push_cast; rw [sub_div, neg_div, div_self h0']; linarith)
        (by push_cast; rw [sub_div, neg_div, div_self h0']; linarith)
      rw [peval_pscale] at this
      push_cast at this
      linarith
  have total := sum_le_sum each
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_congr rfl fun k _ => val (l k), S] at total
  have n : (Fintype.card V : ℝ) = d ^ 2 + 1 + e := by
    have := h.card
    have m2 : moore d 2 = d ^ 2 + 1 := by
      unfold moore
      rw [sum_range_succ, sum_range_one, pow_zero, pow_one]
      rcases d with _ | d
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    rw [m2] at this
    exact_mod_cast this
  have tt := tau_theta h
  have i1 : (0 : ℝ) ≤ c.b3 * psi G := mul_nonneg (by exact_mod_cast hb3) psi_nonneg
  have i2 : (0 : ℝ) ≤ (c.a3 + c.m) * theta G := mul_nonneg (by exact_mod_cast ha3) theta_nonneg
  have i3 : (0 : ℝ) ≤ (c.b2 + c.m + c.t) * tau G := mul_nonneg (by exact_mod_cast hb2) tau_nonneg
  have i4 : (c.m : ℝ) * (tau G + theta G) ≤ c.m * (((e : ℝ) ^ 2 - e) * Fintype.card V) :=
    mul_le_mul_of_nonneg_left tt (by exact_mod_cast hm)
  have i5 : (c.t : ℝ) * tau G ≤ c.t * (T * Fintype.card V) :=
    mul_le_mul_of_nonneg_left hT (by exact_mod_cast ht)
  rw [n] at total i4 i5
  rw [Ct.low]
  push_cast
  linarith

/-- Everything the kernel evaluates: windows, two certificates, and no integer between them. -/
def allOk (d e T : ℕ) (DW lo hi : ℤ) (c₁ c₂ : Ct) (q : ℤ) : Bool :=
  winOk d e DW lo hi && (c₁.ok d DW lo hi 1 && (c₂.ok d DW lo hi (-1) &&
    (decide (c₁.W * q < c₁.low d e T) && decide (-c₂.low d e T < c₂.W * (q + 1)))))

theorem no_excess_of_certs (h : Excess G d 2 e) (T : ℕ) (hT : tau G ≤ T * Fintype.card V)
    {DW lo hi : ℤ} {c₁ c₂ : Ct} {q : ℤ} (hc : allOk d e T DW lo hi c₁ c₂ q = true) : False := by
  simp only [allOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hw, h1, h2, l1, l2⟩ := hc
  obtain ⟨l, i0, M⟩ := moments h
  have b1 := cert_bound h M hT hw c₁ 1 h1
  have b2 := cert_bound h M hT hw c₂ (-1) h2
  set p := #((univ.erase i0).filter fun k => -(1 / 2) ≤ l k)
  have b1' : c₁.low d e T ≤ 1 * c₁.W * (p : ℤ) := by exact_mod_cast b1
  have b2' : c₂.low d e T ≤ -1 * c₂.W * (p : ℤ) := by exact_mod_cast b2
  have w1 : 0 < c₁.W := by
    simp only [Ct.ok, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
  have w2 : 0 < c₂.W := by
    simp only [Ct.ok, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1
  have r1 : q < p := lt_of_mul_lt_mul_left (show c₁.W * q < c₁.W * p by linarith) w1.le
  have r2 : (p : ℤ) < q + 1 := lt_of_mul_lt_mul_left (show c₂.W * p < c₂.W * (q + 1) by linarith) w2.le
  omega

/-- The bound `τ ≤ (e² - e) n`, for `e ≠ 4`. -/
theorem tau_any (h : Excess G d 2 e) : tau G ≤ (e ^ 2 - e : ℕ) * Fintype.card V := by
  have := tau_theta h
  have t := theta_nonneg (G := G)
  have : ((e ^ 2 - e : ℕ) : ℝ) = (e : ℝ) ^ 2 - e := by
    rw [Nat.cast_sub (Nat.le_self_pow two_ne_zero e)]; push_cast; ring
  rw [this]
  linarith

/-! ### From orders to lower bounds -/

/-- One more order: if `d² + 1 + e` is excluded, the bound goes up by one. -/
theorem next (d e N : ℕ) (hN : N = d ^ 2 + 1 + e) (he : e ≤ d ^ 2) (prior : Cage.LowerBound d 5 N)
    (no : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], Excess G d 2 e → False) :
    Cage.LowerBound d 5 (N + 1) := by
  intro m hm G hG
  classical
  by_cases s : m < N
  · exact prior m s G hG
  obtain rfl : m = N := by omega
  have hreg : G.IsRegularOfDegree d := fun v => by
    rw [← hG.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hg : ((2 * 2 : ℕ) : ℕ∞) < G.egirth := by
    rw [hG.2]; norm_num
  have m2 : moore d 2 = d ^ 2 + 1 := by
    unfold moore
    rw [sum_range_succ, sum_range_one, pow_zero, pow_one]
    rcases d with _ | d
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  refine no G ⟨?_, hreg, hg, by rw [Fintype.card_fin, m2]; omega⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun x y => ?_⟩
  by_contra hxy
  have disj : Disjoint (ends G x 2) (ends G y 2) := by
    rw [Finset.disjoint_left]
    exact fun z hx hy =>
      hxy ((reachable_of_mem_ends hg hx).symm.trans (reachable_of_mem_ends hg hy))
  have := card_le_univ (ends G x 2 ∪ ends G y 2)
  rw [card_union_of_disjoint disj, card_ends hreg hg, card_ends hreg hg, Fintype.card_fin, m2] at this
  omega

end LeapsInBounds.Proofs.CageFiveCount
