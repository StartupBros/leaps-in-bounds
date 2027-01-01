module

public import LeapsInBounds.Proofs.CageEvenDefs
public import LeapsInBounds.Proofs.RegularWindowBase
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Regular graphs of even girth, slightly above the Moore bound: matrices and the spectrum

`EvenExcess G d k eps sg`, `A` the adjacency matrix, `s` the vector of the signs, `F i = wp ℝ d i`
the walk polynomials, `H = Hp d k = F (k-1) + F (k-3) + …`. By the girth `H(A)` is a 0/1 matrix, and
it is `0` outside the pairs `x, y` with `s x * s y = (-1) ^ (k-1)`; so `B = P - H(A)`, where `P` is
the 0/1 matrix of these pairs, is a 0/1 matrix, with row sums `eps`.

`exists_spec`: the eigenvalues `l` of `A` are `d` and `-d` once each, all others have
`|H l| ≤ eps`; they are symmetric to `0`; `∑ F (2i) (l) = 0` for `0 < i < k`; and
`∑ F (2i) (l) H (l) ^ 2 = tr (F (2i) (A) B²) + 2 F (2i) (d) (H (d) ^ 2 - eps ^ 2)`, where the traces are
not negative and have sum at most `(eps² - eps) n`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageEven

open SimpleGraph Finset Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularDefectOne
  LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.CageWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k eps : ℕ} {sg : V → ℤ}

/-! ### The polynomials -/

/-- `H = F (k-1) + F (k-3) + …`. -/
noncomputable def Hp (d : ℕ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | k + 2 => wp ℝ d (k + 1) + Hp d k

lemma wp_neg (d : ℕ) (x : ℝ) : ∀ i, (wp ℝ d i).eval (-x) = (-1) ^ i * (wp ℝ d i).eval x
  | 0 => by simp [wp]
  | 1 => by simp [wp]
  | i + 2 => by
    simp only [wp, eval_sub, eval_mul, eval_X, eval_C, wp_neg d x (i + 1), wp_neg d x i]
    ring

lemma Hp_neg (d : ℕ) (x : ℝ) : ∀ k, (Hp d k).eval (-x) = -(-1) ^ k * (Hp d k).eval x
  | 0 => by simp [Hp]
  | 1 => by simp [Hp]
  | k + 2 => by
    simp only [Hp, eval_add, wp_neg, Hp_neg d x k]
    ring

lemma Fd_succ (hd : 1 ≤ d) : ∀ i, Fd d (i + 1) = d * ((d - 1 : ℕ) : ℝ) ^ i
  | 0 => by simp [Fd, wp]
  | 1 => by
    simp only [Fd, wp, eval_sub, eval_mul, eval_X, eval_C, Nat.cast_sub hd]
    simp; ring
  | i + 2 => by
    have h1 := Fd_succ hd (i + 1)
    have h0 := Fd_succ hd i
    unfold Fd at h1 h0 ⊢
    rw [wp, eval_sub, eval_mul, eval_mul, eval_X, eval_C, h1, h0, ite_eq_right (Nat.succ_ne_zero i),
      Nat.cast_sub hd]
    push_cast; ring

/-- `H (d) = 1 + (d-1) + … + (d-1)^(k-1)`. -/
lemma Hp_self (hd : 1 ≤ d) : ∀ k, (Hp d k).eval (d : ℝ) = ((∑ i ∈ range k, (d - 1) ^ i : ℕ) : ℝ)
  | 0 => by simp [Hp]
  | 1 => by simp [Hp]
  | k + 2 => by
    have h := Fd_succ hd k
    unfold Fd at h
    rw [Hp, eval_add, h, Hp_self hd k, sum_range_succ, sum_range_succ]
    push_cast [Nat.cast_sub hd]; ring

/-! ### `H(A)` counts walks -/

variable (G) in
/-- The entries of `H(A)`. -/
noncomputable def hnum : ℕ → V → V → ℕ
  | 0, _, _ => 0
  | 1, x, y => walkNum G 0 x y
  | k + 2, x, y => walkNum G (k + 1) x y + hnum k x y

lemma aeval_Hp (hreg : G.IsRegularOfDegree d) :
    ∀ k, aeval (G.adjMatrix ℝ) (Hp d k) = Matrix.of fun x y => (hnum G k x y : ℝ)
  | 0 => by ext x y; simp [Hp, hnum]
  | 1 => by
    have := aeval_wp hreg ℝ 0
    rw [wp] at this
    rw [Hp, this]; rfl
  | k + 2 => by
    rw [Hp, map_add, aeval_wp hreg, aeval_Hp hreg k]
    ext x y
    simp [walkMat, hnum]

lemma hnum_le (x y : V) : ∀ k, hnum G k x y ≤ ∑ i ∈ range k, walkNum G i x y
  | 0 => by simp [hnum]
  | 1 => by simp [hnum]
  | k + 2 => by
    have := hnum_le x y k
    rw [hnum, sum_range_succ, sum_range_succ]; omega

lemma hnum_comm (x y : V) : ∀ k, hnum G k x y = hnum G k y x
  | 0 => rfl
  | 1 => walkNum_comm 0 x y
  | k + 2 => by rw [hnum, hnum, walkNum_comm, hnum_comm x y k]

lemma sign_walk (h : ∀ x y, G.Adj x y → sg x = -sg y) {x : V} : ∀ {j : ℕ} {l : List V},
    l ∈ nbw G x j → sg (l.headD x) = (-1) ^ j * sg x
  | 0, l, hl => by rw [mem_nbw_zero.mp hl]; simp
  | j + 1, l, hl => by
    obtain ⟨u, l', rfl, hl', hadj, -⟩ := mem_nbw_succ.mp hl
    rw [List.headD_cons, ← neg_neg (sg u), ← h _ _ hadj, sign_walk h hl']
    ring

namespace EvenExcess

variable (h : EvenExcess G d k eps sg)
include h

lemma sg_sq (x : V) : sg x * sg x = 1 := by rcases h.sg_one x with e | e <;> simp [e]

lemma sign_walkNum {i : ℕ} {x y : V} (hw : walkNum G i x y ≠ 0) : sg x * sg y = (-1) ^ i := by
  obtain ⟨l, hl⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
  obtain ⟨hm, rfl⟩ := mem_filter.mp hl
  rw [sign_walk h.sg_adj hm, mul_left_comm, h.sg_sq, mul_one]

lemma sign_hnum {x y : V} : ∀ k, hnum G k x y ≠ 0 → sg x * sg y = -(-1) ^ k
  | 0, hw => absurd rfl hw
  | 1, hw => by rw [h.sign_walkNum hw]; norm_num
  | k + 2, hw => by
    rw [hnum] at hw
    by_cases h1 : walkNum G (k + 1) x y = 0
    · rw [h1, zero_add] at hw
      rw [sign_hnum k hw]; ring
    · rw [h.sign_walkNum h1]; ring

lemma girth' : ((2 * (k - 1) : ℕ) : ℕ∞) < G.egirth :=
  lt_of_le_of_lt (by exact_mod_cast (by omega : 2 * (k - 1) ≤ 2 * k - 1)) h.girth

lemma sum_walkNum_le (x y : V) : ∑ i ∈ range k, walkNum G i x y ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have := mult_le_one h.girth' x y
    rwa [mult_eq_sum_walkNum, Nat.sub_add_cancel hk] at this

end EvenExcess

/-! ### Eigenvectors -/

section Eigen

variable {A : Matrix V V ℝ} {u v : V → ℝ} {c l : ℝ}

lemma orth_eigen (hA : Aᵀ = A) (hu : A *ᵥ u = c • u) (hv : A *ᵥ v = l • v) (hl : l ≠ c) :
    u ⬝ᵥ v = 0 := by
  have h1 : u ⬝ᵥ A *ᵥ v = A *ᵥ u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA]
  rw [hu, hv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp (show (l - c) * (u ⬝ᵥ v) = 0 by linarith)).resolve_left (sub_ne_zero.mpr hl)

/-- An eigenvector `u` with entries `±1` whose multiples are all eigenvectors for `c`: the
eigenvalue `c` is simple. -/
lemma one_eigen [Nonempty V] (hA : A.IsHermitian) (hu : ∀ x, u x * u x = 1)
    (eig : A *ᵥ u = c • u) (only : ∀ v, A *ᵥ v = c • v → ∃ t : ℝ, v = t • u) :
    #{j | hA.eigenvalues j = c} = 1 := by
  set b := hA.eigenvectorBasis with hb
  have I : ∀ x y : EuclideanSpace ℝ V, inner ℝ x y = ∑ z, x z * y z := fun x y => by
    simp [PiLp.inner_apply, mul_comm]
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos (α := V)
  have su : ∑ z, u z * u z = n := by simp [hu, hn]
  have val : ∀ j, inner ℝ (WithLp.toLp 2 u) (b j) * inner ℝ (b j) (WithLp.toLp 2 u) =
      if hA.eigenvalues j = c then n else 0 := by
    intro j
    have ej := hA.mulVec_eigenvectorBasis j
    rw [real_inner_comm, I]
    split_ifs with hj
    · rw [hj] at ej
      obtain ⟨t, ht⟩ := only _ ej
      have e1 : ∀ z, b j z = t * u z := fun z => congrFun ht z
      have e2 : inner ℝ (b j) (b j) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      rw [I] at e2
      simp only [e1] at e2 ⊢
      have e3 : ∑ z, t * u z * (t * u z) = t * t * n := by
        rw [← su, mul_sum]; exact sum_congr rfl fun z _ => by ring
      have e4 : ∑ z, t * u z * u z = t * n := by
        rw [← su, mul_sum]; exact sum_congr rfl fun z _ => by ring
      rw [e3] at e2
      rw [e4]
      linear_combination n * e2
    · have := orth_eigen (by simpa [Matrix.IsHermitian] using hA) eig ej hj
      rw [dotProduct_comm] at this
      have e5 : ∑ z, b j z * u z = 0 := this
      rw [e5, mul_zero]
  have key := b.sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 u)
  rw [sum_congr rfl fun j _ => val j, I, ← sum_filter, sum_const, nsmul_eq_mul] at key
  have : ((#{j | hA.eigenvalues j = c} : ℕ) : ℝ) = 1 := by
    apply mul_right_cancel₀ hn0.ne'
    rw [key, one_mul]; exact su
  exact_mod_cast this

/-- If the odd powers of `A` have trace `0`, the eigenvalues are symmetric to `0`. -/
lemma sum_symm (hA : A.IsHermitian) (tr : ∀ m, Odd m → (A ^ m).trace = 0) (f : ℝ → ℝ) :
    ∑ j, f (hA.eigenvalues j) = ∑ j, f (-hA.eigenvalues j) := by
  have poly : ∀ p : ℝ[X],
      ∑ j, p.eval (hA.eigenvalues j) = ∑ j, p.eval (-hA.eigenvalues j) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, sum_add_distrib, hp, hq]
    | monomial m a =>
      simp only [eval_monomial, ← mul_sum]
      rcases Nat.even_or_odd m with e | o
      · simp only [e.neg_pow]
      · have h1 := trace_aeval_eigenvalues hA (X ^ m)
        simp only [map_pow, aeval_X, eval_pow, eval_X, tr m o] at h1
        simp only [o.neg_pow, sum_neg_distrib, ← h1, neg_zero]
  set S : Finset ℝ := univ.image hA.eigenvalues ∪ univ.image fun j => -hA.eigenvalues j
  have val : ∀ x ∈ S, (Lagrange.interpolate S id f).eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have := poly (Lagrange.interpolate S id f)
  rwa [sum_congr rfl fun j _ => val _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))),
    sum_congr rfl fun j _ => val _ (mem_union_right _
      (mem_image_of_mem (fun j => -hA.eigenvalues j) (mem_univ j)))] at this

/-- An eigenvalue of a matrix with non-negative entries and row sums `r` is at most `r`. -/
lemma abs_le_of_row {r : ℝ} (h0 : ∀ x y, 0 ≤ A x y) (hr : ∀ x, ∑ y, A x y = r) (hv : v ≠ 0)
    (eig : A *ᵥ v = l • v) : |l| ≤ r := by
  obtain ⟨x, hx⟩ := eigenvalue_mem_ball (A := A) (μ := l)
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
      (by rw [mulVecLin_apply, eig]), hv⟩)
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  have h1 := add_sum_erase univ (fun y => A x y) (mem_univ x)
  simp only [Real.norm_eq_abs, abs_of_nonneg (h0 x _)] at hx
  have h2 := abs_sub_abs_le_abs_sub l (A x x)
  rw [abs_of_nonneg (h0 x x)] at h2
  rw [hr x] at h1
  linarith

lemma mul_vecs {M : Matrix V V ℝ} (h : M *ᵥ u = c • u) :
    M * vecMulVec u u = c • vecMulVec u u := by rw [mul_vecMulVec, h, smul_vecMulVec]

lemma vecs_mul {M : Matrix V V ℝ} (hM : Mᵀ = M) (h : M *ᵥ u = c • u) :
    vecMulVec u u * M = c • vecMulVec u u := by
  rw [vecMulVec_mul, ← mulVec_transpose, hM, h, vecMulVec_smul]

end Eigen

/-! ### The matrix `B` -/

variable (G) in
/-- `B = P - H(A)`. -/
noncomputable def Bm (k : ℕ) (sg : V → ℤ) : Matrix V V ℝ :=
  Matrix.of fun x y => (1 - (-1) ^ k * ((sg x * sg y : ℤ) : ℝ)) / 2 - hnum G k x y

namespace EvenExcess

variable (h : EvenExcess G d k eps sg)
include h

lemma Bm_cases (x y : V) : Bm G k sg x y = 0 ∨ Bm G k sg x y = 1 := by
  have e0 : hnum G k x y ≤ 1 := (hnum_le x y k).trans (h.sum_walkNum_le x y)
  have e1 : (sg x * sg y = 1 ∨ sg x * sg y = -1) := by
    rcases h.sg_one x with a | a <;> rcases h.sg_one y with b | b <;> simp [a, b]
  simp only [Bm, Matrix.of_apply]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp e0 with e | e
  · rcases e1 with a | a <;> rcases neg_one_pow_eq_or ℝ k with b | b <;> rw [e, a, b] <;> norm_num
  · have := h.sign_hnum (x := x) (y := y) k (by omega)
    rw [e, this]
    rcases neg_one_pow_eq_or ℝ k with b | b <;> push_cast <;> rw [b] <;> norm_num

lemma Bm_symm (x y : V) : Bm G k sg x y = Bm G k sg y x := by
  simp only [Bm, Matrix.of_apply, hnum_comm x y, mul_comm (sg x)]

lemma eig_one : G.adjMatrix ℝ *ᵥ (fun _ => 1) = (d : ℝ) • (fun _ => 1 : V → ℝ) := by
  ext x
  simp [adjMatrix_mulVec_apply, h.regular.degree_eq]

lemma eig_sg : G.adjMatrix ℝ *ᵥ (fun x => (sg x : ℝ)) = (-(d : ℝ)) • fun x => (sg x : ℝ) := by
  ext x
  rw [adjMatrix_mulVec_apply, sum_congr rfl (g := fun _ => -(sg x : ℝ)) fun y hy => by
    rw [h.sg_adj x y ((mem_neighborFinset _ _ _).mp hy)]; push_cast; ring]
  simp [h.regular.degree_eq]

lemma sum_sg (hd : 1 ≤ d) : ∑ x, (sg x : ℝ) = 0 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := orth_eigen (by simp) h.eig_one h.eig_sg (by linarith : (-(d : ℝ)) ≠ d)
  simpa [dotProduct] using this

/-- `n = 2 (H (d) + eps)`. -/
lemma card_eq (hd : 1 ≤ d) :
    (Fintype.card V : ℝ) = 2 * ((Hp d k).eval (d : ℝ) + eps) := by
  rw [Hp_self hd, h.card, mooreE]; push_cast; ring

lemma Bm_row (hd : 1 ≤ d) (x : V) : ∑ y, Bm G k sg x y = eps := by
  have h1 := congrFun (aeval_mulVec_eigen h.eig_one (Hp d k)) x
  rw [aeval_Hp h.regular] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := h.sum_sg hd
  simp only [Bm, Matrix.of_apply, sum_sub_distrib, ← sum_div, h1, Int.cast_mul, ← mul_sum, h2,
    sum_const, card_univ, nsmul_eq_mul, h.card_eq hd]
  ring

/-- `tr (p(A) B²) = tr (p(A) H(A)²) + (n / 4 - H (d)) n (p (d) + p (-d))`. -/
lemma trace_BB (hd : 1 ≤ d) (p : ℝ[X]) :
    (aeval (G.adjMatrix ℝ) p * (Bm G k sg * Bm G k sg)).trace =
      (aeval (G.adjMatrix ℝ) (p * Hp d k ^ 2)).trace +
        ((Fintype.card V : ℝ) / 4 - (Hp d k).eval (d : ℝ)) * Fintype.card V *
          (p.eval (d : ℝ) + p.eval (-(d : ℝ))) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set s : V → ℝ := fun x => (sg x : ℝ) with hs
  set o : V → ℝ := fun _ => 1 with ho
  set H := aeval (G.adjMatrix ℝ) (Hp d k) with hH
  set c := (Hp d k).eval (d : ℝ) with hc
  have ss : s ⬝ᵥ s = n := by
    have : ∀ x, s x * s x = 1 := fun x => by
      simp only [hs]; exact_mod_cast h.sg_sq x
    simp [dotProduct, this, hn]
  have oo : o ⬝ᵥ o = n := by simp [ho, dotProduct, hn]
  have os : o ⬝ᵥ s = 0 := by simpa [ho, dotProduct] using h.sum_sg hd
  have so : s ⬝ᵥ o = 0 := by rw [dotProduct_comm, os]
  have Hs : Hᵀ = H := by
    rw [hH, aeval_Hp h.regular]; ext x y; simp [hnum_comm x y]
  have H1 : H *ᵥ o = c • o := aeval_mulVec_eigen h.eig_one _
  have H2 : H *ᵥ s = (-(-1) ^ k * c) • s := by
    have := aeval_mulVec_eigen h.eig_sg (Hp d k)
    rwa [Hp_neg] at this
  have B : Bm G k sg = (1 / 2 : ℝ) • vecMulVec o o - ((-1) ^ k / 2 : ℝ) • vecMulVec s s - H := by
    rw [hH, aeval_Hp h.regular]
    ext x y
    simp only [Bm, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.of_apply,
      smul_eq_mul, hs, ho]
    push_cast; ring
  have BB : Bm G k sg * Bm G k sg = H * H + (n / 4 - c) • (vecMulVec o o + vecMulVec s s) := by
    rw [B]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_vecs H1,
      mul_vecs H2, vecs_mul Hs H1, vecs_mul Hs H2, vecMulVec_mul_vecMulVec, ss, oo, os, so,
      zero_smul, vecMulVec_zero, vecMulVec_smul]
    rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e] <;> module
  have F1 := mul_vecs (aeval_mulVec_eigen h.eig_one p)
  have F2 := mul_vecs (aeval_mulVec_eigen h.eig_sg p)
  rw [BB, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_add, F1, F2, trace_add, trace_smul, trace_add,
    trace_smul, trace_smul, trace_vecMulVec, trace_vecMulVec, ss, oo, map_mul, map_pow, pow_two]
  simp only [smul_eq_mul]
  ring

/-- `tr (F (2i+2) (A) B²)`. -/
noncomputable def _root_.LeapsInBounds.Proofs.CageEven.mt (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (sg : V → ℤ) (i : ℕ) : ℝ :=
  (walkMat G ℝ (2 * (i + 1)) * (Bm G k sg * Bm G k sg)).trace

lemma BB_nonneg (x y : V) : 0 ≤ (Bm G k sg * Bm G k sg) x y :=
  sum_nonneg fun z _ => mul_nonneg (by rcases h.Bm_cases x z with e | e <;> simp [e])
    (by rcases h.Bm_cases z y with e | e <;> simp [e])

lemma mt_nonneg (i : ℕ) : 0 ≤ mt G k sg i :=
  tr_mul_nonneg (fun x y => walk_nonneg _ x y) h.BB_nonneg

/-- `∑ tr (F (2i+2) (A) B²) ≤ (eps² - eps) n`: the `F` have together at most one entry `1` in each
place, and none on the diagonal. -/
lemma sum_mt_le (hd : 1 ≤ d) {r : ℕ} (hr : 2 * r < k) :
    ∑ i ∈ range r, mt G k sg i ≤ ((eps : ℝ) ^ 2 - eps) * Fintype.card V := by
  set Q := Bm G k sg * Bm G k sg with hQ
  have diag : ∀ x, Q x x = eps := fun x => by
    rw [hQ, Matrix.mul_apply, ← h.Bm_row hd x]
    refine sum_congr rfl fun z _ => ?_
    rw [h.Bm_symm z x]
    rcases h.Bm_cases x z with e | e <;> simp [e]
  have col : ∀ x, ∑ y, Bm G k sg y x = eps := fun x => by
    rw [← h.Bm_row hd x]; exact sum_congr rfl fun y _ => h.Bm_symm y x
  have row : ∀ x, ∑ y, Q y x = (eps : ℝ) ^ 2 := fun x => by
    simp only [hQ, Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul, col, ← mul_sum, pow_two]
  set c : V → V → ℕ := fun x y => ∑ i ∈ range r, walkNum G (2 * (i + 1)) x y with hc
  have c1 : ∀ x y, c x y ≤ 1 := fun x y => by
    refine le_trans ?_ (h.sum_walkNum_le x y)
    show ∑ i ∈ range r, walkNum G (2 * (i + 1)) x y ≤ _
    rw [← sum_image (s := range r) (g := fun i => 2 * (i + 1)) (f := fun i => walkNum G i x y)
      fun a _ b _ e => by simpa using e]
    refine sum_le_sum_of_subset fun j hj => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢; omega
  have c0 : ∀ x, c x x = 0 := fun x => sum_eq_zero fun i hi =>
    walkNum_self h.girth' (by omega) (by rw [mem_range] at hi; omega) x
  have e1 : ∑ i ∈ range r, mt G k sg i = ∑ x, ∑ y, (c x y : ℝ) * Q y x := by
    simp only [mt, tr_mul_eq, hc, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    rfl
  have e2 : ∀ x, ∑ y, (c x y : ℝ) * Q y x ≤ (eps : ℝ) ^ 2 - eps := fun x => by
    have : ∀ y, (c x y : ℝ) * Q y x ≤ Q y x - if y = x then Q x x else 0 := fun y => by
      split_ifs with hy
      · rw [hy, c0]; simp
      · rw [sub_zero]
        exact mul_le_of_le_one_left (h.BB_nonneg y x) (by exact_mod_cast c1 x y)
    refine (sum_le_sum fun y _ => this y).trans (le_of_eq ?_)
    rw [sum_sub_distrib, row, sum_ite_eq' univ x, ite_eq_left (mem_univ x), diag]
  rw [e1]
  refine (sum_le_sum fun x _ => e2 x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-! ### The spectrum -/

/-- **The spectrum and the sums.** -/
theorem exists_spec (hd : 1 ≤ d) : ∃ (l : V → ℝ) (i₀ i₁ : V), i₀ ≠ i₁ ∧ l i₀ = d ∧ l i₁ = -d ∧
    (∀ j, j ≠ i₀ → j ≠ i₁ → l j ^ 2 ≠ d ^ 2 ∧ |(Hp d k).eval (l j)| ≤ eps) ∧
    (∀ f : ℝ → ℝ, ∑ j, f (l j) = ∑ j, f (-l j)) ∧
    (∀ i < k, ∑ j, (wp ℝ d (2 * i)).eval (l j) = if i = 0 then (Fintype.card V : ℝ) else 0) ∧
    ∀ i, ∑ j, (wp ℝ d (2 * (i + 1))).eval (l j) * (Hp d k).eval (l j) ^ 2 =
      mt G k sg i + 2 * Fd d (2 * (i + 1)) * ((Hp d k).eval (d : ℝ) ^ 2 - eps ^ 2) := by
  have : Nonempty V := h.conn.nonempty
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have As : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := G.isSymm_adjMatrix
  have hA : (G.adjMatrix ℝ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, As]
  -- the eigenvalues `d` and `-d` are simple
  have con : ∀ v : V → ℝ, G.adjMatrix ℝ *ᵥ v = (d : ℝ) • v → ∃ t : ℝ, v = t • fun _ => 1 := by
    intro v hv
    obtain ⟨x⟩ := this
    exact ⟨v x, by ext y; simp [const_of_eigen h.conn h.regular hv y x]⟩
  have sq : ∀ x, (sg x : ℝ) * sg x = 1 := fun x => by exact_mod_cast h.sg_sq x
  obtain ⟨i₀, hi₀⟩ := card_eq_one.mp (one_eigen hA (by simp) h.eig_one con)
  obtain ⟨i₁, hi₁⟩ := card_eq_one.mp (one_eigen hA sq h.eig_sg fun v hv => by
    obtain ⟨t, ht⟩ := con (fun x => sg x * v x) (by
      ext x
      have e := congrFun hv x
      rw [adjMatrix_mulVec_apply] at e ⊢
      rw [sum_congr rfl (g := fun y => -(sg x : ℝ) * v y) fun y hy => by
        rw [h.sg_adj x y ((mem_neighborFinset _ _ _).mp hy)]; push_cast; ring, ← mul_sum, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
    refine ⟨t, ?_⟩
    ext x
    have e := congrFun ht x
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at e ⊢
    rw [← e, mul_right_comm, sq, one_mul])
  have m₀ : ∀ j, hA.eigenvalues j = d ↔ j = i₀ := fun j => by
    simpa using congrArg (j ∈ ·) hi₀
  have m₁ : ∀ j, hA.eigenvalues j = -d ↔ j = i₁ := fun j => by
    simpa using congrArg (j ∈ ·) hi₁
  refine ⟨hA.eigenvalues, i₀, i₁, ?_, (m₀ i₀).mpr rfl, (m₁ i₁).mpr rfl, fun j h0 h1 => ?_,
    sum_symm hA fun m hm => ?_, fun i hi => ?_, fun i => ?_⟩
  · rintro e
    have := (m₀ i₀).mpr rfl
    rw [(m₁ i₀).mpr e] at this
    linarith
  · have n0 := fun e => h0 ((m₀ j).mp e)
    have n1 := fun e => h1 ((m₁ j).mp e)
    refine ⟨fun e => (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim n0 n1, ?_⟩
    have ev := hA.mulVec_eigenvectorBasis j
    set v : V → ℝ := ⇑(hA.eigenvectorBasis j) with hv
    have v0 : v ≠ 0 := fun e =>
      hA.eigenvectorBasis.orthonormal.ne_zero j (by ext x; exact congrFun e x)
    have o0 := orth_eigen As h.eig_one ev n0
    have o1 := orth_eigen As h.eig_sg ev n1
    have Hv := aeval_mulVec_eigen ev (Hp d k)
    rw [aeval_Hp h.regular] at Hv
    have := abs_le_of_row (A := Bm G k sg) (r := eps) (l := -(Hp d k).eval (hA.eigenvalues j))
      (fun x y => by rcases h.Bm_cases x y with e | e <;> simp [e]) (h.Bm_row hd) v0 (by
        ext x
        have e := congrFun Hv x
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          one_mul] at e o0 o1 ⊢
        rw [neg_mul, ← e, ← sub_eq_zero, sub_neg_eq_add, ← sum_add_distrib]
        have t : ∀ y, Bm G k sg x y * v y + hnum G k x y * v y =
            1 / 2 * v y - (-1) ^ k * sg x / 2 * (sg y * v y) := fun y => by
          simp only [Bm, Matrix.of_apply]; push_cast; ring
        rw [sum_congr rfl fun y _ => t y, sum_sub_distrib, ← mul_sum, ← mul_sum, o0, o1]
        ring)
    rwa [abs_neg] at this
  · -- odd powers of `A` have trace `0`
    have semi : SemiconjBy (diagonal fun x => (sg x : ℝ)) (G.adjMatrix ℝ) (-G.adjMatrix ℝ) := by
      ext x y
      rw [diagonal_mul, neg_mul, Matrix.neg_apply, mul_diagonal, adjMatrix_apply]
      split_ifs with a
      · rw [h.sg_adj x y a]; push_cast; ring
      · simp
    have e := semi.pow_right m
    rw [hm.neg_pow] at e
    refine sum_eq_zero fun x _ => ?_
    have e1 := congrFun (congrFun e.eq x) x
    rw [diagonal_mul, neg_mul, Matrix.neg_apply, mul_diagonal] at e1
    have : (sg x : ℝ) ≠ 0 := fun c => by simpa [c] using sq x
    rw [Matrix.diag_apply]
    exact (mul_eq_zero.mp (show (sg x : ℝ) * (G.adjMatrix ℝ ^ m) x x = 0 by linarith)).resolve_left
      this
  · rw [← trace_aeval_eigenvalues hA, aeval_wp h.regular, Matrix.trace]
    simp only [Matrix.diag_apply, walkMat, Matrix.of_apply]
    split_ifs with h0
    · subst h0; simp [walkNum_zero]
    · exact sum_eq_zero fun x _ => by
        rw [walkNum_self h.girth' (by omega) (by omega) x, Nat.cast_zero]
  · have e := h.trace_BB hd (wp ℝ d (2 * (i + 1)))
    rw [trace_aeval_eigenvalues hA, aeval_wp h.regular, wp_neg, h.card_eq hd,
      Even.neg_one_pow (even_two_mul _)] at e
    simp only [eval_mul, eval_pow] at e
    rw [mt, e, Fd]
    ring

end EvenExcess

end LeapsInBounds.Proofs.CageEven
