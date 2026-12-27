module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
For a symmetric matrix K, approximate its signature by summing a cubic
at its eigenvalues. The error is controlled by the sum of squares of the
entries of Z = p I - K². The absolute row bound on Z keeps each eigenvalue
of K away from zero.
-/

open Matrix Finset Unitary
namespace LeapsInBounds.Proofs.BookRamsey616

abbrev V := Fin 45
abbrev Mat := Matrix V V ℝ

private theorem cubic (p r c y : ℝ) (hr : r ^ 2 = p) (lo : 0 ≤ r)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (h : c*(y+2*r) ≤ (y+r)^2) :
    |c * (2*p*r - (2*p*y + y*(p-y*y)))| ≤ (p-y*y)*(p-y*y) := by
  have f : 2*p*r - (2*p*y + y*(p-y*y)) = (y-r)^2 * (y+2*r) := by
    linear_combination -(2*r-3*y) * hr
  rw [f, abs_of_nonneg (by positivity)]
  calc
    _ = (y-r)^2 * (c*(y+2*r)) := by ring
    _ ≤ (y-r)^2 * (y+r)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [← mul_pow, show (y-r)*(y+r) = -(p-y*y) by nlinarith, neg_sq, sq]

private theorem separation (K Z : Mat) (h : K.IsHermitian) (p B : ℝ)
    (hz : Z = p • (1 : Mat) - K*K)
    (bound : ∀ i, ∑ j, |Z i j| ≤ B) (j : V) : p-B ≤ (h.eigenvalues j)^2 := by
  let v : V → ℝ := h.eigenvectorBasis j
  have nv : v ≠ 0 := by
    intro he
    apply h.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    exact congrFun he i
  have ev : K *ᵥ v = h.eigenvalues j • v := h.mulVec_eigenvectorBasis j
  have ze : Z *ᵥ v = (p - (h.eigenvalues j)^2) • v := by
    rw [hz, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, ev, mulVec_smul,
      ev, smul_smul, sq, sub_smul]
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset V) (fun i => |v i|) ⟨0, mem_univ _⟩
  have pos : 0 < |v i| := by
    by_contra! hle
    exact nv (funext fun k => abs_nonpos_iff.mp ((hi k (mem_univ _)).trans hle))
  have b : (p - (h.eigenvalues j)^2) * |v i| ≤ B * |v i| := calc
    _ ≤ |p - (h.eigenvalues j)^2| * |v i| :=
      mul_le_mul_of_nonneg_right (le_abs_self _) pos.le
    _ = |(Z *ᵥ v) i| := by rw [ze, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ k, |Z i k * v k| := abs_sum_le_sum_abs (fun k => Z i k * v k) univ
    _ ≤ (∑ k, |Z i k|) * |v i| := by
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi k hk) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (bound i) pos.le
  linarith [le_of_mul_le_mul_right b pos]

theorem signatureEstimate (K Z : Mat) (h : K.IsHermitian) (p B r c : ℝ)
    (hz : Z = p • (1 : Mat) - K*K) (bound : ∀ i, ∑ j, |Z i j| ≤ B)
    (hr : r^2 = p) (rp : 0 ≤ r) (hc : 0 ≤ c)
    (scale : ∀ a : ℝ, 0 ≤ a → p-B ≤ a^2 → c*(a+2*r) ≤ (a+r)^2) :
    ∃ n : ℕ, |c*(2*p*r*(2*n-45) - (2*p*K.trace + (K*Z).trace))| ≤ (Z*Z).trace := by
  let y := h.eigenvalues
  let z := fun i => p - y i*y i
  let F := conjStarAlgAut ℝ Mat h.eigenvectorUnitary
  have ky : K = F (diagonal y) := by simpa [F, y] using h.spectral_theorem
  have zz : Z = F (diagonal z) := by
    rw [hz, ky, ← map_mul, diagonal_mul_diagonal]
    have d : diagonal z = p • (1 : Mat) - diagonal (fun i => y i * y i) := by
      ext i j
      by_cases e : i = j <;> simp [e, z]
    rw [d, map_sub, map_smul, map_one]
  have tm (a b : V → ℝ) : (F (diagonal a) * F (diagonal b)).trace = ∑ i, a i * b i := by
    rw [← map_mul, diagonal_mul_diagonal]
    unfold F
    rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  let s := fun i => if y i ≥ 0 then (1 : ℝ) else -1
  have point (i : V) :
      |c * (2*p*r*s i - (2*p*y i + y i*z i))| ≤ z i*z i := by
    have sep : p-B ≤ (y i)^2 := separation K Z h p B hz bound i
    dsimp [s, z]
    split
    · next a =>
      rw [mul_one]
      exact cubic p r c (y i) hr rp hc a (scale _ a sep)
    · next a =>
      have neg : 0 ≤ -y i := by linarith
      have u := cubic p r c (-y i) hr rp hc neg (scale _ neg (by rwa [neg_sq]))
      rw [← abs_neg]
      convert u using 2 <;> ring
  have total := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => point i)
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib] at total
  let P := univ.filter fun i => y i ≥ 0
  have cnt : ∑ i, s i = 2 * P.card - 45 := by
    have e (i : V) : s i = 2 * (if y i ≥ 0 then (1 : ℝ) else 0) - 1 := by
      unfold s
      split <;> norm_num
    simp_rw [e, sum_sub_distrib, ← mul_sum, ← sum_filter]
    simp [P, V]
  refine ⟨P.card, ?_⟩
  have t : K.trace = ∑ i, y i := by simp [y, h.trace_eq_sum_eigenvalues]
  rw [t, ky, zz, tm, tm, ← cnt]
  exact total

theorem signature (K Z : Mat) (h : K.IsHermitian)
    (hz : Z = (1525 : ℝ) • (1 : Mat) - K*K)
    (bound : ∀ i, ∑ j, |Z i j| ≤ 1220)
    (tr : K.trace = 935) (lo : -1700 ≤ (K*Z).trace) (hi : (K*Z).trace ≤ 34300)
    (err : (Z*Z).trace ≤ 2830800) : False := by
  let r := Real.sqrt 1525
  have r2 : r^2 = 1525 := Real.sq_sqrt (by norm_num)
  have rp : 0 ≤ r := Real.sqrt_nonneg _
  have rl : 39.05 ≤ r := by nlinarith
  have rh : r ≤ 39.06 := by nlinarith
  have scale (a : ℝ) (ha : 0 ≤ a) (ha' : 1525-1220 ≤ a^2) :
      33*(a+2*r) ≤ (a+r)^2 := by
    have : 17 ≤ a := by nlinarith
    nlinarith
  obtain ⟨n, est⟩ := signatureEstimate K Z h 1525 1220 r 33 hz bound r2 rp (by norm_num) scale
  rw [tr] at est
  have total := abs_le.mp (est.trans err)
  rcases le_or_gt n 34 with a | a
  · have c : (n : ℝ) ≤ 34 := by exact_mod_cast a
    nlinarith [mul_le_mul_of_nonneg_left c rp]
  · have c : (35 : ℝ) ≤ n := by exact_mod_cast (show 35 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_left c rp]

end LeapsInBounds.Proofs.BookRamsey616
