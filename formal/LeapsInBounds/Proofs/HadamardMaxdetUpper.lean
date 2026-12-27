module

public import LeapsInBounds.Statements.HadamardMaxdet

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Upper Bounds for Hadamard's Maximal Determinant Problem (`HadamardMaxdetUpper`)

Pure-kernel Lean 4 formalizations of classical upper bounds on `D(n)`, the
maximum absolute determinant of an `n × n` matrix with entries `±1`:

1. **Hadamard's inequality (1893)** (`|det M|² ≤ nⁿ`), establishing the exact
   bounds for `n = 1, 2`, and `n = 3` (combined with `4 ∣ det M`).
2. **A unified spectral bound** for positive semidefinite matrices with
   constant diagonal `n` and off-diagonal entries bounded below by `d` in
   absolute value: `det A ≤ (n + (r - 1) d) (n - d)^(r - 1)`, proved via
   trace, Frobenius norm (`trace (A²)`), weighted AM-GM, and a quadratic
   majorant for `Real.log` on `(0, a]`.
3. **Barba's bound (1933)** for odd `n`: `|det M|² ≤ (2n - 1) (n - 1)^(n - 1)`.
4. **Fischer's inequality** for positive semidefinite block matrices and
   **Ehlich–Wojtas's bound (1964)** for `n ≡ 2 (mod 4)`:
   `|det M| ≤ (2n - 2) (n - 2)^((n - 2) / 2)`.

All proofs run purely inside the Lean 4 kernel (no `native_decide`, no `sorry`)
and depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace LeapsInBounds.Proofs.HadamardMaxdetUpper

open LeapsInBounds.HadamardMaxdet
open Matrix Finset
open scoped MatrixOrder

/-! ## Part 1: Quadratic Majorant for `Real.log` and Unified Spectral Bound -/

private lemma log_le_quad_on_Ioc {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx0 : 0 < x) (hxa : x ≤ a) :
    Real.log x ≤ Real.log b + (x - b) / b +
      ((Real.log (a / b) - (a - b) / b) / (a - b) ^ 2) * (x - b) ^ 2 := by
  set c : ℝ := (Real.log (a / b) - (a - b) / b) / (a - b) ^ 2
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have ha : 0 < a := hb.trans hba
  have hlog_lt : Real.log (a / b) < (a - b) / b := by
    have h1 : Real.log (a / b) < a / b - 1 := by
      have hne : a / b ≠ 1 := ne_of_gt ((one_lt_div hb).mpr hba)
      exact Real.log_lt_sub_one_of_pos (div_pos ha hb) hne
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    linarith
  have hc_neg : c < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlog_lt) (sq_pos_of_pos hab_pos)
  set g : ℝ → ℝ := fun t => Real.log b + (t - b) / b + c * (t - b) ^ 2 - Real.log t
  have hderiv : ∀ t > 0, HasDerivAt g ((t - b) * (2 * c * t + 1 / b) / t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => Real.log b + (t - b) / b) (1 / b) t := by
      have := ((hasDerivAt_id t).sub_const b).div_const b
      simpa using this.const_add (Real.log b)
    have h2 : HasDerivAt (fun t : ℝ => c * (t - b) ^ 2) (2 * c * (t - b)) t := by
      have hsub : HasDerivAt (fun t : ℝ => t - b) 1 t := (hasDerivAt_id t).sub_const b
      have hsq : HasDerivAt (fun t : ℝ => (t - b) ^ 2) (2 * (t - b) ^ 1 * 1) t := hsub.pow 2
      have hmul := hsq.const_mul c
      convert hmul using 1
      ring
    have h3 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have h4 := (h1.add h2).sub h3
    convert h4 using 1
    field_simp [ht.ne', hb.ne']
    ring
  have hgb : g b = 0 := by simp [g]
  have hga : g a = 0 := by
    simp only [g, c]
    have hne : (a - b) ^ 2 ≠ 0 := (sq_pos_of_pos hab_pos).ne'
    have hdiv : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
    rw [div_mul_cancel₀ _ hne, hdiv]
    ring
  -- Find the unique critical point x0 = -1 / (2 * b * c) > 0
  set x0 : ℝ := -(1 / (2 * b * c))
  have hbc_neg : 2 * b * c < 0 := by nlinarith
  have h2cx0 : 2 * c * x0 + 1 / b = 0 := by
    simp only [x0]
    field_simp [hb.ne', hc_neg.ne]
    ring
  -- Show b < x0 < a using Rolle's theorem on [b, a]
  have h_rolle : ∃ t ∈ Set.Ioo b a, deriv g t = 0 := by
    have hcont : ContinuousOn g (Set.Icc b a) := by
      intro t ht
      exact (hderiv t (hb.trans_le ht.1)).continuousAt.continuousWithinAt
    exact exists_deriv_eq_zero hba hcont (hgb.trans hga.symm)
  obtain ⟨t0, ht0, hdt0⟩ := h_rolle
  have ht0_eq : t0 = x0 := by
    have ht0_pos : 0 < t0 := hb.trans ht0.1
    have hd := (hderiv t0 ht0_pos).deriv
    rw [hdt0] at hd
    have hnum : (t0 - b) * (2 * c * t0 + 1 / b) = 0 :=
      (div_eq_zero_iff.mp hd.symm).resolve_right ht0_pos.ne'
    have h2 : 2 * c * t0 + 1 / b = 0 :=
      (mul_eq_zero.mp hnum).resolve_left (sub_ne_zero.mpr ht0.1.ne')
    have : 2 * c * (t0 - x0) = 0 := by linarith
    have : t0 - x0 = 0 := (mul_eq_zero.mp this).resolve_left (by linarith)
    linarith
  have hbx0 : b < x0 := ht0_eq ▸ ht0.1
  have hx0a : x0 < a := ht0_eq ▸ ht0.2
  -- Show g x ≥ 0 on (0, b], [b, x0], and [x0, a]
  suffices hg : 0 ≤ g x by
    simp only [g] at hg
    linarith
  by_cases hxb : x ≤ b
  · -- On [x, b], g' ≤ 0 so g b ≤ g x
    have hanti : AntitoneOn g (Set.Icc x b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x b)
      · intro t ht
        exact (hderiv t (hx0.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t (hx0.trans ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := hx0.trans ht.1
        rw [(hderiv t ht_pos).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ ht_pos.le
        have h1 : t - b ≤ 0 := sub_nonpos.mpr ht.2.le
        have h2 : 0 ≤ 2 * c * t + 1 / b := by
          have : t ≤ x0 := ht.2.le.trans hbx0.le
          nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    have := hanti ⟨le_rfl, hxb⟩ ⟨hxb, le_rfl⟩ hxb
    linarith
  · push Not at hxb
    by_cases hxx0 : x ≤ x0
    · -- On [b, x], g' ≥ 0 so g b ≤ g x
      have hmono : MonotoneOn g (Set.Icc b x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc b x)
        · intro t ht
          exact (hderiv t (hb.trans_le ht.1)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (hb.trans ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_pos : 0 < t := hb.trans ht.1
          rw [(hderiv t ht_pos).deriv]
          apply div_nonneg _ ht_pos.le
          have h1 : 0 ≤ t - b := sub_nonneg.mpr ht.1.le
          have h2 : 0 ≤ 2 * c * t + 1 / b := by
            have : t ≤ x0 := ht.2.le.trans hxx0
            nlinarith
          exact mul_nonneg h1 h2
      have := hmono ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩ hxb.le
      linarith
    · push Not at hxx0
      -- On [x, a], g' ≤ 0 so g a ≤ g x
      have hanti : AntitoneOn g (Set.Icc x a) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x a)
        · intro t ht
          exact (hderiv t (hx0.trans_le ht.1)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv t (hx0.trans ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_pos : 0 < t := hx0.trans ht.1
          rw [(hderiv t ht_pos).deriv]
          apply div_nonpos_of_nonpos_of_nonneg _ ht_pos.le
          have h1 : 0 ≤ t - b := sub_nonneg.mpr (hxb.le.trans ht.1.le)
          have h2 : 2 * c * t + 1 / b ≤ 0 := by
            have : x0 ≤ t := hxx0.le.trans ht.1.le
            nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      have := hanti ⟨le_rfl, hxa⟩ ⟨hxa, le_rfl⟩ hxa
      linarith

/-- Standard AM-GM for a finite family of nonnegative reals:
`∏ i, f i ≤ ((∑ i, f i) / card)^card`. -/
private lemma prod_le_div_card_pow {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hcard : 0 < Fintype.card ι) :
    ∏ i, f i ≤ ((∑ i, f i) / (Fintype.card ι : ℝ)) ^ (Fintype.card ι) := by
  set m : ℕ := Fintype.card ι
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hcard
  have hw : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (1 : ℝ) / m :=
    fun _ _ => div_nonneg zero_le_one hm_pos.le
  have hsum_w : ∑ _i ∈ (Finset.univ : Finset ι), ((1 : ℝ) / m) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hm_pos.ne'
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / m) f
    hw hsum_w (fun i _ => hf i)
  have h_rhs : ∑ i : ι, ((1 : ℝ) / m) * f i = (∑ i : ι, f i) / m := by
    rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
  rw [h_rhs] at h
  have h_lhs_nn : 0 ≤ ∏ i : ι, f i ^ ((1 : ℝ) / m) :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hf i) _)
  have hpow := pow_le_pow_left₀ h_lhs_nn h m
  have hcancel : (∏ i : ι, f i ^ ((1 : ℝ) / m)) ^ m = ∏ i : ι, f i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i)]
    simp [hm_pos.ne']
  rwa [hcancel] at hpow

/-- Unified spectral inequality: if `f : Fin r → ℝ` has nonnegative entries with
`∑ f = a + (r - 1) * b` and `∑ f² ≥ a² + (r - 1) * b²` where `0 < b ≤ a`,
then `∏ f ≤ a * b ^ (r - 1)`. -/
private lemma prod_le_of_sum_and_sum_sq {r : ℕ} (hr : 1 ≤ r) (a b : ℝ)
    (hb : 0 < b) (hba : b ≤ a) (f : Fin r → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hsum : ∑ i, f i = a + ((r - 1 : ℕ) : ℝ) * b)
    (hsq : a ^ 2 + ((r - 1 : ℕ) : ℝ) * b ^ 2 ≤ ∑ i, f i ^ 2) :
    ∏ i, f i ≤ a * b ^ (r - 1) := by
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hsum ⊢
    simp at hsum ⊢
    exact hsum.le
  have hr2 : 2 ≤ r := by omega
  have hr1_pos : 0 < r - 1 := by omega
  have hr1_rpos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hr1_pos
  have ha : 0 < a := hb.trans_le hba
  -- Case 0: some f i = 0
  by_cases hzero : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := hzero
    have hprod0 : ∏ j, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod0]
    exact mul_nonneg ha.le (pow_nonneg hb.le _)
  push Not at hzero
  have hf_pos : ∀ i, 0 < f i := fun i => lt_of_le_of_ne (hf i) (hzero i).symm
  -- Case a = b: direct AM-GM
  by_cases hab_eq : a = b
  · subst hab_eq
    have hsum' : ∑ i, f i = (r : ℝ) * a := by
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
      rw [hsum, hcast]; ring
    have h := prod_le_div_card_pow f hf (by simp; omega)
    simp only [Fintype.card_fin] at h
    rw [hsum', mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (by omega)).ne'] at h
    calc ∏ i, f i ≤ a ^ r := h
      _ = a * a ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hba_lt : b < a := lt_of_le_of_ne hba (Ne.symm hab_eq)
  -- Case 1: some f k ≥ a
  by_cases hbig : ∃ k, a ≤ f k
  · obtain ⟨k, hk⟩ := hbig
    set x := f k
    have hx_pos : 0 < x := hf_pos k
    set rest_sum := ∑ i ∈ Finset.univ.erase k, f i
    have hrest_eq : x + rest_sum = a + ((r - 1 : ℕ) : ℝ) * b := by
      rw [← hsum]
      exact Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
    have hrest_pos : 0 < rest_sum := by
      have hne : (Finset.univ.erase k : Finset (Fin r)).Nonempty := by
        have hcard : (Finset.univ.erase k : Finset (Fin r)).card = r - 1 := by simp
        exact Finset.card_pos.mp (by omega)
      exact Finset.sum_pos (fun i _ => hf_pos i) hne
    -- Apply AM-GM to the remaining r - 1 elements
    have h_rest_amgm : ∏ i ∈ Finset.univ.erase k, f i ≤
        (rest_sum / ((r - 1 : ℕ) : ℝ)) ^ (r - 1) := by
      let e : Fin (r - 1) ≃ {i : Fin r // i ∈ Finset.univ.erase k} :=
        (Fintype.equivFinOfCardEq (by simp)).symm
      have h1 := prod_le_div_card_pow (fun j : Fin (r - 1) => f (e j).1)
        (fun j => hf (e j).1) (by simp; omega)
      simp only [Fintype.card_fin] at h1
      have hp : ∏ j : Fin (r - 1), f (e j).1 = ∏ i ∈ Finset.univ.erase k, f i := by
        rw [Equiv.prod_comp e (fun y : {i : Fin r // i ∈ Finset.univ.erase k} => f y.1)]
        exact Finset.prod_coe_sort (Finset.univ.erase k) f
      have hs : ∑ j : Fin (r - 1), f (e j).1 = rest_sum := by
        rw [Equiv.sum_comp e (fun y : {i : Fin r // i ∈ Finset.univ.erase k} => f y.1)]
        exact Finset.sum_coe_sort (Finset.univ.erase k) f
      rwa [hp, hs] at h1
    have hprod_split : ∏ i, f i = x * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k)).symm
    -- Show x * (rest_sum / (r - 1))^(r - 1) ≤ a * b^(r - 1) via weighted AM-GM
    set S : ℝ := a + ((r - 1 : ℕ) : ℝ) * b
    have hS_pos : 0 < S := by positivity
    set u : ℝ := x / a
    set v : ℝ := rest_sum / (((r - 1 : ℕ) : ℝ) * b)
    have hu_ge1 : 1 ≤ u := (one_le_div ha).mpr hk
    have hv_pos : 0 < v := div_pos hrest_pos (mul_pos hr1_rpos hb)
    have hv_le1 : v ≤ 1 := by
      rw [div_le_one (mul_pos hr1_rpos hb)]
      linarith
    have hw_amgm : u ^ (a / S) * v ^ (((r - 1 : ℕ) : ℝ) * b / S) ≤ 1 := by
      have h := Real.geom_mean_le_arith_mean2_weighted
        (div_nonneg ha.le hS_pos.le)
        (div_nonneg (mul_nonneg hr1_rpos.le hb.le) hS_pos.le)
        (zero_le_one.trans hu_ge1) hv_pos.le
        (by simp only [S]; field_simp [hS_pos.ne'])
      have hrhs : a / S * u + ((r - 1 : ℕ) : ℝ) * b / S * v = 1 := by
        simp only [u, v, S]
        field_simp [ha.ne', hb.ne', hr1_rpos.ne', hS_pos.ne']
        linarith
      linarith
    have h_exp1 : (1 : ℝ) / r ≤ a / S := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hS_pos]
      have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
      nlinarith
    have h_exp2 : ((r - 1 : ℕ) : ℝ) * b / S ≤ ((r - 1 : ℕ) : ℝ) / r := by
      rw [div_le_div_iff₀ hS_pos (Nat.cast_pos.mpr (by omega))]
      have : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
      nlinarith
    have hu_pow : u ^ ((1 : ℝ) / r) ≤ u ^ (a / S) :=
      Real.rpow_le_rpow_of_exponent_le hu_ge1 h_exp1
    have hv_pow : v ^ (((r - 1 : ℕ) : ℝ) / r) ≤ v ^ (((r - 1 : ℕ) : ℝ) * b / S) :=
      Real.rpow_le_rpow_of_exponent_ge hv_pos hv_le1 h_exp2
    have hprod_uv_rpow : u ^ ((1 : ℝ) / r) * v ^ (((r - 1 : ℕ) : ℝ) / r) ≤ 1 :=
      (mul_le_mul hu_pow hv_pow (Real.rpow_nonneg hv_pos.le _)
        (Real.rpow_nonneg (zero_le_one.trans hu_ge1) _)).trans hw_amgm
    have hprod_uv : u * v ^ (r - 1) ≤ 1 := by
      have hpow := pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hu_ge1) _)
          (Real.rpow_nonneg hv_pos.le _)) hprod_uv_rpow r
      rw [one_pow, mul_pow] at hpow
      have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have hu_c : (u ^ ((1 : ℝ) / r)) ^ r = u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hu_ge1)]
        simp [hr_ne]
      have hv_c : (v ^ (((r - 1 : ℕ) : ℝ) / r)) ^ r = v ^ (r - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le]
        have : ((r - 1 : ℕ) : ℝ) / r * r = ((r - 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hr_ne
        rw [this, Real.rpow_natCast]
      rwa [hu_c, hv_c] at hpow
    have hmain : x * (rest_sum / ((r - 1 : ℕ) : ℝ)) ^ (r - 1) ≤ a * b ^ (r - 1) := by
      have hpos : 0 < a * b ^ (r - 1) := mul_pos ha (pow_pos hb _)
      rw [← div_le_one hpos]
      convert hprod_uv using 1
      simp only [u, v, div_pow]
      rw [mul_pow]
      field_simp [ha.ne', hb.ne', hr1_rpos.ne']
    rw [hprod_split]
    exact (mul_le_mul_of_nonneg_left h_rest_amgm hx_pos.le).trans hmain
  -- Case 2: all f i < a → apply quadratic majorant for Real.log
  push Not at hbig
  set c : ℝ := (Real.log (a / b) - (a - b) / b) / (a - b) ^ 2
  have hab_pos : 0 < a - b := sub_pos.mpr hba_lt
  have hlog_lt : Real.log (a / b) < (a - b) / b := by
    have h1 : Real.log (a / b) < a / b - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos ha hb) (ne_of_gt ((one_lt_div hb).mpr hba_lt))
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    linarith
  have hc_neg : c < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlog_lt) (sq_pos_of_pos hab_pos)
  have hlog_each : ∀ i : Fin r,
      Real.log (f i) ≤ Real.log b + (f i - b) / b + c * (f i - b) ^ 2 :=
    fun i => log_le_quad_on_Ioc hb hba_lt (hf_pos i) (hbig i).le
  have hlog_sum : ∑ i : Fin r, Real.log (f i) ≤
      ∑ i : Fin r, (Real.log b + (f i - b) / b + c * (f i - b) ^ 2) :=
    Finset.sum_le_sum (fun i _ => hlog_each i)
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
  have hsum_sub : ∑ i : Fin r, (f i - b) = a - b := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum, hr_cast]
    ring
  have hsum_sq_sub : (a - b) ^ 2 ≤ ∑ i : Fin r, (f i - b) ^ 2 := by
    have hexp : ∑ i : Fin r, (f i - b) ^ 2 =
        (∑ i : Fin r, f i ^ 2) - 2 * b * (∑ i : Fin r, f i) + (r : ℝ) * b ^ 2 := by
      have : ∀ i : Fin r, (f i - b) ^ 2 = f i ^ 2 - 2 * b * f i + b ^ 2 := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsum, hr_cast]
    rw [hr_cast] at hsq
    nlinarith
  have h_eval : ∑ i : Fin r, (Real.log b + (f i - b) / b + c * (f i - b) ^ 2) ≤
      Real.log (a * b ^ (r - 1)) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, hsum_sub]
    have hc_le : c * (∑ i : Fin r, (f i - b) ^ 2) ≤ c * (a - b) ^ 2 :=
      mul_le_mul_of_nonpos_left hsum_sq_sub hc_neg.le
    have hc_val : c * (a - b) ^ 2 = Real.log (a / b) - (a - b) / b := by
      simp only [c]
      exact div_mul_cancel₀ _ (sq_pos_of_pos hab_pos).ne'
    have hlog_rhs : Real.log (a * b ^ (r - 1)) = Real.log a + ((r - 1 : ℕ) : ℝ) * Real.log b := by
      rw [Real.log_mul ha.ne' (pow_pos hb _).ne', Real.log_pow]
    have hlog_div : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha.ne' hb.ne'
    rw [hlog_rhs, hr_cast]
    linarith
  have hlog_prod : Real.log (∏ i : Fin r, f i) ≤ Real.log (a * b ^ (r - 1)) := by
    rw [Real.log_prod (fun i _ => (hf_pos i).ne')]
    exact hlog_sum.trans h_eval
  exact (Real.log_le_log_iff (Finset.prod_pos (fun i _ => hf_pos i))
    (mul_pos ha (pow_pos hb _))).mp hlog_prod

/-! ## Part 2: Matrix Spectral Bounds, Hadamard, and Barba -/

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma trace_sq_symm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : Fin r, ∑ j : Fin r, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsym : A j i = A i j := by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hsym, sq]

private lemma trace_sq_eq_sum_sq_eigenvalues {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : Fin r, (hA.eigenvalues i) ^ 2 := by
  have hspec := hA.spectral_theorem
  set U : Matrix (Fin r) (Fin r) ℝ := (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hU_mul : star U * U = 1 := by simp [U]
  set D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hA_eq : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
  have hAA : A * A = U * (D * D) * star U := by
    calc A * A = (U * D * star U) * (U * D * star U) := by rw [hA_eq]
      _ = U * D * (star U * U) * D * star U := by simp [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU_mul]; simp [Matrix.mul_assoc]
  rw [hAA, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, sq]

/-- Hadamard-type AM-GM determinant bound for any `r × r` real PSD matrix:
`det A ≤ (trace A / r)^r`. -/
private lemma posSemidef_det_le_pow_trace {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.PosSemidef) :
    A.det ≤ (A.trace / (r : ℝ)) ^ r := by
  have hH : A.IsHermitian := hA.isHermitian
  have hdet : A.det = ∏ i : Fin r, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  have htr : A.trace = ∑ i : Fin r, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  rw [hdet, htr]
  simpa using prod_le_div_card_pow hH.eigenvalues hA.eigenvalues_nonneg (by simp; omega)

/-- Unified spectral bound for a real PSD `r × r` matrix with constant diagonal `diagVal`
and all off-diagonal entries having absolute value at least `d`. -/
private lemma posSemidef_det_le_of_diag_offdiag {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.PosSemidef) (diagVal d : ℝ)
    (hd : 0 ≤ d) (hdiag_gt : d < diagVal)
    (hdiag : ∀ i, A i i = diagVal)
    (hoff : ∀ i j, i ≠ j → d ≤ |A i j|) :
    A.det ≤ (diagVal + ((r - 1 : ℕ) : ℝ) * d) * (diagVal - d) ^ (r - 1) := by
  have hH : A.IsHermitian := hA.isHermitian
  set a : ℝ := diagVal + ((r - 1 : ℕ) : ℝ) * d
  set b : ℝ := diagVal - d
  have hb : 0 < b := sub_pos.mpr hdiag_gt
  have hba : b ≤ a := by
    simp only [a, b]
    have : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
    linarith
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
  have hsum : ∑ i : Fin r, hH.eigenvalues i = a + ((r - 1 : ℕ) : ℝ) * b := by
    have htr : A.trace = ∑ i : Fin r, hH.eigenvalues i := by
      simpa using hH.trace_eq_sum_eigenvalues
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, a, b, hr_cast]
    ring
  have hsq : a ^ 2 + ((r - 1 : ℕ) : ℝ) * b ^ 2 ≤ ∑ i : Fin r, (hH.eigenvalues i) ^ 2 := by
    rw [← trace_sq_eq_sum_sq_eigenvalues A hH, trace_sq_symm A hH]
    have h_entry : ∀ i j : Fin r,
        (if i = j then diagVal ^ 2 else d ^ 2) ≤ (A i j) ^ 2 := by
      intro i j
      split_ifs with hij
      · subst hij; rw [hdiag i]
      · have h1 : d ≤ |A i j| := hoff i j hij
        have h2 : d ^ 2 ≤ |A i j| ^ 2 := sq_le_sq' (by linarith) h1
        simpa [sq_abs] using h2
    have h_sum_lb : ∑ i : Fin r, ∑ j : Fin r, (if i = j then diagVal ^ 2 else d ^ 2) ≤
        ∑ i : Fin r, ∑ j : Fin r, (A i j) ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h_entry i j))
    have h_eval : ∑ i : Fin r, ∑ j : Fin r, (if i = j then diagVal ^ 2 else d ^ 2) =
        a ^ 2 + ((r - 1 : ℕ) : ℝ) * b ^ 2 := by
      have h_inner : ∀ i : Fin r,
          ∑ j : Fin r, (if i = j then diagVal ^ 2 else d ^ 2) =
            diagVal ^ 2 + ((r - 1 : ℕ) : ℝ) * d ^ 2 := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true]
        have h_er : ∑ j ∈ Finset.univ.erase i, (if i = j then diagVal ^ 2 else d ^ 2) =
            ∑ _j ∈ Finset.univ.erase i, d ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hne]
        rw [h_er, Finset.sum_const]
        have hcard : (Finset.univ.erase i : Finset (Fin r)).card = r - 1 := by simp
        rw [hcard, nsmul_eq_mul]
      simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [a, b, hr_cast]
      ring
    linarith
  have hdet : A.det = ∏ i : Fin r, hH.eigenvalues i := by
    simpa using hH.det_eq_prod_eigenvalues
  rw [hdet]
  exact prod_le_of_sum_and_sum_sq hr a b hb hba hH.eigenvalues hA.eigenvalues_nonneg hsum hsq

/-- Cast an integer `±1` matrix to `ℝ` and form its Gram matrix `M * Mᵀ`. -/
private def gramReal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  MR * MRᵀ

private lemma gramReal_posSemidef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (gramReal M).PosSemidef := by
  unfold gramReal
  have h := Matrix.posSemidef_self_mul_conjTranspose (M.map (Int.cast : ℤ → ℝ))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma gramReal_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (gramReal M).det = ((M.det : ℝ)) ^ 2 := by
  unfold gramReal
  rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hmap : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det M).symm
  rw [hmap]

private lemma gramReal_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    gramReal M i j = ((∑ k : Fin n, M i k * M j k : ℤ) : ℝ) := by
  simp [gramReal, Matrix.mul_apply, Matrix.transpose_apply]

private lemma gramReal_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsSignMatrix M)
    (i : Fin n) : gramReal M i i = (n : ℝ) := by
  rw [gramReal_apply]
  have h1 : ∀ k : Fin n, M i k * M i k = 1 := by
    intro k
    rcases hM i k with h | h <;> simp [h]
  simp [h1]

/-- Hadamard's inequality for `±1` matrices: `(det M)^2 ≤ n^n`. -/
theorem hadamard_sq_le {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : IsSignMatrix M) : (M.det : ℤ) ^ 2 ≤ (n : ℤ) ^ n := by
  have hR : ((M.det : ℝ)) ^ 2 ≤ ((n : ℝ)) ^ n := by
    rw [← gramReal_det M]
    have h := posSemidef_det_le_pow_trace hn (gramReal M) (gramReal_posSemidef M)
    have htr : (gramReal M).trace = (n : ℝ) * (n : ℝ) := by
      simp [Matrix.trace, Matrix.diag, gramReal_diag hM]
    rw [htr, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (by omega)).ne'] at h
    exact h
  exact_mod_cast hR

/-- Barba's bound (1933) for odd `n`: `(det M)^2 ≤ (2n - 1) * (n - 1)^(n - 1)`. -/
theorem barba_sq_le {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : IsSignMatrix M) :
    (M.det : ℤ) ^ 2 ≤ ((2 * n - 1 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) ^ (n - 1) := by
  have hR : ((M.det : ℝ)) ^ 2 ≤
      ((2 * n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by
    rw [← gramReal_det M]
    have hoff : ∀ i j : Fin n, i ≠ j → (1 : ℝ) ≤ |gramReal M i j| := by
      intro i j _
      rw [gramReal_apply]
      set s : ℤ := ∑ k : Fin n, M i k * M j k
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)), M i k * M j k ≡ 1 [ZMOD 2] := by
        intro k _
        rcases hM i k with hi | hi <;> rcases hM j k with hj | hj <;>
          simp [hi, hj, Int.ModEq]
      have hsum_mod := int_modEq_sum Finset.univ (fun k => M i k * M j k) (fun _ => 1) 2 hterm
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hsum_mod
      obtain ⟨m, hm⟩ := hodd
      have hs_mod : s % 2 = 1 := by
        change s % 2 = (n : ℤ) % 2 at hsum_mod
        rw [hsum_mod, hm]
        omega
      have hs_ne : s ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |s| := Int.one_le_abs hs_ne
      exact_mod_cast h1
    have h := posSemidef_det_le_of_diag_offdiag (by omega) (gramReal M)
      (gramReal_posSemidef M) (n : ℝ) 1 zero_le_one (by exact_mod_cast (show 1 < n by omega))
      (gramReal_diag hM) hoff
    have ha : (n : ℝ) + ((n - 1 : ℕ) : ℝ) * 1 = ((2 * n - 1 : ℕ) : ℝ) := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have hb : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
    rw [ha, hb] at h
    exact h
  exact_mod_cast hR

/-- Helper to turn `(det M)^2 < (D + 1)^2` into `UpperBound n D`. -/
private lemma upperBound_of_sq_lt {n D : ℕ}
    (h : ∀ M : Matrix (Fin n) (Fin n) ℤ, IsSignMatrix M → (M.det : ℤ) ^ 2 < ((D + 1 : ℕ) : ℤ) ^ 2) :
    UpperBound n D := by
  intro M hM
  have hsq := h M hM
  have habs_lt : |M.det| < (D + 1 : ℤ) := by
    by_contra hge
    push Not at hge
    have : ((D + 1 : ℕ) : ℤ) ^ 2 ≤ |M.det| ^ 2 := by
      have h1 : (0 : ℤ) ≤ ((D + 1 : ℕ) : ℤ) := by positivity
      have h2 : ((D + 1 : ℕ) : ℤ) ≤ |M.det| := by exact_mod_cast hge
      nlinarith
    rw [sq_abs] at this
    linarith
  omega

/-- General Barba certificate generator for odd `n ≥ 3`. -/
private lemma barba_upperBound {n D : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (hcheck : (2 * n - 1) * (n - 1) ^ (n - 1) < (D + 1) ^ 2) :
    UpperBound n D := by
  apply upperBound_of_sq_lt
  intro M hM
  have h1 := barba_sq_le hn hodd M hM
  have h2 : ((2 * n - 1 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) ^ (n - 1) < ((D + 1 : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hcheck
  linarith

/-! ## Part 3: Fischer's Inequality and Ehlich–Wojtas Bound (`n ≡ 2 mod 4`) -/

/-- If `0 ≤ S ≤ C` in the Loewner order on `m × m` real symmetric matrices,
then `det S ≤ det C`. -/
private lemma posSemidef_det_le_det_of_le {m : ℕ} (S C : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosSemidef) (hC : C.PosSemidef) (hSC : (C - S).PosSemidef) :
    S.det ≤ C.det := by
  by_cases hC0 : C.det = 0
  · rw [hC0]
    by_contra hSpos
    push Not at hSpos
    have hSdef : S.PosDef := (Matrix.PosSemidef.posDef_iff_det_ne_zero hS).mpr hSpos.ne'
    have hCdef : C.PosDef := by
      have : C = S + (C - S) := by abel
      rw [this]
      exact hSdef.add_posSemidef hSC
    exact hCdef.det_pos.ne' hC0
  have hCdef : C.PosDef := (Matrix.PosSemidef.posDef_iff_det_ne_zero hC).mpr hC0
  -- Conjugate S by C^(-1/2) using CFC.sqrt
  set R : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt C
  have hR_psd : R.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hR_sq : R * R = C := by
    have h := CFC.sq_sqrt C (ha := hC.nonneg)
    simpa [sq] using h
  have hR_det_ne : R.det ≠ 0 := by
    intro h0
    have : C.det = 0 := by rw [← hR_sq, Matrix.det_mul, h0, mul_zero]
    exact hC0 this
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_det_ne
  set Rinv : Matrix (Fin m) (Fin m) ℝ := R⁻¹
  have hRinv_mul : Rinv * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hR_mul_inv : R * Rinv = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRinv_herm : Rinv.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hR_herm.eq]
  have hRinv_eq_conj : Rinvᴴ = Rinv := hRinv_herm.eq
  set T : Matrix (Fin m) (Fin m) ℝ := Rinv * S * Rinv
  have hT_psd : T.PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same Rinv
    rwa [hRinv_eq_conj] at h
  have h1T_psd : (1 - T).PosSemidef := by
    have h1 : 1 - T = Rinv * (C - S) * Rinv := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← hR_sq]
      have : Rinv * (R * R) * Rinv = 1 := by
        calc Rinv * (R * R) * Rinv = (Rinv * R) * (R * Rinv) := by simp [Matrix.mul_assoc]
          _ = 1 * 1 := by rw [hRinv_mul, hR_mul_inv]
          _ = 1 := Matrix.one_mul 1
      rw [this]
    rw [h1]
    have h := hSC.mul_mul_conjTranspose_same Rinv
    rwa [hRinv_eq_conj] at h
  -- All eigenvalues of T lie in [0, 1], so det T ≤ 1
  have hT_det_le : T.det ≤ 1 := by
    have hTH : T.IsHermitian := hT_psd.isHermitian
    have hTdet : T.det = ∏ i : Fin m, hTH.eigenvalues i := by
      simpa using hTH.det_eq_prod_eigenvalues
    rw [hTdet]
    have hprod_le : ∀ (s : Finset (Fin m)), (∀ i ∈ s, 0 ≤ hTH.eigenvalues i) →
        (∀ i ∈ s, hTH.eigenvalues i ≤ 1) → ∏ i ∈ s, hTH.eigenvalues i ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
        intro hnn hle
        rw [Finset.prod_insert ha]
        have ha1 : hTH.eigenvalues a ≤ 1 := hle a (Finset.mem_insert_self a s)
        have hs_nn : 0 ≤ ∏ i ∈ s, hTH.eigenvalues i :=
          Finset.prod_nonneg (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
        have hs1 : ∏ i ∈ s, hTH.eigenvalues i ≤ 1 :=
          ih (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
            (fun i hi => hle i (Finset.mem_insert_of_mem hi))
        nlinarith [hnn a (Finset.mem_insert_self a s)]
    apply hprod_le Finset.univ
    · intro i _
      exact hT_psd.eigenvalues_nonneg i
    · intro i _
      set v : Fin m → ℝ := fun j => (hTH.eigenvectorBasis i).ofLp j
      have hv_norm : ∑ j : Fin m, (v j) ^ 2 = 1 := by
        have h1 := hTH.eigenvectorBasis.orthonormal.1 i
        have h2 := congrArg (· ^ 2) h1
        rw [one_pow, EuclideanSpace.norm_sq_eq] at h2
        simpa [v, Real.norm_eq_abs, sq_abs] using h2
      have hTv : T.mulVec v = hTH.eigenvalues i • v := by
        simpa [v] using hTH.mulVec_eigenvectorBasis i
      have hnonneg : 0 ≤ star v ⬝ᵥ (1 - T).mulVec v := h1T_psd.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hTv, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hnonneg
      have hvv : star v ⬝ᵥ v = 1 := by
        simpa [dotProduct, sq] using hv_norm
      rw [hvv, mul_one] at hnonneg
      linarith
  have hT_det : T.det = S.det / C.det := by
    have hdet_inv : Rinv.det = (R.det)⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    calc T.det = Rinv.det * S.det * Rinv.det := by simp [T, Matrix.det_mul]
      _ = S.det / (R.det * R.det) := by rw [hdet_inv]; field_simp [hR_det_ne]
      _ = S.det / C.det := by rw [← Matrix.det_mul, hR_sq]
  rw [hT_det, div_le_one hCdef.det_pos] at hT_det_le
  exact hT_det_le

/-- Fischer's inequality for a positive semidefinite block matrix:
`det (fromBlocks A B Bᵀ C) ≤ det A * det C`. -/
private lemma fischer_inequality {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin q) ℝ)
    (hG : (Matrix.fromBlocks A B Bᵀ C).PosSemidef) :
    (Matrix.fromBlocks A B Bᵀ C).det ≤ A.det * C.det := by
  have hA : A.PosSemidef := by
    have h := hG.submatrix (Sum.inl : Fin p → Fin p ⊕ Fin q)
    have heq : (Matrix.fromBlocks A B Bᵀ C).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
    rwa [heq] at h
  have hC : C.PosSemidef := by
    have h := hG.submatrix (Sum.inr : Fin q → Fin p ⊕ Fin q)
    have heq : (Matrix.fromBlocks A B Bᵀ C).submatrix Sum.inr Sum.inr = C := by ext i j; rfl
    rwa [heq] at h
  by_cases hA0 : A.det = 0
  · have hG0 : (Matrix.fromBlocks A B Bᵀ C).det = 0 := by
      by_contra hne
      have hGdef : (Matrix.fromBlocks A B Bᵀ C).PosDef :=
        (Matrix.PosSemidef.posDef_iff_det_ne_zero hG).mpr hne
      have hAdef : A.PosDef := by
        have h := hGdef.submatrix (e := (Sum.inl : Fin p → Fin p ⊕ Fin q)) Sum.inl_injective
        have heq : (Matrix.fromBlocks A B Bᵀ C).submatrix Sum.inl Sum.inl = A := by ext i j; rfl
        rwa [heq] at h
      exact hAdef.det_pos.ne' hA0
    rw [hG0, hA0, zero_mul]
  have hAdef : A.PosDef := (Matrix.PosSemidef.posDef_iff_det_ne_zero hA).mpr hA0
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA0
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hA_unit
  set S : Matrix (Fin q) (Fin q) ℝ := C - Bᵀ * ⅟A * B
  have hdet_schur : (Matrix.fromBlocks A B Bᵀ C).det = A.det * S.det :=
    Matrix.det_fromBlocks₁₁ A B Bᵀ C
  have hAinv_eq : ⅟A = A⁻¹ := Matrix.invOf_eq_nonsing_inv A
  have hAinv_herm : (⅟A).IsHermitian := by
    rw [hAinv_eq, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]
  have hS_psd : S.PosSemidef := by
    have hS_herm : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hCT : Cᵀ = C := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
      have hAT : (⅟A)ᵀ = ⅟A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAinv_herm.eq
      simp only [S, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        hCT, hAT, Matrix.mul_assoc]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_herm
    intro y
    set x : Fin p → ℝ := -(⅟A * B).mulVec y
    have hquad := hG.dotProduct_mulVec_nonneg (Sum.elim x y)
    have hcalc : star (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks A B Bᵀ C).mulVec (Sum.elim x y) =
        star y ⬝ᵥ S.mulVec y := by
      have hmul : (Matrix.fromBlocks A B Bᵀ C).mulVec (Sum.elim x y) =
          Sum.elim (A.mulVec x + B.mulVec y) (Bᵀ.mulVec x + C.mulVec y) := by
        simpa using Matrix.fromBlocks_mulVec A B Bᵀ C (Sum.elim x y)
      rw [hmul]
      have h1 : A.mulVec x + B.mulVec y = 0 := by
        simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          mul_invOf_self, Matrix.one_mul, neg_add_cancel]
      have h2 : Bᵀ.mulVec x + C.mulVec y = S.mulVec y := by
        simp only [S, x, Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
        abel
      rw [h1, h2]
      simp [dotProduct, Fintype.sum_sum_type]
    rwa [hcalc] at hquad
  have hCS_psd : (C - S).PosSemidef := by
    have h1 : C - S = Bᵀ * ⅟A * B := by simp [S]
    rw [h1]
    have hAinv_psd : (⅟A).PosSemidef := by
      rw [hAinv_eq]
      exact hAdef.inv.posSemidef
    have h := hAinv_psd.conjTranspose_mul_mul_same B
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  rw [hdet_schur]
  exact mul_le_mul_of_nonneg_left (posSemidef_det_le_det_of_le S C hS_psd hC hCS_psd) hA.det_nonneg

/-- Parity of `-1` entries in row `i` of a `±1` matrix determines `G i j mod 4`. -/
private lemma sign_row_dot_mod4 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : IsSignMatrix M)
    (i j : Fin n) :
    (∑ k : Fin n, M i k * M j k) ≡
      (n : ℤ) - 2 * ((Finset.univ.filter (fun k : Fin n => M i k = -1)).card : ℤ) -
      2 * ((Finset.univ.filter (fun k : Fin n => M j k = -1)).card : ℤ) [ZMOD 4] := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      M i k * M j k ≡
        1 - 2 * (if M i k = -1 then (1 : ℤ) else 0) -
        2 * (if M j k = -1 then (1 : ℤ) else 0) [ZMOD 4] := by
    intro k _
    rcases hM i k with hi | hi <;> rcases hM j k with hj | hj <;>
      simp [hi, hj, Int.ModEq]
  have hsum := int_modEq_sum Finset.univ (fun k => M i k * M j k)
    (fun k => 1 - 2 * (if M i k = -1 then (1 : ℤ) else 0) -
      2 * (if M j k = -1 then (1 : ℤ) else 0)) 4 hterm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole] at hsum
  exact hsum

/-- Ehlich–Wojtas bound (1964) for `n ≡ 2 (mod 4)` (`n ≥ 6`):
`|det M| ≤ (2n - 2) * (n - 2)^((n - 2) / 2)`. -/
theorem ehlich_wojtas_upperBound {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2) :
    UpperBound n ((2 * n - 2) * (n - 2) ^ ((n - 2) / 2)) := by
  intro M hM
  -- Partition rows of M by parity of the count of `-1` entries
  let negCount : Fin n → ℕ := fun i => (Finset.univ.filter (fun k : Fin n => M i k = -1)).card
  let Aset : Finset (Fin n) := Finset.univ.filter (fun i => negCount i % 2 = 0)
  let Bset : Finset (Fin n) := Finset.univ.filter (fun i => negCount i % 2 = 1)
  have hdisj : Disjoint Aset Bset := by
    rw [Finset.disjoint_filter]
    intro i _ h0 h1; omega
  have hunion : Aset ∪ Bset = Finset.univ := by
    ext i
    simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  set p := Aset.card
  set q := Bset.card
  have hpq : p + q = n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  -- Same-parity rows have Gram entry ≡ 2 (mod 4), hence |G i j| ≥ 2
  have hsame_ge2 : ∀ i j : Fin n, negCount i % 2 = negCount j % 2 →
      (2 : ℝ) ≤ |gramReal M i j| := by
    intro i j hpar
    rw [gramReal_apply]
    set s : ℤ := ∑ k : Fin n, M i k * M j k
    have hmod4 := sign_row_dot_mod4 M hM i j
    have hs_mod : s % 4 = 2 := by
      change s % 4 = ((n : ℤ) - 2 * (negCount i : ℤ) - 2 * (negCount j : ℤ)) % 4 at hmod4
      rw [hmod4]
      have hni : (negCount i : ℤ) % 2 = (negCount j : ℤ) % 2 := by exact_mod_cast hpar
      have hn4 : (n : ℤ) % 4 = 2 := by exact_mod_cast hmod
      omega
    have h2 : (2 : ℤ) ≤ |s| := by
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs]; omega
      · rw [abs_of_neg hs]; omega
    exact_mod_cast h2
  -- Show (det M : ℝ)^2 ≤ ((2n - 2) * (n - 2)^((n - 2)/2))^2
  suffices hsq : ((M.det : ℝ)) ^ 2 ≤
      (((2 * n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 by
    have h1 : |((M.det : ℝ))| ≤ ((2 * n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2) := by
      have hpos : (0 : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2) := by
        positivity
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (M.det : ℝ)]
    have h2 : |(M.det : ℤ)| ≤ (((2 * n - 2) * (n - 2) ^ ((n - 2) / 2) : ℕ) : ℤ) := by
      exact_mod_cast h1
    exact h2
  rw [← gramReal_det M]
  -- Case split on whether p = 0, q = 0, or both ≥ 1
  by_cases hp0 : p = 0
  · have hpar_all : ∀ i j : Fin n, negCount i % 2 = negCount j % 2 := by
      have hA_empty : Aset = ∅ := Finset.card_eq_zero.mp hp0
      have hB_all : ∀ i : Fin n, negCount i % 2 = 1 := by
        intro i
        have hi : i ∉ Aset := by rw [hA_empty]; simp
        simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      intro i j; rw [hB_all i, hB_all j]
    have h := posSemidef_det_le_of_diag_offdiag (by omega) (gramReal M) (gramReal_posSemidef M)
      (n : ℝ) 2 (by norm_num) (by exact_mod_cast (show 2 < n by omega))
      (gramReal_diag hM) (fun i j _ => hsame_ge2 i j (hpar_all i j))
    have hquad : ((n : ℝ) + ((n - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ≤ ((2 * n - 2 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      nlinarith
    have hpow_eq : ((n : ℝ) - 2) ^ (n - 1) = ((n : ℝ) - 2) * (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by
      have hsub : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [hsub, ← pow_mul, ← pow_succ']
      congr 1; omega
    calc (gramReal M).det
        ≤ ((n : ℝ) + ((n - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (n - 1) := h
      _ = (((n : ℝ) + ((n - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2)) *
            (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by rw [hpow_eq]; ring
      _ ≤ ((2 * n - 2 : ℕ) : ℝ) ^ 2 * (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
      _ = (((2 * n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by ring
  by_cases hq0 : q = 0
  · have hpar_all : ∀ i j : Fin n, negCount i % 2 = negCount j % 2 := by
      have hB_empty : Bset = ∅ := Finset.card_eq_zero.mp hq0
      have hA_all : ∀ i : Fin n, negCount i % 2 = 0 := by
        intro i
        have hi : i ∉ Bset := by rw [hB_empty]; simp
        simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      intro i j; rw [hA_all i, hA_all j]
    have h := posSemidef_det_le_of_diag_offdiag (by omega) (gramReal M) (gramReal_posSemidef M)
      (n : ℝ) 2 (by norm_num) (by exact_mod_cast (show 2 < n by omega))
      (gramReal_diag hM) (fun i j _ => hsame_ge2 i j (hpar_all i j))
    have hquad : ((n : ℝ) + ((n - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ≤ ((2 * n - 2 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      nlinarith
    have hpow_eq : ((n : ℝ) - 2) ^ (n - 1) = ((n : ℝ) - 2) * (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by
      have hsub : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [hsub, ← pow_mul, ← pow_succ']
      congr 1; omega
    calc (gramReal M).det
        ≤ ((n : ℝ) + ((n - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (n - 1) := h
      _ = (((n : ℝ) + ((n - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2)) *
            (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by rw [hpow_eq]; ring
      _ ≤ ((2 * n - 2 : ℕ) : ℝ) ^ 2 * (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
      _ = (((2 * n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by ring
  -- Main case: both p ≥ 1 and q ≥ 1
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  let eA : Fin p ≃ {i : Fin n // i ∈ Aset} := (Fintype.equivFinOfCardEq (by simp [p])).symm
  let eB : Fin q ≃ {i : Fin n // i ∈ Bset} := (Fintype.equivFinOfCardEq (by simp [q])).symm
  let eSum : Fin p ⊕ Fin q ≃ Fin n :=
    { toFun := Sum.elim (fun i => (eA i).1) (fun j => (eB j).1)
      invFun := fun k =>
        if hk : k ∈ Aset then Sum.inl (eA.symm ⟨k, hk⟩)
        else Sum.inr (eB.symm ⟨k, by
          have : k ∈ Aset ∪ Bset := by rw [hunion]; exact Finset.mem_univ k
          exact (Finset.mem_union.mp this).resolve_left hk⟩)
      left_inv := by
        rintro (i | j)
        · simp [(eA i).2]
        · have hjB : (eB j).1 ∈ Bset := (eB j).2
          have hjA : (eB j).1 ∉ Aset := Finset.disjoint_right.mp hdisj hjB
          simp [hjA]
      right_inv := by
        intro k
        by_cases hk : k ∈ Aset <;> simp [hk] }
  let Gsub : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := (gramReal M).submatrix eSum eSum
  have hGsub_det : Gsub.det = (gramReal M).det := Matrix.det_submatrix_equiv_self eSum (gramReal M)
  have hGsub_psd : Gsub.PosSemidef := (gramReal_posSemidef M).submatrix eSum
  let GAA : Matrix (Fin p) (Fin p) ℝ := (gramReal M).submatrix (fun i => (eA i).1) (fun i => (eA i).1)
  let GAB : Matrix (Fin p) (Fin q) ℝ := (gramReal M).submatrix (fun i => (eA i).1) (fun j => (eB j).1)
  let GBB : Matrix (Fin q) (Fin q) ℝ := (gramReal M).submatrix (fun j => (eB j).1) (fun j => (eB j).1)
  have hGsub_eq : Gsub = Matrix.fromBlocks GAA GAB GABᵀ GBB := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp only [Gsub, GAB, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
        Matrix.submatrix_apply, eSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
      have hH := (gramReal_posSemidef M).isHermitian
      have := congr_fun (congr_fun hH ((eB i).1)) ((eA j).1)
      simpa [Matrix.conjTranspose_apply] using this.symm
    · rfl
  rw [← hGsub_det, hGsub_eq]
  rw [hGsub_eq] at hGsub_psd
  have hfisch := fischer_inequality GAA GAB GBB hGsub_psd
  have hGAA_psd : GAA.PosSemidef := by
    have h := hGsub_psd.submatrix (Sum.inl : Fin p → Fin p ⊕ Fin q)
    have heq : (Matrix.fromBlocks GAA GAB GABᵀ GBB).submatrix Sum.inl Sum.inl = GAA := by ext i j; rfl
    rwa [heq] at h
  have hGBB_psd : GBB.PosSemidef := by
    have h := hGsub_psd.submatrix (Sum.inr : Fin q → Fin p ⊕ Fin q)
    have heq : (Matrix.fromBlocks GAA GAB GABᵀ GBB).submatrix Sum.inr Sum.inr = GBB := by ext i j; rfl
    rwa [heq] at h
  have hGAA_det : GAA.det ≤ ((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (p - 1) := by
    apply posSemidef_det_le_of_diag_offdiag hp1 GAA hGAA_psd (n : ℝ) 2 (by norm_num)
      (by exact_mod_cast (show 2 < n by omega))
    · intro i; exact gramReal_diag hM (eA i).1
    · intro i j _
      have hi : negCount (eA i).1 % 2 = 0 := (Finset.mem_filter.mp (eA i).2).2
      have hj : negCount (eA j).1 % 2 = 0 := (Finset.mem_filter.mp (eA j).2).2
      exact hsame_ge2 (eA i).1 (eA j).1 (hi.trans hj.symm)
  have hGBB_det : GBB.det ≤ ((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (q - 1) := by
    apply posSemidef_det_le_of_diag_offdiag hq1 GBB hGBB_psd (n : ℝ) 2 (by norm_num)
      (by exact_mod_cast (show 2 < n by omega))
    · intro i; exact gramReal_diag hM (eB i).1
    · intro i j _
      have hi : negCount (eB i).1 % 2 = 1 := (Finset.mem_filter.mp (eB i).2).2
      have hj : negCount (eB j).1 % 2 = 1 := (Finset.mem_filter.mp (eB j).2).2
      exact hsame_ge2 (eB i).1 (eB j).1 (hi.trans hj.symm)
  have hquad : ((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2) ≤
      ((2 * n - 2 : ℕ) : ℝ) ^ 2 := by
    have hp_c : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1]; simp
    have hq_c : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1]; simp
    have hpq_c : (p : ℝ) + (q : ℝ) = (n : ℝ) := by exact_mod_cast hpq
    have h2n : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    nlinarith [sq_nonneg ((p : ℝ) - (q : ℝ))]
  have hpow_combine : ((n : ℝ) - 2) ^ (p - 1) * ((n : ℝ) - 2) ^ (q - 1) =
      (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by
    have hsub : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
    rw [hsub, ← pow_add, ← pow_mul]
    congr 1; omega
  have hGAA_nn : 0 ≤ GAA.det := hGAA_psd.det_nonneg
  have hGBB_nn : 0 ≤ GBB.det := hGBB_psd.det_nonneg
  calc (Matrix.fromBlocks GAA GAB GABᵀ GBB).det
      ≤ GAA.det * GBB.det := hfisch
    _ ≤ (((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (p - 1)) *
        (((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) - 2) ^ (q - 1)) :=
          mul_le_mul hGAA_det hGBB_det hGBB_nn (hGAA_nn.trans hGAA_det)
    _ = (((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2)) *
        (((n : ℝ) - 2) ^ (p - 1) * ((n : ℝ) - 2) ^ (q - 1)) := by ring
    _ = (((n : ℝ) + ((p - 1 : ℕ) : ℝ) * 2) * ((n : ℝ) + ((q - 1 : ℕ) : ℝ) * 2)) *
        (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by rw [hpow_combine]
    _ ≤ ((2 * n - 2 : ℕ) : ℝ) ^ 2 * (((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
    _ = (((2 * n - 2 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) ^ ((n - 2) / 2)) ^ 2 := by ring

/-! ## Part 4: Concrete Upper Bound Certificates -/

/-- `D(1) ≤ 1` (Hadamard 1893). -/
public theorem upper_1 : UpperBound 1 1 := by
  intro M hM
  simp only [Matrix.det_fin_one]
  rcases hM 0 0 with h | h <;> simp [h]

/-- `D(2) ≤ 2` (Hadamard 1893). -/
public theorem upper_2 : UpperBound 2 2 := by
  apply upperBound_of_sq_lt
  intro M hM
  have h := hadamard_sq_le (by omega) M hM
  norm_num at h ⊢
  linarith

/-- `D(3) ≤ 4` (Williamson 1946): `(det M)^2 ≤ 20` by Barba's bound and `4 ∣ det M`. -/
public theorem upper_3 : UpperBound 3 4 := by
  intro M hM
  have hsq := barba_sq_le (n := 3) (by omega) ⟨1, rfl⟩ M hM
  have hsq20 : M.det ^ 2 ≤ 20 := by norm_num at hsq; exact hsq
  -- Subtracting M i 0 * row 0 from rows 1 and 2 makes entries even, so 4 ∣ det M
  have hdvd : (4 : ℤ) ∣ M.det := by
    have hdet : M.det =
        M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
        M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
        M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
      simp [Matrix.det_fin_three]
      ring
    rw [hdet]
    have hpair : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → a ≡ b [ZMOD 2] := by
      rintro a b (rfl | rfl) (rfl | rfl) <;> decide
    have hmod4 : ∀ x : ℤ, (x = 1 ∨ x = -1) → x * x = 1 := by
      rintro x (rfl | rfl) <;> rfl
    -- Rewrite using M i j = 1 - 2 * b_{ij} where b_{ij} ∈ {0, 1}:
    -- det M = 4 * ((b11 - b01)*(b22 - b02) - (b12 - b02)*(b21 - b01)) when col 0 is 1
    -- Even simpler: normalize by multiplying by M 0 0 * M 1 0 * M 2 0 = ±1
    set c0 := M 0 0
    set c1 := M 1 0
    set c2 := M 2 0
    have hc0 : c0 * c0 = 1 := hmod4 _ (hM 0 0)
    have hc1 : c1 * c1 = 1 := hmod4 _ (hM 1 0)
    have hc2 : c2 * c2 = 1 := hmod4 _ (hM 2 0)
    set a1 := c0 * M 0 1
    set a2 := c0 * M 0 2
    set b1 := c1 * M 1 1
    set b2 := c1 * M 1 2
    set d1 := c2 * M 2 1
    set d2 := c2 * M 2 2
    have hfact : c0 * c1 * c2 *
        (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
         M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
         M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)) =
        (b1 - a1) * (d2 - a2) - (b2 - a2) * (d1 - a1) := by
      simp only [a1, a2, b1, b2, d1, d2]
      calc c0 * c1 * c2 *
            (c0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
             M 0 1 * (c1 * M 2 2 - M 1 2 * c2) +
             M 0 2 * (c1 * M 2 1 - M 1 1 * c2))
          = (c0 * c0) * (c1 * M 1 1 * (c2 * M 2 2) - c1 * M 1 2 * (c2 * M 2 1)) -
            (c1 * c1) * (c0 * M 0 1 * (c2 * M 2 2)) +
            (c2 * c2) * (c0 * M 0 1 * (c1 * M 1 2)) +
            (c1 * c1) * (c0 * M 0 2 * (c2 * M 2 1)) -
            (c2 * c2) * (c0 * M 0 2 * (c1 * M 1 1)) := by ring
        _ = (c1 * M 1 1 - c0 * M 0 1) * (c2 * M 2 2 - c0 * M 0 2) -
            (c1 * M 1 2 - c0 * M 0 2) * (c2 * M 2 1 - c0 * M 0 1) := by
          rw [hc0, hc1, hc2]; ring
    have heven : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (2 : ℤ) ∣ (x - y) := by
      rintro x y (rfl | rfl) (rfl | rfl) <;> decide
    have hsign_mul : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
        (x * y = 1 ∨ x * y = -1) := by
      rintro x y (rfl | rfl) (rfl | rfl) <;> decide
    have h4_prod : (4 : ℤ) ∣ ((b1 - a1) * (d2 - a2) - (b2 - a2) * (d1 - a1)) := by
      obtain ⟨k1, hk1⟩ := heven b1 a1 (hsign_mul _ _ (hM 1 0) (hM 1 1)) (hsign_mul _ _ (hM 0 0) (hM 0 1))
      obtain ⟨k2, hk2⟩ := heven d2 a2 (hsign_mul _ _ (hM 2 0) (hM 2 2)) (hsign_mul _ _ (hM 0 0) (hM 0 2))
      obtain ⟨k3, hk3⟩ := heven b2 a2 (hsign_mul _ _ (hM 1 0) (hM 1 2)) (hsign_mul _ _ (hM 0 0) (hM 0 2))
      obtain ⟨k4, hk4⟩ := heven d1 a1 (hsign_mul _ _ (hM 2 0) (hM 2 1)) (hsign_mul _ _ (hM 0 0) (hM 0 1))
      refine ⟨k1 * k2 - k3 * k4, ?_⟩
      rw [hk1, hk2, hk3, hk4]; ring
    rw [← hfact] at h4_prod
    have hunit : (c0 * c1 * c2) * (c0 * c1 * c2) = 1 := by
      calc (c0 * c1 * c2) * (c0 * c1 * c2) = (c0 * c0) * (c1 * c1) * (c2 * c2) := by ring
        _ = 1 := by rw [hc0, hc1, hc2]; ring
    obtain ⟨k, hk⟩ := h4_prod
    refine ⟨c0 * c1 * c2 * k, ?_⟩
    calc M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
          M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
          M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)
        = (c0 * c1 * c2) * ((c0 * c1 * c2) *
          (M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
           M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
           M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0))) := by
            rw [← mul_assoc, hunit, one_mul]
      _ = (c0 * c1 * c2) * (4 * k) := by rw [hk]
      _ = 4 * (c0 * c1 * c2 * k) := by ring
  obtain ⟨k, hk⟩ := hdvd
  rw [hk] at hsq20 ⊢
  have hk_le : |k| ≤ 1 := by nlinarith [sq_abs k]
  rw [abs_mul]
  have h4 : |(4 : ℤ)| = 4 := by norm_num
  rw [h4]
  norm_num
  linarith

private lemma ehlich_wojtas_upperBound_eq {n D : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2)
    (hD : (2 * n - 2) * (n - 2) ^ ((n - 2) / 2) = D) : UpperBound n D :=
  hD ▸ ehlich_wojtas_upperBound hn hmod

/-- Any `n × n` `±1` matrix (`n ≥ 1`) has determinant divisible by `2^(n - 1)`. -/
theorem two_pow_dvd_det {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : IsSignMatrix M) : ((2 : ℤ) ^ (n - 1)) ∣ M.det := by
  have : NeZero n := ⟨by omega⟩
  -- Normalize column 0 to all `+1` by multiplying row `i` by `M i 0 ∈ {±1}`
  let S : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i => M i 0)
  let N : Matrix (Fin n) (Fin n) ℤ := S * M
  have hS_sq : S.det * S.det = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rcases hM i 0 with h | h <;> simp [h]
  have hN_apply : ∀ i j, N i j = M i 0 * M i j := by
    intro i j
    simp [N, S, Matrix.diagonal_mul]
  have hN_sign : IsSignMatrix N := by
    intro i j
    rw [hN_apply]
    rcases hM i 0 with hi | hi <;> rcases hM i j with hj | hj <;> simp [hi, hj]
  -- Lower-triangular row operation matrix subtracting row 0 from rows i ≠ 0
  let E : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
  have hE_lt : E.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact Nat.not_lt_zero i.val hij
    simp [E, hne, hj0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_lt]
    apply Finset.prod_eq_one
    intro i _
    simp [E]
  -- Factor `E * N = W * B` where `W = diag(1, 2, ..., 2)`
  let W : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal (fun i : Fin n => if i = 0 then (1 : ℤ) else 2)
  let B : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if i = 0 then N 0 j else (N i j - N 0 j) / 2
  have hEN_eq : E * N = W * B := by
    ext i j
    rw [Matrix.mul_apply]
    have hWB : (W * B) i j = (if i = 0 then (1 : ℤ) else 2) * B i j := by
      simp [W, Matrix.diagonal_mul]
    rw [hWB]
    simp only [B, Matrix.of_apply]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ite_true, one_mul]
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [E]
      · intro k _ hk0
        simp [E, hk0.symm, hk0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · simp only [hi0, ite_false]
      have hsum : ∑ k : Fin n, E i k * N k j = N i j - N 0 j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hEi : E i i = 1 := by simp [E]
        rw [hEi, one_mul]
        have h0_mem : (0 : Fin n) ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ 0⟩
        rw [← Finset.add_sum_erase _ _ h0_mem]
        have hE0 : E i 0 = -1 := by simp [E, hi0]
        rw [hE0, neg_one_mul]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase 0, E i k * N k j = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [E, hki.symm, hk0]
        rw [hrest, add_zero]
        ring
      rw [hsum]
      have heven : (2 : ℤ) ∣ (N i j - N 0 j) := by
        rcases hN_sign i j with h1 | h1 <;> rcases hN_sign 0 j with h2 | h2 <;>
          simp [h1, h2]
      exact (Int.mul_ediv_cancel' heven).symm
  have hW_det : W.det = (2 : ℤ) ^ (n - 1) := by
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin n))]
    simp only [ite_true, one_mul]
    have hprod : ∏ i ∈ Finset.univ.erase (0 : Fin n), (if i = 0 then (1 : ℤ) else 2) =
        ∏ _i ∈ Finset.univ.erase (0 : Fin n), (2 : ℤ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    rw [hprod, Finset.prod_const]
    have hcard : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by simp
    rw [hcard]
  have hdet_eq : S.det * M.det = (2 : ℤ) ^ (n - 1) * B.det := by
    calc S.det * M.det = N.det := by rw [← Matrix.det_mul]
      _ = E.det * N.det := by rw [hE_det, one_mul]
      _ = (E * N).det := (Matrix.det_mul E N).symm
      _ = (W * B).det := by rw [hEN_eq]
      _ = W.det * B.det := Matrix.det_mul W B
      _ = (2 : ℤ) ^ (n - 1) * B.det := by rw [hW_det]
  refine ⟨S.det * B.det, ?_⟩
  calc M.det = (S.det * S.det) * M.det := by rw [hS_sq, one_mul]
    _ = S.det * (S.det * M.det) := by ring
    _ = S.det * ((2 : ℤ) ^ (n - 1) * B.det) := by rw [hdet_eq]
    _ = (2 : ℤ) ^ (n - 1) * (S.det * B.det) := by ring

/-- Reduced Barba upper bound for `n = 4 * m + 1` (`m ≥ 1`): combines
`barba_sq_le` with `2^(n - 1) ∣ det M` to certify `D(n) ≤ 2^(n - 1) * q`
whenever `(2 * n - 1) * m^(4 * m) < (q + 1)^2`. -/
private lemma barba_reduced_upperBound {m q D : ℕ} (hm : 1 ≤ m)
    (hcheck : (8 * m + 1) * m ^ (4 * m) < (q + 1) ^ 2)
    (hD : 2 ^ (4 * m) * q = D) :
    UpperBound (4 * m + 1) D := by
  intro M hM
  have hbarba := barba_sq_le (n := 4 * m + 1) (by omega) ⟨2 * m, by omega⟩ M hM
  have hdvd := two_pow_dvd_det (n := 4 * m + 1) (by omega) M hM
  simp only [Nat.add_sub_cancel] at hbarba hdvd
  obtain ⟨k, hk⟩ := hdvd
  have h2m_pos : (0 : ℤ) < ((2 : ℤ) ^ (4 * m)) ^ 2 := by positivity
  have hbarba' : ((2 : ℤ) ^ (4 * m)) ^ 2 * k ^ 2 ≤
      ((2 : ℤ) ^ (4 * m)) ^ 2 * (((8 * m + 1 : ℕ) : ℤ) * (m : ℤ) ^ (4 * m)) := by
    have h1 : (M.det : ℤ) ^ 2 = ((2 : ℤ) ^ (4 * m)) ^ 2 * k ^ 2 := by rw [hk]; ring
    have h2 : ((2 * (4 * m + 1) - 1 : ℕ) : ℤ) * ((4 * m : ℕ) : ℤ) ^ (4 * m) =
        ((2 : ℤ) ^ (4 * m)) ^ 2 * (((8 * m + 1 : ℕ) : ℤ) * (m : ℤ) ^ (4 * m)) := by
      have h8 : 2 * (4 * m + 1) - 1 = 8 * m + 1 := by omega
      rw [h8]
      have h4m : ((4 * m : ℕ) : ℤ) ^ (4 * m) = ((2 : ℤ) ^ (4 * m)) ^ 2 * (m : ℤ) ^ (4 * m) := by
        have : ((4 * m : ℕ) : ℤ) = (2 * 2) * (m : ℤ) := by push_cast; ring
        rw [this, mul_pow, mul_pow]
        ring
      rw [h4m]; ring
    linarith
  have hk_sq : k ^ 2 ≤ ((8 * m + 1 : ℕ) : ℤ) * (m : ℤ) ^ (4 * m) :=
    le_of_mul_le_mul_left hbarba' h2m_pos
  have hcheck_z : ((8 * m + 1 : ℕ) : ℤ) * (m : ℤ) ^ (4 * m) < ((q + 1 : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast hcheck
  have hk_abs : |k| ≤ (q : ℤ) := by
    have hlt : |k| < ((q + 1 : ℕ) : ℤ) := by
      by_contra hge
      push Not at hge
      have hq1_nn : (0 : ℤ) ≤ ((q + 1 : ℕ) : ℤ) := by positivity
      have : ((q + 1 : ℕ) : ℤ) ^ 2 ≤ |k| ^ 2 := by nlinarith
      rw [sq_abs] at this
      linarith
    omega
  rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (4 * m)), ← hD]
  have hD_cast : (((2 ^ (4 * m) * q : ℕ) : ℤ)) = (2 : ℤ) ^ (4 * m) * (q : ℤ) := by push_cast; rfl
  rw [hD_cast]
  exact mul_le_mul_of_nonneg_left hk_abs (by positivity)

-- Barba (1933) exact integer bounds (where 2n - 1 is a perfect square)
public theorem upper_5 : UpperBound 5 48 :=
  barba_upperBound (by omega) ⟨2, rfl⟩ (by norm_num)

public theorem upper_13 : UpperBound 13 14929920 :=
  barba_upperBound (by omega) ⟨6, rfl⟩ (by norm_num)

public theorem upper_25 : UpperBound 25 255642432052396032 :=
  barba_upperBound (by omega) ⟨12, rfl⟩ (by norm_num)

public theorem upper_41 : UpperBound 41 989560464998400000000000000000000 :=
  barba_upperBound (by omega) ⟨20, rfl⟩ (by norm_num)

public theorem upper_61 : UpperBound 61 2431813116928066936897536000000000000000000000000000000 :=
  barba_upperBound (by omega) ⟨30, rfl⟩ (by norm_num)

public theorem upper_85 : UpperBound 85 8583676999038233456242721218021005388734586755668732299814395925856854624622870528 :=
  barba_upperBound (by omega) ⟨42, rfl⟩ (by norm_num)

public theorem upper_113 : UpperBound 113 85565861753145827227455786406577138175106414791831992801297715026520935558180955430593194595671625315654612277002240 :=
  barba_upperBound (by omega) ⟨56, rfl⟩ (by norm_num)

-- Ehlich–Wojtas (1964) exact bounds for n ≡ 2 (mod 4)
public theorem upper_6 : UpperBound 6 160 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_10 : UpperBound 10 73728 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_14 : UpperBound 14 77635584 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_18 : UpperBound 18 146028888064 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_26 : UpperBound 26 1826017371802828800 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_30 : UpperBound 30 10559428950136666980352 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_34 : UpperBound 34 79789104094565525530607616 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_38 : UpperBound 38 763267435088299630416724230144 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_42 : UpperBound 42 9015995347763200000000000000000000 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_46 : UpperBound 46 128884708056622999182028644538373898240 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_50 : UpperBound 50 2192884575084211608890805845406820092346368 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_54 : UpperBound 54 43791800317641076450467133126089881594242269184 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_58 : UpperBound 58 1014307431684176863024195831171585310498632419508224 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_62 : UpperBound 62 26971018205929469663772672000000000000000000000000000000 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_66 : UpperBound 66 816023225600268499298652625016996634093306207780324486676480 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_70 : UpperBound 70 27872897544410573415780530909147251003775233256588778499957850112 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_74 : UpperBound 74 1067389010938171679876635228267395577694360463618903838889375239766016 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_78 : UpperBound 78 45544635164429653675574948342897279909942892330180475021212090518474850304 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_82 : UpperBound 82 2153349353171563714104167437654158213120000000000000000000000000000000000000000 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_86 : UpperBound 86 112248083833576899043174046697197762775759980651052653151419023645820406629683691520 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_90 : UpperBound 90 6421811845759195598234679438496637175508399958810022627456920008104996494159246899806208 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_94 : UpperBound 94 401562363862828212484866619434427848424345006148489167852659465237873181741533230553611894784 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_98 : UpperBound 98 27341410528727748316373062414583623935088280689773729500601071192293511337090743714157084366864384 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_102 : UpperBound 102 2020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_106 : UpperBound 106 161418362854026917829729576111220940323266386614855253348662363998926541839036766239515503509141317862031360 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_110 : UpperBound 110 13910389474637859904373839470913703326903976078893552061184672915708840634581943408972007193273920782720064028672 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_114 : UpperBound 114 1289192317080730463560333848525762215171603316196935358206218906399582095743259728487604131908119154755862824973500416 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

public theorem upper_118 : UpperBound 118 128167889377856750634150039187227539216855242672476104215616455976698171993764920698581244309942257656929617677867720638464 :=
  ehlich_wojtas_upperBound_eq (by omega) (by omega) (by norm_num)

-- Reduced Barba (1933) integer bounds for n ≡ 1 (mod 4) where 2n - 1 is non-square:
-- D(n) ≤ 2^(n - 1) * ⌊√(2n - 1) * ((n - 1)/4)^((n - 1)/2)⌋
public theorem upper_65 : UpperBound 65 71294170865049604126628997667558101807922424198377991307264 :=
  barba_reduced_upperBound (m := 16) (q := 3864864746871976787784893100070865923179) (by omega) (by norm_num) (by norm_num)

public theorem upper_69 : UpperBound 69 2364086242025794902892194483218602202569373208312675758958968832 :=
  barba_reduced_upperBound (m := 17) (q := 8009835748585808958193081163381165562565647) (by omega) (by norm_num) (by norm_num)

public theorem upper_73 : UpperBound 73 88034696764216152620140476175316729100454443677347741029890300837888 :=
  barba_reduced_upperBound (m := 18) (q := 18642072165208156283939120099711127788045940803) (by omega) (by norm_num) (by norm_num)

public theorem upper_77 : UpperBound 77 3658156002529165507473548025849852073904064939064319837800948926456528896 :=
  barba_reduced_upperBound (m := 19) (q := 48415291567785762891469623762317154868949672727536) (by omega) (by norm_num) (by norm_num)

public theorem upper_81 : UpperBound 81 168660124934532132897461827859446292542670246276127495275341051191515399847936 :=
  barba_reduced_upperBound (m := 20) (q := 139512385456616466359853414623514804594808621608298761) (by omega) (by norm_num) (by norm_num)

public theorem upper_89 : UpperBound 89 479981178573604127283410950310536248749322336924627278908749546586298902484660449705984 :=
  barba_reduced_upperBound (m := 22) (q := 1550902833228273532111783072940387937959936535814191985307089) (by omega) (by norm_num) (by norm_num)

public theorem upper_93 : UpperBound 93 29364723922034135794089666366626219657077790731522918820807772470442781936340777354898964480 :=
  barba_reduced_upperBound (m := 23) (q := 5930158769843442803928117026543593755076952681744534737191614380) (by omega) (by norm_num) (by norm_num)

public theorem upper_97 : UpperBound 97 1957933063726306230092931299701784831762469491802232837731220529859861649966410192883389212655616 :=
  barba_reduced_upperBound (m := 24) (q := 24712589584212526820283455301262758443166339861083288450859990766981) (by omega) (by norm_num) (by norm_num)

public theorem upper_101 : UpperBound 101 141774468787578252029556185427085779261122845242959254781838386206672517949036974079937290044725788672 :=
  barba_reduced_upperBound (m := 25) (q := 111840335784997063962385208871794576256412969447446845126128846042964172) (by omega) (by norm_num) (by norm_num)

public theorem upper_105 : UpperBound 105 11112372386104743116791606369826384751549084383784139492072407636050774969908309133498939576597161604808704 :=
  barba_reduced_upperBound (m := 26) (q := 547882258728472660210324664501712688349467880552241675318385825994770342169) (by omega) (by norm_num) (by norm_num)

public theorem upper_109 : UpperBound 109 939967122060674702510670206860377606325268700724924806630285613728106760683063148027955349453076919502266957824 :=
  barba_reduced_upperBound (m := 27) (q := 2896497323385832583622927428277996632836928103583147613858951575196511441468179) (by omega) (by norm_num) (by norm_num)

public theorem upper_117 : UpperBound 117 8360674884643945808289898533479411256716374203436116630664513191754600260258409886499207058651752361312706432654521663488 :=
  barba_reduced_upperBound (m := 29) (q := 100637963222637963009859920958577753795295722943327423237910285617343105697857847003583) (by omega) (by norm_num) (by norm_num)

end LeapsInBounds.Proofs.HadamardMaxdetUpper
