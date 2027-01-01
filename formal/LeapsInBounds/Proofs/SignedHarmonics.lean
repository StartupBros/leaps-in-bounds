import LeapsInBounds.Statements.Autocorrelation
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # A finite harmonic test for the signed third autocorrelation constant

On the support of the input, a translated cosine expansion reconstructs its
mass. Its untranslated version controls a weighted sum of the squared real
Fourier coefficients using the same nonnegative deficit at every frequency.
All expansions below are finite with explicit errors. The argument uses only
a one-sided upper bound on the autoconvolution.

The resulting bound 111/92 improves our earlier elementary certificate 68/59.
It is weaker than T. S. Tomar’s 4/3, which uses a large external certificate.
Prepared with OpenAI Codex (GPT-6.3 Astra).
-/

noncomputable section
open MeasureTheory Set LeapsInBounds.Autocorrelation
open scoped Real ComplexConjugate
namespace LeapsInBounds.Proofs.SignedHarmonics

set_option maxHeartbeats 800000

/- A finite cosine expansion with an explicit uniform remainder. -/
private def eps (n : ℕ) : ℝ := 1 / (2*(n:ℝ) + 1)
private def w (n : ℕ) := eps n - eps (n+1)
private def m (n : ℕ) : ℝ := 2*((n:ℝ)+1)
private def B : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => B n x - w n * Real.cos (m n*x)
private def B' : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => B' n x + w n * (m n*Real.sin (m n*x))
private def cap (n : ℕ) := B n (π/2)

private lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

private lemma w_pos (n : ℕ) : 0 < w n := by
  unfold w eps
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

private lemma w_mono (n : ℕ) : w (n+1) ≤ w n := by
  have h (k : ℕ) : w k = 2 / ((2*(k:ℝ)+1)*(2*(k:ℝ)+3)) := by
    unfold w eps
    push_cast
    rw [show 2*((k:ℝ)+1)+1 = 2*k+3 by ring]
    field_simp
    ring
  rw [h,h]
  push_cast
  gcongr <;> linarith

private lemma B_deriv (n : ℕ) (x : ℝ) : HasDerivAt (B n) (B' n x) x := by
  induction n with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    have h := ih.sub ((((hasDerivAt_id' x).const_mul (m n)).cos).const_mul (w n))
    simpa only [show B (n+1) = fun y => B n y - w n * Real.cos (m n*y) by rfl,
      B',mul_one,neg_mul,mul_neg,sub_neg_eq_add,mul_comm (m n) (Real.sin _)] using! h

private lemma B_cross (n : ℕ) (x : ℝ) :
    B' n x * Real.sin x - B n x * Real.cos x =
      -eps n * Real.cos ((2*(n:ℝ)+1)*x) := by
  induction n with
  | zero => simp [B',B,eps]
  | succ n ih =>
    have hp : 0 < m n - 1 := by unfold m;linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm : 0 < m n + 1 := by unfold m;positivity
    have h0 : eps n = 1/(m n-1) := by unfold m eps; ring
    have h1 : eps (n+1) = 1/(m n+1) := by unfold m eps; push_cast;ring
    have low : (2*(n:ℝ)+1)*x = m n*x - x := by unfold m;ring
    have high : (2*((n+1:ℕ):ℝ)+1)*x = m n*x + x := by unfold m;push_cast;ring
    rw [low,Real.cos_sub,h0] at ih
    rw [B',B,high,Real.cos_add,w,h0,h1]
    have hId := sub_eq_zero.mpr ih
    rw [←sub_eq_zero]
    field_simp at hId ⊢
    linear_combination (m n+1) * hId

private def ratio (n : ℕ) (u x : ℝ) := (u * B n x - eps n * Real.cos x) / Real.sin x

private lemma ratio_mono (n : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
    MonotoneOn (ratio n u) (Ioo 0 π) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 π) :
      HasDerivAt (ratio n u)
        (eps n * (1-u*Real.cos ((2*(n:ℝ)+1)*x)) / Real.sin x ^ 2) x := by
    have h := (((B_deriv n x).const_mul u).sub
      ((Real.hasDerivAt_cos x).const_mul (eps n))).div (Real.hasDerivAt_sin x)
        (Real.sin_pos_of_mem_Ioo hx).ne'
    convert h using 1
    · rfl
    apply congrArg (fun z : ℝ => z / Real.sin x ^ 2)
    simp only [Pi.sub_apply]
    linear_combination -u * B_cross n x - eps n * Real.sin_sq_add_cos_sq x
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    apply div_nonneg _ (sq_nonneg _)
    apply mul_nonneg (eps_pos n).le
    apply sub_nonneg.mpr
    calc
      _ ≤ |u * Real.cos ((2*(n:ℝ)+1)*x)| := le_abs_self _
      _ ≤ 1*1 := by rw [abs_mul];gcongr; exact Real.abs_cos_le_one _
      _ = 1 := by norm_num

private lemma B_approx (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 π) :
    |B n x - cap n * Real.sin x| ≤ eps n := by
  have ep : 0 ≤ eps n := (eps_pos n).le
  have hedges : x = 0 ∨ x = π → B n x = eps n := by
    intro hs
    clear ep
    induction n with
    | zero => simp [B,eps]
    | succ n ih =>
      have ht : Real.cos (m n*x) = 1 := by
        rcases hs with h|h
        · simp [h]
        · rw [h, show m n*π = ((2*(n+1):ℕ):ℝ)*π by unfold m;push_cast;ring,
            Real.cos_nat_mul_pi,pow_mul]
          norm_num
      rw [B,ih,ht,mul_one,w]
      ring
  by_cases h : x = 0 ∨ x = π
  · rw [hedges h]
    rcases h with h|h <;> simp [h,abs_of_nonneg ep]
  have hi : x ∈ Ioo 0 π := ⟨lt_of_le_of_ne hx.1 (fun e => h (.inl e.symm)),
    lt_of_le_of_ne hx.2 (fun e => h (.inr e))⟩
  have hmid : π/2 ∈ Ioo 0 π := ⟨by positivity,by linarith [Real.pi_pos]⟩
  have pos := Real.sin_pos_of_mem_Ioo hi
  have hab := mul_le_mul_of_nonneg_left (Real.cos_le_one x) ep
  have hba := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) ep
  rcases le_total x (π/2) with a|a
  · have h1 (u : ℝ) (hu : |u| ≤ 1) :=
      ratio_mono n u hu hi hmid a
    have hp := h1 1 (by norm_num)
    have hn := h1 (-1) (by norm_num)
    simp only [ratio,Real.sin_pi_div_two,Real.cos_pi_div_two,mul_zero,sub_zero,div_one,
      div_le_iff₀ pos,one_mul,neg_one_mul] at hp hn
    unfold cap
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have h1 (u : ℝ) (hu : |u| ≤ 1) :=
      ratio_mono n u hu hmid hi a
    have hp := h1 1 (by norm_num)
    have hn := h1 (-1) (by norm_num)
    simp only [ratio,Real.sin_pi_div_two,Real.cos_pi_div_two,mul_zero,sub_zero,div_one,
      le_div_iff₀ pos,one_mul,neg_one_mul] at hp hn
    unfold cap
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma cap_step (n : ℕ) : cap (n+1) = cap n - w n * (-1:ℝ)^(n+1) := by
  unfold cap
  rw [B,show m n*(π/2) = ((n+1:ℕ):ℝ)*π by unfold m;push_cast;ring,Real.cos_nat_mul_pi]

private lemma cap_pos (n : ℕ) : 0 < cap n := by
  suffices eps n ≤ cap n from (eps_pos n).trans_le this
  induction n with
  | zero => simp [cap,B,eps]
  | succ n ih =>
    have hw : (-1:ℝ)^(n+1) ≤ 1 := by
      rw [←Real.cos_nat_mul_pi]
      exact Real.cos_le_one _
    rw [cap_step]
    have h := mul_le_mul_of_nonneg_left hw (w_pos n).le
    unfold w at *
    linarith

private lemma cap_upper (k : ℕ) : cap (2*k+21) ≤ 11/7 := by
  induction k with
  | zero =>
    change cap 21 ≤ 11/7
    iterate 21 rw [cap_step]
    norm_num [cap,B,w,eps]
  | succ k ih =>
    let n := 2*k+21
    have hodd : (-1:ℝ)^n = -1 := by
      unfold n
      rw [pow_add,pow_mul]
      norm_num
    have h : cap (n+2) ≤ cap n := by
      rw [cap_step,cap_step,pow_succ (-1:ℝ) (n+1),pow_succ (-1:ℝ) n,hodd]
      linarith [w_mono n]
    rw [show 2*(k+1)+21 = n+2 by unfold n;omega]
    exact h.trans ih

/- Every real Fourier coefficient is controlled by the same deficit. -/
private def J := Icc (-1/2:ℝ) (1/2)
private def freq (n : ℕ) : ℝ := 2*(n:ℝ)*π
private def phase (n : ℕ) (x : ℝ) := Complex.exp ((freq n:ℂ)*Complex.I*x)
private def wave (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℂ := phase n x * f x
private def R (n : ℕ) (f : ℝ → ℝ) := ∫ x, Real.cos (freq n*x)*f x
private def loss (n : ℕ) (D : ℝ → ℝ) := ∫ x in J, (1-Real.cos (freq n*x))*D x

private lemma phase_norm (n : ℕ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase,Complex.norm_exp]

private lemma phase_re (n : ℕ) (x : ℝ) : (phase n x).re = Real.cos (freq n*x) := by
  simp [phase,Complex.exp_re]

private lemma phase_cont (n : ℕ) : Continuous (phase n) := by unfold phase; fun_prop

private lemma wave_int {μ : Measure ℝ} (n : ℕ) {f : ℝ → ℝ} (hi : Integrable f μ) :
    Integrable (wave n f) μ := by
  exact (hi.ofReal (𝕜 := ℂ)).bdd_mul (phase_cont n).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => (phase_norm n x).le))

private lemma cos_int {μ : Measure ℝ} (n : ℕ) {f : ℝ → ℝ} (hi : Integrable f μ) :
    Integrable (fun x => Real.cos (freq n*x)*f x) μ := by
  apply hi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _)

private lemma loss_int (n : ℕ) {D : ℝ → ℝ} (hi : IntegrableOn D J) :
    IntegrableOn (fun x => (1-Real.cos (freq n*x))*D x) J := by
  simpa only [sub_mul,one_mul] using! hi.sub (cos_int n hi)

private lemma wave_re {μ : Measure ℝ} (n : ℕ) {f : ℝ → ℝ} (hi : Integrable f μ) :
    (∫ x, wave n f x ∂μ).re = ∫ x, Real.cos (freq n*x)*f x ∂μ := by
  have h : (∫ x, (wave n f x).re ∂μ) = (∫ x, wave n f x ∂μ).re :=
    integral_re (wave_int n hi)
  rw [←h]
  simp only [wave,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,phase_re]

private lemma flat_zero (n : ℕ) (hn : 0 < n) : (∫ x in J, phase n x) = 0 := by
  have hz : (freq n:ℂ)*Complex.I ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast (show 0 < freq n by unfold freq; positivity).ne'
  unfold phase J
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le
    (by norm_num : (-1/2:ℝ) ≤ 1/2),integral_exp_mul_complex hz]
  have hp : (freq n:ℂ)*Complex.I*((1/2:ℝ):ℂ) = (n:ℂ)*((π:ℂ)*Complex.I) := by
    unfold freq;push_cast;ring
  have hm : (freq n:ℂ)*Complex.I*((-1/2:ℝ):ℂ) = (n:ℂ)*(-((π:ℂ)*Complex.I)) := by
    unfold freq;push_cast;ring
  rw [hp,hm,Complex.exp_nat_mul,Complex.exp_nat_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  simp

private lemma wave_square (n : ℕ) {f : ℝ → ℝ} (hi : Integrable f) :
    (∫ x, wave n f x)^2 = ∫ x, wave n (autoconv f) x := by
  have hsq := integral_convolution (ContinuousLinearMap.mul ℝ ℂ)
    (wave_int n hi) (wave_int n hi)
  simp only [ContinuousLinearMap.mul_apply'] at hsq
  rw [sq,←hsq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave,phase,autoconv,convolution,ContinuousLinearMap.mul_apply',
    ←integral_complex_ofReal,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [show (freq n:ℂ)*Complex.I*(x:ℂ) =
    (freq n:ℂ)*Complex.I*(y:ℂ) + (freq n:ℂ)*Complex.I*((x-y:ℝ):ℂ) by
    push_cast;ring,Complex.exp_add]
  push_cast
  ring

private lemma int_autoconv {f : ℝ → ℝ} (hi : Integrable f) (h1 : ∫ x, f x = 1) :
    Integrable (autoconv f) ∧ (∫ t, autoconv f t) = 1 := by
  have h : autoconv f = convolution f f (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext t
    simp only [autoconv, convolution, ContinuousLinearMap.mul_apply']
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ => mul_comm _ _)
  rw [h]
  exact ⟨hi.integrable_convolution _ hi, by
    rw [integral_convolution _ hi hi, h1,ContinuousLinearMap.mul_apply',one_mul]⟩

private lemma support_autoconv {f : ℝ → ℝ}
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0)
    (t : ℝ) (ht : t ∉ J) : autoconv f t = 0 := by
  have hz : (fun x => f (t-x)*f x) = (fun _ => (0:ℝ)) := by
    funext x
    by_cases h : x ∈ Icc (-1/4:ℝ) (1/4)
    · have ht' : t-x ∉ Icc (-1/4:ℝ) (1/4) := by
        intro hx
        apply ht
        exact ⟨by linarith [h.1,hx.1],by linarith [h.2,hx.2]⟩
      rw [hs _ ht',zero_mul]
    · rw [hs x h,mul_zero]
  simp [autoconv,hz]

private lemma fourier_bound {f D : ℝ → ℝ} {c : ℝ} (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0)
    (hg : Integrable (autoconv f))
    (hD : ∀ x, D x = c - autoconv f x) (hiD : IntegrableOn D J)
    (hp : ∀ x ∈ J, 0 ≤ D x) (n : ℕ) (hn : 0 < n) :
    2 * R n f ^ 2 ≤ loss n D := by
  have h0 : ∀ x, x ∉ J → wave n (autoconv f) x = 0 := by
    intro x hx
    simp [wave,support_autoconv hs x hx]
  have h1 : wave n D = fun x => (c:ℂ)*phase n x-wave n (autoconv f) x := by
    funext x
    simp only [wave,hD]
    push_cast
    ring
  let z := ∫ x, wave n f x
  have h2 : (∫ x in J, wave n D x) = -(z^2) := by
    unfold z
    have hE : IntegrableOn (fun x => (c:ℂ)*phase n x) J :=
      (phase_cont n).integrableOn_Icc.const_mul _
    simp only [h1]
    rw [integral_sub hE
      (wave_int n hg).integrableOn,integral_const_mul,flat_zero n hn,mul_zero,
      zero_sub,setIntegral_eq_integral_of_forall_compl_eq_zero h0,wave_square n hi]
  have h3 : ‖z‖^2 ≤ ∫ x in J, D x := by
    rw [←norm_pow,←norm_neg,←h2]
    apply norm_integral_le_of_norm_le hiD
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with x hx
    simp [wave,phase_norm,Real.norm_eq_abs,abs_of_nonneg (hp x hx)]
  have h4 : loss n D = (∫ x in J, D x) - (-(z^2)).re := by
    unfold loss
    simp only [sub_mul,one_mul]
    rw [integral_sub hiD (cos_int n hiD),←h2,wave_re n hiD]
  have hz : R n f = z.re := (wave_re n hi).symm
  rw [hz,h4,Complex.neg_re,sq z,Complex.mul_re]
  rw [Complex.sq_norm,Complex.normSq_apply] at h3
  linarith

/- The translated and untranslated expansions play complementary roles. -/
private def Q (n : ℕ) (x : ℝ) := 1 - B n (π/2 + freq 1*x)
private def P (n : ℕ) (x : ℝ) := B n |freq 1*x| - eps n

private lemma Q_step (n : ℕ) (x : ℝ) :
    Q (n+1) x = Q n x + w n * ((-1:ℝ)^(n+1)) * Real.cos (freq (2*(n+1))*x) := by
  have h : m n * (π/2 + freq 1*x) = freq (2*(n+1))*x + ((n+1:ℕ):ℝ)*π := by
    unfold freq m
    push_cast
    ring
  unfold Q
  rw [B,h,Real.cos_add_nat_mul_pi]
  ring

private lemma P_step (n : ℕ) (x : ℝ) :
    P (n+1) x = P n x + w n * (1-Real.cos (freq (2*(n+1))*x)) := by
  have h : m n * |freq 1*x| = |freq (2*(n+1))*x| := by
    rw [←abs_of_nonneg (show 0 ≤ m n by unfold m; positivity),←abs_mul]
    congr 1
    unfold m freq
    push_cast
    ring
  unfold P
  rw [B,h,Real.cos_abs,w]
  ring

private lemma combined (n : ℕ) {f D : ℝ → ℝ} (hi : Integrable f) (hd : IntegrableOn D J)
    (hb : ∀ j, 0 < j → 2 * R j f ^ 2 ≤ loss j D) :
    Integrable (fun x => Q n x * f x) ∧
    IntegrableOn (fun x => P n x * D x) J ∧
    7/5 * (∫ x, Q n x * f x) ≤
      49/200*(1-eps n) + ∫ x in J, P n x * D x := by
  induction n with
  | zero => simp [Q,P,B,eps]
  | succ n ih =>
    obtain ⟨hq,hp,ht⟩ := ih
    let j := 2*(n+1)
    let r := (-1:ℝ)^(n+1)
    have hr : r^2 = 1 := by
      unfold r
      rw [←pow_mul,mul_comm,pow_mul]
      norm_num
    have hR : 7/5*r*R j f ≤ 49/200+loss j D := by
      have h := sq_nonneg (R j f-7/20*r)
      nlinarith only [h,hr,hb j (by unfold j; omega)]
    have hq' := (cos_int j hi).const_mul (w n * r)
    have hp' := (loss_int j hd).const_mul (w n)
    have qeq : (fun x => Q (n+1) x * f x) =
        fun x => Q n x*f x + (w n*r)*(Real.cos (freq j*x)*f x) := by
      funext x
      rw [Q_step,add_mul,mul_assoc (w n * _)]
    have peq : (fun x => P (n+1) x * D x) =
        fun x => P n x*D x + w n*((1-Real.cos (freq j*x))*D x) := by
      funext x
      rw [P_step,add_mul,mul_assoc (w n)]
    simp only [qeq,peq]
    refine ⟨hq.add hq',hp.add hp',?_⟩
    rw [integral_add hq hq',integral_add hp hp',integral_const_mul,integral_const_mul]
    have hw := mul_le_mul_of_nonneg_left hR (w_pos n).le
    unfold R loss at hw
    unfold w at hw ⊢
    linarith only [ht,hw]

private lemma Q_lower (n : ℕ) {f : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0)
    (hm : ∫ x, f x = 1) (hq : Integrable (fun x => Q n x * f x)) :
    1 - eps n * (∫ x, |f x|) ≤ (∫ x, Q n x*f x) + cap n * R 1 f := by
  have h := integral_mono (hi.sub (hi.abs.const_mul (eps n)))
    (hq.add ((cos_int 1 hi).const_mul (cap n))) (by
      intro x
      simp only [Pi.add_apply,Pi.sub_apply]
      by_cases hx : x ∈ Icc (-1/4:ℝ) (1/4)
      · have hx' : π/2 + freq 1*x ∈ Icc 0 π := by
          norm_num [freq,mem_Icc]
          constructor <;> nlinarith [Real.pi_pos,hx.1,hx.2]
        have hbx := B_approx n _ hx'
        rw [Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero] at hbx
        have hb := mul_le_mul_of_nonneg_right hbx (abs_nonneg (f x))
        rw [←abs_mul] at hb
        unfold Q
        linarith only [(le_abs_self _).trans hb]
      · simp [hs x hx])
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [integral_sub hi (hi.abs.const_mul _),integral_add hq ((cos_int 1 hi).const_mul _),
    integral_const_mul,integral_const_mul,hm] at h
  exact h

private lemma P_upper (n : ℕ) (x : ℝ) (hx : x ∈ J) :
    P n x + (133/156)*cap n*(1-Real.cos (freq 1*x)) ≤ cap n*(13/6) := by
  let y := |freq 1*x|
  have hy : y ∈ Icc 0 π := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    norm_num [freq]
    constructor <;> nlinarith [Real.pi_pos,hx.1,hx.2]
  have hp : P n x ≤ cap n*Real.sin y := by
    unfold P
    linarith only [(abs_le.mp (B_approx n _ hy)).2]
  have htrig : 156*Real.sin y - 133*Real.cos y ≤ 205 := by
    nlinarith only [Real.sin_sq_add_cos_sq y,sq_nonneg (205*Real.sin y-156),
      sq_nonneg (205*Real.cos y+133)]
  have hcos : Real.cos y = Real.cos (freq 1*x) := Real.cos_abs _
  rw [hcos] at htrig
  linarith only [hp,mul_le_mul_of_nonneg_left htrig (cap_pos n).le]

private lemma contradiction {f D : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0)
    (hm : ∫ x, f x = 1) (hd : IntegrableOn D J)
    (hD : ∀ x ∈ J, 0 ≤ D x) (hmD : (∫ x in J, D x) = 19/92)
    (hb : ∀ j, 0 < j → 2 * R j f ^ 2 ≤ loss j D) : False := by
  obtain ⟨k,hk⟩ := exists_nat_gt (10000 * (∫ x, |f x|))
  let n := 2*k+21
  have he : eps n * (∫ x, |f x|) < 1/20000 := by
    unfold eps n
    rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcap : cap n ≤ 11/7 := cap_upper k
  obtain ⟨hq,hp,ht⟩ := combined n hi hd hb
  have hlow := Q_lower n hi hs hm hq
  have hfirst : 7/5 * R 1 f ≤ 49/200 * (156/133) + (133/156)*loss 1 D := by
    nlinarith only [hb 1 (by decide),sq_nonneg (R 1 f - 7/20*(156/133))]
  have hg : (∫ x in J, P n x * D x) + (133/156)*cap n*loss 1 D ≤
      cap n * (13/6) * (19/92) := by
    let a := (133/156)*cap n
    have h := setIntegral_mono_on (hp.add ((loss_int 1 hd).const_mul a))
      (hd.const_mul (cap n * (13/6))) measurableSet_Icc (by
        intro x hx
        simp only [Pi.add_apply]
        have h' := mul_le_mul_of_nonneg_right (P_upper n x hx) (hD x hx)
        simpa only [add_mul,mul_assoc,a] using h')
    simp only [Pi.add_apply] at h
    rw [integral_add hp ((loss_int 1 hd).const_mul a),
      integral_const_mul,integral_const_mul,hmD] at h
    exact h
  linarith only [he,hcap,ht,hlow,hg,(eps_pos n).le,
    mul_le_mul_of_nonneg_left hfirst (cap_pos n).le]

/-- The argument actually bounds the one-sided supremum for integrable inputs. -/
theorem oneSided {f : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0)
    (hm : ∫ x, f x = 1) :
    ∃ t ∈ Icc (-1/2:ℝ) (1/2), 111/92 < autoconv f t := by
  by_contra h
  push Not at h
  obtain ⟨hg,hg1⟩ := int_autoconv hi hm
  let D := fun t => 111/92-autoconv f t
  have hiD : IntegrableOn D J := (integrableOn_const (by simp [J])).sub hg.integrableOn
  have hmD : (∫ t in J, D t) = 19/92 := by
    unfold D
    rw [integral_sub (integrableOn_const (by simp [J])) hg.integrableOn,
      setIntegral_const,setIntegral_eq_integral_of_forall_compl_eq_zero (support_autoconv hs),
      hg1]
    norm_num [J,Real.volume_real_Icc]
  have hp : ∀ t ∈ J, 0 ≤ D t := fun t ht => sub_nonneg.mpr (h t ht)
  exact contradiction hi hs hm hiD hp hmD
    (fourier_bound (c := 111/92) hi hs hg (fun _ => rfl) hiD hp)

/-- A lower bound independent of any auxiliary certificate. -/
theorem lower : SignedAutoconvolutionSupremum.RadicalLowerBound [(111, 1)] 92 := by
  intro f hf
  obtain ⟨_,hs,hm⟩ := hf
  have hi : Integrable f := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  have hr : radical [(111, 1)] 92 = (111/92 : ℝ) := by norm_num [radical]
  rw [hr]
  obtain ⟨t,_,ht⟩ := oneSided hi hs hm
  exact ⟨t,ht.le.trans (le_abs_self _)⟩

end LeapsInBounds.Proofs.SignedHarmonics
