import LeapsInBounds.Statements.Autocorrelation
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # An elementary contour lower bound for the signed third autocorrelation constant

For comparison, see V. Patankar’s contour proof for 1.152 (Tao’s [Pat2026c]).
This proof uses a half-turn and the intermediate value theorem to force a crossing.
The radius in the complex Laplace variable is 5/2. The bound 68/59 is weaker than
Tomar's 4/3, which uses a large certificate and also has a Lean proof.

Prepared with OpenAI Codex (GPT-6.3 Astra).
-/

noncomputable section
open MeasureTheory Set LeapsInBounds.Autocorrelation
open scoped Real ComplexConjugate
namespace LeapsInBounds.Proofs.SignedContour

set_option maxHeartbeats 800000

/- The error envelope after moving mass to an extreme interval. -/
private def envelope (u : ℝ) := 1 - (9/68)*u/4 + (9/68)^2*u^2/24

private def expUpper (u : ℝ) := 1+u+u^2/2+u^3/6+u^4/24+u^5/120+
  u^6/720+u^7/5040+u^8/40320+2*u^9/362880

private def trigLower (u : ℝ) :=
  let q := (5/2)^2 - u^2
  u^2+q+(u^4-q^2)/12+(u^6+q^3)/360+(u^8-q^4)/20160-
    4*(u^9+(5/2)*q^4)/362880

private def normUpper (u : ℝ) := (5/2)^2+4*(22/7)^2+
  4*(22/7)*(((5/2)^2-u^2)+(7/5)^2)/(2*(7/5))

/- Positivity by two Bernstein expansions of the degree-15 polynomial. -/
set_option maxHeartbeats 4000000 in
private theorem positiveGap (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 5/2) :
    normUpper u * expUpper u * (9/68)^2 * envelope u ^ 2 < trigLower u := by
  apply sub_pos.mp
  by_cases h : u ≤ 2
  · have : 0 ≤ 2-u := by linarith
    have identity : trigLower u - normUpper u * expUpper u * (9/68)^2 * envelope u ^ 2 =
        1/100 + (70404331021/1099665978163200*u^0*(2-u)^15 +
          1094066501501/1246288108584960*u^1*(2-u)^14 +
          498022938270185/88984970952966144*u^2*(2-u)^13 +
          83096685993546287/3781861265501061120*u^3*(2-u)^12 +
          20328464506623760397/342888754738762874880*u^4*(2-u)^11 +
          119478833684293975883/1028666264216288624640*u^5*(2-u)^10 +
          124984327117834410769/734761617297349017600*u^6*(2-u)^9 +
          5136792510607282123/27213393233235148800*u^7*(2-u)^8 +
          51117752273858808479/321458207567590195200*u^8*(2-u)^7 +
          453625633105456499053/4500414905946262732800*u^9*(2-u)^6 +
          141168558429668417051/3000276603964175155200*u^10*(2-u)^5 +
          484454329222745513/31144739833538150400*u^11*(2-u)^4 +
          3498965696827836763/1028666264216288624640*u^12*(2-u)^3 +
          5214659761268115467/12001106415856700620800*u^13*(2-u)^2 +
          12296328031141223/480044256634268024832*u^14*(2-u)^1 +
          3238916700847423/5143331321081443123200*u^15*(2-u)^0) := by
      unfold trigLower normUpper expUpper envelope
      ring
    rw [identity]
    positivity
  · have h1 : 0 ≤ u - 2 := by linarith
    have h2 : 0 ≤ 5/2 - u := by linarith
    have identity : trigLower u - normUpper u * expUpper u * (9/68)^2 * envelope u ^ 2 =
        1/100 + (3238916700847423/4790100568050*(u-2)^0*(5/2-u)^15 +
          5188044437395369/894152106036*(u-2)^1*(5/2-u)^14 +
          883612624865360273/44707605301800*(u-2)^2*(5/2-u)^13 +
          4291379763485866843/107298252724320*(u-2)^3*(5/2-u)^12 +
          157021015895041833329/1226265745420800*(u-2)^4*(5/2-u)^11 +
          11057134760212311520339/17167720435891200*(u-2)^5*(5/2-u)^10 +
          157751485272267833140787/68670881743564800*(u-2)^6*(5/2-u)^9 +
          739748480417639845790233/137341763487129600*(u-2)^7*(5/2-u)^8 +
          600481631407329833715587/68670881743564800*(u-2)^8*(5/2-u)^7 +
          22387313460681449148226871/2197468215794073600*(u-2)^9*(5/2-u)^6 +
          1519677898923372658044061/175797457263525888*(u-2)^10*(5/2-u)^5 +
          41785242984130878970607/7848100770693120*(u-2)^11*(5/2-u)^4 +
          130910819313471061762115479/56255186324328284160*(u-2)^12*(5/2-u)^3 +
          321643979773610383809307/468793219369402368*(u-2)^13*(5/2-u)^2 +
          135262214395071749003309/1103042869104476160*(u-2)^14*(5/2-u)^1 +
          1413741261806878260697013/140637965810820710400*(u-2)^15*(5/2-u)^0) := by
      unfold trigLower normUpper expUpper envelope
      ring
    rw [identity]
    positivity

private def T (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+
    x^6/720+x^7/5040+x^8/40320
private def C (y : ℝ) := 1-y^2/2+y^4/24-y^6/720+y^8/40320

private theorem exp_err (x : ℝ) (hx : |x| ≤ 5/2) :
    |Real.exp x - T x| ≤ |x|^9/362880*2 := by
  have h := Complex.exp_bound' (x := (x:ℂ)) (n := 9)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num; linarith)
  have k : (∑ m ∈ Finset.range 9, (x:ℂ)^m/(m.factorial:ℂ)) = (T x:ℂ) := by
    unfold T
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    push_cast
    norm_num [Nat.factorial]
  rw [k,←Complex.ofReal_exp,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem cos_err (x : ℝ) (hx : |x| ≤ 5/2) :
    Real.cos x - C x ≤ |x|^9/362880*2 := by
  have h := Complex.exp_bound' (x := (x:ℂ) * Complex.I) (n := 9)
    (by rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]; norm_num; linarith)
  have h' := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,mul_one] at h'
  have k : (∑ m ∈ Finset.range 9, ((x:ℂ)*Complex.I)^m/(m.factorial:ℂ)).re = C x := by
    unfold C
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow]
    norm_num [Nat.factorial, ← Complex.ofReal_pow]
    ring
  rw [k] at h'
  norm_num [Nat.factorial] at h'
  linarith

private theorem est_exp (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 5/2) : Real.exp u ≤ expUpper u := by
  have h := exp_err u (by simpa [abs_of_nonneg hu])
  rw [abs_of_nonneg hu] at h
  unfold expUpper
  unfold T at h
  linarith [(abs_le.mp h).2]

private theorem est_trig (u v : ℝ) (hu : 0 ≤ u) (hs : u^2+v^2=(5/2)^2) :
    trigLower u ≤ Real.exp u + Real.exp (-u) - 2 * Real.cos v := by
  have ub : |u| ≤ 5/2 := by nlinarith [sq_nonneg v, sq_abs u]
  have vb : |v| ≤ 5/2 := by nlinarith [sq_nonneg u,sq_abs v]
  have h := (abs_le.mp (exp_err u ub)).1
  have h' := (abs_le.mp (exp_err (-u) (by simpa using ub))).1
  rw [abs_neg,abs_of_nonneg hu] at h'
  rw [abs_of_nonneg hu] at h
  have hcos := cos_err v vb
  have hx : |v|^9 ≤ 5/2*(v^2)^4 := by
    calc
      _ = |v| * (|v|^2)^4 := by ring
      _ ≤ _ := by rw [sq_abs]; gcongr
  unfold T at h h'
  unfold C at hcos
  unfold trigLower
  rw [show (5/2 : ℝ)^2 - u^2 = v^2 by linarith]
  dsimp
  linarith

private def phase (t : ℝ) := Complex.exp (t * Complex.I)
private def ray (t : ℝ) : ℂ := (5/2) * phase t ^ 2
private def point (t : ℝ) : ℂ := ray t + 2 * (Real.pi : ℂ) * Complex.I

private lemma norm_ray (t : ℝ) : ‖ray t‖ = 5/2 := by
  simp [ray, norm_pow, phase, Complex.norm_exp_ofReal_mul_I]

private lemma im_point (t : ℝ) : 0 < (point t).im := by
  have hi := Complex.abs_im_le_norm (ray t)
  rw [norm_ray] at hi
  simp [point]
  linarith [(abs_le.mp hi).1,Real.pi_gt_d2]

private lemma antipode (p : ℝ → ℝ) (hp : Continuous p) (h : p π = -p 0) :
    ∃ t, p t = 0 := by
  rcases le_total 0 (p 0) with h0 | h0
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hp.continuousOn
      (show (0:ℝ) ∈ Icc (p π) (p 0) from ⟨by linarith, h0⟩)
    exact ⟨t, ht⟩
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le hp.continuousOn
      (show (0:ℝ) ∈ Icc (p 0) (p π) from ⟨h0,by linarith⟩)
    exact ⟨t, ht⟩

private def factor (z : ℂ) : ℂ := (1 - Complex.I) * ((‖z‖ : ℂ) - Complex.I * z)

private lemma factor_sq (z : ℂ) :
    (factor z)^2 = (4 * ((‖z‖ : ℂ) + (z.im : ℂ))) * (-z) := by
  have hn : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext <;> simp [factor, sq] <;> nlinarith [hn]

private lemma crossing (F : ℝ → ℂ) (hc : Continuous F) (hp : F π = F 0) :
    ∃ t : ℝ, ∃ d : ℝ, 0 ≤ d ∧ point t * F t ^ 2 = (d : ℂ) * ray t := by
  let Y := fun t => factor (point t) * F t
  let B := fun t => conj (phase t) * Y t
  have hB : Continuous (fun t => (B t).re) := by
    unfold B Y factor point ray phase
    fun_prop
  have yper : Y π = Y 0 := by
    simp [Y, point, ray, phase, hp, Complex.exp_pi_mul_I]
  obtain ⟨t, ht⟩ := antipode _ hB (by
    simp [B, yper, phase, Complex.exp_pi_mul_I])
  change (B t).re = 0 at ht
  have hphase : phase t * conj (phase t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [phase, Complex.norm_exp_ofReal_mul_I]
  have hY : Y t = phase t * ((B t).im * Complex.I) := by
    have hv := Complex.re_add_im (B t)
    rw [ht, Complex.ofReal_zero, zero_add] at hv
    rw [hv]
    change Y t = phase t * (conj (phase t) * Y t)
    rw [← mul_assoc,hphase,one_mul]
  have hpos : 0 < ‖point t‖ + (point t).im :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (im_point t)
  have sqY := congrArg (fun z : ℂ => z^2) hY
  change (factor (point t) * F t)^2 = (phase t * ((B t).im * Complex.I))^2 at sqY
  rw [mul_pow, factor_sq, mul_pow, mul_pow, Complex.I_sq] at sqY
  refine ⟨t, (B t).im ^ 2 / (4 * (‖point t‖ + (point t).im)) * (2/5), by positivity, ?_⟩
  have ne : (‖point t‖ : ℂ) + (point t).im ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [Complex.ofReal_mul,Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_ofNat,ray]
  field_simp
  linear_combination -sqY

private def jump (w : ℂ) := Complex.exp (w/2) - Complex.exp (-(w/2))

private lemma jump_parts (w : ℂ) :
    (jump w).re = (Real.exp (w.re/2) - Real.exp (-(w.re/2))) * Real.cos (w.im/2) ∧
    (jump w).im = (Real.exp (w.re/2) + Real.exp (-(w.re/2))) * Real.sin (w.im/2) := by
  simp only [jump, Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im,
    Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Real.cos_neg, Real.sin_neg]
  constructor <;> ring

private lemma jump_dot (w : ℂ) (hw : ‖w‖ = 5/2) :
    0 ≤ (jump w).re * w.re + (jump w).im * w.im := by
  rw [(jump_parts w).1,(jump_parts w).2]
  have h := Complex.abs_im_le_norm w
  rw [hw] at h
  obtain ⟨v1,v2⟩ := abs_le.mp h
  have hcos : 0 ≤ Real.cos (w.im/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_d2], by linarith [Real.pi_gt_d2]⟩
  apply add_nonneg
  · rw [mul_right_comm]
    apply mul_nonneg _ hcos
    rcases le_total 0 w.re with h1 | h1
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) h1
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))) h1
  · rw [mul_assoc]
    apply mul_nonneg (by positivity)
    rcases le_total 0 w.im with h1 | h1
    · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_gt_d2])) h1
    · have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(w.im/2) by linarith)
        (by linarith [Real.pi_gt_d2])
      rw [Real.sin_neg] at this
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h1

private lemma jump_norm (w : ℂ) :
    ‖jump w‖^2 = Real.exp |w.re| + Real.exp (-|w.re|) - 2 * Real.cos w.im := by
  rw [Complex.sq_norm, Complex.normSq_apply,(jump_parts w).1,(jump_parts w).2]
  have he : Real.exp |w.re| + Real.exp (-|w.re|) =
      Real.exp (w.re/2)^2 + Real.exp (-(w.re/2))^2 := by
    rw [sq,sq,←Real.exp_add,←Real.exp_add]
    rcases le_total 0 w.re with h | h
    · rw [abs_of_nonneg h,show w.re/2+w.re/2=w.re by ring,
        show -(w.re/2) + -(w.re/2) = -w.re by ring]
    · rw [abs_of_nonpos h, neg_neg,show w.re/2+w.re/2=w.re by ring,
        show -(w.re/2) + -(w.re/2) = -w.re by ring, add_comm]
  have hc := Real.cos_two_mul (w.im/2)
  rw [show 2*(w.im/2)=w.im by ring] at hc
  have pair : Real.exp (w.re/2)*Real.exp (-(w.re/2)) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [he,hc]
  linear_combination (Real.exp (w.re/2)^2 + Real.exp (-(w.re/2))^2 +
    2 * Real.exp (w.re/2)*Real.exp (-(w.re/2))) * Real.sin_sq_add_cos_sq (w.im/2)
    + (2-4*Real.cos (w.im/2)^2) * pair

private lemma circle_norm (t : ℝ) : |(ray t).re|^2 + (ray t).im^2 = (5/2)^2 := by
  rw [sq_abs, sq (ray t).re,sq (ray t).im, ←Complex.normSq_apply,
    Complex.normSq_eq_norm_sq,norm_ray]

private lemma point_upper (t : ℝ) : ‖point t‖^2 ≤ normUpper |(ray t).re| := by
  set v := (ray t).im
  have hh : π*v ≤ (22/7)*|v| := by
    calc
      π*v ≤ π*|v| := mul_le_mul_of_nonneg_left (le_abs_self v) Real.pi_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (abs_nonneg _)
  have hp : π^2 ≤ (22/7 : ℝ)^2 := by gcongr; linarith [Real.pi_lt_d4]
  have hh' : |v| ≤ (v^2+(7/5)^2)/(2*(7/5)) := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2*(7/5))]
    linarith only [sq_nonneg (|v|-7/5),sq_abs v]
  have hk := circle_norm t
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [point]
  unfold normUpper
  rw [sq_abs] at *
  dsimp [v] at hh hh'
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2*(7/5))] at hh'
  rw [show (2:ℝ)*(7/5) = 14/5 by norm_num,div_div_eq_mul_div]
  linarith

private theorem circle_gap (t : ℝ) :
    (‖point t‖ * (Real.exp (|(ray t).re|/2) * (9/59) * envelope |(ray t).re|)) ^ 2 <
    (68/59:ℝ)^2 * ‖jump (ray t)‖^2 := by
  let x := |(ray t).re|
  have hx : 0 ≤ x := abs_nonneg _
  have hx' : x ≤ 5/2 := (Complex.abs_re_le_norm _).trans_eq (norm_ray t)
  have e : Real.exp (x/2)^2 = Real.exp x := by
    rw [sq, ←Real.exp_add, show x/2+x/2=x by ring]
  have lower : trigLower x ≤ ‖jump (ray t)‖^2 := by
    rw [jump_norm]
    exact est_trig x _ hx (circle_norm t)
  have h : ‖point t‖^2 * Real.exp x ≤ normUpper x * expUpper x :=
    mul_le_mul (point_upper t) (est_exp x hx hx') (Real.exp_pos x).le
      (le_trans (sq_nonneg _) (point_upper t))
  have k := (mul_le_mul_of_nonneg_right h
    (show 0 ≤ (9/68:ℝ)^2 * envelope x ^ 2 by positivity))
  have k' : ‖point t‖^2 * Real.exp x * (9/68)^2 * envelope x^2 < ‖jump (ray t)‖^2 := by
    exact lt_of_le_of_lt (by simpa only [mul_assoc] using k)
      (lt_of_lt_of_le (positiveGap x hx hx') lower)
  change (‖point t‖ * (Real.exp (x/2) * (9/59) * envelope x)) ^ 2 < _
  rw [mul_pow, mul_pow, mul_pow, e]
  linarith only [k']

private theorem crossing_size (t d : ℝ) (hd : 0 ≤ d) :
    (68/59 : ℝ)^2 * ‖jump (ray t)‖^2 ≤
      ‖-(68/59:ℂ) * jump (ray t) - (d:ℂ) * ray t‖^2 := by
  have h := mul_nonneg hd (jump_dot (ray t) (norm_ray t))
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  norm_num
  linarith only [h,sq_nonneg (d*(ray t).re),sq_nonneg (d*(ray t).im)]

private def J := Icc (-1/2:ℝ) (1/2)
private def a : ℝ := 9/136
private def Q (u y : ℝ) := 1-u*y+u^2*y^2/2
private def bump (u y : ℝ) := max 0 (a-y) * (u-u^2*(a+y)/2)

private lemma exp_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 := by
  have p : 1+x+x^2/2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have q : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  linarith [mul_le_mul_of_nonneg_right p q,pow_nonneg hx 4]

private lemma weighted (u y h : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 5/2)
    (hy : 0 ≤ y) (hh : 0 ≤ h) (hh' : h ≤ 136/59) :
    Real.exp (-(u*y)) * h ≤ Q u a * h + (136/59)*bump u y := by
  rcases le_total y a with ha | ha
  · have hb : bump u y = Q u y - Q u a := by
      unfold bump Q
      rw [max_eq_right (by linarith : 0 ≤ a-y)]
      ring
    have ypos : 0 ≤ Q u y - Q u a := by
      rw [←hb]
      unfold bump
      have hc : 0 ≤ u-u^2*(a+y)/2 := by
        have hk : u*(a+y) ≤ 2 := by
          have := mul_le_mul hu' (show a+y ≤ 2*a by linarith)
            (by unfold a; positivity) (by norm_num)
          unfold a at this ⊢
          linarith
        linarith [mul_le_mul_of_nonneg_left hk hu]
      exact mul_nonneg (le_max_left _ _) hc
    have hq : Real.exp (-(u*y)) ≤ Q u y := by
      unfold Q
      linarith only [exp_quad (mul_nonneg hu hy)]
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_right hq hh,mul_le_mul_of_nonneg_right hh' ypos]
  · have hq : Real.exp (-(u*y)) ≤ Q u a := by
      apply le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ha hu)))
      unfold Q
      linarith only [exp_quad (mul_nonneg hu (show 0 ≤ a by unfold a; norm_num))]
    unfold bump
    rw [max_eq_left (by linarith : a-y ≤ 0),zero_mul,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right hq hh

private lemma bump_cont (u : ℝ) : Continuous (bump u) := by
  unfold bump
  fun_prop

private lemma bump_int (u : ℝ) :
    (∫ y in (0:ℝ)..1, bump u y) = u*a^2/2-u^2*a^3/3 := by
  have h0 : 0 < a := by unfold a; norm_num
  have h1 : a ≤ 1 := by unfold a; norm_num
  have hcont := bump_cont u
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a 1)]
  have hz : (∫ y in a..1, bump u y) = 0 := by
    rw [intervalIntegral.integral_of_le h1]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun y hy => by
      unfold bump
      rw [max_eq_left (sub_nonpos.mpr hy.1.le),zero_mul])
  rw [hz,add_zero]
  have eqn : (∫ y in (0:ℝ)..a, bump u y) =
      ∫ y in (0:ℝ)..a, (u*a-u^2*a^2/2-u*y + (u^2/2)*y^2) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le h0.le] at hy
    unfold bump
    rw [max_eq_right (sub_nonneg.mpr hy.2)]
    ring
  rw [eqn,intervalIntegral.integral_add,intervalIntegral.integral_sub,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,integral_pow]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private def distance (x t : ℝ) : ℝ := if 0 ≤ x then 1/2-t else t+1/2

private lemma weighted_bump (u x : ℝ) :
    (∫ t in J, bump u (distance x t)) = u*a^2/2-u^2*a^3/3 := by
  unfold J
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num :
    (-1/2:ℝ) ≤ 1/2)]
  by_cases h : 0 ≤ x
  · simp only [distance,ite_eq_left h]
    rw [intervalIntegral.integral_comp_sub_left (bump u) (1/2)]
    norm_num
    exact bump_int u
  · simp only [distance, ite_eq_right h]
    rw [intervalIntegral.integral_comp_add_right (bump u) (1/2)]
    norm_num
    exact bump_int u

private def weightedKernel (z : ℂ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (z*t) * f t

private lemma defect_bound (z : ℂ) (hz : |z.re| ≤ 5/2)
    (h : ℝ → ℝ) (hi : IntegrableOn h J)
    (htot : (∫ t in J, h t) = 9/59) (hh : ∀ t ∈ J, h t ∈ Icc (0:ℝ) (136/59)) :
    ‖∫ t in J, weightedKernel z h t‖ ≤
      Real.exp (|z.re|/2) * (9/59) * envelope |z.re| := by
  let u := |z.re|
  let y := distance z.re
  have hy : Continuous y := by
    change Continuous (fun t => distance z.re t)
    by_cases h : 0 ≤ z.re
    · simp only [distance,ite_eq_left h]; fun_prop
    · simp only [distance,ite_eq_right h]; fun_prop
  have hint : IntegrableOn (fun t => bump u (y t)) J :=
    ((bump_cont u).comp hy).integrableOn_Icc
  let E := Real.exp (u/2)
  let G := fun t => E * (Q u a * h t + (136/59)*bump u (y t))
  have hiG : IntegrableOn G J :=
    ((hi.const_mul (Q u a)).add (hint.const_mul (136/59))).const_mul E
  have hle : ‖∫ t in J, weightedKernel z h t‖ ≤ ∫ t in J, G t := by
    refine norm_integral_le_of_norm_le hiG ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Icc] with t ht
    have ht' := hh t ht
    have hy0 : 0 ≤ y t := by
      obtain ⟨l,r⟩ := ht
      unfold y distance
      split <;> linarith
    have hz1 : z.re * t = u/2 + -(u*y t) := by
      by_cases h : 0 ≤ z.re
      · simp only [u,abs_of_nonneg h,y,distance,ite_eq_left h]; ring
      · simp only [u,abs_of_neg (lt_of_not_ge h),y,distance,ite_eq_right h]; ring
    simp only [weightedKernel, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht'.1,hz1,Real.exp_add]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted u (y t) (h t) (abs_nonneg _) hz hy0
      ht'.1 ht'.2) (Real.exp_pos _).le
  apply hle.trans
  unfold G
  rw [integral_const_mul, integral_add (hi.const_mul _) (hint.const_mul _),
    integral_const_mul,integral_const_mul,htot,weighted_bump]
  unfold Q a envelope E u
  exact le_of_eq (by ring)

private def transform (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ x, weightedKernel (point t) f x

private lemma weight_meas {f : ℝ → ℝ} (hi : Integrable f) (z : ℂ) :
    AEStronglyMeasurable (weightedKernel z f) := by
  exact (show Continuous (fun x : ℝ => Complex.exp (z*x)) by fun_prop).aestronglyMeasurable.mul
    (hi.ofReal (𝕜 := ℂ)).aestronglyMeasurable

private lemma weight_dom {f : ℝ → ℝ}
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0) (t x : ℝ) :
    ‖weightedKernel (point t) f x‖ ≤ Real.exp 1 * ‖f x‖ := by
  by_cases hx : x ∈ Icc (-1/4:ℝ) (1/4)
  · simp only [weightedKernel, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,Complex.norm_real]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h : |(point t).re| ≤ 5/2 := by
      simpa [point] using (Complex.abs_re_le_norm (ray t)).trans_eq (norm_ray t)
    have h' : |x| ≤ 1/4 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    calc
      _ ≤ |(point t).re*x| := le_abs_self _
      _ ≤ (5/2:ℝ) * (1/4) := by rw [abs_mul];gcongr
      _ ≤ _ := by norm_num
  · simp [weightedKernel,hs x hx]

private lemma transform_cont {f : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0) :
    Continuous (transform f) := by
  unfold transform
  refine continuous_of_dominated (fun t => weight_meas hi (point t))
    (fun t => Filter.Eventually.of_forall (weight_dom hs t))
    (hi.norm.const_mul _) ?_
  exact Filter.Eventually.of_forall (fun x => by
    unfold weightedKernel point ray phase
    fun_prop)

private lemma transform_square {f : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0) (t : ℝ) :
    transform f t ^ 2 = ∫ x, weightedKernel (point t) (autoconv f) x := by
  have hint : Integrable (weightedKernel (point t) f) :=
    (hi.norm.const_mul _).mono' (weight_meas hi _) (Filter.Eventually.of_forall (weight_dom hs t))
  have hsq := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) hint hint
  simp only [ContinuousLinearMap.mul_apply'] at hsq
  unfold transform
  rw [sq, ←hsq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [weightedKernel,autoconv,convolution,ContinuousLinearMap.mul_apply',
    ←integral_complex_ofReal,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [show point t * (x:ℂ) = point t * (y:ℂ) + point t * ((x-y:ℝ):ℂ) by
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

private lemma plain_tilt (t : ℝ) :
    point t * (∫ x in J, Complex.exp (point t * x)) = -jump (ray t) := by
  have hz : point t ≠ 0 := by
    intro h
    have q := im_point t
    simp [h] at q
  unfold J
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num :
    (-1/2:ℝ) ≤ 1/2),integral_exp_mul_complex hz, mul_div_cancel₀ _ hz]
  have e1 : point t * ((1/2:ℝ):ℂ) = ray t / 2 + (π:ℂ) * Complex.I := by
    unfold point
    push_cast
    ring
  have e2 : point t * ((-1/2:ℝ):ℂ) = -(ray t / 2) + -((π:ℂ) * Complex.I) := by
    unfold point
    push_cast
    ring
  rw [e1,e2,Complex.exp_add,Complex.exp_add,
    Complex.exp_neg ((π:ℂ)*Complex.I), Complex.exp_pi_mul_I]
  unfold jump
  norm_num
  ring

private lemma identity {f : ℝ → ℝ} (hi : Integrable f)
    (hs : ∀ x, x ∉ Icc (-1/4:ℝ) (1/4) → f x = 0)
    (hg : Integrable (autoconv f)) (t : ℝ) :
    point t * (∫ x in J, weightedKernel (point t) (fun x => 68/59-autoconv f x) x) =
    -(68/59:ℂ) * jump (ray t) - point t * transform f t ^ 2 := by
  let E := fun x : ℝ => Complex.exp (point t * x)
  have hE : Continuous E := by unfold E;fun_prop
  have hE1 : IntegrableOn (fun x => (68/59:ℂ) * E x) J :=
    hE.integrableOn_Icc.const_mul _
  have hE2 : IntegrableOn (weightedKernel (point t) (autoconv f)) J := by
    have hf : Integrable (fun x => (autoconv f x : ℂ)) := hg.ofReal
    obtain ⟨c,hc⟩ := isCompact_Icc.bddAbove_image hE.norm.continuousOn
      (K := J)
    exact hf.integrableOn.bdd_mul hE.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => hc (mem_image_of_mem _ hx)))
  have eq : (fun x => weightedKernel (point t) (fun x => 68/59-autoconv f x) x) =
      fun x => (68/59:ℂ)*E x - weightedKernel (point t) (autoconv f) x := by
    funext x
    unfold weightedKernel E
    push_cast
    ring
  have hz : ∀ x, x ∉ J → weightedKernel (point t) (autoconv f) x = 0 := by
    intro x hx
    simp [weightedKernel,support_autoconv hs x hx]
  rw [eq,integral_sub hE1 hE2,integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ←transform_square hi hs]
  have he : point t * (∫ x in J, E x) = -jump (ray t) := plain_tilt t
  linear_combination (68/59:ℂ)*he

/-- The explicit signed lower bound in Leaps in Bounds normalization. -/
theorem lower : SignedAutoconvolutionSupremum.RadicalLowerBound [(68, 1)] 59 := by
  intro f hf
  obtain ⟨_,hs,hm⟩ := hf
  have hi : Integrable f := by
    by_contra h
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  have hr : radical [(68, 1)] 59 = (68/59 : ℝ) := by norm_num [radical]
  rw [hr]
  by_contra h
  push Not at h
  obtain ⟨hg,hg1⟩ := int_autoconv hi hm
  let D := fun t => 68/59-autoconv f t
  have hiD : IntegrableOn D J := (integrableOn_const (by simp [J])).sub hg.integrableOn
  have hmD : (∫ t in J, D t) = 9/59 := by
    unfold D
    rw [integral_sub (integrableOn_const (by simp [J])) hg.integrableOn,
      setIntegral_const,setIntegral_eq_integral_of_forall_compl_eq_zero (support_autoconv hs),
      hg1]
    norm_num [J,Real.volume_real_Icc]
  have hbD : ∀ t ∈ J, D t ∈ Icc (0:ℝ) (136/59) := by
    intro t _
    unfold D
    obtain ⟨h1,h2⟩ := abs_lt.mp (h t)
    constructor <;> linarith
  have hp : transform f π = transform f 0 := by
    simp [transform,point,ray,phase,Complex.exp_pi_mul_I]
  obtain ⟨t,d,hd,hcross⟩ := crossing _ (transform_cont hi hs) hp
  have hz : |(point t).re| ≤ 5/2 := by
    simpa [point] using (Complex.abs_re_le_norm (ray t)).trans_eq (norm_ray t)
  have key := defect_bound (point t) hz D hiD hmD hbD
  have size := crossing_size t d hd
  rw [←hcross,←identity hi hs hg t,norm_mul] at size
  have eq : (point t).re = (ray t).re := by simp [point]
  rw [eq] at key
  exact (circle_gap t).not_ge (size.trans (pow_le_pow_left₀
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left key (norm_nonneg _)) 2))

end LeapsInBounds.Proofs.SignedContour
