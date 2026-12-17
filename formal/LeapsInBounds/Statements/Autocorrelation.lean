module

public import LeapsInBounds.Statements.Radical
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Autoconvolution and autocorrelation constants

Formal statements of bounds on three constants about the autoconvolution
`(f * f)(t) = ∫ f(t - x) f(x) dx` and the autocorrelation
`∫ f(x) f(x + t) dx` of a function `f : ℝ → ℝ`, numbered 1a, 1c and 1d in
Tao's list of optimization constants:

* `autoconvolution-supremum` (1a): the largest `C` such that
  `max_t (f * f)(t) ≥ C (∫ f)²` for every nonnegative `f` supported on
  `[-1/4, 1/4]`. It is related to the largest size of Sidon sets.
* `barnard-steinerberger` (1c): the smallest `C` such that
  `min_{0 ≤ t ≤ 1} ∫ f(x) f(x + t) dx ≤ C (∫ f)²` for every nonnegative
  integrable `f` (Barnard and Steinerberger, 2020).
* `signed-autoconvolution-supremum` (1d): the largest `C` such that
  `max_t |(f * f)(t)| ≥ C (∫ f)²` for every real-valued `f` supported on
  `[-1/4, 1/4]`.

Each inequality is homogeneous of degree 2 in `f`, so the statements take
`∫ f = 1`. They also take `f` square-integrable, as in the Formal Conjectures
statement of 1a, so that every integral here is finite and continuous in `t`.
This doesn't change the constants: for 1a and 1d, mollify `f` and rescale it to
fit `[-1/4, 1/4]` again (Matolcsi and Vinuesa, 2010, §2); for 1c, truncate `f`.
For 1a, a nonnegative `f` that isn't supported on `[-1/4, 1/4]` only has a
larger autoconvolution than its restriction to `[-1/4, 1/4]`, so requiring
the support changes nothing either.

Bounds are stated for values that are sums of rational multiples of square
roots (see `LeapsInBounds.radical`), including rationals such as `1.5029`. A
certificate with lower bound `radical terms d` must prove
`RadicalLowerBound terms d` in the family's namespace, and one with that upper
bound must prove `RadicalUpperBound terms d`.

This file is trusted: changing it changes what every certificate means.
-/

@[expose] public section

namespace LeapsInBounds.Autocorrelation

open MeasureTheory

/-- The autoconvolution of `f` at `t`: `(f * f)(t) = ∫ f(t - x) f(x) dx`. -/
noncomputable def autoconv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, f (t - x) * f x

/-- The autocorrelation of `f` at `t`: `∫ f(x) f(x + t) dx`. -/
noncomputable def autocorr (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, f x * f (x + t)

end LeapsInBounds.Autocorrelation

namespace LeapsInBounds.AutoconvolutionSupremum

open MeasureTheory LeapsInBounds.Autocorrelation

/-- `f` is admissible: square-integrable and nonnegative, vanishing outside
`[-1/4, 1/4]`, with integral 1. -/
def IsAdmissible (f : ℝ → ℝ) : Prop :=
  MemLp f 2 ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x, x ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) → f x = 0) ∧ ∫ x, f x = 1

/-- `C ≥ a`: every admissible `f` has autoconvolution at least `a` somewhere. -/
def LowerBound (a : ℝ) : Prop :=
  ∀ f, IsAdmissible f → ∃ t, a ≤ autoconv f t

/-- `C ≤ a`: some admissible `f` has autoconvolution at most `a` everywhere. -/
def UpperBound (a : ℝ) : Prop :=
  ∃ f, IsAdmissible f ∧ ∀ t, autoconv f t ≤ a

/-- `C ≥ radical terms d`. -/
def RadicalLowerBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound (radical terms d)

/-- `C ≤ radical terms d`. -/
def RadicalUpperBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {a b : ℝ} (hl : LowerBound a)
    (hu : UpperBound b) : a ≤ b := by
  obtain ⟨f, hf, hb⟩ := hu
  obtain ⟨t, ht⟩ := hl f hf
  exact ht.trans (hb t)

end LeapsInBounds.AutoconvolutionSupremum

namespace LeapsInBounds.BarnardSteinerberger

open MeasureTheory LeapsInBounds.Autocorrelation

/-- `f` is admissible: square-integrable and nonnegative, with integral 1. -/
def IsAdmissible (f : ℝ → ℝ) : Prop :=
  MemLp f 2 ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1

/-- `C ≥ a`: some admissible `f` has autocorrelation at least `a` at every
shift `t ∈ [0, 1]`. -/
def LowerBound (a : ℝ) : Prop :=
  ∃ f, IsAdmissible f ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, a ≤ autocorr f t

/-- `C ≤ a`: every admissible `f` has autocorrelation at most `a` at some
shift `t ∈ [0, 1]`. -/
def UpperBound (a : ℝ) : Prop :=
  ∀ f, IsAdmissible f → ∃ t ∈ Set.Icc (0 : ℝ) 1, autocorr f t ≤ a

/-- `C ≥ radical terms d`. -/
def RadicalLowerBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound (radical terms d)

/-- `C ≤ radical terms d`. -/
def RadicalUpperBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {a b : ℝ} (hl : LowerBound a)
    (hu : UpperBound b) : a ≤ b := by
  obtain ⟨f, hf, ha⟩ := hl
  obtain ⟨t, ht, hb⟩ := hu f hf
  exact (ha t ht).trans hb

end LeapsInBounds.BarnardSteinerberger

namespace LeapsInBounds.SignedAutoconvolutionSupremum

open MeasureTheory LeapsInBounds.Autocorrelation

/-- `f` is admissible: square-integrable, vanishing outside `[-1/4, 1/4]`,
with integral 1. -/
def IsAdmissible (f : ℝ → ℝ) : Prop :=
  MemLp f 2 ∧ (∀ x, x ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) → f x = 0) ∧ ∫ x, f x = 1

/-- `C ≥ a`: every admissible `f` has `|(f * f)(t)| ≥ a` somewhere. -/
def LowerBound (a : ℝ) : Prop :=
  ∀ f, IsAdmissible f → ∃ t, a ≤ |autoconv f t|

/-- `C ≤ a`: some admissible `f` has `|(f * f)(t)| ≤ a` everywhere. -/
def UpperBound (a : ℝ) : Prop :=
  ∃ f, IsAdmissible f ∧ ∀ t, |autoconv f t| ≤ a

/-- `C ≥ radical terms d`. -/
def RadicalLowerBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound (radical terms d)

/-- `C ≤ radical terms d`. -/
def RadicalUpperBound (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  UpperBound (radical terms d)

/-- Sanity check on the definitions: a lower bound never exceeds an upper bound. -/
theorem LowerBound.le_of_upperBound {a b : ℝ} (hl : LowerBound a)
    (hu : UpperBound b) : a ≤ b := by
  obtain ⟨f, hf, hb⟩ := hu
  obtain ⟨t, ht⟩ := hl f hf
  exact ht.trans (hb t)

end LeapsInBounds.SignedAutoconvolutionSupremum
