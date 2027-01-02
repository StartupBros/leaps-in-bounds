import LeapsInBounds.Proofs.CageLifts.Long
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.CageLifts
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open SimpleGraph Matrix Polynomial LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne
  LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ} {x y z u a b p q : V}
local notation "A" => G.adjMatrix ℝ
local notation "B" => farMat G k
local notation "L" => (G.adjMatrix ℝ * farMat G k)

section PriceProof

/-- A spectral certificate with nonnegative multipliers for the three counting inequalities. -/
structure Price where
  base : Cert
  lam : ℤ
  rho : ℤ
  f : ℤ
  g : ℤ
  w : ℤ
  pts : List (List ℤ)

def slope (d e : ℕ) (c : Price) (i : ℕ) : ℤ :=
  if i = 0 then (d - (e : ℤ)) * c.f + ((d : ℤ) - 2) * c.g
  else if i = 1 then (d - (e : ℤ)) * c.w - 2 * c.g
  else if i = 2 then -c.f - c.g
  else if i = 3 then -c.w
  else 0

def signs (d k : ℕ) (c : Price) : Prop :=
  1 ≤ d ∧ 3 ≤ k ∧ 0 ≤ c.f ∧ 0 ≤ c.g ∧ 0 ≤ c.w ∧ (4 ≤ k ∨ c.w = 0)

instance (d k : ℕ) (c : Price) : Decidable (signs d k c) := by
  unfold signs
  infer_instance

lemma slope_sum (h : Excess G d k e) (c : Price) (hc : signs d k c) :
    ∑ i ∈ range k, (slope d e c i : ℝ) * s2 G k e (i + 1) ≤ 0 := by
  obtain ⟨hd, hk, hf, hg, hw, hw'⟩ := hc
  have posf : 0 ≤ (c.f : ℝ) := by exact_mod_cast hf
  have posg : 0 ≤ (c.g : ℝ) := by exact_mod_cast hg
  have posw : 0 ≤ (c.w : ℝ) := by exact_mod_cast hw
  have z := mul_le_mul_of_nonneg_left (count h hd hk) posf
  have y := mul_le_mul_of_nonneg_left (tight h hd hk) posg
  by_cases ht : 4 ≤ k
  · have sub : ∑ i ∈ range 4, (slope d e c i : ℝ) * s2 G k e (i + 1) =
        ∑ i ∈ range k, (slope d e c i : ℝ) * s2 G k e (i + 1) := by
      refine sum_subset (range_subset_range.mpr ht) fun i _ hi => ?_
      rw [mem_range, not_lt] at hi
      have empty : slope d e c i = 0 := by
        unfold slope
        split_ifs <;> omega
      rw [empty, Int.cast_zero, zero_mul]
    have x := mul_le_mul_of_nonneg_left (long h hd ht) posw
    rw [← sub]
    norm_num [sum_range_succ, slope]
    linarith only [x, y, z]
  · have hw0 := hw'.resolve_left ht
    have hk3 : k = 3 := by omega
    subst k
    norm_num [sum_range_succ, slope, hw0]
    linarith only [y, z]

def admissible (d k e : ℕ) (c : Price) : Bool :=
  decide (signs d k c) && decide (0 ≤ c.rho) &&
    decide (c.base.co 0 3 ≤ c.lam + c.rho) &&
    allBelow (fun i => decide (c.base.co (i + 1) 2 ≤ c.lam + slope d e c i) &&
      decide (c.base.co (i + 1) 3 ≤ c.rho)) k

def ceiling (d k e : ℕ) (n : ℤ) (c : Price) : ℤ :=
  c.base.co 0 0 * n + isum (fun i => zeval (fpoly d i) d *
    (-c.base.co i 0 + e * c.base.co i 1 - ((e : ℤ) ^ 2 - e) * c.base.co i 2 -
      (e : ℤ) * ((e : ℤ) - 1) ^ 2 * c.base.co i 3)) (k + 1) +
  c.lam * (((e : ℤ) ^ 2 - e) * n) + c.rho * ((e : ℤ) * ((e : ℤ) - 1) ^ 2 * n)

end PriceProof

section PricesProof

/- The interval counting argument and notation are adapted from calderaprime's
   CageWindowThree in Leaps in Bounds under the upstream MIT license. -/
theorem sum_spectral {k : ℕ} (h : Excess G d k e) {a b : ℕ → ℝ} (W : Windows d k e a b) :
    ∃ N : ℕ → ℕ, ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Price,
      admissible d k e c = true →
      (∀ s < k, ∀ x : ℝ, a s ≤ x → x ≤ b s → (c.base.D : ℝ) * c.base.wt s ≤ cval d k e c.base x) →
      c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) ≤ ceiling d k e (Fintype.card V) c := by
  obtain ⟨l, i0, hg, hS⟩ := exists_spectrum_cage3 h
  set N : ℕ → ℕ := fun s => #((univ.erase i0).filter fun v => a s ≤ l v ∧ l v ≤ b s) with hN
  -- each eigenvalue other than `d` lies in exactly one window
  have only : ∀ v ∈ univ.erase i0, ∀ f : ℕ → ℝ, ∃ s < k, (a s ≤ l v ∧ l v ≤ b s) ∧
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = f s := by
    intro v hv f
    obtain ⟨s, hs, h1, h2⟩ := W.mem (l v) (hg v (ne_of_mem_erase hv))
    refine ⟨s, hs, ⟨h1, h2⟩, ?_⟩
    rw [sum_eq_single s]
    · rw [ite_eq_left ⟨h1, h2⟩, mul_one]
    · intro t ht hts
      rw [mem_range] at ht
      rw [ite_eq_right, mul_zero]
      rintro ⟨h3, h4⟩
      rcases Nat.lt_or_gt_of_ne hts with c1 | c1
      · have := W.sep s hs t c1
        linarith
      · have := W.sep t ht s c1
        linarith
    · intro c1; exact absurd (mem_range.mpr hs) c1
  have count : ∀ f : ℕ → ℝ, ∑ v ∈ univ.erase i0,
      ∑ t ∈ range k, f t * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) =
        ∑ t ∈ range k, f t * N t := by
    intro f
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sum, sum_boole]
  have total : ∑ s ∈ range k, N s + 1 = Fintype.card V := by
    have h1 := count (fun _ => 1)
    have h2 : ∀ v ∈ univ.erase i0, ∑ t ∈ range k,
        (1 : ℝ) * (if a t ≤ l v ∧ l v ≤ b t then 1 else 0) = 1 := by
      intro v hv
      obtain ⟨s, -, -, c⟩ := only v hv (fun _ => 1)
      exact c
    rw [sum_congr rfl h2, sum_const, card_erase_of_mem (mem_univ i0), card_univ,
      nsmul_eq_mul, mul_one] at h1
    simp only [one_mul] at h1
    have h3 : Fintype.card V - 1 = ∑ s ∈ range k, N s := by exact_mod_cast h1
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  refine ⟨N, total, fun c hcap hpos => ?_⟩
  have point : ∀ v ∈ univ.erase i0,
      ∑ s ∈ range k, ((c.base.D : ℝ) * c.base.wt s) *
        (if a s ≤ l v ∧ l v ≤ b s then 1 else 0) ≤ cval d k e c.base (l v) := by
    intro v hv
    obtain ⟨s, hs, ⟨h1, h2⟩, one⟩ := only v hv (fun s => (c.base.D : ℝ) * c.base.wt s)
    rw [one]; exact hpos s hs (l v) h1 h2
  have sumineq := sum_le_sum point
  rw [count] at sumineq
  -- the conditions of the certificate
  unfold admissible at hcap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
  obtain ⟨⟨⟨hsigns, hrho⟩, hc03⟩, hcaps⟩ := hcap
  have cap : ∀ i < k, c.base.co (i + 1) 2 ≤ c.lam + slope d e c i ∧
      c.base.co (i + 1) 3 ≤ c.rho := by
    intro i hi
    have := of_allBelow hcaps i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  -- the sum of `C` over the eigenvalues other than `d`
  have rhs : ∑ v ∈ univ.erase i0, cval d k e c.base (l v) =
      ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) := by
    simp only [cval]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨S0, S1, S2, S3⟩ := hS i
    rw [← S0, ← S1, ← S2, ← S3]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    ring
  have T0 : ∀ i ∈ range (k + 1), t0 G i = if i = 0 then (Fintype.card V : ℝ) else 0 :=
    fun i hi => t0_cage h (by have := mem_range.mp hi; omega)
  have T1 : ∀ i ∈ range (k + 1), s1 G k i = 0 := fun i hi =>
    s1_zero (by have := mem_range.mp hi; omega)
  have rhs2 : ∑ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
          (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
      (∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i +
        ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i) := by
    have split : ∀ i ∈ range (k + 1), ((c.base.co i 0 : ℝ) * (t0 G i - Fd d i) +
        c.base.co i 1 * (e * Fd d i - s1 G k i) +
        c.base.co i 2 * (s2 G k e i - ((e : ℝ) ^ 2 - e) * Fd d i) +
        c.base.co i 3 * (r3 G k e i - (e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fd d i)) =
        (if i = 0 then (c.base.co i 0 : ℝ) * Fintype.card V else 0) + (Fd d i *
          (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
            (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
          ((c.base.co i 2 : ℝ) * s2 G k e i + (c.base.co i 3 : ℝ) * r3 G k e i)) := by
      intro i hi
      rw [T0 i hi, T1 i hi]
      split_ifs <;> ring
    rw [sum_congr rfl split, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_ite_eq' (range (k + 1)) 0, ite_eq_left (mem_range.mpr (Nat.succ_pos k))]
    ring
  -- the part that depends on the graph
  have m0 : s2 G k e 0 = 0 := s2_zero h
  have eqI := sum_s2_add_r3 h
  rw [sum_range_succ', m0, add_zero] at eqI
  have hR := sum_r3_le h
  rw [sum_range_succ'] at hR
  have dsum := slope_sum h c hsigns
  have bud : ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i +
        ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i ≤
      (c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        (c.rho : ℝ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) := by
    have A2 : ∑ i ∈ range (k + 1), (c.base.co i 2 : ℝ) * s2 G k e i =
        ∑ i ∈ range k, (c.base.co (i + 1) 2 : ℝ) * s2 G k e (i + 1) := by
      rw [sum_range_succ', m0, mul_zero, add_zero]
    have A3 : ∑ i ∈ range (k + 1), (c.base.co i 3 : ℝ) * r3 G k e i =
        ∑ i ∈ range k, (c.base.co (i + 1) 3 : ℝ) * r3 G k e (i + 1) +
          (c.base.co 0 3 : ℝ) * r3 G k e 0 := sum_range_succ' _ _
    rw [A2, A3]
    have each2 : ∀ i ∈ range k, (c.base.co (i + 1) 2 : ℝ) * s2 G k e (i + 1) ≤
        (c.lam : ℝ) * s2 G k e (i + 1) +
          (slope d e c i : ℝ) * s2 G k e (i + 1) := by
      intro i hi
      obtain ⟨c2, -⟩ := cap i (mem_range.mp hi)
      have c2' : (c.base.co (i + 1) 2 : ℝ) ≤ c.lam + slope d e c i := by exact_mod_cast c2
      have h1 := mul_le_mul_of_nonneg_right c2' (s2_nonneg h (i + 1))
      rw [← add_mul]
      exact h1
    have each3 : ∀ i ∈ range k, (c.base.co (i + 1) 3 : ℝ) * r3 G k e (i + 1) ≤
        (c.rho : ℝ) * r3 G k e (i + 1) := by
      intro i hi
      obtain ⟨-, c3⟩ := cap i (mem_range.mp hi)
      have c3' : (c.base.co (i + 1) 3 : ℝ) ≤ c.rho := by exact_mod_cast c3
      exact mul_le_mul_of_nonneg_right c3' (r3_nonneg h (i + 1))
    have zero3 : (c.base.co 0 3 : ℝ) * r3 G k e 0 ≤ ((c.lam : ℝ) + c.rho) * r3 G k e 0 := by
      have c3' : (c.base.co 0 3 : ℝ) ≤ c.lam + c.rho := by exact_mod_cast hc03
      exact mul_le_mul_of_nonneg_right c3' (r3_nonneg h 0)
    have S2 := sum_le_sum each2
    have S3 := sum_le_sum each3
    rw [sum_add_distrib, ← mul_sum] at S2
    rw [← mul_sum] at S3
    have hr : (0 : ℝ) ≤ c.rho := by exact_mod_cast hrho
    have hR' : (c.rho : ℝ) * ∑ i ∈ range k, r3 G k e (i + 1) + c.rho * r3 G k e 0 ≤
        c.rho * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hR hr
    have lamI : (c.lam : ℝ) * ∑ i ∈ range k, s2 G k e (i + 1) + c.lam * r3 G k e 0 =
        c.lam * (((e : ℝ) ^ 2 - e) * Fintype.card V) := by rw [← mul_add, eqI]
    rw [add_mul] at zero3
    linarith only [S2, S3, zero3, hR', lamI, dsum]
  have Fz : ∀ i, Fd d i = (zeval (fpoly d i) d : ℝ) := fun i => by
    rw [Fd, ← peval_fpoly, show ((d : ℕ) : ℝ) = ((d : ℤ) : ℝ) by norm_cast, peval_intCast]
  have Ucast : (ceiling d k e (Fintype.card V) c : ℝ) =
      (c.base.co 0 0 : ℝ) * Fintype.card V + ∑ i ∈ range (k + 1), Fd d i *
        (-(c.base.co i 0 : ℝ) + e * c.base.co i 1 - ((e : ℝ) ^ 2 - e) * c.base.co i 2 -
          (e : ℝ) * ((e : ℝ) - 1) ^ 2 * c.base.co i 3) +
      ((c.lam : ℝ) * (((e : ℝ) ^ 2 - e) * Fintype.card V) +
        (c.rho : ℝ) * ((e : ℝ) * ((e : ℝ) - 1) ^ 2 * Fintype.card V)) := by
    rw [ceiling, isum_eq]
    simp only [Fz]
    push_cast
    ring
  have lhs : ∑ s ∈ range k, (c.base.D : ℝ) * c.base.wt s * N s =
      (c.base.D : ℝ) * ∑ s ∈ range k, (c.base.wt s : ℝ) * N s := by
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [lhs, rhs, rhs2] at sumineq
  have fin : ((c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) : ℤ) : ℝ) ≤
      (ceiling d k e (Fintype.card V) c : ℝ) := by
    rw [Ucast]
    push_cast
    linarith
  exact_mod_cast fin

end PricesProof

section RulesProof

/- Adapted from the MIT-licensed CageWindowThree checks in Leaps in Bounds. -/
def priceOK (d k e : ℕ) (n DW : ℤ) (win : List (ℤ × ℤ)) (c : Price) : Bool :=
  decide (0 < c.base.D) && decide (c.base.c.length = k + 1) && admissible d k e c &&
    posP d k e DW win c.pts (flip3 c.base) &&
    decide (ceiling d k e n c < c.base.limit * c.base.D)

/-- `sum_spectral` with the conditions checked by computation. -/
theorem sum_prices {k : ℕ} (h : Excess G d k e) {DW : ℤ} {win : List (ℤ × ℤ)}
    (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Price,
        priceOK d k e (Fintype.card V) DW win c = true →
          ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.limit := by
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  obtain ⟨N, total, H⟩ := sum_spectral h W
  refine ⟨N, total, fun c hc => ?_⟩
  unfold priceOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hD, hL⟩, hcap⟩, hpos⟩, hbound⟩ := hc
  have key := H c hcap fun s hs x ha hb => by
    have := posP_sound hpos hW hs x ha hb
    rwa [peval_flip3 d k e c.base hL] at this
  have lt : c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.D * c.base.limit := by
    rw [mul_comm c.base.D c.base.limit]
    exact lt_of_le_of_lt key hbound
  exact lt_of_mul_lt_mul_left lt hD.le

/-- The windows, and two certificates with opposite weights that leave no integer. -/
def pairOK (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Price) : Bool :=
  winOK d k e DW win && priceOK d k e ((moore d k : ℤ) + e) DW win c₁ &&
    priceOK d k e ((moore d k : ℤ) + e) DW win c₂ &&
    allBelow (fun s => decide (c₂.base.wt s = -c₁.base.wt s)) k &&
    decide (c₁.base.limit + c₂.base.limit ≤ 1)

/-- **Exclusion by a pair of certificates**: no connected `d`-regular graph of girth at least
`2k + 1` has `M(d, k) + e` vertices. -/
theorem by_pair {k : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Price)
    (hc : pairOK d k e DW win c₁ c₂ = true) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold pairOK at hc
  rw [hn] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hw, h1⟩, h2⟩, hopp⟩, hlim⟩ := hc
  obtain ⟨N, -, H⟩ := sum_prices h hw
  have b1 := H c₁ h1
  have b2 := H c₂ h2
  have neg : ∑ s ∈ range k, c₂.base.wt s * (N s : ℤ) =
      -∑ s ∈ range k, c₁.base.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  omega

/-- The windows, `k` weights in every certificate, and the box that the cuts give is `bx`. -/
def allOK (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List Price)
    (bx : List (ℤ × ℤ)) : Bool :=
  winOK d k e DW win && ((cs.map Price.base).all fun c => c.w.length == k) &&
    decide (boxOf (cs.map Price.base) k ((moore d k : ℤ) + e) = bx)

/-- **Exclusion by cuts and an enumeration**: each certificate gives `∑ w_s n_s < limit`, and every
integer point of the box `bx` with the right sum breaks one of these cuts. The enumeration is a
hypothesis, so that it can be split (`noPoint_split`). -/
theorem by_many {k : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List Price)
    (bx : List (ℤ × ℤ)) (hw : allOK d k e DW win cs bx = true)
    (hc : ∀ c ∈ cs, priceOK d k e ((moore d k : ℤ) + e) DW win c = true)
    (hno : noPoint ((cs.map Price.base).map fun c => (c.w, c.limit)) bx
      ((moore d k : ℤ) + e - 1) [] = true) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold allOK at hw
  rw [hn] at hw hc hno
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hwin, hlen⟩, hbx⟩ := hw
  obtain ⟨N, total, H⟩ := sum_prices h hwin
  refine cuts_exclude_box (cs.map Price.base) N total ?_ hlen bx hbx hno
  intro c hc'
  obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp hc'
  exact H cc (hc cc hcc)

end RulesProof

end
end LeapsInBounds.Proofs.CageLifts
