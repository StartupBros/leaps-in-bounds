module

public import LeapsInBounds.Proofs.BookRamseyMore.Four

@[expose] public section

/-!
Reading signed coefficients from one large integer.

Each term has an index and a signed coefficient. Different terms with
the same index will receive the same nonnegative weight. To certify
that their combined coefficients are nonnegative it suffices to bound
the sum of absolute values and to test the high bit of every digit.
-/
namespace LeapsInBounds.Proofs.BookRamseyMore.Digits

set_option exponentiation.threshold 1024

def bits : ℕ := 96
def base : ℕ := 2^bits
def half : ℕ := 2^(bits-1)

def mask : ℕ → ℕ
  | 0 => half
  | n+1 => mask n ||| (mask n <<< (bits * 2^n))

theorem mask_on (n i : ℕ) (hi : i < 2^n) :
    (mask n).testBit (bits*i+(bits-1)) = true := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by simp at hi; exact hi
    simp [this,mask,half]
  | succ n ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases lt : i < 2^n
    · rw [ih i lt, Bool.true_or]
    rw [pow_succ] at hi
    have eq : bits*i+(bits-1) - bits*2^n = bits*(i-2^n)+(bits-1) := by
      unfold bits
      omega
    have le : bits*i+(bits-1) ≥ bits*2^n := by unfold bits; omega
    rw [eq,decide_eq_true le,ih (i-2^n) (by omega)]
    simp

/-- The low digit is in the lower half of its range. -/
theorem digit_lt (x : ℕ) (h : x.testBit (bits-1) = false) : x % base < half := by
  have hh := Nat.testBit_mod_two_pow x bits (bits-1)
  rw [h,Bool.and_false,Nat.testBit_eq_decide_div_mod_eq] at hh
  simp only [decide_eq_false_iff_not] at hh
  have lt := Nat.mod_lt x (show 0 < 2^bits by decide)
  by_contra! high
  change half ≤ x % 2^bits at high
  have one : x % 2^bits / 2^(bits-1) = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa [half] using high
    · simpa [bits] using lt
  rw [one] at hh
  contradiction

/-- If the high bit is clear there has been no borrow at this position. -/
theorem read_one (v a b : ℤ) (hv : 0 ≤ v)
    (hh : v.toNat.testBit (bits-1) = false)
    (lo : -(half:ℤ) < a) (hi : a < (half:ℤ))
    (eq : v = a + (base:ℤ)*b) :
    0 ≤ a ∧ 0 ≤ b ∧ b.toNat = v.toNat >>> bits := by
  have lt := digit_lt v.toNat hh
  have vt := Int.toNat_of_nonneg hv
  rw [Nat.shiftRight_eq_div_pow]
  change 0 ≤ a ∧ 0 ≤ b ∧ b.toNat = v.toNat / base
  have decomp := Nat.mod_add_div v.toNat base
  norm_num [base,half,bits] at lo hi eq decomp lt ⊢
  omega

variable {α : Type} (coef : α → ℤ) (idx : α → ℕ)
def sum (l : List α) (f : α → ℤ) := (l.map (fun t => coef t * f t)).sum
def norm (l : List α) : ℕ := (l.map fun t => (coef t).natAbs).sum

theorem norm_partition (l : List α) (p : α → Bool) :
    norm coef l = norm coef (l.filter p) + norm coef (l.filter (fun t => !p t)) := by
  induction l with
  | nil => simp [norm]
  | cons a l ih =>
    unfold norm at *
    cases h : p a <;> simp [h,ih] <;> omega

theorem sum_partition (l : List α) (p : α → Bool) (f : α → ℤ) :
    sum coef l f = sum coef (l.filter p) f + sum coef (l.filter (fun t => !p t)) f := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    unfold sum at *
    cases h : p a <;> simp [h,ih] <;> omega

theorem sum_mul (l : List α) (f g : α → ℤ) (k : ℤ)
    (h : ∀ t ∈ l, f t = g t * k) : sum coef l f = sum coef l g * k := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    have he := h a (by simp)
    have hh := ih (fun t ht => h t (by simp [ht]))
    unfold sum at *
    simp only [List.map_cons,List.sum_cons,he,hh]
    ring

theorem mag (l : List α) :
    (sum coef l (fun _ => 1)).natAbs ≤ norm coef l := by
  induction l with
  | nil => simp [norm,sum]
  | cons a l ih =>
    unfold norm sum at *
    simp only [List.map_cons,List.sum_cons,mul_one] at *
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

def power (start : ℕ) (t : α) : ℤ := (base:ℤ)^(idx t-start)

theorem checked_range (len start : ℕ) (l : List α) (weight : α → ℤ)
    (maglt : norm coef l < half)
    (hn : ∀ t ∈ l, start ≤ idx t ∧ idx t < start + len)
    (pos : ∀ t ∈ l, 0 ≤ weight t)
    (same : ∀ t ∈ l, ∀ u ∈ l, idx t = idx u → weight t = weight u)
    (hv : 0 ≤ sum coef l (power idx start))
    (hm : ∀ j < len, (sum coef l (power idx start)).toNat.testBit
      (bits*j+(bits-1)) = false) :
    0 ≤ sum coef l weight := by
  induction len generalizing start l with
  | zero =>
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => by
      have := hn t ht
      omega
    simp [this,sum]
  | succ n ih =>
    let p (t : α) := decide (idx t = start)
    let a := l.filter p
    let b := l.filter fun t => !p t
    have ha (t) (ht : t ∈ a) : t ∈ l ∧ idx t = start := by
      simpa [p,a] using ht
    have hb (t) (ht : t ∈ b) : t ∈ l ∧ start+1 ≤ idx t ∧ idx t < start+1+n := by
      obtain ⟨hl,he⟩ := List.mem_filter.mp ht
      have := hn t hl
      simp [p] at he
      exact ⟨hl,by omega,by omega⟩
    have spl : norm coef l = norm coef a + norm coef b := norm_partition coef l p
    have lo := mag coef a
    have ea : sum coef a (power idx start) = sum coef a (fun _ => 1) := by
      refine (sum_mul coef a (power idx start) (fun _ => 1) 1 ?_).trans (mul_one _)
      intro t ht
      simp [power,(ha _ ht).2]
    have eb : sum coef b (power idx start) =
        sum coef b (power idx (start+1)) * (base:ℤ) := by
      apply sum_mul
      intro t ht
      have := (hb _ ht).2.1
      unfold power
      rw [show idx t-start = (idx t-(start+1))+1 by omega,pow_succ]
    have eq : sum coef l (power idx start) =
        sum coef a (fun _ => 1) + (base:ℤ)*sum coef b (power idx (start+1)) := by
      exact (sum_partition coef l p _).trans (by rw [ea,eb,mul_comm (base:ℤ)])
    have hh := hm 0 (Nat.succ_pos n)
    rw [Nat.mul_zero,Nat.zero_add] at hh
    obtain ⟨nn,nn',res⟩ := read_one _ _ _ hv hh (by omega) (by omega) eq
    have nnA : 0 ≤ sum coef a weight := by
      by_cases he : a = []
      · simp [he,sum]
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil a he
      have heq : sum coef a weight = sum coef a (fun _ => 1) * weight z := by
        apply sum_mul
        intro t ht
        rw [one_mul]
        exact same t (ha _ ht).1 z (ha _ hz).1 ((ha _ ht).2.trans (ha _ hz).2.symm)
      rw [heq]
      exact mul_nonneg nn (pos z (ha _ hz).1)
    have nnB : 0 ≤ sum coef b weight := by
      refine ih (start+1) b (by omega) (fun t ht => (hb _ ht).2)
        (fun t ht => pos t (hb _ ht).1)
        (fun t ht u hu => same t (hb _ ht).1 u (hb _ hu).1) nn' ?_
      intro j hj
      rw [res,Nat.testBit_shiftRight]
      convert hm (j+1) (by omega) using 2
      ring
    exact (sum_partition coef l p weight).symm ▸ add_nonneg nnA nnB

theorem checked (l : List α) (weight : α → ℤ)
    (maglt : norm coef l < half) (hn : ∀ t ∈ l, idx t < 2^16)
    (pos : ∀ t ∈ l, 0 ≤ weight t)
    (same : ∀ t ∈ l, ∀ u ∈ l, idx t = idx u → weight t = weight u)
    (hv : 0 ≤ sum coef l (fun t => (base:ℤ)^idx t))
    (hm : ((sum coef l (fun t => (base:ℤ)^idx t)).toNat &&& mask 16) = 0) :
    0 ≤ sum coef l weight := by
  have eq : power idx 0 = fun t => (base:ℤ)^idx t := by funext t; simp [power]
  refine checked_range coef idx (2^16) 0 l weight maglt (fun t ht => ⟨Nat.zero_le _,by simpa using hn t ht⟩)
    pos same (by rw [eq]; exact hv) ?_
  intro j hj
  have hh := congrArg (fun u : ℕ => u.testBit (bits*j+(bits-1))) hm
  simp only [Nat.testBit_and,mask_on 16 j hj,Bool.and_true,Nat.zero_testBit] at hh
  simpa only [eq] using hh

end LeapsInBounds.Proofs.BookRamseyMore.Digits
