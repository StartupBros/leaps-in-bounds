module

public import LeapsInBounds.Proofs.BookRamseyMore.Four

@[expose] public section

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.BookRamsey

namespace LeapsInBounds.Proofs.BookRamseyMore

variable {N : ℕ} {r b p C : ℤ} {A : Fin N → Fin N → ℤ}

def rate (p C r d c : ℤ) := p*(r-c) + c*(c-1)*(2*d-C)

theorem lower_row (h : Avoiding r b A) (i : Fin N) (hr : 0 ≤ r)
    (hp : 0 ≤ p) (point : ∀ d c : ℤ, 0 ≤ d → d ≤ N → 0 ≤ c → c ≤ r →
      p*beta N r b d < d*rate p C r d c) :
    p * beta N r b (deg A i) < p * rowDeficit r b A i +
      ∑ j, A i j * (common A i j * (common A i j - 1)) * (2*deg A i - C) := by
  let d := deg A i
  let a := p * beta N r b d
  have hd : 0 ≤ d := deg_nonneg h i
  have ht : d ≤ N := deg_card h i
  have pt (j : Fin N) : (a+1)*A i j ≤
      d * (p*deficit r b A i j + A i j * (common A i j * (common A i j - 1)) * (2*d-C)) := by
    rcases h.binary i j with e|e
    · simp only [e,mul_zero,zero_mul,add_zero]
      exact mul_nonneg hd (mul_nonneg hp (deficit_nonnegative h i j))
    have t := point d (common A i j) hd ht (common_nn h i j) (h.red_cap i j e)
    have z : r - common A i j = deficit r b A i j := by
      rw [red_common h i j e]; ring
    unfold rate at t
    rw [z] at t
    change a < _ at t
    rw [e,mul_one,one_mul]
    omega
  have dd : (∑ j, A i j) = d := rfl
  have total := sum_le_sum (s:=univ) fun j _ => pt j
  simp only [← mul_sum,sum_add_distrib,dd] at total
  have res := (point d 0 hd ht le_rfl hr)
  change a < _ at res
  change a < p * (∑ j, deficit r b A i j) +
      ∑ j, A i j * (common A i j * (common A i j - 1)) * (2*d - C)
  rcases hd.eq_or_lt with h0|pos
  · rw [← h0,zero_mul] at res
    have z (j : Fin N) : A i j = 0 := by
      have t : A i j ≤ d := single_le_sum (f:=fun k => A i k)
        (fun k _ => by rcases h.binary i k with t|t <;> omega) (mem_univ j)
      rcases h.binary i j with e|e <;> omega
    have nn := mul_nonneg hp (row_deficit_nonnegative h i)
    unfold rowDeficit at nn
    simp only [z,zero_mul,sum_const_zero,add_zero]
    exact lt_of_lt_of_le res nn
  rw [mul_comm (a+1)] at total
  exact Int.add_one_le_iff.mp (le_of_mul_le_mul_left total pos)

theorem spine_bound (hN : 0 < N) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hC : b+5*r ≤ C) (hc : (N:ℤ)+6*r ≤ 2*C)
    (point : ∀ d c : ℤ, 0 ≤ d → d ≤ N → 0 ≤ c → c ≤ r →
      p*beta N r b d < d*rate p C r d c) :
    ∀ A : Fin N → Fin N → ℤ, ¬ Avoiding r b A := by
  intro A h
  have : NeZero N := ⟨by omega⟩
  have s := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty
    (fun i _ => lower_row h i hr hp point)
  simp only [sum_add_distrib,← mul_sum,global_deficit_sum r b h.symm] at s
  linarith only [s, four_sum h hC hc]

def every (n : ℕ) (f : ℤ → Bool) : Bool :=
  (List.range (n+1)).all fun i => f i

theorem every_use {n : ℕ} {f : ℤ → Bool} (h : every n f = true) {x : ℤ}
    (hx : 0 ≤ x) (hn : x ≤ (n:ℤ)) : f x = true := by
  have u := List.all_eq_true.mp h x.toNat (List.mem_range.mpr (by omega))
  simpa only [Int.toNat_of_nonneg hx] using u

def spineCheck (N : ℕ) (r b p : ℤ) : Bool :=
  every N fun d => every r.toNat fun c =>
    decide (p * beta N r b d < d * rate p (b+5*r) r d c)

theorem checkedSpines {m s : ℕ} (p : ℤ) (hN : 0 < N)
    (hm : (m:ℤ) = r+1) (hs : (s:ℤ) = b+1) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hc : (N:ℤ)+6*r ≤ 2*(b+5*r)) (check : spineCheck N r b p = true) :
    UpperBound m s N := by
  apply upperBound_of_no_avoiding hm hs
  apply spine_bound hN hr hp le_rfl hc
  intro d c hd du cc cu
  exact of_decide_eq_true (every_use (every_use check hd du) cc (by omega))

end LeapsInBounds.Proofs.BookRamseyMore
