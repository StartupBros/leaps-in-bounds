module

public import LeapsInBounds.Proofs.NonOverlappingSeries

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/- Let p and q be the chosen prefixes of the left and right splits.
Moving all later coefficients to l and r gives

  l+r = c + p*r + q*l + l*r,

where c discards the low coefficients of p*q. We construct a series w
satisfying two inequalities with nonnegative weights a and b. These
pay for the same quadratic term l*r in the two possible orders.
The construction is checked entirely over the natural numbers. -/

variable {k n : ℕ} {l r p q c w : Seq}

def Fits (n k a d : ℕ) (p c w : Seq) : Prop :=
  ∀ i, i+k < n → d*unitSeq i + d*(w ⋆ₚ p) i + a*(w ⋆ₚ (w ⋆ₚ c)) i ≤ d*w i

theorem useFit {a d : ℕ} (h : Fits n k a d p c w) (hr : High k r) :
    d*r n + d*(w ⋆ₚ (p ⋆ₚ r)) n + a*((w ⋆ₚ (w ⋆ₚ c)) ⋆ₚ r) n ≤ d*(w ⋆ₚ r) n := by
  have aux : ∀ i ∈ range (n+1),
      d * (unitSeq i * r (n-i)) + d * ((w ⋆ₚ p) i * r (n-i)) +
        a * ((w ⋆ₚ (w ⋆ₚ c)) i * r (n-i)) ≤ d * (w i * r (n-i)) := by
    intro i hi
    by_cases g : i+k < n
    · simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right (r (n-i)) (h i g)
    · simp [hr (n-i) (by omega)]
  have t := sum_le_sum aux
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at t
  change d*(unitSeq ⋆ₚ r) n + d*((w ⋆ₚ p) ⋆ₚ r) n +
    a*((w ⋆ₚ (w ⋆ₚ c)) ⋆ₚ r) n ≤ d*(w ⋆ₚ r) n at t
  rw [mul_unit,assoc w p r] at t
  exact t

theorem termCover (w v : Seq) (hl : ∀ i < n, l i ≤ v i) (hr : High k r) :
    (w ⋆ₚ (l ⋆ₚ r)) n ≤ ((w ⋆ₚ v) ⋆ₚ r) n := by
  rw [←assoc,comm (w ⋆ₚ l),comm (w ⋆ₚ v)]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  by_cases u : j ≤ k
  · rw [hr j u,zero_mul,zero_mul]
  · exact Nat.mul_le_mul_left _ (mono w (fun i hi => hl i (by omega)))

theorem fit_bound {a b d : ℕ} (hs : a+b = d) (hd : 0 < d)
    (hl : High k l) (hr : High k r)
    (eq : ∀ i ≤ n, (l+r) i = (c + p ⋆ₚ r + q ⋆ₚ l + l ⋆ₚ r) i)
    (f : Fits n k a d p c w) (g : Fits n k b d q c w) :
    l n + r n ≤ (w ⋆ₚ c) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have small : ∀ i < n, l i + r i ≤ (w ⋆ₚ c) i := by
      intro i hi
      exact ih i hi (fun j hj => eq j (hj.trans hi.le))
        (fun j hj => f j (by omega)) (fun j hj => g j (by omega))
    have m := useFit f hr
    have u := useFit g hl
    have A := Nat.mul_le_mul_left a (termCover (l:=l) w (w ⋆ₚ c)
      (fun i hi => (Nat.le_add_right _ _).trans (small i hi)) hr)
    have B := Nat.mul_le_mul_left b (termCover (l:=r) w (w ⋆ₚ c)
      (fun i hi => (Nat.le_add_left _ _).trans (small i hi)) hl)
    rw [comm r l] at B
    have t := Nat.mul_le_mul_left d (le_of_eq (agree w eq))
    simp only [plus,Pi.add_apply,mul_add] at t
    have ab : d*(w ⋆ₚ (l ⋆ₚ r)) n =
        a*(w ⋆ₚ (l ⋆ₚ r)) n + b*(w ⋆ₚ (l ⋆ₚ r)) n := by rw [←add_mul,hs]
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_add]
    omega

theorem charge_bound {a b d : ℕ} (hs : a+b = d) (hd : 0 < d)
    (hk : k < n)
    (eq : ∀ i ≤ n, k < i → l i + r i = (l ⋆ₚ r) i)
    (hp : front k l = p) (hq : front k r = q)
    (hc : back k (p ⋆ₚ q) = c)
    (f : Fits n k a d p c w) (g : Fits n k b d q c w) :
    l n + r n ≤ (w ⋆ₚ c) n := by
  have t := balance (n:=n) (high_back k l) (high_back k r) p q (by
    intro i hi hi'
    rw [←hp,←hq,parts,parts,back,back,ite_eq_left hi',ite_eq_left hi']
    exact eq i hi hi')
  rw [hc] at t
  have u := fit_bound hs hd (high_back k l) (high_back k r) t f g
  simpa only [back,ite_eq_left hk] using u

end LeapsInBounds.Proofs.SplitPotential
