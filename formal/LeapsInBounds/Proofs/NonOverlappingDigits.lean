module

public import LeapsInBounds.Proofs.NonOverlappingSeries

public import Mathlib.Data.Nat.ModEq

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/- A nonnegative integer represents a sequence by evaluating it at
a large base. The product rule below is exact modulo every power.
A separate bound on small coefficients justifies reading a digit. -/
def radix : ℕ := 2^144
def digit (x k : ℕ) : ℕ := x / radix^k % radix
def part (f : Seq) (n : ℕ) := ∑ i ∈ range n, radix^i * f i
def Rep (x : ℕ) (f : Seq) : Prop := ∀ n, x ≡ part f n [MOD radix^n]

variable {x y n k d : ℕ} {f g : Seq}

theorem part_step (f : Seq) (n : ℕ) :
    part f (n+1) = part f n + radix^n*f n := sum_range_succ _ _

private theorem triangular (f g : Seq) (n : ℕ) :
    ∑ i ∈ range n, radix^i*f i*part g (n-i) = part (f ⋆ₚ g) n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have e : ∀ i ∈ range (n+1), radix^i*f i*part g (n+1-i) =
        radix^i*f i*part g (n-i) + radix^n*(f i*g (n-i)) := by
      intro i hi
      rw [mem_range] at hi
      rw [show n+1-i = n-i+1 by omega,part_step,mul_add]
      congr 1
      calc
        _ = (radix^i * radix^(n-i))*(f i*g (n-i)) := by ring
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [sum_congr rfl e,sum_add_distrib,sum_range_succ,ih,←mul_sum,part_step (f ⋆ₚ g)]
    simp [part,conv]

private theorem congrSum {m : ℕ} {F G : Seq} (h : ∀ i ∈ range n, F i ≡ G i [MOD m]) :
    (∑ i ∈ range n, F i) ≡ (∑ i ∈ range n, G i) [MOD m] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun i hi => h i (mem_range.mpr (by rw [mem_range] at hi;omega)))).add
      (h n (mem_range.mpr (by omega)))

theorem Rep.product (hx : Rep x f) (hy : Rep y g) : Rep (x*y) (f ⋆ₚ g) := by
  intro n
  refine ((hx n).mul_right y).trans ?_
  rw [← triangular,part,sum_mul]
  apply congrSum
  intro i hi
  rw [mem_range] at hi
  have t := ((hy (n-i)).mul_left (f i)).mul_left' (radix^i)
  rw [←pow_add,Nat.add_sub_of_le (by omega),←mul_assoc,←mul_assoc] at t
  exact t

theorem Rep.plusRep (hx : Rep x f) (hy : Rep y g) : Rep (x+y) (f+g) := by
  intro n
  simpa only [part,Pi.add_apply,mul_add,sum_add_distrib] using (hx n).add (hy n)

theorem Rep.cancel (hx : Rep x f) (hz : Rep (x+y) (f+g)) : Rep y g := by
  intro n
  apply (hx n).add_left_cancel
  simpa only [part,Pi.add_apply,mul_add,sum_add_distrib] using hz n

theorem part_lt (h : ∀ i < n, f i < radix) : part f n < radix^n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    have u := ih fun i hi => h i (by omega)
    rw [part_step,pow_succ]
    calc
      _ < radix^n + radix^n * f n := Nat.add_lt_add_right u _
      _ = radix^n * (f n + 1) := by rw [mul_add,mul_one,add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (h n (by omega))

theorem Rep.read (hx : Rep x f) (h : ∀ i ≤ k, f i < radix) : digit x k = f k := by
  have t := hx (k+1)
  unfold Nat.ModEq at t
  rw [Nat.mod_eq_of_lt (a:=part f _) (part_lt (by intro i hi;exact h i (by omega)))] at t
  have hpos : 0 < radix^k := Nat.pow_pos (by decide)
  rw [digit,← Nat.mod_mul_right_div_self,←pow_succ,t,part_step,
    Nat.add_mul_div_left _ _ hpos,Nat.div_eq_of_lt (part_lt (by intro i hi;exact h i (by omega))),
    zero_add]

theorem part_front (f : Seq) (k n : ℕ) : part (front k f) n = part f (min n (k+1)) := by
  have h : (range n).filter (fun i => i ≤ k) = range (min n (k+1)) := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  simp only [part,front,mul_ite,mul_zero,←sum_filter,h]

theorem rep_of_part (f : Seq) (k : ℕ) : Rep (part f (k+1)) (front k f) := by
  intro n
  rw [part_front]
  rcases le_total (k+1) n with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    suffices ∀ d ≥ n, part f d ≡ part f n [MOD radix^n] from this _ h
    intro d hd
    induction d,hd using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [part_step]
      have q : radix^m*f m ≡ 0 [MOD radix^n] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ hm) _)
      simpa only [add_zero] using ih.add q

theorem Rep.truncate (hx : Rep x f) (h : ∀ i ≤ k, f i < radix) :
    Rep (x % radix^(k+1)) (front k f) := by
  have m := hx (k+1)
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt (part_lt (by intro i hi;exact h i (by omega)))] at m
  rw [m]
  exact rep_of_part _ _

def excess (x k : ℕ) : ℕ := x - x % radix^(k+1)

theorem Rep.tailRep (hx : Rep x f) (h : ∀ i ≤ k, f i < radix) :
    Rep (excess x k) (back k f) := by
  apply (hx.truncate h).cancel
  rw [parts,excess,Nat.add_sub_of_le (Nat.mod_le _ _)]
  exact hx

def spike (k v : ℕ) : Seq := fun i => if i=k then v else 0

theorem rep_spike (k v : ℕ) : Rep (radix^k*v) (spike k v) := by
  have e : part (spike k v) (k+1) = radix^k*v := by
    simp [part,spike,mul_ite]
  have q : front k (spike k v) = spike k v := by
    ext i
    simp only [spike,front]
    split_ifs <;> omega
  simpa only [e,q] using rep_of_part (spike k v) k

theorem rep_one : Rep 1 unitSeq := by
  have e : spike 0 1 = unitSeq := by ext j; simp [spike,unitSeq]
  simpa only [pow_zero,mul_one,e] using rep_spike 0 1

end LeapsInBounds.Proofs.SplitPotential
