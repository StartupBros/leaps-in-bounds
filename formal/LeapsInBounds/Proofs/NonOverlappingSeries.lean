module

public import LeapsInBounds.Proofs.NonOverlappingDecomposition
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/- Multiplication of sequences indexed by nonnegative integers.
Only coefficients through the requested length will be used. -/

abbrev Seq := ℕ → ℕ
def conv (f g : Seq) (n : ℕ) : ℕ :=
  ∑ j ∈ range (n+1), f j * g (n-j)

scoped infixl:70 " ⋆ₚ " => LeapsInBounds.Proofs.SplitPotential.conv

def unitSeq (i : ℕ) : ℕ := if i=0 then 1 else 0

theorem comm (f g : Seq) : f ⋆ₚ g = g ⋆ₚ f := by
  ext n
  unfold conv
  refine sum_bij' (fun j _ => n-j) (fun j _ => n-j)
    (by intros;rw [mem_range];omega) (by intros;rw [mem_range];omega) ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    omega
  · intro i hi
    rw [mem_range] at hi
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [show n-(n-i)=i by omega,mul_comm]

private theorem doubleSum (f g h : Seq) (n : ℕ) :
    (f ⋆ₚ (g ⋆ₚ h)) n =
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      if i+j ≤ n then f i * g j * h (n-(i+j)) else 0 := by
  unfold conv
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  have flt : (range (n+1)).filter (fun j => i+j ≤ n) = range (n-i+1) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,flt,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_assoc,Nat.sub_sub]

theorem leftComm (f g h : Seq) : f ⋆ₚ (g ⋆ₚ h) = g ⋆ₚ (f ⋆ₚ h) := by
  ext n
  rw [doubleSum,doubleSum,sum_comm]
  refine sum_congr rfl (fun j _ => sum_congr rfl ?_)
  intro i _
  rw [add_comm i j,mul_comm (f i)]

theorem assoc (f g h : Seq) : f ⋆ₚ g ⋆ₚ h = f ⋆ₚ (g ⋆ₚ h) := by
  rw [comm (f ⋆ₚ g),leftComm,comm h g]

theorem plus (f g h : Seq) : f ⋆ₚ (g+h) = f ⋆ₚ g + f ⋆ₚ h := by
  ext n
  simp only [conv,Pi.add_apply,mul_add,sum_add_distrib]

theorem mul_unit (f : Seq) : unitSeq ⋆ₚ f = f := by
  ext n
  simp [conv,unitSeq,ite_mul]

theorem mono (f : Seq) {g h : Seq} {n : ℕ}
    (le : ∀ j ≤ n, g j ≤ h j) : (f ⋆ₚ g) n ≤ (f ⋆ₚ h) n := by
  unfold conv
  exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le _ (Nat.sub_le _ _))

theorem agree (f : Seq) {g h : Seq} {n : ℕ}
    (eq : ∀ j ≤ n, g j = h j) : (f ⋆ₚ g) n = (f ⋆ₚ h) n := by
  exact le_antisymm (mono f fun j hj => (eq j hj).le) (mono f fun j hj => (eq j hj).ge)

theorem until_eq {f g h u : Seq} {n : ℕ} (hf : ∀ j ≤ n, f j = h j)
    (hg : ∀ j ≤ n, g j = u j) : (f ⋆ₚ g) n = (h ⋆ₚ u) n := by
  rw [agree f hg,comm f,comm h]
  exact agree u hf

def front (k : ℕ) (f : Seq) : Seq := fun j => if j ≤ k then f j else 0
def back (k : ℕ) (f : Seq) : Seq := fun j => if k < j then f j else 0
def High (k : ℕ) (f : Seq) : Prop := ∀ i ≤ k, f i = 0

theorem parts (k : ℕ) (f : Seq) : front k f + back k f = f := by
  ext j
  simp only [Pi.add_apply,front,back]
  split_ifs <;> omega

theorem high_back (k : ℕ) (f : Seq) : High k (back k f) :=
  fun _ h => ite_eq_right (not_lt.mpr h)

theorem high_product {f : Seq} {k : ℕ} (h : High k f) (g : Seq) : High k (g ⋆ₚ f) := by
  intro i hi
  exact sum_eq_zero fun j _ => by rw [h _ ((Nat.sub_le i j).trans hi),mul_zero]

theorem balance {n k : ℕ} {l r : Seq} (hl : High k l) (hr : High k r) (p q : Seq)
    (rec : ∀ i ≤ n, k < i → l i + r i = ((p+l) ⋆ₚ (q+r)) i) :
    ∀ i ≤ n, (l+r) i = (back k (p ⋆ₚ q) + p ⋆ₚ r + q ⋆ₚ l + l ⋆ₚ r) i := by
  intro i hi
  simp only [Pi.add_apply]
  by_cases h : k < i
  · rw [rec i hi h,back,ite_eq_left h,plus,comm (p+l) q,plus,comm (p+l) r,plus,
      comm q p,comm r p,comm r l]
    simp only [Pi.add_apply]
    omega
  · have t := not_lt.mp h
    rw [hl i t,hr i t,high_back _ _ i t,high_product hr p i t,
      high_product hl q i t,high_product hr l i t]

end LeapsInBounds.Proofs.SplitPotential
