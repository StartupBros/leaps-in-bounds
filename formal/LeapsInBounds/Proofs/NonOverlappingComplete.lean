module

public import LeapsInBounds.Proofs.NonOverlappingCuts

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

open LeapsInBounds.Proofs.NonOverlappingDecomposition
variable {x y k n goal : ℕ} {l r : Seq}

def insideSum (l r : Seq) (j : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 (j-1), l i * r (j-i)

def normalized (n : ℕ) (l : Seq) (t : ℕ) : Seq := fun j =>
  if j=0 then 0 else if j=n then t else l j

theorem normalized_conv {j a b : ℕ} (lo : 1 ≤ j) (hi : j ≤ n) :
    (normalized n l a ⋆ₚ normalized n r b) j = insideSum l r j := by
  unfold conv insideSum
  have e : Icc 1 (j-1) ⊆ range (j+1) := by
    intro i h
    rw [mem_range]
    rw [mem_Icc] at h
    omega
  rw [← sum_subset e (by
    intro i hi' he
    rw [mem_range] at hi'
    rw [mem_Icc] at he
    rcases show i=0 ∨ j-i=0 by omega with h|h
    · simp [h,normalized]
    · simp [h,normalized])]
  apply sum_congr rfl
  intro i h
  rw [mem_Icc] at h
  simp only [normalized]
  split_ifs <;> omega

theorem initial (hl : l 0 = 0) (hr : r 0 = 0) (pl : l 1 = 1) (pr : r 1 = 1)
    (ql : l 2 = 0) (qr : r 2 = 1) : Ready l r 2 radix (radix+radix^2) := by
  have t : ∀ f : Seq, f 0 = 0 → f 1 = 1 → part f 3 = radix+radix^2*f 2 := by
    intro f h g
    rw [part_step,part_step,part_step,h,g]
    simp [part]
  constructor
  · simpa only [t l hl pl,ql,mul_zero,add_zero] using rep_of_part l 2
  · simpa only [t r hr pr,qr,mul_one] using rep_of_part r 2
  · intro i _
    unfold front
    split
    next h =>
      rcases show i=0 ∨ i=1 ∨ i=2 by omega with h|h|h <;> rw [h] <;>
        simp [hl,pl,ql,limit]
    next => exact Nat.zero_le _
  · intro i _
    unfold front
    split
    next h =>
      rcases show i=0 ∨ i=1 ∨ i=2 by omega with h|h|h <;> rw [h] <;>
        simp [hr,pr,qr,limit]
    next => exact Nat.zero_le _

theorem top_value (hn : 3 ≤ n) (pl : l 1 = 1) (pr : r 1 = 1)
    (rec : ∀ i, 2 ≤ i → i ≤ n-1 → l i+r i = insideSum l r i)
    (f : Complete n goal 2 radix (radix+radix^2)) : insideSum l r n ≤ goal := by
  let p := normalized n l (insideSum l r n)
  let q := normalized n r 0
  have h : Rules p q n := by
    refine ⟨by simp [p,normalized],by simp [q,normalized],?_⟩
    intro j hi lo
    unfold p q
    rw [normalized_conv (by omega) hi,normalized,normalized,ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 0 by omega)]
    by_cases e : j=n
    · simp [e]
    · rw [ite_eq_right e,ite_eq_right e]
      exact rec j lo (by omega)
  have a : p 1 = 1 := by simp [p,normalized,show 1 ≠ n by omega,pl]
  have b : q 1 = 1 := by simp [q,normalized,show 1 ≠ n by omega,pr]
  have s := h.recu 2 (by omega) le_rfl
  have e : (p ⋆ₚ q) 2 = 1 := by
    rw [conv,sum_range_succ,sum_range_succ,sum_range_succ]
    simp [h.zeroL,h.zeroR,a,b]
  have val : p n + q n ≤ goal := by
    rcases show (p 2=0 ∧ q 2=1) ∨ (q 2=0 ∧ p 2=1) by omega with t|t
    · exact f p q h (initial h.zeroL h.zeroR a b t.1 t.2)
    · have hh : Rules q p n :=
        ⟨h.zeroR,h.zeroL,fun i hi lo => by rw [add_comm,comm q p,h.recu i hi lo]⟩
      rw [add_comm]
      exact f q p hh (initial h.zeroR h.zeroL b a t.1 t.2)
  simpa [p,q,normalized,show n ≠ 0 by omega] using val

theorem from_complete (hn : 3 ≤ n) (f : Complete n goal 2 radix (radix+radix^2)) :
    UpperBound n goal := by
  intro C hC
  by_cases h : C.Nonempty
  · obtain ⟨l,r,hl,hr,rec,card⟩ := exists_lr_decomposition (by omega) hC h
    exact card.trans (top_value hn hl hr rec f)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

end LeapsInBounds.Proofs.SplitPotential
