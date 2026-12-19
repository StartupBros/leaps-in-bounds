module

public import LeapsInBounds.Proofs.BookRamseyMore.Triples

@[expose] public section

/-! A square of a sum over distinct ordered pairs. Separating the cases
with zero, one or two common vertices gives four-vertex extension counts. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open Finset
variable {α : Type} [DecidableEq α]

def pairMass (U : Finset α) (f : α → α → ℤ) :=
  ∑ i ∈ U, ∑ j ∈ U.erase i, f i j

theorem removeOne (U : Finset α) (f : α → α → ℤ) (sym : ∀ i j, f i j = f j i)
    {i : α} (hi : i ∈ U) :
    pairMass U f = pairMass (U.erase i) f + 2*∑ j ∈ U.erase i, f i j := by
  have step j (hj : j ∈ U.erase i) :
      (∑ k ∈ U.erase j, f j k) = (∑ k ∈ (U.erase i).erase j, f j k) + f i j := by
    have hij : i ∈ U.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
    rw [erase_right_comm,sum_erase_eq_sub hij,sym i j]
    omega
  unfold pairMass
  rw [←add_sum_erase U (fun j => ∑ k ∈ U.erase j, f j k) hi, sum_congr rfl step,
    sum_add_distrib]
  ring

theorem removeTwo (U : Finset α) (f : α → α → ℤ) (sym : ∀ i j, f i j = f j i)
    {i j : α} (hi : i ∈ U) (hj : j ∈ U.erase i) :
    pairMass U f = pairMass ((U.erase i).erase j) f + 2*f i j +
      2*(∑ k ∈ (U.erase i).erase j, (f i k + f j k)) := by
  rw [removeOne U f sym hi,removeOne (U.erase i) f sym hj,sum_add_distrib,
    sum_erase_eq_sub (f:=f i) hj]
  ring

def pairCost (D a b c e : ℤ) := a*(2*a+2*(D-2)*(b+c)+(D-2)*(D-3)*e)

theorem completePair (U : Finset α) (f : α → α → ℤ) (sym : ∀ i j, f i j = f j i)
    {i j : α} (hi : i ∈ U) (hj : j ∈ U.erase i) :
    (∑ k ∈ (U.erase i).erase j, ∑ l ∈ ((U.erase i).erase j).erase k,
      pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
      ((U.card:ℤ)-2)*(U.card-3:ℤ)*pairMass U f*f i j := by
  let T := (U.erase i).erase j
  let D : ℤ := U.card
  have cardT : (T.card:ℤ) = D-2 := by
    have a := card_erase_add_one hi
    have b := card_erase_add_one hj
    unfold T D; omega
  have pt k (hk : k ∈ T) :
      (∑ l ∈ T.erase k, pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
        f i j*((D-3)*(2*f i j+2*(D-2)*(f i k+f j k)) +
          (D-2)*(D-3)*(∑ l ∈ T.erase k, f k l)) := by
    have hs : ((T.erase k).card:ℤ) = D-3 := by
      have := card_erase_add_one hk
      omega
    unfold pairCost
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hs,←mul_sum]
  rw [sum_congr rfl pt,removeTwo U f sym hi hj]
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,cardT]
  unfold pairMass
  unfold T D
  ring

theorem pair_square (U : Finset α) (f : α → α → ℤ) (sym : ∀ i j, f i j = f j i) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j,
        ∑ l ∈ ((U.erase i).erase j).erase k, pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
        ((U.card:ℤ)-2)*(U.card-3:ℤ)*(pairMass U f)^2 := by
  have inner i (hi : i ∈ U) :
      (∑ j ∈ U.erase i, ∑ k ∈ (U.erase i).erase j, ∑ l ∈ ((U.erase i).erase j).erase k,
        pairCost U.card (f i j) (f i k) (f j k) (f k l)) =
        ((U.card:ℤ)-2)*(U.card-3:ℤ)*pairMass U f*(∑ j ∈ U.erase i, f i j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ hj => completePair U f sym hi hj
  rw [sum_congr rfl inner,←mul_sum]
  change _ * pairMass U f * pairMass U f = _
  ring
end LeapsInBounds.Proofs.BookRamseyMore.Flags
