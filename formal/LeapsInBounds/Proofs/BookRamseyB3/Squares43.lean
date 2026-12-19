module

public import LeapsInBounds.Proofs.BookRamseyB3.Prices43
public import LeapsInBounds.Proofs.BookRamseyB3.MiddleLedger

@[expose] public section

/-! For each degree-indexed pair of vectors u,v add the Gram matrix
of the rows u(d_i) A_i + v(d_i) e_i. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {A : Mat}
set_option maxHeartbeats 2000000

def Square.row (s : Square) (A : Mat) (i k : V) :=
  s.u (deg A i) * A i k + (if k=i then s.v (deg A i) else 0)

theorem Square.entry (s : Square) (h : Avoiding 2 19 A) (i j : V) :
    (∑ k, s.row A i k * s.row A j k) = if i=j then s.diag (deg A i)
    else s.pair (deg A i) (deg A j) (common A i j) (A i j) := by
  have pt (k : V) : s.row A i k * s.row A j k =
      s.u (deg A i) * s.u (deg A j) * (A i k * A j k) +
      (if k=j then s.u (deg A i) * s.v (deg A j) * A i k else 0) +
      (if k=i then s.v (deg A i) * s.u (deg A j) * A j k else 0) +
      (if k=i then (if i=j then s.v (deg A i) * s.v (deg A j) else 0) else 0) := by
    unfold row
    split_ifs <;> first | ring1 | grind
  simp only [pt,sum_add_distrib,← mul_sum,← Diamond.cross h,sum_ite_eq',mem_univ,ite_true]
  rw [h.symm j i]
  by_cases e : i=j
  · subst j
    simp [Middle.self h,h.loopless,diag]
  simp only [ite_eq_right e,pair]
  ring

theorem Square.nn (s : Square) (h : Avoiding 2 19 A) :
    0 ≤ ∑ i, ∑ j, if i=j then s.diag (deg A i)
      else s.pair (deg A i) (deg A j) (common A i j) (A i j) := by
  simp only [← s.entry h]
  have r : (∑ i, ∑ j, ∑ k, s.row A i k * s.row A j k) =
      ∑ k, (∑ i, s.row A i k) * (∑ i, s.row A i k) := by
    simp only [sum_mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [r]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

def plus (L : List Square) (A : Mat) (i j : V) : ℤ :=
  if i=j then more L (deg A i) else extra L (deg A i) (deg A j) (common A i j) (A i j)

theorem plus_nn (L : List Square) (h : Avoiding 2 19 A) :
    0 ≤ ∑ i, ∑ j, plus L A i j := by
  induction L with
  | nil => simp [plus,more,extra]
  | cons s L ih =>
    have eq (i j : V) : plus (s::L) A i j = plus L A i j +
        if i=j then s.diag (deg A i)
        else s.pair (deg A i) (deg A j) (common A i j) (A i j) := by
      unfold plus
      split <;> simp [more,extra,add_comm]
    simp only [eq,sum_add_distrib]
    exact add_nonneg ih (s.nn h)

def term (w : Sheet) (A : Mat) (i j : V) : ℤ :=
  if i=j then 0 else cost w (deg A i) (deg A j) (common A i j) (A i j)

theorem ledger (w : Sheet) (v : Valid w) (h : Avoiding 2 19 A) (d : ∀ i, stop w (deg A i)) :
    0 ≤ (∑ i, ∑ j, term w A i j) + 2 * (∑ i, vertex w (deg A i) (Middle.mass A)) +
      2 * tripleSum (Middle.bonus w.mid A) := by
  have eq (i j : V) : term w A i j = Middle.term w.mid A i j +
      2 * plus w.squares A i j - (if j=i then 2 * more w.squares (deg A i) else 0) := by
    by_cases e : i=j
    · subst j; simp [term,Middle.term,plus]
    simp [term,Middle.term,plus,cost,e,Ne.symm e]
  have a := Middle.ledger_of_nn w.mid v.nn (A:=A) h d
  have b := plus_nn w.squares h
  simp only [eq,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,vertex]
  dsimp only [Sheet.mid] at a ⊢
  linarith only [a,b]

end LeapsInBounds.Proofs.BookRamseyB3.At43
