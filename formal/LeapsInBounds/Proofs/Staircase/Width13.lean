module
public import LeapsInBounds.Proofs.Staircase.Odd
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_13:StampUpperBound 13 2718144:= by
  have h:= MapFoldingCatalan.upper 1 12 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_13:Nat.card (Survive 26 1 1) ≤ 53175160704:= by
  exact Diagram.Grove.paid (K:=13) (u:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_13:UpperBound 2 13 106350321408:= by
  exact (survive_gate_upper (m:=1) (n:=12) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right 2 filter_2_13))
public theorem upper_3_13:UpperBound 3 13 16459845660258516945:= by
  exact Gaps.Dual.Reserve.certificate (n:=12) upper_2_13 stamp_13 (by decide +kernel)
public theorem filter_4_13:Nat.card (Survive 52 2 2) ≤ 11709020984737749481364400:= by
  exact Diagram.Grove.paid (K:=26) (u:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_13:UpperBound 4 13 93672167877901995850915200:= by
  have g:= survive_column_upper (m:=3) (n:=12) (p:=2)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 2 = colLimit 2:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 2*2) filter_4_13)
public theorem upper_5_13:UpperBound 5 13 618972650085995143471746715744686600:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=12) (by decide)
    upper_4_13 upper_3_13 (by decide +kernel)
public theorem filter_6_13:Nat.card (Survive 78 3 3) ≤ 7382452220500141825896782780654549530400:= by
  exact Diagram.Grove.paid (K:=39) (u:=18)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_13:UpperBound 6 13 236238471056004538428697048980945584972800:= by
  have g:= survive_column_upper (m:=5) (n:=12) (p:=3)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 3 = colLimit 3:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 3*2) filter_6_13)
public theorem upper_7_13:UpperBound 7 13 34514733892626396723793406285964311373007967871765885:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=12) (by decide)
    upper_6_13 upper_5_13 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
