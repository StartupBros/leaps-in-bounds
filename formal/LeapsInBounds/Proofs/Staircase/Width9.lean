module
public import LeapsInBounds.Proofs.Staircase.Odd
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_9:StampUpperBound 9 14112:= by
  have h:= MapFoldingCatalan.upper 1 8 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_9:Nat.card (Survive 18 1 1) ≤ 8866396:= by
  exact Diagram.Grove.paid (K:=9) (u:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_9:UpperBound 2 9 17732792:= by
  exact (survive_gate_upper (m:=1) (n:=8) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right 2 filter_2_9))
public theorem upper_3_9:UpperBound 3 9 3566747016504:= by
  exact Gaps.Dual.Reserve.certificate (n:=8) upper_2_9 stamp_9 (by decide +kernel)
public theorem filter_4_9:Nat.card (Survive 36 2 2) ≤ 103728899007218400:= by
  exact Diagram.Grove.paid (K:=18) (u:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_9:UpperBound 4 9 829831192057747200:= by
  have g:= survive_column_upper (m:=3) (n:=8) (p:=2)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 2 = colLimit 2:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 2*2) filter_4_9)
public theorem upper_5_9:UpperBound 5 9 2354696844611396157911520:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=8) (by decide)
    upper_4_9 upper_3_9 (by decide +kernel)
public theorem filter_6_9:Nat.card (Survive 54 3 3) ≤ 3364487448299937576432297344:= by
  exact Diagram.Grove.paid (K:=27) (u:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_9:UpperBound 6 9 107663598345598002445833515008:= by
  have g:= survive_column_upper (m:=5) (n:=8) (p:=3)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 3 = colLimit 3:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 3*2) filter_6_9)
public theorem upper_7_9:UpperBound 7 9 3166311133624383462961266901567517142:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=8) (by decide)
    upper_6_9 upper_5_9 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
