module
public import LeapsInBounds.Proofs.Staircase.Odd
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_11:StampUpperBound 11 194040:= by
  have h:= MapFoldingCatalan.upper 1 10 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_11:Nat.card (Survive 22 1 1) ≤ 677464710:= by
  exact Diagram.Grove.paid (K:=11) (u:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_11:UpperBound 2 11 1354929420:= by
  exact (survive_gate_upper (m:=1) (n:=10) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right 2 filter_2_11))
public theorem upper_3_11:UpperBound 3 11 7019353231185240:= by
  exact Gaps.Dual.Reserve.certificate (n:=10) upper_2_11 stamp_11 (by decide +kernel)
public theorem filter_4_11:Nat.card (Survive 44 2 2) ≤ 1132072575775151027592:= by
  exact Diagram.Grove.paid (K:=22) (u:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_11:UpperBound 4 11 9056580606201208220736:= by
  have g:= survive_column_upper (m:=3) (n:=10) (p:=2)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 2 = colLimit 2:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 2*2) filter_4_11)
public theorem upper_5_11:UpperBound 5 11 1162820445099350296264563870180:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=10) (by decide)
    upper_4_11 upper_3_11 (by decide +kernel)
public theorem filter_6_11:Nat.card (Survive 66 3 3) ≤ 5347802820986126377417726261752176:= by
  exact Diagram.Grove.paid (K:=33) (u:=15)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_11:UpperBound 6 11 171129690271556044077367240376069632:= by
  have g:= survive_column_upper (m:=5) (n:=10) (p:=3)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 3 = colLimit 3:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 3*2) filter_6_11)
public theorem upper_7_11:UpperBound 7 11 332385726444557022694373671100031684618299680:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=10) (by decide)
    upper_6_11 upper_5_11 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
