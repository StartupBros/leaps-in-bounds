module
public import LeapsInBounds.Proofs.Staircase.Odd
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_15:StampUpperBound 15 38648610:= by
  have h:= MapFoldingCatalan.upper 1 14 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_15:Nat.card (Survive 30 1 1) ≤ 4259174636778:= by
  exact Diagram.Grove.paid (K:=15) (u:=7)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_15:UpperBound 2 15 8518349273556:= by
  exact (survive_gate_upper (m:=1) (n:=14) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right 2 filter_2_15))
public theorem upper_3_15:UpperBound 3 15 44525674644912208116450:= by
  exact Gaps.Dual.Reserve.certificate (n:=14) upper_2_15 stamp_15 (by decide +kernel)
public theorem filter_4_15:Nat.card (Survive 60 2 2) ≤ 116899640155430588638370365464:= by
  exact Diagram.Grove.paid (K:=30) (u:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_15:UpperBound 4 15 935197121243444709106962923712:= by
  have g:= survive_column_upper (m:=3) (n:=14) (p:=2)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 2 = colLimit 2:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 2*2) filter_4_15)
public theorem upper_5_15:UpperBound 5 15 355269656018074425459410291429508821444625:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=14) (by decide)
    upper_4_15 upper_3_15 (by decide +kernel)
public theorem filter_6_15:Nat.card (Survive 90 3 3) ≤ 9270536083763190970700325058310874992253566672:= by
  exact Diagram.Grove.paid (K:=45) (u:=21)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_15:UpperBound 6 15 296657154680422111062410401865947999752114133504:= by
  have g:= survive_column_upper (m:=5) (n:=14) (p:=3)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 3 = colLimit 3:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 3*2) filter_6_15)
public theorem upper_7_15:UpperBound 7 15 3649225020886058276798051302991147166919044963681514205943840:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=14) (by decide)
    upper_6_15 upper_5_15 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
