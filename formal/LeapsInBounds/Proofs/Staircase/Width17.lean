module
public import LeapsInBounds.Proofs.Staircase.Odd
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_17:StampUpperBound 17 556212800:= by
  have h:= MapFoldingCatalan.upper 1 16 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_17:Nat.card (Survive 34 1 1) ≤ 346530557548000:= by
  exact Diagram.Grove.paid (K:=17) (u:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_17:UpperBound 2 17 693061115096000:= by
  exact (survive_gate_upper (m:=1) (n:=16) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right 2 filter_2_17))
public theorem upper_3_17:UpperBound 3 17 136120719172972293527637600:= by
  exact Gaps.Dual.Reserve.certificate (n:=16) upper_2_17 stamp_17 (by decide +kernel)
public theorem filter_4_17:Nat.card (Survive 68 2 2) ≤ 1138269636356300003567608203397128:= by
  exact Diagram.Grove.paid (K:=34) (u:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_17:UpperBound 4 17 9106157090850400028540865627177024:= by
  have g:= survive_column_upper (m:=3) (n:=16) (p:=2)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 2 = colLimit 2:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 2*2) filter_4_17)
public theorem upper_5_17:UpperBound 5 17 219523072804956546280693188812056520165189723715:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=16) (by decide)
    upper_4_17 upper_3_17 (by decide +kernel)
public theorem filter_6_17:Nat.card (Survive 102 3 3) ≤ 10875856264584689976440492018099897958717351254554720:= by
  exact Diagram.Grove.paid (K:=51) (u:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_17:UpperBound 6 17 348027400466710079246095744579196734678955240145751040:= by
  have g:= survive_column_upper (m:=5) (n:=16) (p:=3)
    (by decide) (by decide) (by decide) (by decide)
  have e:Gaps.Column.limit 3 = colLimit 3:= by
    simp only [Gaps.Column.limit,Gaps.Column.budget,colLimit,colBudget,Gaps.Audit.choose_eq,Gaps.Audit.cat_eq]
  rw [e] at g
  exact g.trans (Nat.mul_le_mul_right (colLimit 3*2) filter_6_17)
public theorem upper_7_17:UpperBound 7 17 399136631944922874037905109542549608960564196545696072305853082620076:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=16) (by decide)
    upper_6_17 upper_5_17 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
