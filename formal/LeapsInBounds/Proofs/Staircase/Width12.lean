module
public import LeapsInBounds.Proofs.Staircase.Even
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_12:StampUpperBound 12 731808:= by
  have h:= MapFoldingCatalan.upper 1 11 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_12:Nat.card (Survive 24 0 2) ≤ 1981140904:= by
  exact Diagram.Grove.paid (K:=12) (u:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_12:UpperBound 2 12 7924563616:= by
  exact (survive_gate_upper (m:=1) (n:=11) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 filter_2_12))
public theorem upper_3_12:UpperBound 3 12 193156572610232712:= by
  exact Gaps.Dual.Reserve.certificate (n:=11) upper_2_12 stamp_12 (by decide +kernel)
public theorem filter_4_12:Nat.card (Survive 48 0 4) ≤ 7223804226566896571200:= by
  exact Diagram.Grove.paid (K:=24) (u:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_12:UpperBound 4 12 115580867625070345139200:= by
  exact (survive_gate_upper (m:=3) (n:=11) (p:=2) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 8 filter_4_12))
public theorem upper_5_12:UpperBound 5 12 92735140069073047900705475036760:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=11) (by decide)
    upper_4_12 upper_3_12 (by decide +kernel)
public theorem filter_6_12:Nat.card (Survive 72 0 6) ≤ 66564143010743057792824129329480320:= by
  exact Diagram.Grove.paid (K:=36) (u:=15)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_12:UpperBound 6 12 4260105152687555698740744277086740480:= by
  exact (survive_middle_quota (m:=5) (n:=11) (p:=3) Gaps.Strip.C6.paired_six
    (by decide) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 32 filter_6_12))
public theorem upper_7_12:UpperBound 7 12 109587841804535135368210155360615327481138538304:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=11) (by decide)
    upper_6_12 upper_5_12 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
