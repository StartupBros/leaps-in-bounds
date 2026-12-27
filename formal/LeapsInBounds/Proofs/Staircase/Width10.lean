module
public import LeapsInBounds.Proofs.Staircase.Even
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_10:StampUpperBound 10 52920:= by
  have h:= MapFoldingCatalan.upper 1 9 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_10:Nat.card (Survive 20 0 2) ≤ 25628324:= by
  exact Diagram.Grove.paid (K:=10) (u:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_10:UpperBound 2 10 102513296:= by
  exact (survive_gate_upper (m:=1) (n:=9) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 filter_2_10))
public theorem upper_3_10:UpperBound 3 10 89155110782400:= by
  exact Gaps.Dual.Reserve.certificate (n:=9) upper_2_10 stamp_10 (by decide +kernel)
public theorem filter_4_10:Nat.card (Survive 40 0 4) ≤ 665783485191434544:= by
  exact Diagram.Grove.paid (K:=20) (u:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_10:UpperBound 4 10 10652535763062952704:= by
  exact (survive_gate_upper (m:=3) (n:=9) (p:=2) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 8 filter_4_10))
public theorem upper_5_10:UpperBound 5 10 176206818479790410351790300:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=9) (by decide)
    upper_4_10 upper_3_10 (by decide +kernel)
public theorem filter_6_10:Nat.card (Survive 60 0 6) ≤ 42823382171993146658035112128:= by
  exact Diagram.Grove.paid (K:=30) (u:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_10:UpperBound 6 10 2740696459007561386114247176192:= by
  exact (survive_middle_quota (m:=5) (n:=9) (p:=3) Gaps.Strip.C6.paired_six
    (by decide) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 32 filter_6_10))
public theorem upper_7_10:UpperBound 7 10 1047080121520812989683971796759453717740:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=9) (by decide)
    upper_6_10 upper_5_10 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
