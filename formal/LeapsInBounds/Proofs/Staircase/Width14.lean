module
public import LeapsInBounds.Proofs.Staircase.Even
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_14:StampUpperBound 14 10306296:= by
  have h:= MapFoldingCatalan.upper 1 13 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_14:Nat.card (Survive 28 0 2) ≤ 156704451288:= by
  exact Diagram.Grove.paid (K:=14) (u:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_14:UpperBound 2 14 626817805152:= by
  exact (survive_gate_upper (m:=1) (n:=13) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 filter_2_14))
public theorem upper_3_14:UpperBound 3 14 490373087591864784384:= by
  exact Gaps.Dual.Reserve.certificate (n:=13) upper_2_14 stamp_14 (by decide +kernel)
public theorem filter_4_14:Nat.card (Survive 56 0 4) ≤ 74389857142006475989487424:= by
  exact Diagram.Grove.paid (K:=28) (u:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_14:UpperBound 4 14 1190237714272103615831798784:= by
  exact (survive_gate_upper (m:=3) (n:=13) (p:=2) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 8 filter_4_14))
public theorem upper_5_14:UpperBound 5 14 52406898887288332398109505803253035500:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=13) (by decide)
    upper_4_14 upper_3_14 (by decide +kernel)
public theorem filter_6_14:Nat.card (Survive 84 0 6) ≤ 90455632666070341606115617205470095142080:= by
  exact Diagram.Grove.paid (K:=42) (u:=18)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_14:UpperBound 6 14 5789160490628501862791399501150086089093120:= by
  exact (survive_middle_quota (m:=5) (n:=13) (p:=3) Gaps.Strip.C6.paired_six
    (by decide) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 32 filter_6_14))
public theorem upper_7_14:UpperBound 7 14 11626100946490414584787434798348519791901435452241873208:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=13) (by decide)
    upper_6_14 upper_5_14 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
