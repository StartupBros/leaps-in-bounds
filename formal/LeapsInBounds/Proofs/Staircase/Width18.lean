module
public import LeapsInBounds.Proofs.Staircase.Even
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_18:StampUpperBound 18 2127513960:= by
  have h:= MapFoldingCatalan.upper 1 17 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_18:Nat.card (Survive 36 0 2) ≤ 1030975348163096:= by
  exact Diagram.Grove.paid (K:=18) (u:=8)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_18:UpperBound 2 18 4123901392652384:= by
  exact (survive_gate_upper (m:=1) (n:=17) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 filter_2_18))
public theorem upper_3_18:UpperBound 3 18 4605969663099244638762825672:= by
  exact Gaps.Dual.Reserve.certificate (n:=17) upper_2_18 stamp_18 (by decide +kernel)
public theorem filter_4_18:Nat.card (Survive 72 0 4) ≤ 7186506923237774171295358189591936:= by
  exact Diagram.Grove.paid (K:=36) (u:=16)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_18:UpperBound 4 18 114984110771804386740725731033470976:= by
  exact (survive_gate_upper (m:=3) (n:=17) (p:=2) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 8 filter_4_18))
public theorem upper_5_18:UpperBound 5 18 20644420501129011895679446755981451157050573614450:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=17) (by decide)
    upper_4_18 upper_3_18 (by decide +kernel)
public theorem filter_6_18:Nat.card (Survive 108 0 6) ≤ 130506550814634683605132926554241994671408310439823104:= by
  exact Diagram.Grove.paid (K:=54) (u:=24)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_18:UpperBound 6 18 8352419252136619750728507299471487658970131868148678656:= by
  exact (survive_middle_quota (m:=5) (n:=17) (p:=3) Gaps.Strip.C6.paired_six
    (by decide) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 32 filter_6_18))
public theorem upper_7_18:UpperBound 7 18 148370346271263191517444963246327942928331217512246380218402625385787012:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=17) (by decide)
    upper_6_18 upper_5_18 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
