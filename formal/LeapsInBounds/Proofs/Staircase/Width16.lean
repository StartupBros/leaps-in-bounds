module
public import LeapsInBounds.Proofs.Staircase.Even
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem stamp_16:StampUpperBound 16 147232800:= by
  have h:= MapFoldingCatalan.upper 1 15 (by decide) StampFoldingSmall.upper_one
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h
public theorem filter_2_16:Nat.card (Survive 32 0 2) ≤ 12620558438136:= by
  exact Diagram.Grove.paid (K:=16) (u:=7)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_2_16:UpperBound 2 16 50482233752544:= by
  exact (survive_gate_upper (m:=1) (n:=15) (p:=1) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 2 filter_2_16))
public theorem upper_3_16:UpperBound 3 16 1419653494265932132452432:= by
  exact Gaps.Dual.Reserve.certificate (n:=15) upper_2_16 stamp_16 (by decide +kernel)
public theorem filter_4_16:Nat.card (Survive 64 0 4) ≤ 740131499258543625523878783936:= by
  exact Diagram.Grove.paid (K:=32) (u:=14)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_4_16:UpperBound 4 16 11842103988136698008382060542976:= by
  exact (survive_gate_upper (m:=3) (n:=15) (p:=2) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 8 filter_4_16))
public theorem upper_5_16:UpperBound 5 16 31781481688830255181937310670066933551502080:= by
  exact Gaps.Dual.Reserve.packed_price (m:=2) (n:=15) (by decide)
    upper_4_16 upper_3_16 (by decide +kernel)
public theorem filter_6_16:Nat.card (Survive 96 0 6) ≤ 112264036846276263929280263392138501500342955712:= by
  exact Diagram.Grove.paid (K:=48) (u:=21)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_6_16:UpperBound 6 16 7184898358161680891473936857096864096021949165568:= by
  exact (survive_middle_quota (m:=5) (n:=15) (p:=3) Gaps.Strip.C6.paired_six
    (by decide) (by decide) (by decide)).trans
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right 32 filter_6_16))
public theorem upper_7_16:UpperBound 7 16 1280473021563309062471520130872971870548262166944016181073567664:= by
  exact Gaps.Dual.Reserve.packed_price (m:=4) (n:=15) (by decide)
    upper_6_16 upper_5_16 (by decide +kernel)
end LeapsInBounds.Proofs.TwinRows
