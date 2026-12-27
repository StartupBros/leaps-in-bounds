module
public import LeapsInBounds.Proofs.Staircase.Pinned
public import LeapsInBounds.Proofs.Staircase.Payout
namespace LeapsInBounds.Proofs.TwinRows
open Folding Gaps.Patches MapFoldingCatalan
set_option maxHeartbeats 18000000
set_option maxRecDepth 270000
set_option exponentiation.threshold 4000000
public theorem filter_8_7:Nat.card (Survive 56 4 4) ≤ 501022486763628687651470384560:= by
  exact Diagram.Grove.paid (K:=28) (u:=12)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
public theorem upper_7_8:UpperBound 7 8 62126788358689957268782327685440:= by
  apply PairedRows.transpose_upper
  exact (survive_prescribed_column (m:=7) (n:=6) (p:=4) Gaps.Strip.Pinned.eight
    (by decide) (by decide) (by decide)).trans (Nat.mul_le_mul_right 124 filter_8_7)
end LeapsInBounds.Proofs.TwinRows
