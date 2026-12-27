module
public import LeapsInBounds.Proofs.Staircase.Projection
import all LeapsInBounds.Proofs.MapFoldingCatalan
import all LeapsInBounds.Proofs.RootedGaps.Bridge
import all LeapsInBounds.Proofs.Staircase.Projection
set_option maxHeartbeats 1600000
noncomputable section
namespace LeapsInBounds.Proofs.MapFoldingCatalan
open Folding Gaps Gaps.Column Gaps.Squares Finset
variable {m p n:ℕ}
private lemma sameFirsts (ho:n%2=0) (s t:Stack (m+1) n)
   (e:mate s=mate t):firsts s=firsts t:=by
 have h (s:Stack (m+1) n) (x):x∈firsts s ↔ mate s 1 x=x:=by
   rw [mem_firsts,fixed_levels]
   simp [ho]
 ext x
 rw [h,h,e]
