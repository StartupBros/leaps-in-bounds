module
public import LeapsInBounds.Proofs.WeakRegion04
public import LeapsInBounds.Proofs.WeakRegion12
public import LeapsInBounds.Proofs.WeakRegion17
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v116 : Key := ([0,1,0,2,0,1,0,1,0],3)
def t116 : Trie :=
  .grow [.clash 3,.clash 2,.grow [.prior,.grow [.clash 5,.clash 4,.grow [.grow [.clash 5,.grow [.grow [.clash 7,.clash 2,.clash 6,b964],.clash 4,.grow [.clash 7,.clash 2,.clash 6,b964],b965],b966,b967],.clash 2,.grow [.clash 5,b968,b967,b967],.grow [.clash 5,b968,b967,b967,b967]],b969],.grow [.clash 5,.clash 4,.grow [.grow [.clash 5,b970,.grow [.grow [.clash 7,b971,.clash 6,b968],b965,b968,b965],b967],.grow [.clash 5,b968,b875,b968],.grow [.clash 5,b968,b967,b967],.grow [.clash 5,b968,b967,b967,b967]],b969],.grow [.clash 5,.clash 4,.grow [.grow [.clash 5,.grow [.grow [.clash 7,.clash 2,.clash 6,b972,.grow [.grow [.clash 5,.clash 4,.clash 6,b973,.grow [.grow [.clash 7,b967,b974,b967,b967,b967],b967,b967,b967,b967,b967],.grow [.grow [.clash 7,b967,.grow [.grow [.clash 9,.clash 8,.clash 10,b882,b975,b882,b882],.grow [.clash 9,.clash 8,.clash 10,b976,b976,b976,b976],.grow [.clash 9,.clash 8,.clash 10,b976,b976,b976,b976],.grow [.clash 9,.clash 8,.clash 10,b976,b976,b976,b976],b977,.grow [.clash 9,.clash 8,.clash 10,b976,b976,b976,b976],.grow [.clash 9,.clash 8,.clash 10,b976,b976,b976,b976,b976]],b967,b967,b967,b967],b967,b967,b967,b967,b967,b967]],b978,b978,b978,b978,b978]],b965,.grow [.clash 7,.clash 2,.clash 6,b972,.grow [.grow [.clash 5,.clash 4,.clash 6,b965,b965,b965],b978,b978,b978,b978,b978]],b965,b965],.prior,b967,b967],.grow [.clash 5,b968,b875,b968,b968],.grow [.clash 5,b968,b967,b967,b967],.grow [.clash 5,b968,b967,b967,b967],.grow [.clash 5,b968,b967,b967,b967,b967]],b969,b969]],.prior]
theorem ok116 : Reject 3 v116 := by
  refine validate 3 [v106,v105,v107] ?_ 48 v116.1 v116.2 t116 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok106
  · exact ok105
  · exact ok107
end LeapsInBounds.Proofs.WeakTranslation
