module
public import LeapsInBounds.Proofs.WeakRegion01
public import LeapsInBounds.Proofs.WeakRegion08
public import LeapsInBounds.Proofs.WeakRegion13
public import LeapsInBounds.Proofs.WeakRegion15
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v99 : Key := ([0,2,0,2,0,1,0,2,0,1,0,1,0],3)
def t99 : Trie :=
  .grow [.clash 5,.grow [.prior,.prior,.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b596,b606,b596,b596],.grow [.clash 9,b596,b606,b596,b596],.grow [.clash 9,b596,b606,b596,b596],.grow [.clash 9,b596,b606,b596,b596],.grow [.clash 9,b596,b606,b596,b596,b596]],.grow [.grow [.clash 9,b596,b606,b596,b596,b596],b581,b581,b581,b581,b581]],.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b600,b606,b600,b600],.clash 2,.grow [.clash 9,b600,b606,b600,b600],.grow [.clash 9,b600,b606,b600,b600],.grow [.clash 9,b600,b606,b600,b600,b600]],.grow [.grow [.clash 9,b600,b606,b600,b600,b600],.clash 2,b603,b603,b603,b603]],.grow [.clash 7,.clash 4,.clash 6,.grow [b607,b608,.grow [.clash 9,b596,b606,b596,b596],b607,b607],.grow [b607,b603,b603,b603,b603,b603]],b609,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b596,b606,b596,b596,b596],.grow [.clash 9,b596,b610,b596,b596,b596],.grow [.clash 9,b596,b606,b596,b596,b596],.grow [.clash 9,b596,b606,b596,b596,b596],.grow [.clash 9,b596,b606,b596,b596,b596],.grow [.clash 9,b596,b606,b596,b596,b596,b596]],b605,.grow [.grow [.clash 9,b596,b606,b596,b596,b596,b596],b603,b603,b603,b603,b603,b603]]]],.prior],.prior,b870]
theorem ok99 : Reject 3 v99 := by
  refine validate 3 [v37,v38,v39,v79] ?_ 48 v99.1 v99.2 t99 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok79

def v146 : Key := ([0,0],1)
def t146 : Trie :=
  .grow [.clash 1,.grow [.grow [.clash 1,.grow [.clash 2,.prior,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.grow [b118,b119,b118,b118],b120,b120],b121],.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.grow [.grow [.clash 4,.clash 5,.grow [.clash 2,.grow [.grow [.clash 4,.grow [.clash 2,.clash 7,.clash 6,b122],b123,b124],.clash 5,b125,b125],b126,b126],b127],.grow [.clash 4,.clash 5,.grow [.grow [.clash 1,.clash 5,.grow [.clash 2,b126,b123,b124],b125],.grow [.grow [.clash 1,.grow [.clash 2,.clash 7,.clash 6,b122],b123,b124],.clash 5,.grow [b124,.grow [.grow [.clash 1,.grow [.clash 2,.clash 7,.clash 6,b128],b129,b130],.clash 7,.clash 6,b131],b123,b124],b125],b126,b126],b132],b133,.grow [.clash 4,.clash 5,.grow [b134,.grow [.grow [.clash 1,.grow [.clash 2,.clash 7,.clash 6,b122,b122],b135,b124,b124],.clash 5,b125,b125,b125],b126,b126,b126],b127,b127]],b136],.grow [.clash 2,.clash 3,b132,b136],.grow [.clash 2,.clash 3,b132,b136,b136]],.clash 3,.grow [b120,.grow [.grow [.clash 1,.grow [.clash 2,.clash 5,.grow [b137,.grow [.clash 4,.clash 5,.clash 6,b138],b137,b137],b119],b22,b22],.clash 3,b119,b119],b120,b120],b121],b118,b118]],.prior],.prior,.grow [.grow [.clash 1,b570,b571,b571],.grow [b572,b571,b571,b571],.grow [b572,b571,b571,b571],.grow [b572,b571,b571,b571,b571]]]]
theorem ok146 : Reject 3 v146 := by
  refine validate 3 [v4,v32,v34] ?_ 48 v146.1 v146.2 t146 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok4
  · exact ok32
  · exact ok34
end LeapsInBounds.Proofs.WeakTranslation
