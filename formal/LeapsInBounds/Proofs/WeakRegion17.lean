module
public import LeapsInBounds.Proofs.WeakRegion13
public import LeapsInBounds.Proofs.WeakRegion16
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v106 : Key := ([0,2,0,1,0,2,0,1,0,1,0],3)
def t106 : Trie :=
  .grow [.clash 5,.clash 4,.grow [.prior,.grow [.clash 5,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,b871,b871],.clash 4,.grow [.clash 7,.clash 4,.clash 6,b871,b589],.grow [.clash 7,.clash 4,.clash 6,b871,b589],.grow [.clash 7,.clash 4,.clash 6,b871,b589,b589]]],.clash 2,.grow [.clash 7,.clash 2,.clash 6,.grow [b872,.clash 4,b872,b872,b872]],b872],.grow [.grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,b873],.clash 4,b872,b872],.clash 6,b872],.clash 2,b874,b874],b875],.grow [.clash 5,.grow [.grow [.clash 7,.clash 2,.clash 6,b876],b872,.grow [.clash 7,.clash 2,.clash 6,b876],b872],.grow [.grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 9,.clash 4,.clash 6,b877,b877],.grow [.clash 9,.clash 4,.clash 6,b877,b877],.clash 6,.grow [.clash 9,.clash 4,.clash 6,b877,b877],.grow [.clash 9,.clash 4,.clash 6,b877,b877,b877]]],b872,b872,b872],.clash 6,b872],b870,b874,b874],b870],.grow [.clash 5,.grow [.grow [.clash 7,.clash 2,.clash 6,b878,.grow [.grow [.clash 7,.clash 4,.clash 6,b879,.grow [.grow [.clash 9,b874,b880,b874,b874,b874],b881,b881,b881,b881,b881],.grow [.grow [.clash 9,b874,.grow [.grow [.clash 7,.clash 8,.clash 10,b882,b883,b882,b882],b874,b874,b874,b874,b874,b874],b874,b874,b874,b874],b881,b881,b881,b881,b881,b881]],.grow [.clash 7,.clash 4,.clash 6,b884,.grow [.grow [.clash 9,b874,b880,b874,b874,b874],.clash 2,b881,b881,b881,b881],b884],.grow [.clash 7,.clash 4,.clash 6,b884,.grow [.grow [.clash 9,b874,b880,b874,b874,b874],b881,b881,b881,b881,b881],b884],.grow [.clash 7,.clash 4,.clash 6,b884,.grow [.grow [.clash 9,b874,b880,b874,b874,b874],b881,b881,b881,b881,b881],b884],.grow [.clash 7,.clash 4,.clash 6,b884,b885,b884],.grow [.clash 7,.clash 4,.clash 6,b884,.grow [.grow [.clash 9,b874,b880,b874,b874,b874,b874],b881,b881,b881,b881,b881,b881],b884,b884]]],b872,.grow [.clash 7,.clash 2,.clash 6,b878,.grow [b872,b886,b872,b872,b872,b872]],b872,b872],.prior,b870,b870]],b963]
theorem ok106 : Reject 3 v106 := by
  refine validate 3 [v99,v98] ?_ 48 v106.1 v106.2 t106 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok99
  · exact ok98
end LeapsInBounds.Proofs.WeakTranslation
