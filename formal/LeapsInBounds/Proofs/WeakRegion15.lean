module
public import LeapsInBounds.Proofs.WeakRegion02
public import LeapsInBounds.Proofs.WeakRegion03
public import LeapsInBounds.Proofs.WeakRegion08
public import LeapsInBounds.Proofs.WeakRegion11
public import LeapsInBounds.Proofs.WeakRegion13
public import LeapsInBounds.Proofs.WeakRegion14
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v32 : Key := ([2,0,1,0,0],3)
def t32 : Trie :=
  .grow [.clash 2,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.grow [b139,b140,.grow [.clash 4,.clash 3,.grow [b141,b142,b141,b141],b143],b139],b144],.grow [.clash 2,.clash 3,.grow [b140,b140,.grow [.clash 4,b145,b146,b146],b140],.grow [b140,b140,.grow [.clash 4,b147,b146,b146,b146],b140,b140]],.grow [.clash 2,.clash 3,.grow [b140,b140,.grow [.clash 4,b148,b143,b143,b143],b140,b140],.grow [b140,b140,b149,b140,b140],b150]],.grow [.prior,.grow [.grow [.clash 1,.clash 3,b186,b187],.clash 3,b188,b188],.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,b189,b190,b190],b191],.clash 3,.grow [b191,.clash 3,.grow [b190,b192,b190,b190],b191],.grow [b191,.clash 3,.grow [b190,b192,b190,b190,b190],b191,b191]],.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,b189,b193,b193,b193],b191,b194],.clash 3,.grow [b191,.clash 3,.grow [.grow [.clash 1,b195,b195,b195,b195],b192,b192,b192,b192],b191,b191],.grow [b191,.clash 3,b196,b191,b191],.grow [b191,.clash 3,.grow [.grow [.clash 1,b195,b195,b195,b195,b195],b192,b192,b192,b192,b192],b191,b191,b191]]],.prior,.prior],b510,b511]
theorem ok32 : Reject 3 v32 := by
  refine validate 3 [v6,v30,v31] ?_ 48 v32.1 v32.2 t32 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok6
  · exact ok30
  · exact ok31

def v79 : Key := ([2,0,2,0,2,0,1,0,2,0,1,0,1,0],3)
def t79 : Trie :=
  .grow [.grow [.clash 7,.grow [.prior,.prior,.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 9,.clash 4,.clash 6,.prior,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b688,b690,b690],.grow [.clash 11,.clash 8,.clash 10,b688,b756,b756],.clash 6,.grow [.clash 11,.clash 8,.clash 10,b688,b756,b756],b740,.grow [.clash 11,.clash 8,.clash 10,b688,b756,b756,b756]],.clash 10,b741,b741,b741],.grow [.clash 9,b742,.clash 10,b742,b742,b742],.grow [.clash 9,b742,.clash 10,b742,b742,b742],.grow [.clash 9,b742,.clash 10,b742,b742,b742],.grow [.clash 9,b742,.clash 10,b742,b742,b742],.grow [.clash 9,b742,.clash 10,b742,b742,b742,b742]]],.prior,.grow [.clash 9,.clash 4,.clash 6,.grow [b758,b759,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b733,b733,b733]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b733],b746,.clash 6,b746,b746],b732],b758,b758],.grow [b758,b749,b749,b749,b749,b749]],b750,.grow [.clash 9,.clash 4,.clash 6,.prior,b753,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b761,b762,b762,b762],b722,.clash 6,b722,b722,b722,b722],.clash 10,b723,b723,b723,b723],b749,b749,b749,b749,b749,b749]]]],.prior],.clash 6,b807],.prior,.grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 9,.clash 4,.clash 6,b818,b818],.grow [.clash 9,.clash 4,.clash 6,b818,b818],.grow [.clash 9,.clash 4,.clash 6,b818,b818],.grow [.clash 9,.clash 4,.clash 6,b818,b818],.grow [.clash 9,.clash 4,.clash 6,b818,b818,b818]]],.grow [.clash 7,.clash 2,.clash 6,b600],b600,b600],.clash 6,b819],.prior]
theorem ok79 : Reject 3 v79 := by
  refine validate 3 [v67,v68,v54,v56,v55,v69,v77,v78] ?_ 48 v79.1 v79.2 t79 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok67
  · exact ok68
  · exact ok54
  · exact ok56
  · exact ok55
  · exact ok69
  · exact ok77
  · exact ok78
end LeapsInBounds.Proofs.WeakTranslation
