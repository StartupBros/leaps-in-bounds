module
public import LeapsInBounds.Proofs.WeakRegion02
public import LeapsInBounds.Proofs.WeakRegion08
public import LeapsInBounds.Proofs.WeakRegion09
public import LeapsInBounds.Proofs.WeakRegion11
public import LeapsInBounds.Proofs.WeakRegion13
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v31 : Key := ([3,1,2,0,1,0,0],4)
def t31 : Trie :=
  .grow [.prior,.grow [.grow [.clash 1,b191,.grow [.clash 2,.clash 3,b434,b435,b434],b436,b436],.clash 3,.grow [b280,b191,.grow [b281,.clash 3,.grow [b282,b283,b283,b283,b283],b281,b281],b280,b280],.grow [b280,b191,.grow [b281,.clash 3,b437,b281,b281],b280,b280],.grow [b280,b191,.grow [b281,.clash 3,.grow [b282,b283,b283,b283,b283,b283],b281,b281,b281],b280,b280,b280]],.grow [.grow [.clash 1,b191,.grow [.clash 2,b438,b190,b190,b190],b191,b191],.clash 3,.grow [b191,b191,.grow [b190,b439,b190,b190,b190],b191,b191],.grow [b191,b191,.grow [b190,b439,b190,b190,b190],b191,b191],.grow [b191,b191,.grow [b190,b439,b190,b190,b190,b190],b191,b191,b191]],.grow [b440,.clash 3,b441,.grow [b191,b191,.grow [.grow [.clash 1,b195,b195,b195,b195],.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,b442,.grow [b443,b444,.clash 5,.clash 7,b445],b442],.grow [.clash 2,.clash 3,b446,.grow [.grow [.clash 4,b195,b195,.clash 7,b195],.grow [.clash 4,b195,b195,.clash 7,b195],.clash 5,.clash 7,.grow [.clash 4,b195,b195,.clash 7,b195,b195]],b446],b447,.grow [.clash 2,.clash 3,b448,b449,b446,b449]],b195,b195,b195,b195],.grow [b450,b195,b195,b195,b195],.grow [.grow [.clash 1,b451,b451,b451,b451],b195,b195,b195,b195],.grow [.grow [.clash 1,.grow [.clash 2,b452,b452,b453,b453,b453],.grow [.clash 2,b446,b446,.grow [.grow [.clash 4,b195,b195,.clash 7,b195,b195],.grow [.clash 4,b195,b195,.clash 7,b195,b195],.clash 5,.clash 7,b454,.grow [.clash 4,b195,b195,.clash 7,b195,b195,b195]],b446,b446],b447,.grow [.clash 2,b446,b448,.grow [b455,b456,.clash 5,.clash 7,.grow [.clash 4,b195,b195,.clash 7,b195,b195],b456],b446,b446],.grow [.clash 2,b457,b448,b457,b457,b446,b457]],b195,b195,b195,b195,b195]],b191,b191],b441],.prior]
theorem ok31 : Reject 3 v31 := by
  refine validate 3 [v28,v29] ?_ 48 v31.1 v31.2 t31 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok28
  · exact ok29

def v67 : Key := ([0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],3)
def t67 : Trie :=
  .grow [.clash 7,.clash 2,.clash 6,.grow [.prior,.prior,.prior,.grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b706,b680],b707,b708,b707,b707],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b709,b680],b707,b708,b707,b707],b710],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659],.clash 2,b708,b707,b707],.clash 10,b711,b710],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b680],b707,b708,b707,b707],.clash 10,b711,b710],.grow [.clash 9,.grow [b712,b713,b712,b707,b712],.clash 10,b711,b710],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659,b659],b707,b708,b707,b707,b707],.clash 10,b711,b710,b710]],b714],.grow [.clash 9,.clash 4,.clash 6,.prior,b719,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b720,b721,b721,b721],b722,b722,b722,b722,b722,b722],.clash 10,b723,b723,b723,b723],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b720,b721,b721,b721],.clash 2,b722,b722,b722,b722,b722],.clash 10,b724,b724,b724,b724],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b720,b721,b721,b721],b722,b722,b722,b722,b722,b722],.clash 10,b724,b724,b724,b724],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b720,b721,b721,b721],b722,b722,b722,b722,b722,b722],.clash 10,b724,b724,b724,b724],.grow [.clash 9,.grow [b725,b722,b722,b722,b722,b722,b722],.clash 10,b724,b724,b724,b724],b726,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b720,b721,b721,b721,b721],b722,b722,b722,b722,b722,b722,b722],.clash 10,b724,b724,b724,b724,b724]]]]]
theorem ok67 : Reject 3 v67 := by
  refine validate 3 [v48,v49,v50,v47] ?_ 48 v67.1 v67.2 t67 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ok48
  · exact ok49
  · exact ok50
  · exact ok47
end LeapsInBounds.Proofs.WeakTranslation
