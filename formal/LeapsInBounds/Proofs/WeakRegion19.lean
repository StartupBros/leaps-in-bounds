module
public import LeapsInBounds.Proofs.WeakRegion05
public import LeapsInBounds.Proofs.WeakRegion13
public import LeapsInBounds.Proofs.WeakRegion18
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v123 : Key := ([0,1,0,1,0],2)
def t123 : Trie :=
  .grow [.clash 1,.clash 2,.grow [.grow [.clash 3,.grow [.prior,.grow [.clash 3,.clash 2,.grow [.grow [.clash 5,.clash 4,.grow [.grow [.clash 3,.grow [.grow [.clash 5,.clash 2,.clash 6,b1031],b1032,b1032,b1032],b1033,b1034],.clash 4,.grow [.clash 3,b1029,b1029,b1029],b1029],b1035],.clash 2,.grow [.clash 5,.clash 4,.grow [.grow [.clash 1,b1036,b1034,b968],.clash 4,b1036,b1037],b969],.grow [.clash 5,.clash 4,.grow [.grow [.clash 1,b1036,b1034,b968,b968],.clash 4,b1036,b1037,b1037],b969,b969]],b1038],.grow [.clash 3,.clash 2,.grow [.grow [.clash 5,.clash 4,b1039,b1037],.grow [.clash 5,.clash 4,b1040,b1037],.grow [.clash 5,.clash 4,b1040,b1037],.grow [.clash 5,.clash 4,b1040,b1037,b1037]],b1038],.grow [.clash 3,.clash 2,.grow [.prior,.grow [.clash 5,.clash 4,.grow [.grow [.clash 1,b1036,b1034,b968,b968],.clash 2,b1037,b1037,b1037],b1037,b1037],.grow [.clash 5,.clash 4,.grow [.grow [.clash 1,b1036,b1034,b968,b968],b1037,b1037,b1037,b1037],b1037,b1037],.grow [.clash 5,.clash 4,.grow [b1118,b1037,b1037,b1037,b1037],b1037,b1037],.grow [.clash 5,.clash 4,.grow [.grow [.clash 1,b1036,b1034,b968,b968,b968],b1037,b1037,b1037,b1037,b1037],b1037,b1037,b1037]],b1038,b1038]],.prior,b1144],.grow [.clash 3,.grow [.grow [.clash 1,.clash 2,.grow [.grow [.clash 3,.clash 4,b1145,b1146],.clash 4,b1030,b1030],.grow [.grow [.clash 3,.clash 4,b1147,b1146,b1146],.clash 4,b1030,b1030,b1030]],.clash 2,b1148,b1148],.grow [.grow [.clash 1,b1149,b1150,b1151],.clash 2,b1038,b1038],b1152],.grow [.clash 3,.grow [.grow [.clash 1,.clash 2,b1153,b1154],b1155,b1155,b1155],b1156,b1152],.prior]]
theorem ok123 : Reject 3 v123 := by
  refine validate 3 [v116,v115,v117,v118] ?_ 48 v123.1 v123.2 t123 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ok116
  · exact ok115
  · exact ok117
  · exact ok118
end LeapsInBounds.Proofs.WeakTranslation
