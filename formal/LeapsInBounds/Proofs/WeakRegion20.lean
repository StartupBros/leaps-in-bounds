module
public import LeapsInBounds.Proofs.WeakRegion05
public import LeapsInBounds.Proofs.WeakRegion10
public import LeapsInBounds.Proofs.WeakRegion19
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v145 : Key := ([0,1,0],2)
def t145 : Trie :=
  .grow [.clash 1,.grow [.prior,.grow [.grow [.clash 1,.clash 2,.grow [.grow [.clash 3,.clash 4,b1170,b1171],.grow [.clash 3,.clash 4,.grow [b1172,.clash 2,b1172,b1172],b1173],b1174,b1174]],.clash 2,.grow [.grow [.clash 1,b1175,b1175,b1175],.clash 2,b1176,b1176]],.grow [.prior,.clash 2,b1206,.grow [.grow [.clash 1,.grow [.grow [.clash 3,.clash 2,.grow [b1207,.grow [.clash 3,.clash 4,b1208,.grow [b1207,.clash 2,b1207,.grow [b1209,b1210,b1210,b1210,b1210],b1207],b1208],b1207,b1207,b1207],b1184,b1184],b1211,.grow [.clash 3,.clash 2,.grow [b1207,b1200,b1207,b1207,b1207],b1184,b1184],.grow [.clash 3,.clash 2,.grow [b1207,.grow [b1212,.clash 4,b1212,b1213,b1212],b1207,b1207,b1207],b1184,b1184],.grow [.clash 3,.clash 2,.grow [b1207,.grow [b1212,.clash 4,b1212,.grow [b1207,.clash 2,b1207,.grow [b1209,b1210,b1210,b1210,b1210,b1210],b1207,b1207],b1212,b1212],b1207,b1207,b1207,b1207],b1184,b1184,b1184]],b1214,.grow [.grow [.clash 3,b1184,b1215,b1184,b1184],.grow [.clash 3,b1216,b1215,b1216,b1216],b1193,.grow [.clash 3,b1184,b1215,b1184,b1184],.grow [.clash 3,b1184,b1215,b1184,b1184,b1184]],b1214],.grow [b1217,.grow [b1181,.clash 2,.grow [b1178,.clash 2,.grow [.grow [.clash 1,.clash 4,b1178,b1218,b1218],.clash 4,b1177,b1177,b1177],b1178,b1178],b1181,b1181],b1217,b1217,b1217],.grow [b1214,.grow [b1186,b1183,.grow [b1184,.clash 2,.grow [b1187,b1219,.grow [b1220,.clash 4,.clash 5,.grow [b1221,b1188,b1188,b1188,b1188],b1220],b1219,b1219],b1184,b1184],b1186,b1186],b1214,.grow [b1186,b1183,.grow [b1184,b1184,b1215,b1184,b1184],b1186,b1186],b1214],b1222,.prior]]],b1251]
theorem ok145 : Reject 3 v145 := by
  refine validate 3 [v123,v122,v121] ?_ 48 v145.1 v145.2 t145 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok123
  · exact ok122
  · exact ok121
end LeapsInBounds.Proofs.WeakTranslation
