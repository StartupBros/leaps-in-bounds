module
public import LeapsInBounds.Proofs.WeakData
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v144 : Key := ([0,1,2,1,0],3)
def t144 : Trie :=
  .grow [.clash 1,.clash 2,.grow [.grow [.clash 1,.grow [.grow [.clash 1,.clash 2,.grow [.grow [.clash 5,.clash 4,.grow [.grow [.clash 5,b1254,.grow [.grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 9,.clash 4,.clash 6,b1255,b1255],.grow [.clash 9,.clash 4,.clash 6,b1255,b1255],.grow [.clash 9,.clash 4,.clash 6,b1255,b1255],.grow [.clash 9,.clash 4,.clash 6,b1255,b1255],.grow [.clash 9,.clash 4,.clash 6,b1255,b1255,b1255]]],b1255,.clash 3,b1255],.clash 6,b1256],b1256,.clash 3,b1256],b1256],b1257,.clash 3,b1257],b1258],b1258,b1258,b1258],b1259],.grow [.grow [.clash 1,.clash 2,.grow [.clash 5,.clash 4,.grow [b1260,.clash 4,b1261,b1257],b1261],b1258],.clash 2,b1259,b1259],.clash 3,.grow [b1259,.clash 2,b1259,b1259,b1259]],.grow [.grow [.clash 1,b1262,b1259,b1259],.grow [.grow [.clash 1,.clash 2,.clash 3,b1258],b1262,b1259,b1259],.clash 3,.grow [b1259,b1263,b1263,b1263,b1263]],b1264],.grow [b1264,b1265,b1266,b1264],.grow [b1264,.grow [.grow [.clash 1,.clash 2,.clash 3,b1259],.grow [b1267,.clash 2,.clash 3,b1259],.clash 3,.grow [b1259,.clash 2,.clash 3,b1259,b1259]],b1268,b1264],.grow [b1264,.grow [.grow [.clash 1,.clash 2,.grow [.grow [.clash 1,.clash 4,.grow [.grow [.clash 5,b1269,b1270,b1271,b1271],.grow [.clash 5,b1269,b1270,b1272,b1272],.clash 3,.grow [.clash 5,b1269,b1271,b1271,b1271],.grow [.clash 5,b1269,b1271,b1271,b1271,b1271]],b1258,b1258],b1258,b1258,b1258,b1258],b1259,b1259],.grow [.grow [.clash 1,.clash 2,.grow [b1273,.clash 4,.grow [b1274,.clash 4,b1275,b1276,b1276],b1273,b1273],b1258,b1258],.clash 2,b1259,b1259,b1259],.clash 3,.grow [b1259,.clash 2,b1259,b1259,b1259],.grow [b1259,.clash 2,b1259,b1259,b1259,b1259]],.grow [.grow [.clash 1,b1262,b1259,b1259,b1259],.grow [.grow [.clash 1,.clash 2,.clash 3,b1258,b1258],b1277,b1259,b1259,b1259],.clash 3,.grow [b1259,b1262,b1259,b1259,b1259],.grow [b1259,b1262,b1259,b1259,b1259,b1259]],b1264,b1264]],b1278]
theorem ok144 : Reject 3 v144 := by
  refine validate 3 [] ?_ 48 v144.1 v144.2 t144 (by decide +kernel)
  simp
end LeapsInBounds.Proofs.WeakTranslation
