module
public import LeapsInBounds.Proofs.WeakRegion04
public import LeapsInBounds.Proofs.WeakRegion05
public import LeapsInBounds.Proofs.WeakRegion06
public import LeapsInBounds.Proofs.WeakRegion10
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v105 : Key := ([2,0,2,3,2,0,1,0,2,0,1,0,1,0],4)
def t105 : Trie :=
  .grow [.grow [.clash 7,.grow [.grow [.clash 5,.clash 2,.clash 6,b973,.grow [.prior,.grow [.clash 7,.clash 4,.clash 6,b979,.grow [.grow [.clash 9,b988,.clash 10,b981,b988,b988],.clash 2,.grow [.clash 9,b988,.clash 10,b981,b988,b988],b984,.grow [.clash 9,b988,.clash 10,b981,b988,b988],.grow [.clash 9,b988,.clash 10,b981,b988,b988,b988]],.grow [.grow [.clash 9,b988,.clash 10,.grow [.grow [.clash 9,.clash 8,.clash 10,b985,b985,b985,b985],.clash 4,b789,b789,b789,b789,b789],b988,b988,b988],.clash 2,.grow [.clash 9,b988,.clash 10,b989,b989,b989,b989],b984,.grow [.clash 9,b988,.clash 10,b989,b989,b989,b989],b990,.grow [.clash 9,b988,.clash 10,b989,b989,b989,b989,b989]]],.prior,.grow [.clash 7,.clash 4,.clash 6,b994,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b982,.clash 10,b981,b983,b983],b995,.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980]],.grow [.grow [.clash 9,b980,.clash 10,.grow [.grow [.clash 9,.clash 8,.clash 10,b985,b985,b985,b985],b789,b789,b789,b789,b789,b789],b980,b980,b980],.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],.grow [.clash 9,b982,.clash 10,b989,b989,b989,b989],b995,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],b990,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989]]],.grow [.clash 7,.clash 4,.clash 6,b979,b996,b996],.prior]],.grow [.clash 5,.clash 2,.clash 6,b973,.prior],b1000,b1000,b1000],.clash 6,b968,b968],b965,b968,b965,b965]
theorem ok105 : Reject 3 v105 := by
  refine validate 3 [v100,v101,v102,v104] ?_ 48 v105.1 v105.2 t105 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ok100
  · exact ok101
  · exact ok102
  · exact ok104

def v114 : Key := ([0,2,0,2,0,2,3,1,0,2,0,1,0,1,0],4)
def t114 : Trie :=
  .grow [.clash 5,.grow [.prior,.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [b1084,.clash 8,b1085,b1084,b1084],b1086],.grow [.clash 11,.clash 8,.clash 10,b1087,b1086],b1088,.grow [.clash 11,.clash 8,.clash 10,b1087,b1086],.grow [.clash 11,.clash 8,.clash 10,b1087,b1086,b1086]],b1054],.clash 4,.grow [.clash 7,b1057,.clash 10,b1057,b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1089,b1086],b1090,b1090,b1090,b1090],b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1089,b1086,b1086],b1090,b1090,b1090,b1090,b1090],b1054,b1054]],.prior],.clash 2,b1096,b1096,b1096],b1046],.grow [.clash 7,.clash 2,.clash 6,.grow [.prior,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1099,.clash 10,b1099,b1099],.clash 2,.grow [.clash 7,b1099,.clash 10,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099]],.grow [.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.clash 2,b749,b749,b749,b749]],b1100,b1101,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099,b1099]],b1078,.grow [.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099,b1099],b749,b749,b749,b749,b749,b749]]],b1046],.prior,.grow [.clash 7,.clash 2,.clash 6,.grow [.prior,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.clash 2,.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099],.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099,b1099]],b1107,.grow [.grow [.clash 7,b1099,.clash 10,b1099,b1099,b1099,b1099],.clash 2,b749,b749,b749,b749,b749]],b1096,b1096,b1096,b1096],b1046,b1046]],.clash 6,b1036,b1036]
theorem ok114 : Reject 3 v114 := by
  refine validate 3 [v112,v109,v110,v113,v111] ?_ 48 v114.1 v114.2 t114 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ok112
  · exact ok109
  · exact ok110
  · exact ok113
  · exact ok111

def v130 : Key := ([4,1,0,2,3,1,2,1,0],5)
def t130 : Trie :=
  .grow [b1283,.clash 2,b1283,.grow [.prior,.grow [.grow [.clash 1,.clash 2,b1311,b1257,b1257,b1257],.clash 4,.grow [b1312,.clash 2,b1312,b1257,b1257,b1257],.grow [b1257,.clash 2,b1311,b1257,b1257,b1257],.grow [b1257,.clash 2,b1311,b1257,b1257,b1257],.grow [b1257,.clash 2,b1311,b1257,b1257,b1257,b1257]],.grow [.grow [.clash 1,b1257,.grow [b1294,b1257,.clash 3,b1257,b1257,b1257],b1257,b1257,b1257],.clash 4,.grow [.grow [.clash 1,.grow [.grow [.clash 1,.clash 2,b1313,b1314,b1314,b1314],.grow [b1314,.clash 2,b1313,b1314,b1314,b1314],.clash 3,.clash 5,.grow [b1314,.clash 2,b1313,b1314,b1314,b1314],.grow [b1314,.clash 2,b1313,b1314,b1314,b1314,b1314]],.clash 3,b1256,b1256,b1256],b1257,b1315,b1257,b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,.clash 3,b1257,b1257,b1257],b1257,b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,.clash 3,b1257,b1257,b1257],b1257,b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,.clash 3,b1257,b1257,b1257,b1257],b1257,b1257,b1257,b1257]],b1316,.grow [.grow [.clash 1,b1257,b1317,b1257,b1257,b1257],.clash 4,.grow [b1317,b1257,b1317,b1257,b1257,b1257],.grow [b1257,b1257,b1317,b1257,b1257,b1257],.grow [b1257,b1257,b1318,b1257,b1257,b1257],.grow [b1257,b1257,b1317,b1257,b1257,b1257,b1257]],.grow [.grow [.clash 1,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257,b1257],.clash 4,.prior,.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257,b1257],b1333,.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257,b1257,b1257]]],b1283,b1283]
theorem ok130 : Reject 3 v130 := by
  refine validate 3 [v129,v128] ?_ 48 v130.1 v130.2 t130 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok129
  · exact ok128

def v142 : Key := ([1,4,2,3,1,2,1,0],5)
def t142 : Trie :=
  .grow [.prior,b1377,.clash 3,.grow [b1283,.clash 2,b1283,.grow [.grow [.clash 1,.clash 4,.grow [b1303,b1340,b1303,.grow [b1294,b1353,b1353,.clash 5,b1294,b1294],b1303,b1303],.grow [b1303,b1340,b1303,.grow [b1294,b1294,b1378,.clash 5,b1294,b1294],b1303,b1303],.grow [b1303,b1340,b1303,.grow [b1294,b1294,b1353,.clash 5,b1294,b1294],b1303,b1303],.grow [b1303,b1340,b1303,.grow [b1294,b1294,b1353,.clash 5,b1294,b1294,b1294],b1303,b1303,b1303]],b1304,b1304,b1304,b1304,b1304],b1283,b1283],.prior,.grow [b1283,.clash 2,b1283,.grow [.prior,.grow [.grow [.clash 1,.clash 2,b1385,b1385,b1385,b1386,b1385],.clash 4,.grow [b1387,.clash 2,b1387,b1387,b1387,.grow [b1294,b1388,b1389,b1294,b1294,b1294,b1294],b1387],.grow [b1385,.clash 2,b1385,b1385,b1385,.grow [b1294,b1294,b1389,b1294,b1294,b1294,b1294],b1385],.grow [b1385,.clash 2,b1385,b1385,b1385,b1386,b1385],.grow [b1385,.clash 2,b1385,b1385,b1385,b1386,b1385],.grow [b1385,.clash 2,b1385,b1385,b1385,b1386,b1385,b1385]],.prior,b1316,.prior,.grow [.grow [.clash 1,b1391,b1392,b1392,b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1392],.clash 4,.grow [b1392,b1391,b1371,b1392,b1392,.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],b1392],.grow [b1392,b1391,b1392,b1366,b1360,.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294],b1392],.grow [b1392,b1391,b1392,b1392,b1367,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1392],.grow [b1392,b1393,b1393,b1393,b1360,b1394,b1393],.grow [b1392,b1391,b1392,b1392,b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1392,b1392]],.prior],b1283,b1283,b1283]]
theorem ok142 : Reject 3 v142 := by
  refine validate 3 [v140,v141,v136,v137,v138,v139] ?_ 48 v142.1 v142.2 t142 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok140
  · exact ok141
  · exact ok136
  · exact ok137
  · exact ok138
  · exact ok139
end LeapsInBounds.Proofs.WeakTranslation
