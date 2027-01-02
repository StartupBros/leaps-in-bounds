module
public import LeapsInBounds.Proofs.WeakRegion03
public import LeapsInBounds.Proofs.WeakRegion04
public import LeapsInBounds.Proofs.WeakRegion05
public import LeapsInBounds.Proofs.WeakRegion06
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v96 : Key := ([1,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t96 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b887,.grow [.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b892,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b892,b892,b892],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b892,b892,b892],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898],.clash 2,.prior,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b892,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b892,b892,b892],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],.clash 10,b903,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b892,b892,b892],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898],.grow [.clash 7,b904,.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b892,b892,b892],b893,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b892,b849,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b892,b892,b892,b892],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b892,b892,b892,b892],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],b898,b898]],.prior]
theorem ok96 : Reject 3 v96 := by
  refine validate 3 [v84,v85] ?_ 48 v96.1 v96.2 t96 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok84
  · exact ok85

def v104 : Key := ([4,1,1,0,2,0,2,3,2,0,1,0,2,0,1,0,1,0],5)
def t104 : Trie :=
  .grow [.prior,.clash 2,.grow [.clash 7,.clash 4,.clash 6,b979,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980],.clash 4,.grow [.clash 9,b980,.clash 10,b981,b980,b980],b984,.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980]],.grow [.grow [.clash 9,b980,.clash 10,.grow [b1000,b1000,b1001,b1000,b1000,b1000,b1000],b980,b980,b980],.clash 4,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],b984,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],b990,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989]]],.grow [.clash 7,.clash 4,.clash 6,b994,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980],.clash 4,.grow [.clash 9,b982,.clash 10,b981,b983,b983],.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980]],.grow [.grow [.clash 9,b980,.clash 10,.grow [b1000,b1000,b1001,b1000,b1000,b1000,b1000],b980,b980,b980],.clash 4,.grow [.clash 9,b982,.clash 10,b989,b989,b989,b989],.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],b990,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989]]],b1003,.grow [.clash 7,.clash 4,.clash 6,b979,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980],.clash 4,.grow [.clash 9,b982,.clash 10,b981,b983,b983,b983],b984,.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980,b980]],b997,.grow [.grow [.clash 9,b980,.clash 10,.grow [b1000,b1000,b1001,b1000,b1000,b1000,b1000,b1000],b980,b980,b980,b980],.clash 4,.grow [.clash 9,b982,.clash 10,b989,b989,b989,b989,b989],b984,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989],.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989],b999,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989,b989]]]]
theorem ok104 : Reject 3 v104 := by
  refine validate 3 [v103] ?_ 48 v104.1 v104.2 t104 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok103

def v112 : Key := ([0,1,0,2,0,2,0,2,3,1,0,2,0,1,0,1,0],4)
def t112 : Trie :=
  .grow [.clash 7,.clash 2,.clash 6,.grow [.prior,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1066,b1067],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b1068,b1069],b1070,b1070],b1054],.clash 2,.grow [.clash 7,b1057,.clash 10,b1057,b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1066,b1067],.clash 4,b1056,b1070,b1070],b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1066,b1067,b1067],.clash 4,b1056,b1070,b1070,b1070],b1054,b1054]],.grow [.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1058,b1067,b1067],.clash 4,b1071,b1072,b1072,b1072],.clash 10,.grow [b1073,.clash 4,b1071,b1072,b1072,b1072],.grow [b1073,.clash 4,b1071,b1072,b1072,b1072],.grow [b1073,.clash 4,b1071,b1072,b1072,b1072,b1072]],.clash 2,b1074,b1074,b1074,b1074]],b1075,.grow [.clash 7,.clash 4,.clash 6,b1076,b1076],.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1066,b1067,b1067],b1070,.grow [.clash 11,.clash 8,.clash 10,b1068,b1069,b1069],b1070,b1070,b1070],b1054,b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1066,b1067,b1067],.clash 2,b1056,b1070,b1070,b1070],b1054,b1054],.grow [.clash 7,b1057,.clash 10,b1057,b1054,b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1066,b1067,b1067],b1070,b1056,b1070,b1070,b1070],b1054,b1054],.grow [.clash 7,b1047,.clash 10,.grow [b1077,b1070,b1056,b1070,b1070,b1070],b1054,b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1066,b1067,b1067,b1067],b1070,b1056,b1070,b1070,b1070,b1070],b1054,b1054,b1054]],b1078,.grow [.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1079,b1067,b1067,b1067],b1080,b1081,b1080,b1080,b1080,b1080],.clash 10,.grow [b1082,b1080,b1081,b1080,b1080,b1080,b1080],b1083,.grow [b1082,b1080,b1081,b1080,b1080,b1080,b1080],.grow [b1082,b1080,b1081,b1080,b1080,b1080,b1080,b1080]],b1074,b1074,b1074,b1074,b1074,b1074]]],b1046]
theorem ok112 : Reject 3 v112 := by
  refine validate 3 [v108] ?_ 48 v112.1 v112.2 t112 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok108

def v121 : Key := ([4,3,2,1,0,1,0],5)
def t121 : Trie :=
  .grow [b1214,.grow [.prior,b1239,.grow [b1184,.clash 2,.grow [.grow [.clash 1,.clash 4,b1212,.grow [b1240,b1193,.grow [.clash 3,b1223,.clash 5,b1223,b1209,b1209],b1240,b1240,b1240],b1212,b1212],b1241,b1200,b1200,b1200,b1200],b1184,b1184,b1184],.grow [b1184,.clash 2,.grow [.grow [.clash 1,.clash 4,b1212,b1213,b1212,b1212],b1242,b1243,.grow [b1212,.clash 4,b1212,b1213,b1212,b1212],.grow [b1212,.clash 4,b1212,b1213,b1212,b1212],.grow [b1212,.clash 4,b1212,b1213,b1212,b1212,b1212]],b1184,b1184,b1184],.grow [b1184,.clash 2,.grow [b1244,b1245,b1243,b1244,.grow [b1212,.clash 4,b1212,.grow [.grow [.clash 1,b1223,b1209,b1223,b1209,b1209],.grow [b1209,b1223,b1209,b1223,b1209,b1209],b1225,b1234,.grow [b1209,b1223,b1209,b1223,b1209,b1209],.grow [b1209,b1223,b1209,b1223,b1209,b1209,b1209]],b1212,b1212],b1244],b1184,b1184,b1184],.prior],b1214,.grow [.grow [.clash 1,b1184,b1215,b1184,b1184,b1184],.grow [b1250,b1250,b1215,b1250,b1250,b1250],b1193,.grow [b1184,b1184,b1215,b1184,b1184,b1184],.grow [b1184,b1184,b1215,b1184,b1184,b1184],.grow [b1184,b1184,b1215,b1184,b1184,b1184,b1184]],b1214,b1214]
theorem ok121 : Reject 3 v121 := by
  refine validate 3 [v119,v120] ?_ 48 v121.1 v121.2 t121 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok119
  · exact ok120

def v128 : Key := ([2,5,3,4,1,0,2,3,1,2,1,0],6)
def t128 : Trie :=
  .grow [.grow [.clash 1,.grow [.prior,.prior,.clash 3,.clash 5,.prior,.grow [.grow [.clash 1,b1328,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1293,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305]],.clash 2,.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1322,b1293,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305]],.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1328,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1323,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305]],b1321,b1329,.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1328,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1293,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1325,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305]]],.prior],.grow [.grow [.clash 1,.grow [.grow [.clash 1,.clash 2,.clash 6,b1310,b1305,b1305,b1305],.grow [b1305,.clash 2,.clash 6,b1310,b1305,b1305,b1305],.clash 3,b1293,.grow [b1305,.clash 2,.clash 6,b1310,b1305,b1305,b1305],.grow [b1305,.clash 2,.clash 6,b1310,b1305,b1305,b1305],.grow [b1305,.clash 2,.clash 6,b1310,b1305,b1305,b1305,b1305]],b1256,b1256,b1256,b1256,b1256],b1256,.clash 3,.clash 5,b1256,b1256,b1256],b1256,b1256,b1256,b1256],b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257,b1257]
theorem ok128 : Reject 3 v128 := by
  refine validate 3 [v124,v125,v126,v127] ?_ 48 v128.1 v128.2 t128 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ok124
  · exact ok125
  · exact ok126
  · exact ok127

def v139 : Key := ([6,3,5,1,4,2,3,1,2,1,0],7)
def t139 : Trie :=
  .grow [.grow [.clash 1,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294]],.clash 4,.prior,.grow [.grow [.clash 1,b1294,b1357,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294,b1294],b1366,b1360,.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1367,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1360,b1390,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294]],b1395,.prior]
theorem ok139 : Reject 3 v139 := by
  refine validate 3 [v134,v135] ?_ 48 v139.1 v139.2 t139 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok134
  · exact ok135

def v140 : Key := ([0,1,4,2,3,1,2,1,0],5)
def t140 : Trie :=
  .grow [.clash 1,.clash 2,b1283,.grow [.prior,.grow [.grow [.clash 1,.clash 2,b1295,b1295,b1295,b1295],.clash 4,.grow [.grow [.clash 1,b1362,b1363,b1294,b1294,b1294],.clash 2,b1364,b1364,b1364,b1364],.grow [.grow [.clash 1,b1294,b1363,b1294,b1294,b1294],.clash 2,b1295,b1295,b1295,b1295],.grow [b1297,.clash 2,b1295,b1295,b1295,b1295],.grow [b1297,.clash 2,b1295,b1295,b1295,b1295,b1295]],.prior,.grow [b1369,.clash 4,.grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1370,b1353,b1294,b1294,b1294],b1371,.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294]],b1369,b1369,b1369],.grow [.grow [.clash 1,.grow [b1294,b1294,b1353,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294],b1372,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294]],.clash 4,.grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1373,b1353,b1294,b1294,b1294],b1371,.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1357,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294],b1366,b1372,.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294]],b1374,.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1372,b1368,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]]],.prior],b1283,b1283]
theorem ok140 : Reject 3 v140 := by
  refine validate 3 [v131,v132,v133] ?_ 48 v140.1 v140.2 t140 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok131
  · exact ok132
  · exact ok133
end LeapsInBounds.Proofs.WeakTranslation
