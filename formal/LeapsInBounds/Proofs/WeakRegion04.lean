module
public import LeapsInBounds.Proofs.WeakData
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v86 : Key := ([5,4,3,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t86 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849,b849],b940,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b934,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b935,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b934,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],b898,b898]
theorem ok86 : Reject 3 v86 := by
  refine validate 3 [] ?_ 48 v86.1 v86.2 t86 (by decide +kernel)
  simp

def v87 : Key := ([0,5,3,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t87 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b941,b849,b849],b942,.grow [.clash 9,.clash 8,.clash 10,b941,b941,b941,b941],b934,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b935,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b943,b943,b943,b943],b934,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b943,b943,b943,b943],b934,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b943,b943,b943,b943,b943],b934,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]]]
theorem ok87 : Reject 3 v87 := by
  refine validate 3 [] ?_ 48 v87.1 v87.2 t87 (by decide +kernel)
  simp

def v89 : Key := ([0,4,5,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t89 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849,b849],b947,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],b898,b898]
theorem ok89 : Reject 3 v89 := by
  refine validate 3 [] ?_ 48 v89.1 v89.2 t89 (by decide +kernel)
  simp

def v90 : Key := ([2,4,5,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t90 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849,b849],b949,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],b898,b898]
theorem ok90 : Reject 3 v90 := by
  refine validate 3 [] ?_ 48 v90.1 v90.2 t90 (by decide +kernel)
  simp

def v91 : Key := ([6,4,5,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],7)
def t91 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849,b849,b849],b953,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932,b932],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932,b932],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],b898,b898,b898]
theorem ok91 : Reject 3 v91 := by
  refine validate 3 [] ?_ 48 v91.1 v91.2 t91 (by decide +kernel)
  simp

def v92 : Key := ([0,6,5,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],7)
def t92 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b955,b849,b849,b849],b956,.grow [.clash 9,.clash 8,.clash 10,b955,b955,b955,b955,b955],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b957,b957,b957,b957,b957],b893,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],b958,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b957,b957,b957,b957,b957],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b957,b957,b957,b957,b957,b957],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849,b849]]]
theorem ok92 : Reject 3 v92 := by
  refine validate 3 [] ?_ 48 v92.1 v92.2 t92 (by decide +kernel)
  simp

def v93 : Key := ([7,6,5,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],8)
def t93 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b955,b849,b849,b849,b849],b962,.grow [.clash 9,.clash 8,.clash 10,b955,b955,b955,b955,b955,b955],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849,b849]],.clash 10,b959,b959,b959,b959,b959,b959]
theorem ok93 : Reject 3 v93 := by
  refine validate 3 [] ?_ 48 v93.1 v93.2 t93 (by decide +kernel)
  simp

def v100 : Key := ([0,4,0,1,0,2,0,2,3,2,0,1,0,2,0,1,0,1,0],5)
def t100 : Trie :=
  .grow [.clash 7,.clash 4,.clash 6,b979,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b982,.clash 10,b981,b983,b983],b984,.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980]],.grow [.grow [.clash 9,b980,.clash 10,.grow [.grow [.clash 9,.clash 8,.clash 10,b985,b985,b985,b985],b986,b986,b986,b986,b986,b986],b980,b980,b980],.grow [.clash 9,b980,.clash 10,b987,b987,b987,b987],.grow [.clash 9,b982,.clash 10,b987,b987,b987,b987],b984,.grow [.clash 9,b980,.clash 10,b987,b987,b987,b987],.grow [.clash 9,b980,.clash 10,b987,b987,b987,b987],.grow [.clash 9,b980,.clash 10,b987,b987,b987,b987,b987]]]
theorem ok100 : Reject 3 v100 := by
  refine validate 3 [] ?_ 48 v100.1 v100.2 t100 (by decide +kernel)
  simp

def v101 : Key := ([2,4,0,1,0,2,0,2,3,2,0,1,0,2,0,1,0,1,0],5)
def t101 : Trie :=
  .grow [.clash 7,.clash 4,.clash 6,b979,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b991,.clash 10,b981,b992,b992],b984,.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980]],.grow [.grow [.clash 9,b980,.clash 10,.grow [.grow [.clash 9,.clash 8,.clash 10,b985,b985,b985,b985],b993,b993,b993,b993,b993,b993],b980,b980,b980],.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],.grow [.clash 9,b991,.clash 10,b989,b989,b989,b989],b984,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989],b990,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989]]]
theorem ok101 : Reject 3 v101 := by
  refine validate 3 [] ?_ 48 v101.1 v101.2 t101 (by decide +kernel)
  simp

def v102 : Key := ([5,4,0,1,0,2,0,2,3,2,0,1,0,2,0,1,0,1,0],6)
def t102 : Trie :=
  .grow [.clash 7,.clash 4,.clash 6,b979,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980],.grow [.clash 9,b982,.clash 10,b981,b983,b983,b983],b984,.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980,b980]],b997,.grow [.grow [.clash 9,b980,.clash 10,.grow [.grow [.clash 9,.clash 8,.clash 10,b998,b998,b998,b998,b998],b805,b805,b805,b805,b805,b805,b805],b980,b980,b980,b980],.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989],.grow [.clash 9,b982,.clash 10,b989,b989,b989,b989,b989],b984,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989],.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989],b999,.grow [.clash 9,b980,.clash 10,b989,b989,b989,b989,b989,b989]]]
theorem ok102 : Reject 3 v102 := by
  refine validate 3 [] ?_ 48 v102.1 v102.2 t102 (by decide +kernel)
  simp

def v103 : Key := ([0,4,1,1,0,2,0,2,3,2,0,1,0,2,0,1,0,1,0],5)
def t103 : Trie :=
  .grow [.clash 7,.clash 4,.clash 6,b979,.grow [.grow [.clash 9,b980,.clash 10,b981,b980,b980],.clash 4,.grow [.clash 9,b982,.clash 10,b981,b983,b983],b984,.grow [.clash 9,b980,.clash 10,b981,b980,b980],.grow [.clash 9,b980,.clash 10,b981,b980,b980,b980]],.grow [.grow [.clash 9,b980,.clash 10,.grow [b1000,b1000,b1001,b1000,b1000,b1000,b1000],b980,b980,b980],.clash 4,.grow [.clash 9,b982,.clash 10,.grow [b1000,b1000,b1001,b1000,b1000,b1000,b1000],b983,b983,b983],b984,.grow [.clash 9,b980,.clash 10,.grow [b1000,b1000,b1001,b1000,b1000,b1000,b1000],b980,b980,b980],.grow [.clash 9,b980,.clash 10,b1002,b980,b980,b980],.grow [.clash 9,b980,.clash 10,.grow [b1000,b1000,b1001,b1000,b1000,b1000,b1000,b1000],b980,b980,b980,b980]]]
theorem ok103 : Reject 3 v103 := by
  refine validate 3 [] ?_ 48 v103.1 v103.2 t103 (by decide +kernel)
  simp

def v107 : Key := ([3,0,1,0,2,0,1,0,1,0],4)
def t107 : Trie :=
  .grow [.grow [.clash 5,.clash 4,.grow [.grow [.clash 5,.grow [.grow [.clash 7,.clash 2,.grow [.grow [.clash 7,.clash 4,.clash 6,b1004,b1004],b1005,b1005,b1005,b1005],.grow [.grow [.clash 7,.clash 4,.clash 6,b1004,b1004],b1005,b1005,b1005,b1005],.grow [.grow [.clash 7,.clash 4,.clash 6,b1004,b1004,b1004],b1005,b1005,b1005,b1005,b1005]],b965,b1006,b965,b965],.grow [.grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.grow [.grow [.clash 11,.clash 4,.clash 12,.grow [.grow [.clash 13,b1007,.grow [.grow [.clash 13,.clash 8,.clash 6,.clash 10,b1008],b1009,b1009,b1009,b1009],.clash 10,b1007],b1010,b1010,b1010,b1010],b1011],b1012,b1012,b1012,b1012],.grow [.grow [.clash 11,.clash 4,.clash 12,.grow [.grow [.clash 13,b1007,b1013,.clash 10,b1007],b1010,b1010,b1010,b1010],b1011],b1012,b1012,b1012,b1012],.grow [.grow [.clash 11,.clash 4,.clash 12,b1014,b1011,b1011],b1012,b1012,b1012,b1012,b1012]],b1015,b1015,b1016,b1015],.grow [.grow [.clash 11,.clash 8,.grow [.grow [.clash 11,.grow [.grow [.clash 13,.clash 2,.clash 6,.clash 10,b1017],b1017,b1017,b1017,b1017],.clash 12,b1018,b1011],b1019,b1007,b1007,b1007],.grow [.grow [.clash 11,.grow [.grow [.clash 13,.clash 2,.clash 6,.clash 10,b1020],b1021,b1021,b1021,b1021],.clash 12,.grow [.grow [.clash 13,b1020,.clash 6,.clash 10,b1020],b1021,b1021,b1021,b1021],b1011],b1022,b1007,b1007,b1007],.grow [.grow [.clash 11,.grow [.grow [.clash 13,.clash 2,.clash 6,.clash 10,b1020,b1020],b1021,b1021,b1021,b1021,b1021],.clash 12,b1014,b1011,b1011],b1022,b1007,b1007,b1007,b1007]],b1015,b1015,b1009,b1015],b1010,b1010],b1023,b1023,b1024,b1023],b1025],b1025,b1026,b1026,b1026],b1004],b1027,b1027,b1027,b1027],b1028,b1028,b1028],b965,b1006,b965,b965],b1028,b1028],b1029,.grow [.clash 5,b1029,b1029,b1029,b1029],b1029,b1029],b1030,b1030],b1030,b1030,b1030,b1030]
theorem ok107 : Reject 3 v107 := by
  refine validate 3 [] ?_ 48 v107.1 v107.2 t107 (by decide +kernel)
  simp

def v108 : Key := ([0,3,0,1,0,2,0,2,0,2,3,1,0,2,0,1,0,1,0],4)
def t108 : Trie :=
  .grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b1048,.clash 12,b1048,b1048],b1049,b1049,b1049,b1049],b1050],.grow [.clash 11,.clash 8,.clash 10,b1051,b1051],.grow [.clash 11,.clash 8,.clash 10,b1052,b1053],.grow [.clash 11,.clash 8,.clash 10,b1051,b1051],.grow [.clash 11,.clash 8,.clash 10,b1051,b1051,b1051]],b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1055,b1050],.clash 2,b1056,b1056,b1056],b1054],.grow [.clash 7,b1057,.clash 10,b1057,b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1055,b1050],b1056,b1056,b1056,b1056],b1054],.grow [.clash 7,b1047,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1055,b1050,b1050],b1056,b1056,b1056,b1056,b1056],b1054,b1054]],.grow [.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058],.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058],.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058],.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058],.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058,b1058]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058],b1061,b1061,b1061,b1061,b1061],.grow [.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058],b1061,b1061,b1061,b1061,b1061],.grow [.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058,b1058],b1061,b1061,b1061,b1061,b1061,b1061]],.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1062,b1059],.clash 2,b1063,b1063,b1063,b1063],.clash 10,b1064,b1064,b1064],.grow [.clash 7,b1057,.clash 10,b1064,b1064,b1064],.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058],b1063,b1063,b1063,b1063,b1063],.clash 10,b1064,b1064,b1064],.grow [.clash 7,b1065,.clash 10,b1064,b1064,b1064],.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1058,b1058,b1058,b1058],b1063,b1063,b1063,b1063,b1063,b1063],.clash 10,b1064,b1064,b1064,b1064]]]
theorem ok108 : Reject 3 v108 := by
  refine validate 3 [] ?_ 48 v108.1 v108.2 t108 (by decide +kernel)
  simp

def v109 : Key := ([4,0,3,1,1,0,2,0,2,0,2,3,1,0,2,0,1,0,1,0],5)
def t109 : Trie :=
  .grow [.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1091,b1091,b1091],.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],b1088,.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],b1092,.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059,b1059]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1093,b1060,b1093],.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],b1088,.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094],b1092,.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094,b1094]],.grow [.grow [.clash 11,.clash 8,.clash 10,b1093,b1060,b1093],.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],b1088,.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094],.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094],.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094,b1094]],.grow [.grow [.clash 11,.clash 8,.clash 10,b1093,b1060,b1093,b1093],.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059,b1059],b1088,.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094,b1094],b1092,.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094,b1094],.grow [.clash 11,.clash 8,.clash 10,b1094,b1094,b1094,b1094,b1094]]],.clash 4,.grow [.clash 7,b1057,.clash 10,b1057,b1057,b1057],.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],b1090,b1090,b1090,b1090,b1090],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],b1090,b1090,b1090,b1090,b1090],.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059],b1090,b1090,b1090,b1090,b1090],.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059,b1059],b1090,b1090,b1090,b1090,b1090,b1090]],.grow [.clash 7,b1065,.clash 10,b1065,b1065,b1065],.grow [.clash 7,.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059,b1059],b1090,b1090,b1090,b1090,b1090,b1090],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059,b1059],b1090,b1090,b1090,b1090,b1090,b1090],.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059,b1059],b1090,b1090,b1090,b1090,b1090,b1090],b1095,.grow [.grow [.clash 11,.clash 8,.clash 10,b1059,b1060,b1059,b1059,b1059],b1090,b1090,b1090,b1090,b1090,b1090,b1090]]]
theorem ok109 : Reject 3 v109 := by
  refine validate 3 [] ?_ 48 v109.1 v109.2 t109 (by decide +kernel)
  simp
end LeapsInBounds.Proofs.WeakTranslation
