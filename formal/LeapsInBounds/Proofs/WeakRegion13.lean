module
public import LeapsInBounds.Proofs.WeakRegion03
public import LeapsInBounds.Proofs.WeakRegion04
public import LeapsInBounds.Proofs.WeakRegion09
public import LeapsInBounds.Proofs.WeakRegion10
public import LeapsInBounds.Proofs.WeakRegion11
public import LeapsInBounds.Proofs.WeakRegion12
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v4 : Key := ([1,1,0,1,0,0],2)
def t4 : Trie :=
  .grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 3,.grow [.grow [.clash 4,.clash 5,.grow [.clash 2,b0,b0,b1],b2],.grow [.clash 4,.clash 5,.grow [b3,b4,b5,b6],b7],.grow [.clash 4,.clash 5,.grow [b8,b9,b1,b1],b2],b10],.grow [b11,.grow [.clash 4,.clash 5,b12,b12,b12],.grow [.clash 4,.clash 5,b12,b12,b12],.grow [.clash 4,.clash 5,b12,b12,b12],.grow [.clash 4,.clash 5,b12,b12,b12,b12]]]],.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 3,.grow [.grow [.clash 4,.clash 5,.grow [.clash 2,.clash 6,b13,b13],b14],.clash 5,.grow [.clash 4,.clash 5,.grow [b13,.clash 6,b13,b13],b15],.grow [.clash 4,.clash 5,b16,b14,b14]],.grow [.grow [.clash 4,.clash 5,b17,b17,b17],.clash 5,b18,b18,b18]]],.clash 3,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 5,.grow [b19,.clash 5,b20,b21],b22],b23],.clash 3,.grow [b24,.clash 3,.grow [b22,.clash 5,.grow [b25,.clash 5,.grow [.grow [.clash 1,b26,b27,b28],.clash 6,.grow [b29,b30,.grow [b31,b32,b33,b34],b35],b36],b21],b22],b37],.grow [.grow [.clash 1,.clash 5,.grow [.clash 2,.clash 5,b38,b39,b39],b22,b22],.clash 3,.grow [b22,.clash 5,.grow [b38,.clash 5,b38,b21,b21],b22,b22],.grow [b22,.clash 5,b40,b22,b22],.grow [b22,.clash 5,.grow [b38,.clash 5,b38,b41,b38,b38],b22,b22,b22]]]],.prior]
theorem ok4 : Reject 3 v4 := by
  refine validate 3 [v3] ?_ 48 v4.1 v4.2 t4 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok3

def v28 : Key := ([0,3,1,2,0,1,0,0],4)
def t28 : Trie :=
  .grow [.clash 1,.clash 3,.grow [.clash 2,.grow [b290,b291,.grow [.clash 4,.grow [.grow [.clash 1,b292,.clash 5,.grow [.clash 2,.clash 3,b293,b294,b293],b295],.clash 3,.grow [b295,b292,.clash 5,.grow [.grow [.clash 1,.clash 6,.clash 5,b296,b296],.clash 3,b293,.grow [b297,.clash 6,.clash 5,b296,b296],b293],b295],b298,b298],b299,b299,b299],.grow [.clash 4,.grow [.grow [.clash 1,b292,.clash 5,.grow [.clash 2,.clash 3,b293,b294,b293],b295],.clash 3,.grow [b295,b292,.clash 5,.grow [b300,.clash 3,b293,.grow [b297,.clash 6,b301,b296,b296],b293],b295],b298,b298],b299,b299,b299],.grow [.clash 4,.grow [.grow [.clash 1,b292,.clash 5,.grow [.clash 2,.clash 3,b293,b294,b293,b293],b295,b295],.clash 3,.grow [b295,b292,.clash 5,.grow [.grow [.clash 1,.clash 6,b302,b296,b296,b296],.clash 3,b293,.grow [b297,.clash 6,b301,b296,b296,b296],b293,b293],b295,b295],b298,b298,b298],b299,b299,b299,b299]],.prior,b299,b299],.prior,.grow [.clash 2,b140,.grow [.grow [.clash 4,b432,b433,b433,b433,b433],.grow [.clash 4,b432,b433,b433,b433,b433],.grow [.clash 4,b432,b433,b433,b433,b433],.grow [.clash 4,b432,b433,b433,b433,b433],.grow [.clash 4,b432,b433,b433,b433,b433],.grow [.clash 4,b432,b433,b433,b433,b433,b433]],b140,b140,b140]]
theorem ok28 : Reject 3 v28 := by
  refine validate 3 [v19,v24] ?_ 48 v28.1 v28.2 t28 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok19
  · exact ok24

def v48 : Key := ([0,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t48 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,.prior,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b667,b668],.grow [.clash 11,.clash 8,.clash 10,b669,b669,b669],.grow [.clash 11,.clash 8,.clash 10,b666,b670,b666],.grow [.clash 11,.clash 8,.clash 10,b669,b669,b669],.grow [.clash 11,.clash 8,.clash 10,b669,b669,b669],.grow [.clash 11,.clash 8,.clash 10,b669,b669,b669,b669]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b671,b671,b671],b672,b672,b672,b672,b672],.grow [.grow [.clash 11,.clash 8,.clash 10,b671,b671,b671],b672,b672,b672,b672,b672],.grow [.grow [.clash 11,.clash 8,.clash 10,b671,b671,b671,b671],b672,b672,b672,b672,b672,b672]],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b673,b668],.clash 2,b674,b674,b674,b674],.clash 10,b675,b675,b675],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b676,b668],b674,b674,b674,b674,b674],.clash 10,b675,b675,b675],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b673,b668],b674,b674,b674,b674,b674],.clash 10,b675,b675,b675],.grow [.clash 9,b677,.clash 10,b675,b675,b675],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b673,b668,b668],b674,b674,b674,b674,b674,b674],.clash 10,b675,b675,b675,b675]]]
theorem ok48 : Reject 3 v48 := by
  refine validate 3 [v44] ?_ 48 v48.1 v48.2 t48 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok44

def v78 : Key := ([3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t78 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,b612,.grow [.prior,.prior,.prior,.grow [.clash 9,.clash 4,.clash 6,b858,.grow [.grow [.clash 9,.grow [b859,b852,b859,b852,b852,b852],.clash 10,b860,.grow [b859,b852,b859,b852,b852,b852],b830],.grow [.clash 9,.grow [b859,.clash 2,b861,b852,b852,b852],.clash 10,b860,.grow [b859,.clash 2,b859,b852,b852,b852],b830],.grow [.clash 9,b836,.clash 10,b836,b836,b836],.grow [.clash 9,.grow [b859,b852,b859,b852,b852,b852],.clash 10,b862,.grow [b859,b852,b859,b852,b852,b852],b830],b840,.grow [.clash 9,.grow [b859,b852,b859,b852,b852,b852,b852],.clash 10,b860,.grow [b859,b852,b859,b852,b852,b852,b852],b830,b830]],.grow [.grow [.clash 9,b855,.clash 10,b855,b855,b855,b855],.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],b847,b816,.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846,b846]]],.grow [.clash 9,.clash 4,.clash 6,b820,b863,b863],.grow [.clash 9,.clash 4,.clash 6,b820,.prior,b866,.grow [.grow [.clash 9,b867,.clash 10,b867,b867,b867,b867,b867],.grow [.clash 9,b867,.clash 10,b868,b868,b868,b868,b868],.grow [.clash 9,b867,.clash 10,b868,b868,b868,b868,b868],.grow [.clash 9,b867,.clash 10,b868,b868,b868,b868,b868],b847,.grow [.clash 9,b867,.clash 10,b868,b868,b868,b868,b868],b869,.grow [.clash 9,b867,.clash 10,b868,b868,b868,b868,b868,b868]]]]],b600,b596,b596,b596],.clash 6,b600,b600]
theorem ok78 : Reject 3 v78 := by
  refine validate 3 [v74,v75,v76,v73] ?_ 48 v78.1 v78.2 t78 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ok74
  · exact ok75
  · exact ok76
  · exact ok73

def v98 : Key := ([2,3,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t98 : Trie :=
  .grow [.grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,b879,.grow [.prior,.prior,.grow [.clash 9,.clash 4,.clash 6,b930,b930,b930],.grow [.clash 9,.clash 4,.clash 6,b931,.prior,.grow [.prior,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b941,b849,b849],.clash 2,b936,b936,b936,b936,b936],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b941,b849,b849],b937,.grow [.clash 9,.clash 8,.clash 10,b941,b941,b941,b941],b934,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [b938,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],b938,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],b938,b938,b938],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b941,b849,b849],b944,.grow [.clash 9,.clash 8,.clash 10,b941,b941,b941,b941],b934,b921,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b914,b914,b914,b914],b929,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b941,b849,b849,b849],b945,.grow [.clash 9,.clash 8,.clash 10,b941,b941,b941,b941,b941],b934,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],.clash 10,b914,b914,b914,b914,b914]]],.grow [.clash 9,.clash 4,.clash 6,b887,b946,b946],.prior]],b872,b872,b872,b872],.clash 6,b872,b872],b870,b874,b874,b874]
theorem ok98 : Reject 3 v98 := by
  refine validate 3 [v95,v96,v88,v87,v97] ?_ 48 v98.1 v98.2 t98 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ok95
  · exact ok96
  · exact ok88
  · exact ok87
  · exact ok97

def v115 : Key := ([0,2,3,1,0,2,0,1,0,1,0],4)
def t115 : Trie :=
  .grow [.clash 5,.clash 4,.grow [.grow [.clash 3,.grow [.grow [.clash 5,.clash 2,.clash 6,b1041,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 7,b1034,.grow [.grow [.clash 7,.clash 8,.clash 10,b1042,b1043,b1042],b1044,b1044,b1044,b1044,b1044],b1034,b1034,b1034],b1045,b1045,b1045,b1045,b1045],b1046,b1046],b1034,b1034,b1034,b1034,b1034]],b1032,b1032,b1032,b1032],.grow [.prior,.grow [.clash 5,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [b1044,b1044,b1112,b1044,b1044],.grow [b1044,b1044,b1112,b1044,b1044,b1044]],.clash 4,b1075,.grow [.clash 7,.clash 4,.clash 6,b1076,b1076],.grow [.clash 7,.clash 4,.clash 6,.grow [b1044,b1044,b1113,b1044,b1044,b1044],b1078,.grow [b1044,b1044,b1113,b1044,b1044,b1044,b1044]]],b1046],.clash 2,.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [b1044,b1044,b1114,b1044,b1044],.grow [b1044,b1044,b1114,b1044,b1044,b1044]],.clash 4,.grow [.clash 7,.clash 4,.clash 6,b1115,b1115],b1101,.grow [.clash 7,.clash 4,.clash 6,b1116,b1116,b1116]],b1046],.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [b1044,b1044,b1117,b1044,b1044],.grow [b1044,b1044,b1117,b1044,b1044,b1044]],.clash 4,b1075,b1105,b1105],b1046],.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [b1044,b1044,b1117,b1044,b1044,b1044],b1107,.grow [b1044,b1044,b1117,b1044,b1044,b1044,b1044]],.clash 4,b1075,b1101,.grow [.clash 7,.clash 4,.clash 6,b1116,b1116,b1116],.grow [.clash 7,.clash 4,.clash 6,b1116,b1116,b1116,b1116]],b1046,b1046]],.clash 6,b1036,b1036],b1044,b1044,b1044],b1034,b1034],b1029,.grow [.clash 3,b1029,b1029,b1029,b1029],b1029,b1029],b1037,b1037]
theorem ok115 : Reject 3 v115 := by
  refine validate 3 [v114] ?_ 48 v115.1 v115.2 t115 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok114

def v143 : Key := ([0,2,3,1,2,1,0],4)
def t143 : Trie :=
  .grow [.clash 1,.grow [.grow [.clash 1,.clash 2,b1283,.grow [.grow [.clash 1,.clash 4,.grow [.grow [.clash 1,.grow [.grow [.clash 7,.clash 2,b1284,b1284,b1284],b1284,.clash 3,.clash 5,b1284],.grow [.grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,b1285,b1286,b1287,b1288],b1289,b1289,b1290,b1289],b1291],b1291,b1291,b1291,b1291],b1292],.grow [.clash 7,.clash 2,.clash 6,b1292,b1292],.clash 3,b1293,.grow [.clash 7,.clash 2,.clash 6,b1292,b1292,b1292]],b1256,b1256,b1256],b1256,.clash 3,.clash 5,b1256],b1256,b1256],b1257,.grow [b1294,b1257,b1257,b1257,b1257],b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257],b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257]],.grow [.grow [.clash 1,.clash 2,b1295,b1257,b1257],.clash 4,.grow [.grow [.clash 1,.grow [.grow [.clash 7,.clash 2,b1296,b1296,b1296],.clash 4,.clash 3,.clash 5,b1297],b1298,b1256,b1256],.clash 2,b1299,b1257,b1257],.grow [b1257,.clash 2,b1295,b1257,b1257],.grow [b1257,.clash 2,b1295,b1257,b1257,b1257]],.grow [b1300,.clash 4,.grow [.grow [.clash 1,b1301,.clash 3,b1256,b1256],b1257,b1300,b1257,b1257],b1300,b1300],.grow [b1300,.clash 4,.grow [.grow [.clash 1,b1301,b1301,b1256,b1256],b1257,b1300,b1257,b1257],b1300,b1300],.grow [b1300,.clash 4,.grow [.grow [.clash 1,b1301,b1301,b1256,b1256,b1256],b1257,b1300,b1257,b1257,b1257],b1300,b1300,b1300]],b1283],b1302,.clash 3,.grow [b1283,.clash 2,b1283,.grow [.grow [.clash 1,.clash 4,.grow [b1303,b1257,b1303,b1257,b1257],.grow [b1257,b1257,b1303,b1257,b1257],.grow [b1257,b1257,b1303,b1257,b1257,b1257]],b1304,b1304,b1304,b1304],b1283],.prior],.grow [.grow [.clash 1,b1334,b1283,.grow [b1335,b1335,.clash 3,.grow [b1336,b1336,.grow [b1336,b1337,b1336,b1337,b1337],b1336,b1336],b1335],b1334],.grow [b1338,b1338,b1338,.grow [b1335,.clash 2,.clash 3,b1339,b1339],b1338],.clash 3,b1340,.grow [b1334,b1334,b1283,.grow [b1335,b1335,.clash 3,b1316,b1335,b1335],b1334,b1334]],b1264,b1264]
theorem ok143 : Reject 3 v143 := by
  refine validate 3 [v130] ?_ 48 v143.1 v143.2 t143 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok130
end LeapsInBounds.Proofs.WeakTranslation
