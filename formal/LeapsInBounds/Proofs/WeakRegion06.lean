module
public import LeapsInBounds.Proofs.WeakData
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v126 : Key := ([4,1,0,2,5,3,4,1,0,2,3,1,2,1,0],6)
def t126 : Trie :=
  .grow [.grow [.clash 1,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1293,b1326,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305]],.clash 2,.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1322,b1293,b1326,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305]],.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1323,b1326,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305]],b1327,.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305],b1293,b1326,b1324,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305]],.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1293,b1326,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1325,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305]]]
theorem ok126 : Reject 3 v126 := by
  refine validate 3 [] ?_ 48 v126.1 v126.2 t126 (by decide +kernel)
  simp

def v127 : Key := ([6,1,0,2,5,3,4,1,0,2,3,1,2,1,0],7)
def t127 : Trie :=
  .grow [.grow [.clash 1,b1330,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1293,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305]],.clash 2,.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1322,b1293,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305]],.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1330,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1323,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305]],b1321,.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1330,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],b1293,b1307,b1324,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305]],b1331,.grow [.grow [.clash 1,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305],b1330,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305],b1293,b1307,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305],.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305],b1332,.grow [b1305,.clash 4,.clash 6,b1305,b1305,b1305,b1305,b1305,b1305,b1305]]]
theorem ok127 : Reject 3 v127 := by
  refine validate 3 [] ?_ 48 v127.1 v127.2 t127 (by decide +kernel)
  simp

def v129 : Key := ([0,3,4,1,0,2,3,1,2,1,0],5)
def t129 : Trie :=
  .grow [.clash 1,.clash 4,.grow [.grow [.clash 1,.grow [.grow [.clash 1,.clash 2,.grow [.grow [.clash 7,.clash 4,.clash 6,b1305,b1305,b1305],.grow [.clash 7,.clash 4,.clash 6,b1305,b1305,b1305],b1306,b1293,b1307,.grow [.clash 7,.clash 4,.clash 6,b1305,b1305,b1305,b1305]],b1308,b1308,b1308],b1309,.clash 3,.clash 5,.grow [b1308,.clash 2,b1308,b1308,b1308,b1308],.grow [b1308,.clash 2,b1308,b1308,b1308,b1308,b1308]],.grow [.grow [.clash 1,.grow [.grow [.clash 7,.clash 2,.clash 6,b1310,b1305,b1305],.grow [.clash 7,.clash 2,.clash 6,b1310,b1305,b1305],.clash 3,b1293,.grow [.clash 7,.clash 2,.clash 6,b1310,b1305,b1305],.grow [.clash 7,.clash 2,.clash 6,b1310,b1305,b1305,b1305]],b1256,b1256,b1256,b1256],b1256,.clash 3,.clash 5,b1256,b1256],b1256,b1256,b1256],b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257],.grow [b1257,b1257,.grow [b1294,b1257,b1257,b1257,b1257,b1257,b1257],b1257,b1257,b1257,b1257]]
theorem ok129 : Reject 3 v129 := by
  refine validate 3 [] ?_ 48 v129.1 v129.2 t129 (by decide +kernel)
  simp

def v131 : Key := ([0,3,0,1,4,2,3,1,2,1,0],5)
def t131 : Trie :=
  .grow [.clash 1,.clash 4,.grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1354,b1353,b1294,b1294,b1294],.grow [b1294,b1355,b1356,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1357,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294],.grow [b1294,b1294,b1359,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294],b1361,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]]]
theorem ok131 : Reject 3 v131 := by
  refine validate 3 [] ?_ 48 v131.1 v131.2 t131 (by decide +kernel)
  simp

def v132 : Key := ([2,3,0,1,4,2,3,1,2,1,0],5)
def t132 : Trie :=
  .grow [.grow [.clash 1,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],b1360,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294]],.clash 4,b1365,.grow [.grow [.clash 1,b1294,.clash 3,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],b1366,b1360,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,.clash 3,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294],b1367,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],b1360,b1368,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294]]]
theorem ok132 : Reject 3 v132 := by
  refine validate 3 [] ?_ 48 v132.1 v132.2 t132 (by decide +kernel)
  simp

def v133 : Key := ([5,3,0,1,4,2,3,1,2,1,0],6)
def t133 : Trie :=
  .grow [.grow [.clash 1,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]],.clash 4,.grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1375,b1353,b1294,b1294,b1294,b1294],b1371,.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],b1366,b1360,.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1367,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]],b1333,.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1376,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294]]]
theorem ok133 : Reject 3 v133 := by
  refine validate 3 [] ?_ 48 v133.1 v133.2 t133 (by decide +kernel)
  simp

def v134 : Key := ([2,6,3,5,1,4,2,3,1,2,1,0],7)
def t134 : Trie :=
  .grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294],b1371,.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294,b1294]]
theorem ok134 : Reject 3 v134 := by
  refine validate 3 [] ?_ 48 v134.1 v134.2 t134 (by decide +kernel)
  simp

def v135 : Key := ([7,6,3,5,1,4,2,3,1,2,1,0],8)
def t135 : Trie :=
  .grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294],b1396,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294,b1294]]
theorem ok135 : Reject 3 v135 := by
  refine validate 3 [] ?_ 48 v135.1 v135.2 t135 (by decide +kernel)
  simp

def v136 : Key := ([0,3,5,1,4,2,3,1,2,1,0],6)
def t136 : Trie :=
  .grow [.clash 1,.clash 4,.grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1383,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1355,b1356,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1359,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1384,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1361,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1384,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1384,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294]]]
theorem ok136 : Reject 3 v136 := by
  refine validate 3 [] ?_ 48 v136.1 v136.2 t136 (by decide +kernel)
  simp

def v137 : Key := ([2,3,5,1,4,2,3,1,2,1,0],6)
def t137 : Trie :=
  .grow [.grow [.clash 1,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294]],.clash 4,.grow [.grow [.clash 1,b1353,.clash 3,b1294,b1294,b1294,b1294],b1315,b1315,b1315,b1315,b1315,b1315],.grow [.grow [.clash 1,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],b1366,b1360,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],b1367,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294],b1360,b1390,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294],b1360,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294],b1376,.grow [b1294,b1294,.clash 3,b1294,b1294,b1294,b1294,b1294,b1294]]]
theorem ok137 : Reject 3 v137 := by
  refine validate 3 [] ?_ 48 v137.1 v137.2 t137 (by decide +kernel)
  simp

def v138 : Key := ([4,3,5,1,4,2,3,1,2,1,0],6)
def t138 : Trie :=
  .grow [.grow [.clash 1,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1372,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]],.clash 4,.grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],b1371,.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],b1366,b1372,.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294,b1294]],b1374,.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1372,b1390,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1372,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294],b1376,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294,b1294]]]
theorem ok138 : Reject 3 v138 := by
  refine validate 3 [] ?_ 48 v138.1 v138.2 t138 (by decide +kernel)
  simp

def v141 : Key := ([4,1,4,2,3,1,2,1,0],5)
def t141 : Trie :=
  .grow [b1283,.clash 2,b1283,.grow [b1379,b1380,b1379,b1316,.grow [.grow [.clash 1,.grow [b1294,b1294,b1353,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294]],.clash 4,.grow [.grow [.clash 1,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294],b1371,.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294],.grow [b1294,b1353,b1353,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1357,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294],b1366,.grow [b1294,b1294,b1357,b1294,b1294,b1294],.grow [b1294,b1294,b1357,b1294,b1294,b1294,b1294]],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294],b1381,b1381,b1381,b1382,b1381],.grow [.grow [.clash 1,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1358,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294],b1368,.grow [b1294,b1294,b1353,b1294,b1294,b1294,b1294,b1294]]],b1379],b1283,b1283]
theorem ok141 : Reject 3 v141 := by
  refine validate 3 [] ?_ 48 v141.1 v141.2 t141 (by decide +kernel)
  simp
end LeapsInBounds.Proofs.WeakTranslation
