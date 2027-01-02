module
public import LeapsInBounds.Proofs.WeakData
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v63 : Key := ([6,4,5,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],7)
def t63 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773],b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773,b773]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773],b788,b788,b788,b788,b788,b788,b788],b771,b771,b771]
theorem ok63 : Reject 3 v63 := by
  refine validate 3 [] ?_ 48 v63.1 v63.2 t63 (by decide +kernel)
  simp

def v65 : Key := ([1,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t65 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b764,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b783,.grow [.grow [.clash 11,.clash 4,.clash 12,b784,b784,b784],b785,b785,b785,b785,b785],b783],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786],b769,.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b783,.grow [.grow [.clash 11,b784,.clash 12,b784,b784,b784],b785,b785,b785,b785,b785],b783],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786]],b771],.clash 2,.grow [.clash 9,b787,.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b783,b774,b783],.clash 4,b788,b788,b788,b788],b771],.grow [.clash 9,b787,.clash 10,b775,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.clash 4,b788,b788,b788,b788],b771],.grow [.clash 9,b787,.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.clash 4,b788,b788,b788,b788],b771],.grow [.clash 9,b787,.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.clash 4,b788,b788,b788,b788,b788],b771,b771]],.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b777,b778,b777,b777],.clash 4,b789,b789,b789,b789,b789],.clash 10,b790,b790,b790,b790],.clash 2,b791,b791,b791,b791,b791]]
theorem ok65 : Reject 3 v65 := by
  refine validate 3 [] ?_ 48 v65.1 v65.2 t65 (by decide +kernel)
  simp

def v70 : Key := ([0,4,0,4,0,1,3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t70 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,.clash 4,.clash 12,b822,b822,b822],b823,b823,b823,b823,b823],b821],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b825,.grow [.grow [.clash 9,.clash 4,.clash 12,b822,b822,b822],b826,b826,b826,b826,b826],b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824]],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,b822,.clash 12,b822,b822,b822],b828,b828,b828,b828,b828],b821],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b825,.grow [.grow [.clash 9,b822,.clash 12,b822,b822,b822],b829,b829,b829,b829,b829],b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824]],b830]
theorem ok70 : Reject 3 v70 := by
  refine validate 3 [] ?_ 48 v70.1 v70.2 t70 (by decide +kernel)
  simp

def v71 : Key := ([5,4,0,4,0,1,3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t71 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,.clash 4,.clash 12,b831,b831,b831,b831],b837,b823,b837,b837,b837,b837],b821,b821],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b825,b833,b825,b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824,b824]],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,b834,.clash 12,b834,b834,b834,b834],b837,b828,b837,b837,b837,b837],b821,b821],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b825,b835,b825,b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824,b824]],b830,b830]
theorem ok71 : Reject 3 v71 := by
  refine validate 3 [] ?_ 48 v71.1 v71.2 t71 (by decide +kernel)
  simp

def v73 : Key := ([4,5,4,0,1,3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t73 : Trie :=
  .grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b850,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b851,b850,b851,b851],b852,b852,b852,b852],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b851,b850,b851,b851],b852,b852,b852,b852],b830,b830],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b850,b849,b849],.clash 2,b864,b852,b852,b852,b852],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849,b849],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850,b850],b852,b852,b852,b852],b830,b830],.grow [.clash 9,b836,.clash 10,b836,b836,b836,b836],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b851,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b851,b851,b851,b851],b852,b852,b852,b852],.clash 10,b838,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b851,b851,b851,b851],b852,b852,b852,b852],b830,b830],b840,.grow [.clash 9,.grow [b865,b852,b865,b852,b852,b852,b852],.clash 10,b827,.grow [b865,b852,b865,b852,b852,b852,b852],b830,b830],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b851,b849,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b851,b851,b851,b851,b851],b852,b852,b852,b852,b852],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b851,b851,b851,b851,b851],b852,b852,b852,b852,b852],b830,b830,b830]]
theorem ok73 : Reject 3 v73 := by
  refine validate 3 [] ?_ 48 v73.1 v73.2 t73 (by decide +kernel)
  simp

def v75 : Key := ([1,4,0,1,3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t75 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b820,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b850,b849],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b851,b850,b851],b852,b852,b852],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b851,b850,b851],b852,b852,b852],b830],.clash 2,.grow [.clash 9,b836,.clash 10,b836,b836,b836],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b851,b849],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b851,b851,b851],b852,b852,b852],.clash 10,b838,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b851,b851,b851],b852,b852,b852],b830],b840,.grow [.clash 9,.grow [b854,.clash 4,b854,b852,b852,b852,b852],.clash 10,b827,.grow [b854,.clash 4,b854,b852,b852,b852,b852],b830,b830]],.grow [.grow [.clash 9,b855,.clash 10,b855,b855,b855,b855],.clash 2,.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],b847,b816,.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846,b846]]]
theorem ok75 : Reject 3 v75 := by
  refine validate 3 [] ?_ 48 v75.1 v75.2 t75 (by decide +kernel)
  simp

def v76 : Key := ([2,4,0,1,3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t76 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b820,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b850,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850],b852,b852,b852],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850],b852,b852,b852],b830],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b850,b849],.clash 2,b856,b852,b852,b852],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850],b852,b852,b852],b830],.grow [.clash 9,b857,.clash 10,b857,b857,b857],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b850,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850],b852,b852,b852],.clash 10,b838,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850],b852,b852,b852],b830],b840,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b850,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850,b850],b852,b852,b852,b852],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b849,b853,b849,b849],b852,.grow [.clash 11,.clash 8,.clash 10,b850,b850,b850,b850],b852,b852,b852,b852],b830,b830]],.grow [.grow [.clash 9,b855,.clash 10,b855,b855,b855,b855],.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846],b847,b816,.grow [.clash 9,b855,.clash 10,b846,b846,b846,b846,b846]]]
theorem ok76 : Reject 3 v76 := by
  refine validate 3 [] ?_ 48 v76.1 v76.2 t76 (by decide +kernel)
  simp

def v77 : Key := ([1,2,0,2,0,2,0,1,0,2,0,1,0,1,0],3)
def t77 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,b808,.clash 10,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808,b808]],.grow [.grow [.clash 9,b808,.clash 10,b808,b808,b808],.grow [.clash 9,b808,.clash 10,b675,b675,b675],.grow [.clash 9,b808,.clash 10,b675,b675,b675],b809,.grow [.clash 9,b808,.clash 10,b675,b675,b675],.grow [.clash 9,b808,.clash 10,b675,b675,b675,b675]]],.clash 4,.grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,b808,.clash 10,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808],b810,.grow [.clash 9,b808,.clash 10,b808,b808,b808]],.grow [.grow [.clash 9,b811,.clash 10,b811,b811,b811],.grow [.clash 9,b811,.clash 10,b675,b675,b675],.grow [.clash 9,b811,.clash 10,b675,b675,b675],b809,b812,.grow [.clash 9,b811,.clash 10,b675,b675,b675,b675]]],.grow [.clash 9,.clash 4,.clash 6,b813,b813],.grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,b808,.clash 10,b808,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808,b808],b810,.grow [.clash 9,b808,.clash 10,b808,b808,b808],.grow [.clash 9,b808,.clash 10,b808,b808,b808,b808]],b814,.grow [.grow [.clash 9,b815,.clash 10,b815,b815,b815,b815],.grow [.clash 9,b815,.clash 10,b724,b724,b724,b724],.grow [.clash 9,b815,.clash 10,b724,b724,b724,b724],b809,.grow [.clash 9,b815,.clash 10,b724,b724,b724,b724],b816,.grow [.clash 9,b815,.clash 10,b724,b724,b724,b724,b724]]]]],.clash 2,b596,b596],.clash 6,b817]
theorem ok77 : Reject 3 v77 := by
  refine validate 3 [] ?_ 48 v77.1 v77.2 t77 (by decide +kernel)
  simp

def v80 : Key := ([0,4,0,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t80 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b888,.grow [.grow [.clash 11,.clash 4,.clash 12,b889,b889,b889],b890,b890,b890,b890,b890],b888],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b892,.grow [.grow [.clash 11,.clash 4,.clash 12,b889,b889,b889],b890,b890,b890,b890,b890],b892],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891,b891]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b888,.grow [.grow [.clash 11,b889,.clash 12,b889,b889,b889],b896,b896,b896,b896,b896],b888],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b892,.grow [.grow [.clash 11,b889,.clash 12,b889,b889,b889],b896,b896,b896,b896,b896],b892],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891,b891]],b898]
theorem ok80 : Reject 3 v80 := by
  refine validate 3 [] ?_ 48 v80.1 v80.2 t80 (by decide +kernel)
  simp

def v81 : Key := ([5,4,0,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t81 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b899,b900,b899,b899],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899],.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899,b899]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b899,b900,b899,b899],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899],.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899,b899]],b898,b898]
theorem ok81 : Reject 3 v81 := by
  refine validate 3 [] ?_ 48 v81.1 v81.2 t81 (by decide +kernel)
  simp

def v82 : Key := ([0,5,0,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t82 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b906,b906,b906,b906],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b906,b906,b906,b906],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b909,b909,b910,b909],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b909,b909,b909,b909],b893,.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907]],.grow [.grow [.clash 9,.clash 8,.clash 10,b909,b909,b910,b909],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b909,b909,b909,b909],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907]],.grow [.grow [.clash 9,.clash 8,.clash 10,b909,b909,b910,b909,b909],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b909,b909,b909,b909,b909],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907,b907]]]
theorem ok82 : Reject 3 v82 := by
  refine validate 3 [] ?_ 48 v82.1 v82.2 t82 (by decide +kernel)
  simp

def v84 : Key := ([2,4,1,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t84 : Trie :=
  .grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,.grow [.grow [.clash 11,.clash 4,.clash 12,b924,b924,b924],b890,b890,b890,b890,b890],b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b925,.grow [b926,b890,b890,b890,b890,b890],b925],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b925,.grow [b926,b890,b890,b890,b890,b890],b925],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898]
theorem ok84 : Reject 3 v84 := by
  refine validate 3 [] ?_ 48 v84.1 v84.2 t84 (by decide +kernel)
  simp

def v85 : Key := ([5,1,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t85 : Trie :=
  .grow [.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b916,b849,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b916,b916,b916,b916],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b916,b916,b916,b916],b893,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b916,b916,b916,b916],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849,b849],.clash 4,.grow [.clash 9,.clash 8,.clash 10,b916,b916,b916,b916,b916],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]]],.clash 2,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b927,b849,b849],.clash 4,b928,b928,b928,b928,b928],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b916,b849,b849],.clash 4,b928,b928,b928,b928,b928],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b916,b849,b849],.clash 4,b928,b928,b928,b928,b928],.clash 10,b914,b914,b914,b914],b929,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b916,b849,b849,b849],.clash 4,b928,b928,b928,b928,b928,b928],.clash 10,b914,b914,b914,b914,b914]]
theorem ok85 : Reject 3 v85 := by
  refine validate 3 [] ?_ 48 v85.1 v85.2 t85 (by decide +kernel)
  simp
end LeapsInBounds.Proofs.WeakTranslation
