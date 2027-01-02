module
public import LeapsInBounds.Proofs.WeakRegion01
public import LeapsInBounds.Proofs.WeakRegion02
public import LeapsInBounds.Proofs.WeakRegion03
public import LeapsInBounds.Proofs.WeakRegion04
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v50 : Key := ([2,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t50 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,.grow [.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b660,b659],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659],.clash 2,b685,b685,b685],b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b697],b698,.grow [.clash 11,.clash 8,.clash 10,b660,b699],b700,b700],.clash 10,.grow [b701,b685,b685,b685,b685],b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659],b687,b702,b687,b687],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659],b685,b685,b685,b685],b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b660,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659,b659],b685,b685,b685,b685,b685],b656,b656]],.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b668,b668],b703,b703,b703,b703,b703],.clash 10,b692,b692,b692],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b668,b668],.clash 2,b704,b704,b704,b704],.clash 10,b675,b675,b675],.grow [.clash 9,.grow [b705,b704,b704,b704,b704,b704],.clash 10,b675,b675,b675],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b668,b668],b704,b704,b704,b704,b704],.clash 10,b675,b675,b675],b693,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b666,b668,b668,b668],b704,b704,b704,b704,b704,b704],.clash 10,b675,b675,b675,b675]]]
theorem ok50 : Reject 3 v50 := by
  refine validate 3 [v45] ?_ 48 v50.1 v50.2 t50 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok45

def v53 : Key := ([0,3,1,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t53 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,.grow [.prior,.clash 4,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],b731,.grow [.clash 11,.clash 8,.clash 10,b733,b733,b733]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733,b733]],b732],.grow [.clash 9,b734,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736],.grow [.clash 11,.clash 8,.clash 10,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736]],b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],b731,.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736,b736]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736,b736]],b732,b732]],.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b737,b738,b739],.grow [.clash 11,.clash 8,.clash 10,b670,b670,b670],.grow [.clash 11,.clash 8,.clash 10,b670,b670,b670],.grow [.clash 11,.clash 8,.clash 10,b670,b670,b670],b740,.grow [.clash 11,.clash 8,.clash 10,b670,b670,b670,b670]],.clash 10,b741,b741,b741],.clash 4,.grow [.clash 9,b742,.clash 10,b742,b742,b742],.grow [.clash 9,b742,.clash 10,b742,b742,b742],.grow [.clash 9,b742,.clash 10,b742,b742,b742],.grow [.clash 9,b742,.clash 10,b742,b742,b742,b742]]]
theorem ok53 : Reject 3 v53 := by
  refine validate 3 [v51] ?_ 48 v53.1 v53.2 t53 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok51

def v60 : Key := ([4,0,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t60 : Trie :=
  .grow [.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b772,b773,b772],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],b769,.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b772,b773,b772],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772]],b771],.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b772,b773,b772],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],b769,.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772]],.clash 10,b775,.grow [.grow [.clash 11,.clash 8,.clash 10,b772,b773,b772],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772]],b771],.grow [.clash 9,b776,.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b772,b773,b772],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772]],b771],.prior]
theorem ok60 : Reject 3 v60 := by
  refine validate 3 [v57,v58,v59] ?_ 48 v60.1 v60.2 t60 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok57
  · exact ok58
  · exact ok59

def v64 : Key := ([4,5,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t64 : Trie :=
  .grow [.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.clash 2,b788,b788,b788,b788,b788],b771,b771],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b783,b774,b783,b783],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],b769,.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786,b786]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b783,b774,b783,b783],b788,b788,b788,b788,b788,b788],b771,b771],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773]],.clash 10,b775,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],b788,b788,b788,b788,b788,b788],b771,b771],.grow [.clash 9,b776,.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],b788,b788,b788,b788,b788,b788],b771,b771],.grow [.clash 9,.grow [b800,b801,b800,b800,b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],b800],.clash 10,b770,.grow [b800,b788,b788,b788,b788,b788,b788],b771,b771],.prior]
theorem ok64 : Reject 3 v64 := by
  refine validate 3 [v62,v63] ?_ 48 v64.1 v64.2 t64 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok62
  · exact ok63

def v66 : Key := ([2,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t66 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b764,.grow [.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.clash 2,b788,b788,b788,b788],b771],.grow [.clash 9,.grow [b745,b793,.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],b745,b745,b745],.clash 10,b770,.grow [b745,b788,b788,b788,b788,b788],b771],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773]],.clash 10,b775,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],b788,b788,b788,b788,b788],b771],.grow [.clash 9,b776,.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],b788,b788,b788,b788,b788],b771],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773,b773]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],b788,b788,b788,b788,b788,b788],b771,b771]],.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b777,b778,b777,b777],b794,b794,b794,b794,b794,b794],.clash 10,b790,b790,b790,b790],b791,b791,b791,b791,b791,b791]]
theorem ok66 : Reject 3 v66 := by
  refine validate 3 [v61] ?_ 48 v66.1 v66.2 t66 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok61

def v72 : Key := ([4,0,4,0,1,3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t72 : Trie :=
  .grow [.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,.clash 4,.clash 12,b831,b831,b831],.clash 4,b823,b832,b832,b832],b821],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b825,b833,b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824]],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,b834,.clash 12,b834,b834,b834],.clash 4,b828,b832,b832,b832],b821],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b825,b835,b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824]],b830],.grow [.clash 9,b836,.clash 10,b836,b836,b836],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,.clash 4,.clash 12,b831,b831,b831],b837,b823,b837,b837,b837],b821],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b825,b833,b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824]],.clash 10,b838,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,.grow [.grow [.clash 9,b834,.clash 12,b834,b834,b834],b837,b828,b837,b837,b837],b821],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b825,b835,b825],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824],.grow [.clash 11,.clash 8,.clash 10,b824,b824,b824,b824]],b830],.grow [.clash 9,b839,.clash 10,b827,b840,b841],.prior]
theorem ok72 : Reject 3 v72 := by
  refine validate 3 [v70,v71] ?_ 48 v72.1 v72.2 t72 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok70
  · exact ok71

def v83 : Key := ([4,0,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t83 : Trie :=
  .grow [.prior,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b899,b900,b899],.clash 2,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b899,b900,b899],.clash 2,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899]],b898],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b888,.grow [.grow [.clash 11,.clash 4,.clash 12,b889,b889,b889],b890,b890,b890,b890,b890],b888],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b892,b901,b892],b893,b894,.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891,b891]],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b888,.grow [.grow [.clash 11,b889,.clash 12,b889,b889,b889],b890,b890,b890,b890,b890],b888],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b892,b901,b892],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891,b891]],b898],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b899,b900,b899],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899],b902,b894,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899]],.clash 10,b903,.grow [.grow [.clash 9,.clash 8,.clash 10,b899,b900,b899],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899],b902,b897,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899]],b898],.grow [.clash 7,b904,.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b899,b900,b899],.grow [.clash 9,.clash 8,.clash 10,b891,b891,b891],.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899],b893,b905,.grow [.clash 9,.clash 8,.clash 10,b899,b899,b899,b899]],b898],.prior]
theorem ok83 : Reject 3 v83 := by
  refine validate 3 [v80,v81] ?_ 48 v83.1 v83.2 t83 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok80
  · exact ok81

def v88 : Key := ([4,3,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t88 : Trie :=
  .grow [.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849],b933,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932],b934,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],.clash 10,b935,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932],b934,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849],.clash 2,b936,b936,b936,b936],.clash 10,b935,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.clash 2,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932],b934,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849],b937,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932],b934,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],.clash 10,b935,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932],b934,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898],.grow [.clash 7,.grow [b938,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],b938,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],b938,b938],.clash 10,b939,.grow [b938,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],b938,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],b938,b938],b898],.grow [.clash 7,b904,.clash 10,b935,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932],b934,b905,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849]],b898],.prior]
theorem ok88 : Reject 3 v88 := by
  refine validate 3 [v86] ?_ 48 v88.1 v88.2 t88 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok86

def v94 : Key := ([4,5,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t94 : Trie :=
  .grow [.prior,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849,b849],.clash 2,b948,b948,b948,b948,b948],.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.clash 2,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],b898,b898],.prior,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b932,b849,b849],b950,.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b902,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],.clash 10,b903,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b902,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],b898,b898],.grow [.clash 7,b904,.clash 10,b895,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b853,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b932,b932,b932,b932],b893,b905,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849]],b898,b898],.grow [.clash 7,.grow [b951,b952,b951,b893,b894,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],b951],.clash 10,b895,.grow [b951,b952,b951,b893,b897,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849],b951],b898,b898],.prior]
theorem ok94 : Reject 3 v94 := by
  refine validate 3 [v89,v90,v91] ?_ 48 v94.1 v94.2 t94 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok89
  · exact ok90
  · exact ok91
end LeapsInBounds.Proofs.WeakTranslation
