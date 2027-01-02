module
public import LeapsInBounds.Proofs.WeakRegion00
public import LeapsInBounds.Proofs.WeakRegion01
public import LeapsInBounds.Proofs.WeakRegion02
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v2 : Key := ([3,2,1,1,0,1,0,0],4)
def t2 : Trie :=
  .grow [.grow [.clash 1,b85,b86,b87,b86],.clash 3,.grow [.grow [.clash 1,.clash 5,b88,b49,b88],.grow [b42,.clash 5,.grow [b25,.grow [.grow [.clash 1,b43,.grow [.clash 2,.clash 5,b89,b90,b90],b47,b47],.clash 3,.grow [b43,b43,.grow [b90,.clash 5,b91,b90,b90],b47,b47],.grow [b43,b43,.grow [b92,.clash 5,b93,b92,b92],b47,b47],.grow [b43,b43,.grow [b90,.clash 5,b89,b90,b90,b90],b47,b47,b47]],b94,b25,b25],b49,b49],.grow [b88,.clash 5,b88,b49,b88],.grow [b88,.clash 5,b88,b49,b88],.grow [b88,.clash 5,b88,b49,b88,b88]],.grow [b95,b96,b96,.grow [b88,.clash 5,b88,.grow [b38,b97,b97,b97,b97],b88],b96],.grow [.grow [.clash 1,.clash 5,b88,.grow [.clash 2,b98,b99,b100,b99,b99],b88,b88],.prior,.grow [b88,.clash 5,b88,.grow [b100,.grow [b114,b115,.grow [b43,b43,b104,b43,b43,b43],b114,b114,b114],b100,b100,b103,b100],b88,b88],.grow [b88,.clash 5,b88,.grow [b100,b97,b97,b97,b97,b97],b88,b88],.grow [b88,.clash 5,b88,b116,b88,b88],.grow [b88,.clash 5,b88,.grow [b100,.grow [.grow [.clash 1,b43,b104,b43,b43,b43,b43],.grow [b117,b43,b104,b117,b117,b117,b117],.grow [b43,b43,b104,b43,b43,b43,b43],.grow [b43,b43,b104,b43,b43,b43,b43],b102,.grow [b43,b43,b104,b43,b43,b43,b43],.grow [b43,b43,b104,b43,b43,b43,b43,b43]],b100,b100,b103,b100,b100],b88,b88,b88]]]
theorem ok2 : Reject 3 v2 := by
  refine validate 3 [v1] ?_ 48 v2.1 v2.2 t2 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok1

def v6 : Key := ([0,1,1,2,0,1,0,0],3)
def t6 : Trie :=
  .grow [.clash 1,.clash 3,.grow [.clash 2,.clash 3,.grow [.grow [.clash 4,.grow [.clash 2,.clash 6,.grow [b151,.grow [.clash 4,.clash 3,.clash 5,b152],.clash 5,b151],b153],.grow [.clash 2,.clash 6,.grow [b154,b155,.clash 5,b154],b156],.grow [.clash 2,.clash 6,b157,b157,b157]],.grow [.clash 4,.grow [.grow [.clash 1,.clash 3,.clash 5,b158],.clash 6,.grow [.grow [.clash 1,.clash 3,.clash 5,b159],.clash 3,.clash 5,.grow [b160,.clash 3,.clash 5,b159,b159]],b161],.grow [.grow [.clash 1,.clash 3,.clash 5,b162],.clash 6,.grow [b163,.clash 3,.clash 5,b163],b156],.grow [.grow [.clash 1,.clash 3,.clash 5,b162,b162],.clash 6,b157,b157,b157]],.grow [.clash 4,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,.clash 3,b164,b164,b164],.grow [.clash 4,.clash 3,b164,b164,b164],.clash 5,b165,b165]],.clash 5,b158],.clash 6,.grow [.grow [.clash 1,.clash 3,.clash 5,b160],.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.grow [b166,.clash 6,.clash 5,b166],b164],.clash 5,b165],.clash 3,.clash 5,b167],.clash 5,.grow [b160,.clash 3,.clash 5,b160,b160]],b168],.grow [b169,.clash 6,.grow [b154,b154,.clash 5,b154],b168],b170],.prior],.grow [.grow [.clash 4,b174,b17,b17,b17],.grow [.clash 4,b174,b175,b176,b177],b178,b178,b178]],.grow [.clash 2,.clash 3,.grow [.grow [.clash 4,b179,b180,b180,b180],.grow [.clash 4,b181,b182,.grow [b183,.clash 6,b184,b184,b184],b182],b185,b185,b185],b140,b140]]
theorem ok6 : Reject 3 v6 := by
  refine validate 3 [v5] ?_ 48 v6.1 v6.2 t6 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok5

def v8 : Key := ([1,4,3,2,0,2,1,2,0,1,0,0],5)
def t8 : Trie :=
  .grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.grow [.grow [.clash 4,.clash 3,b261,b262,b262,b262],b200,.clash 7,b200,b200,b200],b201,b201,b201],.clash 5,.grow [.clash 2,.clash 3,b263,b201,b201,b201],.grow [.clash 2,.clash 3,b264,b201,b201,b201],.grow [.clash 2,.clash 3,b265,b201,b201,b201,b201]],.grow [b244,b245,.clash 5,b244,b244,b244],.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,b201,.clash 7,b201,b201,b201],b201,b201,b201],.grow [b201,.clash 3,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 6,.clash 5,b255,b255,b255],b266,b266,b266],b200,.clash 7,b200,b200,b200],b201,b201,b201],.clash 5,.grow [b201,.clash 3,.grow [.grow [.clash 1,b266,.grow [.clash 2,.clash 6,.clash 5,b255,b255,b255],b266,b266,b266],b200,.clash 7,b200,b200,b200],b201,b201,b201],.grow [b201,.clash 3,.grow [.grow [.clash 1,b266,b267,b266,b266,b266],b200,.clash 7,b200,b200,b200],b201,b201,b201],.grow [b201,.clash 3,.grow [.grow [.clash 1,b266,.grow [.clash 2,.clash 6,.clash 5,b255,b255,b255,b255],b266,b266,b266,b266],b200,.clash 7,b200,b200,b200,b200],b201,b201,b201,b201]],.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,b268,.clash 7,b201,b268,b268],b201,b201,b201],.grow [b201,.clash 3,.grow [b269,b200,.clash 7,b200,b200,b200],b201,b201,b201],.clash 5,.grow [b201,.clash 3,b270,b201,b201,b201],.grow [b201,.clash 3,.grow [b269,b200,.clash 7,b200,b200,b200],b201,b201,b201],.grow [b201,.clash 3,.grow [b269,b200,.clash 7,b200,b200,b200,b200],b201,b201,b201,b201]],.grow [.grow [.clash 1,.clash 3,b271,b201,b201,b201],.grow [b201,.clash 3,b271,b201,b201,b201],.clash 5,.grow [b201,.clash 3,b271,b201,b201,b201],.grow [b201,.clash 3,b271,b201,b201,b201],.grow [b201,.clash 3,b271,b201,b201,b201,b201]],.prior]
theorem ok8 : Reject 3 v8 := by
  refine validate 3 [v7] ?_ 48 v8.1 v8.2 t8 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok7

def v14 : Key := ([1,4,2,2,0,3,1,2,0,1,0,0],5)
def t14 : Trie :=
  .grow [.prior,.grow [b336,b337,.clash 5,b338,b336,b336],.grow [.grow [.clash 1,.clash 3,.clash 5,.grow [.clash 2,b358,b359,b360,b358,b358],b330,b330],.grow [b330,.clash 3,.clash 5,.grow [b361,b362,b355,b362,b362,b362],b330,b330],.clash 5,.grow [.grow [.clash 1,b363,b364,b363,b363,b363],.clash 3,.clash 5,.grow [.grow [.clash 1,b365,b366,b365,b365,b365],b362,b355,b362,b362,b362],.grow [b378,b362,b355,b362,b362,b362],.grow [b378,b362,b355,b362,b362,b362,b362]],.grow [b330,.clash 3,.clash 5,.grow [b361,b362,b355,b362,b362,b362],b330,b330],.grow [b330,.clash 3,.clash 5,.grow [b361,b362,b355,b362,b362,b362,b362],b330,b330,b330]],.grow [b346,b346,.clash 5,.grow [.grow [.clash 1,b347,b364,b347,b347,b347],.clash 3,.clash 5,.grow [.grow [.clash 1,b348,b348,b348,b348,b348],b350,b355,b350,b350,b350],b351,b351],b346,b346],.grow [b346,b346,.clash 5,.grow [b379,.clash 3,.clash 5,b380,b351,b351],b346,b346],.grow [b346,b346,.clash 5,.grow [.grow [.clash 1,b347,b364,b347,b347,b347,b347],.clash 3,.clash 5,.grow [.grow [.clash 1,b348,b348,b348,b348,b348,b348],b350,b355,b350,b350,b350,b350],b351,b351,b351],b346,b346,b346]]
theorem ok14 : Reject 3 v14 := by
  refine validate 3 [v13] ?_ 48 v14.1 v14.2 t14 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok13

def v23 : Key := ([4,3,2,3,0,3,1,2,0,1,0,0],5)
def t23 : Trie :=
  .grow [.grow [.clash 1,b398,b398,.grow [.clash 2,b427,.clash 5,.grow [.grow [.clash 4,b399,b399,.grow [.clash 2,b400,b428,.clash 7,b428,b428],b399,b399],b429,b429,.clash 7,b429,b429],b427,b427],b398,b398],.grow [b418,b418,b418,.grow [.grow [.clash 1,.clash 3,b429,.clash 7,b429,b429],.grow [.grow [.clash 1,b399,b399,b419,b399,b399],.clash 3,b429,.clash 7,b429,b429],.clash 5,.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,b400,b428,.clash 7,b428,b428],b399,b399],.clash 3,b429,.clash 7,b429,b429],.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,b400,b428,.clash 7,b428,b428],b399,b399],.clash 3,b429,.clash 7,b429,b429],.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,b400,b428,.clash 7,b428,b428,b428],b399,b399,b399],.clash 3,b429,.clash 7,b429,b429,b429]],b418,b418],.grow [b398,b398,b398,.grow [.grow [.clash 1,b429,b429,.clash 7,b429,b429],.grow [b407,b429,b429,.clash 7,b429,b429],.clash 5,.grow [b407,b429,b429,.clash 7,b429,b429],.grow [b407,b429,b429,.clash 7,b429,b429],.grow [b407,b429,b429,.clash 7,b429,b429,b429]],b398,b398],.grow [b398,b398,b398,b424,b398,b398],.grow [b398,b398,b398,b430,b398,b398],.prior]
theorem ok23 : Reject 3 v23 := by
  refine validate 3 [v21] ?_ 48 v23.1 v23.2 t23 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok21

def v27 : Key := ([5,4,3,1,2,0,1,0,0],6)
def t27 : Trie :=
  .grow [b191,b191,.grow [.grow [.clash 1,b461,b461,b461,b461,b461,b461],.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,b442,b474,b442,b442,b442],.grow [.clash 2,.clash 3,b446,.grow [.grow [.clash 4,b461,b461,b461,b475,b461,b461],.grow [.clash 4,b461,b461,b461,b475,b461,b461],.clash 5,.grow [.clash 4,b461,b461,b461,b475,b461,b461],.grow [.clash 4,b461,b461,b461,b475,b461,b461],.grow [.clash 4,b461,b461,b461,b475,b461,b461],.grow [.clash 4,b461,b461,b461,b475,b461,b461,b461]],b446,b446,b446],b476,.grow [.clash 2,.clash 3,b477,b478,b478,b478,b478],b479,.grow [.clash 2,.clash 3,b480,b481,b481,b481,b446,b481]],b461,b461,b461,b461,b461,b461],.grow [b450,b461,b461,b461,b461,b461,b461],b464,.grow [.grow [.clash 1,.grow [.clash 2,b482,b483,b482,b484,b482,b482],.grow [.clash 2,b482,b446,b482,b446,b482,b482],b476,.grow [.clash 2,b485,b480,b485,b446,b485,b485],b479,.grow [.clash 2,b482,b486,b482,b487,b482,b482,b482]],b461,b461,b461,b461,b461,b461],.prior,.prior],b191,b191,b191,b191]
theorem ok27 : Reject 3 v27 := by
  refine validate 3 [v25,v26] ?_ 48 v27.1 v27.2 t27 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok25
  · exact ok26

def v34 : Key := ([1,1,0,0],2)
def t34 : Trie :=
  .grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.grow [.grow [.clash 1,.clash 3,b512,b512],.grow [.grow [.clash 1,.clash 4,.grow [.clash 2,.clash 3,b513,b514],b515],.clash 3,.grow [b516,.clash 4,b517,b517],.grow [b516,.clash 4,b517,b517,b517]],.grow [b518,.clash 3,b512,b512],.grow [.grow [.clash 1,.clash 4,b519,b520,b519],.clash 3,b512,b512,b512]]],.grow [.clash 2,.clash 3,b521,b522]],.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 3,b523,b524]],.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 4,.grow [.grow [.clash 1,.clash 5,b525,b526],.clash 4,.grow [b526,.clash 5,b527,b526],b528],b529]],.clash 3,.grow [.grow [.clash 1,.clash 4,b530,b531],.clash 3,.grow [b532,.clash 4,.grow [b533,.clash 4,.grow [b526,.clash 5,b534,b526],b533],b535],.grow [.grow [.clash 1,.clash 4,b536,b533,b533],.clash 4,b530,.grow [b533,.clash 4,b537,b533,b533],.grow [b533,.clash 4,.grow [b538,.clash 5,b538,b539,b538,b538],b533,b533,b533]]]],.grow [.grow [.clash 1,.clash 3,b540,b541],.clash 3,.grow [b542,.clash 3,.grow [b543,.clash 4,b543,b543],b544],.grow [.grow [.clash 1,.clash 4,b543,b543,b543],.clash 3,b540,.grow [b543,.clash 4,b543,b543,b543],.grow [b543,.clash 4,b543,b543,b543,b543]]]],.prior]
theorem ok34 : Reject 3 v34 := by
  refine validate 3 [v33] ?_ 48 v34.1 v34.2 t34 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok33

def v37 : Key := ([0,1,0,2,0,2,0,1,0,2,0,1,0,1,0],3)
def t37 : Trie :=
  .grow [.clash 7,.clash 2,.clash 6,.grow [.prior,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b586,b587,b586,b575],.clash 2,.grow [.clash 9,b588,b577,b588,b575],.grow [.clash 9,b588,b577,b588,b575],.grow [.clash 9,b588,b577,b588,b575,b575]],.grow [.grow [.clash 9,b589,.grow [.grow [.clash 9,.clash 8,.clash 10,b590,b591,b591],.clash 4,b592,b592,b592,b592],b589,b589,b589],.clash 2,b593,b593,b593,b593]],.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b586,b587,b586,b575],.grow [.clash 9,b588,b577,b588,b575],.grow [.clash 9,b588,b577,b588,b575],.grow [.clash 9,b588,b577,b588,b575],.grow [.clash 9,b588,b577,b588,b575,b575]],.grow [.grow [.clash 9,b589,.grow [.grow [.clash 9,.clash 8,.clash 10,b590,b591,b591],b592,b592,b592,b592,b592],b589,b589,b589],b593,b593,b593,b593,b593]],.grow [.clash 7,.clash 4,.clash 6,b594,b594],.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b586,b587,b586,b575,b575],.grow [.clash 9,b588,b577,b588,b575,b575],.grow [.clash 9,b588,b577,b588,b575,b575],.grow [.clash 9,b588,b577,b588,b575,b575],.grow [.clash 9,b588,b577,b588,b575,b575],.grow [.clash 9,b588,b577,b588,b575,b575,b575]],b595,.grow [.grow [.clash 9,b589,.grow [.grow [.clash 9,.clash 8,.clash 10,b590,b591,b591,b591],b592,b592,b592,b592,b592,b592],b589,b589,b589,b589],b593,b593,b593,b593,b593,b593]]]]
theorem ok37 : Reject 3 v37 := by
  refine validate 3 [v35] ?_ 48 v37.1 v37.2 t37 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok35

def v39 : Key := ([3,1,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t39 : Trie :=
  .grow [.clash 7,.clash 2,.clash 6,b611,.grow [.grow [.clash 7,.clash 4,.clash 6,b612,.grow [.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596,b596]],.grow [.grow [.clash 9,b596,.grow [.grow [.clash 9,.clash 8,.clash 10,b614,b615,b614,b614],b600,b600,b600,b600,b600,b600],b596,b596,b596,b596],b616,b616,b616,b616,b616,b616]],.grow [.clash 7,.clash 4,.clash 6,b612,.grow [.grow [.clash 9,b600,b613,b600,b600,b600],.clash 2,.grow [.clash 9,b600,b613,b600,b600,b600],.grow [.clash 9,b600,b613,b600,b600,b600],.grow [.clash 9,b600,b613,b600,b600,b600],.grow [.clash 9,b600,b613,b600,b600,b600,b600]],.grow [.grow [.clash 9,b600,.grow [b617,.clash 4,b600,b600,b600,b600,b600],b600,b600,b600,b600],.clash 2,b618,b618,b618,b618,b618]],.grow [.clash 7,.clash 4,.clash 6,b612,.grow [.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b619,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596,b596]],.grow [.grow [.clash 9,b596,.grow [.grow [.clash 9,.clash 8,.clash 10,b602,b602,b602,b602],b600,b600,b600,b600,b600,b600],b596,b596,b596,b596],b618,b618,b618,b618,b618,b618]],.grow [.clash 7,.clash 4,.clash 6,b620,.grow [b621,b622,b621,.grow [.clash 9,b596,b613,b596,b596,b596],b621,b621],.grow [b621,b618,b618,b618,b618,b618,b618]],b623,.prior]]
theorem ok39 : Reject 3 v39 := by
  refine validate 3 [v36] ?_ 48 v39.1 v39.2 t39 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok36

def v42 : Key := ([0,3,0,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t42 : Trie :=
  .grow [.clash 9,.prior,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.prior,.grow [.clash 11,b635,.clash 12,b635,b635],.grow [.clash 11,b636,.clash 12,b636,b636],.grow [.clash 11,b635,.clash 12,b635,b635],.grow [.clash 11,b635,.clash 12,b635,b635,b635]],.grow [.grow [.clash 11,b637,.clash 12,b637,b637,b637],b638,b638,b638,b638,b638]],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b639,.clash 12,b639,b639],.clash 2,b655,b655,b655],b641],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b642,.clash 12,b642,b642],b655,b655,b655,b655],b643],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b639,.clash 12,b639,b639],b655,b655,b655,b655],b641],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b639,.clash 12,b639,b639,b639],b655,b655,b655,b655,b655],b641,b641]],b656]
theorem ok42 : Reject 3 v42 := by
  refine validate 3 [v41,v40] ?_ 48 v42.1 v42.2 t42 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok41
  · exact ok40

def v47 : Key := ([3,4,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t47 : Trie :=
  .grow [.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659,b659],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b681,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659,b659],.clash 2,b685,b685,b685,b685],b656,b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b680,b680],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b680,b680],b685,b685,b685,b685,b685],b656,b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659,b659],b687,b686,b687,b687,b687],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659,b659],b685,b685,b685,b685,b685],b656,b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659,b659],b715,b716,b717,.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],b717],.clash 10,.grow [b718,b685,b685,b685,b685,b685],b656,b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b681,b659,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659,b659,b659],b685,b685,b685,b685,b685,b685],b656,b656,b656]]
theorem ok47 : Reject 3 v47 := by
  refine validate 3 [v46] ?_ 48 v47.1 v47.2 t47 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok46
end LeapsInBounds.Proofs.WeakTranslation
