module
public import LeapsInBounds.Proofs.WeakRegion00
public import LeapsInBounds.Proofs.WeakRegion01
public import LeapsInBounds.Proofs.WeakRegion02
public import LeapsInBounds.Proofs.WeakRegion03
public import LeapsInBounds.Proofs.WeakRegion04
public import LeapsInBounds.Proofs.WeakRegion08
public import LeapsInBounds.Proofs.WeakRegion09
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v3 : Key := ([2,1,1,0,1,0,0],3)
def t3 : Trie :=
  .grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.grow [b42,.clash 5,.grow [.clash 4,.grow [.grow [.clash 1,b43,.grow [.clash 2,.clash 5,.grow [b44,.clash 6,.clash 7,b45],b46],b47],.clash 3,.grow [b43,b43,.grow [.grow [.clash 1,.clash 6,.clash 7,b44],.clash 5,.grow [b44,.clash 6,.clash 7,b45],b46],b47],.grow [b43,b43,.grow [.grow [.clash 1,.clash 6,.clash 7,b44,b44],.clash 5,.grow [b44,.clash 6,.clash 7,b45,b45],b46,b46],b47,b47]],.grow [b48,.clash 3,b36,b36],b25],b49],.grow [b42,.clash 5,.grow [.clash 4,b50,b51,b52],b49],.grow [b42,.clash 5,.grow [.clash 4,.grow [b53,.grow [b54,b43,.grow [b55,.clash 3,b55,b46,b46],b54,b54],b53,b53,b53],b56,b25,b56],b49,b49]],.prior],.clash 3,.grow [b76,.clash 3,.grow [.grow [.clash 1,.clash 5,.grow [.clash 2,.grow [b77,b78,b77,b77],b79,b25],b22],.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,b80,b81],b79,b79],.clash 5,.grow [b25,.grow [b81,.clash 3,b82,b81],b79,b25],.grow [b25,.grow [b81,.clash 3,b83,b81,b81],b79,b25,b25]],.grow [b22,.clash 5,.grow [b25,b21,b21,b21],b22],.grow [b22,.clash 5,.grow [b25,.grow [b81,b78,b81,b81,b81],b79,b25,b25],b22,b22]],b84],.prior]
theorem ok3 : Reject 3 v3 := by
  refine validate 3 [v0,v2] ?_ 48 v3.1 v3.2 t3 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok0
  · exact ok2

def v19 : Key := ([2,2,0,3,1,2,0,1,0,0],4)
def t19 : Trie :=
  .grow [.grow [.clash 4,.grow [.clash 2,b303,b304,b305,b305],.grow [.clash 2,b306,.grow [b307,b308,.clash 5,b307,b309],b306,b306],.grow [.clash 2,b306,b310,b306,b306],.grow [.clash 2,b306,.grow [b311,b312,.clash 5,.grow [.clash 4,b313,.clash 5,b314,b313,b313],b311,b311],b306,b306,b306]],.prior,.prior,.prior,.grow [.clash 4,.prior,.grow [.grow [.clash 1,b322,.clash 5,.grow [.clash 2,b381,.clash 5,b321,b321,b321],b322,b322],b323,b307,b323,b323,b323],.grow [.grow [.clash 1,b322,.clash 5,.grow [.clash 2,.grow [.grow [.clash 4,b382,b383,b382,b382,b382],b325,b325,b325,b325,b325],.clash 5,.grow [.grow [.clash 4,b382,b384,b382,b382,b382],b325,b325,b325,b325,b325],.grow [.grow [.clash 4,b382,b385,b382,b382,b382],b325,b325,b325,b325,b325],.grow [.grow [.clash 4,b382,b386,b382,b382,b382,b382],b325,b325,b325,b325,b325,b325]],b322,b322],b323,.grow [b322,b322,.clash 5,.grow [.grow [.clash 1,b325,b325,b325,b325,b325],.grow [b378,b325,b325,b325,b325,b325],.clash 5,.grow [b374,b325,b325,b325,b325,b325],.grow [b378,b325,b325,b325,b325,b325],.grow [b378,b325,b325,b325,b325,b325,b325]],b322,b322],b323,b323,b323],.grow [b387,b323,b388,b323,b323,b323],.prior]]
theorem ok19 : Reject 3 v19 := by
  refine validate 3 [v16,v17,v18,v14,v15] ?_ 48 v19.1 v19.2 t19 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok14
  · exact ok15

def v24 : Key := ([3,0,3,1,2,0,1,0,0],4)
def t24 : Trie :=
  .grow [.clash 2,b140,.grow [b396,b397,b397,.grow [.clash 4,.prior,.grow [.grow [.clash 1,b414,b398,.grow [.clash 2,b415,.clash 5,.grow [.grow [.clash 4,b399,.clash 5,.grow [.clash 2,b400,b416,.clash 7,b416],b399],b417,b417,.clash 7,b417],b415],b414],.grow [b418,b418,b418,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,b399,.clash 5,b399,b399],.clash 7,.grow [.clash 2,b399,.clash 5,b399,b399,b399]],.grow [.grow [.clash 1,b399,.clash 5,b419,b399],.clash 3,.grow [b420,b399,.clash 5,b399,b399],.clash 7,.grow [b420,b399,.clash 5,b399,b399,b399]],.clash 5,.grow [.grow [.clash 1,b399,.clash 5,.grow [.clash 2,b400,b416,.clash 7,b416],b399],.clash 3,.grow [b411,b399,.clash 5,b399,b399],.clash 7,.grow [b411,b399,.clash 5,b399,b399,b399]],.grow [.grow [.clash 1,b399,.clash 5,.grow [.clash 2,b400,b416,.clash 7,b416,b416],b399,b399],.clash 3,.grow [b413,b399,.clash 5,b399,b399,b399],.clash 7,.grow [b413,b399,.clash 5,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399,b399]]],b418],.grow [b414,b421,b422,b423,b421],.grow [b414,b414,b398,b424,b414],.prior],b426,.prior],b397],b140,b140]
theorem ok24 : Reject 3 v24 := by
  refine validate 3 [v22,v20,v23] ?_ 48 v24.1 v24.2 t24 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok22
  · exact ok20
  · exact ok23

def v29 : Key := ([4,3,1,2,0,1,0,0],5)
def t29 : Trie :=
  .grow [.grow [.clash 1,b458,.grow [.clash 2,b459,b459,b460,b459,b459],b458,b191,b458],.clash 3,.grow [b191,b191,.grow [.grow [.clash 1,b461,b461,b461,b461,b461],.grow [.grow [.clash 1,b462,b462,b462,b462,b462],b461,b461,b461,b461,b461],.grow [b463,b461,b461,b461,b461,b461],b464,.grow [.grow [.clash 1,b462,b462,b462,b462,b462],b461,b461,b461,b461,b461],.grow [.grow [.clash 1,b462,b462,b462,b462,b462,b462],b461,b461,b461,b461,b461,b461]],b191,b191,b191],.grow [b191,b191,.grow [b465,b437,b437,.grow [.grow [.clash 1,.grow [.clash 2,b452,b452,b466,b466,b466],.grow [.clash 2,b446,b446,.grow [.grow [.clash 4,b461,b461,.clash 7,b467,b461],.grow [.clash 4,b461,b461,.clash 7,b467,b461],.clash 5,b468,.grow [.clash 4,b461,b461,.clash 7,b467,b461],.grow [.clash 4,b461,b461,.clash 7,b467,b461,b461]],b446,b446],b469,.grow [.clash 2,b470,b471,b470,b470,b470],.grow [.clash 2,b472,b448,b472,b472,b446,b472]],b461,b461,b461,b461,b461],b437,b437],b191,b191,b191],.grow [b191,b191,b473,b191,b191,b191],.prior]
theorem ok29 : Reject 3 v29 := by
  refine validate 3 [v27] ?_ 48 v29.1 v29.2 t29 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok27

def v30 : Key := ([2,1,2,0,1,0,0],3)
def t30 : Trie :=
  .grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.prior,.prior,.grow [.grow [.clash 4,.grow [.clash 2,b237,b238,b237,b237],.clash 5,.grow [.clash 2,b239,.grow [b240,b241,.clash 5,b240,b240],b239,b239],b242],b243,.prior,.prior,.grow [.clash 4,.prior,.clash 5,.grow [.grow [.clash 1,b241,.clash 5,.grow [.clash 2,b201,b276,b201,b201,b201],b241,b241],.grow [b246,b246,.clash 5,b246,b246,b246],.grow [.grow [.clash 1,b201,b252,b201,b201,b201],b241,.clash 5,.grow [b201,b201,b252,b201,b201,b201],b241,b241],.grow [b247,b241,.clash 5,.grow [b201,b201,.grow [b250,b200,.clash 7,b200,b200,b200],b201,b201,b201],b241,b241],.grow [.grow [.clash 1,b201,b271,b201,b201,b201],b241,.clash 5,.grow [b201,b201,b271,b201,b201,b201],b241,b241],.grow [.grow [.clash 1,b201,.grow [.clash 2,b277,.clash 7,b200,b277,b277,b277],b201,b201,b201,b201],b241,.clash 5,.grow [b201,b201,.grow [b250,b200,.clash 7,b200,b200,b200,b200],b201,b201,b201,b201],b241,b241,b241]],b242,b242]]],b278],.grow [b279,.clash 3,.grow [b280,b191,.grow [b281,.clash 3,.grow [b282,b283,.clash 5,b283],b281],b280],b284],.grow [b279,.clash 3,.grow [b191,b191,.grow [b190,b285,b190,b190],b191],b284],.grow [b279,.clash 3,.grow [b191,b191,.grow [.grow [.clash 1,b195,.clash 5,b195,b195],.grow [.grow [.clash 1,b286,b287,b288,b288],b195,.clash 5,b195,b195],.grow [b289,b195,.clash 5,b195,b195],.grow [.grow [.clash 1,b286,b287,b288,b288],b195,.clash 5,b195,b195],.grow [.grow [.clash 1,b286,b287,b288,b288,b288],b195,.clash 5,b195,b195,b195]],b191,b191],b284,b284]]
theorem ok30 : Reject 3 v30 := by
  refine validate 3 [v11,v12,v9,v10,v8] ?_ 48 v30.1 v30.2 t30 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ok11
  · exact ok12
  · exact ok9
  · exact ok10
  · exact ok8

def v44 : Key := ([3,0,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t44 : Trie :=
  .grow [.prior,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b657,b657],.clash 4,b658,b658,b658],b659],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b660,b659],.grow [.clash 11,.clash 8,.clash 10,b660,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b641,b641]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b657,.clash 12,b657,b657],.clash 4,b658,b658,b658],b659],.clash 2,.grow [.clash 11,.clash 8,.clash 10,b661,b659],.grow [.clash 11,.clash 8,.clash 10,b661,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b641,b641]],b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b657,b657],b662,b662,b662,b662],b663],.grow [.clash 11,.clash 8,.clash 10,b660,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b664],.grow [.clash 11,.clash 8,.clash 10,b660,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b641,b641]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b657,.clash 12,b657,b657],b662,b662,b662,b662],b663],.grow [.clash 11,.clash 8,.clash 10,b661,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b664],.grow [.clash 11,.clash 8,.clash 10,b661,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b641,b641]],b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b665,b659],.grow [.clash 11,.clash 8,.clash 10,b660,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b659],.grow [.clash 11,.clash 8,.clash 10,b660,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b641,b641]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b665,b659],.grow [.clash 11,.clash 8,.clash 10,b661,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b659],.grow [.clash 11,.clash 8,.clash 10,b661,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b641,b641]],b656],.prior]
theorem ok44 : Reject 3 v44 := by
  refine validate 3 [v42,v43] ?_ 48 v44.1 v44.2 t44 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok42
  · exact ok43

def v68 : Key := ([1,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],3)
def t68 : Trie :=
  .grow [.clash 7,.clash 2,.clash 6,.grow [.prior,.clash 2,.grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b743,b743],.clash 8,.clash 6,b744,b744],b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],b731,.grow [.clash 11,.clash 8,.clash 10,b730,b729,b729]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b743,.clash 12,b743,b743],.clash 8,.clash 6,b744,b744],b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729,b729]],b732],.clash 4,.grow [.clash 9,.grow [b745,.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],b745,b745],.clash 10,.grow [b745,b746,b746,b746,b746],b732],.grow [.clash 9,b734,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735],b746,b746,b746,b746],b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],b747,b731,.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],b746,b746,b746,b746,b746],b732,b732]],.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b737,b738,b737],b748,b748,b748,b748,b748],.clash 10,b692,b692,b692],.clash 4,b749,b749,b749,b749]],b750,.grow [.clash 9,.clash 4,.clash 6,.prior,b753,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b754,b754,b754,b754],b722,b722,b722,b722,b722,b722],.clash 10,b723,b723,b723,b723],.clash 4,b749,b749,b749,b749,b749]]]]
theorem ok68 : Reject 3 v68 := by
  refine validate 3 [v53,v52] ?_ 48 v68.1 v68.2 t68 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok53
  · exact ok52

def v69 : Key := ([3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t69 : Trie :=
  .grow [.clash 7,.clash 2,.clash 6,b763,.grow [.grow [.clash 9,.clash 4,.clash 6,b764,.prior,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b777,b778,b777,b777],.grow [.clash 11,.clash 8,.clash 10,b779,b778,b779,b779],.grow [.clash 11,.clash 8,.clash 10,b779,b778,b779,b779],.grow [.clash 11,.clash 8,.clash 10,b779,b778,b779,b779],.grow [.clash 11,.clash 8,.clash 10,b779,b778,b779,b779],b780,.grow [.clash 11,.clash 8,.clash 10,b779,b778,b779,b779,b779]],.clash 10,b781,b781,b781,b781],.grow [.clash 9,b782,.clash 10,b782,b782,b782,b782],.grow [.clash 9,b782,.clash 10,b782,b782,b782,b782],.grow [.clash 9,b782,.clash 10,b782,b782,b782,b782],.grow [.clash 9,b782,.clash 10,b782,b782,b782,b782],.grow [.clash 9,b782,.clash 10,b782,b782,b782,b782],.grow [.clash 9,b782,.clash 10,b782,b782,b782,b782,b782]]],.prior,.prior,.grow [.clash 9,.clash 4,.clash 6,b795,.grow [b796,b797,b796,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],b769,.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773]],.clash 10,b798,.grow [.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773],b788,b788,b788,b788,b788],b771],b796,b796],.grow [b796,b791,b791,b791,b791,b791,b791]],b799,.grow [.clash 9,.clash 4,.clash 6,b764,.prior,b802,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b803,b804,b803,b803,b803],b805,b805,b805,b805,b805,b805,b805],.clash 10,b806,b806,b806,b806,b806],b791,b791,b791,b791,b791,b791,b791]]]]
theorem ok69 : Reject 3 v69 := by
  refine validate 3 [v60,v65,v66,v64] ?_ 48 v69.1 v69.2 t69 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ok60
  · exact ok65
  · exact ok66
  · exact ok64

def v74 : Key := ([0,4,0,1,3,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t74 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b820,.prior,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,b842,b821,b821],b843,b843,b843,b843,b843,b843],.clash 10,b827,.grow [.grow [.clash 11,.clash 8,.clash 10,b844,b844,b844,b844],b845,b845,b845,b845,b845,b845],.grow [.grow [.clash 11,.clash 8,.clash 10,b844,b844,b844,b844],b845,b845,b845,b845,b845,b845],.grow [.grow [.clash 11,.clash 8,.clash 10,b844,b844,b844,b844,b844],b845,b845,b845,b845,b845,b845,b845]],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,b842,b821,b821],.clash 2,b843,b843,b843,b843,b843],.clash 10,b846,b846,b846,b846],.grow [.clash 9,b836,.clash 10,b846,b846,b846,b846],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,b842,b821,b821],b843,b843,b843,b843,b843,b843],.clash 10,b846,b846,b846,b846],b847,.grow [.clash 9,b848,.clash 10,b846,b846,b846,b846],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b821,b842,b821,b821,b821],b843,b843,b843,b843,b843,b843,b843],.clash 10,b846,b846,b846,b846,b846]]]
theorem ok74 : Reject 3 v74 := by
  refine validate 3 [v72] ?_ 48 v74.1 v74.2 t74 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact ok72

def v95 : Key := ([0,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t95 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b887,.prior,.grow [.prior,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b911,b911,b912,b911],.clash 2,b913,b913,b913,b913,b913],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b915,b916,b917,b915],b918,.grow [.clash 9,.clash 8,.clash 10,b916,b916,b917,b916],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907],.grow [.clash 9,.clash 8,.clash 10,b907,b907,b907,b907,b907]],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b911,b911,b912,b911],b919,.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911],b902,b908,.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911],.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911,b911]],.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b911,b911,b912,b911],b920,.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911],b893,b921,.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911],.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911,b911]],.clash 10,b914,b914,b914,b914],.grow [.clash 7,b922,.clash 10,b914,b914,b914,b914],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b911,b911,b912,b911,b911],b923,.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911,b911],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911,b911],.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911,b911],.grow [.clash 9,.clash 8,.clash 10,b911,b911,b911,b911,b911,b911]],.clash 10,b914,b914,b914,b914,b914]]]
theorem ok95 : Reject 3 v95 := by
  refine validate 3 [v83,v82] ?_ 48 v95.1 v95.2 t95 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ok83
  · exact ok82

def v97 : Key := ([5,4,0,1,0,2,3,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t97 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,b887,.prior,b954,.grow [.prior,.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b955,b849,b849,b849],.clash 2,b948,b948,b948,b948,b948,b948],.clash 10,b959,b959,b959,b959,b959],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b955,b849,b849,b849],b949,.grow [.clash 9,.clash 8,.clash 10,b955,b955,b955,b955,b955],b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],.clash 10,b959,b959,b959,b959,b959],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b955,b849,b849,b849],b950,.grow [.clash 9,.clash 8,.clash 10,b955,b955,b955,b955,b955],b902,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],.clash 10,b959,b959,b959,b959,b959],.grow [.clash 7,.grow [.grow [.clash 9,.clash 8,.clash 10,b849,b955,b849,b849,b849],b960,.grow [.clash 9,.clash 8,.clash 10,b955,b955,b955,b955,b955],b893,b921,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849,b849]],.clash 10,b959,b959,b959,b959,b959],.grow [.clash 7,.grow [b951,b952,b951,b893,b908,.grow [.clash 9,.clash 8,.clash 10,b849,b849,b849,b849,b849],b951,b951],.clash 10,b959,b959,b959,b959,b959],b961,.prior]]
theorem ok97 : Reject 3 v97 := by
  refine validate 3 [v94,v92,v93] ?_ 48 v97.1 v97.2 t97 (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ok94
  · exact ok92
  · exact ok93
end LeapsInBounds.Proofs.WeakTranslation
