module
public import LeapsInBounds.Proofs.WeakData
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v46 : Key := ([0,3,4,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t46 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b678,b678,b678],b679,b679,b679,b679,b679],b680,b680],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b678,.clash 12,b678,b678,b678],b679,b679,b679,b679,b679],b680,b680],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682]],b656,b656]
theorem ok46 : Reject 3 v46 := by
  refine validate 3 [] ?_ 48 v46.1 v46.2 t46 (by decide +kernel)
  simp

def v49 : Key := ([1,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t49 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b678,b678],b679,b679,b679,b679],b680],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b678,.clash 12,b678,b678],b679,b679,b679,b679],b680],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682]],b656],.clash 2,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b680],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b680],.clash 4,b685,b685,b685],b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659],.clash 4,b686,b687,b687],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659],.clash 4,b685,b685,b685],b656],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b683,b659,b659],.clash 4,.grow [.clash 11,.clash 8,.clash 10,b681,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b684,b659,b659],.clash 4,b685,b685,b685,b685],b656,b656]],.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b688,b689,b690],.clash 4,b691,b691,b691,b691],.clash 10,b692,b692,b692],.clash 2,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b688,b689,b688],.clash 4,b691,b691,b691,b691],.clash 10,b675,b675,b675],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b673,b673,b673],.clash 4,b691,b691,b691,b691],.clash 10,b675,b675,b675],b693,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b673,b673,b673,b673],.clash 4,b691,b691,b691,b691,b691],.clash 10,b675,b675,b675,b675]]]
theorem ok49 : Reject 3 v49 := by
  refine validate 3 [] ?_ 48 v49.1 v49.2 t49 (by decide +kernel)
  simp

def v51 : Key := ([0,3,0,3,1,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t51 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b727,b727],.clash 8,.grow [.clash 11,.clash 4,.clash 12,b727,b727],.grow [.clash 11,.clash 4,.clash 12,b728,b728],.grow [.clash 11,.clash 4,.clash 12,b728,b728,b728]],b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],b731,.grow [.clash 11,.clash 8,.clash 10,b730,b729,b729]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b727,.clash 12,b727,b727],.clash 8,.grow [.clash 11,b727,.clash 12,b727,b727],.grow [.clash 11,b728,.clash 12,b728,b728],.grow [.clash 11,b728,.clash 12,b728,b728,b728]],b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729,b729]],b732]
theorem ok51 : Reject 3 v51 := by
  refine validate 3 [] ?_ 48 v51.1 v51.2 t51 (by decide +kernel)
  simp

def v52 : Key := ([3,4,3,1,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t52 : Trie :=
  .grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b743,b743,b743],.clash 8,b679,b679,b679,b679],b680,b680],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],b731,.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681,b681]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b743,.clash 12,b743,b743,b743],.clash 8,b679,b679,b679,b679],b680,b680],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681,b681]],b732,b732],.clash 4,.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b680,b680],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],b751,b731,.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681,b681]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b680,b680],b746,b746,b746,b746,b746],b732,b732],.grow [.clash 9,b734,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],b746,b746,b746,b746,b746],b732,b732],.grow [.clash 9,.grow [b752,.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],b752,b731,.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],b752],.clash 10,.grow [b752,b746,b746,b746,b746,b746],b732,b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],b731,.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735,b735]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],b746,b746,b746,b746,b746,b746],b732,b732,b732]]
theorem ok52 : Reject 3 v52 := by
  refine validate 3 [] ?_ 48 v52.1 v52.2 t52 (by decide +kernel)
  simp

def v54 : Key := ([3,0,3,2,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t54 : Trie :=
  .grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b755,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b730,b729,b729]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b755,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729],.clash 6,.grow [.clash 11,.clash 8,.clash 10,b730,b729],.grow [.clash 11,.clash 8,.clash 10,b730,b729,b729]],b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736],.clash 2,.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736],.clash 2,.clash 6,.grow [.clash 11,.clash 8,.clash 10,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736]],b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b733,b733,b733]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733],.clash 6,.grow [.clash 11,.clash 8,.clash 10,b733,b733],.grow [.clash 11,.clash 8,.clash 10,b733,b733,b733]],b732],.grow [.clash 9,b734,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736],.grow [.clash 11,.clash 8,.clash 10,b735,b735],.clash 6,.grow [.clash 11,.clash 8,.clash 10,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736]],b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736,b736]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.clash 6,.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736],.grow [.clash 11,.clash 8,.clash 10,b736,b736,b736,b736]],b732,b732]]
theorem ok54 : Reject 3 v54 := by
  refine validate 3 [] ?_ 48 v54.1 v54.2 t54 (by decide +kernel)
  simp

def v55 : Key := ([3,4,3,2,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t55 : Trie :=
  .grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b755,b680,b680],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681,b681]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b755,b680,b680],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.clash 6,.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681,b681]],b732,b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.clash 2,.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.clash 2,.clash 6,b746,b746,b746],b732,b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b680,b680],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681,b681]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b680,b680],b746,.clash 6,b746,b746,b746],b732,b732],.grow [.clash 9,b734,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],b746,.clash 6,b746,b746,b746],b732,b732],.grow [.clash 9,.grow [b752,b760,.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],b752],.clash 10,.grow [b752,b746,.clash 6,b746,b746,b746],b732,b732],.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735,b735]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735,b735],b746,.clash 6,b746,b746,b746,b746],b732,b732,b732]]
theorem ok55 : Reject 3 v55 := by
  refine validate 3 [] ?_ 48 v55.1 v55.2 t55 (by decide +kernel)
  simp

def v56 : Key := ([1,3,2,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t56 : Trie :=
  .grow [.clash 9,.clash 4,.clash 6,.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b755,b680],.clash 4,.clash 6,b731,.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b755,b680],.clash 4,.clash 6,.grow [.clash 11,.clash 8,.clash 10,b681,b681],.grow [.clash 11,.clash 8,.clash 10,b681,b681,b681]],b732],.clash 2,.grow [.clash 9,b757,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b733,b680],.clash 4,.clash 6,b746,b746],b732],.grow [.clash 9,b757,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735],.clash 4,.clash 6,b746,b746],b732],.grow [.clash 9,b757,.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,b735,b735,b735],.clash 4,.clash 6,b746,b746,b746],b732,b732]],.grow [.grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b688,b690,b690],.clash 4,.clash 6,b691,b691,b691],.clash 10,b692,b692,b692],.clash 2,b749,b749,b749,b749]]
theorem ok56 : Reject 3 v56 := by
  refine validate 3 [] ?_ 48 v56.1 v56.2 t56 (by decide +kernel)
  simp

def v57 : Key := ([0,4,0,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t57 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b765,.grow [.grow [.clash 11,.clash 4,.clash 12,b766,b766,b766],.grow [.clash 11,.clash 4,.clash 12,b767,b767,b767],.grow [.clash 11,.clash 4,.clash 12,b766,b766,b766],.grow [.clash 11,.clash 4,.clash 12,b767,b767,b767],.grow [.clash 11,.clash 4,.clash 12,b767,b767,b767],.grow [.clash 11,.clash 4,.clash 12,b767,b767,b767,b767]],b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],b769,.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765,b765]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b765,.grow [.grow [.clash 11,b766,.clash 12,b766,b766,b766],.grow [.clash 11,b767,.clash 12,b767,b767,b767],.grow [.clash 11,b766,.clash 12,b766,b766,b766],.grow [.clash 11,b767,.clash 12,b767,b767,b767],.grow [.clash 11,b767,.clash 12,b767,b767,b767],.grow [.clash 11,b767,.clash 12,b767,b767,b767,b767]],b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765,b765]],b771]
theorem ok57 : Reject 3 v57 := by
  refine validate 3 [] ?_ 48 v57.1 v57.2 t57 (by decide +kernel)
  simp

def v58 : Key := ([2,4,0,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t58 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],b769,.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774,b774]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774],.grow [.clash 11,.clash 8,.clash 10,b774,b774,b774,b774]],b771]
theorem ok58 : Reject 3 v58 := by
  refine validate 3 [] ?_ 48 v58.1 v58.2 t58 (by decide +kernel)
  simp

def v59 : Key := ([5,4,0,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t59 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b772,b773,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772],b769,.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772,b772]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b772,b773,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b773,b773,b773,b773],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772],.grow [.clash 11,.clash 8,.clash 10,b772,b772,b772,b772,b772]],b771,b771]
theorem ok59 : Reject 3 v59 := by
  refine validate 3 [] ?_ 48 v59.1 v59.2 t59 (by decide +kernel)
  simp

def v61 : Key := ([0,4,2,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t61 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b765,.grow [.grow [.clash 11,.clash 4,.clash 12,b784,b784,b784],.grow [.clash 11,.clash 4,.clash 12,b792,b792,b792],.clash 6,.grow [.clash 11,.clash 4,.clash 12,b792,b792,b792],.grow [.clash 11,.clash 4,.clash 12,b792,b792,b792],.grow [.clash 11,.clash 4,.clash 12,b792,b792,b792,b792]],b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],b769,.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765,b765]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b765,.grow [.grow [.clash 11,b784,.clash 12,b784,b784,b784],.grow [.clash 11,b792,.clash 12,b792,b792,b792],.clash 6,.grow [.clash 11,b792,.clash 12,b792,b792,b792],.grow [.clash 11,b792,.clash 12,b792,b792,b792],.grow [.clash 11,b792,.clash 12,b792,b792,b792,b792]],b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765],.grow [.clash 11,.clash 8,.clash 10,b765,b768,b765,b765]],b771]
theorem ok61 : Reject 3 v61 := by
  refine validate 3 [] ?_ 48 v61.1 v61.2 t61 (by decide +kernel)
  simp

def v62 : Key := ([0,4,5,4,3,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t62 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,b783,.grow [.grow [.clash 11,.clash 4,.clash 12,b784,b784,b784,b784],b785,b785,b785,b785,b785,b785],b783,b783],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],b769,.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786,b786]],.clash 10,b770,.grow [.grow [.clash 11,.clash 8,.clash 10,b783,.grow [.grow [.clash 11,b784,.clash 12,b784,b784,b784,b784],b785,b785,b785,b785,b785,b785],b783,b783],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786],.grow [.clash 11,.clash 8,.clash 10,b786,b786,b786,b786,b786]],b771,b771]
theorem ok62 : Reject 3 v62 := by
  refine validate 3 [] ?_ 48 v62.1 v62.2 t62 (by decide +kernel)
  simp
end LeapsInBounds.Proofs.WeakTranslation
