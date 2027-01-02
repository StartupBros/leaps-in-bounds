module
public import LeapsInBounds.Proofs.WeakData
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v20 : Key := ([4,2,3,2,3,0,3,1,2,0,1,0,0],5)
def t20 : Trie :=
  .grow [b414,b414,b398,.grow [.grow [.clash 1,.grow [.clash 2,b399,.clash 5,b399,b399,b399],.grow [.clash 2,b399,.clash 5,b399,b399,b399],.clash 7,.grow [.clash 2,b399,.clash 5,b399,b399,b399],.grow [.clash 2,b399,.clash 5,b399,b399,b399,b399]],.grow [.grow [.clash 1,b399,.clash 5,.grow [.clash 2,.clash 3,b416,.clash 7,b416,b416],b399,b399],.grow [b425,b399,.clash 5,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399],.clash 7,.grow [b413,b399,.clash 5,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399,b399]],.clash 5,.grow [.grow [.clash 1,b399,.clash 5,.grow [.clash 2,b400,b416,.clash 7,b416,b416],b399,b399],.grow [b411,b399,.clash 5,b399,b399,b399],.grow [b411,b399,.clash 5,b399,b399,b399],.clash 7,.grow [b411,b399,.clash 5,b399,b399,b399],.grow [b411,b399,.clash 5,b399,b399,b399,b399]],.grow [.grow [.clash 1,b399,.clash 5,b412,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399],.clash 7,.grow [b413,b399,.clash 5,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399,b399]],.grow [.grow [.clash 1,b399,.clash 5,.grow [.clash 2,b400,b416,.clash 7,b416,b416,b416],b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399,b399],.clash 7,.grow [b413,b399,.clash 5,b399,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399,b399],.grow [b413,b399,.clash 5,b399,b399,b399,b399,b399]]],b414,b414]
theorem ok20 : Reject 3 v20 := by
  refine validate 3 [] ?_ 48 v20.1 v20.2 t20 (by decide +kernel)
  simp

def v21 : Key := ([5,4,3,2,3,0,3,1,2,0,1,0,0],6)
def t21 : Trie :=
  .grow [b398,b398,b398,.grow [.grow [.clash 1,b429,b429,.clash 7,b429,b429,b429],.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,.clash 3,b428,.clash 7,b428,b428,b428],b399,b399,b399],b429,b429,.clash 7,b429,b429,b429],.clash 5,.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,b400,b428,.clash 7,b428,b428,b428],b399,b399,b399],b429,b429,.clash 7,b429,b429,b429],.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,b400,b428,.clash 7,b428,b428,b428],b399,b399,b399],b429,b429,.clash 7,b429,b429,b429],.grow [.grow [.clash 1,b399,b399,b431,b399,b399,b399],b429,b429,.clash 7,b429,b429,b429],.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,b400,b428,.clash 7,b428,b428,b428,b428],b399,b399,b399,b399],b429,b429,.clash 7,b429,b429,b429,b429]],b398,b398,b398]
theorem ok21 : Reject 3 v21 := by
  refine validate 3 [] ?_ 48 v21.1 v21.2 t21 (by decide +kernel)
  simp

def v22 : Key := ([1,3,2,3,0,3,1,2,0,1,0,0],4)
def t22 : Trie :=
  .grow [.grow [.clash 1,b398,b398,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,b399,b399,.grow [.clash 2,.clash 6,b400,.clash 7,b400],b399],b401,b401,.clash 7,b401],b402],b398],.grow [b336,b403,b336,b404,b336],.grow [b398,b398,b398,.grow [.grow [.clash 1,b405,b406,.clash 7,b405],.clash 3,.clash 5,.grow [b407,b405,b408,.clash 7,b405],.grow [b407,b405,b408,.clash 7,b405,b405]],b398],.grow [b398,b398,b398,.grow [b409,.clash 3,.clash 5,b409,b410],b398],.grow [b398,b398,b398,.grow [.grow [.clash 1,.grow [.clash 2,b399,b399,b399,b399,b399],.grow [.clash 2,b399,b399,b399,b399,b399],.clash 7,.grow [.clash 2,b399,b399,b399,b399,b399],.grow [.clash 2,b399,b399,b399,b399,b399,b399]],.clash 3,.clash 5,.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,.clash 6,b400,.clash 7,b400,b400],b399,b399],.grow [b411,b399,b399,b399,b399,b399],.grow [b411,b399,b399,b399,b399,b399],.clash 7,.grow [b411,b399,b399,b399,b399,b399],.grow [b411,b399,b399,b399,b399,b399,b399]],.grow [.grow [.clash 1,b399,b399,b412,b399,b399],.grow [b413,b399,b399,b399,b399,b399],.grow [b413,b399,b399,b399,b399,b399],.clash 7,.grow [b413,b399,b399,b399,b399,b399],.grow [b413,b399,b399,b399,b399,b399,b399]],.grow [.grow [.clash 1,b399,b399,.grow [.clash 2,.clash 6,b400,.clash 7,b400,b400,b400],b399,b399,b399],.grow [b413,b399,b399,b399,b399,b399,b399],.grow [b413,b399,b399,b399,b399,b399,b399],.clash 7,.grow [b413,b399,b399,b399,b399,b399,b399],.grow [b413,b399,b399,b399,b399,b399,b399],.grow [b413,b399,b399,b399,b399,b399,b399,b399]]],b398,b398]]
theorem ok22 : Reject 3 v22 := by
  refine validate 3 [] ?_ 48 v22.1 v22.2 t22 (by decide +kernel)
  simp

def v25 : Key := ([5,2,5,4,3,1,2,0,1,0,0],6)
def t25 : Trie :=
  .grow [.grow [.clash 1,b488,b488,b476,b488,.grow [.clash 2,b446,b480,.grow [.grow [.clash 4,b461,b461,b461,.grow [.clash 2,.grow [b489,b490,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489],.grow [b489,b492,b489,b489,b489,b489,b489],b493,.grow [b489,b491,b489,b489,b489,b489,b489,b489]],b461,b461],.grow [.clash 4,b461,b461,b461,.grow [.grow [.clash 1,.clash 3,b494,b494,b494,b495,b494],.grow [b494,.clash 3,b494,b494,b494,b495,b494],.grow [b494,.clash 3,b494,b494,b494,b495,b494],.grow [b494,.clash 3,b494,b494,b494,b495,b494],.grow [b494,.clash 3,b494,b494,b494,b495,b494],b493,.grow [b494,.clash 3,b494,b494,b494,b495,b494,b494]],b461,b461],.clash 5,.grow [.clash 4,b461,b461,b461,b496,b461,b461],.grow [.clash 4,b461,b461,b461,.grow [.grow [.clash 1,b491,b489,b489,b489,b489,b489],b497,b497,b497,.grow [b489,b498,b489,b489,b489,b489,b489],b497,b497],b461,b461],.grow [.clash 4,b461,b461,b461,.grow [.grow [.clash 1,b491,b489,b489,b489,b489,b489],b499,b499,b499,b499,b499,b499],b461,b461],.grow [.clash 4,b461,b461,b461,.grow [.grow [.clash 1,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b500,b489,b489,b489,b489,b489,b489],b493,.grow [b489,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489,b489]],b461,b461,b461]],b446,b446,b446],b488],b461,b461,b461,b461,b461,b461]
theorem ok25 : Reject 3 v25 := by
  refine validate 3 [] ?_ 48 v25.1 v25.2 t25 (by decide +kernel)
  simp

def v26 : Key := ([6,2,5,4,3,1,2,0,1,0,0],7)
def t26 : Trie :=
  .grow [.grow [.clash 1,.grow [.clash 2,b452,b452,b501,b501,b501,b501,b501],.grow [.clash 2,b446,b446,.grow [.grow [.clash 4,b461,b461,b461,b502,b461,b461,b461],.grow [.clash 4,b461,b461,b461,b502,b461,b461,b461],.clash 5,.grow [.clash 4,b461,b461,b461,b502,b461,b461,b461],.grow [.clash 4,b461,b461,b461,b502,b461,b461,b461],.grow [.clash 4,b461,b461,b461,b502,b461,b461,b461],b503,.grow [.clash 4,b461,b461,b461,b502,b461,b461,b461,b461]],b446,b446,b446,b446],b476,.grow [.clash 2,b504,b505,b504,b504,b504,b504,b504],b479,.grow [.clash 2,b446,b480,.grow [b506,b507,.clash 5,b507,b507,b507,.grow [.clash 4,b461,b461,b461,.grow [.grow [.clash 1,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489],.grow [b489,b500,b489,b489,b489,b489,b489,b489],.grow [b489,b491,b489,b489,b489,b489,b489,b489],b508,.grow [b489,b491,b489,b489,b489,b489,b489,b489,b489]],b461,b461,b461],b507],b446,b446,b446,b446],.grow [.clash 2,b509,b480,b509,b509,b509,b509,b446,b509]],b461,b461,b461,b461,b461,b461,b461]
theorem ok26 : Reject 3 v26 := by
  refine validate 3 [] ?_ 48 v26.1 v26.2 t26 (by decide +kernel)
  simp

def v33 : Key := ([2,1,1,0,0],3)
def t33 : Trie :=
  .grow [b545,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.grow [b546,.clash 4,.grow [.grow [.clash 1,.clash 4,b547,b547],.clash 3,b548,b548],b546],.grow [b549,.clash 4,.grow [.grow [.clash 1,.clash 4,b547,b547,b547],.clash 3,b550,b550,b550],b546,b546]],b551,b551],.clash 3,b552,.grow [.grow [.clash 1,.clash 3,b553,b554,b553],.grow [.grow [.clash 1,.clash 4,b555,b555,b555],.clash 3,.grow [b546,.clash 4,.grow [b556,.clash 3,.grow [b557,.clash 4,b558,b557,b557],b556,b556],b546,b546],b554,.grow [b546,.clash 4,.grow [b556,.clash 3,.grow [b559,.clash 4,b559,b559,b560,b559],b556,b556,b556],b546,b546,b546]],.grow [.grow [.clash 1,.clash 4,b561,b562,b561],.clash 3,b563,b554,.grow [b561,.clash 4,b561,b546,b561,b561]],.grow [b564,.clash 3,b565,.grow [b566,.clash 4,b566,b567,b566],b568],.grow [.grow [.clash 1,.clash 4,b561,b569,b561,b561],.clash 3,b565,b554,.grow [b561,.clash 4,b561,b546,b561,b561],.grow [b561,.clash 4,b561,b546,b561,b561,b561]]]],b545,b545]
theorem ok33 : Reject 3 v33 := by
  refine validate 3 [] ?_ 48 v33.1 v33.2 t33 (by decide +kernel)
  simp

def v35 : Key := ([0,3,0,1,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t35 : Trie :=
  .grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b573,b574,b573,b575],.grow [.clash 9,b576,b577,b576,b575],.grow [.clash 9,b576,b577,b576,b575],.grow [.clash 9,b576,b577,b576,b575],.grow [.clash 9,b576,b577,b576,b575,b575]],.grow [.grow [.clash 9,b578,.grow [.grow [.clash 9,.clash 8,.clash 10,b579,b579,b579],.grow [.clash 9,.clash 8,.clash 10,b580,b580,b580],.grow [.clash 9,.clash 8,.clash 10,b580,b580,b580],.grow [.clash 9,.clash 8,.clash 10,b580,b580,b580],.grow [.clash 9,.clash 8,.clash 10,b580,b580,b580],.grow [.clash 9,.clash 8,.clash 10,b580,b580,b580,b580]],b573,b573,b573],.grow [.clash 9,b581,.grow [.grow [.clash 9,.clash 8,.clash 10,b582,b583,b583],.clash 2,b584,b584,b584,b584],b581,b581,b581],.grow [.clash 9,b581,.grow [.grow [.clash 9,.clash 8,.clash 10,b582,b583,b583],b584,b584,b584,b584,b584],b581,b581,b581],.grow [.clash 9,b581,.grow [.grow [.clash 9,.clash 8,.clash 10,b582,b583,b583],b584,b584,b584,b584,b584],b581,b581,b581],.grow [.clash 9,b581,b585,b581,b581,b581],.grow [.clash 9,b581,.grow [.grow [.clash 9,.clash 8,.clash 10,b582,b583,b583,b583],b584,b584,b584,b584,b584,b584],b581,b581,b581,b581]]]
theorem ok35 : Reject 3 v35 := by
  refine validate 3 [] ?_ 48 v35.1 v35.2 t35 (by decide +kernel)
  simp

def v36 : Key := ([5,4,3,1,0,2,0,2,0,1,0,2,0,1,0,1,0],6)
def t36 : Trie :=
  .grow [.clash 7,.clash 4,.clash 6,b612,.grow [.grow [.clash 9,b596,b613,b596,b596,b596,b596],.grow [.clash 9,b596,b624,b596,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596,b596],.grow [.clash 9,b596,b613,b596,b596,b596,b596,b596]],b625,.grow [.grow [.clash 9,b596,.grow [.grow [.clash 9,.clash 8,.clash 10,b602,b602,b602,b602,b602],b600,b600,b600,b600,b600,b600,b600],b596,b596,b596,b596,b596],b618,b618,b618,b618,b618,b618,b618]]
theorem ok36 : Reject 3 v36 := by
  refine validate 3 [] ?_ 48 v36.1 v36.2 t36 (by decide +kernel)
  simp

def v38 : Key := ([1,1,0,2,0,2,0,1,0,2,0,1,0,1,0],3)
def t38 : Trie :=
  .grow [.clash 7,.clash 2,.clash 6,.grow [.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b596,b597,b596,b596],.clash 4,.grow [.clash 9,b596,b597,b596,b596],.grow [.clash 9,b596,b597,b596,b596],.grow [.clash 9,b596,b597,b596,b596,b596]],.grow [.grow [.clash 9,b596,.grow [.grow [.clash 9,.clash 8,.clash 10,b598,b599,b599],b600,b601,b600,b600,b600],b596,b596,b596],.clash 4,b581,b581,b581,b581]],.clash 2,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b596,b597,b596,b596],.clash 4,.grow [.clash 9,b596,b597,b596,b596],.grow [.clash 9,b596,b597,b596,b596],.grow [.clash 9,b596,b597,b596,b596,b596]],.grow [.grow [.clash 9,b596,.grow [.grow [.clash 9,.clash 8,.clash 10,b602,b602,b602],b600,b592,b600,b600,b600],b596,b596,b596],.clash 4,b603,b603,b603,b603]],b604,.grow [.clash 7,.clash 4,.clash 6,.grow [.grow [.clash 9,b596,b597,b596,b596,b596],.clash 4,.grow [.clash 9,b596,b597,b596,b596,b596],.grow [.clash 9,b596,b597,b596,b596,b596],.grow [.clash 9,b596,b597,b596,b596,b596],.grow [.clash 9,b596,b597,b596,b596,b596,b596]],b605,.grow [.grow [.clash 9,b596,.grow [.grow [.clash 9,.clash 8,.clash 10,b602,b602,b602,b602],b600,b592,b600,b600,b600,b600],b596,b596,b596,b596],.clash 4,b603,b603,b603,b603,b603]]]]
theorem ok38 : Reject 3 v38 := by
  refine validate 3 [] ?_ 48 v38.1 v38.2 t38 (by decide +kernel)
  simp

def v40 : Key := ([0,3,0,3,0,3,0,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t40 : Trie :=
  .grow [.clash 11,.grow [.grow [.clash 13,.clash 2,.grow [.grow [.clash 13,.clash 4,.grow [.grow [.clash 15,b644,b626,b626,b626],b626,b626,b626,b626],.grow [.grow [.clash 15,b645,b626,b626,b626],b626,b626,b626,b626],b646],b629,b629,b629,b629],.grow [.grow [.clash 13,.clash 4,.grow [.grow [.clash 15,b647,b626,b626,b626],b626,b626,b626,b626],b648,b648],b629,b629,b629,b629],.grow [.grow [.clash 13,.clash 4,.grow [.grow [.clash 15,b649,b626,b626,b626,b626],b626,b626,b626,b626,b626],b648,b648,b648],b629,b629,b629,b629,b629]],b632,b633,b633,b633],.clash 12,.grow [.grow [.clash 13,.grow [.grow [.clash 13,.clash 2,.grow [.grow [.clash 15,.clash 4,b626,b626,b626],b626,b626,b626,b626],b648,b648],b629,b629,b629,b629],.grow [.grow [.clash 13,b646,.grow [.grow [.clash 15,b650,b626,b626,b626],b626,b626,b626,b626],.grow [.grow [.clash 15,b645,b626,b626,b626],b626,b626,b626,b626],b646],b629,b629,b629,b629],.grow [.grow [.clash 13,b648,.grow [.grow [.clash 15,b647,b626,b626,b626],b626,b626,b626,b626],b648,b648],b629,b629,b629,b629],.grow [.grow [.clash 13,b648,.grow [.grow [.clash 15,b651,b626,b626,b626,b626],b626,b626,b626,b626,b626],b648,b648,b648],b629,b629,b629,b629,b629]],b632,b633,b633,b633],.grow [.grow [.clash 13,.grow [.grow [.clash 13,.clash 2,b652,b648,b648,b648],b629,b629,b629,b629,b629],.grow [.grow [.clash 13,b646,b653,.grow [.grow [.clash 15,b645,b626,b626,b626,b626],b626,b626,b626,b626,b626],b646,b646],b629,b629,b629,b629,b629],.grow [.grow [.clash 13,b648,b652,b648,b648,b648],b629,b629,b629,b629,b629],b654,.grow [.grow [.clash 13,b648,b652,b648,b648,b648,b648],b629,b629,b629,b629,b629,b629]],b632,b633,b633,b633,b633]]
theorem ok40 : Reject 3 v40 := by
  refine validate 3 [] ?_ 48 v40.1 v40.2 t40 (by decide +kernel)
  simp

def v41 : Key := ([1,0,3,0,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t41 : Trie :=
  .grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,.grow [.grow [.clash 13,.grow [.grow [.clash 13,.clash 8,.grow [.grow [.clash 15,.clash 4,b626,b626,b626],b626,b626,b626,b626],b627,b628],b629,b629,b629,b629],b630,.grow [.grow [.clash 13,.clash 8,.grow [.grow [.clash 15,b631,b626,b626,b626],b626,b626,b626,b626],b627,b628],b629,b629,b629,b629],b630],b632,b633,b633,b633],.grow [.grow [.clash 13,b634,b634,b634,b634,b634],b632,b633,b633,b633,b633]],.grow [.clash 11,.clash 4,.clash 12,b635,b635],.grow [.clash 11,.clash 4,.clash 12,b636,b636],.grow [.clash 11,.clash 4,.clash 12,b635,b635],.grow [.clash 11,.clash 4,.clash 12,b635,b635,b635]],.grow [.grow [.clash 11,.clash 4,.clash 12,b637,b637,b637],b638,b638,b638,b638,b638]],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b639,b639],.clash 2,b640,b640,b640],b641],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b642,b642],b640,b640,b640,b640],b643],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b639,b639],b640,b640,b640,b640],b641],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b639,b639,b639],b640,b640,b640,b640,b640],b641,b641]]
theorem ok41 : Reject 3 v41 := by
  refine validate 3 [] ?_ 48 v41.1 v41.2 t41 (by decide +kernel)
  simp

def v43 : Key := ([4,3,0,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],5)
def t43 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b657,b657,b657],b658,b658,b658,b658,b658],b659,b659],.grow [.clash 11,.clash 8,.clash 10,b660,b641,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b660,b641,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b641,b641],.grow [.clash 11,.clash 8,.clash 10,b660,b641,b641,b641]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b657,.clash 12,b657,b657,b657],b658,b658,b658,b658,b658],b659,b659],.grow [.clash 11,.clash 8,.clash 10,b661,b641,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b659,b659],.grow [.clash 11,.clash 8,.clash 10,b661,b641,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b641,b641],.grow [.clash 11,.clash 8,.clash 10,b661,b641,b641,b641]],b656,b656]
theorem ok43 : Reject 3 v43 := by
  refine validate 3 [] ?_ 48 v43.1 v43.2 t43 (by decide +kernel)
  simp

def v45 : Key := ([0,3,2,3,0,1,0,2,0,2,0,2,0,1,0,2,0,1,0,1,0],4)
def t45 : Trie :=
  .grow [.clash 9,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b678,b678],.grow [.clash 11,.clash 4,.clash 12,b678,b678],.clash 6,.grow [.clash 11,.clash 4,.clash 12,b694,b694],.grow [.clash 11,.clash 4,.clash 12,b694,b694,b694]],b695],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,.clash 4,.clash 12,b678,b678],b640,.clash 6,b640,b640],b696],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682]],.clash 10,.grow [.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b678,.clash 12,b678,b678],.grow [.clash 11,b678,.clash 12,b678,b678],.clash 6,.grow [.clash 11,b694,.clash 12,b694,b694],.grow [.clash 11,b694,.clash 12,b694,b694,b694]],b695],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,.grow [.grow [.clash 11,b678,.clash 12,b678,b678],b640,.clash 6,b640,b640],b696],.grow [.clash 11,.clash 8,.clash 10,b682,b682],.grow [.clash 11,.clash 8,.clash 10,b682,b682,b682]],b656]
theorem ok45 : Reject 3 v45 := by
  refine validate 3 [] ?_ 48 v45.1 v45.2 t45 (by decide +kernel)
  simp
end LeapsInBounds.Proofs.WeakTranslation
