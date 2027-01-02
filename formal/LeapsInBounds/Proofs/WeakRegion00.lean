module
public import LeapsInBounds.Proofs.WeakData
import Mathlib.Tactic

@[expose] public section
namespace LeapsInBounds.Proofs.WeakTranslation
open Schur WeakWordCore
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

def v0 : Key := ([3,0,2,1,1,0,1,0,0],4)
def t0 : Trie :=
  .grow [.clash 2,.grow [b57,.clash 5,.grow [.clash 4,.grow [.grow [.clash 1,b43,b58,b58,b58],.clash 3,.grow [b43,b43,.grow [b59,.clash 5,.grow [.grow [.clash 1,.clash 5,b60,b61,b61],.clash 6,b45,b45,b45],b46,b46],b43,b43],.grow [b43,b43,.grow [b59,.clash 5,.grow [.grow [.clash 1,.clash 5,b60,b61,b61],.clash 6,b45,b45,b45],b46,b46],b43,b43],.grow [b43,b43,.grow [b59,.clash 5,.grow [.grow [.clash 1,.clash 5,b60,b61,b61,b61],.clash 6,b45,b45,b45,b45],b46,b46,b46],b43,b43,b43]],b62,b62,b62],.grow [.clash 4,.grow [b63,.clash 3,b64,.grow [b43,b43,.grow [.grow [.clash 1,.clash 6,b65,b65,b65],.clash 5,.grow [b66,.clash 6,b45,b45,b45],b46,b46],b43,b43],b64],b62,b62,b62],.grow [.clash 4,.grow [.grow [.clash 1,b43,b67,b67,b67,b67],.clash 3,.grow [b43,b43,.grow [.grow [.clash 1,.clash 6,b65,b65,b65,b65],.clash 5,.grow [.grow [.clash 1,.clash 5,b60,b61,b61,b61],.clash 6,b45,b45,b45,b45],b46,b46,b46],b43,b43,b43],.grow [b43,b43,.grow [.grow [.clash 1,.clash 6,b65,b65,b65,b65],.clash 5,.grow [.grow [.clash 1,.clash 5,b60,b61,b61,b61],.clash 6,b45,b45,b45,b45],b46,b46,b46],b43,b43,b43],.grow [b43,b43,.grow [b68,.clash 5,b69,b46,b46,b46],b43,b43,b43],.grow [b43,b43,.grow [.grow [.clash 1,.clash 6,b65,b65,b65,b65,b65],.clash 5,.grow [.grow [.clash 1,.clash 5,b60,b61,b61,b61,b61],.clash 6,b45,b45,b45,b45,b45],b46,b46,b46,b46],b43,b43,b43,b43]],b62,b62,b62,b62]],b62,.grow [.grow [.clash 4,.grow [.clash 2,b70,b71,b72,b71],b73,b73,b73],.clash 5,b74,.grow [.clash 4,b75,b73,b73,b73],b74],b62]
theorem ok0 : Reject 3 v0 := by
  refine validate 3 [] ?_ 48 v0.1 v0.2 t0 (by decide +kernel)
  simp

def v1 : Key := ([1,4,3,2,1,1,0,1,0,0],5)
def t1 : Trie :=
  .grow [.grow [.clash 1,.grow [.clash 2,.clash 3,b101,b101,b102,b101],b103,b103,b103,b103],.clash 5,b59,.grow [b100,.grow [.grow [.clash 1,b43,b104,b43,b43,b43],.clash 3,.grow [b43,b43,b104,b43,b43,b43],.grow [b43,b43,b104,b43,b43,b43],b102,.grow [b43,b43,b104,b43,b43,b43,b43]],b100,b100,b103,b100],.grow [b100,.grow [b105,.clash 3,b106,b106,.grow [b43,b43,.grow [b107,.clash 5,b107,b107,b89,b107],b43,b43,b43],b106],b100,b100,b103,b100],.grow [b100,.grow [.grow [.clash 1,b43,.grow [.clash 2,.clash 5,b107,b108,b108,b107,b108],b43,b43,b43,b43],.clash 3,.grow [b43,b43,.grow [b107,.clash 5,b107,b107,b109,b107,b107],b43,b43,b43,b43],.grow [b43,b43,.grow [b110,.clash 5,b110,b110,.grow [b111,.clash 6,b112,.grow [b61,.clash 5,b113,b61,b61,b61,b61],b112,b112,b112],b110,b110],b43,b43,b43,b43],b102,.grow [b43,b43,.grow [b107,.clash 5,b107,b107,b89,b107,b107],b43,b43,b43,b43],.grow [b43,b43,.grow [b107,.clash 5,b107,b107,b89,b107,b107,b107],b43,b43,b43,b43,b43]],b100,b100,b103,b100,b100]]
theorem ok1 : Reject 3 v1 := by
  refine validate 3 [] ?_ 48 v1.1 v1.2 t1 (by decide +kernel)
  simp

def v5 : Key := ([3,2,2,0,1,1,2,0,1,0,0],4)
def t5 : Trie :=
  .grow [.clash 4,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,.clash 3,b164,b164,b164],.grow [.clash 4,.clash 3,b164,b164,b164],b165,b165,b165],.grow [.grow [.clash 4,.clash 3,b164,b164,b164,b164],.grow [.clash 4,.clash 3,b164,b164,b164,b164],b165,b165,b165,b165]],.clash 5,b158,b158],.clash 6,.grow [.grow [.clash 1,.clash 3,.clash 5,b160,b160],.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,b171,b164,b164],b165,b165,b165],.clash 3,.clash 5,.grow [.grow [.clash 1,.clash 3,b164,b164,b164],.grow [b164,.clash 3,b164,b164,b164],b165,b165,b165],.grow [.grow [.clash 1,.clash 3,b164,b164,b164,b164],.grow [b164,.clash 3,b164,b164,b164,b164],b165,b165,b165,b165]],.clash 5,.grow [b160,.clash 3,.clash 5,b160,b160],.grow [b160,.clash 3,.clash 5,b160,b160,b160]],b168,b168],.grow [.grow [.clash 1,b154,.clash 5,b162,b162],.clash 6,.grow [b154,b154,.clash 5,b154,b154],b168,b168],.grow [b172,.clash 6,b157,b157,b157],.grow [.grow [.clash 1,b154,.clash 5,b173,b173,b173],.clash 6,b157,b157,b157,b157]]
theorem ok5 : Reject 3 v5 := by
  refine validate 3 [] ?_ 48 v5.1 v5.2 t5 (by decide +kernel)
  simp

def v7 : Key := ([5,1,4,3,2,0,2,1,2,0,1,0,0],6)
def t7 : Trie :=
  .grow [.grow [.clash 1,.clash 3,.grow [.clash 2,b201,.clash 7,b201,b201,b201,b201],b201,b201,b201,b201],.grow [b201,.clash 3,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],b272,.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255]],b200,.clash 7,b200,b200,b200,b200],b201,b201,b201,b201],.clash 5,.grow [b201,.clash 3,.grow [.grow [.clash 1,.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],b273,.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255]],b200,.clash 7,b200,b200,b200,b200],b201,b201,b201,b201],.grow [b201,.clash 3,.grow [.grow [.clash 1,b274,b267,b272,.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255],b267,b267],b200,.clash 7,b200,b200,b200,b200],b201,b201,b201,b201],.grow [b201,.clash 3,b275,b201,b201,b201,b201],.grow [b201,.clash 3,.grow [.grow [.clash 1,.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255],b272,.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255],.grow [.clash 2,.clash 6,b255,b255,b255,b255,b255,b255,b255]],b200,.clash 7,b200,b200,b200,b200,b200],b201,b201,b201,b201,b201]]
theorem ok7 : Reject 3 v7 := by
  refine validate 3 [] ?_ 48 v7.1 v7.2 t7 (by decide +kernel)
  simp

def v9 : Key := ([2,3,2,0,2,1,2,0,1,0,0],4)
def t9 : Trie :=
  .grow [.clash 4,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,b234,b201,b201],.clash 5,.grow [.clash 2,.clash 3,b234,b201,b201],.grow [.clash 2,.clash 3,b234,b201,b201,b201]],.grow [b244,b245,.clash 5,b244,b244],.grow [.grow [.clash 1,.clash 3,b234,b201,b201],.grow [b201,.clash 3,b234,b201,b201],.clash 5,.grow [b201,.clash 3,b234,b201,b201],.grow [b201,.clash 3,b234,b201,b201,b201]],.grow [.grow [.clash 1,.clash 3,b234,b201,b201],.grow [b201,.clash 3,b234,b201,b201],.clash 5,.grow [b201,.clash 3,b234,b201,b201],.grow [b201,.clash 3,b234,b201,b201,b201]],.grow [.grow [.clash 1,.clash 3,b234,b201,b201,b201],.grow [b201,.clash 3,b234,b201,b201,b201],.clash 5,.grow [b201,.clash 3,b234,b201,b201,b201],.grow [b201,.clash 3,b234,b201,b201,b201],.grow [b201,.clash 3,b234,b201,b201,b201,b201]]],.clash 5,.grow [.grow [.clash 1,b241,.clash 5,.grow [.clash 2,b201,b234,b201,b201],b241],.grow [b246,b246,.clash 5,b246,b246],.grow [.grow [.clash 1,b201,b234,b201,b201],b241,.clash 5,.grow [b201,b201,b234,b201,b201],b241],.grow [b247,b241,.clash 5,.grow [b201,b201,b234,b201,b201],b241],.grow [.grow [.clash 1,b201,b234,b201,b201,b201],b241,.clash 5,.grow [b201,b201,b234,b201,b201,b201],b241,b241]],b242]
theorem ok9 : Reject 3 v9 := by
  refine validate 3 [] ?_ 48 v9.1 v9.2 t9 (by decide +kernel)
  simp

def v10 : Key := ([3,3,2,0,2,1,2,0,1,0,0],4)
def t10 : Trie :=
  .grow [.clash 4,b248,.clash 5,.grow [.grow [.clash 1,.grow [.clash 2,b201,b249,b201,b201],.clash 5,.grow [.clash 2,b201,.grow [b250,b200,.clash 7,b200,b200],b201,b201],.grow [.clash 2,b201,b251,b201,b201,b201]],.grow [b246,b246,.clash 5,b246,b246],.grow [.grow [.clash 1,b201,b252,b201,b201],.grow [b201,b201,b252,b201,b201],.clash 5,.grow [b201,b201,b252,b201,b201],.grow [b201,b201,b252,b201,b201,b201]],.grow [.grow [.clash 1,b201,b253,b201,b201],.grow [b201,b201,b253,b201,b201],.clash 5,.grow [b201,b201,b253,b201,b201],.grow [b201,b201,b253,b201,b201,b201]],.grow [.grow [.clash 1,b201,.grow [.clash 2,b254,.clash 7,b200,b254,b254],b201,b201,b201],.grow [b201,b201,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,b255,b256,b257,b256,b256],b258,.grow [.clash 2,b255,b256,b257,b256,b256],.grow [.clash 2,b255,b256,b257,b256,b256,b256]],b259,.clash 7,b259,b259,b259],b201,b201,b201],.clash 5,.grow [b201,b201,.grow [b250,b200,.clash 7,b200,b200,b200],b201,b201,b201],.grow [b201,b201,b260,b201,b201,b201],.grow [b201,b201,.grow [b250,b200,.clash 7,b200,b200,b200,b200],b201,b201,b201,b201]]],b242]
theorem ok10 : Reject 3 v10 := by
  refine validate 3 [] ?_ 48 v10.1 v10.2 t10 (by decide +kernel)
  simp

def v11 : Key := ([1,2,0,2,1,2,0,1,0,0],3)
def t11 : Trie :=
  .grow [.grow [.clash 4,.grow [.clash 2,.clash 3,.grow [b197,.grow [.clash 4,.clash 3,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 6,.clash 5,b198],b199],.clash 6,.clash 7,b200],b201],.clash 5,b197],.grow [b197,b202,.clash 5,b203,b203]],.clash 5,.grow [.clash 2,.clash 3,b204,b205,b206]],b207,.grow [.clash 4,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.grow [.grow [.clash 4,.clash 3,.grow [.clash 2,.clash 6,.clash 7,b208],b209],.clash 6,.clash 7,b210],b201],.clash 5,b197],.clash 3,.grow [b197,.grow [b201,.clash 3,.grow [.grow [.clash 1,.clash 3,.grow [.clash 2,.clash 6,.clash 7,.grow [b211,b212,.grow [.clash 4,.clash 6,.clash 9,b213,b213],b211,b211]],b209],.clash 6,.clash 7,b200],b201],.clash 5,b197],.grow [b197,.grow [b201,.clash 3,.grow [b214,.clash 6,.clash 7,b210,b112],b201,b201],.clash 5,b197,b197]],.clash 5,.grow [b215,.clash 3,.grow [b216,b197,.clash 5,b216,b216],b215,b215]],.grow [.clash 4,.grow [.grow [.clash 1,b198,.clash 5,b197,b197],.clash 3,.grow [b197,b198,.clash 5,b197,b197],.grow [b197,b198,.clash 5,b197,b197],.grow [b197,b198,.clash 5,b197,b197,b197]],.clash 5,.grow [b215,.clash 3,b217,b215,b215],.grow [b215,.clash 3,.grow [b216,b197,.clash 5,b216,b216,b216],b215,b215,b215]]]
theorem ok11 : Reject 3 v11 := by
  refine validate 3 [] ?_ 48 v11.1 v11.2 t11 (by decide +kernel)
  simp

def v12 : Key := ([2,2,0,2,1,2,0,1,0,0],3)
def t12 : Trie :=
  .grow [.grow [.clash 4,.grow [.clash 2,.grow [b218,b218,.clash 5,b218],.grow [b219,b219,.clash 5,b220],b221],.clash 5,.grow [.clash 2,b222,.grow [b223,b224,.clash 5,b223,b223],b225,b222]],.grow [.clash 4,.grow [.grow [.clash 1,.clash 3,.clash 5,b226],.grow [.grow [.clash 1,.clash 3,.clash 5,b227],.clash 3,.clash 5,.grow [b228,.clash 3,.clash 5,b227,b227]],.grow [b229,.clash 3,.clash 5,b229],b230],.clash 5,.grow [b231,b232,.grow [b224,.clash 3,.clash 5,b224,b224],b231,b231]],.grow [.clash 4,.grow [.grow [.clash 1,b226,.clash 5,b226],.grow [b233,.grow [b228,.clash 3,.clash 5,b234],.clash 5,b233],.grow [.grow [.clash 1,.clash 3,.clash 5,b234],.grow [b228,.clash 3,.clash 5,b234],.clash 5,.grow [b228,.clash 3,.clash 5,b234,b234]],.grow [b226,b226,.clash 5,b226,b226]],.clash 5,b235],.grow [.clash 4,.grow [.grow [.clash 1,b226,.clash 5,b226,b226],.grow [b233,.grow [b228,.clash 3,.clash 5,b228,b228],.clash 5,b233,b233],.grow [.grow [.clash 1,.clash 3,.clash 5,b228,b228],.grow [b228,.clash 3,.clash 5,b228,b228],.clash 5,.grow [b228,.clash 3,.clash 5,b228,b228],.grow [b228,.clash 3,.clash 5,b228,b228,b228]],.grow [b226,b226,.clash 5,b226,b226],.grow [b226,b226,.clash 5,b226,b226,b226]],.clash 5,.grow [b231,b232,b236,b231,b231],.grow [b231,b232,.grow [b224,b224,.clash 5,b224,b224,b224],b231,b231,b231]]]
theorem ok12 : Reject 3 v12 := by
  refine validate 3 [] ?_ 48 v12.1 v12.2 t12 (by decide +kernel)
  simp

def v13 : Key := ([0,1,4,2,2,0,3,1,2,0,1,0,0],5)
def t13 : Trie :=
  .grow [.clash 1,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,.clash 3,b327,b327,b327,b327],b329,b355,b329,b329,b329],b330,b330],.clash 5,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,b331,b331,b331,b331,b331],.grow [.clash 4,b332,b332,b332,b332,b332],b355,.grow [.clash 4,b332,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332,b332]],.grow [.grow [.clash 4,b334,b334,b334,b334,b334],.grow [.clash 4,b332,b332,b332,b332,b332],b355,.grow [.clash 4,b332,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332,b332]],.grow [.grow [.clash 4,b375,b376,b375,b375,b375,b375],b377,b355,b377,b377,b377,b377]],.grow [.clash 2,.clash 3,.clash 5,b335,b330,b330],.grow [.clash 2,.clash 3,.clash 5,b335,b330,b330,b330]]
theorem ok13 : Reject 3 v13 := by
  refine validate 3 [] ?_ 48 v13.1 v13.2 t13 (by decide +kernel)
  simp

def v15 : Key := ([5,4,2,2,0,3,1,2,0,1,0,0],6)
def t15 : Trie :=
  .grow [.grow [.clash 1,b322,.clash 5,.grow [.clash 2,.grow [.grow [.clash 4,b389,b390,b389,b389,b389,b389],b325,b325,b325,b325,b325,b325],.clash 5,.grow [.grow [.clash 4,.grow [.clash 2,b348,b391,b391,b391,b391,b391],.grow [.clash 2,b348,b391,b391,b391,b391,b391],b392,b393,.grow [.clash 2,b348,b391,b391,b391,b391,b391],.grow [.clash 2,b348,b391,b391,b391,b391,b391,b391]],b325,b325,b325,b325,b325,b325],.grow [.grow [.clash 4,b385,b385,b385,b385,b385,b385],b325,b325,b325,b325,b325,b325],.grow [.grow [.clash 4,b389,b394,b389,b389,b389,b389],b325,b325,b325,b325,b325,b325],.grow [.grow [.clash 4,b389,b395,b389,b389,b389,b389,b389],b325,b325,b325,b325,b325,b325,b325]],b322,b322,b322],b323,.grow [b322,b322,.clash 5,.grow [.grow [.clash 1,b325,b325,b325,b325,b325,b325],.grow [b378,b325,b325,b325,b325,b325,b325],.clash 5,.grow [b374,b325,b325,b325,b325,b325,b325],.grow [b378,b325,b325,b325,b325,b325,b325],.grow [b378,b325,b325,b325,b325,b325,b325],.grow [b378,b325,b325,b325,b325,b325,b325,b325]],b322,b322,b322],b323,b323,b323,b323]
theorem ok15 : Reject 3 v15 := by
  refine validate 3 [] ?_ 48 v15.1 v15.2 t15 (by decide +kernel)
  simp

def v16 : Key := ([1,2,2,0,3,1,2,0,1,0,0],4)
def t16 : Trie :=
  .grow [.clash 4,.grow [.grow [.clash 1,.clash 3,.clash 5,.grow [.clash 2,.clash 3,.clash 5,b315,b316],b317],b318,b319,b319,b319],.grow [.grow [.clash 1,.clash 3,.clash 5,.grow [.clash 2,b320,.clash 5,b321,b321],b322],b323,b307,b323,b323],.grow [.grow [.clash 1,.clash 3,.clash 5,.grow [.clash 2,.grow [b324,b325,b325,b325,b325],.clash 5,.grow [b326,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325,b325]],b322],b323,.grow [b322,.clash 3,.clash 5,.grow [.grow [.clash 1,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325],.clash 5,.grow [b326,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325,b325]],b322],b323,b323],.grow [.grow [.clash 1,.clash 3,.clash 5,.grow [.clash 2,.grow [b324,b325,b325,b325,b325,b325],.clash 5,.grow [b326,b325,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325,b325,b325]],b322,b322],b323,.grow [b322,.clash 3,.clash 5,.grow [.grow [.clash 1,b325,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325,b325],.clash 5,.grow [b326,b325,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325,b325],.grow [b324,b325,b325,b325,b325,b325,b325]],b322,b322],b323,b323,b323]]
theorem ok16 : Reject 3 v16 := by
  refine validate 3 [] ?_ 48 v16.1 v16.2 t16 (by decide +kernel)
  simp

def v17 : Key := ([2,2,2,0,3,1,2,0,1,0,0],4)
def t17 : Trie :=
  .grow [.clash 4,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,.clash 3,b327,b328,b328],b329,.clash 5,b329,b329],b330],.clash 5,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,b331,b331,b331,b331],.grow [.clash 4,b332,b332,b332,b332],.clash 5,.grow [.clash 4,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332]],.grow [.grow [.clash 4,b333,b334,b333,b333,b333],.grow [.clash 4,b332,b332,b332,b332,b332],.clash 5,.grow [.clash 4,b332,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332,b332]]],.grow [.clash 2,.clash 3,.clash 5,b335,b330,b330]],.grow [b336,b337,.clash 5,b338,b336],.grow [.grow [.clash 1,.clash 3,.clash 5,b339,b340],.grow [b330,.clash 3,.clash 5,b339,b340],.clash 5,.grow [.grow [.clash 1,b341,.clash 5,b342,b342],.clash 3,.clash 5,.grow [.grow [.clash 1,b343,b344,b343,b343],b345,.clash 5,b345,b345],b340],.grow [b330,.clash 3,.clash 5,b339,b340,b340]],.grow [b346,b346,.clash 5,.grow [.grow [.clash 1,b347,.clash 5,b347,b347],.clash 3,.clash 5,.grow [.grow [.clash 1,b348,b348,b349,b349],b350,.clash 5,b350,b350],b351],b346],.grow [b346,b346,.clash 5,.grow [.grow [.clash 1,b347,.clash 5,b347,b347,b347],.clash 3,.clash 5,.grow [.grow [.clash 1,b348,b348,b349,b349,b349],b350,.clash 5,b350,b350,b350],b351,b351],b346,b346]],.grow [b352,b323,b353,b323,b323],b354,b354]
theorem ok17 : Reject 3 v17 := by
  refine validate 3 [] ?_ 48 v17.1 v17.2 t17 (by decide +kernel)
  simp

def v18 : Key := ([3,2,2,0,3,1,2,0,1,0,0],4)
def t18 : Trie :=
  .grow [.clash 4,.grow [.grow [.clash 1,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,.clash 3,b327,b327,b327],b329,b355,b329,b329],b356],.clash 5,.grow [.clash 2,.clash 3,.clash 5,.grow [.grow [.clash 4,b331,b331,b331,b331],.grow [.clash 4,b332,b332,b332,b332],b355,.grow [.clash 4,b332,b332,b332,b332],.grow [.clash 4,b332,b332,b332,b332,b332]],b357],.grow [.clash 2,.clash 3,.clash 5,b335,b356,b356]],.grow [b336,b337,.clash 5,b338,b336],.grow [.grow [.clash 1,.clash 3,.clash 5,.grow [.clash 2,b358,b359,b360,b358],b356],.grow [b330,.clash 3,.clash 5,.grow [b361,b362,b355,b362,b362],b356],.clash 5,.grow [.grow [.clash 1,b363,b364,b363,b363],.clash 3,.clash 5,.grow [.grow [.clash 1,b365,b366,b365,b365],b362,b355,b362,b362],b357],.grow [b330,.clash 3,.clash 5,.grow [b361,b362,b355,b362,b362,b362],b356,b356]],.grow [b346,b346,.clash 5,.grow [b367,.clash 3,.clash 5,.grow [.grow [.clash 1,b348,b348,b348,b348],b350,b355,b350,b350],b351],b346],.grow [b346,b346,.clash 5,.grow [b367,.clash 3,.clash 5,.grow [.grow [.clash 1,b348,b348,b348,b348,b348],b350,b355,b350,b350,b350],b351,b351],b346,b346]],.grow [.grow [.clash 1,b322,.clash 5,.grow [.clash 2,b368,.clash 5,b321,b321],b322],b323,b307,b323,b323],.grow [b369,b323,b370,b323,b323],.grow [.grow [.clash 1,b322,.clash 5,.grow [.clash 2,b357,.clash 5,.grow [.grow [.clash 4,.grow [.clash 2,b348,b371,.clash 7,b371,b371],b372,.grow [.clash 2,b348,b371,.clash 7,b371,b371],b372,b372],b325,b325,b325,b325,b325],b357,b357],b322,b322],b323,.grow [b322,b322,.clash 5,.grow [b373,b357,.clash 5,.grow [b374,b325,b325,b325,b325,b325],b357,b357],b322,b322],b323,b323,b323]]
theorem ok18 : Reject 3 v18 := by
  refine validate 3 [] ?_ 48 v18.1 v18.2 t18 (by decide +kernel)
  simp
end LeapsInBounds.Proofs.WeakTranslation
