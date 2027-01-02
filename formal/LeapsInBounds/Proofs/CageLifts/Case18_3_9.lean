import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6241804539156,-5967452018903),(-760632680799,-234059961489),(5475864500643,5728084699705)]

private def c0 : Price :=
  ⟨⟨1000000000,[2,1,0],
    [[937224492,-1079735,-4496,114],[-170170551,57003,-7863,0],[1222364,219825,408,-25],[]],5191⟩,
    408,0,408,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000,[-2,-1,0],
    [[-937121518,1080201,4801,-140],[170170410,-57140,7847,0],[-1222240,-219804,-397,24],[]],-5190⟩,
    479,24,41,438,0,[]⟩

theorem exclude_18_3_9 : ¬ Excess G 18 3 9 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
