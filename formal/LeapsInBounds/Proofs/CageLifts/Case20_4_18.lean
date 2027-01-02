import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-7242755564763,-7178427810915),(-3151406358398,-2991027021914),(2275430344026,2427071098641),(6902763070672,6958352242651)]

private def c0 : Price :=
  ⟨⟨100000000000,[1,0,0,0],
    [[13246754347,13642334,-24977,-48],[-4785278226,2843963,-4653,-9],[1109538775,-1333445,2452,5],[-178642329,266075,-510,-1],[]],19194⟩,
    818,5,0,0,817,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000000,[-1,0,0,0],
    [[-132465627966,-136429058,254391,737],[47852755897,-28437668,45070,7],[-11095381991,13334040,-24201,-31],[1786422393,-2660688,5046,7],[]],-19193⟩,
    7153,7,0,2107,7152,[]⟩

theorem exclude_20_4_18 : ¬ Excess G 20 4 18 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
