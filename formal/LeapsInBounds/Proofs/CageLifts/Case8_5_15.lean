import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-4720542087155,-4660990378977),(-3010743713883,-2846637102879),(-424331780769,-226201303391),(2360696688384,2497639930885),(4493871039915,4537238707870)]

private def c0 : Price :=
  ⟨⟨100000000000,[0,0,0,0,1],
    [[12197813957,16543853,29261,767],[6903435573,-6592042,13579,16],[2731875251,-5246351,6610,16],[796956052,-1929603,7481,16],[144505767,-386899,3007,16],[]],2726⟩,
    8353,16,0,871,0,[]⟩

private def c1 : Price :=
  ⟨⟨10000000000,[0,0,0,0,-1],
    [[-1219510894,-1651063,5545,0],[-690349275,658860,-1753,-17],[-273201730,523971,-1613,-10],[-79693725,193057,-624,-3],[-14447990,38785,-128,-1],[]],-2725⟩,
    0,0,0,0,0,[]⟩

theorem exclude_8_5_15 : ¬ Excess G 8 5 15 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
