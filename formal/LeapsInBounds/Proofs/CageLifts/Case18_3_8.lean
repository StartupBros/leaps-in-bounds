import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-6227548206457,-5983799068696),(-731066655894,-263204625480),(5490752831934,5714865724592)]

private def c0 : Price :=
  ⟨⟨100000000,[1,0,0],
    [[23140941,-74038,-711,23],[-7773189,-39240,-413,0],[1521731,12216,135,-1],[]],1278⟩,
    135,0,135,0,0,[]⟩

private def c1 : Price :=
  ⟨⟨1000000000,[-1,0,0],
    [[-231322518,741384,7979,-101],[77729226,392061,3888,-41],[-15216818,-122094,-1310,14],[]],-1277⟩,
    229,14,0,229,0,[]⟩

theorem exclude_18_3_8 : ¬ Excess G 18 3 8 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
