import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5572159406032,-5489510157735),(-2532087753486,-2329280947020),(1618979153580,1807509311524),(5214088599697,5282461199472)]

private def c0 : Price :=
  ⟨⟨1000000000,[1,0,0,0],
    [[134217856,405372,-2269,-13],[-62221141,112772,-568,-4],[18714486,-68485,386,2],[-4129869,18877,-111,-1],[]],2364⟩,
    129,2,0,0,129,[]⟩

private def c1 : Price :=
  ⟨⟨10000000000,[-1,0,0,0],
    [[-1341880301,-4054903,23438,203],[622208512,-1127208,5397,5],[-187144073,684714,-3787,-15],[41298521,-188742,1094,5],[]],-2363⟩,
    1487,5,0,391,1486,[]⟩

theorem exclude_12_4_10 : ¬ Excess G 12 4 10 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
