import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-7239270508250,-7182093982235),(-3142549027449,-2999999999998),(2283944484121,2418727511787),(6905915497898,6955326024126)]

private def c0 : Price :=
  ⟨⟨1000000000000,[-1,0,1,0],
    [[231680321662,-198439578,443275,620],[90461413883,98036706,183985,-394],[-25209359562,22676210,-49101,-65],[-2424720584,-5164593,-6967,27],[]],33576⟩,
    3085,27,0,10050,3083,[]⟩

private def c1 : Price :=
  ⟨⟨100000000000,[1,0,-1,0],
    [[-23167666679,19843634,-42675,-160],[-9046133802,-9803918,-17965,0],[2520937904,-2267671,5021,0],[242472237,516450,707,-4],[]],-33575⟩,
    1005,0,0,0,1004,[]⟩

theorem exclude_20_4_16 : ¬ Excess G 20 4 16 :=
  by_pair 1000000000000 w c0 c1 (by decide +kernel)

end LeapsInBounds.Proofs.CageLifts
