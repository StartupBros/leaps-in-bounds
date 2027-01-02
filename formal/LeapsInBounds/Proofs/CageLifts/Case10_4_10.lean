import LeapsInBounds.Proofs.CageLifts.Rules
namespace LeapsInBounds.Proofs.CageLifts
open SimpleGraph LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.RegularWindow
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.CageWindowThree
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w : List (ℤ × ℤ) := [(-5077157686184,-4964537733743),(-2373278069618,-2098841824007),(1393029570621,1646252044992),(4691563758369,4782969939570)]

private def c0 : Price :=
  ⟨⟨1000000000,[1,0,0,0],
    [[135422492,600341,-4092,59],[-68602160,187937,-1308,0],[22615670,-124535,977,0],[-5623257,38908,-382,-7],[]],1116⟩,
    977,0,0,0,0,[]⟩

private theorem pass0 : priceOK 10 4 10 8211 1000000000000 w c0 = true := by decide +kernel

private def c1 : Price :=
  ⟨⟨100000000,[-1,0,0,0],
    [[-13530499,-60276,571,11],[6860049,-18763,113,-2],[-2261554,12451,-97,0],[562266,-3882,32,0],[]],-1114⟩,
    41,0,0,9,0,[]⟩

private theorem pass1 : priceOK 10 4 10 8211 1000000000000 w c1 = true := by decide +kernel

private def c2 : Price :=
  ⟨⟨100000000,[0,1,0,0],
    [[32655994,-76167,479,13],[-7168687,-75131,-374,0],[-1694297,16423,-55,0],[1370089,1898,85,-1],[]],2673⟩,
    85,0,0,0,0,[]⟩

private theorem pass2 : priceOK 10 4 10 8211 1000000000000 w c2 = true := by decide +kernel

private def c3 : Price :=
  ⟨⟨1000000000,[0,-1,0,0],
    [[-326380172,759808,-2629,58],[71681315,751805,3188,-84],[16944030,-164256,639,7],[-13700787,-19039,-840,7],[]],-2670⟩,
    1149,7,0,255,0,[]⟩

private theorem pass3 : priceOK 10 4 10 8211 1000000000000 w c3 = true := by decide +kernel

private def c4 : Price :=
  ⟨⟨1000000000,[0,0,1,0],
    [[354259745,-152863,3447,-4],[52660826,790500,3492,-55],[-31876471,72723,-1078,-1],[-12645079,-34593,-688,4],[]],2921⟩,
    0,4,0,437,0,[]⟩

private theorem pass4 : priceOK 10 4 10 8211 1000000000000 w c4 = true := by decide +kernel

private def c5 : Price :=
  ⟨⟨1000000000,[0,0,-1,0],
    [[-354104245,152854,-825,1],[-52661430,-789898,-3551,6],[31874713,-72806,898,6],[12645144,34446,694,6],[]],-2919⟩,
    898,6,0,0,0,[]⟩

private theorem pass5 : priceOK 10 4 10 8211 1000000000000 w c5 = true := by decide +kernel

private def c6 : Price :=
  ⟨⟨100000000,[0,0,0,1],
    [[18400283,31191,-162,2],[8762524,-22703,126,0],[2620437,-11238,69,0],[456692,-2325,17,0],[]],1504⟩,
    81,0,0,6,0,[]⟩

private theorem pass6 : priceOK 10 4 10 8211 1000000000000 w c6 = true := by decide +kernel

private def c7 : Price :=
  ⟨⟨100000000,[0,0,0,-1],
    [[-18383204,-31243,211,0],[-8762540,22714,-128,-2],[-2620439,11241,-69,-1],[-456675,2323,-15,0],[]],-1502⟩,
    0,0,0,0,0,[]⟩

private theorem pass7 : priceOK 10 4 10 8211 1000000000000 w c7 = true := by decide +kernel

private def c8 : Price :=
  ⟨⟨1000000000,[1,1,-1,0],
    [[107652634,-4801,-740,-133],[-192944279,-1353776,-8085,5],[37546277,-33503,1199,5],[20723236,92227,1199,5],[]],867⟩,
    1199,5,0,0,0,[]⟩

private theorem pass8 : priceOK 10 4 10 8211 1000000000000 w c8 = true := by decide +kernel

private theorem out :
    noPoint (([c0,c1,c2,c3,c4,c5,c6,c7,c8].map Price.base).map fun c => (c.w,c.limit))
      [(1115,1115),(2671,2672),(2920,2920),(1503,1503)] 8210 [] = true := by decide +kernel

theorem exclude_10_4_10 : ¬ Excess G 10 4 10 :=
  by_many 1000000000000 w [c0,c1,c2,c3,c4,c5,c6,c7,c8]
    [(1115,1115),(2671,2672),(2920,2920),(1503,1503)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,by simp⟩)
    out

end LeapsInBounds.Proofs.CageLifts
