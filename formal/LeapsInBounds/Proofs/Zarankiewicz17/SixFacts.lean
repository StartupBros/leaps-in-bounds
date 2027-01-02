import LeapsInBounds.Proofs.Zarankiewicz17.Search6
import LeapsInBounds.Proofs.Zarankiewicz17.GroupTab
import LeapsInBounds.Proofs.Zarankiewicz17.RowFacts
import LeapsInBounds.Proofs.Zarankiewicz17.Facts1011

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! The tables and leaf checks of the grouped search for z(17;4) ≤ 180. -/
namespace Karp
open Z17 Z17Core Z17Core.Rect
set_option maxRecDepth 100000

theorem layer_asc (k s : Nat) : (layer k s).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range

def fours (sg : Nat → Nat) (q4 : Nat → Nat → Nat) (l : List Nat) : Bool := l.all fun x => (List.range 15).all fun j => (sg x).testBit (q4 x j)
theorem fours_sound {sg : Nat → Nat} {q4 : Nat → Nat → Nat} {k : Nat} (h : fours sg q4 (layer k 6) = true) :
    ∀ x, x < 2^k → bits k x = 6 → ∀ j < 15, (sg x).testBit (q4 x j) = true := fun x hx b j hj =>
  List.all_eq_true.mp (List.all_eq_true.mp h x (mem_layer.mpr ⟨hx, b⟩)) j (List.mem_range.mpr hj)

namespace K10
noncomputable def wd (x : Nat) : Nat := sigA NW x oW
noncomputable def tx (v : Nat) : Nat := Nat.mod (Nat.shiftRight xT (Nat.mul 9 (Nat.mod v xp))) 512
noncomputable def st (v : Nat) : Nat := Nat.mod (Nat.shiftRight sT (Nat.mul 9 v)) 512
noncomputable def q4 (x j : Nat) : Nat := Nat.mod (Nat.shiftRight qT (Nat.mul 9 (Nat.add (Nat.mul 15 (st x)) j))) 512
noncomputable def leaf : Nat → List Nat → Bool := fun d a =>
  cond (Nat.beq d 0) (cond (C10.lf 1 [4,3,2,1,0,8] a) true (C10.lf10 8 [0] a))
    (cond (Nat.beq d 1) (C10.lf 0 [4,3,2,1,0,8] a) false)
noncomputable def go : Nat → Bool := lightG S wd q4 10 210 (210+1) (2^(210+1)) fd tx st [40,24,16,12,9,7,5,4,3,2] 99 leaf p6 [p5,p4,p3,p2,p1,p0]
noncomputable def six (go : Nat → Bool) (tr : T6) (code : Nat) : Bool := sixF S 10 14 210 (219+1) sP sR sH sX p6.n 99 go tr code
theorem nw : NW = (List.range 10).map (avoid 64 l4) := by decide +kernel
theorem ow : oW = pack 64 (l4.map fun _ => 1) := by decide +kernel
theorem hwd (x b : Nat) (h : (wd x).testBit b = true) : b % 64 = 0 ∧ (S x).testBit (b/64) = true := by
  rw [← sgEq]; exact wide nw ow x b h
theorem qOk : fours S q4 (layer 10 6) = true := by decide +kernel
theorem sTab : tabOk (219+1) 10 ((layer 10 6).reverse.map (hsig S 210 10)) (layer 10 6).reverse sP sR sH sX 219 = true := by decide +kernel
theorem sOrd : desc 10 (layer 10 6).reverse = true := by decide +kernel
theorem sLen : (layer 10 6).reverse.length = p6.n := by decide +kernel
end K10

namespace K11
noncomputable def wd (x : Nat) : Nat := sigA NW x oW
noncomputable def tx (v : Nat) : Nat := Nat.mod (Nat.shiftRight xT (Nat.mul 9 (Nat.mod v xp))) 512
noncomputable def st (v : Nat) : Nat := Nat.mod (Nat.shiftRight sT (Nat.mul 9 v)) 512
noncomputable def q4 (x j : Nat) : Nat := Nat.mod (Nat.shiftRight qT (Nat.mul 9 (Nat.add (Nat.mul 15 (st x)) j))) 512
noncomputable def leaf : Nat → List Nat → Bool := fun d a => cond (Nat.beq d 0) (C11.lf 3 [4,3,2,1,0,8,16] a) false
noncomputable def go : Nat → Bool := lightG S wd q4 11 330 (330+1) (2^(330+1)) fd tx st [40,24,16,12,9,7,5,4,3,2] 106 leaf p6 [p5,p4,p3,p2,p1,p0]
noncomputable def six (go : Nat → Bool) (tr : T6) (code : Nat) : Bool := sixF S 11 15 330 (340+1) sP sR sH sX p6.n 106 go tr code
theorem nw : NW = (List.range 11).map (avoid 64 l4) := by decide +kernel
theorem ow : oW = pack 64 (l4.map fun _ => 1) := by decide +kernel
theorem hwd (x b : Nat) (h : (wd x).testBit b = true) : b % 64 = 0 ∧ (S x).testBit (b/64) = true := by
  rw [← sgEq]; exact wide nw ow x b h
theorem qOk : fours S q4 (layer 11 6) = true := by decide +kernel
theorem sTab : tabOk (340+1) 11 ((layer 11 6).reverse.map (hsig S 330 11)) (layer 11 6).reverse sP sR sH sX 340 = true := by decide +kernel
theorem sOrd : desc 11 (layer 11 6).reverse = true := by decide +kernel
theorem sLen : (layer 11 6).reverse.length = p6.n := by decide +kernel
end K11
end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
