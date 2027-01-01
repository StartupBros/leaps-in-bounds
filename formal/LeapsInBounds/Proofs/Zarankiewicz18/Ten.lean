import LeapsInBounds.Proofs.Zarankiewicz18.Facts
import LeapsInBounds.Proofs.Zarankiewicz18.Tab10

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! No 17 by 10 core of weight 107. -/
namespace Karp.K10
open Z18 Z18Eq196 Z18Eq196.Rect
noncomputable def fd : Nat → Nat := look 20 fp fT
noncomputable def S (x : Nat) : Nat := sigA N4 x o4
theorem sgEq : sg4 10 l4 = S := by
  have a : N4 = (List.range 10).map (avoid 1 l4) := by decide +kernel
  have b : o4 = pack 1 (l4.map fun _ => 1) := by decide +kernel
  funext x; unfold sg4 S; rw [← a, ← b]
theorem four : (l4.all fun T => Nat.ble 4 (bits 10 T)) = true := by decide +kernel
theorem len : l4.length = 210 := by decide +kernel
theorem tab : tabOk (219+1) 10 ((heavyList 10).map (hsig S 210 10)) (heavyList 10) hP hR hH hX 219 = true := by decide +kernel
theorem ord : desc 10 (heavyList 10) = true := by decide +kernel
theorem chain : chainOk S 210 10 [p6,p5,p4,p3,p2,p1,p0] 0 = true := by decide +kernel
theorem tree : hv 10 14 210 (219+1) 160 B107.front B107.count hP hR hH hX B107.tree
    (next hP hR hH (2^210 * (2^(10-1)-1)) ((219+1)*((heavyList 10).length+1))) 17 107 (2^(10-1)-1) 0 0 1 1 = true := by decide +kernel
-- three parts, because the kernel frees its cache between theorems
set_option maxRecDepth 100000 in
theorem lightsA : upto (fun f => light S 10 210 (210+1) (2^(210+1)) fd 107 (fun _ _ => false) p6 [p5,p4,p3,p2,p1,p0]
    (fld 160 B107.front f)) 15 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lightsB : upto (fun f => light S 10 210 (210+1) (2^(210+1)) fd 107 (fun _ _ => false) p6 [p5,p4,p3,p2,p1,p0]
    (fld 160 B107.front f)) 5 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem lightsC : upto (fun f => light S 10 210 (210+1) (2^(210+1)) fd 107 (fun _ _ => false) p6 [p5,p4,p3,p2,p1,p0]
    (fld 160 B107.front f)) 5 20 = true := by decide +kernel

theorem cap10 (M : Square) (free : Free M) (a : I) (cs : List I) (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true)
    (lc : cs.length = 10) : (cs.map (deg (tr M))).sum ≤ 116 := by
  have s : ∀ x, S x < 2^210 := fun x => by rw [← sgEq, ← len]; exact sg4_lt _ _ x
  have := search_cap (k := 10) (w := 14) (q := 210) (m := 219) (fd := fd) (need := 107) (l4 := l4) (hs := heavyList 10) (six := p6) (rest := [p5,p4,p3,p2,p1,p0])
    (leaf := fun _ _ => false) (tree := B107.tree) (W := 160) (F := B107.front) (cnt := B107.count) (P := hP) (R := hR) (H := hH) (X := hX)
    len (by decide) (by decide) rfl (fun T hT => Nat.le_of_ble_eq_true (List.all_eq_true.mp four T hT))
    (by rw [sgEq]; exact tabOk_sound tab (fun x hx => hsig_lt (s x) (heavy_lt hx) (by decide)) (fun x hx => heavy_lt hx))
    (desc_sound _ ord) (fun x hx h => mem_heavy hx h) (by rw [sgEq]; exact chainOk_sound s _ _ chain) (by decide) (by decide) tree
    (by
      rw [sgEq]
      intro f hf
      have : B107.count = 25 := rfl
      by_cases h1 : f < 15
      · exact upto_sound 15 0 lightsA f (by omega) (by omega)
      by_cases h2 : f < 20
      · exact upto_sound 5 15 lightsB f (by omega) (by omega)
      · exact upto_sound 5 20 lightsC f (by omega) (by omega))
    free hc hit lc (fun _ _ _ _ _ _ h => by simp at h)
  omega
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz18
