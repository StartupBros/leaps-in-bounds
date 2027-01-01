import LeapsInBounds.Proofs.Zarankiewicz18.LightsC

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! In a matrix of weight 201, eleven points on a line of degree at most 13 carry load at most 122. -/
namespace Karp.K11
open Z18 Z18Eq196 Z18Eq196.Rect
theorem tree : hv 11 15 330 (340+1) 160 A112.front A112.count hP hR hH hX A112.tree
    (next hP hR hH (2^330 * (2^(11-1)-1)) ((340+1)*((heavyList 11).length+1))) 17 112 (2^(11-1)-1) 0 0 1 1 = true := by decide +kernel

theorem cap11 (M : Square) (free : Free M) (hW : weight M = 201) (a : I) (hd : deg M a ≤ 13) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) (lc : cs.length = 11) : (cs.map (deg (tr M))).sum ≤ 122 := by
  have s : ∀ x, S x < 2^330 := fun x => by rw [← sgEq, ← len]; exact sg4_lt _ _ x
  have := search_cap (k := 11) (w := 15) (q := 330) (m := 340) (need := 112) (l4 := l4) (hs := heavyList 11) (six := p6) (rest := [p5,p4,p3,p2,p1,p0])
    (fd := fd) (leaf := lf) (tree := A112.tree) (W := 160) (F := A112.front) (cnt := A112.count) (P := hP) (R := hR) (H := hH) (X := hX)
    len (by decide) (by decide) rfl (fun T hT => Nat.le_of_ble_eq_true (List.all_eq_true.mp four T hT))
    (by rw [sgEq]; exact tabOk_sound tab (fun x hx => hsig_lt (s x) (heavy_lt hx) (by decide)) (fun x hx => heavy_lt hx))
    (desc_sound _ ord) (fun x hx h => mem_heavy hx h) (by rw [sgEq]; exact chainOk_sound s _ _ chain) (by decide) (by decide) tree
    (by
      rw [sgEq]; intro f hf
      have : A112.count = 350 := rfl
      by_cases h1 : f < 64
      · exact upto_sound 64 0 lightsA f (by omega) (by omega)
      by_cases h2 : f < 164
      · exact upto_sound 100 64 lightsB f (by omega) (by omega)
      · exact upto_sound 186 164 lightsC f (by omega) (by omega))
    free hc hit lc (by
      intro r c d pc pr wd h
      have nc := pc.symm.nodup hc
      have nr := (List.nodup_cons.mp (pr.symm.nodup distinct)).2
      have lr : r.length = 17 := by have := pr.length_eq; simp [ids] at this; omega
      obtain ⟨os, po, no⟩ := split_cols nc
      have lo : os.length = 7 := by
        have := po.length_eq; rw [List.length_append, pc.length_eq, lc] at this; simp [ids] at this; omega
      have l := leaf_sound (w := 24) (k := 11) (by decide) nEq fullBit e3 e3' e2 e2' c3 c2 free lr nr (pc.length_eq.trans lc) no h
      have t := outside_total pr po (fun j hj => hit j (pc.subset hj))
      have e := load_eq (M := M) (.refl c) pr (fun j hj => hit j (pc.subset hj))
      rw [pc.length_eq, lc] at e t
      rw [lo] at l; rw [hW] at t; omega)
  omega
end Karp.K11
end LeapsInBounds.Proofs.Zarankiewicz18
