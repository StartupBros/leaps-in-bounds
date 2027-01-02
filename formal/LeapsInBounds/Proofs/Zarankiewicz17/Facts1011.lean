import LeapsInBounds.Proofs.Zarankiewicz17.Facts
import LeapsInBounds.Proofs.Zarankiewicz17.Tab

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! Soundness facts for the width-10 and width-11 search tables. -/
namespace Karp
open Z17 Z17Core Z17Core.Rect

theorem load_eq {M : Square} {a : I} {cs c r : List I} (pc : c.Perm cs) (q : (a::r).Perm ids) (hit : ∀ j ∈ cs, M a j = true) :
    wt cs.length (encode M r c) + cs.length = (cs.map (deg (tr M))).sum := by
  have t : (cs.map (deg (tr M))).sum = tot ids (fun i => (cs.filter (M i)).length) := swapCount cs ids (tr M)
  have s := permSum (q.symm.map (fun i => (cs.filter (M i)).length))
  rw [t]; unfold wt; rw [← pc.length_eq,encodeTotal]
  have eq : (fun i => (c.filter (M i)).length) = (fun i => (cs.filter (M i)).length) :=
    funext fun i => (pc.filter (M i)).length_eq
  rw [eq,pc.length_eq]
  simp only [List.map_cons,List.sum_cons,List.filter_eq_self.mpr hit] at s
  exact (Nat.add_comm _ _).trans s.symm

namespace K10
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
end K10

namespace K11
noncomputable def fd : Nat → Nat := look 20 fp fT
noncomputable def S (x : Nat) : Nat := sigA N4 x o4
theorem sgEq : sg4 11 l4 = S := by
  have a : N4 = (List.range 11).map (avoid 1 l4) := by decide +kernel
  have b : o4 = pack 1 (l4.map fun _ => 1) := by decide +kernel
  funext x; unfold sg4 S; rw [← a, ← b]
theorem four : (l4.all fun T => Nat.ble 4 (bits 11 T)) = true := by decide +kernel
theorem len : l4.length = 330 := by decide +kernel
theorem tab : tabOk (340+1) 11 ((heavyList 11).map (hsig S 330 11)) (heavyList 11) hP hR hH hX 340 = true := by decide +kernel
theorem ord : desc 11 (heavyList 11) = true := by decide +kernel
theorem chain : chainOk S 330 11 [p6,p5,p4,p3,p2,p1,p0] 0 = true := by decide +kernel
end K11
end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
