import LeapsInBounds.Proofs.Zarankiewicz18.Facts
import LeapsInBounds.Proofs.Zarankiewicz18.Tab11
import LeapsInBounds.Proofs.Zarankiewicz18.Tree112

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! In a matrix of weight 201, eleven points of a line of degree at most 13 carry load at most 122. -/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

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

namespace K11
noncomputable def fd : Nat → Nat := look 20 fp fT
noncomputable def S (x : Nat) : Nat := sigA N4 x o4
noncomputable def n (r : Nat) : Nat := rows.getD r 0
noncomputable def ft : Nat → Nat := look 8 tp tT
noncomputable def gt (G : Nat) : Nat := look 8 gp gT (Nat.xor G (Nat.sub G 1))
noncomputable def Y : Nat → Nat := look 17 yp yT
/-- Flags the pairs of columns with at least four common rows in `J`. -/
noncomputable def test (W2 J : Nat) : Nat :=
  force (Nat.land W2 (Nat.mul J o2)) fun x =>
  force (Nat.sub x (Nat.land (Nat.shiftRight x 1) m1)) fun x =>
  force (Nat.add (Nat.land x m2) (Nat.land (Nat.shiftRight x 2) m2)) fun x =>
  force (Nat.land (Nat.add x (Nat.shiftRight x 4)) m4) fun x =>
  Nat.land (Nat.add (Nat.land (Nat.add x (Nat.add (Nat.shiftRight x 8) (Nat.shiftRight x 16))) m5) c28) c32
noncomputable def lf : Nat → List Nat → Bool := leaf n 24 ft gt N1 o1 N3 o3 N2 o2 full Y test 201 112 13

theorem sgEq : sg4 11 l4 = S := by
  have a : N4 = (List.range 11).map (avoid 1 l4) := by decide +kernel
  have b : o4 = pack 1 (l4.map fun _ => 1) := by decide +kernel
  funext x; unfold sg4 S; rw [← a, ← b]
theorem four : (l4.all fun T => Nat.ble 4 (bits 11 T)) = true := by decide +kernel
theorem len : l4.length = 330 := by decide +kernel
theorem tab : tabOk (340+1) 11 ((heavyList 11).map (hsig S 330 11)) (heavyList 11) hP hR hH hX 340 = true := by decide +kernel
theorem ord : desc 11 (heavyList 11) = true := by decide +kernel
theorem chain : chainOk S 330 11 [p6,p5,p4,p3,p2,p1,p0] 0 = true := by decide +kernel
theorem e3 : N3 = (List.range 11).map (avoid 24 l3) := by decide +kernel
theorem e3' : o3 = pack 24 (l3.map fun _ => 1) := by decide +kernel
theorem e2 : N2 = (List.range 11).map (avoid 24 l2) := by decide +kernel
theorem e2' : o2 = pack 24 (l2.map fun _ => 1) := by decide +kernel
theorem c3 : ∀ T ∈ l3, ((List.range 11).filter fun j => T.testBit j).length = 3 := by decide +kernel
theorem c2 : ∀ T ∈ l2, ((List.range 11).filter fun j => T.testBit j).length = 2 := by decide +kernel
theorem rowsEq : rows = (List.range 17).map fun r => 2^64 * has 17 11 r := by decide +kernel
theorem fullEq : full = 2^64 * (2^nsub 17 11 - 1) := by decide +kernel
theorem nEq (r : Nat) (h : r < 17) (i : Nat) (hi : i < (subs 17 11).length) : (n r).testBit (i+64) = (subs 17 11)[i].testBit r := by
  have : n r = 2^64 * has 17 11 r := by unfold n; rw [rowsEq]; simp [List.getD_eq_getElem?_getD, h]
  rw [this, Nat.testBit_two_pow_mul]; simpa using (has_bit 17 11 r).2 i hi
theorem fullBit (i : Nat) (hi : i < (subs 17 11).length) : full.testBit (i+64) = true := by
  rw [nsub_eq] at hi; rw [fullEq, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simpa using hi
end K11
end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
