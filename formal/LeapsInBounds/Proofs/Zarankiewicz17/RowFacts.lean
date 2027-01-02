import LeapsInBounds.Proofs.Zarankiewicz17.CoreCheck
import LeapsInBounds.Proofs.Zarankiewicz17.RowTab

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-! The tables of `core` for 16 rows (both `subs 16 11` and `subs 16 10`). -/
namespace Karp
open Z17 Z17Core Z17Core.Rect

/-- Check `f` against `subs n k`, whose elements start at number `o` and are shifted by `a`. -/
def chk (f : Nat → Nat) : Nat → Nat → Nat → Nat → Bool
  | _, 0, o, a => Nat.beq (f (Nat.sub (Nat.pow 2 (Nat.add o 65)) 18446744073709551616)) a
  | 0, _+1, _, _ => true
  | n+1, k+1, o, a => cond (chk f n (k+1) o a) (chk f n k (Nat.add o (nsub n (k+1))) (Nat.add a (Nat.pow 2 n))) false

theorem chk_sound {f : Nat → Nat} : ∀ n k o a, chk f n k o a = true → ∀ i (h : i < (subs n k).length), f (2^(o+i+65) - 2^64) = a + (subs n k)[i] := by
  intro n
  induction n with
  | zero =>
    intro k o a h i hi
    cases k with
    | zero => simp [subs] at hi; subst hi; simpa [subs] using Nat.eq_of_beq_eq_true h
    | succ k => simp [subs] at hi
  | succ n ih =>
    intro k o a h i hi
    cases k with
    | zero => simp [subs] at hi; subst hi; simpa [subs] using Nat.eq_of_beq_eq_true h
    | succ k =>
      obtain ⟨h1, h2⟩ := cond_and h
      simp only [subs]
      by_cases lt : i < nsub n (k+1)
      · rw [List.getElem_append_left (by rw [nsub_eq]; exact lt)]
        exact ih (k+1) o a h1 i _
      · rw [List.getElem_append_right (by rw [nsub_eq]; omega), List.getElem_map]
        have len : (subs (n+1) (k+1)).length = nsub n (k+1) + nsub n k := by rw [nsub_eq]; rfl
        have := ih k (o + nsub n (k+1)) (a + 2^n) h2 (i - nsub n (k+1)) (by rw [nsub_eq]; omega)
        rw [show o + nsub n (k+1) + (i - nsub n (k+1)) = o + i by omega] at this
        simp only [nsub_eq]; rw [this, Nat.add_assoc]

namespace Rows
noncomputable def n (r : Nat) : Nat := rows.getD r 0
noncomputable def Y (v : Nat) : Nat := Nat.mod (Nat.shiftRight yT (Nat.mul 16 (Nat.mod v yp))) 65536
noncomputable def all : Nat := Nat.add full 18446744073709551615
theorem rowsEq : ∀ r < 16, Nat.shiftRight (n r) 64 = has 16 11 r := by decide +kernel
theorem fullEq : full = 2^64 * (2^nsub 16 11 - 1) := by decide +kernel
theorem nEq (r : Nat) (h : r < 16) (i : Nat) (hi : i < (subs 16 11).length) : (n r).testBit (i+64) = (subs 16 11)[i].testBit r := by
  have e : (n r >>> 64).testBit i = (has 16 11 r).testBit i := by rw [show n r >>> 64 = has 16 11 r from rowsEq r h]
  rw [Nat.testBit_shiftRight, Nat.add_comm] at e; rw [e]; exact (has_bit 16 11 r).2 i hi
theorem fullBit (i : Nat) (hi : i < (subs 16 11).length) : full.testBit (i+64) = true := by
  rw [nsub_eq] at hi; rw [fullEq, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simpa using hi
theorem allBit (i : Nat) (hi : i < (subs 16 11).length) : all.testBit (i+64) = true := by
  have e : all = 2^(64 + nsub 16 11) - 1 := by decide +kernel
  rw [nsub_eq] at hi; rw [e, Nat.testBit_two_pow_sub_one]; simpa using (by omega : i + 64 < 64 + nsub 16 11)
theorem yOk : chk Y 16 11 0 0 = true := by decide +kernel
theorem yEq (i : Nat) (h : i < (subs 16 11).length) : Y (2^(i+65) - 2^64) = (subs 16 11)[i] := by
  have := chk_sound 16 11 0 0 yOk i h; rwa [Nat.zero_add, Nat.zero_add] at this
end Rows

namespace Rows10
noncomputable def n (r : Nat) : Nat := rows.getD r 0
noncomputable def Y (v : Nat) : Nat := Nat.mod (Nat.shiftRight yT (Nat.mul 16 (Nat.mod v yp))) 65536
noncomputable def all : Nat := Nat.add full 18446744073709551615
theorem rowsEq : ∀ r < 16, Nat.shiftRight (n r) 64 = has 16 10 r := by decide +kernel
theorem fullEq : full = 2^64 * (2^nsub 16 10 - 1) := by decide +kernel
theorem nEq (r : Nat) (h : r < 16) (i : Nat) (hi : i < (subs 16 10).length) : (n r).testBit (i+64) = (subs 16 10)[i].testBit r := by
  have e : (n r >>> 64).testBit i = (has 16 10 r).testBit i := by rw [show n r >>> 64 = has 16 10 r from rowsEq r h]
  rw [Nat.testBit_shiftRight, Nat.add_comm] at e; rw [e]; exact (has_bit 16 10 r).2 i hi
theorem fullBit (i : Nat) (hi : i < (subs 16 10).length) : full.testBit (i+64) = true := by
  rw [nsub_eq] at hi; rw [fullEq, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simpa using hi
theorem allBit (i : Nat) (hi : i < (subs 16 10).length) : all.testBit (i+64) = true := by
  have e : all = 2^(64 + nsub 16 10) - 1 := by decide +kernel
  rw [nsub_eq] at hi; rw [e, Nat.testBit_two_pow_sub_one]; simpa using (by omega : i + 64 < 64 + nsub 16 10)
theorem yOk : chk Y 16 10 0 0 = true := by decide +kernel
theorem yEq (i : Nat) (h : i < (subs 16 10).length) : Y (2^(i+65) - 2^64) = (subs 16 10)[i] := by
  have := chk_sound 16 10 0 0 yOk i h; rwa [Nat.zero_add, Nat.zero_add] at this
end Rows10

namespace C11
noncomputable def ft (v : Nat) : Nat := Nat.mod (Nat.shiftRight tT (Nat.mul 8 (Nat.mod v tp))) 256
noncomputable def gt (G : Nat) : Nat := Nat.mod (Nat.shiftRight gT (Nat.mul 8 (Nat.mod (Nat.xor G (Nat.sub G 1)) gp))) 256
noncomputable def lf (room : Nat) (plan : List Nat) : List Nat → Bool := core Rows.n ft gt Rows.Y N1 o1 N3 o3 N2 o2 Rows.full Rows.all q2 q3 plan room
theorem e3 : N3 = (List.range 11).map (avoid 32 l3) := by decide +kernel
theorem e3' : o3 = pack 32 (l3.map fun _ => 1) := by decide +kernel
theorem e2 : N2 = (List.range 11).map (avoid 32 l2) := by decide +kernel
theorem e2' : o2 = pack 32 (l2.map fun _ => 1) := by decide +kernel
theorem c3 : ∀ T ∈ l3, ((List.range 11).filter fun j => T.testBit j).length = 3 := by decide +kernel
theorem c2 : ∀ T ∈ l2, ((List.range 11).filter fun j => T.testBit j).length = 2 := by decide +kernel
end C11

namespace C10
noncomputable def ft (v : Nat) : Nat := Nat.mod (Nat.shiftRight tT (Nat.mul 8 (Nat.mod v tp))) 256
noncomputable def gt (G : Nat) : Nat := Nat.mod (Nat.shiftRight gT (Nat.mul 8 (Nat.mod (Nat.xor G (Nat.sub G 1)) gp))) 256
noncomputable def lf (room : Nat) (plan : List Nat) : List Nat → Bool := core Rows.n ft gt Rows.Y N1 o1 N3 o3 N2 o2 Rows.full Rows.all q2 q3 plan room
noncomputable def lf10 (room : Nat) (plan : List Nat) : List Nat → Bool := core Rows10.n ft gt Rows10.Y N1 o1 N3 o3 N2 o2 Rows10.full Rows10.all q2 q3 plan room
theorem e3 : N3 = (List.range 10).map (avoid 32 l3) := by decide +kernel
theorem e3' : o3 = pack 32 (l3.map fun _ => 1) := by decide +kernel
theorem e2 : N2 = (List.range 10).map (avoid 32 l2) := by decide +kernel
theorem e2' : o2 = pack 32 (l2.map fun _ => 1) := by decide +kernel
theorem c3 : ∀ T ∈ l3, ((List.range 10).filter fun j => T.testBit j).length = 3 := by decide +kernel
theorem c2 : ∀ T ∈ l2, ((List.range 10).filter fun j => T.testBit j).length = 2 := by decide +kernel
end C10
end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
