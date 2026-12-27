module

public import LeapsInBounds.Proofs.BookRamsey616.Verifier

@[expose] public section

/-!
Each block supplies integer multipliers for one labelled type. Read the
printable bytes starting at #, skipping the backslash, as base-45 digits.
An index ≥ 45 marks a nonfinal digit. Signed values alternate 0, -1, 1, ...
Each item starts with a tag, an index and a multiplier. Tags 0–17
give linear terms, 18–35 products, 36 the class size equality and
37 a square followed by its signed vector of length 2^(t+1).
Short chunks limit the cost of reducing string literals in the kernel.
The decoded items are ordinary inputs to the verifier. Its soundness does
not depend on the encoding.
-/

namespace LeapsInBounds.Proofs.BookRamsey616
open Flags

def numbers : List UInt8 → ℕ → List ℕ
  | [], _ => []
  | b :: bs, a =>
    let d := b.toNat - (if b.toNat < 92 then 35 else 36)
    if d < 45 then (45*a + d) :: numbers bs 0 else numbers bs (45*a + d - 45)

def signed (n : ℕ) : ℤ :=
  if n % 2 = 0 then ↑(n / 2) else -↑(n / 2 + 1)

def con (n : ℕ) : Con :=
  let i := n % 3
  match n / 3 with
  | 0 => .deg i
  | 1 => .mindeg i
  | 2 => .rootred i
  | 3 => .rootblue i
  | 4 => .red (i / 2) (min 2 (i+1))
  | _ => .blue (i / 2) (min 2 (i+1))

def readItems (width : ℕ) : ℕ → List ℕ → List Item
  | n+1, k :: e :: y :: xs =>
    if k < 18 then .lin y e (con k) :: readItems width n xs
    else if k < 36 then .prod y (con (k-18)) (con e) :: readItems width n xs
    else if k = 36 then .size (signed y) e :: readItems width n xs
    else .sos y ((xs.take width).map signed) :: readItems width n (xs.drop width)
  | _, _ => []

def block (t count : ℕ) (chunks : List String) : List Item :=
  readItems (2 ^ (t+1)) count (numbers (chunks.flatMap fun s => s.toByteArray.data.toList) 0)

end LeapsInBounds.Proofs.BookRamsey616
