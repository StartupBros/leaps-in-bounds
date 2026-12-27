module
public meta import Lean.Elab.Term
/-! Generate untrusted numerical witnesses before type checking. The term
    elaborators emit only natural numbers and lists of natural numbers.
    Every relevant value is then tested in the kernel. -/
namespace Staircase.Data
public meta section
open Lean

def bin (n k : Nat) : Nat := Id.run do
  if k > n then return 0
  let mut r := 1
  for i in [0:min k (n-k)] do
    r := r * (n-i) / (i+1)
  return r

def cat (n : Nat) := bin (2*n) n / (n+1)

def avoid : Nat := Id.run do
  let mut cols := (Array.range 28).map cat
  let mut result := 0
  for j in [0:28] do
    let previous := cols
    for i in [0:28] do
      result := result + (previous[i]! <<< (64*(i*28+j)))
      cols := cols.set! i (previous[i]! - previous[i-1]!)
  return result

elab "avoid%" : term => return mkNatLit avoid

end
end Staircase.Data
