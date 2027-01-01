import LeapsInBounds.Proofs.Zarankiewicz18.Base196

namespace LeapsInBounds.Proofs.Zarankiewicz18
namespace Z18Eq196.Quad
open Rect

/-- Positions are subsets, numbered by their binary masks. -/
def table (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => match p n with
    | false => table p n
    | true => Nat.lor (Nat.pow 2 n) (table p n)

def sigAux (w x : Nat) : Nat → Nat
  | 0 => table (fun q => Nat.ble 4 (bits w q)) (2^w)
  | j+1 =>
    match x.testBit j with
    | true => sigAux w x j
    | false => Nat.land (sigAux w x j) (table (fun q => !q.testBit j) (2^w))

structure Row where
  d : Nat
  key : Nat
  sig : Nat
  tie : Nat
  bad : Nat

def encodeRow (w x : Nat) : Row :=
  ⟨bits w x, key w x, sigAux w x w,
    table (fun j => x.testBit j == x.testBit (j+1)) (w-1),
    table (fun j => !x.testBit j && x.testBit (j+1)) (w-1)⟩

/-- Only filter out candidates that cannot occur anywhere in the suffix. -/
def trim (minKey minD twice : Nat) : List Row → List Row
  | [] => []
  | r :: rs =>
    let tail := trim minKey minD twice rs
    match Nat.ble minKey r.key with
    | false => tail
    | true => match Nat.ble minD r.d with
      | false => tail
      | true => match Nat.beq (Nat.land twice r.sig) 0 with
        | false => tail
        | true => r :: tail

def scan (rem need ties : Nat) (go : Row → Bool) : List Row → Bool
  | [] => true
  | r :: rs =>
    match Nat.ble need (Nat.mul rem r.d) with
    | false => scan rem need ties go rs
    | true => match Nat.beq (Nat.land ties r.bad) 0 with
      | false => scan rem need ties go rs
      | true => match go r with
        | false => false
        | true => scan rem need ties go rs

def search : Nat → Nat → Nat → Nat → Nat → List Row → Bool
  | 0, need, _, _, _, _ => Nat.ble 1 need
  | k+1, need, ties, once, twice, pool =>
    scan (k+1) need ties (fun r =>
      let two := Nat.lor twice (Nat.land once r.sig)
      let left := Nat.sub need r.d
      let low := Nat.sub left (Nat.mul (Nat.sub k 1) r.d)
      search k left (Nat.land ties r.tie) (Nat.lor once r.sig) two
        (trim r.key low two pool)) pool

def run (w n need : Nat) :=
  search n need (table (fun _ => true) (w-1)) 0 0 ((List.range (2^w)).map (encodeRow w))

end Z18Eq196.Quad
end LeapsInBounds.Proofs.Zarankiewicz18
