import LeapsInBounds.Proofs.Zarankiewicz18.QuadSound

namespace LeapsInBounds.Proofs.Zarankiewicz18
namespace Z18Eq196.Quad
open Rect

def sixes := ((List.range 512).map (encodeRow 9)).filter (fun r => r.d == 6)

def child (t a b : Nat) (p : List Row) (r : Row)
    (go : Nat → Nat → Nat → List Row → Bool) : Bool :=
  let two := Nat.lor b (Nat.land a r.sig)
  go (Nat.land t r.tie) (Nat.lor a r.sig) two (trim r.key 6 two p)

def start6 : Bool :=
  scan 13 78 255 (fun x =>
    child 255 0 0 sixes x (fun t a b p =>
      scan 12 72 t (fun y => child t a b p y (search 11 66)) (p.filter fun r => r.key < 1664))) sixes

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem run6 : start6 = true := by decide +kernel

theorem runHigh : run 9 11 67 = true := by decide +kernel
end Z18Eq196.Quad
end LeapsInBounds.Proofs.Zarankiewicz18
