import LeapsInBounds.Proofs.Shell.Geometry

/-!
A certificate contains integer weights for vertices and oriented outside edges.
The coefficient of the square count is allowed to depend on both shell sizes.
All finite tests are Boolean computations for the Lean kernel.
-/
open Finset
open LeapsInBounds.Proofs.HypercubeShell
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace LeapsInBounds.Proofs.CubeFace


def test (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

lemma tested {n j : ℕ} {f : ℕ → Bool} (ok : test n f = true) (hj : j < n) :
    f j = true := List.all_eq_true.mp ok j (List.mem_range.mpr hj)

def levels (sn : Bool) : ℕ := if sn then 3 else 1

def possible (sn : Bool) (h : Bool) : Prop := h = true → sn = true

instance (sn h : Bool) : Decidable (possible sn h) := by unfold possible;infer_instance

structure Weights where
  A : ℤ
  B : ℤ
  C : ℤ
  E : ℤ
  D : ℤ
  d1 : ℤ
  d2 : ℤ
  d3 : ℤ
  lam : List ℤ
  graph : List (List (ℤ × ℤ))

namespace Weights

variable (W : Weights)

def den (n : ℕ) : ℤ := 8*W.A - 8*W.B*((n-2 : ℕ) : ℤ) - 16*W.C + W.E

def num (sn : Bool) (n : ℕ) : ℤ :=
  8*W.A*((2^n : ℕ) : ℤ) + (if sn then
      16*W.B - 32*W.C + 7*W.E + 16*((n-1 : ℕ) : ℤ)*W.D else 0)

def d (n s : ℕ) : ℤ :=
  if s+1=n then W.d1 else if s+2=n then W.d2 else if s+3=n then W.d3 else 0

def loc (n s e : ℕ) : ℤ :=
  W.A + W.B*s - W.E*((if s ≤ mStar n then s else 0 : ℕ) : ℤ) +
    (W.D - ((n-s : ℕ) : ℤ)*W.d n s)*e

def vals (s t : ℕ) : ℤ × ℤ := (W.graph.getD s []).getD t (0,0)
def fixed (s t : ℕ) : ℤ := (W.vals s t).1
def slope (s t : ℕ) : ℤ := (W.vals s t).2
def edge (s t p : ℕ) : ℤ := W.fixed s t + (p : ℤ)*W.slope s t
def key (s t : ℕ) : ℤ := W.slope s t + W.slope t s
def level (s : ℕ) : ℤ := W.lam.getD s 0

def link (n s t p : ℕ) : Prop := n ≤ p+s+t+1 ∧ p+s+1 ≤ n ∧ p+t+1 ≤ n
instance (n s t p : ℕ) : Decidable (link n s t p) := by unfold link; infer_instance

def top (n s t : ℕ) : Bool := decide (t+1=n ∧ s%2=1)

def fee (n s t p : ℕ) (h : Bool) : ℤ :=
  W.edge s t p + (if h then W.d n t else 0)

def basic (sn : Bool) (n v : ℕ) : Prop :=
  7 ≤ n ∧ 4*n ≤ v ∧ (sn=false → v%2=0) ∧
  0 ≤ W.E ∧ 0 ≤ W.d1 ∧ 0 ≤ W.d2 ∧ 0 ≤ W.d3 ∧
  0 < W.den n ∧ W.num sn n < W.den n*((v+2 : ℕ) : ℤ)

instance (sn : Bool) (n v : ℕ) : Decidable (W.basic sn n v) := by
  unfold basic; infer_instance

def fixedAll (n : ℕ) : Bool :=
  test n fun a => test n fun b => decide (W.fixed a b + W.fixed b a = 0)

def squares (n : ℕ) : Bool :=
  test (n-1) fun a => test (n-1) fun b => test (n-1) fun c => test (n-1) fun d =>
    decide (a+b+c+d ≤ 3*(n-2) →
      W.key a b + W.key a c + W.key d c + W.key d b ≤ 0)

/-- At least four outside neighbors. The multiplier may depend on the shell. -/
def manyCost (n s e t p : ℕ) : ℤ :=
  let k : ℤ := ((n-s : ℕ) : ℤ)
  W.loc n s e + W.level s*(2*(s : ℤ)+k*(k-1)-e) +
    k*(W.fee n s t p (top n s t) - W.level s*((t : ℤ)+p))

def many (sn : Bool) (n : ℕ) : Bool :=
  test (n-3) fun s => decide (W.level s ≤ W.C) &&
  test (levels sn) fun e => test n fun t => test (n-s) fun p =>
    decide (e ≤ s → link n s t p → possible sn (top n s t) → 0 ≤ W.manyCost n s e t p)

def lastFlag (n e t : ℕ) : Bool := top n (n-1) t || decide (t+1=n ∧ e=0)

def one (sn : Bool) (n : ℕ) : Bool :=
  let s := n-1
  test (levels sn) fun e => test n fun t =>
    decide ((t+e)%2=0 → t+e ≤ 2*s → possible sn (lastFlag n e t) →
      0 ≤ W.loc n s e + W.C*((2*s-(t+e) : ℕ) : ℤ) + W.fee n s t 0 (lastFlag n e t))

def flag2 (n e u v p : ℕ) : Bool :=
  decide (e=0 ∧ 2*(n-2)+2 - (u+v+2*p+e) = 2 ∧ p=0)

def ok2 (sn : Bool) (n e u v p : ℕ) : Prop :=
  let s := n-2
  let a := u+v+2*p+e
  let b := flag2 n e u v p
  link n s u p ∧ link n s v p ∧ a ≤ 2*s+2 ∧ a%2=0 ∧ (e=0 → a ≤ 2*s) ∧
    possible sn (top n s u || b) ∧ possible sn (top n s v || b)
instance (sn : Bool) (n e u v p : ℕ) : Decidable (ok2 sn n e u v p) := by
  unfold ok2;infer_instance

def cost2 (n e u v p : ℕ) : ℤ :=
  let s := n-2
  let b := flag2 n e u v p
  W.loc n s e + W.C*((2*s+2-(u+v+2*p+e) : ℕ) : ℤ) +
    W.fee n s u p (top n s u || b) + W.fee n s v p (top n s v || b)

def two (sn : Bool) (n : ℕ) : Bool :=
  test (levels sn) fun e => test n fun u => test n fun v => test 2 fun p =>
    decide (ok2 sn n e u v p → 0 ≤ W.cost2 n e u v p)

/-- The bits a,b,c refer to the pairs 12,13,23 of the three outside directions.
A bit is one when the corresponding fourth corner is also outside. -/
def alert (n u v a b c : ℕ) : Bool := decide (a=0 ∧ 2*n < u+v+b*c+4)

def safe (n u v a b c : ℕ) : Prop := a=0 → u+v+b*c+3 ≤ 2*n
instance (n u v a b c : ℕ) : Decidable (safe n u v a b c) := by unfold safe;infer_instance

def flags (n u v w a b c : ℕ) : Bool × Bool × Bool :=
  let x := alert n u v a b c
  let y := alert n u w b a c
  let z := alert n v w c a b
  (top n (n-3) u || x || y, top n (n-3) v || x || z, top n (n-3) w || y || z)

def tally (e u v w a b c : ℕ) : ℕ := u+v+w+2*(a+b+c)+e

def ok3 (sn : Bool) (n e u v w a b c : ℕ) : Prop :=
  let s := n-3
  let t := tally e u v w a b c
  let h := flags n u v w a b c
  link n s u (a+b) ∧ link n s v (a+c) ∧ link n s w (b+c) ∧
    t ≤ 2*s+6 ∧ t%2=0 ∧ safe n u v a b c ∧ safe n u w b a c ∧ safe n v w c a b ∧
    possible sn h.1 ∧ possible sn h.2.1 ∧ possible sn h.2.2
instance (sn : Bool) (n e u v w a b c : ℕ) : Decidable (ok3 sn n e u v w a b c) := by
  unfold ok3;infer_instance

def cost3 (n e u v w a b c : ℕ) : ℤ :=
  let s := n-3
  let h := flags n u v w a b c
  W.loc n s e + W.C*((2*s+6-tally e u v w a b c : ℕ) : ℤ) +
    W.fee n s u (a+b) h.1 + W.fee n s v (a+c) h.2.1 + W.fee n s w (b+c) h.2.2

def row3 (sn : Bool) (n a b c : ℕ) : Bool :=
  test (levels sn) fun e => test n fun u => test n fun v => test n fun w =>
    decide (ok3 sn n e u v w a b c → 0 ≤ W.cost3 n e u v w a b c)

def three (sn : Bool) (n : ℕ) : Bool :=
  test 2 fun a => test 2 fun b => test 2 fun c => W.row3 sn n a b c

structure Valid (W : Weights) (sn : Bool) (n v : ℕ) : Prop where
  basics : W.basic sn n v
  balance : W.fixedAll n = true
  faces : W.squares n = true
  large : W.many sn n = true
  last : W.one sn n = true
  pairs : W.two sn n = true
  triples : W.three sn n = true

end Weights
end LeapsInBounds.Proofs.CubeFace
