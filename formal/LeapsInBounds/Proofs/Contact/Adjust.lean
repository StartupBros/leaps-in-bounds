import LeapsInBounds.Proofs.Contact.Contact
import LeapsInBounds.Proofs.Contact.Route
import LeapsInBounds.Proofs.Shell.Bound

/-! Add endpoint exceptions and the contact inequality to the edge weights. -/

open Finset
open LeapsInBounds.Proofs.HypercubeShell
open LeapsInBounds.Proofs.CubeFace
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
noncomputable section
namespace LeapsInBounds.Proofs.CubeContact
open Weights

variable {n : ℕ} (G : CubeSubgraph n) {x : Fin n → Bool} {i j p q : Fin n}
local notation "V" => Fin n → Bool

structure Table extends Weights where
  H : ℤ
  F : ℤ

namespace Table

variable (W : Table)

def denominator (n : ℕ) := W.toWeights.den n - 32*W.H
def numerator (sn : Bool) (n : ℕ) := W.toWeights.num sn n + if sn then
  8*W.H*(2*((n-1 : ℕ) : ℤ)*((n-2 : ℕ) : ℤ)-8) + 16*W.F else 0

def dataOK (sn : Bool) (n v : ℕ) : Prop :=
  7 ≤ n ∧ 4*n ≤ v ∧ (sn=false → v%2=0) ∧
  0 ≤ W.E ∧ 0 ≤ W.d1 ∧ 0 ≤ W.d2 ∧ 0 ≤ W.d3 ∧ 0 ≤ W.H ∧ 0 ≤ W.F ∧
  0 < W.denominator n ∧ W.numerator sn n < W.denominator n*((v+2 : ℕ) : ℤ)
instance (sn : Bool) (n v : ℕ) : Decidable (W.dataOK sn n v) := by
  unfold dataOK;infer_instance

/-- For four outside neighbors, use the untruncated bound. With five
or more, using just nonnegativity suffices. -/
def tier (n s : ℕ) := if n-s = 4 then W.H else 0

def large (sn : Bool) (n : ℕ) : Bool :=
  test (n-3) fun s => decide (W.toWeights.level s + 4*W.tier n s ≤ W.C) &&
  test (levels sn) fun e => test n fun t => test (n-s) fun p =>
    decide (e ≤ s → link n s t p → possible sn (top n s t) →
      0 ≤ W.toWeights.manyCost n s e t p + W.tier n s*(24-2*(s:ℤ)-4*e-24*p))

def pairs (sn : Bool) (n : ℕ) : Bool :=
  test (levels sn) fun e => test n fun u => test n fun v => test 2 fun p =>
    decide (ok2 sn n e u v p →
      0 ≤ W.toWeights.cost2 n e u v p + W.H*(if p=0 then 4 else 0)
          + (if flag2 n e u v p then W.F else 0))

def test3 (sn : Bool) (n a b c : ℕ) : Bool :=
  test (levels sn) fun e => test n fun u => test n fun v => test n fun w =>
    let r := 2*(n-3)+6-tally e u v w a b c
    decide (ok3 sn n e u v w a b c →
      0 ≤ W.toWeights.cost3 n e u v w a b c +
        W.H*need 3 (↑(n-3 : ℕ)) r e (2*((a:ℤ)+b+c)))

def triples (sn : Bool) (n : ℕ) : Bool :=
  test 2 fun a => test 2 fun b => test 2 fun c => W.test3 sn n a b c

structure Valid (W : Table) (sn : Bool) (n v : ℕ) : Prop where
  basics : W.dataOK sn n v
  balance : W.toWeights.fixedAll n = true
  faces : W.toWeights.squares n = true
  many : W.large sn n = true
  last : W.toWeights.one sn n = true
  two : W.pairs sn n = true
  three : W.triples sn n = true

lemma nonneg {n v : ℕ} {sn : Bool} (ok : W.Valid sn n v) :
    0 ≤ W.H ∧ 0 ≤ W.F := by
  obtain ⟨_,_,_,_,_,_,_,h,f,_⟩ := ok.basics
  exact ⟨h,f⟩

end Table

variable {v : ℕ} (W : Table)

def adjusted (x : V) : ℤ :=
  bill G W.toWeights x + W.H*demand G x + W.F*ticket G x

lemma ignore_ticket (ok : W.Valid G.isSnake n v)
    (h : 0 ≤ bill G W.toWeights x + W.H*demand G x) :
    0 ≤ adjusted G W x := add_nonneg h (mul_nonneg (W.nonneg ok).2 (ticket_pos G x))

lemma cover (ok : W.Valid G.isSnake n v) {b : Bool} (h : request G (fl x i) b) :
    W.toWeights.fee n (G.sDeg x) (G.sDeg (fl x i)) (G.phi x i) b ≤
      sender G W.toWeights x i := by
  have l : 0 ≤ W.toWeights.d n (G.sDeg (fl x i)) := by
    obtain ⟨_,_,_,_,aa,bb,cc,_⟩ := ok.basics
    unfold d
    split_ifs <;> omega
  unfold sender fee
  apply add_le_add_right
  split
  next hb =>
    have := h hb
    exact le_mul_of_one_le_right l (by omega)
  exact mul_nonneg l (by omega)

end LeapsInBounds.Proofs.CubeContact
