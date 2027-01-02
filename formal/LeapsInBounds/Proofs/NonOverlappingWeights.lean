module

public import LeapsInBounds.Proofs.NonOverlappingMajorant

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/- Coefficients are constructed in increasing order. Only lower
coefficients enter each step since p, q and c have no constant term.
A zero return after overflow causes rejection. -/

def extend (x y z a i w : ℕ) : ℕ :=
  let t := digit (w*(w*z)) i
  let u := digit (w*x) i + (a*t+15)/16
  let v := digit (w*y) i + ((16-a)*t+15)/16
  let b := max u v
  if b ≤ limit then w + radix^i*b else 0

def weights (x y z a : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => extend x y z a (j+1) (weights x y z a j)

def leaf (n goal k x y a : ℕ) : Bool :=
  let z := excess (x*y) k
  let w := weights x y z a (n-k-1)
  decide (a ≤ 16) && (w != 0) && decide (digit (w*z) n ≤ goal)

variable {n m k a x y z goal : ℕ} {l r p q c : Seq}

theorem extend_zero (x y z a i : ℕ) : extend x y z a i 0 = 0 := by
  simp [extend,digit]

structure Good (w : Seq) (W : ℕ) (p q c : Seq) (a m : ℕ) : Prop where
  digits : Rep W w
  small : Small w
  short : Short w m
  left : Covers m a p c w
  right : Covers m (16-a) q c w

theorem weights_ok (hx : Rep x p) (hy : Rep y q) (hz : Rep z c)
    (sp : Small p) (sq : Small q) (sc : Small c spacingBound)
    (hp : p 0 = 0) (hq : q 0 = 0) (hc : c 0 = 0)
    (hm : m ≤ 35) (pass : weights x y z a m ≠ 0) :
    ∃ w, Good w (weights x y z a m) p q c a m := by
  induction m with
  | zero =>
    refine ⟨unitSeq,rep_one,?_,?_,Covers.start _ hp hc,Covers.start _ hq hc⟩
    · intro i _
      unfold unitSeq
      split <;> decide
    · intro i hi
      exact ite_eq_right (by omega)
  | succ m ih =>
    let W := weights x y z a m
    have old : W ≠ 0 := by
      intro e
      rw [weights,show weights x y z a m = 0 from e,extend_zero] at pass
      exact pass rfl
    obtain ⟨w,g⟩ := ih (by omega) old
    let t := digit (W*(W*z)) (m+1)
    let u := digit (W*x) (m+1) + (a*t+15)/16
    let v := digit (W*y) (m+1) + ((16-a)*t+15)/16
    let b := max u v
    have lim : b ≤ limit := by
      by_contra h
      change (if b ≤ limit then W+radix^(m+1)*b else 0) ≠ 0 at pass
      rw [ite_eq_right h] at pass
      exact pass rfl
    have e : weights x y z a (m+1) = W+radix^(m+1)*b := ite_eq_left lim
    rw [e]
    refine ⟨w + spike (m+1) b,g.digits.plusRep (rep_spike _ _),g.small.append g.short lim,
      g.short.append _,g.left.grow g.short hp hc ?_,g.right.grow g.short hq hc ?_⟩
    · have e : u ≤ b := le_max_left u v
      unfold u t W at e
      rw [digit_pair g.small sp g.digits hx hm,digit_square g.small sc g.digits hz hm] at e
      exact e
    · have e : v ≤ b := le_max_right u v
      unfold v t W at e
      rw [digit_pair g.small sq g.digits hy hm,digit_square g.small sc g.digits hz hm] at e
      exact e

theorem leaf_ok (hk : k < n) (hn : n ≤ 35) (eq : ∀ j ≤ n, k < j → l j + r j = (l ⋆ₚ r) j)
    (hl : l 0 = 0) (hr : r 0 = 0)
    (hx : Rep x (front k l)) (hy : Rep y (front k r))
    (sp : Small (front k l)) (sq : Small (front k r))
    (pass : leaf n goal k x y a = true) : l n + r n ≤ goal := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at pass
  obtain ⟨⟨ha,h⟩,lim⟩ := pass
  let p := front k l
  let q := front k r
  let c := back k (p ⋆ₚ q)
  have hc : c 0 = 0 := high_back k _ 0 (Nat.zero_le _)
  have hp : p 0 = 0 := by simp [p,front,hl]
  have hq : q 0 = 0 := by simp [q,front,hr]
  have b : Small (p ⋆ₚ q) spacingBound := sp.convBound sq
  have sc : Small c spacingBound := b.backBound k
  have hz : Rep (excess (x*y) k) c :=
    (hx.product hy).tailRep (fun i hi => (b i (by omega)).trans_lt (by decide))
  obtain ⟨w,g⟩ := weights_ok hx hy hz sp sq sc hp hq hc (by omega : n-k-1 ≤ 35) h
  rw [digit_score g.small sc g.digits hz hn] at lim
  refine (charge_bound (a:=a) (b:=16-a) (d:=16) (p:=p) (q:=q) (c:=c) (w:=w)
    (by omega) (by decide) hk eq rfl rfl rfl ?_ ?_).trans lim
  · exact fun i hi => g.left i (by omega)
  · exact fun i hi => g.right i (by omega)

end LeapsInBounds.Proofs.SplitPotential
