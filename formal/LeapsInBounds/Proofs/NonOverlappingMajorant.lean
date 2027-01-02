module

public import LeapsInBounds.Proofs.NonOverlappingDigits
public import LeapsInBounds.Proofs.NonOverlappingQuadratic

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open Finset LeapsInBounds.NonOverlappingCode
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

/- The checker uses a fixed 144-bit spacing between coefficients.
Every factor starts below 2^30. Up to length 35 a product of four
factors has coefficients at most 36^3 * 2^120. -/

def limit : ℕ := 2^30
def Small (f : Seq) (b : ℕ := limit) : Prop := ∀ i ≤ 35, f i ≤ b
def Short (f : Seq) (k : ℕ) : Prop := ∀ i > k, f i = 0

variable {k m n i a b d x y z : ℕ} {f g p q c w u : Seq}

theorem Small.convBound (hf : Small f a) (hg : Small g b) :
    Small (f ⋆ₚ g) (36*(a*b)) := by
  intro i hi
  have t := sum_le_sum (s:=range (i+1)) (fun j hj =>
    Nat.mul_le_mul (hf j (by rw [mem_range] at hj;omega)) (hg (i-j) (by omega)))
  rw [sum_const,card_range,Nat.nsmul_eq_mul] at t
  exact t.trans (Nat.mul_le_mul_right _ (by omega))

theorem Small.extract (hf : Small f a) (ha : a < radix) (h : Rep x f) (hi : i ≤ 35) :
    digit x i = f i :=
  h.read (fun j hj => (hf j (hj.trans hi)).trans_lt ha)

theorem Small.backBound (hf : Small f a) (k : ℕ) : Small (back k f) a := by
  intro i hi
  unfold back
  split
  · exact hf _ hi
  · exact Nat.zero_le _

theorem Small.append (hf : Small f a) (hs : Short f k) (hv : b ≤ a) :
    Small (f + spike (k+1) b) a := by
  intro i hi
  rw [Pi.add_apply,spike]
  split
  next h => rw [hs _ (by omega),zero_add];exact hv
  next => rw [add_zero];exact hf i hi

theorem Short.append (hf : Short f k) (v : ℕ) : Short (f + spike (k+1) v) (k+1) := by
  intro i hi
  rw [Pi.add_apply,hf i (by omega),spike,ite_eq_right (by omega),add_zero]

theorem Short.next (hf : Short f k) (v : ℕ) : (f + spike (k+1) v) (k+1) = v := by
  simp [hf _ (Nat.lt_succ_self k),spike]

theorem unchanged (v : ℕ) (f : Seq) (hi : i ≤ k) : (f + spike (k+1) v) i = f i := by
  rw [Pi.add_apply,spike,ite_eq_right (by omega),add_zero]

theorem mul_agree (h : ∀ j ≤ m, f j = g j) (hp : p 0 = 0) (hi : i ≤ m+1) :
    (f ⋆ₚ p) i = (g ⋆ₚ p) i := by
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  by_cases u : j ≤ m
  · rw [h j u]
  · rw [show i-j=0 by omega,hp,mul_zero,mul_zero]

theorem double_agree (h : ∀ j ≤ m, f j = g j) (hc : c 0 = 0) (hi : i ≤ m+1) :
    (f ⋆ₚ (f ⋆ₚ c)) i = (g ⋆ₚ (g ⋆ₚ c)) i := by
  have e : (g ⋆ₚ c) 0 = 0 := by simp [conv,hc]
  rw [agree f (h:=(g ⋆ₚ c)) (g:=(f ⋆ₚ c)) (n:=i) (fun j hj => mul_agree h hc (hj.trans hi))]
  exact mul_agree h e hi

def Covers (m a : ℕ) (p c w : Seq) : Prop :=
  ∀ i ≤ m, 16*unitSeq i + 16*(w ⋆ₚ p) i + a*(w ⋆ₚ (w ⋆ₚ c)) i ≤ 16*w i

theorem Covers.start (a : ℕ) (hp : p 0 = 0) (hc : c 0 = 0) : Covers 0 a p c unitSeq := by
  intro i hi
  rw [show i=0 by omega,mul_unit,mul_unit,mul_unit,hp,hc]
  simp

theorem Covers.grow (prev : Covers m a p c w) (sw : Short w m) (hp : p 0 = 0)
    (hc : c 0 = 0) (enough : (w ⋆ₚ p) (m+1) + (a*(w ⋆ₚ (w ⋆ₚ c)) (m+1)+15)/16 ≤ b) :
    Covers (m+1) a p c (w + spike (m+1) b) := by
  intro i hi
  have step : ∀ j ≤ m, (w + spike (m+1) b) j = w j := fun _ h => unchanged _ _ h
  rw [mul_agree step hp hi,double_agree step hc hi]
  rcases Nat.eq_or_lt_of_le hi with e|e
  · rw [e,sw.next,unitSeq,ite_eq_right (by omega)]
    omega
  · rw [step _ (by omega)]
    exact prev i (by omega)

def spacingBound : ℕ := 36*(limit*limit)

theorem digit_pair (hp : Small p) (hq : Small q) (hx : Rep x p) (hy : Rep y q) (hi : i ≤ 35) :
    digit (x*y) i = (p ⋆ₚ q) i :=
  (hp.convBound hq).extract (by decide) (hx.product hy) hi

theorem digit_score (hw : Small w) (hc : Small c spacingBound)
    (hx : Rep x w) (hz : Rep z c) (hi : i ≤ 35) :
    digit (x*z) i = (w ⋆ₚ c) i :=
  (hw.convBound hc).extract (by decide) (hx.product hz) hi

theorem digit_square (hw : Small w) (hc : Small c spacingBound)
    (hx : Rep x w) (hz : Rep z c) (hi : i ≤ 35) :
    digit (x*(x*z)) i = (w ⋆ₚ (w ⋆ₚ c)) i :=
  (hw.convBound (hw.convBound hc)).extract (by decide) (hx.product (hx.product hz)) hi

end LeapsInBounds.Proofs.SplitPotential
