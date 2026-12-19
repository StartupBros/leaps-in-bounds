module

public import LeapsInBounds.Proofs.BookRamseyB3.Cubic
public import LeapsInBounds.Proofs.BookRamseyB3.SeriesTriangles

@[expose] public section

/-! Interface between the integer charges and the graph arguments. All
quantities in the sheet, including the Gram matrix entries, are integers. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.Middle
open LeapsInBounds.Proofs.BookRamseyWeighted

structure Charge where
  weight : ℤ
  blue : ℤ
  red : ℤ
  mass : ℤ
  pages : ℤ
  walks : ℤ
  deriving Inhabited

structure Sheet where
  order : ℕ
  cap : ℤ
  top : ℕ
  shift : ℤ
  slope : ℤ
  low : ℤ
  high : ℤ
  rows : List Charge

variable (w : Sheet)

def form : Cubic.Form where
  coord d t := w.shift - 10*d + (if t = -1 then -w.shift*(w.order:ℤ) else 10*(w.order:ℤ)*t)
  wt d := (w.rows[d.toNat]?.getD default).weight

def Sheet.q (w : Sheet) : ℤ := (w.order:ℤ) - 2 - w.cap

def mult (x : ℤ) := (w.rows[x.toNat]?.getD default).walks

def quad (x y c r : ℤ) := c * (c-1) - 2*r*(x-1)*y

def baseFee (x y c r : ℤ) :=
  let t := w.rows[x.toNat]?.getD default
  (if r = 1 then t.red else t.blue) + t.mass * y + t.pages * (c - r * (y - 1))

def fee (x y c r : ℤ) :=
  baseFee w x y c r + mult w x * quad x y c r

def cost (x y c r : ℤ) :=
  2 * Cubic.entry (form w) w.order x y c r - fee w x y c r - fee w y x c r

theorem reverse_cost (x y c r : ℤ) : cost w x y c r = cost w y x c r := by
  unfold cost
  rw [Cubic.swap]
  ring

def vertex (x m : ℤ) :=
  let t := w.rows[x.toNat]?.getD default
  Cubic.diag (form w) w.order x + x * t.red + ((w.order:ℤ) - 1 - x) * t.blue + (m - x) * t.mass -
    mult w x * ((w.q+1)*x*(x-1))

def positive (x m : ℤ) : Prop := vertex w x m < 0

def sideCost (x y z c : ℤ) :=
  (3 - c) * cost w x y c 1 + 4 * mult w z * (w.q+c-x-y)

def faceCost (x y z a b c : ℤ) :=
  sideCost w x y z a + sideCost w y z x b + sideCost w z x y c

def dense (x y z : ℤ) := faceCost w x y z 2 2 2

def tetra (x y z t : ℤ) :=
  dense w x y z + dense w x y t + dense w y z t + dense w z x t

def smallSide (x y a s : ℤ) : Prop := a = 1 ∨ (a = 2 ∧ x + y ≤ w.cap + 4 + s)

def two (x y z a b c : ℤ) : Prop :=
  a = 2 → b = 1 → c = 2 → x + y = w.cap + 9 → x + z = w.cap + 9 → x ≤ 9

def tight (x y z : ℤ) : Prop :=
  y ≤ x → z ≤ x → 13 ≤ y → 13 ≤ z → x+y ≤ w.cap+8 ∨ x+z ≤ w.cap+8

def possible (x y z a b c : ℤ) : Prop :=
  let s := a+b+c
  x+y+z ≤ (w.order:ℤ)+s ∧
  smallSide w x y a s ∧ smallSide w y z b s ∧ smallSide w z x c s ∧
  (s = 6 → tight w x y z ∧ tight w y z x ∧ tight w z x y) ∧
  two w x y z a b c ∧ two w y z x b c a ∧ two w z x y c a b

instance (x y a s : ℤ) : Decidable (smallSide w x y a s) := by
  unfold smallSide
  infer_instance
instance (x y z a b c : ℤ) : Decidable (two w x y z a b c) := by
  unfold two
  infer_instance
instance (x y z : ℤ) : Decidable (tight w x y z) := by
  unfold tight
  infer_instance
instance (x y z a b c : ℤ) : Decidable (possible w x y z a b c) := by
  unfold possible
  dsimp only
  infer_instance

instance (w : Sheet) (x m : ℤ) : Decidable (positive w x m) := by
  unfold positive
  infer_instance

theorem cyclePossible {x y z a b c : ℤ} (t : possible w x y z a b c) :
    possible w y z x b c a := by
  obtain ⟨hs,r,s,u,e,p,q,l⟩ := t
  unfold possible
  dsimp only
  rw [show b+c+a = a+b+c by ring]
  refine ⟨by omega,s,u,r,fun ht => ?_,q,l,p⟩
  obtain ⟨i,j,k⟩ := e ht
  exact ⟨j,k,i⟩

theorem swapPossible {x y z a b c : ℤ} (t : possible w x y z a b c) :
    possible w x z y c b a := by
  obtain ⟨hs,r,s,u,e,p,q,l⟩ := t
  unfold possible
  dsimp only
  rw [show c+b+a = a+b+c by ring,show x+z+y = x+y+z by ring]
  have sy (d e t g : ℤ) (h : smallSide w d e t g) : smallSide w e d t g := by
    unfold smallSide
    rw [add_comm e d]
    exact h
  have fl (d e t : ℤ) (h : tight w d e t) : tight w d t e :=
    fun z y a b => (h y z b a).symm
  refine ⟨hs,sy _ _ _ _ u,sy _ _ _ _ s,sy _ _ _ _ r,?_,?_,?_,?_⟩
  · intro hh
    obtain ⟨i,j,k⟩ := e hh
    exact ⟨fl _ _ _ i,fl _ _ _ k,fl _ _ _ j⟩
  · intro ha hb hc xy xz; exact p hc hb ha xz xy
  · intro ha hb hc xy xz; exact l hc hb ha xz xy
  · intro ha hb hc xy xz; exact q hc hb ha xz xy

theorem cycleCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w y z x b c a := by
  unfold faceCost
  ring

theorem swapCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w x z y c b a := by
  unfold faceCost sideCost
  rw [reverse_cost w x y,reverse_cost w y z,reverse_cost w z x]
  ring

def stop (w : Sheet) (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ (w.top:ℤ)

def cliqueCost (x y : ℤ) : ℤ :=
  cost w x y 2 1 + 2 * mult w x * (w.q+2-2*y) + 2 * mult w y * (w.q+2-2*x)

theorem reverse_clique (x y : ℤ) : cliqueCost w x y = cliqueCost w y x := by
  unfold cliqueCost
  rw [reverse_cost w x y]
  ring

structure Valid (w : Sheet) : Prop where
  slope : 0 ≤ w.slope
  nn (x : ℤ) (h : stop w x) : 0 ≤ mult w x
  bound (x m : ℤ) (hx : stop w x) (lm : w.low ≤ m) (hm : m ≤ w.high) : positive w x m
  alone (x y : ℤ) (hx : stop w x) (hy : stop w y) : cost w x y 0 1 ≤ 0
  clique (x y : ℤ) (hx : stop w x) (hy : stop w y) :
    cliqueCost w x y ≤ w.slope*(2*x+2*y-(w.order:ℤ)-8)
  blue (x y c : ℤ) (hx : stop w x) (hy : stop w y) (hc : 0 ≤ c)
    (cx : c ≤ x) (cy : c ≤ y) (cap : c ≤ x+y-w.q) : cost w x y c 0 ≤ 0
  plain (x y z a b c : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (t : possible w x y z a b c) : faceCost w x y z a b c ≤ 0

end LeapsInBounds.Proofs.BookRamseyB3.Middle
