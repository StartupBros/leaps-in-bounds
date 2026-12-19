module

public import LeapsInBounds.Proofs.BookRamseyB3.Gates43

@[expose] public section

/-! The extra Gram matrices have rows depending only on the degree.
All transfer parameters are natural numbers, so their signs are built in. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyB3.Series (Face)

structure Square where
  rows : List (ℤ × ℤ)

def Square.u (s : Square) (x : ℤ) := (s.rows[x.toNat]?.getD (0,0)).1
def Square.v (s : Square) (x : ℤ) := (s.rows[x.toNat]?.getD (0,0)).2

def Square.pair (s : Square) (x y c r : ℤ) :=
  s.u x * s.u y * c + (s.u x * s.v y + s.v x * s.u y) * r

def Square.diag (s : Square) (x : ℤ) := s.u x * s.u x * x + s.v x * s.v x

def extra (L : List Square) (x y c r : ℤ) : ℤ :=
  (L.map fun s => s.pair x y c r).sum

def more (L : List Square) (x : ℤ) : ℤ :=
  (L.map fun s => s.diag x).sum

structure Sheet where
  low : ℤ
  high : ℤ
  p13 : ℕ
  p14 : ℕ
  p15 : ℕ
  q15 : ℕ
  e13 : ℕ
  e14 : ℕ
  rows : List Middle.Charge
  squares : List Square

abbrev Sheet.mid (w : Sheet) : Middle.Sheet :=
  ⟨43,19,25,11,0,w.low,w.high,w.rows⟩

def Sheet.top (_w : Sheet) : ℕ := 25

variable (w : Sheet)

abbrev stop := Middle.stop w.mid
abbrev mult := Middle.mult w.mid

def cost (x y c r : ℤ) := Middle.cost w.mid x y c r + 2 * extra w.squares x y c r

def vertex (x m : ℤ) := Middle.vertex w.mid x m + more w.squares x

def positive (x m : ℤ) : Prop := vertex w x m < 0

instance (x m : ℤ) : Decidable (positive w x m) := by unfold positive; infer_instance

theorem reverse_cost (x y c r : ℤ) : cost w x y c r = cost w y x c r := by
  unfold cost extra
  rw [Middle.reverse_cost]
  have eq : (fun s : Square => s.pair x y c r) = (fun s : Square => s.pair y x c r) := by
    funext s
    unfold Square.pair
    ring
  rw [eq]

def sideCost (x y z c : ℤ) :=
  (3 - c) * cost w x y c 1 + 4 * mult w z * (w.mid.q+c-x-y)

def plain (x y z a b c : ℤ) :=
  sideCost w x y z a + sideCost w y z x b + sideCost w z x y c

def dense (x y z : ℤ) := plain w x y z 2 2 2

def tetra (x y z t : ℤ) :=
  dense w x y z + dense w x y t + dense w y z t + dense w z x t

theorem rotPlain (x y z a b c : ℤ) : plain w x y z a b c = plain w y z x b c a := by
  unfold plain
  ring

theorem revPlain (x y z a b c : ℤ) : plain w x y z a b c = plain w x z y c b a := by
  unfold plain sideCost
  rw [reverse_cost w x y,reverse_cost w y z,reverse_cost w z x]
  ring

def price (x : ℤ) : ℤ :=
  if x = 13 then w.p13 else if x = 14 then w.p14 else if x = 15 then w.p15 else 0

def second (x : ℤ) : ℤ := if x = 15 then w.q15 else 0

def hinge (x l : ℤ) : ℤ :=
  price w x * max 0 (l-17) + second w x * max 0 (l-18)

def baseCut (x s : ℤ) : ℤ :=
  price w x * max 0 (x+28-s-34) + second w x * max 0 (x+28-s-36)

def amount (x y : ℤ) : ℤ :=
  if x=13 ∧ y=13 then w.e13 else if x=14 ∧ y=13 then w.e14 else 0

def need (x y z s : ℤ) : Prop :=
  (x=13 ∧ y=13 ∧ z=15 ∧ s=5) ∨ (x=14 ∧ y=13 ∧ z=14 ∧ s=6)

instance (x y z s : ℤ) : Decidable (need x y z s) := by unfold need; infer_instance

def onSide (x y z s : ℤ) :=
  (if 19 ≤ z+s-2 then amount w x y else 0) - (if need x y z s then amount w x y else 0)

def localCost (x y z a b c : ℤ) : ℤ :=
  let h := a+b+c
  (if a = 2 then hinge w x (z+h-2) + onSide w x y z h else 0) +
  (if c = 2 then hinge w x (y+h-2) + onSide w x z y h else 0) -
  (if a = 2 ∧ c = 2 then baseCut w x h else 0)

def faceCost (x y z a b c : ℤ) : ℤ :=
  plain w x y z a b c + localCost w x y z a b c +
    localCost w y z x b c a + localCost w z x y c a b

theorem cycleCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w y z x b c a := by
  unfold faceCost
  rw [rotPlain w x y z]
  ring

theorem flipCost (x y z a b c : ℤ) : localCost w x y z a b c = localCost w x z y c b a := by
  unfold localCost
  dsimp only
  simp only [and_comm,add_comm,add_left_comm]

theorem swapCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w x z y c b a := by
  unfold faceCost
  rw [revPlain w x y z,flipCost w x y z,flipCost w y z x,flipCost w z x y]
  ring

def smallSide (x y a s : ℤ) : Prop := a = 1 ∨ (a = 2 ∧ x+y ≤ 23+s)

def corner (x y z a b c : ℤ) : Prop :=
  (a+b+c = 6 → topRule x y z ∧ topRule x z y) ∧
  forkRule x y z a b c ∧ forkRule x z y c b a

def possible (x y z a b c : ℤ) : Prop :=
  let s := a+b+c
  x+y+z ≤ 43+s ∧
  smallSide x y a s ∧ smallSide y z b s ∧ smallSide z x c s ∧
  corner x y z a b c ∧ corner y z x b c a ∧ corner z x y c a b

instance (x y a s : ℤ) : Decidable (smallSide x y a s) := by
  unfold smallSide; infer_instance

instance (x y z : ℤ) : Decidable (topRule x y z) := by
  unfold topRule; infer_instance

instance (x y z a b c : ℤ) : Decidable (forkRule x y z a b c) := by
  unfold forkRule; infer_instance

instance (x y z a b c : ℤ) : Decidable (corner x y z a b c) := by
  unfold corner; infer_instance

instance (x y z a b c : ℤ) : Decidable (possible x y z a b c) := by
  unfold possible; dsimp only; infer_instance

theorem cyclePossible {x y z a b c : ℤ} (t : possible x y z a b c) :
    possible y z x b c a := by
  obtain ⟨hs,r,s,u,e,p,q⟩ := t
  unfold possible
  dsimp only
  rw [show b+c+a = a+b+c by ring]
  exact ⟨by omega,s,u,r,p,q,e⟩

theorem swapPossible {x y z a b c : ℤ} (t : possible x y z a b c) :
    possible x z y c b a := by
  obtain ⟨hs,r,s,u,e,p,q⟩ := t
  unfold possible
  dsimp only
  rw [show c+b+a = a+b+c by ring,show x+z+y = x+y+z by ring]
  have sy (d e t g : ℤ) (h : smallSide d e t g) : smallSide e d t g := by
    unfold smallSide; rw [add_comm e d]; exact h
  have fl {x y z a b c : ℤ} (h : corner x y z a b c) : corner x z y c b a :=
    ⟨fun u => (h.1 (by omega)).symm,h.2.2,h.2.1⟩
  exact ⟨hs,sy _ _ _ _ u,sy _ _ _ _ s,sy _ _ _ _ r,fl e,fl q,fl p⟩

theorem cornerOK {A : Mat} {i j k : V} (f : Face A i j k) (h : Avoiding 2 19 A) (t : NoTile A) :
    corner (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have flip := f.flip h
  have bar := fork_proof flip h
  rw [Diamond.comm h i k,Diamond.comm h k j,Diamond.comm h j i] at bar
  refine ⟨?_,fork_proof f h,bar⟩
  intro eq
  have := f.side h
  have := f.rot.side h
  have := f.rot.rot.side h
  have := Diamond.comm h i k
  have := Diamond.comm h k j
  have := Diamond.comm h j i
  exact ⟨top_proof t f h (by omega) (by omega) (by omega),
    top_proof t flip h (by omega) (by omega) (by omega)⟩

theorem admissible {A : Mat} {i j k : V} (f : Face A i j k) (h : Avoiding 2 19 A) (t : NoTile A) :
    possible (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have := f.side h
  have := f.rot.side h
  have := f.rot.rot.side h
  have tot := f.out h
  norm_num [V] at tot
  unfold possible smallSide
  exact ⟨by omega,by omega,by omega,by omega,cornerOK f h t,cornerOK f.rot h t,cornerOK f.rot.rot h t⟩

structure Valid (w : Sheet) : Prop where
  nn (x : ℤ) (hx : stop w x) : 0 ≤ mult w x
  bound (x m : ℤ) (hx : stop w x) (lm : w.low ≤ m) (hm : m ≤ w.high) : positive w x m
  alone (x y : ℤ) (hx : stop w x) (hy : stop w y) : cost w x y 0 1 ≤ 0
  clique (x y z t : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (ht : stop w t) (sm : x+y+z+t ≤ 51) : tetra w x y z t ≤ 0
  blue (x y c : ℤ) (hx : stop w x) (hy : stop w y) (hc : 0 ≤ c)
    (cx : c ≤ x) (cy : c ≤ y) (cap : c ≤ x+y-22) : cost w x y c 0 ≤ 0
  plain (x y z a b c : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (t : possible x y z a b c) : faceCost w x y z a b c ≤ 0

end LeapsInBounds.Proofs.BookRamseyB3.At43
