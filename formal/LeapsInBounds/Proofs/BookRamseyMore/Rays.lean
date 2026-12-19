module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks

@[expose] public section

/-! Certificates valid on a cone of page parameters.
The first vector represents the values at a chosen base point. The second
represents the increments along a direction. Both store negated coefficients.
The actual red and blue caps are allowed to be smaller than the affine bounds. -/

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

structure Ray where
  n : ℕ
  r : ℤ
  b : ℤ
  dn : ℤ
  dr : ℤ
  db : ℤ

structure Along (p : Ray) (N : ℕ) (r b u v : ℤ) : Prop where
  pos : 0 < u
  nn : 0 ≤ v
  size : u*((N:ℤ)-p.n) = v*p.dn
  red : u*(r-p.r) ≤ v*p.dr
  blue : u*(b-p.b) ≤ v*p.db

structure Pair where
  val : Packet
  gain : Packet
  deriving DecidableEq

def pairPlus (p q : Pair) : Pair := ⟨plus p.val q.val, plus p.gain q.gain⟩

def Balanced (F : ℕ → ℤ) (u v : ℤ) (p : Pair) : Prop :=
  ∃ a b, Represents F p.val a ∧ Represents F p.gain b ∧ u*a+v*b ≤ 0

variable {u v r b : ℤ} {N t : ℕ} {F : ℕ → ℤ} {P Q : Pair} {A : Mat N}
  {xs ys zs : List ℕ} {es fs : List (List ℕ)} {p : Ray}

theorem Balanced.add (a : Balanced F u v P) (b : Balanced F u v Q) :
    Balanced F u v (pairPlus P Q) := by
  obtain ⟨x,y,ex,ey,h⟩ := a
  obtain ⟨z,w,ez,ew,g⟩ := b
  exact ⟨_,_,ex.plus ez,ey.plus ew,by rw [mul_add,mul_add]; omega⟩

theorem Balanced.impossible {d : ℕ} (a : Balanced F u v P) (pu : 0 < u) (pv : 0 ≤ v)
    (nn : ∀ i, 0 ≤ F i) (zero : F 0 = 0) (lim : d < 65536)
    (pos : ∃ i, i < d ∧ 0 < F (i+1))
    (start : approved (plus P.val (reserved d)) = true)
    (gain : approved P.gain = true) : False := by
  obtain ⟨x,y,ex,ey,h⟩ := a
  have hy := mul_nonneg pv (ey.read nn gain)
  have hx : x ≤ 0 := le_of_mul_le_mul_left (show u*x ≤ u*0 by rw [mul_zero]; omega) pu
  exact conclude ⟨_,hx,ex⟩ nn zero lim pos start

def pageStep (p : Ray) (t z x : ℕ) : List Cap → ℤ
  | [] => 0
  | e :: l =>
    let c := atBit t z e.i e.j
    (e.a:ℤ)*((if c = 1 then p.dr else p.db)-p.dn*hit c (cell x e.i) (cell x e.j)) +
      pageStep p t z x l

theorem page_affine (q : Along p N r b u v) (t z x : ℕ) (l : List Cap) :
    u*pageCost N t r b z x l ≤
      u*pageCost p.n t p.r p.b z x l + v*pageStep p t z x l := by
  induction l with
  | nil => simp [pageCost,pageStep]
  | cons e l ih =>
    let c := atBit t z e.i e.j
    let w := hit c (cell x e.i) (cell x e.j)
    have h : u*((if c = 1 then r else b)-(if c = 1 then p.r else p.b)) ≤
        v*(if c = 1 then p.dr else p.db) := by
      by_cases hc : c = 1
      · simpa only [hc,ite_true] using q.red
      simpa only [ite_eq_right hc] using q.blue
    have step : u*coeff N t r b z e x ≤ u*coeff p.n t p.r p.b z e x +
        v*((e.a:ℤ)*((if c = 1 then p.dr else p.db)-p.dn*w)) := by
      unfold coeff
      change u * ((e.a:ℤ) * ((if c = 1 then r else b) - used t z e.i e.j -
        ((N:ℤ)-t)*w)) ≤ u * ((e.a:ℤ) * ((if c = 1 then p.r else p.b) -
          used t z e.i e.j - ((p.n:ℤ)-t)*w)) + _
      linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg e.a),
        congrArg (fun y : ℤ => (e.a:ℤ)*y*w) q.size]
    rw [pageCost,pageCost,pageStep]
    simp only [mul_add]
    exact (add_le_add step ih).trans_eq (by unfold c w; ring)

def costStep (p : Ray) (t i j : ℕ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (a,w)::l => (a:ℤ)*(p.dn * weight w i * weight w j) + costStep p t i j l

theorem score_affine (q : Along p N r b u v) (t x y : ℕ) (l : List (ℕ × ℕ)) :
    u*score N t x y l = u*score p.n t x y l + v*costStep p t x y l := by
  induction l with
  | nil => simp [score,costStep]
  | cons e l ih =>
    obtain ⟨a,w⟩ := e
    rw [score,score,costStep]
    unfold squareRow
    linarith only [ih,congrArg (fun z : ℤ => z * a * weight w x * weight w y) q.size]

def pagePair (p : Ray) (t z : ℕ) (ed : List ℕ) (l : List Cap) : Pair :=
  ⟨pageBlock p.n t p.r p.b z ed l,
    combine (fun x => put (index (get ed x)) (-pageStep p t z x l)) (2^t)⟩

theorem pages_along (h : Avoiding r b A) (q : Along p N r b u v)
    (e : valid t r xs ys es) {i : ℕ} (hi : i < xs.length) {l : List Cap}
    (ok : admissible t l = true) :
    Balanced (freq A (t+1) ys) u v (pagePair p t (get xs i) (es[i]?.getD []) l) := by
  let z := get xs i
  let F := fun x => count A (ins (matrix t z) x)
  refine ⟨∑ x ∈ range (2^t), -pageCost p.n t p.r p.b z x l * F x,
      ∑ x ∈ range (2^t), -pageStep p t z x l * F x,?_,?_,?_⟩
  · apply Represents.combine
    intro x hx
    unfold F
    rw [(test_eq h (e i hi x hx)).2]
    exact Represents.put _ (Nat.mod_lt _ (by decide : 0 < 65536)) (by simp [freq])
  · apply Represents.combine
    intro x hx
    unfold F
    rw [(test_eq h (e i hi x hx)).2]
    exact Represents.put _ (Nat.mod_lt _ (by decide : 0 < 65536)) (by simp [freq])
  have actual := mul_nonneg q.pos.le (pageCost_nn (z:=z) h ok)
  rw [mul_sum,mul_sum,←sum_add_distrib]
  rw [mul_sum] at actual
  refine le_trans (b:=-∑ x ∈ range (2^t), u*(pageCost N t r b z x l * F x)) ?_
    (neg_nonpos.mpr actual)
  rw [←sum_neg_distrib]
  apply sum_le_sum
  intro x _
  have nn : 0 ≤ F x := count_nn _ _
  linarith only [mul_le_mul_of_nonneg_right (page_affine q t z x l) nn]

def lines (t : ℕ) (fs : List (List ℕ)) (q x : ℕ) (f : ℕ → ℕ → ℤ) : Packet :=
  if index q = 0 then blank else
    combine (fun y => put (nextId t fs q y) (-f x (y/2))) (2^(t+1))

def squarePack (t : ℕ) (fs : List (List ℕ)) (ed : List ℕ) (f : ℕ → ℕ → ℤ) : Packet :=
  combine (fun x => lines t fs (get ed x) x f) (2^t)

theorem squarePack_eq (h : Avoiding r b A) (e : valid t r xs ys es)
    (e' : valid (t+1) r ys zs fs) {i : ℕ} (hi : i < xs.length) (f : ℕ → ℕ → ℤ) :
    Represents (freq A (t+2) zs) (squarePack t fs (es[i]?.getD []) f)
      (∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
        -f x (y/2) * count A (ins (ins (matrix t (get xs i)) x) y)) := by
  let H := matrix t (get xs i)
  apply Represents.combine
  intro x hx
  change Represents _ (lines t fs (move es i x) x f) _
  unfold lines
  by_cases no : index (move es i x) = 0
  · rw [ite_eq_left no]
    have eq (y : ℕ) (hy : y ∈ range (2^(t+1))) :
        -f x (y/2) * count A (ins (ins H x) y) = 0 := by
      rw [double_eq h e e' hi hx (mem_range.mp hy)]
      simp [nextId,no,freq]
    rw [sum_eq_zero eq]
    exact Represents.blank _
  rw [ite_eq_right no]
  apply Represents.combine
  intro y hy
  rw [double_eq h e e' hi hx hy]
  apply Represents.put
  · rw [nextId,ite_eq_right no]
    exact Nat.mod_lt _ (by decide)
  simp [freq]

def squarePair (p : Ray) (t : ℕ) (fs : List (List ℕ)) (ed : List ℕ)
    (l : List (ℕ × ℕ)) : Pair :=
  ⟨squarePack t fs ed (fun x y => score p.n t x y l),
    squarePack t fs ed (fun x y => costStep p t x y l)⟩

theorem squares_along (h : Avoiding r b A) (q : Along p N r b u v)
    (e : valid t r xs ys es) (e' : valid (t+1) r ys zs fs)
    {i : ℕ} (hi : i < xs.length) (lt : t < N) (l : List (ℕ × ℕ)) :
    Balanced (freq A (t+2) zs) u v (squarePair p t fs (es[i]?.getD []) l) := by
  refine ⟨_,_,squarePack_eq h e e' hi (fun x y => score p.n t x y l),
    squarePack_eq h e e' hi (fun x y => costStep p t x y l),?_⟩
  have actual := mul_nonneg q.pos.le (score_nn h (matrix t (get xs i)) l lt)
  apply le_trans _ (neg_nonpos.mpr actual)
  rw [mul_sum,mul_sum,←sum_add_distrib,mul_sum,←sum_neg_distrib]
  apply sum_le_sum
  intro x _
  rw [mul_sum,mul_sum,←sum_add_distrib,mul_sum,←sum_neg_distrib]
  apply sum_le_sum
  intro y _
  linarith only [congrArg (fun z : ℤ =>
    z * count A (ins (ins (matrix t (get xs i)) x) y)) (score_affine q t x (y/2) l)]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
