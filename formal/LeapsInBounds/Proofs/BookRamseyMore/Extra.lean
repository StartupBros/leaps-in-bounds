module

public import LeapsInBounds.Proofs.BookRamseyMore.Series

@[expose] public section

/-! Weighted rows for the integer moment certificates. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {N t : ℕ} {A : Mat N} {r b : ℤ}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)}

def room (t : ℕ) (r b : ℤ) (z i j : ℕ) :=
  (if atBit t z i j = 1 then r else b) - used t z i j

def makes (t z i j x : ℕ) :=
  hit (atBit t z i j) (cell x i) (cell x j)

theorem room_eq (r b : ℤ) (z : ℕ) (i j : Fin t) :
    room t r b z i j = slack r b (matrix t z) i j := by rw [room,used_eq]; rfl

def localCharge (N t : ℕ) (r b : ℤ) (z : ℕ) (a : Cap × ℕ) (x y u : ℕ) :=
  let e := a.1
  (e.a:ℤ) * loc ((N:ℤ)-t) (room t r b z e.i e.j) (makes t z e.i e.j) (weight a.2) x y u

def localSum (N t : ℕ) (r b : ℤ) (z : ℕ) : List (Cap × ℕ) → ℕ → ℕ → ℕ → ℤ
  | [],_,_,_ => 0
  | a::l,x,y,u => localCharge N t r b z a x y u + localSum N t r b z l x y u

theorem local_nn (h : Avoiding r b A) (lt : t+2 ≤ N) {z : ℕ} {l : List (Cap × ℕ)}
    (ok : admissible t (l.map Prod.fst) = true) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ u ∈ range (2^(t+2)),
      localSum N t r b z l x (y/2) (u/2/2) *
        count A (ins (ins (ins (matrix t z) x) y) u) := by
  induction l with
  | nil => simp [localSum]
  | cons a l ih =>
    obtain ⟨e,w⟩ := a
    have he := of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have hl : admissible t (l.map Prod.fst) = true := List.all_eq_true.mpr
      fun u hu => List.all_eq_true.mp ok u (by simp [hu])
    let i : Fin t := ⟨e.i,by omega⟩
    let j : Fin t := ⟨e.j,he.2⟩
    have ne : i ≠ j := fun eq => he.1.ne (congrArg Fin.val eq)
    have row := mul_nonneg (Int.natCast_nonneg e.a) (loc_nn h (matrix t z) (weight w) ne lt)
    rw [←room_eq] at row
    simp only [localSum,localCharge,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg row (ih hl)

theorem local_ok (h : Avoiding r b A) (lt : t+2 < 16) (card : t+2 ≤ N)
    (e : valid t r xs ys es) (e' : valid (t+1) r ys zs fs) (e'' : valid (t+2) r zs ws gs)
    {i : ℕ} (hi : i < xs.length) {l : List (Cap × ℕ)}
    (ok : admissible t (l.map Prod.fst) = true) :
    Nonpos (freq A (t+3) ws)
      (triplePack t fs gs (es[i]?.getD []) (localSum N t r b (get xs i) l)) := by
  refine ⟨_,?_,triplePack_eq h lt e e' e'' hi (localSum N t r b (get xs i) l)⟩
  simp only [neg_mul,sum_neg_distrib]
  exact neg_nonpos.mpr (local_nn h card ok)

def pairTerms (N t : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℤ
  | [],_,_,_,_ => 0
  | (a,w)::l,x,y,z,u => (a:ℤ)*quartet N t (weight w) x y z u + pairTerms N t l x y z u

theorem pairTerms_nn (h : Avoiding r b A) (card : t+3 ≤ N) (H : Mat t) (l : List (ℕ × ℕ)) :
    0 ≤ fourCount A H (pairTerms N t l) := by
  induction l with
  | nil => simp [fourCount,pairTerms]
  | cons e l ih =>
    obtain ⟨a,w⟩ := e
    have z := mul_nonneg (Int.natCast_nonneg a) (quartet_nn h H (weight w) card)
    unfold fourCount at z ih ⊢
    simp only [pairTerms,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg z ih

theorem pairs_ok (h : Avoiding r b A) (lt : t+3 < 16) (card : t+3 ≤ N)
    (e : valid t r xs ys es) (e' : valid (t+1) r ys zs fs) (e'' : valid (t+2) r zs ws gs)
    (e''' : valid (t+3) r ws vs hs) {i : ℕ} (hi : i < xs.length) (l : List (ℕ × ℕ)) :
    Nonpos (freq A (t+4) vs) (fourPack t fs gs hs (es[i]?.getD []) (pairTerms N t l)) :=
  ⟨_,neg_nonpos.mpr (pairTerms_nn h card _ _),fourPack_eq h lt e e' e'' e''' hi _⟩

structure DoubleCap where
  i : ℕ
  j : ℕ
  a : ℕ
  c : ℕ
  factor : ℕ

def enabled (t : ℕ) (l : List DoubleCap) :=
  l.all fun e => decide (e.i < e.j ∧ e.j < t ∧ e.a < e.c ∧ e.c < t)

def bill (N t : ℕ) (r b : ℤ) (z : ℕ) (e : DoubleCap) (x y : ℕ) :=
  (e.factor:ℤ)*productRow ((N:ℤ)-t) (room t r b z e.i e.j) (room t r b z e.a e.c)
    (makes t z e.i e.j) (makes t z e.a e.c) x y

def both (N t : ℕ) (r b : ℤ) (z : ℕ) : List DoubleCap → ℕ → ℕ → ℤ
  | [],_,_ => 0
  | e::l,x,y => bill N t r b z e x y + both N t r b z l x y

theorem both_nn (h : Avoiding r b A) (lt : t < N) {z : ℕ} {l : List DoubleCap}
    (ok : enabled t l = true) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
      both N t r b z l x (y/2) * count A (ins (ins (matrix t z) x) y) := by
  induction l with
  | nil => simp [both]
  | cons e l ih =>
    have he := of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have hl : enabled t l = true := List.all_eq_true.mpr
      fun u hu => List.all_eq_true.mp ok u (by simp [hu])
    let i : Fin t := ⟨e.i,by omega⟩
    let j : Fin t := ⟨e.j,he.2.1⟩
    let a : Fin t := ⟨e.a,by omega⟩
    let c : Fin t := ⟨e.c,he.2.2.2⟩
    have ne : i ≠ j := fun eq => he.1.ne (congrArg Fin.val eq)
    have ne' : a ≠ c := fun eq => he.2.2.1.ne (congrArg Fin.val eq)
    have row := mul_nonneg (Int.natCast_nonneg e.factor) (product_nn h (matrix t z) ne ne' lt)
    rw [←room_eq,←room_eq] at row
    simp only [both,bill,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg row (ih hl)

theorem both_ok (h : Avoiding r b A) (e : valid t r xs ys es) (e' : valid (t+1) r ys zs fs)
    {i : ℕ} (hi : i < xs.length) (lt : t < N) {l : List DoubleCap} (ok : enabled t l = true) :
    Nonpos (freq A (t+2) zs)
      (squarePack t fs (es[i]?.getD []) (both N t r b (get xs i) l)) := by
  refine ⟨_,?_,squarePack_eq h e e' hi (both N t r b (get xs i) l)⟩
  simp only [neg_mul,sum_neg_distrib]
  exact neg_nonpos.mpr (both_nn h lt ok)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
