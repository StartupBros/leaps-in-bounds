module

public import LeapsInBounds.Proofs.BookRamseyMore.Packets

@[expose] public section

/-! The two row families, combined over all weights on each root.
Packets store the negative of a nonnegative expression. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

variable {N t : ℕ} {r b : ℤ} {A : Mat N} {xs ys zs : List ℕ} {es fs : List (List ℕ)}

def used (t z i j : ℕ) :=
  total (fun k => if k=i ∨ k=j then 0 else
    hit (atBit t z i j) (atBit t z i k) (atBit t z j k)) t

theorem used_eq (z : ℕ) (i j : Fin t) : used t z i j = inside (matrix t z) i j := by
  rw [used,total_range,←Fin.sum_univ_eq_sum_range]
  simp only [inside,matrix,Fin.val_inj]

structure Cap where
  i : ℕ
  j : ℕ
  a : ℕ

def coeff (N t : ℕ) (r b : ℤ) (z : ℕ) (e : Cap) (x : ℕ) :=
  let c := atBit t z e.i e.j
  (e.a:ℤ) * ((if c = 1 then r else b) - used t z e.i e.j -
    ((N:ℤ)-t)*hit c (cell x e.i) (cell x e.j))

def pageCost (N t : ℕ) (r b : ℤ) (z x : ℕ) : List Cap → ℤ
  | [] => 0
  | e::l => coeff N t r b z e x + pageCost N t r b z x l

def admissible (t : ℕ) (l : List Cap) := l.all fun e => decide (e.i < e.j ∧ e.j < t)

theorem pageCost_nn (h : Avoiding r b A) {z : ℕ} {l : List Cap}
    (ok : admissible t l = true) :
    0 ≤ ∑ x ∈ range (2^t), pageCost N t r b z x l * count A (ins (matrix t z) x) := by
  induction l with
  | nil => simp [pageCost]
  | cons e l ih =>
    have eh := of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have et : admissible t l = true := List.all_eq_true.mpr
      fun a ha => List.all_eq_true.mp ok a (by simp [ha])
    let i : Fin t := ⟨e.i,by omega⟩
    let j : Fin t := ⟨e.j,eh.2⟩
    have ne : i ≠ j := fun eq => eh.1.ne (congrArg Fin.val eq)
    have row := mul_nonneg (Int.natCast_nonneg e.a) (pageRow_nn h (matrix t z) ne)
    have eq (x : ℕ) : coeff N t r b z e x = (e.a:ℤ) * pageRow N r b (matrix t z) i j x := by
      unfold pageRow slack
      rw [←used_eq]
      rfl
    simp only [pageCost,eq,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg row (ih et)

def pageBlock (N t : ℕ) (r b : ℤ) (z : ℕ) (ed : List ℕ) (l : List Cap) : Packet :=
  combine (fun x => put (index (get ed x)) (-pageCost N t r b z x l)) (2^t)

theorem pages_ok (h : Avoiding r b A) (v : valid t r xs ys es) {i : ℕ} (hi : i < xs.length)
    {l : List Cap} (ok : admissible t l = true) :
    Nonpos (freq A (t+1) ys)
      (pageBlock N t r b (get xs i) (es[i]?.getD []) l) := by
  let z := get xs i
  let cost := fun x => pageCost N t r b z x l
  refine ⟨∑ x ∈ range (2^t), -(cost x) * count A (ins (matrix t z) x),?_,?_⟩
  · simp only [neg_mul,sum_neg_distrib]
    exact neg_nonpos.mpr (pageCost_nn h ok)
  unfold pageBlock
  apply Represents.combine
  intro x hx
  rw [(test_eq h (v i hi x hx)).2]
  exact Represents.put _ (Nat.mod_lt _ (by decide : 0 < 65536)) (by simp [freq])

/-- Little-endian 16-bit fields centered at 32768 encode an arbitrary weight function. -/
def weight (w x : ℕ) : ℤ := ((w / 65536^x % 65536 : ℕ) : ℤ) - 32768

def score (N t i j : ℕ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (a,w)::l => (a:ℤ) * squareRow N t (weight w) i j + score N t i j l

theorem score_nn (h : Avoiding r b A) (H : Mat t) (l : List (ℕ × ℕ)) (lt : t < N) :
    0 ≤ (∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), score N t x (y/2) l * count A (ins (ins H x) y)) := by
  induction l with
  | nil => simp [score]
  | cons a l ih =>
    obtain ⟨a,w⟩ := a
    simp only [score,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (squareRow_nn h H _ lt)) ih

def sqLine (N t : ℕ) (fs : List (List ℕ)) (l : List (ℕ × ℕ)) (q x : ℕ) : Packet :=
  if index q = 0 then blank else
    combine (fun y => put (nextId t fs q y) (-score N t x (y/2) l)) (2^(t+1))

def sqBlock (N t : ℕ) (fs : List (List ℕ)) (ed : List ℕ) (l : List (ℕ × ℕ)) : Packet :=
  combine (fun x => sqLine N t fs l (get ed x) x) (2^t)

theorem squares_ok (h : Avoiding r b A) (v : valid t r xs ys es) (u : valid (t+1) r ys zs fs)
    {i : ℕ} (hi : i < xs.length) (lt : t < N) (l : List (ℕ × ℕ)) :
    Nonpos (freq A (t+2) zs) (sqBlock N t fs (es[i]?.getD []) l) := by
  let H := matrix t (get xs i)
  refine ⟨∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), -score N t x (y/2) l * count A (ins (ins H x) y),
    ?_,?_⟩
  · simp only [neg_mul,sum_neg_distrib]
    exact neg_nonpos.mpr (score_nn h H l lt)
  unfold sqBlock
  apply Represents.combine
  intro x hx
  change Represents _ (sqLine N t fs l (move es i x) x) _
  unfold sqLine
  by_cases no : index (move es i x) = 0
  · rw [ite_eq_left no]
    have eq (y : ℕ) (hy : y ∈ range (2^(t+1))) :
        -score N t x (y/2) l * count A (ins (ins H x) y) = 0 := by
      rw [double_eq h v u hi hx (mem_range.mp hy)]
      simp [nextId,no,freq]
    rw [sum_eq_zero eq]
    exact Represents.blank _
  rw [ite_eq_right no]
  apply Represents.combine
  intro y hy
  rw [double_eq h v u hi hx hy]
  apply Represents.put
  · rw [nextId,ite_eq_right no]
    exact Nat.mod_lt _ (by decide)
  simp [freq]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
