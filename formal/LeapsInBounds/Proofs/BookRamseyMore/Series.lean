module

public import LeapsInBounds.Proofs.BookRamseyMore.Travel
public import LeapsInBounds.Proofs.BookRamseyMore.Quartets

@[expose] public section

/-! Linear combinations on three and four extensions, grouped according to
the first added vertex to permit small, independently checked arithmetic steps. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
variable {N t : ℕ} {A : Mat N} {r b : ℤ} {H : Mat t} {q : ℕ}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)}

def lastPack (t : ℕ) (es : List (List ℕ)) (q : ℕ) (f : ℕ → ℤ) : Packet :=
  if index q = 0 then blank else
    combine (fun x => put (index (move es (index q-1) (shuffle t (permCode q) x))) (-f x)) (2^t)

theorem lastPack_eq (a : Seen A H xs q) (h : Avoiding r b A)
    (e : valid t r xs ys es) (lt : t < 16) (f : ℕ → ℤ) :
    Represents (freq A (t+1) ys) (lastPack t es q f)
      (∑ x ∈ range (2^t), -f x * count A (ins H x)) := by
  unfold lastPack
  by_cases no : index q=0
  · have hz x (hx : x ∈ range (2^t)) : -f x * count A (ins H x) = 0 := by
      rw [a.last h e lt (mem_range.mp hx),ite_eq_left no]
      simp [freq]
    rw [ite_eq_left no,sum_eq_zero hz]
    exact Represents.blank _
  rw [ite_eq_right no]
  apply Represents.combine
  intro x hx
  rw [a.last h e lt hx,ite_eq_right no]
  exact Represents.put _ (Nat.mod_lt _ (by decide : 0 < 65536)) (by simp [freq])

def thirdLine (t : ℕ) (fs gs : List (List ℕ)) (ed : List ℕ)
    (f : ℕ → ℕ → ℕ → ℤ) (x : ℕ) : Packet :=
  combine (fun y => lastPack (t+2) gs (advance (t+1) fs (get ed x) y)
     (fun z => f x (y/2) (z/2/2))) (2^(t+1))

def triplePack (t : ℕ) (fs gs : List (List ℕ)) (ed : List ℕ) (f : ℕ → ℕ → ℕ → ℤ) :=
  combine (thirdLine t fs gs ed f) (2^t)

theorem triplePack_eq (h : Avoiding r b A) (lt : t+2 < 16) (e : valid t r xs ys es)
    (e' : valid (t+1) r ys zs fs) (e'' : valid (t+2) r zs ws gs)
    {i : ℕ} (hi : i < xs.length) (f : ℕ → ℕ → ℕ → ℤ) :
    Represents (freq A (t+3) ws) (triplePack t fs gs (es[i]?.getD []) f)
      (∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ z ∈ range (2^(t+2)),
        -f x (y/2) (z/2/2) * count A (ins (ins (ins (matrix t (get xs i)) x) y) z)) := by
  apply Represents.combine
  intro x hx
  apply Represents.combine
  intro y hy
  exact lastPack_eq ((seen_first h e hi hx).advance h e' (by omega) hy) h e'' lt
    (fun z => f x (y/2) (z/2/2))

def fourthLine (t : ℕ) (fs gs hs : List (List ℕ)) (ed : List ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℤ) (x y : ℕ) : Packet :=
  let q := advance (t+1) fs (get ed x) y
  combine (fun z => lastPack (t+3) hs (advance (t+2) gs q z) (f x y z)) (2^(t+2))

def fourthGroup (t : ℕ) (fs gs hs : List (List ℕ)) (ed : List ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℤ) (x : ℕ) : Packet :=
  combine (fourthLine t fs gs hs ed f x) (2^(t+1))

def fourPack (t : ℕ) (fs gs hs : List (List ℕ)) (ed : List ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  combine (fourthGroup t fs gs hs ed f) (2^t)

theorem fourPack_eq (h : Avoiding r b A) (lt : t+3 < 16) (e : valid t r xs ys es)
    (e' : valid (t+1) r ys zs fs) (e'' : valid (t+2) r zs ws gs)
    (e''' : valid (t+3) r ws vs hs) {i : ℕ} (hi : i < xs.length)
    (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
    Represents (freq A (t+4) vs) (fourPack t fs gs hs (es[i]?.getD []) f)
      (-fourCount A (matrix t (get xs i)) f) := by
  simp only [fourCount,←sum_neg_distrib,←neg_mul]
  apply Represents.combine
  intro x hx
  apply Represents.combine
  intro y hy
  apply Represents.combine
  intro z hz
  exact lastPack_eq (((seen_first h e hi hx).advance h e' (by omega) hy).advance h e''
    (by omega) hz) h e''' lt (f x y z)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
