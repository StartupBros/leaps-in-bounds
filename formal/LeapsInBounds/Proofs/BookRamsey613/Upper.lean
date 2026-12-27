module

public import LeapsInBounds.Proofs.BookRamsey613.Classes
public import LeapsInBounds.Proofs.BookRamsey613.Roots
public import LeapsInBounds.Proofs.BookRamsey613.Regular18
public import LeapsInBounds.Proofs.BookRamsey613.D17W1

@[expose] public section

/-! The upper bound for the books with six and thirteen pages. -/

open Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey613
open Flags

theorem upper39 : UpperBound 6 13 39 := by
  intro G
  classical
  by_contra! h
  obtain ⟨hr, hb⟩ := h
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V) (fun x => G.degree x) ⟨0, mem_univ _⟩
  generalize hd : G.degree v = d
  have high (x : V) : G.degree x ≤ d := (hv x (mem_univ _)).trans_eq hd
  by_cases small : d ≤ 17
  · have hi (x : V) := (high x).trans small
    obtain ⟨lo, w | w | w⟩ := degree_cases G hr hb hi
    · exact d17_w1 G hr hb lo hi w
    · refine no_low G (z := 5) (items := itemsW3) (bnd := caseW3.bnd)
        (salt := caseW3.salt) ?_ hr hb lo hi w
      exact exclW3
    · refine no_low G (z := 5) (items := itemsW5) (bnd := caseW5.bnd)
        (salt := caseW5.salt) ?_ hr hb lo hi w
      exact exclW5
  have big : d ≤ 24 := by
    by_contra! e
    exact large_degree G hr hb v (by omega) (by decide)
  have lower (x : V) (_ : x ≠ v) : 7 ≤ G.degree x :=
    (degree_ge G hr hb high x (by decide) (by decide)).2
  have upper (x : V) (_ : x ≠ v) := high x
  have : 18 ≤ d := by omega
  interval_cases d
  · by_cases reg : ∀ i, G.degree i = 18
    · exact regular18 G hr hb reg
    refine no_root G (z := 5) (items := itemsD18) (bnd := caseD18.bnd)
      (salt := caseD18.salt) ?_ hr hb v hd lower upper
    exact exclD18
  · refine no_root G (z := 5) (items := itemsD19) (bnd := caseD19.bnd)
      (salt := caseD19.salt) ?_ hr hb v hd lower upper
    exact exclD19
  · refine no_root G (z := 5) (items := itemsD20) (bnd := caseD20.bnd)
      (salt := caseD20.salt) ?_ hr hb v hd lower upper
    exact exclD20
  · refine no_root G (z := 5) (items := itemsD21) (bnd := caseD21.bnd)
      (salt := caseD21.salt) ?_ hr hb v hd lower upper
    exact exclD21
  · refine no_root G (z := 5) (items := itemsD22) (bnd := caseD22.bnd)
      (salt := caseD22.salt) ?_ hr hb v hd lower upper
    exact exclD22
  · refine no_root G (z := 5) (items := itemsD23) (bnd := caseD23.bnd)
      (salt := caseD23.salt) ?_ hr hb v hd lower upper
    exact exclD23
  · refine no_root G (z := 5) (items := itemsD24) (bnd := caseD24.bnd)
      (salt := caseD24.salt) ?_ hr hb v hd lower upper
    exact exclD24

end LeapsInBounds.Proofs.BookRamsey613
