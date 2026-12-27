module

public import LeapsInBounds.Proofs.BookRamsey616.Classes
public import LeapsInBounds.Proofs.BookRamsey616.Roots
public import LeapsInBounds.Proofs.BookRamsey616.D19W1

@[expose] public section

/-! The upper bound for the books with six and sixteen pages. -/

open Finset LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey616
open Flags

theorem upper45 : UpperBound 6 16 45 := by
  intro G
  classical
  by_contra! h
  obtain ⟨hr, hb⟩ := h
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V) (fun x => G.degree x) ⟨0, mem_univ _⟩
  generalize hd : G.degree v = d
  have high (x : V) : G.degree x ≤ d := (hv x (mem_univ _)).trans_eq hd
  by_cases small : d ≤ 19
  · have hi (x : V) := (high x).trans small
    obtain ⟨lo, w | w | w⟩ := degree_cases G hr hb hi
    · exact d19_w1 G hr hb lo hi w
    · refine no_low G (z := 5) (items := itemsW3) (bnd := caseW3.bnd)
        (salt := caseW3.salt) ?_ hr hb lo hi w
      exact exclW3
    · refine no_low G (z := 5) (items := itemsW5) (bnd := caseW5.bnd)
        (salt := caseW5.salt) ?_ hr hb lo hi w
      exact exclW5
  have big : d ≤ 26 := hd ▸ (degree_range G hr hb v).2
  have lower (x : V) (_ : x ≠ v) := (degree_range G hr hb x).1
  have upper (x : V) (_ : x ≠ v) := high x
  have : 20 ≤ d := by omega
  interval_cases d
  · refine no_root G (z := 5) (items := itemsD20) (bnd := caseD20.bnd)
      (salt := caseD20.salt) ?_ hr hb v hd (fun x _ => degree_min20 G hr hb high x) upper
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
  · refine no_root G (z := 5) (items := itemsD25) (bnd := caseD25.bnd)
      (salt := caseD25.salt) ?_ hr hb v hd lower upper
    exact exclD25
  · refine no_root G (z := 5) (items := itemsD26) (bnd := caseD26.bnd)
      (salt := caseD26.salt) ?_ hr hb v hd lower upper
    exact exclD26

end LeapsInBounds.Proofs.BookRamsey616
