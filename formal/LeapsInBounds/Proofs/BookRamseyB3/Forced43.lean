module

public import LeapsInBounds.Proofs.BookRamseyB3.Faces43
public import LeapsInBounds.Proofs.BookRamseyB3.At43Table0
public import LeapsInBounds.Proofs.BookRamseyB3.At43Table1
public import LeapsInBounds.Proofs.BookRamseyB3.At43Table2
public import LeapsInBounds.Proofs.BookRamseyB3.At43Table3
public import LeapsInBounds.Proofs.BookRamseyB3.At43Table4

@[expose] public section

/-! Every avoiding colouring on 43 vertices contains an ordinary triangle
with all three degrees 14 and two red pages on each of its edges. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

theorem forced (A : Mat) (h : Avoiding 2 19 A) : ∃ i j k, Tile A i j k := by
  by_contra! nt
  obtain ⟨z,hz⟩ := Middle.even_mass h
  have hd (i : V) : deg A i ≤ 25 := Series.max_degree h (by decide) i
  have low : 0 ≤ Middle.mass A := sum_nonneg fun i _ => deg_nonneg h i
  by_cases c : Middle.mass A ≤ 602
  · exact exclude sheet0 valid0 nt h (fun i => ⟨deg_nonneg h i,hd i⟩) low c
  by_cases e : Middle.mass A ≤ 608
  · exact exclude sheet1 valid1 nt h (fun i => ⟨deg_nonneg h i,hd i⟩)
      (show (604:ℤ) ≤ Middle.mass A by omega) e
  by_cases f : Middle.mass A ≤ 614
  · exact exclude sheet2 valid2 nt h (fun i => ⟨deg_nonneg h i,hd i⟩)
      (show (610:ℤ) ≤ Middle.mass A by omega) f
  by_cases g : Middle.mass A ≤ 620
  · exact exclude sheet3 valid3 nt h (fun i => ⟨deg_nonneg h i,hd i⟩)
      (show (616:ℤ) ≤ Middle.mass A by omega) g
  have hi := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  exact exclude sheet4 valid4 nt h (fun i => ⟨deg_nonneg h i,hd i⟩)
    (show (622:ℤ) ≤ Middle.mass A by omega) hi

end LeapsInBounds.Proofs.BookRamseyB3.At43
