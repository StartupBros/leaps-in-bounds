module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! Lower bounds on ternary coverings by fixing two coordinates. -/

namespace LeapsInBounds.Proofs.TernaryCoveringTwoCoordinates

open Finset CoveringCode TernaryCoveringSphere

@[expose] public section

abbrev Symbol := Fin 3
abbrev Word (n : ℕ) := Fin n → Symbol

def row {n : ℕ} (C : Finset (Word (n+2))) (a : Symbol) :=
  (C.filter (fun c => c 0 = a)).card
def col {n : ℕ} (C : Finset (Word (n+2))) (b : Symbol) :=
  (C.filter (fun c => Fin.tail c 0 = b)).card
def cell {n : ℕ} (C : Finset (Word (n+2))) (a b : Symbol) :=
  (C.filter (fun c => c 0 = a ∧ Fin.tail c 0 = b)).card

/-- Suffix volume for a center that already differs in d prefix positions. -/
def sliceVolume (n R d : ℕ) := if d ≤ R then volume n (R-d) else 0

/-- In a two-coordinate slice each center contributes a base volume, an
increment for either matching symbol, and a correction for matching both. -/
theorem projection {n R : ℕ} (C : Finset (Word (n+2))) (hc : IsCovering R C)
    (a b : Symbol) (A B D : ℕ)
    (v₂ : sliceVolume n R 2 ≤ A) (v₁ : sliceVolume n R 1 ≤ A+B)
    (v₀ : sliceVolume n R 0 ≤ A+2*B+D) :
    3^n ≤ C.card*A + (row C a + col C b)*B + cell C a b*D := by
  let diff (c : Word (n+2)) :=
    (if c 0 = a then 0 else 1) + (if Fin.tail c 0 = b then 0 else 1 : ℕ)
  let suffix (c : Word (n+2)) := Fin.tail (Fin.tail c)
  let balls (c : Word (n+2)) : Finset (Word n) :=
    if diff c ≤ R then ball (suffix c) (R-diff c) else ∅
  have covers : (univ : Finset (Word n)) ⊆ C.biUnion balls := by
    intro w _
    obtain ⟨c,hc',hd⟩ := hc (Fin.cons a (Fin.cons b w))
    rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons, hammingDist_eq_tail,
        Fin.cons_zero, Fin.tail_cons] at hd
    have hh : diff c + hammingDist w (suffix c) ≤ R := by
      simpa only [diff,suffix,eq_comm, Nat.add_assoc] using hd
    have hr : diff c ≤ R := by omega
    exact mem_biUnion.mpr ⟨c,hc',by
      simpa [balls,hr,mem_ball] using (show hammingDist w (suffix c) ≤ R - diff c by omega)⟩
  have cap (c : Word (n+2)) : (balls c).card ≤
      A + (if c 0 = a then B else 0) + (if Fin.tail c 0 = b then B else 0) +
      (if c 0 = a ∧ Fin.tail c 0 = b then D else 0) := by
    have hcard : (balls c).card = sliceVolume n R (diff c) := by
      by_cases h : diff c ≤ R <;> simp [balls,sliceVolume,h,card_ball]
    rw [hcard]
    by_cases h : c 0 = a <;> by_cases k : Fin.tail c 0 = b <;>
      simp [diff,h,k] <;> omega
  calc 3^n = (univ : Finset (Word n)).card := by simp
       _ ≤ (C.biUnion balls).card := card_le_card covers
       _ ≤ ∑ c ∈ C, (balls c).card := card_biUnion_le
       _ ≤ _ := sum_le_sum (fun c _ => cap c)
       _ = _ := by
         simp_rw [sum_add_distrib, ← sum_filter]
         simp [row,col,cell,Nat.add_mul,Nat.add_assoc]

theorem sum_row {n : ℕ} (C : Finset (Word (n+2))) : ∑ a, row C a = C.card :=
  (card_eq_sum_card_fiberwise (f := fun c : Word (n+2) => c 0) (fun _ _ => mem_univ _)).symm
theorem sum_col {n : ℕ} (C : Finset (Word (n+2))) : ∑ b, col C b = C.card :=
  (card_eq_sum_card_fiberwise (f := fun c : Word (n+2) => Fin.tail c 0) (fun _ _ => mem_univ _)).symm
theorem sum_cell_row {n : ℕ} (C : Finset (Word (n+2))) (a : Symbol) : ∑ b, cell C a b = row C a := by
  have h := card_eq_sum_card_fiberwise (s := C.filter (fun c => c 0 = a))
    (t := (univ : Finset Symbol)) (f := fun c => Fin.tail c 0) (fun _ _ => mem_univ _)
  simpa [row,cell,filter_filter] using h.symm
theorem sum_cell_col {n : ℕ} (C : Finset (Word (n+2))) (b : Symbol) : ∑ a, cell C a b = col C b := by
  have h := card_eq_sum_card_fiberwise (s := C.filter (fun c => Fin.tail c 0 = b))
    (t := (univ : Finset Symbol)) (f := fun c => c 0) (fun _ _ => mem_univ _)
  simpa [col,cell,filter_filter,and_comm] using h.symm

/-- The historical lower bound of Blass and Litsyn (1998). In a hypothetical
covering with at most 53 centers, each second-coordinate symbol occurs at
least 17 and at most 19 times. Choose a first-coordinate symbol occurring
at most 17 times. Within that row a cell has at most five centers, giving
only 725 available words for a slice of size 729. -/
theorem lower_8_2 : LowerBound 3 8 2 54 := by
  intro C hc
  by_contra! hsmall
  have proj (a b : Symbol) :
      729 ≤ C.card + (row C a + col C b)*12 + cell C a b * 48 := by
    simpa using projection (n := 6) C hc a b 1 12 48 (by decide) (by decide) (by decide)
  have hr := sum_row (n := 6) C
  have ht := sum_col (n := 6) C
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero] at hr ht
  change row C 0 + (row C 1 + row C 2) = C.card at hr
  change col C 0 + (col C 1 + col C 2) = C.card at ht
  have mincol (b : Symbol) : 17 ≤ col C b := by
    have h := sum_cell_col (n := 6) C b
    simp [Fin.sum_univ_succ] at h
    change cell C 0 b + (cell C 1 b + cell C 2 b) = col C b at h
    have h₀ := proj 0 b
    have h₁ := proj 1 b
    have h₂ := proj 2 b
    omega
  have maxcol (b : Symbol) : col C b ≤ 19 := by
    have h₀ := mincol 0
    have h₁ := mincol 1
    have h₂ := mincol 2
    fin_cases b
    · change col C 0 ≤ 19; omega
    · change col C 1 ≤ 19; omega
    · change col C 2 ≤ 19; omega
  have smallrow : ∃ a : Symbol, row C a ≤ 17 := by
    by_contra! hn
    have h₀ := hn 0
    have h₁ := hn 1
    have h₂ := hn 2
    omega
  obtain ⟨a,ha⟩ := smallrow
  have smallcell : ∃ b : Symbol, cell C a b ≤ 5 := by
    have h := sum_cell_row (n := 6) C a
    simp [Fin.sum_univ_succ] at h
    change cell C a 0 + (cell C a 1 + cell C a 2) = row C a at h
    by_contra! hn
    have h₀ := hn 0
    have h₁ := hn 1
    have h₂ := hn 2
    omega
  obtain ⟨b,hb⟩ := smallcell
  have hc' := maxcol b
  have cut := proj a b
  omega

end
end LeapsInBounds.Proofs.TernaryCoveringTwoCoordinates
