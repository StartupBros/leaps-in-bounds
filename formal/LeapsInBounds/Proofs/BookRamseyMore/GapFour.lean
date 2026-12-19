module

public import LeapsInBounds.Proofs.BookRamseyMore.GapParity

@[expose] public section

/-!
For all book sizes at distance four the upper bound is 4s−7,
with the sole possible exception of s=70. The existence of a graph
meeting the parameters below is left open.
-/
namespace LeapsInBounds.Proofs.BookRamseyMore
open LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyWeighted
open Finset Gap
set_option maxHeartbeats 1600000

theorem gapFour (s : ℕ) (ge : 5 ≤ s) (ne : s ≠ 70) :
    UpperBound (s-4) s (4*s-7) := by
  apply upperBound_of_no_avoiding (r:=(s:ℤ)-5) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  have size : ((4*s-7:ℕ):ℤ)=4*(s:ℤ)-7 := by omega
  exact ne (System.exceptional ge size (system h size))

theorem upper_9_13 : UpperBound 9 13 45 := gapFour 13 (by decide) (by decide)

/-- A red strongly regular graph with parameters (273,136,65,70).
The fields count degrees and common neighbours in its adjacency matrix. -/
structure SRG273 (G : SimpleGraph (Fin 273)) : Prop where
  degree : ∀ i, deg (graphMatrix G) i = 136
  edge : ∀ i j, G.Adj i j → common (graphMatrix G) i j = 65
  nonedge : ∀ i j, i ≠ j → ¬G.Adj i j → common (graphMatrix G) i j = 70

theorem necessarily_regular (G : SimpleGraph (Fin 273))
    (hr : ¬HasBook G 66) (hb : ¬HasBook Gᶜ 70) : SRG273 G := by
  let A := graphMatrix G
  have h : Avoiding ((70:ℤ)-5) ((70:ℤ)-1) A :=
    avoiding_graphMatrix (by decide) (by decide) G hr hb
  let B := system h (by decide)
  have all := B.all_high (by decide)
  have dd (i) : deg A i = 136 := by
    have p : deg A i - (2*70-5) = 1 := all i
    omega
  have tight i j : deficit (70-5) (70-1) A i j = 0 :=
    B.clean (B.high (all i)) j
  refine ⟨dd,?_,?_⟩
  · intro i j aj
    have z : A i j = 1 := (graphMatrix_one_iff _ _ _).mpr aj
    have ne : i≠j := red_ne h z
    have e := tight i j
    rw [deficit,ite_eq_right ne,dd,dd,z] at e
    change common A i j = 65
    norm_num at e;omega
  intro i j ne aj
  have z : A i j = 0 := (graphMatrix_zero_iff _ _ _).mpr aj
  have e := tight i j
  rw [deficit,ite_eq_right ne,dd,dd,z] at e
  change common A i j = 70
  norm_num at e;omega

theorem book_forces_common {N m : ℕ} {G : SimpleGraph (Fin N)} (h : HasBook G m) :
    ∃ i j, G.Adj i j ∧ (m:ℤ) ≤ common (graphMatrix G) i j := by
  classical
  obtain ⟨i,j,hij,S,c,e⟩ := h
  refine ⟨i,j,hij,?_⟩
  have unit k (hk : k∈S) : graphMatrix G i k * graphMatrix G k j = 1 := by
    rw [(graphMatrix_one_iff _ _ _).mpr (e k hk).1,
        (graphMatrix_one_iff _ _ _).mpr (e k hk).2.symm,one_mul]
  have co : (∑ k ∈ S, graphMatrix G i k * graphMatrix G k j) = m := by
    rw [sum_congr rfl unit];simp [c]
  rw [←co,common]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
  intro k _ _
  unfold graphMatrix
  split_ifs <;> decide

theorem regular_avoids {G : SimpleGraph (Fin 273)} (p : SRG273 G) :
    ¬HasBook G 66 ∧ ¬HasBook Gᶜ 70 := by
  have too_many (H : SimpleGraph (Fin 273)) : ¬HasBook H 274 := by
    rintro ⟨_,_,_,u,s,_⟩
    have e := card_le_univ u
    rw [Fintype.card_fin] at e
    omega
  have trivialCaps : Avoiding 273 273 (graphMatrix G) :=
    avoiding_graphMatrix (by decide) (by decide) G (too_many _) (too_many _)
  constructor
  · intro r
    obtain ⟨i,j,a,c⟩ := book_forces_common r
    rw [p.edge i j a] at c
    omega
  intro b
  obtain ⟨i,j,a,c⟩ := book_forces_common b
  have blue : i ≠ j ∧ ¬G.Adj i j := a
  rw [←graphMatrix_compl,blue_common_on_pair trivialCaps _ _ blue.1,
    p.degree,p.degree,p.nonedge i j blue.1 blue.2,
    (graphMatrix_zero_iff _ _ _).mpr blue.2] at c
  omega

theorem exceptional_iff : LowerBound 66 70 274 ↔
    ∃ G : SimpleGraph (Fin 273), SRG273 G := by
  constructor
  · rintro ⟨G,r,b⟩
    exact ⟨G,necessarily_regular G r b⟩
  rintro ⟨G,p⟩
  exact ⟨G,regular_avoids p⟩

theorem exceptional_upper : UpperBound 66 70 274 := by
  apply upperBound_of_no_avoiding (r:=65) (b:=69) (by decide) (by decide)
  intro A h
  have nn : 0 ≤ ∑ i, rowDeficit 65 69 A i :=
    sum_nonneg fun i _ => row_deficit_nonnegative h i
  rw [global_deficit_sum _ _ h.symm] at nn
  have pt d : beta 274 65 69 d < 0 := by
    unfold beta
    norm_num
    nlinarith [sq_nonneg (6*d-815)]
  have neg := sum_neg (s:=univ) (fun i _ => pt (deg A i)) univ_nonempty
  exact (not_lt_of_ge nn) neg

end LeapsInBounds.Proofs.BookRamseyMore
