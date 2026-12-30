module
public import LeapsInBounds.Proofs.ElevenLarge

/-!
# From the finite signature checks to two coordinate sets
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

variable {A : Mat} {S T : Bag} {s : Sig}

def Available (A : Mat) (S T : Bag) :=
  Closed A T ∧ Disjoint S T ∧ T.Nonempty

theorem Closed.rest (p : Nice A) (c : Closed A S) (ne : S ≠ univ) :
    Available A S Sᶜ := by
  refine ⟨?_,disjoint_compl_right,?_⟩
  · intro x hx y hy
    simp at hx hy
    exact (sym p.1.pd y x).trans (c y hy x hx)
  · by_contra! h
    exact ne (by simpa using h)

theorem choose (p : Nice A) (c : Closed A S) (ne : S ≠ univ) :
    ∃ T, Available A S T ∧ Conn A T ∧ ∀ U, Available A S U → T.card ≤ U.card := by
  classical
  let L := univ.filter (Available A S)
  have hL (U : Bag) : U ∈ L ↔ Available A S U := by simp [L]
  obtain ⟨T,ht,m⟩ := L.exists_min_image card ⟨_,(hL _).mpr (c.rest p ne)⟩
  have least (U) (hu : Available A S U) := m U ((hL U).mpr hu)
  obtain ⟨ct,d,nn⟩ := (hL _).mp ht
  refine ⟨T,⟨ct,d,nn⟩,?_,least⟩
  intro U sub u ne
  by_contra! bad
  have cu : Closed A U := by
    intro i hi j hj
    by_cases t : j ∈ T
    · have e := bad j t hj i hi
      have ij : i ≠ j := fun e => hj (e ▸ hi)
      exact (p.2 i j ij).resolve_right fun q => e ((sym p.1.pd i j).trans q)
    · exact ct _ (sub hi) _ t
  exact ne (eq_of_subset_of_card_le sub (least U ⟨cu,d.mono_right sub,u⟩))

theorem walkEnd (p : Nice A) (big : 108046319616 ≤ vol A univ)
    (k lo : ℕ) (a : Record A S s) (h : walk k lo s = true)
    (fuel : 11 ≤ S.card + k) (floor : ∀ U, Available A S U → lo ≤ U.card) :
    ∃ r, Record A univ r ∧ finalTest r = true := by
  induction k generalizing lo S s with
  | zero =>
    have eq : S = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa [V] using fuel)
    subst S
    have n : s.n = 11 := by simpa [V] using a.2.1.symm
    exact ⟨s,a,by simpa [visit,n] using inspect h⟩
  | succ k ih =>
    have len := a.2.1
    by_cases eq : S = univ
    · subst S
      have n : s.n = 11 := by simpa [V] using len.symm
      exact ⟨s,a,by simpa [visit,n] using inspect h⟩
    obtain ⟨T,⟨ct,d,nn⟩,c,least⟩ := choose p a.1 eq
    have l := floor T ⟨ct,d,nn⟩
    have pos := card_pos.mpr nn
    have le : S.card + T.card ≤ 11 := by
      rw [← card_union_of_disjoint d]
      exact (card_le_univ _).trans (by simp [V])
    have full : 6 ≤ T.card → S ∪ T = univ := by
      intro large
      by_contra no
      have closed : Closed A (S ∪ T) := by
        intro i hi j hj
        rw [mem_union,not_or] at hj
        exact (mem_union.mp hi).elim (fun g => a.1 i g _ hj.1) (fun g => ct i g _ hj.2)
      have rem := closed.rest p no
      have r := least _ ⟨rem.1,rem.2.1.mono_left subset_union_left,rem.2.2⟩
      rw [card_compl,card_union_of_disjoint d] at r
      simp only [V,Fintype.card_fin] at r
      omega
    by_cases more : 6 ≤ T.card
    · have n : S.card + T.card = 11 := by
        rw [← card_union_of_disjoint d,full more]
        simp [V]
      have b := large p a (inspect h) c d n more
      rw [full more] at b
      exact (big.not_gt b).elim
    obtain ⟨x,hx⟩ := nn
    obtain ⟨U,u,_,g⟩ := select p c hx pos le_rfl
    have e := eq_of_subset_of_card_le u g.size.ge
    subst U
    obtain ⟨_,b,m,w⟩ := g
    have h' := advance h pos l (by omega) (by omega) (verified pos (by omega) m)
    exact ih T.card (merge p a (record p ct w) d) h'
      (by rw [card_union_of_disjoint d]; omega)
      (fun Z hz => least Z ⟨hz.1,hz.2.1.mono_left subset_union_left,hz.2.2⟩)

end LeapsInBounds.Proofs.Eleven
