module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! The red graph is K_{s+1,s+1}. A blue spine and its pages all lie
in a single part, whose size is only s+1. -/
namespace LeapsInBounds.Proofs.BookRamseyMore
open LeapsInBounds.BookRamsey
open Finset

theorem familyLower {m : ℕ} (s : ℕ) (hm : 0 < m) : LowerBound m s (2*s+3) := by
  let V := Fin (2*s+3-1)
  let R (i j : V) := (i.val ≤ s ∧ s < j.val) ∨ (j.val ≤ s ∧ s < i.val)
  let G : SimpleGraph V := {
    Adj := R
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun i h => by unfold R at h; omega⟩
  }
  have blue (u v : V) (h : Gᶜ.Adj u v) : u ≠ v ∧ ¬ R u v := h
  refine ⟨G,?_,?_⟩
  · rintro ⟨i,j,r,t,ht,he⟩
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < t.card by omega)
    obtain ⟨u,v⟩ := he k hk
    change R i j at r
    change R i k at u
    change R j k at v
    unfold R at *
    omega
  rintro ⟨i,j,b,t,ht,he⟩
  obtain ⟨ne,ij⟩ := blue i j b
  have hi : i ∉ t := fun hi => (blue i i (he i hi).1).1 rfl
  have hj : j ∉ t := fun hj => (blue j j (he j hj).2).1 rfl
  let U := insert i (insert j t)
  have sz : U.card = s+2 := by
    have hh : i ∉ insert j t := by simp [ne,hi]
    rw [show U = insert i (insert j t) from rfl,card_insert_of_notMem hh,
      card_insert_of_notMem hj,ht]
  let f (u : V) := if i.val ≤ s then u.val else u.val - (s+1)
  have part (u : V) (hu : u ∈ U) : ¬ R i u := by
    rw [show U = insert i (insert j t) from rfl,mem_insert,mem_insert] at hu
    rcases hu with rfl|rfl|ht'
    · unfold R; omega
    · exact ij
    · exact (blue i u (he u ht').1).2
  have ran : U.image f ⊆ range (s+1) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    have := part u hu
    have := u.isLt
    unfold R V at *
    rw [mem_range]
    unfold f
    split <;> omega
  have inj : Set.InjOn f U := by
    intro u hu v hv eq
    have := part u hu
    have := part v hv
    unfold f at eq
    unfold R at *
    apply Fin.ext
    split at eq <;> omega
  have w := card_le_card ran
  rw [card_image_of_injOn inj,card_range,sz] at w
  omega

end LeapsInBounds.Proofs.BookRamseyMore
