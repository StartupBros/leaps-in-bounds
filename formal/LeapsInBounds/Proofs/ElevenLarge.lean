module
public import LeapsInBounds.Proofs.ElevenPieces

/-!
# Excluding a connected component with at least six vertices
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

variable {A : Mat} {S T U : Bag} {s : Sig} {i : V} {n : ℕ}

theorem localRate (p : Nice A) (a : Record A S s) (test : major s = true)
    (g : Grown A U 3) (hi : i ∉ U) (touch : ∃ j ∈ U, A i j = 3)
    (dis : Disjoint S (insert i U)) :
    vol A (insert i (S ∪ U)) / vol A (S ∪ U) ≤ (rate s:ℝ) / 1000 := by
  obtain ⟨_,c,m,h⟩ := g
  obtain ⟨v,hv,b⟩ := extendChart p h hi (.inr touch)
  have pair : (stats c,stats (grow c v)) ∈ pairings :=
    List.mem_flatMap.mpr ⟨c,m,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
  simp only [major,Bool.and_eq_true_iff] at test
  have t : 1000 * (join s (stats (grow c v))).e ≤ rate s * (join s (stats c)).e :=
    of_decide_eq_true (List.all_eq_true.mp test.1.2 _ pair)
  rw [div_le_div_iff₀ (pos p.1.pd _) (by norm_num : (0:ℝ)<1000),
    ← union_insert,append_value p a b dis,
    append_value p a h (dis.mono_right (subset_insert _ _)),mul_comm _ (1000:ℝ)]
  exact_mod_cast t

theorem growth (p : Nice A) (a : Record A S s) (test : major s = true)
    (c : Conn A T) (dis : Disjoint S T) (m : ℕ) (sub : U ⊆ T)
    (g : Grown A U n) (lo : 3 ≤ n) (size : n + m = T.card) :
    vol A (S ∪ T) ≤ vol A (S ∪ U) * ((rate s:ℝ)/1000)^m := by
  induction m generalizing U n with
  | zero =>
    have eq := eq_of_subset_of_card_le sub (by rw [g.size]; omega)
    simp [eq]
  | succ m ih =>
    obtain ⟨i,it,iu,touch⟩ := c U sub (card_pos.mp (by rw [g.size]; omega))
      (by intro e; have z := g.size; rw [e] at z; omega)
    obtain ⟨j,hj,y⟩ := touch
    obtain ⟨W,w,jw,b⟩ := select p g.1 hj (by decide : 0 < 3) (by rw [g.size]; exact lo)
    have r := localRate p a test b (fun h => iu (w h)) ⟨j,jw,y⟩
      (dis.mono_right (insert_subset it (w.trans sub)))
    have out : i ∉ S ∪ U := fun e => (mem_union.mp e).elim
      (fun z => disjoint_left.mp dis z it) iu
    have step := (div_le_iff₀ (pos p.1.pd _)).mp
      ((ratio p.1 (union_subset_union (Subset.refl S) w) out).trans r)
    have next := ih (insert_subset it sub) (more p g iu ⟨j,hj,y⟩) (by omega) (by omega)
    have z : 0 ≤ rate s := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1
    have z' : 0 ≤ (rate s : ℝ) := by exact_mod_cast z
    rw [union_insert] at next
    apply next.trans
    apply (mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ ((rate s:ℝ)/1000)^m)).trans
    exact le_of_eq (by rw [pow_succ]; ring)

theorem large (p : Nice A) (a : Record A S s) (ok : visit s = true)
    (c : Conn A T) (dis : Disjoint S T) (n : S.card + T.card = 11) (lo : 6 ≤ T.card) :
    vol A (S ∪ T) < 108046319616 := by
  have len := a.2.1
  have test : major s = true := by
    simpa [visit,show s.n ≠ 11 by omega,show s.n ≤ 5 by omega] using ok
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨U,sub,_,b⟩ := select p c hx (by decide : 0 < 5) (by omega)
  apply lt_of_le_of_lt (growth p a test c dis (6-s.n) sub b (by decide) (by omega))
  obtain ⟨_,g,m,h⟩ := b
  have small := verified (by decide) (by decide) m
  have bound : (join s (stats g)).e * rate s ^ (6-s.n) <
      108046319616 * 1000^(6-s.n) :=
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 _ small)
  rw [append_value p a h (dis.mono_right sub),div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact_mod_cast bound

end LeapsInBounds.Proofs.Eleven
