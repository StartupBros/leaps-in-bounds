import LeapsInBounds.Proofs.Contact.Adjust

/-! The remaining cases with at least four outside neighbors. -/

open Finset
open LeapsInBounds.Proofs.HypercubeShell
open LeapsInBounds.Proofs.CubeFace
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
noncomputable section
namespace LeapsInBounds.Proofs.CubeContact
open Weights

variable {n : ℕ} (G : CubeSubgraph n) {x : Fin n → Bool} {i j p q : Fin n}
local notation "V" => Fin n → Bool

variable {v : ℕ} (W : Table)

lemma tier_four (s : ℕ) :
    ((n-s : ℕ) : ℤ)*W.tier n s = 4*W.tier n s := by
  unfold Table.tier
  split
  next e => rw [e];norm_num
  simp

lemma tier_bound (ok : W.Valid G.isSnake n v) (hs : G.sDeg x + 4 ≤ n) :
    W.tier n (G.sDeg x) * (24-2*(G.sDeg x : ℤ)-4*G.eps1 x-4*G.twoR x-6*phiSum G x)
      ≤ W.H*demand G x := by
  have hh := (W.nonneg ok).1
  unfold Table.tier demand need
  split
  next e =>
    have z := G.sDeg_add_yDeg x
    have h4 : G.yDeg x = 4 := by omega
    rw [h4,ite_eq_right (by norm_num)]
    apply mul_le_mul_of_nonneg_left _ hh
    apply le_trans _ (le_max_right _ _)
    push_cast
    exact le_of_eq (by ring)
  rw [zero_mul]
  apply mul_nonneg hh
  split
  · exact le_rfl
  exact le_max_left _ _

lemma improved_many (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (hs : G.sDeg x + 4 ≤ n) : 0 ≤ adjusted G W x := by
  let s := G.sDeg x
  let e := G.eps1 x
  let T := W.tier n s
  have hy := G.sDeg_add_yDeg x
  have hyk : G.yDeg x = n-s := by dsimp [s];omega
  have hloc : (G.twoR x : ℤ) + (∑ i ∈ dirs G x,
      ((G.sDeg (fl x i) : ℤ)+(G.phi x i : ℤ))) + (e : ℤ) + ((n-s : ℕ) : ℤ) =
      2*(s : ℤ) + ((n-s : ℕ) : ℤ)*((n-s : ℕ) : ℤ) := by
    rw [← hyk]
    exact_mod_cast G.local_identity hx
  have a := tested ok.many (j := s) (by dsimp [s];omega)
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
  have he : e ≤ s := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,G.E0_sub (mem_filter.mp hi).2⟩
  have hc : W.toWeights.level s ≤ W.C-4*T := by
    have z := of_decide_eq_true b
    unfold T
    omega
  have out : 0 ≤ W.toWeights.loc n s e + T*(24-2*(s:ℤ)-4*e) +
      (W.C-4*T)*(G.twoR x : ℤ) +
      ∑ i ∈ dirs G x, (sender G W.toWeights x i - (6*T)*(G.phi x i : ℤ)) := by
    apply basic_many (n-s) (dirs G x) hyk (by dsimp [s];omega)
      (fun i => sender G W.toWeights x i - (6*T)*(G.phi x i : ℤ)) _
      (W.toWeights.loc n s e + T*(24-2*(s:ℤ)-4*e)) (W.C-4*T)
      (W.toWeights.level s) _ _ _ (by omega) hc hloc
    intro i hi
    have hY := (mem_filter.mp hi).2
    have k1 := G.phi_add_sDeg_le hY
    have k2 := G.phi_add_sDeg_flip_le hx i
    have z := tested (tested (tested c (small_eps G x)) (j := G.sDeg (fl x i)) (by omega))
      (j := G.phi x i) (by dsimp [s];omega)
    have req := parity_request G hx hY
    have hq := of_decide_eq_true z he (compatible G hx hY) (accepts G req)
    unfold manyCost at hq
    dsimp only at hq
    have hpaid := mul_le_mul_of_nonneg_left (cover G W ok req)
      (show 0 ≤ ((n-s : ℕ) : ℤ) by omega)
    have hT := congrArg (fun y : ℤ => 6*y*G.phi x i) (tier_four (n:=n) W s)
    dsimp only [T,s,e] at hT hq hpaid ⊢
    linarith only [hT,hq,hpaid]
  apply ignore_ticket G W ok
  rw [sum_sub_distrib,← mul_sum] at out
  dsimp only [T,s,e] at out
  have z := tier_bound G W ok hs
  unfold phiSum at z
  unfold bill
  linarith only [out,z]

end LeapsInBounds.Proofs.CubeContact
