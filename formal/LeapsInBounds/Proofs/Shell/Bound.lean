import LeapsInBounds.Proofs.Shell.Triple

/-!
Combine the face and local inequalities with the shell identities
and the Zémor–Hashimoto star bound from Leaps in Bounds.
-/
open Finset
open LeapsInBounds.Proofs.HypercubeShell
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace LeapsInBounds.Proofs.CubeFace

open LeapsInBounds.SnakeInTheBox
variable {n v : ℕ} (G : CubeSubgraph n) (W : Weights)

lemma payback :
    (∑ x ∈ G.Y, ∑ i ∈ dirs G x, W.d n (G.sDeg (fl x i)) * (G.eps1 (fl x i) : ℤ)) =
      ∑ x ∈ G.Y, ((n-G.sDeg x : ℕ) : ℤ)*W.d n (G.sDeg x)*(G.eps1 x : ℤ) := by
  rw [← rev G (fun x _ => W.d n (G.sDeg x) * (G.eps1 x : ℤ))]
  refine sum_congr rfl fun x _ => ?_
  have k := G.sDeg_add_yDeg x
  have he : (dirs G x).card = n-G.sDeg x := by change G.yDeg x = _;omega
  rw [sum_const,nsmul_eq_mul,he,mul_assoc]

lemma total (ok : W.Valid G.isSnake n v) (big : 4*n < G.S.card) :
    0 ≤ W.A*G.Y.card + W.B*((∑ x ∈ G.Y, G.sDeg x : ℕ) : ℤ) -
        W.E*((∑ x ∈ G.Y, if G.sDeg x ≤ mStar n then G.sDeg x else 0 : ℕ) : ℤ) +
        W.D*((∑ x ∈ G.Y, G.eps1 x : ℕ) : ℤ) + W.C*((∑ x ∈ G.Y, G.twoR x : ℕ) : ℤ) := by
  have hn := ok.basics.1
  have non : 0 ≤ ∑ x ∈ G.Y, bill G W x := by
    apply sum_nonneg
    intro x hx
    have k := G.sDeg_add_yDeg x
    rcases (show G.sDeg x+4 ≤ n ∨ G.yDeg x=3 ∨ G.yDeg x=2 ∨ G.yDeg x=1 ∨ G.sDeg x=n
      by omega) with h|h|h|h|h
    · exact outside_many G W ok hx h
    · exact outside_three G W ok hx h
    · exact outside_two G W ok hx big h
    · exact outside_one G W ok hx big h
    exfalso
    have z := G.yn_eq_zero (by omega) (by split <;> omega)
    have hmem : x ∈ G.Ym n := mem_filter.mpr ⟨hx,h⟩
    exact (card_pos.mpr ⟨x,hmem⟩).ne' z
  have lost := edges_nonpos G W (by omega) ok.faces ok.balance
  have pay := payback G W
  unfold bill Weights.loc sender at non
  simp only [sub_mul, sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at non
  simp only [Nat.cast_sum, mul_sum]
  linarith only [lost,pay,non]

def light := ∑ k ∈ range (mStar n+1), k*G.ym k

lemma light_sum : (∑ x ∈ G.Y, if G.sDeg x ≤ mStar n then G.sDeg x else 0) = light G := by
  have h : ∑ x ∈ G.Y, (if G.sDeg x ≤ mStar n then G.sDeg x else 0) =
      ∑ m ∈ range (n + 1), (if m ≤ mStar n then m else 0) * G.ym m :=
    G.sum_f_over_Y (fun m => if m ≤ mStar n then m else 0)
  have hM : mStar n+1 ≤ n+1 := by unfold mStar;omega
  rw [h,← sum_range_add_sum_Ico _ hM,sum_eq_zero (s := Ico _ _),add_zero]
  · exact sum_congr rfl fun k hk => by
      rw [ite_eq_left (by have := mem_range.mp hk;omega)]
  intro k hk
  have := mem_Ico.mp hk
  rw [ite_eq_right (by omega),zero_mul]

lemma order (ok : W.Valid G.isSnake n v) (big : 4*n < G.S.card)
    (star : G.S.card ≤ 8 * light G + (if G.isSnake then 7 else 0)) :
    G.S.card < v+2 := by
  obtain ⟨hn,_,_,he,_,_,_,hk,hv⟩ := ok.basics
  have sum := total G W ok big
  have hdeg : ∑ x ∈ G.Y, G.sDeg x = (n-2)*G.S.card + (if G.isSnake then 2 else 0) :=
    (G.sum_f_over_Y (fun m => m)).trans (G.shell_deg1 (by omega))
  have hY : (G.Y.card : ℤ) = ((2^n : ℕ) : ℤ) - (G.S.card : ℤ) := by
    have a := G.shell_sum
    rw [G.sum_ym_eq_card_Y] at a
    omega
  have hR : ((∑ x ∈ G.Y, G.twoR x : ℕ) : ℤ) =
      2*(G.S.card : ℤ) - (if G.isSnake then 4 else 0) := by
    rw [G.sum_twoR_Y (by omega)]
    split <;>omega
  have st : (G.S.card : ℤ) ≤ 8*(light G : ℤ) + (if G.isSnake then 7 else 0) := by
    split <;> split at star <;> first | contradiction | omega
  have a := mul_le_mul_of_nonneg_left st he
  rw [hdeg, hY, light_sum, G.sum_eps1_Y (by omega), hR] at sum
  have result : W.den n * (G.S.card : ℤ) ≤ W.num G.isSnake n := by
    unfold Weights.den Weights.num
    cases hx : G.isSnake <;> simp only [hx,↓reduceIte] at sum a ⊢ <;>
      push_cast at sum a ⊢ <;> linarith only [sum,a]
  have zz := lt_of_mul_lt_mul_left (result.trans_lt hv) hk.le
  omega

theorem coil (W : Weights) (ok : W.Valid false n v) : CoilUpperBound n v := by
  have hn := ok.basics.1
  have hv := ok.basics.2.1
  have hve := ok.basics.2.2.1 rfl
  intro m c hc
  by_cases big : 4*n < m
  · have hcard := CubeSubgraph.ofCoil_card hc
    have flag := CubeSubgraph.ofCoil_isSnake hc
    have bound := order (CubeSubgraph.ofCoil hc) W (by rwa [flag]) (by omega)
      (by rw [hcard,flag];exact zemor_c5_star_coil hc (by omega) (by omega))
    have even := coil_even_length hc
    omega
  omega

theorem snake (W : Weights) (ok : W.Valid true n v) : UpperBound n v := by
  have hn := ok.basics.1
  have hv := ok.basics.2.1
  intro m p hp
  by_cases big : 4*n < m+1
  · have hL : 1 ≤ m := by omega
    have hcard := CubeSubgraph.ofSnake_card hp hL
    have flag := CubeSubgraph.ofSnake_isSnake hp hL
    have bound := order (CubeSubgraph.ofSnake hp hL) W (by rwa [flag]) (by omega)
      (by rw [hcard,flag];exact zemor_c5_star_snake hp hn hL)
    omega
  omega

end LeapsInBounds.Proofs.CubeFace
