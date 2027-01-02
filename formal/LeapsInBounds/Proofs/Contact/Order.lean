import LeapsInBounds.Proofs.Contact.Small
import LeapsInBounds.Proofs.Contact.Sparse

/-! Sum the contact and endpoint estimates before applying the integral roundings. -/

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

open LeapsInBounds.SnakeInTheBox
variable {v : ℕ} (W : Table)

lemma new_total (ok : W.Valid G.isSnake n v) (big : 4*n < G.S.card) :
    0 ≤ W.A*G.Y.card + W.B*((∑ x ∈ G.Y, G.sDeg x : ℕ) : ℤ) -
        W.E*((∑ x ∈ G.Y, if G.sDeg x ≤ mStar n then G.sDeg x else 0 : ℕ) : ℤ) +
        W.D*((∑ x ∈ G.Y, G.eps1 x : ℕ) : ℤ) + W.C*((∑ x ∈ G.Y, G.twoR x : ℕ) : ℤ) +
        W.H * (4*(G.S.card : ℤ) + (if G.isSnake then
          2*((n-1 : ℕ) : ℤ)*((n-2 : ℕ) : ℤ)-8 else 0)) +
        W.F * (if G.isSnake then 2 else 0) := by
  have hn := ok.basics.1
  have non : 0 ≤ ∑ x ∈ G.Y, adjusted G W x := by
    apply sum_nonneg
    intro x hx
    have k := G.sDeg_add_yDeg x
    rcases (show G.sDeg x+4 ≤ n ∨ G.yDeg x=3 ∨ G.yDeg x=2 ∨ G.yDeg x=1 ∨ G.sDeg x=n
      by omega) with h|h|h|h|h
    · exact improved_many G W ok hx h
    · exact improved_three G W ok hx h
    · exact improved_two G W ok hx big h
    · exact improved_one G W ok hx big h
    exfalso
    have z := G.yn_eq_zero (by omega) (by split <;> omega)
    have hmem : x ∈ G.Ym n := mem_filter.mpr ⟨hx,h⟩
    exact (card_pos.mpr ⟨x,hmem⟩).ne' z
  have lost := edges_nonpos G W.toWeights (by omega) ok.faces ok.balance
  have pay := payback G W.toWeights
  have dm := mul_le_mul_of_nonneg_left (demand_total G (by omega) (by omega)) (W.nonneg ok).1
  have ft := mul_le_mul_of_nonneg_left (ticket_budget G) (W.nonneg ok).2
  rw [mul_sum] at dm ft
  unfold adjusted bill Weights.loc sender at non
  simp only [sub_mul, sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at non
  simp only [Nat.cast_sum, mul_sum]
  linarith only [lost,pay,non,dm,ft]

lemma improved_order (ok : W.Valid G.isSnake n v) (big : 4*n < G.S.card)
    (star : G.S.card ≤ 8 * light G + (if G.isSnake then 7 else 0)) :
    G.S.card < v+2 := by
  obtain ⟨hn,_,_,he,_,_,_,_,_,hk,hv⟩ := ok.basics
  have sum := new_total G W ok big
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
  have result : W.denominator n * (G.S.card : ℤ) ≤ W.numerator G.isSnake n := by
    unfold Table.denominator Table.numerator Weights.den Weights.num
    cases hx : G.isSnake <;> simp only [hx,↓reduceIte] at sum a ⊢ <;>
      push_cast at sum a ⊢ <;> linarith only [sum,a]
  have zz := lt_of_mul_lt_mul_left (result.trans_lt hv) hk.le
  omega

theorem coil (W : Table) (ok : W.Valid false n v) : CoilUpperBound n v := by
  have hn := ok.basics.1
  have hv := ok.basics.2.1
  have hve := ok.basics.2.2.1 rfl
  intro m c hc
  by_cases big : 4*n < m
  · have hcard := CubeSubgraph.ofCoil_card hc
    have flag := CubeSubgraph.ofCoil_isSnake hc
    have bound := improved_order (CubeSubgraph.ofCoil hc) W (by rwa [flag]) (by omega)
      (by rw [hcard,flag];exact zemor_c5_star_coil hc (by omega) (by omega))
    have even := coil_even_length hc
    omega
  omega

theorem snake (W : Table) (ok : W.Valid true n v) : UpperBound n v := by
  have hn := ok.basics.1
  have hv := ok.basics.2.1
  intro m p hp
  by_cases big : 4*n < m+1
  · have hL : 1 ≤ m := by omega
    have hcard := CubeSubgraph.ofSnake_card hp hL
    have flag := CubeSubgraph.ofSnake_isSnake hp hL
    have bound := improved_order (CubeSubgraph.ofSnake hp hL) W (by rwa [flag]) (by omega)
      (by rw [hcard,flag];exact zemor_c5_star_snake hp hn hL)
    omega
  omega

end LeapsInBounds.Proofs.CubeContact
