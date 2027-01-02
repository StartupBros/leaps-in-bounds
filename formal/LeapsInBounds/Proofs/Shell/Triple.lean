import LeapsInBounds.Proofs.Shell.Pair

/-! The three pairs of outside directions determine all three square counts. -/
open Finset
open LeapsInBounds.Proofs.HypercubeShell
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace LeapsInBounds.Proofs.CubeFace

open Weights
variable {n v : ℕ} (G : CubeSubgraph n) (W : Weights)
variable {x : Fin n → Bool} {i j l : Fin n}

noncomputable def bit (x : Fin n → Bool) (i j : Fin n) : ℕ :=
  if fl (fl x i) j ∈ G.Y then 1 else 0

lemma bit_sym (x : Fin n → Bool) (i j : Fin n) : bit G x j i = bit G x i j := by
  unfold bit
  rw [flip_comm x j i]

lemma bit_lt (x : Fin n → Bool) (i j : Fin n) : bit G x i j < 2 := by
  unfold bit
  split <;> decide

lemma phi3 (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hN : dirs G x = {i,j,l}) :
    G.phi x i = bit G x i j + bit G x i l := by
  have h : G.phi x i =
      ((dirs G x).filter fun r => r ≠ i ∧ fl (fl x i) r ∈ G.Y).card := by
    unfold CubeSubgraph.phi dirs
    congr 1
    ext r
    simp only [mem_filter]
    tauto
  rw [h,hN,card_filter,sum_insert (by simp [hij,hil]),sum_pair hjl]
  simp [bit,Ne.symm hij, Ne.symm hil]

lemma pair_flags (hx : x ∈ G.Y) (hi : fl x i ∈ G.Y) (hj : fl x j ∈ G.Y)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    safe n (G.sDeg (fl x i)) (G.sDeg (fl x j)) (bit G x i j) (bit G x i l) (bit G x j l) ∧
    (alert n (G.sDeg (fl x i)) (G.sDeg (fl x j)) (bit G x i j) (bit G x i l)
        (bit G x j l) = true → 0 < G.eps1 (fl x i) ∧ 0 < G.eps1 (fl x j)) := by
  let b := bit G x i l * bit G x j l
  have b1 : b ≤ 1 := by
    exact (Nat.mul_le_mul (show bit G x i l ≤ 1 by have := bit_lt G x i l;omega)
      (show bit G x j l ≤ 1 by have := bit_lt G x j l;omega))
  have bm : b = 1 → fl (fl x i) l ∈ G.Y ∧ fl (fl x j) l ∈ G.Y := by
    dsimp [b,bit]
    split_ifs <;> simp_all
  have key (a : bit G x i j = 0) :
      G.sDeg (fl x i) + G.sDeg (fl x j) + b + 2 +
        (if fl (fl x i) j ∈ G.E0 then 1 else 2) ≤ 2*n := by
    have hc : fl (fl x i) j ∈ G.S := by
      by_contra hn
      have := G.mem_Y.mpr hn
      simp [bit,this] at a
    exact corner G hx hi hj hij hil hjl hc b b1 bm
  constructor
  · intro a
    have f := key a
    change G.sDeg (fl x i) + G.sDeg (fl x j) + b + 3 ≤ _
    split at f <;> omega
  intro h
  obtain ⟨a,hb⟩ := of_decide_eq_true h
  have f := key a
  change 2*n < G.sDeg (fl x i) + G.sDeg (fl x j) + b + 4 at hb
  have hc : fl (fl x i) j ∈ G.E0 := by split at f <;> first | assumption | omega
  exact ⟨eps_mark G hc,eps_mark G (j:=i) (by rwa [flip_comm])⟩

lemma outside_three (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (hk : G.yDeg x = 3) : 0 ≤ bill G W x := by
  have hn := ok.basics.1
  have hd := G.sDeg_add_yDeg x
  have hs : G.sDeg x = n-3 := by omega
  obtain ⟨i,j,l,hij,hil,hjl,hN⟩ := card_eq_three.mp (show (dirs G x).card = 3 from hk)
  have hi : fl x i ∈ G.Y := (mem_filter.mp (show i ∈ dirs G x by simp [hN])).2
  have hj : fl x j ∈ G.Y := (mem_filter.mp (show j ∈ dirs G x by simp [hN])).2
  have hl : fl x l ∈ G.Y := (mem_filter.mp (show l ∈ dirs G x by simp [hN])).2
  have qi := phi3 G hij hil hjl hN
  have qj := phi3 G hij.symm hjl hil
    (show dirs G x = {j,i,l} by rw [hN,insert_comm i j])
  have ql := phi3 G hil.symm hjl.symm hij
    (show dirs G x = {l,i,j} by rw [hN];ext; simp;tauto)
  rw [bit_sym G x i j] at qj
  rw [bit_sym G x i l,bit_sym G x j l] at ql
  have h1 := pair_flags G hx hi hj hij hil hjl
  have h2 := pair_flags G hx hi hl hil hij hjl.symm
  have h3 := pair_flags G hx hj hl hjl hij.symm hil.symm
  rw [bit_sym G x j l] at h2
  rw [bit_sym G x i j, bit_sym G x i l] at h3
  have req1 := merge G (merge G (parity_request G hx hi)
    (b:=_) (fun h => (h1.2 h).1)) (b:=_) (fun h => (h2.2 h).1)
  have req2 := merge G (merge G (parity_request G hx hj)
    (b:=_) (fun h => (h1.2 h).2)) (b:=_) (fun h => (h3.2 h).1)
  have req3 := merge G (merge G (parity_request G hx hl)
    (b:=_) (fun h => (h2.2 h).2)) (b:=_) (fun h => (h3.2 h).2)
  have pay1 := pays G W ok (x:=x) (i:=i) req1
  have pay2 := pays G W ok (x:=x) (i:=j) req2
  have pay3 := pays G W ok (x:=x) (i:=l) req3
  have a := compatible G hx hi
  have b := compatible G hx hj
  have c := compatible G hx hl
  rw [hs,qi] at a pay1
  rw [hs,qj] at b pay2
  rw [hs,ql] at c pay3
  rw [hs] at req1 req2 req3
  have lo := G.local_identity hx
  change G.twoR x + (∑ i ∈ dirs G x, _) + _ + _ = _ at lo
  have ina : i ∉ ({j,l} : Finset (Fin n)) := by simp [hij,hil]
  rw [hN,sum_insert ina,sum_pair hjl,qi,qj,ql,hk,hs] at lo
  have even := G.even_twoR x
  have ve := tested (tested (tested (tested (tested (tested (tested ok.triples
    (bit_lt G x i j)) (bit_lt G x i l)) (bit_lt G x j l)) (small_eps G x))
    (triangleFreeEdge G hx hi).2) (triangleFreeEdge G hx hj).2) (triangleFreeEdge G hx hl).2
  have bound : G.twoR x + tally (G.eps1 x) (G.sDeg (fl x i)) (G.sDeg (fl x j))
      (G.sDeg (fl x l)) (bit G x i j) (bit G x i l) (bit G x j l) = 2*(n-3)+6 := by
    unfold tally
    omega
  have pre : ok3 G.isSnake n (G.eps1 x) (G.sDeg (fl x i)) (G.sDeg (fl x j))
      (G.sDeg (fl x l)) (bit G x i j) (bit G x i l) (bit G x j l) :=
    ⟨a,b,c,by omega,by omega,h1.1,h2.1,h3.1,accepts G req1,accepts G req2,accepts G req3⟩
  have q := of_decide_eq_true ve pre
  unfold cost3 at q
  dsimp only at q
  have eq : 2*(n-3)+6-tally (G.eps1 x) (G.sDeg (fl x i)) (G.sDeg (fl x j))
      (G.sDeg (fl x l)) (bit G x i j) (bit G x i l) (bit G x j l) = G.twoR x := by omega
  rw [eq] at q
  unfold bill
  rw [hN,sum_insert ina,sum_pair hjl,hs,← add_assoc,← add_assoc]
  exact le_trans q (add_le_add (add_le_add (add_le_add le_rfl pay1) pay2) pay3)

end LeapsInBounds.Proofs.CubeFace
