import LeapsInBounds.Proofs.Shell.Local

/-! Outside vertices with two outside neighbors. -/
open Finset
open LeapsInBounds.Proofs.HypercubeShell
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace LeapsInBounds.Proofs.CubeFace

open Weights
variable {n v : ℕ} (G : CubeSubgraph n) (W : Weights) {x : Fin n → Bool} {i j : Fin n}

lemma pair_request (hn : 7 ≤ n) (big : 4*n < G.S.card)
    (hx : x ∈ G.Ym (n-2)) (hij : i ≠ j) (hi : fl x i ∈ G.Y) (hj : fl x j ∈ G.Y)
    (hh : G.eps1 x = 0) (hr : G.twoR x = 2) (hp : G.phi x i = 0) :
    0 < G.eps1 (fl x i) ∧ 0 < G.eps1 (fl x j) := by
  have ny := G.yn2_corner_of_twoR_two (by omega) (by omega) hx hh hr hij hi hj
  rw [G.phi_eq_of_yn2 (by omega) hx hij hi hj] at hp
  have hmem : fl (fl x i) j ∈ G.E0 := by
    by_contra hh'
    have hy : fl (fl x i) j ∉ G.Y := by intro ht; simp [ht] at hp
    rw [G.mem_Y] at hy
    exact ny (mem_sdiff.mpr ⟨not_not.mp hy,hh'⟩)
  exact ⟨eps_mark G hmem,eps_mark G (j:=i) (by rwa [flip_comm])⟩

lemma outside_two (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (big : 4*n < G.S.card) (hk : G.yDeg x = 2) : 0 ≤ bill G W x := by
  have hn := ok.basics.1
  have hd := G.sDeg_add_yDeg x
  have hs : G.sDeg x = n-2 := by omega
  have hym : x ∈ G.Ym (n-2) := mem_filter.mpr ⟨hx,hs⟩
  obtain ⟨i,j,hij,hN⟩ := card_eq_two.mp (show (dirs G x).card = 2 from hk)
  have hi : fl x i ∈ G.Y := (mem_filter.mp (show i ∈ dirs G x by simp [hN])).2
  have hj : fl x j ∈ G.Y := (mem_filter.mp (show j ∈ dirs G x by simp [hN])).2
  have hp : G.phi x j = G.phi x i := by
    rw [G.phi_eq_of_yn2 (by omega) hym hij hi hj,
        G.phi_eq_of_yn2 (by omega) hym hij.symm hj hi,flip_comm x j i]
  have lp := G.phi_add_sDeg_le hi
  have a := (triangleFreeEdge G hx hi).2
  have b := (triangleFreeEdge G hx hj).2
  have lo := G.local_identity hx
  change G.twoR x + (∑ i ∈ dirs G x, _) + _ + _ = _ at lo
  rw [hN, sum_pair hij, hp,hk,hs] at lo
  have eq : 2*(n-2)+2 - (G.sDeg (fl x i)+G.sDeg (fl x j)+2*G.phi x i+G.eps1 x) =
      G.twoR x := by omega
  let warn := flag2 n (G.eps1 x) (G.sDeg (fl x i)) (G.sDeg (fl x j)) (G.phi x i)
  have hh : warn = true → 0 < G.eps1 (fl x i) ∧ 0 < G.eps1 (fl x j) := by
    intro h
    obtain ⟨h1,h2,h3⟩ := of_decide_eq_true h
    exact pair_request G hn big hym hij hi hj h1 (by omega) h3
  have req1 := merge G (parity_request G hx hi) (b := warn) (fun h => (hh h).1)
  have req2 := merge G (parity_request G hx hj) (b := warn) (fun h => (hh h).2)
  have l1 := compatible G hx hi
  have l2 := compatible G hx hj
  rw [hs] at l1 req1 req2
  rw [hs,hp] at l2
  have even := G.even_twoR x
  have h0 := G.yn2_twoR_ge_two (by omega) (by omega) hym
  have ve := tested (tested (tested (tested ok.pairs (small_eps G x)) a) b)
    (j := G.phi x i) (by omega)
  have pre : ok2 G.isSnake n (G.eps1 x) (G.sDeg (fl x i)) (G.sDeg (fl x j)) (G.phi x i) :=
    ⟨l1,l2,by omega,by omega,by omega,accepts G req1,accepts G req2⟩
  have q := of_decide_eq_true ve pre
  unfold cost2 at q
  dsimp only at q
  rw [eq] at q
  have pay1 := pays G W ok (x:=x) (i:=i)
    (merge G (parity_request G hx hi) (b:=warn) (fun h => (hh h).1))
  have pay2 := pays G W ok (x:=x) (i:=j)
    (merge G (parity_request G hx hj) (b:=warn) (fun h => (hh h).2))
  rw [hs] at pay1
  rw [hs,hp] at pay2
  unfold bill
  rw [hN,sum_pair hij,hs,← add_assoc]
  exact le_trans q (add_le_add (add_le_add le_rfl pay1) pay2)

end LeapsInBounds.Proofs.CubeFace
