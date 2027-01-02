import LeapsInBounds.Proofs.Contact.Adjust

/-! The checks for one, two and three outside neighbors with the stronger charges. -/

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

lemma improved_one (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (big : 4*n < G.S.card) (hk : G.yDeg x = 1) : 0 ≤ adjusted G W x := by
  have hn := ok.basics.1
  have hd := G.sDeg_add_yDeg x
  have hs : G.sDeg x = n-1 := by omega
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (dirs G x).card = 1 from hk)
  have hiY : fl x i ∈ G.Y := (mem_filter.mp (show i ∈ dirs G x by simp [hi])).2
  have hp : G.phi x i = 0 := by have := G.phi_add_sDeg_le hiY; omega
  have loc := G.local_identity hx
  change G.twoR x + (∑ j ∈ dirs G x, _) + _ + _ = _ at loc
  rw [hi, sum_singleton,hp,hk,hs] at loc
  have r := G.even_twoR x
  have u := (triangleFreeEdge G hx hiY).2
  have req : request G (fl x i) (lastFlag n (G.eps1 x) (G.sDeg (fl x i))) := by
    unfold lastFlag
    apply merge
    · rw [← hs];exact parity_request G hx hiY
    intro q
    obtain ⟨a,b⟩ := of_decide_eq_true q
    by_contra h0
    have hy : x ∈ G.Ym (n-1) := mem_filter.mpr ⟨hx,hs⟩
    exact G.yn1_nbr_ne_full hy hiY b (by omega) (by omega) (by omega)
  have v1 := tested (tested ok.last (small_eps G x)) u
  have v2 := of_decide_eq_true v1 (by omega) (by omega) (accepts G req)
  have eq : 2*(n-1)-(G.sDeg (fl x i)+G.eps1 x) = G.twoR x := by omega
  rw [eq] at v2
  apply ignore_ticket G W ok
  have hd0 : demand G x = 0 := by simp [demand,need,hk]
  rw [hd0,mul_zero,add_zero]
  unfold bill
  rw [hi, sum_singleton,hs]
  have paid := cover G W ok (x := x) (i := i) req
  rw [hs,hp] at paid
  exact le_trans v2 (add_le_add_right paid _)

lemma improved_two (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (big : 4*n < G.S.card) (hk : G.yDeg x = 2) : 0 ≤ adjusted G W x := by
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
  have ve := tested (tested (tested (tested ok.two (small_eps G x)) a) b)
    (j := G.phi x i) (by omega)
  have pre : ok2 G.isSnake n (G.eps1 x) (G.sDeg (fl x i)) (G.sDeg (fl x j)) (G.phi x i) :=
    ⟨l1,l2,by omega,by omega,by omega,accepts G req1,accepts G req2⟩
  have q := of_decide_eq_true ve pre
  unfold cost2 at q
  dsimp only at q
  rw [eq] at q
  have pay1 := cover G W ok (x:=x) (i:=i)
    (merge G (parity_request G hx hi) (b:=warn) (fun h => (hh h).1))
  have pay2 := cover G W ok (x:=x) (i:=j)
    (merge G (parity_request G hx hj) (b:=warn) (fun h => (hh h).2))
  rw [hs] at pay1
  rw [hs,hp] at pay2
  have dem : demand G x = if G.phi x i=0 then 4 else 0 := by
    unfold demand need phiSum
    rw [hk,hN,sum_pair hij,hp]
    push_cast
    split_ifs <;> omega
  have ft : (if warn then W.F else 0) ≤ W.F*ticket G x := by
    split
    next t =>
      obtain ⟨h1,h2,h3⟩ := of_decide_eq_true t
      have htwo : G.twoR x = 2 := by omega
      have ny := G.yn2_corner_of_twoR_two (by omega) (by omega) hym h1 htwo hij hi hj
      rw [G.phi_eq_of_yn2 (by omega) hym hij hi hj] at h3
      have he0 : fl (fl x i) j ∈ G.E0 := by
        by_contra nope
        have hy : fl (fl x i) j ∉ G.Y := by intro ht; simp [ht] at h3
        rw [G.mem_Y] at hy
        exact ny (mem_sdiff.mpr ⟨not_not.mp hy,nope⟩)
      rw [ticket_corner G hx hij hN htwo h1 he0,mul_one]
    exact mul_nonneg (W.nonneg ok).2 (ticket_pos G x)
  unfold adjusted bill
  rw [hN,sum_pair hij,hs,dem,← add_assoc]
  exact le_trans q (add_le_add (add_le_add (add_le_add (add_le_add le_rfl pay1) pay2) le_rfl) ft)

lemma improved_three (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (hk : G.yDeg x = 3) : 0 ≤ adjusted G W x := by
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
  have pay1 := cover G W ok (x:=x) (i:=i) req1
  have pay2 := cover G W ok (x:=x) (i:=j) req2
  have pay3 := cover G W ok (x:=x) (i:=l) req3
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
  have ve := tested (tested (tested (tested (tested (tested (tested ok.three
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
  have f : phiSum G x = 2*((bit G x i j : ℤ)+bit G x i l+bit G x j l) := by
    unfold phiSum
    rw [hN,sum_insert ina,sum_pair hjl,qi,qj,ql]
    push_cast
    ring
  apply ignore_ticket G W ok
  unfold bill demand
  rw [hN,sum_insert ina,sum_pair hjl,hs,← add_assoc,← add_assoc,hk,f]
  exact le_trans q
    (add_le_add (add_le_add (add_le_add (add_le_add le_rfl pay1) pay2) pay3) le_rfl)

end LeapsInBounds.Proofs.CubeContact
