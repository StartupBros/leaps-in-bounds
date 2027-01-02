import LeapsInBounds.Proofs.Shell.Count

/-! Outside edges, endpoint accounting and the cases of one, two or many
outside directions. The case of three directions is handled separately. -/
open Finset
open LeapsInBounds.Proofs.HypercubeShell
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace LeapsInBounds.Proofs.CubeFace

open Weights
variable {n v : ℕ} (G : CubeSubgraph n) (W : Weights) {x : Fin n → Bool} {i j : Fin n}

noncomputable def sender (x : Fin n → Bool) (i : Fin n) : ℤ :=
  W.edge (G.sDeg x) (G.sDeg (fl x i)) (G.phi x i) +
    W.d n (G.sDeg (fl x i)) * (G.eps1 (fl x i) : ℤ)

noncomputable def bill (x : Fin n → Bool) : ℤ :=
  W.loc n (G.sDeg x) (G.eps1 x) + W.C * (G.twoR x : ℤ) + ∑ i ∈ dirs G x, sender G W x i

def request (z : Fin n → Bool) (flag : Bool) : Prop :=
  flag = true → 0 < G.eps1 z

lemma merge {a b : Bool} (h : request G x a) (k : request G x b) : request G x (a || b) := by
  intro h1
  exact (Bool.or_eq_true_iff.mp h1).elim h k

lemma accepts {a : Bool} (h : request G x a) : possible G.isSnake a := by
  intro ha
  have h1 := h ha
  by_contra hc
  have := G.eps1_eq_zero_of_coil (by simpa using hc) x
  omega

lemma rate_nonneg (ok : W.Valid G.isSnake n v) (s : ℕ) : 0 ≤ W.d n s := by
  obtain ⟨_,_,_,_,a,b,c,_⟩ := ok.basics
  unfold d
  split_ifs <;> omega

lemma pays (ok : W.Valid G.isSnake n v) {b : Bool} (h : request G (fl x i) b) :
    W.fee n (G.sDeg x) (G.sDeg (fl x i)) (G.phi x i) b ≤ sender G W x i := by
  unfold sender fee
  apply add_le_add_right
  have l := rate_nonneg G W ok (G.sDeg (fl x i))
  split
  next hb =>
    have := h hb
    exact le_mul_of_one_le_right l (by omega)
  exact mul_nonneg l (by omega)

lemma small_eps (x : Fin n → Bool) : G.eps1 x < levels G.isSnake := by
  have := G.eps1_le_two x
  unfold levels
  cases hh : G.isSnake
  · rw [G.eps1_eq_zero_of_coil hh];decide
  · simp;omega

lemma eps_mark {z : Fin n → Bool} {j : Fin n} (h : fl z j ∈ G.E0) : 0 < G.eps1 z :=
  Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma compatible (hx : x ∈ G.Y) (hi : fl x i ∈ G.Y) :
    link n (G.sDeg x) (G.sDeg (fl x i)) (G.phi x i) := by
  have := G.le_phi_add x i
  have := G.phi_add_sDeg_le hi
  have := G.phi_add_sDeg_flip_le hx i
  unfold link
  omega

lemma parity_request (hx : x ∈ G.Y) (hi : fl x i ∈ G.Y) :
    request G (fl x i) (top n (G.sDeg x) (G.sDeg (fl x i))) := by
  intro hf
  obtain ⟨a,b⟩ := of_decide_eq_true hf
  have hw : fl x i ∈ G.Ym (n-1) := mem_filter.mpr ⟨hi,by omega⟩
  have hxx : fl (fl x i) i ∈ G.Y := by rwa [flip_self]
  have q := G.yn1_edge_balance hw hxx
  rw [flip_self] at q
  have := G.even_twoR (fl x i)
  omega

lemma basic_many (k : ℕ) (N : Finset (Fin n)) (hk : N.card = k) (hk0 : 0 < k)
    (f b : Fin n → ℤ) (a c l s r e : ℤ) (hr : 0 ≤ r) (hc : l ≤ c)
    (hl : r + ∑ i ∈ N, b i + e + (k : ℤ) = 2*s+(k : ℤ)*k)
    (hp : ∀ i ∈ N, 0 ≤ a + l*(2*s+(k : ℤ)*(k-1)-e) + (k : ℤ)*(f i-l*b i)) :
    0 ≤ a + c*r + ∑ i ∈ N, f i := by
  have hsum := sum_nonneg hp
  rw [sum_add_distrib, sum_const, hk, nsmul_eq_mul, ← mul_sum,
      sum_sub_distrib, ← mul_sum] at hsum
  have kpos : 0 < (k : ℤ) := by omega
  have a1 := mul_nonneg kpos.le (mul_nonneg (sub_nonneg.mpr hc) hr)
  have h := congrArg (fun y : ℤ => (k : ℤ)*l*y) hl
  apply nonneg_of_mul_nonneg_right _ kpos
  linarith only [hsum,a1,h]

lemma outside_many (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (hs : G.sDeg x + 4 ≤ n) : 0 ≤ bill G W x := by
  let s := G.sDeg x
  let e := G.eps1 x
  have hy := G.sDeg_add_yDeg x
  have hyk : G.yDeg x = n-s := by dsimp [s];omega
  have hloc : (G.twoR x : ℤ) + (∑ i ∈ dirs G x,
      ((G.sDeg (fl x i) : ℤ)+(G.phi x i : ℤ))) + (e : ℤ) + ((n-s : ℕ) : ℤ) =
      2*(s : ℤ) + ((n-s : ℕ) : ℤ)*((n-s : ℕ) : ℤ) := by
    rw [← hyk]
    exact_mod_cast G.local_identity hx
  have a := tested ok.large (j := s) (by dsimp [s];omega)
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
  have he : e ≤ s := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,G.E0_sub (mem_filter.mp hi).2⟩
  apply basic_many (n-s) (dirs G x) hyk (by dsimp [s];omega)
    (sender G W x) _ (W.loc n s e) W.C (W.level s) _ _ _ (by omega)
    (of_decide_eq_true b) hloc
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
  apply le_trans hq
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by omega))
  exact sub_le_sub (pays G W ok req) le_rfl

lemma outside_one (ok : W.Valid G.isSnake n v) (hx : x ∈ G.Y)
    (big : 4*n < G.S.card) (hk : G.yDeg x = 1) : 0 ≤ bill G W x := by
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
  unfold bill
  rw [hi, sum_singleton,hs]
  have paid := pays G W ok (x := x) (i := i) req
  rw [hs,hp] at paid
  exact le_trans v2 (add_le_add_right paid _)

end LeapsInBounds.Proofs.CubeFace
