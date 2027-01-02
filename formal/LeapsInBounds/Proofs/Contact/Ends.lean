import LeapsInBounds.Proofs.Contact.Basic

/-! An endpoint can occur opposite at most (n−1)(n−2) ordered corners. -/

open Finset
open LeapsInBounds.Proofs.HypercubeShell
open LeapsInBounds.Proofs.CubeFace
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
noncomputable section
namespace LeapsInBounds.Proofs.CubeContact

variable {n : ℕ} (G : CubeSubgraph n) {x : Fin n → Bool} {i j p q : Fin n}
local notation "V" => Fin n → Bool

def endPairs (x : V) : ℤ :=
  ∑ p ∈ dirs G x, ∑ q ∈ dirs G x, ep G (fl (fl x p) q)

lemma end_nonneg (x : V) : 0 ≤ endPairs G x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ep_pos G _

def thru (x : V) (q : Fin n) : ℤ :=
  ∑ p ∈ dirs G x, if fl (fl x p) q ∈ G.Y then ep G (fl x q) else 0

lemma thru_le (hx : x ∈ G.Y) (q : Fin n) :
    thru G x q ≤ ((n-2 : ℕ) : ℤ)*ep G (fl x q) := by
  by_cases he : fl x q ∈ G.E0
  · have hv : (dirs G (fl x q)).card = n-1 := by
      change G.yDeg (fl x q) = _
      have h := card_two G (G.E0_sub he)
      simp only [ep,he,ite_true] at h
      have := G.sDeg_add_yDeg (fl x q)
      omega
    have hq : q ∈ dirs G (fl x q) := (mem_out G).mpr (by rwa [flip_self])
    have hi : ((dirs G x).filter fun p => fl (fl x p) q ∈ G.Y) ⊆
        (dirs G (fl x q)).erase q := by
      intro p hp
      obtain ⟨hp,z⟩ := mem_filter.mp hp
      have hpq : p ≠ q := fun e => G.mem_Y.mp ((mem_out G).mp hp) (by rw [e];exact G.E0_sub he)
      exact mem_erase.mpr ⟨hpq,(mem_out G).mpr (by rwa [flip_comm])⟩
    have hcard := card_le_card hi
    rw [card_erase_of_mem hq,hv] at hcard
    unfold thru
    rw [← sum_filter,sum_const,nsmul_eq_mul,show ep G (fl x q)=1 from ite_eq_left he,
        mul_one,mul_one]
    omega
  · simp [thru,ep,he]

lemma end_budget (hn : 2 ≤ n) :
    ∑ x ∈ G.Y, endPairs G x ≤
      if G.isSnake then 2*((n-1 : ℕ) : ℤ)*((n-2 : ℕ) : ℤ) else 0 := by
  unfold endPairs
  rw [rev G (fun x p => ∑ q ∈ dirs G x, ep G (fl (fl x p) q))]
  simp only [flip_self]
  have loc (x : V) (hx : x ∈ G.Y) :
      (∑ p ∈ dirs G x, ∑ q ∈ dirs G (fl x p), ep G (fl x q)) ≤
      ((n-2 : ℕ) : ℤ)*(G.eps1 x : ℤ) := by
    have h := sum_le_sum (s := univ) fun q _ => thru_le G hx q
    rw [← mul_sum] at h
    have he : ∑ q, ep G (fl x q) = (G.eps1 x : ℤ) := by
      simp only [ep,CubeSubgraph.eps1,card_filter]
      push_cast
      rfl
    rw [he] at h
    unfold thru at h
    rw [sum_comm] at h
    simp only [dirs,sum_filter] at h ⊢
    exact h
  apply (sum_le_sum loc).trans
  rw [← mul_sum,← Nat.cast_sum,G.sum_eps1_Y hn]
  split <;> push_cast <;> ring_nf <;> omega

end LeapsInBounds.Proofs.CubeContact
