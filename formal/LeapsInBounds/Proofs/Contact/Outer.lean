import LeapsInBounds.Proofs.Contact.Missing

/-! Contacts in three outside directions force an outside square. -/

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

def fan (x : V) (i p q : Fin n) : ℤ :=
  blank G x p i * (1 - (if q = i then 1 else 0) - if q = p then 1 else 0)

lemma fan_pos (x : V) (i p q : Fin n) : 0 ≤ fan G x i p q := by
  by_cases h : i = p
  · simp [fan,blank,h]
  unfold fan
  apply mul_nonneg (blank_pos G _ _ _)
  split_ifs <;> omega

lemma outside_touch (hx : x ∈ G.Y) (hp : p ∈ dirs G x) (hq : q ∈ dirs G x) (i : Fin n) :
    touch G x i p q ≤ fan G x i p q + fan G x i q p := by
  have non : 0 ≤ fan G x i p q + fan G x i q p :=
    add_nonneg (fan_pos G _ _ _ _) (fan_pos G _ _ _ _)
  by_cases c : fl (fl x p) q ∈ G.S
  · by_cases u : fl (fl (fl x p) q) i ∈ G.S
    · have pq : p ≠ q := by
        rintro rfl
        rw [flip_self] at c
        exact G.mem_Y.mp hx c
      have pi : p ≠ i := by
        rintro rfl
        rw [flip_comm x p q,flip_self] at u
        exact G.mem_Y.mp ((mem_out G).mp hq) u
      have qi : q ≠ i := by
        rintro rfl
        rw [flip_self] at u
        exact G.mem_Y.mp ((mem_out G).mp hp) u
      have yz : fl (fl x p) i ∈ G.Y ∨ fl (fl x q) i ∈ G.Y := by
        by_contra! bad
        have f : ∀ v, v ∉ G.Y → v ∈ G.S := fun _ h => by rw [G.mem_Y] at h;exact not_not.mp h
        apply triple_conflict G u pq pi qi
        · rw [flip_comm _ i p,flip_comm x p q,flip_self]
          exact f _ bad.2
        · rw [flip_comm _ i q,flip_self]
          exact f _ bad.1
        · rwa [flip_self]
      simp only [touch,a,c,u,ite_true,mul_one,fan,qi,pi,pq,pq.symm,ite_false,sub_zero]
      rcases yz with h|h
      · rw [show blank G x p i = 1 from ite_eq_left ⟨pi.symm,h⟩]
        exact le_add_of_nonneg_right (blank_pos G _ _ _)
      · rw [show blank G x q i = 1 from ite_eq_left ⟨qi.symm,h⟩]
        exact le_add_of_nonneg_left (blank_pos G _ _ _)
    · simpa [touch,a,u] using non
  · simpa [touch,a,c] using non

def outsideTotal (x : V) : ℤ :=
  ∑ i ∈ dirs G x, ∑ p ∈ dirs G x, ∑ q ∈ dirs G x, touch G x i p q

lemma outside_bound (hx : x ∈ G.Y) :
    outsideTotal G x ≤ 2*((G.yDeg x : ℤ)-2)*phiSum G x := by
  have one (i : Fin n) (hi : i ∈ dirs G x) :
      (∑ p ∈ dirs G x, ∑ q ∈ dirs G x, touch G x i p q) ≤
        2*(∑ p ∈ dirs G x, blank G x p i * ((G.yDeg x : ℤ)-2)) := by
    have costFan (p : Fin n) (hp : p ∈ dirs G x) :
        (∑ q ∈ dirs G x, fan G x i p q) = blank G x p i * ((G.yDeg x : ℤ)-2) := by
      unfold fan
      rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
          sum_ite_eq',sum_ite_eq',ite_eq_left hi,ite_eq_left hp]
      rw [show (dirs G x).card = G.yDeg x from rfl]
      ring
    have h := sum_le_sum (s := dirs G x) fun p hp =>
      sum_le_sum (s := dirs G x) fun q hq => outside_touch G hx hp hq i
    simp only [sum_add_distrib] at h
    rw [sum_comm (f := fun p q => fan G x i q p),sum_congr rfl costFan] at h
    linarith only [h]
  have h := sum_le_sum (s := dirs G x) one
  rw [← mul_sum,sum_comm (s:=dirs G x) (f:=fun i p => blank G x p i * ((G.yDeg x : ℤ)-2))] at h
  simp only [← sum_mul,phi_row] at h
  unfold outsideTotal phiSum
  linarith only [h]

end LeapsInBounds.Proofs.CubeContact
