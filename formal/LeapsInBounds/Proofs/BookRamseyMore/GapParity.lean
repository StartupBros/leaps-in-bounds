module

public import LeapsInBounds.Proofs.BookRamseyMore.GapSigns

@[expose] public section

/-! The deficit matrix forces the rank to be even. A row of signs
forces it to be odd. -/
open Finset Matrix
open scoped Matrix
namespace LeapsInBounds.Proofs.BookRamseyMore.Gap
set_option maxHeartbeats 1600000
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Cover
variable {B : Block ι} (P : Cover B)

theorem twice {H : Sq ι} (qh : P.Q*H=H) (hq : H*P.Q=H) (hh : H*H=P.Q) :
    ∃ k : ℕ, (P.r:ℝ)+H.trace = 2*k := by
  let W := (1/2:ℝ) • (P.Q+H)
  have id : W*W=W := by
    simp only [W,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      qh,hq,hh,P.id]
    ext i j
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  obtain ⟨k,a⟩ := tr_int id
  simp only [W,Matrix.trace_smul,Matrix.trace_add,P.rank,smul_eq_mul] at a
  exact ⟨k,by linarith⟩

theorem r_even : ∃ k : ℕ, P.r=2*k := by
  let H := (B.d:ℝ)⁻¹ • B.E
  have qh : P.Q*H=H := by rw [show H=_ from rfl,Matrix.mul_smul,P.qE]
  have hq : H*P.Q=H := by rw [show H=_ from rfl,Matrix.smul_mul,P.fix]
  have hh : H*H=P.Q := by
    simp only [H,Matrix.smul_mul,Matrix.mul_smul,P.E2,pow_two,←smul_smul,
      inv_smul_smul₀ B.dpos.ne']
  obtain ⟨k,hk⟩ := P.twice qh hq hh
  simp only [H,Matrix.trace_smul,B.trE,smul_zero,add_zero] at hk
  exact ⟨k,by exact_mod_cast hk⟩

def H (i : ι) : Sq ι := Matrix.of fun j k => B.Z i j*P.Q j k
theorem hsym (i) : (P.H i)ᵀ=P.H i := by
  ext j k
  simp only [H,transpose_apply,of_apply,P.symq k j]
  by_cases a : P.Q j k = 0
  · simp [a]
  rw [P.same i j k a]

theorem hq (i) : P.H i*P.Q=P.H i := by
  ext j k
  simp only [H,Matrix.mul_apply,of_apply,mul_assoc,←mul_sum]
  rw [←Matrix.mul_apply,P.id]

theorem hh (i) : P.H i * P.H i=P.Q := by
  ext j k
  have e l : P.H i j l*P.H i l k = P.Q j l*P.Q l k := by
    simp only [H,of_apply]
    by_cases a : P.Q j l=0
    · rw [a];ring
    rw [P.same i j l a]
    rcases B.sign i l with s|s <;> rw [s] <;> ring
  rw [Matrix.mul_apply,sum_congr rfl (fun l _ => e l),←Matrix.mul_apply,P.id]

theorem htr (i) : (P.H i).trace=1 := by
  apply mul_left_cancel₀ B.dpos.ne'
  have term j : (B.d:ℝ)*P.H i j j=B.Z i j := by
    simp only [H,of_apply]
    rw [mul_left_comm,P.qdiag,mul_one]
  change (B.d:ℝ)*(∑ j, P.H i j j)=_
  rw [mul_sum,sum_congr rfl (fun j _ => term j),B.zr,mul_one]

include P in
theorem impossible (i : ι) : False := by
  have qh : P.Q*P.H i=P.H i := by simpa [P.sym,P.hsym] using congrArg Matrix.transpose (P.hq i)
  obtain ⟨m,hm⟩ := P.twice qh (P.hq i) (P.hh i)
  rw [P.htr] at hm
  have oe : P.r+1=2*m := by exact_mod_cast hm
  obtain ⟨n,hn⟩ := P.r_even
  omega
end Cover

namespace System
variable {N : ℕ} (G : System N)
theorem no_lows (pos : 0 < N) (lo : G.lows) : False := by
  by_cases a : G.t=0
  · exact G.exclude_empty pos lo a
  have gt : 0 < Fintype.card G.T := by unfold t at a;omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp gt
  obtain ⟨P⟩ := (G.block lo).covered
  exact P.impossible i

theorem all_high (pos : 0 < N) : ∀ i, G.x i = 1 :=
  G.classify.resolve_right (G.no_lows pos)

theorem exceptional {s : ℕ} (ge : 5 ≤ s) (size : (N:ℤ)=4*(s:ℤ)-7)
    (sys : System N) : s = 70 := sys.regular ge size (sys.all_high (by omega))
end System

end
end LeapsInBounds.Proofs.BookRamseyMore.Gap
