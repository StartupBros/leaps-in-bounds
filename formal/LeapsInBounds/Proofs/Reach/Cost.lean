import LeapsInBounds.Proofs.Reach.TracePairs
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.Reach
open Finset LeapsInBounds.Proofs.RegularWindow LeapsInBounds.Proofs.RegularWalks
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


/- Extra entries of the first row are multipliers for two valid inequalities.
The original four columns alone give the polynomial on the spectrum. -/
def edges (c : Cert) : ℤ := max 0 (c.co 0 4)
def pairs (c : Cert) : ℤ := max 0 (c.co 0 5)

def takeOut (d e : ℕ) (c : Cert) : Cert :=
  ⟨c.D, c.w,
   [c.co 0 0, c.co 0 1, c.co 0 2 - 3 * pairs c, c.co 0 3] ::
   [c.co 1 0, c.co 1 1, c.co 1 2 - ((d : ℤ) - e) * edges c, c.co 1 3] ::
   [c.co 2 0, c.co 2 1, c.co 2 2 + pairs c, c.co 2 3] ::
   [c.co 3 0, c.co 3 1, c.co 3 2 + edges c, c.co 3 3] :: c.c.drop 4, c.limit⟩

lemma unchanged (d e : ℕ) (c : Cert) (i j : ℕ) :
    (takeOut d e c).co (i+4) j = c.co (i+4) j := by
  change ((c.c.drop 4).getD i []).getD j 0 = _
  simp [Cert.co, List.getD_eq_getElem?_getD, Nat.add_comm]

def budget (d k e n : ℕ) (c : Cert) : ℤ :=
  budgetSmall k e n (takeOut d e c)

lemma tiny (f g : ℕ → ℝ) (p : ∀ i, f (i+4) = g (i+4)) (m : ℕ) :
    ∑ i ∈ range (m+4), f i - ∑ i ∈ range (m+4), g i =
      ∑ i ∈ range 4, f i - ∑ i ∈ range 4, g i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ∑ i ∈ range (m+4+1), f i - ∑ i ∈ range (m+4+1), g i = _
    rw [sum_range_succ f (m+4),sum_range_succ g (m+4),p]
    linarith only [ih]

lemma correction (c : Cert) (d k e : ℕ) (p q r : ℕ → ℝ) :
    let h := takeOut d e c
    (∑ i ∈ range (k+4), ((c.co i 1 : ℝ) * p i + c.co i 2 * q i + c.co i 3 * r i)) -
    (∑ i ∈ range (k+4), ((h.co i 1 : ℝ) * p i + h.co i 2 * q i + h.co i 3 * r i)) =
      (edges c : ℝ) * (((d : ℝ) - e) * q 1 - q 3) + (pairs c : ℝ) * (3 * q 0 - q 2) := by
  dsimp only
  rw [tiny _ _ (by intro i; simp only [unchanged])]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  simp only [takeOut, Cert.co, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  push_cast
  ring

lemma budget_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k e : ℕ}
    (h : DefE G d k e) (hd : 1 ≤ d) (hk : 4 ≤ k) (c : Cert) :
    ∑ i ∈ range k, ((c.co i 1 : ℝ) * t1 G k i + c.co i 2 * t2 G k e i +
      c.co i 3 * t3 G k e i) ≤ (budget d k e (Fintype.card V) c : ℝ) := by
  obtain ⟨u,rfl⟩ : ∃ u, d = u+1 := ⟨d-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, k = v+4 := ⟨k-4,by omega⟩
  have b := budgetSmall_spec h (takeOut (u+1) e c)
  have z := correction c (u+1) v e (t1 G (v+4)) (t2 G (v+4) e) (t3 G (v+4) e)
  have m := Transport.count (m := v+1) h hd
  have p := Pairs.inequality (m := v+1) h
  have m' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (edges c : ℝ) by
    exact_mod_cast (show 0 ≤ edges c from le_max_left _ _)) (sub_nonpos.mpr m)
  have p' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (pairs c : ℝ) by
    exact_mod_cast (show 0 ≤ pairs c from le_max_left _ _)) (sub_nonpos.mpr p)
  refine le_trans (sub_nonpos.mp ?_) b
  exact z.le.trans (add_nonpos m' p')

end LeapsInBounds.Proofs.Reach
