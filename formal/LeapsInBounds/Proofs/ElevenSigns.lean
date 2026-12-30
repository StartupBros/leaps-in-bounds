module
public import LeapsInBounds.Proofs.ElevenSplit

/-!
# Using both Gram matrices: exclusion of the surviving square signatures
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

def Special (A : Mat) :=
  (∃ m, 3 ≤ m ∧ Count (Free A) univ m) ∧
  (∃ m, 3 ≤ m ∧ Count (Fixed A) univ m)

def target (j : ℕ) : ℤ := ((321+(j:ℤ))*1024)^2

theorem special {A : Mat} (p : Nice A) {j : ℕ} (hj : j < 18)
    (e : A.det = (target j : ℝ)) : Special A := by
  have eq : vol A univ = A.det := by
    rw [reindex _ (fun x => x) Function.injective_id (by simp)]
    rfl
  have big : 108046319616 ≤ vol A univ := by
    rw [eq,e]
    unfold target
    push_cast
    nlinarith only [show (0:ℝ) ≤ j by positivity, sq_nonneg (j:ℝ)]
  obtain ⟨s,a,z⟩ := walkEnd p big 11 1 (empty A) start (by simp)
    (fun _ h => card_pos.mpr h.2.2)
  obtain ⟨_,_,_,v,r,t⟩ := a
  have g : s.e = target j := by exact_mod_cast (v.symm.trans (eq.trans e))
  have k : ¬s.e < 108046319616 := by
    rw [v] at big
    exact not_lt.mpr (by exact_mod_cast big)
  have no : ¬((List.range 18).all (fun i =>
      decide (s.e ≠ ((321+(i:ℤ))*1024)^2))) = true := by
    intro f
    exact of_decide_eq_true (List.all_eq_true.mp f j (List.mem_range.mpr hj)) g
  have h : 3 ≤ s.loose ∧ 3 ≤ s.fixed := by
    rw [finalTest,Bool.or_eq_true,Bool.or_eq_true] at z
    exact of_decide_eq_true ((z.resolve_right no).resolve_left
      (fun h => k (of_decide_eq_true h)))
  exact ⟨⟨_,h.1,r⟩,⟨_,h.2,t⟩⟩

variable {A B X : Mat} {i j k : V}

theorem freeEq (p : Nice A) (u : Free A i) (j : V) :
    A i j = (if i = j then 12 else 0) - 1 := by
  by_cases e : i = j
  · subst j; norm_num [p.1.diag]
  · simp [u _ e,e]

theorem cross (p : Nice A) (q : Nice B) (h : A * X = X * B)
    (u : Free A i) (j : V) :
    (∑ y, delta B j y * X i y) = (∑ y, X i y) - ∑ y, X y j := by
  have e := congrArg (fun M : Mat => M i j) h
  change (A * X) i j = (X * B) i j at e
  rw [Matrix.mul_apply,Matrix.mul_apply] at e
  simp only [freeEq p u,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,
    sum_ite_eq,mem_univ,ite_true,sym q.1.pd j,mul_comm (X i _) (B j _)] at e
  simp only [delta,sub_mul,add_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true]
  linarith

theorem agree (p : Nice A) (q : Nice B) (h : A * X = X * B)
    (u : Free A i) (v : Free A j) (hk : Free B k) (x) (fix : Fixed B x) :
    X i x = X j x := by
  have rows {z} (hz : Free A z) : (∑ y, X z y) = ∑ y, X y k := by
    have b := cross p q h hz k
    have d (y) : delta B k y = 0 := by unfold delta; rw [freeEq q hk]; ring
    simp [d] at b
    linarith
  apply sub_eq_zero.mp
  apply fix (fun y => X i y - X j y)
  intro a
  simp only [mul_sub,sum_sub_distrib,cross p q h u,cross p q h v,rows u,rows v,sub_self]

theorem triple {P : V → Prop} {m : ℕ} (l : 3 ≤ m) (c : Count P univ m) :
    ∃ i j k, P i ∧ P j ∧ P k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨T,_,sz,h⟩ := c
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (T.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((T.erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)
  obtain ⟨kj,hk'⟩ := mem_erase.mp hk
  obtain ⟨ki,x⟩ := mem_erase.mp hk'
  obtain ⟨ji,y⟩ := mem_erase.mp hj
  exact ⟨i,j,k,h i hi,h j y,h k x,ji.symm,ki.symm,kj.symm⟩

theorem impossible (p : Nice A) (q : Nice B) (e : A = X * Xᵀ) (h : A * X = X * B)
    (sign : ∀ i j, X i j = 1 ∨ X i j = -1) (ha : Special A) (hb : Special B) :
    False := by
  obtain ⟨_,l,b⟩ := ha.1
  obtain ⟨i,j,k,fi,fj,fk,ij,ik,jk⟩ := triple l b
  obtain ⟨_,l',b'⟩ := hb.1
  obtain ⟨a,_,_,fa,_⟩ := triple l' b'
  obtain ⟨m,lm,T,_,sz,f⟩ := hb.2
  have estimate (x : V) :
      (if x ∈ T then (4:ℝ) else 0) - 1 ≤
      X i x * X j x + X i x * X k x + X j x * X k x := by
    by_cases hx : x ∈ T
    · rw [agree p q h fi fj fa x (f x hx),agree p q h fj fk fa x (f x hx)]
      rcases sign k x with y|y <;> norm_num [y,hx]
    · rcases sign i x with y|y <;> rcases sign j x with z|z <;>
        rcases sign k x with w|w <;> norm_num [y,z,w,hx]
  have b := sum_le_sum (s:=univ) (fun x _ => estimate x)
  have dot (x y : V) : ∑ u, X x u * X y u = A x y := by
    rw [e,Matrix.mul_apply]; rfl
  rw [sum_add_distrib,sum_add_distrib,dot,dot,dot,fi j ij,fi k ik,fj k jk,
    sum_sub_distrib,← sum_filter] at b
  have r : (univ.filter fun x => x ∈ T) = T := by ext; simp
  rw [r] at b
  have t : (3:ℝ) ≤ m := by exact_mod_cast lm
  norm_num [sum_const,sz,V] at b
  linarith

end LeapsInBounds.Proofs.Eleven
