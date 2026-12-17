module

public import LeapsInBounds.Proofs.TernaryCoveringHabsieger
import Mathlib.Tactic

/-! A six-match ternary covering of size 59 would have rare symbols in
each coordinate. Its three- and four-coordinate multiplicities cannot all
hold in a set of distinct words. Habsieger published the bound 60 in 1994. -/
namespace LeapsInBounds.Proofs.TernaryCoveringSixMatches
open Finset CoveringCode TernaryCoveringHabsieger
private abbrev F := Fin 3
private abbrev P := F × F × F
private abbrev Pos := Fin 6
private abbrev Word := Pos → F
private def kernel (x y : P) := if prefixDistance x y = 0 then 7 else if prefixDistance x y = 1 then 1 else 0
private def score (N : P → ℕ) (x : P) := ∑ y, kernel x y * N y
private def weight (x y : P) := (![26,0,4,3] : Fin 4 → ℕ) (Fin.ofNat 4 (prefixDistance x y))

private theorem two_le (N : P → ℕ) (total : ∑ x, N x = 59) (h : ∀ x, 27 ≤ score N x) (x : P) :
    2 ≤ N x := by
  have wt : ∀ x, (∑ y, weight x y) = 98 := by decide +kernel
  have co : ∀ x y, (∑ z, weight x z * kernel z y) = 42 + (if x = y then 140 else 0) := by decide +kernel
  have init : 98*27 ≤ ∑ z, weight x z * score N z := by
    rw [← wt x,sum_mul]; exact sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (h z))
  have reindex : (∑ z, weight x z * score N z) = ∑ y, (∑ z, weight x z * kernel z y)*N y := by
    unfold score; simp_rw [mul_sum,← Nat.mul_assoc]; rw [sum_comm]; simp_rw [sum_mul]
  simp only [reindex,co,add_mul,sum_add_distrib,← mul_sum,total,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at init
  omega

private def plane (v : P → ℕ) (j : Fin 3) : ℕ :=
  ∑ x, if (![x.1,x.2.1,x.2.2] : Fin 3 → F) j = 0 then v x else 0
private def line (v : P → ℕ) : ℕ := ∑ z : F, v (0,0,z)

/-- If each coordinate-zero plane has at most one unit of excess, the
origin must contain one. A positive axial neighbor of an empty origin
would force the opposite zero plane to supply two distinct centers. -/
private theorem corner (d : P → ℕ) (cover : ∀ x, 1 ≤ score d x)
    (planes : ∀ j, plane d j ≤ 1) : 1 ≤ d (0,0,0) := by
  have p₀ := planes 0; have p₁ := planes 1; have p₂ := planes 2
  have h₀ := cover (0,0,0)
  have h₁ := cover (0,0,1); have h₂ := cover (0,0,2)
  have h₃ := cover (0,1,0); have h₄ := cover (0,2,0)
  have h₅ := cover (1,0,0); have h₆ := cover (2,0,0)
  norm_num [plane,score,kernel,prefixDistance,Fintype.sum_prod_type,Fin.sum_univ_succ] at p₀ p₁ p₂ h₀ h₁ h₂ h₃ h₄ h₅ h₆
  by_contra! empty
  have none (a : ℕ) (h : 0 < a → False) : a = 0 := by omega
  have x₁ := none (d (0,0,1)) (by intro h; omega)
  have x₂ := none (d (0,0,2)) (by intro h; omega)
  have x₃ := none (d (0,1,0)) (by intro h; omega)
  have x₄ := none (d (0,2,0)) (by intro h; omega)
  have x₅ := none (d (1,0,0)) (by intro h; omega)
  have x₆ := none (d (2,0,0)) (by intro h; omega)
  omega

private theorem rare_triple (N : P → ℕ) (tot : ∑ x, N x = 59)
    (h : ∀ x, 27 ≤ score N x) (rare : ∀ j, plane N j ≤ 19) :
    N (0,0,0) = 3 ∧ line N ≤ 7 := by
  let d (x : P) := N x - 2
  have eqn (x : P) : N x = d x + 2 := by have := two_le N tot h x; dsimp [d]; omega
  have pl (j : F) : plane N j = plane d j + 18 := by
    have vol : ∀ k : F, plane (fun _ => 2) k = 18 := by decide +kernel
    rw [← vol j]; unfold plane
    simp only [eqn,← sum_add_distrib]; apply sum_congr rfl
    intro x _; split_ifs <;> omega
  have pd (j : F) : plane d j ≤ 1 := by have := rare j; rw [pl] at this; omega
  have cov (x : P) : 1 ≤ score d x := by
    have t : ∀ y, (∑ z, kernel y z) = 13 := by decide +kernel
    have he : score N x = score d x + 26 := by
      unfold score; simp only [eqn,mul_add,sum_add_distrib,← sum_mul,t]; rfl
    have := h x; omega
  have hc := corner d cov pd
  have hline : line d ≤ plane d 0 := by
    unfold line plane
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hmin : d (0,0,0) ≤ line d := by unfold line; simp [Fin.sum_univ_succ]
  have hl : line N = line d + 6 := by simp [line,eqn,sum_add_distrib]
  have ha := pd 0
  have hb := eqn (0,0,0)
  omega

private def reorder3 (j k l : Pos) : Equiv.Perm Pos :=
  let a := Equiv.swap 0 j
  let b := (Equiv.swap 1 (a.symm k)).trans a
  (Equiv.swap 2 (b.symm l)).trans b
private def reorder4 (v : Fin 4 → Pos) : Equiv.Perm Pos :=
  let a := reorder3 (v 0) (v 1) (v 2)
  (Equiv.swap 3 (a.symm (v 3))).trans a

private theorem reorder_three : ∀ j k l : Pos, j ≠ k → j ≠ l → k ≠ l →
    reorder3 j k l 0 = j ∧ reorder3 j k l 1 = k ∧ reorder3 j k l 2 = l := by decide +kernel
private theorem reorder_four : ∀ v : Fin 4 → Pos, Function.Injective v → ∀ j : Fin 4,
    reorder4 v (Fin.castAdd 2 j) = v j := by decide +kernel

private theorem distance_reindex (e : Equiv.Perm Pos) (w z : Word) :
    hammingDist (fun j => w (e.symm j)) z = hammingDist w (fun j => z (e j)) := by
  unfold hammingDist
  apply Finset.card_bij (fun i _ => e.symm i)
  · intro i hi; simpa using hi
  · intro _ _ _ _ hh; exact e.symm.injective hh
  · intro b hb; exact ⟨e b,by simpa using hb,e.symm_apply_apply _⟩

private def group {I : Type*} [Fintype I] (f : I → Word) (s : Finset Pos) : Finset I :=
  univ.filter (fun i => ∀ j ∈ s, f i j = 0)
private def mass {I : Type*} [Fintype I] (f : I → Word) (s : Finset Pos) := (group f s).card
private def Cover {I : Type*} (f : I → Word) := ∀ w, ∃ i, hammingDist w (f i) ≤ 1

private theorem triple_counts {I : Type*} [Fintype I] (f : I → Word) (inj : Function.Injective f)
    (cover : Cover f) (M : Fintype.card I = 59) (rare : ∀ j, mass f {j} ≤ 19)
    (j k l : Pos) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    mass f {j,k,l} = 3 ∧ mass f {j,k} ≤ 7 := by
  classical
  let e := reorder3 j k l
  obtain ⟨e₀,e₁,e₂⟩ := reorder_three j k l hjk hjl hkl
  let g (i : I) (t : Pos) := f i (e t)
  have ig : Function.Injective g := fun i b hb => inj (funext fun t => by
    simpa [g] using congrFun hb (e.symm t))
  have cg : Cover g := by
    intro w
    obtain ⟨i,hi⟩ := cover (fun t => w (e.symm t))
    exact ⟨i,by rwa [distance_reindex] at hi⟩
  let t (i : I) : P := (f i j,f i k,f i l)
  let N (x : P) := ∑ i, if t i = x then 1 else 0
  have lift (weight : P → ℕ) : (∑ x, weight x * N x) = ∑ i, weight (t i) := by
    unfold N; simp_rw [mul_sum]; rw [sum_comm]; simp [mul_ite]
  have tot : ∑ x, N x = 59 := by simpa [M] using lift (fun _ => 1)
  have h (x : P) : 27 ≤ score N x := by
    have hh := indexed_prefix_capacity (k := 3) g ig cg x
    have p₀ (i : I) : g i 0 = f i j := congrArg (f i) e₀
    have p₁ (i : I) : Fin.tail (g i) 0 = f i k := congrArg (f i) e₁
    have p₂ (i : I) : Fin.tail (Fin.tail (g i)) 0 = f i l := congrArg (f i) e₂
    unfold score; rw [lift]
    convert (by simpa only [kernel,t,p₀,p₁,p₂,show TernaryCoveringSphere.volume 3 1 = 7 by decide] using hh : 3^3 ≤ ∑ i, kernel x (t i)) using 1
  have plane_eq (s : F) : plane N s = mass f {(![j,k,l] : F → Pos) s} := by
    let z (x : P) : ℕ := if (![x.1,x.2.1,x.2.2] : F → F) s = 0 then 1 else 0
    have lhs : plane N s = ∑ x, z x * N x := by
      unfold plane z; apply sum_congr rfl; intro x _; split_ifs <;> simp
    rw [lhs,lift]; unfold mass group; rw [card_filter]
    apply sum_congr rfl; intro i _; fin_cases s <;> simp [z,t] <;> rfl
  obtain ⟨hn,hl⟩ := rare_triple N tot h (fun s => (plane_eq s).trans_le (rare _))
  have triple : mass f {j,k,l} = N (0,0,0) := by
    unfold mass group N; rw [card_filter]; simp [t]
  have pair : mass f {j,k} = line N := by
    let w (x : P) : ℕ := if x.1 = 0 ∧ x.2.1 = 0 then 1 else 0
    have lhs : (∑ x, w x * N x) = line N := by simp [w,line,Fintype.sum_prod_type,Fin.sum_univ_succ]
    rw [← lhs,lift]; unfold mass group; rw [card_filter]; simp [w,t]
  exact ⟨triple.trans hn,pair.trans_le hl⟩

private abbrev Four := Fin 4
private def selected (t : Finset Four) (x : Four → F) : ℕ := if ∀ j ∈ t, x j = 0 then 1 else 0
private def layers (k : ℕ) := (univ : Finset Four).powersetCard k
private def marks (k : ℕ) (x : Four → F) : ℕ := ∑ t ∈ layers k, selected t x
private def targets := (univ : Finset (Four → F)).filter (fun x => (univ.filter (fun j => x j = 0)).card = 2)
private def supply (x y : Four → F) := if hammingDist x y = 0 then 5 else if hammingDist x y = 1 then 1 else 0

-- A center with s zero symbols in the chosen four coordinates supplies
-- 0, 3, 7, 6, 0 outcomes respectively when s runs from zero to four.
private theorem local_identity : ∀ y : Four → F,
    (∑ x ∈ targets, supply x y) + 6*marks 3 y = 3*marks 1 y + marks 2 y + 6*selected univ y := by
  decide +kernel

private theorem quadruple {I : Type*} [Fintype I] (f : I → Word) (inj : Function.Injective f)
    (cover : Cover f) (M : Fintype.card I = 59) (rare : ∀ j, mass f {j} ≤ 19)
    (v : Four → Pos) (hv : Function.Injective v) : 3 ≤ mass f (univ.image v) := by
  classical
  let e := reorder4 v
  let g (i : I) (s : Pos) := f i (e s)
  let y (i : I) (s : Four) := f i (v s)
  have cg : Cover g := by
    intro w
    obtain ⟨i,hi⟩ := cover (fun t => w (e.symm t))
    exact ⟨i,by rwa [distance_reindex] at hi⟩
  have sub (x : Four → F) : 9 ≤ ∑ i, supply x (y i) := by
    simpa only [show (3:ℕ)^2 = 9 by decide,g,e,y,reorder_four v hv,supply,show TernaryCoveringSphere.volume 2 1 = 5 by decide]
      using indexed_slice_capacity (m := 4) (k := 2) g cg x
  have total : 216 ≤ ∑ i, ∑ x ∈ targets, supply x (y i) := by
    have H := sum_le_sum (s := targets) (fun x _ => sub x)
    rw [sum_comm] at H
    simpa only [sum_const,show targets.card = 24 by decide +kernel,smul_eq_mul] using H
  have sel (s : Finset Four) : (∑ i, selected s (y i)) = mass f (s.image v) := by
    unfold mass group selected; rw [card_filter]; simp [y]
  have eqs (k : ℕ) : (∑ i, marks k (y i)) = ∑ s ∈ layers k, mass f (s.image v) := by
    unfold marks; rw [sum_comm]; simp only [sel]
  have h₁ : ∀ s ∈ layers 1, mass f (s.image v) ≤ 19 := by
    intro s hs
    obtain ⟨b,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
    simpa using rare (v b)
  have h₂ : ∀ s ∈ layers 2, mass f (s.image v) ≤ 7 := by
    intro s hs
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    have third : ∀ a b : Pos, ∃ l : Pos, a ≠ l ∧ b ≠ l := by decide
    obtain ⟨l,hl,hl'⟩ := third (v a) (v b)
    simpa using (triple_counts f inj cover M rare (v a) (v b) l (hv.ne hab) hl hl').2
  have h₃ : ∀ s ∈ layers 3, 3 ≤ mass f (s.image v) := by
    intro s hs
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hs).2
    simpa using (triple_counts f inj cover M rare (v a) (v b) (v c) (hv.ne hab) (hv.ne hac) (hv.ne hbc)).1.ge
  have s₁ := sum_le_sum h₁
  have s₂ := sum_le_sum h₂
  have s₃ := sum_le_sum h₃
  have id := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => local_identity (y i))
  simp only [sum_add_distrib,← mul_sum,eqs,sel] at id
  simp only [sum_const,show (layers 1).card = 4 by decide,show (layers 2).card = 6 by decide,
    show (layers 3).card = 4 by decide,smul_eq_mul] at s₁ s₂ s₃
  omega

private theorem impossible {I : Type*} [Fintype I] (f : I → Word) (inj : Function.Injective f)
    (cover : Cover f) (M : Fintype.card I = 59) (rare : ∀ j, mass f {j} ≤ 19) : False := by
  classical
  let base : Finset Pos := {0,1,2}
  let B := group f base
  have three : B.card = 3 := (triple_counts f inj cover M rare 0 1 2 (by decide) (by decide) (by decide)).1
  have always (i : I) (hi : i ∈ B) (j : Pos) : f i j = 0 := by
    by_cases hj : j ∈ base
    · exact (mem_filter.mp hi).2 j hj
    let v : Four → Pos := ![0,1,2,j]
    have inject : ∀ a : Pos, a ∉ ({0,1,2} : Finset Pos) → Function.Injective (![0,1,2,a] : Four → Pos) := by decide
    have low := quadruple f inj cover M rare v (inject j hj)
    have sub : base ⊆ univ.image v := by
      intro b hb
      simp only [base,mem_insert,mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
    have small : group f (univ.image v) ⊆ B := fun i h =>
      mem_filter.mpr ⟨mem_univ _,fun j hj => (mem_filter.mp h).2 j (sub hj)⟩
    have eq := eq_of_subset_of_card_le small (by change B.card ≤ mass f (univ.image v); omega)
    rw [← eq] at hi
    exact (mem_filter.mp hi).2 j (mem_image.mpr ⟨3,mem_univ _,rfl⟩)
  have singleton : B.card ≤ 1 := card_le_one.mpr (fun i hi j hj =>
    inj (funext fun k => (always i hi k).trans (always j hj k).symm))
  omega

/-- The historical six-match lower bound of 60 (Habsieger, 1994). -/
public theorem lower_6_1 : LowerBound 3 6 1 60 := by
  classical
  intro S hS
  by_contra! hsmall
  have room : 59 ≤ (univ : Finset Word).card := by simp [Word]
  obtain ⟨C,hSC,_,size⟩ := exists_subsuperset_card_eq (subset_univ S) (show S.card ≤ 59 by omega) room
  have M : Fintype.card ↥C = 59 := by simpa using size
  have pick (j : Pos) : ∃ a : F, ((univ : Finset ↥C).filter fun i => i.val j = a).card ≤ 19 := by
    have hh := card_eq_sum_card_fiberwise (s := (univ : Finset ↥C)) (t := (univ : Finset F))
      (f := fun i => i.val j) (fun _ _ => mem_univ _)
    by_contra! none
    have h₀ := none 0; have h₁ := none 1; have h₂ := none 2
    simp [Fin.sum_univ_succ,size] at hh h₀ h₁ h₂
    omega
  choose r hr using pick
  let e (j : Pos) := Equiv.swap (r j) (0 : F)
  let f (i : ↥C) (j : Pos) := e j (i.val j)
  have inj : Function.Injective f := by
    intro i l hh
    apply Subtype.ext; funext j
    exact (e j).injective (congrFun hh j)
  have cover : Cover f := by
    intro w
    let w' (j : Pos) := (e j).symm (w j)
    obtain ⟨c,hc,hd⟩ := hS w'
    have hh := hammingDist_comp (fun j => (e j : F → F)) (x := w') (y := c) (fun j => (e j).injective)
    refine ⟨⟨c,hSC hc⟩,?_⟩
    simpa [f,w'] using hh.le.trans hd
  have rare (j : Pos) : mass f {j} ≤ 19 := by
    have test (i : ↥C) : f i j = 0 ↔ i.val j = r j := by
      have hz : e j (r j) = 0 := Equiv.swap_apply_left _ _
      exact (show e j (i.val j) = 0 ↔ _ by rw [← hz]; exact (e j).injective.eq_iff)
    simpa [mass,group,test] using hr j
  exact impossible f inj cover M rare

end LeapsInBounds.Proofs.TernaryCoveringSixMatches
