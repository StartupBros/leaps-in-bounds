module

public import LeapsInBounds.Proofs.BookRamseyB3.Pair43

@[expose] public section

/-! Walking along the ordinary faces through x without backtracking
gives a periodic walk in the red neighbourhood of x, of period at most 14. -/
namespace LeapsInBounds.Proofs.BookRamseyB3.At43
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

variable {A : Mat} {x i j : V}

structure Tour (A : Mat) (x : V) (n : ℕ) where
  h : Avoiding 2 19 A
  v : ℕ → V
  face : ∀ k, Tile A x (v k) (v (k+1))
  apart : ∀ k, v k ≠ v (k+2)
  period : ∀ k, v (k+n) = v k
  inj : ∀ i < n, ∀ j < n, v i = v j → i = j

theorem walk (h : Avoiding 2 19 A) (g : Tile A x i j) :
    ∃ f : ℕ → V, f 0 = i ∧ f 1 = j ∧ (∀ k, Tile A x (f k) (f (k+1))) ∧ ∀ k, f k ≠ f (k+2) := by
  let T := {p : V × V // Tile A x p.1 p.2}
  have next (p : T) : ∃ q : T, q.val.1 = p.val.2 ∧ p.val.1 ≠ q.val.2 := by
    have a := p.property.flip h
    have hz := a.other h
    exact ⟨⟨(p.val.2,op A x p.val.2 p.val.1),a.across h hz⟩,rfl,hz.ne⟩
  choose G e w using next
  let F : ℕ → T := Nat.rec ⟨(i,j),g⟩ (fun _ p => G p)
  have step (k : ℕ) : (F (k+1)).val.1 = (F k).val.2 := e (F k)
  refine ⟨fun k => (F k).val.1,rfl,step 0,fun k => ?_,fun k => ?_⟩
  · dsimp only
    rw [step]
    exact (F k).property
  dsimp only
  change (F k).val.1 ≠ (F (k+1+1)).val.1
  rw [step (k+1)]
  exact w (F k)

theorem short_tour (h : Avoiding 2 19 A) (g : Tile A x i j) :
    ∃ n : ℕ, 3 ≤ n ∧ n ≤ 14 ∧ ∃ s : Tour A x n, s.v 0 = i ∧ s.v 1 = j := by
  classical
  obtain ⟨f,f0,f1,e,w⟩ := walk h g
  have red (k : ℕ) : A x (f k) = 1 := (e k).face.ij
  have edge (k : ℕ) : A (f k) (f (k+1)) = 1 := (e k).face.jk
  have back (k : ℕ) : A (f (k+1)) (f k) = 1 := (h.symm _ _).trans (edge k)
  let P (b : ℕ) := ∃ a < b, f b = f a
  have repeatEx : ∃ b, P b ∧ b ≤ 14 := by
    let G : Fin 15 → ↥(redNeighbors A x) := fun k =>
      ⟨f k.val,mem_redNeighbors.mpr (red k.val)⟩
    have not_inj : ¬ Function.Injective G := by
      intro inj
      have ct := Fintype.card_le_of_injective G inj
      rw [Fintype.card_fin,Fintype.card_coe] at ct
      have d := card_redNeighbors h x
      rw [g.x] at d
      omega
    unfold Function.Injective at not_inj
    push Not at not_inj
    obtain ⟨a,b,eq,ne⟩ := not_inj
    have he : f a.val = f b.val := congrArg Subtype.val eq
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨b,⟨a,lt,he.symm⟩,by omega⟩
    exact ⟨a,⟨b,gt,he⟩,by omega⟩
  let n := Nat.find repeatEx
  obtain ⟨⟨a,lt,ha⟩,le⟩ := show P n ∧ n ≤ 14 from Nat.find_spec repeatEx
  have unique {c d : ℕ} (hc : c < n) (hd : d < n) (eq : f c = f d) : c = d := by
    rcases lt_trichotomy c d with l | m | r
    · exact False.elim ((Nat.find_min repeatEx hd) ⟨⟨c,l,eq.symm⟩,by omega⟩)
    · exact m
    exact False.elim ((Nat.find_min repeatEx hc) ⟨⟨d,r,eq⟩,by omega⟩)
  have far : a+3 ≤ n := by
    have n1 := red_ne h (edge a)
    have n2 := w a
    by_contra! bad
    rcases (show n=a+1 ∨ n=a+2 by omega) with r | r <;> rw [r] at ha
    · exact n1 ha.symm
    · exact n2 ha.symm
  have prev : A (f a) (f (n-1)) = 1 := by
    have b := back (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),ha] at b
    exact b
  have diff : f (a+1) ≠ f (n-1) := fun eq => by
    have := unique (c := a+1) (d := n-1) (by omega) (by omega) eq
    omega
  have match1 : f (n+1) = f (a+1) := by
    have t := edge n
    rw [ha] at t
    rcases two_only h (red a) (red (a+1)) (edge a) (red (n-1)) prev diff (red _) t with z | z
    · exact z
    have u := w (n-1)
    rw [show n-1+2=n+1 by omega] at u
    exact False.elim (u z.symm)
  have same (k : ℕ) : f (n+k) = f (a+k) ∧ f (n+k+1) = f (a+k+1) := by
    induction k with
    | zero => exact ⟨ha,match1⟩
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc a k 1]
      refine ⟨ih.2,?_⟩
      have t := edge (n+k+1)
      rw [ih.2] at t
      rcases two_only h (red (a+k+1)) (red _) (back (a+k)) (red _) (edge (a+k+1))
        (w (a+k)) (red _) t with r | r
      · exact False.elim (w (n+k) (ih.1.trans r.symm))
      exact r
  have base : a=0 := by
    by_contra bad
    have before := back (a-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at before
    rcases two_only h (red a) (red (a+1)) (edge a) (red (n-1)) prev diff
        (red (a-1)) before with z|z
    · have u := w (a-1)
      rw [show a-1+2=a+1 by omega] at u
      contradiction
    have := unique (c:=a-1) (d:=n-1) (by omega) (by omega) z
    omega
  refine ⟨n-a,by omega,by omega,⟨h,fun k => f (a+k),?_,?_,?_,?_⟩,
    by change f (a+0) = i; rw [base]; exact f0,by change f (a+1) = j; rw [base]; exact f1⟩
  · intro k
    rw [← Nat.add_assoc]
    exact e (a+k)
  · intro k
    rw [← Nat.add_assoc]
    exact w (a+k)
  · intro k
    rw [show a+(k+(n-a))=n+k by omega]
    exact (same k).1

  · intro k hk l hl eq
    have := unique (c := a+k) (d := a+l) (by omega) (by omega) eq
    omega

namespace Tour
variable {n : ℕ} (s : Tour A x n)
theorem start (k : ℕ) : A x (s.v k) = 1 := (s.face k).face.ij
theorem next (k : ℕ) : A (s.v k) (s.v (k+1)) = 1 := (s.face k).face.jk
theorem val (k : ℕ) : deg A (s.v k) = 14 := (s.face k).y
include s in
theorem dx : deg A x = 14 := (s.face 0).x

theorem across (k : ℕ) : Other A x (s.v (k+1)) (s.v (k+2)) (s.v k) :=
  ⟨s.start k,(s.h.symm _ _).trans (s.next k),(s.apart k).symm⟩

theorem after (k : ℕ) : Other A x (s.v (k+1)) (s.v k) (s.v (k+2)) :=
  ⟨s.start (k+2),s.next (k+1),s.apart k⟩

theorem periodic (hn : 0 < n) (j i : ℕ) : s.v (j+(i%n)) = s.v (j+i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases l : i < n
    · rw [Nat.mod_eq_of_lt l]
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ i),ih (i-n) (by omega),
      ← s.period (j+(i-n)),show j+(i-n)+n=j+i by omega]

theorem distinct (j : ℕ) {a b : ℕ} (ha : a < n) (hb : b < n) (ne : a ≠ b) :
    s.v (j+a) ≠ s.v (j+b) := by
  intro eq
  have pos : 0 < n := by omega
  have per (i : ℕ) : s.v (i%n) = s.v i := by simpa using s.periodic pos 0 i
  have h : j + a ≡ j + b [MOD n] :=
    s.inj _ (Nat.mod_lt _ pos) _ (Nat.mod_lt _ pos) (by rw [per,per,eq])
  have hh := Nat.ModEq.add_left_cancel' j h
  exact ne (by simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hh)

theorem far (j : ℕ) {t : ℕ} (lo : 2 ≤ t) (hi : t+2 ≤ n) :
    A (s.v j) (s.v (j+t)) = 0 := by
  have c := pair_set s.h (s.start (j+(n-1)+1)) (s.start (j+(n-1)))
    ((s.h.symm _ _).trans (s.next (j+(n-1)))) (s.start (j+(n-1)+2))
    (s.next (j+(n-1)+1)) (s.apart (j+(n-1)))
  rw [show j+(n-1)+1=j+n by omega,show j+(n-1)+2=j+1+n by omega,s.period,s.period] at c
  apply (s.h.binary _ _).resolve_right
  intro red
  have m := mem_redCommon.mpr ⟨s.start (j+t),red⟩
  rw [c,mem_insert,mem_singleton] at m
  exact m.elim (s.distinct _ (by omega) (by omega) (by omega))
    (s.distinct _ (by omega) (by omega) (by omega))

end Tour
end LeapsInBounds.Proofs.BookRamseyB3.At43
