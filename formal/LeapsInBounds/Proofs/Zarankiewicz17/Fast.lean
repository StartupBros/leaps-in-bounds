import LeapsInBounds.Proofs.Zarankiewicz17.Core

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
The masks of `Core` with fewer operations on large numbers. `nf V` keeps the row sets that do
not have four elements in `V`. It depends on a few rows only, so the kernel's cache answers
most calls. Every step is a constant applied to its arguments, so the kernel copies little.
-/
namespace Karp
open Z17 Z17Core Z17Core.Rect

noncomputable def fn (x : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun p _ => f p) (Nat.succ x)
theorem fn_eq (x : Nat) (f : Nat → Nat) : fn x f = f x := rfl

section
variable (n : Nat → Nat) (all : Nat)
noncomputable def nf (V : Nat) : Nat := cnt n all 17 V 0 0 0 0

theorem nf_bit {V i : Nat} (lV : V < 2^16) (ha : all.testBit i = true) (no : ¬ ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧
      (V.testBit r1 = true ∧ V.testBit r2 = true ∧ V.testBit r3 = true ∧ V.testBit r4 = true) ∧
      ((n r1).testBit i = true ∧ (n r2).testBit i = true ∧ (n r3).testBit i = true ∧ (n r4).testBit i = true)) :
    (nf n all V).testBit i = true :=
  cnt_bit n ha no 17 V 0 0 0 0 0 lV (fun s hs => ⟨Nat.zero_le _, hs⟩) (by simp) (by simp) (by simp) (by simp)

variable (V c : Nat) (ft : Nat → Nat)
noncomputable def ea1 (ih : Nat → Nat → Nat) (U E p v : Nat) : Nat := ih (Nat.land U (nf n all v)) (Nat.land E p)
noncomputable def ea0 (ih : Nat → Nat → Nat) (U E p : Nat) : Nat :=
  fn (Nat.mod (Nat.shiftRight V (Nat.mul 32 (Nat.add (ft (Nat.xor E p)) c))) 4294967296) (ea1 n all ih U E p)
/-- Visit the flags `E`. They belong to the fields from `c` on. -/
noncomputable def eaF : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun U _ => U) (fun _ ih U E => Nat.rec (motive := fun _ => Nat) U (fun p _ => ea0 n all V c ft ih U E p) E)
theorem eaF_succ (f U p : Nat) : eaF n all V c ft (f+1) U (p+1) =
    eaF n all V c ft f (Nat.land U (nf n all (fld 32 V (Nat.add (ft (Nat.xor (p+1) p)) c)))) (Nat.land (p+1) p) := rfl
end

section
variable (n : Nat → Nat) (all : Nat) (ft : Nat → Nat) (N1 : List Nat) (o1 : Nat) (N : List Nat) (o full : Nat)
noncomputable def uz5 (V E E3 U : Nat) : Nat := eaF n all V 112 ft 60 U E3
noncomputable def uz4 (V E E2 U : Nat) : Nat := fn (Nat.shiftRight E 110) fun E3 => uz5 n all ft V E E3 (eaF n all V 57 ft 60 U E2)
/-- The flags are split into pieces of 55 bits, because the kernel hashes only 64 bits of a number. -/
noncomputable def uz3' (V U E : Nat) : Nat := fn (Nat.mod (Nat.shiftRight E 55) 36028797018963968) fun E2 =>
  fn (Nat.mod E 36028797018963968) fun E1 => uz4 n all ft V E E2 (eaF n all V 2 ft 60 U E1)
noncomputable def uz2 (a : List Nat) (r x V : Nat) : Nat :=
  fn (Nat.land (thr (fun x => sigA N1 x o1) a) (sigA N1 x o1)) (uz3' n all ft V (Nat.xor r (Nat.mod V 2305843009213693951)))
noncomputable def uz1 (a : List Nat) (r x : Nat) : Nat := fn (tag (vp N o (x::a))) (uz2 n all ft N1 o1 a r x)
/-- Row sets with no four rows that share three core columns. -/
noncomputable def uzF : List Nat → Nat := List.rec (motive := fun _ => Nat) full (fun x a r => fn x (uz1 n all ft N1 o1 N o a r))

theorem uzF_cons (x : Nat) (a : List Nat) : uzF n all ft N1 o1 N o full (x::a) = fn x (uz1 n all ft N1 o1 N o a (uzF n all ft N1 o1 N o full a)) := rfl
theorem uz1_eq (a : List Nat) (r x : Nat) : uz1 n all ft N1 o1 N o a r x = uz2 n all ft N1 o1 a r x (tag (vp N o (x::a))) := by
  unfold uz1; exact fn_eq _ _
end

theorem uzF_bit {n ft : Nat → Nat} {all k full i o1 : Nat} {N1 : List Nat} (hi : 64 ≤ i) {l : List Nat} {y : Nat}
    (hf : full.testBit i = true) (ha : all.testBit i = true) (hy : ∀ r < 16, (n r).testBit i = y.testBit r) :
    ∀ a : List Nat, a.length ≤ 16 →
      (¬ ∃ T ∈ l, ∃ r1 r2 r3 r4 : Nat, r2 < r1 ∧ r3 < r2 ∧ r4 < r3 ∧ r1 < a.length ∧
        (∀ r ∈ [r1,r2,r3,r4], y.testBit r = true ∧ ∀ j < k, T.testBit j = true → (rowAt a r).testBit j = true)) →
      (uzF n all ft N1 o1 ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) full a).testBit i = true := by
  intro a
  induction a with
  | nil => intro _ _; exact hf
  | cons x a ih =>
    intro len no
    have len' : a.length + 1 ≤ 16 := by simpa using len
    have prev := ih (by omega) (by
      rintro ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, a4, h⟩
      refine no ⟨T, hT, r1, r2, r3, r4, a1, a2, a3, by simp; omega, ?_⟩
      intro r hr
      have lt : r < a.length := by simp at hr; omega
      rw [rowAt_cons x a r lt]; exact h r hr)
    have go : ∀ c f U E, U.testBit i = true → (eaF n all (tag (vp ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) (x::a)))
        (c+2) ft f U E).testBit i = true := by
      intro c0 f
      induction f with
      | zero => intro U E h; exact h
      | succ f ih =>
        intro U E h
        cases E with
        | zero => exact h
        | succ p =>
          rw [eaF_succ, show Nat.add (ft (Nat.xor (p+1) p)) (c0+2) = Nat.add (Nat.add (ft (Nat.xor (p+1) p)) c0) 2 from rfl, fld_tag]
          generalize Nat.add (ft (Nat.xor (p+1) p)) c0 = c
          have same : ∀ r, (fld 32 (vp ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) (x::a)) c).testBit r = true →
              ∃ T ∈ l, l[c]? = some T ∧ r < (x::a).length ∧ ∀ j < k, T.testBit j = true → (rowAt (x::a) r).testBit j = true :=
            fun r hr => vp_field' (by omega) (by simp; omega) hr
          have lV : fld 32 (vp ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) (x::a)) c < 2^16 := by
            refine Nat.lt_pow_two_of_testBit _ fun r hr => ?_
            cases e : (fld 32 (vp ((List.range k).map (avoid 32 l)) (pack 32 (l.map fun _ => 1)) (x::a)) c).testBit r with
            | false => rfl
            | true => obtain ⟨_, _, _, h, _⟩ := same r e; simp at h; omega
          apply ih
          show (U &&& nf n all _).testBit i = true
          rw [Nat.testBit_and, h, Bool.true_and]
          apply nf_bit n all lV ha
          rintro ⟨r1, r2, r3, r4, a1, a2, a3, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩
          obtain ⟨T1, m1, e1, l1, t1⟩ := same r1 b1
          obtain ⟨T2, m2, e2, l2, t2⟩ := same r2 b2
          obtain ⟨T3, m3, e3, l3, t3⟩ := same r3 b3
          obtain ⟨T4, m4, e4, l4, t4⟩ := same r4 b4
          rw [e1] at e2 e3 e4
          obtain rfl := Option.some.inj e2; obtain rfl := Option.some.inj e3; obtain rfl := Option.some.inj e4
          have ll : ∀ r, r < (x::a).length → r < 16 := by intro r hr; simp at hr; omega
          refine no ⟨T1, m1, r1, r2, r3, r4, a1, a2, a3, l1, ?_⟩
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ⟨(hy _ (ll _ l1)).symm.trans c1, t1⟩
          · exact ⟨(hy _ (ll _ l2)).symm.trans c2, t2⟩
          · exact ⟨(hy _ (ll _ l3)).symm.trans c3, t3⟩
          · exact ⟨(hy _ (ll _ l4)).symm.trans c4, t4⟩
    rw [uzF_cons, fn_eq, uz1_eq]; unfold uz2 uz3' uz4 uz5
    rw [fn_eq, fn_eq, fn_eq, fn_eq]
    apply go 110; apply go 55; apply go 0
    show (_ ^^^ (_ % 2305843009213693951)).testBit i = true
    have lt : ∀ v, v % 2305843009213693951 < 2^i := fun v =>
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.mod_lt v (by omega)) (by decide : 2305843009213693951 < 2^64)) (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.testBit_xor, prev, Nat.testBit_lt_two_pow (lt _)]; rfl

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
