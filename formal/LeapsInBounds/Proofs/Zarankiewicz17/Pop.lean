import LeapsInBounds.Proofs.Zarankiewicz17.Light

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
Counting bits in all 64-bit fields of a number at once. Each round adds neighbouring
fields, so six rounds turn single bits into the bit counts of the fields.
-/
namespace Karp

/-- Add neighbouring fields of width `B`. `M` repeats `2^B-1` at distance `2B`. -/
noncomputable def rnd (B M y : Nat) : Nat := Nat.add (Nat.land y M) (Nat.land (Nat.shiftRight y B) M)

def pairs : List Nat → List Nat
  | a::b::l => (a+b) :: pairs l
  | l => l

theorem rnd_pack {B : Nat} : ∀ (n : Nat) (l : List Nat), l.length = 2*n → (∀ x ∈ l, x < 2^B) →
    rnd B ((2^B-1) * ones (2*B) n) (pack B l) = pack (2*B) (pairs l) := by
  intro n
  induction n with
  | zero => intro l h _; have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
            subst this; simp [rnd, ones, pack, pairs]
  | succ n ih =>
    intro l h hx
    match l, h, hx with
    | a::b::l, h, hx =>
      have ha := hx a (by simp); have hb := hx b (by simp)
      have i := ih l (by simp at h; omega) fun x hx' => hx x (by simp [hx'])
      have pos : 0 < 2^B := Nat.pow_pos (by omega)
      have sq : 2^(2*B) = 2^B * 2^B := by rw [← Nat.pow_add]; congr 1; omega
      have le : 2^B ≤ 2^(2*B) := Nat.pow_le_pow_right (by omega) (by omega)
      have M : (2^B-1) * ones (2*B) (n+1) = (2^B-1) + 2^(2*B) * ((2^B-1) * ones (2*B) n) := by
        rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
      have X : pack B (a::b::l) = (a + 2^B * b) + 2^(2*B) * pack B l := by
        simp only [pack]; rw [sq, Nat.mul_add, Nat.mul_assoc]; omega
      have lt : a + 2^B * b < 2^(2*B) := by
        have := Nat.mul_le_mul_left (2^B) hb; rw [Nat.succ_eq_add_one, Nat.mul_succ] at this; rw [sq]; omega
      have sh : pack B (a::b::l) >>> B = b + 2^B * pack B l := by
        rw [Nat.shiftRight_eq_div_pow]; simp only [pack]
        rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt ha, Nat.zero_add]
      have and1 : ∀ u v, u < 2^B → (u + 2^B * v) &&& (2^B-1) = u := by
        intro u v hu; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      have r1 : pack B (a::b::l) &&& ((2^B-1) * ones (2*B) (n+1)) = a + 2^(2*B) * (pack B l &&& ((2^B-1) * ones (2*B) n)) := by
        rw [X, M, split_land lt (by omega), and1 _ _ ha]
      have r2 : (pack B (a::b::l) >>> B) &&& ((2^B-1) * ones (2*B) (n+1)) = b + 2^(2*B) * ((pack B l >>> B) &&& ((2^B-1) * ones (2*B) n)) := by
        have y0 := Nat.mod_lt (pack B l) pos
        have e : b + 2^B * pack B l = (b + 2^B * (pack B l % 2^B)) + 2^(2*B) * (pack B l >>> B) := by
          have := Nat.mod_add_div (pack B l) (2^B)
          rw [Nat.shiftRight_eq_div_pow, sq, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, this]
        have l2 : b + 2^B * (pack B l % 2^B) < 2^(2*B) := by
          have := Nat.mul_le_mul_left (2^B) y0; rw [Nat.succ_eq_add_one, Nat.mul_succ] at this; rw [sq]; omega
        rw [sh, e, M, split_land l2 (by omega), and1 _ _ hb]
      show (pack B (a::b::l) &&& _) + ((pack B (a::b::l) >>> B) &&& _) = _
      rw [r1, r2]
      have i : (pack B l &&& ((2^B-1) * ones (2*B) n)) + ((pack B l >>> B) &&& ((2^B-1) * ones (2*B) n)) = pack (2*B) (pairs l) := i
      simp only [pairs, pack]; rw [← i, Nat.mul_add]; omega

theorem pairs_spec : ∀ (n : Nat) (l : List Nat) (c : Nat), l.length = 2*n → (∀ x ∈ l, x ≤ c) →
    (pairs l).length = n ∧ (∀ x ∈ pairs l, x ≤ 2*c) ∧ ∀ i < n, (pairs l).getD i 0 = l.getD (2*i) 0 + l.getD (2*i+1) 0 := by
  intro n
  induction n with
  | zero => intro l c h _; have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
            subst this; simp [pairs]
  | succ n ih =>
    intro l c h hx
    match l, h, hx with
    | a::b::l, h, hx =>
      have ha := hx a (by simp); have hb := hx b (by simp)
      obtain ⟨i1, i2, i3⟩ := ih l c (by simp at h; omega) fun x hx' => hx x (by simp [hx'])
      refine ⟨by simp [pairs, i1], ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact i2 x hx
      · intro i hi
        cases i with
        | zero => simp [pairs]
        | succ i =>
          have := i3 i (by omega)
          simp only [pairs, List.getD_cons_succ]; rw [this, show 2*(i+1) = 2*i+1+1 by omega]
          simp

/-- Sum of `n` entries from place `s`. -/
def seg (l : List Nat) (s n : Nat) : Nat := ((List.range n).map fun j => l.getD (s+j) 0).sum

theorem seg_add (l : List Nat) (s n m : Nat) : seg l s (n+m) = seg l s n + seg l (s+n) m := by
  unfold seg
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 2; apply List.map_congr_left; intro j _; simp [Nat.add_assoc]

theorem seg_pairs {n : Nat} {l : List Nat} {c : Nat} (h : l.length = 2*n) (hx : ∀ x ∈ l, x ≤ c) :
    ∀ w s, s + w ≤ n → seg (pairs l) s w = seg l (2*s) (2*w) := by
  intro w
  induction w with
  | zero => intro s _; rfl
  | succ w ih =>
    intro s hs
    rw [seg_add _ s w 1, ih s (by omega), show 2*(w+1) = 2*w+2 by omega, seg_add _ (2*s) (2*w) 2]
    congr 1
    have := (pairs_spec n l c h hx).2.2 (s+w) (by omega)
    simp only [seg, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, this]
    rw [show 2*(s+w) = 2*s+2*w by omega]

/-- Counts of the 64-bit fields. `M1, M2, ...` are the masks of the rounds. -/
noncomputable def pop64 (m : Nat) (X : Nat) : Nat :=
  rnd 32 (Nat.mul 4294967295 (ones 64 m)) (rnd 16 (Nat.mul 65535 (ones 32 (Nat.mul 2 m))) (rnd 8 (Nat.mul 255 (ones 16 (Nat.mul 4 m)))
    (rnd 4 (Nat.mul 15 (ones 8 (Nat.mul 8 m))) (rnd 2 (Nat.mul 3 (ones 4 (Nat.mul 16 m))) (rnd 1 (Nat.mul 1 (ones 2 (Nat.mul 32 m))) X)))))

def bitsOf (n X : Nat) : List Nat := (List.range n).map fun i => (X.testBit i).toNat

theorem pack_bits : ∀ (n X : Nat), X < 2^n → pack 1 (bitsOf n X) = X := by
  intro n X h
  apply Nat.eq_of_testBit_eq; intro i
  have bit : ∀ (l : List Nat), (∀ x ∈ l, x ≤ 1) → ∀ i, (pack 1 l).testBit i = decide (l.getD i 0 = 1) := by
    intro l
    induction l with
    | nil => intro _ i; simp [pack]
    | cons x l ih =>
      intro hx i
      have h1 := hx x (by simp)
      rw [pack, split_bit (by omega)]
      cases i with
      | zero => have : x = 0 ∨ x = 1 := by omega
                rcases this with rfl | rfl <;> simp
      | succ i => rw [ite_eq_right (by omega), Nat.add_sub_cancel, ih fun y hy => hx y (by simp [hy])]; simp
  rw [bit _ (by intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; cases X.testBit j <;> simp)]
  by_cases lt : i < n
  · simp [bitsOf, List.getD_eq_getElem?_getD, lt]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [bitsOf, List.getD_eq_getElem?_getD, lt]

/-- Number of set bits among the first 64 of field `i`. -/
def cnt64 (X i : Nat) : Nat := seg (bitsOf (64*(i+1)) X) (64*i) 64

theorem pop64_eq {m X : Nat} (h : X < 2^(64*m)) : ∃ cs : List Nat, cs.length = m ∧ pop64 m X = pack 64 cs ∧
    ∀ i < m, cs.getD i 0 = seg (bitsOf (64*m) X) (64*i) 64 ∧ cs.getD i 0 ≤ 64 := by
  let l0 := bitsOf (64*m) X
  have e0 : l0.length = 2*(32*m) := by simp [l0, bitsOf]; omega
  have b0 : ∀ x ∈ l0, x ≤ 1 := by intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; cases X.testBit j <;> simp
  obtain ⟨e1, b1, _⟩ := pairs_spec _ l0 1 e0 b0
  have e1' : (pairs l0).length = 2*(16*m) := by omega
  obtain ⟨e2, b2, _⟩ := pairs_spec _ _ _ e1' b1
  have e2' : (pairs (pairs l0)).length = 2*(8*m) := by omega
  obtain ⟨e3, b3, _⟩ := pairs_spec _ _ _ e2' b2
  have e3' : (pairs (pairs (pairs l0))).length = 2*(4*m) := by omega
  obtain ⟨e4, b4, _⟩ := pairs_spec _ _ _ e3' b3
  have e4' : (pairs (pairs (pairs (pairs l0)))).length = 2*(2*m) := by omega
  obtain ⟨e5, b5, _⟩ := pairs_spec _ _ _ e4' b4
  have e5' : (pairs (pairs (pairs (pairs (pairs l0))))).length = 2*m := by omega
  obtain ⟨e6, b6, _⟩ := pairs_spec _ _ _ e5' b5
  refine ⟨_, e6, ?_, ?_⟩
  · have r0 := rnd_pack (B := 1) _ _ e0 fun x hx => by have := b0 x hx; omega
    have r1 := rnd_pack (B := 2) _ _ e1' fun x hx => by have := b1 x hx; omega
    have r2 := rnd_pack (B := 4) _ _ e2' fun x hx => by have := b2 x hx; omega
    have r3 := rnd_pack (B := 8) _ _ e3' fun x hx => by have := b3 x hx; omega
    have r4 := rnd_pack (B := 16) _ _ e4' fun x hx => by have := b4 x hx; omega
    have r5 := rnd_pack (B := 32) _ _ e5' fun x hx => by have := b5 x hx; omega
    rw [pack_bits _ _ h] at r0
    have c : pop64 m X = rnd 32 ((2^32-1) * ones (2*32) m) (rnd 16 ((2^16-1) * ones (2*16) (2*m)) (rnd 8 ((2^8-1) * ones (2*8) (4*m))
      (rnd 4 ((2^4-1) * ones (2*4) (8*m)) (rnd 2 ((2^2-1) * ones (2*2) (16*m)) (rnd 1 ((2^1-1) * ones (2*1) (32*m)) X))))) := rfl
    rw [c, r0, r1, r2, r3, r4, r5]
  · intro i hi
    have one : ∀ (l : List Nat) i, seg l i 1 = l.getD i 0 := by intro l i; simp [seg]
    have s := seg_pairs e5' b5 1 i (by omega)
    rw [seg_pairs e4' b4 _ _ (by omega), seg_pairs e3' b3 _ _ (by omega), seg_pairs e2' b2 _ _ (by omega), seg_pairs e1' b1 _ _ (by omega),
      seg_pairs e0 b0 _ _ (by omega), one] at s
    refine ⟨by rw [s]; congr 1; omega, ?_⟩
    have := b6 ((pairs (pairs (pairs (pairs (pairs (pairs l0)))))).getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _)
    omega

/-- Different places with set bits are counted. -/
theorem seg_ge {n X i : Nat} (hi : 64*(i+1) ≤ n) (bs : List Nat) (nd : bs.Nodup) (h : ∀ b ∈ bs, b < 64 ∧ X.testBit (64*i+b) = true) :
    bs.length ≤ seg (bitsOf n X) (64*i) 64 := by
  have e : seg (bitsOf n X) (64*i) 64 = ((List.range 64).filter fun b => X.testBit (64*i+b)).length := by
    unfold seg
    have : ∀ l : List Nat, (∀ b ∈ l, b < 64) → (l.map fun j => (bitsOf n X).getD (64*i+j) 0).sum = (l.filter fun b => X.testBit (64*i+b)).length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons b l ih =>
        intro hl
        have hb := hl b (by simp)
        have g : (bitsOf n X).getD (64*i+b) 0 = (X.testBit (64*i+b)).toNat := by
          simp [bitsOf, List.getD_eq_getElem?_getD, show 64*i+b < n by omega]
        rw [List.map_cons, List.sum_cons, ih fun x hx => hl x (by simp [hx]), g, List.filter_cons]
        cases X.testBit (64*i+b) <;> simp; omega
    exact this _ fun b hb => List.mem_range.mp hb
  rw [e]
  exact (List.subperm_of_subset nd fun b hb => List.mem_filter.mpr ⟨List.mem_range.mpr (h b hb).1, (h b hb).2⟩).length_le

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
