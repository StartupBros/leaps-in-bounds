
namespace LeapsInBounds.Proofs.Zarankiewicz18
/-!
Packed candidate lists. Field `i+1` of a packed number describes candidate `i`.
Field 0 stays free for a salt, because the kernel hashes only the low 64 bits.
Everything uses `Nat` operations with built-in kernel arithmetic.
-/
namespace Karp

/-- Evaluate a number before substituting it. -/
noncomputable def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun p _ => f (Nat.succ p)) x
@[simp] theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

noncomputable def isZero {α : Type} (x : Nat) (a b : α) : α :=
  Nat.rec (motive := fun _ => α) a (fun _ _ => b) x
@[simp] theorem isZero_eq {α : Type} (x : Nat) (a b : α) : isZero x a b = if x = 0 then a else b := by
  cases x <;> rfl

def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + 2^B * pack B xs

noncomputable def fld (B P i : Nat) : Nat := Nat.mod (Nat.shiftRight P (Nat.mul B i)) (Nat.pow 2 B)

theorem split_bit {B u v j : Nat} (hu : u < 2^B) :
    (u + 2^B * v).testBit j = if j < B then u.testBit j else v.testBit (j - B) := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add v hu j

theorem split_land {B u v w z : Nat} (hu : u < 2^B) (hw : w < 2^B) :
    (u + 2^B * v) &&& (w + 2^B * z) = (u &&& w) + 2^B * (v &&& z) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, split_bit hu, split_bit hw, split_bit (Nat.lt_of_le_of_lt Nat.and_le_left hu)]
  split <;> simp [Nat.testBit_and]

theorem fld_pack {B : Nat} {l : List Nat} (h : ∀ x ∈ l, x < 2^B) (i : Nat) (hi : i < l.length) :
    fld B (pack B l) i = l[i] := by
  show (pack B l >>> (B*i)) % 2^B = _
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hx := h x (by simp)
    cases i with
    | zero => simp [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ i =>
      have e : (x + 2^B * pack B l) >>> (B*(i+1)) = pack B l >>> (B*i) := by
        rw [Nat.mul_succ, Nat.add_comm (B*i), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ B,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hx, Nat.zero_add]
      rw [pack, e, ih (fun y hy => h y (by simp [hy])) i (by simpa using hi)]; rfl

theorem pack_lt {B : Nat} (l : List Nat) (h : ∀ x ∈ l, x < 2^B) : pack B l < 2^(B * l.length) := by
  induction l with
  | nil => simp [pack]
  | cons y l ih =>
    have a := ih fun z hz => h z (by simp [hz])
    have b := h y (by simp)
    have := Nat.mul_le_mul_left (2^B) a
    rw [Nat.succ_eq_add_one, Nat.mul_succ] at this
    rw [pack, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(B * l.length))]; omega

theorem fld_high {B : Nat} {l : List Nat} (h : ∀ x ∈ l, x < 2^B) {i : Nat} (hi : l.length ≤ i) : fld B (pack B l) i = 0 := by
  show (pack B l >>> (B*i)) % 2^B = 0
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (pack_lt l h)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hi))), Nat.zero_mod]

/-- Fields shifted by one place. -/
theorem fld_shift (B P i : Nat) : fld B (2^B * P) (i+1) = fld B P i := by
  show ((2^B*P) >>> (B*(i+1))) % 2^B = (P >>> (B*i)) % 2^B
  rw [Nat.mul_succ, Nat.add_comm (B*i), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (2^B*P) B,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]

/-- Guard bits of the candidates whose field is disjoint from `T`. -/
noncomputable def sel (P R H T : Nat) : Nat :=
  Nat.land (Nat.sub H (Nat.land P (Nat.mul T R))) H

def ones (B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2^B * ones B n

theorem sel_bit {q : Nat} {T : Nat} (hT : T < 2^q) :
    ∀ (l : List Nat), (∀ x ∈ l, x < 2^q) → ∀ i (hi : i < l.length), l[i] &&& T = 0 →
    (sel (pack (q+1) l) (ones (q+1) l.length) (ones (q+1) l.length * 2^q) T).testBit ((q+1)*i + q) = true := by
  have p : (2:Nat)^(q+1) = 2^q + 2^q := by rw [Nat.pow_succ]; omega
  have up : ∀ {x}, x < 2^q → x < 2^(q+1) := by intro x h; omega
  have below : ∀ l : List Nat, (∀ x ∈ l, x < 2^q) →
      pack (q+1) l &&& (T * ones (q+1) l.length) ≤ ones (q+1) l.length * 2^q := by
    intro l h
    induction l with
    | nil => simp [pack]
    | cons x l ih =>
      have a := ih (fun y hy => h y (by simp [hy]))
      have hx := h x (by simp)
      have e : T * ones (q+1) (l.length+1) = T + 2^(q+1) * (T * ones (q+1) l.length) := by
        rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
      have g : ones (q+1) (l.length+1) * 2^q = 2^q + 2^(q+1) * (ones (q+1) l.length * 2^q) := by
        rw [ones, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      simp only [List.length_cons]
      rw [e, pack, split_land (up hx) (up hT), g]
      have : x &&& T ≤ x := Nat.and_le_left
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ a)
  intro l h
  induction l with
  | nil => intro i hi; simp at hi
  | cons x l ih =>
    intro i hi z
    have a := below l (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    have e : T * ones (q+1) (l.length+1) = T + 2^(q+1) * (T * ones (q+1) l.length) := by
      rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    have g : ones (q+1) (l.length+1) * 2^q = 2^q + 2^(q+1) * (ones (q+1) l.length * 2^q) := by
      rw [ones, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have xt : x &&& T ≤ x := Nat.and_le_left
    show ((ones (q+1) (l.length+1) * 2^q - (pack (q+1) (x::l) &&& (T * ones (q+1) (l.length+1)))) &&&
      (ones (q+1) (l.length+1) * 2^q)).testBit _ = true
    have s : ∀ u v w z K : Nat, u ≤ w → v ≤ z → (w + K*z) - (u + K*v) = (w-u) + K*(z-v) := by
      intro u v w z K h1 h2
      have := Nat.mul_le_mul_left K h2
      rw [Nat.mul_sub]; omega
    rw [e, pack, split_land (up hx) (up hT), g, s _ _ _ _ _ (by omega) a,
      split_land (by omega) (by omega), split_bit (Nat.lt_of_le_of_lt Nat.and_le_right (by omega))]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at z
      simp [z, Nat.testBit_two_pow_self]
    | succ i =>
      simp only [List.getElem_cons_succ] at z
      have n : ¬ ((q+1)*(i+1)+q < q+1) := by rw [Nat.mul_succ]; omega
      have m : (q+1)*(i+1)+q - (q+1) = (q+1)*i+q := by rw [Nat.mul_succ]; omega
      rw [ite_eq_right n, m]
      exact ih (fun y hy => h y (by simp [hy])) i (by simpa using hi) z

theorem sel_shift (B P R H T : Nat) : sel (2^B*P) (2^B*R) (2^B*H) T = 2^B * sel P R H T := by
  show (2^B*H - (2^B*P &&& (T*(2^B*R)))) &&& (2^B*H) = 2^B * ((H - (P &&& (T*R))) &&& H)
  have l : ∀ a b : Nat, 2^B*a &&& 2^B*b = 2^B*(a &&& b) := by
    intro a b
    have := @split_land B 0 a 0 b (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    simpa using this
  rw [Nat.mul_left_comm, l, ← Nat.mul_sub, l]

/-! ### visiting set bits

`Nat.log2` has no built-in kernel arithmetic. A bit is found through a lookup table for
discrete logarithms. Most uses are sound for every answer of the finder `fd`. -/

/-- Entry `x mod p` of a table with entries of `e` bits. -/
noncomputable def look (e p T x : Nat) : Nat :=
  force (Nat.mod x p) fun v => Nat.mod (Nat.shiftRight T (Nat.mul e v)) (Nat.pow 2 e)

/-- Visit the set bits from below. Bits below `B` are ignored and carry the salt. -/
noncomputable def loop (B : Nat) (fd : Nat → Nat) (go : Nat → Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih S => cond (Nat.blt S (Nat.pow 2 B)) true
      (force (fd (Nat.xor S (Nat.sub S (Nat.pow 2 B)))) fun b =>
        cond (go b (Nat.div b B)) (force (Nat.xor S (Nat.pow 2 b)) ih) false))

theorem small_bit {S B b : Nat} (h : Nat.blt S (Nat.pow 2 B) = true) (hb : S.testBit b = true) : b / B = 0 := by
  have h : S < 2^B := Nat.le_of_ble_eq_true h
  have := Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hb) h
  exact Nat.div_eq_of_lt ((Nat.pow_lt_pow_iff_right (by omega)).mp this)

theorem loop_sound {B : Nat} {fd : Nat → Nat} {go : Nat → Nat → Bool} : ∀ {f S : Nat}, loop B fd go f S = true →
    ∀ b, S.testBit b = true → 1 ≤ b / B → go b (b / B) = true := by
  intro f
  induction f with
  | zero => intro S h; simp [loop] at h
  | succ f ih =>
    intro S h b hb one
    change cond (Nat.blt S (Nat.pow 2 B)) true
      (force (fd (Nat.xor S (Nat.sub S (Nat.pow 2 B)))) fun b =>
        cond (go b (Nat.div b B)) (force (Nat.xor S (Nat.pow 2 b)) (loop B fd go f)) false) = true at h
    cases q : Nat.blt S (Nat.pow 2 B) with
    | true => have := small_bit q hb; omega
    | false =>
      rw [q, Bool.cond_false] at h
      simp only [force_eq] at h
      generalize fd (Nat.xor S (Nat.sub S (Nat.pow 2 B))) = c at h
      cases g : go c (Nat.div c B) with
      | false => rw [g] at h; simp at h
      | true =>
        rw [g, Bool.cond_true] at h
        by_cases e : b = c
        · rw [e]; exact g
        · apply ih h b _ one
          show (S ^^^ 2^c).testBit b = true
          rw [Nat.testBit_xor, hb, Nat.testBit_two_pow_of_ne (Ne.symm e)]; rfl

/-- The lowest set bit: `n &&& (n-1)` clears it and `n ^^^ (n-1)` names it. -/
theorem low_bit : ∀ n : Nat, n ≠ 0 → ∃ b, n.testBit b = true ∧ n ^^^ (n-1) = 2^(b+1) - 1 ∧
    ∀ j, (n &&& (n-1)).testBit j = true → b < j ∧ n.testBit j = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
      obtain ⟨b, b1, b2, b3⟩ := ih m (by omega) (by omega)
      have d : (2*m-1)/2 = m-1 := by omega
      have d' : 2*m/2 = m := by omega
      refine ⟨b+1, by rw [Nat.testBit_succ, d']; exact b1, ?_, ?_⟩
      · have q : (2*m ^^^ (2*m-1)) / 2 = m ^^^ (m-1) := by rw [Nat.xor_div_two, d, d']
        have r : (2*m ^^^ (2*m-1)) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
        have p := Nat.pow_pos (n := b+1) (by omega : 0 < 2)
        rw [b2] at q; rw [Nat.pow_succ 2 (b+1)]; omega
      · intro j hj
        cases j with
        | zero => rw [Nat.testBit_and, Nat.testBit_zero] at hj; simp at hj
        | succ j =>
          rw [Nat.testBit_succ, Nat.and_div_two, d, d'] at hj
          have := b3 j hj
          exact ⟨by omega, by rw [Nat.testBit_succ, d']; exact this.2⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
      refine ⟨0, by rw [Nat.testBit_zero]; simp, ?_, ?_⟩
      · have q : ((2*m+1) ^^^ (2*m+1-1)) / 2 = 0 := by
          rw [Nat.xor_div_two, show (2*m+1)/2 = m by omega, show (2*m+1-1)/2 = m by omega, Nat.xor_self]
        have r : ((2*m+1) ^^^ (2*m+1-1)) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
        show (2*m+1) ^^^ (2*m+1-1) = 1; omega
      · intro j hj
        rw [Nat.testBit_and, Bool.and_eq_true] at hj
        refine ⟨?_, hj.1⟩
        cases j with
        | zero => have := hj.2; rw [Nat.testBit_zero] at this; simp at this
        | succ j => omega

end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
