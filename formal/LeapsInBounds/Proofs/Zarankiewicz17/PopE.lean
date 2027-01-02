import LeapsInBounds.Proofs.Zarankiewicz17.Dense
import LeapsInBounds.Proofs.Zarankiewicz17.Leaf

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
Bit counts of all fields of width `2^e` at once, and tests of every count against a threshold.
-/
namespace Karp
open Z17Core.Rect (bits)

/-- `ones w n` in closed form. -/
noncomputable def rep (w n : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1) (Nat.sub (Nat.pow 2 w) 1)

theorem rep_eq {w : Nat} (hw : 0 < w) (n : Nat) : rep w n = ones w n := by
  have two : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by omega) hw
  have e : (2^w - 1) * ones w n = 2^(w*n) - 1 := by
    induction n with
    | zero => simp [ones]
    | succ n ih =>
      have p := Nat.pow_pos (n := w*n) (by omega : 0 < 2)
      have q : 2^(w*(n+1)) = 2^w * 2^(w*n) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      have l : 2^w ≤ 2^w * 2^(w*n) := Nat.le_mul_of_pos_right _ p
      rw [ones, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ih, Nat.mul_sub, Nat.mul_one, q]; omega
  show (2^(w*n) - 1) / (2^w - 1) = _
  rw [← e, Nat.mul_div_cancel_left _ (by omega)]

/-- Counts of the `m` fields of width `2^e`. -/
noncomputable def pcnt (X : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => X)
    (fun e ih m => rnd (Nat.pow 2 e) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.pow 2 e)) 1) (rep (Nat.mul 2 (Nat.pow 2 e)) m)) (ih (Nat.mul 2 m)))

theorem seg_eq {n X w i : Nat} (hi : w*i + w ≤ n) :
    seg (bitsOf n X) (w*i) w = ((List.range w).filter fun b => X.testBit (w*i+b)).length := by
  unfold seg
  have : ∀ l : List Nat, (∀ b ∈ l, b < w) → (l.map fun j => (bitsOf n X).getD (w*i+j) 0).sum = (l.filter fun b => X.testBit (w*i+b)).length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      intro hl
      have hb := hl b (by simp)
      have g : (bitsOf n X).getD (w*i+b) 0 = (X.testBit (w*i+b)).toNat := by
        simp [bitsOf, List.getD_eq_getElem?_getD, show w*i+b < n by omega]
      rw [List.map_cons, List.sum_cons, ih fun x hx => hl x (by simp [hx]), g, List.filter_cons]
      cases X.testBit (w*i+b) <;> simp; omega
  exact this _ fun b hb => List.mem_range.mp hb

theorem pcnt_eq {X : Nat} : ∀ e m, X < 2^(2^e*m) → ∃ cs : List Nat, cs.length = m ∧ pcnt X e m = pack (2^e) cs ∧
    ∀ i < m, cs.getD i 0 = ((List.range (2^e)).filter fun b => X.testBit (2^e*i+b)).length := by
  have main : ∀ e m, X < 2^(2^e*m) → ∃ cs : List Nat, cs.length = m ∧ pcnt X e m = pack (2^e) cs ∧
      (∀ x ∈ cs, x ≤ 2^e) ∧ ∀ i < m, cs.getD i 0 = seg (bitsOf (2^e*m) X) (2^e*i) (2^e) := by
    intro e
    induction e with
    | zero =>
      intro m h
      refine ⟨bitsOf m X, by simp [bitsOf], ?_, ?_, ?_⟩
      · show X = _; rw [Nat.pow_zero, pack_bits _ _ (by simpa using h)]
      · intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; cases X.testBit j <;> simp
      · intro i hi; simp [seg]
    | succ e ih =>
      intro m h
      have E : 2^(e+1) = 2*2^e := by rw [Nat.pow_succ, Nat.mul_comm]
      have E2 : 2^(e+1)*m = 2^e*(2*m) := by rw [E, Nat.mul_right_comm, Nat.mul_comm (2*m)]
      obtain ⟨cs, c1, c2, c3, c4⟩ := ih (2*m) (by rw [← E2]; exact h)
      obtain ⟨p1, p2, p3⟩ := pairs_spec m cs (2^e) c1 c3
      refine ⟨pairs cs, p1, ?_, by rw [E]; exact p2, ?_⟩
      · show rnd (2^e) ((2^(2^e)-1) * rep (2*2^e) m) (pcnt X e (2*m)) = _
        rw [rep_eq (by have := Nat.pow_pos (n := e) (by omega : 0 < 2); omega), c2, E]
        exact rnd_pack m cs c1 fun x hx => Nat.lt_of_le_of_lt (c3 x hx) Nat.lt_two_pow_self
      · intro i hi
        rw [p3 i hi, c4 _ (by omega), c4 _ (by omega), E2, E, show 2*2^e = 2^e + 2^e by omega, seg_add]
        congr 2
        · rw [Nat.add_mul, Nat.mul_left_comm]; omega
        · rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]; omega
  intro e m h
  obtain ⟨cs, c1, c2, _, c4⟩ := main e m h
  refine ⟨cs, c1, c2, fun i hi => ?_⟩
  rw [c4 i hi]; apply seg_eq
  have := Nat.mul_le_mul_left (2^e) (show i+1 ≤ m from hi)
  rw [Nat.mul_add, Nat.mul_one] at this; exact this

theorem count_ge {p : Nat → Bool} {n : Nat} (bs : List Nat) (nd : bs.Nodup) (h : ∀ b ∈ bs, b < n ∧ p b = true) :
    bs.length ≤ ((List.range n).filter p).length :=
  (List.subperm_of_subset nd fun b hb => List.mem_filter.mpr ⟨List.mem_range.mpr (h b hb).1, (h b hb).2⟩).length_le

theorem count_le (p : Nat → Bool) (n : Nat) : ((List.range n).filter p).length ≤ n := by
  have := List.length_filter_le p (List.range n); simpa using this

/-- Flag the fields of `C` that are at least `t`. -/
noncomputable def over (w m C t : Nat) : Nat :=
  Nat.land (Nat.add C (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub w 1)) t) (rep w m))) (Nat.mul (rep w m) (Nat.pow 2 (Nat.sub w 1)))

theorem over_bit {w m t : Nat} (hw : 1 < w) {cs : List Nat} (len : cs.length = m) (small : ∀ i < m, cs.getD i 0 < 2^(w-1)) (b : Nat) :
    (over w m (pack w cs) t).testBit b = true ↔ ∃ i < m, b = w*i+(w-1) ∧ (t ≤ cs.getD i 0) := by
  have pos : 0 < w := by omega
  have half : 2^w = 2^(w-1) + 2^(w-1) := by
    rw [← Nat.two_mul, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h1 : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by omega) (by omega)
  have add : ∀ (l : List Nat) (v : Nat), pack w l + v * ones w l.length = pack w (l.map (· + v)) := by
    intro l v
    induction l with
    | nil => simp [pack, ones]
    | cons x l ih => simp only [pack, List.length_cons, ones, List.map_cons, ← ih, Nat.mul_add, Nat.mul_one]; rw [Nat.mul_left_comm v]; omega
  have E : over w m (pack w cs) t = pack w (cs.map (· + (2^(w-1) - t))) &&& (ones w m * 2^(w-1)) := by
    rw [← add, len]; show Nat.land _ _ = _; rw [rep_eq pos]; rfl
  have get : ∀ i (h : i < m), cs[i]'(by omega) = cs.getD i 0 := by
    intro i h; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have all : ∀ x ∈ cs.map (· + (2^(w-1) - t)), x < 2^w := by
    intro x hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have := small j (by omega); rw [← get j (by omega)] at this
    show cs[j] + _ < _; omega
  have mask : ∀ c, (ones w m * 2^(w-1)).testBit c = true ↔ ∃ i < m, c = w*i+(w-1) := by
    intro c
    have r := rep_bit (w := w) (M := 2^(w-1)) (Nat.pow_lt_pow_right (by omega) (by omega)) pos m c
    have r : (ones w m * 2^(w-1)).testBit c = (decide (c/w < m) && (2^(w-1)).testBit (c%w)) := by rw [Nat.mul_comm]; exact r
    rw [r, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow]
    constructor
    · rintro ⟨a, b⟩; exact ⟨c/w, a, by have := Nat.div_add_mod c w; simp at b; omega⟩
    · rintro ⟨i, hi, rfl⟩
      rw [Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp [hi]
  have fl : ∀ i < m, (pack w (cs.map (· + (2^(w-1) - t)))).testBit (w*i+(w-1)) = decide (t ≤ cs.getD i 0) := by
    intro i hi
    have f := fld_pack all i (by simpa using (by omega : i < cs.length))
    have b := fld_bit w (pack w (cs.map (· + (2^(w-1) - t)))) i (w-1)
    rw [f] at b
    simp only [List.getElem_map, get i hi] at b
    rw [show decide (w-1 < w) = true by simp; omega, Bool.true_and] at b
    rw [← b]
    have s := small i hi
    by_cases le : t ≤ cs.getD i 0
    · by_cases big : t ≤ 2^(w-1)
      · rw [show cs.getD i 0 + (2^(w-1) - t) = 2^(w-1) + (cs.getD i 0 - t) by omega, Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow (by omega)]; simpa using le
      · omega
    · have lt : cs.getD i 0 + (2^(w-1) - t) < 2^(w-1) := by omega
      rw [Nat.testBit_lt_two_pow lt]; simpa using le
  rw [E, Nat.testBit_and, Bool.and_eq_true, mask]
  constructor
  · rintro ⟨a, i, hi, rfl⟩; rw [fl i hi] at a; exact ⟨i, hi, rfl, by simpa using a⟩
  · rintro ⟨i, hi, rfl, le⟩; exact ⟨by rw [fl i hi]; simpa using le, i, hi, rfl⟩

/-- Flag the fields of `W` with at least `t` elements in the set `J`. -/
noncomputable def meets (e m t W J : Nat) : Nat :=
  over (Nat.pow 2 e) m (pcnt (Nat.land W (Nat.mul J (rep (Nat.pow 2 e) m))) e m) t

theorem lt_half {e : Nat} (he : 2 ≤ e) : 2^e < 2^(2^e-1) := by
  have a : 2^2 ≤ 2^e := Nat.pow_le_pow_right (by omega) he
  have b : e < 2^e - 1 := by
    have : ∀ e, 2 ≤ e → e + 2 ≤ 2^e := by
      intro e he
      induction e with
      | zero => omega
      | succ e ih =>
        rw [Nat.pow_succ]
        by_cases h : e = 1
        · subst h; decide
        · have := ih (by omega); omega
    have := this e he; omega
  exact Nat.pow_lt_pow_right (by omega) b

theorem meets_bit {e m t W J : Nat} (he : 2 ≤ e) (hJ : J < 2^(2^e)) (b : Nat) :
    (meets e m t W J).testBit b = true ↔ ∃ i < m, b = 2^e*i+(2^e-1) ∧
      t ≤ ((List.range (2^e)).filter fun r => W.testBit (2^e*i+r) && J.testBit r).length := by
  have pos : 0 < 2^e := Nat.pow_pos (by omega)
  have w1 : 2^2 ≤ 2^e := Nat.pow_le_pow_right (by omega) he
  let X := Nat.land W (Nat.mul J (rep (Nat.pow 2 e) m))
  have Xb : ∀ b, X.testBit b = (W.testBit b && (decide (b/2^e < m) && J.testBit (b%2^e))) := by
    intro b; show (W &&& (J * rep (2^e) m)).testBit b = _
    rw [Nat.testBit_and, rep_eq pos]; congr 1
    exact rep_bit hJ pos m b
  have Xl : X < 2^(2^e*m) := by
    apply Nat.lt_pow_two_of_testBit; intro b hb
    rw [Xb]; have : ¬ b/2^e < m := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; omega
    simp [this]
  obtain ⟨cs, c1, c2, c3⟩ := pcnt_eq e m Xl
  have E : meets e m t W J = over (2^e) m (pack (2^e) cs) t := by rw [← c2]; rfl
  have cnt : ∀ i < m, cs.getD i 0 = ((List.range (2^e)).filter fun r => W.testBit (2^e*i+r) && J.testBit r).length := by
    intro i hi; rw [c3 i hi]; congr 1; apply List.filter_congr; intro r hr
    have hr := List.mem_range.mp hr
    rw [Xb, Nat.mul_add_div pos, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]; simp [hi]
  rw [E, over_bit (by omega) c1 (fun i hi => by rw [cnt i hi]; exact Nat.lt_of_le_of_lt (count_le _ _) (lt_half he))]
  constructor
  · rintro ⟨i, hi, h, l⟩; exact ⟨i, hi, h, by rw [← cnt i hi]; exact l⟩
  · rintro ⟨i, hi, h, l⟩; exact ⟨i, hi, h, by rw [cnt i hi]; exact l⟩

/-- A flagged field shares four elements with `J`. -/
theorem meets_four {e m W J : Nat} (he : 2 ≤ e) (hJ : J < 2^(2^e)) (h : meets e m 4 W J ≠ 0) :
    ∃ i < m, Four (fld (2^e) W i) J := by
  obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h
  obtain ⟨i, hi, _, l⟩ := (meets_bit he hJ b).mp hb
  refine ⟨i, hi, ?_⟩
  have so : ((List.range (2^e)).filter fun r => W.testBit (2^e*i+r) && J.testBit r).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  generalize hl : ((List.range (2^e)).filter fun r => W.testBit (2^e*i+r) && J.testBit r) = L at l so
  have mem : ∀ r ∈ L, (fld (2^e) W i).testBit r = true ∧ J.testBit r = true := by
    intro r hr; rw [← hl] at hr
    obtain ⟨a, b⟩ := List.mem_filter.mp hr
    rw [Bool.and_eq_true] at b
    rw [fld_bit]; exact ⟨by rw [b.1]; simpa using List.mem_range.mp a, b.2⟩
  match L, l, so, mem with
  | r4::r3::r2::r1::_, _, so, mem =>
    simp only [List.pairwise_cons, List.mem_cons] at so
    have a := mem r1 (by simp); have b := mem r2 (by simp); have c := mem r3 (by simp); have d := mem r4 (by simp)
    exact ⟨r1, r2, r3, r4, so.2.2.1 _ (Or.inl rfl), so.2.1 _ (Or.inl rfl), so.1 _ (Or.inl rfl), ⟨a.1, b.1, c.1, d.1⟩, a.2, b.2, c.2, d.2⟩

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
