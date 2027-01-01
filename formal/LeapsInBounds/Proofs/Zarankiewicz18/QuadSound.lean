import LeapsInBounds.Proofs.Zarankiewicz18.Quad

namespace LeapsInBounds.Proofs.Zarankiewicz18
namespace Z18Eq196.Quad
open Rect

theorem table_bit (p : Nat → Bool) (n i : Nat) :
    (table p n).testBit i = true ↔ i < n ∧ p i = true := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    rw [table]
    cases h : p n
    · rw [ih]; by_cases e : i = n <;> simp_all; omega
    · change ((2^n ||| table p n) : Nat).testBit i = true ↔ _
      rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,decide_eq_true_eq]
      by_cases e : n = i <;> simp_all; omega

theorem sig_spec (w x q j : Nat) :
    (sigAux w x j).testBit q = true ↔ q < 2^w ∧ 4 ≤ bits w q ∧
      ∀ b < j, q.testBit b = true → x.testBit b = true := by
  induction j with
  | zero => simp [sigAux,table_bit,Nat.ble_eq]
  | succ j ih =>
    rw [sigAux]
    cases h : x.testBit j
    · change (sigAux w x j &&& table _ _).testBit q = true ↔ _
      rw [Nat.testBit_and,Bool.and_eq_true,ih,table_bit]
      simp only [Bool.not_eq_true']
      constructor
      · rintro ⟨⟨lt,d,H⟩,_,e⟩
        refine ⟨lt,d,fun b hb t => H b ?_ t⟩
        have : b ≠ j := by rintro rfl; simp_all
        omega
      · rintro ⟨lt,d,H⟩
        refine ⟨⟨lt,d,fun b hb => H b (by omega)⟩,lt,?_⟩
        cases hq : q.testBit j
        · rfl
        · exact absurd (H j (by omega) hq) (by simp [h])
    · rw [ih]
      refine ⟨fun ⟨l,d,H⟩ => ⟨l,d,?_⟩,fun ⟨l,d,H⟩ => ⟨l,d,fun b hb => H b (by omega)⟩⟩
      intro b hb e
      by_cases g : b = j
      · exact g.symm ▸ h
      exact H b (by omega) e

theorem bits_mono (w a b : Nat)
    (h : ∀ j < w, a.testBit j = true → b.testBit j = true) :
    bits w a ≤ bits w b := by
  induction w generalizing a b with
  | zero => simp [bits]
  | succ w ih =>
    rw [bits,bits]
    apply Nat.add_le_add
    · have t := h 0 (by omega)
      simp only [Nat.testBit_zero,decide_eq_true_eq] at t
      omega
    · exact ih _ _ (fun j hj => by simpa only [Nat.testBit_succ] using h (j+1) (by omega))

theorem noTriple (w x y z : Nat) (h : bits w (x &&& y &&& z) ≤ 3) :
    ∀ q, (encodeRow w x).sig.testBit q = true →
      (encodeRow w y).sig.testBit q = true → (encodeRow w z).sig.testBit q = true → False := by
  intro q hx hy hz
  have a := (sig_spec w x q w).mp hx
  have b := (sig_spec w y q w).mp hy
  have c := (sig_spec w z q w).mp hz
  have le := bits_mono w q (x &&& y &&& z) fun j hj t => by
    simp [Nat.testBit_and,a.2.2 j hj t,b.2.2 j hj t,c.2.2 j hj t]
  omega

theorem disj {a b : Nat}
    (h : ∀ j, a.testBit j = true → b.testBit j = true → False) :
    Nat.beq (Nat.land a b) 0 = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  change (a &&& b).testBit i = _
  simp [Nat.testBit_and]
  exact fun t => Bool.eq_false_iff.mpr (h i t)

theorem mem_trim {r : Row} {l : List Row} {k d t : Nat}
    (h : r ∈ l) (hk : k ≤ r.key) (hd : d ≤ r.d)
    (ht : Nat.beq (Nat.land t r.sig) 0 = true) :
    r ∈ trim k d t l := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    rw [trim]
    rcases List.mem_cons.mp h with rfl|h
    · rw [show Nat.ble k r.key = true by simpa [Nat.ble_eq], show Nat.ble d r.d = true by simpa [Nat.ble_eq],ht]
      exact List.mem_cons_self
    · specialize ih h
      split <;> first | exact ih | split <;> first | exact ih | split <;> simp [ih]

theorem scan_pass {r : Row} {l : List Row} {m n t : Nat} {go : Row → Bool}
    (h : scan m n t go l = true) (hr : r ∈ l) (hw : n ≤ m*r.d)
    (ht : Nat.beq (Nat.land t r.bad) 0 = true) : go r = true := by
  induction l with
  | nil => simp at hr
  | cons x xs ih =>
    rw [scan] at h
    rcases List.mem_cons.mp hr with rfl|hr
    · rw [show Nat.ble n (Nat.mul m r.d) = true by exact (Nat.ble_eq ▸ hw),ht] at h
      cases e : go r <;> simp [e] at h ⊢
    · apply ih _ hr
      split at h <;> first | exact h | split at h <;> first | exact h | split at h <;> simp_all

theorem bits_le (w m : Nat) : bits w m ≤ w := by
  induction w generalizing m with
  | zero => simp [bits]
  | succ w ih => rw [bits]; have := ih (m/2); omega

theorem key_le_bits {w x y : Nat} (hy : y < 2^w) (h : key w x ≤ key w y) :
    bits w y ≤ bits w x := by
  by_contra! g
  unfold key at h
  have := bits_le w y
  have aux := Nat.mul_le_mul_right (2^w) (show w - bits w y + 1 ≤ w - bits w x by omega)
  rw [Nat.add_mul,Nat.one_mul] at aux
  omega

theorem weight_le (w d : Nat) (l : List Nat) (h : ∀ x ∈ l, bits w x ≤ d) :
    (l.map (bits w)).sum ≤ l.length*d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    specialize ih ht
    omega

theorem single_le (w d x : Nat) (l : List Nat) (h : ∀ y ∈ l, bits w y ≤ d) (hx : x ∈ l) :
    (l.map (bits w)).sum ≤ bits w x + (l.length - 1)*d := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hx
  have p := List.perm_middle (a := x) (l₁ := u) (l₂ := v)
  rw [permSum (p.map _),p.length_eq]
  simp only [List.length_cons,Nat.add_sub_cancel,List.map_cons,List.sum_cons]
  exact Nat.add_le_add_left (weight_le _ _ _ fun y hy => h y (p.symm.subset (by simp [hy]))) _

def OK (w : Nat) (l : List Nat) (t a b : Nat) (p : List Row) : Prop :=
  (∀ x ∈ l, encodeRow w x ∈ p) ∧
  (∀ j, t.testBit j = true → cols j l = true) ∧
  (∀ x ∈ l, ∀ q, b.testBit q = true → (encodeRow w x).sig.testBit q = true → False) ∧
  (∀ x y, [x,y].Sublist l → ∀ q, a.testBit q = true →
    (encodeRow w x).sig.testBit q = true → (encodeRow w y).sig.testBit q = true → False)

theorem advance {w x : Nat} {xs : List Nat}
    {t a b low : Nat} {p : List Row} (ok : OK w (x::xs) t a b p)
    (safe : Safe w (x::xs)) (head : ∀ y ∈ xs, key w x ≤ key w y)
    (lo : ∀ y ∈ xs, low ≤ bits w y) :
    let r := encodeRow w x
    let two := b ||| (a &&& r.sig)
    Nat.beq (Nat.land t r.bad) 0 = true ∧
    OK w xs (t &&& r.tie) (a ||| r.sig) two (trim r.key low two p) := by
    obtain ⟨cover,aligned,free,one⟩ := ok
    let r := encodeRow w x
    have tie : Nat.beq (Nat.land t r.bad) 0 = true := by
      apply disj
      intro j tj bad
      have e := aligned j tj
      have f := (table_bit (fun i => !x.testBit i && x.testBit (i+1)) (w-1) j).mp bad
      cases hx : x.testBit j <;> cases hy : x.testBit (j+1) <;> simp [cols,hx,hy] at e f
    let two := b ||| (a &&& r.sig)
    have clean : ∀ y ∈ xs, ∀ q, two.testBit q = true → (encodeRow w y).sig.testBit q = true → False := by
      intro y hy q hq hh
      simp only [two,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hq
      rcases hq with hb|⟨ha,hx⟩
      · exact free y (by simp [hy]) q hb hh
      · exact one x y (List.Sublist.cons_cons x (List.singleton_sublist.mpr hy)) q ha hx hh
    have next : OK w xs (t &&& r.tie) (a ||| r.sig) two (trim r.key low two p) := by
      refine ⟨?_,?_,clean,?_⟩
      · intro y hy
        apply mem_trim (cover y (by simp [hy])) (head y hy) (lo y hy) (disj (clean y hy))
      · intro j hj
        rw [Nat.testBit_and,Bool.and_eq_true] at hj
        have e := aligned j hj.1
        have f := (table_bit (fun i => x.testBit i == x.testBit (i+1)) (w-1) j).mp hj.2
        simpa only [cols,f.2,ite_true] using e
      · intro y z sub q hq hy hz
        rw [Nat.testBit_or,Bool.or_eq_true] at hq
        rcases hq with ha|hx
        · exact one y z (sub.cons x) q ha hy hz
        · exact noTriple w x y z (safe x y z (sub.cons_cons x)) q hx hy hz
    exact ⟨tie,next⟩
set_option maxHeartbeats 1200000 in
theorem search_sound {w : Nat} {l : List Nat}
    (dom : ∀ m ∈ l, m < 2^w) (safe : Safe w l)
    (sorted : l.Pairwise (fun x y => key w x ≤ key w y))
    {n t a b : Nat} {p : List Row} (ok : OK w l t a b p)
    (h : search l.length n t a b p = true) :
    (l.map (bits w)).sum < n := by
  induction l generalizing n t a b p with
  | nil =>
    simp only [List.length_nil,search,Nat.ble_eq] at h
    exact h
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have hd : ∀ y ∈ xs, y < 2^w := fun y hy => dom y (List.mem_cons_of_mem _ hy)
    have ub : ∀ y ∈ xs, bits w y ≤ bits w x := fun y hy => key_le_bits (hd y hy) (head y hy)
    by_contra! need
    have enough := need.trans (weight_le w (bits w x) _ (List.forall_mem_cons.mpr ⟨le_rfl,ub⟩))
    let r := encodeRow w x
    let rest := n - r.d
    let low := rest - (xs.length - 1)*r.d
    have lo : ∀ y ∈ xs, low ≤ bits w y := by
      intro y hy
      change n - bits w x - (xs.length - 1)*bits w x ≤ bits w y
      simp only [List.map_cons,List.sum_cons] at need
      have := single_le w _ y xs ub hy
      omega
    obtain ⟨tie,next⟩ := advance ok safe head lo
    have cover := ok.1
    rw [List.length_cons,search] at h
    have recPass := scan_pass h (cover x List.mem_cons_self) enough tie
    have s : Safe w xs := fun i j k sub => safe i j k (sub.cons x)
    have lt := ih hd s tail (n := rest) next recPass
    change (xs.map (bits w)).sum < n - bits w x at lt
    simp only [List.map_cons,List.sum_cons] at need
    omega

theorem run_sound {w n target : Nat} (h : run w n target = true)
    {l : List Nat} (form : Form w l) (len : l.length = n) :
    (l.map (bits w)).sum < target := by
  subst n
  refine search_sound form.domain form.safe form.sorted ?_ h
  refine ⟨fun x hx => List.mem_map_of_mem (List.mem_range.mpr (form.domain x hx)),?_,?_,?_⟩
  · intro j hj
    have := ((table_bit _ _ _).mp hj).1
    exact form.aligned j (by omega)
  · simp
  · simp

end Z18Eq196.Quad
end LeapsInBounds.Proofs.Zarankiewicz18
