import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.RamseyTwin.BitmaskCore



/-!
# PaleyMathonCore — Pure-Kernel Algebraic Reductions for Paley & Shearer–Mathon Graphs

Zero external dependencies (no Mathlib, no Batteries), zero `sorry`, zero `native_decide`,
standard Lean core axioms only (`#print axioms`: `[propext, Classical.choice, Quot.sound]`).

Proves two general theorems for any prime `p ≡ 1 (mod 4)` specified by an `O(p)`-checkable
`PaleyField p` witness:
  1. `paley_ramsey_of_cn01`: `Paley(p)` is symmetric, irreflexive, self-complementary, and
     edge-transitive; if the common neighborhood `CN(0, 1)` of `0` and `1` has no red `K_k`,
     then `Paley(p)` has no red `K_{k + 2}` and no blue `K_{k + 2}`.
  2. `mathon_ramsey_of_paley` & `mathonComp_ramsey_of_paley`: Shearer–Mathon doubling
     `mathon(p)` (and its complement `mathonComp(p)`) on `2 * p + 2` vertices is symmetric,
     irreflexive, and if `Paley(p)` has no red `K_k` (`k ≥ 2`), then both `mathon(p)`
     and `mathonComp(p)` have no red `K_{k + 1}` and no blue `K_{k + 1}`.
-/

namespace LeapsInBounds.Proofs.RamseyTwin


structure PaleyField (p : Nat) where
  hp : p > 2
  qr : Fin p → Bool
  inv : Fin p → Fin p
  sqrt : Fin p → Fin p
  nr : Fin p
  hqr0 : qr ⟨0, by omega⟩ = false
  hinv : ∀ a : Fin p, a.val ≠ 0 → (a.val * (inv a).val) % p = 1
  hsqrt : ∀ a : Fin p, qr a = true → a.val ≠ 0 ∧ ((sqrt a).val * (sqrt a).val) % p = a.val
  hsq_qr : ∀ s : Fin p, s.val ≠ 0 → qr ⟨(s.val * s.val) % p, Nat.mod_lt _ (by omega)⟩ = true
  hneg_qr : qr ⟨p - 1, by omega⟩ = true
  hnr_ne0 : nr.val ≠ 0
  hnr_not_qr : qr nr = false
  hnr_flip : ∀ x : Fin p, x.val ≠ 0 → qr x = false →
    qr ⟨(nr.val * x.val) % p, Nat.mod_lt _ (by omega)⟩ = true

namespace PaleyField

variable {p : Nat} (F : PaleyField p)
include F
set_option linter.unusedSectionVars false

private theorem hp_pos : 0 < p := by have := F.hp; omega

def mkF (x : Nat) : Fin p := ⟨x % p, Nat.mod_lt x F.hp_pos⟩

/-! ### Reusable `Nat` Modular Arithmetic Lemmas -/

private theorem mod_eq_sub {x : Nat} (hge : p ≤ x) (hlt : x < 2 * p) : x % p = x - p := by
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_cancel {a b c : Nat} (ha : a < p) (hb : b < p)
    (h : (a + c) % p = (b + c) % p) : a = b := by
  let k := c % p
  have hk : k < p := Nat.mod_lt c F.hp_pos
  have h1 : (a + k) % p = (b + k) % p := by
    have hL : (a + k) % p = (a + c) % p := by dsimp only [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hR : (b + k) % p = (b + c) % p := by dsimp only [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hL.trans (h.trans hR.symm)
  by_cases ha1 : a + k < p <;> by_cases hb1 : b + k < p
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h1; omega
  · rw [Nat.mod_eq_of_lt ha1, F.mod_eq_sub (by omega) (by omega)] at h1; omega
  · rw [F.mod_eq_sub (by omega) (by omega), Nat.mod_eq_of_lt hb1] at h1; omega
  · rw [F.mod_eq_sub (by omega) (by omega), F.mod_eq_sub (by omega) (by omega)] at h1; omega

private theorem mod_mul_eq {a b c d : Nat} (h1 : a % p = b % p) (h2 : c % p = d % p) :
    (a * c) % p = (b * d) % p := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

private theorem mod_add_eq {a b c d : Nat} (h1 : a % p = b % p) (h2 : c % p = d % p) :
    (a + c) % p = (b + d) % p := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem mul_mod_ne0 {a b : Nat} (ha : a % p ≠ 0) (hb : b % p ≠ 0) :
    (a * b) % p ≠ 0 := by
  intro h0
  let fa := F.mkF a; let fb := F.mkF b
  have ha1 : (a * (F.inv fa).val) % p = 1 := by
    rw [F.mod_mul_eq (b := fa.val) (d := (F.inv fa).val) (Nat.mod_eq_of_lt fa.isLt).symm rfl]
    exact F.hinv fa ha
  have hb1 : (b * (F.inv fb).val) % p = 1 := by
    rw [F.mod_mul_eq (b := fb.val) (d := (F.inv fb).val) (Nat.mod_eq_of_lt fb.isLt).symm rfl]
    exact F.hinv fb hb
  have h1 : ((a * b) * ((F.inv fa).val * (F.inv fb).val)) % p = 0 := by
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
  have h2 : ((a * b) * ((F.inv fa).val * (F.inv fb).val)) % p = 1 := by
    rw [show (a * b) * ((F.inv fa).val * (F.inv fb).val) =
          (a * (F.inv fa).val) * (b * (F.inv fb).val) by ac_rfl,
        Nat.mul_mod, ha1, hb1, Nat.one_mul, Nat.mod_eq_of_lt (by have := F.hp; omega)]
  omega

private theorem inv_cancel_left {a x : Nat} (ha : a % p ≠ 0) :
    ((F.inv (F.mkF a)).val * (a * x)) % p = x % p := by
  rw [← Nat.mul_assoc, Nat.mul_mod]
  have hia : ((F.inv (F.mkF a)).val * a) % p = 1 := by
    rw [Nat.mul_comm, F.mod_mul_eq (b := (F.mkF a).val) (d := (F.inv (F.mkF a)).val)
        (Nat.mod_eq_of_lt (F.mkF a).isLt).symm rfl]
    exact F.hinv (F.mkF a) ha
  rw [hia, Nat.one_mul, Nat.mod_mod]

private theorem inv_ne0 {a : Fin p} (ha : a.val ≠ 0) : (F.inv a).val ≠ 0 := by
  intro h0; have hi := F.hinv a ha; rw [h0, Nat.mul_zero, Nat.zero_mod] at hi; omega

private theorem inv_inv {a : Fin p} (ha : a.val ≠ 0) : F.inv (F.inv a) = a := by
  apply Fin.ext
  have hia := F.inv_ne0 ha
  have h1 : ((F.inv (F.inv a)).val * ((F.inv a).val * a.val)) % p = (F.inv (F.inv a)).val := by
    rw [Nat.mul_mod, Nat.mul_comm (F.inv a).val a.val, F.hinv a ha, Nat.mul_one,
        Nat.mod_mod, Nat.mod_eq_of_lt (F.inv _).isLt]
  have h2 : ((F.inv (F.inv a)).val * ((F.inv a).val * a.val)) % p = a.val := by
    rw [← Nat.mul_assoc, Nat.mul_mod, Nat.mul_comm _ (F.inv a).val, F.hinv (F.inv a) hia,
        Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]
  exact h1.symm.trans h2

/-! ### Quadratic Residue Algebra -/

theorem qr_ne0 {a : Fin p} (h : F.qr a = true) : a.val ≠ 0 := (F.hsqrt a h).1

theorem qr_mul_true {a b : Fin p} (ha : F.qr a = true) (hb : F.qr b = true) :
    F.qr (F.mkF (a.val * b.val)) = true := by
  have hsa := F.hsqrt a ha; have hsb := F.hsqrt b hb
  have hs1 : (F.sqrt a).val ≠ 0 := by intro h0; rw [h0] at hsa; simp at hsa; exact hsa.1 hsa.2.symm
  have hs2 : (F.sqrt b).val ≠ 0 := by intro h0; rw [h0] at hsb; simp at hsb; exact hsb.1 hsb.2.symm
  let u := F.mkF ((F.sqrt a).val * (F.sqrt b).val)
  have hu_ne0 : u.val ≠ 0 :=
    F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt (F.sqrt a).isLt]; exact hs1)
                  (by rw [Nat.mod_eq_of_lt (F.sqrt b).isLt]; exact hs2)
  have hsq' : (u.val * u.val) % p = (a.val * b.val) % p := by
    have h1 : (u.val * u.val) % p =
        (((F.sqrt a).val * (F.sqrt a).val) * ((F.sqrt b).val * (F.sqrt b).val)) % p := by
      dsimp only [u, mkF]
      rw [F.mod_mul_eq (b := (F.sqrt a).val * (F.sqrt b).val) (d := (F.sqrt a).val * (F.sqrt b).val)
          (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
      congr 1; ac_rfl
    rw [h1]
    exact F.mod_mul_eq (hsa.2.trans (Nat.mod_eq_of_lt a.isLt).symm)
                       (hsb.2.trans (Nat.mod_eq_of_lt b.isLt).symm)
  have hq := F.hsq_qr u hu_ne0
  have heq : (⟨(u.val * u.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩ : Fin p) =
      F.mkF (a.val * b.val) := Fin.ext hsq'
  rw [heq] at hq; exact hq

theorem qr_inv {a : Fin p} (ha : F.qr a = true) : F.qr (F.inv a) = true := by
  have hsa := F.hsqrt a ha
  have hs_ne0 : (F.sqrt a).val ≠ 0 := by intro h0; rw [h0] at hsa; simp at hsa; exact hsa.1 hsa.2.symm
  let s := F.sqrt a; let t := F.inv s
  have ht_ne0 : t.val ≠ 0 := F.inv_ne0 hs_ne0
  have htsq : (t.val * t.val) % p = (F.inv a).val := by
    have hmul1 : (a.val * (t.val * t.val)) % p = 1 := by
      have h1 : (a.val * (t.val * t.val)) % p = ((s.val * s.val) * (t.val * t.val)) % p :=
        F.mod_mul_eq ((Nat.mod_eq_of_lt a.isLt).trans hsa.2.symm) rfl
      rw [h1, show (s.val * s.val) * (t.val * t.val) = (s.val * t.val) * (s.val * t.val) by ac_rfl,
          Nat.mul_mod, F.hinv s hs_ne0, Nat.one_mul, Nat.mod_eq_of_lt (by have := F.hp; omega)]
    have hL : ((F.inv a).val * (a.val * (t.val * t.val))) % p = (t.val * t.val) % p := by
      have ha_mod : a.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt a.isLt]; exact hsa.1
      have hmk : F.mkF a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      simpa only [hmk] using F.inv_cancel_left (a := a.val) (x := t.val * t.val) ha_mod
    have hR : ((F.inv a).val * (a.val * (t.val * t.val))) % p = (F.inv a).val := by
      rw [Nat.mul_mod, hmul1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (F.inv a).isLt]
    exact hL.symm.trans hR
  have hq := F.hsq_qr t ht_ne0
  have heq : (⟨(t.val * t.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩ : Fin p) = F.inv a :=
    Fin.ext htsq
  rw [heq] at hq; exact hq

theorem qr_mul {a b : Fin p} (ha : F.qr a = true) :
    F.qr (F.mkF (a.val * b.val)) = F.qr b := by
  cases hb : F.qr b
  · cases hab : F.qr (F.mkF (a.val * b.val))
    · rfl
    · exfalso
      have hq := F.qr_mul_true (F.qr_inv ha) hab
      have heq : F.mkF ((F.inv a).val * (F.mkF (a.val * b.val)).val) = b := by
        apply Fin.ext
        have h1 : ((F.inv a).val * (F.mkF (a.val * b.val)).val) % p =
            ((F.inv a).val * (a.val * b.val)) % p := F.mod_mul_eq rfl (Nat.mod_mod _ _)
        have hmk : F.mkF a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
        have ha_mod : a.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt a.isLt]; exact F.qr_ne0 ha
        have h2 := F.inv_cancel_left (a := a.val) (x := b.val) ha_mod
        rw [hmk] at h2
        exact h1.trans (h2.trans (Nat.mod_eq_of_lt b.isLt))
      rw [heq, hb] at hq; cases hq
  · exact F.qr_mul_true ha hb

theorem qr_neg (x : Fin p) : F.qr (F.mkF (p - x.val)) = F.qr x := by
  have heq : F.mkF ((p - 1) * x.val) = F.mkF (p - x.val) := by
    apply Fin.ext; dsimp only [mkF]
    by_cases hx0 : x.val = 0
    · simp [hx0]
    · have hxlt := x.isLt; have hp := F.hp
      have h1 : (p - 1) * x.val = p * (x.val - 1) + (p - x.val) := by
        have hA : p * x.val = p * (x.val - 1) + p := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : p * x.val ≥ p := Nat.le_mul_of_pos_right p (by omega); omega
        have hB : (p - 1) * x.val + x.val = p * x.val := by
          rw [Nat.sub_mul, Nat.one_mul]
          have : p * x.val ≥ x.val := Nat.le_mul_of_pos_left x.val (by omega); omega
        omega
      rw [h1, Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [← heq]
  exact F.qr_mul (a := ⟨p - 1, by have := F.hp; omega⟩) F.hneg_qr

theorem qr_nr_mul {x : Fin p} (hx : x.val ≠ 0) :
    F.qr (F.mkF (F.nr.val * x.val)) = !F.qr x := by
  cases hqx : F.qr x
  · exact F.hnr_flip x hx hqx
  · cases hqn : F.qr (F.mkF (F.nr.val * x.val))
    · rfl
    · exfalso
      have hq := F.qr_mul_true (F.qr_inv hqx) hqn
      have heq : F.mkF ((F.inv x).val * (F.mkF (F.nr.val * x.val)).val) = F.nr := by
        apply Fin.ext
        have h1 : ((F.inv x).val * (F.mkF (F.nr.val * x.val)).val) % p =
            ((F.inv x).val * (x.val * F.nr.val)) % p := by
          rw [Nat.mul_comm x.val F.nr.val]; exact F.mod_mul_eq rfl (Nat.mod_mod _ _)
        have hmk : F.mkF x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
        have hx_mod : x.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt x.isLt]; exact hx
        have h2 := F.inv_cancel_left (a := x.val) (x := F.nr.val) hx_mod
        rw [hmk] at h2
        exact h1.trans (h2.trans (Nat.mod_eq_of_lt F.nr.isLt))
      rw [heq, F.hnr_not_qr] at hq; cases hq

theorem qr_nonqr_mul {a b : Fin p} (ha0 : a.val ≠ 0) (ha : F.qr a = false)
    (hb0 : b.val ≠ 0) (hb : F.qr b = false) :
    F.qr (F.mkF (a.val * b.val)) = true := by
  have h12 := F.qr_mul_true (F.hnr_flip a ha0 ha) (F.hnr_flip b hb0 hb)
  have hnr2 := F.hsq_qr F.nr F.hnr_ne0
  have hprod := F.qr_mul_true (F.qr_inv hnr2) h12
  have heq : F.mkF ((F.inv (F.mkF (F.nr.val * F.nr.val))).val *
      (F.mkF ((F.mkF (F.nr.val * a.val)).val * (F.mkF (F.nr.val * b.val)).val)).val) =
      F.mkF (a.val * b.val) := by
    apply Fin.ext
    have hnr2_ne0 : (F.nr.val * F.nr.val) % p ≠ 0 :=
      F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt F.nr.isLt]; exact F.hnr_ne0)
                    (by rw [Nat.mod_eq_of_lt F.nr.isLt]; exact F.hnr_ne0)
    have hmid : ((F.mkF (F.nr.val * a.val)).val * (F.mkF (F.nr.val * b.val)).val) % p =
        ((F.nr.val * F.nr.val) * (a.val * b.val)) % p := by
      have hA := F.mod_mul_eq (a := (F.mkF (F.nr.val * a.val)).val) (b := F.nr.val * a.val)
                              (c := (F.mkF (F.nr.val * b.val)).val) (d := F.nr.val * b.val)
                              (Nat.mod_mod _ _) (Nat.mod_mod _ _)
      rw [hA]; congr 1; ac_rfl
    have hstep1 : ((F.inv (F.mkF (F.nr.val * F.nr.val))).val *
        (F.mkF ((F.mkF (F.nr.val * a.val)).val * (F.mkF (F.nr.val * b.val)).val)).val) % p =
        ((F.inv (F.mkF (F.nr.val * F.nr.val))).val * ((F.nr.val * F.nr.val) * (a.val * b.val))) % p :=
      F.mod_mul_eq rfl ((Nat.mod_mod _ _).trans hmid)
    exact hstep1.trans (F.inv_cancel_left (a := F.nr.val * F.nr.val) (x := a.val * b.val) hnr2_ne0)
  have hprod' : F.qr (F.mkF ((F.inv (F.mkF (F.nr.val * F.nr.val))).val *
      (F.mkF ((F.mkF (F.nr.val * a.val)).val * (F.mkF (F.nr.val * b.val)).val)).val)) = true := hprod
  rw [heq] at hprod'; exact hprod'

private theorem inv_nonqr {y : Fin p} (hy0 : y.val ≠ 0) (hy : F.qr y = false) :
    F.qr (F.inv y) = false := by
  cases hq : F.qr (F.inv y)
  · rfl
  · exfalso
    have hq2 := F.qr_inv hq
    rw [F.inv_inv hy0, hy] at hq2; cases hq2

/-! ### Part 1: Paley(p) Graph, Symmetry, Self-Complementarity, and CN(0, 1) Reduction -/

def subMod (u v : Fin p) : Fin p := F.mkF (v.val + p - u.val)

theorem subMod_eq_zero_iff (u v : Fin p) : (F.subMod u v).val = 0 ↔ u = v := by
  have hu := u.isLt; have hv := v.isLt
  constructor
  · intro h0
    have hval : (v.val + p - u.val) % p = 0 := h0
    by_cases hle : u.val ≤ v.val
    · rw [show v.val + p - u.val = p + (v.val - u.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rintro rfl
    change (u.val + p - u.val) % p = 0
    rw [show u.val + p - u.val = p by omega, Nat.mod_self]

theorem subMod_swap (u v : Fin p) : F.subMod v u = F.mkF (p - (F.subMod u v).val) := by
  apply Fin.ext
  change (u.val + p - v.val) % p = (p - (v.val + p - u.val) % p) % p
  have hu := u.isLt; have hv := v.isLt
  by_cases hEq : u.val = v.val
  · rw [hEq, show v.val + p - v.val = p by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · by_cases hlt : u.val < v.val
    · have h1 : (v.val + p - u.val) % p = v.val - u.val := by
        rw [show v.val + p - u.val = p + (v.val - u.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (u.val + p - v.val) % p = p - (v.val - u.val) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
    · have h1 : (v.val + p - u.val) % p = v.val + p - u.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (u.val + p - v.val) % p = u.val - v.val := by
        rw [show u.val + p - v.val = p + (u.val - v.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, show p - (v.val + p - u.val) = u.val - v.val by omega,
          Nat.mod_eq_of_lt (by omega)]

def paleyAdj (u v : Fin p) : Bool := F.qr (F.subMod u v)

theorem paley_isSymmIrr : IsSymmIrr p F.paleyAdj := by
  constructor
  · intro u; unfold paleyAdj
    have h0 : F.subMod u u = ⟨0, F.hp_pos⟩ := Fin.ext ((F.subMod_eq_zero_iff u u).mpr rfl)
    rw [h0]; exact F.hqr0
  · intro u v; unfold paleyAdj; rw [F.subMod_swap u v, F.qr_neg]

private theorem subMod_add (u v : Fin p) : ((F.subMod u v).val + u.val) % p = v.val := by
  have hu := u.isLt; have hv := v.isLt
  have h1 : ((F.subMod u v).val + u.val) % p = ((v.val + p - u.val) + u.val) % p :=
    F.mod_add_eq (Nat.mod_mod _ _) rfl
  rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private theorem subMod_mul (c u v : Fin p) :
    F.subMod (F.mkF (c.val * u.val)) (F.mkF (c.val * v.val)) =
      F.mkF (c.val * (F.subMod u v).val) := by
  apply Fin.ext
  apply F.mod_add_cancel (c := c.val * u.val) (Nat.mod_lt _ F.hp_pos) (Nat.mod_lt _ F.hp_pos)
  have hL : ((F.subMod (F.mkF (c.val * u.val)) (F.mkF (c.val * v.val))).val + c.val * u.val) % p =
      (c.val * v.val) % p := by
    have h1 := F.subMod_add (F.mkF (c.val * u.val)) (F.mkF (c.val * v.val))
    exact (F.mod_add_eq rfl (Nat.mod_mod _ _).symm).trans h1
  have hR : ((F.mkF (c.val * (F.subMod u v).val)).val + c.val * u.val) % p = (c.val * v.val) % p := by
    have h1 : ((F.mkF (c.val * (F.subMod u v).val)).val + c.val * u.val) % p =
        (c.val * ((F.subMod u v).val + u.val)) % p := by
      rw [Nat.mul_add]; exact F.mod_add_eq (Nat.mod_mod _ _) rfl
    rw [h1]
    exact F.mod_mul_eq rfl ((F.subMod_add u v).trans (Nat.mod_eq_of_lt v.isLt).symm)
  exact hL.trans hR.symm

private theorem subMod_shift (s u v : Fin p) :
    F.subMod (F.subMod s u) (F.subMod s v) = F.subMod u v := by
  apply Fin.ext
  apply F.mod_add_cancel (c := (F.subMod s u).val) (Nat.mod_lt _ F.hp_pos) (Nat.mod_lt _ F.hp_pos)
  have hL : ((F.subMod (F.subMod s u) (F.subMod s v)).val + (F.subMod s u).val) % p = (F.subMod s v).val :=
    F.subMod_add (F.subMod s u) (F.subMod s v)
  have hR : ((F.subMod u v).val + (F.subMod s u).val) % p = (F.subMod s v).val := by
    apply F.mod_add_cancel (c := s.val) (Nat.mod_lt _ F.hp_pos) (F.subMod s v).isLt
    have hA : (((F.subMod u v).val + (F.subMod s u).val) % p + s.val) % p = v.val := by
      have h1 : (((F.subMod u v).val + (F.subMod s u).val) % p + s.val) % p =
          ((F.subMod u v).val + ((F.subMod s u).val + s.val)) % p := by
        rw [← Nat.add_assoc]; exact F.mod_add_eq (Nat.mod_mod _ _) rfl
      rw [h1]
      exact (F.mod_add_eq rfl ((F.subMod_add s u).trans (Nat.mod_eq_of_lt u.isLt).symm)).trans (F.subMod_add u v)
    exact hA.trans (F.subMod_add s v).symm
  exact hL.trans hR.symm

theorem paley_no_blue_of_no_red (k : Nat)
    (hNoRed : ¬ HasMonoClique p k F.paleyAdj true) :
    ¬ HasMonoClique p k F.paleyAdj false := by
  rintro ⟨f, hfinj, hfadj⟩
  apply hNoRed
  let g : Fin k → Fin p := fun i => F.mkF (F.nr.val * (f i).val)
  refine ⟨g, ?_, ?_⟩
  · intro i j hij heq
    have hdiff : (F.subMod (g i) (g j)).val = 0 := (F.subMod_eq_zero_iff (g i) (g j)).mpr heq
    rw [F.subMod_mul F.nr (f i) (f j)] at hdiff
    have hne : (F.subMod (f i) (f j)).val ≠ 0 := fun h0 =>
      hfinj i j hij ((F.subMod_eq_zero_iff (f i) (f j)).mp h0)
    exact F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt F.nr.isLt]; exact F.hnr_ne0)
      (by rw [Nat.mod_eq_of_lt (F.subMod (f i) (f j)).isLt]; exact hne) hdiff
  · intro i j hij
    unfold paleyAdj; dsimp only [g]
    rw [F.subMod_mul F.nr (f i) (f j)]
    have hne : (F.subMod (f i) (f j)).val ≠ 0 := fun h0 =>
      hfinj i j hij ((F.subMod_eq_zero_iff (f i) (f j)).mp h0)
    rw [F.qr_nr_mul hne]
    have hb : F.qr (F.subMod (f i) (f j)) = false := hfadj i j hij
    rw [hb]; rfl

def isCN01 (x : Fin p) : Bool :=
  F.qr x && F.qr (F.subMod ⟨1, by have := F.hp; omega⟩ x)

theorem paley_no_red_of_cn01 (k : Nat)
    (hNoCN : ∀ g : Fin k → Fin p,
      (∀ i, F.isCN01 (g i) = true) →
      (∀ i j, i ≠ j → g i ≠ g j) →
      (∀ i j, i ≠ j → F.paleyAdj (g i) (g j) = true) →
      False) :
    ¬ HasMonoClique p (k + 2) F.paleyAdj true := by
  rintro ⟨f, hfinj, hfadj⟩
  let u0 := f ⟨0, by omega⟩; let u1 := f ⟨1, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
  have hd_qr : F.qr (F.subMod u0 u1) = true := hfadj ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  let invD := F.inv (F.subMod u0 u1)
  have hinvD_qr : F.qr invD = true := F.qr_inv hd_qr
  let phi : Fin p → Fin p := fun x => F.mkF (invD.val * (F.subMod u0 x).val)
  have hphi_sub : ∀ x y, F.subMod (phi x) (phi y) = F.mkF (invD.val * (F.subMod x y).val) := by
    intro x y; dsimp only [phi]
    rw [F.subMod_mul invD (F.subMod u0 x) (F.subMod u0 y), F.subMod_shift u0 x y]
  have hphi_u1 : phi u1 = ⟨1, by have := F.hp; omega⟩ := by
    apply Fin.ext; dsimp only [phi, mkF]
    rw [Nat.mul_comm]; exact F.hinv (F.subMod u0 u1) (F.qr_ne0 hd_qr)
  let g : Fin k → Fin p := fun i => phi (f ⟨i.val + 2, by omega⟩)
  apply hNoCN g
  · intro i
    have hi0 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨i.val + 2, by omega⟩ := by intro h; have := Fin.mk.inj h; omega
    have hi1 : (⟨1, by omega⟩ : Fin (k + 2)) ≠ ⟨i.val + 2, by omega⟩ := by intro h; have := Fin.mk.inj h; omega
    have hq0 : F.qr (g i) = true := by
      dsimp only [g, phi]; rw [F.qr_mul hinvD_qr]; exact hfadj _ _ hi0
    have hq1 : F.qr (F.subMod ⟨1, by have := F.hp; omega⟩ (g i)) = true := by
      dsimp only [g]; rw [← hphi_u1, hphi_sub, F.qr_mul hinvD_qr]; exact hfadj _ _ hi1
    unfold isCN01; rw [hq0, hq1]; rfl
  · intro i j hij heq
    have hsub0 : (F.subMod (g i) (g j)).val = 0 := (F.subMod_eq_zero_iff (g i) (g j)).mpr heq
    dsimp only [g] at hsub0; rw [hphi_sub] at hsub0
    have hne : (F.subMod (f ⟨i.val + 2, by omega⟩) (f ⟨j.val + 2, by omega⟩)).val ≠ 0 := by
      intro h0
      have hij' : (⟨i.val + 2, by omega⟩ : Fin (k + 2)) ≠ ⟨j.val + 2, by omega⟩ := by
        intro h; exact hij (Fin.ext (by have := Fin.mk.inj h; omega))
      exact hfinj _ _ hij' ((F.subMod_eq_zero_iff _ _).mp h0)
    exact F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt invD.isLt]; exact F.qr_ne0 hinvD_qr)
      (by rw [Nat.mod_eq_of_lt (F.subMod _ _).isLt]; exact hne) hsub0
  · intro i j hij
    have hij' : (⟨i.val + 2, by omega⟩ : Fin (k + 2)) ≠ ⟨j.val + 2, by omega⟩ := by
      intro h; exact hij (Fin.ext (by have := Fin.mk.inj h; omega))
    unfold paleyAdj; dsimp only [g]; rw [hphi_sub, F.qr_mul hinvD_qr]; exact hfadj _ _ hij'

theorem paley_ramsey_of_cn01 (k : Nat)
    (hNoCN : ∀ g : Fin k → Fin p,
      (∀ i, F.isCN01 (g i) = true) →
      (∀ i j, i ≠ j → g i ≠ g j) →
      (∀ i j, i ≠ j → F.paleyAdj (g i) (g j) = true) →
      False) :
    IsSymmIrr p F.paleyAdj ∧
    ¬ HasMonoClique p (k + 2) F.paleyAdj true ∧
    ¬ HasMonoClique p (k + 2) F.paleyAdj false :=
  have hRed := F.paley_no_red_of_cn01 k hNoCN
  ⟨F.paley_isSymmIrr, hRed, F.paley_no_blue_of_no_red (k + 2) hRed⟩

/-! ### Part 2: Shearer–Mathon Doubling `mathon(p)` and `mathonComp(p)` on `2 * p + 2` Vertices -/

def mathonCoord (u : Fin (2 * p + 2)) : Fin p × Fin p :=
  if h0 : u.val = 0 then (⟨1, by have := F.hp; omega⟩, ⟨0, F.hp_pos⟩)
  else if h1 : u.val = 1 then (F.nr, ⟨0, F.hp_pos⟩)
  else if h2 : u.val < p + 2 then (⟨u.val - 2, by omega⟩, ⟨1, by have := F.hp; omega⟩)
  else (⟨u.val - (p + 2), by omega⟩, F.nr)

def detMod (v1 v2 : Fin p × Fin p) : Fin p :=
  F.mkF (v1.2.val * v2.1.val + p * p - v1.1.val * v2.2.val)

private theorem detMod_add (v1 v2 : Fin p × Fin p) :
    ((F.detMod v1 v2).val + v1.1.val * v2.2.val) % p = (v1.2.val * v2.1.val) % p := by
  have hle : v1.1.val * v2.2.val < p * p := Nat.mul_lt_mul_of_lt_of_lt v1.1.isLt v2.2.isLt
  have h1 : ((F.detMod v1 v2).val + v1.1.val * v2.2.val) % p =
      ((v1.2.val * v2.1.val + p * p - v1.1.val * v2.2.val) + v1.1.val * v2.2.val) % p :=
    F.mod_add_eq (Nat.mod_mod _ _) rfl
  rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]

theorem detMod_swap (v1 v2 : Fin p × Fin p) :
    F.detMod v2 v1 = F.mkF (p - (F.detMod v1 v2).val) := by
  apply Fin.ext
  apply F.mod_add_cancel (c := (F.detMod v1 v2).val) (F.detMod v2 v1).isLt (Nat.mod_lt _ F.hp_pos)
  have hL : ((F.detMod v2 v1).val + (F.detMod v1 v2).val) % p = 0 := by
    apply F.mod_add_cancel (c := v1.1.val * v2.2.val + v2.1.val * v1.2.val) (Nat.mod_lt _ F.hp_pos) F.hp_pos
    have hA : (((F.detMod v2 v1).val + (F.detMod v1 v2).val) % p + (v1.1.val * v2.2.val + v2.1.val * v1.2.val)) % p =
        (((F.detMod v1 v2).val + v1.1.val * v2.2.val) + ((F.detMod v2 v1).val + v2.1.val * v1.2.val)) % p := by
      have h1 := F.mod_add_eq (a := ((F.detMod v2 v1).val + (F.detMod v1 v2).val) % p)
        (b := (F.detMod v2 v1).val + (F.detMod v1 v2).val)
        (c := v1.1.val * v2.2.val + v2.1.val * v1.2.val)
        (d := v1.1.val * v2.2.val + v2.1.val * v1.2.val) (Nat.mod_mod _ _) rfl
      rw [h1]; congr 1; omega
    rw [hA, F.mod_add_eq (F.detMod_add v1 v2) (F.detMod_add v2 v1), Nat.zero_add]
    congr 1; have c1 : v1.2.val * v2.1.val = v2.1.val * v1.2.val := Nat.mul_comm _ _
    have c2 : v2.2.val * v1.1.val = v1.1.val * v2.2.val := Nat.mul_comm _ _; omega
  have hR : ((F.mkF (p - (F.detMod v1 v2).val)).val + (F.detMod v1 v2).val) % p = 0 := by
    have h1 := F.mod_add_eq (a := (F.mkF (p - (F.detMod v1 v2).val)).val) (b := p - (F.detMod v1 v2).val)
      (c := (F.detMod v1 v2).val) (d := (F.detMod v1 v2).val) (Nat.mod_mod _ _) rfl
    rw [h1, Nat.sub_add_cancel (Nat.le_of_lt (F.detMod v1 v2).isLt), Nat.mod_self]
  exact hL.trans hR.symm

def mathonAdj (u v : Fin (2 * p + 2)) : Bool :=
  if u == v then false
  else
    let d := F.detMod (F.mathonCoord u) (F.mathonCoord v)
    d.val == 0 || F.qr d

def mathonCompAdj (u v : Fin (2 * p + 2)) : Bool :=
  if u == v then false else !(F.mathonAdj u v)

theorem mathon_isSymmIrr : IsSymmIrr (2 * p + 2) F.mathonAdj := by
  constructor
  · intro u; unfold mathonAdj; simp
  · intro u v; unfold mathonAdj
    by_cases hEq : u = v
    · subst hEq; simp
    · simp only [beq_false_of_ne hEq, beq_false_of_ne (Ne.symm hEq), Bool.false_eq_true, ↓reduceIte]
      rw [F.detMod_swap (F.mathonCoord u) (F.mathonCoord v), F.qr_neg]
      congr 1
      cases h0 : (F.detMod (F.mathonCoord u) (F.mathonCoord v)).val with
      | zero => simp [mkF]
      | succ k =>
        have hlt : k + 1 < p := by rw [← h0]; exact (F.detMod _ _).isLt
        have hne : (p - (k + 1)) % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [mkF, Nat.mod_eq_of_lt (by omega : p - (k + 1) < p), show p - (k + 1) ≠ 0 by omega]

theorem mathonComp_isSymmIrr : IsSymmIrr (2 * p + 2) F.mathonCompAdj := by
  constructor
  · intro u; unfold mathonCompAdj; simp
  · intro u v; unfold mathonCompAdj
    by_cases hEq : u = v
    · subst hEq; simp
    · simp only [beq_false_of_ne hEq, beq_false_of_ne (Ne.symm hEq), Bool.false_eq_true, ↓reduceIte,
        F.mathon_isSymmIrr.2 u v]

private theorem mathonCoord_ne0 (u : Fin (2 * p + 2)) :
    (F.mathonCoord u).1.val ≠ 0 ∨ (F.mathonCoord u).2.val ≠ 0 := by
  unfold mathonCoord
  split
  · left; exact Nat.one_ne_zero
  · split
    · left; exact F.hnr_ne0
    · split
      · right; exact Nat.one_ne_zero
      · right; exact F.hnr_ne0

private theorem mathonCoord_same_orbit {u v : Fin (2 * p + 2)} {s : Fin p}
    (hs_qr : F.qr s = true)
    (h1 : (s.val * (F.mathonCoord u).1.val) % p = (F.mathonCoord v).1.val)
    (h2 : (s.val * (F.mathonCoord u).2.val) % p = (F.mathonCoord v).2.val) :
    u = v := by
  have hp := F.hp
  unfold mathonCoord at h1 h2
  by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
  · exact Fin.ext (hu0.trans hv0.symm)
  · simp only [hu0, hv0, ↓reduceDIte] at h1 h2
    by_cases hv1 : v.val = 1
    · simp only [hv1, ↓reduceDIte] at h1
      have hs_eq : s = F.nr := Fin.ext (by simpa [Nat.mod_eq_of_lt s.isLt] using h1)
      rw [hs_eq, F.hnr_not_qr] at hs_qr; cases hs_qr
    · by_cases hv2 : v.val < p + 2
      · simp only [hv1, hv2, ↓reduceDIte] at h2; simp at h2
      · simp only [hv1, hv2, ↓reduceDIte] at h2; simp at h2; exact absurd h2.symm F.hnr_ne0
  · simp only [hu0, hv0, ↓reduceDIte] at h1 h2
    by_cases hu1 : u.val = 1
    · simp only [hu1, ↓reduceDIte] at h1
      have hq : F.qr (F.mkF (s.val * F.nr.val)) = true := by
        have h1' : F.mkF (s.val * F.nr.val) = ⟨(1 * 1) % p, Nat.mod_lt _ F.hp_pos⟩ :=
          Fin.ext (h1.trans (Nat.mod_eq_of_lt (by omega)).symm)
        rw [h1']; exact F.hsq_qr ⟨1, by omega⟩ Nat.one_ne_zero
      rw [F.qr_mul hs_qr, F.hnr_not_qr] at hq; cases hq
    · by_cases hu2 : u.val < p + 2
      · simp only [hu1, hu2, ↓reduceDIte] at h2
        exact absurd (by simpa [Nat.mod_eq_of_lt s.isLt] using h2) (F.qr_ne0 hs_qr)
      · simp only [hu1, hu2, ↓reduceDIte] at h2
        exact absurd h2 (F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt s.isLt]; exact F.qr_ne0 hs_qr)
          (by rw [Nat.mod_eq_of_lt F.nr.isLt]; exact F.hnr_ne0))
  · simp only [hu0, hv0, ↓reduceDIte] at h1 h2
    by_cases hu1 : u.val = 1 <;> by_cases hv1 : v.val = 1
    · exact Fin.ext (hu1.trans hv1.symm)
    · simp only [hu1, hv1, ↓reduceDIte] at h2
      by_cases hv2 : v.val < p + 2
      · simp only [hv2, ↓reduceDIte] at h2; simp at h2
      · simp only [hv2, ↓reduceDIte] at h2; simp at h2; exact absurd h2.symm F.hnr_ne0
    · simp only [hu1, hv1, ↓reduceDIte] at h2
      by_cases hu2 : u.val < p + 2
      · simp only [hu2, ↓reduceDIte] at h2
        exact absurd (by simpa [Nat.mod_eq_of_lt s.isLt] using h2) (F.qr_ne0 hs_qr)
      · simp only [hu2, ↓reduceDIte] at h2
        exact absurd h2 (F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt s.isLt]; exact F.qr_ne0 hs_qr)
          (by rw [Nat.mod_eq_of_lt F.nr.isLt]; exact F.hnr_ne0))
    · simp only [hu1, hv1, ↓reduceDIte] at h1 h2
      by_cases hu2 : u.val < p + 2 <;> by_cases hv2 : v.val < p + 2
      · simp only [hu2, hv2, ↓reduceDIte] at h1 h2
        have hs1 : s.val = 1 := by simpa [Nat.mod_eq_of_lt s.isLt] using h2
        rw [hs1, Nat.one_mul, Nat.mod_eq_of_lt (by omega)] at h1
        exact Fin.ext (by omega)
      · simp only [hu2, hv2, ↓reduceDIte] at h2
        have hs_eq : s = F.nr := Fin.ext (by simpa [Nat.mod_eq_of_lt s.isLt] using h2)
        rw [hs_eq, F.hnr_not_qr] at hs_qr; cases hs_qr
      · simp only [hu2, hv2, ↓reduceDIte] at h2
        have hq : F.qr (F.mkF (s.val * F.nr.val)) = true := by
          have h2' : F.mkF (s.val * F.nr.val) = ⟨(1 * 1) % p, Nat.mod_lt _ F.hp_pos⟩ :=
            Fin.ext (h2.trans (Nat.mod_eq_of_lt (by omega)).symm)
          rw [h2']; exact F.hsq_qr ⟨1, by omega⟩ Nat.one_ne_zero
        rw [F.qr_mul hs_qr, F.hnr_not_qr] at hq; cases hq
      · simp only [hu2, hv2, ↓reduceDIte] at h1 h2
        have hs1 : s.val = 1 := by
          have hmul : ((s.val * F.nr.val) * (F.inv F.nr).val) % p = (F.nr.val * (F.inv F.nr).val) % p :=
            F.mod_mul_eq (h2.trans (Nat.mod_eq_of_lt F.nr.isLt).symm) rfl
          rw [Nat.mul_assoc] at hmul
          have hL : (s.val * (F.nr.val * (F.inv F.nr).val)) % p = s.val := by
            rw [Nat.mul_mod, F.hinv F.nr F.hnr_ne0, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt s.isLt]
          rw [hL, F.hinv F.nr F.hnr_ne0] at hmul
          exact hmul
        rw [hs1, Nat.one_mul, Nat.mod_eq_of_lt (by omega)] at h1
        exact Fin.ext (by omega)

/-- Clean linear-algebraic identity for the Shearer–Mathon projection `v ↦ (X(v), Y(v))`. -/
private theorem sl2_det_identity (a b a' b' c1 d1 c2 d2 : Nat)
    (hdet1 : (a * a' + b * b') % p = 1)
    (ha : a < p) (hb : b < p) (hc1 : c1 < p) (hd1 : d1 < p) (hc2 : c2 < p) (hd2 : d2 < p) :
    let x1 := F.mkF (a' * c1 + b' * d1)
    let y1 := F.detMod (⟨c1, hc1⟩, ⟨d1, hd1⟩) (⟨a, ha⟩, ⟨b, hb⟩)
    let x2 := F.mkF (a' * c2 + b' * d2)
    let y2 := F.detMod (⟨c2, hc2⟩, ⟨d2, hd2⟩) (⟨a, ha⟩, ⟨b, hb⟩)
    F.subMod (F.mkF (x1.val * y2.val)) (F.mkF (x2.val * y1.val)) =
      F.detMod (⟨c1, hc1⟩, ⟨d1, hd1⟩) (⟨c2, hc2⟩, ⟨d2, hd2⟩) := by
  intro x1 y1 x2 y2
  apply Fin.ext
  let L := F.subMod (F.mkF (x1.val * y2.val)) (F.mkF (x2.val * y1.val))
  let R := F.detMod (⟨c1, hc1⟩, ⟨d1, hd1⟩) (⟨c2, hc2⟩, ⟨d2, hd2⟩)
  let K := a' * b * c1 * c2 + a * b' * d1 * d2
  apply F.mod_add_cancel (c := c1 * d2 + K) L.isLt R.isLt
  have hy1 : (y1.val + c1 * b) % p = (d1 * a) % p := F.detMod_add (⟨c1, hc1⟩, ⟨d1, hd1⟩) (⟨a, ha⟩, ⟨b, hb⟩)
  have hy2 : (y2.val + c2 * b) % p = (d2 * a) % p := F.detMod_add (⟨c2, hc2⟩, ⟨d2, hd2⟩) (⟨a, ha⟩, ⟨b, hb⟩)
  have hLsub : (L.val + x1.val * y2.val) % p = (x2.val * y1.val) % p := by
    exact (F.mod_add_eq rfl (Nat.mod_mod _ _).symm).trans (F.subMod_add (F.mkF (x1.val * y2.val)) (F.mkF (x2.val * y1.val)))
  have hpoly1 : (a' * c2 + b' * d2) * (d1 * a) + (a' * c1 + b' * d1) * (c2 * b) =
      (a * a' + b * b') * (d1 * c2) + K := by
    dsimp only [K]; simp only [Nat.add_mul]
    have t1 : a' * c2 * (d1 * a) = a * a' * (d1 * c2) := by ac_rfl
    have t2 : b' * d2 * (d1 * a) = a * b' * d1 * d2 := by ac_rfl
    have t3 : a' * c1 * (c2 * b) = a' * b * c1 * c2 := by ac_rfl
    have t4 : b' * d1 * (c2 * b) = b * b' * (d1 * c2) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  have hpoly2 : (a' * c1 + b' * d1) * (d2 * a) + (a' * c2 + b' * d2) * (c1 * b) =
      (a * a' + b * b') * (c1 * d2) + K := by
    dsimp only [K]; simp only [Nat.add_mul]
    have t1 : a' * c1 * (d2 * a) = a * a' * (c1 * d2) := by ac_rfl
    have t2 : b' * d1 * (d2 * a) = a * b' * d1 * d2 := by ac_rfl
    have t3 : a' * c2 * (c1 * b) = a' * b * c1 * c2 := by ac_rfl
    have t4 : b' * d2 * (c1 * b) = b * b' * (c1 * d2) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  have hL_eq : (L.val + (c1 * d2 + K)) % p = (d1 * c2 + K) % p := by
    have h1 : (L.val + ((a' * c1 + b' * d1) * (d2 * a) + (a' * c2 + b' * d2) * (c1 * b))) % p =
        (L.val + (c1 * d2 + K)) % p := by
      rw [hpoly2]
      apply F.mod_add_eq rfl
      apply F.mod_add_eq _ rfl
      rw [Nat.mul_mod, hdet1, Nat.one_mul, Nat.mod_mod]
    have h2 : ((a' * c2 + b' * d2) * (d1 * a) + (a' * c1 + b' * d1) * (c2 * b)) % p = (d1 * c2 + K) % p := by
      rw [hpoly1]
      apply F.mod_add_eq _ rfl
      rw [Nat.mul_mod, hdet1, Nat.one_mul, Nat.mod_mod]
    have h3 : (L.val + ((a' * c1 + b' * d1) * (d2 * a) + (a' * c2 + b' * d2) * (c1 * b))) % p =
        ((a' * c2 + b' * d2) * (d1 * a) + (a' * c1 + b' * d1) * (c2 * b)) % p := by
      have hA : ((a' * c1 + b' * d1) * (d2 * a) + (a' * c2 + b' * d2) * (c1 * b)) % p =
          (x1.val * (y2.val + c2 * b) + x2.val * (c1 * b)) % p :=
        F.mod_add_eq (F.mod_mul_eq (Nat.mod_mod _ _).symm hy2.symm)
                     (F.mod_mul_eq (Nat.mod_mod _ _).symm rfl)
      have hB : ((a' * c2 + b' * d2) * (d1 * a) + (a' * c1 + b' * d1) * (c2 * b)) % p =
          (x2.val * (y1.val + c1 * b) + x1.val * (c2 * b)) % p :=
        F.mod_add_eq (F.mod_mul_eq (Nat.mod_mod _ _).symm hy1.symm)
                     (F.mod_mul_eq (Nat.mod_mod _ _).symm rfl)
      rw [F.mod_add_eq rfl hA, hB]
      have hC : L.val + (x1.val * (y2.val + c2 * b) + x2.val * (c1 * b)) =
          (L.val + x1.val * y2.val) + (x1.val * (c2 * b) + x2.val * (c1 * b)) := by
        rw [Nat.mul_add]; omega
      have hD : x2.val * (y1.val + c1 * b) + x1.val * (c2 * b) =
          x2.val * y1.val + (x1.val * (c2 * b) + x2.val * (c1 * b)) := by
        rw [Nat.mul_add]; omega
      rw [hC, hD]; exact F.mod_add_eq hLsub rfl
    exact h1.symm.trans (h3.trans h2)
  have hR_eq : (R.val + (c1 * d2 + K)) % p = (d1 * c2 + K) % p := by
    rw [← Nat.add_assoc]
    exact F.mod_add_eq (F.detMod_add (⟨c1, hc1⟩, ⟨d1, hd1⟩) (⟨c2, hc2⟩, ⟨d2, hd2⟩)) rfl
  exact hL_eq.trans hR_eq.symm

/-- Unified projection lemma for both red and blue cliques of `mathon(p)`:
    given base vertex `u0 = (a, b)`, expresses `subMod (g u1) (g u2)` directly in terms of `detMod(u1, u2)`. -/
private theorem mathon_proj_sub (a b a' b' : Fin p)
    (hdet1 : (a.val * a'.val + b.val * b'.val) % p = 1)
    (u1 u2 : Fin (2 * p + 2))
    (hY1_ne : (F.detMod (F.mathonCoord u1) (a, b)).val ≠ 0)
    (hY2_ne : (F.detMod (F.mathonCoord u2) (a, b)).val ≠ 0) :
    let X : Fin (2 * p + 2) → Fin p := fun u =>
      F.mkF (a'.val * (F.mathonCoord u).1.val + b'.val * (F.mathonCoord u).2.val)
    let Y : Fin (2 * p + 2) → Fin p := fun u => F.detMod (F.mathonCoord u) (a, b)
    let g : Fin (2 * p + 2) → Fin p := fun u => F.mkF ((X u).val * (F.inv (Y u)).val)
    F.subMod (g u1) (g u2) =
      F.mkF ((F.detMod (F.mathonCoord u1) (F.mathonCoord u2)).val *
             (F.mkF ((F.inv (Y u1)).val * (F.inv (Y u2)).val)).val) := by
  intro X Y g
  let inv12 := F.mkF ((F.inv (Y u1)).val * (F.inv (Y u2)).val)
  have hid := F.sl2_det_identity a.val b.val a'.val b'.val
    (F.mathonCoord u1).1.val (F.mathonCoord u1).2.val
    (F.mathonCoord u2).1.val (F.mathonCoord u2).2.val
    hdet1 a.isLt b.isLt (F.mathonCoord u1).1.isLt (F.mathonCoord u1).2.isLt
    (F.mathonCoord u2).1.isLt (F.mathonCoord u2).2.isLt
  have hL1 : F.mkF (inv12.val * (F.mkF ((X u1).val * (Y u2).val)).val) = g u1 := by
    apply Fin.ext
    have h1 : (inv12.val * (F.mkF ((X u1).val * (Y u2).val)).val) % p =
        ((F.inv (Y u2)).val * ((Y u2).val * ((X u1).val * (F.inv (Y u1)).val))) % p := by
      dsimp only [inv12, mkF]
      rw [F.mod_mul_eq (b := (F.inv (Y u1)).val * (F.inv (Y u2)).val)
                       (d := (X u1).val * (Y u2).val) (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
      congr 1; ac_rfl
    have hmk : F.mkF (Y u2).val = Y u2 := Fin.ext (Nat.mod_eq_of_lt (Y u2).isLt)
    have h2 := F.inv_cancel_left (a := (Y u2).val) (x := (X u1).val * (F.inv (Y u1)).val)
      (by rw [Nat.mod_eq_of_lt (Y u2).isLt]; exact hY2_ne)
    rw [hmk] at h2
    exact h1.trans h2
  have hL2 : F.mkF (inv12.val * (F.mkF ((X u2).val * (Y u1).val)).val) = g u2 := by
    apply Fin.ext
    have h1 : (inv12.val * (F.mkF ((X u2).val * (Y u1).val)).val) % p =
        ((F.inv (Y u1)).val * ((Y u1).val * ((X u2).val * (F.inv (Y u2)).val))) % p := by
      dsimp only [inv12, mkF]
      rw [F.mod_mul_eq (b := (F.inv (Y u1)).val * (F.inv (Y u2)).val)
                       (d := (X u2).val * (Y u1).val) (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
      congr 1; ac_rfl
    have hmk : F.mkF (Y u1).val = Y u1 := Fin.ext (Nat.mod_eq_of_lt (Y u1).isLt)
    have h2 := F.inv_cancel_left (a := (Y u1).val) (x := (X u2).val * (F.inv (Y u2)).val)
      (by rw [Nat.mod_eq_of_lt (Y u1).isLt]; exact hY1_ne)
    rw [hmk] at h2
    exact h1.trans h2
  have hmul := F.subMod_mul inv12 (F.mkF ((X u1).val * (Y u2).val)) (F.mkF ((X u2).val * (Y u1).val))
  rw [hL1, hL2] at hmul
  rw [hmul, hid]
  apply Fin.ext; dsimp only [mkF, inv12]; rw [Nat.mul_comm]

/-- Reconstruct original coordinates `(c, d)` from `(X u, Y u)`: `a*X - b'*Y = c`, `b*X + a'*Y = d`. -/
private theorem mathon_reconstruct (a b a' b' : Fin p)
    (hdet1 : (a.val * a'.val + b.val * b'.val) % p = 1)
    (u : Fin (2 * p + 2)) :
    let X := F.mkF (a'.val * (F.mathonCoord u).1.val + b'.val * (F.mathonCoord u).2.val)
    let Y := F.detMod (F.mathonCoord u) (a, b)
    (F.mathonCoord u).1.val = (F.subMod (F.mkF (b'.val * Y.val)) (F.mkF (a.val * X.val))).val ∧
    (F.mathonCoord u).2.val = (b.val * X.val + a'.val * Y.val) % p := by
  intro X Y
  let c := (F.mathonCoord u).1; let d := (F.mathonCoord u).2
  have hY : (Y.val + c.val * b.val) % p = (d.val * a.val) % p := F.detMod_add (c, d) (a, b)
  constructor
  · apply F.mod_add_cancel (c := b'.val * (d.val * a.val)) c.isLt (Nat.mod_lt _ F.hp_pos)
    have hL : (c.val + b'.val * (d.val * a.val)) % p =
        (a.val * (a'.val * c.val + b'.val * d.val) + b'.val * (c.val * b.val)) % p := by
      have hpoly : a.val * (a'.val * c.val + b'.val * d.val) + b'.val * (c.val * b.val) =
          (a.val * a'.val + b.val * b'.val) * c.val + b'.val * (d.val * a.val) := by
        rw [Nat.mul_add, Nat.add_mul]
        have t1 : a.val * (a'.val * c.val) = a.val * a'.val * c.val := by ac_rfl
        have t2 : b'.val * (c.val * b.val) = b.val * b'.val * c.val := by ac_rfl
        have t3 : a.val * (b'.val * d.val) = b'.val * (d.val * a.val) := by ac_rfl
        rw [t1, t2, t3]
        ac_rfl
      rw [hpoly]
      exact (F.mod_add_eq (by rw [Nat.mul_mod, hdet1, Nat.one_mul, Nat.mod_mod]) rfl).symm
    have hR : ((F.subMod (F.mkF (b'.val * Y.val)) (F.mkF (a.val * X.val))).val + b'.val * (d.val * a.val)) % p =
        (a.val * (a'.val * c.val + b'.val * d.val) + b'.val * (c.val * b.val)) % p := by
      have h1 : ((F.subMod (F.mkF (b'.val * Y.val)) (F.mkF (a.val * X.val))).val + b'.val * (d.val * a.val)) % p =
          ((F.subMod (F.mkF (b'.val * Y.val)) (F.mkF (a.val * X.val))).val +
           (b'.val * Y.val + b'.val * (c.val * b.val))) % p := by
        apply F.mod_add_eq rfl
        rw [← Nat.mul_add]; exact F.mod_mul_eq rfl hY.symm
      rw [h1, ← Nat.add_assoc]
      have h2 : ((F.subMod (F.mkF (b'.val * Y.val)) (F.mkF (a.val * X.val))).val + b'.val * Y.val) % p =
          (a.val * (a'.val * c.val + b'.val * d.val)) % p := by
        have hsub := F.subMod_add (F.mkF (b'.val * Y.val)) (F.mkF (a.val * X.val))
        have hA := (F.mod_add_eq rfl (Nat.mod_mod _ _).symm).trans hsub
        exact hA.trans (F.mod_mul_eq rfl (Nat.mod_mod _ _))
      exact F.mod_add_eq h2 rfl
    exact hL.trans hR.symm
  · apply F.mod_add_cancel (c := a'.val * (c.val * b.val)) d.isLt (Nat.mod_lt _ F.hp_pos)
    have hL : (d.val + a'.val * (c.val * b.val)) % p =
        (b.val * (a'.val * c.val + b'.val * d.val) + a'.val * (d.val * a.val)) % p := by
      have hpoly : b.val * (a'.val * c.val + b'.val * d.val) + a'.val * (d.val * a.val) =
          (a.val * a'.val + b.val * b'.val) * d.val + a'.val * (c.val * b.val) := by
        rw [Nat.mul_add, Nat.add_mul]
        have t1 : a'.val * (d.val * a.val) = a.val * a'.val * d.val := by ac_rfl
        have t2 : b.val * (b'.val * d.val) = b.val * b'.val * d.val := by ac_rfl
        have t3 : b.val * (a'.val * c.val) = a'.val * (c.val * b.val) := by ac_rfl
        rw [t1, t2, t3]; omega
      rw [hpoly]
      exact (F.mod_add_eq (by rw [Nat.mul_mod, hdet1, Nat.one_mul, Nat.mod_mod]) rfl).symm
    have hR : ((b.val * X.val + a'.val * Y.val) % p + a'.val * (c.val * b.val)) % p =
        (b.val * (a'.val * c.val + b'.val * d.val) + a'.val * (d.val * a.val)) % p := by
      have h1 : ((b.val * X.val + a'.val * Y.val) % p + a'.val * (c.val * b.val)) % p =
          (b.val * X.val + a'.val * (Y.val + c.val * b.val)) % p := by
        have hA := F.mod_add_eq (a := (b.val * X.val + a'.val * Y.val) % p) (b := b.val * X.val + a'.val * Y.val)
          (c := a'.val * (c.val * b.val)) (d := a'.val * (c.val * b.val)) (Nat.mod_mod _ _) rfl
        rw [hA, Nat.add_assoc, ← Nat.mul_add]
      rw [h1]
      exact F.mod_add_eq (F.mod_mul_eq rfl (Nat.mod_mod _ _)) (F.mod_mul_eq rfl hY)
    exact hL.trans hR.symm

/-- If `s * X(u1) ≡ X(u2)` and `s * Y(u1) ≡ Y(u2)` for a QR `s`, then `u1 = u2`. -/
private theorem mathon_same_orbit_of_XY (a b a' b' s : Fin p)
    (hdet1 : (a.val * a'.val + b.val * b'.val) % p = 1)
    (hs_qr : F.qr s = true) (u1 u2 : Fin (2 * p + 2))
    (hX : (s.val * (F.mkF (a'.val * (F.mathonCoord u1).1.val + b'.val * (F.mathonCoord u1).2.val)).val) % p =
          (F.mkF (a'.val * (F.mathonCoord u2).1.val + b'.val * (F.mathonCoord u2).2.val)).val)
    (hY : (s.val * (F.detMod (F.mathonCoord u1) (a, b)).val) % p =
          (F.detMod (F.mathonCoord u2) (a, b)).val) :
    u1 = u2 := by
  let X1 := F.mkF (a'.val * (F.mathonCoord u1).1.val + b'.val * (F.mathonCoord u1).2.val)
  let Y1 := F.detMod (F.mathonCoord u1) (a, b)
  let X2 := F.mkF (a'.val * (F.mathonCoord u2).1.val + b'.val * (F.mathonCoord u2).2.val)
  let Y2 := F.detMod (F.mathonCoord u2) (a, b)
  have hr1 := F.mathon_reconstruct a b a' b' hdet1 u1
  have hr2 := F.mathon_reconstruct a b a' b' hdet1 u2
  have hc : (s.val * (F.mathonCoord u1).1.val) % p = (F.mathonCoord u2).1.val := by
    rw [hr1.1, hr2.1]
    have hmul := congrArg Fin.val (F.subMod_mul s (F.mkF (b'.val * Y1.val)) (F.mkF (a.val * X1.val)))
    have h1 : F.mkF (s.val * (F.mkF (b'.val * Y1.val)).val) = F.mkF (b'.val * Y2.val) := by
      apply Fin.ext
      have hA : (s.val * (F.mkF (b'.val * Y1.val)).val) % p = (b'.val * (s.val * Y1.val)) % p := by
        dsimp only [mkF]
        rw [F.mod_mul_eq (b := s.val) (d := b'.val * Y1.val) rfl (Nat.mod_mod _ _)]; congr 1; ac_rfl
      exact hA.trans (F.mod_mul_eq rfl (hY.trans (Nat.mod_eq_of_lt Y2.isLt).symm))
    have h2 : F.mkF (s.val * (F.mkF (a.val * X1.val)).val) = F.mkF (a.val * X2.val) := by
      apply Fin.ext
      have hA : (s.val * (F.mkF (a.val * X1.val)).val) % p = (a.val * (s.val * X1.val)) % p := by
        dsimp only [mkF]
        rw [F.mod_mul_eq (b := s.val) (d := a.val * X1.val) rfl (Nat.mod_mod _ _)]; congr 1; ac_rfl
      exact hA.trans (F.mod_mul_eq rfl (hX.trans (Nat.mod_eq_of_lt X2.isLt).symm))
    rw [h1, h2] at hmul
    exact hmul.symm
  have hd : (s.val * (F.mathonCoord u1).2.val) % p = (F.mathonCoord u2).2.val := by
    rw [hr1.2, hr2.2]
    have h1 : (s.val * ((b.val * X1.val + a'.val * Y1.val) % p)) % p =
        (b.val * (s.val * X1.val) + a'.val * (s.val * Y1.val)) % p := by
      rw [F.mod_mul_eq (b := s.val) (d := b.val * X1.val + a'.val * Y1.val) rfl (Nat.mod_mod _ _),
          Nat.mul_add]
      congr 1; have t1 : s.val * (b.val * X1.val) = b.val * (s.val * X1.val) := by ac_rfl
      have t2 : s.val * (a'.val * Y1.val) = a'.val * (s.val * Y1.val) := by ac_rfl
      rw [t1, t2]
    rw [h1]
    exact F.mod_add_eq (F.mod_mul_eq rfl (hX.trans (Nat.mod_eq_of_lt X2.isLt).symm))
                       (F.mod_mul_eq rfl (hY.trans (Nat.mod_eq_of_lt Y2.isLt).symm))
  exact F.mathonCoord_same_orbit hs_qr hc hd

/-- Shearer–Mathon Doubling Theorem (Red Cliques):
    If `Paley(p)` has no red `K_k` (`k ≥ 2`), then `mathon(p)` has no red `K_{k + 1}`. -/
theorem mathon_no_red_of_paley (k : Nat) (hk : k ≥ 2)
    (hNoRed : ¬ HasMonoClique p k F.paleyAdj true) :
    ¬ HasMonoClique (2 * p + 2) (k + 1) F.mathonAdj true := by
  rintro ⟨f, hfinj, hfadj⟩
  let u0 := f ⟨0, by omega⟩
  let a := (F.mathonCoord u0).1; let b := (F.mathonCoord u0).2
  have hab := F.mathonCoord_ne0 u0
  let a' : Fin p := if a.val ≠ 0 then F.inv a else ⟨0, F.hp_pos⟩
  let b' : Fin p := if a.val ≠ 0 then ⟨0, F.hp_pos⟩ else F.inv b
  have hdet1 : (a.val * a'.val + b.val * b'.val) % p = 1 := by
    dsimp only [a', b']
    split
    · next ha => simp only [Nat.mul_zero, Nat.add_zero]; exact F.hinv a ha
    · next ha =>
      have hb : b.val ≠ 0 := hab.resolve_left ha
      have ha0 : a.val = 0 := Classical.not_not.mp ha
      simp only [ha0, Nat.zero_mul, Nat.zero_add]; exact F.hinv b hb
  let X : Fin (2 * p + 2) → Fin p := fun u =>
    F.mkF (a'.val * (F.mathonCoord u).1.val + b'.val * (F.mathonCoord u).2.val)
  let Y : Fin (2 * p + 2) → Fin p := fun u => F.detMod (F.mathonCoord u) (a, b)
  have hXu0 : (X u0).val = 1 := by
    dsimp only [X, mkF, a, b]; rw [Nat.mul_comm a'.val, Nat.mul_comm b'.val]; exact hdet1
  have hYu0 : (Y u0).val = 0 := by
    dsimp only [Y, detMod, mkF, a, b]
    have hc : (F.mathonCoord u0).2.val * (F.mathonCoord u0).1.val =
        (F.mathonCoord u0).1.val * (F.mathonCoord u0).2.val := Nat.mul_comm _ _
    have hle : (F.mathonCoord u0).1.val * (F.mathonCoord u0).2.val < p * p :=
      Nat.mul_lt_mul_of_lt_of_lt (F.mathonCoord u0).1.isLt (F.mathonCoord u0).2.isLt
    rw [hc, Nat.add_sub_cancel_left, Nat.mul_mod_left]
  -- If Y u = 0 for u ≠ u0, then X u is a non-zero non-square!
  have hY0_nonqr : ∀ u, u ≠ u0 → (Y u).val = 0 → (X u).val ≠ 0 ∧ F.qr (X u) = false := by
    intro u hne hY0
    have hXne0 : (X u).val ≠ 0 := by
      intro h0
      have hr := F.mathon_reconstruct a b a' b' hdet1 u
      dsimp only at hr
      change (F.mathonCoord u).1.val = (F.subMod (F.mkF (b'.val * (Y u).val)) (F.mkF (a.val * (X u).val))).val ∧
             (F.mathonCoord u).2.val = (b.val * (X u).val + a'.val * (Y u).val) % p at hr
      rw [h0, hY0] at hr
      have hc0 : (F.mathonCoord u).1.val = 0 := by rw [hr.1]; simp [subMod, mkF]
      have hd0 : (F.mathonCoord u).2.val = 0 := by rw [hr.2]; simp
      rcases F.mathonCoord_ne0 u with h1 | h2
      · exact h1 hc0
      · exact h2 hd0
    refine ⟨hXne0, ?_⟩
    cases hq : F.qr (X u)
    · rfl
    · exfalso
      have hXeq : ((X u).val * (X u0).val) % p = (X u).val := by
        rw [hXu0, Nat.mul_one, Nat.mod_eq_of_lt (X u).isLt]
      have hYeq : ((X u).val * (Y u0).val) % p = (Y u).val := by
        rw [hYu0, hY0, Nat.mul_zero, Nat.zero_mod]
      exact hne (F.mathon_same_orbit_of_XY a b a' b' (X u) hdet1 hq u0 u hXeq hYeq).symm
  -- Every f(t + 1) has Y(f(t + 1)) ∈ QR (cannot be 0)!
  have hY_qr : ∀ t : Fin k, F.qr (Y (f ⟨t.val + 1, by omega⟩)) = true := by
    intro t
    let u1 := f ⟨t.val + 1, by omega⟩
    have ht0 : (⟨t.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨0, by omega⟩ := by intro h; have := Fin.mk.inj h; omega
    have hne1 : u1 ≠ u0 := hfinj _ _ ht0
    have hadj := hfadj ⟨t.val + 1, by omega⟩ ⟨0, by omega⟩ ht0
    unfold mathonAdj at hadj; rw [beq_false_of_ne hne1] at hadj
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hadj
    rcases hadj with hY1_0 | hq1
    · exfalso
      let t2 : Fin k := if t.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have htt2 : t ≠ t2 := by
        by_cases ht0 : t.val = 0
        · intro heq; have hv := congrArg Fin.val heq; simp only [t2, ht0, ↓reduceIte] at hv; omega
        · intro heq; have hv := congrArg Fin.val heq; simp only [t2, ht0, ↓reduceIte] at hv
      let u2 := f ⟨t2.val + 1, by omega⟩
      have h12 : (⟨t.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨t2.val + 1, by omega⟩ := by
        intro h; exact htt2 (Fin.ext (by have := Fin.mk.inj h; omega))
      have ht20 : (⟨t2.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨0, by omega⟩ := by intro h; have := Fin.mk.inj h; omega
      have hne2 : u2 ≠ u0 := hfinj _ _ ht20
      have hne12 : u1 ≠ u2 := hfinj _ _ h12
      have hX1 := hY0_nonqr u1 hne1 hY1_0
      have hadj2 := hfadj ⟨t2.val + 1, by omega⟩ ⟨0, by omega⟩ ht20
      unfold mathonAdj at hadj2; rw [beq_false_of_ne hne2] at hadj2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hadj2
      rcases hadj2 with hY2_0 | hY2_qr
      · have hX2 := hY0_nonqr u2 hne2 hY2_0
        let s := F.mkF ((X u2).val * (F.inv (X u1)).val)
        have hs_qr : F.qr s = true := F.qr_nonqr_mul hX2.1 hX2.2 (F.inv_ne0 hX1.1) (F.inv_nonqr hX1.1 hX1.2)
        have hsX : (s.val * (X u1).val) % p = (X u2).val := by
          have h1 : (s.val * (X u1).val) % p = ((F.inv (X u1)).val * ((X u1).val * (X u2).val)) % p := by
            dsimp only [s, mkF]
            rw [F.mod_mul_eq (b := (X u2).val * (F.inv (X u1)).val) (d := (X u1).val) (Nat.mod_mod _ _) rfl]
            congr 1; ac_rfl
          have hmk : F.mkF (X u1).val = X u1 := Fin.ext (Nat.mod_eq_of_lt (X u1).isLt)
          have h2 := F.inv_cancel_left (a := (X u1).val) (x := (X u2).val) (by rw [Nat.mod_eq_of_lt (X u1).isLt]; exact hX1.1)
          rw [hmk] at h2
          exact h1.trans (h2.trans (Nat.mod_eq_of_lt (X u2).isLt))
        have hsY : (s.val * (Y u1).val) % p = (Y u2).val := by
          rw [hY1_0, hY2_0, Nat.mul_zero, Nat.zero_mod]
        exact hne12 (F.mathon_same_orbit_of_XY a b a' b' s hdet1 hs_qr u1 u2 hsX hsY)
      · have hid := F.sl2_det_identity a.val b.val a'.val b'.val
          (F.mathonCoord u1).1.val (F.mathonCoord u1).2.val
          (F.mathonCoord u2).1.val (F.mathonCoord u2).2.val
          hdet1 a.isLt b.isLt (F.mathonCoord u1).1.isLt (F.mathonCoord u1).2.isLt
          (F.mathonCoord u2).1.isLt (F.mathonCoord u2).2.isLt
        have hdet_eq : F.detMod (F.mathonCoord u1) (F.mathonCoord u2) =
            F.mkF (p - (F.mkF ((X u1).val * (Y u2).val)).val) := by
          rw [← hid]
          have h0 : F.mkF ((X u2).val * (Y u1).val) = ⟨0, F.hp_pos⟩ := by
            apply Fin.ext; dsimp only [mkF]; rw [hY1_0, Nat.mul_zero, Nat.zero_mod]
          change F.subMod (F.mkF ((X u1).val * (Y u2).val)) (F.mkF ((X u2).val * (Y u1).val)) = _
          rw [h0]
          apply Fin.ext; unfold subMod mkF; simp
        have hXY_ne0 : (F.mkF ((X u1).val * (Y u2).val)).val ≠ 0 :=
          F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt (X u1).isLt]; exact hX1.1)
                        (by rw [Nat.mod_eq_of_lt (Y u2).isLt]; exact F.qr_ne0 hY2_qr)
        have hXY_nonqr : F.qr (F.mkF ((X u1).val * (Y u2).val)) = false := by
          have h := F.qr_mul (a := Y u2) (b := X u1) hY2_qr; rw [Nat.mul_comm] at h; rw [h]; exact hX1.2
        have hadj12 := hfadj ⟨t.val + 1, by omega⟩ ⟨t2.val + 1, by omega⟩ h12
        unfold mathonAdj at hadj12; rw [beq_false_of_ne hne12] at hadj12
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hadj12
        rw [hdet_eq] at hadj12
        rcases hadj12 with h0 | hq
        · have hlt : (F.mkF ((X u1).val * (Y u2).val)).val < p := (F.mkF _).isLt
          have hval : (p - (F.mkF ((X u1).val * (Y u2).val)).val) % p = 0 := h0
          rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [F.qr_neg, hXY_nonqr] at hq; cases hq
    · exact hq1
  let g : Fin k → Fin p := fun t =>
    let u := f ⟨t.val + 1, by omega⟩; F.mkF ((X u).val * (F.inv (Y u)).val)
  have hdet_ne0 : ∀ t1 t2 : Fin k, t1 ≠ t2 →
      (F.detMod (F.mathonCoord (f ⟨t1.val + 1, by omega⟩))
                (F.mathonCoord (f ⟨t2.val + 1, by omega⟩))).val ≠ 0 := by
    intro t1 t2 hne h0
    let u1 := f ⟨t1.val + 1, by omega⟩; let u2 := f ⟨t2.val + 1, by omega⟩
    have h12 : (⟨t1.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨t2.val + 1, by omega⟩ := by
      intro h; exact hne (Fin.ext (by have := Fin.mk.inj h; omega))
    have hY1_ne := F.qr_ne0 (hY_qr t1); have hY2_ne := F.qr_ne0 (hY_qr t2)
    have hsub := F.mathon_proj_sub a b a' b' hdet1 u1 u2 hY1_ne hY2_ne
    have hgsub0 : (F.subMod (g t1) (g t2)).val = 0 := by
      change (F.subMod (F.mkF ((X u1).val * (F.inv (Y u1)).val)) (F.mkF ((X u2).val * (F.inv (Y u2)).val))).val = 0
      rw [hsub]; dsimp only [mkF]; rw [h0, Nat.zero_mul, Nat.zero_mod]
    have hgEq : g t1 = g t2 := (F.subMod_eq_zero_iff (g t1) (g t2)).mp hgsub0
    let s := F.mkF ((Y u2).val * (F.inv (Y u1)).val)
    have hs_qr : F.qr s = true := F.qr_mul_true (hY_qr t2) (F.qr_inv (hY_qr t1))
    have hsX : (s.val * (X u1).val) % p = (X u2).val := by
      have hgval : ((X u1).val * (F.inv (Y u1)).val) % p = ((X u2).val * (F.inv (Y u2)).val) % p :=
        congrArg Fin.val hgEq
      have h1 : (s.val * (X u1).val) % p = ((Y u2).val * ((X u1).val * (F.inv (Y u1)).val)) % p := by
        dsimp only [s, mkF]
        rw [F.mod_mul_eq (b := (Y u2).val * (F.inv (Y u1)).val) (d := (X u1).val) (Nat.mod_mod _ _) rfl]
        congr 1; ac_rfl
      have h2 : ((Y u2).val * ((X u1).val * (F.inv (Y u1)).val)) % p =
          ((F.inv (Y u2)).val * ((Y u2).val * (X u2).val)) % p := by
        rw [F.mod_mul_eq (b := (Y u2).val) (d := (X u2).val * (F.inv (Y u2)).val) rfl hgval]
        congr 1; ac_rfl
      have hmk : F.mkF (Y u2).val = Y u2 := Fin.ext (Nat.mod_eq_of_lt (Y u2).isLt)
      have h3 := F.inv_cancel_left (a := (Y u2).val) (x := (X u2).val) (by rw [Nat.mod_eq_of_lt (Y u2).isLt]; exact hY2_ne)
      rw [hmk] at h3
      exact h1.trans (h2.trans (h3.trans (Nat.mod_eq_of_lt (X u2).isLt)))
    have hsY : (s.val * (Y u1).val) % p = (Y u2).val := by
      have h1 : (s.val * (Y u1).val) % p = ((F.inv (Y u1)).val * ((Y u1).val * (Y u2).val)) % p := by
        dsimp only [s, mkF]
        rw [F.mod_mul_eq (b := (Y u2).val * (F.inv (Y u1)).val) (d := (Y u1).val) (Nat.mod_mod _ _) rfl]
        congr 1; ac_rfl
      have hmk : F.mkF (Y u1).val = Y u1 := Fin.ext (Nat.mod_eq_of_lt (Y u1).isLt)
      have h2 := F.inv_cancel_left (a := (Y u1).val) (x := (Y u2).val) (by rw [Nat.mod_eq_of_lt (Y u1).isLt]; exact hY1_ne)
      rw [hmk] at h2
      exact h1.trans (h2.trans (Nat.mod_eq_of_lt (Y u2).isLt))
    exact hfinj _ _ h12 (F.mathon_same_orbit_of_XY a b a' b' s hdet1 hs_qr u1 u2 hsX hsY)
  apply hNoRed
  refine ⟨g, ?_, ?_⟩
  · intro t1 t2 hne heq
    let u1 := f ⟨t1.val + 1, by omega⟩; let u2 := f ⟨t2.val + 1, by omega⟩
    have h0 : (F.subMod (g t1) (g t2)).val = 0 := (F.subMod_eq_zero_iff (g t1) (g t2)).mpr heq
    rw [F.mathon_proj_sub a b a' b' hdet1 u1 u2 (F.qr_ne0 (hY_qr t1)) (F.qr_ne0 (hY_qr t2))] at h0
    have hinv_qr : F.qr (F.mkF ((F.inv (Y u1)).val * (F.inv (Y u2)).val)) = true :=
      F.qr_mul_true (F.qr_inv (hY_qr t1)) (F.qr_inv (hY_qr t2))
    exact F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt (F.detMod _ _).isLt]; exact hdet_ne0 t1 t2 hne)
      (by rw [Nat.mod_eq_of_lt (F.mkF _).isLt]; exact F.qr_ne0 hinv_qr) h0
  · intro t1 t2 hne
    let u1 := f ⟨t1.val + 1, by omega⟩; let u2 := f ⟨t2.val + 1, by omega⟩
    have h12 : (⟨t1.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨t2.val + 1, by omega⟩ := by
      intro h; exact hne (Fin.ext (by have := Fin.mk.inj h; omega))
    have hadj := hfadj _ _ h12
    unfold mathonAdj at hadj; rw [beq_false_of_ne (hfinj _ _ h12)] at hadj
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hadj
    have hd_qr : F.qr (F.detMod (F.mathonCoord u1) (F.mathonCoord u2)) = true :=
      hadj.resolve_left (hdet_ne0 t1 t2 hne)
    have hinv_qr : F.qr (F.mkF ((F.inv (Y u1)).val * (F.inv (Y u2)).val)) = true :=
      F.qr_mul_true (F.qr_inv (hY_qr t1)) (F.qr_inv (hY_qr t2))
    unfold paleyAdj
    rw [F.mathon_proj_sub a b a' b' hdet1 u1 u2 (F.qr_ne0 (hY_qr t1)) (F.qr_ne0 (hY_qr t2))]
    exact F.qr_mul_true hd_qr hinv_qr

/-- Shearer–Mathon Doubling Theorem (Blue Cliques):
    If `Paley(p)` has no red `K_k`, then `mathon(p)` has no blue `K_{k + 1}`. -/
theorem mathon_no_blue_of_paley (k : Nat)
    (hNoRed : ¬ HasMonoClique p k F.paleyAdj true) :
    ¬ HasMonoClique (2 * p + 2) (k + 1) F.mathonAdj false := by
  have hNoBlue := F.paley_no_blue_of_no_red k hNoRed
  rintro ⟨f, hfinj, hfadj⟩
  let u0 := f ⟨0, by omega⟩
  let a := (F.mathonCoord u0).1; let b := (F.mathonCoord u0).2
  have hab := F.mathonCoord_ne0 u0
  let a' : Fin p := if a.val ≠ 0 then F.inv a else ⟨0, F.hp_pos⟩
  let b' : Fin p := if a.val ≠ 0 then ⟨0, F.hp_pos⟩ else F.inv b
  have hdet1 : (a.val * a'.val + b.val * b'.val) % p = 1 := by
    dsimp only [a', b']
    split
    · next ha => simp only [Nat.mul_zero, Nat.add_zero]; exact F.hinv a ha
    · next ha =>
      have hb : b.val ≠ 0 := hab.resolve_left ha
      have ha0 : a.val = 0 := Classical.not_not.mp ha
      simp only [ha0, Nat.zero_mul, Nat.zero_add]; exact F.hinv b hb
  let X : Fin (2 * p + 2) → Fin p := fun u =>
    F.mkF (a'.val * (F.mathonCoord u).1.val + b'.val * (F.mathonCoord u).2.val)
  let Y : Fin (2 * p + 2) → Fin p := fun u => F.detMod (F.mathonCoord u) (a, b)
  have hY_nonqr : ∀ t : Fin k,
      (Y (f ⟨t.val + 1, by omega⟩)).val ≠ 0 ∧ F.qr (Y (f ⟨t.val + 1, by omega⟩)) = false := by
    intro t
    have ht0 : (⟨t.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨0, by omega⟩ := by intro h; have := Fin.mk.inj h; omega
    have hadj := hfadj ⟨t.val + 1, by omega⟩ ⟨0, by omega⟩ ht0
    unfold mathonAdj at hadj; rw [beq_false_of_ne (hfinj _ _ ht0)] at hadj
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hadj
    exact hadj
  let g : Fin k → Fin p := fun t =>
    let u := f ⟨t.val + 1, by omega⟩; F.mkF ((X u).val * (F.inv (Y u)).val)
  apply hNoBlue
  refine ⟨g, ?_, ?_⟩
  · intro t1 t2 hne heq
    let u1 := f ⟨t1.val + 1, by omega⟩; let u2 := f ⟨t2.val + 1, by omega⟩
    have h12 : (⟨t1.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨t2.val + 1, by omega⟩ := by
      intro h; exact hne (Fin.ext (by have := Fin.mk.inj h; omega))
    have hadj := hfadj _ _ h12
    unfold mathonAdj at hadj; rw [beq_false_of_ne (hfinj _ _ h12)] at hadj
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hadj
    have h0 : (F.subMod (g t1) (g t2)).val = 0 := (F.subMod_eq_zero_iff (g t1) (g t2)).mpr heq
    rw [F.mathon_proj_sub a b a' b' hdet1 u1 u2 (hY_nonqr t1).1 (hY_nonqr t2).1] at h0
    have hinv_qr : F.qr (F.mkF ((F.inv (Y u1)).val * (F.inv (Y u2)).val)) = true :=
      F.qr_nonqr_mul (F.inv_ne0 (hY_nonqr t1).1) (F.inv_nonqr (hY_nonqr t1).1 (hY_nonqr t1).2)
                     (F.inv_ne0 (hY_nonqr t2).1) (F.inv_nonqr (hY_nonqr t2).1 (hY_nonqr t2).2)
    exact F.mul_mod_ne0 (by rw [Nat.mod_eq_of_lt (F.detMod _ _).isLt]; exact hadj.1)
      (by rw [Nat.mod_eq_of_lt (F.mkF _).isLt]; exact F.qr_ne0 hinv_qr) h0
  · intro t1 t2 hne
    let u1 := f ⟨t1.val + 1, by omega⟩; let u2 := f ⟨t2.val + 1, by omega⟩
    have h12 : (⟨t1.val + 1, by omega⟩ : Fin (k + 1)) ≠ ⟨t2.val + 1, by omega⟩ := by
      intro h; exact hne (Fin.ext (by have := Fin.mk.inj h; omega))
    have hadj := hfadj _ _ h12
    unfold mathonAdj at hadj; rw [beq_false_of_ne (hfinj _ _ h12)] at hadj
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hadj
    unfold paleyAdj
    rw [F.mathon_proj_sub a b a' b' hdet1 u1 u2 (hY_nonqr t1).1 (hY_nonqr t2).1]
    have hinv_qr : F.qr (F.mkF ((F.inv (Y u1)).val * (F.inv (Y u2)).val)) = true :=
      F.qr_nonqr_mul (F.inv_ne0 (hY_nonqr t1).1) (F.inv_nonqr (hY_nonqr t1).1 (hY_nonqr t1).2)
                     (F.inv_ne0 (hY_nonqr t2).1) (F.inv_nonqr (hY_nonqr t2).1 (hY_nonqr t2).2)
    have hmul := F.qr_mul (a := F.mkF ((F.inv (Y u1)).val * (F.inv (Y u2)).val))
                          (b := F.detMod (F.mathonCoord u1) (F.mathonCoord u2)) hinv_qr
    rw [Nat.mul_comm] at hmul; rw [hmul]; exact hadj.2

theorem mathon_ramsey_of_paley (k : Nat) (hk : k ≥ 2)
    (hNoRed : ¬ HasMonoClique p k F.paleyAdj true) :
    IsSymmIrr (2 * p + 2) F.mathonAdj ∧
    ¬ HasMonoClique (2 * p + 2) (k + 1) F.mathonAdj true ∧
    ¬ HasMonoClique (2 * p + 2) (k + 1) F.mathonAdj false :=
  ⟨F.mathon_isSymmIrr, F.mathon_no_red_of_paley k hk hNoRed, F.mathon_no_blue_of_paley k hNoRed⟩

theorem mathonComp_ramsey_of_paley (k : Nat) (hk : k ≥ 2)
    (hNoRed : ¬ HasMonoClique p k F.paleyAdj true) :
    IsSymmIrr (2 * p + 2) F.mathonCompAdj ∧
    ¬ HasMonoClique (2 * p + 2) (k + 1) F.mathonCompAdj true ∧
    ¬ HasMonoClique (2 * p + 2) (k + 1) F.mathonCompAdj false := by
  refine ⟨F.mathonComp_isSymmIrr, ?_, ?_⟩
  · rintro ⟨f, hfinj, hfadj⟩
    apply F.mathon_no_blue_of_paley k hNoRed
    refine ⟨f, hfinj, ?_⟩
    intro i j hij
    have h := hfadj i j hij; unfold mathonCompAdj at h
    rw [beq_false_of_ne (hfinj i j hij)] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h; exact h
  · rintro ⟨f, hfinj, hfadj⟩
    apply F.mathon_no_red_of_paley k hk hNoRed
    refine ⟨f, hfinj, ?_⟩
    intro i j hij
    have h := hfadj i j hij; unfold mathonCompAdj at h
    rw [beq_false_of_ne (hfinj i j hij)] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at h; exact h

end PaleyField


/-! ### Bitmask Graph Bridge -/

def fullMask (N : Nat) : Nat := (1 <<< N) - 1

theorem fullMask_testBit (N v : Nat) : (fullMask N).testBit v = decide (v < N) := by
  unfold fullMask
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_sub_one N v

def adjOfRow (N : Nat) (row : Nat → Nat) (u v : Fin N) : Bool :=
  (row u.val).testBit v.val

def compRowOf (N : Nat) (row : Nat → Nat) (u : Nat) : Nat :=
  if u < N then (fullMask N ^^^ bitOf u) ^^^ row u else 0

private theorem testBit_bitOf' (u v : Nat) : (bitOf u).testBit v = decide (v = u) := by
  unfold bitOf
  rw [Nat.testBit_shiftLeft]
  by_cases h : v ≥ u
  · by_cases hvu : v = u
    · subst hvu; simp
    · have hne : v - u ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp only [h, decide_true, Bool.true_and, hvu, decide_false, hk]
      simp only [Nat.testBit, Nat.shiftRight_succ, Nat.shiftRight_eq_div_pow]
      have hle : 1 / 2 ^ k ≤ 1 := Nat.div_le_self 1 (2 ^ k)
      have hdiv : (1 / 2 ^ k) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  · have hne : v ≠ u := by omega
    simp [h, hne]

/-! ### 1. Verified Row Bounds, Irreflexivity, and Symmetry -/

def checkRowBound (N : Nat) (row : Nat → Nat) : Nat → Bool
  | 0 => true
  | u + 1 => ((row u &&& fullMask N) == row u) && !((row u).testBit u) && checkRowBound N row u

def checkRowSymmGo (row : Nat → Nat) (u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 => ((row u).testBit v == (row v).testBit u) && checkRowSymmGo row u v

def checkRowSymm (N : Nat) (row : Nat → Nat) : Nat → Bool
  | 0 => true
  | u + 1 => checkRowSymmGo row u N && checkRowSymm N row u

private theorem checkRowBound_sound (N : Nat) (row : Nat → Nat) :
    ∀ k, checkRowBound N row k = true →
      ∀ u < k, (row u &&& fullMask N) = row u ∧ (row u).testBit u = false
  | 0, _, _, hu => by omega
  | k + 1, h, u, hu => by
    simp only [checkRowBound, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases huk : u = k
    · subst huk; exact ⟨eq_of_beq h.1.1, h.1.2⟩
    · exact checkRowBound_sound N row k h.2 u (by omega)

private theorem checkRowSymmGo_sound (row : Nat → Nat) (u : Nat) :
    ∀ m, checkRowSymmGo row u m = true → ∀ v < m, (row u).testBit v = (row v).testBit u
  | 0, _, _, hv => by omega
  | m + 1, h, v, hv => by
    simp only [checkRowSymmGo, Bool.and_eq_true] at h
    by_cases hvm : v = m
    · subst hvm; exact eq_of_beq h.1
    · exact checkRowSymmGo_sound row u m h.2 v (by omega)

private theorem checkRowSymm_sound (N : Nat) (row : Nat → Nat) :
    ∀ k, checkRowSymm N row k = true →
      ∀ u < k, ∀ v < N, (row u).testBit v = (row v).testBit u
  | 0, _, _, hu, _, _ => by omega
  | k + 1, h, u, hu, v, hv => by
    simp only [checkRowSymm, Bool.and_eq_true] at h
    by_cases huk : u = k
    · subst huk; exact checkRowSymmGo_sound row u N h.1 v hv
    · exact checkRowSymm_sound N row k h.2 u (by omega) v hv

theorem row_symm_all (N : Nat) (row : Nat → Nat)
    (hZero : ∀ u, N ≤ u → row u = 0)
    (hBnd : checkRowBound N row N = true)
    (hSym : checkRowSymm N row N = true) :
    ∀ u w : Nat, (row u).testBit w = (row w).testBit u := by
  intro u w
  by_cases hu : u < N <;> by_cases hw : w < N
  · exact checkRowSymm_sound N row N hSym u hu w hw
  · have h1 : (row u &&& fullMask N) = row u := (checkRowBound_sound N row N hBnd u hu).1
    have hL : (row u).testBit w = false := by
      rw [← h1, Nat.testBit_and, fullMask_testBit]
      simp [hw]
    have hR : (row w).testBit u = false := by rw [hZero w (by omega)]; exact Nat.zero_testBit u
    exact hL.trans hR.symm
  · have h1 : (row w &&& fullMask N) = row w := (checkRowBound_sound N row N hBnd w hw).1
    have hR : (row w).testBit u = false := by
      rw [← h1, Nat.testBit_and, fullMask_testBit]
      simp [hu]
    have hL : (row u).testBit w = false := by rw [hZero u (by omega)]; exact Nat.zero_testBit w
    exact hL.trans hR.symm
  · rw [hZero u (by omega), hZero w (by omega), Nat.zero_testBit, Nat.zero_testBit]

theorem adjOfRow_isSymmIrr (N : Nat) (row : Nat → Nat)
    (hBnd : checkRowBound N row N = true)
    (hSym : checkRowSymm N row N = true) :
    IsSymmIrr N (adjOfRow N row) := by
  constructor
  · intro u; exact (checkRowBound_sound N row N hBnd u.val u.isLt).2
  · intro u v; exact checkRowSymm_sound N row N hSym u.val u.isLt v.val v.isLt

theorem compRowOf_symm_all (N : Nat) (row : Nat → Nat)
    (hZero : ∀ u, N ≤ u → row u = 0)
    (hBnd : checkRowBound N row N = true)
    (hSym : checkRowSymm N row N = true) :
    ∀ u w : Nat, (compRowOf N row u).testBit w = (compRowOf N row w).testBit u := by
  have hSymAll := row_symm_all N row hZero hBnd hSym
  intro u w
  unfold compRowOf
  by_cases hu : u < N <;> by_cases hw : w < N
  · simp only [hu, hw, ↓reduceIte, Nat.testBit_xor, fullMask_testBit, testBit_bitOf', hSymAll u w]
    by_cases heq : w = u
    · subst heq; rfl
    · have hne : u ≠ w := Ne.symm heq
      simp [heq, hne]
  · simp only [hu, hw, ↓reduceIte, Nat.zero_testBit]
    rw [Nat.testBit_xor, Nat.testBit_xor, fullMask_testBit, testBit_bitOf']
    have hne : w ≠ u := by omega
    have hr0 : (row u).testBit w = false := by
      rw [hSymAll u w, hZero w (by omega), Nat.zero_testBit]
    simp [hw, hne, hr0]
  · simp only [hu, hw, ↓reduceIte, Nat.zero_testBit]
    rw [Nat.testBit_xor, Nat.testBit_xor, fullMask_testBit, testBit_bitOf']
    have hne : u ≠ w := by omega
    have hr0 : (row w).testBit u = false := by
      rw [hSymAll w u, hZero u (by omega), Nat.zero_testBit]
    simp [hu, hne, hr0]
  · simp only [hu, hw, ↓reduceIte, Nat.zero_testBit]

/-! ### 2. `NoCliqueMask` → `¬ HasMonoClique` (Red and Blue) -/

theorem noRedClique_of_noCliqueMask (N k : Nat) (row : Nat → Nat)
    (hNo : NoCliqueMask row k (fullMask N)) :
    ¬ HasMonoClique N k (adjOfRow N row) true := by
  rintro ⟨f, hfinj, hfadj⟩
  apply hNo (fun i => (f i).val)
  · intro i; rw [fullMask_testBit]; simp [(f i).isLt]
  · intro i j hij heq; exact hfinj i j hij (Fin.ext heq)
  · intro i j hij; exact hfadj i j hij

theorem noBlueClique_of_noCliqueMask (N k : Nat) (row : Nat → Nat)
    (hNo : NoCliqueMask (compRowOf N row) k (fullMask N)) :
    ¬ HasMonoClique N k (adjOfRow N row) false := by
  rintro ⟨f, hfinj, hfadj⟩
  apply hNo (fun i => (f i).val)
  · intro i; rw [fullMask_testBit]; simp [(f i).isLt]
  · intro i j hij heq; exact hfinj i j hij (Fin.ext heq)
  · intro i j hij
    have hne : (f j).val ≠ (f i).val := fun h => hfinj i j hij (Fin.ext h.symm)
    have hf := hfadj i j hij
    unfold adjOfRow at hf
    unfold compRowOf
    simp only [(f i).isLt, ↓reduceIte, Nat.testBit_xor, fullMask_testBit, testBit_bitOf',
               (f j).isLt, decide_true, hne, decide_false, hf]
    rfl

/-! ### 3. Bridge from `NoCliqueMask` on Compressed `CN(0, 1)` to `PaleyField.paley_ramsey_of_cn01` -/

def checkCNMap (p M : Nat) (F : PaleyField p) (cnIdx : Nat → Nat) (cnRow : Nat → Nat) :
    Nat → Bool
  | 0 => true
  | x + 1 =>
    if hx : x < p then
      if F.isCN01 ⟨x, hx⟩ then
        (cnIdx x < M) && checkCNMap p M F cnIdx cnRow x
      else checkCNMap p M F cnIdx cnRow x
    else true

def checkCNAdjGo (p : Nat) (F : PaleyField p) (cnIdx : Nat → Nat) (cnRow : Nat → Nat)
    (x : Nat) (hx : x < p) : Nat → Bool
  | 0 => true
  | y + 1 =>
    if hy : y < p then
      (if F.isCN01 ⟨y, hy⟩ then
        (if x == y then true else (cnIdx x != cnIdx y)) &&
        (if F.paleyAdj ⟨x, hx⟩ ⟨y, hy⟩ then (cnRow (cnIdx x)).testBit (cnIdx y) else true)
       else true) && checkCNAdjGo p F cnIdx cnRow x hx y
    else true

def checkCNAdj (p : Nat) (F : PaleyField p) (cnIdx : Nat → Nat) (cnRow : Nat → Nat) :
    Nat → Bool
  | 0 => true
  | x + 1 =>
    if hx : x < p then
      (if F.isCN01 ⟨x, hx⟩ then checkCNAdjGo p F cnIdx cnRow x hx p else true) &&
      checkCNAdj p F cnIdx cnRow x
    else true

private theorem checkCNMap_sound (p M : Nat) (F : PaleyField p) (cnIdx cnRow : Nat → Nat) :
    ∀ k ≤ p, checkCNMap p M F cnIdx cnRow k = true →
      ∀ x : Fin p, x.val < k → F.isCN01 x = true → cnIdx x.val < M
  | 0, _, _, _, hx, _ => by omega
  | k + 1, hk, h, x, hx, hcn => by
    have hklt : k < p := by omega
    unfold checkCNMap at h
    simp only [hklt, ↓reduceDIte] at h
    by_cases hxk : x.val = k
    · have hxeq : x = ⟨k, hklt⟩ := Fin.ext hxk
      rw [hxeq] at hcn
      simp only [hcn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [hxk]; exact h.1
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact checkCNMap_sound p M F cnIdx cnRow k (by omega) h.2 x (by omega) hcn
      · exact checkCNMap_sound p M F cnIdx cnRow k (by omega) h x (by omega) hcn

private theorem checkCNAdjGo_sound (p : Nat) (F : PaleyField p) (cnIdx cnRow : Nat → Nat)
    (x : Fin p) :
    ∀ m ≤ p, checkCNAdjGo p F cnIdx cnRow x.val x.isLt m = true →
      ∀ y : Fin p, y.val < m → F.isCN01 y = true →
        (x ≠ y → cnIdx x.val ≠ cnIdx y.val) ∧
        (F.paleyAdj x y = true → (cnRow (cnIdx x.val)).testBit (cnIdx y.val) = true)
  | 0, _, _, _, hy, _ => by omega
  | m + 1, hm, h, y, hy, hcn => by
    have hmlt : m < p := by omega
    unfold checkCNAdjGo at h
    simp only [hmlt, ↓reduceDIte, Bool.and_eq_true] at h
    by_cases hym : y.val = m
    · have hyeq : y = ⟨m, hmlt⟩ := Fin.ext hym
      subst hyeq
      simp only [hcn, ↓reduceIte, Bool.and_eq_true] at h
      constructor
      · intro hne
        have hvalne : x.val ≠ m := fun heq => hne (Fin.ext heq)
        have h1 := h.1.1
        simp only [beq_false_of_ne hvalne, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h1
        exact h1
      · intro hadj
        have h2 := h.1.2
        have hxe : (⟨x.val, x.isLt⟩ : Fin p) = x := Fin.eta x x.isLt
        rw [hxe, hadj] at h2
        simpa using h2
    · exact checkCNAdjGo_sound p F cnIdx cnRow x m (by omega) h.2 y (by omega) hcn

private theorem checkCNAdj_sound (p : Nat) (F : PaleyField p) (cnIdx cnRow : Nat → Nat) :
    ∀ k ≤ p, checkCNAdj p F cnIdx cnRow k = true →
      ∀ x : Fin p, x.val < k → F.isCN01 x = true →
        ∀ y : Fin p, F.isCN01 y = true →
          (x ≠ y → cnIdx x.val ≠ cnIdx y.val) ∧
          (F.paleyAdj x y = true → (cnRow (cnIdx x.val)).testBit (cnIdx y.val) = true)
  | 0, _, _, _, hx, _, _, _ => by omega
  | k + 1, hk, h, x, hx, hcnx, y, hcny => by
    have hklt : k < p := by omega
    unfold checkCNAdj at h
    simp only [hklt, ↓reduceDIte, Bool.and_eq_true] at h
    by_cases hxk : x.val = k
    · have hxeq : x = ⟨k, hklt⟩ := Fin.ext hxk
      subst hxeq
      simp only [hcnx, ↓reduceIte] at h
      exact checkCNAdjGo_sound p F cnIdx cnRow ⟨k, hklt⟩ p (Nat.le_refl p) h.1 y y.isLt hcny
    · exact checkCNAdj_sound p F cnIdx cnRow k (by omega) h.2 x (by omega) hcnx y hcny

theorem paley_noCN01_of_mask (p M k : Nat) (F : PaleyField p)
    (cnIdx cnRow : Nat → Nat)
    (hMap : checkCNMap p M F cnIdx cnRow p = true)
    (hAdj : checkCNAdj p F cnIdx cnRow p = true)
    (hNo : NoCliqueMask cnRow k (fullMask M)) :
    ∀ g : Fin k → Fin p,
      (∀ i, F.isCN01 (g i) = true) →
      (∀ i j, i ≠ j → g i ≠ g j) →
      (∀ i j, i ≠ j → F.paleyAdj (g i) (g j) = true) →
      False := by
  intro g hcn hinj hadj
  apply hNo (fun i => cnIdx (g i).val)
  · intro i
    rw [fullMask_testBit]
    simp [checkCNMap_sound p M F cnIdx cnRow p (Nat.le_refl p) hMap (g i) (g i).isLt (hcn i)]
  · intro i j hij
    exact (checkCNAdj_sound p F cnIdx cnRow p (Nat.le_refl p) hAdj (g i) (g i).isLt (hcn i) (g j) (hcn j)).1
      (hinj i j hij)
  · intro i j hij
    exact (checkCNAdj_sound p F cnIdx cnRow p (Nat.le_refl p) hAdj (g i) (g i).isLt (hcn i) (g j) (hcn j)).2
      (hadj i j hij)

/-- Fast `O(p + M^2)` CN(0,1) bridge operating directly on `qr : Nat → Bool` without `Fin` allocations. -/
def checkCNMapFast (p M : Nat) (qr : Nat → Bool) (cnIdx cnVert : Nat → Nat) : Nat → Bool
  | 0 => true
  | x + 1 =>
    (if qr x && qr ((x + p - 1) % p) then
       (cnIdx x < M) && (cnVert (cnIdx x) == x)
     else true) && checkCNMapFast p M qr cnIdx cnVert x

def checkCNRowGo (p : Nat) (qr : Nat → Bool) (cnVert : Nat → Nat) (xi rowi : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    (if qr ((cnVert j + p - xi) % p) then rowi.testBit j else true) &&
    checkCNRowGo p qr cnVert xi rowi j

def checkCNRowFast (p M : Nat) (qr : Nat → Bool) (cnVert cnRow : Nat → Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    checkCNRowGo p qr cnVert (cnVert i) (cnRow i) M && checkCNRowFast p M qr cnVert cnRow i

private theorem checkCNMapFast_sound (p M : Nat) (qr : Nat → Bool) (cnIdx cnVert : Nat → Nat) :
    ∀ k, checkCNMapFast p M qr cnIdx cnVert k = true →
      ∀ x < k, qr x = true → qr ((x + p - 1) % p) = true →
        cnIdx x < M ∧ cnVert (cnIdx x) = x
  | 0, _, _, hx, _, _ => by omega
  | k + 1, h, x, hx, h1, h2 => by
    unfold checkCNMapFast at h
    simp only [Bool.and_eq_true] at h
    by_cases hxk : x = k
    · subst hxk
      have h1' := h.1
      rw [h1, h2] at h1'
      simp only [and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1'
      exact h1'
    · exact checkCNMapFast_sound p M qr cnIdx cnVert k h.2 x (by omega) h1 h2

private theorem checkCNRowGo_sound (p : Nat) (qr : Nat → Bool) (cnVert : Nat → Nat) (xi rowi : Nat) :
    ∀ m, checkCNRowGo p qr cnVert xi rowi m = true →
      ∀ j < m, qr ((cnVert j + p - xi) % p) = true → rowi.testBit j = true
  | 0, _, _, hj, _ => by omega
  | m + 1, h, j, hj, hq => by
    unfold checkCNRowGo at h
    simp only [Bool.and_eq_true] at h
    by_cases hjm : j = m
    · subst hjm
      have h1 := h.1
      simp only [hq, ↓reduceIte] at h1
      exact h1
    · exact checkCNRowGo_sound p qr cnVert xi rowi m h.2 j (by omega) hq

private theorem checkCNRowFast_sound (p M : Nat) (qr : Nat → Bool) (cnVert cnRow : Nat → Nat) :
    ∀ k, checkCNRowFast p M qr cnVert cnRow k = true →
      ∀ i < k, ∀ j < M, qr ((cnVert j + p - cnVert i) % p) = true → (cnRow i).testBit j = true
  | 0, _, _, hi, _, _, _ => by omega
  | k + 1, h, i, hi, j, hj, hq => by
    unfold checkCNRowFast at h
    simp only [Bool.and_eq_true] at h
    by_cases hik : i = k
    · subst hik
      exact checkCNRowGo_sound p qr cnVert (cnVert i) (cnRow i) M h.1 j hj hq
    · exact checkCNRowFast_sound p M qr cnVert cnRow k h.2 i (by omega) j hj hq

theorem paley_noCN01_of_mask_fast (p M k : Nat) (F : PaleyField p)
    (qr : Nat → Bool) (hqr : ∀ a : Fin p, F.qr a = qr a.val)
    (cnIdx cnVert cnRow : Nat → Nat)
    (hMap : checkCNMapFast p M qr cnIdx cnVert p = true)
    (hRow : checkCNRowFast p M qr cnVert cnRow M = true)
    (hNo : NoCliqueMask cnRow k (fullMask M)) :
    ∀ g : Fin k → Fin p,
      (∀ i, F.isCN01 (g i) = true) →
      (∀ i j, i ≠ j → g i ≠ g j) →
      (∀ i j, i ≠ j → F.paleyAdj (g i) (g j) = true) →
      False := by
  have hM := checkCNMapFast_sound p M qr cnIdx cnVert p hMap
  have hR := checkCNRowFast_sound p M qr cnVert cnRow M hRow
  have hprop : ∀ x : Fin p, F.isCN01 x = true → cnIdx x.val < M ∧ cnVert (cnIdx x.val) = x.val := by
    intro x hcn
    unfold PaleyField.isCN01 at hcn
    simp only [Bool.and_eq_true, hqr] at hcn
    exact hM x.val x.isLt hcn.1 hcn.2
  intro g hcn hinj hadj
  apply hNo (fun i => cnIdx (g i).val)
  · intro i
    rw [fullMask_testBit]
    simp [(hprop (g i) (hcn i)).1]
  · intro i j hij heq
    have hi := (hprop (g i) (hcn i)).2
    have hj := (hprop (g j) (hcn j)).2
    have hval : (g i).val = (g j).val := by rw [← hi, heq, hj]
    exact hinj i j hij (Fin.ext hval)
  · intro i j hij
    have hi := hprop (g i) (hcn i)
    have hj := hprop (g j) (hcn j)
    have hq : qr (((g j).val + p - (g i).val) % p) = true := by
      have ha := hadj i j hij
      unfold PaleyField.paleyAdj at ha
      rw [hqr] at ha
      exact ha
    rw [← hi.2, ← hj.2] at hq
    exact hR (cnIdx (g i).val) hi.1 (cnIdx (g j).val) hj.1 hq

/-! ### 4. Finite Decidable XSR Embedding & Subgraph Verification -/

def checkEmbInj {m N : Nat} (emb : Fin m → Fin N) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      if i == j then true else (emb i != emb j)

theorem checkEmbInj_sound {m N : Nat} (emb : Fin m → Fin N)
    (h : checkEmbInj emb = true) : ∀ i j : Fin m, emb i = emb j → i = j := by
  intro i j heq
  by_cases hij : i = j
  · exact hij
  · exfalso
    unfold checkEmbInj at h
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hj
    exact hj heq

def checkEmbIso {nG nH m : Nat}
    (adjG : Fin nG → Fin nG → Bool) (adjH : Fin nH → Fin nH → Bool)
    (embG : Fin m → Fin nG) (embH : Fin m → Fin nH) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      adjG (embG i) (embG j) == adjH (embH i) (embH j)

theorem checkEmbIso_sound {nG nH m : Nat}
    (adjG : Fin nG → Fin nG → Bool) (adjH : Fin nH → Fin nH → Bool)
    (embG : Fin m → Fin nG) (embH : Fin m → Fin nH)
    (h : checkEmbIso adjG adjH embG embH = true) :
    ∀ i j : Fin m, adjG (embG i) (embG j) = adjH (embH i) (embH j) := by
  intro i j
  unfold checkEmbIso at h
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact eq_of_beq hj

def checkSubRow {nG m : Nat} (adjG : Fin nG → Fin nG → Bool)
    (embG : Fin m → Fin nG) (rowM : Nat → Nat) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange m).all fun j =>
      adjG (embG i) (embG j) == (rowM i.val).testBit j.val

theorem noCliqueSub_of_mask {nG m k : Nat} (adjG : Fin nG → Fin nG → Bool)
    (embG : Fin m → Fin nG) (rowM : Nat → Nat)
    (hSub : checkSubRow adjG embG rowM = true)
    (hNo : NoCliqueMask rowM k (fullMask m)) :
    ¬ HasMonoClique m k (fun i j => adjG (embG i) (embG j)) true := by
  rintro ⟨f, hfinj, hfadj⟩
  apply hNo (fun i => (f i).val)
  · intro i; rw [fullMask_testBit]; simp [(f i).isLt]
  · intro i j hij heq; exact hfinj i j hij (Fin.ext heq)
  · intro i j hij
    unfold checkSubRow at hSub
    have hi := List.all_eq_true.mp hSub (f i) (List.mem_finRange (f i))
    have hj := List.all_eq_true.mp hi (f j) (List.mem_finRange (f j))
    rw [← eq_of_beq hj]
    exact hfadj i j hij

/-! ### 5. Fast `O(p)` Pure-Kernel `PaleyField` Constructor -/

def checkPaleyProps (p : Nat) (qr : Nat → Bool) (inv sqrt : Nat → Nat) (nr : Nat) : Nat → Bool
  | 0 => true
  | x + 1 =>
    let okInv := if x == 0 then true else (inv x < p) && ((x * inv x) % p == 1)
    let okSqrt := if qr x then (x != 0) && (sqrt x < p) && ((sqrt x * sqrt x) % p == x) else true
    let okSq := if x == 0 then true else qr ((x * x) % p)
    let okNr := if x == 0 || qr x then true else qr ((nr * x) % p)
    okInv && okSqrt && okSq && okNr && checkPaleyProps p qr inv sqrt nr x

private theorem checkPaleyProps_sound (p : Nat) (qr : Nat → Bool) (inv sqrt : Nat → Nat) (nr : Nat) :
    ∀ k, checkPaleyProps p qr inv sqrt nr k = true →
      ∀ x < k,
        (x ≠ 0 → inv x < p ∧ (x * inv x) % p = 1) ∧
        (qr x = true → x ≠ 0 ∧ sqrt x < p ∧ (sqrt x * sqrt x) % p = x) ∧
        (x ≠ 0 → qr ((x * x) % p) = true) ∧
        (x ≠ 0 → qr x = false → qr ((nr * x) % p) = true)
  | 0, _, _, hx => by omega
  | k + 1, h, x, hx => by
    unfold checkPaleyProps at h
    simp only [Bool.and_eq_true] at h
    by_cases hxk : x = k
    · subst hxk
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hne
        have h1 := h.1.1.1.1
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                   decide_eq_true_eq, beq_iff_eq] at h1
        exact h1
      · intro hq
        have h2 := h.1.1.1.2
        simp only [hq, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at h2
        exact ⟨h2.1.1, h2.1.2, h2.2⟩
      · intro hne
        have h3 := h.1.1.2
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at h3
        exact h3
      · intro hne hqf
        have h4 := h.1.2
        simp only [beq_false_of_ne hne, hqf, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h4
        exact h4
    · exact checkPaleyProps_sound p qr inv sqrt nr k h.2 x (by omega)

def mkPaleyField (p : Nat) (hp : p > 2) (qr : Nat → Bool) (inv sqrt : Nat → Nat) (nr : Nat)
    (hnr_lt : nr < p) (hnr_ne0 : nr ≠ 0)
    (hqr0 : qr 0 = false) (hneg : qr (p - 1) = true) (hnr_nq : qr nr = false)
    (hprops : checkPaleyProps p qr inv sqrt nr p = true) : PaleyField p :=
  have hall := checkPaleyProps_sound p qr inv sqrt nr p hprops
  { hp := hp
    qr := fun a => qr a.val
    inv := fun a => if h : a.val = 0 then ⟨0, by omega⟩ else ⟨inv a.val, (hall a.val a.isLt).1 h |>.1⟩
    sqrt := fun a => if h : qr a.val = true then ⟨sqrt a.val, (hall a.val a.isLt).2.1 h |>.2.1⟩ else ⟨0, by omega⟩
    nr := ⟨nr, hnr_lt⟩
    hqr0 := hqr0
    hinv := fun a hne => by simp only [hne, ↓reduceDIte]; exact (hall a.val a.isLt).1 hne |>.2
    hsqrt := fun a hq => by
      simp only [hq, ↓reduceDIte]
      have h := (hall a.val a.isLt).2.1 hq
      exact ⟨h.1, h.2.2⟩
    hsq_qr := fun s hne => (hall s.val s.isLt).2.2.1 hne
    hneg_qr := hneg
    hnr_ne0 := hnr_ne0
    hnr_not_qr := hnr_nq
    hnr_flip := fun x hne hqf => (hall x.val x.isLt).2.2.2 hne hqf }

end LeapsInBounds.Proofs.RamseyTwin
