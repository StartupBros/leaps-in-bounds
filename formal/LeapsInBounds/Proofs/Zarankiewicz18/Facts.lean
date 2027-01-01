import LeapsInBounds.Proofs.Zarankiewicz18.Search

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! Generic facts that turn kernel evaluations on tables into the hypotheses of `search_cap`. -/
namespace Karp
open Z18 Z18Eq196 Z18Eq196.Rect

def layer (k s : Nat) : List Nat := (List.range (2^k)).filter fun x => Nat.beq (bits k x) s

theorem mem_layer {k s x : Nat} : x ∈ layer k s ↔ x < 2^k ∧ bits k x = s := by
  simp [layer]

/-- Rows of size at least 7, largest key first. -/
def heavyList (k : Nat) : List Nat := (List.range (k-6)).flatMap fun i => (layer k (7+i)).reverse

theorem mem_heavy {k x : Nat} (hx : x < 2^k) (h : 7 ≤ bits k x) : x ∈ heavyList k := by
  have := Quad.bits_le k x
  refine List.mem_flatMap.mpr ⟨bits k x - 7, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_reverse, mem_layer]; exact ⟨hx, by omega⟩

theorem heavy_lt {k x : Nat} (h : x ∈ heavyList k) : x < 2^k := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  exact (mem_layer.mp (List.mem_reverse.mp h)).1

def desc (k : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::r => Nat.blt (key k y) (key k x) && desc k (y::r)

theorem desc_sound {k : Nat} : ∀ l : List Nat, desc k l = true → l.Pairwise fun x y => key k y < key k x := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons x l ih =>
    cases l with
    | nil => intro _; exact List.pairwise_singleton _ _
    | cons y r =>
      intro h
      simp only [desc, Bool.and_eq_true] at h
      have a : key k y < key k x := Nat.le_of_ble_eq_true h.1
      have b := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, b⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact a
      · exact Nat.lt_trans ((List.pairwise_cons.mp b).1 z hz) a

def tabOk (B k : Nat) (fs ps : List Nat) (P R H X g : Nat) : Bool :=
  Nat.beq P (2^B * pack B fs) && Nat.beq R (2^B * ones B ps.length) && Nat.beq H (Nat.mul R (2^g)) && Nat.beq X (2^k * pack k ps)

theorem tabOk_sound {sg : Nat → Nat} {q k P R H X : Nat} {ps : List Nat} (h : tabOk (q+1) k (ps.map sg) ps P R H X q = true)
    (s : ∀ x ∈ ps, sg x < 2^q) (f : ∀ x ∈ ps, x < 2^k) : Holds sg q k ps P R H X := by
  simp only [tabOk, Bool.and_eq_true] at h
  have r := Nat.eq_of_beq_eq_true h.1.1.2
  refine ⟨Nat.eq_of_beq_eq_true h.1.1.1, r, ?_, Nat.eq_of_beq_eq_true h.2, s, f⟩
  have e := Nat.eq_of_beq_eq_true h.1.2
  rw [r] at e; rw [e]; exact Nat.mul_assoc _ _ _

def poolOk (sg : Nat → Nat) (q k e : Nat) (p : Pool) : Bool :=
  tabOk (q+1) k ((layer k (6-e)).map sg) (layer k (6-e)) p.P p.R p.H p.X q && Nat.beq p.n (layer k (6-e)).length

def chainOk (sg : Nat → Nat) (q k : Nat) : List Pool → Nat → Bool
  | [], e => Nat.beq e 7
  | p::r, e => poolOk sg q k e p && chainOk sg q k r (e+1)

theorem chainOk_sound {sg : Nat → Nat} {q k : Nat} (s : ∀ x, sg x < 2^q) : ∀ ps e, chainOk sg q k ps e = true → Chain sg q k ps e := by
  intro ps
  induction ps with
  | nil => intro e h; have := Nat.eq_of_beq_eq_true h; show 7 ≤ e; omega
  | cons p r ih =>
    intro e h
    simp only [chainOk, poolOk, Bool.and_eq_true] at h
    have c := ih (e+1) h.2
    have le : e ≤ 6 := by
      have aux : ∀ (ps : List Pool) e, chainOk sg q k ps e = true → e ≤ 7 := by
        intro ps; induction ps with
        | nil => intro e h; have := Nat.eq_of_beq_eq_true h; omega
        | cons p r ih => intro e h; simp only [chainOk, Bool.and_eq_true] at h; have := ih _ h.2; omega
      have := aux r (e+1) h.2; omega
    refine ⟨⟨layer k (6-e), tabOk_sound h.1.1 (fun x _ => s x) (fun x hx => (mem_layer.mp hx).1), Nat.eq_of_beq_eq_true h.1.2, ?_, ?_⟩, c⟩
    · intro x hx; have := (mem_layer.mp hx).2; omega
    · intro x hx b; exact mem_layer.mpr ⟨hx, by omega⟩

theorem hsig_lt {sg : Nat → Nat} {q k x : Nat} (s : sg x < 2^q) (hx : x < 2^k) (hk : 1 ≤ k) : hsig sg q k x < 2^(q+k-1) := by
  have b : bad k x < 2^(k-1) := by
    apply Nat.lt_of_le_of_lt (Nat.and_le_left : (x >>> 1) &&& _ ≤ x >>> 1)
    rw [Nat.shiftRight_eq_div_pow]
    have e : 2^k = 2 * 2^(k-1) := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have e : 2^(q+k-1) = 2^q * 2^(k-1) := by rw [← Nat.pow_add]; congr 1; omega
  have := Nat.mul_le_mul_left (2^q) b
  rw [Nat.succ_eq_add_one, Nat.mul_succ] at this
  unfold hsig; rw [e]; omega

/-- `p` holds on `n` numbers starting from `s`. -/
noncomputable def upto (p : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih s => force s fun s => cond (p s) (ih (Nat.succ s)) false)

theorem upto_sound {p : Nat → Bool} : ∀ n s, upto p n s = true → ∀ f, s ≤ f → f < s + n → p f = true := by
  intro n
  induction n with
  | zero => intro s _ f a b; omega
  | succ n ih =>
    intro s h f a b
    have h : force s (fun s => cond (p s) (upto p n (Nat.succ s)) false) = true := h
    rw [force_eq] at h
    obtain ⟨h1, h2⟩ := cond_and h
    by_cases e : f = s
    · rw [e]; exact h1
    · exact ih (s+1) h2 f (by omega) (by omega)

/-- The columns outside a core. -/
theorem split_cols {c : List I} (nc : c.Nodup) : ∃ os : List I, (c ++ os).Perm ids ∧ (c ++ os).Nodup := by
  obtain ⟨l', p1, s1⟩ := List.subperm_of_subset nc (fun i _ => allIds i : c ⊆ ids)
  obtain ⟨m, hm⟩ := s1.exists_perm_append
  have p := (hm.trans (p1.append_right m)).symm
  exact ⟨m, p, p.symm.nodup distinct⟩
end Karp
end LeapsInBounds.Proofs.Zarankiewicz18
