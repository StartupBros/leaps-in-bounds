import LeapsInBounds.Statements.DiskCovering
import Mathlib.Tactic

/-!
# Weighted obstructions for covering a disk with disks

Put weights `w_s ≥ 0` on finitely many points `s` of the closed unit disk. If
every disk of radius `r₀` holds total weight at most `D`, and the total weight
exceeds `n * D`, then no `n` disks of radius less than `r₀` cover the unit disk:
each point lies in one of the disks, so the total weight is at most `n * D`.
With one point per disk and `D = 1` this is the packing obstruction; weights
from a linear program do better.

Points have natural coordinates `X, Y` standing for `((X - O) / SC, (Y - O) / SC)`,
and `r₀ = p / q`. That every disk of radius `r₀` holds weight at most `D` is
checked by `chk` on squares of possible centers: for the square with center
`M` and half-side `a / SC`, a point within `r₀` of a center in the square lies
within `r₀ + ρ / SC` of `M` when `ρ² ≥ 2 a²`, and the points that pass this
integer test must weigh at most `D`, or the square is split into four.
-/

namespace LeapsInBounds.Proofs.DiskCoveringWeights

open DiskCovering

/-- A point with natural coordinates `X, Y` and weight `w`. -/
structure Pt where
  X : Nat
  Y : Nat
  w : Nat

/-- `(u - v)²` in natural numbers. -/
def dsq (u v : Nat) : Nat := if v ≤ u then (u - v) * (u - v) else (v - u) * (v - u)

/-- `q² |s - M|² < (R + q ρ)²`, with `R = p SC`. -/
def near (q R MX MY rho : Nat) (s : Pt) : Bool :=
  decide (q * q * (dsq s.X MX + dsq s.Y MY) < (R + q * rho) * (R + q * rho))

/-- Total weight. -/
def wsum (l : List Pt) : Nat := (l.map Pt.w).sum

/-- The check on the square with center `(MX, MY)`, half-side `a` and `ρ`, for
the candidate points `cand`, splitting at most `f` more times. -/
def chk (q R D : Nat) : Nat → Nat → Nat → Nat → Nat → List Pt → Bool
  | 0, MX, MY, _, rho, cand => decide (wsum (cand.filter (near q R MX MY rho)) ≤ D)
  | f + 1, MX, MY, a, rho, cand =>
    decide (wsum (cand.filter (near q R MX MY rho)) ≤ D) ||
      (decide (0 < a ∧ a % 2 = 0 ∧ a / 2 ≤ MX ∧ a / 2 ≤ MY) &&
        chk q R D f (MX - a / 2) (MY - a / 2) (a / 2) ((rho + 1) / 2)
          (cand.filter (near q R MX MY rho)) &&
        chk q R D f (MX - a / 2) (MY + a / 2) (a / 2) ((rho + 1) / 2)
          (cand.filter (near q R MX MY rho)) &&
        chk q R D f (MX + a / 2) (MY - a / 2) (a / 2) ((rho + 1) / 2)
          (cand.filter (near q R MX MY rho)) &&
        chk q R D f (MX + a / 2) (MY + a / 2) (a / 2) ((rho + 1) / 2)
          (cand.filter (near q R MX MY rho)))

/-- The point of the plane. -/
noncomputable def toPlane (SC O : ℕ) (s : Pt) : Plane :=
  !₂[((s.X : ℝ) - O) / SC, ((s.Y : ℝ) - O) / SC]

/-- The center `c` lies in the square with center `((MX - O), (MY - O)) / SC`
and half-side `a / SC`. -/
def InSq (SC O MX MY a : ℕ) (c : Plane) : Prop :=
  |c 0 * SC - ((MX : ℝ) - O)| ≤ a ∧ |c 1 * SC - ((MY : ℝ) - O)| ≤ a

/-- The points within `r₀` of `c`. -/
noncomputable def close (SC O : ℕ) (r0 : ℝ) (c : Plane) (s : Pt) : Bool :=
  decide (dist (toPlane SC O s) c < r0)

theorem dist_sq_plane (u v : Plane) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

theorem abs_sub_le_dist (u v : Plane) (i : Fin 2) : |u i - v i| ≤ dist u v := by
  have h := dist_sq_plane u v
  have h' : (u i - v i) ^ 2 ≤ dist u v ^ 2 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  rw [← sq_abs] at h'
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp h'

theorem dsq_cast (u v : ℕ) : (dsq u v : ℝ) = ((u : ℝ) - v) ^ 2 := by
  unfold dsq
  split_ifs with h
  · rw [Nat.cast_mul, Nat.cast_sub h]; ring
  · push Not at h
    rw [Nat.cast_mul, Nat.cast_sub h.le]; ring

theorem near_of_close {SC O p q : ℕ} (hSC : 0 < SC) (hq : 0 < q)
    {MX MY a rho : ℕ} (hra : 2 * a * a ≤ rho * rho)
    {c : Plane} (hc : InSq SC O MX MY a c) {s : Pt}
    (hs : close SC O ((p : ℝ) / q) c s = true) :
    near q (p * SC) MX MY rho s = true := by
  simp only [close, decide_eq_true_eq] at hs
  simp only [near, decide_eq_true_eq]
  have hSCr : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set m : Plane := !₂[((MX : ℝ) - O) / SC, ((MY : ℝ) - O) / SC]
  have hcm : dist c m ≤ (rho : ℝ) / SC := by
    have h2 := dist_sq_plane c m
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    obtain ⟨h0, h1⟩ := hc
    have e0 : (c 0 * SC - ((MX : ℝ) - O)) ^ 2 ≤ (a : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have e1 : (c 1 * SC - ((MY : ℝ) - O)) ^ 2 ≤ (a : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hra' : 2 * (a : ℝ) * a ≤ rho * rho := by exact_mod_cast hra
    have f0 : c 0 - ((MX : ℝ) - O) / SC = (c 0 * SC - ((MX : ℝ) - O)) / SC := by field_simp
    have f1 : c 1 - ((MY : ℝ) - O) / SC = (c 1 * SC - ((MY : ℝ) - O)) / SC := by field_simp
    have hsq : dist c m ^ 2 ≤ ((rho : ℝ) / SC) ^ 2 := by
      rw [h2, f0, f1, div_pow, div_pow, div_pow, ← add_div,
        div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    have hr0 : (0 : ℝ) ≤ rho / SC := div_nonneg (by positivity) hSCr.le
    exact (pow_le_pow_iff_left₀ dist_nonneg hr0 two_ne_zero).mp hsq
  have hsm : dist (toPlane SC O s) m < (p : ℝ) / q + rho / SC := by
    calc dist (toPlane SC O s) m ≤ dist (toPlane SC O s) c + dist c m := dist_triangle _ _ _
      _ < _ := by linarith
  have hsm2 : dist (toPlane SC O s) m ^ 2 < ((p : ℝ) / q + rho / SC) ^ 2 :=
    pow_lt_pow_left₀ hsm dist_nonneg two_ne_zero
  rw [dist_sq_plane] at hsm2
  simp only [toPlane, m, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hsm2
  have key : (q : ℝ) * q * (((s.X : ℝ) - MX) ^ 2 + ((s.Y : ℝ) - MY) ^ 2) <
      ((p : ℝ) * SC + q * rho) * ((p : ℝ) * SC + q * rho) := by
    have e : ((p : ℝ) / q + rho / SC) ^ 2 * ((q : ℝ) * SC) ^ 2 =
        ((p : ℝ) * SC + q * rho) * ((p : ℝ) * SC + q * rho) := by
      field_simp
    have e2 : ((((s.X : ℝ) - O) / SC - ((MX : ℝ) - O) / SC) ^ 2 +
        (((s.Y : ℝ) - O) / SC - ((MY : ℝ) - O) / SC) ^ 2) * ((q : ℝ) * SC) ^ 2 =
        (q : ℝ) * q * (((s.X : ℝ) - MX) ^ 2 + ((s.Y : ℝ) - MY) ^ 2) := by
      field_simp; ring
    rw [← e, ← e2]
    exact mul_lt_mul_of_pos_right hsm2 (by positivity)
  have : ((q * q * (dsq s.X MX + dsq s.Y MY) : ℕ) : ℝ) <
      (((p * SC + q * rho) * (p * SC + q * rho) : ℕ) : ℝ) := by
    push_cast; rw [dsq_cast, dsq_cast]; linarith
  exact_mod_cast this

theorem wsum_filter_le_of_imp {l : List Pt} {f g : Pt → Bool}
    (h : ∀ s, f s = true → g s = true) :
    wsum (l.filter f) ≤ wsum (l.filter g) :=
  ((List.monotone_filter_right l h).map Pt.w).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem wsum_le_of_sublist {l l' : List Pt} (h : List.Sublist l' l) : wsum l' ≤ wsum l :=
  (h.map Pt.w).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- A coordinate in a square of half-side `2 h` lies in one of its halves. -/
theorem half_cases {u m h : ℝ} (hu : |u - m| ≤ 2 * h) :
    |u - (m - h)| ≤ h ∨ |u - (m + h)| ≤ h := by
  rw [abs_le] at hu
  rcases le_total u m with hle | hle
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

/-- Soundness of `chk`. -/
theorem chk_sound {SC O p q D : ℕ} (hSC : 0 < SC) (hq : 0 < q) :
    ∀ (f MX MY a rho : ℕ) (cand : List Pt),
      chk q (p * SC) D f MX MY a rho cand = true → 2 * a * a ≤ rho * rho →
      ∀ c, InSq SC O MX MY a c → wsum (cand.filter (close SC O ((p : ℝ) / q) c)) ≤ D := by
  intro f
  induction f with
  | zero =>
    intro MX MY a rho cand h hra c hc
    simp only [chk, decide_eq_true_eq] at h
    exact le_trans (wsum_filter_le_of_imp fun s hs => near_of_close hSC hq hra hc hs) h
  | succ f ih =>
    intro MX MY a rho cand h hra c hc
    have hleaf : wsum (cand.filter (near q (p * SC) MX MY rho)) ≤ D →
        wsum (cand.filter (close SC O ((p : ℝ) / q) c)) ≤ D := fun h' =>
      le_trans (wsum_filter_le_of_imp fun s hs => near_of_close hSC hq hra hc hs) h'
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨⟨⟨⟨ha, ha2, hx, hy⟩, h1⟩, h2⟩, h3⟩, h4⟩
    · exact hleaf h
    have hsame : cand.filter (close SC O ((p : ℝ) / q) c) =
        (cand.filter (near q (p * SC) MX MY rho)).filter (close SC O ((p : ℝ) / q) c) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro s _
      by_cases hs : close SC O ((p : ℝ) / q) c s = true
      · simp [hs, near_of_close hSC hq hra hc hs]
      · simp [hs]
    rw [hsame]
    have hra' : 2 * (a / 2) * (a / 2) ≤ (rho + 1) / 2 * ((rho + 1) / 2) := by
      have e : a = 2 * (a / 2) := by omega
      have f : rho ≤ 2 * ((rho + 1) / 2) := by omega
      rw [e] at hra
      nlinarith
    have ea : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) := by
      have : a = 2 * (a / 2) := by omega
      exact_mod_cast this
    obtain ⟨hc0, hc1⟩ := hc
    rw [ea] at hc0 hc1
    have cs : ∀ M : ℕ, a / 2 ≤ M → (((M - a / 2 : ℕ) : ℝ) - O) = ((M : ℝ) - O) - ((a / 2 : ℕ) : ℝ) :=
      fun M hM => by rw [Nat.cast_sub hM]; ring
    have ca : ∀ M : ℕ, (((M + a / 2 : ℕ) : ℝ) - O) = ((M : ℝ) - O) + ((a / 2 : ℕ) : ℝ) :=
      fun M => by push_cast; ring
    rcases half_cases hc0 with x | x <;> rcases half_cases hc1 with y | y
    · exact ih _ _ _ _ _ h1 hra' c ⟨by rw [cs MX hx]; exact x, by rw [cs MY hy]; exact y⟩
    · exact ih _ _ _ _ _ h2 hra' c ⟨by rw [cs MX hx]; exact x, by rw [ca MY]; exact y⟩
    · exact ih _ _ _ _ _ h3 hra' c ⟨by rw [ca MX]; exact x, by rw [cs MY hy]; exact y⟩
    · exact ih _ _ _ _ _ h4 hra' c ⟨by rw [ca MX]; exact x, by rw [ca MY]; exact y⟩

/-- `chk` holds for fewer candidates. -/
theorem chk_mono {q R D : ℕ} : ∀ (f MX MY a rho : ℕ) (L L' : List Pt),
    chk q R D f MX MY a rho L = true → List.Sublist L' L → chk q R D f MX MY a rho L' = true := by
  intro f
  induction f with
  | zero =>
    intro MX MY a rho L L' h hs
    simp only [chk, decide_eq_true_eq] at h ⊢
    exact le_trans (wsum_le_of_sublist (hs.filter _)) h
  | succ f ih =>
    intro MX MY a rho L L' h hs
    have hf := hs.filter (near q R MX MY rho)
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | ⟨⟨⟨⟨ha, h1⟩, h2⟩, h3⟩, h4⟩
    · exact Or.inl (le_trans (wsum_le_of_sublist hf) h)
    · exact Or.inr ⟨⟨⟨⟨ha, ih _ _ _ _ _ _ h1 hf⟩, ih _ _ _ _ _ _ h2 hf⟩,
        ih _ _ _ _ _ _ h3 hf⟩, ih _ _ _ _ _ _ h4 hf⟩

/-- Assemble a square from its four quarters, each checked on all the points. -/
theorem chk_node {q R D f MX MY a rho h r2 xl xr yl yr : ℕ} {L : List Pt}
    (hh : 2 * h = a) (hpos : 0 < h) (hr : r2 = (rho + 1) / 2)
    (hxl : xl + h = MX) (hxr : xr = MX + h) (hyl : yl + h = MY) (hyr : yr = MY + h)
    (h1 : chk q R D f xl yl h r2 L = true) (h2 : chk q R D f xl yr h r2 L = true)
    (h3 : chk q R D f xr yl h r2 L = true) (h4 : chk q R D f xr yr h r2 L = true) :
    chk q R D (f + 1) MX MY a rho L = true := by
  have hf := List.filter_sublist (p := near q R MX MY rho) (l := L)
  have e : a / 2 = h := by omega
  subst hr hxr hyr
  simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  right
  rw [e, show MX - h = xl by omega, show MY - h = yl by omega]
  exact ⟨⟨⟨⟨⟨by omega, by omega, by omega, by omega⟩, chk_mono _ _ _ _ _ _ _ h1 hf⟩,
    chk_mono _ _ _ _ _ _ _ h2 hf⟩, chk_mono _ _ _ _ _ _ _ h3 hf⟩, chk_mono _ _ _ _ _ _ _ h4 hf⟩

/-- Far from the unit disk, a disk of radius `r₀` holds no point. -/
theorem close_false_of_far {SC O p q : ℕ} (hSC : 0 < SC) (hq : 0 < q) {A : ℕ}
    (hA : (p + q) * SC ≤ q * A) {s : Pt} (hs : dsq s.X O + dsq s.Y O ≤ SC * SC)
    {c : Plane} (hc : ¬ InSq SC O O O A c) : close SC O ((p : ℝ) / q) c s = false := by
  simp only [close, decide_eq_false_iff_not, not_lt]
  have hSCr : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsr : ((s.X : ℝ) - O) ^ 2 + ((s.Y : ℝ) - O) ^ 2 ≤ (SC : ℝ) * SC := by
    have : ((dsq s.X O + dsq s.Y O : ℕ) : ℝ) ≤ ((SC * SC : ℕ) : ℝ) := by exact_mod_cast hs
    push_cast at this; rwa [dsq_cast, dsq_cast] at this
  have hAr : ((p : ℝ) + q) * SC ≤ q * A := by exact_mod_cast hA
  have bx : |(s.X : ℝ) - O| ≤ SC := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ((s.Y : ℝ) - O)])
    hSCr.le |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  have by' : |(s.Y : ℝ) - O| ≤ SC := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ((s.X : ℝ) - O)])
    hSCr.le |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  simp only [InSq, sub_self, sub_zero, not_and_or, not_le] at hc
  have goal : ∀ i : Fin 2, (A : ℝ) < |c i * SC| → |(toPlane SC O s) i * SC| ≤ SC →
      (p : ℝ) / q ≤ dist (toPlane SC O s) c := by
    intro i hci hsi
    have h1 := abs_sub_le_dist (toPlane SC O s) c i
    have h2 : |c i * SC| - |(toPlane SC O s) i * SC| ≤ |(toPlane SC O s) i - c i| * SC := by
      rw [← abs_of_pos hSCr, ← abs_mul, abs_of_pos hSCr]
      have := abs_sub_abs_le_abs_sub (c i * SC) ((toPlane SC O s) i * SC)
      calc _ ≤ |c i * SC - (toPlane SC O s) i * SC| := this
        _ = _ := by rw [abs_sub_comm, ← sub_mul]
    have h3 : ((p : ℝ) / q) * SC ≤ dist (toPlane SC O s) c * SC := by
      have : (p : ℝ) * SC ≤ q * A - q * SC := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hqr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hSCr.le]
    exact le_of_mul_le_mul_right h3 hSCr
  have t0 : (toPlane SC O s) 0 * SC = (s.X : ℝ) - O := by simp [toPlane]; field_simp
  have t1 : (toPlane SC O s) 1 * SC = (s.Y : ℝ) - O := by simp [toPlane]; field_simp
  rcases hc with h | h
  · exact goal 0 h (by rw [t0]; exact bx)
  · exact goal 1 h (by rw [t1]; exact by')

theorem wsum_cons (s : Pt) (l : List Pt) : wsum (s :: l) = s.w + wsum l := by
  simp [wsum]

theorem wsum_le_sum_filter {n : ℕ} (f : Fin n → Pt → Bool) :
    ∀ l : List Pt, (∀ s ∈ l, ∃ i, f i s = true) →
      wsum l ≤ ∑ i, wsum (l.filter (f i)) := by
  intro l
  induction l with
  | nil => intro _; simp [wsum]
  | cons s l ih =>
    intro h
    obtain ⟨i0, hi0⟩ := h s List.mem_cons_self
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have split : ∀ i, wsum ((s :: l).filter (f i)) =
        (if f i s then s.w else 0) + wsum (l.filter (f i)) := by
      intro i
      by_cases hi : f i s = true
      · simp [hi, wsum_cons]
      · simp [hi]
    simp only [split, Finset.sum_add_distrib, wsum_cons]
    have : s.w ≤ ∑ i, (if f i s = true then s.w else 0) := by
      have := Finset.single_le_sum (f := fun i => if f i s = true then s.w else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      simpa [hi0] using this
    omega

/-- The weighted obstruction: `r(n) ≥ p / q`. -/
theorem lower_of_weights {n SC O p q D : ℕ} (hSC : 0 < SC) (hq : 0 < q)
    (pts : List Pt) (f A rho : ℕ)
    (hdisk : pts.all (fun s => decide (dsq s.X O + dsq s.Y O ≤ SC * SC)) = true)
    (htot : n * D < wsum pts)
    (hA : (p + q) * SC ≤ q * A) (hra : 2 * A * A ≤ rho * rho)
    (hcheck : chk q (p * SC) D f O O A rho pts = true) :
    RadicalLowerBound n [(p, 1)] q := by
  have hval : radical ([(p, 1)] : List (ℤ × ℕ)) q = (p : ℝ) / q := by
    simp [radical]
  rw [RadicalLowerBound, hval]
  intro r c hc
  by_contra hlt
  push Not at hlt
  have hSCr : (0 : ℝ) < SC := by exact_mod_cast hSC
  have hdisk' : ∀ s ∈ pts, dsq s.X O + dsq s.Y O ≤ SC * SC := by
    intro s hs
    have := List.all_eq_true.mp hdisk s hs
    simpa using this
  -- every disk of radius p / q holds weight at most D
  have hball : ∀ x : Plane, wsum (pts.filter (close SC O ((p : ℝ) / q) x)) ≤ D := by
    intro x
    by_cases hx : InSq SC O O O A x
    · exact chk_sound hSC hq f O O A rho pts hcheck hra x hx
    · have : pts.filter (close SC O ((p : ℝ) / q) x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs
        simp [close_false_of_far hSC hq hA (hdisk' s hs) hx]
      simp [this, wsum]
  -- every point lies in one of the n disks
  have hcov : ∀ s ∈ pts, ∃ i, close SC O ((p : ℝ) / q) (c i) s = true := by
    intro s hs
    have hmem : toPlane SC O s ∈ Metric.closedBall (0 : Plane) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h : ‖toPlane SC O s‖ ^ 2 = (((s.X : ℝ) - O) / SC) ^ 2 + (((s.Y : ℝ) - O) / SC) ^ 2 := by
        rw [← dist_zero_right, dist_sq_plane]
        simp [toPlane]
      have hs' : ((s.X : ℝ) - O) ^ 2 + ((s.Y : ℝ) - O) ^ 2 ≤ (SC : ℝ) * SC := by
        have : ((dsq s.X O + dsq s.Y O : ℕ) : ℝ) ≤ ((SC * SC : ℕ) : ℝ) := by
          exact_mod_cast hdisk' s hs
        push_cast at this; rwa [dsq_cast, dsq_cast] at this
      have : ‖toPlane SC O s‖ ^ 2 ≤ 1 ^ 2 := by
        rw [h, div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp this
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hmem)
    refine ⟨i, ?_⟩
    simp only [close, decide_eq_true_eq]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hi) hlt
  have h1 := wsum_le_sum_filter (fun i => close SC O ((p : ℝ) / q) (c i)) pts hcov
  have h2 : ∑ i, wsum (pts.filter (close SC O ((p : ℝ) / q) (c i))) ≤ ∑ _i : Fin n, D :=
    Finset.sum_le_sum fun i _ => hball (c i)
  simp at h2
  omega

end LeapsInBounds.Proofs.DiskCoveringWeights
