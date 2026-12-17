module

public import LeapsInBounds.Statements.CoveringCode
import all LeapsInBounds.Proofs.TernaryCoveringExcess
import Mathlib.Tactic

/-!
# Redistributing excess in ternary radius-one coverings

For lengths n ≥ 12 congruent to zero or two modulo three, we give
a common strengthening of the sphere arguments behind Theorems 9 and 11
of L. Habsieger (1996). We reuse the shell identities formalized in
TernaryCoveringExcess.

Write e for the number of centers covering a word, minus one, and H,T
for its two shell sums. Put P = w e + 3 H + 2 T, choosing w in {2,4}
so that P is congruent to two modulo six off the code.

* First-shell parity controls the configuration T = 1.
* An odd value e = 1 forces a large first-shell sum at some neighbor,
  unless the inequality from the second moment is tight.
* In the two critical small cases, transfer contributions along lines
  between neighbors. The total transferred in both directions agrees.
* After reversing the shell sums, every unit of e accounts for at least
  4n + 2w − 4 units of P beyond the eight per noncenter.

The two applications at lengths twelve and fourteen are at the end.
-/

namespace LeapsInBounds.Proofs.TernaryCoveringNeighborCredit
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringExcess

/-! ## Credit for excess at the first shell

We will apply Hamming sphere identities at the neighbors of a word.
-/

section
variable {n : ℕ}

private def part (x : W n) (r : ℕ) (f : W n → ℤ) (y : W n) : ℤ :=
  if hammingDist x y = r then f y else 0

private theorem sh_mono {f g : W n → ℤ} (h : ∀ z, f z ≤ g z) (r : ℕ) (x : W n) :
    sh r f x ≤ sh r g x := by
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (by unfold K; split <;> decide)

private theorem at_most_shell {f : W n → ℤ} (h : ∀ z, 0 ≤ f z) {r : ℕ} {x y : W n}
    (hxy : hammingDist x y = r) : f y ≤ sh r f x := by
  have u : K r x y * f y ≤ sh r f x := single_le_sum
    (f := fun z => K r x z * f z)
    (fun z _ => mul_nonneg (by unfold K; split <;> decide) (h z)) (mem_univ y)
  simpa [K,hxy] using u

private theorem shell_witness {f : W n → ℤ} {x : W n} {r : ℕ} (h : 0 < sh r f x) :
    ∃ z, hammingDist x z = r ∧ 0 < f z := by
  by_contra! hn
  apply (not_le.mpr h)
  apply sum_nonpos
  intro z _
  by_cases d : hammingDist x z = r
  · simpa [K,d] using hn z d
  · simp [K,d]

private theorem sh_parts (x : W n) (r s : ℕ) (f : W n → ℤ) :
    sh r (part x s f) x = if r = s then sh r f x else 0 := by
  by_cases h : r = s
  · rw [ite_eq_left h]
    exact sum_congr rfl fun y _ => by unfold K part; split_ifs <;> simp_all
  rw [ite_eq_right h]
  exact sum_eq_zero fun y _ => by unfold K part; split_ifs <;> simp_all

private theorem sh_part_le (x y : W n) (r : ℕ) (f : W n → ℤ) (hf : ∀ z, 0 ≤ f z) :
    sh 1 (part x r f) y ≤ sh r f x := by
  refine sum_le_sum fun z _ => ?_
  have := hf z
  unfold K part
  split_ifs <;> simp_all

private theorem sh_decompose {x y : W n} (hxy : hammingDist x y = 1)
    (f : W n → ℤ) (hz : f x = 0) :
    sh 1 f y = sh 1 (part x 1 f) y + sh 1 (part x 2 f) y := by
  unfold sh
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases dy : hammingDist y z = 1
  · have h : hammingDist x z ≤ 2 := by have := hammingDist_triangle x y z; omega
    rcases (show hammingDist x z = 0 ∨ hammingDist x z = 1 ∨ hammingDist x z = 2 by omega)
      with h|h|h
    · have := eq_of_hammingDist_eq_zero h
      subst z
      simp [part,hz]
    · simp [part,h]
    · simp [part,h]
  · simp [K,dy]

private theorem second_moment (hn : 1 ≤ n) (rows : Rows n)
    (f : W n → ℤ) (hf : ∀ x, 0 ≤ f x) {x : W n} (he : Even (f x + 1))
    (ev : ∀ y, Even (sh 1 f y)) :
    2 * (n:ℤ) ≤ sh 1 f x + 2 * sh 2 f x := by
  have aux : ∑ y, K 1 x y * (f x + 1) ≤ sh 1 (sh 1 f) x := by
    refine sum_le_sum fun y _ => ?_
    by_cases h : hammingDist x y = 1
    · have fxy := at_most_shell hf (show hammingDist y x = 1 by rw [hammingDist_comm,h])
      obtain ⟨k,hk⟩ := ev y
      obtain ⟨l,hl⟩ := he
      simp only [K,h,↓reduceIte,one_mul]
      omega
    · simp [K,h]
  rw [← sum_mul,row,(volumes hn).1,(expand hn rows f x).1] at aux
  linarith only [aux]

end

section
variable {n : ℕ}

private theorem one_hit {r : ℕ} {x u v : W n} {f : W n → ℤ} (hf : ∀ z, 0 ≤ f z)
    (h : sh r f x = 1) (hu : hammingDist x u = r) (hv : hammingDist x v = r)
    (pu : 0 < f u) (pv : 0 < f v) : u = v := by
  by_contra ne
  have le : ∑ z ∈ ({u,v} : Finset (W n)), K r x z * f z ≤ sh r f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      mul_nonneg (by unfold K; split <;> decide) (hf z)
  rw [h,sum_pair ne] at le
  simp only [K,hu,hv,↓reduceIte,one_mul] at le
  omega

private theorem common_count (rows : Rows n) {u v : W n} (huv : hammingDist u v = 1) :
    sh 1 (K 1 v) u = 1 := by
  have hn := hammingDist_le_card_fintype (x := u) (y := v)
  simp only [Fintype.card_fin] at hn
  have hr := (rows ⟨hammingDist u v,by omega⟩).1
  simp only [huv,↓reduceIte,one_ne_zero] at hr
  simp only [sh,ksym 1 v,gram,huv,hr,Nat.cast_one]

private theorem unique_common (rows : Rows n) {u v x z : W n}
    (huv : hammingDist u v = 1) (hux : hammingDist u x = 1)
    (hvx : hammingDist v x = 1) (huz : hammingDist u z = 1)
    (hvz : hammingDist v z = 1) : x = z := by
  have h := common_count rows huv
  exact one_hit (f := K 1 v) (fun w => by unfold K; split <;> decide) h hux huz
    (by simp [K,hvx]) (by simp [K,hvz])

end

/-! ## Lines and the first two shells

For two adjacent words there is exactly one common neighbor.
The next facts separate its contribution from the second shell.
-/

section
variable {n : ℕ}

private theorem third (rows : Rows n) {x y : W n} (xy : hammingDist x y = 1) :
    ∃ u, hammingDist x u = 1 ∧ hammingDist y u = 1 := by
  have h : sh 1 (K 1 y) x = 1 := common_count rows xy
  obtain ⟨u,xu,pu⟩ := shell_witness (show 0 < sh 1 (K 1 y) x by omega)
  exact ⟨u,xu,by unfold K at pu; split at pu <;> omega⟩

private theorem line_sum (rows : Rows n) (e : W n → ℤ) {x y u : W n}
    (xy : hammingDist x y = 1) (xu : hammingDist x u = 1)
    (yu : hammingDist y u = 1) :
    sh 1 (part x 1 e) y = e u := by
  unfold sh
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · simp [K,part,xu,yu]
  intro v _ h
  have ne : ¬(hammingDist x v = 1 ∧ hammingDist y v = 1) :=
    fun z => h (unique_common rows xy z.1 z.2 xu yu)
  unfold K part
  split_ifs <;> simp_all

private theorem center_positive {C : Finset (W n)} {u v : W n} (hu : u ∈ C) (hv : v ∈ C)
    (uv : hammingDist u v = 1) : 0 < excess (ind C) u := by
  have pos (w : W n) : 0 ≤ ind C w := by unfold ind; split <;> decide
  have t := at_most_shell pos uv
  rw [show ind C v = 1 by simp [ind,hv]] at t
  rw [excess,show ind C u = 1 by simp [ind,hu]]
  omega

private theorem double_hit {C : Finset (W n)} {x u v : W n} (hu : u ∈ C) (hv : v ∈ C)
    (hne : u ≠ v) (xu : hammingDist x u = 1) (xv : hammingDist x v = 1) :
    0 < excess (ind C) x := by
  have pos (w : W n) : 0 ≤ ind C w := by unfold ind; split <;> decide
  have le : ∑ z ∈ ({u,v} : Finset (W n)), K 1 x z * ind C z ≤ sh 1 (ind C) x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      mul_nonneg (by unfold K; split <;> decide) (pos z)
  rw [sum_pair hne] at le
  simp only [K,xu,xv,↓reduceIte,one_mul,show ind C u = 1 by simp [ind,hu],
    show ind C v = 1 by simp [ind,hv]] at le
  have := pos x
  unfold excess
  omega

private theorem d_two {x y z : W n} (xy : hammingDist x y = 1)
    (yz : hammingDist y z = 1) (ne : x ≠ z) (nt : hammingDist x z ≠ 1) :
    hammingDist x z = 2 := by
  have h := hammingDist_triangle x y z
  have nn : hammingDist x z ≠ 0 := fun t => ne (eq_of_hammingDist_eq_zero t)
  omega

/-- If a uniquely covered point has a center next to another center,
the two remaining points of that line give two units of excess at distance two. -/
private theorem crowded (rows : Rows n) {C : Finset (W n)} {x y : W n}
    (pos : ∀ z, 0 ≤ excess (ind C) z) (hx : x ∉ C) (hy : y ∈ C)
    (xy : hammingDist x y = 1) (zero : excess (ind C) x = 0)
    (py : 0 < excess (ind C) y) : sh 2 (excess (ind C)) x ≠ 1 := by
  intro one
  have p : 0 < sh 1 (ind C) y := by
    unfold excess at py
    rw [show ind C y = 1 by simp [ind,hy]] at py
    omega
  obtain ⟨v,yv,pv⟩ := shell_witness p
  have hv : v ∈ C := by unfold ind at pv; split at pv <;> tauto
  have ne : y ≠ v := by intro t; subst v; simp at yv
  have xv := d_two xy yv (fun h => hx (h.symm ▸ hv))
    (fun t => by have := double_hit hy hv ne xy t; omega)
  obtain ⟨z,yz,vz⟩ := third rows yv
  have pz := double_hit hy hv ne (by rw [hammingDist_comm,yz]) (by rw [hammingDist_comm,vz])
  have xz := d_two xy yz (fun h => by subst z; omega) (fun d => by
    have := unique_common rows yz (by rw [hammingDist_comm,xy])
      (by rw [hammingDist_comm,d]) yv (by rw [hammingDist_comm,vz])
    subst v
    simp at xv)
  have ev := center_positive hv hy (by rw [hammingDist_comm,yv])
  have hz := one_hit pos one xv xz ev pz
  subst z
  simp at vz

end

section
variable {n : ℕ}

/-- The excess at a center, or the largest even part of the excess
at a noncenter. -/
private def kept (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  if x ∈ C then e x else e x - e x % 2

private theorem kept_le {C : Finset (W n)} (e : W n → ℤ) (x : W n) : kept C e x ≤ e x := by
  unfold kept
  split <;> omega

private theorem part_pos {e : W n → ℤ} (h : ∀ u, 0 ≤ e u) (x : W n) (r : ℕ)
    (z : W n) : 0 ≤ part x r e z := by
  unfold part
  split <;> [exact h z; exact le_rfl]

private theorem local_parts (rows : Rows n)
    {C : Finset (W n)} {x : W n} (hx : x ∉ C)
    (e : W n → ℤ) (ec : e = excess (ind C))
    (pos : ∀ z, 0 ≤ e z) (zero : e x = 0) (two : sh 2 e x = 1)
    (even : ∀ y, Even (sh 1 e y)) (y : W n) (xy : hammingDist x y = 1) :
    sh 1 (part x 1 (kept C e)) y + sh 1 (part x 2 e) y ≤ sh 1 (part x 1 e) y := by
  obtain ⟨u,xu,yu⟩ := third rows xy
  have d := sh_decompose xy e zero
  obtain ⟨k,hk⟩ := even y
  have m := sh_part_le x y 2 e pos
  rw [line_sum rows _ xy xu yu,line_sum rows _ xy xu yu]
  rw [line_sum rows _ xy xu yu] at d
  unfold kept
  split
  · rename_i hu
    by_contra! h
    have hp : 0 < e u := by have := pos u; omega
    subst e
    exact crowded rows pos hx hu xu zero hp two
  · omega

/-- If the second shell contains one unit of excess, each of its two
common neighbors with the base point forces an odd excess at the
third point of the corresponding line. Sum over the first shell. -/
private theorem exceptional (hn : 1 ≤ n) (rows : Rows n)
    {C : Finset (W n)} {x : W n} (hx : x ∉ C)
    (e : W n → ℤ) (ec : e = excess (ind C)) (pos : ∀ z, 0 ≤ e z)
    (zero : e x = 0) (two : sh 2 e x = 1) (even : ∀ y, Even (sh 1 e y)) :
    sh 1 (kept C e) x + 2 ≤ sh 1 e x := by
  have le :
      sh 1 (sh 1 (part x 1 (kept C e))) x + sh 1 (sh 1 (part x 2 e)) x ≤
      sh 1 (sh 1 (part x 1 e)) x := by
    simp only [sh,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : hammingDist x y = 1
    · simp only [show K 1 x y = 1 by simp [K,h],one_mul]
      simpa only [sh,← sum_add_distrib] using local_parts rows hx e ec pos zero two even y h
    · simp [show K 1 x y = 0 by simp [K,h]]
  have f (g : W n → ℤ) : sh 1 (sh 1 (part x 1 g)) x = sh 1 g x := by
    rw [(expand hn rows _ _).1,sh_parts,sh_parts]
    simp [part]
  rw [f,f,(expand hn rows _ _).1,sh_parts,sh_parts] at le
  simpa [part,two] using le

end

/-! ## Payments at a word of excess one

We use w = 4 for lengths divisible by three and w = 2 for lengths
congruent to two. The coefficient is chosen so that the weighted sum
at every noncenter is congruent to two modulo six.
-/

section
variable {n : ℕ}

private def amount (w : ℤ) (e : W n → ℤ) (x : W n) : ℤ :=
  w * e x + 3 * sh 1 e x + 2 * sh 2 e x

private def single (C : Finset (W n)) (e : W n → ℤ) (x : W n) : Prop :=
  x ∉ C ∧ e x = 0

private instance (C : Finset (W n)) (e : W n → ℤ) (x : W n) : Decidable (single C e x) := by
  unfold single
  infer_instance

private def low (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) : Prop :=
  x ∉ C ∧ e x = 1 ∧ sh 1 e x = 0 ∧ amount w e x = 2*n + 2*w

private instance (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) :
    Decidable (low w C e x) := by
  unfold low
  infer_instance

private def special (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  if x ∉ C ∧ w = 4 ∧ e x = 1 ∧ sh 1 e x = 2 ∧ amount w e x = 2*n + 8 then 1 else 0

/-- A uniquely covered word pays its center one unit if that center has
positive excess. It pays a neighboring low word two units if the
second shell is large, or along the line through its center when
the first shell is large. -/
private def pay (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if single C e x then
    if y ∈ C ∧ 0 < e y then 1 else
    if low w C e y ∧ (3 ≤ sh 2 e x ∨ (4 ≤ sh 1 e x ∧
      ∃ c ∈ C, hammingDist x c = 1 ∧ hammingDist y c = 1)) then 2 else 0
  else 0

private def sent (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  sh 1 (pay w C e x) x

private def received (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  sh 1 (fun y => pay w C e y x) x

private theorem pay_nonneg (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x y : W n) :
    0 ≤ pay w C e x y := by
  unfold pay
  split_ifs <;> decide

private theorem balanced (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) :
    ∑ x, sent w C e x = ∑ x, received w C e x := by
  unfold sent received sh
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ksym]

private theorem big_neighbor (hn : 1 ≤ n) (rows : Rows n) (e : W n → ℤ)
    (ev : ∀ v, Even (sh 1 e v)) {y : W n} (ey : e y = 1)
    (h : 2*(n:ℤ) < sh 1 e y + 2 * sh 2 e y) :
    ∃ v, hammingDist y v = 1 ∧ 4 ≤ sh 1 e v := by
  by_contra! bad
  have t : sh 1 (sh 1 e) y ≤ ∑ v, K 1 y v * 2 := by
    refine sum_le_sum fun v _ => ?_
    by_cases d : hammingDist y v = 1
    · obtain ⟨l,hl⟩ := ev v
      have := bad v d
      simp only [K,d,↓reduceIte,one_mul]
      omega
    · simp [K,d]
  rw [← sum_mul,row,(volumes hn).1,(expand hn rows _ _).1,ey,mul_one] at t
  omega

private theorem low_income (hn : 1 ≤ n) (rows : Rows n)
    {w : ℤ} (hw : w = 2 ∨ w = 4) {C : Finset (W n)} {e : W n → ℤ}
    (ec : e = excess (ind C)) (pos : ∀ v, 0 ≤ e v)
    (ev : ∀ v, Even (sh 1 e v)) {y : W n} (hy : low w C e y) :
    2 ≤ received w C e y := by
  have ⟨out,ey,sy,ay⟩ := hy
  have sp : 2*(n:ℤ) < sh 1 e y + 2 * sh 2 e y := by
    unfold amount at ay
    rw [ey,mul_one] at ay
    omega
  obtain ⟨v,yv,hv⟩ := big_neighbor hn rows e ev ey sp
  obtain ⟨p,yp,vp⟩ := third rows yv
  have vz : e v = 0 := by have := at_most_shell pos yv; have := pos v; omega
  have pz : e p = 0 := by have := at_most_shell pos yp; have := pos p; omega
  have aux (x : W n) (d : hammingDist y x = 1) : pay w C e x y ≤ received w C e y :=
    at_most_shell (f := fun t => pay w C e t y) (fun t => pay_nonneg w C e t y) d
  by_cases pc : p ∈ C
  · have vc : v ∉ C := by
      intro h
      have h' := center_positive h pc vp
      rw [ec] at vz
      omega
    have u : ∃ c ∈ C, hammingDist v c = 1 ∧ hammingDist y c = 1 := ⟨p,pc,vp,yp⟩
    have sv : single C e v := ⟨vc,vz⟩
    simpa [pay,sv,out,hy,hv,u] using aux v yv
  · have pv : hammingDist p v = 1 := by rw [hammingDist_comm,vp]
    have py : hammingDist p y = 1 := by rw [hammingDist_comm,yp]
    have t := sh_decompose pv e pz
    rw [line_sum rows _ pv py (by rw [hammingDist_comm,yv])] at t
    have top := sh_part_le p v 2 e pos
    have large : 3 ≤ sh 2 e p := by omega
    have one : single C e p := ⟨pc,pz⟩
    simpa [pay,one,out,hy,large] using aux p yp

end

section
variable {n : ℕ}

private theorem single_center {C : Finset (W n)} {e : W n → ℤ}
    (ec : e = excess (ind C)) {x : W n} (hx : single C e x) :
    sh 1 (ind C) x = 1 := by
  have ⟨h,zero⟩ := hx
  rw [ec,excess,show ind C x = 0 by simp [ind,h]] at zero
  omega

private theorem pay_le {w : ℤ} {C : Finset (W n)} {e : W n → ℤ} (x y : W n) :
    2 * kept C e y + pay w C e x y ≤ 2 * e y + ind C y := by
  by_cases h : y ∈ C
  · simp [pay,kept,ind,low,h]
    split_ifs <;> omega
  · simp only [pay,kept,ind,low,h,false_and,↓reduceIte,not_false_eq_true,true_and]
    split_ifs <;> omega

private theorem big_shell {w : ℤ} {C : Finset (W n)} {e : W n → ℤ}
    (ec : e = excess (ind C)) {x : W n} (hx : single C e x) :
    2 * sh 1 (kept C e) x + sent w C e x ≤ 2 * sh 1 e x + 1 := by
  have h : 2 * sh 1 (kept C e) x + sent w C e x ≤ 2 * sh 1 e x + sh 1 (ind C) x := by
    unfold sent sh
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : hammingDist x y = 1
    · simp only [K,h,↓reduceIte,one_mul]
      exact pay_le _ _
    · simp [K,h]
  rwa [single_center ec hx] at h

private theorem small_shell (rows : Rows n) {w : ℤ} {C : Finset (W n)} {e : W n → ℤ}
    (ec : e = excess (ind C)) (pos : ∀ z, 0 ≤ e z)
    {x : W n} (hx : single C e x) (two : sh 2 e x = 1) :
    sent w C e x ≤ if 4 ≤ sh 1 e x then 2 else 0 := by
  have one := single_center ec hx
  obtain ⟨c,xc,pc⟩ := shell_witness (show 0 < sh 1 (ind C) x by omega)
  have f : sent w C e x ≤ ∑ y, K 1 x y *
      ((if 4 ≤ sh 1 e x then (2:ℤ) else 0) * K 1 c y) := by
    refine sum_le_sum fun y _ => ?_
    by_cases d : hammingDist x y = 1
    · have q : ¬ (y ∈ C ∧ 0 < e y) := by
        rintro ⟨hy,py⟩
        subst e
        exact crowded rows pos hx.1 hy d hx.2 py two
      have line (u : W n) (hu : u ∈ C) (xu : hammingDist x u = 1) : c = u :=
        one_hit (f := ind C) (fun z => by unfold ind; split <;> decide)
          one xc xu pc (by simp [ind,hu])
      simp only [K,d,↓reduceIte,one_mul,pay,hx,q]
      by_cases h : low w C e y ∧ (3 ≤ sh 2 e x ∨ (4 ≤ sh 1 e x ∧
          ∃ v ∈ C, hammingDist x v = 1 ∧ hammingDist y v = 1))
      · obtain ⟨_,h'|⟨u,v,hv,xv,yv⟩⟩ := h
        · omega
        have := line v hv xv
        subst v
        have cy : hammingDist c y = 1 := by rw [hammingDist_comm,yv]
        simp [cy,u]
        split <;> omega
      rw [ite_eq_right h]
      split_ifs <;> decide
    · simp [K,d]
  have g := common_count rows xc
  unfold sh at g
  simp only [← mul_left_comm (if 4 ≤ sh 1 e x then (2:ℤ) else 0) (K 1 x _)] at f
  rwa [← mul_sum,g,mul_one] at f

private theorem unique_pass (hn : 1 ≤ n) (rows : Rows n) {w : ℤ}
    {C : Finset (W n)} {e : W n → ℤ} (ec : e = excess (ind C))
    (pos : ∀ z, 0 ≤ e z) (ev : ∀ z, Even (sh 1 e z))
    {x : W n} (hx : single C e x) (div : ∃ t : ℤ, amount w e x = 6*t+2) :
    8 + 2 * sh 1 (kept C e) x + sent w C e x ≤ amount w e x := by
  obtain ⟨k,m⟩ := div
  obtain ⟨l,hl⟩ := ev x
  have de : amount w e x = 3 * sh 1 e x + 2 * sh 2 e x := by
    rw [amount,hx.2,mul_zero,zero_add]
  have h := sh_mono (kept_le (C := C) e) 1 x
  have p := positive 1 _ pos x
  have t := positive 2 _ pos x
  by_cases small : sh 2 e x = 1
  · have := exceptional hn rows hx.1 e ec pos hx.2 small ev
    have a := small_shell (w := w) rows ec pos hx small
    have z := positive 1 (kept C e) (fun y => by
      have := pos y
      unfold kept
      split <;> omega) x
    split at a <;> omega
  by_cases h0 : sh 1 e x = 0
  · have z : sent w C e x = 0 := by
      apply sum_eq_zero
      intro y _
      by_cases xy : hammingDist x y = 1
      · have u := at_most_shell pos xy
        unfold pay low
        split_ifs <;> omega
      simp [K,xy]
    omega
  have := big_shell (w := w) ec hx
  omega

end

section
variable {n : ℕ}

private def Rates (n : ℕ) (w : ℤ) : Prop :=
  ∃ k : ℤ, (w = 4 ∧ (n:ℤ) = 3*k) ∨ (w = 2 ∧ (n:ℤ) = 3*k + 2)

private theorem rate_values {w : ℤ} (hw : Rates n w) : w = 2 ∨ w = 4 := by
  obtain ⟨_,h⟩ := hw
  tauto

private def extra (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  if x ∉ C ∧ e x = 1 then
    2*(n:ℤ) + 2*w - 6 - sh 1 e x - if low w C e x then 2 else 0
  else 0

private theorem amount_congr (hn : 1 ≤ n) (rows : Rows n) {w : ℤ} (r : Rates n w)
    {C : Finset (W n)} {e : W n → ℤ} (ec : e = excess (ind C))
    {x : W n} (hx : x ∉ C) : ∃ t : ℤ, amount w e x = 6*t + 2 := by
  have ax : ind C x = 0 := by simp [ind,hx]
  obtain ⟨v₁,v₂⟩ := volumes hn
  have ex : e x = sh 1 (ind C) x - 1 := by rw [ec,excess,ax,zero_add]
  obtain ⟨s,t⟩ := ex_eqs hn rows v₁ v₂ (ind C) x
  rw [← ec,ax] at s
  rw [← ec] at t
  obtain ⟨k,⟨rfl,hk⟩|⟨rfl,hk⟩⟩ := r
  · refine ⟨(1+2*k)*sh 1 (ind C) x + 2*sh 2 (ind C) x +
      sh 3 (ind C) x - 6*k^2-k-1,?_⟩
    unfold amount
    rw [ex,s,t,hk]
    ring
  · refine ⟨(2+2*k)*sh 1 (ind C) x + 2*sh 2 (ind C) x +
      sh 3 (ind C) x - 6*k^2-9*k-4,?_⟩
    unfold amount
    rw [ex,s,t,hk]
    ring

private theorem pass_local (hn : 1 ≤ n) (rows : Rows n) {w : ℤ} (r : Rates n w)
    {C : Finset (W n)} {e : W n → ℤ} (ec : e = excess (ind C))
    (pos : ∀ z, 0 ≤ e z) (ev : ∀ z, Even (sh 1 e z))
    (x : W n) (hx : x ∉ C) :
    8 + 2 * sh 1 (kept C e) x - 2 * (special w C e x * sh 1 (kept C e) x) +
      extra w C e x + sent w C e x ≤ amount w e x := by
  have m := amount_congr hn rows r ec hx
  have b := sh_mono (kept_le (C := C) e) 1 x
  have h := positive 1 _ pos x
  have t := positive 2 _ pos x
  have v := pos x
  by_cases zero : e x = 0
  · simp only [special,extra,zero,zero_ne_one,false_and,and_false,↓reduceIte,zero_mul,
      mul_zero,sub_zero,add_zero]
    exact unique_pass hn rows ec pos ev ⟨hx,zero⟩ m
  have ns : ¬single C e x := by simp [single,zero]
  have sent_zero : sent w C e x = 0 := by simp [sent,sh,pay,ns]
  rw [sent_zero,add_zero]
  obtain ⟨a,ha⟩ := m
  obtain ⟨v',hv⟩ := ev x
  obtain ⟨k,hk⟩ := r
  have defn : amount w e x = w * e x + 3 * sh 1 e x + 2 * sh 2 e x := rfl
  by_cases one : e x = 1
  · have := second_moment hn rows e pos (show Even (e x + 1) by rw [one]; exact ⟨1,rfl⟩) ev
    rw [one,mul_one] at defn
    simp only [special,extra,low,hx,not_false_eq_true,one,true_and]
    rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩ <;> split_ifs <;>
      simp only [zero_mul,one_mul,mul_zero,sub_zero] <;> omega
  simp only [special,extra,one,false_and,and_false,↓reduceIte,zero_mul,mul_zero,sub_zero,
    add_zero]
  rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

end

section
variable {n : ℕ}

/-- Equality in the odd-excess estimate forces every neighboring
first-shell sum to be two. -/
private theorem special_adjacent (hn : 1 ≤ n) (rows : Rows n)
    (w : ℤ) (C : Finset (W n)) (e : W n → ℤ)
    (pe : ∀ z, 0 ≤ e z) (ev : ∀ z, Even (sh 1 e z)) {x y : W n}
    (xy : hammingDist x y = 1) (hy : 0 < special w C e y) :
    e x ≤ 2 ∧ sh 1 e x = 2 := by
  unfold special at hy
  split at hy
  · rename_i h
    obtain ⟨_,rfl,ey,sy,p⟩ := h
    unfold amount at p
    rw [ey,sy] at p
    have yx : hammingDist y x = 1 := by rw [hammingDist_comm,xy]
    have low (u : W n) (d : hammingDist y u = 1) : 2 ≤ sh 1 e u := by
      have := at_most_shell pe (show hammingDist u y = 1 by rw [hammingDist_comm,d])
      obtain ⟨k,hk⟩ := ev u
      omega
    have z : ∑ u, K 1 y u * (sh 1 e u - 2) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      change sh 1 (sh 1 e) y - (∑ u, K 1 y u * 2) = 0
      rw [← sum_mul,row,(volumes hn).1,(expand hn rows _ _).1,ey,sy]
      omega
    have r : K 1 y x * (sh 1 e x - 2) ≤ ∑ u, K 1 y u * (sh 1 e u - 2) := by
      refine single_le_sum (f := fun u => K 1 y u * (sh 1 e u - 2)) ?_ (mem_univ x)
      intro u _
      by_cases d : hammingDist y u = 1
      · have := low u d
        simp [K,d]
        omega
      · simp [K,d]
    rw [z,show K 1 y x = 1 by simp [K,yx],one_mul] at r
    have t := low x yx
    have := at_most_shell pe yx
    omega
  · omega

private theorem special_bounds (hn : 1 ≤ n) (rows : Rows n) {C : Finset (W n)} {e : W n → ℤ}
    (pe : ∀ z, 0 ≤ e z) (ev : ∀ z, Even (sh 1 e z)) (w : ℤ) (x : W n) :
    sh 1 (special w C e) x = 0 ∨
      e x ≤ 2 ∧ sh 1 e x = 2 ∧ sh 1 (special w C e) x ≤ 2 := by
  by_cases q : sh 1 (special w C e) x = 0
  · exact .inl q
  have u : 0 ≤ sh 1 (special w C e) x := positive _ _ (fun y => by
    unfold special
    split <;> decide) _
  obtain ⟨y,yx,p⟩ := shell_witness (show 0 < sh 1 (special w C e) x by omega)
  obtain ⟨a,b⟩ := special_adjacent hn rows w C e pe ev yx p
  have t : sh 1 (special w C e) x ≤ sh 1 e x := by
    apply sh_mono
    intro z
    have := pe z
    unfold special
    split <;> omega
  exact .inr ⟨a,b,by omega⟩

private theorem center_income (hn : 1 ≤ n) {w : ℤ} {C : Finset (W n)} {e : W n → ℤ}
    (pe : ∀ z, 0 ≤ e z) {x : W n} (hx : x ∈ C) (pos : 0 < e x) :
    2*(n:ℤ) ≤ sh 1 (ind C) x + sh 1 e x + received w C e x := by
  have h : ∑ y, K 1 x y ≤
      ∑ y, (K 1 x y * ind C y + K 1 x y * e y + K 1 x y * pay w C e y x) := by
    refine sum_le_sum fun y _ => ?_
    by_cases d : hammingDist x y = 1
    · simp only [K,d,↓reduceIte,one_mul]
      have py := pe y
      by_cases hy : y ∈ C
      · simp [pay,single,hy,ind,py]
      · by_cases zero : e y = 0
        · simp [pay,single,hy,ind,zero,hx,pos]
        · simp [pay,single,hy,ind,zero]
          omega
    · simp [K,d]
  rw [row,(volumes hn).1,sum_add_distrib,sum_add_distrib] at h
  exact h

end

section
variable {n : ℕ}

/-- The price at a word after summing the contributions of the centers. -/
private theorem credit (hn : 12 ≤ n) (rows : Rows n) {w : ℤ} (r : Rates n w)
    {C : Finset (W n)} {e : W n → ℤ} (ec : e = excess (ind C))
    (pe : ∀ z, 0 ≤ e z) (ev : ∀ z, Even (sh 1 e z)) (x : W n)
    (eq : sh 1 e x = 2*((n:ℤ)*ind C x + sh 1 (ind C) x + sh 2 (ind C) x - n)) :
    (4*(n:ℤ)+2*w-4)*e x ≤ e x * amount w (ind C) x +
      kept C e x * (4*n - 2*sh 1 (ind C) x - 2*sh 1 (special w C e) x) +
        extra w C e x + received w C e x := by
  have hw := rate_values r
  have hn' : 1 ≤ n := by omega
  have nn : (12:ℤ) ≤ n := by exact_mod_cast hn
  have ep := pe x
  have se := positive 1 _ pe x
  have pos (z : W n) : 0 ≤ ind C z := by unfold ind; split <;> decide
  have one := positive 1 _ pos x
  have two := positive 2 _ pos x
  have k := special_bounds (C := C) hn' rows pe ev w x
  have income : 0 ≤ received w C e x :=
    positive 1 _ (fun y => pay_nonneg w C e y x) x
  have de : e x = ind C x + sh 1 (ind C) x - 1 := by rw [ec]; rfl
  by_cases solo : x ∉ C ∧ e x = 1
  · have ax : ind C x = 0 := by simp [ind,solo.1]
    rw [ax,mul_zero] at eq
    have b : kept C e x = 0 := by simp [kept,solo.1,solo.2]
    rw [extra,ite_eq_left solo,amount,b,ax,mul_zero,zero_mul,add_zero,solo.2,mul_one,one_mul]
    split
    · rename_i h
      have := low_income hn' rows hw ec pe ev h
      omega
    omega
  rw [extra,ite_eq_right solo,add_zero]
  by_cases hx : x ∈ C
  · have ax : ind C x = 1 := by simp [ind,hx]
    rw [ax,mul_one] at eq
    rw [kept,ite_eq_left hx,← mul_add,amount,ax,mul_one,mul_comm _ (e x)]
    by_cases zero : sh 1 (special w C e) x = 0
    · apply le_add_of_le_of_nonneg _ income
      apply mul_le_mul_of_nonneg_left _ ep
      omega
    by_cases z : e x = 0
    · simpa [z] using income
    have h := center_income (w := w) hn' pe hx (by omega)
    have ee : e x = 1 := by omega
    rw [ee,one_mul,one_mul]
    omega
  have ax : ind C x = 0 := by simp [ind,hx]
  rw [ax,mul_zero] at eq
  apply le_add_of_le_of_nonneg _ income
  rw [kept,ite_eq_right hx,amount,ax,mul_zero,zero_add]
  by_cases h : e x % 2 = 0
  · rw [h,sub_zero,← mul_add,mul_comm _ (e x)]
    apply mul_le_mul_of_nonneg_left _ ep
    omega
  have odd : e x % 2 = 1 := by omega
  have ne : e x ≠ 1 := fun u => solo ⟨hx,u⟩
  have d : 3 ≤ e x := by omega
  have zero : sh 1 (special w C e) x = 0 := by omega
  rw [odd,zero,mul_zero,sub_zero]
  have f : 12 ≤ sh 1 (ind C) x + 2 * sh 2 (ind C) x := by omega
  have prod := mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr f)
  have price : 4*n - 2*sh 1 (ind C) x ≤
      2 * (sh 1 (ind C) x + 2 * sh 2 (ind C) x) := by omega
  rcases hw with rfl|rfl <;> linarith only [prod,f,price,d]

end

/-! ## Summing over the space -/

private theorem estimate {n : ℕ} (hn : 12 ≤ n) {w : ℤ} (hw : Rates n w)
    (C : Finset (Fin n → Fin 3)) (hc : IsCovering 1 C) :
    8*((3:ℤ)^n - C.card) ≤ (4*(n:ℤ)^2-2*n-w+4)*((2*n+1 : ℤ)*C.card - 3^n) := by
  obtain ⟨v₁,v₂⟩ := volumes (n := n) (by omega)
  have rows := rows_all n
  let a := ind C
  let e := excess a
  let b := kept C e
  let p := special w C e
  let r := extra w C e
  have epos (x : W n) : 0 ≤ e x := ex_nonneg C hc x
  have eqs := ex_eqs (n := n) (by omega) rows v₁ v₂ a
  have even (x : W n) : Even (sh 1 e x) := ⟨_,(eqs x).1.trans (two_mul _)⟩
  have lower (x : W n) : 8*(1-a x) + a x * amount w e x +
      (2 * sh 1 b x - 2 * (a x * sh 1 b x) - 2 * (p x * sh 1 b x) + r x + sent w C e x) ≤
        amount w e x := by
    by_cases hx : x ∈ C
    · have ax : a x = 1 := by simp [a,ind,hx]
      have px : p x = 0 := by simp [p,special,hx]
      have rx : r x = 0 := by simp [r,extra,hx]
      have sx : sent w C e x = 0 := by simp [sent,sh,pay,single,hx]
      rw [ax,px,rx,sx]
      ring_nf
      exact le_rfl
    · have ax : a x = 0 := by simp [a,ind,hx]
      rw [ax]
      have aux : 8 + 2 * sh 1 b x - 2 * (p x * sh 1 b x) + r x + sent w C e x ≤ amount w e x :=
        pass_local (by omega) rows hw rfl epos even x hx
      linarith only [aux]
  have weighted : (∑ x, a x * amount w e x) = ∑ x, e x * amount w a x := by
    have same : (∑ x, a x * e x) = ∑ x, e x * a x := sum_congr rfl fun x _ => mul_comm _ _
    unfold amount
    simp only [mul_add,mul_left_comm (a _) w,mul_left_comm (a _) (3:ℤ),
      mul_left_comm (a _) (2:ℤ),mul_left_comm (e _) w,mul_left_comm (e _) (3:ℤ),
      mul_left_comm (e _) (2:ℤ),sum_add_distrib,← mul_sum,adjoint 1 a e,adjoint 2 a e,same]
  have credits : (4*(n:ℤ)+2*w-4)*(∑ x, e x) ≤ (∑ x, e x * amount w a x) +
      (2*n:ℤ)*2*(∑ x, b x) - 2 * (∑ x, b x * sh 1 a x) -
        2 * (∑ x, b x * sh 1 p x) + (∑ x, r x) + (∑ x, received w C e x) := by
    have t (x : W n) : (4*(n:ℤ)+2*w-4)*e x ≤
        e x * amount w a x + b x * (4*n-2*sh 1 a x-2*sh 1 p x) + r x + received w C e x :=
      credit hn rows hw rfl epos even x (eqs x).1
    have v := sum_le_sum (s := univ) (fun x _ => t x)
    simp only [mul_sub,mul_left_comm (b _) (2:ℤ),mul_comm (b _) (4*n:ℤ),
      sum_add_distrib,sum_sub_distrib,← mul_sum] at v
    linarith only [v]
  have sum_a : ∑ x, a x = (C.card:ℤ) := by
    simp [a,ind]
  have total : ∑ x, e x = (2*n+1:ℤ)*C.card - 3^n := by
    simp only [e,excess,sum_sub_distrib,sum_add_distrib,sum_sh,v₁,sum_a]
    simp [W,Word3]; ring
  have pop : ∑ _x : W n, (1:ℤ) = 3^n := by simp [W,Word3]
  have phi_total : ∑ x, amount w e x = (4*(n:ℤ)^2+2*n+w)*∑ x, e x := by
    simp only [amount,sum_add_distrib,← mul_sum,sum_sh,v₁,v₂]; ring
  have lo := sum_le_sum (s := univ) (fun x _ => lower x)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,pop,sum_a,weighted,phi_total,
    adjoint 1 a b,adjoint 1 p b,sum_sh,v₁,balanced w C e] at lo
  rw [← total]
  linarith only [lo,credits]

/-- A bound for ternary lengths divisible by three. -/
public theorem neighboring_multiple_three {n : ℕ} (hn : 12 ≤ n) (hm : 3 ∣ n)
    (C : Finset (Fin n → Fin 3)) (hc : IsCovering 1 C) :
    8*((3:ℤ)^n - C.card) ≤ (4*(n:ℤ)^2-2*n)*((2*n+1 : ℤ)*C.card - 3^n) := by
  obtain ⟨k,hk⟩ := hm
  have h : Rates n 4 := ⟨k,.inl ⟨rfl,by exact_mod_cast hk⟩⟩
  simpa only [sub_add_cancel] using estimate hn h C hc

/-- A bound for ternary lengths congruent to two modulo three. -/
public theorem neighboring_two_mod_three {n : ℕ} (hn : 12 ≤ n) (hm : n % 3 = 2)
    (C : Finset (Fin n → Fin 3)) (hc : IsCovering 1 C) :
    8*((3:ℤ)^n - C.card) ≤ (4*(n:ℤ)^2-2*n+2)*((2*n+1 : ℤ)*C.card - 3^n) := by
  have h : Rates n 2 := ⟨(n/3 : ℕ),.inr ⟨rfl,by
    exact_mod_cast (show n = 3*(n/3)+2 by omega)⟩⟩
  linarith only [estimate hn h C hc]

/-- Twelve ternary coordinates, radius one. -/
public theorem neighboring_12_1 : LowerBound 3 12 1 21554 := by
  intro C hc
  have h := neighboring_multiple_three (n := 12) (by decide) (by decide) C hc
  norm_num at h
  omega

/-- Fourteen ternary coordinates, radius one. -/
public theorem neighboring_14_1 : LowerBound 3 14 1 166611 := by
  intro C hc
  have h := neighboring_two_mod_three (n := 14) (by decide) (by decide) C hc
  norm_num at h
  omega

end LeapsInBounds.Proofs.TernaryCoveringNeighborCredit
