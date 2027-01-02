import LeapsInBounds.Proofs.Zarankiewicz17.Base17

namespace LeapsInBounds.Proofs.Zarankiewicz17
/-!
Degree reduction with general weights. For a table `g d c + g c d = 2 off`, the line
scores `sum over ones of g (degree) (crossing degree)` add up to `2 off W` over all 36
lines. So not every line can score above its share. `scan` checks a line over all
possible lists of crossing degrees that respect the given caps.
-/
namespace Karp
open Z17 Z17Core

theorem below (n : Nat) (no : ∀ M : Square, Free M → weight M = n+1 → False) (M : Square)
    (h : RectangleFree M) : weight M ≤ n := by
  by_cases low : weight M ≤ n
  · exact low
  by_cases eq : weight M = n+1
  · exact (no M (fromSquare h) eq).elim
  have hit : ∃ i j, M i j = true := by
    apply Classical.byContradiction
    intro hn
    have empty : M = fun _ _ => false := by
      funext i j
      cases v : M i j with
      | false => rfl
      | true => exact False.elim (hn ⟨i,j,v⟩)
    have : weight M = 0 := by rw [empty]; decide
    omega
  obtain ⟨a,b,v⟩ := hit
  have w := eraseWeight M a b v
  have smaller := below n no (erase M a b) (down h (by
    intro i j hij
    exact (Bool.and_eq_true _ _ |>.mp hij).1))
  omega
termination_by weight M
decreasing_by omega

/-- Degrees are chosen in decreasing order: `r` more, each at most `c`, `s` and `v` so far. -/
def scan (g mn cap : List Nat) (goal d : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f+1, c, r, s, v =>
    cond (Nat.blt goal (Nat.add v (Nat.mul r (mn.getD c 0)))) true
    (match r with
    | 0 => false
    | r'+1 =>
      cond (cond (Nat.blt (cap.getD (Nat.sub d r') 0) (Nat.add s c)) true
          (scan g mn cap goal d f c r' (Nat.add s c) (Nat.add v (g.getD c 0))))
        (match c with
        | 0 => true
        | c'+1 => scan g mn cap goal d f c' (r'+1) s v) false)

theorem scan_sound {g mn cap : List Nat} {goal d : Nat}
    (hmn : ∀ c ≤ 17, ∀ c' ≤ c, mn.getD c 0 ≤ g.getD c' 0) :
    ∀ f c r s v, c ≤ 17 → r ≤ d → scan g mn cap goal d f c r s v = true →
    ∀ ys : List Nat, ys.length = r → ys.Pairwise (fun a b => b ≤ a) → (∀ y ∈ ys, y ≤ c) →
      (∀ k, 1 ≤ k → k ≤ r → s + (ys.take k).sum ≤ cap.getD (d - r + k) 0) →
      goal < v + (ys.map (fun y => g.getD y 0)).sum := by
  intro f
  induction f with
  | zero => intro c r s v _ _ h; simp [scan] at h
  | succ f ih =>
    intro c r s v hc hr h ys len sorted le caps
    have low : ys.length * mn.getD c 0 ≤ (ys.map (fun y => g.getD y 0)).sum := by
      clear len sorted caps h
      induction ys with
      | nil => simp
      | cons y ys ih =>
        have a := ih (fun z hz => le z (by simp [hz]))
        have b := hmn c hc y (le y (by simp))
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]; omega
    rw [scan.eq_def] at h; simp only at h
    cases e : Nat.blt goal (Nat.add v (Nat.mul r (mn.getD c 0))) with
    | true =>
      have e : goal + 1 ≤ v + r * mn.getD c 0 := Nat.le_of_ble_eq_true e
      rw [len] at low; omega
    | false =>
      rw [e, cond_false] at h
      cases r with
      | zero => simp at h
      | succ r =>
        try simp only at h
        cases e1 : cond (Nat.blt (cap.getD (Nat.sub d r) 0) (Nat.add s c)) true
          (scan g mn cap goal d f c r (Nat.add s c) (Nat.add v (g.getD c 0))) with
        | false => rw [e1] at h; simp at h
        | true =>
          rw [e1, cond_true] at h
          cases ys with
          | nil => simp at len
          | cons y ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at len
            have sy := List.pairwise_cons.mp sorted
            by_cases eq : y = c
            · subst y
              have c1 := caps 1 (by omega) (by omega)
              have i1 : d - (r+1) + 1 = d - r := by omega
              rw [i1] at c1
              simp at c1
              cases e2 : Nat.blt (cap.getD (Nat.sub d r) 0) (Nat.add s c) with
              | true =>
                have e2 : cap.getD (d - r) 0 + 1 ≤ s + c := Nat.le_of_ble_eq_true e2
                simp at e2; omega
              | false =>
                rw [e2, cond_false] at e1
                have := ih c r (s+c) (v + g.getD c 0) hc (by omega) e1 ys len sy.2
                  (fun z hz => sy.1 z hz) (by
                    intro k k1 k2
                    have := caps (k+1) (by omega) (by omega)
                    rw [show d - (r+1) + (k+1) = d - r + k by omega] at this
                    simp only [List.take_succ_cons, List.sum_cons] at this
                    omega)
                simp only [List.map_cons, List.sum_cons]; omega
            · have lt : y < c := by have := le y (by simp); omega
              cases c with
              | zero => omega
              | succ c =>
                exact ih c (r+1) s v (by omega) hr h (y::ys) (by simp [len]) sorted (by
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz
                  · omega
                  · have := sy.1 z hz; omega) caps

def entry (g : List (List Nat)) (d c : Nat) : Nat := (g.getD d []).getD c 0

def line (g : List (List Nat)) (M : Square) (i : I) : Nat :=
  ((ids.filter (M i)).map fun j => entry g (deg M i) (deg (tr M) j)).sum

theorem deg_le (M : Square) (i : I) : deg M i ≤ 17 := by
  have := List.length_filter_le (M i) ids
  simpa [deg, ids] using this

theorem pairSum (l : List I) (p : I → Bool) (a b : I → Nat) (t : Nat) (h : ∀ j, a j + b j = t) :
    (l.map fun j => if p j then a j else 0).sum + (l.map fun j => if p j then b j else 0).sum =
    (l.filter p).length * t := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have := h j
    cases e : p j
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, e]; simpa using ih
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, e, if_true, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem mulSum (l : List I) (f : I → Nat) (t : Nat) :
    (l.map fun i => f i * t).sum = (l.map f).sum * t := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem total (g : List (List Nat)) (off : Nat)
    (anti : ∀ d ≤ 17, ∀ c ≤ 17, entry g d c + entry g c d = 2*off) (M : Square) :
    (ids.map (line g M)).sum + (ids.map (line g (tr M))).sum = weight M * (2*off) := by
  have a : (ids.map (line g M)).sum =
      (ids.map fun i => (ids.map fun j => if M i j then entry g (deg M i) (deg (tr M) j) else 0).sum).sum :=
    congrArg List.sum (List.map_congr_left fun i _ => filterSum _ _ _)
  have b : (ids.map (line g (tr M))).sum =
      (ids.map fun i => (ids.map fun j => if M i j then entry g (deg (tr M) j) (deg M i) else 0).sum).sum := by
    rw [swapSum ids ids]
    exact congrArg List.sum (List.map_congr_left fun i _ => filterSum _ _ _)
  have c : ∀ i : I, (ids.map fun j => if M i j then entry g (deg M i) (deg (tr M) j) else 0).sum +
      (ids.map fun j => if M i j then entry g (deg (tr M) j) (deg M i) else 0).sum = deg M i * (2*off) :=
    fun i => pairSum ids (M i) _ _ _ (fun j => anti _ (deg_le M i) _ (deg_le (tr M) j))
  have w : weight M = (ids.map (deg M)).sum := rfl
  rw [a, b, ← addSum, List.map_congr_left (fun i _ => c i), mulSum, w]

/-- Caps on every set of crossing lines, by degree of the line and size of the set. -/
def Capped (cap : List (List Nat)) (M : Square) : Prop :=
  ∀ (i : I) (c : List I), c.Nodup → (∀ j ∈ c, M i j = true) → 1 ≤ c.length →
    (c.map (deg (tr M))).sum ≤ entry cap (deg M i) c.length

theorem line_gt {g mn cap : List (List Nat)} {off m W : Nat}
    (hmn : ∀ d ≤ 17, ∀ c ≤ 17, ∀ c' ≤ c, entry mn d c ≤ entry g d c')
    (run : ∀ d ≤ 17, scan (g.getD d []) (mn.getD d []) (cap.getD d []) ((off+17*m)*d) d 40 17 d 0 (m*W) = true)
    {M : Square} (h : Capped cap M) (i : I) : (off+17*m) * deg M i < m*W + line g M i := by
  let le : I → I → Bool := fun a b => decide (deg (tr M) b ≤ deg (tr M) a)
  let cs := (ids.filter (M i)).mergeSort le
  have p : cs.Perm (ids.filter (M i)) := List.mergeSort_perm _ _
  have sorted : cs.Pairwise (fun a b => deg (tr M) b ≤ deg (tr M) a) := by
    have := List.pairwise_mergeSort (le := le) (by intro a b c; simp only [le, decide_eq_true_eq]; omega)
      (by intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) (ids.filter (M i))
    exact this.imp (by intro a b h; simpa [le] using h)
  have nd : cs.Nodup := p.symm.nodup (distinct.sublist List.filter_sublist)
  have hit : ∀ j ∈ cs, M i j = true := fun j hj => (List.mem_filter.mp (p.mem_iff.mp hj)).2
  have len : cs.length = deg M i := p.length_eq
  have := scan_sound (hmn _ (deg_le M i)) 40 17 (deg M i) 0 (m*W) (by omega) (Nat.le_refl _) (run _ (deg_le M i))
    (cs.map (deg (tr M))) (by simp [len]) (List.pairwise_map.mpr sorted)
    (by intro y hy; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy; exact deg_le _ _)
    (by
      intro k k1 k2
      have l : (cs.take k).length = k := by rw [List.length_take]; omega
      have := h i (cs.take k) (nd.sublist (List.take_sublist _ _)) (fun j hj => hit j (List.mem_of_mem_take hj)) (by omega)
      rw [l] at this
      rw [← List.map_take, Nat.zero_add, Nat.sub_self, Nat.zero_add]; exact this)
  have e : line g M i = ((cs.map (deg (tr M))).map fun y => (g.getD (deg M i) []).getD y 0).sum := by
    rw [List.map_map]; exact (permSum (p.map _)).symm
  rw [e]; exact this

theorem reduce {g mn cap : List (List Nat)} {off m W : Nat}
    (anti : ∀ d ≤ 17, ∀ c ≤ 17, entry g d c + entry g c d = 2*off)
    (hmn : ∀ d ≤ 17, ∀ c ≤ 17, ∀ c' ≤ c, entry mn d c ≤ entry g d c')
    (run : ∀ d ≤ 17, scan (g.getD d []) (mn.getD d []) (cap.getD d []) ((off+17*m)*d) d 40 17 d 0 (m*W) = true)
    (M : Square) (w : weight M = W) (h : Capped cap M) (ht : Capped cap (tr M)) : False := by
  have aux (N : Square) (hN : Capped cap N) (l : List I) :
      (off+17*m) * (l.map (deg N)).sum + l.length ≤ l.length * (m*W) + (l.map (line g N)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have := line_gt hmn run hN i
      have e := Nat.succ_mul l.length (m*W)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]; simp only [Nat.succ_eq_add_one] at e; omega
  have a := aux M h ids
  have b := aux (tr M) ht ids
  have t := total g off anti M
  have wt := transposeWeight M
  change (ids.map (deg (tr M))).sum = weight M at wt
  change (off+17*m) * weight M + _ ≤ _ at a
  rw [wt] at b
  have n : ids.length = 17 := by simp [ids]
  rw [n] at a b
  rw [w] at a b t
  have e1 : (off + 17*m) * W = off*W + 17*(m*W) := by rw [Nat.add_mul, Nat.mul_assoc]
  have e2 : W * (2*off) = 2*(off*W) := by rw [Nat.mul_left_comm, Nat.mul_comm W]
  rw [e1] at a b; rw [e2] at t; omega

end Karp
end LeapsInBounds.Proofs.Zarankiewicz17
