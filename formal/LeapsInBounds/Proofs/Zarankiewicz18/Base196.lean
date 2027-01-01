import LeapsInBounds.Statements.Zarankiewicz
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sublists

namespace LeapsInBounds.Proofs.Zarankiewicz18
namespace Z18

def Square := Fin 18 → Fin 18 → Bool

def weight (M : Square) : Nat :=
  ((List.finRange 18).map fun r =>
    ((List.finRange 18).filter (M r)).length).sum

def RectangleFree (M : Square) : Prop :=
  ∀ a b c d : Fin 18, a < b → b < c → c < d →
    ((List.finRange 18).filter fun j => M a j && M b j && M c j && M d j).length ≤ 3

end Z18

/-!
The remaining computational obligation is SelectedCaps, on both sides.
Loads below INCLUDE the anchor (sum of full neighbouring degrees).
No enumeration of degree profiles or assumption of the final bound.
-/
namespace Z18Eq196
open Z18

def cap (k : Nat) : Nat :=
  [0,17,34,51,53,61,71,81,90,97,102,109].getD k 0

/-- Select a prefix after any reordering, retaining all other edges. -/
def Bounded (xs : List Nat) : Prop :=
  ∀ a b : List Nat, (a ++ b).Perm xs → a.length ≤ 11 →
    a.sum ≤ cap a.length + a.length

theorem min_column_eight {a : List Nat} {c : Nat}
    (h : Bounded (a ++ [c+1])) (len : a.length = 10)
    (tot : a.sum + (c+1) = 121) : 8 ≤ c := by
  have t := h a [c+1] (.refl _) (by omega)
  rw [len] at t
  change a.sum ≤ 102 + 10 at t
  omega

theorem permSum {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem appendSum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]

private theorem smallTail (a b : List Nat) (n : a.length = 11)
    (ha : a.sum ≤ 120) (ord : ∀ x ∈ a, ∀ y ∈ b, y ≤ x) :
    b.sum ≤ 10 * b.length := by
  have small : ∀ y ∈ b, y ≤ 10 := by
    intro y hy
    apply Classical.byContradiction
    intro h
    have low : ∀ l : List Nat, (∀ x ∈ l, 11 ≤ x) → 11 * l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        intro hx
        simp only [List.forall_mem_cons] at hx
        have := ih hx.2
        simp only [List.sum_cons, List.length_cons]
        omega
    have := low a (fun x hx => by have := ord x hx y hy; omega)
    omega
  clear ord
  induction b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at small
    have := ih small.2
    simp only [List.sum_cons, List.length_cons]
    omega

theorem vertex (xs : List Nat) (h : Bounded xs) :
    xs.sum + 13 * xs.length ≤ xs.length * xs.length + 142 := by
  by_cases n : xs.length ≤ 11
  · have t := h xs [] (by simp) n
    have tab : ∀ i : Fin 12, cap i.val + i.val + 13*i.val ≤ i.val*i.val + 142 := by decide
    exact Nat.le_trans (Nat.add_le_add_right t _) (tab ⟨xs.length, by omega⟩)
  let ge := fun x y : Nat => decide (y ≤ x)
  let ys := xs.mergeSort ge
  have perm : ys.Perm xs := List.mergeSort_perm xs ge
  have ord : List.Pairwise (fun x y => ge x y = true) ys :=
    List.pairwise_mergeSort (by simp [ge]; omega) (by simp [ge]; omega) xs
  let a := ys.take 11
  let b := ys.drop 11
  have split : a ++ b = ys := List.take_append_drop 11 ys
  have la : a.length = 11 := by simp [a, perm.length_eq]; omega
  have lb : b.length = xs.length - 11 := by simp [b, perm.length_eq]
  have ha := h a b (by rw [split]; exact perm) (by omega)
  rw [la] at ha
  change a.sum ≤ 120 at ha
  rw [← split] at ord
  have tail := smallTail a b la ha (fun x hx y hy =>
    of_decide_eq_true ((List.pairwise_append.mp ord).2.2 x hx y hy))
  have sum := permSum perm
  rw [← split, appendSum] at sum
  have sq : 23 * xs.length ≤ xs.length * xs.length + 132 := by
    generalize xs.length = d at *
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le (show 12 ≤ d by omega)
    rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm m 12]
    omega
  omega

abbrev I := Fin 18
abbrev ids := List.finRange 18
def tr (M : Square) : Square := fun i j => M j i
def deg (M : Square) (i : I) := (ids.filter (M i)).length
def neigh (M : Square) (i : I) := (ids.filter (M i)).map (deg (tr M))
def SelectedCaps (M : Square) := ∀ i, Bounded (neigh M i)
def squares (M : Square) := (ids.map fun i => deg M i * deg M i).sum

theorem addSum (l : List I) (f g : I → Nat) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem swapSum (l r : List I) (f : I → I → Nat) :
    (l.map fun i => (r.map (f i)).sum).sum =
    (r.map fun j => (l.map fun i => f i j).sum).sum := by
  induction l with
  | nil => induction r with
    | nil => rfl
    | cons i is ih => simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at *; exact ih
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (addSum r (f i) (fun j => (is.map fun k => f k j).sum)).symm

theorem filterSum (l : List I) (p : I → Bool) (f : I → Nat) :
    ((l.filter p).map f).sum = (l.map fun i => if p i then f i else 0).sum := by
  induction l with
  | nil => simp
  | cons i _ ih => cases e : p i <;> simp [e, ih]

theorem countSum (l : List I) (p : I → Bool) (n : Nat) :
    (l.map fun i => if p i then n else 0).sum = (l.filter p).length * n := by
  induction l with
  | nil => simp
  | cons i _ ih => cases e : p i <;> simp [e, ih, Nat.add_mul, Nat.add_comm]

theorem transposeWeight (M : Square) : weight (tr M) = weight M := by
  have t := swapSum ids ids (fun i j => if M i j then 1 else 0)
  simp only [countSum, Nat.mul_one] at t
  exact t.symm

theorem paths (M : Square) : (ids.map fun i => (neigh M i).sum).sum = squares (tr M) := by
  simp only [neigh, filterSum]
  rw [swapSum ids ids (fun i j => if M i j then deg (tr M) j else 0)]
  simp only [countSum]
  rfl

theorem side (M : Square) (h : SelectedCaps M) :
    squares (tr M) + 13 * weight M ≤ squares M + 18 * 142 := by
  have aux (l : List I) :
      (l.map fun i => (neigh M i).sum).sum + 13 * (l.map (deg M)).sum ≤
      (l.map fun i => deg M i * deg M i).sum + l.length * 142 := by
    induction l with
    | nil => simp
    | cons i _ ih =>
      have v := vertex _ (h i)
      have e : (neigh M i).length = deg M i := List.length_map _
      rw [e] at v
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have t := aux ids
  rw [paths, List.length_finRange] at t
  exact t

theorem upper (M : Square) (h : SelectedCaps M) (ht : SelectedCaps (tr M)) :
    weight M ≤ 196 := by
  have a := side M h
  have b := side (tr M) ht
  rw [transposeWeight] at b
  change squares M + 13 * weight M ≤ _ at b
  omega

def FiniteChecks := ∀ M : Square, RectangleFree M → weight M = 197 →
  SelectedCaps M ∧ SelectedCaps (tr M)

theorem exclude197 (checks : FiniteChecks) (M : Square) (free : RectangleFree M)
    (w : weight M = 197) : False := by
  obtain ⟨h, ht⟩ := checks M free w
  have := upper M h ht
  omega

theorem filterMono {p q : I → Bool} (h : ∀ i, p i = true → q i = true) :
    (ids.filter p).length ≤ (ids.filter q).length := by
  have e : ids.filter p = (ids.filter q).filter p := by
    rw [List.filter_filter]
    have : (fun a => p a && q a) = p := by
      funext a
      cases hp : p a with
      | false => simp
      | true => simp [h a hp]
    rw [this]
  rw [e]
  exact List.length_filter_le _ _

theorem down {M N : Square} (h : RectangleFree M)
    (sub : ∀ i j, N i j = true → M i j = true) : RectangleFree N := by
  intro a b c d ab bc cd
  apply Nat.le_trans _ (h a b c d ab bc cd)
  apply filterMono
  intro j hj
  simp only [Bool.and_eq_true] at *
  exact ⟨⟨⟨sub a j hj.1.1.1, sub b j hj.1.1.2⟩, sub c j hj.1.2⟩, sub d j hj.2⟩

def erase (M : Square) (a b : I) : Square :=
  fun i j => M i j && !(i == a && j == b)

theorem eraseWeight (M : Square) (a b : I) (hit : M a b = true) :
    weight (erase M a b) + 1 = weight M := by
  have one : ∀ k : I, (ids.filter (fun i => i == k)).length = 1 := by decide
  have row (i : I) : deg (erase M a b) i + (if i == a then 1 else 0) = deg M i := by
    by_cases e : i = a
    · subst i
      have aux (l : List I) :
          (l.filter (erase M a b a)).length + (l.filter (fun j => j == b)).length =
          (l.filter (M a)).length := by
        induction l with
        | nil => rfl
        | cons j js ih =>
          by_cases eq : j = b
          · subst j; simp [erase, hit] at *; omega
          · cases v : M a j <;> simp [erase, eq, v] at * <;> omega
      simpa [deg, one] using aux ids
    · have same : erase M a b i = M i := by funext j; simp [erase, e]
      simp [deg, same, e]
  have eq : (fun i => deg (erase M a b) i + (if i == a then 1 else 0)) = deg M :=
    funext row
  have t := addSum ids (deg (erase M a b)) (fun i => if i == a then 1 else 0)
  rw [eq, countSum, one] at t
  exact t.symm

theorem bound (checks : FiniteChecks) (M : Square) (h : RectangleFree M) :
    weight M ≤ 196 := by
  by_cases low : weight M ≤ 196
  · exact low
  by_cases eq : weight M = 197
  · exact False.elim (exclude197 checks M h eq)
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
  have smaller := bound checks (erase M a b) (down h (by
    intro i j hij
    exact (Bool.and_eq_true _ _ |>.mp hij).1))
  omega
termination_by weight M
decreasing_by omega

end Z18Eq196
namespace Z18Eq196
open Z18

def Free (M : Square) : Prop :=
  ∀ r c : List I, r.Nodup → c.Nodup → 4 ≤ r.length →
    (∀ i ∈ r, ∀ j ∈ c, M i j = true) → c.length ≤ 3

theorem flipFree {M : Square} (h : Free M) : Free (tr M) := by
  intro r c hr hc n full
  by_cases t : 4 ≤ c.length
  · have := h c r hc hr t (fun j hj i hi => full i hi j hj)
    omega
  omega

theorem move (a b : List I) (x : I) : (a ++ x :: b).Perm (x :: (a ++ b)) := by
  induction a with
  | nil => simp
  | cons y ys ih =>
    exact (ih.cons y).trans (.swap x y _)

private theorem countLe {a b : List I} (ha : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp (sub (by simp : x ∈ x::xs))
    subst b
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp ha
    have t := ih (b := l ++ r) nd (by
      intro y hy
      have t := sub (List.mem_cons_of_mem _ hy)
      have yn : y ≠ x := by intro eq; subst y; contradiction
      simpa [yn] using t)
    simp only [List.length_append, List.length_cons] at *
    omega

theorem allIds : ∀ i : I, i ∈ ids := by decide
theorem distinct : ids.Nodup := by decide

theorem fromSquare {M : Square} (h : RectangleFree M) : Free M := by
  intro r c hr hc n full
  let rs := ids.filter (fun i => decide (i ∈ r))
  have k := countLe (b := rs) hr (by
    intro i hi; exact List.mem_filter.mpr ⟨allIds i, decide_eq_true hi⟩)
  have ordered : rs.Pairwise (· < ·) :=
    List.Pairwise.filter _ (show ids.Pairwise (· < ·) by decide)
  have sub : ∀ i ∈ rs, i ∈ r := fun i hi =>
    of_decide_eq_true (List.mem_filter.mp hi).2
  revert k ordered sub
  generalize rs = z
  intro k ordered sub
  match z with
  | a::b::d::e::rest =>
    simp only [List.pairwise_cons, List.forall_mem_cons] at ordered sub
    have bound := h a b d e ordered.1.1 ordered.2.1.1 ordered.2.2.1.1
    refine Nat.le_trans (countLe hc ?_) bound
    intro j hj
    exact List.mem_filter.mpr ⟨allIds j, by
      simp [full a sub.1 j hj, full b sub.2.1 j hj, full d sub.2.2.1 j hj,
            full e sub.2.2.2.1 j hj]⟩
  | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons, List.length_nil] at k; omega

theorem select (f : I → Nat) (a b : List Nat) (l : List I)
    (h : (a ++ b).Perm (l.map f)) :
    ∃ s t : List I, (s ++ t).Perm l ∧ s.map f = a := by
  induction a generalizing l with
  | nil => exact ⟨[],l,.refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (h.mem_iff.mp (by simp : x ∈ (x::xs) ++ b))
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
    subst x
    have p := move u v y
    obtain ⟨s,t,st,rfl⟩ := ih (u++v) ((h.trans (p.map f)).cons_inv)
    exact ⟨y::s,t,(st.cons y).trans p.symm,rfl⟩

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => bin n k + bin n (k+1)

def subsets : List I → Nat → List (List I)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs,k+1 => (subsets xs k).map (x :: ·) ++ subsets xs (k+1)

theorem howMany (l : List I) (k : Nat) : (subsets l k).length = bin l.length k := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [subsets, bin, ih]

theorem properties {l s : List I} {k : Nat} (h : s ∈ subsets l k) :
    s.Sublist l ∧ s.length = k := by
  induction l generalizing s k with
  | nil => cases k <;> simp [subsets] at h; subst s; simp
  | cons x xs ih =>
    cases k with
    | zero => simp [subsets] at h; subst s; simp
    | succ k =>
      simp only [subsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨t,ht,rfl⟩ | h
      · obtain ⟨st,le⟩ := ih ht
        exact ⟨st.cons_cons _, by simp [le]⟩
      · obtain ⟨st,le⟩ := ih h
        exact ⟨st.cons _, le⟩

theorem countCovered (l : List I) (p : I → Bool) (k : Nat) :
    ((subsets l k).filter (fun s => s.all p)).length =
    bin (l.filter p).length k := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp [subsets, bin]; rfl
    | succ k =>
      cases e : p x <;>
        simp [subsets, List.filter_map, Function.comp_def, e, ih, bin]

def tot {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

theorem splitTotal {α : Type} (l : List α) (f g : α → Nat) :
    tot l (fun i => f i + g i) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons _ _ ih => simp only [tot, List.map_cons, List.sum_cons] at *; omega

theorem swapCount {α β : Type} (l : List α) (r : List β) (p : α → β → Bool) :
    tot l (fun x => (r.filter (p x)).length) =
    tot r (fun y => (l.filter (fun x => p x y)).length) := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons _ _ ih => simp only [tot, List.map_nil, List.sum_nil, List.filter_nil,
        List.length_nil, List.map_cons, List.sum_cons, Nat.zero_add] at *; exact ih
  | cons x xs ih =>
    have add (y : β) : ((x::xs).filter (fun i => p i y)).length =
        (if p x y then 1 else 0) + (xs.filter (fun i => p i y)).length := by
      cases e : p x y <;> simp [e, Nat.add_comm]
    have cnt : tot r (fun y => if p x y then 1 else 0) = (r.filter (p x)).length := by
      clear ih
      induction r with
      | nil => rfl
      | cons y ys t => cases e : p x y <;> simp [tot, e] at * <;> omega
    change (r.filter (p x)).length + tot xs _ = _
    simp only [add, splitTotal, cnt, ih]

private theorem totLe {α : Type} (l : List α) (f : α → Nat) (m : Nat)
    (h : ∀ i ∈ l, f i ≤ m) : tot l f ≤ m * l.length := by
  induction l with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons,
      Nat.mul_add, Nat.mul_one] at *
    omega

def slope (k : Nat) := if k < 6 then 1 else if k < 8 then 4 else 10
def intercept (k : Nat) := if k < 6 then min k 3 else if k < 8 then 15 else 45

private theorem linear : ∀ k r : Fin 9, r.val ≤ k.val →
    slope k * r.val ≤ bin r 4 + intercept k := by decide

private theorem limits : ∀ k : Fin 9,
    2 * bin k 4 + 17 * intercept k < slope k * (cap k + 1) := by decide

private theorem balance (l : List I) (f : I → Nat) (k : Nat) (hk : k ≤ 8)
    (h : ∀ i, f i ≤ k) :
    slope k * tot l f ≤ tot l (fun i => bin (f i) 4) + l.length * intercept k := by
  induction l with
  | nil => simp [tot]
  | cons x xs ih =>
    have v := linear ⟨k,by omega⟩ ⟨f x,by have := h x; omega⟩ (h x)
    simp only [tot, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.add_mul, Nat.one_mul] at *
    omega

theorem smallBound (M : Square) (free : Free M) (i : I) (c : List I) (nd : c.Nodup)
    (hit : ∀ j ∈ c, M i j = true) (hk : c.length ≤ 8) :
    (c.map (deg (tr M))).sum ≤ cap c.length + c.length := by
  let f := fun a => (c.filter (M a)).length
  have col : (c.map (deg (tr M))).sum = tot ids f := swapCount c ids (tr M)
  have bound : tot ids (fun a => bin (f a) 4) ≤ 3 * bin c.length 4 := by
    have t := swapCount ids (subsets c 4) (fun a s => s.all (M a))
    simp only [countCovered] at t
    rw [show tot ids (fun a => bin (f a) 4) = _ from t, ← howMany]
    apply totLe
    intro s hs
    obtain ⟨sub,len⟩ := properties hs
    have hf := flipFree free
    apply hf s _ (nd.sublist sub) (distinct.sublist List.filter_sublist) (by omega)
    intro j hj a ha
    exact List.all_eq_true.mp (List.mem_filter.mp ha).2 j hj
  obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp (allIds i)
  have p : ids.Perm (i::(u++v)) := eq ▸ move u v i
  have len := p.length_eq
  simp only [ids, List.length_finRange, List.length_cons] at len
  have fi : f i = c.length := by unfold f; rw [List.filter_eq_self.mpr hit]
  have split (g : I → Nat) : tot ids g = g i + tot (u++v) g := by
    exact permSum (p.map g)
  rw [split, fi] at bound
  rw [col,split,fi]
  have t := balance (u++v) f c.length hk (fun a => List.length_filter_le _ _)
  rw [show (u++v).length = 17 by omega] at t
  have lim := limits ⟨c.length,by omega⟩
  change 2 * bin c.length 4 + 17 * intercept c.length < slope c.length * (cap c.length + 1) at lim
  by_cases e : tot (u++v) f ≤ cap c.length
  · omega
  have := Nat.mul_le_mul_left (slope c.length) (show cap c.length + 1 ≤ tot (u++v) f by omega)
  have ub : tot (u++v) (fun i => bin (f i) 4) ≤ 2 * bin c.length 4 := by
    apply Nat.le_of_add_le_add_left (a := bin c.length 4)
    exact Nat.le_trans bound (by omega)
  exact False.elim ((Nat.not_le_of_gt lim) (Nat.le_trans this (Nat.le_trans t (Nat.add_le_add_right ub _))))

/-- Only widths 9, 10 and 11 remain. This hypothesis concerns a single
orientation. The transpose follows by rectangle symmetry. -/
def Large := ∀ M : Square, Free M → weight M = 197 →
  ∀ (i : I) (c : List I), c.Nodup → (∀ j ∈ c, M i j = true) →
    9 ≤ c.length → c.length ≤ 11 →
    (c.map (deg (tr M))).sum ≤ cap c.length + c.length

theorem capsFromLarge (large : Large) (M : Square) (free : Free M)
    (w : weight M = 197) : SelectedCaps M := by
  intro i a b p n
  obtain ⟨c,t,perm,rfl⟩ := select (deg (tr M)) a b (ids.filter (M i)) p
  have nd := (List.nodup_append.mp
    (perm.symm.nodup (distinct.sublist List.filter_sublist))).1
  have hit : ∀ j ∈ c, M i j = true := by
    intro j hj
    exact (List.mem_filter.mp (perm.mem_iff.mp (List.mem_append.mpr (.inl hj)))).2
  simp only [List.length_map] at n ⊢
  by_cases sm : c.length ≤ 8
  · exact smallBound M free i c nd hit sm
  exact large M free w i c nd hit (by omega) n

theorem finiteFromLarge (large : Large) : FiniteChecks := by
  intro M h w
  have free := fromSquare h
  exact ⟨capsFromLarge large M free w,
    capsFromLarge large (tr M) (flipFree free) ((transposeWeight M).trans w)⟩

end Z18Eq196

/-! Canonical ordering for rectangular core searches. -/
namespace Z18Eq196.Rect
open Z18

def mask (p : I → Bool) : List I → Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0) + 2 * mask p xs

theorem fits (p : I → Bool) (cs : List I) : mask p cs < 2^cs.length := by
  induction cs with
  | nil => simp [mask]
  | cons j cs ih =>
    simp only [mask, List.length_cons, Nat.pow_succ]
    split <;> omega

def bits : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,m => m%2 + bits k (m/2)

theorem count (p : I → Bool) (cs : List I) :
    bits cs.length (mask p cs) = (cs.filter p).length := by
  induction cs with
  | nil => rfl
  | cons j cs ih =>
    simp only [mask, List.length_cons, bits]
    cases e : p j <;> simp [e, ih];
      rw [show (1+2*mask p cs)/2 = mask p cs by omega]; omega

private theorem leastNat (P : Nat → Prop) (x : Nat) (h : P x) :
    ∃ y, P y ∧ ∀ z, P z → ¬z < y := by
  classical
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ z, P z ∧ z < x
    · obtain ⟨z,hz,l⟩ := e; exact ih z l hz
    exact ⟨x,h,fun z hz l => e ⟨z,hz,l⟩⟩

abbrev Less := List.Lex (fun a b : Nat => a < b)

theorem least (n : Nat) (P : List Nat → Prop)
    (len : ∀ l, P l → l.length = n) (h : ∃ l, P l) :
    ∃ y, P y ∧ ∀ z, P z → ¬Less z y := by
  induction n generalizing P with
  | zero =>
    obtain ⟨l,hl⟩ := h
    have e := List.eq_nil_of_length_eq_zero (len l hl)
    subst l
    exact ⟨[],hl,fun z _ t => by cases t⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := h
    cases l with
    | nil => have := len [] hl; simp at this
    | cons a l =>
      obtain ⟨b,hb,min⟩ := leastNat (fun x => ∃ t, P (x::t)) a ⟨l,hl⟩
      obtain ⟨t,ht,mt⟩ := ih (fun t => P (b::t)) (fun t h =>
        Nat.succ.inj (len (b::t) h)) hb
      refine ⟨b::t,ht,?_⟩
      intro z hz lt
      cases lt with
      | nil => have := len [] hz; simp at this
      | rel h => exact min _ ⟨_,hz⟩ h
      | cons h => exact mt _ hz h

def key (k m : Nat) := (k - bits k m) * 2^k + m
def keys (M : Square) (rs cs : List I) :=
  rs.map (fun i => key cs.length (mask (M i) cs))

def Canon (M : Square) (rs cs : List I) :=
  ∀ r c, r.Perm rs → c.Perm cs → ¬Less (keys M r c) (keys M rs cs)

theorem canonical (M : Square) (rs cs : List I) :
    ∃ r c, r.Perm rs ∧ c.Perm cs ∧ Canon M r c := by
  let P := fun l => ∃ r c : List I, r.Perm rs ∧ c.Perm cs ∧ l = keys M r c
  have len : ∀ l, P l → l.length = rs.length := by
    rintro l ⟨r,c,pr,_,rfl⟩
    simpa [keys] using pr.length_eq
  obtain ⟨l,⟨r,c,pr,pc,rfl⟩,min⟩ :=
    least rs.length P len ⟨_,rs,cs,.refl _,.refl _,rfl⟩
  exact ⟨r,c,pr,pc,fun u v hu hv => min _ ⟨u,v,hu.trans pr,hv.trans pc,rfl⟩⟩

def cols (j : Nat) : List Nat → Bool
  | [] => true
  | m::ms =>
    if m.testBit j == m.testBit (j+1) then cols j ms else m.testBit j

def swapAt : Nat → List I → List I
  | 0, x::y::zs => y::x::zs
  | n+1, x::xs => x::swapAt n xs
  | _, l => l

theorem swapped (j : Nat) (cs : List I) : (swapAt j cs).Perm cs := by
  induction j generalizing cs with
  | zero => match cs with
    | [] | [_] => exact .refl _
    | x::y::zs => exact .swap _ _ _
  | succ j ih => cases cs with
    | nil => exact .refl _
    | cons x xs => exact (ih xs).cons x

theorem swapMask (j : Nat) (cs : List I) (p : I → Bool) (h : j+1 < cs.length) :
    let m := mask p cs
    (m.testBit j = m.testBit (j+1) → mask p (swapAt j cs) = m) ∧
    (m.testBit j = false → m.testBit (j+1) = true → mask p (swapAt j cs) < m) := by
  induction j generalizing cs with
  | zero =>
    match cs with
    | [] | [_] => simp at h
    | x::y::zs =>
      cases e : p x <;> cases f : p y <;>
        simp [swapAt, mask, Nat.testBit_succ, Nat.testBit_zero, e, f] <;> omega
  | succ j ih =>
    cases cs with
    | nil => simp at h
    | cons x xs =>
      have a := ih xs (by simp at h; omega)
      have d : mask p (x::xs) / 2 = mask p xs := by
        simp only [mask]; split <;> omega
      simp only [Nat.testBit_succ _ (j+1), Nat.testBit_succ _ j,d]
      simp only [swapAt,mask]
      simp only [Nat.testBit_succ _ j] at a
      constructor
      · intro e; rw [a.1 e]
      · intro e f; have := a.2 e f; omega

def encode (M : Square) (rs cs : List I) := rs.map fun i => mask (M i) cs

theorem colOrder {M : Square} {rs cs : List I} (can : Canon M rs cs)
    (j : Nat) (h : j + 1 < cs.length) : cols j (encode M rs cs) = true := by
  have p := swapped j cs
  have t (rs : List I) (e : cols j (encode M rs cs) ≠ true) :
      Less (keys M rs (swapAt j cs)) (keys M rs cs) := by
    induction rs with
    | nil => exact False.elim (e rfl)
    | cons x xs ih =>
      have a := swapMask j cs (M x) h
      have eq := (p.filter (M x)).length_eq
      simp only [encode,List.map_cons,cols] at e
      change Less (key (swapAt j cs).length (mask (M x) (swapAt j cs)) :: keys M xs (swapAt j cs)) (key cs.length (mask (M x) cs) :: keys M xs cs)
      unfold key
      rw [count,count,eq,p.length_eq]
      split at e
      · rename_i same
        rw [a.1 (eq_of_beq same)]
        exact .cons (ih e)
      · rename_i diff
        have z : (mask (M x) cs).testBit j = false := by simpa using e
        have o : (mask (M x) cs).testBit (j+1) = true := by simpa [z] using diff
        exact .rel (Nat.add_lt_add_left (a.2 z o) _)
  exact Classical.byContradiction (fun e => can _ _ (.refl _) p (t rs e))


theorem rowOrder {M : Square} {rs cs : List I} (can : Canon M rs cs) :
    (encode M rs cs).Pairwise (fun x y => key cs.length x ≤ key cs.length y) := by
  have aux (r : List I) (h : ∀ u : List I, u.Perm r → ¬Less (keys M u cs) (keys M r cs)) :
      (encode M r cs).Pairwise (fun x y => key cs.length x ≤ key cs.length y) := by
    induction r with
    | nil => simp [encode]
    | cons x xs ih =>
      apply List.pairwise_cons.mpr
      constructor
      · intro m hm
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
        obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hy
        have p := ((move u v y).cons x).trans (List.Perm.swap _ _ _)
        exact Nat.le_of_not_lt (fun e => h _ p.symm (.rel e))
      · exact ih (fun u p e => h _ (p.cons x) (.cons e))
  exact aux rs (fun u p => can u cs p (.refl _))

theorem maskAnd (p q : I → Bool) (cs : List I) :
    mask (fun j => p j && q j) cs = mask p cs &&& mask q cs := by
  induction cs with
  | nil => simp [mask]
  | cons j cs ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases k with
    | zero =>
      cases e : p j <;> cases f : q j <;>
        simp [Nat.testBit_zero, mask, e, f]
    | succ k =>
      have t (r : I → Bool) : mask r (j::cs) / 2 = mask r cs := by
        simp only [mask]; split <;> omega
      rw [Nat.testBit_succ,t,ih,Nat.testBit_and,Nat.testBit_succ,t,Nat.testBit_succ,t]

def Safe (k : Nat) (ms : List Nat) : Prop :=
  ∀ x y z, [x,y,z].Sublist ms → bits k (x &&& y &&& z) ≤ 3

theorem pull {α β : Type} {f : α → β} {l : List α} {s : List β}
    (h : s.Sublist (l.map f)) : ∃ t : List α, t.Sublist l ∧ t.map f = s := by
  induction l generalizing s with
  | nil =>
    have : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h.length_le)
    exact ⟨[],.slnil,this.symm⟩
  | cons x xs ih =>
    simp only [List.map_cons] at h
    cases h with
    | cons _ h =>
      obtain ⟨t,ht,rfl⟩ := ih h
      exact ⟨t,ht.cons _,rfl⟩
    | cons_cons _ h =>
      obtain ⟨t,ht,rfl⟩ := ih h
      exact ⟨x::t,ht.cons_cons _,rfl⟩

theorem safeCore {M : Square} {rs cs : List I} {a : I} (free : Free M)
    (hd : (a::rs).Nodup) (hc : cs.Nodup) (hit : ∀ j ∈ cs, M a j = true) :
    Safe cs.length (encode M rs cs) := by
  intro x y z sub
  obtain ⟨t,st,e⟩ := pull (f := fun i => mask (M i) cs) (l := rs) sub
  match t with
  | [i,j,k] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,_⟩
    rw [← maskAnd, ← maskAnd, count]
    apply free [a,i,j,k] _ (hd.sublist (st.cons_cons a)) (hc.sublist List.filter_sublist) (by simp)
    intro b hb l hl
    have hi := hit l (List.mem_filter.mp hl).1
    have t := (List.mem_filter.mp hl).2
    simp only [Bool.and_eq_true] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> simp_all
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at e

theorem encodeTotal (M : Square) (rs cs : List I) :
    ((encode M rs cs).map (bits cs.length)).sum =
    tot rs (fun i => (cs.filter (M i)).length) := by
  simp [encode, tot, Function.comp_def, count]

structure Form (k : Nat) (ms : List Nat) : Prop where
  domain : ∀ m ∈ ms, m < 2^k
  safe : Safe k ms
  sorted : ms.Pairwise (fun x y => key k x ≤ key k y)
  aligned : ∀ j, j+1 < k → cols j ms = true

theorem getForm (M : Square) (free : Free M) (a : I) (cs : List I) (hc : cs.Nodup)
    (hit : ∀ j ∈ cs, M a j = true) :
    ∃ r c : List I, c.Perm cs ∧ Canon M r c ∧ ∃ ms : List Nat, ms = encode M r c ∧ Form cs.length ms ∧ ms.length = 17 ∧
      (ms.map (bits cs.length)).sum + cs.length = (cs.map (deg (tr M))).sum := by
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp (allIds a)
  have p : ids.Perm (a::(u++v)) := e ▸ move u v a
  obtain ⟨r,c,pr,pc,can⟩ := canonical M (u++v) cs
  have q := p.trans (pr.symm.cons a)
  have nd := q.nodup distinct
  have hit' : ∀ j ∈ c, M a j = true := fun j hj => hit j (pc.subset hj)
  have t : (cs.map (deg (tr M))).sum = tot ids (fun i => (cs.filter (M i)).length) :=
    swapCount cs ids (tr M)
  have s := permSum (q.map (fun i => (cs.filter (M i)).length))
  refine ⟨r,c,pc,can,encode M r c,rfl, ?_, ?_, ?_⟩
  · rw [← pc.length_eq]
    refine ⟨?_,safeCore free nd (pc.symm.nodup hc) hit',rowOrder can,colOrder can⟩
    intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact fits _ _
  · have := q.length_eq
    simp [ids] at this
    simp [encode]; omega
  · rw [t,← pc.length_eq,encodeTotal]
    have eq : (fun i => (c.filter (M i)).length) = (fun i => (cs.filter (M i)).length) :=
      funext fun i => (pc.filter (M i)).length_eq
    rw [eq,pc.length_eq]
    simp only [List.map_cons,List.sum_cons,List.filter_eq_self.mpr hit] at s
    exact (Nat.add_comm _ _).trans s.symm
end Z18Eq196.Rect
end LeapsInBounds.Proofs.Zarankiewicz18
