module

public import LeapsInBounds.Proofs.BookRamseyMore.FlagSums

@[expose] public section

/-! Verified transitions between finite tables of labelled graph representatives.
Each entry either gives a reordering or identifies an edge exceeding the red cap.
Distinctness of representatives is never assumed. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

variable {N t : ℕ} {A : Mat N} {r b : ℤ}

def loop (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => loop f n && f n

theorem loop_get {f : ℕ → Bool} {n : ℕ} (h : loop f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|a
    · exact ih h.1 a
    exact a.symm ▸ h.2

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_range (f : ℕ → ℤ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n <;> simp [total,sum_range_succ, *]

def atBit (t z i j : ℕ) := cell z (i*t+j)
def matrix (t z : ℕ) : Mat t := fun i j => atBit t z i j
def raw (t z m i j : ℕ) : ℤ :=
  if i = 0 then if j = 0 then 0 else cell m (j-1)
  else if j = 0 then cell m (i-1) else atBit t z (i-1) (j-1)

theorem raw_eq (z m : ℕ) (i j : Fin (t+1)) :
    raw t z m i j = ins (matrix t z) m i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [raw,ins,matrix]

def spill (t z m i j : ℕ) :=
  total (fun k => raw t z m i k * raw t z m j k) (t+1)

theorem spill_eq (z m : ℕ) (i j : Fin (t+1)) :
    spill t z m i j = ∑ k : Fin (t+1),
      ins (matrix t z) m i k * ins (matrix t z) m j k := by
  rw [spill,total_range, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => by rw [raw_eq,raw_eq]

theorem overflow (h : Avoiding r b A) {z m : ℕ} {i j : Fin (t+1)}
    (red : raw t z m i j = 1) (bad : r < spill t z m i j) :
    count A (ins (matrix t z) m) = 0 := by
  rw [raw_eq] at red
  rw [spill_eq] at bad
  apply sum_eq_zero
  intro u _
  split
  · next hu =>
    let f := fun x => A (u i) x * A (u j) x
    have ub := h.red_cap (u i) (u j) ((hu.2 _ _).trans red)
    rw [cross h] at ub
    have sub : ∑ x ∈ univ.image u, f x ≤ r := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) ub
      intro x _ _
      unfold f
      rcases h.binary (u i) x with e|e <;> rcases h.binary (u j) x with p|p <;> simp [e,p]
    rw [sum_image hu.1.injOn] at sub
    simp only [f,hu.2] at sub
    omega
  rfl

def digit (p i : ℕ) := p / 16^i % 16

def isoTest (t z m w p : ℕ) :=
  loop (fun i => decide (digit p i < t+1) &&
    loop (fun j => decide (digit p i = digit p j → i = j) &&
      decide (raw t z m (digit p i) (digit p j) = atBit (t+1) w i j)) (t+1)) (t+1)

structure Iso (t z m w p : ℕ) : Prop where
  bounded : ∀ i : Fin (t+1), digit p i < t+1
  inj : ∀ i j : Fin (t+1), digit p i = digit p j → i = j
  eq : ∀ i j : Fin (t+1), raw t z m (digit p i) (digit p j) = atBit (t+1) w i j

theorem iso_ok {z m w p : ℕ} (h : isoTest t z m w p = true) : Iso t z m w p := by
  have a (i : Fin (t+1)) := (Bool.and_eq_true _ _).mp (loop_get h i.isLt)
  have l (i j : Fin (t+1)) := (Bool.and_eq_true _ _).mp (loop_get (a i).2 j.isLt)
  exact ⟨fun i => of_decide_eq_true (a i).1,
    fun i j e => Fin.ext (of_decide_eq_true (l i j).1 e),
    fun i j => of_decide_eq_true (l i j).2⟩

variable {z m w p : ℕ}

def Iso.perm (e : Iso t z m w p) (i : Fin (t+1)) : Fin (t+1) :=
  ⟨digit p i,e.bounded i⟩

theorem Iso.reorder (e : Iso t z m w p) : count A (ins (matrix t z) m) = count A (matrix (t+1) w) := by
  refine rename e.perm (fun i j eq => e.inj i j (congrArg Fin.val eq)) ?_
  intro i j
  rw [← raw_eq]
  exact e.eq i j

def shuffle (len p y : ℕ) := encode len (fun i => cell y (digit p i.val))

theorem shuffle_spec (len p y : ℕ) :
    shuffle len p y < 2^len ∧ ∀ i : Fin len, cell (shuffle len p y) i = cell y (digit p i) := by
  apply encode_spec (f:=fun i => cell y (digit p i))
  intro i
  unfold cell
  omega

theorem Iso.next (e : Iso t z m w p) (y : ℕ) :
    count A (ins (ins (matrix t z) m) y) =
      count A (ins (matrix (t+1) w) (shuffle (t+1) p y)) := by
  let q : Fin (t+2) → Fin (t+2) := Fin.cons 0 fun i => (e.perm i).succ
  have hq : Function.Injective q := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · intro _; rfl
    · intro a; have := congrArg Fin.val a; simp [q] at this
    · intro a; have := congrArg Fin.val a; simp [q] at this
    · next i j =>
      intro a
      have eq : e.perm i = e.perm j := Fin.succ_injective _ (by simpa [q] using a)
      exact congrArg Fin.succ (e.inj i j (congrArg Fin.val eq))
  refine rename q hq ?_
  have sh := (shuffle_spec (t+1) p y).2
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [q,ins,Fin.cons_zero,Fin.cons_succ,sh]
  · rfl
  · rfl
  · next i j =>
    change ins (matrix t z) m (e.perm i) (e.perm j) = _
    rw [← raw_eq]
    exact e.eq i j

/-- Zero in the low 16 bits denotes an impossible extension. Positive
indices are one-based. The other bits encode a permutation or a witness. -/
def index (q : ℕ) := q % 65536
def permCode (q : ℕ) := q / 65536
def get (xs : List ℕ) (i : ℕ) := xs[i]?.getD 0
def target (ys : List ℕ) (q : ℕ) := get ys (index q-1)
def move (es : List (List ℕ)) (i x : ℕ) := get (es[i]?.getD []) x

def test (t : ℕ) (r : ℤ) (z m : ℕ) (ys : List ℕ) (q : ℕ) : Bool :=
  let p := permCode q
  if index q = 0 then
    let i := digit p 0
    let j := digit p 1
    decide (i < t+1 ∧ j < t+1 ∧ raw t z m i j = 1 ∧ r < spill t z m i j)
  else decide (index q ≤ ys.length) && isoTest t z m (target ys q) p

noncomputable def freq (A : Mat N) (t : ℕ) (ys : List ℕ) (id : ℕ) : ℤ :=
  if id = 0 then 0 else count A (matrix t (get ys (id-1)))

theorem freq_nn (A : Mat N) (t) (ys) (id) : 0 ≤ freq A t ys id := by
  unfold freq
  split
  · exact le_rfl
  exact count_nn _ _

def rowCheck (t : ℕ) (r : ℤ) (z : ℕ) (ys es : List ℕ) :=
  loop (fun m => test t r z m ys (get es m)) (2^t)

def valid (t : ℕ) (r : ℤ) (xs ys : List ℕ) (es : List (List ℕ)) :=
  ∀ i, i < xs.length → ∀ x, x < 2^t → test t r (get xs i) x ys (move es i x) = true

theorem test_eq (h : Avoiding r b A) {ys : List ℕ} {q : ℕ}
    (ok : test t r z m ys q = true) :
    index q ≤ ys.length ∧ count A (ins (matrix t z) m) = freq A (t+1) ys (index q) := by
  unfold test at ok
  by_cases e : index q = 0
  · simp only [e,ite_true,decide_eq_true_eq] at ok
    obtain ⟨a,u,d,g⟩ := ok
    refine ⟨by omega,?_⟩
    rw [freq,ite_eq_left e]
    exact overflow h (i:=⟨_,a⟩) (j:=⟨_,u⟩) d g
  simp only [ite_eq_right e,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,by rw [freq,ite_eq_right e]; exact (iso_ok ok.2).reorder⟩

theorem exists_next (h : Avoiding r b A) {xs ys : List ℕ} {es : List (List ℕ)}
    (v : valid t r xs ys es) (lt : t < N)
    (prev : ∃ i, i < xs.length ∧ 0 < count A (matrix t (get xs i))) :
    ∃ j, j < ys.length ∧ 0 < count A (matrix (t+1) (get ys j)) := by
  obtain ⟨i,hi,p⟩ := prev
  obtain ⟨x,hx,pos⟩ := grows h _ lt p
  obtain ⟨ub,e⟩ := test_eq h (v i hi x hx)
  rw [e] at pos
  unfold freq at pos
  split at pos
  · omega
  exact ⟨_,by omega,pos⟩

def levelCheck (t : ℕ) (r : ℤ) (xs ys : List ℕ) (es : List (List ℕ)) (start len : ℕ) :=
  loop (fun j => rowCheck t r (get xs (start+j)) ys (es[start+j]?.getD [])) len

theorem levelCheck_use {xs ys : List ℕ} {es : List (List ℕ)} {start len : ℕ}
    (ok : levelCheck t r xs ys es start len = true) {i : ℕ} (lo : start ≤ i)
    (hi : i < start+len) {x : ℕ} (hx : x < 2^t) :
    test t r (get xs i) x ys (move es i x) = true := by
  have a := loop_get ok (i:=i-start) (by omega)
  rw [Nat.add_sub_of_le lo] at a
  exact loop_get a hx

theorem count_zero_next (h : Avoiding r b A) {H : Mat t} (e : count A H = 0) (x : ℕ)
    (hx : x < 2^t) : count A (ins H x) = 0 := by
  classical
  have fail (u) (hu : Fits A H u) : False := by
    have eq : (if Fits A H u then (1:ℤ) else 0) ≤ count A H :=
      single_le_sum (f:=fun v => if Fits A H v then (1:ℤ) else 0)
        (fun v _ => by split <;> decide) (mem_univ u)
    rw [ite_eq_left hu,e] at eq
    omega
  apply sum_eq_zero
  intro u _
  split
  · next hu =>
    let v : Fin t → Fin N := fun i => u i.succ
    have decomp : extend (u 0) v = u := by
      funext i
      cases i using Fin.cases <;> simp [v,extend]
    have hfit : Fits A (ins H x) (extend (u 0) v) := decomp.symm ▸ hu
    exact (fail v ((fits_ins h H v (u 0) x hx).mp hfit).1).elim
  rfl

def nextId (t : ℕ) (fs : List (List ℕ)) (q y : ℕ) :=
  if index q = 0 then 0 else
    index (move fs (index q-1) (shuffle (t+1) (permCode q) y))

theorem double_eq (h : Avoiding r b A) {xs ys zs : List ℕ} {es fs : List (List ℕ)}
    (v : valid t r xs ys es) (u : valid (t+1) r ys zs fs)
    {i x y : ℕ} (hi : i < xs.length) (hx : x < 2^t) (hy : y < 2^(t+1)) :
    count A (ins (ins (matrix t (get xs i)) x) y) =
      freq A (t+2) zs (nextId t fs (move es i x) y) := by
  have ok := v i hi x hx
  obtain ⟨ub,eq⟩ := test_eq h ok
  unfold nextId
  by_cases no : index (move es i x) = 0
  · rw [freq,ite_eq_left no] at eq
    rw [ite_eq_left no,count_zero_next h eq y hy]
    simp [freq]
  simp only [test,ite_eq_right no,Bool.and_eq_true] at ok
  rw [ite_eq_right no,(iso_ok ok.2).next]
  exact (test_eq h (u (index (move es i x)-1) (by omega) _
    (shuffle_spec (t+1) (permCode (move es i x)) y).1)).2

end LeapsInBounds.Proofs.BookRamseyMore.Flags
