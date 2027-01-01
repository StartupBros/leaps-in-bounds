module

public import Mathlib.Algebra.Order.Ring.Abs
public import LeapsInBounds.Proofs.BookRamseyRooted.Check

@[expose] public section

/-! Checking all cases of a certificate at once. The values of the cases are the
digits, in base `2 ^ B`, of one number, so each representative is walked only once
for all of them, and the whole check is a few additions of natural numbers. -/

open Finset

namespace LeapsInBounds.Proofs.BookRamseyRooted

set_option maxRecDepth 100000

structure Case where
  p : Params
  items : Items
  bnd : List ℤ
  salt : ℕ

/-! ### Forcing: what the kernel builds is built once -/

def forceNat {α : Sort*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNat_eq {α : Sort*} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

def forceNats {α : Sort*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => forceNat x fun y => forceNats xs fun ys => k (y :: ys)

theorem forceNats_eq {α : Sort*} (l : List ℕ) (k : List ℕ → α) : forceNats l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceNats, forceNat_eq, ih]

def forcePairs {α : Sort*} :
    List (List ℕ × List ℕ) → (List (List ℕ × List ℕ) → α) → α
  | [], k => k []
  | x :: xs, k => forceNats x.1 fun a => forceNats x.2 fun b => forcePairs xs fun ys =>
      k ((a, b) :: ys)

theorem forcePairs_eq {α : Sort*} (l : List (List ℕ × List ℕ))
    (k : List (List ℕ × List ℕ) → α) : forcePairs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forcePairs, forceNats_eq, ih, Prod.mk.eta]

def forceInt {α : Sort*} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat 0 => k (.ofNat 0)
  | .ofNat (m + 1) => k (.ofNat (m + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (m + 1) => k (.negSucc (m + 1))

theorem forceInt_eq {α : Sort*} (x : ℤ) (k : ℤ → α) : forceInt x k = k x := by
  rcases x with (_ | n) | (_ | n) <;> rfl

def forceList {α : Sort*} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | x :: xs, k => forceInt x fun y => forceList xs fun ys => k (y :: ys)

theorem forceList_eq {α : Sort*} (l : List ℤ) (k : List ℤ → α) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceList, forceInt_eq, ih]

def forceMat {α : Sort*} : List (List ℤ) → (List (List ℤ) → α) → α
  | [], k => k []
  | x :: xs, k => forceList x fun y => forceMat xs fun ys => k (y :: ys)

theorem forceMat_eq {α : Sort*} (l : List (List ℤ)) (k : List (List ℤ) → α) :
    forceMat l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceMat, forceList_eq, ih]

/-! ### Numbers with digits -/

def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ B * pack B xs

def packZ (B : ℕ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + ((2 ^ B : ℕ) : ℤ) * packZ B xs

section
variable {α : Type*} (B : ℕ)

theorem pack_zero (l : List α) : pack B (l.map fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, pack, ih, Nat.mul_zero]

theorem pack_add (l : List α) (f g : α → ℕ) :
    pack B (l.map f) + pack B (l.map g) = pack B (l.map fun a => f a + g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, pack]
    rw [← ih]
    ring

theorem packZ_add (l : List α) (f g : α → ℤ) :
    packZ B (l.map f) + packZ B (l.map g) = packZ B (l.map fun a => f a + g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, packZ]
    rw [← ih]
    ring

theorem packZ_cast (l : List α) (f : α → ℤ) (h : ∀ a ∈ l, 0 ≤ f a) :
    ((pack B (l.map fun a => (f a).toNat) : ℕ) : ℤ) = packZ B (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, pack, packZ, Nat.cast_add, Nat.cast_mul]
    rw [i, Int.toNat_of_nonneg ha]

theorem packZ_toNat (l : List α) (f : α → ℤ) (h : ∀ a ∈ l, 0 ≤ f a) :
    (packZ B (l.map f)).toNat = pack B (l.map fun a => (f a).toNat) := by
  rw [← packZ_cast B l f h, Int.toNat_natCast]

theorem pack_le (l : List α) (x y : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, x a ≤ y a + c) :
    pack B (l.map x) ≤ pack B (l.map y) + pack B (l.map fun _ => c) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have i := Nat.mul_le_mul_left (2 ^ B) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.mul_add] at i
    simp only [List.map_cons, pack]
    omega

/-- One subtraction and one `and` compare all digits. -/
theorem digits_le (hB : 0 < B) (l : List α) (x y : α → ℕ)
    (hx : ∀ a ∈ l, x a < 2 ^ (B - 1)) (hy : ∀ a ∈ l, y a < 2 ^ (B - 1))
    (h : (pack B (l.map y) + pack B (l.map fun _ => 2 ^ (B - 1)) - pack B (l.map x))
        &&& pack B (l.map fun _ => 2 ^ (B - 1)) = pack B (l.map fun _ => 2 ^ (B - 1))) :
    ∀ a ∈ l, x a ≤ y a := by
  have two : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = B - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  induction l with
  | nil => simp
  | cons a l ih =>
    have xa := hx a (List.mem_cons_self ..)
    have ya := hy a (List.mem_cons_self ..)
    have tx : ∀ b ∈ l, x b < 2 ^ (B - 1) := fun b hb => hx b (List.mem_cons_of_mem _ hb)
    have ty : ∀ b ∈ l, y b < 2 ^ (B - 1) := fun b hb => hy b (List.mem_cons_of_mem _ hb)
    have le := pack_le B l x y (2 ^ (B - 1)) fun b hb => by have := tx b hb; omega
    simp only [List.map_cons, pack] at h
    set X := pack B (l.map x) with hX
    set Y := pack B (l.map y) with hY
    set G := pack B (l.map fun _ => 2 ^ (B - 1)) with hG
    set e := 2 ^ (B - 1) with he
    set d0 := y a + e - x a with hd0
    have d0lt : d0 < 2 ^ B := by omega
    have elt : e < 2 ^ B := by omega
    have eq : y a + 2 ^ B * Y + (e + 2 ^ B * G) - (x a + 2 ^ B * X)
        = d0 + 2 ^ B * (Y + G - X) := by
      have m : 2 ^ B * X ≤ 2 ^ B * Y + 2 ^ B * G := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ le
      rw [Nat.mul_sub, Nat.mul_add]
      omega
    rw [eq] at h
    have pos : 0 < 2 ^ B := Nat.pow_pos (by norm_num)
    have low : d0 &&& e = e := by
      have := congrArg (· % 2 ^ B) h
      simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt d0lt, Nat.mod_eq_of_lt elt] at this
    have high : (Y + G - X) &&& G = G := by
      have := congrArg (· / 2 ^ B) h
      simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ pos] at this
      rwa [Nat.div_eq_of_lt d0lt, Nat.div_eq_of_lt elt, Nat.zero_add, Nat.zero_add] at this
    have first : x a ≤ y a := by
      have : e ≤ d0 := low ▸ Nat.and_le_left
      omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact first
    · exact ih tx ty high b hb

end

/-! ### The contribution of one embedding, as a function of the matrix -/

def pairSum (f : ℕ → ℕ → ℤ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => (xs.map fun z => f x z + f z x).sum + pairSum f xs

theorem pairSum_add_mul (f g : ℕ → ℕ → ℤ) (w : ℤ) (es : List ℕ) :
    pairSum (fun i j => f i j + w * g i j) es = pairSum f es + w * pairSum g es := by
  induction es with
  | nil => simp [pairSum]
  | cons x xs ih =>
    have e : (fun z => f x z + w * g x z + (f z x + w * g z x))
        = fun z => (f x z + f z x) + w * (g x z + g z x) := by
      funext z; ring
    simp only [pairSum, ih, e, List.sum_map_add, List.sum_map_mul_left]
    ring

theorem pairSum_mul (g : ℕ → ℕ → ℤ) (w : ℤ) (es : List ℕ) :
    pairSum (fun i j => w * g i j) es = w * pairSum g es := by
  have e : (fun i j => w * g i j) = fun i j => (fun _ _ => (0 : ℤ)) i j + w * g i j := by
    funext i j; ring
  have z : pairSum (fun _ _ => (0 : ℤ)) es = 0 := by
    induction es with
    | nil => rfl
    | cons x xs ih => simp [pairSum, ih]
  rw [e, pairSum_add_mul, z, zero_add]

theorem pairSum_congr (f g : ℕ → ℕ → ℤ) (es : List ℕ)
    (h : ∀ i ∈ es, ∀ j ∈ es, f i j = g i j) : pairSum f es = pairSum g es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∈ x :: xs := List.mem_cons_self ..
    have sub : ∀ z ∈ xs, z ∈ x :: xs := fun z hz => List.mem_cons_of_mem _ hz
    simp only [pairSum]
    rw [ih fun i hi j hj => h i (sub i hi) j (sub j hj)]
    congr 2
    exact List.map_congr_left fun z hz => by
      rw [h x hx z (sub z hz), h z (sub z hz) x hx]

def termQ (M t : ℕ) (f : ℕ → ℕ → ℤ) (es : List ℕ) : ℤ :=
  alpha0 M t * f 0 0
    + alpha1 M t * (es.map fun e => f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1)).sum
    + alpha2 M t * pairSum (fun e e' => f (e + 1) (e' + 1)) es

theorem termQ_add_mul (M t : ℕ) (f g : ℕ → ℕ → ℤ) (w : ℤ) (es : List ℕ) :
    termQ M t (fun i j => f i j + w * g i j) es = termQ M t f es + w * termQ M t g es := by
  have e : (fun e => f 0 (e + 1) + w * g 0 (e + 1) + (f (e + 1) 0 + w * g (e + 1) 0)
        + (f (e + 1) (e + 1) + w * g (e + 1) (e + 1)))
      = fun e => (f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1))
        + w * (g 0 (e + 1) + g (e + 1) 0 + g (e + 1) (e + 1)) := by
    funext e; ring
  unfold termQ
  rw [e, pairSum_add_mul (fun e e' => f (e + 1) (e' + 1)) (fun e e' => g (e + 1) (e' + 1)),
    List.sum_map_add, List.sum_map_mul_left]
  ring

theorem termQ_zero (M t : ℕ) (es : List ℕ) : termQ M t (fun _ _ => 0) es = 0 := by
  have z : pairSum (fun _ _ => (0 : ℤ)) es = 0 := by
    induction es with
    | nil => rfl
    | cons x xs ih => simp [pairSum, ih]
  simp [termQ, z]

/-! ### Weights

Case number `c` has weight `salt + 2 ^ (B (c + 1))`. The lowest digit of every
number is then a fingerprint of the others: the kernel hashes a number by its
lowest bits, and numbers which agree there would collide. -/

def weights (B : ℕ) : ℕ → List Case → List (ℕ × Case)
  | _, [] => []
  | c, C :: cs => (C.salt + 2 ^ (B * (c + 1)), C) :: weights B (c + 1) cs

def dot (wl : List (ℕ × Case)) (f : Case → ℕ) : ℕ := (wl.map fun x => x.1 * f x.2).sum

def dotZ (wl : List (ℕ × Case)) (f : Case → ℤ) : ℤ := (wl.map fun x => (x.1 : ℤ) * f x.2).sum

theorem dot_zero (wl : List (ℕ × Case)) : dot wl (fun _ => 0) = 0 := by
  induction wl with
  | nil => rfl
  | cons a l ih => simp [dot] at ih ⊢

theorem dot_add (wl : List (ℕ × Case)) (f g : Case → ℕ) :
    dot wl f + dot wl g = dot wl fun C => f C + g C := by
  unfold dot
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun x _ => by ring)

theorem dotZ_add (wl : List (ℕ × Case)) (f g : Case → ℤ) :
    dotZ wl f + dotZ wl g = dotZ wl fun C => f C + g C := by
  unfold dotZ
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun x _ => by ring)

theorem dotZ_mul (wl : List (ℕ × Case)) (a : ℤ) (f : Case → ℤ) :
    a * dotZ wl f = dotZ wl fun C => a * f C := by
  unfold dotZ
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun x _ => by ring)

theorem dotZ_nonneg (wl : List (ℕ × Case)) (f : Case → ℤ) (h : ∀ x ∈ wl, 0 ≤ f x.2) :
    0 ≤ dotZ wl f := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (Int.natCast_nonneg _) (h x hx)

theorem dot_cast (wl : List (ℕ × Case)) (f : Case → ℤ) (h : ∀ x ∈ wl, 0 ≤ f x.2) :
    ((dot wl fun C => (f C).toNat : ℕ) : ℤ) = dotZ wl f := by
  unfold dot dotZ
  induction wl with
  | nil => rfl
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
      i, Int.toNat_of_nonneg (h a (List.mem_cons_self ..))]

theorem mem_weights (B c : ℕ) (cs : List Case) : ∀ x ∈ weights B c cs, x.2 ∈ cs := by
  induction cs generalizing c with
  | nil => simp [weights]
  | cons C cs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih _ x hx)

theorem dot_weights (B : ℕ) (f : Case → ℕ) (cs : List Case) (c : ℕ) :
    dot (weights B c cs) f
      = (cs.map fun C => C.salt * f C).sum + 2 ^ (B * (c + 1)) * pack B (cs.map f) := by
  induction cs generalizing c with
  | nil => simp [dot, weights, pack]
  | cons C cs ih =>
    have e : dot (weights B c (C :: cs)) f
        = (C.salt + 2 ^ (B * (c + 1))) * f C + dot (weights B (c + 1) cs) f := rfl
    rw [e, ih, List.map_cons, List.sum_cons, List.map_cons, pack,
      show B * (c + 1 + 1) = B * (c + 1) + B by ring, pow_add]
    ring

/-- The matrix of a block, all cases at once. -/
def packQ (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℤ :=
  dotZ wl fun C => qform C.p t sig (C.items t sig) i j

theorem termQ_packQ (M t sig : ℕ) (wl : List (ℕ × Case)) (es : List ℕ) :
    termQ M t (packQ t sig wl) es
      = dotZ wl fun C => termQ M t (qform C.p t sig (C.items t sig)) es := by
  induction wl with
  | nil => exact termQ_zero M t es
  | cons x wl ih =>
    have e : packQ t sig (x :: wl)
        = fun i j => packQ t sig wl i j + (x.1 : ℤ) * qform x.2.p t sig (x.2.items t sig) i j := by
      funext i j
      show (x.1 : ℤ) * qform x.2.p t sig (x.2.items t sig) i j + packQ t sig wl i j = _
      ring
    rw [e, termQ_add_mul, ih]
    show _ = (x.1 : ℤ) * termQ M t (qform x.2.p t sig (x.2.items t sig)) es
      + dotZ wl fun C => termQ M t (qform C.p t sig (C.items t sig)) es
    ring

theorem pairs_eq (g : ℕ → ℕ → ℤ) (h : ℕ → ℕ) (names : List ℕ) (nd : names.Nodup) :
    (names.map fun a => (names.map fun b => if b = a then 0 else g (h a) (h b)).sum).sum
      = pairSum g (names.map h) := by
  induction names with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨na, nl⟩ := List.nodup_cons.mp nd
    have first : (l.map fun b => if b = a then 0 else g (h a) (h b))
        = l.map fun b => g (h a) (h b) :=
      List.map_congr_left fun b hb => ite_eq_right fun (q : b = a) => na (q ▸ hb)
    have second : (l.map fun a' => ((a :: l).map fun b => if b = a' then 0 else g (h a') (h b)).sum)
        = l.map fun a' => g (h a') (h a)
            + (l.map fun b => if b = a' then 0 else g (h a') (h b)).sum :=
      List.map_congr_left fun a' ha' => by
        have ne : a ≠ a' := fun q => na (q ▸ ha')
        rw [List.map_cons, List.sum_cons, ite_eq_right ne]
    rw [List.map_cons, List.sum_cons, second, List.map_cons, List.sum_cons, ite_eq_left rfl,
      zero_add, first, List.sum_map_add, ih nl]
    simp only [List.map_cons, pairSum, List.map_map, Function.comp_def, List.sum_map_add]
    ring

theorem nodup_restL (φ : List ℕ) : (restL φ).Nodup := by
  unfold restL
  exact List.Nodup.filter _ (by decide)

theorem termL_eq (M t : ℕ) (p : Params) (sig : ℕ) (items : List Item) (H : ℕ) (φ : List ℕ) :
    termL M t (polyOf p t sig items) H φ
      = termQ M t (qform p t sig items) ((restL φ).map (extL H φ)) := by
  unfold termL termQ polyOf
  dsimp only
  simp only [List.map_map, Function.comp_def]
  rw [pairs_eq (fun e e' => qform p t sig items (e + 1) (e' + 1)) (extL H φ) _ (nodup_restL φ)]

/-! ### Loops written with recursors, which the kernel runs much faster -/

noncomputable section

def nthD {α : Type} (l : List α) (n : ℕ) (d : α) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d)
    (fun x _ ih n => Nat.casesOn (motive := fun _ => α) n x (fun m => ih m)) l n

theorem nthD_eq {α : Type} (l : List α) (n : ℕ) (d : α) : nthD l n d = l.getD n d := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

/-! ### The matrices of a block, positive and negative parts apart -/

def pp (z : ℤ) : ℕ := z.toNat
def np (z : ℤ) : ℕ := (-z).toNat

theorem pp_sub_np (z : ℤ) : (pp z : ℤ) - (np z : ℤ) = z := Int.toNat_sub_toNat_neg z

/-- `r + c u + d v`, entry by entry. -/
def addRowK {α : Sort*} (c d : ℕ) (r : List ℕ) : List ℕ → List ℕ → (List ℕ → α) → α :=
  List.rec (motive := fun _ => List ℕ → List ℕ → (List ℕ → α) → α) (fun _ _ k => k [])
    (fun x _ ih u v k =>
      List.casesOn (motive := fun _ => α) u (k []) fun y us =>
        List.casesOn (motive := fun _ => α) v (k []) fun z vs =>
          forceNat (x + c * y + d * z) fun w => ih us vs fun ws => k (w :: ws)) r

theorem addRowK_map {α : Sort*} (c d : ℕ) (f g h : ℕ → ℕ) (l : List ℕ) (k : List ℕ → α) :
    addRowK c d (l.map f) (l.map g) (l.map h) k = k (l.map fun j => f j + c * g j + d * h j) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    show forceNat (f a + c * g a + d * h a) (fun w => addRowK c d (l.map f) (l.map g) (l.map h)
      fun ws => k (w :: ws)) = _
    rw [forceNat_eq, ih]
    rfl

/-- Row `i` gets `w x_i U + w z_i V`. -/
def addMatK {α : Sort*} (w : ℕ) (U V : List ℕ) :
    List ℕ → List ℕ → List (List ℕ) → (List (List ℕ) → α) → α
  | x :: xs, z :: zs, r :: rs, k =>
    forceNat (w * x) fun c => forceNat (w * z) fun d =>
      bif Nat.beq (c + d) 0 then addMatK w U V xs zs rs fun M => k (r :: M)
      else addRowK c d r U V fun r' => addMatK w U V xs zs rs fun M => k (r' :: M)
  | _, _, M, k => k M

def matN (n : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

theorem addMatK_map {α : Sort*} (w n : ℕ) (u v x z : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (l : List ℕ)
    (k : List (List ℕ) → α) :
    addMatK w ((List.range n).map u) ((List.range n).map v) (l.map x) (l.map z)
        (l.map fun i => (List.range n).map (f i)) k
      = k (l.map fun i => (List.range n).map fun j => f i j + w * x i * u j + w * z i * v j) := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, addMatK, forceNat_eq]
    cases h : Nat.beq (w * x i + w * z i) 0
    · simp only [cond_false, addRowK_map, ih]
    · have h0 := Nat.eq_of_beq_eq_true h
      have a : w * x i = 0 := by omega
      have b : w * z i = 0 := by omega
      simp only [cond_true, ih]
      congr 2
      exact List.map_congr_left fun j _ => by rw [a, b]; simp

/-- The entry of the left vector, with the sign of the weight moved into it. -/
def lv (p : Params) (t sig : ℕ) (it : Item) (i : ℕ) : ℤ :=
  if it.weight < 0 then -(it.left p t sig i) else it.left p t sig i

theorem lv_spec (p : Params) (t sig : ℕ) (it : Item) (i : ℕ) :
    (it.weight.natAbs : ℤ) * lv p t sig it i = it.weight * it.left p t sig i := by
  unfold lv
  split
  · next h => rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h)]; ring
  · next h => rw [Int.natAbs_of_nonneg (le_of_not_gt h)]

def qPos (p : Params) (t sig : ℕ) : List Item → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | it :: rest, i, j => qPos p t sig rest i j
      + it.weight.natAbs * pp (lv p t sig it i) * pp (it.right p t sig j)
      + it.weight.natAbs * np (lv p t sig it i) * np (it.right p t sig j)

def qNeg (p : Params) (t sig : ℕ) : List Item → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | it :: rest, i, j => qNeg p t sig rest i j
      + it.weight.natAbs * pp (lv p t sig it i) * np (it.right p t sig j)
      + it.weight.natAbs * np (lv p t sig it i) * pp (it.right p t sig j)

theorem qPos_sub_qNeg (p : Params) (t sig : ℕ) (items : List Item) (i j : ℕ) :
    (qPos p t sig items i j : ℤ) - (qNeg p t sig items i j : ℤ) = qform p t sig items i j := by
  induction items with
  | nil => simp [qPos, qNeg, qform]
  | cons it rest ih =>
    have e : qform p t sig (it :: rest) i j
        = it.weight * it.left p t sig i * it.right p t sig j + qform p t sig rest i j := rfl
    rw [e, ← ih, ← lv_spec p t sig it i]
    have a := pp_sub_np (lv p t sig it i)
    have b := pp_sub_np (it.right p t sig j)
    simp only [qPos, qNeg]
    generalize it.weight.natAbs = w
    generalize lv p t sig it i = x at a ⊢
    generalize it.right p t sig j = y at b ⊢
    push_cast
    linear_combination (w : ℤ) * ((pp y : ℤ) - (np y : ℤ)) * a + (w : ℤ) * x * b

def buildW {α : Sort*} (w : ℕ) (p : Params) (t sig n : ℕ) :
    List Item → List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → α) → α
  | [], P, N, k => k P N
  | it :: rest, P, N, k =>
    forceList ((List.range n).map (lv p t sig it)) fun a =>
    forceList ((List.range n).map (it.right p t sig)) fun b =>
    forceNats (a.map pp) fun ap => forceNats (a.map np) fun an =>
    forceNats (b.map pp) fun bp => forceNats (b.map np) fun bn =>
    forceNat (w * it.weight.natAbs) fun c =>
      addMatK c bp bn ap an P fun P' =>
      addMatK c bn bp ap an N fun N' => buildW w p t sig n rest P' N' k

theorem buildW_eq {α : Sort*} (w : ℕ) (p : Params) (t sig n : ℕ) (items : List Item)
    (f g : ℕ → ℕ → ℕ) (k : List (List ℕ) → List (List ℕ) → α) :
    buildW w p t sig n items (matN n f) (matN n g) k
      = k (matN n fun i j => f i j + w * qPos p t sig items i j)
          (matN n fun i j => g i j + w * qNeg p t sig items i j) := by
  induction items generalizing f g with
  | nil =>
    rw [buildW]
    congr 1 <;> · unfold matN; simp [qPos, qNeg]
  | cons it rest ih =>
    rw [buildW]
    simp only [forceList_eq, forceNats_eq, forceNat_eq, List.map_map]
    unfold matN at ih ⊢
    rw [addMatK_map, addMatK_map, ih]
    congr 1 <;>
    · refine List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_
      simp only [qPos, qNeg, Function.comp_apply]
      ring

def buildCases {α : Sort*} (t sig n : ℕ) :
    List (ℕ × Case) → List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → α) → α
  | [], P, N, k => k P N
  | x :: wl, P, N, k =>
    buildW x.1 x.2.p t sig n (x.2.items t sig) P N fun P' N' => buildCases t sig n wl P' N' k

def packP (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℕ :=
  dot wl fun C => qPos C.p t sig (C.items t sig) i j

def packN (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℕ :=
  dot wl fun C => qNeg C.p t sig (C.items t sig) i j

theorem packP_sub_packN (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) :
    (packP t sig wl i j : ℤ) - (packN t sig wl i j : ℤ) = packQ t sig wl i j := by
  induction wl with
  | nil => rfl
  | cons x wl ih =>
    have a : packP t sig (x :: wl) i j
        = x.1 * qPos x.2.p t sig (x.2.items t sig) i j + packP t sig wl i j := rfl
    have b : packN t sig (x :: wl) i j
        = x.1 * qNeg x.2.p t sig (x.2.items t sig) i j + packN t sig wl i j := rfl
    have c : packQ t sig (x :: wl) i j
        = (x.1 : ℤ) * qform x.2.p t sig (x.2.items t sig) i j + packQ t sig wl i j := rfl
    rw [a, b, c, ← ih, ← qPos_sub_qNeg]
    push_cast
    ring

theorem buildCases_eq {α : Sort*} (t sig n : ℕ) (wl : List (ℕ × Case))
    (f g : ℕ → ℕ → ℕ) (k : List (List ℕ) → List (List ℕ) → α) :
    buildCases t sig n wl (matN n f) (matN n g) k
      = k (matN n fun i j => f i j + packP t sig wl i j)
          (matN n fun i j => g i j + packN t sig wl i j) := by
  induction wl generalizing f g with
  | nil =>
    rw [buildCases]
    congr 1 <;> · unfold matN; simp [packP, packN, dot]
  | cons x wl ih =>
    rw [buildCases, buildW_eq, ih]
    congr 1 <;>
    · unfold matN
      refine List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_
      simp only [packP, packN, dot, List.map_cons, List.sum_cons]
      ring

/-! ### Tables, built by adding one extension code at a time -/

inductive Tr where
  | leaf (v : ℕ)
  | node (l : List Tr)

def Tr.val : Tr → ℕ
  | .leaf v => v
  | .node _ => 0

def Tr.kids : Tr → List Tr
  | .leaf _ => []
  | .node l => l

def Tr.get (T : Tr) (es : List ℕ) : ℕ :=
  List.rec (motive := fun _ => Tr → ℕ) (fun T => T.val)
    (fun e _ ih T => ih (nthD T.kids e (.leaf 0))) es T

def zipAdd (a b : List ℕ) : List ℕ := List.zipWith (· + ·) a b

/-- `p` is the value of the codes chosen so far, `acc e` what the next code `e` adds. -/
def tbuild (S : List (List ℕ)) : ℕ → ℕ → List ℕ → Tr
  | 0, p, _ => .leaf p
  | n + 1, p, acc =>
    .node (List.zipWith (fun a row => tbuild S n (p + a) (zipAdd acc row)) acc S)

def halfSum (s : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.map (s x)).sum + halfSum s xs

theorem get_tbuild (S : List (List ℕ)) (m : ℕ) (hS : S.length = m)
    (hr : ∀ x < m, (S.getD x []).length = m) (es : List ℕ) (p : ℕ) (acc : List ℕ)
    (ha : acc.length = m) (lt : ∀ e ∈ es, e < m) :
    (tbuild S es.length p acc).get es
      = p + (es.map fun e => acc.getD e 0).sum
        + halfSum (fun x z => (S.getD x []).getD z 0) es := by
  induction es generalizing p acc with
  | nil => rfl
  | cons e es ih =>
    have he := lt e (List.mem_cons_self ..)
    have rest : ∀ x ∈ es, x < m := fun x hx => lt x (List.mem_cons_of_mem _ hx)
    have step : (tbuild S (es.length + 1) p acc).get (e :: es)
        = (tbuild S es.length (p + acc.getD e 0) (zipAdd acc (S.getD e []))).get es := by
      show Tr.get (nthD (List.zipWith _ acc S) e (.leaf 0)) es = _
      rw [nthD_eq]
      have l1 : e < acc.length := by omega
      have l2 : e < S.length := by omega
      congr 1
      simp [List.getD_eq_getElem?_getD, l1, l2]
    have len : (zipAdd acc (S.getD e [])).length = m := by
      simp [zipAdd, ha, -List.getD_eq_getElem?_getD, hr e he]
    have entry : ∀ x ∈ es, (zipAdd acc (S.getD e [])).getD x 0
        = acc.getD x 0 + (S.getD e []).getD x 0 := by
      intro x hx
      have l1 : x < acc.length := by have := rest x hx; omega
      have l2 : x < (S.getD e []).length := by rw [hr e he]; exact rest x hx
      have l3 : x < (zipAdd acc (S.getD e [])).length := by rw [len]; exact rest x hx
      simp only [List.getD_eq_getElem?_getD] at l2 l3 ⊢
      rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2, List.getElem?_eq_getElem l3]
      simp [zipAdd]
    rw [List.length_cons, step, ih _ _ len rest, List.map_congr_left entry, List.sum_map_add]
    simp only [List.map_cons, List.sum_cons, halfSum]
    ring

theorem halfSum_pair (f : ℕ → ℕ → ℤ) (s : ℕ → ℕ → ℕ) (o : ℤ) (es : List ℕ)
    (h : ∀ x ∈ es, ∀ z ∈ es, (s x z : ℤ) = f x z + f z x + o) :
    (halfSum s es : ℤ) = pairSum f es + ((es.length * (es.length - 1) / 2 : ℕ) : ℤ) * o := by
  induction es with
  | nil => simp [halfSum, pairSum]
  | cons a l ih =>
    have sub : ∀ z ∈ l, z ∈ a :: l := fun z hz => List.mem_cons_of_mem _ hz
    have i := ih fun x hx z hz => h x (sub x hx) z (sub z hz)
    have row : ((l.map (s a)).sum : ℤ) = (l.map fun z => f a z + f z a).sum + l.length * o := by
      have : ∀ m : List ℕ, (∀ z ∈ m, z ∈ l) →
          ((m.map (s a)).sum : ℤ) = (m.map fun z => f a z + f z a).sum + m.length * o := by
        intro m
        induction m with
        | nil => simp
        | cons b m ih2 =>
          intro hm
          have hb := hm b (List.mem_cons_self ..)
          have j := ih2 fun x hx => hm x (List.mem_cons_of_mem _ hx)
          rw [List.map_cons, List.sum_cons, Nat.cast_add, j,
            h a (List.mem_cons_self ..) b (sub b hb), List.map_cons, List.sum_cons,
            List.length_cons]
          push_cast
          ring
      exact this l fun z hz => hz
    have count : (l.length + 1) * (l.length + 1 - 1) / 2
        = l.length + l.length * (l.length - 1) / 2 := by
      have two : (l.length + 1) * (l.length + 1 - 1)
          = l.length * (l.length - 1) + l.length * 2 := by
        rcases Nat.eq_zero_or_pos l.length with h | h
        · rw [h]
        · obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
          rw [hk]
          simp only [Nat.add_sub_cancel]
          ring
      rw [two, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), Nat.add_comm]
    rw [halfSum, pairSum, List.length_cons, count, Nat.cast_add, row, i]
    push_cast
    ring

/-! ### Binary trees, looked up bit by bit -/

inductive BT (α : Type) where
  | leaf (v : α)
  | node (l r : BT α)

noncomputable def BT.get {α : Type} (T : BT α) : ℕ → α :=
  BT.rec (motive := fun _ => ℕ → α) (fun v _ => v)
    (fun _ _ gl gr i => cond (Nat.beq (i % 2) 0) (gl (i / 2)) (gr (i / 2))) T

def specBT {α : Type} (val : ℕ → α) : ℕ → ℕ → ℕ → BT α
  | 0, a, _ => .leaf (val a)
  | d + 1, a, s => .node (specBT val d a (2 * s)) (specBT val d (a + s) (2 * s))

def mkBT {α : Type} {β : Sort*} (g : ℕ → (α → β) → β) : ℕ → ℕ → ℕ → (BT α → β) → β
  | 0, a, _, k => g a fun v => k (.leaf v)
  | d + 1, a, s, k =>
    mkBT g d a (2 * s) fun l => mkBT g d (a + s) (2 * s) fun r => k (.node l r)

theorem mkBT_eq {α : Type} {β : Sort*} (g : ℕ → (α → β) → β) (val : ℕ → α)
    (h : ∀ i k, g i k = k (val i)) (d a s : ℕ) (k : BT α → β) :
    mkBT g d a s k = k (specBT val d a s) := by
  induction d generalizing a s k with
  | zero => rw [mkBT, h, specBT]
  | succ d ih => simp only [mkBT, ih, specBT]

theorem get_specBT {α : Type} (val : ℕ → α) (d a s i : ℕ) (hi : i < 2 ^ d) :
    (specBT val d a s).get i = val (a + s * i) := by
  induction d generalizing a s i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst this
    show val a = val (a + s * 0)
    rw [Nat.mul_zero, Nat.add_zero]
  | succ d ih =>
    have half : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    have e : (specBT val (d + 1) a s).get i
        = cond (Nat.beq (i % 2) 0) ((specBT val d a (2 * s)).get (i / 2))
            ((specBT val d (a + s) (2 * s)).get (i / 2)) := rfl
    rw [e, ih _ _ _ half, ih _ _ _ half]
    have dm := Nat.div_add_mod i 2
    rcases Nat.mod_two_eq_zero_or_one i with m | m <;> rw [m]
    · show val (a + 2 * s * (i / 2)) = val (a + s * i)
      congr 1
      conv_rhs => rw [← dm, m]
      ring
    · show val (a + s + 2 * s * (i / 2)) = val (a + s * i)
      congr 1
      conv_rhs => rw [← dm, m]
      ring

/-! ### The table of one type -/

theorem packQ_empty (t sig : ℕ) (wl : List (ℕ × Case))
    (h : (wl.all fun x => (x.2.items t sig).isEmpty) = true) :
    packQ t sig wl = fun _ _ => 0 := by
  funext i j
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have e := List.all_eq_true.mp h x hx
  rw [List.isEmpty_iff] at e
  dsimp only
  rw [e]
  simp [qform]


def entN (M : List (List ℕ)) (i j : ℕ) : ℕ := nthD (nthD M i []) j 0

theorem entN_mat (n : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    entN (matN n f) i j = f i j := by
  simp [entN, nthD_eq, matN, hi, hj]

def A0 (M t : ℕ) : ℕ := (alpha0 M t).toNat
def A1 (M t : ℕ) : ℕ := (alpha1 M t).toNat
def A2 (M t : ℕ) : ℕ := (alpha2 M t).toNat

def c0N (M t Off : ℕ) (P N : List (List ℕ)) : ℕ :=
  Off + A0 M t * entN P 0 0 - A0 M t * entN N 0 0

def dN (M t Off : ℕ) (P N : List (List ℕ)) : List ℕ :=
  (List.range (2 ^ (t + 1))).map fun e =>
    Off + A1 M t * (entN P 0 (e + 1) + entN P (e + 1) 0 + entN P (e + 1) (e + 1))
      - A1 M t * (entN N 0 (e + 1) + entN N (e + 1) 0 + entN N (e + 1) (e + 1))

def sN (M t Off : ℕ) (P N : List (List ℕ)) : List (List ℕ) :=
  matN (2 ^ (t + 1)) fun x z =>
    Off + A2 M t * (entN P (x + 1) (z + 1) + entN P (z + 1) (x + 1))
      - A2 M t * (entN N (x + 1) (z + 1) + entN N (z + 1) (x + 1))

def blockTab {β : Sort*} (M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (k : Tr → β) : β :=
  bif wl.all fun x => (x.2.items t sig).isEmpty then
    forceNat Off fun o =>
      k (tbuild (matN (2 ^ (t + 1)) fun _ _ => o) (5 - t) o
        ((List.range (2 ^ (t + 1))).map fun _ => o))
  else
    buildCases t sig (2 ^ (t + 1) + 1) wl (matN (2 ^ (t + 1) + 1) fun _ _ => 0)
      (matN (2 ^ (t + 1) + 1) fun _ _ => 0) fun P N =>
        k (tbuild (sN M t Off P N) (5 - t) (c0N M t Off P N) (dN M t Off P N))

def specBlock (M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) : Tr :=
  bif wl.all fun x => (x.2.items t sig).isEmpty then
    tbuild (matN (2 ^ (t + 1)) fun _ _ => Off) (5 - t) Off
      ((List.range (2 ^ (t + 1))).map fun _ => Off)
  else
    tbuild (sN M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl))) (5 - t)
      (c0N M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl)))
      (dN M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl)))

theorem blockTab_eq {β : Sort*} (M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (k : Tr → β) :
    blockTab M wl Off t sig k = k (specBlock M wl Off t sig) := by
  unfold blockTab specBlock
  cases wl.all fun x => (x.2.items t sig).isEmpty
  · simp only [cond_false]
    rw [buildCases_eq]
    have z : ∀ f : ℕ → ℕ → ℕ,
        (matN (2 ^ (t + 1) + 1) fun i j => 0 + f i j) = matN (2 ^ (t + 1) + 1) f := by
      intro f
      congr 1
      funext i j
      simp
    rw [z, z]
  · simp only [cond_true, forceNat_eq]

/-- Number of ways the value of one embedding was shifted. -/
def shifts (t : ℕ) : ℕ := 1 + (5 - t) + (5 - t) * (5 - t - 1) / 2

theorem toNat_part (Off A p q : ℕ) (x : ℤ) (h : (p : ℤ) - (q : ℤ) = x)
    (pos : 0 ≤ (Off : ℤ) + (A : ℤ) * x) :
    ((Off + A * p - A * q : ℕ) : ℤ) = (Off : ℤ) + (A : ℤ) * x := by
  have e : ((Off + A * p : ℕ) : ℤ) - ((A * q : ℕ) : ℤ) = (Off : ℤ) + (A : ℤ) * x := by
    rw [← h]; push_cast; ring
  have le : A * q ≤ Off + A * p := by
    have : ((A * q : ℕ) : ℤ) ≤ ((Off + A * p : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub le, e]

/-- What the table of a block gives, when no part of it can be negative. -/
theorem get_specBlock (M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (es : List ℕ)
    (len : es.length = 5 - t) (lt : ∀ e ∈ es, e < 2 ^ (t + 1))
    (h0 : 0 ≤ (Off : ℤ) + alpha0 M t * packQ t sig wl 0 0)
    (h1 : ∀ e < 2 ^ (t + 1), 0 ≤ (Off : ℤ) + alpha1 M t * (packQ t sig wl 0 (e + 1)
      + packQ t sig wl (e + 1) 0 + packQ t sig wl (e + 1) (e + 1)))
    (h2 : ∀ x < 2 ^ (t + 1), ∀ z < 2 ^ (t + 1), 0 ≤ (Off : ℤ) + alpha2 M t
      * (packQ t sig wl (x + 1) (z + 1) + packQ t sig wl (z + 1) (x + 1))) :
    (((specBlock M wl Off t sig).get es : ℕ) : ℤ)
      = termQ M t (packQ t sig wl) es + shifts t * (Off : ℤ) := by
  set m := 2 ^ (t + 1) with hm
  have mpos : 0 < m := Nat.pow_pos (by norm_num)
  have a0 : ((A0 M t : ℕ) : ℤ) = alpha0 M t := Int.toNat_of_nonneg (by unfold alpha0; positivity)
  have a1 : ((A1 M t : ℕ) : ℤ) = alpha1 M t := Int.toNat_of_nonneg (by unfold alpha1; positivity)
  have a2 : ((A2 M t : ℕ) : ℤ) = alpha2 M t := Int.toNat_of_nonneg (by unfold alpha2; positivity)
  have count : (shifts t : ℤ) * (Off : ℤ) = (Off : ℤ) + es.length * (Off : ℤ)
      + ((es.length * (es.length - 1) / 2 : ℕ) : ℤ) * (Off : ℤ) := by
    rw [len, shifts]; push_cast; ring
  have core : ∀ (S : List (List ℕ)) (p : ℕ) (acc : List ℕ), S.length = m →
      (∀ x < m, (S.getD x []).length = m) → acc.length = m →
      (p : ℤ) = (Off : ℤ) + alpha0 M t * packQ t sig wl 0 0 →
      (∀ e < m, ((acc.getD e 0 : ℕ) : ℤ) = alpha1 M t * (packQ t sig wl 0 (e + 1)
        + packQ t sig wl (e + 1) 0 + packQ t sig wl (e + 1) (e + 1)) + (Off : ℤ)) →
      (∀ x < m, ∀ z < m, (((S.getD x []).getD z 0 : ℕ) : ℤ)
        = alpha2 M t * packQ t sig wl (x + 1) (z + 1)
          + alpha2 M t * packQ t sig wl (z + 1) (x + 1) + (Off : ℤ)) →
      (((tbuild S (5 - t) p acc).get es : ℕ) : ℤ)
        = termQ M t (packQ t sig wl) es + shifts t * (Off : ℤ) := by
    intro S p acc hS hr ha hp hacc hs
    rw [← len, get_tbuild S m hS hr es p acc ha lt, Nat.cast_add, Nat.cast_add, hp, count]
    have s1 : ∀ l : List ℕ, (∀ e ∈ l, e < m) →
        (((l.map fun e => acc.getD e 0).sum : ℕ) : ℤ)
          = alpha1 M t * (l.map fun e => packQ t sig wl 0 (e + 1) + packQ t sig wl (e + 1) 0
              + packQ t sig wl (e + 1) (e + 1)).sum + l.length * (Off : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro hl
        rw [List.map_cons, List.sum_cons, Nat.cast_add, hacc b (hl b (List.mem_cons_self ..)),
          ih fun x hx => hl x (List.mem_cons_of_mem _ hx), List.map_cons, List.sum_cons,
          List.length_cons]
        push_cast
        ring
    have s2 := halfSum_pair (fun x z => alpha2 M t * packQ t sig wl (x + 1) (z + 1))
      (fun x z => (S.getD x []).getD z 0) (Off : ℤ) es fun x hx z hz => hs x (lt x hx) z (lt z hz)
    rw [s1 es lt, s2, pairSum_mul (fun x z => packQ t sig wl (x + 1) (z + 1))]
    unfold termQ
    ring
  unfold specBlock
  cases h : wl.all fun x => (x.2.items t sig).isEmpty
  · simp only [cond_false]
    have hP : ∀ i j, i < m + 1 → j < m + 1 → (entN (matN (m + 1) (packP t sig wl)) i j : ℤ)
        - (entN (matN (m + 1) (packN t sig wl)) i j : ℤ) = packQ t sig wl i j := by
      intro i j hi hj
      rw [entN_mat _ _ _ _ hi hj, entN_mat _ _ _ _ hi hj, packP_sub_packN]
    refine core _ _ _ (by simp [sN, matN, ← hm]) (fun x hx => ?_) (by simp [dN, ← hm]) ?_
      (fun e he => ?_) (fun x hx z hz => ?_)
    · simp [sN, matN, ← hm, hx]
    · rw [c0N, toNat_part Off (A0 M t) _ _ _ (hP 0 0 (by omega) (by omega)) (by rw [a0]; exact h0),
        a0]
    · have g : (dN M t Off (matN (m + 1) (packP t sig wl))
          (matN (m + 1) (packN t sig wl))).getD e 0
          = Off + A1 M t * (entN (matN (m + 1) (packP t sig wl)) 0 (e + 1)
              + entN (matN (m + 1) (packP t sig wl)) (e + 1) 0
              + entN (matN (m + 1) (packP t sig wl)) (e + 1) (e + 1))
            - A1 M t * (entN (matN (m + 1) (packN t sig wl)) 0 (e + 1)
              + entN (matN (m + 1) (packN t sig wl)) (e + 1) 0
              + entN (matN (m + 1) (packN t sig wl)) (e + 1) (e + 1)) := by
        simp [dN, ← hm, he]
      rw [g, toNat_part Off (A1 M t) _ _ (packQ t sig wl 0 (e + 1) + packQ t sig wl (e + 1) 0
          + packQ t sig wl (e + 1) (e + 1)) (by
        rw [← hP 0 (e + 1) (by omega) (by omega), ← hP (e + 1) 0 (by omega) (by omega),
          ← hP (e + 1) (e + 1) (by omega) (by omega)]
        push_cast
        ring) (by rw [a1]; exact h1 e he), a1]
      ring
    · have g : ((sN M t Off (matN (m + 1) (packP t sig wl))
          (matN (m + 1) (packN t sig wl))).getD x []).getD z 0
          = Off + A2 M t * (entN (matN (m + 1) (packP t sig wl)) (x + 1) (z + 1)
              + entN (matN (m + 1) (packP t sig wl)) (z + 1) (x + 1))
            - A2 M t * (entN (matN (m + 1) (packN t sig wl)) (x + 1) (z + 1)
              + entN (matN (m + 1) (packN t sig wl)) (z + 1) (x + 1)) := by
        simp [sN, matN, ← hm, hx, hz]
      rw [g, toNat_part Off (A2 M t) _ _ (packQ t sig wl (x + 1) (z + 1)
          + packQ t sig wl (z + 1) (x + 1)) (by
        rw [← hP (x + 1) (z + 1) (by omega) (by omega), ← hP (z + 1) (x + 1) (by omega) (by omega)]
        push_cast
        ring) (by rw [a2]; exact h2 x hx z hz), a2]
      ring
  · simp only [cond_true]
    have q : packQ t sig wl = fun _ _ => 0 := packQ_empty t sig wl h
    refine core _ _ _ (by simp [matN, ← hm]) (fun x hx => by simp [matN, ← hm, hx])
      (by simp [← hm]) (by simp [q]) (fun e he => by simp [q, ← hm, he])
      (fun x hx z hz => by simp [q, matN, ← hm, hx, hz])

/-! ### Reading the codes off a representative -/

def bitAt (H p : ℕ) : ℕ := (H >>> p) % 2

def gather (H : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => bitAt H p + 2 * ih) l

theorem gather_eq (H : ℕ) (l : List ℕ) : gather H l = fromBits (l.map H.testBit) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    show bitAt H p + 2 * gather H ps = _
    rw [List.map_cons, fromBits, ih, bitAt, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

theorem fromBits_append (l l' : List Bool) :
    fromBits (l ++ l') = fromBits l + 2 ^ l.length * fromBits l' := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    simp only [List.cons_append, fromBits, ih, List.length_cons, pow_succ]
    ring

theorem gather_append (H : ℕ) (l l' : List ℕ) :
    gather H (l ++ l') = gather H l + 2 ^ l.length * gather H l' := by
  rw [gather_eq, gather_eq, gather_eq, List.map_append, fromBits_append, List.length_map]

theorem gather_lt (H : ℕ) (l : List ℕ) : gather H l < 2 ^ l.length := by
  rw [gather_eq]
  simpa using fromBits_lt (l.map H.testBit)

theorem extL_gather (H : ℕ) (φ : List ℕ) (a : ℕ) :
    extL H φ a = gather H (φ.map (pos a) ++ [pos a a]) := by
  rw [gather_eq, List.map_append, List.map_map]
  rfl

def sigPos : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: rest, prev => (prev.map (pos a) ++ [pos a a]) ++ sigPos rest (prev ++ [a])

def codePos (φ : List ℕ) : List (List ℕ) := (restL φ).map fun a => φ.map (pos a) ++ [pos a a]

theorem codePos_gather (H : ℕ) (φ : List ℕ) :
    (codePos φ).map (gather H) = (restL φ).map (extL H φ) := by
  rw [codePos, List.map_map]
  exact List.map_congr_left fun a _ => (extL_gather H φ a).symm

theorem codeL_gather (H : ℕ) (l prev : List ℕ) (u : ℕ) (h : prev.length = u) :
    codeL H l prev u = 2 ^ tri u * gather H (sigPos l prev) := by
  induction l generalizing prev u with
  | nil => simp [codeL, sigPos, gather]
  | cons a rest ih =>
    have len : (prev.map (pos a) ++ [pos a a]).length = u + 1 := by simp [h]
    rw [codeL, sigPos, gather_append, len, ← extL_gather,
      ih (prev ++ [a]) (u + 1) (by simp [h]), tri_succ, pow_add]
    ring

theorem shape : ∀ t < 5, ∀ φ ∈ phisL t,
    φ.length = t ∧ (restL φ).length = 5 - t ∧ (sigPos φ []).length = tri t := by
  decide

theorem codeL_eq_gather (H : ℕ) (φ : List ℕ) : codeL H φ [] 0 = gather H (sigPos φ []) := by
  rw [codeL_gather H φ [] 0 rfl]
  simp [tri]

theorem codeL_lt_of_mem (H t : ℕ) (ht : t < 5) (φ : List ℕ) (h : φ ∈ phisL t) :
    codeL H φ [] 0 < 2 ^ tri t := by
  rw [codeL_eq_gather, ← (shape t ht φ h).2.2]
  exact gather_lt _ _

/-! ### The walk -/

def mapNats {α : Sort*} (f : List ℕ → ℕ) (l : List (List ℕ)) : (List ℕ → α) → α :=
  List.rec (motive := fun _ => (List ℕ → α) → α) (fun k => k [])
    (fun x _ ih k => forceNat (f x) fun y => ih fun ys => k (y :: ys)) l

theorem mapNats_eq {α : Sort*} (f : List ℕ → ℕ) (l : List (List ℕ)) (k : List ℕ → α) :
    mapNats f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    show forceNat (f x) (fun y => mapNats f xs fun ys => k (y :: ys)) = _
    rw [forceNat_eq, ih]
    rfl

def oneVal (T : BT Tr) (H : ℕ) (x : List ℕ × List (List ℕ)) : ℕ :=
  forceNat (gather H x.1) fun s => mapNats (gather H) x.2 fun es => (T.get s).get es

def sumMap {α : Type} (f : α → ℕ) (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => f x + ih) l

theorem sumMap_cons {α : Type} (f : α → ℕ) (a : α) (l : List α) :
    sumMap f (a :: l) = f a + sumMap f l := rfl

theorem sumMap_map {α β : Type} (f : β → ℕ) (g : α → β) (l : List α) :
    sumMap f (l.map g) = sumMap (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, sumMap_cons, sumMap_cons, ih]

theorem sumMap_congr {α : Type} (f g : α → ℕ) (l : List α) (h : ∀ a ∈ l, f a = g a) :
    sumMap f l = sumMap g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumMap_cons, sumMap_cons, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem sumMap_dot {β : Type} (wl : List (ℕ × Case)) (g : Case → β → ℕ) (l : List β) :
    sumMap (fun b => dot wl fun C => g C b) l = dot wl fun C => sumMap (g C) l := by
  induction l with
  | nil =>
    show 0 = dot wl fun _ => 0
    rw [dot_zero]
  | cons b l ih =>
    rw [sumMap_cons, ih, dot_add]
    rfl

theorem sumMap_cast {α : Type} (f : α → ℤ) (off : ℤ) (l : List α)
    (h : ∀ a ∈ l, 0 ≤ f a + off) :
    ((sumMap (fun a => (f a + off).toNat) l : ℕ) : ℤ) = (l.map f).sum + l.length * off := by
  induction l with
  | nil => simp [sumMap]
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [sumMap_cons, Nat.cast_add, i, Int.toNat_of_nonneg (h a (List.mem_cons_self ..)),
      List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    ring

def planT (t : ℕ) : List (List ℕ × List (List ℕ)) :=
  (phisL t).map fun φ => (sigPos φ [], codePos φ)

def forceLists {α : Sort*} : List (List ℕ) → (List (List ℕ) → α) → α
  | [], k => k []
  | x :: xs, k => forceNats x fun y => forceLists xs fun ys => k (y :: ys)

theorem forceLists_eq {α : Sort*} (l : List (List ℕ)) (k : List (List ℕ) → α) :
    forceLists l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceLists, forceNats_eq, ih]

def forcePlan {α : Sort*} :
    List (List ℕ × List (List ℕ)) → (List (List ℕ × List (List ℕ)) → α) → α
  | [], k => k []
  | x :: xs, k => forceNats x.1 fun a => forceLists x.2 fun b => forcePlan xs fun ys =>
      k ((a, b) :: ys)

theorem forcePlan_eq {α : Sort*} (l : List (List ℕ × List (List ℕ)))
    (k : List (List ℕ × List (List ℕ)) → α) : forcePlan l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forcePlan, forceNats_eq, forceLists_eq, ih, Prod.mk.eta]

def allB (f : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => bif f x then ih else false) l

theorem allB_mem (f : ℕ → Bool) (l : List ℕ) (h : allB f l = true) : ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : allB f (a :: l) = bif f a then allB f l else false := rfl
    rw [e] at h
    cases ha : f a
    · rw [ha] at h; simp at h
    · rw [ha] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih h x hx

def chkRep (Ts : List ℕ) (G : ℕ) (W : ℕ → ℕ) (H : ℕ) : Bool :=
  forceNat (W H) fun w => forceNat (nthD Ts (redsL H) 0 + G - w) fun d => Nat.beq (d &&& G) G

def packedOk (B M : ℕ) (cs : List Case) (reps : List ℕ) : Bool :=
  forceNat (2 ^ (B - 29)) fun off =>
  forceNat (dot (weights B 0 cs) fun _ => off) fun Off =>
  forceNat (2 ^ B * pack B (cs.map fun _ => 2 ^ (B - 1))) fun G =>
  forceNats ((List.range 6).map fun k =>
    2 ^ (B - 1) + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + 451 * (off : ℤ)).toNat))
    fun Ts =>
  forcePlan (planT 0) fun P0 => forcePlan (planT 1) fun P1 =>
  forcePlan (planT 2) fun P2 => forcePlan (planT 3) fun P3 =>
  mkBT (fun s k => blockTab M (weights B 0 cs) Off 0 s k) (tri 0) 0 1 fun T0 =>
  mkBT (fun s k => blockTab M (weights B 0 cs) Off 1 s k) (tri 1) 0 1 fun T1 =>
  mkBT (fun s k => blockTab M (weights B 0 cs) Off 2 s k) (tri 2) 0 1 fun T2 =>
  mkBT (fun s k => blockTab M (weights B 0 cs) Off 3 s k) (tri 3) 0 1 fun T3 =>
  allB (chkRep Ts G fun H =>
    sumMap (oneVal T0 H) P0 + sumMap (oneVal T1 H) P1 + sumMap (oneVal T2 H) P2
      + sumMap (oneVal T3 H) P3) reps

/-! ### What each case has to satisfy -/

/-- No block has four placed vertices. -/
def noFour (items : Items) : Bool := (List.range (2 ^ tri 4)).all fun s => (items 4 s).isEmpty

def coefT (M t : ℕ) : ℤ :=
  alpha0 M t + alpha1 M t * (3 * ((5 - t : ℕ) : ℤ)) + alpha2 M t * (((5 - t) * (4 - t) : ℕ) : ℤ)

def vnorm (v : ℕ → ℤ) (l : List ℕ) : ℕ := l.foldr (fun i m => max (v i).natAbs m) 0

def itemBound (p : Params) (t sig : ℕ) (items : List Item) : ℕ :=
  (items.map fun it => it.weight.natAbs * vnorm (it.left p t sig) (List.range (2 ^ (t + 1) + 1))
    * vnorm (it.right p t sig) (List.range (2 ^ (t + 1) + 1))).sum

def caseOk (B M : ℕ) (C : Case) : Bool :=
  decide (C.p.N - 1 = M) && decide (C.salt < 4096) && noFour C.items &&
  ((List.range 4).all fun t => (List.range (2 ^ tri t)).all fun s =>
    decide (coefT M t * itemBound C.p t s (C.items t s) ≤ ((2 ^ (B - 29) : ℕ) : ℤ))) &&
  ((List.range 6).all fun k => decide ((C.bnd.getD k 0).natAbs ≤ 451 * 2 ^ (B - 29)))

theorem le_vnorm (v : ℕ → ℤ) (l : List ℕ) (i : ℕ) (h : i ∈ l) : (v i).natAbs ≤ vnorm v l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem abs_qform_le (p : Params) (t sig : ℕ) (items : List Item) (i j : ℕ)
    (hi : i < 2 ^ (t + 1) + 1) (hj : j < 2 ^ (t + 1) + 1) :
    |qform p t sig items i j| ≤ (itemBound p t sig items : ℤ) := by
  induction items with
  | nil => simp [qform, itemBound]
  | cons it items ih =>
    have e : qform p t sig (it :: items) i j
        = it.weight * it.left p t sig i * it.right p t sig j + qform p t sig items i j := rfl
    have e' : itemBound p t sig (it :: items)
        = it.weight.natAbs * vnorm (it.left p t sig) (List.range (2 ^ (t + 1) + 1))
            * vnorm (it.right p t sig) (List.range (2 ^ (t + 1) + 1))
          + itemBound p t sig items := rfl
    have l := le_vnorm (it.left p t sig) _ i (List.mem_range.mpr hi)
    have r := le_vnorm (it.right p t sig) _ j (List.mem_range.mpr hj)
    have one : |it.weight * it.left p t sig i * it.right p t sig j|
        ≤ ((it.weight.natAbs * vnorm (it.left p t sig) (List.range (2 ^ (t + 1) + 1))
            * vnorm (it.right p t sig) (List.range (2 ^ (t + 1) + 1)) : ℕ) : ℤ) := by
      rw [abs_mul, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs (it.left p t sig i),
        Int.abs_eq_natAbs (it.right p t sig j)]
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul le_rfl l) r
    rw [e, e', Nat.cast_add]
    exact le_trans (abs_add_le _ _) (add_le_add one ih)

theorem abs_sum_le_length (g : ℕ → ℤ) (c : ℤ) (es : List ℕ) (h : ∀ e ∈ es, |g e| ≤ c) :
    |(es.map g).sum| ≤ es.length * c := by
  induction es with
  | nil => simp
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add ha i) (le_of_eq ?_))
    push_cast
    ring

theorem abs_pairSum_le (g : ℕ → ℕ → ℤ) (c : ℤ) (es : List ℕ)
    (h : ∀ i ∈ es, ∀ j ∈ es, |g i j| ≤ c) :
    |pairSum g es| ≤ es.length * ((es.length : ℤ) - 1) * c := by
  induction es with
  | nil => simp [pairSum]
  | cons a l ih =>
    have sub : ∀ z ∈ l, z ∈ a :: l := fun z hz => List.mem_cons_of_mem _ hz
    have i := ih fun x hx y hy => h x (sub x hx) y (sub y hy)
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have s := abs_sum_le_length (fun z => g a z + g z a) (2 * c) l fun z hz => by
      have p := h a ha z (sub z hz)
      have q := h z (sub z hz) a ha
      exact le_trans (abs_add_le _ _) (by omega)
    rw [pairSum, List.length_cons]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add s i) (le_of_eq ?_))
    push_cast
    ring

theorem alpha0_nonneg (M t : ℕ) : 0 ≤ alpha0 M t := by unfold alpha0; positivity

theorem alpha1_nonneg (M t : ℕ) : 0 ≤ alpha1 M t := by unfold alpha1; positivity

theorem alpha2_nonneg (M t : ℕ) : 0 ≤ alpha2 M t := by unfold alpha2; positivity

theorem abs_termQ_le (M t : ℕ) (ht : t < 4) (f : ℕ → ℕ → ℤ) (c : ℤ) (es : List ℕ)
    (h : ∀ i j, i < 2 ^ (t + 1) + 1 → j < 2 ^ (t + 1) + 1 → |f i j| ≤ c)
    (lt : ∀ e ∈ es, e < 2 ^ (t + 1)) (len : es.length = 5 - t) :
    |termQ M t f es| ≤ coefT M t * c := by
  have pos : 0 < 2 ^ (t + 1) := Nat.pow_pos (by norm_num)
  have h0 := h 0 0 (by omega) (by omega)
  have h1 := abs_sum_le_length (fun e => f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1)) (3 * c) es
    fun e he => by
      have l := lt e he
      have a := h 0 (e + 1) (by omega) (by omega)
      have b := h (e + 1) 0 (by omega) (by omega)
      have d := h (e + 1) (e + 1) (by omega) (by omega)
      exact le_trans (abs_add_three _ _ _) (by omega)
  have h2 := abs_pairSum_le (fun e e' => f (e + 1) (e' + 1)) c es fun i hi j hj => by
    have li := lt i hi
    have lj := lt j hj
    exact h _ _ (by omega) (by omega)
  have e2 : (es.length : ℤ) * ((es.length : ℤ) - 1) = (((5 - t) * (4 - t) : ℕ) : ℤ) := by
    rw [len]
    interval_cases t <;> rfl
  rw [e2] at h2
  rw [len] at h1
  have a0 := alpha0_nonneg M t
  have a1 := alpha1_nonneg M t
  have a2 := alpha2_nonneg M t
  unfold termQ coefT
  refine le_trans (abs_add_three _ _ _) ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg a1, abs_of_nonneg a2]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 a0)
    (mul_le_mul_of_nonneg_left h1 a1)) (mul_le_mul_of_nonneg_left h2 a2)) (le_of_eq ?_)
  ring

/-! ### From the check to the cases -/

def tv (C : Case) (M H t : ℕ) (φ : List ℕ) : ℤ :=
  termQ M t (qform C.p t (codeL H φ [] 0) (C.items t (codeL H φ [] 0))) ((restL φ).map (extL H φ))

theorem valueL_eq (C : Case) (H : ℕ) (four : noFour C.items = true) :
    valueL C.p C.items H
      = ((phisL 0).map (tv C (C.p.N - 1) H 0)).sum + ((phisL 1).map (tv C (C.p.N - 1) H 1)).sum
        + ((phisL 2).map (tv C (C.p.N - 1) H 2)).sum
        + ((phisL 3).map (tv C (C.p.N - 1) H 3)).sum := by
  have level : ∀ t, ((phisL t).map fun φ =>
        let s := codeL H φ [] 0
        let its := C.items t s
        if its.isEmpty then (0 : ℤ) else termL (C.p.N - 1) t (polyOf C.p t s its) H φ)
      = (phisL t).map (tv C (C.p.N - 1) H t) := by
    intro t
    refine List.map_congr_left fun φ _ => ?_
    dsimp only
    unfold tv
    split
    · next e =>
      rw [List.isEmpty_iff] at e
      rw [e]
      have z : qform C.p t (codeL H φ [] 0) [] = fun _ _ => 0 := by
        funext i j; simp [qform]
      rw [z, termQ_zero]
    · exact termL_eq _ _ _ _ _ _ _
  have z : ((phisL 4).map fun φ =>
      let s := codeL H φ [] 0
      let its := C.items 4 s
      if its.isEmpty then (0 : ℤ) else termL (C.p.N - 1) 4 (polyOf C.p 4 s its) H φ).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    have lt := codeL_lt_of_mem H 4 (by norm_num) φ hφ
    have e := List.all_eq_true.mp four _ (List.mem_range.mpr lt)
    simp only [e, ite_true]
  unfold valueL
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [level 0, level 1, level 2, level 3, z]
  ring

theorem parts_le (M t : ℕ) (ht : t < 4) (q c off : ℤ) (hc : 0 ≤ c) (h : coefT M t * c ≤ off) :
    alpha0 M t * c ≤ off ∧ alpha1 M t * (3 * c) ≤ off ∧ alpha2 M t * (2 * c) ≤ off := by
  have a0 := alpha0_nonneg M t
  have a1 := alpha1_nonneg M t
  have a2 := alpha2_nonneg M t
  have k1 : (1 : ℤ) ≤ ((5 - t : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ 5 - t)
  have k2 : (2 : ℤ) ≤ (((5 - t) * (4 - t) : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ≤ (5 - t) * (4 - t) by interval_cases t <;> decide)
  have x0 : 0 ≤ alpha0 M t * c := mul_nonneg a0 hc
  have x1 : alpha1 M t * (3 * c) ≤ alpha1 M t * (3 * ((5 - t : ℕ) : ℤ)) * c := by
    have : alpha1 M t * (3 * c) * 1 ≤ alpha1 M t * (3 * c) * ((5 - t : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left k1 (mul_nonneg a1 (by omega))
    linear_combination this
  have x2 : alpha2 M t * (2 * c) ≤ alpha2 M t * (((5 - t) * (4 - t) : ℕ) : ℤ) * c := by
    have : alpha2 M t * c * 2 ≤ alpha2 M t * c * (((5 - t) * (4 - t) : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left k2 (mul_nonneg a2 hc)
    linear_combination this
  have y1 : 0 ≤ alpha1 M t * (3 * c) := mul_nonneg a1 (by omega)
  have y2 : 0 ≤ alpha2 M t * (2 * c) := mul_nonneg a2 (by omega)
  have s : coefT M t * c = alpha0 M t * c + alpha1 M t * (3 * ((5 - t : ℕ) : ℤ)) * c
      + alpha2 M t * (((5 - t) * (4 - t) : ℕ) : ℤ) * c := by unfold coefT; ring
  refine ⟨by omega, by omega, by omega⟩

theorem repsOk_of_packed (B M : ℕ) (hB : 29 ≤ B) (cs : List Case) (hcs : cs.length ≤ 64)
    (ok : cs.all (caseOk B M) = true) (reps : List ℕ) (h : packedOk B M cs reps = true)
    (C : Case) (hC : C ∈ cs) : repsOk C.p C.items C.bnd reps = true := by
  set off : ℕ := 2 ^ (B - 29) with hoff
  set wl := weights B 0 cs with hwl
  set Off : ℕ := dot wl fun _ => off with hOff
  have inw : ∀ x ∈ wl, x.2 ∈ cs := mem_weights B 0 cs
  have OffZ : (Off : ℤ) = dotZ wl fun _ => (off : ℤ) := by
    rw [hOff]
    exact dot_cast wl (fun _ => (off : ℤ)) fun _ _ => Int.natCast_nonneg _
  have facts : ∀ C ∈ cs, C.p.N - 1 = M ∧ C.salt < 4096 ∧ noFour C.items = true
      ∧ (∀ t < 4, ∀ s < 2 ^ tri t, coefT M t * itemBound C.p t s (C.items t s) ≤ (off : ℤ))
      ∧ (∀ k < 6, (C.bnd.getD k 0).natAbs ≤ 451 * off) := by
    intro C hC
    have c := List.all_eq_true.mp ok C hC
    simp only [caseOk, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨a, sl⟩, b⟩, d⟩, e⟩ := c
    refine ⟨a, sl, b, fun t ht s hs => ?_, fun k hk => ?_⟩
    · have := List.all_eq_true.mp (List.all_eq_true.mp d t (List.mem_range.mpr ht)) s
        (List.mem_range.mpr hs)
      exact of_decide_eq_true this
    · have := List.all_eq_true.mp e k (List.mem_range.mpr hk)
      exact of_decide_eq_true this
  -- unfold the check
  have tree : ∀ (t : ℕ) (k : BT Tr → Bool),
      mkBT (fun s k => blockTab M wl Off t s k) (tri t) 0 1 k
        = k (specBT (specBlock M wl Off t) (tri t) 0 1) := fun t k =>
    mkBT_eq _ (specBlock M wl Off t) (fun i k => blockTab_eq M wl Off t i k) _ _ _ _
  unfold packedOk at h
  simp only [forceNat_eq, forceNats_eq, forcePlan_eq] at h
  rw [← hoff, ← hwl, ← hOff] at h
  rw [tree 0, tree 1, tree 2, tree 3] at h
  unfold repsOk
  rw [List.all_eq_true]
  intro H hH
  refine decide_eq_true ?_
  have chk := allB_mem _ _ h H hH
  unfold chkRep at chk
  rw [forceNat_eq, forceNat_eq, nthD_eq] at chk
  replace chk := Nat.eq_of_beq_eq_true chk
  -- the bounds on the values of the single cases
  have small : ∀ C ∈ cs, ∀ t < 4, ∀ φ ∈ phisL t, |tv C M H t φ| ≤ (off : ℤ) := by
    intro C hC t ht φ hφ
    obtain ⟨_, _, _, hb, _⟩ := facts C hC
    have s := codeL_lt_of_mem H t (by omega) φ hφ
    have sh := shape t (by omega) φ hφ
    refine le_trans (abs_termQ_le M t ht _ (itemBound C.p t (codeL H φ [] 0)
      (C.items t (codeL H φ [] 0))) _ (fun i j hi hj => abs_qform_le _ _ _ _ _ _ hi hj)
      (fun e he => ?_) (by rw [List.length_map]; exact sh.2.1)) (hb t ht _ s)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact sh.1 ▸ (by
      have := gather_lt H (φ.map (pos a) ++ [pos a a])
      rw [← extL_gather] at this
      simpa using this)
  have count : ∀ t < 4, 1 ≤ shifts t := fun t _ => by unfold shifts; omega
  have nonneg : ∀ C ∈ cs, ∀ t < 4, ∀ φ ∈ phisL t, 0 ≤ tv C M H t φ + shifts t * (off : ℤ) := by
    intro C hC t ht φ hφ
    have a := (abs_le.mp (small C hC t ht φ hφ)).1
    have b : (off : ℤ) ≤ (shifts t : ℤ) * off := by
      have := Nat.mul_le_mul_right off (count t ht)
      rw [one_mul] at this
      exact_mod_cast this
    omega
  -- one embedding
  have one : ∀ t < 4, ∀ φ ∈ phisL t,
      oneVal (specBT (specBlock M wl Off t) (tri t) 0 1) H (sigPos φ [], codePos φ)
        = dot wl fun C => (tv C M H t φ + shifts t * (off : ℤ)).toNat := by
    intro t ht φ hφ
    have sh := shape t (by omega) φ hφ
    have s := codeL_lt_of_mem H t (by omega) φ hφ
    set sig := codeL H φ [] 0 with hsig
    set es := (restL φ).map (extL H φ) with hes
    have lts : ∀ e ∈ es, e < 2 ^ (t + 1) := by
      intro e he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
      have := gather_lt H (φ.map (pos a) ++ [pos a a])
      rw [← extL_gather] at this
      simpa [sh.1] using this
    have len : es.length = 5 - t := by rw [hes, List.length_map]; exact sh.2.1
    have pq : ∀ C ∈ cs, ∀ i j, i < 2 ^ (t + 1) + 1 → j < 2 ^ (t + 1) + 1 →
        |qform C.p t sig (C.items t sig) i j| ≤ (itemBound C.p t sig (C.items t sig) : ℤ) :=
      fun C _ i j hi hj => abs_qform_le _ _ _ _ _ _ hi hj
    have le : ∀ C ∈ cs, alpha0 M t * (itemBound C.p t sig (C.items t sig) : ℤ) ≤ off
        ∧ alpha1 M t * (3 * (itemBound C.p t sig (C.items t sig) : ℤ)) ≤ off
        ∧ alpha2 M t * (2 * (itemBound C.p t sig (C.items t sig) : ℤ)) ≤ off := by
      intro C hC
      exact parts_le M t ht 0 _ _ (Int.natCast_nonneg _) ((facts C hC).2.2.2.1 t ht sig s)
    have part : ∀ (A : ℤ) (f : Case → ℤ), (∀ C ∈ cs, |A * f C| ≤ (off : ℤ)) →
        0 ≤ (Off : ℤ) + A * dotZ wl f := fun A f hf => by
      rw [OffZ, dotZ_mul, dotZ_add]
      refine dotZ_nonneg _ _ fun x hx => ?_
      have := (abs_le.mp (hf x.2 (inw x hx))).1
      omega
    have mpos : 0 < 2 ^ (t + 1) := Nat.pow_pos (by norm_num)
    have absA : ∀ (A x y : ℤ), 0 ≤ A → |x| ≤ y → |A * x| ≤ A * y := fun A x y hA hx => by
      rw [abs_mul, abs_of_nonneg hA]; exact mul_le_mul_of_nonneg_left hx hA
    have v : (((specBlock M wl Off t sig).get es : ℕ) : ℤ)
        = termQ M t (packQ t sig wl) es + shifts t * (Off : ℤ) := by
      refine get_specBlock M wl Off t sig es len lts ?_ (fun e he => ?_) (fun x hx z hz => ?_)
      · exact part _ _ fun C hC => le_trans (absA _ _ _ (alpha0_nonneg M t)
          (pq C hC 0 0 (by omega) (by omega))) (le C hC).1
      · unfold packQ
        rw [dotZ_add, dotZ_add]
        refine part _ _ fun C hC => le_trans (absA _ _ _ (alpha1_nonneg M t) ?_) (le C hC).2.1
        have a := pq C hC 0 (e + 1) (by omega) (by omega)
        have b := pq C hC (e + 1) 0 (by omega) (by omega)
        have d := pq C hC (e + 1) (e + 1) (by omega) (by omega)
        exact le_trans (abs_add_three _ _ _) (by omega)
      · unfold packQ
        rw [dotZ_add]
        refine part _ _ fun C hC => le_trans (absA _ _ _ (alpha2_nonneg M t) ?_) (le C hC).2.2
        have a := pq C hC (x + 1) (z + 1) (by omega) (by omega)
        have b := pq C hC (z + 1) (x + 1) (by omega) (by omega)
        exact le_trans (abs_add_le _ _) (by omega)
    have tq : termQ M t (packQ t sig wl) es + shifts t * (Off : ℤ)
        = dotZ wl fun C => tv C M H t φ + shifts t * (off : ℤ) := by
      rw [termQ_packQ, OffZ, dotZ_mul, dotZ_add]
      rfl
    have i : (codePos φ).map (gather H) = es := codePos_gather H φ
    unfold oneVal
    dsimp only
    rw [forceNat_eq, mapNats_eq, ← codeL_eq_gather, ← hsig, i, get_specBT _ _ _ _ _ s,
      Nat.zero_add, Nat.one_mul]
    have d := dot_cast wl (fun C => tv C M H t φ + shifts t * (off : ℤ))
      fun x hx => nonneg x.2 (inw x hx) t ht φ hφ
    exact_mod_cast (v.trans tq).trans d.symm
  have level : ∀ t < 4,
      sumMap (oneVal (specBT (specBlock M wl Off t) (tri t) 0 1) H) (planT t)
        = dot wl fun C =>
            sumMap (fun φ => (tv C M H t φ + shifts t * (off : ℤ)).toNat) (phisL t) := by
    intro t ht
    rw [planT, sumMap_map, sumMap_congr _ _ _ (one t ht), sumMap_dot]
  dsimp only at chk
  rw [level 0 (by norm_num), level 1 (by norm_num), level 2 (by norm_num),
    level 3 (by norm_num), dot_add, dot_add, dot_add] at chk
  -- the sum of the four levels is the shifted value
  have total : ∀ C ∈ cs,
      sumMap (fun φ => (tv C M H 0 φ + shifts 0 * (off : ℤ)).toNat) (phisL 0)
        + sumMap (fun φ => (tv C M H 1 φ + shifts 1 * (off : ℤ)).toNat) (phisL 1)
        + sumMap (fun φ => (tv C M H 2 φ + shifts 2 * (off : ℤ)).toNat) (phisL 2)
        + sumMap (fun φ => (tv C M H 3 φ + shifts 3 * (off : ℤ)).toNat) (phisL 3)
        = (valueL C.p C.items H + 451 * (off : ℤ)).toNat
      ∧ 0 ≤ valueL C.p C.items H + 451 * (off : ℤ)
      ∧ valueL C.p C.items H ≤ 451 * (off : ℤ) := by
    intro C hC
    obtain ⟨hM, _, four, _, _⟩ := facts C hC
    have c : ∀ t < 4,
        ((sumMap (fun φ => (tv C M H t φ + shifts t * (off : ℤ)).toNat) (phisL t) : ℕ) : ℤ)
          = ((phisL t).map (tv C M H t)).sum + (phisL t).length * (shifts t * (off : ℤ)) :=
      fun t ht => sumMap_cast _ _ _ (nonneg C hC t ht)
    have b : ∀ t < 4, |((phisL t).map (tv C M H t)).sum| ≤ (phisL t).length * (off : ℤ) := by
      intro t ht
      have : ∀ (l : List (List ℕ)), (∀ φ ∈ l, |tv C M H t φ| ≤ (off : ℤ)) →
          |(l.map (tv C M H t)).sum| ≤ l.length * (off : ℤ) := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro hl
          have i := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
          have ha := hl a (List.mem_cons_self ..)
          rw [List.map_cons, List.sum_cons, List.length_cons]
          refine le_trans (abs_add_le _ _) (le_trans (add_le_add ha i) (le_of_eq ?_))
          push_cast
          ring
      exact this _ (small C hC t ht)
    have n0 : (phisL 0).length = 1 := by decide
    have n1 : (phisL 1).length = 5 := by decide
    have n2 : (phisL 2).length = 20 := by decide
    have n3 : (phisL 3).length = 60 := by decide
    have s0 : shifts 0 = 16 := by decide
    have s1 : shifts 1 = 11 := by decide
    have s2 : shifts 2 = 7 := by decide
    have s3 : shifts 3 = 4 := by decide
    have v := valueL_eq C H four
    rw [hM] at v
    have b0 := abs_le.mp (b 0 (by norm_num))
    have b1 := abs_le.mp (b 1 (by norm_num))
    have b2 := abs_le.mp (b 2 (by norm_num))
    have b3 := abs_le.mp (b 3 (by norm_num))
    have c0 := c 0 (by norm_num)
    have c1 := c 1 (by norm_num)
    have c2 := c 2 (by norm_num)
    have c3 := c 3 (by norm_num)
    rw [n0] at b0 c0
    rw [n1] at b1 c1
    rw [n2] at b2 c2
    rw [n3] at b3 c3
    rw [s0] at c0 ⊢
    rw [s1] at c1 ⊢
    rw [s2] at c2 ⊢
    rw [s3] at c3 ⊢
    push_cast at b0 b1 b2 b3 c0 c1 c2 c3 ⊢
    refine ⟨?_, by omega, by omega⟩
    omega
  -- compare the digits
  set k := redsH H with hk
  have kl : redsL H = k := by rw [hk, redsH_eq]
  have k6 : k < 6 := by
    have : redsL H ≤ 5 := by
      unfold redsL
      exact le_trans (List.length_filter_le _ _) (by simp)
    omega
  have Tk : ((List.range 6).map fun k => 2 ^ (B - 1)
        + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + 451 * (off : ℤ)).toNat)).getD (redsL H) 0
      = 2 ^ (B - 1)
        + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + 451 * (off : ℤ)).toNat) := by
    rw [kl]
    simp [k6]
  rw [Tk] at chk
  set val : Case → ℕ := fun C => (valueL C.p C.items H + 451 * (off : ℤ)).toNat with hval
  have walk : dot wl (fun C =>
        sumMap (fun φ => (tv C M H 0 φ + shifts 0 * (off : ℤ)).toNat) (phisL 0)
          + sumMap (fun φ => (tv C M H 1 φ + shifts 1 * (off : ℤ)).toNat) (phisL 1)
          + sumMap (fun φ => (tv C M H 2 φ + shifts 2 * (off : ℤ)).toNat) (phisL 2)
          + sumMap (fun φ => (tv C M H 3 φ + shifts 3 * (off : ℤ)).toNat) (phisL 3))
      = dot wl val := by
    unfold dot
    exact congrArg List.sum (List.map_congr_left fun x hx =>
      congrArg (x.1 * ·) (total x.2 (inw x hx)).1)
  rw [walk, hwl, dot_weights] at chk
  have opos : 0 < off := Nat.pow_pos (by norm_num)
  have big : 2 ^ (B - 1) = off * 268435456 := by
    rw [hoff, show B - 1 = B - 29 + 28 by omega, pow_add]
    norm_num
  have big2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = B - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  have valle : ∀ C ∈ cs, val C ≤ 902 * off := by
    intro C hC
    have t := total C hC
    simp only [hval]
    omega
  have lowle : (cs.map fun C => C.salt * val C).sum ≤ 2 ^ (B - 1) := by
    have : ∀ l : List Case, (∀ C ∈ l, C ∈ cs) →
        (l.map fun C => C.salt * val C).sum ≤ l.length * (4096 * (902 * off)) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hl
        have i := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have ha := hl a (List.mem_cons_self ..)
        have m := Nat.mul_le_mul (le_of_lt (facts a ha).2.1) (valle a ha)
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        omega
    have a := this cs fun _ h => h
    have b := Nat.mul_le_mul_right (4096 * (902 * off)) hcs
    rw [big]
    omega
  set low := (cs.map fun C => C.salt * val C).sum with hlow
  set X := pack B (cs.map val) with hX
  set Y := pack B (cs.map fun C => (C.bnd.getD k 0 + 451 * (off : ℤ)).toNat) with hY
  set G := pack B (cs.map fun _ => 2 ^ (B - 1)) with hG
  rw [show B * (0 + 1) = B by ring] at chk
  have le : X ≤ Y + G := by
    refine pack_le B cs val _ (2 ^ (B - 1)) fun C hC => ?_
    have := valle C hC
    rw [big]; omega
  have pos : 0 < 2 ^ B := Nat.pow_pos (by norm_num)
  have d0 : 2 ^ (B - 1) - low < 2 ^ B := by omega
  have eq : 2 ^ (B - 1) + 2 ^ B * Y + 2 ^ B * G - (low + 2 ^ B * X)
      = (2 ^ (B - 1) - low) + 2 ^ B * (Y + G - X) := by
    have m : 2 ^ B * X ≤ 2 ^ B * Y + 2 ^ B * G := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ le
    rw [Nat.mul_sub, Nat.mul_add]
    omega
  rw [eq] at chk
  have high : (Y + G - X) &&& G = G := by
    have := congrArg (· / 2 ^ B) chk
    simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ pos, Nat.mul_div_cancel_left _ pos]
      at this
    rwa [Nat.div_eq_of_lt d0, Nat.zero_add] at this
  have d := digits_le B (by omega) cs val _ (fun C hC => by
      have := valle C hC
      rw [big]; omega) (fun C hC => by
      have b := (facts C hC).2.2.2.2 k k6
      rw [big]; omega) high C hC
  have t := total C hC
  have b := (facts C hC).2.2.2.2 k k6
  simp only [hval] at d
  rw [kl]
  omega

/-- A certificate for several cases: the check, in pieces of `k` representatives,
excludes every case whose items are admissible and whose bound is negative. -/
theorem excluded_of_packed (B M : ℕ) (hB : 29 ≤ B) (cs : List Case) (hcs : cs.length ≤ 64)
    (ok : cs.all (caseOk B M) = true) (k n : ℕ)
    (h : ∀ j < n, packedOk B M cs ((reps5.drop (k * j)).take k) = true)
    (big : reps5.length ≤ k * n) (C : Case) (hC : C ∈ cs) (valid : validB C.items = true)
    (neg : cb C.p.d ((C.p.N - 1 : ℕ) : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) :
    Excluded C.p.m C.p.n C.p.N C.p.d C.p.lo C.p.hi :=
  excluded C.p C.items C.bnd valid
    (repsOk_chunks _ _ _ k n (fun j hj => repsOk_of_packed B M hB cs hcs ok _ (h j hj) C hC) big) neg

end

end LeapsInBounds.Proofs.BookRamseyRooted
