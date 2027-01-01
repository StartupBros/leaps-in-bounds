module
public import Mathlib.Algebra.Order.Ring.Abs
public import LeapsInBounds.Proofs.BookRamseyClasses.Sound
@[expose] public section
open Finset LeapsInBounds.Proofs.BookRamseyRooted
namespace LeapsInBounds.Proofs.BookRamseyClasses
set_option maxRecDepth 100000
abbrev Vec := ℕ → ℤ
structure Tri where
  y : ℤ
  a : Vec
  b : Vec
structure Case where
  M : ℕ
  k : ℕ
  items : ℕ → ℕ → List Tri
  bnd : List ℤ
  salt : ℕ
def qform (items : List Tri) (i j : ℕ) : ℤ := (items.map fun q => q.y * q.a i * q.b j).sum
def bitL (H k : ℕ) : Bool := H.testBit k
def extL (H : ℕ) (φ : List ℕ) (a : ℕ) : ℕ :=
  fromBits (φ.map (fun p => bitL H (pos a p)) ++ [bitL H (pos a a)])
def codeL (H : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: rest, prev, u => extL H prev a * 2 ^ tri u + codeL H rest (prev ++ [a]) (u + 1)
def restL (z : ℕ) (φ : List ℕ) : List ℕ := (List.range z).filter fun a => !φ.contains a
def extend (z : ℕ) (l : List (List ℕ)) : List (List ℕ) :=
  l.flatMap fun φ => (restL z φ).map fun a => φ ++ [a]
def phisL (z : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => extend z (phisL z t)
def toL {z t : ℕ} (φ : Fin t → Fin z) : List ℕ := List.ofFn fun i => (φ i).val
theorem toL_snoc {z t : ℕ} (φ : Fin t → Fin z) (a : Fin z) :
    toL (Fin.snoc φ a : Fin (t + 1) → Fin z) = toL φ ++ [a.val] := by
  unfold toL
  rw [List.ofFn_succ', List.concat_eq_append]
  simp
theorem restL_toL {z t : ℕ} (φ : Fin t → Fin z) :
    restL z (toL φ) = ((List.finRange z).filter fun a => decide (a ∈ out φ)).map Fin.val := by
  have base : List.range z = (List.finRange z).map Fin.val := List.map_coe_finRange_eq_range.symm
  unfold restL
  rw [base, List.filter_map]
  congr 1
  refine List.filter_congr fun a _ => ?_
  have : (a.val ∈ toL φ) ↔ ∃ i, φ i = a := by
    simp [toL, List.mem_ofFn, Fin.val_inj]
  rw [Bool.eq_iff_iff]
  simp [this, mem_out]
theorem phisL_eq (z t : ℕ) : (phis z t).map toL = phisL z t := by
  induction t with
  | zero => simp [phis, phisL, toL]
  | succ t ih =>
    rw [phisL, extend, ← ih, phis, List.map_flatMap, List.flatMap_map]
    congr 1
    funext φ
    rw [restL_toL, List.map_map, List.map_map]
    have f : (List.finRange z).filter (fun a => decide (∀ j, φ j ≠ a))
        = (List.finRange z).filter fun a => decide (a ∈ out φ) :=
      List.filter_congr fun a _ => by simp [mem_out]
    rw [f]
    exact List.map_congr_left fun a _ => toL_snoc φ a
theorem codeL_append (H : ℕ) (φ prev : List ℕ) (a u : ℕ) :
    codeL H (φ ++ [a]) prev u = codeL H φ prev u + extL H (prev ++ φ) a * 2 ^ tri (u + φ.length) := by
  induction φ generalizing prev u with
  | nil => simp [codeL]
  | cons b rest ih =>
    simp only [List.cons_append, codeL, ih, List.append_assoc, List.length_cons]
    rw [show u + 1 + rest.length = u + (rest.length + 1) by omega]
    simp only [List.nil_append]
    ring
theorem sub_eq_codeL {z : ℕ} (H : ℕ) : ∀ (t : ℕ) (φ : Fin t → Fin z),
    sub t (fun i => φ i) H = codeL H (toL φ) [] 0 := by
  intro t
  induction t with
  | zero => intro φ; rfl
  | succ t ih =>
    intro φ
    have s : toL φ = toL (Fin.init φ) ++ [(φ (Fin.last t)).val] := by
      rw [← toL_snoc, Fin.snoc_init_self]
    have len : (toL (Fin.init φ)).length = t := by simp [toL]
    rw [s, codeL_append, sub]
    have i : (Fin.init fun i => φ i) = Fin.init φ := rfl
    rw [i]
    have e := ih (Fin.init φ)
    rw [e, len, Nat.zero_add, List.nil_append, mul_comm (2 ^ tri t)]
    congr 2
    unfold extL toL bitL
    rw [List.map_ofFn]
    rfl
theorem extH_eq {z : ℕ} (t : ℕ) (φ : Fin t → Fin z) (a : Fin z) (H : ℕ) :
    extH t φ a H = extL H (toL φ) a := by
  unfold extH extL toL bitL
  rw [List.map_ofFn]
  rfl
theorem sum_out {z t : ℕ} (φ : Fin t → Fin z) (f : ℕ → ℤ) :
    ∑ a ∈ out φ, f a.val = ((restL z (toL φ)).map f).sum := by
  have set : ((List.finRange z).filter fun a => decide (a ∈ out φ)).toFinset = out φ := by
    ext a
    simp
  rw [restL_toL, List.map_map, ← set, List.sum_toFinset _ ((List.nodup_finRange z).filter _), set]
  rfl
theorem sum_out_erase {z t : ℕ} (φ : Fin t → Fin z) (a : Fin z) (ha : a ∈ out φ) (f : ℕ → ℤ) :
    ∑ b ∈ (out φ).erase a, f b.val
      = ((restL z (toL φ)).map fun b => if b = a.val then 0 else f b).sum := by
  rw [← sum_out φ (fun b => if b = a.val then 0 else f b)]
  simp only [Fin.val_inj]
  rw [sum_ite, sum_const_zero, zero_add, filter_ne']
theorem sum_range_single (n s : ℕ) (h : s < n) (f : ℕ → ℤ) :
    ((List.range n).map fun x => if s = x then f x else 0).sum = f s := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, sum_ite_eq]
  simp [h]
theorem sum_swap {α β : Type*} (l : List α) (l' : List β) (f : α → β → ℤ) :
    (l.map fun a => (l'.map (f a)).sum).sum = (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_map_add, ih]
theorem sub_lt {k : ℕ} (t : ℕ) (π : Fin t → Fin k) (H : ℕ) : sub t π H < 2 ^ tri t := by
  induction t with
  | zero => simp [sub, tri]
  | succ t ih =>
    have h1 := ih (Fin.init π)
    have h2 := fromBits_lt
      (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
        [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))])
    simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
      Nat.zero_add] at h2
    rw [sub, tri_succ, pow_add]
    calc _ < 2 ^ tri t + 2 ^ tri t * fromBits
          (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
            [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))]) := Nat.add_lt_add_right h1 _
      _ = 2 ^ tri t * (fromBits
          (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
            [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))]) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
def redsL (z H : ℕ) : ℕ := ((List.range z).filter fun i => !bitL H (pos i i)).length
theorem redsH_eq (z H : ℕ) : redsH z H = redsL z H := by
  have base : List.range z = (List.finRange z).map Fin.val := List.map_coe_finRange_eq_range.symm
  unfold redsH redsL bitL
  rw [base, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange z).filter _)]
  congr 1
  ext i
  simp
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
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ B * pack B xs
section
variable {α : Type*} (B : ℕ)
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
def termQ (z M t : ℕ) (f : ℕ → ℕ → ℤ) (es : List ℕ) : ℤ :=
  alpha0 M t * f 0 0
    + alpha1 z M t * (es.map fun e => f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1)).sum
    + alpha2 z M t * pairSum (fun e e' => f (e + 1) (e' + 1)) es
theorem termQ_add_mul (z M t : ℕ) (f g : ℕ → ℕ → ℤ) (w : ℤ) (es : List ℕ) :
    termQ z M t (fun i j => f i j + w * g i j) es = termQ z M t f es + w * termQ z M t g es := by
  have e : (fun e => f 0 (e + 1) + w * g 0 (e + 1) + (f (e + 1) 0 + w * g (e + 1) 0)
        + (f (e + 1) (e + 1) + w * g (e + 1) (e + 1)))
      = fun e => (f 0 (e + 1) + f (e + 1) 0 + f (e + 1) (e + 1))
        + w * (g 0 (e + 1) + g (e + 1) 0 + g (e + 1) (e + 1)) := by
    funext e; ring
  unfold termQ
  rw [e, pairSum_add_mul (fun e e' => f (e + 1) (e' + 1)) (fun e e' => g (e + 1) (e' + 1)),
    List.sum_map_add, List.sum_map_mul_left]
  ring
theorem termQ_zero (z M t : ℕ) (es : List ℕ) : termQ z M t (fun _ _ => 0) es = 0 := by
  have z : pairSum (fun _ _ => (0 : ℤ)) es = 0 := by
    induction es with
    | nil => rfl
    | cons x xs ih => simp [pairSum, ih]
  simp [termQ, z]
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
def packQ (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℤ :=
  dotZ wl fun C => qform (C.items t sig) i j
theorem termQ_packQ (z M t sig : ℕ) (wl : List (ℕ × Case)) (es : List ℕ) :
    termQ z M t (packQ t sig wl) es
      = dotZ wl fun C => termQ z M t (qform (C.items t sig)) es := by
  induction wl with
  | nil => exact termQ_zero z M t es
  | cons x wl ih =>
    have e : packQ t sig (x :: wl)
        = fun i j => packQ t sig wl i j + (x.1 : ℤ) * qform (x.2.items t sig) i j := by
      funext i j
      show (x.1 : ℤ) * qform (x.2.items t sig) i j + packQ t sig wl i j = _
      ring
    rw [e, termQ_add_mul, ih]
    show _ = (x.1 : ℤ) * termQ z M t (qform (x.2.items t sig)) es
      + dotZ wl fun C => termQ z M t (qform (C.items t sig)) es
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
theorem nodup_restL (z : ℕ) (φ : List ℕ) : (restL z φ).Nodup := List.nodup_range.filter _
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
def pp (z : ℤ) : ℕ := z.toNat
def np (z : ℤ) : ℕ := (-z).toNat
theorem pp_sub_np (z : ℤ) : (pp z : ℤ) - (np z : ℤ) = z := Int.toNat_sub_toNat_neg z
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
def lv (q : Tri) (i : ℕ) : ℤ := if q.y < 0 then -(q.a i) else q.a i
theorem lv_spec (q : Tri) (i : ℕ) : (q.y.natAbs : ℤ) * lv q i = q.y * q.a i := by
  unfold lv
  split
  · next h => rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h)]; ring
  · next h => rw [Int.natAbs_of_nonneg (le_of_not_gt h)]
def qPos : List Tri → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | q :: rest, i, j => qPos rest i j + q.y.natAbs * pp (lv q i) * pp (q.b j)
      + q.y.natAbs * np (lv q i) * np (q.b j)
def qNeg : List Tri → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | q :: rest, i, j => qNeg rest i j + q.y.natAbs * pp (lv q i) * np (q.b j)
      + q.y.natAbs * np (lv q i) * pp (q.b j)
theorem qPos_sub_qNeg (items : List Tri) (i j : ℕ) :
    (qPos items i j : ℤ) - (qNeg items i j : ℤ) = qform items i j := by
  induction items with
  | nil => simp [qPos, qNeg, qform]
  | cons q rest ih =>
    have e : qform (q :: rest) i j = q.y * q.a i * q.b j + qform rest i j := rfl
    rw [e, ← ih, ← lv_spec q i]
    have a := pp_sub_np (lv q i)
    have b := pp_sub_np (q.b j)
    simp only [qPos, qNeg]
    generalize q.y.natAbs = w
    generalize lv q i = x at a ⊢
    generalize q.b j = y at b ⊢
    push_cast
    linear_combination (w : ℤ) * ((pp y : ℤ) - (np y : ℤ)) * a + (w : ℤ) * x * b
def buildW {α : Sort*} (w n : ℕ) :
    List Tri → List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → α) → α
  | [], P, N, k => k P N
  | q :: rest, P, N, k =>
    forceList ((List.range n).map (lv q)) fun a =>
    forceList ((List.range n).map q.b) fun b =>
    forceNats (a.map pp) fun ap => forceNats (a.map np) fun an =>
    forceNats (b.map pp) fun bp => forceNats (b.map np) fun bn =>
    forceNat (w * q.y.natAbs) fun c =>
      addMatK c bp bn ap an P fun P' =>
      addMatK c bn bp ap an N fun N' => buildW w n rest P' N' k
theorem buildW_eq {α : Sort*} (w n : ℕ) (items : List Tri)
    (f g : ℕ → ℕ → ℕ) (k : List (List ℕ) → List (List ℕ) → α) :
    buildW w n items (matN n f) (matN n g) k
      = k (matN n fun i j => f i j + w * qPos items i j)
          (matN n fun i j => g i j + w * qNeg items i j) := by
  induction items generalizing f g with
  | nil =>
    rw [buildW]
    congr 1 <;> · unfold matN; simp [qPos, qNeg]
  | cons q rest ih =>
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
    buildW x.1 n (x.2.items t sig) P N fun P' N' => buildCases t sig n wl P' N' k
def packP (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℕ :=
  dot wl fun C => qPos (C.items t sig) i j
def packN (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) : ℕ :=
  dot wl fun C => qNeg (C.items t sig) i j
theorem packP_sub_packN (t sig : ℕ) (wl : List (ℕ × Case)) (i j : ℕ) :
    (packP t sig wl i j : ℤ) - (packN t sig wl i j : ℤ) = packQ t sig wl i j := by
  induction wl with
  | nil => rfl
  | cons x wl ih =>
    have a : packP t sig (x :: wl) i j
        = x.1 * qPos (x.2.items t sig) i j + packP t sig wl i j := rfl
    have b : packN t sig (x :: wl) i j
        = x.1 * qNeg (x.2.items t sig) i j + packN t sig wl i j := rfl
    have c : packQ t sig (x :: wl) i j
        = (x.1 : ℤ) * qform (x.2.items t sig) i j + packQ t sig wl i j := rfl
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
def A1 (z M t : ℕ) : ℕ := (alpha1 z M t).toNat
def A2 (z M t : ℕ) : ℕ := (alpha2 z M t).toNat
def c0N (M t Off : ℕ) (P N : List (List ℕ)) : ℕ :=
  Off + A0 M t * entN P 0 0 - A0 M t * entN N 0 0
def dN (z M t Off : ℕ) (P N : List (List ℕ)) : List ℕ :=
  (List.range (2 ^ (t + 1))).map fun e =>
    Off + A1 z M t * (entN P 0 (e + 1) + entN P (e + 1) 0 + entN P (e + 1) (e + 1))
      - A1 z M t * (entN N 0 (e + 1) + entN N (e + 1) 0 + entN N (e + 1) (e + 1))
def sN (z M t Off : ℕ) (P N : List (List ℕ)) : List (List ℕ) :=
  matN (2 ^ (t + 1)) fun x y0 =>
    Off + A2 z M t * (entN P (x + 1) (y0 + 1) + entN P (y0 + 1) (x + 1))
      - A2 z M t * (entN N (x + 1) (y0 + 1) + entN N (y0 + 1) (x + 1))
def blockTab {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (k : Tr → β) : β :=
  bif wl.all fun x => (x.2.items t sig).isEmpty then
    forceNat Off fun o =>
      k (tbuild (matN (2 ^ (t + 1)) fun _ _ => o) (z - t) o
        ((List.range (2 ^ (t + 1))).map fun _ => o))
  else
    buildCases t sig (2 ^ (t + 1) + 1) wl (matN (2 ^ (t + 1) + 1) fun _ _ => 0)
      (matN (2 ^ (t + 1) + 1) fun _ _ => 0) fun P N =>
        k (tbuild (sN z M t Off P N) (z - t) (c0N M t Off P N) (dN z M t Off P N))
def specBlock (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) : Tr :=
  bif wl.all fun x => (x.2.items t sig).isEmpty then
    tbuild (matN (2 ^ (t + 1)) fun _ _ => Off) (z - t) Off
      ((List.range (2 ^ (t + 1))).map fun _ => Off)
  else
    tbuild (sN z M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl))) (z - t)
      (c0N M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl)))
      (dN z M t Off (matN (2 ^ (t + 1) + 1) (packP t sig wl))
        (matN (2 ^ (t + 1) + 1) (packN t sig wl)))
theorem blockTab_eq {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (k : Tr → β) :
    blockTab z M wl Off t sig k = k (specBlock z M wl Off t sig) := by
  unfold blockTab specBlock
  cases wl.all fun x => (x.2.items t sig).isEmpty
  · simp only [cond_false]
    rw [buildCases_eq]
    have y0 : ∀ f : ℕ → ℕ → ℕ,
        (matN (2 ^ (t + 1) + 1) fun i j => 0 + f i j) = matN (2 ^ (t + 1) + 1) f := by
      intro f
      congr 1
      funext i j
      simp
    rw [y0, y0]
  · simp only [cond_true, forceNat_eq]
def shifts (z t : ℕ) : ℕ := 1 + (z - t) + (z - t) * (z - t - 1) / 2
theorem toNat_part (Off A p q : ℕ) (x : ℤ) (h : (p : ℤ) - (q : ℤ) = x)
    (pos : 0 ≤ (Off : ℤ) + (A : ℤ) * x) :
    ((Off + A * p - A * q : ℕ) : ℤ) = (Off : ℤ) + (A : ℤ) * x := by
  have e : ((Off + A * p : ℕ) : ℤ) - ((A * q : ℕ) : ℤ) = (Off : ℤ) + (A : ℤ) * x := by
    rw [← h]; push_cast; ring
  have le : A * q ≤ Off + A * p := by
    have : ((A * q : ℕ) : ℤ) ≤ ((Off + A * p : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub le, e]
theorem get_specBlock (z M : ℕ) (wl : List (ℕ × Case)) (Off t sig : ℕ) (es : List ℕ)
    (len : es.length = z - t) (lt : ∀ e ∈ es, e < 2 ^ (t + 1))
    (h0 : 0 ≤ (Off : ℤ) + alpha0 M t * packQ t sig wl 0 0)
    (h1 : ∀ e < 2 ^ (t + 1), 0 ≤ (Off : ℤ) + alpha1 z M t * (packQ t sig wl 0 (e + 1)
      + packQ t sig wl (e + 1) 0 + packQ t sig wl (e + 1) (e + 1)))
    (h2 : ∀ x < 2 ^ (t + 1), ∀ y0 < 2 ^ (t + 1), 0 ≤ (Off : ℤ) + alpha2 z M t
      * (packQ t sig wl (x + 1) (y0 + 1) + packQ t sig wl (y0 + 1) (x + 1))) :
    (((specBlock z M wl Off t sig).get es : ℕ) : ℤ)
      = termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ) := by
  set m := 2 ^ (t + 1) with hm
  have mpos : 0 < m := Nat.pow_pos (by norm_num)
  have a0 : ((A0 M t : ℕ) : ℤ) = alpha0 M t := Int.toNat_of_nonneg (by unfold alpha0; positivity)
  have a1 : ((A1 z M t : ℕ) : ℤ) = alpha1 z M t := Int.toNat_of_nonneg (by unfold alpha1; positivity)
  have a2 : ((A2 z M t : ℕ) : ℤ) = alpha2 z M t := Int.toNat_of_nonneg (by unfold alpha2; positivity)
  have count : (shifts z t : ℤ) * (Off : ℤ) = (Off : ℤ) + es.length * (Off : ℤ)
      + ((es.length * (es.length - 1) / 2 : ℕ) : ℤ) * (Off : ℤ) := by
    rw [len, shifts]; push_cast; ring
  have core : ∀ (S : List (List ℕ)) (p : ℕ) (acc : List ℕ), S.length = m →
      (∀ x < m, (S.getD x []).length = m) → acc.length = m →
      (p : ℤ) = (Off : ℤ) + alpha0 M t * packQ t sig wl 0 0 →
      (∀ e < m, ((acc.getD e 0 : ℕ) : ℤ) = alpha1 z M t * (packQ t sig wl 0 (e + 1)
        + packQ t sig wl (e + 1) 0 + packQ t sig wl (e + 1) (e + 1)) + (Off : ℤ)) →
      (∀ x < m, ∀ y0 < m, (((S.getD x []).getD y0 0 : ℕ) : ℤ)
        = alpha2 z M t * packQ t sig wl (x + 1) (y0 + 1)
          + alpha2 z M t * packQ t sig wl (y0 + 1) (x + 1) + (Off : ℤ)) →
      (((tbuild S (z - t) p acc).get es : ℕ) : ℤ)
        = termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ) := by
    intro S p acc hS hr ha hp hacc hs
    rw [← len, get_tbuild S m hS hr es p acc ha lt, Nat.cast_add, Nat.cast_add, hp, count]
    have s1 : ∀ l : List ℕ, (∀ e ∈ l, e < m) →
        (((l.map fun e => acc.getD e 0).sum : ℕ) : ℤ)
          = alpha1 z M t * (l.map fun e => packQ t sig wl 0 (e + 1) + packQ t sig wl (e + 1) 0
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
    have s2 := halfSum_pair (fun x y0 => alpha2 z M t * packQ t sig wl (x + 1) (y0 + 1))
      (fun x y0 => (S.getD x []).getD y0 0) (Off : ℤ) es fun x hx y0 hz => hs x (lt x hx) y0 (lt y0 hz)
    rw [s1 es lt, s2, pairSum_mul (fun x y0 => packQ t sig wl (x + 1) (y0 + 1))]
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
      (fun e he => ?_) (fun x hx y0 hz => ?_)
    · simp [sN, matN, ← hm, hx]
    · rw [c0N, toNat_part Off (A0 M t) _ _ _ (hP 0 0 (by omega) (by omega)) (by rw [a0]; exact h0),
        a0]
    · have g : (dN z M t Off (matN (m + 1) (packP t sig wl))
          (matN (m + 1) (packN t sig wl))).getD e 0
          = Off + A1 z M t * (entN (matN (m + 1) (packP t sig wl)) 0 (e + 1)
              + entN (matN (m + 1) (packP t sig wl)) (e + 1) 0
              + entN (matN (m + 1) (packP t sig wl)) (e + 1) (e + 1))
            - A1 z M t * (entN (matN (m + 1) (packN t sig wl)) 0 (e + 1)
              + entN (matN (m + 1) (packN t sig wl)) (e + 1) 0
              + entN (matN (m + 1) (packN t sig wl)) (e + 1) (e + 1)) := by
        simp [dN, ← hm, he]
      rw [g, toNat_part Off (A1 z M t) _ _ (packQ t sig wl 0 (e + 1) + packQ t sig wl (e + 1) 0
          + packQ t sig wl (e + 1) (e + 1)) (by
        rw [← hP 0 (e + 1) (by omega) (by omega), ← hP (e + 1) 0 (by omega) (by omega),
          ← hP (e + 1) (e + 1) (by omega) (by omega)]
        push_cast
        ring) (by rw [a1]; exact h1 e he), a1]
      ring
    · have g : ((sN z M t Off (matN (m + 1) (packP t sig wl))
          (matN (m + 1) (packN t sig wl))).getD x []).getD y0 0
          = Off + A2 z M t * (entN (matN (m + 1) (packP t sig wl)) (x + 1) (y0 + 1)
              + entN (matN (m + 1) (packP t sig wl)) (y0 + 1) (x + 1))
            - A2 z M t * (entN (matN (m + 1) (packN t sig wl)) (x + 1) (y0 + 1)
              + entN (matN (m + 1) (packN t sig wl)) (y0 + 1) (x + 1)) := by
        simp [sN, matN, ← hm, hx, hz]
      rw [g, toNat_part Off (A2 z M t) _ _ (packQ t sig wl (x + 1) (y0 + 1)
          + packQ t sig wl (y0 + 1) (x + 1)) (by
        rw [← hP (x + 1) (y0 + 1) (by omega) (by omega), ← hP (y0 + 1) (x + 1) (by omega) (by omega)]
        push_cast
        ring) (by rw [a2]; exact h2 x hx y0 hz), a2]
      ring
  · simp only [cond_true]
    have q : packQ t sig wl = fun _ _ => 0 := packQ_empty t sig wl h
    refine core _ _ _ (by simp [matN, ← hm]) (fun x hx => by simp [matN, ← hm, hx])
      (by simp [← hm]) (by simp [q]) (fun e he => by simp [q, ← hm, he])
      (fun x hx y0 hz => by simp [q, matN, ← hm, hx, hz])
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
def bitAt (H p : ℕ) : ℕ := (H >>> p) % 2
theorem bitAt_eq (H p : ℕ) : bitAt H p = (H.testBit p).toNat := by
  rw [bitAt, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
theorem fromBits_append (l l' : List Bool) :
    fromBits (l ++ l') = fromBits l + 2 ^ l.length * fromBits l' := by
  induction l with
  | nil => simp [fromBits]
  | cons b l ih =>
    simp only [List.cons_append, fromBits, ih, List.length_cons, pow_succ]
    ring
def child (H p a : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun x _ ih => bif Nat.beq x.1 a then ih
      else (x.1, x.2 + (bitAt H (pos a x.1) + x.2 / p) * p) :: ih) l
def snds (l : List (ℕ × ℕ)) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun x _ ih => x.2 :: ih) l
theorem snds_eq (l : List (ℕ × ℕ)) : snds l = l.map Prod.snd := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ← ih]; rfl
def forceNatPairs {α : Sort*} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | x :: xs, k => forceNat x.1 fun a => forceNat x.2 fun b => forceNatPairs xs fun ys =>
      k ((a, b) :: ys)
theorem forceNatPairs_eq {α : Sort*} (l : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) :
    forceNatPairs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceNatPairs, forceNat_eq, ih, Prod.mk.eta]
def look (Ts : List (BT Tr)) (t sig : ℕ) (es : List ℕ) : ℕ :=
  ((nthD Ts t (.leaf (.leaf 0))).get sig).get es
def dfs (Ts : List (BT Tr)) (H n : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ) → ℕ)
    (fun t sig rem => look Ts t sig (snds rem))
    (fun _ ih t sig rem => look Ts t sig (snds rem) + sumMap (fun q =>
      forceNat (sig + q.2 * 2 ^ tri t) fun s =>
        forceNatPairs (child H (2 ^ t) q.1 rem) fun r => ih (t + 1) s r) rem) n
def state (z H : ℕ) (φ : List ℕ) : List (ℕ × ℕ) := (restL z φ).map fun b => (b, extL H φ b)
theorem extL_step (H : ℕ) (φ : List ℕ) (a b : ℕ) :
    extL H (φ ++ [a]) b
      = extL H φ b + (bitAt H (pos a b) + extL H φ b / 2 ^ φ.length) * 2 ^ φ.length := by
  set F := fromBits (φ.map fun p => bitL H (pos b p)) with hF
  have lt : F < 2 ^ φ.length := by
    have := fromBits_lt (φ.map fun p => bitL H (pos b p))
    rwa [List.length_map] at this
  have e1 : extL H φ b = F + 2 ^ φ.length * (bitL H (pos b b)).toNat := by
    rw [extL, fromBits_append, List.length_map, ← hF]
    simp [fromBits]
  have e2 : extL H (φ ++ [a]) b
      = F + 2 ^ φ.length * ((bitL H (pos b a)).toNat + 2 * (bitL H (pos b b)).toNat) := by
    rw [extL, List.map_append, List.append_assoc, fromBits_append, List.length_map, ← hF]
    simp [fromBits]
  have d : extL H φ b / 2 ^ φ.length = (bitL H (pos b b)).toNat := by
    rw [e1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)), Nat.div_eq_of_lt lt, Nat.zero_add]
  have x : bitAt H (pos a b) = (bitL H (pos b a)).toNat := by
    rw [bitAt_eq, pos_comm]; rfl
  rw [d, x, e2, e1]
  ring
theorem restL_snoc (z : ℕ) (φ : List ℕ) (a : ℕ) :
    restL z (φ ++ [a]) = (restL z φ).filter fun b => !Nat.beq b a := by
  unfold restL
  rw [List.filter_filter]
  refine List.filter_congr fun b _ => ?_
  have : Nat.beq b a = decide (b = a) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl b⟩
  rw [this, Bool.eq_iff_iff]
  simp [and_comm]
theorem child_state (z H : ℕ) (φ : List ℕ) (a : ℕ) :
    child H (2 ^ φ.length) a (state z H φ) = state z H (φ ++ [a]) := by
  have key : ∀ l : List ℕ,
      child H (2 ^ φ.length) a (l.map fun b => (b, extL H φ b))
        = (l.filter fun b => !Nat.beq b a).map fun b => (b, extL H (φ ++ [a]) b) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      have e : child H (2 ^ φ.length) a (((b :: l).map fun b => (b, extL H φ b)))
          = bif Nat.beq b a then child H (2 ^ φ.length) a (l.map fun b => (b, extL H φ b))
            else (b, extL H φ b + (bitAt H (pos a b) + extL H φ b / 2 ^ φ.length) * 2 ^ φ.length)
              :: child H (2 ^ φ.length) a (l.map fun b => (b, extL H φ b)) := rfl
      rw [e, ih, List.filter_cons, ← extL_step]
      cases Nat.beq b a <;> simp
  rw [state, key, state, restL_snoc]
def below (z : ℕ) (L : List ℕ → ℕ) : ℕ → List ℕ → ℕ
  | 0, φ => L φ
  | n + 1, φ => L φ + sumMap (fun a => below z L n (φ ++ [a])) (restL z φ)
theorem dfs_eq (Ts : List (BT Tr)) (z H n : ℕ) (φ : List ℕ) :
    dfs Ts H n φ.length (codeL H φ [] 0) (state z H φ)
      = below z (fun ψ => look Ts ψ.length (codeL H ψ [] 0) ((restL z ψ).map (extL H ψ))) n φ := by
  have es : ∀ ψ, snds (state z H ψ) = (restL z ψ).map (extL H ψ) := fun ψ => by
    rw [snds_eq, state, List.map_map]; rfl
  induction n generalizing φ with
  | zero =>
    show look Ts _ _ (snds _) = _
    rw [es]; rfl
  | succ n ih =>
    have e : dfs Ts H (n + 1) φ.length (codeL H φ [] 0) (state z H φ)
        = look Ts φ.length (codeL H φ [] 0) (snds (state z H φ)) + sumMap (fun q =>
            forceNat (codeL H φ [] 0 + q.2 * 2 ^ tri φ.length) fun s =>
              forceNatPairs (child H (2 ^ φ.length) q.1 (state z H φ)) fun r =>
                dfs Ts H n (φ.length + 1) s r) (state z H φ) := rfl
    rw [e, es, below]
    congr 1
    conv_lhs => arg 2; rw [state]
    rw [sumMap_map]
    refine sumMap_congr _ _ _ fun a _ => ?_
    simp only [forceNat_eq, forceNatPairs_eq, child_state]
    have c : codeL H φ [] 0 + extL H φ a * 2 ^ tri φ.length = codeL H (φ ++ [a]) [] 0 := by
      rw [codeL_append, Nat.zero_add, List.nil_append]
    have len : φ.length + 1 = (φ ++ [a]).length := by simp
    rw [c, len, ih]
theorem sumMap_append {α : Type} (f : α → ℕ) (l l' : List α) :
    sumMap f (l ++ l') = sumMap f l + sumMap f l' := by
  induction l with
  | nil => simp [sumMap]
  | cons a l ih => rw [List.cons_append, sumMap_cons, sumMap_cons, ih, Nat.add_assoc]
theorem sumMap_add {α : Type} (f g : α → ℕ) (l : List α) :
    sumMap (fun a => f a + g a) l = sumMap f l + sumMap g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumMap_cons, sumMap_cons, sumMap_cons, ih]; omega
theorem sumMap_extend (z : ℕ) (f : List ℕ → ℕ) (l : List (List ℕ)) :
    sumMap (fun φ => sumMap (fun a => f (φ ++ [a])) (restL z φ)) l = sumMap f (extend z l) := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
    have e : extend z (φ :: l) = ((restL z φ).map fun a => φ ++ [a]) ++ extend z l := by
      simp [extend]
    rw [sumMap_cons, ih, e, sumMap_append, sumMap_map]
theorem below_nil (z : ℕ) (L : List ℕ → ℕ) (n : ℕ) :
    below z L n [] = sumMap (fun t => sumMap L (phisL z t)) (List.range (n + 1)) := by
  have key : ∀ n t, sumMap (below z L n) (phisL z t)
      = sumMap (fun j => sumMap L (phisL z (t + j))) (List.range (n + 1)) := by
    intro n
    induction n with
    | zero => intro t; simp [below, sumMap, List.range_succ]
    | succ n ih =>
      intro t
      have e : sumMap (below z L (n + 1)) (phisL z t)
          = sumMap L (phisL z t) + sumMap (below z L n) (phisL z (t + 1)) := by
        rw [show phisL z (t + 1) = extend z (phisL z t) from rfl, ← sumMap_extend, ← sumMap_add]
        rfl
      rw [e, ih, List.range_succ_eq_map (n := n + 1), sumMap_cons, sumMap_map, Nat.add_zero]
      congr 1
      exact sumMap_congr _ _ _ fun j _ => by rw [Nat.add_right_comm, Nat.add_assoc]
  have := key n 0
  have one : sumMap (below z L n) (phisL z 0) = below z L n [] := by
    simp [phisL, sumMap]
  rw [one] at this
  simpa only [Nat.zero_add] using this
def mkTables {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off : ℕ) :
    List ℕ → (List (BT Tr) → β) → β
  | [], k => k []
  | t :: ts, k => mkBT (fun s k => blockTab z M wl Off t s k) (tri t) 0 1 fun T =>
      mkTables z M wl Off ts fun Ts => k (T :: Ts)
theorem mkTables_eq {β : Sort*} (z M : ℕ) (wl : List (ℕ × Case)) (Off : ℕ) (l : List ℕ)
    (k : List (BT Tr) → β) :
    mkTables z M wl Off l k = k (l.map fun t => specBT (specBlock z M wl Off t) (tri t) 0 1) := by
  induction l generalizing k with
  | nil => rfl
  | cons t ts ih =>
    rw [mkTables, mkBT_eq _ (specBlock z M wl Off t) (fun i k => blockTab_eq z M wl Off t i k), ih]
    rfl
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
def chkRep (z : ℕ) (Ts : List ℕ) (G : ℕ) (W : ℕ → ℕ) (H : ℕ) : Bool :=
  forceNat (W H) fun w => forceNat (nthD Ts (redsL z H) 0 + G - w) fun d => Nat.beq (d &&& G) G
def shiftTot (z : ℕ) : ℕ :=
  ((List.range (z - 1)).map fun t => (phisL z t).length * shifts z t).sum
def start (z H : ℕ) : List (ℕ × ℕ) := (List.range z).map fun b => (b, bitAt H (pos b b))
def packedOk (z B M : ℕ) (cs : List Case) (reps : List ℕ) : Bool :=
  forceNat (2 ^ (B - 33)) fun off =>
  forceNat (dot (weights B 0 cs) fun _ => off) fun Off =>
  forceNat (2 ^ B * pack B (cs.map fun _ => 2 ^ (B - 1))) fun G =>
  forceNat (shiftTot z) fun S =>
  forceNats ((List.range (z + 1)).map fun k =>
    2 ^ (B - 1) + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat))
    fun Th =>
  mkTables z M (weights B 0 cs) Off (List.range (z - 1)) fun Ts =>
  allB (chkRep z Th G fun H => forceNatPairs (start z H) fun r => dfs Ts H (z - 2) 0 0 r) reps
def tv (z : ℕ) (C : Case) (M H t : ℕ) (φ : List ℕ) : ℤ :=
  termQ z M t (qform (C.items t (codeL H φ [] 0))) ((restL z φ).map (extL H φ))
def valueQ (z : ℕ) (C : Case) (H : ℕ) : ℤ :=
  ((List.range (z - 1)).map fun t => ((phisL z t).map (tv z C C.M H t)).sum).sum
def coefT (z M t : ℕ) : ℤ :=
  alpha0 M t + alpha1 z M t * (3 * ((z - t : ℕ) : ℤ))
    + alpha2 z M t * (((z - t) * (z - 1 - t) : ℕ) : ℤ)
def vnorm (v : ℕ → ℤ) (l : List ℕ) : ℕ := l.foldr (fun i m => max (v i).natAbs m) 0
def itemBound (t : ℕ) (items : List Tri) : ℕ :=
  (items.map fun q => q.y.natAbs * vnorm q.a (List.range (2 ^ (t + 1) + 1))
    * vnorm q.b (List.range (2 ^ (t + 1) + 1))).sum
def caseOk (z B M : ℕ) (C : Case) : Bool :=
  decide (C.M = M) && decide (C.salt < 4096) &&
  ((List.range (z - 1)).all fun t => (List.range (2 ^ tri t)).all fun s =>
    decide (coefT z M t * itemBound t (C.items t s) ≤ ((2 ^ (B - 33) : ℕ) : ℤ))) &&
  ((List.range (z + 1)).all fun k =>
    decide ((C.bnd.getD k 0).natAbs ≤ shiftTot z * 2 ^ (B - 33)))
theorem le_vnorm (v : ℕ → ℤ) (l : List ℕ) (i : ℕ) (h : i ∈ l) : (v i).natAbs ≤ vnorm v l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem abs_qform_le (t : ℕ) (items : List Tri) (i j : ℕ)
    (hi : i < 2 ^ (t + 1) + 1) (hj : j < 2 ^ (t + 1) + 1) :
    |qform items i j| ≤ (itemBound t items : ℤ) := by
  induction items with
  | nil => simp [qform, itemBound]
  | cons q items ih =>
    have e : qform (q :: items) i j = q.y * q.a i * q.b j + qform items i j := rfl
    have e' : itemBound t (q :: items)
        = q.y.natAbs * vnorm q.a (List.range (2 ^ (t + 1) + 1))
            * vnorm q.b (List.range (2 ^ (t + 1) + 1)) + itemBound t items := rfl
    have l := le_vnorm q.a _ i (List.mem_range.mpr hi)
    have r := le_vnorm q.b _ j (List.mem_range.mpr hj)
    have one : |q.y * q.a i * q.b j| ≤ ((q.y.natAbs * vnorm q.a (List.range (2 ^ (t + 1) + 1))
            * vnorm q.b (List.range (2 ^ (t + 1) + 1)) : ℕ) : ℤ) := by
      rw [abs_mul, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs (q.a i), Int.abs_eq_natAbs (q.b j)]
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
theorem alpha1_nonneg (z M t : ℕ) : 0 ≤ alpha1 z M t := by unfold alpha1; positivity
theorem alpha2_nonneg (z M t : ℕ) : 0 ≤ alpha2 z M t := by unfold alpha2; positivity
theorem abs_termQ_le (z M t : ℕ) (ht : t + 2 ≤ z) (f : ℕ → ℕ → ℤ) (c : ℤ) (es : List ℕ)
    (h : ∀ i j, i < 2 ^ (t + 1) + 1 → j < 2 ^ (t + 1) + 1 → |f i j| ≤ c)
    (lt : ∀ e ∈ es, e < 2 ^ (t + 1)) (len : es.length = z - t) :
    |termQ z M t f es| ≤ coefT z M t * c := by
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
  have e2 : (es.length : ℤ) * ((es.length : ℤ) - 1) = (((z - t) * (z - 1 - t) : ℕ) : ℤ) := by
    rw [len, Nat.cast_mul, show z - 1 - t = z - t - 1 by omega,
      Nat.cast_sub (show 1 ≤ z - t by omega), Nat.cast_one]
  rw [e2] at h2
  rw [len] at h1
  have a0 := alpha0_nonneg M t
  have a1 := alpha1_nonneg z M t
  have a2 := alpha2_nonneg z M t
  unfold termQ coefT
  refine le_trans (abs_add_three _ _ _) ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg a1, abs_of_nonneg a2]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 a0)
    (mul_le_mul_of_nonneg_left h1 a1)) (mul_le_mul_of_nonneg_left h2 a2)) (le_of_eq ?_)
  ring
theorem parts_le (z M t : ℕ) (ht : t + 2 ≤ z) (c off : ℤ) (hc : 0 ≤ c)
    (h : coefT z M t * c ≤ off) :
    alpha0 M t * c ≤ off ∧ alpha1 z M t * (3 * c) ≤ off ∧ alpha2 z M t * (2 * c) ≤ off := by
  have a0 := alpha0_nonneg M t
  have a1 := alpha1_nonneg z M t
  have a2 := alpha2_nonneg z M t
  have k1 : (1 : ℤ) ≤ ((z - t : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ z - t)
  have k2 : (2 : ℤ) ≤ (((z - t) * (z - 1 - t) : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ≤ (z - t) * (z - 1 - t) from
      Nat.mul_le_mul (show 2 ≤ z - t by omega) (show 1 ≤ z - 1 - t by omega))
  have x0 : 0 ≤ alpha0 M t * c := mul_nonneg a0 hc
  have x1 : alpha1 z M t * (3 * c) ≤ alpha1 z M t * (3 * ((z - t : ℕ) : ℤ)) * c := by
    have : alpha1 z M t * (3 * c) * 1 ≤ alpha1 z M t * (3 * c) * ((z - t : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left k1 (mul_nonneg a1 (by omega))
    linear_combination this
  have x2 : alpha2 z M t * (2 * c)
      ≤ alpha2 z M t * (((z - t) * (z - 1 - t) : ℕ) : ℤ) * c := by
    have : alpha2 z M t * c * 2 ≤ alpha2 z M t * c * (((z - t) * (z - 1 - t) : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left k2 (mul_nonneg a2 hc)
    linear_combination this
  have y1 : 0 ≤ alpha1 z M t * (3 * c) := mul_nonneg a1 (by omega)
  have y2 : 0 ≤ alpha2 z M t * (2 * c) := mul_nonneg a2 (by omega)
  have s : coefT z M t * c = alpha0 M t * c + alpha1 z M t * (3 * ((z - t : ℕ) : ℤ)) * c
      + alpha2 z M t * (((z - t) * (z - 1 - t) : ℕ) : ℤ) * c := by unfold coefT; ring
  refine ⟨by omega, by omega, by omega⟩
theorem shape (z : ℕ) : ∀ t, ∀ φ ∈ phisL z t, φ.length = t ∧ (restL z φ).length = z - t := by
  intro t φ hφ
  rw [← phisL_eq] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
  have inj := mem_phis.mp hψ
  refine ⟨by simp [toL], ?_⟩
  have set : ((List.finRange z).filter fun a => decide (a ∈ out ψ)).toFinset = out ψ := by
    ext a
    simp
  rw [restL_toL, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange z).filter _), set, card_out inj, Fintype.card_fin]
theorem extL_lt (H : ℕ) (φ : List ℕ) (a : ℕ) : extL H φ a < 2 ^ (φ.length + 1) := by
  refine lt_of_lt_of_eq (fromBits_lt _) ?_
  simp
theorem codeL_lt_of_mem (z H t : ℕ) (φ : List ℕ) (h : φ ∈ phisL z t) :
    codeL H φ [] 0 < 2 ^ tri t := by
  rw [← phisL_eq] at h
  obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp h
  rw [← sub_eq_codeL]
  exact sub_lt t _ H
theorem abs_sum_le_length' (l : List (List ℕ)) (g : List ℕ → ℤ) {c : ℤ}
    (h : ∀ φ ∈ l, |g φ| ≤ c) : |(l.map g).sum| ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have i := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, List.length_cons]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add ha i) (le_of_eq ?_))
    push_cast
    ring
theorem repsOk_of_packed (z B M : ℕ) (hz : 2 ≤ z) (hS : shiftTot z ≤ 3000) (hB : 33 ≤ B)
    (cs : List Case) (hcs : cs.length ≤ 64) (ok : cs.all (caseOk z B M) = true) (reps : List ℕ)
    (h : packedOk z B M cs reps = true) (C : Case) (hC : C ∈ cs) :
    ∀ H ∈ reps, valueQ z C H ≤ C.bnd.getD (redsL z H) 0 := by
  set off : ℕ := 2 ^ (B - 33) with hoff
  set wl := weights B 0 cs with hwl
  set Off : ℕ := dot wl fun _ => off with hOff
  set S := shiftTot z with hSS
  have inw : ∀ x ∈ wl, x.2 ∈ cs := mem_weights B 0 cs
  have OffZ : (Off : ℤ) = dotZ wl fun _ => (off : ℤ) := by
    rw [hOff]
    exact dot_cast wl (fun _ => (off : ℤ)) fun _ _ => Int.natCast_nonneg _
  have facts : ∀ C ∈ cs, C.M = M ∧ C.salt < 4096
      ∧ (∀ t < z - 1, ∀ s < 2 ^ tri t, coefT z M t * itemBound t (C.items t s) ≤ (off : ℤ))
      ∧ (∀ k < z + 1, (C.bnd.getD k 0).natAbs ≤ S * off) := by
    intro C hC
    have c := List.all_eq_true.mp ok C hC
    simp only [caseOk, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨a, sl⟩, d⟩, e⟩ := c
    refine ⟨a, sl, fun t ht s hs => ?_, fun k hk => ?_⟩
    · have := List.all_eq_true.mp (List.all_eq_true.mp d t (List.mem_range.mpr ht)) s
        (List.mem_range.mpr hs)
      exact of_decide_eq_true this
    · have := List.all_eq_true.mp e k (List.mem_range.mpr hk)
      exact of_decide_eq_true this
  unfold packedOk at h
  simp only [forceNat_eq, forceNats_eq, forceNatPairs_eq, mkTables_eq] at h
  rw [← hoff, ← hwl, ← hOff, ← hSS] at h
  intro H hH
  have chk := allB_mem _ _ h H hH
  unfold chkRep at chk
  rw [forceNat_eq, forceNat_eq, nthD_eq] at chk
  replace chk := Nat.eq_of_beq_eq_true chk
  set Ts := (List.range (z - 1)).map fun t => specBT (specBlock z M wl Off t) (tri t) 0 1 with hTs
  set L : List ℕ → ℕ := fun ψ =>
    look Ts ψ.length (codeL H ψ [] 0) ((restL z ψ).map (extL H ψ)) with hL
  have walked : dfs Ts H (z - 2) 0 0 (start z H)
      = sumMap (fun t => sumMap L (phisL z t)) (List.range (z - 1)) := by
    have st : start z H = state z H [] := by
      unfold start state
      have r : restL z [] = List.range z := by
        unfold restL
        exact List.filter_eq_self.mpr fun a _ => by simp
      rw [r]
      refine List.map_congr_left fun b _ => ?_
      simp [extL, fromBits, bitAt_eq, bitL]
    have d := dfs_eq Ts z H (z - 2) []
    simp only [List.length_nil, codeL] at d
    rw [st, d, below_nil, show z - 2 + 1 = z - 1 by omega]
  have small : ∀ C ∈ cs, ∀ t < z - 1, ∀ φ ∈ phisL z t, |tv z C M H t φ| ≤ (off : ℤ) := by
    intro C hC t ht φ hφ
    obtain ⟨_, _, hb, _⟩ := facts C hC
    have s := codeL_lt_of_mem z H t φ hφ
    have sh := shape z t φ hφ
    refine le_trans (abs_termQ_le z M t (by omega) _ (itemBound t
      (C.items t (codeL H φ [] 0))) _ (fun i j hi hj => abs_qform_le _ _ _ _ hi hj)
      (fun e he => ?_) (by rw [List.length_map]; exact sh.2)) (hb t ht _ s)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact sh.1 ▸ extL_lt H φ a
  have count : ∀ t, 1 ≤ shifts z t := fun t => by unfold shifts; omega
  have nonneg : ∀ C ∈ cs, ∀ t < z - 1, ∀ φ ∈ phisL z t,
      0 ≤ tv z C M H t φ + shifts z t * (off : ℤ) := by
    intro C hC t ht φ hφ
    have a := (abs_le.mp (small C hC t ht φ hφ)).1
    have b : (off : ℤ) ≤ (shifts z t : ℤ) * off := by
      have := Nat.mul_le_mul_right off (count t)
      rw [one_mul] at this
      exact_mod_cast this
    omega
  have one : ∀ t < z - 1, ∀ φ ∈ phisL z t,
      L φ = dot wl fun C => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat := by
    intro t ht φ hφ
    have sh := shape z t φ hφ
    have s := codeL_lt_of_mem z H t φ hφ
    set sig := codeL H φ [] 0 with hsig
    set es := (restL z φ).map (extL H φ) with hes
    have lts : ∀ e ∈ es, e < 2 ^ (t + 1) := by
      intro e he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
      exact sh.1 ▸ extL_lt H φ a
    have len : es.length = z - t := by rw [hes, List.length_map]; exact sh.2
    have pq : ∀ C ∈ cs, ∀ i j, i < 2 ^ (t + 1) + 1 → j < 2 ^ (t + 1) + 1 →
        |qform (C.items t sig) i j| ≤ (itemBound t (C.items t sig) : ℤ) :=
      fun C _ i j hi hj => abs_qform_le _ _ _ _ hi hj
    have le : ∀ C ∈ cs, alpha0 M t * (itemBound t (C.items t sig) : ℤ) ≤ off
        ∧ alpha1 z M t * (3 * (itemBound t (C.items t sig) : ℤ)) ≤ off
        ∧ alpha2 z M t * (2 * (itemBound t (C.items t sig) : ℤ)) ≤ off := by
      intro C hC
      exact parts_le z M t (by omega) _ _ (Int.natCast_nonneg _) ((facts C hC).2.2.1 t ht sig s)
    have part : ∀ (A : ℤ) (f : Case → ℤ), (∀ C ∈ cs, |A * f C| ≤ (off : ℤ)) →
        0 ≤ (Off : ℤ) + A * dotZ wl f := fun A f hf => by
      rw [OffZ, dotZ_mul, dotZ_add]
      refine dotZ_nonneg _ _ fun x hx => ?_
      have := (abs_le.mp (hf x.2 (inw x hx))).1
      omega
    have mpos : 0 < 2 ^ (t + 1) := Nat.pow_pos (by norm_num)
    have absA : ∀ (A x y : ℤ), 0 ≤ A → |x| ≤ y → |A * x| ≤ A * y := fun A x y hA hx => by
      rw [abs_mul, abs_of_nonneg hA]; exact mul_le_mul_of_nonneg_left hx hA
    have v : (((specBlock z M wl Off t sig).get es : ℕ) : ℤ)
        = termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ) := by
      refine get_specBlock z M wl Off t sig es len lts ?_ (fun e he => ?_) (fun x hx y hy => ?_)
      · exact part _ _ fun C hC => le_trans (absA _ _ _ (alpha0_nonneg M t)
          (pq C hC 0 0 (by omega) (by omega))) (le C hC).1
      · unfold packQ
        rw [dotZ_add, dotZ_add]
        refine part _ _ fun C hC => le_trans (absA _ _ _ (alpha1_nonneg z M t) ?_) (le C hC).2.1
        have a := pq C hC 0 (e + 1) (by omega) (by omega)
        have b := pq C hC (e + 1) 0 (by omega) (by omega)
        have d := pq C hC (e + 1) (e + 1) (by omega) (by omega)
        exact le_trans (abs_add_three _ _ _) (by omega)
      · unfold packQ
        rw [dotZ_add]
        refine part _ _ fun C hC => le_trans (absA _ _ _ (alpha2_nonneg z M t) ?_) (le C hC).2.2
        have a := pq C hC (x + 1) (y + 1) (by omega) (by omega)
        have b := pq C hC (y + 1) (x + 1) (by omega) (by omega)
        exact le_trans (abs_add_le _ _) (by omega)
    have tq : termQ z M t (packQ t sig wl) es + shifts z t * (Off : ℤ)
        = dotZ wl fun C => tv z C M H t φ + shifts z t * (off : ℤ) := by
      rw [termQ_packQ, OffZ, dotZ_mul, dotZ_add]
      rfl
    have look_eq : L φ = (specBlock z M wl Off t sig).get es := by
      have n : Ts.getD t (.leaf (.leaf 0)) = specBT (specBlock z M wl Off t) (tri t) 0 1 := by
        rw [hTs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
        rfl
      show look Ts φ.length sig es = _
      rw [look, nthD_eq, sh.1, n, get_specBT _ _ _ _ _ s, Nat.zero_add, Nat.one_mul]
    rw [look_eq]
    have d := dot_cast wl (fun C => tv z C M H t φ + shifts z t * (off : ℤ))
      fun x hx => nonneg x.2 (inw x hx) t ht φ hφ
    exact_mod_cast (v.trans tq).trans d.symm
  have level : ∀ t < z - 1, sumMap L (phisL z t)
      = dot wl fun C =>
          sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat) (phisL z t) := by
    intro t ht
    rw [sumMap_congr _ _ _ (one t ht), sumMap_dot]
  set val : Case → ℕ := fun C => (valueQ z C H + (S : ℤ) * (off : ℤ)).toNat with hval
  have total : ∀ C ∈ cs,
      sumMap (fun t => sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat)
          (phisL z t)) (List.range (z - 1)) = val C
      ∧ 0 ≤ valueQ z C H + (S : ℤ) * (off : ℤ)
      ∧ valueQ z C H ≤ (S : ℤ) * (off : ℤ) := by
    intro C hC
    obtain ⟨hM, _, _, _⟩ := facts C hC
    have key : ∀ l : List ℕ, (∀ t ∈ l, t < z - 1) →
        ((sumMap (fun t => sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat)
            (phisL z t)) l : ℕ) : ℤ)
          = (l.map fun t => ((phisL z t).map (tv z C M H t)).sum).sum
            + ((l.map fun t => (phisL z t).length * shifts z t).sum : ℕ) * (off : ℤ)
        ∧ |(l.map fun t => ((phisL z t).map (tv z C M H t)).sum).sum|
          ≤ ((l.map fun t => (phisL z t).length * shifts z t).sum : ℕ) * (off : ℤ) := by
      intro l
      induction l with
      | nil => simp [sumMap]
      | cons t l ih =>
        intro hl
        obtain ⟨i1, i2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        have ht := hl t (List.mem_cons_self ..)
        have c : ((sumMap (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat)
              (phisL z t) : ℕ) : ℤ)
            = ((phisL z t).map (tv z C M H t)).sum
              + (phisL z t).length * (shifts z t * (off : ℤ)) :=
          sumMap_cast _ _ _ (nonneg C hC t ht)
        have b : |((phisL z t).map (tv z C M H t)).sum| ≤ (phisL z t).length * (off : ℤ) :=
          abs_sum_le_length' _ _ (small C hC t ht)
        have b' : (phisL z t).length * (off : ℤ)
            ≤ (phisL z t).length * (shifts z t : ℤ) * (off : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
          have := Nat.mul_le_mul_left (phisL z t).length (count t)
          rw [mul_one] at this
          exact_mod_cast this
        refine ⟨?_, ?_⟩
        · rw [sumMap_cons, Nat.cast_add, c, i1, List.map_cons, List.sum_cons, List.map_cons,
            List.sum_cons]
          push_cast
          ring
        · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          refine le_trans (abs_add_le _ _) (le_trans (add_le_add (le_trans b b') i2) (le_of_eq ?_))
          push_cast
          ring
    obtain ⟨k1, k2⟩ := key (List.range (z - 1)) fun t ht => List.mem_range.mp ht
    have v : valueQ z C H
        = ((List.range (z - 1)).map fun t => ((phisL z t).map (tv z C M H t)).sum).sum := by
      rw [← hM]; rfl
    have s : ((List.range (z - 1)).map fun t => (phisL z t).length * shifts z t).sum = S := rfl
    rw [s, ← v] at k1 k2
    have k3 := abs_le.mp k2
    refine ⟨?_, by omega, by omega⟩
    rw [hval]
    dsimp only
    rw [← k1, Int.toNat_natCast]
  dsimp only at chk
  rw [walked, sumMap_congr _ _ _ (fun t ht => level t (List.mem_range.mp ht)), sumMap_dot]
    at chk
  set k := redsL z H with hk
  have kl : k < z + 1 := by
    have : redsL z H ≤ z := by
      unfold redsL
      exact le_trans (List.length_filter_le _ _) (by simp)
    omega
  have Tk : ((List.range (z + 1)).map fun k => 2 ^ (B - 1)
        + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat)).getD k 0
      = 2 ^ (B - 1)
        + 2 ^ B * pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range kl]
    rfl
  rw [Tk] at chk
  have walk : dot wl (fun C => sumMap (fun t => sumMap
        (fun φ => (tv z C M H t φ + shifts z t * (off : ℤ)).toNat) (phisL z t)) (List.range (z - 1)))
      = dot wl val := by
    unfold dot
    exact congrArg List.sum (List.map_congr_left fun x hx =>
      congrArg (x.1 * ·) (total x.2 (inw x hx)).1)
  rw [walk, hwl, dot_weights] at chk
  have opos : 0 < off := Nat.pow_pos (by norm_num)
  have big : 2 ^ (B - 1) = off * 4294967296 := by
    rw [hoff, show B - 1 = B - 33 + 32 by omega, pow_add]
    norm_num
  have big2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
    conv_lhs => rw [show B = B - 1 + 1 by omega]
    rw [pow_succ, mul_comm]
  have So : S * off ≤ 3000 * off := Nat.mul_le_mul_right off hS
  have valle : ∀ C ∈ cs, val C ≤ 6000 * off := by
    intro C hC
    have t := total C hC
    have So' : (S : ℤ) * off ≤ 3000 * off := by exact_mod_cast So
    simp only [hval]
    omega
  have lowle : (cs.map fun C => C.salt * val C).sum ≤ 2 ^ (B - 1) := by
    have : ∀ l : List Case, (∀ C ∈ l, C ∈ cs) →
        (l.map fun C => C.salt * val C).sum ≤ l.length * (4096 * (6000 * off)) := by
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
    have b := Nat.mul_le_mul_right (4096 * (6000 * off)) hcs
    rw [big]
    omega
  set low := (cs.map fun C => C.salt * val C).sum with hlow
  set X := pack B (cs.map val) with hX
  set Y := pack B (cs.map fun C => (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat) with hY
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
  have bn : ∀ C ∈ cs, (C.bnd.getD k 0 + (S : ℤ) * (off : ℤ)).toNat < 2 ^ (B - 1)
      ∧ 0 ≤ C.bnd.getD k 0 + (S : ℤ) * (off : ℤ) := by
    intro C hC
    have b := (facts C hC).2.2.2 k kl
    have So' : (S : ℤ) * off ≤ 3000 * off := by exact_mod_cast So
    have b' : ((C.bnd.getD k 0).natAbs : ℤ) ≤ (S : ℤ) * off := by exact_mod_cast b
    rw [big]
    omega
  have d := digits_le B (by omega) cs val _ (fun C hC => by
      have := valle C hC
      rw [big]; omega) (fun C hC => (bn C hC).1) high C hC
  have t := total C hC
  have b := (bn C hC).2
  simp only [hval] at d
  omega
end
end LeapsInBounds.Proofs.BookRamseyClasses
