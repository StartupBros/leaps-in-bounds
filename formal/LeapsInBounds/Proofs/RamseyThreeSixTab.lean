import LeapsInBounds.Proofs.RamseyThreeSixCheck

/-!
# Tables of values with small intermediate numbers

`withTab` again for three colors and four base points: long vectors are summed in two levels, and the
vectors of the 256 indicator functions are looked up.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-- `vec 81 81 β`, in two levels. -/
def vec2 (β : ℕ → ℕ) : ℕ :=
  below (fun j => below (fun i => β (i + 9 * j) <<< (10368 * i)) 9 <<< (93312 * j)) 9

lemma vec2_eq (β : ℕ → ℕ) : vec2 β = vec 81 81 β := by
  rw [vec_eq, show 81 = 9 * 9 from rfl, sum_blocks, vec2, below_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [below_eq, Nat.shiftLeft_eq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.shiftLeft_eq, mul_assoc, ← pow_add]
  congr 2
  ring

open Lean in
elab "indVecs% " : term => return treeE (mkConst ``Nat) (fun t => mkRawNatLit (vec 81 1 (ind 3 4 t))) 256

set_option maxRecDepth 100000 in
/-- The vectors of the indicator functions. -/
def indVecs : Tree ℕ := indVecs%

set_option maxRecDepth 100000 in
lemma indVecs_ok : allFrom (fun t => Nat.beq (indVecs.get 0 t) (vec 81 1 (ind 3 4 t))) 0 256 = true := by
  decide +kernel

lemma dig_vec {β : ℕ → ℕ} (h : ∀ p, β p < 2 ^ 128) {p : ℕ} (hp : p < 81) : dig (vec 81 1 β) p = β p := by
  rw [vec_eq]
  simp only [one_mul]
  exact dig_sum h hp

lemma vec_congr {s : ℕ} {β γ : ℕ → ℕ} (h : ∀ p < 81, β p = γ p) : vec 81 s β = vec 81 s γ := by
  rw [vec_eq, vec_eq]
  exact sum_congr rfl fun p hp => by rw [h p (mem_range.1 hp)]

/-- The vectors of a function given by its short vector, passed on. -/
def withVec {α : Type} (A : ℕ) (g : ℕ → α) : α := force (vec2 (dig A)) g

lemma withVec_eq {α : Type} {β : ℕ → ℕ} (h : ∀ p, β p < 2 ^ 128) (g : ℕ → α) :
    withVec (vec 81 1 β) g = g (vec 81 81 β) := by
  rw [withVec, force_eq, vec2_eq, vec_congr fun p hp => dig_vec h hp]

noncomputable def indVec (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (vec 81 1 (ind 3 4 t)) (fun _ _ => indVecs.get 0 t) (256 - t)

lemma indVec_eq (t : ℕ) : indVec t = vec 81 1 (ind 3 4 t) := by
  rw [indVec]
  rcases h : 256 - t with _ | j
  · rfl
  · exact Nat.eq_of_beq_eq_true (allFrom_iff.1 indVecs_ok t (Nat.zero_le _) (by omega))

section Defs
variable (k : Fin 3 → ℕ) (n : ℕ) (U : (Fin 3 → ℕ) → ℕ)

/-- `Item.add` for `r = 3`, `b = 4`. -/
noncomputable def Item.add2 {α : Type} (O O' ρ x y : ℕ) (g : ℕ → ℕ → α) : Item → α
  | .sq a =>
    force (vec 81 1 (field a)) fun A => withVec A fun A' =>
    force (vec 81 1 fun p => force (dig A p) fun z => z * z) fun S => withVec S fun S' =>
    force (x + (2 * (n - 4 - 1) * (A * A') + (S * O' + (O * S' +
      2 * (n - 4) * (off * off) * (O * O'))))) fun x' =>
    force (y + 2 * (n - 4) * off * (A * O' + O * A')) fun y' => g x' y'
  | .mul v t t' =>
    force (indVec t) fun F => withVec F fun F' => force (indVec t') fun G => withVec G fun G' =>
    force (vec 81 1 fun p => dig F p * dig G p) fun H => withVec H fun H' =>
    force (x + v * cap 3 4 k U ρ t * (G * O' + O * G')) fun x' =>
    force (y + (v * (n - 4 - 1) * (F * G' + G * F') + v * (H * O' + O * H'))) fun y' => g x' y'
  | .slack v t t' =>
    force (indVec t) fun F => withVec F fun F' => force (indVec t') fun G => withVec G fun G' =>
    force (vec 81 1 fun p => dig F p * dig G p) fun H => withVec H fun H' =>
    force (cap 3 4 k U ρ t) fun c => force (cap 3 4 k U ρ t') fun c' =>
    force (x + (2 * v * (c * c') * (O * O') + (v * (n - 4) * (n - 4 - 1) * (F * G' + G * F') +
      v * (n - 4) * (H * O' + O * H')))) fun x' =>
    force (y + (v * (n - 4) * c * (G * O' + O * G') + v * (n - 4) * c' * (F * O' + O * F')))
      fun y' => g x' y'

lemma add2_eq {α : Type} (O O' ρ x y : ℕ) (g : ℕ → ℕ → α) (it : Item) :
    it.add2 k n U O O' ρ x y g = it.add 3 4 k n U 81 O O' ρ x y g := by
  have b1 : ∀ a p, field a p < 2 ^ 128 := fun a p => (field_lt a p).trans (by norm_num)
  have b2 : ∀ t p, ind 3 4 t p < 2 ^ 128 := fun t p => (ind_le 3 4 t p).trans_lt (by norm_num)
  have b3 : ∀ a p, field a p * field a p < 2 ^ 128 := fun a p =>
    (Nat.mul_le_mul (field_lt a p).le (field_lt a p).le).trans_lt (by norm_num)
  have b4 : ∀ t t' p, ind 3 4 t p * ind 3 4 t' p < 2 ^ 128 := fun t t' p =>
    (Nat.mul_le_mul (ind_le 3 4 t p) (ind_le 3 4 t' p)).trans_lt (by norm_num)
  have e3 : ∀ a, (vec 81 1 fun p => dig (vec 81 1 (field a)) p * dig (vec 81 1 (field a)) p) =
      vec 81 1 fun p => field a p * field a p := fun a =>
    vec_congr fun p hp => by rw [dig_vec (b1 a) hp]
  have e4 : ∀ t t', (vec 81 1 fun p => dig (vec 81 1 (ind 3 4 t)) p * dig (vec 81 1 (ind 3 4 t')) p) =
      vec 81 1 fun p => ind 3 4 t p * ind 3 4 t' p := fun t t' =>
    vec_congr fun p hp => by rw [dig_vec (b2 t) hp, dig_vec (b2 t') hp]
  cases it with
  | sq a =>
    simp only [Item.add2, Item.add, force_eq]
    rw [withVec_eq (b1 a), e3, withVec_eq (b3 a)]
  | mul v t t' =>
    simp only [Item.add2, Item.add, force_eq, indVec_eq]
    rw [withVec_eq (b2 t), withVec_eq (b2 t'), e4, withVec_eq (b4 t t')]
  | slack v t t' =>
    simp only [Item.add2, Item.add, force_eq, indVec_eq]
    rw [withVec_eq (b2 t), withVec_eq (b2 t'), e4, withVec_eq (b4 t t')]

noncomputable def addAll2 (O O' ρ : ℕ) (g : ℕ → ℕ → Bool) (l : List Item) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) g (fun it _ ih x y => it.add2 k n U O O' ρ x y ih) l

lemma addAll2_eq (O O' ρ : ℕ) (g : ℕ → ℕ → Bool) : ∀ (l : List Item) (x y : ℕ),
    addAll2 k n U O O' ρ g l x y = addAll 3 4 k n U 81 O O' ρ g x y l
  | [], _, _ => rfl
  | it :: l, x, y => by
    have e : addAll2 k n U O O' ρ g (it :: l) x y =
        it.add2 k n U O O' ρ x y (addAll2 k n U O O' ρ g l) := rfl
    rw [e, add2_eq, addAll]
    exact congrArg (it.add 3 4 k n U 81 O O' ρ x y) (funext fun x' => funext fun y' =>
      addAll2_eq O O' ρ g l x' y')

/-- `blockOk`, faster. -/
noncomputable def blockOk2 (ρ : ℕ) (l : List Item) (T : Tree ℕ) : Bool :=
  Block.ok 3 4 k n U (2 ^ ρ) ⟨ρ, l⟩ &&
    force (vec 81 1 one) fun O => force (vec2 one) fun O' =>
    addAll2 k n U O O' ρ (fun x y =>
      force (2 ^ 127 * ((2 ^ (128 * (3 ^ 4 * 3 ^ 4)) - 1) / (2 ^ 128 - 1)) + x - y) fun N =>
        allFrom (fun q => Nat.beq (T.get 0 q) ((N >>> (10368 * q)) % 2 ^ 10368)) 0 81) l 0 0

lemma blockOk2_eq (ρ : ℕ) (l : List Item) (T : Tree ℕ) : blockOk2 k n U ρ l T = blockOk k n U ρ l T := by
  rw [blockOk2, blockOk, force_eq, force_eq, addAll2_eq, vec2_eq, withTab, force_eq, force_eq]
  rfl

end Defs

end LeapsInBounds.Proofs.RamseyPoints
