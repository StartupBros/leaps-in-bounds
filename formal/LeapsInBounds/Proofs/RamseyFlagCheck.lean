module

public import LeapsInBounds.Proofs.RamseyFlagCount
public import LeapsInBounds.Proofs.RamseyTable
import all LeapsInBounds.Proofs.RamseyEdgeCounting
import all LeapsInBounds.Proofs.RamseyTable
import all LeapsInBounds.Proofs.RamseyCounting
import all LeapsInBounds.Proofs.RamseyFlagCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A checker for four-point certificates of three-color Ramsey bounds

A certificate for a cell `(a, b, c)` and a number `n` is a list of rows and squares
(`Item`) with nonnegative integer multipliers. Each is a function of the colors among four points
with a sum `≤ 0` over the ordered quadruples of a coloring on `n` points without forbidden
cliques (`Item.over_le`). If their sum, taken over the `24` orders, is positive on all `66` kinds
of colorings of four points that have no forbidden clique, then `R(a, b, c) ≤ n` (`check_good`).

The test is arithmetic on large numbers. A function of the five colors
`(x01, x02, x12, x03, x13)`, which is all that the rows and squares use, is written as one number
with a digit of `128` bits for each of the `3 ^ 5` arguments; every row and square is a few
products of three small numbers (`Tm`). Two-color cells are cells with a `2`.
-/

namespace LeapsInBounds.Proofs.RamseyCounting

open Finset

@[expose] public section

/-! ### Numbers with digits of 128 bits -/

def base : ℕ := 2 ^ 128

/-- `x` times `base ^ i`. -/
def up (x i : ℕ) : ℕ := x <<< (128 * i)

/-- Evaluates `n` to a numeral before it is used. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)


/-- The digit number `f` of `N`. -/
def dig (N f : ℕ) : ℕ := (N >>> (128 * f)) % base

/-- A function of one color as a number. -/
def v3 (a : Fin 3 → ℕ) : ℕ := a 0 + a 1 <<< (128 * 1) + a 2 <<< (128 * 2)

/-- A function of a pair of colors as a number, with the digits `s` apart. -/
def v9 (s : ℕ) (b : Fin 9 → ℕ) : ℕ :=
  b 0 + b 1 <<< (128 * s) + b 2 <<< (128 * (s * 2)) + b 3 <<< (128 * (s * 3)) +
    b 4 <<< (128 * (s * 4)) + b 5 <<< (128 * (s * 5)) + b 6 <<< (128 * (s * 6)) +
    b 7 <<< (128 * (s * 7)) + b 8 <<< (128 * (s * 8))

def sum9 (b : Fin 9 → ℕ) : ℕ := b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 + b 8

/-! ### Products -/

/-- The function `w * α c * β p * γ q` of the color `c = x01`, the pair `p = (x02, x12)` and the
pair `q = (x03, x13)`. -/
structure Tm where
  w : ℕ
  α : Fin 3 → ℕ
  β : Fin 9 → ℕ
  γ : Fin 9 → ℕ

def Tm.val (t : Tm) (c : Fin 3) (p q : Fin 9) : ℕ := t.w * t.α c * t.β p * t.γ q

def Tm.enc (t : Tm) : ℕ := t.w * v3 t.α * v9 3 t.β * v9 27 t.γ

/-- A bound on all values. -/
def Tm.top (t : Tm) : ℕ := t.w * (t.α 0 + t.α 1 + t.α 2) * sum9 t.β * sum9 t.γ

/-! ### Rows and squares -/

/-- The pair of colors `(i, j)` as a number `i + 3 j`. -/
def pr (i j : Fin 3) : Fin 9 := ⟨i.val + 3 * j.val, by omega⟩

/-- The first color of a pair. -/
def fst3 (p : Fin 9) : Fin 3 := ⟨p.val % 3, by omega⟩

def δ3 (a : Fin 3) : Fin 3 → ℕ := fun c => if c.val = a.val then 1 else 0

def δ9 (a : Fin 9) : Fin 9 → ℕ := fun p => if p.val = a.val then 1 else 0

/-- The pairs with first color `i`. -/
def m3 (i : Fin 3) : Fin 9 → ℕ := fun p => if p.val % 3 = i.val then 1 else 0

def one3 : Fin 3 → ℕ := fun _ => 1

def one9 : Fin 9 → ℕ := fun _ => 1

def eq1 (a b : Fin 3) : ℕ := if a.val = b.val then 1 else 0

/-- The data of one row or square, with its multiplier. -/
inductive Item
  | deg (a b c i : Fin 3) (y : ℕ)
  | mindeg (a b c i : Fin 3) (y : ℕ)
  | codeg (c i j a b : Fin 3) (y : ℕ)
  | sqEdge (c : Fin 3) (z : ℕ) (v w : Fin 9 → ℕ)
  | sqVert (z : ℕ) (v w : Fin 3 → ℕ)
  | line (i : Fin 3) (t y : ℕ)

/-- The line number `t` of the cell with one point less in color `i`. -/
def lineAt (ch : Fin 3 → List Ln) (i : Fin 3) (t : ℕ) : Ln := (ch i).getD t ⟨0, 0, 0⟩

/-- `8192 x / den`, rounded up: the rows use lines with the smaller denominator `8192`. -/
def small (x : ℤ) : ℤ := -((-(8192 * x)) / den)

/-- The number of neighbors of the first point in color `i` that the triple gives. -/
def have2 (a b i : Fin 3) : ℕ := eq1 a i + eq1 b i

/-- The lower bound on the other neighbors in color `i`. -/
def lower (n : ℕ) (D : Fin 3 → ℕ) (a b i : Fin 3) : ℕ :=
  n - 1 - (D 0 + D 1 + D 2 - D i) - have2 a b i

/-- The bound on the other common neighbors of an edge of color `c` in the colors `i` and `j`,
from the bounds `D` on the degrees and `E` of the cells one color pair down. -/
def common (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (c i j : Fin 3) : ℕ :=
  if i.val = j.val then (if i.val = c.val then E c c else D i) else E i j

def Item.ok (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln) : Item → Bool
  | .deg a b _ i _ => decide (have2 a b i ≤ D i)
  | .codeg c i j a b _ => decide (eq1 a i * eq1 b j ≤ common D E c i j)
  | .line i t _ => Nat.blt t (ch i).length
  | _ => true

/-- The products that are added. -/
def Item.pos (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln) : Item → List Tm
  | .deg a b c i y => [⟨y * (n - 3), δ3 a, δ9 (pr b c), m3 i⟩]
  | .mindeg a b c i y => [⟨y * lower n D a b i, δ3 a, δ9 (pr b c), one9⟩]
  | .codeg c i j a b y => [⟨y * (n - 3), δ3 c, δ9 (pr i j), δ9 (pr a b)⟩]
  | .sqEdge c z v w =>
    [⟨z * (n - 3), δ3 c, v, w⟩, ⟨z * (n - 3), δ3 c, w, v⟩, ⟨2 * z, δ3 c, fun p => v p * w p, one9⟩]
  | .sqVert z v w =>
    [⟨z * (n - 2), v, fun p => w (fst3 p), one9⟩, ⟨z * (n - 2), w, fun p => v (fst3 p), one9⟩,
      ⟨2 * z, fun c => v c * w c, one9, one9⟩]
  | .line i t y =>
    [⟨y * 8192 * (n - 2), δ3 i, δ9 (pr i (lineAt ch i t).color), one9⟩,
      ⟨y * (-(small (lineAt ch i t).A + small (lineAt ch i t).B)).toNat, δ3 i, one9, one9⟩,
      ⟨y * (-(small (lineAt ch i t).B)).toNat * (n - 2), δ3 i, m3 i, one9⟩]

/-- The products that are subtracted. -/
def Item.neg (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln) : Item → List Tm
  | .deg a b c i y => [⟨y * (D i - have2 a b i), δ3 a, δ9 (pr b c), one9⟩]
  | .mindeg a b c i y => [⟨y * (n - 3), δ3 a, δ9 (pr b c), m3 i⟩]
  | .codeg c i j a b y =>
    [⟨y * (common D E c i j - eq1 a i * eq1 b j), δ3 c, one9, δ9 (pr a b)⟩]
  | .sqEdge c z v w =>
    [⟨z * (n - 3), δ3 c, v, v⟩, ⟨z * (n - 3), δ3 c, w, w⟩, ⟨z, δ3 c, fun p => v p * v p, one9⟩,
      ⟨z, δ3 c, fun p => w p * w p, one9⟩]
  | .sqVert z v w =>
    [⟨z * (n - 2), v, fun p => v (fst3 p), one9⟩, ⟨z * (n - 2), w, fun p => w (fst3 p), one9⟩,
      ⟨z, fun c => v c * v c, one9, one9⟩, ⟨z, fun c => w c * w c, one9, one9⟩]
  | .line i t y =>
    [⟨y * (small (lineAt ch i t).A + small (lineAt ch i t).B).toNat, δ3 i, one9, one9⟩,
      ⟨y * (small (lineAt ch i t).B).toNat * (n - 2), δ3 i, m3 i, one9⟩]

/-! ### The same numbers, computed faster -/

/-- `2 ^ (128 i)`, the digit number `i`. -/
def pw (i : ℕ) : ℕ := up 1 i

def K3 : ℕ := v9 3 one9

def K27 : ℕ := v9 27 one9

def T81 : ℕ := 1 + pw 81 + pw 162

def T9 : ℕ := 1 + pw 9 + pw 18

/-- A function of one color, with the digits `3` apart. -/
def v33 (a : Fin 3 → ℕ) : ℕ := a 0 + a 1 <<< (128 * 3) + a 2 <<< (128 * 6)

/-- The number of `Item.pos`. -/
def Item.fastPos (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln) : Item → ℕ
  | .deg a b c i y => y * (n - 3) * up T81 (a.val + 3 * (b.val + 3 * c.val) + 27 * i.val)
  | .mindeg a b c i y => y * lower n D a b i * up K27 (a.val + 3 * (b.val + 3 * c.val))
  | .codeg c i j a b y =>
    up (y * (n - 3)) (c.val + 3 * (i.val + 3 * j.val) + 27 * (a.val + 3 * b.val))
  | .sqEdge c z v w =>
    force (v9 3 v) fun v3' => force (v9 3 w) fun w3' => force (v9 27 v) fun v27 =>
    force (v9 27 w) fun w27 =>
      up (z * (n - 3) * (v3' * w27 + w3' * v27) + 2 * z * v9 3 (fun p => v p * w p) * K27) c.val
  | .sqVert z v w =>
    z * (n - 2) * (v3 v * (v33 w * T9) * K27 + v3 w * (v33 v * T9) * K27) +
      2 * z * v3 (fun c => v c * w c) * K3 * K27
  | .line i t y =>
    y * 8192 * (n - 2) * up K27 (i.val + 3 * (i.val + 3 * (lineAt ch i t).color.val)) +
      y * (-(small (lineAt ch i t).A + small (lineAt ch i t).B)).toNat * up (K3 * K27) i.val +
      y * (-(small (lineAt ch i t).B)).toNat * (n - 2) * up (T9 * K27) (i.val + 3 * i.val)

/-- The number of `Item.neg`. -/
def Item.fastNeg (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln) : Item → ℕ
  | .deg a b c i y => y * (D i - have2 a b i) * up K27 (a.val + 3 * (b.val + 3 * c.val))
  | .mindeg a b c i y => y * (n - 3) * up T81 (a.val + 3 * (b.val + 3 * c.val) + 27 * i.val)
  | .codeg c i j a b y =>
    y * (common D E c i j - eq1 a i * eq1 b j) * up K3 (c.val + 27 * (a.val + 3 * b.val))
  | .sqEdge c z v w =>
    force (v9 3 v) fun v3' => force (v9 3 w) fun w3' => force (v9 27 v) fun v27 =>
    force (v9 27 w) fun w27 =>
      up (z * (n - 3) * (v3' * v27 + w3' * w27) +
        z * (v9 3 (fun p => v p * v p) + v9 3 (fun p => w p * w p)) * K27) c.val
  | .sqVert z v w =>
    z * (n - 2) * (v3 v * (v33 v * T9) * K27 + v3 w * (v33 w * T9) * K27) +
      z * (v3 (fun c => v c * v c) + v3 (fun c => w c * w c)) * K3 * K27
  | .line i t y =>
    y * (small (lineAt ch i t).A + small (lineAt ch i t).B).toNat * up (K3 * K27) i.val +
      y * (small (lineAt ch i t).B).toNat * (n - 2) * up (T9 * K27) (i.val + 3 * i.val)

def sumFast (f : Item → ℕ) (l : List Item) : ℕ := l.foldr (fun it s => force s fun s => f it + s) 0

/-! ### The test -/

def sumEnc (l : List Tm) : ℕ := l.foldr (fun t s => t.enc + s) 0

def sumTop (l : List Tm) : ℕ := l.foldr (fun t s => t.top + s) 0

/-- The colorings of four points up to the order of the points, as numbers with a digit in base 3
for each of the edges `01, 02, 03, 12, 13, 23`. -/
def reps : List ℕ :=
  [0, 1, 2, 4, 5, 8, 13, 14, 17, 26, 31, 32, 35, 36, 37, 38, 40, 41, 44, 45, 46, 47, 49, 50, 53,
    62, 67, 68, 71, 72, 73, 74, 76, 77, 80, 120, 121, 122, 123, 124, 125, 132, 133, 134, 151,
    152, 156, 157, 158, 159, 160, 161, 240, 241, 242, 364, 365, 368, 377, 395, 400, 401, 404,
    484, 485, 728]

/-- The color of the edge number `e`. -/
def col6 (m e : ℕ) : ℕ := m / 3 ^ e % 3

def forbidden (k : Fin 3 → ℕ) (m : ℕ) : Bool :=
  let is := fun (c e : ℕ) => col6 m e == c
  let at3 := fun (c x y z : ℕ) => is c x && is c y && is c z
  let has := fun (c : Fin 3) =>
    decide (k c ≤ 1) ||
    (k c == 2 && (is c 0 || is c 1 || is c 2 || is c 3 || is c 4 || is c 5)) ||
    (k c == 3 && (at3 c 0 1 3 || at3 c 0 2 4 || at3 c 1 2 5 || at3 c 3 4 5)) ||
    (k c == 4 && (at3 c 0 1 2 && at3 c 3 4 5))
  has 0 || has 1 || has 2

/-- For each order of the four points, the numbers of the edges `01, 02, 12, 03, 13`. -/
def orders : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 3, 2, 4), (0, 2, 4, 1, 3), (1, 0, 3, 2, 5), (1, 2, 5, 0, 3), (2, 0, 4, 1, 5),
    (2, 1, 5, 0, 4), (0, 3, 1, 4, 2), (0, 4, 2, 3, 1), (3, 0, 1, 4, 5), (3, 4, 5, 0, 1),
    (4, 0, 2, 3, 5), (4, 3, 5, 0, 2), (1, 3, 0, 5, 2), (1, 5, 2, 3, 0), (3, 1, 0, 5, 4),
    (3, 5, 4, 1, 0), (5, 1, 2, 3, 4), (5, 3, 4, 1, 2), (2, 4, 0, 5, 1), (2, 5, 1, 4, 0),
    (4, 2, 0, 5, 3), (4, 5, 3, 2, 0), (5, 2, 1, 4, 3), (5, 4, 3, 2, 1)]

/-- The number of the five colors `(x01, x02, x12, x03, x13)`. -/
def featT (m : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  col6 m t.1 + 3 * col6 m t.2.1 + 9 * col6 m t.2.2.1 + 27 * col6 m t.2.2.2.1 +
    81 * col6 m t.2.2.2.2

/-- The powers of `2 ^ 128` with exponent `242 - f` for the colorings `f` of the orbit of `m`. -/
def revm (m : ℕ) : ℕ := orders.foldr (fun t s => pw (242 - featT m t) + s) 0

/-- The digit number `242` of `N * R`: with `R = revm m`, the sum of the digits of `N` over the
orders of the coloring `m`. -/
def orbit (N R : ℕ) : ℕ := dig (N * R) 242

def positive (k : Fin 3 → ℕ) (P N : ℕ) : Bool :=
  force P fun P => force N fun N => reps.all fun m =>
    forbidden k m || force (revm m) fun R => Nat.blt (orbit N R) (orbit P R)

/-- No coloring of `n` points, by the rows and squares `l`. -/
def check (k : Fin 3 → ℕ) (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln)
    (l : List Item) : Bool :=
  decide (4 ≤ n) && l.all (Item.ok D E ch) &&
    decide (sumTop (l.flatMap (Item.pos n D E ch) ++ l.flatMap (Item.neg n D E ch)) < 2 ^ 120) &&
    positive k (sumFast (Item.fastPos n D E ch) l) (sumFast (Item.fastNeg n D E ch) l)

end

public section

-- the elaborator must not evaluate the powers of the base
attribute [local irreducible] base up pw K3 K27 T81 T9 v9 v3 v33

/-! ### The digits -/

lemma digit {b : ℕ} (hb : 0 < b) : ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, a i < b) → ∀ j : Fin n,
    (∑ i : Fin n, a i * b ^ (i : ℕ)) / b ^ (j : ℕ) % b = a j
  | 0, _, _, j => j.elim0
  | n + 1, a, ha, j => by
    have e : ∑ i : Fin (n + 1), a i * b ^ (i : ℕ) =
        a 0 + b * ∑ i : Fin n, a i.succ * b ^ (i : ℕ) := by
      rw [Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · refine sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ]
        ring
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [e, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0)]
    · rw [e, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (ha 0), Nat.zero_add]
      exact digit hb n (fun i => a i.succ) (fun i => ha _) j

/-- A function of `(c, p, q)` as a number in base `b`. -/
def E5 (b : ℕ) (F : Fin 3 → Fin 9 → Fin 9 → ℕ) : ℕ :=
  ∑ q : Fin 9, (∑ p : Fin 9, (∑ c : Fin 3, F c p q * b ^ (c : ℕ)) * (b ^ 3) ^ (p : ℕ)) *
    (b ^ 27) ^ (q : ℕ)

/-- The same function of the number `i = c + 3 p + 27 q`. -/
def flat (F : Fin 3 → Fin 9 → Fin 9 → ℕ) (i : ℕ) : ℕ :=
  F ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨i / 3 % 9, Nat.mod_lt _ (by norm_num)⟩
    ⟨i / 27 % 9, Nat.mod_lt _ (by norm_num)⟩

lemma flat_eq (F : Fin 3 → Fin 9 → Fin 9 → ℕ) (c : Fin 3) (p q : Fin 9) :
    flat F (c.val + 3 * p.val + 27 * q.val) = F c p q := by
  have := c.isLt
  have := p.isLt
  have := q.isLt
  unfold flat
  congr 1
  · apply Fin.ext
    show _ % 3 = _
    omega
  · apply Fin.ext
    show _ / 3 % 9 = _
    omega
  · apply Fin.ext
    show _ / 27 % 9 = _
    omega

lemma sum_range_blocks (a : ℕ) (f : ℕ → ℕ) : ∀ b,
    ∑ i ∈ range (a * b), f i = ∑ q ∈ range b, ∑ r ∈ range a, f (a * q + r)
  | 0 => by simp
  | b + 1 => by rw [Nat.mul_succ, sum_range_add, sum_range_blocks a f b, sum_range_succ]

lemma E5_eq (b : ℕ) (F : Fin 3 → Fin 9 → Fin 9 → ℕ) :
    E5 b F = ∑ i ∈ range 243, flat F i * b ^ i := by
  rw [show range 243 = range (27 * 9) from rfl, sum_range_blocks, ← Fin.sum_univ_eq_sum_range]
  unfold E5
  refine sum_congr rfl fun q _ => ?_
  rw [show range 27 = range (3 * 9) from rfl, sum_range_blocks, ← Fin.sum_univ_eq_sum_range, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [← Fin.sum_univ_eq_sum_range, sum_mul, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  have e : 3 * 9 * q.val + (3 * p.val + c.val) = c.val + 3 * p.val + 27 * q.val := by omega
  rw [e, flat_eq, pow_add, pow_add, pow_mul b 3, pow_mul b 27]
  ring

/-- Multiplying by the powers with exponent `242 - f` and reading the digit `242` adds the digits
number `f`. -/
lemma dot {B M : ℕ} {G : ℕ → ℕ} (hG : ∀ i < 243, G i ≤ M) (hM : 25 * M < B - 1) (l : List ℕ)
    (hl : ∀ f ∈ l, f < 243) (len : l.length ≤ 24) :
    (∑ i ∈ range 243, G i * B ^ i) * (l.map fun f => B ^ (242 - f)).sum / B ^ 242 % B =
      (l.map G).sum := by
  set X := ∑ i ∈ range 243, G i * B ^ i with hX
  have hB : 1 < B := by omega
  have hB0 : 0 < B := by omega
  have digits : ∀ f < 243, X / B ^ f % B = G f := by
    intro f hf
    have := digit hB0 243 (fun i => G i.val) (fun i => by
      have := hG i.val i.isLt
      omega) ⟨f, hf⟩
    rwa [Fin.sum_univ_eq_sum_range (fun i => G i * B ^ i)] at this
  -- the low part
  have low : ∀ f ≤ 243, (B - 1) * ∑ i ∈ range f, G i * B ^ i ≤ M * (B ^ f - 1) := by
    intro f hf
    induction f with
    | zero => simp
    | succ f ih =>
      have h1 := ih (by omega)
      have h2 : (B - 1) * (G f * B ^ f) ≤ (B - 1) * (M * B ^ f) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hG f (by omega)))
      have p1 : 1 ≤ B ^ f := Nat.one_le_pow _ _ hB0
      have p2 : 1 ≤ B ^ (f + 1) := Nat.one_le_pow _ _ hB0
      have : M * (B ^ f - 1) + (B - 1) * (M * B ^ f) = M * (B ^ (f + 1) - 1) := by
        zify [p1, p2, hB.le]
        ring
      rw [sum_range_succ, Nat.mul_add, ← this]
      exact Nat.add_le_add h1 h2
  have modlow : ∀ f ≤ 243, (B - 1) * (X % B ^ f) ≤ M * (B ^ f - 1) := by
    intro f hf
    refine le_trans (Nat.mul_le_mul_left _ ?_) (low f hf)
    have split : X = (∑ i ∈ range f, G i * B ^ i) +
        B ^ f * ∑ i ∈ range (243 - f), G (f + i) * B ^ i := by
      have e : (243 : ℕ) = f + (243 - f) := by omega
      rw [hX]
      have e2 : ∑ i ∈ range 243, G i * B ^ i = ∑ i ∈ range (f + (243 - f)), G i * B ^ i :=
        congrArg (fun m => ∑ i ∈ range m, G i * B ^ i) e
      refine e2.trans ((sum_range_add _ _ _).trans (congrArg _ ?_))
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_add]
      ring
    rw [split, Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  -- the parts below digit `242`
  set S := (l.map fun f => X % B ^ f * B ^ (242 - f)).sum with hS
  set Q := (l.map fun f => X / B ^ f).sum with hQ
  have total : X * (l.map fun f => B ^ (242 - f)).sum = S + B ^ 242 * Q := by
    rw [hS, hQ]
    have : ∀ l : List ℕ, (∀ f ∈ l, f < 243) →
        X * (l.map fun f => B ^ (242 - f)).sum =
          (l.map fun f => X % B ^ f * B ^ (242 - f)).sum + B ^ 242 * (l.map fun f => X / B ^ f).sum := by
      intro l
      induction l with
      | nil => simp
      | cons f l ih =>
        intro h
        have hf := h f List.mem_cons_self
        have rest := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
        have one : X * B ^ (242 - f) = X % B ^ f * B ^ (242 - f) + B ^ 242 * (X / B ^ f) := by
          have e : B ^ 242 = B ^ f * B ^ (242 - f) := by
            rw [← pow_add, Nat.add_sub_cancel' (show f ≤ 242 by omega)]
          conv_lhs => rw [← Nat.mod_add_div X (B ^ f)]
          rw [e]
          ring
        simp only [List.map_cons, List.sum_cons, Nat.mul_add, one, rest]
        ring
    exact this l hl
  have Slt : S < B ^ 242 := by
    have each : ∀ f ∈ l, (B - 1) * (X % B ^ f * B ^ (242 - f)) ≤ M * B ^ 242 := by
      intro f hf
      have hf' := hl f hf
      have h1 := Nat.mul_le_mul_right (B ^ (242 - f)) (modlow f (by omega))
      have e : B ^ f * B ^ (242 - f) = B ^ 242 := by
        rw [← pow_add, Nat.add_sub_cancel' (show f ≤ 242 by omega)]
      rw [← Nat.mul_assoc]
      refine le_trans h1 ?_
      rw [Nat.mul_assoc, ← e]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have all : ∀ l' : List ℕ, (∀ f ∈ l', f ∈ l) →
        (B - 1) * (l'.map fun f => X % B ^ f * B ^ (242 - f)).sum ≤ l'.length * (M * B ^ 242) := by
      intro l'
      induction l' with
      | nil => simp
      | cons f l' ih =>
        intro h
        have h1 := each f (h f List.mem_cons_self)
        have h2 := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul,
          Nat.add_comm (l'.length * _)]
        exact Nat.add_le_add h1 h2
    have h1 := all l fun _ h => h
    have h2 : l.length * (M * B ^ 242) ≤ 24 * (M * B ^ 242) := Nat.mul_le_mul_right _ len
    have pos : 0 < B ^ 242 := pow_pos hB0 _
    have h3 : (B - 1) * S < (B - 1) * B ^ 242 := by
      refine lt_of_le_of_lt (le_trans h1 h2) ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pos
    exact Nat.lt_of_mul_lt_mul_left h3
  have sumlt : (l.map G).sum < B := by
    have : ∀ l' : List ℕ, (∀ f ∈ l', f < 243) → (l'.map G).sum ≤ l'.length * M := by
      intro l'
      induction l' with
      | nil => simp
      | cons f l' ih =>
        intro h
        have h1 := hG f (h f List.mem_cons_self)
        have h2 := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
          Nat.add_comm (l'.length * _)]
        exact Nat.add_le_add h1 h2
    have := le_trans (this l hl) (Nat.mul_le_mul_right M len)
    omega
  have Qmod : Q % B = (l.map G).sum % B := by
    rw [hQ]
    have : ∀ l' : List ℕ, (∀ f ∈ l', f < 243) →
        (l'.map fun f => X / B ^ f).sum % B = (l'.map G).sum % B := by
      intro l'
      induction l' with
      | nil => simp
      | cons f l' ih =>
        intro h
        have h1 := digits f (h f List.mem_cons_self)
        have h2 := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mod, h1, h2]
        exact Nat.add_mod_mod _ _ _
    exact this l hl
  rw [total, Nat.add_mul_div_left _ _ (pow_pos hB0 _), Nat.div_eq_of_lt Slt, Nat.zero_add, Qmod,
    Nat.mod_eq_of_lt sumlt]

/-! ### Products as numbers -/

lemma shl128 (x m : ℕ) : x <<< (128 * m) = x * base ^ m := by
  rw [Nat.shiftLeft_eq, pow_mul, base]

lemma up_eq (x i : ℕ) : up x i = x * base ^ i := by
  rw [up]
  exact shl128 x i

lemma fin9 (f : Fin 9 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

lemma v3_eq (a : Fin 3 → ℕ) : v3 a = ∑ c : Fin 3, a c * base ^ (c : ℕ) := by
  have e1 : a 1 <<< (128 * 1) = a 1 * base ^ 1 := shl128 _ _
  have e2 : a 2 <<< (128 * 2) = a 2 * base ^ 2 := shl128 _ _
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  unfold v3
  rw [Fin.sum_univ_three, e1, e2]
  simp only [Fin.val_zero, Fin.val_one, h2, pow_zero, mul_one]

lemma v9_eq (s : ℕ) (b : Fin 9 → ℕ) : v9 s b = ∑ p : Fin 9, b p * (base ^ s) ^ (p : ℕ) := by
  have e : ∀ x m : ℕ, x <<< (128 * (s * m)) = x * (base ^ s) ^ m := by
    intro x m
    rw [shl128, pow_mul]
  have e1 : b 1 <<< (128 * s) = b 1 * (base ^ s) ^ 1 := by
    rw [shl128, pow_one]
  rw [fin9, v9, e1, e, e, e, e, e, e, e]
  have z : b 0 * (base ^ s) ^ 0 = b 0 := by rw [pow_zero, mul_one]
  conv_lhs => rw [← z]
  rfl

lemma sum9_eq (b : Fin 9 → ℕ) : sum9 b = ∑ p, b p := by
  rw [fin9, sum9]

lemma Tm.enc_eq (t : Tm) : t.enc = E5 base t.val := by
  unfold Tm.enc E5 Tm.val
  rw [v3_eq, v9_eq, v9_eq, mul_assoc, mul_assoc]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
  ring

lemma Tm.le_top (t : Tm) (c : Fin 3) (p q : Fin 9) : t.val c p q ≤ t.top := by
  have h1 : t.α c ≤ t.α 0 + t.α 1 + t.α 2 := by
    rw [← Fin.sum_univ_three]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
  have h2 : t.β p ≤ sum9 t.β := by
    rw [sum9_eq]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)
  have h3 : t.γ q ≤ sum9 t.γ := by
    rw [sum9_eq]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ q)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3

/-- The sum of the values of a list of products. -/
def vals (l : List Tm) (c : Fin 3) (p q : Fin 9) : ℕ := (l.map fun t => t.val c p q).sum

lemma sumEnc_eq : ∀ l : List Tm, sumEnc l = E5 base (vals l)
  | [] => by simp [sumEnc, E5, vals]
  | t :: l => by
    have ih := sumEnc_eq l
    unfold sumEnc at ih ⊢
    rw [List.foldr_cons, ih, Tm.enc_eq]
    unfold E5 vals
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]

lemma vals_le_top : ∀ (l : List Tm) (c : Fin 3) (p q : Fin 9), vals l c p q ≤ sumTop l
  | [], _, _, _ => by simp [vals, sumTop]
  | t :: l, c, p, q => by
    have := vals_le_top l c p q
    have h := t.le_top c p q
    simp only [vals, List.map_cons, List.sum_cons, sumTop, List.foldr_cons] at this ⊢
    exact Nat.add_le_add h this

lemma sumTop_append : ∀ l₁ l₂ : List Tm, sumTop (l₁ ++ l₂) = sumTop l₁ + sumTop l₂
  | [], l₂ => by simp [sumTop]
  | t :: l₁, l₂ => by
    have ih := sumTop_append l₁ l₂
    simp only [sumTop, List.cons_append, List.foldr_cons] at ih ⊢
    omega

lemma pw_eq (i : ℕ) : pw i = base ^ i := by rw [pw, up_eq, one_mul]

lemma v9_δ9 (s : ℕ) (a : Fin 9) : v9 s (δ9 a) = pw (s * a.val) := by
  rw [v9_eq, pw_eq, pow_mul]
  simp [δ9, Fin.val_inj]

lemma v3_δ3 (a : Fin 3) : v3 (δ3 a) = pw a.val := by
  rw [v3_eq, pw_eq]
  simp [δ3, Fin.val_inj]

lemma v9_m3 (i : Fin 3) : v9 27 (m3 i) = pw (27 * i.val) * T81 := by
  have e1 : pw (27 * i.val) = (base ^ 27) ^ i.val := by rw [pw_eq, pow_mul]
  have e3 : pw 81 = (base ^ 27) ^ 3 := by rw [pw_eq, ← pow_mul]
  have e6 : pw 162 = (base ^ 27) ^ 6 := by rw [pw_eq, ← pow_mul]
  unfold T81
  rw [v9_eq, fin9, e1, e3, e6]
  generalize base ^ 27 = B
  fin_cases i <;> simp [m3] <;> ring

lemma v9_m3' (i : Fin 3) : v9 3 (m3 i) = pw (3 * i.val) * T9 := by
  have e1 : pw (3 * i.val) = (base ^ 3) ^ i.val := by rw [pw_eq, pow_mul]
  have e3 : pw 9 = (base ^ 3) ^ 3 := by rw [pw_eq, ← pow_mul]
  have e6 : pw 18 = (base ^ 3) ^ 6 := by rw [pw_eq, ← pow_mul]
  unfold T9
  rw [v9_eq, fin9, e1, e3, e6]
  generalize base ^ 3 = B
  fin_cases i <;> simp [m3] <;> ring

lemma v9_fst3 (v : Fin 3 → ℕ) : v9 3 (fun p => v (fst3 p)) = v33 v * T9 := by
  have f : ∀ (p : Fin 9) (j : Fin 3), p.val % 3 = j.val → fst3 p = j := fun p j h => Fin.ext h
  have h2 : ((2 : Fin 9) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 9) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 9) : ℕ) = 4 := rfl
  have h5 : ((5 : Fin 9) : ℕ) = 5 := rfl
  have h6 : ((6 : Fin 9) : ℕ) = 6 := rfl
  have h7 : ((7 : Fin 9) : ℕ) = 7 := rfl
  have h8 : ((8 : Fin 9) : ℕ) = 8 := rfl
  have e1 : v 1 <<< (128 * 3) = v 1 * (base ^ 3) ^ 1 := by rw [shl128, pow_one]
  have e2 : v 2 <<< (128 * 6) = v 2 * (base ^ 3) ^ 2 := by rw [shl128, ← pow_mul]
  have e9 : pw 9 = (base ^ 3) ^ 3 := by rw [pw_eq, ← pow_mul]
  have e18 : pw 18 = (base ^ 3) ^ 6 := by rw [pw_eq, ← pow_mul]
  unfold v33 T9
  rw [v9_eq, fin9, e1, e2, e9, e18, f 0 0 rfl, f 1 1 rfl, f 2 2 rfl, f 3 0 rfl, f 4 1 rfl,
    f 5 2 rfl, f 6 0 rfl, f 7 1 rfl, f 8 2 rfl]
  generalize base ^ 3 = B
  simp only [Fin.val_zero, Fin.val_one, h2, h3, h4, h5, h6, h7, h8]
  ring

lemma pw_add (a b : ℕ) : pw (a + b) = pw a * pw b := by
  rw [pw_eq, pw_eq, pw_eq, pow_add]

lemma up_pw (x i : ℕ) : up x i = x * pw i := by
  rw [up_eq, pw_eq]

lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

lemma enc_mk (w : ℕ) (α : Fin 3 → ℕ) (β γ : Fin 9 → ℕ) :
    (⟨w, α, β, γ⟩ : Tm).enc = w * v3 α * v9 3 β * v9 27 γ := rfl

lemma sumEnc_cons (t : Tm) (l : List Tm) : sumEnc (t :: l) = t.enc + sumEnc l := rfl

lemma sumEnc_nil : sumEnc [] = 0 := rfl

lemma one9_3 : v9 3 one9 = K3 := by rw [K3]

lemma one9_27 : v9 27 one9 = K27 := by rw [K27]

lemma pr_val (i j : Fin 3) : (pr i j).val = i.val + 3 * j.val := rfl

-- only rewriting with proofs here: a definitional step would make the kernel evaluate the constants
lemma fastPos_eq (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln)
    (it : Item) : it.fastPos n D E ch = sumEnc (it.pos n D E ch) := by
  cases it with
  | deg a b c i y =>
    rw [Item.fastPos.eq_1, Item.pos.eq_1, sumEnc_cons, sumEnc_nil, enc_mk, add_zero, v3_δ3, v9_δ9,
      v9_m3, up_pw, pw_add, pw_add, pr_val]
    ring
  | mindeg a b c i y =>
    rw [Item.fastPos.eq_2, Item.pos.eq_2, sumEnc_cons, sumEnc_nil, enc_mk, add_zero, v3_δ3, v9_δ9,
      one9_27, up_pw, pw_add, pr_val]
    ring
  | codeg c i j a b y =>
    have e : c.val + 3 * (i.val + 3 * j.val) + 27 * (a.val + 3 * b.val) =
        c.val + 3 * (pr i j).val + 27 * (pr a b).val := by rw [pr_val, pr_val]
    rw [Item.fastPos.eq_3, Item.pos.eq_3, sumEnc_cons, sumEnc_nil, enc_mk, add_zero, v3_δ3, v9_δ9,
      v9_δ9, up_pw, e, pw_add, pw_add]
    ring
  | sqEdge c z v w =>
    rw [Item.fastPos.eq_4, Item.pos.eq_4, sumEnc_cons, sumEnc_cons, sumEnc_cons, sumEnc_nil,
      enc_mk, enc_mk, enc_mk, force_eq, force_eq, force_eq, force_eq, v3_δ3, one9_27, up_pw]
    ring
  | sqVert z v w =>
    rw [Item.fastPos.eq_5, Item.pos.eq_5, sumEnc_cons, sumEnc_cons, sumEnc_cons, sumEnc_nil,
      enc_mk, enc_mk, enc_mk, v9_fst3, v9_fst3, one9_3, one9_27]
    ring
  | line i t y =>
    rw [Item.fastPos.eq_6, Item.pos.eq_6, sumEnc_cons, sumEnc_cons, sumEnc_cons, sumEnc_nil,
      enc_mk, enc_mk, enc_mk, v3_δ3, v9_δ9, one9_27, one9_3, v9_m3', up_pw, up_pw, up_pw, pw_add,
      pw_add, pr_val]
    ring

lemma fastNeg_eq (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln)
    (it : Item) : it.fastNeg n D E ch = sumEnc (it.neg n D E ch) := by
  cases it with
  | deg a b c i y =>
    rw [Item.fastNeg.eq_1, Item.neg.eq_1, sumEnc_cons, sumEnc_nil, enc_mk, add_zero, v3_δ3, v9_δ9,
      one9_27, up_pw, pw_add, pr_val]
    ring
  | mindeg a b c i y =>
    rw [Item.fastNeg.eq_2, Item.neg.eq_2, sumEnc_cons, sumEnc_nil, enc_mk, add_zero, v3_δ3, v9_δ9,
      v9_m3, up_pw, pw_add, pw_add, pr_val]
    ring
  | codeg c i j a b y =>
    have e : c.val + 27 * (a.val + 3 * b.val) = c.val + 27 * (pr a b).val := by rw [pr_val]
    rw [Item.fastNeg.eq_3, Item.neg.eq_3, sumEnc_cons, sumEnc_nil, enc_mk, add_zero, v3_δ3, one9_3,
      v9_δ9, up_pw, e, pw_add]
    ring
  | sqEdge c z v w =>
    rw [Item.fastNeg.eq_4, Item.neg.eq_4, sumEnc_cons, sumEnc_cons, sumEnc_cons, sumEnc_cons,
      sumEnc_nil, enc_mk, enc_mk, enc_mk, enc_mk, force_eq, force_eq, force_eq, force_eq, v3_δ3,
      one9_27, up_pw]
    ring
  | sqVert z v w =>
    rw [Item.fastNeg.eq_5, Item.neg.eq_5, sumEnc_cons, sumEnc_cons, sumEnc_cons, sumEnc_cons,
      sumEnc_nil, enc_mk, enc_mk, enc_mk, enc_mk, v9_fst3, v9_fst3, one9_3, one9_27]
    ring
  | line i t y =>
    rw [Item.fastNeg.eq_6, Item.neg.eq_6, sumEnc_cons, sumEnc_cons, sumEnc_nil, enc_mk, enc_mk,
      v3_δ3, one9_27, one9_3, v9_m3', up_pw, up_pw, pw_add]
    ring

lemma sumEnc_append : ∀ l₁ l₂ : List Tm, sumEnc (l₁ ++ l₂) = sumEnc l₁ + sumEnc l₂
  | [], l₂ => by simp [sumEnc]
  | t :: l₁, l₂ => by
    have ih := sumEnc_append l₁ l₂
    simp only [sumEnc, List.cons_append, List.foldr_cons] at ih ⊢
    omega

lemma sumFast_eq (f : Item → ℕ) (g : Item → List Tm) (h : ∀ it, f it = sumEnc (g it)) :
    ∀ l : List Item, sumFast f l = sumEnc (l.flatMap g)
  | [] => rfl
  | it :: l => by
    have ih := sumFast_eq f g h l
    unfold sumFast at ih ⊢
    rw [List.foldr_cons, force_eq, ih, h, List.flatMap_cons, sumEnc_append]

/-! ### The value of an item on a coloring of four points -/

section
variable (n : ℕ) (D : Fin 3 → ℕ) (E : Fin 3 → Fin 3 → ℕ) (ch : Fin 3 → List Ln)

/-- The difference of the products. -/
def Item.val (it : Item) (c : Fin 3) (p q : Fin 9) : ℤ :=
  (vals (it.pos n D E ch) c p q : ℤ) - vals (it.neg n D E ch) c p q

def Item.fn (it : Item) (x : Pattern 3) : ℤ :=
  it.val n D E ch (x 0 1) (pr (x 0 2) (x 1 2)) (pr (x 0 3) (x 1 3))

end

/-! ### Each item has a sum `≤ 0` -/

lemma δ3_eq (a c : Fin 3) : δ3 a c = if c = a then 1 else 0 := by
  simp only [δ3, Fin.val_inj]

lemma δ9_eq (a p : Fin 9) : δ9 a p = if p = a then 1 else 0 := by
  simp only [δ9, Fin.val_inj]

lemma pr_inj {i j i' j' : Fin 3} : pr i j = pr i' j' ↔ i = i' ∧ j = j' := by
  simp only [pr, Fin.ext_iff]
  omega

lemma m3_pr (i x y : Fin 3) : m3 i (pr x y) = if x = i then 1 else 0 := by
  have : (pr x y).val % 3 = x.val := by
    simp only [pr]
    omega
  simp only [m3, this, Fin.val_inj]

lemma fst3_pr (x y : Fin 3) : fst3 (pr x y) = x := by
  simp only [fst3, pr, Fin.ext_iff]
  omega

lemma eq1_eq (a b : Fin 3) : eq1 a b = if a = b then 1 else 0 := by
  simp only [eq1, Fin.val_inj]

/-- The unpaired colors. -/
def y9 (v w : Fin 9 → ℕ) (i j : Fin 3) : ℤ := (v (pr i j) : ℤ) - w (pr i j)

section
variable {V : Type} [DecidableEq V] {col : V → V → Fin 3} {S : Finset V} {k : Fin 3 → ℕ}

/-- The cell with one point less in color `i`. -/
def dec1 (k : Fin 3 → ℕ) (i : Fin 3) : Fin 3 → ℕ := fun t => if t = i then k t - 1 else k t

lemma card_lt_of_free {T : Finset V} {k : Fin 3 → ℕ} {m : ℕ} (sym : ∀ x y, col x y = col y x)
    (free : Free col T k) (h : Bound k m) : #T < m := by
  by_contra! hm
  obtain ⟨c, U, hU, hc, mono⟩ := h V col sym T hm
  exact free c U hU hc mono

/-- A clique of color `i` less one among neighbors of `u` in color `i` is impossible. -/
lemma free_step (sym : ∀ x y, col x y = col y x) (free : Free col S k) {i c : Fin 3}
    (hk : 1 ≤ k i) {u : V} (hu : u ∈ S) {T : Finset V} (hT : T ⊆ S)
    (adj : c = i → T ⊆ nbhd col S i u) (hc : #T = dec1 k i c)
    (mono : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = c) : False := by
  unfold dec1 at hc
  by_cases e : c = i
  · subst c
    rw [ite_eq_left rfl] at hc
    obtain ⟨h1, h2⟩ := extend sym (adj rfl) mono
    exact free i (insert u T) (insert_subset hu hT) (by omega) h2
  · rw [ite_eq_right e] at hc
    exact free c T hT hc mono

lemma free_nbhd1 (sym : ∀ x y, col x y = col y x) (free : Free col S k) {i : Fin 3}
    (hk : 1 ≤ k i) {u : V} (hu : u ∈ S) : Free col (nbhd col S i u) (dec1 k i) :=
  fun _ T hT hc mono => free_step sym free hk hu (hT.trans (filter_subset _ _)) (fun _ => hT) hc mono

variable (sym : ∀ x y, col x y = col y x) (free : Free col S k) (hk : ∀ i, 2 ≤ k i)
  {D : Fin 3 → ℕ} {E : Fin 3 → Fin 3 → ℕ} (hD : ∀ i, Bound (dec1 k i) (D i + 1))
  (hE : ∀ i j, Bound (dec1 (dec1 k i) j) (E i j + 1))
include sym free hk hD

lemma card_nbhd_le {u : V} (hu : u ∈ S) (i : Fin 3) : #(nbhd col S i u) ≤ D i :=
  Nat.le_of_lt_succ (card_lt_of_free sym
    (free_nbhd1 sym free (le_trans one_le_two (hk i)) hu) (hD i))

include hE in
/-- The bound on the common neighbors. -/
lemma common_le (c i j : Fin 3) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (uv : u ≠ v)
    (huv : col u v = c) :
    #(((S.erase u).erase v).filter fun w => col u w = i ∧ col v w = j) ≤ common D E c i j := by
  set C := ((S.erase u).erase v).filter fun w => col u w = i ∧ col v w = j with hC
  have mem : ∀ w ∈ C, w ∈ S ∧ u ≠ w ∧ col u w = i ∧ v ≠ w ∧ col v w = j := by
    intro w hw
    simp only [hC, mem_filter, mem_erase] at hw
    exact ⟨hw.1.2.2, hw.1.2.1.symm, hw.2.1, hw.1.1.symm, hw.2.2⟩
  have sub : C ⊆ S := fun w hw => (mem w hw).1
  have nu : C ⊆ nbhd col S i u := fun w hw =>
    mem_filter.2 ⟨(mem w hw).1, (mem w hw).2.1, (mem w hw).2.2.1⟩
  have nv : C ⊆ nbhd col S j v := fun w hw =>
    mem_filter.2 ⟨(mem w hw).1, (mem w hw).2.2.2.1, (mem w hw).2.2.2.2⟩
  have k1 : ∀ i, 1 ≤ k i := fun i => le_trans one_le_two (hk i)
  unfold common
  split_ifs with h1 h2
  · obtain rfl : i = j := Fin.ext h1
    obtain rfl : i = c := Fin.ext h2
    have v_mem : v ∈ nbhd col S i u := mem_filter.2 ⟨hv, uv, huv⟩
    have first := free_nbhd1 sym free (k1 i) hu
    have k2 : 1 ≤ dec1 k i i := by
      have := hk i
      simp only [dec1, ↓reduceIte]
      omega
    have second := free_nbhd1 sym first k2 v_mem
    have inside : C ⊆ nbhd col (nbhd col S i u) i v := fun w hw =>
      mem_filter.2 ⟨nu hw, (mem w hw).2.2.2.1, (mem w hw).2.2.2.2⟩
    have : Free col C (dec1 (dec1 k i) i) := fun c T hT => second c T (hT.trans inside)
    exact Nat.le_of_lt_succ (card_lt_of_free sym this (hE i i))
  · obtain rfl : i = j := Fin.ext h1
    exact le_trans (card_le_card nu) (card_nbhd_le sym free hk hD hu i)
  · have ij : i ≠ j := fun e => h1 (congrArg Fin.val e)
    have : Free col C (dec1 (dec1 k i) j) := by
      intro d T hT hcard mono
      have hTS : T ⊆ S := hT.trans sub
      by_cases e : d = j
      · subst d
        have : #T = dec1 k j j := by
          rw [hcard]
          simp only [dec1, ↓reduceIte, ite_eq_right ij.symm]
        exact free_step sym free (k1 j) hv hTS (fun _ => hT.trans nv) this mono
      · have : #T = dec1 k i d := by
          rw [hcard]
          exact ite_eq_right e
        exact free_step sym free (k1 i) hu hTS (fun _ => hT.trans nu) this mono
    exact Nat.le_of_lt_succ (card_lt_of_free sym this (hE i j))

omit hk hD in
lemma card_others_nbhd {u v w : V} (hv : v ∈ S) (hw : w ∈ S) (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) (i : Fin 3) :
    (#((others S u v w).filter fun z => col u z = i) : ℤ) =
      #(nbhd col S i u) - eq1 (col u v) i - eq1 (col u w) i := by
  have e : (others S u v w).filter (fun z => col u z = i) =
      ((nbhd col S i u).erase v).erase w := by
    ext z
    simp only [others, nbhd, mem_filter, mem_erase, ne_comm (a := u)]
    tauto
  have mem : ∀ x ∈ S, u ≠ x → (x ∈ nbhd col S i u ↔ col u x = i) := by
    intro x hx ux
    simp only [nbhd, mem_filter]
    tauto
  have step : ∀ (T : Finset V) (a : V), (#(T.erase a) : ℤ) = #T - (if a ∈ T then 1 else 0) := by
    intro T a
    split_ifs with h
    · rw [card_erase_of_mem h]
      have := card_pos.2 ⟨a, h⟩
      omega
    · rw [erase_eq_of_notMem h, sub_zero]
  have wm : w ∈ (nbhd col S i u).erase v ↔ col u w = i := by
    rw [mem_erase, mem w hw uw]
    exact and_iff_right vw.symm
  rw [e, step, step, eq1_eq, eq1_eq]
  simp only [wm, mem v hv uv]
  push_cast
  ring

include hE

/-- A row or square has a sum `≤ 0`. -/
lemma item_le {ch : Fin 3 → List Ln} (lines : ∀ i, ∀ l ∈ ch i, Line (dec1 k i) l.color l.A l.B den)
    (h4 : 4 ≤ #S) (it : Item) (ok : it.ok D E ch = true) : over col S (it.fn (#S) D E ch) ≤ 0 := by
  have h3 : ((#S - 3 : ℕ) : ℤ) = (#S : ℤ) - 3 := by omega
  have h2 : ((#S - 2 : ℕ) : ℤ) = (#S : ℤ) - 2 := by omega
  cases it with
  | deg a b c i y =>
    have hv : have2 a b i ≤ D i := of_decide_eq_true ok
    have base := over_degree_le (col := col) (S := S) a b c i ((D i - have2 a b i : ℕ) : ℤ) ?_
    swap
    · intro u hu v hv' w hw uv uw vw ca cb _
      rw [card_others_nbhd sym free hv' hw uv uw vw, ca, cb]
      have := card_nbhd_le sym free hk hD hu i
      rw [Nat.cast_sub hv, have2]
      push_cast
      omega
    have eq : ∀ x : Pattern 3, (Item.deg a b c i y).fn (#S) D E ch x = (y : ℤ) *
        (if x 0 1 = a ∧ x 0 2 = b ∧ x 1 2 = c then
          ((#S : ℤ) - 3) * (if x 0 3 = i then 1 else 0) - ((D i - have2 a b i : ℕ) : ℤ) else 0) := by
      intro x
      simp only [Item.fn, Item.val, vals, Item.pos, Item.neg, Tm.val, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, δ3_eq, δ9_eq, pr_inj, m3_pr, one9]
      by_cases h1 : x 0 1 = a <;> by_cases h5 : x 0 2 = b ∧ x 1 2 = c <;>
        by_cases h6 : x 0 3 = i <;> simp [h1, h5, h6, h3] <;> ring
    unfold over at base ⊢
    rw [sum_congr rfl fun q _ => eq _, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) base
  | mindeg a b c i y =>
    have base := over_degree_ge (col := col) (S := S) a b c i ((lower (#S) D a b i : ℕ) : ℤ) ?_
    swap
    · intro u hu v hv' w hw uv uw vw ca cb _
      rw [card_others_nbhd sym free hv' hw uv uw vw, ca, cb]
      have total := sum_card_nbhd (col := col) hu
      rw [Fin.sum_univ_three] at total
      have d0 := card_nbhd_le sym free hk hD hu 0
      have d1 := card_nbhd_le sym free hk hD hu 1
      have d2 := card_nbhd_le sym free hk hD hu 2
      have pos : (eq1 a i : ℤ) + eq1 b i ≤ #(nbhd col S i u) := by
        have := card_others_nbhd sym free hv' hw uv uw vw i
        rw [ca, cb] at this
        have := Int.natCast_nonneg (#((others S u v w).filter fun z => col u z = i))
        omega
      unfold lower have2
      have three : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases three with rfl | rfl | rfl <;> omega
    have eq : ∀ x : Pattern 3, (Item.mindeg a b c i y).fn (#S) D E ch x = (y : ℤ) *
        (if x 0 1 = a ∧ x 0 2 = b ∧ x 1 2 = c then
          ((lower (#S) D a b i : ℕ) : ℤ) - ((#S : ℤ) - 3) * (if x 0 3 = i then 1 else 0)
          else 0) := by
      intro x
      simp only [Item.fn, Item.val, vals, Item.pos, Item.neg, Tm.val, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, δ3_eq, δ9_eq, pr_inj, m3_pr, one9]
      by_cases h1 : x 0 1 = a <;> by_cases h5 : x 0 2 = b ∧ x 1 2 = c <;>
        by_cases h6 : x 0 3 = i <;> simp [h1, h5, h6, h3] <;> ring
    unfold over at base ⊢
    rw [sum_congr rfl fun q _ => eq _, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) base
  | codeg c i j a b y =>
    have hv : eq1 a i * eq1 b j ≤ common D E c i j := of_decide_eq_true ok
    have base := over_codegree (col := col) (S := S) c i j a b (common D E c i j)
      fun u hu v hv' uv huv => common_le sym free hk hD hE c i j hu hv' uv huv
    have eq : ∀ x : Pattern 3, (Item.codeg c i j a b y).fn (#S) D E ch x = (y : ℤ) *
        (if x 0 1 = c ∧ x 0 3 = a ∧ x 1 3 = b then
          ((#S : ℤ) - 3) * (if x 0 2 = i ∧ x 1 2 = j then 1 else 0) -
            ((common D E c i j : ℤ) - if a = i ∧ b = j then 1 else 0) else 0) := by
      intro x
      have e : (eq1 a i * eq1 b j : ℕ) = if a = i ∧ b = j then 1 else 0 := by
        rw [eq1_eq, eq1_eq]
        by_cases p : a = i <;> by_cases q : b = j <;> simp [p, q]
      simp only [Item.fn, Item.val, vals, Item.pos, Item.neg, Tm.val, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, δ3_eq, δ9_eq, pr_inj, one9]
      have cast : ((common D E c i j - eq1 a i * eq1 b j : ℕ) : ℤ) =
          (common D E c i j : ℤ) - if a = i ∧ b = j then 1 else 0 := by
        rw [Nat.cast_sub hv, e]
        push_cast
        rfl
      by_cases h1 : x 0 1 = c <;> by_cases h5 : x 0 3 = a ∧ x 1 3 = b <;>
        by_cases h6 : x 0 2 = i ∧ x 1 2 = j <;> simp [h1, h5, h6, h3, cast] <;> ring
    unfold over at base ⊢
    rw [sum_congr rfl fun q _ => eq _, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) base
  | sqEdge c z v w =>
    have base := over_square_edge (col := col) (S := S) c 0 (y9 v w)
    have eq : ∀ x : Pattern 3, (Item.sqEdge c z v w).fn (#S) D E ch x = -((z : ℤ) *
        (if x 0 1 = c then
          (0 : ℤ) ^ 2 * ((#S : ℤ) - 2) + 2 * 0 * y9 v w (x 0 2) (x 1 2) * ((#S : ℤ) - 2) +
            ((#S : ℤ) - 3) * (y9 v w (x 0 2) (x 1 2) * y9 v w (x 0 3) (x 1 3)) +
            y9 v w (x 0 2) (x 1 2) ^ 2 else 0)) := by
      intro x
      simp only [Item.fn, Item.val, vals, Item.pos, Item.neg, Tm.val, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, δ3_eq, one9, y9]
      by_cases h1 : x 0 1 = c <;> simp [h1, h3] <;> ring
    unfold over at base ⊢
    rw [sum_congr rfl fun q _ => eq _, sum_neg_distrib, ← mul_sum]
    exact neg_nonpos.2 (mul_nonneg (Int.natCast_nonneg _) base)
  | sqVert z v w =>
    have base := over_square_vertex (col := col) (S := S) 0 (fun c => (v c : ℤ) - w c)
      (by omega)
    have eq : ∀ x : Pattern 3, (Item.sqVert z v w).fn (#S) D E ch x = -((z : ℤ) *
        ((0 : ℤ) ^ 2 * ((#S : ℤ) - 1) + 2 * 0 * ((v (x 0 1) : ℤ) - w (x 0 1)) * ((#S : ℤ) - 1) +
          ((#S : ℤ) - 2) * (((v (x 0 1) : ℤ) - w (x 0 1)) * ((v (x 0 2) : ℤ) - w (x 0 2))) +
          ((v (x 0 1) : ℤ) - w (x 0 1)) ^ 2)) := by
      intro x
      simp only [Item.fn, Item.val, vals, Item.pos, Item.neg, Tm.val, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, fst3_pr, one9]
      push_cast [h2]
      ring
    unfold over at base ⊢
    rw [sum_congr rfl fun q _ => eq _, sum_neg_distrib, ← mul_sum]
    exact neg_nonpos.2 (mul_nonneg (Int.natCast_nonneg _) base)
  | line i t y =>
    have ht : t < (ch i).length := by
      have : Nat.blt t (ch i).length = true := ok
      rwa [Nat.blt_eq] at this
    set l := lineAt ch i t with hl
    have mem : l ∈ ch i := by
      rw [hl, lineAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      exact List.getElem_mem ht
    have upd : Function.update k i (k i - 1) = dec1 k i := by
      funext t
      unfold dec1
      by_cases e : t = i
      · subst e
        rw [Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne e, ite_eq_right e]
    have up_round : ∀ x : ℤ, x * 8192 ≤ small x * den := by
      intro x
      have := Int.ediv_mul_le (-(8192 * x)) (b := den) (by decide)
      unfold small
      rw [neg_mul]
      omega
    have ln : Line (Function.update k i (k i - 1)) l.color (small l.A) (small l.B) 8192 := by
      rw [upd]
      exact Line.weaken (lines i l mem) (by decide) (by decide) (up_round _) (up_round _)
    have base := over_line (col := col) (S := S) sym free (le_trans one_le_two (hk i)) ln (by omega)
    have eq : ∀ x : Pattern 3, (Item.line i t y).fn (#S) D E ch x = (y : ℤ) *
        (8192 * ((#S : ℤ) - 2) * (if x 0 1 = i ∧ x 0 2 = i ∧ x 1 2 = l.color then 1 else 0)
          - (small l.A + small l.B) * (if x 0 1 = i then 1 else 0)
          - small l.B * ((#S : ℤ) - 2) * (if x 0 1 = i ∧ x 0 2 = i then 1 else 0)) := by
      intro x
      have split : ∀ z : ℤ, (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := Int.toNat_sub_toNat_neg
      have s1 := split (small l.A + small l.B)
      have s2 := split (small l.B)
      simp only [Item.fn, Item.val, vals, Item.pos, Item.neg, ← hl, Tm.val, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, δ3_eq, δ9_eq, pr_inj, m3_pr, one9]
      generalize small l.A + small l.B = a at s1 ⊢
      generalize small l.B = b at s2 ⊢
      conv_rhs => rw [← s1, ← s2]
      by_cases h1 : x 0 1 = i <;> by_cases h5 : x 0 2 = i <;> by_cases h6 : x 1 2 = l.color <;>
        simp [h1, h5, h6, h2] <;> ring
    unfold over at base ⊢
    rw [sum_congr rfl fun q _ => eq _, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) base

end

/-! ### The colorings of four points -/

def edgeNo : Fin 4 → Fin 4 → ℕ :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- The coloring with the number `m`. -/
def pat (m : ℕ) : Pattern 3 := fun a b => ⟨col6 m (edgeNo a b), Nat.mod_lt _ (by norm_num)⟩

/-- The numbers of the edges under an order. -/
def tup (σ : Equiv.Perm (Fin 4)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (edgeNo (σ 0) (σ 1), edgeNo (σ 0) (σ 2), edgeNo (σ 1) (σ 2), edgeNo (σ 0) (σ 3),
    edgeNo (σ 1) (σ 3))

lemma map_tup : (univ : Finset (Equiv.Perm (Fin 4))).val.map tup = (orders : Multiset _) := by
  decide +kernel

lemma sum_orders (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℤ) :
    ∑ σ : Equiv.Perm (Fin 4), f (tup σ) = (orders.map f).sum := by
  have : ∑ σ : Equiv.Perm (Fin 4), f (tup σ) =
      (((univ : Finset (Equiv.Perm (Fin 4))).val.map tup).map f).sum := by
    rw [Multiset.map_map]
    rfl
  rw [this, map_tup, Multiset.map_coe, Multiset.sum_coe]

/-- The number of a coloring. -/
def code (x : Pattern 3) : ℕ :=
  (x 0 1).val + 3 * (x 0 2).val + 9 * (x 0 3).val + 27 * (x 1 2).val + 81 * (x 1 3).val +
    243 * (x 2 3).val

/-- The number of the coloring `m` under an order. -/
def codeT (m : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  col6 m t.1 + 3 * col6 m t.2.1 + 9 * col6 m t.2.2.2.1 + 27 * col6 m t.2.2.1 +
    81 * col6 m t.2.2.2.2 +
    243 * col6 m (15 - (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2))

/-- For each coloring `m`, an order that gives one of `reps`: digits of five bits. -/
def coverTable : ℕ :=
  0x84155baab543e294c56baa1ef4a5e94a493b4a56a52a48c575baeb543e294c56ba927394a7294893b4a56a52a47c532b2e951360284155bb1904be2b5ddce7a5ef4a5e31c0b3b52971b60384175bb9d14be294c4a59967394a652d8b3b4a562ba257c574b89ad136026c18c6b1905b20c631ce7a5cf18da31c074b8dad1b6036c18c6b1904ba2318ca59965318da31c0b2b0d8d1b2036400081d5752aa6444c98a975421e84bd29484960cacaa542189d5752aa843d097ad6b2126494e529109324a74a50848a1365aea01400082955032064454baa1cf421e94a40380496552a01400082955439e843d29490b321272948859909394a442c4848ad75109a2134428098d131aa5c18c639ce4a5e21b44368877109a2134428318c631894bc63194a52966318c63194b318da31b4638000039ce7528c6318c63a946420c841929084210d8eaa842139ce7528c6418c83a9612102498652084810cceaa0421318c7528000000039d40040c631cea321e6420c848000084273d4000000039d4633cc6418c9090812102490424084810c8210842139d401080010000009a0034e73818c321c6420021000200000108001000000980030c640063090a12100218003084801080010000

def repsMask : ℕ := reps.foldl (fun s r => s ||| 2 ^ r) 0

def covered : Bool :=
  force repsMask fun mask => (List.range 729).all fun m =>
    match orders[(coverTable >>> (5 * m)) % 32]? with
    | some t => Nat.beq ((mask >>> codeT m t) % 2) 1
    | none => false

lemma covered_true : covered = true := by decide +kernel

lemma mask_mem : ∀ (l : List ℕ) (a c : ℕ),
    (l.foldl (fun s r => s ||| 2 ^ r) a).testBit c = true → a.testBit c = true ∨ c ∈ l
  | [], a, c, h => Or.inl h
  | r :: l, a, c, h => by
    rcases mask_mem l (a ||| 2 ^ r) c h with h | h
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

lemma reps_cover (m : ℕ) (h : m < 729) : ∃ σ : Equiv.Perm (Fin 4), codeT m (tup σ) ∈ reps := by
  have c := covered_true
  unfold covered at c
  rw [force_eq] at c
  have := List.all_eq_true.1 c m (List.mem_range.2 h)
  cases e : orders[(coverTable >>> (5 * m)) % 32]? with
  | none => simp [e] at this
  | some t =>
    simp only [e] at this
    have ht : t ∈ (univ : Finset (Equiv.Perm (Fin 4))).val.map tup := by
      rw [map_tup]
      exact List.mem_of_getElem? e
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 ht
    have bit : repsMask.testBit (codeT m (tup σ)) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow]
      exact Nat.eq_of_beq_eq_true this
    unfold repsMask at bit
    rcases mask_mem _ _ _ bit with h0 | hm
    · simp at h0
    · exact ⟨σ, hm⟩

lemma codeT_tup {x : Pattern 3} {m : ℕ} (σ : Equiv.Perm (Fin 4))
    (h : ∀ a b : Fin 4, a ≠ b → pat m a b = x a b) :
    codeT m (tup σ) = code fun a b => x (σ a) (σ b) := by
  have e : ∀ a b : Fin 4, a ≠ b → col6 m (edgeNo (σ a) (σ b)) = (x (σ a) (σ b)).val :=
    fun a b ab => congrArg Fin.val (h _ _ fun c => ab (σ.injective c))
  have sum : ∀ σ : Equiv.Perm (Fin 4),
      edgeNo (σ 0) (σ 1) + edgeNo (σ 0) (σ 2) + edgeNo (σ 1) (σ 2) + edgeNo (σ 0) (σ 3) +
        edgeNo (σ 1) (σ 3) + edgeNo (σ 2) (σ 3) = 15 := by
    decide +kernel
  have last : 15 - (edgeNo (σ 0) (σ 1) + edgeNo (σ 0) (σ 2) + edgeNo (σ 1) (σ 2) +
      edgeNo (σ 0) (σ 3) + edgeNo (σ 1) (σ 3)) = edgeNo (σ 2) (σ 3) := by
    have := sum σ
    omega
  unfold codeT code tup
  simp only
  rw [last, e 0 1 (by decide), e 0 2 (by decide), e 0 3 (by decide), e 1 2 (by decide),
    e 1 3 (by decide), e 2 3 (by decide)]

/-- The points of the edge number `e`. -/
def ends : ℕ → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

lemma edge_spec : ∀ a b : Fin 4, a ≠ b →
    edgeNo a b < 6 ∧ (ends (edgeNo a b) = (a, b) ∨ ends (edgeNo a b) = (b, a)) := by
  decide +kernel

lemma pat_code {x : Pattern 3} (sym : ∀ a b, x a b = x b a) {a b : Fin 4} (ab : a ≠ b) :
    pat (code x) a b = x a b := by
  have h0 := (x 0 1).isLt
  have h1 := (x 0 2).isLt
  have h2 := (x 0 3).isLt
  have h3 := (x 1 2).isLt
  have h4 := (x 1 3).isLt
  have h5 := (x 2 3).isLt
  have key : ∀ e, e < 6 → col6 (code x) e = (x (ends e).1 (ends e).2).val := by
    intro e he
    have e0 : col6 (code x) 0 = (x 0 1).val := by unfold col6 code; omega
    have e1 : col6 (code x) 1 = (x 0 2).val := by unfold col6 code; omega
    have e2 : col6 (code x) 2 = (x 0 3).val := by unfold col6 code; omega
    have e3 : col6 (code x) 3 = (x 1 2).val := by unfold col6 code; omega
    have e4 : col6 (code x) 4 = (x 1 3).val := by unfold col6 code; omega
    have e5 : col6 (code x) 5 = (x 2 3).val := by unfold col6 code; omega
    interval_cases e
    exacts [e0, e1, e2, e3, e4, e5]
  obtain ⟨lt, h⟩ := edge_spec a b ab
  apply Fin.ext
  show col6 (code x) (edgeNo a b) = (x a b).val
  rw [key _ lt]
  rcases h with h | h <;> rw [h]
  exact congrArg Fin.val (sym _ _)

lemma code_lt (x : Pattern 3) : code x < 729 := by
  have h0 := (x 0 1).isLt
  have h1 := (x 0 2).isLt
  have h2 := (x 0 3).isLt
  have h3 := (x 1 2).isLt
  have h4 := (x 1 3).isLt
  have h5 := (x 2 3).isLt
  unfold code
  omega

/-- A forbidden coloring has a clique. -/
lemma not_allowed {k : Fin 3 → ℕ} {m : ℕ} (h : forbidden k m = true) : ¬ Allowed k (pat m) := by
  intro al
  have clique : ∀ (c : Fin 3) (T : Finset (Fin 4)), k c ≤ #T →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → pat m a b = c) → False := by
    intro c T hT mono
    obtain ⟨U, hU, hc⟩ := exists_subset_card_eq hT
    exact al c U hc fun a ha b hb ab => mono a (hU ha) b (hU hb) ab
  have has : ∀ c : Fin 3, (decide (k c ≤ 1) ||
      (k c == 2 && ((col6 m 0 == c.val) || (col6 m 1 == c.val) || (col6 m 2 == c.val) ||
        (col6 m 3 == c.val) || (col6 m 4 == c.val) || (col6 m 5 == c.val))) ||
      (k c == 3 && (((col6 m 0 == c.val) && (col6 m 1 == c.val) && (col6 m 3 == c.val)) ||
        ((col6 m 0 == c.val) && (col6 m 2 == c.val) && (col6 m 4 == c.val)) ||
        ((col6 m 1 == c.val) && (col6 m 2 == c.val) && (col6 m 5 == c.val)) ||
        ((col6 m 3 == c.val) && (col6 m 4 == c.val) && (col6 m 5 == c.val)))) ||
      (k c == 4 && (((col6 m 0 == c.val) && (col6 m 1 == c.val) && (col6 m 2 == c.val)) &&
        ((col6 m 3 == c.val) && (col6 m 4 == c.val) && (col6 m 5 == c.val))))) = true → False := by
    intro c hc
    have P : ∀ a b : Fin 4, col6 m (edgeNo a b) = c.val → pat m a b = c := fun a b h => Fin.ext h
    have pair : ∀ a b : Fin 4, a ≠ b → col6 m (edgeNo a b) = c.val → col6 m (edgeNo b a) = c.val →
        k c = 2 → False := by
      intro a b ab h1 h2 hk
      refine clique c {a, b} (by rw [card_pair ab, hk]) fun x hx y hy xy => ?_
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [absurd rfl xy, P _ _ h1, P _ _ h2, absurd rfl xy]
    have tri : ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d → pat m a b = c → pat m a d = c →
        pat m b d = c → pat m b a = c → pat m d a = c → pat m d b = c → k c = 3 → False := by
      intro a b d ab ad bd h1 h2 h3 h4 h5 h6 hk
      refine clique c {a, b, d} ?_ fun x hx y hy xy => ?_
      · rw [card_insert_of_notMem (by simp [ab, ad]), card_pair bd, hk]
      · simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl xy | assumption
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ((h | ⟨hk, h⟩) | ⟨hk, h⟩) | ⟨hk, ⟨⟨h0, h1⟩, h2⟩, ⟨h3, h4⟩, h5⟩
    · have : k c ≤ #({0} : Finset (Fin 4)) := by simpa using h
      exact clique c {0} this fun x hx y hy xy =>
        absurd ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) xy
    · rcases h with ((((h | h) | h) | h) | h) | h
      exacts [pair 0 1 (by decide) h h hk, pair 0 2 (by decide) h h hk, pair 0 3 (by decide) h h hk,
        pair 1 2 (by decide) h h hk, pair 1 3 (by decide) h h hk, pair 2 3 (by decide) h h hk]
    · rcases h with ((⟨⟨x, y⟩, z⟩ | ⟨⟨x, y⟩, z⟩) | ⟨⟨x, y⟩, z⟩) | ⟨⟨x, y⟩, z⟩
      · exact tri 0 1 2 (by decide) (by decide) (by decide) (P 0 1 x) (P 0 2 y) (P 1 2 z)
          (P 1 0 x) (P 2 0 y) (P 2 1 z) hk
      · exact tri 0 1 3 (by decide) (by decide) (by decide) (P 0 1 x) (P 0 3 y) (P 1 3 z)
          (P 1 0 x) (P 3 0 y) (P 3 1 z) hk
      · exact tri 0 2 3 (by decide) (by decide) (by decide) (P 0 2 x) (P 0 3 y) (P 2 3 z)
          (P 2 0 x) (P 3 0 y) (P 3 2 z) hk
      · exact tri 1 2 3 (by decide) (by decide) (by decide) (P 1 2 x) (P 1 3 y) (P 2 3 z)
          (P 2 1 x) (P 3 1 y) (P 3 2 z) hk
    · refine clique c univ (by simp [hk]) fun a _ b _ ab => P a b ?_
      have all : ∀ e, e < 6 → col6 m e = c.val := by
        intro e he
        interval_cases e
        exacts [h0, h1, h2, h3, h4, h5]
      exact all _ (edge_spec a b ab).1
  unfold forbidden at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · exact has 0 h
    · exact has 1 h
  · exact has 2 h

/-! ### Soundness -/

lemma sum_vals_items (f : Item → List Tm) (c : Fin 3) (p q : Fin 9) :
    ∀ l : List Item, vals (l.flatMap f) c p q = (l.map fun it => vals (f it) c p q).sum
  | [] => by simp [vals]
  | it :: l => by
    have ih := sum_vals_items f c p q l
    simp only [vals] at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

lemma cast_sub_sum (l : List Item) (a b : Item → ℕ) :
    (((l.map a).sum : ℕ) : ℤ) - ((l.map b).sum : ℕ) =
      (l.map fun it => (a it : ℤ) - b it).sum := by
  induction l with
  | nil => simp
  | cons it l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    push_cast
    ring

lemma over_listSum {V : Type} [DecidableEq V] {col : V → V → Fin 3} {S : Finset V}
    (l : List Item) (g : Item → Pattern 3 → ℤ) (h : ∀ it ∈ l, over col S (g it) ≤ 0) :
    over col S (fun x => (l.map fun it => g it x).sum) ≤ 0 := by
  induction l with
  | nil => simp [over]
  | cons it l ih =>
    have h1 := h it List.mem_cons_self
    have h2 := ih fun it' h' => h it' (List.mem_cons_of_mem _ h')
    have e : over col S (fun x => ((it :: l).map fun it => g it x).sum) =
        over col S (g it) + over col S (fun x => (l.map fun it => g it x).sum) := by
      unfold over
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by simp only [List.map_cons, List.sum_cons]
    rw [e]
    exact add_nonpos h1 h2

/-- The certificates are sound. -/
theorem check_good {k : Fin 3 → ℕ} {n : ℕ} {D : Fin 3 → ℕ} {E : Fin 3 → Fin 3 → ℕ}
    {ch : Fin 3 → List Ln} {l : List Item} (hk : ∀ i, 2 ≤ k i) (hD : ∀ i, Bound (dec1 k i) (D i + 1))
    (hE : ∀ i j, Bound (dec1 (dec1 k i) j) (E i j + 1))
    (hL : ∀ i, ∀ x ∈ ch i, Line (dec1 k i) x.color x.A x.B den) (h : check k n D E ch l = true) :
    Bound k n := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h4, ok⟩, top⟩, posit⟩ := h
  rw [sumFast_eq _ _ (fastPos_eq n D E ch), sumFast_eq _ _ (fastNeg_eq n D E ch)] at posit
  set P := l.flatMap (Item.pos n D E ch) with hP
  set N := l.flatMap (Item.neg n D E ch) with hN
  set g : Pattern 3 → ℤ := fun x => (l.map fun it => it.fn n D E ch x).sum with hg
  refine bound_of_quadruples h4 g (fun x xsym al => ?_) fun V _ col sym S card free => ?_
  swap
  · exact over_listSum l _ fun it hit =>
      card ▸ item_le sym free hk hD hE hL (card ▸ h4) it (ok it hit)
  rw [sumTop_append] at top
  -- the coloring under some order is one of `reps`
  obtain ⟨τ, hτ⟩ := reps_cover (code x) (code_lt x)
  set y : Pattern 3 := fun a b => x (τ a) (τ b) with hy
  have ysym : ∀ a b, y a b = y b a := fun a b => xsym _ _
  have ycode : codeT (code x) (tup τ) = code y := codeT_tup τ fun a b ab => pat_code xsym ab
  set m := code y with hm
  rw [ycode] at hτ
  have yal : Allowed k (pat m) := by
    intro c T hT mono
    refine al c (T.map τ.toEmbedding) (by rwa [card_map]) fun a ha b hb ab => ?_
    obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
    have ab' : a' ≠ b' := fun e => ab (by rw [e])
    have := mono a' ha' b' hb' ab'
    rwa [pat_code ysym ab'] at this
  have nf : forbidden k m = false := by
    cases hf : forbidden k m
    · rfl
    · exact absurd yal (not_allowed hf)
  have lt : orbit (sumEnc N) (revm m) < orbit (sumEnc P) (revm m) := by
    unfold positive at posit
    simp only [force_eq] at posit
    have := List.all_eq_true.1 posit m hτ
    rw [nf, Bool.false_or] at this
    simpa only [Nat.blt_eq] using this
  -- the sum over the orders
  set fs := orders.map (featT m) with hfs
  have fs_lt : ∀ f ∈ fs, f < 243 := by
    intro f hf
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hf
    have c : ∀ e, col6 m e < 3 := fun e => Nat.mod_lt _ (by norm_num)
    have := c t.1
    have := c t.2.1
    have := c t.2.2.1
    have := c t.2.2.2.1
    have := c t.2.2.2.2
    unfold featT
    omega
  have fs_len : fs.length ≤ 24 := by
    rw [hfs, List.length_map]
    decide
  have R : revm m = (fs.map fun f => base ^ (242 - f)).sum := by
    rw [hfs, List.map_map]
    unfold revm
    induction orders with
    | nil => rfl
    | cons t l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, ih, pw_eq]
      rfl
  have read : ∀ M : List Tm, sumTop M < 2 ^ 120 →
      orbit (sumEnc M) (revm m) = (fs.map (flat (vals M))).sum := by
    intro M hM
    have bound : ∀ i < 243, flat (vals M) i ≤ sumTop M := fun i _ => vals_le_top M _ _ _
    have small : 25 * sumTop M < base - 1 := by
      have : base = 256 * 2 ^ 120 := by norm_num [base]
      omega
    have div : ∀ x, x >>> (128 * 242) = x / base ^ 242 := by
      intro x
      rw [Nat.shiftRight_eq_div_pow, pow_mul, base]
    rw [orbit, dig, div, sumEnc_eq, E5_eq, R]
    exact dot bound small fs fs_lt fs_len
  have value : ∀ σ : Equiv.Perm (Fin 4),
      g (fun a b => y (σ a) (σ b)) =
        (flat (vals P) (featT m (tup σ)) : ℤ) - flat (vals N) (featT m (tup σ)) := by
    intro σ
    have colr : ∀ a b : Fin 4, a ≠ b → col6 m (edgeNo (σ a) (σ b)) = (y (σ a) (σ b)).val := by
      intro a b ab
      exact congrArg Fin.val (pat_code ysym (fun e => ab (σ.injective e)))
    have f : featT m (tup σ) = (y (σ 0) (σ 1)).val +
        3 * (pr (y (σ 0) (σ 2)) (y (σ 1) (σ 2))).val +
        27 * (pr (y (σ 0) (σ 3)) (y (σ 1) (σ 3))).val := by
      unfold featT tup pr
      rw [colr 0 1 (by decide), colr 0 2 (by decide), colr 1 2 (by decide), colr 0 3 (by decide),
        colr 1 3 (by decide)]
      simp only
      omega
    rw [f, flat_eq, flat_eq, hP, hN, sum_vals_items, sum_vals_items, cast_sub_sum]
    rfl
  have total : ∑ σ : Equiv.Perm (Fin 4), g (fun a b => x (σ a) (σ b)) =
      ∑ σ : Equiv.Perm (Fin 4), g (fun a b => y (σ a) (σ b)) := by
    exact (Fintype.sum_equiv (Equiv.mulLeft τ)
      (fun σ => g fun a b => y (σ a) (σ b)) (fun σ => g fun a b => x (σ a) (σ b))
      fun σ => rfl).symm
  rw [total, sum_congr rfl fun σ _ => value σ, sum_sub_distrib,
    sum_orders (fun t => (flat (vals P) (featT m t) : ℤ)),
    sum_orders (fun t => (flat (vals N) (featT m t) : ℤ))]
  have cast : ∀ G : ℕ → ℕ, (orders.map fun t => (G (featT m t) : ℤ)).sum = ((fs.map G).sum : ℤ) := by
    intro G
    rw [hfs, List.map_map]
    induction orders with
    | nil => rfl
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.cast_add]
      rfl
  rw [cast (flat (vals P)), cast (flat (vals N)), ← read P (by omega), ← read N (by omega)]
  omega

end

end LeapsInBounds.Proofs.RamseyCounting
