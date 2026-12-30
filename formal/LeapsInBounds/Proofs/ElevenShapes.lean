module
public import LeapsInBounds.Proofs.ElevenMinor
import Mathlib.Tactic.IntervalCases

/-!
# Small connected Gram matrices in a growth order
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

structure Sig where
  n : ℕ
  d : ℤ
  e : ℤ
  loose : ℕ
  fixed : ℕ
deriving DecidableEq, Repr

abbrev Code (n : ℕ) := Fin n → Fin n → ℤ

def rows : (n : ℕ) → List (Fin n → ℤ)
  | 0 => [Fin.elim0]
  | k+1 => (rows k).flatMap fun v => [Fin.cons (-1) v, Fin.cons 3 v]

def indices (n : ℕ) := List.finRange n

def links (n : ℕ) := (rows n).filter fun v =>
  n == 0 || (indices n).any (fun i => v i == 3)

def grow {n : ℕ} (g : Code n) (v : Fin n → ℤ) : Code (n+1) :=
  Fin.cons (Fin.cons 11 v) (fun i => Fin.cons (v i) (g i))

def shapes : (n : ℕ) → List (Code n)
  | 0 => [Fin.elim0]
  | n+1 => (shapes n).flatMap fun g => (links n).map (grow g)

/-- Stop the Laplace expansion at dimension three to keep the finite
kernel checks small. The theorem zdet_eq relates this evaluator to det. -/
def zdet : (n : ℕ) → Code n → ℤ
  | 0, _ => 1
  | 1, g => g 0 0
  | 2, g => g 0 0 * g 1 1 - g 0 1 * g 1 0
  | 3, g =>
      g 0 0 * g 1 1 * g 2 2 - g 0 0 * g 1 2 * g 2 1
      - g 0 1 * g 1 0 * g 2 2 + g 0 1 * g 1 2 * g 2 0
      + g 0 2 * g 1 0 * g 2 1 - g 0 2 * g 1 1 * g 2 0
  | n+4, g => ((indices (n+4)).map fun j =>
      (-1:ℤ) ^ j.val * g 0 j *
        zdet (n+3) (fun i k => g i.succ (j.succAbove k))).sum

def full {n : ℕ} (g : Code n) : Bool :=
  (indices n).all fun i => (indices n).all fun j => i == j || g i j == 3

def stats {n : ℕ} (g : Code n) : Sig :=
  ⟨n,zdet n (fun i j => g i j + 1),zdet n g,if n = 1 then 1 else 0,
    if 2 ≤ n ∧ full g = true then n else 0⟩

def pieces : ℕ → List Sig
  | 1 => [⟨1,12,11,1,0⟩]
  | 2 => [⟨2,128,112,0,2⟩]
  | 3 => [⟨3,1344,1104,0,0⟩,
      ⟨3,1280,1088,0,3⟩]
  | 4 => [⟨4,13824,10368,0,0⟩,
      ⟨4,14080,10880,0,0⟩,
      ⟨4,13312,10496,0,0⟩,
      ⟨4,11520,9216,0,0⟩,
      ⟨4,12288,9984,0,0⟩,
      ⟨4,12288,10240,0,4⟩]
  | 5 => [⟨5,138240,89856,0,0⟩,
      ⟨5,144384,102144,0,0⟩,
      ⟨5,147456,106496,0,0⟩,
      ⟨5,135168,95232,0,0⟩,
      ⟨5,138240,101120,0,0⟩,
      ⟨5,139264,103424,0,0⟩,
      ⟨5,116736,86016,0,0⟩,
      ⟨5,128000,96000,0,0⟩,
      ⟨5,125952,92928,0,0⟩,
      ⟨5,126976,96256,0,0⟩,
      ⟨5,131072,98304,0,0⟩,
      ⟨5,113664,86784,0,0⟩,
      ⟨5,82944,62208,0,0⟩,
      ⟨5,126976,97280,0,0⟩,
      ⟨5,110592,82944,0,0⟩,
      ⟨5,117760,90880,0,0⟩,
      ⟨5,98304,76800,0,0⟩,
      ⟨5,114688,90112,0,0⟩,
      ⟨5,101376,80640,0,0⟩,
      ⟨5,110592,89088,0,0⟩,
      ⟨5,114688,94208,0,5⟩]
  | _ => []

theorem rows_ok {n : ℕ} (v : Fin n → ℤ) (h : ∀ i, v i = -1 ∨ v i = 3) :
    v ∈ rows n := by
  induction n with
  | zero =>
    simp only [rows,List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [rows,List.mem_flatMap]
    refine ⟨Fin.tail v,ih (Fin.tail v) (fun i => h i.succ),?_⟩
    rcases h 0 with e|e
    · exact List.mem_cons.mpr (.inl (by rw [← e]; exact (Fin.cons_self_tail v).symm))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr
        (by rw [← e]; exact (Fin.cons_self_tail v).symm)))

theorem zdet_eq (n : ℕ) (g : Code n) : zdet n g = (Matrix.of g).det := by
  induction n with
  | zero => simp [zdet]
  | succ n ih =>
    match n with
    | 0 => simp [zdet]
    | 1 => simp [zdet,det_fin_two]
    | 2 => simp [zdet,det_fin_three]
    | n+3 =>
      rw [zdet,det_succ_row_zero]
      simp only [indices,ih]
      rw [← List.sum_toFinset _ (List.nodup_finRange _)]
      simp [Matrix.submatrix]

def agrees {n : ℕ} (g : Code n) := decide (stats g ∈ pieces n)

/- Check the 315 orders of growth in batches so that kernel replay can
release the intermediate reductions between batches. -/
private def batch (i : ℕ) := (((shapes 5).drop (i*45)).take 45).all agrees
private def rest (i : ℕ) := ((shapes 5).drop (i*45)).all agrees

private theorem glue (i : ℕ) (a : batch i = true) (b : rest (i+1) = true) :
    rest i = true := by
  unfold rest at b ⊢
  rw [Nat.add_mul,one_mul,← List.drop_drop] at b
  conv_lhs => arg 1; rw [← List.take_append_drop 45 ((shapes 5).drop (i*45))]
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

private theorem b0 : batch 0 = true := by decide +kernel
private theorem b1 : batch 1 = true := by decide +kernel
private theorem b2 : batch 2 = true := by decide +kernel
private theorem b3 : batch 3 = true := by decide +kernel
private theorem b4 : batch 4 = true := by decide +kernel
private theorem b5 : batch 5 = true := by decide +kernel
private theorem b6 : batch 6 = true := by decide +kernel

private theorem five : (shapes 5).all agrees = true := by
  change rest 0 = true
  exact glue 0 b0 (glue 1 b1 (glue 2 b2 (glue 3 b3 (glue 4 b4 (glue 5 b5
    (glue 6 b6 (by decide +kernel)))))))

theorem verified {n : ℕ} (lo : 0 < n) (hi : n ≤ 5) {g : Code n} (m : g ∈ shapes n) :
    stats g ∈ pieces n := by
  have ok : (shapes n).all agrees = true := by
    by_cases q : n = 5
    · subst n; exact five
    have lim : n ≤ 4 := by omega
    interval_cases n <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok g m)

end LeapsInBounds.Proofs.Eleven
