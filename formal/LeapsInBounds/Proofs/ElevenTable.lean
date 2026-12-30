module
public import LeapsInBounds.Proofs.ElevenGraph

/-!
# Finite checks on lists of small components
-/
@[expose] public section
noncomputable section
namespace LeapsInBounds.Proofs.Eleven
open Matrix Finset
open LeapsInBounds.Proofs.SmallBorder LeapsInBounds.Proofs.Third
set_option maxHeartbeats 2500000

def init : Sig := ⟨0,1,1,0,0⟩

def join (s t : Sig) : Sig :=
  ⟨s.n+t.n,s.d*t.d,s.e*t.d+s.d*t.e-s.d*t.d,s.loose+t.loose,s.fixed+t.fixed⟩

/-- Use the larger of the rounded-up path and clique ratios. All allowed
attachments to a connected triple are checked against it below. -/
def rate (s : Sig) : ℤ :=
  let r (a b c d : ℤ) :=
    let x := s.e*a + s.d*(b-a)
    let y := s.e*c + s.d*(d-c)
    (1000*y+x-1)/x
  max (r 1344 1104 14080 10880) (r 1280 1088 12288 10240)

def major (s : Sig) : Bool :=
  decide (0 ≤ rate s) &&
  pairings.all (fun x =>
    decide (1000 * (join s x.2).e ≤ rate s * (join s x.1).e)) &&
  (pieces 5).all (fun x =>
    decide ((join s x).e * rate s ^ (6-s.n) < 108046319616 * 1000^(6-s.n)))

def finalTest (s : Sig) : Bool :=
  decide (s.e < 108046319616) || decide (3 ≤ s.loose ∧ 3 ≤ s.fixed) ||
  (List.range 18).all (fun j => decide (s.e ≠ ((321+(j:ℤ))*1024)^2))

def visit (s : Sig) : Bool :=
  if s.n = 11 then finalTest s else if s.n ≤ 5 then major s else true

def walk : ℕ → ℕ → Sig → Bool
  | 0, _, s => visit s
  | k+1, lo, s => visit s &&
    ([1,2,3,4,5] : List ℕ).all fun n =>
      if lo ≤ n ∧ s.n+n ≤ 11 then (pieces n).all fun x => walk k n (join s x)
      else true

theorem start : walk 11 1 init = true := by decide +kernel

theorem inspect {s : Sig} {k lo : ℕ} (h : walk k lo s = true) : visit s = true := by
  cases k with
  | zero => exact h
  | succ k => exact (Bool.and_eq_true_iff.mp h).1

theorem advance {s t : Sig} {k lo n : ℕ} (h : walk (k+1) lo s = true)
    (pos : 0 < n) (l : lo ≤ n) (u : n ≤ 5) (size : s.n+n ≤ 11)
    (m : t ∈ pieces n) : walk k n (join s t) = true := by
  rw [walk,Bool.and_eq_true_iff] at h
  have z := List.all_eq_true.mp h.2 n (by simp; omega)
  rw [ite_eq_left ⟨l,size⟩] at z
  exact List.all_eq_true.mp z _ m

end LeapsInBounds.Proofs.Eleven
