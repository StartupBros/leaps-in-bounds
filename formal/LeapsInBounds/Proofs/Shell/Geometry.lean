import LeapsInBounds.Proofs.CoilEdgeLP
import Mathlib.Tactic

/-!
Two inequalities on the four corners of a face of a Boolean cube.
The path and cycle definitions and flip operations are from the registry.
-/

open Finset
open LeapsInBounds.Proofs.HypercubeShell
local notation "fl" => LeapsInBounds.Proofs.HypercubeShell.flip
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace LeapsInBounds.Proofs.CubeFace

variable {n : ℕ} (G : CubeSubgraph n) {x : Fin n → Bool} {i j l : Fin n}

abbrev dirs (x : Fin n → Bool) :=
  univ.filter fun i : Fin n => fl x i ∈ G.Y

def mark (x : Fin n → Bool) (i : Fin n) : ℕ := if fl x i ∈ G.S then 1 else 0

lemma degree (x : Fin n → Bool) : ∑ i, mark G x i = G.sDeg x :=
  (Finset.card_filter _ _).symm

lemma outside {u : Fin n → Bool} {k : Fin n} (h : fl u k ∈ G.Y) :
    mark G u k = 0 := ite_eq_right (G.mem_Y.mp h)

lemma mark_bound (x : Fin n → Bool) (i : Fin n) : mark G x i ≤ 1 := by
  unfold mark
  split <;> omega

lemma escape {u : Fin n → Bool} {k : Fin n} (h : mark G u k ≠ 0) :
    fl u k ∈ G.S := by
  by_contra hn
  exact h (outside G (G.mem_Y.mpr hn))

lemma unit_sum (i : Fin n) : ∑ k : Fin n, (if k = i then 1 else 0 : ℕ) = 1 := by
  simp

lemma unit_scale (i : Fin n) (w : ℕ) :
    ∑ k : Fin n, (if k = i then w else 0 : ℕ) = w := by simp

/-- An all-outside face can have at most three occupied neighbors in any
one parallel face. The two internal directions contribute zero. -/
lemma face (h4 : 4 < G.S.card) (hx : x ∈ G.Y) (hi : fl x i ∈ G.Y)
    (hj : fl x j ∈ G.Y) (hij : i ≠ j) (hw : fl (fl x i) j ∈ G.Y) :
    G.sDeg x + G.sDeg (fl x i) + G.sDeg (fl x j) + G.sDeg (fl (fl x i) j)
      ≤ 3 * (n - 2) := by
  have hwi : fl (fl (fl x i) j) i ∈ G.Y := by rw [flip_comm (fl x i), flip_self]; exact hj
  have hwj : fl (fl (fl x i) j) j ∈ G.Y := by rw [flip_self]; exact hi
  have pt (k : Fin n) :
      mark G x k + mark G (fl x i) k + mark G (fl x j) k + mark G (fl (fl x i) j) k +
        (if k = i then 3 else 0) + (if k = j then 3 else 0) ≤ 3 := by
    by_cases ki : k = i
    · subst k
      have e : fl (fl x j) i ∈ G.Y := by rwa [flip_comm]
      have f : fl (fl x i) i ∈ G.Y := by rwa [flip_self]
      simp [hij, outside G hi, outside G hwi, outside G e, outside G f]
    by_cases kj : k = j
    · subst k
      have f : fl (fl x j) j ∈ G.Y := by rwa [flip_self]
      simp [hij.symm, outside G hj, outside G hwj, outside G hw, outside G f]
    simp only [ki, kj, ↓reduceIte]
    have a := mark_bound G x k
    have b := mark_bound G (fl x i) k
    have c := mark_bound G (fl x j) k
    have d := mark_bound G (fl (fl x i) j) k
    by_contra hn
    have u := escape G (u := x) (k := k) (by omega)
    have v := escape G (u := fl x i) (k := k) (by omega)
    have w := escape G (u := fl x j) (k := k) (by omega)
    have z := escape G (u := fl (fl x i) j) (k := k) (by omega)
    rw [flip_comm x i k] at v
    rw [flip_comm x j k] at w
    rw [flip_comm (fl x i) j k, flip_comm x i k] at z
    exact G.no_four_cycle h4 hij u v w z
  have f := sum_le_sum (s := univ) (fun k _ => pt k)
  simp only [sum_add_distrib,degree,unit_scale,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at f
  omega

lemma triple_conflict {v : Fin n → Bool} (hv : v ∈ G.S)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : fl v i ∈ G.S) (hj : fl v j ∈ G.S) (hl : fl v l ∈ G.S) : False := by
  have sub : ({i,j,l} : Finset (Fin n)) ⊆ univ.filter (fun k => fl v k ∈ G.S) := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> simp [hi,hj,hl]
  have b := card_le_card sub
  rw [card_insert_of_notMem (by simp [hij,hil]),card_pair hjl] at b
  change 2 + 1 ≤ G.sDeg v at b
  have d := G.sDeg_of_mem_S hv
  change G.sDeg v = _ at d
  split at d <;> omega

/-- If three corners are outside and the fourth c is occupied, the two
neighbors y,z of c on the face have at most 2n-4 occupied neighbors
in total, with one additional unit possible at an endpoint. A third
direction missing on both sides reduces the allowance by one. -/
lemma corner (hx : x ∈ G.Y) (hi : fl x i ∈ G.Y) (hj : fl x j ∈ G.Y)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (hc : fl (fl x i) j ∈ G.S)
    (b : ℕ) (hb : b ≤ 1) (hm : b = 1 →
      fl (fl x i) l ∈ G.Y ∧ fl (fl x j) l ∈ G.Y) :
    G.sDeg (fl x i) + G.sDeg (fl x j) + b + 2 +
      (if fl (fl x i) j ∈ G.E0 then 1 else 2) ≤ 2*n := by
  have hwi : fl (fl (fl x i) j) i ∈ G.Y := by rw [flip_comm (fl x i), flip_self]; exact hj
  have hwj : fl (fl (fl x i) j) j ∈ G.Y := by rw [flip_self]; exact hi
  have pt (k : Fin n) :
      mark G (fl x i) k + mark G (fl x j) k + mark G (fl (fl x i) j) k +
        (if k = i then 1 else 0) + (if k = j then 1 else 0) +
        (if k = l then b else 0) ≤ 2 := by
    have a := mark_bound G (fl x i) k
    have d := mark_bound G (fl x j) k
    have c := mark_bound G (fl (fl x i) j) k
    by_cases ki : k = i
    · subst k
      have f : fl (fl x i) i ∈ G.Y := by rwa [flip_self]
      simp only [hij,hil,↓reduceIte,outside G f,outside G hwi]
      omega
    by_cases kj : k = j
    · subst k
      have f : fl (fl x j) j ∈ G.Y := by rwa [flip_self]
      simp only [hij.symm,hjl,↓reduceIte,outside G f,outside G hwj]
      omega
    simp only [ki,kj,↓reduceIte]
    by_cases l1 : k = l ∧ b = 1
    · obtain ⟨rfl,rfl⟩ := l1
      rw [outside G (hm rfl).1, outside G (hm rfl).2, ite_eq_left rfl]
      omega
    have small : (if k = l then b else 0) = 0 := by split <;> omega
    rw [small]
    by_contra hn
    have u := escape G (u := fl x i) (k := k) (by omega)
    have v := escape G (u := fl x j) (k := k) (by omega)
    have w := escape G (u := fl (fl x i) j) (k := k) (by omega)
    refine triple_conflict G w hij (Ne.symm ki) (Ne.symm kj) ?_ ?_ ?_
    · rw [flip_comm _ k i, flip_comm (fl x i) j i, flip_self]; exact v
    · rw [flip_comm _ k j,flip_self];exact u
    · rwa [flip_self]
  have f := sum_le_sum (s := univ) (fun k _ => pt k)
  simp only [sum_add_distrib,degree,unit_scale,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at f
  have dc := G.sDeg_of_mem_S hc
  change G.sDeg (fl (fl x i) j) = _ at dc
  omega

end LeapsInBounds.Proofs.CubeFace
