module

public import LeapsInBounds.Statements.UnitDistance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Six planar points determine at most nine unit distances

The unit-neighbourhood observation appears as (P2) in §2 of Mike Winkler,
*Harborth's theorem p(5)=18 revisited*, arXiv:2610.40725. We prove it by
cubing the complex displacements from the centre. The intersection bound
for two circles is Mathlib's planar two-centre distance theorem.
-/

namespace LeapsInBounds.Proofs.UnitDistanceSix

open SimpleGraph Finset UnitDistance
open scoped ComplexConjugate

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def displacement (o x : Plane) : ℂ := ⟨x 0 - o 0, x 1 - o 1⟩

private lemma unit_product {o x : Plane} (h : dist x o = 1) :
    displacement o x * conj (displacement o x) = 1 := by
  have he := EuclideanSpace.dist_sq_eq x o
  rw [h] at he
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at he
  apply Complex.ext
  · simp [displacement, Complex.mul_re]
    nlinarith only [he]
  · simp [displacement, Complex.mul_im]
    ring

private lemma chord {o x y : Plane} (hx : dist x o = 1) (hy : dist y o = 1)
    (hxy : dist x y = 1) : displacement o x ^ 3 = -(displacement o y ^ 3) := by
  let z := displacement o x
  let w := displacement o y
  have hz : z * conj z = 1 := unit_product hx
  have hw : w * conj w = 1 := unit_product hy
  have hd : displacement y x = z - w := by
    apply Complex.ext <;> simp [displacement, z, w]
  have hd' := unit_product hxy
  rw [hd, map_sub] at hd'
  have cross : z * conj w + w * conj z = 1 := by linear_combination hz + hw - hd'
  have quad : z ^ 2 - z*w + w ^ 2 = 0 := by
    linear_combination z*w*cross - z^2*hw - w^2*hz
  change z ^ 3 = -(w ^ 3)
  linear_combination (z+w)*quad

private lemma walk_sign {V : Type*} {G : SimpleGraph V} (f : V → ℂ)
    (flip : ∀ {i j}, G.Adj i j → f i = -f j) {i j : V} (w : G.Walk i j) :
    f i = (-1 : ℂ)^w.length * f j := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [flip h, ih, Walk.length_cons, pow_succ]
    ring

/-- A graph drawn with unit edges on at most five points of a unit circle
is a forest. Vertices need not be at distance at least one from each other. -/
public theorem circle_acyclic {V : Type*} [Finite V] (G : SimpleGraph V)
    (o : EuclideanSpace ℝ (Fin 2)) (p : V ↪ EuclideanSpace ℝ (Fin 2))
    (radius : ∀ i, dist (p i) o = 1)
    (edge : ∀ {i j}, G.Adj i j → dist (p i) (p j) = 1) (size : Nat.card V ≤ 5) :
    G.IsAcyclic := by
  intro v w hw
  let f (i : V) := displacement o (p i) ^ 3
  have nz : f v ≠ 0 := by
    apply pow_ne_zero
    intro hz
    have hu := unit_product (radius v)
    simp [hz] at hu
  have flip {i j : V} (h : G.Adj i j) : f i = -f j := chord (radius i) (radius j) (edge h)
  have parity := walk_sign f (fun h => flip h) w
  have hlen : w.length = 4 := by
    have lo := hw.three_le_length
    have hi := hw.length_le_natCard
    rcases (by omega : w.length = 3 ∨ w.length = 4 ∨ w.length = 5) with h | h | h
    · exfalso
      apply nz
      rw [h] at parity
      linear_combination parity / 2
    · exact h
    · exfalso
      apply nz
      rw [h] at parity
      linear_combination parity / 2
  let a := fun i => p (w.getVert i)
  have ne {i j : ℕ} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) : a i ≠ a j := by
    intro h
    apply hij
    exact hw.getVert_injOn' (by change i < w.length; omega)
      (by change j < w.length; omega) (p.injective h)
  have next (i : ℕ) (hi : i < 4) : dist (a i) (a (i+1)) = 1 := edge (w.adj_getVert_succ (by omega))
  have wrap : a 4 = a 0 := by simp [a, ← hlen]
  have h30 := next 3 (by decide)
  rw [show (3:ℕ)+1 = 4 from rfl, wrap] at h30
  have cr := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp)
    (ne (i:=0) (j:=2) (by decide) (by decide) (by decide))
    (ne (i:=1) (j:=3) (by decide) (by decide) (by decide))
    (by rw [_root_.dist_comm]; exact next 0 (by decide) : dist (a 1) (a 0) = 1) h30
    (by rw [_root_.dist_comm]; exact radius _ : dist o (a 0) = 1)
    (next 1 (by decide)) (by rw [_root_.dist_comm]; exact next 2 (by decide) : dist (a 3) (a 2) = 1)
    (by rw [_root_.dist_comm]; exact radius _ : dist o (a 2) = 1)
  rcases cr with h | h
  · have := radius (w.getVert 1)
    change dist (a 1) o = 1 at this
    simp [h] at this
  · have := radius (w.getVert 3)
    change dist (a 3) o = 1 at this
    simp [h] at this


private lemma circle_edges {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : Plane) (p : V ↪ Plane) (radius : ∀ i, dist (p i) o = 1)
    (edge : ∀ {i j}, G.Adj i j → dist (p i) (p j) = 1) (size : Fintype.card V ≤ 5) :
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  have forest := circle_acyclic G o p radius edge (by simpa only [Nat.card_eq_fintype_card] using size)
  simpa only [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card', edgeFinset] using
    forest.ncard_edgeSet_add_one_le_card

private lemma common_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V ↪ Plane) (o : Plane) (x : V) (hne : p x ≠ o)
    (edge : ∀ {i j}, G.Adj i j → dist (p i) (p j) = 1)
    (common : ∀ {y}, G.Adj x y → dist (p y) o = 1) : G.degree x ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (show 2 < (G.neighborFinset x).card from h)
  have ea := (mem_neighborFinset _ _ _).mp ha
  have eb := (mem_neighborFinset _ _ _).mp hb
  have ec := (mem_neighborFinset _ _ _).mp hc
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hne
    (p.injective.ne hab) (edge ea.symm) (edge eb.symm) (edge ec.symm)
    (common ea) (common eb) (common ec) with eq | eq
  · exact hac (p.injective eq).symm
  · exact hbc (p.injective eq).symm

open Classical in
private lemma delete_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce {v}ᶜ).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
    Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]

open Classical in
private lemma rest_card {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card (({v} : Set V)ᶜ : Set V) = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set]
  simp

private lemma six_vertex_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V ↪ Plane)
    (edge : ∀ {i j}, G.Adj i j → dist (p i) (p j) = 1) (size : Fintype.card V = 6) :
    G.edgeFinset.card ≤ 9 := by
  classical
  by_cases low : ∀ v, G.degree v ≤ 3
  · have h := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ => low v)
    rw [G.sum_degrees_eq_twice_card_edges] at h
    have hh : 2 * G.edgeFinset.card ≤ 18 := by simpa [size] using h
    omega
  push Not at low
  obtain ⟨v, hv⟩ := low
  let R := ({v} : Set V)ᶜ
  let H := G.induce R
  let q : R ↪ Plane := ⟨fun i => p i.val, p.injective.comp Subtype.val_injective⟩
  have hEdge {i j : R} (h : H.Adj i j) : dist (q i) (q j) = 1 := edge h
  have hCard : Fintype.card R = 5 := by simpa only [size] using rest_card (V := V) v
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have hCount : H.edgeFinset.card + G.degree v = G.edgeFinset.card := delete_count G v
  let outside := (univ.erase v) \ G.neighborFinset v
  have oCard : outside.card = 5 - G.degree v := by
    have sub : G.neighborFinset v ⊆ univ.erase v := by
      intro y hy
      exact mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hy).ne.symm, mem_univ _⟩
    rw [show outside.card = _ from card_sdiff_of_subset sub, card_erase_of_mem (mem_univ v),
      card_univ, size, card_neighborFinset_eq_degree]
  have outside_mem (y : R) : (y : V) ∈ outside ↔ ¬G.Adj v y := by
    have hy : (y : V) ≠ v := y.property
    simp [outside, hy]
  have dlt := G.degree_lt_card_verts v
  rw [size] at dlt
  by_cases allNear : ∀ y : R, G.Adj v y
  · have hforest := circle_edges H (p v) q (fun y => edge (allNear y).symm)
      (fun h => hEdge h) (by omega)
    omega
  push Not at allNear
  obtain ⟨x, hx⟩ := allNear
  have xo := (outside_mem x).mpr hx
  have only (y : R) (hne : y ≠ x) : G.Adj v y := by
    by_contra h
    exact hne (Subtype.ext (card_le_one_iff.mp (by omega : outside.card ≤ 1) ((outside_mem y).mpr h) xo))
  have xd : H.degree x ≤ 2 := common_degree H q (p v) x (p.injective.ne x.property)
    (fun h => hEdge h) (fun h => edge (only _ h.ne.symm).symm)
  let T := ({x} : Set R)ᶜ
  let J := H.induce T
  let t : T ↪ Plane := ⟨fun i => q i.val, q.injective.comp Subtype.val_injective⟩
  have tCard : Fintype.card T = 4 := by simpa only [hCard] using rest_card (V := R) x
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hforest := circle_edges J (p v) t (fun y => edge (only y.val y.property).symm)
    (fun h => hEdge h) (by omega)
  have xCount : J.edgeFinset.card + H.degree x = H.edgeFinset.card := delete_count H x
  have positive := card_pos.mpr (show outside.Nonempty from ⟨_, xo⟩)
  omega

/-- At most nine unordered pairs among six planar points are at unit distance. -/
public theorem upper : UnitDistance.UpperBound 6 9 := by
  classical
  intro s hs
  let G := unitDistanceGraph (s : Set Plane)
  change G.edgeSet.ncard ≤ 9
  rw [Set.ncard_eq_toFinset_card']
  exact six_vertex_bound G (Function.Embedding.subtype _) (fun h => h) (by simpa using hs)

end LeapsInBounds.Proofs.UnitDistanceSix
