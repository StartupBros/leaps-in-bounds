module
public import LeapsInBounds.Proofs.BookRamsey717.Hand
@[expose] public section
open Finset Matrix LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyClasses
namespace LeapsInBounds.Proofs.BookRamsey717
variable (G : SimpleGraph (Fin 49)) [DecidableRel G.Adj]
def com (u v : Fin 49) : ℕ := (univ.filter fun z => G.Adj u z ∧ G.Adj v z).card
def cap (u v : Fin 49) : ℕ := if G.Adj u v then 6 else G.degree u + G.degree v - 31
def waste (u v : Fin 49) : ℕ := if u = v then 0 else cap G u v - com G u v
theorem com_symm (u v : Fin 49) : com G u v = com G v u := by
  unfold com
  exact congrArg card (filter_congr fun z _ => and_comm)
theorem waste_symm (u v : Fin 49) : waste G u v = waste G v u := by
  unfold waste cap
  by_cases h : u = v
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h), com_symm]
    by_cases a : G.Adj u v
    · rw [if_pos a, if_pos a.symm]
    · rw [if_neg a, if_neg (fun c => a c.symm), Nat.add_comm (G.degree u)]
theorem com_le_cap (hr : ¬ HasBook G 7) (hb : ¬ HasBook Gᶜ 17) (u v : Fin 49) (ne : u ≠ v)
    (du : 16 ≤ G.degree u) (dv : 16 ≤ G.degree v) : com G u v ≤ cap G u v := by
  unfold cap com
  split
  · next a =>
    have := pages_lt G hr a
    omega
  · next a =>
    have c : Gᶜ.Adj u v := ⟨ne, a⟩
    have p := pages_lt Gᶜ hb c
    have e : (univ.filter fun w => Gᶜ.Adj u w ∧ Gᶜ.Adj v w)
        = univ \ ({u, v} ∪ ((univ.filter fun z => G.Adj u z) ∪ univ.filter fun z => G.Adj v z)) := by
      ext w
      simp only [SimpleGraph.compl_adj, mem_filter, mem_univ, true_and, mem_sdiff, mem_union,
        mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
        exact ⟨⟨Ne.symm a, Ne.symm c⟩, b, d⟩
      · rintro ⟨⟨a, c⟩, b, d⟩
        exact ⟨⟨Ne.symm a, b⟩, ⟨Ne.symm c, d⟩⟩
    have dj : Disjoint ({u, v} : Finset (Fin 49))
        ((univ.filter fun z => G.Adj u z) ∪ univ.filter fun z => G.Adj v z) := by
      rw [disjoint_left]
      intro x hx hy
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_union, mem_filter, mem_univ, true_and] at hy
      rcases hx with rfl | rfl
      · rcases hy with h | h
        · exact G.irrefl h
        · exact a h.symm
      · rcases hy with h | h
        · exact a h
        · exact G.irrefl h
    rw [e, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint dj, card_pair ne,
      card_univ, Fintype.card_fin] at p
    have i := card_union_add_card_inter (univ.filter fun z => G.Adj u z)
      (univ.filter fun z => G.Adj v z)
    rw [← filter_and, ← degree_eq, ← degree_eq] at i
    omega
theorem paths (u : Fin 49) (s : Finset (Fin 49)) :
    ∑ v ∈ s, com G u v
      = ∑ z ∈ univ.filter (fun z => G.Adj u z), (s.filter fun v => G.Adj z v).card := by
  have a : ∀ v ∈ s, com G u v = ∑ z ∈ univ.filter (fun z => G.Adj u z),
      if G.Adj z v then 1 else 0 := fun v _ => by
    rw [sum_boole, filter_filter]
    exact congrArg card (filter_congr fun z _ => by rw [G.adj_comm v])
  rw [sum_congr rfl a, sum_comm]
  exact sum_congr rfl fun z _ => by rw [sum_boole]; rfl
set_option maxHeartbeats 400000 in
theorem no_hand (hr : ¬ HasBook G 7) (hb : ¬ HasBook Gᶜ 17) (w : Fin 49) (hw : G.degree w = 20)
    (h : ∀ x, x ≠ w → G.degree x = 21) : False := by
  have big : ∀ x, 16 ≤ G.degree x := fun x => by
    by_cases e : x = w
    · rw [e, hw]; omega
    · rw [h x e]; omega
  have le : ∀ u v, u ≠ v → com G u v ≤ cap G u v := fun u v ne =>
    com_le_cap G hr hb u v ne (big u) (big v)
  set A := univ.filter fun z => G.Adj w z with hA
  set B := univ.filter fun z => z ≠ w ∧ ¬ G.Adj w z with hB
  have mA : ∀ x, x ∈ A ↔ G.Adj w x := fun x => by simp [hA]
  have mB : ∀ x, x ∈ B ↔ x ≠ w ∧ ¬ G.Adj w x := fun x => by simp [hB]
  have cA : A.card = 20 := by rw [hA, ← degree_eq, hw]
  have neA : ∀ x ∈ A, x ≠ w := fun x hx => ((mA x).mp hx).ne'
  have dA : ∀ x ∈ A, G.degree x = 21 := fun x hx => h x (neA x hx)
  have dB : ∀ x ∈ B, G.degree x = 21 := fun x hx => h x ((mB x).mp hx).1
  have split : ∀ f : Fin 49 → ℕ, ∑ v, f v = f w + ∑ v ∈ A, f v + ∑ v ∈ B, f v := by
    intro f
    have e : (univ : Finset (Fin 49)) = insert w (A ∪ B) := by
      ext x
      simp only [mem_univ, mem_insert, mem_union, mA, mB, true_iff]
      by_cases a : x = w
      · exact Or.inl a
      by_cases b : G.Adj w x
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr ⟨a, b⟩)
    have n : w ∉ A ∪ B := by simp [mA, mB]
    have dj : Disjoint A B := disjoint_left.mpr fun x a b => ((mB x).mp b).2 ((mA x).mp a)
    rw [e, sum_insert n, sum_union dj, Nat.add_assoc]
  have cB : B.card = 28 := by
    have := split fun _ => 1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, cA] at this
    omega
  have cwA : ∀ v ∈ A, cap G w v = 6 := fun v hv => by
    unfold cap; rw [if_pos ((mA v).mp hv)]
  have cwB : ∀ v ∈ B, cap G w v = 10 := fun v hv => by
    unfold cap; rw [if_neg ((mB v).mp hv).2, hw, dB v hv]
  have cww : com G w w = 20 := by
    unfold com
    simp only [and_self]
    rw [← degree_eq, hw]
  have pw := paths G w univ
  have inner : ∀ z ∈ A, (univ.filter fun v => G.Adj z v).card = 21 := fun z hz => by
    rw [← degree_eq, dA z hz]
  rw [← hA, sum_congr rfl inner, sum_const, cA, split, cww] at pw
  have tight : (∀ v ∈ A, com G w v = 6) ∧ ∀ v ∈ B, com G w v = 10 := by
    have a : ∀ v ∈ A, com G w v ≤ 6 := fun v hv => cwA v hv ▸ le w v (neA v hv).symm
    have b : ∀ v ∈ B, com G w v ≤ 10 := fun v hv => cwB v hv ▸ le w v ((mB v).mp hv).1.symm
    have sa := sum_le_sum a
    have sb := sum_le_sum b
    rw [sum_const, cA] at sa
    rw [sum_const, cB] at sb
    simp only [smul_eq_mul] at sa sb pw
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · exact (sum_eq_sum_iff_of_le a).mp (by rw [sum_const, cA]; simp only [smul_eq_mul]; omega) v hv
    · exact (sum_eq_sum_iff_of_le b).mp (by rw [sum_const, cB]; simp only [smul_eq_mul]; omega) v hv
  obtain ⟨tA, tB⟩ := tight
  have into : ∀ z, (univ.filter fun v => G.Adj z v).card
      = (if G.Adj z w then 1 else 0) + (A.filter fun v => G.Adj z v).card
        + (B.filter fun v => G.Adj z v).card := fun z => by
    have := split fun v => if G.Adj z v then 1 else 0
    simpa only [sum_boole, Nat.cast_id] using this
  have nA : ∀ z, (A.filter fun v => G.Adj z v).card = com G w z := fun z => by
    unfold com
    rw [hA, filter_filter]
  have AA : ∀ z ∈ A, (A.filter fun v => G.Adj z v).card = 6 := fun z hz => by rw [nA, tA z hz]
  have BA : ∀ z ∈ B, (A.filter fun v => G.Adj z v).card = 10 := fun z hz => by rw [nA, tB z hz]
  have AB : ∀ z ∈ A, (B.filter fun v => G.Adj z v).card = 14 := fun z hz => by
    have := into z
    rw [← degree_eq, dA z hz, if_pos ((mA z).mp hz).symm, AA z hz] at this
    omega
  have BB : ∀ z ∈ B, (B.filter fun v => G.Adj z v).card = 11 := fun z hz => by
    have := into z
    rw [← degree_eq, dB z hz, if_neg (fun c => ((mB z).mp hz).2 c.symm), BA z hz] at this
    omega
  have cross : ∀ u ∈ A, ∀ v ∈ B, com G u v = if G.Adj u v then 6 else 11 := by
    intro u hu v hv
    have capAB : ∀ v ∈ B, cap G u v = if G.Adj u v then 6 else 11 := fun v hv => by
      unfold cap; rw [dA u hu, dB v hv]
    have ne : ∀ v ∈ B, u ≠ v := fun v hv e => ((mB v).mp hv).2 (e ▸ (mA u).mp hu)
    have a : ∀ v ∈ B, com G u v ≤ cap G u v := fun v hv => le u v (ne v hv)
    have p := paths G u B
    have nbr : (univ.filter fun z => G.Adj u z) = insert w
        ((A.filter fun z => G.Adj u z) ∪ (B.filter fun z => G.Adj u z)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mA, mB]
      by_cases e : x = w
      · subst e; exact ⟨fun _ => Or.inl rfl, fun _ => ((mA u).mp hu).symm⟩
      by_cases b : G.Adj w x
      · simp [e, b]
      · simp [e, b]
    have n : w ∉ (A.filter fun z => G.Adj u z) ∪ (B.filter fun z => G.Adj u z) := by
      simp [mA, mB]
    have dj : Disjoint (A.filter fun z => G.Adj u z) (B.filter fun z => G.Adj u z) :=
      disjoint_left.mpr fun x a b =>
        ((mB x).mp (mem_filter.mp b).1).2 ((mA x).mp (mem_filter.mp a).1)
    have zero : (B.filter fun v => G.Adj w v).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun x hx => ((mB x).mp hx).2
    have x1 : ∀ z ∈ A.filter fun z => G.Adj u z, (B.filter fun v => G.Adj z v).card = 14 :=
      fun z hz => AB z (mem_filter.mp hz).1
    have x2 : ∀ z ∈ B.filter fun z => G.Adj u z, (B.filter fun v => G.Adj z v).card = 11 :=
      fun z hz => BB z (mem_filter.mp hz).1
    rw [nbr, sum_insert n, sum_union dj, zero, sum_congr rfl x1, sum_congr rfl x2, sum_const,
      sum_const, AA u hu, AB u hu] at p
    have caps : ∑ v ∈ B, cap G u v = 238 := by
      rw [sum_congr rfl capAB, sum_ite, sum_const, sum_const, AB u hu]
      have := card_filter_add_card_filter_not (s := B) (fun v => G.Adj u v)
      rw [AB u hu, cB] at this
      simp only [smul_eq_mul]
      omega
    have eq := (sum_eq_sum_iff_of_le a).mp (by rw [p, caps]; simp) v hv
    rw [eq, capAB v hv]
  have total : ∀ u, u ≠ w → ∑ v, waste G u v = if G.Adj u w then 4 else 2 := by
    intro u ne
    have du := h u ne
    have a : ∑ v ∈ univ.erase u, waste G u v + ∑ v ∈ univ.erase u, com G u v
        = ∑ v ∈ univ.erase u, cap G u v := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have ne' : u ≠ v := (ne_of_mem_erase hv).symm
      have := le u v ne'
      unfold waste
      rw [if_neg ne']
      omega
    have w0 : waste G u u = 0 := by unfold waste; rw [if_pos rfl]
    rw [sum_erase _ w0] at a
    have c : ∑ v ∈ univ.erase u, com G u v + 21 = ∑ v, com G u v := by
      have : com G u u = 21 := by
        unfold com
        simp only [and_self]
        rw [← degree_eq, du]
      rw [← this]
      exact sum_erase_add _ _ (mem_univ u)
    have p := paths G u univ
    have deg : ∀ z ∈ univ.filter fun z => G.Adj u z,
        (univ.filter fun v => G.Adj z v).card + (if z = w then 1 else 0) = 21 := fun z _ => by
      rw [← degree_eq]
      split
      · next e => rw [e, hw]
      · next e => rw [h z e]
    have sd := sum_congr rfl deg
    rw [sum_add_distrib, ← p, sum_ite_eq', sum_const, ← degree_eq, du] at sd
    have caps : ∑ v ∈ univ.erase u, cap G u v + (if G.Adj u w then 0 else 1) = 423 := by
      have e : univ.erase u = (univ.filter fun v => G.Adj u v)
          ∪ (univ.erase u).filter fun v => ¬ G.Adj u v := by
        ext x
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
        constructor
        · intro hx
          by_cases a : G.Adj u x
          · exact Or.inl a
          · exact Or.inr ⟨hx, a⟩
        · rintro (a | ⟨a, _⟩)
          · exact a.ne'
          · exact a
      have dj : Disjoint (univ.filter fun v => G.Adj u v)
          ((univ.erase u).filter fun v => ¬ G.Adj u v) :=
        disjoint_left.mpr fun x a b => (mem_filter.mp b).2 (mem_filter.mp a).2
      have red : ∀ v ∈ univ.filter fun v => G.Adj u v, cap G u v = 6 := fun v hv => by
        unfold cap; rw [if_pos (mem_filter.mp hv).2]
      have blue : ∀ v ∈ (univ.erase u).filter fun v => ¬ G.Adj u v,
          cap G u v + (if v = w then 1 else 0) = 11 := fun v hv => by
        unfold cap
        rw [if_neg (mem_filter.mp hv).2, du]
        split
        · next e => rw [e, hw]
        · next e => rw [h v e]
      have size : ((univ.erase u).filter fun v => ¬ G.Adj u v).card = 27 := by
        have := congrArg card e
        rw [card_union_of_disjoint dj, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin, ← degree_eq, du] at this
        omega
      have sb := sum_congr rfl blue
      rw [sum_add_distrib, sum_ite_eq', sum_const, size] at sb
      have mw : w ∈ (univ.erase u).filter (fun v => ¬ G.Adj u v) ↔ ¬ G.Adj u w := by
        simp [ne.symm]
      simp only [mw, ite_not] at sb
      have sr := sum_congr rfl red
      rw [sum_const, ← degree_eq, du] at sr
      rw [e, sum_union dj, sr]
      simp only [smul_eq_mul] at sb ⊢
      omega
    have mw : w ∈ univ.filter (fun z => G.Adj u z) ↔ G.Adj u w := by simp
    simp only [mw, smul_eq_mul] at sd
    split_ifs at sd caps ⊢ <;> omega
  have tw : ∀ u, u ≠ w → waste G u w = 0 := fun u ne => by
    rw [waste_symm]
    unfold waste
    rw [if_neg ne.symm]
    by_cases a : G.Adj w u
    · rw [cwA u ((mA u).mpr a), tA u ((mA u).mpr a)]
    · rw [cwB u ((mB u).mpr ⟨ne, a⟩), tB u ((mB u).mpr ⟨ne, a⟩)]
  have neAB : ∀ u ∈ A, ∀ v ∈ B, u ≠ v := fun u hu v hv e => ((mB v).mp hv).2 (e ▸ (mA u).mp hu)
  have zAB : ∀ u ∈ A, ∀ v ∈ B, waste G u v = 0 := fun u hu v hv => by
    unfold waste cap
    rw [if_neg (neAB u hu v hv), cross u hu v hv, dA u hu, dB v hv]
    split <;> rfl
  have WA : ∀ u ∈ A, ∑ v ∈ A, waste G u v = 4 := fun u hu => by
    have t := total u (neA u hu)
    rw [split, tw u (neA u hu), sum_eq_zero (zAB u hu), if_pos ((mA u).mp hu).symm] at t
    omega
  have WB : ∀ u ∈ B, ∑ v ∈ B, waste G u v = 2 := fun u hu => by
    have ne := ((mB u).mp hu).1
    have t := total u ne
    have z : ∑ v ∈ A, waste G u v = 0 := sum_eq_zero fun v hv => by
      rw [waste_symm]; exact zAB v hv u hu
    rw [split, tw u ne, z, if_neg (fun c => ((mB u).mp hu).2 c.symm)] at t
    omega
  let a : Fin 49 → Fin 49 → ℚ := fun u v => if G.Adj u v then 1 else 0
  have sa : ∀ (z : Fin 49) (s : Finset (Fin 49)),
      ∑ v : s, a z v = ((s.filter fun v => G.Adj z v).card : ℚ) := fun z s => by
    rw [sum_coe_sort s (fun v => a z v), sum_boole]
  let P : Matrix A A ℚ := of fun u v => a u v + if u = v then 5 / 2 else 0
  let Q : Matrix B B ℚ := of fun u v => a u v + if u = v then 5 / 2 else 0
  let C : Matrix A B ℚ := of fun u v => a u v
  let W1 : Matrix A A ℚ := of fun u v => (waste G u v : ℚ)
  let W : B → B → ℕ := fun u v => waste G u v
  have two : Two W :=
    { symm := fun u v => waste_symm G u v
      diag := fun u => by simp [W, waste]
      sum := fun u => by
        rw [sum_coe_sort B (fun v => waste G u v)]
        exact WB u u.2
      small := by rw [Fintype.card_coe, cB] }
  have asym : ∀ u v, a u v = a v u := fun u v => by simp only [a, G.adj_comm]
  have both : ∀ u v : Fin 49, u ≠ w → v ≠ w →
      ∑ z : A, a u z * a z v + ∑ z : B, a u z * a z v
        = (com G u v : ℚ) - a u w * a w v := by
    intro u v _ _
    have e : ∀ z, a u z * a z v = if G.Adj u z ∧ G.Adj v z then (1 : ℚ) else 0 := fun z => by
      simp only [a, G.adj_comm z v]
      split_ifs <;> simp_all
    have t : (com G u v : ℚ) = ∑ z, a u z * a z v := by
      rw [sum_congr rfl fun z _ => e z, sum_boole]
      rfl
    have s : ∑ z, a u z * a z v = a u w * a w v + ∑ z ∈ A, a u z * a z v
        + ∑ z ∈ B, a u z * a z v := by
      have i : (univ : Finset (Fin 49)) = insert w (A ∪ B) := by
        ext x
        simp only [mem_univ, mem_insert, mem_union, mA, mB, true_iff]
        by_cases p : x = w
        · exact Or.inl p
        by_cases q : G.Adj w x
        · exact Or.inr (Or.inl q)
        · exact Or.inr (Or.inr ⟨p, q⟩)
      have n : w ∉ A ∪ B := by simp [mA, mB]
      have dj : Disjoint A B := disjoint_left.mpr fun x p q => ((mB x).mp q).2 ((mA x).mp p)
      rw [i, sum_insert n, sum_union dj, add_assoc]
    rw [sum_coe_sort A (fun z => a u z * a z v), sum_coe_sort B (fun z => a u z * a z v), t, s]
    ring
  have prod : ∀ {X : Finset (Fin 49)} (u v : Fin 49) (x y : X),
      ∑ z : X, (a u z + if x = z then 5 / 2 else 0) * (a z v + if z = y then 5 / 2 else 0)
        = ∑ z : X, a u z * a z v + 5 / 2 * a u y + 5 / 2 * a x v
          + if x = y then 25 / 4 else 0 := by
    intro X u v x y
    have e : ∀ z : X, (a u z + if x = z then 5 / 2 else 0) * (a z v + if z = y then 5 / 2 else 0)
        = a u z * a z v + (if z = y then 5 / 2 * a u z else 0)
          + (if x = z then 5 / 2 * a z v else 0)
          + (if x = z then (if z = y then 25 / 4 else 0) else 0) := fun z => by
      split_ifs <;> ring
    rw [sum_congr rfl fun z _ => e z, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_ite_eq' univ y, sum_ite_eq univ x, sum_ite_eq univ x]
    simp only [mem_univ, if_true]
  have dwa : ∀ u : Fin 49, a u u = 0 := fun u => by simp [a]
  have diag : ∀ u, (com G u u : ℚ) = G.degree u := fun u => by
    unfold com
    simp only [and_self]
    rw [← degree_eq]
  have cval : ∀ u v, u ≠ v → u ≠ w → v ≠ w →
      (com G u v : ℚ) = 11 - 5 * a u v - waste G u v := by
    intro u v ne nu nv
    have l := le u v ne
    have c : cap G u v = if G.Adj u v then 6 else 11 := by
      unfold cap; rw [h u nu, h v nv]
    have e : com G u v + waste G u v = if G.Adj u v then 6 else 11 := by
      rw [← c]
      unfold waste
      rw [if_neg ne]
      omega
    have : (com G u v : ℚ) + waste G u v = if G.Adj u v then 6 else 11 := by
      exact_mod_cast e
    simp only [a]
    split_ifs at this ⊢ <;> linear_combination this
  refine hand_alg (β := B) (W := W) P Q C W1 two (by rw [Fintype.card_coe, cA])
    (by rw [Fintype.card_coe, cB]) ?_ ?_ ?_ (fun u v => Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · ext u v
    simp only [P, transpose_apply, of_apply, asym v.1, eq_comm]
  · ext u v
    simp only [Q, transpose_apply, of_apply, asym v.1, eq_comm]
  · ext u v
    simp only [W1, transpose_apply, of_apply, waste_symm G v.1]
  · intro u
    have := WA u u.2
    simp only [W1, of_apply]
    rw [sum_coe_sort A (fun v => (waste G u v : ℚ))]
    exact_mod_cast this
  · funext u
    simp only [mulVec, dotProduct, P, of_apply, mul_one, sum_add_distrib, sum_ite_eq, mem_univ,
      if_true]
    rw [sa, AA u u.2]
    norm_num
  · funext u
    simp only [mulVec, dotProduct, C, of_apply, mul_one]
    rw [sa, AB u u.2]
    norm_num
  · funext u
    simp only [mulVec, dotProduct, C, transpose_apply, of_apply, mul_one, asym _ u.1]
    rw [sa, BA u u.2]
    norm_num
  · funext u
    simp only [mulVec, dotProduct, Q, of_apply, mul_one, sum_add_distrib, sum_ite_eq, mem_univ,
      if_true]
    rw [sa, BB u u.2]
    norm_num
  · simp only [trace, diag_apply, P, of_apply, dwa, if_true, zero_add, sum_const, card_univ,
      Fintype.card_coe, cA]
    norm_num
  · simp only [Matrix.trace, Matrix.diag_apply, Q, of_apply, dwa, if_true, zero_add, sum_const,
      card_univ, Fintype.card_coe, cB]
    norm_num
  · ext u v
    have nu := neA u u.2
    have nv := neA v v.2
    have au : a u w = 1 := if_pos ((mA u).mp u.2).symm
    have av : a w v = 1 := if_pos ((mA v).mp v.2)
    have t := both u v nu nv
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
      P, C, W1, of_apply, one_apply, smul_eq_mul]
    rw [prod u.1 v.1 u v, sum_congr rfl fun (z : B) _ => show a u z * a v z = a u z * a z v by
      rw [asym v.1]]
    rw [au, av] at t
    by_cases e : u = v
    · subst e
      have w0 : waste G u u = 0 := by simp [waste]
      rw [w0, dwa, Matrix.one_apply_eq, if_pos rfl]
      rw [diag, dA u u.2] at t
      push_cast at t ⊢
      linear_combination t
    · have ne : u.1 ≠ v.1 := fun q => e (Subtype.ext q)
      rw [Matrix.one_apply_ne e, if_neg e]
      rw [cval _ _ ne nu nv] at t
      linear_combination t
  · ext u v
    have nu := neA u u.2
    have nv := ((mB v.1).mp v.2).1
    have ne := neAB u u.2 v v.2
    have av : a w v = 0 := if_neg ((mB v.1).mp v.2).2
    have t := both u v nu nv
    simp only [Matrix.add_apply, Matrix.mul_apply, P, Q, C, of_apply]
    have x : ∑ z : A, (a u z + if u = z then 5 / 2 else 0) * a z v
        = ∑ z : A, a u z * a z v + 5 / 2 * a u v := by
      rw [sum_congr rfl fun (z : A) _ => show (a u z + if u = z then 5 / 2 else 0) * a z v
          = a u z * a z v + if u = z then 5 / 2 * a z v else 0 by split_ifs <;> ring,
        sum_add_distrib, sum_ite_eq univ u]
      simp
    have y : ∑ z : B, a u z * (a z v + if z = v then 5 / 2 else 0)
        = ∑ z : B, a u z * a z v + 5 / 2 * a u v := by
      rw [sum_congr rfl fun (z : B) _ => show a u z * (a z v + if z = v then 5 / 2 else 0)
          = a u z * a z v + if z = v then 5 / 2 * a u z else 0 by split_ifs <;> ring,
        sum_add_distrib, sum_ite_eq' univ v]
      simp
    have c : (com G u v : ℚ) = 11 - 5 * a u v := by
      have := cross u u.2 v v.2
      rw [this]
      simp only [a]
      split_ifs <;> norm_num
    rw [x, y]
    rw [av, c] at t
    linear_combination t
  · ext u v
    have nu := ((mB u.1).mp u.2).1
    have nv := ((mB v.1).mp v.2).1
    have au : a u w = 0 := if_neg fun c => ((mB u.1).mp u.2).2 c.symm
    have t := both u v nu nv
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
      Q, C, mat, W, of_apply, one_apply, smul_eq_mul]
    rw [prod u.1 v.1 u v, sum_congr rfl fun (z : A) _ => show a z u * a z v = a u z * a z v by
      rw [asym z.1 u.1]]
    rw [au, zero_mul, sub_zero] at t
    by_cases e : u = v
    · subst e
      have w0 : waste G u u = 0 := by simp [waste]
      rw [w0, dwa, Matrix.one_apply_eq, if_pos rfl]
      rw [diag, dB u u.2] at t
      push_cast at t ⊢
      linear_combination t
    · have ne : u.1 ≠ v.1 := fun q => e (Subtype.ext q)
      rw [Matrix.one_apply_ne e, if_neg e]
      rw [cval _ _ ne nu nv] at t
      linear_combination t
end LeapsInBounds.Proofs.BookRamsey717
