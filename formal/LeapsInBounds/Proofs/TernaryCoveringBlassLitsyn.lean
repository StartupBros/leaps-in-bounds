module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! The variable-distance proof of Theorem 1 of U. Blass and S. Litsyn,
"Several New Lower Bounds for Football Pool Systems", Ars Combinatoria 50
(1998), 297–302. A profile specifies how far a witness must be from each
of eight prescribed words. Fixing one coordinate lowers the requirements
for the rows that disagree with the chosen symbol. -/

namespace LeapsInBounds.Proofs.TernaryCoveringBlassLitsyn
open Finset CoveringCode TernaryCoveringSphere

private abbrev Row := Fin 8
private abbrev Digit := Fin 3
private abbrev Word (n : ℕ) := Fin n → Digit
private abbrev Profile := Row → ℕ
private def Far (n : ℕ) (p : Profile) :=
  ∀ c : Row → Word n, ∃ w : Word n, ∀ i, p i ≤ hammingDist w (c i)
private def count {m : ℕ} (p : Fin m → ℕ) (k : ℕ) := ((univ : Finset (Fin m)).filter (fun i => k ≤ p i)).card
private def Dom (p q : Profile) := ∀ i, count p (p i) ≤ count q (p i)
private instance (p q : Profile) : Decidable (Dom p q) := by unfold Dom; infer_instance

private theorem count_perm (p : Profile) (e : Equiv.Perm Row) (k : ℕ) :
    count (p ∘ e) k = count p k := by
  unfold count
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi; simpa using hi
  · intro a _ b _ hab; exact e.injective hab
  · intro b hb; exact ⟨e.symm b,by simpa using hb,e.apply_symm_apply _⟩

private theorem dominated {n : ℕ} {p q : Profile} (h : Dom p q) (hq : Far n q) : Far n p := by
  let ep := Tuple.sortDesc p
  let eq' := Tuple.sortDesc q
  have hh (j : Row) : p (ep j) ≤ q (eq' j) := by
    have h₀ : j.val < count (p ∘ ep) (p (ep j)) :=
      (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc p)).mpr le_rfl
    have h₁ := h (ep j)
    rw [count_perm] at h₀
    have h₂ : j.val < count (q ∘ eq') (p (ep j)) := by rw [count_perm]; omega
    exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc q)).mp h₂
  intro c
  obtain ⟨w,hw⟩ := hq (fun i => c (ep (eq'.symm i)))
  refine ⟨w,fun i => ?_⟩
  have hj := hh (ep.symm i)
  simpa using hj.trans (hw (eq' (ep.symm i)))

private def residual {m : ℕ} (p : Fin m → ℕ) (c : Fin m → Digit) (a : Digit) (i : Fin m) :=
  p i - (if c i = a then 0 else 1)
private theorem prepend {n : ℕ} (p : Profile) (c : Row → Word (n+1)) (a : Digit)
    (h : Far n (residual p (fun i => c i 0) a)) :
    ∃ w, ∀ i, p i ≤ hammingDist w (c i) := by
  obtain ⟨w,hw⟩ := h (fun i => Fin.tail (c i))
  refine ⟨Fin.cons a w,fun i => ?_⟩
  have hh := hw i
  rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons]
  by_cases he : c i 0 = a
  · simpa [residual,he] using hh
  · simp [residual,he,Ne.symm he] at hh ⊢
    omega

private def pick (p : Profile) (targets : List Profile) (c : Row → Digit) : Prop :=
  ∃ a : Digit, ∃ q ∈ targets, Dom (residual p c a) q
private instance (p : Profile) (ts : List Profile) (c : Row → Digit) : Decidable (pick p ts c) := by
  unfold pick; infer_instance
private theorem step {n : ℕ} {p : Profile} {ts : List Profile} (h : ∀ q ∈ ts, Far n q)
    (choose : ∀ c, pick p ts c) : Far (n+1) p := by
  intro c
  obtain ⟨a,q,hq,hd⟩ := choose (fun i => c i 0)
  exact prepend _ _ a (dominated hd (h q hq))

private def A : Profile := ![3,2,2,2,2,2,2,2]
private def B : Profile := ![3,3,3,3,3,2,2,2]
private def C : Profile := ![4,3,3,2,2,2,2,2]
private def D : Profile := ![4,4,3,3,3,3,3,3]
private def E : Profile := fun _ => 4

-- Enumerate words by their base-three digits. We count indices in a small
-- specified set and bound how many can be covered by any one radius-one ball.
private def word {n : ℕ} (i : ℕ) (j : Fin n) : Digit := Fin.ofNat 3 (i / 3^j.val)
private def pool₄ := (univ : Finset (Fin 81)).filter fun i =>
  hammingDist (word (n := 4) i.val) (fun _ => 0) = 3
private def pool₅ := (univ : Finset (Fin 243)).filter fun i =>
  hammingDist (word (n := 5) i.val) (fun _ => 0) = 4 ∧
  hammingDist (word (n := 5) i.val) (fun _ => 1) = 3 ∧
  hammingDist (word (n := 5) i.val) (fun _ => 2) = 3

private theorem available {α : Type*} [DecidableEq α] (T : Finset α) (rows : Finset Row)
    (bad : Row → α → Prop) [∀ i, DecidablePred (bad i)] (cap : ℕ)
    (small : ∀ i ∈ rows, (T.filter (bad i)).card ≤ cap) (room : rows.card*cap < T.card) :
    ∃ w ∈ T, ∀ i ∈ rows, ¬bad i w := by
  by_contra! h
  have hc : T ⊆ rows.biUnion (fun i => T.filter (bad i)) := by
    intro w hw
    obtain ⟨i,hi,hb⟩ := h w hw
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hw,hb⟩⟩
  have hu := (card_le_card hc).trans (card_biUnion_le : (rows.biUnion (fun i => T.filter (bad i))).card ≤ _)
  have hl := sum_le_sum small
  simp at hl
  omega

private theorem recode_distance {n : ℕ} (e : Fin n → Equiv.Perm Digit) (y x : Word n) :
    hammingDist (fun j => e j (y j)) x = hammingDist y (fun j => (e j).symm (x j)) := by
  simpa using hammingDist_comp (fun j => (e j : Digit → Digit))
    (x := y) (y := fun j => (e j).symm (x j)) (fun j => (e j).injective)

private theorem hits₄ (x : Word 4) :
    (pool₄.filter (fun t => hammingDist (word t.val) x ≤ 1)).card ≤ 4 := by
  have hh : ∀ a b c d : Digit, (pool₄.filter (fun t =>
    hammingDist (word t.val) (![a,b,c,d]) ≤ 1)).card ≤ 4 := by decide +kernel
  have he : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using hh (x 0) (x 1) (x 2) (x 3)

private theorem farA : Far 4 A := by
  intro c
  let e (j : Fin 4) := Equiv.swap (0 : Digit) (c 0 j)
  let g (i : Row) (j : Fin 4) := (e j).symm (c i j)
  let rows := (univ : Finset Row).erase 0
  have room : rows.card*4 < pool₄.card := by decide +kernel
  obtain ⟨t,ht,avoid⟩ := available pool₄ rows
    (fun i t => hammingDist (word t.val) (g i) ≤ 1) 4 (fun i _ => hits₄ (g i)) room
  refine ⟨fun j => e j (word t.val j),fun i => ?_⟩
  rw [recode_distance]
  change A i ≤ hammingDist (word t.val) (g i)
  by_cases hi : i = 0
  · subst i
    have hg : g 0 = fun _ => 0 := by funext j; simp [g,e]
    rw [hg]
    exact (mem_filter.mp ht).2.ge
  · have hh := avoid i (by simp [rows,hi])
    have hv : A i = 2 := by fin_cases i <;> simp_all [A]
    omega

private def distinct₃ (x y z : Digit) := x ≠ y ∧ x ≠ z ∧ y ≠ z
private instance (x y z : Digit) : Decidable (distinct₃ x y z) := by
  unfold distinct₃; infer_instance

private noncomputable def palette (x y z : Digit) (h : distinct₃ x y z) : Equiv.Perm Digit :=
  Equiv.ofBijective (![x,y,z]) (Finite.injective_iff_bijective.mp (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [distinct₃]))

private theorem hits₅ (x : Word 5) :
    (pool₅.filter (fun t => hammingDist (word t.val) x ≤ 1)).card ≤ 3 := by
  have hh : ∀ a b c d e : Digit, (pool₅.filter (fun t =>
    hammingDist (word t.val) (![a,b,c,d,e]) ≤ 1)).card ≤ 3 := by decide +kernel
  have he : ![x 0,x 1,x 2,x 3,x 4] = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using hh (x 0) (x 1) (x 2) (x 3) (x 4)

private theorem distinct_case (c : Row → Word 5)
    (h : ∀ j, distinct₃ (c 0 j) (c 1 j) (c 2 j)) :
    ∃ w, ∀ i, C i ≤ hammingDist w (c i) := by
  let e (j : Fin 5) := palette (c 0 j) (c 1 j) (c 2 j) (h j)
  let g (i : Row) (j : Fin 5) := (e j).symm (c i j)
  let rows := (univ : Finset Row).filter (fun i => 3 ≤ i.val)
  have room : rows.card*3 < pool₅.card := by decide +kernel
  obtain ⟨t,ht,avoid⟩ := available pool₅ rows
    (fun i t => hammingDist (word t.val) (g i) ≤ 1) 3 (fun i _ => hits₅ (g i)) room
  obtain ⟨h₀,h₁,h₂⟩ := (mem_filter.mp ht).2
  refine ⟨fun j => e j (word t.val j),fun i => ?_⟩
  rw [recode_distance]
  change C i ≤ hammingDist (word t.val) (g i)
  have g₀ : g 0 = fun _ => 0 := by
    funext j; apply (e j).injective; rw [Equiv.apply_symm_apply]; rfl
  have g₁ : g 1 = fun _ => 1 := by
    funext j; apply (e j).injective; rw [Equiv.apply_symm_apply]; rfl
  have g₂ : g 2 = fun _ => 2 := by
    funext j; apply (e j).injective; rw [Equiv.apply_symm_apply]; rfl
  by_cases hi : 3 ≤ i.val
  · have hh := avoid i (by simp [rows,hi])
    have hv : C i = 2 := by fin_cases i <;> simp_all [C]
    omega
  · fin_cases i <;> simp_all [C]
-- Within an old profile level, only rows bearing the selected symbol keep
-- their full distance requirement. Others lose one. Thus only the three
-- frequencies at each level, not the order of the rows, matter here.
private def freq {m : ℕ} (p : Fin m → ℕ) (c : Fin m → Digit) (k : ℕ) (a : Digit) :=
  (((univ : Finset (Fin m)).filter (fun i => p i = k)).filter (fun i => c i = a)).card
private def level {m : ℕ} (p : Fin m → ℕ) (k : ℕ) := ((univ : Finset (Fin m)).filter (fun i => p i = k)).card

private theorem sum_freq {m : ℕ} (p : Fin m → ℕ) (c : Fin m → Digit) (k : ℕ) :
    freq p c k 0 + (freq p c k 1 + freq p c k 2) = level p k := by
  have h := (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m)).filter (fun i => p i = k))
    (t := (univ : Finset Digit)) (f := c) (fun _ _ => mem_univ _)).symm
  simpa [freq,level,Fin.sum_univ_succ] using h

private theorem freq_le {m : ℕ} (p : Fin m → ℕ) (c : Fin m → Digit) (k : ℕ) (a : Digit) :
    freq p c k a ≤ level p k := card_le_card (filter_subset _ _)

private theorem residual_count {m : ℕ} (p : Fin m → ℕ) (c : Fin m → Digit) (a : Digit) (k : ℕ) :
    count (residual p c a) (k+1) = count p (k+2) + freq p c (k+1) a := by
  let high := (univ : Finset (Fin m)).filter (fun i => k+2 ≤ p i)
  let tied := ((univ : Finset (Fin m)).filter (fun i => p i = k+1)).filter (fun i => c i = a)
  have he : (univ.filter (fun i => k+1 ≤ residual p c a i)) = high ∪ tied := by
    ext i
    by_cases h : c i = a <;> simp [high,tied,residual,h] <;> omega
  have dis : Disjoint high tied := by
    rw [disjoint_left]
    intro i hi ht
    simp [high] at hi
    simp [tied] at ht
    omega
  exact (congrArg Finset.card he).trans (card_union_of_disjoint dis)

private theorem choose_profile {p q : Profile} (c : Row → Digit) (a : Digit)
    (hp : ∀ i, p i ≤ 4) (hq : ∀ i, 2 ≤ q i)
    (h₃ : count p 4 + freq p c 3 a ≤ count q 3)
    (h₄ : freq p c 4 a ≤ count q 4) : Dom (residual p c a) q := by
  have h₅ : count p 5 = 0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff]
    intro i _; have hh := hp i; omega
  intro i
  have hh : residual p c a i ≤ 4 := (Nat.sub_le ..).trans (hp i)
  by_cases h : residual p c a i ≤ 2
  · have full : (univ.filter (fun j => residual p c a i ≤ q j)) = univ :=
      filter_eq_self.mpr fun j _ => h.trans (hq j)
    unfold count; rw [full]; exact card_le_card (filter_subset _ _)
  · rcases (show residual p c a i = 3 ∨ residual p c a i = 4 by omega) with u | u
    · rw [u,residual_count p c a 2]; exact h₃
    · rw [u,residual_count p c a 3]; simpa [h₅] using h₄

private theorem rare {g : Digit → ℕ} {k : ℕ}
    (h : g 0 + (g 1 + g 2) < 3*(k+1)) : ∃ a : Digit, g a ≤ k := by
  by_contra! h'
  have h₀ := h' 0
  have h₁ := h' 1
  have h₂ := h' 2
  omega

private theorem chooseB (c : Row → Digit) : pick B [A] c := by
  have hs := sum_freq B c 3
  rw [show level B 3 = 5 by decide] at hs
  obtain ⟨a,ha⟩ := rare (g := freq B c 3) (k := 1) (by omega)
  refine ⟨a,A,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
  · simpa only [show count B 4 = 0 by decide,zero_add,show count A 3 = 1 by decide] using ha
  · exact (freq_le B c 4 a).trans (by decide)

private theorem chooseC (c : Row → Digit) (bad : ¬distinct₃ (c 0) (c 1) (c 2)) :
    pick C [A] c := by
  have find : ∀ x y z : Digit, ¬distinct₃ x y z → ∃ a : Digit, x ≠ a ∧ y ≠ a ∧ z ≠ a := by decide
  obtain ⟨a,h₀,h₁,h₂⟩ := find _ _ _ bad
  have f₃ : freq C c 3 a = 0 := by
    simp only [freq,card_eq_zero,filter_eq_empty_iff]
    intro i hi
    have rows : ∀ j : Row, C j = 3 → j = 1 ∨ j = 2 := by decide
    rcases rows i (mem_filter.mp hi).2 with rfl | rfl <;> assumption
  have f₄ : freq C c 4 a = 0 := by
    simp only [freq,card_eq_zero,filter_eq_empty_iff]
    intro i hi
    have rows : ∀ j : Row, C j = 4 → j = 0 := by decide
    rcases rows i (mem_filter.mp hi).2 with rfl
    exact h₀
  refine ⟨a,A,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
  · rw [f₃]; decide
  · rw [f₄]; decide

private theorem chooseD (c : Row → Digit) : pick D [B,C] c := by
  let x := freq D c 4
  let y := freq D c 3
  have hx : x 0 + (x 1 + x 2) = 2 := (sum_freq D c 4).trans (by decide)
  have hy : y 0 + (y 1 + y 2) = 6 := (sum_freq D c 3).trans (by decide)
  have choose : ∃ a, (x a = 0 ∧ y a ≤ 3) ∨ (x a ≤ 1 ∧ y a ≤ 1) := by
    by_contra! none
    have h₀ := none 0
    have h₁ := none 1
    have h₂ := none 2
    omega
  obtain ⟨a,ha | ha⟩ := choose
  · refine ⟨a,B,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
    · change count D 4 + y a ≤ count B 3
      rw [show count D 4 = 2 by decide,show count B 3 = 5 by decide]; omega
    · change x a ≤ count B 4; rw [ha.1]; exact Nat.zero_le _
  · refine ⟨a,C,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
    · change count D 4 + y a ≤ count C 3
      rw [show count D 4 = 2 by decide,show count C 3 = 3 by decide]; omega
    · exact ha.1.trans (by decide)

private theorem chooseE (c : Row → Digit) : pick E [D] c := by
  have hs := sum_freq E c 4
  rw [show level E 4 = 8 by decide] at hs
  obtain ⟨a,ha⟩ := rare (g := freq E c 4) (k := 2) (by omega)
  refine ⟨a,D,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
  · have hh := freq_le E c 3 a
    rw [show level E 3 = 0 by decide] at hh
    rw [show count E 4 = 8 by decide,show count D 3 = 8 by decide]; omega
  · exact ha.trans (by decide)

private theorem farB : Far 5 B := by
  apply step (ts := [A]) _ chooseB
  simpa using farA

private theorem reindex_distance {n : ℕ} (e : Equiv.Perm (Fin n)) (x y : Word n) :
    hammingDist (fun j => x (e.symm j)) y = hammingDist x (fun j => y (e j)) := by
  unfold hammingDist
  apply Finset.card_bij (fun j _ => e.symm j)
  · intro j hj; simpa using hj
  · intro a _ b _ hab; exact e.symm.injective hab
  · intro b hb; exact ⟨e b,by simpa using hb,e.symm_apply_apply _⟩

private theorem farC : Far 5 C := by
  intro c
  by_cases h : ∀ j, distinct₃ (c 0 j) (c 1 j) (c 2 j)
  · exact distinct_case c h
  push Not at h
  obtain ⟨j,hj⟩ := h
  let e := Equiv.swap (0 : Fin 5) j
  let c' (i : Row) (k : Fin 5) := c i (e k)
  have miss : ¬distinct₃ (c' 0 0) (c' 1 0) (c' 2 0) := by simpa [c',e] using hj
  obtain ⟨a,p,hp,hd⟩ := chooseC (fun i => c' i 0) miss
  simp only [List.mem_singleton] at hp
  subst p
  obtain ⟨w,hw⟩ := prepend C c' a (dominated hd farA)
  exact ⟨fun k => w (e.symm k),fun i => by rw [reindex_distance]; exact hw i⟩

private theorem farD : Far 6 D := by
  apply step (ts := [B,C]) _ chooseD
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · exact farB
  · exact farC

private theorem farE : Far 7 E := by
  apply step (ts := [D]) _ chooseE
  simpa using farD

/-- Blass and Litsyn's eight-row obstruction for radius three. -/
public theorem lower_7_3 : LowerBound 3 7 3 9 := by
  classical
  intro S hS
  by_contra! hsmall
  have hc : Fintype.card ↥S ≤ Fintype.card Row := by simpa using (show S.card ≤ 8 by omega)
  obtain ⟨u,hu,_⟩ := hS (fun _ => 0)
  let _ : Nonempty ↥S := ⟨⟨u,hu⟩⟩
  let ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨w,hw⟩ := farE (fun i => (Function.invFun emb i).val)
  obtain ⟨c,hs,hd⟩ := hS w
  have hh := hw (emb ⟨c,hs⟩)
  rw [Function.leftInverse_invFun emb.injective] at hh
  change 4 ≤ hammingDist w c at hh
  omega

/-- Two extra ternary coordinates can increase the allowed covering radius by
one while preserving any lower bound at most nine (Kéri and Östergård).
Fewer than nine centers miss a pair of prefix symbols. -/
public theorem lift_pair {n R m : ℕ} (hm : m ≤ 9) (lower : LowerBound 3 n R m) :
    LowerBound 3 (n+2) (R+1) m := by
  intro S hS
  by_contra! hsmall
  let pref (c : Word (n+2)) := (c 0, Fin.tail c 0)
  let tail (c : Word (n+2)) := Fin.tail (Fin.tail c)
  have missing : ∃ t : Digit × Digit, t ∉ S.image pref := by
    by_contra! h
    have hc : (univ : Finset (Digit × Digit)) ⊆ S.image pref := fun t _ => h t
    have hh := (card_le_card hc).trans card_image_le
    simp at hh
    omega
  obtain ⟨⟨a,b⟩,hab⟩ := missing
  have cover : IsCovering R (S.image tail) := by
    intro w
    obtain ⟨c,hc,hd⟩ := hS (Fin.cons a (Fin.cons b w))
    have absent : ¬(c 0 = a ∧ Fin.tail c 0 = b) := fun h =>
      hab (mem_image.mpr ⟨c,hc,Prod.ext h.1 h.2⟩)
    refine ⟨tail c, mem_image_of_mem _ hc, ?_⟩
    rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons, hammingDist_eq_tail,
        Fin.cons_zero, Fin.tail_cons] at hd
    change hammingDist w (Fin.tail (Fin.tail c)) ≤ R
    by_cases h : a = c 0 <;> by_cases k : b = Fin.tail c 0 <;> simp_all <;> omega
  exact (Nat.not_le_of_lt hsmall) ((lower _ cover).trans card_image_le)

public theorem lower_9_4 : LowerBound 3 9 4 9 := lift_pair (by decide) lower_7_3

private def sectionSize {I : Type*} [Fintype I] (v : I → Digit) (a : Digit) :=
  (univ.filter fun i => v i = a).card

private def intersectionSize {I : Type*} [Fintype I] (v w : I → Digit) (a b : Digit) :=
  (univ.filter fun i => v i = a ∧ w i = b).card

private theorem sum_sections {I : Type*} [Fintype I] (v : I → Digit) :
    sectionSize v 0 + (sectionSize v 1 + sectionSize v 2) = Fintype.card I := by
  classical
  simpa [sectionSize,Fin.sum_univ_succ] using
    (card_eq_sum_card_fiberwise (s := (univ : Finset I)) (t := (univ : Finset Digit))
      (f := v) (fun _ _ => mem_univ _)).symm

private theorem sum_intersections {I : Type*} [Fintype I] (v w : I → Digit) (a : Digit) :
    intersectionSize v w a 0 + (intersectionSize v w a 1 + intersectionSize v w a 2) =
      sectionSize v a := by
  classical
  simpa [intersectionSize,sectionSize,Fin.sum_univ_succ,filter_filter] using
    (card_eq_sum_card_fiberwise (s := (univ : Finset I).filter fun i => v i = a)
      (t := (univ : Finset Digit)) (f := w) (fun _ _ => mem_univ _)).symm

private theorem short_shell (x : Word 4) :
    (pool₄.filter (fun t => hammingDist (word t.val) x ≤ 0)).card ≤ 1 := by
  have hh : ∀ a b c d : Digit, (pool₄.filter (fun t =>
    hammingDist (word t.val) (![a,b,c,d]) ≤ 0)).card ≤ 1 := by decide +kernel
  have he : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using hh (x 0) (x 1) (x 2) (x 3)

private theorem full_slice (x : Word 4) (r : Fin 2) :
    ((univ : Finset (Fin 81)).filter (fun t => hammingDist (word t.val) x ≤ r.val)).card ≤
       1+8*r.val := by
  have hh : ∀ a b c d : Digit, ∀ k : Fin 2, ((univ : Finset (Fin 81)).filter (fun t =>
    hammingDist (word t.val) (![a,b,c,d]) ≤ k.val)).card ≤ 1+8*k.val := by decide +kernel
  have he : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using hh (x 0) (x 1) (x 2) (x 3) r

private theorem count_cover {I X : Type*} [Fintype I] [DecidableEq X]
    (T : Finset X) (p : I → X → Prop) [∀ i, DecidablePred (p i)]
    (h : ∀ x ∈ T, ∃ i, p i x) : T.card ≤ ∑ i, (T.filter (p i)).card := by
  have sub : T ⊆ univ.biUnion (fun i => T.filter (p i)) := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

-- A prefix whose marginal counts sum to at most eight must occur twice.
-- With no such row, the full slice has insufficient covering volume. With
-- exactly one such row, use the distance-three shell about its tail.
private theorem front_pair {I : Type*} [Fintype I] (c : I → Word 6)
    (cover : ∀ w, ∃ i, hammingDist w (c i) ≤ 2) (size : Fintype.card I ≤ 13)
    (a b : Digit) (few : sectionSize (fun i => c i 0) a +
      sectionSize (fun i => Fin.tail (c i) 0) b ≤ 8) :
    2 ≤ intersectionSize (fun i => c i 0) (fun i => Fin.tail (c i) 0) a b := by
  classical
  let L (i : I) := c i 0 = a
  let R (i : I) := Fin.tail (c i) 0 = b
  let tail (i : I) := Fin.tail (Fin.tail (c i))
  let rows := (univ : Finset I).filter (fun i => L i ∧ R i)
  change 2 ≤ rows.card
  change (univ.filter L).card + (univ.filter R).card ≤ 8 at few
  by_contra! hsmall
  have splitdist (i : I) (y : Word 4) :
      hammingDist (Fin.cons a (Fin.cons b y)) (c i) =
      (if L i then 0 else 1)+(if R i then 0 else 1)+hammingDist y (tail i) := by
    rw [hammingDist_eq_tail,Fin.cons_zero,Fin.tail_cons,hammingDist_eq_tail,
        Fin.cons_zero,Fin.tail_cons]
    by_cases h : L i <;> by_cases k : R i <;> simp_all [L,R,tail,eq_comm]
    all_goals omega
  by_cases empty : rows = ∅
  · let test (i : I) (t : Fin 81) := hammingDist (Fin.cons a (Fin.cons b (word t.val))) (c i) ≤ 2
    have cap (i : I) : (univ.filter (test i)).card ≤
        1 + (if L i then 8 else 0) + (if R i then 8 else 0) := by
      have ne : ¬(L i ∧ R i) := fun h => by
        have hi : i ∈ rows := mem_filter.mpr ⟨mem_univ _,h⟩
        simp_all
      have bound (k : Fin 2) (hk : ∀ t, test i t → hammingDist (word t.val) (tail i) ≤ k.val) :
          (univ.filter (test i)).card ≤ 1+8*k.val :=
        (card_le_card (monotone_filter_right _ (fun t _ => hk t))).trans (full_slice _ k)
      by_cases hl : L i <;> by_cases hr : R i
      · exact False.elim (ne ⟨hl,hr⟩)
      · simp [hl,hr]; exact bound 1 (by intro t h; simp [test,splitdist,hl,hr] at h; change _ ≤ 1; omega)
      · simp [hl,hr]; exact bound 1 (by intro t h; simp [test,splitdist,hl,hr] at h; change _ ≤ 1; omega)
      · simp [hl,hr]; exact bound 0 (by intro t h; simpa [test,splitdist,hl,hr] using h)
    have cov := count_cover univ test (fun t _ => cover _)
    have weight := sum_le_sum (s := univ) (fun i _ => cap i)
    simp [sum_add_distrib,Finset.sum_ite] at weight
    simp at cov
    dsimp [L,R] at few weight
    omega
  · have one : rows.card = 1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega
    obtain ⟨anchor,hanchor⟩ := card_eq_one.mp one
    let e (j : Fin 4) := Equiv.swap (0 : Digit) (tail anchor j)
    let g (i : I) (j : Fin 4) := (e j).symm (tail i j)
    let test (i : I) (t : Fin 81) := hammingDist
      (Fin.cons a (Fin.cons b (fun j => e j (word t.val j)))) (c i) ≤ 2
    have cap (i : I) : (pool₄.filter (test i)).card + (if L i ∧ R i then 7 else 0) ≤
        1 + (if L i then 3 else 0) + (if R i then 3 else 0) := by
      have dst (t : Fin 81) (h : test i t) :
          (if L i then 0 else 1)+(if R i then 0 else 1)+hammingDist (word t.val) (g i) ≤ 2 := by
        simpa [test,splitdist,recode_distance,g] using h
      by_cases hl : L i <;> by_cases hr : R i
      · have hi : i = anchor := by
          have h : i ∈ rows := mem_filter.mpr ⟨mem_univ _,hl,hr⟩
          simpa [hanchor] using h
        subst i
        have zero : g anchor = fun _ => 0 := by funext j; simp [g,e]
        have ht : pool₄.filter (test anchor) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro t ht bad
          have h := dst t bad
          have dist := (mem_filter.mp ht).2
          simp [hl,hr,zero] at h
          omega
        simp [ht,hl,hr]
      · simp [hl,hr]
        exact (card_le_card (monotone_filter_right _ (fun t _ h => by
          have := dst t h; simp [hl,hr] at this; omega))).trans (hits₄ (g i))
      · simp [hl,hr]
        exact (card_le_card (monotone_filter_right _ (fun t _ h => by
          have := dst t h; simp [hl,hr] at this; omega))).trans (hits₄ (g i))
      · simp [hl,hr]
        exact (card_le_card (monotone_filter_right _ (fun t _ h => by
          have hh : 2 + hammingDist (word t.val) (g i) ≤ 2 := by
            simpa only [ite_eq_right hl,ite_eq_right hr] using dst t h
          omega))).trans (short_shell (g i))
    have cov := count_cover pool₄ test (fun t _ => cover _)
    have weight := sum_le_sum (s := univ) (fun i _ => cap i)
    have poolcard : pool₄.card = 32 := by decide +kernel
    change (univ.filter (fun i => L i ∧ R i)).card = 1 at one
    simp [sum_add_distrib,Finset.sum_ite] at weight
    dsimp [L,R] at few weight one
    omega

private theorem any_pair {I : Type*} [Fintype I] (c : I → Word 6)
    (cover : ∀ w, ∃ i, hammingDist w (c i) ≤ 2) (size : Fintype.card I ≤ 13)
    {j k : Fin 6} (distinct : j ≠ k) (a b : Digit)
    (few : sectionSize (fun i => c i j) a + sectionSize (fun i => c i k) b ≤ 8) :
    2 ≤ intersectionSize (fun i => c i j) (fun i => c i k) a b := by
  let e₀ := Equiv.swap (0 : Fin 6) j
  have hn : e₀.symm k ≠ 0 := by
    intro h
    have := congrArg e₀ h
    simp [e₀] at this
    exact distinct this.symm
  let e := (Equiv.swap (1 : Fin 6) (e₀.symm k)).trans e₀
  have ej : e 0 = j := by
    change e₀ ((Equiv.swap 1 (e₀.symm k)) 0) = j
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 6) ≠ 1) (Ne.symm hn)]
    exact Equiv.swap_apply_left _ _
  have ek : e 1 = k := by simp [e]
  let f (i : I) (l : Fin 6) := c i (e l)
  have hc : ∀ w, ∃ i, hammingDist w (f i) ≤ 2 := by
    intro w
    obtain ⟨i,hi⟩ := cover (fun j => w (e.symm j))
    exact ⟨i,by rwa [reindex_distance] at hi⟩
  have hfront (i : I) : Fin.tail (f i) 0 = c i k := by change c i (e 1) = c i k; rw [ek]
  simpa only [hfront,f,ej] using front_pair f hc size a b (by simpa only [hfront,f,ej] using few)

/-- Blass and Litsyn's four-coordinate slice count and the resulting column
frequency obstruction for thirteen ternary words of length six. -/
public theorem lower_6_2 : LowerBound 3 6 2 14 := by
  classical
  intro S hS
  by_contra! hsmall
  let col (j : Fin 6) (i : ↥S) : Digit := i.val j
  let m (j : Fin 6) := sectionSize (col j)
  let u (j k : Fin 6) := intersectionSize (col j) (col k)
  have size : Fintype.card ↥S ≤ 13 := by simpa using (show S.card ≤ 13 by omega)
  have cover (w : Word 6) : ∃ i : ↥S, hammingDist w i.val ≤ 2 := by
    obtain ⟨c,hc,hd⟩ := hS w; exact ⟨⟨c,hc⟩,hd⟩
  have pair {j k : Fin 6} (hk : j ≠ k) (a b : Digit) (h : m j a + m k b ≤ 8) :
      2 ≤ u j k a b := any_pair (fun i : ↥S => i.val) cover size hk a b h
  have mc (j : Fin 6) : m j 0 + (m j 1 + m j 2) = Fintype.card ↥S := sum_sections _
  have uc (j k : Fin 6) (a : Digit) : u j k a 0 + (u j k a 1 + u j k a 2) = m j a :=
    sum_intersections _ _ _
  have other (j : Fin 6) : ∃ k : Fin 6, j ≠ k := by fin_cases j <;> decide
  have min₃ (j : Fin 6) (a : Digit) : 3 ≤ m j a := by
    obtain ⟨k,hk⟩ := other j
    have h := mc k; have t := uc j k a
    have p₀ := pair hk a 0; have p₁ := pair hk a 1; have p₂ := pair hk a 2
    omega
  have min₄ (j : Fin 6) (a : Digit) : 4 ≤ m j a := by
    obtain ⟨k,hk⟩ := other j
    have h := mc k; have t := uc j k a
    have p₀ := pair hk a 0; have p₁ := pair hk a 1; have p₂ := pair hk a 2
    have t₀ := min₃ k 0; have t₁ := min₃ k 1; have t₂ := min₃ k 2
    omega
  -- Every class has at least four rows. A five-row class must therefore
  -- meet only the unique large class in each other coordinate.
  have heavy : ∃ a : Digit, 5 ≤ m 0 a := by
    by_contra! none
    have h := mc 0; have h' := mc 1; have t := uc 0 1 0
    have p₀ := pair (j := 0) (k := 1) (by decide) 0 0
    have p₁ := pair (j := 0) (k := 1) (by decide) 0 1
    have p₂ := pair (j := 0) (k := 1) (by decide) 0 2
    have a₀ := none 0; have a₁ := none 1; have a₂ := none 2
    have b₀ := min₄ 1 0; have b₁ := min₄ 1 1; have b₂ := min₄ 1 2
    omega
  obtain ⟨a,ha⟩ := heavy
  have digits : ∀ x : Digit, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have uniqueHeavy (j : Fin 6) (b d : Digit) (hb : 5 ≤ m j b) (hd : 5 ≤ m j d) : b = d := by
    have t := mc j
    have b₀ := min₄ j 0; have b₁ := min₄ j 1; have b₂ := min₄ j 2
    rcases digits b with rfl | rfl | rfl <;> rcases digits d with rfl | rfl | rfl <;> first | rfl | omega
  have allHeavy (i : ↥S) (hi : col 0 i = a) (j : Fin 6) : 5 ≤ m j (col j i) := by
    by_cases hj : j = 0
    · simpa [hj,hi] using ha
    let b := col j i
    have pos : 0 < u j 0 b a := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl,hi⟩⟩
    have t := uc j 0 b; have h := mc 0
    have p₀ := pair hj b 0; have p₁ := pair hj b 1; have p₂ := pair hj b 2
    have a₀ := min₄ 0 0; have a₁ := min₄ 0 1; have a₂ := min₄ 0 2
    change 5 ≤ m j b
    rcases digits a with rfl | rfl | rfl <;> omega
  have tiny : m 0 a ≤ 1 := by
    apply card_le_one.mpr
    intro i hi l hl
    apply Subtype.ext
    funext j
    exact uniqueHeavy j _ _ (allHeavy i (mem_filter.mp hi).2 j) (allHeavy l (mem_filter.mp hl).2 j)
  omega

private abbrev Team := Fin 13
private abbrev Need := Team → ℕ
private def Avoid {n : ℕ} (p : Need) (c : Team → Word n) :=
  ∃ w : Word n, ∀ i, p i ≤ hammingDist w (c i)
private def Balanced {n : ℕ} (c : Team → Word n) :=
  ∀ j a, 4 ≤ sectionSize (fun i => c i j) a

private theorem count_succ_level (p : Need) (k : ℕ) :
    count p (k+1) + level p k = count p k := by
  let upper := univ.filter (fun i => k+1 ≤ p i)
  let tied := univ.filter (fun i => p i = k)
  have he : upper ∪ tied = univ.filter (fun i => k ≤ p i) := by
    ext i; simp [upper,tied]; omega
  have hd : Disjoint upper tied := by
    rw [disjoint_left]
    intro i hi ht
    simp [upper] at hi; simp [tied] at ht; omega
  exact (card_union_of_disjoint hd).symm.trans (congrArg Finset.card he)

private theorem bounded_count (p : Need) (k : ℕ) : count p k ≤ 13 :=
  (card_le_card (filter_subset _ _)).trans (by decide)

private theorem zero_count (p : Need) (k : ℕ) (h : ∀ i, p i ≤ k) : count p (k+1) = 0 := by
  simp only [count,card_eq_zero,filter_eq_empty_iff]
  intro i _; have := h i; omega

private theorem two_frequencies (p : Need) (v : Team → Digit) (a : Digit) {k l : ℕ} (ne : k ≠ l) :
    freq p v k a + freq p v l a ≤ sectionSize v a := by
  let f (z : ℕ) := (univ.filter (fun i => p i = z)).filter (fun i => v i = a)
  have dis : Disjoint (f k) (f l) := by
    rw [disjoint_left]; intro i h t
    simp [f] at h t; exact ne (h.1.symm.trans t.1)
  have sub : f k ∪ f l ⊆ univ.filter (fun i => v i = a) := by
    intro i hi; rcases mem_union.mp hi with h | h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  exact (card_union_of_disjoint dis).symm.le.trans (card_le_card sub)

private theorem avoid_front {n : ℕ} (p : Need) (c : Team → Word (n+1)) (a : Digit)
    (h : Avoid (residual p (fun i => c i 0) a) (fun i => Fin.tail (c i))) : Avoid p c := by
  obtain ⟨w,hw⟩ := h
  refine ⟨Fin.cons a w,fun i => ?_⟩
  have hh := hw i
  rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons]
  by_cases he : c i 0 = a
  · simpa [residual,he] using hh
  · simp [residual,he,Ne.symm he] at hh ⊢
    omega

-- At four coordinates, use all 81 suffixes or the 32-word shell around
-- the unique center requiring distance three.
private theorem avoid_four (c : Team → Word 4) (p : Need) (top : ∀ i, p i ≤ 3)
    (profile : (count p 3 = 0 ∧ count p 2 ≤ 8) ∨ (count p 3 = 1 ∧ count p 2 ≤ 7)) :
    Avoid p c := by
  classical
  by_contra none
  change ¬(∃ w, ∀ i, p i ≤ hammingDist w (c i)) at none
  push Not at none
  have indicator (k v : ℕ) : (∑ i : Team, if k ≤ p i then v else 0) = count p k * v := by
    simp [count,Finset.sum_ite]
  rcases profile with ⟨empty,h₂⟩ | ⟨one,h₂⟩
  · have small (i : Team) : p i ≤ 2 := by
      by_contra! h
      have pos : 0 < count p 3 := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      omega
    let bad (i : Team) (t : Fin 81) := hammingDist (word t.val) (c i) < p i
    have cap (i : Team) : (univ.filter (bad i)).card ≤ 1 + (if 2 ≤ p i then 8 else 0) := by
      have hi := small i
      by_cases h : 2 ≤ p i
      · simp [h]; apply (card_le_card _).trans (full_slice (c i) 1)
        apply monotone_filter_right; intro t _ ht; change hammingDist _ _ < p i at ht; change _ ≤ 1; omega
      · simp [h]; apply (card_le_card _).trans (full_slice (c i) 0)
        apply monotone_filter_right; intro t _ ht; change hammingDist _ _ < p i at ht; change _ ≤ 0; omega
    have total := count_cover univ bad (fun t _ => none _)
    have weight := sum_le_sum (s := univ) (fun i _ => cap i)
    simp only [sum_add_distrib,indicator,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at weight
    simp at total; omega
  · obtain ⟨anchor,hs⟩ := card_eq_one.mp one
    let e (j : Fin 4) := Equiv.swap (0 : Digit) (c anchor j)
    let g (i : Team) (j : Fin 4) := (e j).symm (c i j)
    let bad (i : Team) (t : Fin 81) := hammingDist (word t.val) (g i) < p i
    have cap (i : Team) : (pool₄.filter (bad i)).card + (if 3 ≤ p i then 4 else 0) ≤
        1 + (if 2 ≤ p i then 3 else 0) := by
      by_cases hi : 3 ≤ p i
      · have hai : i = anchor := by
          have h : i ∈ (univ.filter (fun k => 3 ≤ p k)) := mem_filter.mpr ⟨mem_univ _,hi⟩
          simpa [hs] using h
        subst i
        have hg : g anchor = fun _ => 0 := by funext j; simp [g,e]
        have nohit : pool₄.filter (bad anchor) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro t ht bad'
          have d := (mem_filter.mp ht).2
          have h := top anchor
          change hammingDist (word t.val) (g anchor) < p anchor at bad'
          rw [hg] at bad'; omega
        simp [nohit,hi,show 2 ≤ p anchor by omega]
      · by_cases h : 2 ≤ p i
        · simp [hi,h]; apply (card_le_card _).trans (hits₄ (g i))
          apply monotone_filter_right; intro t _ ht; change hammingDist _ _ < p i at ht; omega
        · simp [hi,h]; apply (card_le_card _).trans (short_shell (g i))
          apply monotone_filter_right; intro t _ ht; change hammingDist _ _ < p i at ht; omega
    have total := count_cover pool₄ bad (fun t _ => by
      obtain ⟨i,hi⟩ := none (fun j => e j (word t.val j))
      exact ⟨i,by simpa [bad,g,recode_distance] using hi⟩)
    have weight := sum_le_sum (s := univ) (fun i _ => cap i)
    have poolcard : pool₄.card = 32 := by decide +kernel
    simp only [sum_add_distrib,indicator,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at weight
    omega

private theorem max_of_zero (p : Need) (k : ℕ) (zero : count p (k+1) = 0) : ∀ i, p i ≤ k := by
  intro i
  by_contra! h
  have pos : 0 < count p (k+1) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  omega

-- At each following stage we need only the number of rows at or above
-- each distance requirement, and the frequencies in the chosen column.
private theorem avoid_five (p : Need) (c : Team → Word 5) (top : ∀ i, p i ≤ 3)
    (profile : count p 3 ≤ 3 ∨ (count p 3 ≤ 4 ∧ count p 2 ≤ 8)) : Avoid p c := by
  let v (i : Team) := c i 0
  let x := freq p v 3
  let y := freq p v 2
  have zero : count p 4 = 0 := zero_count p 3 top
  have sx : x 0 + (x 1 + x 2) = count p 3 := by
    have e : count p 4 + level p 3 = count p 3 := count_succ_level p 3; have f := sum_freq p v 3; dsimp [x]; omega
  have sy : y 0 + (y 1 + y 2) + count p 3 = count p 2 := by
    have e : count p 3 + level p 2 = count p 2 := count_succ_level p 2; have f := sum_freq p v 2; dsimp [y]; omega
  have size := bounded_count p 2
  have pick : ∃ a : Digit, (x a = 0 ∧ count p 3 + y a ≤ 8) ∨ (x a = 1 ∧ count p 3 + y a ≤ 7) := by
    by_contra! h
    have h₀ := h 0; have h₁ := h 1; have h₂ := h 2; omega
  obtain ⟨a,ha⟩ := pick
  apply avoid_front p c a
  apply avoid_four _ (residual p v a) (fun i => (Nat.sub_le ..).trans (top i))
  have eq₃ : count (residual p v a) 3 = x a := by
    rw [residual_count p v a 2,zero,zero_add]
  have eq₂ : count (residual p v a) 2 = count p 3 + y a := residual_count p v a 1
  simpa only [← eq₃,← eq₂] using ha

private theorem avoid_six_flat (c : Team → Word 6) (p : Need) (top : ∀ i, p i ≤ 3) : Avoid p c := by
  classical
  by_contra none
  change ¬(∃ w, ∀ i, p i ≤ hammingDist w (c i)) at none
  push Not at none
  have hc : IsCovering 2 (univ.image c) := by
    intro w
    obtain ⟨i,hi⟩ := none w
    exact ⟨c i,mem_image_of_mem _ (mem_univ _),by have := top i; omega⟩
  have hh := (lower_6_2 _ hc).trans card_image_le
  simp at hh

private theorem avoid_six_profile (p : Need) (c : Team → Word 6) (top : ∀ i, p i ≤ 4)
    (one : count p 4 ≤ 1) (profile : count p 3 ≤ 6 ∨ (count p 3 ≤ 7 ∧ Balanced c)) : Avoid p c := by
  by_cases flat : count p 4 = 0
  · exact avoid_six_flat c p (max_of_zero p 3 flat)
  let v (i : Team) := c i 0
  let x := freq p v 4
  let y := freq p v 3
  let z := freq p v 2
  have zero : count p 5 = 0 := zero_count p 4 top
  have sx : x 0 + (x 1 + x 2) = 1 := by
    have e : count p 5 + level p 4 = count p 4 := count_succ_level p 4; have f := sum_freq p v 4; dsimp [x]; omega
  have sy : y 0 + (y 1 + y 2) + 1 = count p 3 := by
    have e : count p 4 + level p 3 = count p 3 := count_succ_level p 3; have f := sum_freq p v 3; dsimp [y]; omega
  have pick : ∃ a : Digit, x a = 0 ∧ (y a ≤ 2 ∨ (y a ≤ 3 ∧ count p 3 + z a ≤ 8)) := by
    by_contra! h
    have h₀ := h 0; have h₁ := h 1; have h₂ := h 2
    rcases profile with low | ⟨low,balanced⟩
    · omega
    · let m := sectionSize v
      have total : m 0 + (m 1 + m 2) = 13 := sum_sections v
      have m₀ : 4 ≤ m 0 := balanced 0 0
      have m₁ : 4 ≤ m 1 := balanced 0 1
      have m₂ : 4 ≤ m 2 := balanced 0 2
      have cap (a : Digit) : y a + z a ≤ m a := two_frequencies _ _ _ (by decide)
      have c₀ := cap 0; have c₁ := cap 1; have c₂ := cap 2; omega
  obtain ⟨a,hx,hy⟩ := pick
  let q := residual p v a
  have q₄ : count q 4 = 0 := by rw [residual_count p v a 3,zero,zero_add]; exact hx
  have q₃ : count q 3 = count p 4 + y a := residual_count p v a 2
  have q₂ : count q 2 = count p 3 + z a := residual_count p v a 1
  apply avoid_front p c a
  apply avoid_five q _ (max_of_zero q 3 q₄)
  omega

private theorem avoid_seven (p : Need) (c : Team → Word 7) (top : ∀ i, p i ≤ 4)
    (profile : count p 4 ≤ 3 ∨ (count p 4 ≤ 4 ∧ Balanced c)) : Avoid p c := by
  let v (i : Team) := c i 0
  let x := freq p v 4
  let y := freq p v 3
  have zero : count p 5 = 0 := zero_count p 4 top
  have sx : x 0 + (x 1 + x 2) = count p 4 := by
    have e : count p 5 + level p 4 = count p 4 := count_succ_level p 4; have f := sum_freq p v 4; dsimp [x]; omega
  have sy : y 0 + (y 1 + y 2) + count p 4 ≤ 13 := by
    have e : count p 4 + level p 3 = count p 3 := count_succ_level p 3; have f := sum_freq p v 3; have b := bounded_count p 3; dsimp [y]; omega
  have pick : ∃ a : Digit, x a = 0 ∨ (x a = 1 ∧ (count p 4 + y a ≤ 6 ∨
      (count p 4 + y a ≤ 7 ∧ Balanced c))) := by
    rcases profile with low | ⟨low,balanced⟩
    · have choice : ∃ a : Digit, x a = 0 ∨ (x a = 1 ∧ count p 4 + y a ≤ 6) := by
        by_contra! h
        have h₀ := h 0; have h₁ := h 1; have h₂ := h 2; omega
      obtain ⟨a,ha | ⟨ha,hb⟩⟩ := choice
      · exact ⟨a,Or.inl ha⟩
      · exact ⟨a,Or.inr ⟨ha,Or.inl hb⟩⟩
    · let m := sectionSize v
      have total : m 0 + (m 1 + m 2) = 13 := sum_sections v
      have m₀ : 4 ≤ m 0 := balanced 0 0
      have m₁ : 4 ≤ m 1 := balanced 0 1
      have m₂ : 4 ≤ m 2 := balanced 0 2
      have cap (a : Digit) : x a + y a ≤ m a := two_frequencies _ _ _ (by decide)
      have c₀ := cap 0; have c₁ := cap 1; have c₂ := cap 2
      have choice : ∃ a : Digit, x a = 0 ∨ (x a = 1 ∧ count p 4 + y a ≤ 7) := by
        by_contra! h
        have h₀ := h 0; have h₁ := h 1; have h₂ := h 2; omega
      obtain ⟨a,ha | ⟨ha,hb⟩⟩ := choice
      · exact ⟨a,Or.inl ha⟩
      · exact ⟨a,Or.inr ⟨ha,Or.inr ⟨hb,balanced⟩⟩⟩
  obtain ⟨a,ha⟩ := pick
  let q := residual p v a
  have q₄ : count q 4 = x a := by rw [residual_count p v a 3,zero,zero_add]
  have q₃ : count q 3 = count p 4 + y a := residual_count p v a 2
  apply avoid_front p c a
  rcases ha with flat | ⟨hx,hy⟩
  · exact avoid_six_flat _ q (max_of_zero q 3 (q₄.trans flat))
  · apply avoid_six_profile q _ (fun i => (Nat.sub_le ..).trans (top i)) (by omega)
    rcases hy with h | ⟨h,hh⟩
    · exact Or.inl (q₃ ▸ h)
    · exact Or.inr ⟨q₃ ▸ h,fun j b => hh j.succ b⟩

-- An unbalanced column can be moved to the front. If every column is
-- balanced, the stronger frequency condition persists after deleting one.
private theorem avoid_eight (c : Team → Word 8) : Avoid (fun _ => 4) c := by
  let p : Need := fun _ => 4
  have front (f : Team → Word 8) (a : Digit)
      (h : sectionSize (fun i => f i 0) a ≤ 3 ∨ (sectionSize (fun i => f i 0) a ≤ 4 ∧ Balanced f)) :
      Avoid p f := by
    let v (i : Team) := f i 0
    let q := residual p v a
    have hc : count q 4 = sectionSize v a := by
      rw [residual_count p v a 3]
      simp [p,count,freq,sectionSize]
    apply avoid_front p f a
    apply avoid_seven q _ (fun i => Nat.sub_le ..)
    rcases h with lo | ⟨lo,bal⟩
    · exact Or.inl (hc ▸ lo)
    · exact Or.inr ⟨hc ▸ lo,fun j b => bal j.succ b⟩
  by_cases bal : Balanced c
  · have total := sum_sections (fun i => c i 0)
    have h : ∃ a, sectionSize (fun i => c i 0) a ≤ 4 := by
      by_contra! none
      have h₀ := none 0; have h₁ := none 1; have h₂ := none 2
      simp at total; omega
    obtain ⟨a,ha⟩ := h
    exact front c a (Or.inr ⟨ha,bal⟩)
  · change ¬ (∀ j a, 4 ≤ sectionSize (fun i => c i j) a) at bal
    push Not at bal
    obtain ⟨j,a,ha⟩ := bal
    let e := Equiv.swap (0 : Fin 8) j
    let f (i : Team) (k : Fin 8) := c i (e k)
    obtain ⟨w,hw⟩ := front f a (Or.inl (by simpa [f,e] using (show sectionSize (fun i => c i j) a ≤ 3 by omega)))
    exact ⟨fun k => w (e.symm k),fun i => by rw [reindex_distance]; exact hw i⟩

/-- Blass and Litsyn (1998), Theorem 4. -/
public theorem lower_8_3 : LowerBound 3 8 3 14 := by
  classical
  intro S hS
  by_contra! small
  have hc : Fintype.card ↥S ≤ Fintype.card Team := by simpa using (show S.card ≤ 13 by omega)
  obtain ⟨u,hu,_⟩ := hS (fun _ => 0)
  let _ : Nonempty ↥S := ⟨⟨u,hu⟩⟩
  let ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨w,hw⟩ := avoid_eight (fun i => (Function.invFun emb i).val)
  obtain ⟨c,hs,hd⟩ := hS w
  have hh := hw (emb ⟨c,hs⟩)
  change 4 ≤ hammingDist w ((Function.invFun emb (emb ⟨c,hs⟩)).val) at hh
  rw [Function.leftInverse_invFun emb.injective] at hh
  change 4 ≤ hammingDist w c at hh
  omega

end LeapsInBounds.Proofs.TernaryCoveringBlassLitsyn
