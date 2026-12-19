module

public import LeapsInBounds.Proofs.BookRamseyMore.Four

@[expose] public section

/-! Integer counts of induced labelled subgraphs. A new vertex is
inserted at position zero. Its neighbours in the old graph are
specified by a mask, with the old vertex 0 at the low bit. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

abbrev Mat (t : ℕ) := Fin t → Fin t → ℤ

def cell (x i : ℕ) : ℤ := ((x / 2^i % 2 : ℕ) : ℤ)
def encode : (t : ℕ) → (Fin t → ℤ) → ℕ
  | 0,_ => 0
  | t+1,f => (f 0).toNat + 2 * encode t (fun i => f i.succ)

variable {N t : ℕ} {A : Mat N} {r b : ℤ}

theorem cell_succ (x i : ℕ) : cell x (i+1) = cell (x/2) i := by
  unfold cell
  rw [Nat.div_div_eq_div_mul,pow_succ']

theorem encode_spec {f : Fin t → ℤ} (h : ∀ i, f i = 0 ∨ f i = 1) :
    encode t f < 2^t ∧ ∀ i : Fin t, cell (encode t f) i = f i := by
  induction t with
  | zero => exact ⟨by simp [encode],fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨lim,e⟩ := ih (f:=fun i => f i.succ) fun i => h i.succ
    have val := h 0
    rw [encode]
    refine ⟨by rw [pow_succ]; omega,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.val_zero,cell,pow_zero,Nat.div_one]; omega
    | succ i =>
      rw [Fin.val_succ,cell_succ,show ((f 0).toNat + 2*encode t (fun i => f i.succ))/2 =
          encode t (fun i => f i.succ) by omega]
      exact e i

theorem encode_cell {x : ℕ} (h : x < 2^t) :
    encode t (fun i => cell x i.val) = x := by
  induction t generalizing x with
  | zero => simp [encode] at *; omega
  | succ t ih =>
    rw [pow_succ] at h
    simp only [encode,Fin.val_succ,cell_succ,ih (x:=x/2) (by omega),Fin.val_zero]
    unfold cell
    simp only [pow_zero,Nat.div_one,Int.toNat_natCast]
    omega

def ins (H : Mat t) (m : ℕ) : Mat (t+1) :=
  Fin.cons (Fin.cons 0 (fun j => cell m j.val))
    (fun i => Fin.cons (cell m i.val) (H i))

def extend (x : Fin N) (u : Fin t → Fin N) : Fin (t+1) → Fin N := Fin.cons x u

def Fits (A : Mat N) (H : Mat t) (u : Fin t → Fin N) : Prop :=
  Function.Injective u ∧ ∀ i j, A (u i) (u j) = H i j

def spare (u : Fin t → Fin N) := univ \ univ.image u
def mask (A : Mat N) (u : Fin t → Fin N) (x : Fin N) := encode t (fun i => A x (u i))

theorem spare_mem {x : Fin N} {u : Fin t → Fin N} :
    x ∈ spare u ↔ x ∉ Set.range u := by simp [spare, Set.mem_range]

theorem spare_card {u : Fin t → Fin N} (h : Function.Injective u) :
    ((spare u).card:ℤ) = (N:ℤ)-t := by
  have sz : t ≤ N := by simpa using Fintype.card_le_of_injective u h
  simp only [spare,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ h,card_univ,
    Fintype.card_fin]
  omega

theorem spare_cons (u : Fin t → Fin N) (x : Fin N) : spare (extend x u) = (spare u).erase x := by
  ext y
  simp only [spare_mem,mem_erase,Set.mem_range,not_exists]
  constructor
  · intro e
    exact ⟨fun z => e 0 (by simp [extend,z]),fun i hi => e i.succ (by simpa [extend] using hi)⟩
  · rintro ⟨ne,h⟩ i
    cases i using Fin.cases with
    | zero => simpa [extend] using Ne.symm ne
    | succ i => simpa [extend] using h i

theorem mask_spec (h : Avoiding r b A) (u : Fin t → Fin N) (x : Fin N) :
    mask A u x < 2^t ∧ ∀ i : Fin t, cell (mask A u x) i = A x (u i) :=
  encode_spec (f:=fun i => A x (u i)) (fun i => h.binary x (u i))

theorem mask_cons (h : Avoiding r b A) (u : Fin t → Fin N) (x y : Fin N) :
    mask A (extend x u) y / 2 = mask A u y := by
  have e := h.binary y x
  simp only [mask, encode,extend,Fin.cons_zero,Fin.cons_succ]
  omega

theorem fits_ins (h : Avoiding r b A) (H : Mat t) (u : Fin t → Fin N)
    (x : Fin N) (m : ℕ) (hm : m < 2^t) :
    Fits A (ins H m) (extend x u) ↔ Fits A H u ∧ x ∈ spare u ∧ mask A u x = m := by
  simp only [Fits,extend,Fin.cons_injective_iff,spare_mem]
  constructor
  · rintro ⟨⟨hx,hu⟩,e⟩
    refine ⟨⟨hu,fun i j => ?_⟩,hx,?_⟩
    · simpa [ins] using e i.succ j.succ
    · have eq (i : Fin t) : A x (u i) = cell m i := by simpa [ins] using e 0 i.succ
      simp only [mask,eq,encode_cell hm]
  · rintro ⟨⟨hu,e⟩,hx,rfl⟩
    refine ⟨⟨hx,hu⟩,fun i j => ?_⟩
    have he := (mask_spec h u x).2
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [ins,h.loopless,e,he]
    rw [h.symm]

open scoped Classical in
noncomputable def select (A : Mat N) (H : Mat t) (f : (Fin t → Fin N) → ℤ) : ℤ :=
  ∑ u, if Fits A H u then f u else 0

noncomputable def count (A : Mat N) (H : Mat t) : ℤ := select A H (fun _ => 1)

theorem select_nn {H : Mat t} {f : (Fin t → Fin N) → ℤ}
    (h : ∀ u, Fits A H u → 0 ≤ f u) : 0 ≤ select A H f := by
  unfold select
  exact sum_nonneg fun u _ => by split <;> simp_all

theorem count_nn (A : Mat N) (H : Mat t) : 0 ≤ count A H :=
  select_nn (fun _ _ => by decide)

theorem count_empty (A : Mat N) (H : Mat 0) : count A H = 1 := by
  have hu (u : Fin 0 → Fin N) : Fits A H u :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  simp [count, select,hu]

theorem rename {H K : Mat t} (p : Fin t → Fin t) (hp : Function.Injective p)
    (e : ∀ i j, H (p i) (p j) = K i j) : count A H = count A K := by
  classical
  have bp := (Fintype.bijective_iff_injective_and_card p).mpr ⟨hp,rfl⟩
  let eqv := Equiv.ofBijective p bp
  unfold count select
  refine Fintype.sum_equiv (Equiv.arrowCongr eqv.symm (Equiv.refl _)) _ _ ?_
  intro u
  have spec : Fits A H u ↔ Fits A K (u ∘ p) := by
    constructor
    · rintro ⟨inj,he⟩
      exact ⟨inj.comp hp,fun i j => (he _ _).trans (e i j)⟩
    · rintro ⟨inj,hk⟩
      constructor
      · intro i j
        obtain ⟨i,rfl⟩ := bp.2 i
        obtain ⟨j,rfl⟩ := bp.2 j
        exact fun a => congrArg p (inj (a : (u ∘ p) i = (u ∘ p) j))
      · intro i j
        obtain ⟨i,rfl⟩ := bp.2 i
        obtain ⟨j,rfl⟩ := bp.2 j
        exact (hk i j).trans (e i j).symm
  rw [if_congr spec rfl rfl]
  rfl

theorem expand (h : Avoiding r b A) (H : Mat t)
    (f : ℕ → (Fin (t+1) → Fin N) → ℤ) :
    (∑ m ∈ range (2^t), select A (ins H m) (f m)) =
      select A H fun u => ∑ x ∈ spare u, f (mask A u x) (extend x u) := by
  classical
  unfold select
  rw [sum_comm, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin N)),
    Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro u _
  change (∑ x, ∑ m ∈ range (2^t), if Fits A (ins H m) (extend x u) then f m (extend x u) else 0) = _
  have step : (if Fits A H u then ∑ x ∈ spare u, f (mask A u x) (extend x u) else 0) =
      ∑ x, if Fits A H u ∧ x ∈ spare u then f (mask A u x) (extend x u) else 0 := by
    by_cases ok : Fits A H u
    · simp [ok]
    simp [ok]
  rw [step]
  refine sum_congr rfl fun x _ => ?_
  have hm := (mask_spec h u x).1
  change (∑ m ∈ range (2^t), if Fits A (ins H m) (extend x u) then f m (extend x u) else 0) = _
  rw [sum_eq_single (mask A u x)]
  · rw [fits_ins h H u x _ hm]
    simp
  · intro j hj ne
    rw [fits_ins h H u x j (mem_range.mp hj)]
    simp [Ne.symm ne]
  · simp [hm]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
