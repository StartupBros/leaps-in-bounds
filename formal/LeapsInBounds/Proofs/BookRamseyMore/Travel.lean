module

public import LeapsInBounds.Proofs.BookRamseyMore.Rays

@[expose] public section

/-! Follow a sequence of insertions, composing the permutations recorded
by the verified tables. Zero is an absorbing state for forbidden shapes. -/

open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
variable {N t : ℕ} {A : Mat N} {r b : ℤ}
  {xs ys zs : List ℕ} {es fs : List (List ℕ)} {q x y : ℕ}

def packOrder : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | t+1, f => f 0 + 16 * packOrder t (fun j => f (j+1))

theorem packOrder_ok {f : ℕ → ℕ} (small : ∀ i < t, f i < 16) {i : ℕ} (hi : i < t) :
    digit (packOrder t f) i = f i := by
  induction t generalizing f i with
  | zero => omega
  | succ t ih =>
    have a := small 0 (by omega)
    cases i with
    | zero => simp only [digit,packOrder,pow_zero,Nat.div_one]; omega
    | succ i =>
      have g : (f 0 + 16 * packOrder t (fun j => f (j+1))) / 16 =
          packOrder t (fun j => f (j+1)) := by omega
      rw [digit,packOrder,pow_succ',←Nat.div_div_eq_div_mul,g]
      exact ih (f:=fun j => f (j+1)) (fun j hj => small _ (by omega)) (by omega : i < t)

structure Match (H G : Mat t) (p : ℕ) : Prop where
  bounded : ∀ i : Fin t, digit p i < t
  inj : ∀ i j : Fin t, digit p i = digit p j → i = j
  eq : ∀ i j : Fin t, H ⟨digit p i, bounded i⟩ ⟨digit p j, bounded j⟩ = G i j

variable {H G K : Mat t} {p l : ℕ}

theorem Match.count_eq (e : Match H G p) : count A H = count A G := by
  exact rename (fun i => ⟨digit p i,e.bounded i⟩)
    (fun i j h => e.inj i j (congrArg Fin.val h)) e.eq

def joinCode (t p l : ℕ) :=
  packOrder t fun i => digit p (digit l i)

theorem Match.trans (e : Match H G p) (f : Match G K l) (lt : t ≤ 16) :
    Match H K (joinCode t p l) := by
  let a (i : Fin t) : Fin t := ⟨digit l i, f.bounded i⟩
  have b (i : Fin t) : digit (joinCode t p l) i = digit p (a i) :=
    packOrder_ok (f:=fun i => digit p (digit l i))
      (fun j hj => (e.bounded (a ⟨j,hj⟩)).trans_le lt) i.isLt
  refine ⟨fun i => (b i).symm ▸ e.bounded (a i),?_,?_⟩
  · intro i j eq
    rw [b,b] at eq
    exact f.inj i j (congrArg Fin.val (e.inj _ _ eq))
  intro i j
  convert (e.eq (a i) (a j)).trans (f.eq i j) using 2
  · exact Fin.ext (b i)
  · exact Fin.ext (b j)

def extendCode (t p : ℕ) := packOrder (t+1) fun i => if i=0 then 0 else digit p (i-1)+1

theorem Match.up (e : Match H G p) (lt : t < 16) (x : ℕ) :
    Match (ins H x) (ins G (shuffle t p x)) (extendCode t p) := by
  let f (i : Fin t) : Fin t := ⟨digit p i,e.bounded i⟩
  let a : Fin (t+1) → Fin (t+1) := Fin.cons 0 (fun i => (f i).succ)
  have small (i : ℕ) (hi : i < t+1) :
      (if i=0 then 0 else digit p (i-1)+1) < 16 := by
    split
    · decide
    have zz : digit p (i-1) < t := e.bounded ⟨i-1,by omega⟩
    omega
  have d (i : Fin (t+1)) : digit (extendCode t p) i = (a i).val := by
    unfold extendCode
    rw [packOrder_ok small i.isLt]
    cases i using Fin.cases <;> simp [a,f]
  have inj : Function.Injective a := by
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp [a] at eq
      exact (Fin.succ_ne_zero _ eq.symm).elim
    · simp [a] at eq
    · rename_i i j
      have hh : f i = f j := Fin.succ_injective _ (by simpa [a] using eq)
      exact congrArg Fin.succ (e.inj i j (congrArg Fin.val hh))
  have rel (i j : Fin (t+1)) : ins H x (a i) (a j) = ins G (shuffle t p x) i j := by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [a,ins,Fin.cons_zero,Fin.cons_succ,(shuffle_spec t p x).2]
    · rfl
    · rfl
    exact e.eq _ _
  refine ⟨fun i => (d i).symm ▸ (a i).isLt,?_,?_⟩
  · intro i j eq
    rw [d,d] at eq
    exact inj (Fin.ext eq)
  intro i j
  convert rel i j using 2
  · exact Fin.ext (d i)
  · exact Fin.ext (d j)

def Seen (A : Mat N) (H : Mat t) (xs : List ℕ) (q : ℕ) :=
  if index q = 0 then count A H = 0 else
    index q ≤ xs.length ∧ Match H (matrix t (target xs q)) (permCode q)

theorem seen_first (h : Avoiding r b A) (v : valid t r xs ys es)
    {i : ℕ} (hi : i < xs.length) (hx : x < 2^t) :
    Seen A (ins (matrix t (get xs i)) x) ys (move es i x) := by
  have ok := v i hi x hx
  have e := test_eq h ok
  unfold Seen
  split
  · next no => simpa [freq,no] using e.2
  · next nz =>
    simp only [test,ite_eq_right nz,Bool.and_eq_true] at ok
    have o := iso_ok ok.2
    exact ⟨e.1,o.bounded,o.inj,fun i j => by rw [←raw_eq]; exact o.eq i j⟩

theorem Seen.count_eq (v : Seen A H xs q) : count A H = freq A t xs (index q) := by
  unfold Seen at v
  unfold freq
  split at v <;> rename_i h
  · exact (ite_eq_left h).symm ▸ v
  rw [ite_eq_right h]
  exact v.2.count_eq

def recode (t q z : ℕ) :=
  index z + 65536 * joinCode (t+1) (extendCode t (permCode q)) (permCode z)

theorem recode_idx (t q z : ℕ) : index (recode t q z) = index z := by
  unfold recode index; omega
theorem recode_perm (t q z : ℕ) : permCode (recode t q z) =
    joinCode (t+1) (extendCode t (permCode q)) (permCode z) := by
  simp only [permCode,recode,index]; omega

def advance (t : ℕ) (es : List (List ℕ)) (q x : ℕ) :=
  if index q = 0 then 0 else
    recode t q (move es (index q-1) (shuffle t (permCode q) x))

theorem Seen.advance (v : Seen A H xs q) (h : Avoiding r b A) (u : valid t r xs ys es)
    (lt : t < 16) (hx : x < 2^t) :
    Seen A (ins H x) ys (Flags.advance t es q x) := by
  unfold Flags.advance
  by_cases no : index q = 0
  · rw [ite_eq_left no]
    rw [Seen,ite_eq_left no] at v
    simpa [Seen,index] using count_zero_next h v x hx
  rw [ite_eq_right no]
  rw [Seen,ite_eq_right no] at v
  have a := v.2.up lt x
  have w := seen_first h u (i:=index q-1) (by omega) (shuffle_spec t (permCode q) x).1
  unfold Seen at w ⊢
  rw [recode_idx,recode_perm]
  split at w <;> rename_i e
  · rw [ite_eq_left e]
    exact (a.count_eq (A:=A)).trans w
  rw [ite_eq_right e]
  unfold target
  rw [recode_idx]
  exact ⟨w.1,a.trans w.2 lt⟩

theorem Seen.last (v : Seen A H xs q) (h : Avoiding r b A) (u : valid t r xs ys es)
    (lt : t < 16) (hx : x < 2^t) :
    count A (ins H x) = freq A (t+1) ys
      (if index q=0 then 0 else index (move es (index q-1) (shuffle t (permCode q) x))) := by
  rw [(v.advance h u lt hx).count_eq]
  rw [Flags.advance]
  by_cases no : index q=0
  · rw [ite_eq_left no,ite_eq_left no]
    rfl
  rw [ite_eq_right no,ite_eq_right no,recode_idx]

end LeapsInBounds.Proofs.BookRamseyMore.Flags
