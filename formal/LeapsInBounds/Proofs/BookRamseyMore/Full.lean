module

public import LeapsInBounds.Proofs.BookRamseyMore.Atlas

@[expose] public section

/-! A table retaining every extension is valid at every red cap. -/
namespace LeapsInBounds.Proofs.BookRamseyMore.Flags

def fullCheck (t : ℕ) (xs ys : List ℕ) (es : List (List ℕ)) (start len : ℕ) :=
  loop (fun j => loop (fun x =>
    let q := move es (start+j) x
    decide (index q ≠ 0) && test t 0 (get xs (start+j)) x ys q) (2^t)) len

theorem fullCheck_use {t : ℕ} {r : ℤ} {xs ys : List ℕ} {es : List (List ℕ)}
    {start len : ℕ} (ok : fullCheck t xs ys es start len = true) {i : ℕ} (lo : start ≤ i)
    (hi : i < start+len) {x : ℕ} (hx : x < 2^t) :
    test t r (get xs i) x ys (move es i x) = true := by
  have a := loop_get ok (i:=i-start) (by omega)
  rw [Nat.add_sub_of_le lo] at a
  obtain ⟨nz,h⟩ := Bool.and_eq_true _ _ |>.mp (loop_get a hx)
  have nn := of_decide_eq_true nz
  simp only [test,ite_eq_right nn] at h ⊢
  exact h

end LeapsInBounds.Proofs.BookRamseyMore.Flags
