module

public import LeapsInBounds.Proofs.BookRamseyMore.Lower
public import LeapsInBounds.Proofs.BookRamseyMore.RayTwoPart0
public import LeapsInBounds.Proofs.BookRamseyMore.RayTwoPart1
public import LeapsInBounds.Proofs.BookRamseyMore.RayTwoPart2
public import LeapsInBounds.Proofs.BookRamseyMore.RayTwoPart3

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey

theorem excludeTwo {N : ℕ} {r : ℤ} {b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayTwo N r b u v) (hn : 6 ≤ N) : False := by
  have all : Balanced (freq A 6 S5_6) u v (pairPlus (pairPlus pairTwo_0 pairTwo_1) (pairPlus pairTwo_2 pairTwo_3)) :=
    (Balanced.add (Balanced.add (balTwo_0 h q)
    (balTwo_1 h q (by omega)))
    (Balanced.add (balTwo_2 h q (by omega))
    (balTwo_3 h q (by omega))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h hn
  apply Balanced.impossible (d:=S5_6.length) all q.pos q.nn (freq_nn A _ _)
    (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel
  · decide +kernel

theorem upperTwo (m s : ℕ) (hs : 19 ≤ s)
    (bound : 1 * m + 0 ≤ 0 * s + 2) :
    UpperBound m s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=((m:ℤ)-1)) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  refine excludeTwo h (u:=1) (v:=(s:ℤ)-19) ?_ (by omega)
  constructor <;> (try simp only [rayTwo]) <;> omega

theorem upper_2_19 : UpperBound 2 19 41 :=
  upperTwo 2 19 (by decide) (by decide)

theorem upper_2_20 : UpperBound 2 20 43 :=
  upperTwo 2 20 (by decide) (by decide)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
