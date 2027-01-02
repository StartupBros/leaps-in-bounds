module

public import LeapsInBounds.Proofs.SchurFromRamsey

/-!
# Schur upper bounds that follow from `R_4(3) ≤ 60`

**Everything in this file is conditional.** The theorems take `R_4(3) ≤ 60` as an
explicit hypothesis `h : MulticolorRamsey.UpperBound 4 60`. That bound is a
published result which is not formalized here (its proof rests on 296,081 SAT
computations):

> M. Tatarevic, An upper bound of 60 for the Ramsey number R(3,3,3,3),
> arXiv:2610.36648v2 (2026)
> (the source `tatarevic-2026` of this site).

Lean checks that the bounds follow from `R_4(3) ≤ 60`, not that `R_4(3) ≤ 60`
holds, so these theorems are not certificates in the sense of this site. They are
the general theorems of `MulticolorRamseyRecurrence` and `SchurFromRamsey` applied
to 60 in place of 62, with no new argument. `S(7) ≤ 12433`, which follows in the
same way, is the certificate `schur-7-upper-12433`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.SchurFromRamseySixty

open SchurFromRamsey

theorem ramsey_5_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 5 297 :=
  MulticolorRamseyRecurrence.step (r := 4) (by decide) h (by decide)

theorem ramsey_6_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 6 1778 :=
  MulticolorRamseyRecurrence.step (r := 5) (by decide) (ramsey_5_of_ramsey_4_60 h) (by decide)

theorem ramsey_7_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 7 12441 :=
  MulticolorRamseyRecurrence.step (r := 6) (by decide) (ramsey_6_of_ramsey_4_60 h) (by decide)

theorem ramsey_8_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 8 99522 :=
  MulticolorRamseyRecurrence.step (r := 7) (by decide) (ramsey_7_of_ramsey_4_60 h) (by decide)

theorem ramsey_9_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 9 895691 :=
  MulticolorRamseyRecurrence.step (r := 8) (by decide) (ramsey_8_of_ramsey_4_60 h) (by decide)

theorem ramsey_10_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 10 8956902 :=
  MulticolorRamseyRecurrence.step (r := 9) (by decide) (ramsey_9_of_ramsey_4_60 h) (by decide)

theorem ramsey_11_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 11 98525913 :=
  MulticolorRamseyRecurrence.step (r := 10) (by decide) (ramsey_10_of_ramsey_4_60 h) (by decide)

theorem ramsey_12_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 12 1182310946 :=
  MulticolorRamseyRecurrence.step (r := 11) (by decide) (ramsey_11_of_ramsey_4_60 h) (by decide)

theorem ramsey_13_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    MulticolorRamsey.UpperBound 13 15370042287 :=
  MulticolorRamseyRecurrence.step (r := 12) (by decide) (ramsey_12_of_ramsey_4_60 h) (by decide)

theorem schur_6_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 6 1776 :=
  upperBound_of_ramsey (k := 5) (by decide) (ramsey_5_of_ramsey_4_60 h) (by decide)

theorem schur_8_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 8 99520 :=
  upperBound_of_ramsey (k := 7) (by decide) (ramsey_7_of_ramsey_4_60 h) (by decide)

theorem schur_9_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 9 895681 :=
  upperBound_of_ramsey_even (k := 8) (by decide) (ramsey_8_of_ramsey_4_60 h) (by decide) (by decide)

theorem schur_10_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 10 8956900 :=
  upperBound_of_ramsey (k := 9) (by decide) (ramsey_9_of_ramsey_4_60 h) (by decide)

theorem schur_11_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 11 98525901 :=
  upperBound_of_ramsey_even (k := 10) (by decide) (ramsey_10_of_ramsey_4_60 h) (by decide) (by decide)

theorem schur_12_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 12 1182310944 :=
  upperBound_of_ramsey (k := 11) (by decide) (ramsey_11_of_ramsey_4_60 h) (by decide)

theorem schur_13_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 13 15370042273 :=
  upperBound_of_ramsey_even (k := 12) (by decide) (ramsey_12_of_ramsey_4_60 h) (by decide) (by decide)

theorem schur_14_of_ramsey_4_60 (h : MulticolorRamsey.UpperBound 4 60) :
    Schur.UpperBound 14 215180592004 :=
  upperBound_of_ramsey (k := 13) (by decide) (ramsey_13_of_ramsey_4_60 h) (by decide)

end LeapsInBounds.Proofs.SchurFromRamseySixty
