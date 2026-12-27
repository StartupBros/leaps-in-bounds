module

public import LeapsInBounds.Statements.Ramsey
public import LeapsInBounds.Statements.ThreeColorRamsey
public import LeapsInBounds.Proofs.RamseyFlagData
public import LeapsInBounds.Proofs.RamseyFlagTable
import LeapsInBounds.Proofs.RamseyFlagChecks3
import LeapsInBounds.Proofs.RamseyCounting
import LeapsInBounds.Proofs.RamseyEdgeCounting
import LeapsInBounds.Proofs.Ramsey36

/-!
# Two- and three-color Ramsey upper bounds from counting over four vertices

One table for all cells (`RamseyFlagData`), checked by the kernel part by part
(`RamseyFlagChecks1` to `3`) with the checker of `RamseyFlagCheck` and `RamseyFlagTable`: each
cell follows from smaller cells by the neighborhood recursion or by a certificate that counts
over four vertices, with squares. A cell also carries linear bounds on its numbers of edges of
each color, from weighted counting of triangles (`checkLine` of `RamseyTable`), which the
certificates of larger cells use as further rows. The only bound taken from elsewhere is `R(3,6)
≤ 18` (`Ramsey36`).

The method is not new: counting of monochromatic triangles (Goodman 1959), edge counts in
neighborhoods (Graver and Yackel 1968), flag algebras (Razborov 2007), and for small three-color
cells L. Dauth, *Neighbourhood counting and new bounds for small three-colour Ramsey numbers*
(preprint, 2026), whose certificates have the same kind of argument. The values improve the
registry's entries, not the literature: with literature inputs, equal or stronger values are
reported for nearly all of these cells, as each certificate says. What the table adds is a proof
in Lean from `R(3,6) ≤ 18` alone.
-/

namespace LeapsInBounds.Proofs.RamseyFlagBounds

open LeapsInBounds.Proofs.RamseyCounting

@[expose] public section

end

lemma seed36 : Bound ![2, 3, 6] 18 :=
  drop2 (ofUpper2 LeapsInBounds.Proofs.Ramsey36.upper)

lemma good1 : ∀ e ∈ env1, e.Good :=
  good_grow seed36 records0 [] (fun _ h => absurd h List.not_mem_nil) check0

lemma good2 : ∀ e ∈ env2, e.Good :=
  good_grow seed36 records1 env1 good1 check1

lemma good3 : ∀ e ∈ env3, e.Good :=
  good_grow seed36 records2 env2 good2 check2

lemma good4 : ∀ e ∈ env4, e.Good :=
  good_grow seed36 records3 env3 good3 check3

lemma good5 : ∀ e ∈ env5, e.Good :=
  good_grow seed36 records4 env4 good4 check4

lemma good6 : ∀ e ∈ env6, e.Good :=
  good_grow seed36 records5 env5 good5 check5

lemma good7 : ∀ e ∈ env7, e.Good :=
  good_grow seed36 records6 env6 good6 check6

lemma good8 : ∀ e ∈ env8, e.Good :=
  good_grow seed36 records7 env7 good7 check7

lemma good9 : ∀ e ∈ env9, e.Good :=
  good_grow seed36 records8 env8 good8 check8

lemma good10 : ∀ e ∈ env10, e.Good :=
  good_grow seed36 records9 env9 good9 check9

lemma good11 : ∀ e ∈ env11, e.Good :=
  good_grow seed36 records10 env10 good10 check10

lemma good12 : ∀ e ∈ env12, e.Good :=
  good_grow seed36 records11 env11 good11 check11

lemma good13 : ∀ e ∈ env13, e.Good :=
  good_grow seed36 records12 env12 good12 check12

lemma good14 : ∀ e ∈ env14, e.Good :=
  good_grow seed36 records13 env13 good13 check13

lemma good15 : ∀ e ∈ env15, e.Good :=
  good_grow seed36 records14 env14 good14 check14

lemma good16 : ∀ e ∈ env16, e.Good :=
  good_grow seed36 records15 env15 good15 check15

lemma good17 : ∀ e ∈ env17, e.Good :=
  good_grow seed36 records16 env16 good16 check16

lemma good18 : ∀ e ∈ env18, e.Good :=
  good_grow seed36 records17 env17 good17 check17

lemma good19 : ∀ e ∈ env19, e.Good :=
  good_grow seed36 records18 env18 good18 check18

lemma good20 : ∀ e ∈ env20, e.Good :=
  good_grow seed36 records19 env19 good19 check19

lemma good21 : ∀ e ∈ env21, e.Good :=
  good_grow seed36 records20 env20 good20 check20

lemma good22 : ∀ e ∈ env22, e.Good :=
  good_grow seed36 records21 env21 good21 check21

lemma good23 : ∀ e ∈ env23, e.Good :=
  good_grow seed36 records22 env22 good22 check22

lemma good24 : ∀ e ∈ env24, e.Good :=
  good_grow seed36 records23 env23 good23 check23

lemma good25 : ∀ e ∈ env25, e.Good :=
  good_grow seed36 records24 env24 good24 check24

lemma good26 : ∀ e ∈ env26, e.Good :=
  good_grow seed36 records25 env25 good25 check25

lemma good27 : ∀ e ∈ env27, e.Good :=
  good_grow seed36 records26 env26 good26 check26

lemma good28 : ∀ e ∈ env28, e.Good :=
  good_grow seed36 records27 env27 good27 check27

lemma good29 : ∀ e ∈ env29, e.Good :=
  good_grow seed36 records28 env28 good28 check28

lemma good30 : ∀ e ∈ env30, e.Good :=
  good_grow seed36 records29 env29 good29 check29

lemma good31 : ∀ e ∈ env31, e.Good :=
  good_grow seed36 records30 env30 good30 check30

lemma good32 : ∀ e ∈ env32, e.Good :=
  good_grow seed36 records31 env31 good31 check31

lemma good33 : ∀ e ∈ env33, e.Good :=
  good_grow seed36 records32 env32 good32 check32

public section

theorem upper_3_4_4 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 4 4 74 :=
  toUpper3 (of_has good33
    (show has env33 3 4 4 74 = true by decide +kernel))

theorem upper_3_3_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 6 89 :=
  toUpper3 (of_has good33
    (show has env33 3 3 6 89 = true by decide +kernel))

theorem upper_4_4_4 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 4 221 :=
  toUpper3 (of_has good33
    (show has env33 4 4 4 221 = true by decide +kernel))

theorem upper_3_3_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 7 137 :=
  toUpper3 (of_has good33
    (show has env33 3 3 7 137 = true by decide +kernel))

theorem upper_3_4_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 4 6 273 :=
  toUpper3 (of_has good33
    (show has env33 3 4 6 273 = true by decide +kernel))

theorem upper_3_5_5 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 5 5 363 :=
  toUpper3 (of_has good33
    (show has env33 3 5 5 363 = true by decide +kernel))

theorem upper_4_4_5 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 5 519 :=
  toUpper3 (of_has good33
    (show has env33 4 4 5 519 = true by decide +kernel))

theorem upper_3_3_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 8 195 :=
  toUpper3 (of_has good33
    (show has env33 3 3 8 195 = true by decide +kernel))

theorem upper_3_4_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 4 7 475 :=
  toUpper3 (of_has good33
    (show has env33 3 4 7 475 = true by decide +kernel))

theorem upper_3_5_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 5 6 699 :=
  toUpper3 (of_has good33
    (show has env33 3 5 6 699 = true by decide +kernel))

theorem upper_4_4_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 6 1039 :=
  toUpper3 (of_has good33
    (show has env33 4 4 6 1039 = true by decide +kernel))

theorem upper_4_5_5 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 5 1382 :=
  toUpper3 (of_has good33
    (show has env33 4 5 5 1382 = true by decide +kernel))

theorem upper_3_3_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 9 262 :=
  toUpper3 (of_has good33
    (show has env33 3 3 9 262 = true by decide +kernel))

theorem upper_3_4_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 4 8 732 :=
  toUpper3 (of_has good33
    (show has env33 3 4 8 732 = true by decide +kernel))

theorem upper_3_5_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 5 7 1316 :=
  toUpper3 (of_has good33
    (show has env33 3 5 7 1316 = true by decide +kernel))

theorem upper_3_6_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 6 6 1504 :=
  toUpper3 (of_has good33
    (show has env33 3 6 6 1504 = true by decide +kernel))

theorem upper_4_4_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 7 1962 :=
  toUpper3 (of_has good33
    (show has env33 4 4 7 1962 = true by decide +kernel))

theorem upper_4_5_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 6 3013 :=
  toUpper3 (of_has good33
    (show has env33 4 5 6 3013 = true by decide +kernel))

theorem upper_5_5_5 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 5 4079 :=
  toUpper3 (of_has good33
    (show has env33 5 5 5 4079 = true by decide +kernel))

theorem upper_3_3_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 10 339 :=
  toUpper3 (of_has good33
    (show has env33 3 3 10 339 = true by decide +kernel))

theorem upper_3_4_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 4 9 1095 :=
  toUpper3 (of_has good33
    (show has env33 3 4 9 1095 = true by decide +kernel))

theorem upper_3_5_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 5 8 2204 :=
  toUpper3 (of_has good33
    (show has env33 3 5 8 2204 = true by decide +kernel))

theorem upper_3_6_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 6 7 3071 :=
  toUpper3 (of_has good33
    (show has env33 3 6 7 3071 = true by decide +kernel))

theorem upper_4_4_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 8 3334 :=
  toUpper3 (of_has good33
    (show has env33 4 4 8 3334 = true by decide +kernel))

theorem upper_4_5_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 7 6239 :=
  toUpper3 (of_has good33
    (show has env33 4 5 7 6239 = true by decide +kernel))

theorem upper_4_6_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 6 6 7430 :=
  toUpper3 (of_has good33
    (show has env33 4 6 6 7430 = true by decide +kernel))

theorem upper_5_5_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 6 10042 :=
  toUpper3 (of_has good33
    (show has env33 5 5 6 10042 = true by decide +kernel))

theorem upper_3_3_11 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 11 430 :=
  toUpper3 (of_has good33
    (show has env33 3 3 11 430 = true by decide +kernel))

theorem upper_3_4_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 4 10 1542 :=
  toUpper3 (of_has good33
    (show has env33 3 4 10 1542 = true by decide +kernel))

theorem upper_3_5_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 5 9 3604 :=
  toUpper3 (of_has good33
    (show has env33 3 5 9 3604 = true by decide +kernel))

theorem upper_3_6_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 6 8 5601 :=
  toUpper3 (of_has good33
    (show has env33 3 6 8 5601 = true by decide +kernel))

theorem upper_3_7_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 7 7 6688 :=
  toUpper3 (of_has good33
    (show has env33 3 7 7 6688 = true by decide +kernel))

theorem upper_4_4_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 9 5467 :=
  toUpper3 (of_has good33
    (show has env33 4 4 9 5467 = true by decide +kernel))

theorem upper_4_5_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 8 11414 :=
  toUpper3 (of_has good33
    (show has env33 4 5 8 11414 = true by decide +kernel))

theorem upper_4_6_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 6 7 16447 :=
  toUpper3 (of_has good33
    (show has env33 4 6 7 16447 = true by decide +kernel))

theorem upper_5_5_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 7 22223 :=
  toUpper3 (of_has good33
    (show has env33 5 5 7 22223 = true by decide +kernel))

theorem upper_5_6_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 6 6 27011 :=
  toUpper3 (of_has good33
    (show has env33 5 6 6 27011 = true by decide +kernel))

theorem upper_3_3_12 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 12 536 :=
  toUpper3 (of_has good33
    (show has env33 3 3 12 536 = true by decide +kernel))

theorem upper_3_5_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 5 10 5485 :=
  toUpper3 (of_has good33
    (show has env33 3 5 10 5485 = true by decide +kernel))

theorem upper_3_6_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 6 9 9899 :=
  toUpper3 (of_has good33
    (show has env33 3 6 9 9899 = true by decide +kernel))

theorem upper_3_7_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 7 8 13020 :=
  toUpper3 (of_has good33
    (show has env33 3 7 8 13020 = true by decide +kernel))

theorem upper_4_4_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 4 10 8351 :=
  toUpper3 (of_has good33
    (show has env33 4 4 10 8351 = true by decide +kernel))

theorem upper_4_5_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 9 20306 :=
  toUpper3 (of_has good33
    (show has env33 4 5 9 20306 = true by decide +kernel))

theorem upper_4_6_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 6 8 32744 :=
  toUpper3 (of_has good33
    (show has env33 4 6 8 32744 = true by decide +kernel))

theorem upper_4_7_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 7 7 39103 :=
  toUpper3 (of_has good33
    (show has env33 4 7 7 39103 = true by decide +kernel))

theorem upper_5_5_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 8 44186 :=
  toUpper3 (of_has good33
    (show has env33 5 5 8 44186 = true by decide +kernel))

theorem upper_5_6_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 6 7 65355 :=
  toUpper3 (of_has good33
    (show has env33 5 6 7 65355 = true by decide +kernel))

theorem upper_6_6_6 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 6 6 80809 :=
  toUpper3 (of_has good33
    (show has env33 6 6 6 80809 = true by decide +kernel))

theorem upper_3_3_13 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 13 659 :=
  toUpper3 (of_has good33
    (show has env33 3 3 13 659 = true by decide +kernel))

theorem upper_3_6_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 6 10 16191 :=
  toUpper3 (of_has good33
    (show has env33 3 6 10 16191 = true by decide +kernel))

theorem upper_3_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 7 9 24495 :=
  toUpper3 (of_has good33
    (show has env33 3 7 9 24495 = true by decide +kernel))

theorem upper_3_8_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 8 8 27354 :=
  toUpper3 (of_has good33
    (show has env33 3 8 8 27354 = true by decide +kernel))

theorem upper_4_5_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 5 10 33289 :=
  toUpper3 (of_has good33
    (show has env33 4 5 10 33289 = true by decide +kernel))

theorem upper_4_6_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 6 9 62140 :=
  toUpper3 (of_has good33
    (show has env33 4 6 9 62140 = true by decide +kernel))

theorem upper_4_7_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 7 8 82887 :=
  toUpper3 (of_has good33
    (show has env33 4 7 8 82887 = true by decide +kernel))

theorem upper_5_5_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 9 83944 :=
  toUpper3 (of_has good33
    (show has env33 5 5 9 83944 = true by decide +kernel))

theorem upper_5_6_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 6 8 139341 :=
  toUpper3 (of_has good33
    (show has env33 5 6 8 139341 = true by decide +kernel))

theorem upper_5_7_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 7 7 168174 :=
  toUpper3 (of_has good33
    (show has env33 5 7 7 168174 = true by decide +kernel))

theorem upper_6_6_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 6 7 209211 :=
  toUpper3 (of_has good33
    (show has env33 6 6 7 209211 = true by decide +kernel))

theorem upper_3_3_14 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 14 794 :=
  toUpper3 (of_has good33
    (show has env33 3 3 14 794 = true by decide +kernel))

theorem upper_3_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 7 10 42622 :=
  toUpper3 (of_has good33
    (show has env33 3 7 10 42622 = true by decide +kernel))

theorem upper_3_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 8 9 54619 :=
  toUpper3 (of_has good33
    (show has env33 3 8 9 54619 = true by decide +kernel))

theorem upper_4_6_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 6 10 109255 :=
  toUpper3 (of_has good33
    (show has env33 4 6 10 109255 = true by decide +kernel))

theorem upper_4_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 7 9 167464 :=
  toUpper3 (of_has good33
    (show has env33 4 7 9 167464 = true by decide +kernel))

theorem upper_4_8_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 8 8 190027 :=
  toUpper3 (of_has good33
    (show has env33 4 8 8 190027 = true by decide +kernel))

theorem upper_5_5_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 5 10 147407 :=
  toUpper3 (of_has good33
    (show has env33 5 5 10 147407 = true by decide +kernel))

theorem upper_5_6_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 6 9 283128 :=
  toUpper3 (of_has good33
    (show has env33 5 6 9 283128 = true by decide +kernel))

theorem upper_5_7_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 7 8 387228 :=
  toUpper3 (of_has good33
    (show has env33 5 7 8 387228 = true by decide +kernel))

theorem upper_6_6_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 6 8 484429 :=
  toUpper3 (of_has good33
    (show has env33 6 6 8 484429 = true by decide +kernel))

theorem upper_6_7_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 7 7 585165 :=
  toUpper3 (of_has good33
    (show has env33 6 7 7 585165 = true by decide +kernel))

theorem upper_3_3_15 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 15 943 :=
  toUpper3 (of_has good33
    (show has env33 3 3 15 943 = true by decide +kernel))

theorem upper_3_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 8 10 101348 :=
  toUpper3 (of_has good33
    (show has env33 3 8 10 101348 = true by decide +kernel))

theorem upper_3_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 9 9 115254 :=
  toUpper3 (of_has good33
    (show has env33 3 9 9 115254 = true by decide +kernel))

theorem upper_4_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 7 10 312113 :=
  toUpper3 (of_has good33
    (show has env33 4 7 10 312113 = true by decide +kernel))

theorem upper_4_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 8 9 405490 :=
  toUpper3 (of_has good33
    (show has env33 4 8 9 405490 = true by decide +kernel))

theorem upper_5_6_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 6 10 528496 :=
  toUpper3 (of_has good33
    (show has env33 5 6 10 528496 = true by decide +kernel))

theorem upper_5_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 7 9 829531 :=
  toUpper3 (of_has good33
    (show has env33 5 7 9 829531 = true by decide +kernel))

theorem upper_5_8_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 8 8 949970 :=
  toUpper3 (of_has good33
    (show has env33 5 8 8 949970 = true by decide +kernel))

theorem upper_6_6_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 6 9 1040192 :=
  toUpper3 (of_has good33
    (show has env33 6 6 9 1040192 = true by decide +kernel))

theorem upper_6_7_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 7 8 1442656 :=
  toUpper3 (of_has good33
    (show has env33 6 7 8 1442656 = true by decide +kernel))

theorem upper_7_7_7 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 7 7 1741919 :=
  toUpper3 (of_has good33
    (show has env33 7 7 7 1741919 = true by decide +kernel))

theorem upper_3_3_16 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 16 1110 :=
  toUpper3 (of_has good33
    (show has env33 3 3 16 1110 = true by decide +kernel))

theorem upper_3_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 9 10 225311 :=
  toUpper3 (of_has good33
    (show has env33 3 9 10 225311 = true by decide +kernel))

theorem upper_4_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 8 10 803183 :=
  toUpper3 (of_has good33
    (show has env33 4 8 10 803183 = true by decide +kernel))

theorem upper_4_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 9 9 914804 :=
  toUpper3 (of_has good33
    (show has env33 4 9 9 914804 = true by decide +kernel))

theorem upper_5_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 7 10 1643883 :=
  toUpper3 (of_has good33
    (show has env33 5 7 10 1643883 = true by decide +kernel))

theorem upper_5_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 8 9 2168558 :=
  toUpper3 (of_has good33
    (show has env33 5 8 9 2168558 = true by decide +kernel))

theorem upper_6_6_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 6 10 2065708 :=
  toUpper3 (of_has good33
    (show has env33 6 6 10 2065708 = true by decide +kernel))

theorem upper_6_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 7 9 3291046 :=
  toUpper3 (of_has good33
    (show has env33 6 7 9 3291046 = true by decide +kernel))

theorem upper_6_8_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 8 8 3816368 :=
  toUpper3 (of_has good33
    (show has env33 6 8 8 3816368 = true by decide +kernel))

theorem upper_7_7_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 7 8 4612285 :=
  toUpper3 (of_has good33
    (show has env33 7 7 8 4612285 = true by decide +kernel))

theorem upper_3_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 3 10 10 466902 :=
  toUpper3 (of_has good33
    (show has env33 3 10 10 466902 = true by decide +kernel))

theorem upper_4_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 9 10 1908075 :=
  toUpper3 (of_has good33
    (show has env33 4 9 10 1908075 = true by decide +kernel))

theorem upper_5_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 8 10 4541816 :=
  toUpper3 (of_has good33
    (show has env33 5 8 10 4541816 = true by decide +kernel))

theorem upper_5_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 9 9 5199847 :=
  toUpper3 (of_has good33
    (show has env33 5 9 9 5199847 = true by decide +kernel))

theorem upper_6_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 7 10 6902141 :=
  toUpper3 (of_has good33
    (show has env33 6 7 10 6902141 = true by decide +kernel))

theorem upper_6_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 8 9 9203419 :=
  toUpper3 (of_has good33
    (show has env33 6 8 9 9203419 = true by decide +kernel))

theorem upper_7_7_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 7 9 11122561 :=
  toUpper3 (of_has good33
    (show has env33 7 7 9 11122561 = true by decide +kernel))

theorem upper_7_8_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 8 8 12970696 :=
  toUpper3 (of_has good33
    (show has env33 7 8 8 12970696 = true by decide +kernel))

theorem upper_8_14 : LeapsInBounds.Ramsey.UpperBound 8 14 41040 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 8 14 41040 = true by decide +kernel)))

theorem upper_4_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 4 10 10 4214598 :=
  toUpper3 (of_has good33
    (show has env33 4 10 10 4214598 = true by decide +kernel))

theorem upper_5_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 9 10 11531690 :=
  toUpper3 (of_has good33
    (show has env33 5 9 10 11531690 = true by decide +kernel))

theorem upper_6_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 8 10 20481940 :=
  toUpper3 (of_has good33
    (show has env33 6 8 10 20481940 = true by decide +kernel))

theorem upper_6_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 9 9 23461718 :=
  toUpper3 (of_has good33
    (show has env33 6 9 9 23461718 = true by decide +kernel))

theorem upper_7_7_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 7 10 24720173 :=
  toUpper3 (of_has good33
    (show has env33 7 7 10 24720173 = true by decide +kernel))

theorem upper_7_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 8 9 33172721 :=
  toUpper3 (of_has good33
    (show has env33 7 8 9 33172721 = true by decide +kernel))

theorem upper_8_8_8 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 8 8 38812856 :=
  toUpper3 (of_has good33
    (show has env33 8 8 8 38812856 = true by decide +kernel))

theorem upper_8_15 : LeapsInBounds.Ramsey.UpperBound 8 15 59282 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 8 15 59282 = true by decide +kernel)))

theorem upper_9_14 : LeapsInBounds.Ramsey.UpperBound 9 14 107158 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 9 14 107158 = true by decide +kernel)))

theorem upper_10_13 : LeapsInBounds.Ramsey.UpperBound 10 13 157560 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 10 13 157560 = true by decide +kernel)))

theorem upper_5_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 5 10 10 26929100 :=
  toUpper3 (of_has good33
    (show has env33 5 10 10 26929100 = true by decide +kernel))

theorem upper_6_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 9 10 54982208 :=
  toUpper3 (of_has good33
    (show has env33 6 9 10 54982208 = true by decide +kernel))

theorem upper_7_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 8 10 77747607 :=
  toUpper3 (of_has good33
    (show has env33 7 8 10 77747607 = true by decide +kernel))

theorem upper_7_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 9 9 89318765 :=
  toUpper3 (of_has good33
    (show has env33 7 9 9 89318765 = true by decide +kernel))

theorem upper_8_8_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 8 9 104770009 :=
  toUpper3 (of_has good33
    (show has env33 8 8 9 104770009 = true by decide +kernel))

theorem upper_9_15 : LeapsInBounds.Ramsey.UpperBound 9 15 162338 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 9 15 162338 = true by decide +kernel)))

theorem upper_10_14 : LeapsInBounds.Ramsey.UpperBound 10 14 258951 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 10 14 258951 = true by decide +kernel)))

theorem upper_6_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 6 10 10 135851664 :=
  toUpper3 (of_has good33
    (show has env33 6 10 10 135851664 = true by decide +kernel))

theorem upper_7_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 9 10 220976155 :=
  toUpper3 (of_has good33
    (show has env33 7 9 10 220976155 = true by decide +kernel))

theorem upper_8_8_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 8 10 259105899 :=
  toUpper3 (of_has good33
    (show has env33 8 8 10 259105899 = true by decide +kernel))

theorem upper_8_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 9 9 298221769 :=
  toUpper3 (of_has good33
    (show has env33 8 9 9 298221769 = true by decide +kernel))

theorem upper_10_15 : LeapsInBounds.Ramsey.UpperBound 10 15 412110 :=
  toUpper2 (Bound.drop (of_has good33
    (show has env33 2 10 15 412110 = true by decide +kernel)))

theorem upper_7_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 7 10 10 573766671 :=
  toUpper3 (of_has good33
    (show has env33 7 10 10 573766671 = true by decide +kernel))

theorem upper_8_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 9 10 775039427 :=
  toUpper3 (of_has good33
    (show has env33 8 9 10 775039427 = true by decide +kernel))

theorem upper_9_9_9 : LeapsInBounds.ThreeColorRamsey.UpperBound 9 9 9 891749823 :=
  toUpper3 (of_has good33
    (show has env33 9 9 9 891749823 = true by decide +kernel))

theorem upper_8_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 8 10 10 2116132448 :=
  toUpper3 (of_has good33
    (show has env33 8 10 10 2116132448 = true by decide +kernel))

theorem upper_9_9_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 9 9 10 2436448500 :=
  toUpper3 (of_has good33
    (show has env33 9 9 10 2436448500 = true by decide +kernel))

theorem upper_9_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 9 10 10 6971828677 :=
  toUpper3 (of_has good33
    (show has env33 9 10 10 6971828677 = true by decide +kernel))

theorem upper_10_10_10 : LeapsInBounds.ThreeColorRamsey.UpperBound 10 10 10 20877761939 :=
  toUpper3 (of_has good33
    (show has env33 10 10 10 20877761939 = true by decide +kernel))

end

end LeapsInBounds.Proofs.RamseyFlagBounds
