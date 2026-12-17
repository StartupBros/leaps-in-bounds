# Covering codes

The sections below are on ternary codes, q = 3, except the last, [Binary, quaternary and quinary codes](#binary-quaternary-and-quinary-codes).

## Classical and direct-sum constructions

Each of these reaches the record size.

- The ternary Hamming codes of lengths 4 and 13 (K3(4,1) = 9, K3(13,1) = 3^10) and the ternary Golay code (K3(11,2) = 729), and their direct sums with all of GF(3)^m (K3(5,1), K3(14,1), K3(12,2) to K3(14,2)).
- Direct sums with repetition codes, whose covering radius is m - ceil(m/3): K3(8,3) <= 27, K3(11,5) <= 27, K3(14,7) <= 27, K3(8,4) <= 9, K3(14,8) <= 9, K3(11,6) <= 9, and two Hamming codes for K3(8,2) <= 81.
- Amalgamated direct sums (K3(n1 + n2 - 1, R1 + R2) <= K3(n1,R1) K3(n2,R2) / 3), which by size alone would give most of the R >= 3 records from smaller codes, failed for every choice of coordinates and relabeling tried, with the Hamming code of length 4, the codes for R = 0 and the three-word repetition codes as one factor. Ternary codes are often not normal, which the construction needs; normal codes for the other factor would have to be found first.

## Codes from the literature

Checked as printed or rebuilt from the constructions given there:

- van Laarhoven, Aarts, van Lint and Wille's codes for K3(6,1) <= 73, K3(7,1) <= 186 and K3(8,1) <= 486, as transcribed in Florath's CoveringCodes library (florath-2026). The paper prints them as Fig. 1, Fig. 2 and a matrix-method S and A.
- Östergård (1994), matrix method: K3(11,1) <= 9477 and K3(12,1) <= 27702.
- Di Pasquale and Östergård (2003): K3(9,1) <= 1269, from orbit representatives under a group of order 648.
- Östergård and Hämäläinen (1997), Table 3 (the 73-word code of length 6, in their compressed notation) and Table 5 (its partition): K3(9,2) <= 219, blockwise with the punctured Hamming code (their Theorem 13). Their construction b5 gives K3(13,3) <= 1215, from the Golay code split by coordinate sum and the code {000, 111, 122, 212, 221}.
- The same Theorem 13, with the Golay code split by coordinate sum as code B, also gives K3(14,3) <= 2187 (the Hamming code of length 4 as code A) and K3(14,4) <= 729 (the repetition code of length 4 as code A), both linear. The paper's table stops at length 13 and credits these bounds to Östergård (1991, 1992), which wasn't read. With the roles swapped, the punctured Golay code as A and the Hamming or repetition code as B, no assignment of classes worked, and neither did their amalgamated direct sums with the Golay code.
- Bertolo, Östergård and Weakley (2004), Example 3.5: K3(10,2) <= 555, from the 183-word near-covering of length 7 and the partition printed there. The paper doesn't give the length-3 codes or the six extra words. The translates of {000, 111, 222}, with 00000 22 followed by 000 and by 111 and likewise for 11111 and 22222, work.
- Kéri and Östergård (2007), Theorem 15: K3(13,6) <= 36, the normal K3(10,4) <= 36 code printed there with its last coordinate repeated three more times.
- Not reproduced from the papers, which weren't available: K3(9,3) <= 54 (a (3,6,18)2 code and partition in Östergård 1991) and K3(13,5) <= 108 (Östergård 1999, Theorem 5). Codes of the same forms were found by search instead; see [Blockwise codes found by annealing on the block conditions](#blockwise-codes-found-by-annealing-on-the-block-conditions).

## Simulated annealing on the codewords

Pick an uncovered word, move a random codeword into its ball, Metropolis on the number of uncovered words. Each took seconds: K3(3,1) <= 5, K3(5,2) <= 8, K3(6,2) <= 17, K3(7,2) <= 34, K3(6,3) <= 6, K3(7,3) <= 12, and K3(9,5) <= 6. K3(6,1) <= 73 took about a minute.

It falls short at larger sizes. For K3(9,3) <= 54 and K3(10,3) <= 105 (3 * 10^7 steps per seed) it ended with hundreds of words uncovered, and with moves of single coordinates added it didn't find K3(9,5) <= 6 at 2 * 10^4 steps. With 10^6 steps it didn't reach K3(10,5) <= 12 (at best 239 words uncovered) or K3(11,5) <= 27 (at best 55). Picking a random codeword to move is too blunt for these sizes.

## Matrix method (unions of cosets)

A set S of M syndromes and an r x n parity-check matrix H, such that every syndrome is a syndrome of S plus a sum of at most R multiples of columns of H. Simulated annealing over both S and the columns of H, minimizing the number of syndromes not covered, with r chosen so that the record is M * 3^(n-r). Each of the following took seconds to a few minutes; the cost is recomputed from scratch at each step, so it slows down for r >= 9.

- Found: K3(10,1) <= 3645 (r = 4, M = 5), K3(8,1) <= 486 (r = 4, M = 6), K3(11,3) <= 243 (r = 6, M = 1), K3(9,4) <= 18 (r = 7, M = 2), K3(10,4) <= 36 (r = 8, M = 4), K3(11,4) <= 81 (r = 7, M = 1), K3(9,5) <= 6 (r = 8, M = 2), K3(12,5) <= 54 (r = 9, M = 2), K3(14,5) <= 243 (r = 9, M = 1), K3(14,6) <= 81 (r = 10, M = 1).
- Fell short, R = 1, over tens to hundreds of restarts of 10^5 to 3 * 10^5 steps (an hour each): K3(9,1) <= 1269 (r = 6, M = 47), K3(11,1) <= 9477 (r = 5, M = 13), K3(12,1) <= 27702 (r = 6, M = 38) and K3(7,1) <= 186 (r = 6, M = 62) got stuck at 56, 12, 32 and 57 uncovered syndromes. Östergård's published codes for n = 11 and 12 have these same r and M, so the search just fell short; K3(9,1) <= 1269 came from a group action instead.
- Fell short, larger R, 20 restarts of 2 * 10^4 to 3 * 10^4 steps: K3(14,3) <= 2187 (r = 7, M = 1, best 76 uncovered; r = 8, M = 3, worse), K3(14,4) <= 729 (r = 8, M = 1, best 8), K3(13,3) <= 1215 (r = 8, M = 5, best 120) (all three exist, from the Golay code), K3(9,3) <= 54 (r = 6, M = 2, best 6; r = 7, M = 6, best 18), K3(10,3) <= 105 (r = 9, M = 35, best about 770), K3(10,5) <= 12 (r = 9, M = 4, best 68). K3(12,6) <= 18 and K3(13,5) <= 108 (r = 10) were too slow to finish a restart, and K3(12,7), K3(13,6), K3(13,7) (r = 11, 12), K3(12,3) and K3(10,2) weren't tried. A faster incremental cost would help.
- Variant with the generator matrix of the linear code annealed, the syndromes chosen greedily and then re-chosen one at a time, and the uncovered syndromes counted by a correlation over (Z/3)^r (an FFT). K3(9,3): r = 6, M = 2 ended at 6 uncovered syndromes in each of 12 runs of 20,000 steps; r = 7, M = 6 at 3 in seven of nine runs. K3(13,5): r = 10, M = 4 ended at 16 uncovered syndromes in five of six runs of 2,500 steps (16 minutes each). Annealing on the codewords started from the r = 7 code, which leaves 27 words uncovered, didn't move.

## Block-constant codes

Codes whose words are constant on blocks of coordinates, the shape that an amalgamated direct sum with repetition codes gives (as in Kéri and Östergård 2007, Theorem 15). A word's distance to such a code depends only on how many 0s, 1s and 2s it has in each block, so for blocks of sizes b_1, ..., b_t the words fall into prod C(b_i + 2, 2) classes, and a codeword is one symbol per block. Simulated annealing over the block symbols (pick an uncovered class, move a nearby codeword to cover it, Metropolis on the number of uncovered classes), run over the partitions of n into blocks, found within a minute or two each: K3(10,5) <= 12 (blocks 1,1,1,1,1,1,4), K3(12,6) <= 18 (blocks 1,1,1,1,8; six other partitions also gave 18 words), K3(12,7) <= 6 (blocks 1,1,1,1,1,1,1,1,4) and K3(13,7) <= 12 (blocks 1,1,1,1,1,4,4). These match Östergård's (1991) bounds; his codes weren't seen. Each code was then checked word by word by a separate program. The same search gave K3(9,4) <= 18 again, with blocks 1,1,1,1,5 and three other partitions.

With one word fewer than the record, it found nothing: K3(9,4) with 17 words (the 17 partitions with at most 20,000 classes, four runs each of 10^5 to 3 * 10^6 steps; at best 9 classes left uncovered), K3(10,4) with 35 words (14 partitions; at best 41) and K3(12,6) with 17 words (blocks 1,1,1,1,4,4, two runs; at best 14).

## Blockwise codes for K3(9,3) <= 54

The form of the K3(9,2) <= 219 code (Östergård and Hämäläinen's Theorem 13): the punctured Hamming code of length 4 blockwise with 18 words of length 6 in three classes. A (3,1)-subnormal (3,6,18)2 code is needed; Östergård (1991) gives one, but that paper wasn't read. Neither attempt found it:

- Annealing over the words and their classes at once: four runs of 2 * 10^5 steps ended with 171 to 267 of the 19683 words uncovered.
- Classes fixed (six words each) and the exact number of uncovered words as cost: a word y of length 6 costs 18 if it is farther than 2 from all 18 words, and 3 for each class that it is farther than 3 from while being farther than 1 from the other two. 12 runs of 10^8 steps ended with 18 to 78 uncovered. Six further runs of 3 * 10^7 steps (36 to 144 uncovered) weren't improved by eight restarts each from the best state at lower temperature. Requiring the three classes to be translates of one another was worse (at best 153 in 12 runs of 4 * 10^5 steps).

## Lower bounds in Lean

- Sphere-covering bound (`formal/LeapsInBounds/Proofs/TernaryCoveringSphere.lean`), exact for the perfect codes: K3(4,1) >= 9, K3(13,1) >= 59049, K3(11,2) >= 729. K3(3,1) >= 5 is in `TernaryCoveringThreeOne.lean`. Both follow Florath's library.
- `TernaryCoveringShellCG.lean`: for every constant of lengths 5 to 14, the sphere-covering bound where it is the best of these, and otherwise a two-round Chvátal–Gomory shell-convolution bound, each checked by `decide`. All fall below the literature records.
- The records for the other constants come from counting arguments (Habsieger, Haas, the improved sphere-covering bound) that could be formalized, from exhaustive searches (Kéri and Östergård), or from semidefinite programming (Gijswijt and Polak 2025, solved numerically, so a rigorous version would need exact dual solutions). Hashimoto's preprint (`hashimoto-2026-covering-codes`) claims K3(9,2) >= 133, K3(10,4) >= 19 and K3(12,3) >= 283, and exact versions of Gijswijt and Polak's bounds, from exact rational SDP dual certificates (doi:10.5281/zenodo.24867132) that haven't been checked here.

## Empty two-coordinate cells at radius three

For an 11-row search at length 7, pick one symbol in each of two
columns. If their row sets are disjoint and have total size at most
7, relabel the cell as 00. Covering that slice requires a cover of
the five remaining coordinates by at most seven radius-two balls,
with the other rows contributing radius-one balls.

Enlarge some balls to give exactly seven large slots. Normalise a
closest pair, allowing distance zero. After each large centre, order
only coordinates with identical histories. Branch on the 11 ways to
cover the first remaining hole by a small ball. Even when the slice
is covered early, unused slots need all possible tails. Restoring the
two columns allows any subset of the seven slots to stay large.
The 01, 02, 10 and 20 slices give two independent two-colouring
tests. Only 30 lifts survived them in this traversal, all failing
direct coverage.

If there is no such cell, make a graph on partitions of the rows
into three parts. Join two partitions when every disjoint pair of
parts has size sum at least 8. Fixing one column of the first shape
present leaves 2,874 seven-cliques. Each misses at least 198 words.

[Reduction and replay instructions](https://github.com/cyanseek/ternary-covering-code-7-3/blob/0786d9b35a1a9e6f6f5f53480ad2c765ddcb1f20/docs/EMPTY_CELL_SEARCH.md)
and [C++20 search](https://github.com/cyanseek/ternary-covering-code-7-3/blob/0786d9b35a1a9e6f6f5f53480ad2c765ddcb1f20/src/empty_cell_search.cpp).
The search took about half a minute on one core. These counts come
from a computational search outside the Lean checker.

The same reduction can minimise uncovered words. With a budget
of six, project on a small empty cell if its size sum is at most
six or it contains at most three misses. Otherwise every small
empty cell needs four of the six misses. Any two must intersect,
so the symbols they specify on a shared column must agree. This
prunes the partition search.

On lifting, each suffix gives a three-by-three square of prefixes.
A row at suffix distance two covers a cross, one at distance three
a singleton. Optimising the remaining prefixes separately on each
square bounds the total loss from below. Only 112 lifts survived,
all missing six words and falling into four isometry classes.
[Search and checks](https://github.com/cyanseek/ternary-covering-code-7-3/blob/02061517c85eed747f9071a21f85aeeb031790ed/docs/GLOBAL_PLATEAU.md)
(`make replay-global-plateau`, a few minutes on one core).

## Erasing one coordinate at radius two

For 16 rows of length six, erase a coordinate containing a least
frequent symbol, say 0. Its class A has size 2 to 5 by volume and
averaging. On the 0 slice the suffixes of A give radius-two balls
and those of the remaining rows B give radius-one balls. Keep B
as a multiset. Each target suffix with no centre within distance
one needs two members of B at distance two, ultimately with
different first symbols. Checking the count before assigning any
symbols leaves 196 mixed classes up to suffix isometry. In 195
there is a triangle of forced inequalities. In the other, three
pairs force a triple to be monochromatic when it needs both
colours. [Search and checks](https://github.com/cyanseek/ternary-covering-code-6-2/blob/9e72582d0d008381bef25500918ddf0fddbaae0f/docs/SLICE_SEARCH.md)
(`make replay-slices`, about a minute on one core).

## Changing one prefix symbol in a mixed-radius cover

To test whether a suffix cover extends, assign each prefix symbol a
set of rows. Changing the chosen symbol to either alternative shrinks
the balls on its set by one and enlarges those on the alternative
set by one. Try all splits of the complement that allow both changes.
The chosen sets must also have the prescribed row sums. For a surviving
tuple, restore whole columns, testing all combinations of changes.

For 11 rows at length 10 and radius 5, a choice on four columns with
no triple hit needs at least four double hits. Of 1,871 six-coordinate
suffixes (including free last words), lowering any subset of the
smaller radii left 2,662 profiles, none with compatible row sums.
Deleting one column at a time now forces at least seven doubles on
five columns without a triple, since each double survives three
deletions. This step matters: some large balls on five coordinates
can shrink. At seven doubles the split test left 1,056 tuples, all
failing restoration. The two restrictions prune a search on partitions
of the rows. It found no cover. The same approach with a four-column
prefix excluded 13 rows at length 9 and radius 4.

[Search and controls](https://github.com/cyanseek/leaps-in-bounds/tree/2e87fc5074d17fa6fdc4b62ab27354f3a1fab356/replay/mixed-radius)
(C++20, `python3 replay.py`, about 11 minutes on one core with GCC 13.3
and native optimisation). These are finite searches outside Lean.

## Prefix counts for the five-match football pool

For a putative 26-word cover, let a prefix of length m have count a(x).
Its fibre contains 3^(5−m) outcomes. A ticket with this prefix covers
11−2m of them, and one in a neighbouring prefix covers one. Split each
a(x) into three counts for the next symbol. The lower inequalities for
the other two symbols also give an upper inequality for the first. These
upper inequalities prune the search before the last coordinate is needed.

At size 26 there are 5, 8 and 9 surviving prefix types at lengths 1, 2 and 3
under coordinate and symbol permutations. For each of the nine parents,
already a single fourth-symbol slice is impossible. This applies the
prefix-count method of Östergård and Weakley, section 2, to size 26.
Their classification is for size 27. The 27-word linear covering passes
the slice inequalities along its actual extensions.

An earlier computer proof by Linderoth, Margot and Thain used integer
programming with isomorphism pruning to establish the same optimum of 27
([section 2.1](https://jlinderoth.github.io/papers/Linderoth-Margot-Thain-07-TR-2.pdf#page=6)).

## Blockwise codes found by annealing on the block conditions

Writing the blockwise conditions on the small factor directly, rather than annealing on the codewords of the whole code, made both missing records easy. Claude Fable 5.2 found these by simulated annealing in a few minutes each, and an independent program checked every word of GF(3)^n.

- K3(9,3) <= 54, as the union of A_i x P_i, with P_i the three classes {y : y_1 + y_2 + y_3 = 0, y_1 - y_2 = i} of the punctured Hamming code. For any y of length 3, the distances to the P_i are (0,2,2) up to order if y is in the punctured code and (1,1,1) if not. So the code has covering radius 3 exactly when (C1) d(x, A) <= 2 for all x, and (C2) for every x and j, d(x, A_j) <= 3 or d(x, A \ A_j) <= 1. Annealing on 18 (word, class) pairs with the number of failed (C1)/(C2) conditions as cost reaches 0. The A_i found have six words each.
- K3(13,5) <= 108, as the union of A_a x B_a for a in Z_4. Take A_a = s_a + <1111111>, four cosets of the repetition code of length 7 with d(x, A) <= 3 and every d(x, A_a) <= 4: a code of three words of length 7 has covering radius 7 - ceil(t/3), where t is the number of coordinates where all three differ, so the classes have to be cosets of lines spanned by {1,2}^7 words. Fixing A_0 and searching three lines takes seconds. Then it suffices that the mixed code {(a, y) : y in B_a} in Z_4 x GF(3)^6, with 36 words, has covering radius 2: for every y, some d(y, B_b) <= 1 or every d(y, B_a) <= 2. That follows by annealing over the 2916 (a, y) variables.
- An exhaustive matrix-method search, with H = [I | A] and A enumerated as a multiset of rows up to sign, finds no K3(9,3) <= 54 code that is a union of two cosets of a [9,3] code (r = 6, M = 2): all 27,132 matrices fail. Fable reports that B above isn't a union of four cosets of one [6,2] code either. A CP-SAT model of the K3(9,3) blockwise form (2187 Boolean variables, the 2916 covering clauses for the four distance profiles of y, and at most 18 words) returned no answer in 25 minutes on 10 workers.
## Binary, quaternary and quinary codes

Upper bounds for q = 2, 4 and 5, with q^n <= 3^14, searched by Claude Opus 5.5 in about four hours on 8 cores. 93 of the 159 records were reached; the other 66 are open for a better search or a published code.

- Classical constructions: the Hamming codes K2(7,1) = 16, K2(15,1) = 2048, K4(5,1) = 64 and K5(6,1) = 625; Mollard's K(2m+1,1) <= 2^m K(m,1) from annealed codes, for K2(19,1) <= 31744 and K2(21,1) <= 122880; and direct sums of these and of the codes found below, which give the rest of R = 1 for q = 2 and 5 (n = 16 to 22 and 7 to 9) and several larger R.
- Simulated annealing on the codewords, the same move as for ternary codes, with 3 * 10^7 steps per run: reached every binary record up to n = 10, K2(11,1) <= 192, K2(11,2) <= 44, K2(12,1) <= 380, the size-4 codes at R = (n - 2)/2, and K4(n,R) and K5(n,R) up to length 5 or 6. It failed at 3 * 10^7 steps on everything binary from n = 11 up at R >= 2, K2(13,1) <= 704 and K2(14,1) <= 1408. A run takes hours at large R, since the cost of a step grows with the ball.
- Matrix method, as for ternary codes but over GF(q) with H = [I | A], annealing the columns of A and the syndromes together, restarts of 3 * 10^6 steps within 150 s per (r, M). It found 44 records in seconds to minutes, for example K2(12,2) <= 78 (r = 11, M = 39), K2(13,2) <= 128 (r = 8, M = 4), K2(17,2) <= 1536 (r = 10, M = 12), K2(21,2) <= 14336 (r = 11, M = 14), K4(9,1) <= 12288 (r = 4, M = 12) and K5(7,3) <= 100 (r = 5, M = 4). Restarts of 2 * 10^8 steps never cooled within the time limit, so the short ones matter. Over GF(4) the code is listed word by word, since the checker's linear form is for prime q, so K4(10,1), K4(11,1) and K4(11,2) are too large for the 500 kB limit as word lists; a generator could print them.
- Not reached in 150 s for each of the three smallest (r, M) splits of the record: K2(13,1) <= 704, K2(14,1) <= 1408, K2(13,5) <= 7, K2(15,6) <= 7 and the other size-7 codes of length 2R + 3 (annealing over codewords also failed on K2(11,4) <= 7 before the matrix method's r = n case found it), K2(18,2) <= 2944, K2(22,2) <= 24576, most binary R = 3 to 9 cells from n = 14 up, K4(6,3), K4(7,1), K4(7,2), K4(7,4), K4(8,1) to K4(8,4), K4(10,3) to K4(10,5), K4(11,3), K4(11,4), K4(11,6), K4(11,7), K5(4,1) <= 51, K5(7,2), K5(7,4), K5(8,2) to K5(8,5), K5(9,2) to K5(9,6). Longer runs, larger r with more cosets, or Kéri's lists of which constructions give each record would be the next things to try.
