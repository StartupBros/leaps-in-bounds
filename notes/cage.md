# Cages

M is the Moore bound, H(q) the incidence graph of the split Cayley hexagon over GF(q), and H_1(q) its q-regular subgraph of girth 12.

## Local changes to H(q)

- **Pairing vertices by matching** (test each candidate new edge alone, then take a random perfect matching of the compatible pairs) allows more splices for girth 9 than random pairings: 184 for H(7), 255 for H(8) and 335 for H(9), in minutes. At q = 17 those tests are too slow.
- **Repeated vertex matchings for girth 11:** in H(7) only 15 fit before every further one closes a cycle shorter than 11 (same-side pairings make odd cycles).
- **Adding a perfect matching to H(q) opposite a flag** (q-regular, bipartite, `2 q^5` vertices), aiming at `n(q + 1, 10) <= 2 q^5`, didn't work. Each point has a few lines at distance 9 (48 for q = 4, 40 for q = 5), and random perfect matchings among those pairs close cycles of length 4 to 8 through two matching edges (q = 4). In D(5, q) (girth 10 with the equations l11 - p11 = l1 p1, l12 - p12 = l11 p1, l21 - p21 = l1 p11, l22 - p22 = l1 p12), the matchings p -> [A p + c] with A diagonal reached girth 8 at best in 2000 trials (q = 5).
- **Deleting a Hermitian spread with all its points** (what (17,10) 2163216 and (19,10) 4780362 do) needs an even number of other lines on each deleted point, so it fits H(q) for even q and H_1(q) for odd q. For even degree, two ways around that don't work:
  - Joining the lines left over on two points of the same deleted line closes a 9-cycle, since every such pair is on a 12-cycle through that line.
  - Keeping the spread lines and deleting only their points leaves about `q^3` short cycles to avoid at each deleted point, with only `q(q + 1)/2` pairs of lines there (by counting, for a generic pairing; not searched).
- The section `a + c + mu f = 0` keeps `q^3 - q^2` spread lines in H_1(q). No random elliptic section kept more (29531 tried at q = 7, 14931 at q = 11, 2471 at q = 19).

### Class cycles at girth 9

These graphs take the part of H(q) opposite a flag and add a cycle on every class of q points on a removed line, and of q lines through a removed point (degree q + 2, as in the (17,9) and (19,9) certificates).

- **Adding a perfect matching as well, for degree q + 3, doesn't work** with the class rules of those certificates (exact counts of the pairs at distance 8 or more). For q = 16 and 17 some vertices have no such partner. With one class of points and one of lines left out, the graph of possible pairs has 4096 components of 15 vertices (q = 16) or 4624 of 17 (q = 17), so it has no perfect matching. With two left out at q = 16 it's open, but each possible edge conflicts with about 340 others (40 edges sampled).
- **Deleting vertices and re-pairing their neighbours at girth 9** (what the (14,9) to (20,9) certificates from December 30 do) worked only at the points with a = 0, in Van Maldeghem's coordinates. Other points and the lines rarely have more than a few neighbours at distance 8 or more from each other.
  - The class rule matters more than the search. With the older q = 13 rule no point can be deleted; a rule chosen for it allows 25 orbits of 169.
  - Deleting all the points with a = 0 at q = 16, for (18,9) on 2031616 vertices, is impossible with the two class rules tested: with one, 4096 lines are left without a partner; with the other, forced pairs close an 8-cycle.
  - For odd degree, two deleted points can share an edge between their leftover lines if these are 8 apart in their class cycle, so q has to be at least 16.

### Pitfalls in girth 12

- H(q) has points on `X0X4 + X1X5 + X2X6 = X3^2`, and lines with `p12=p34, p54=p32, p20=p35, p65=p30, p01=p36, p46=p31`. The last equation is often misremembered as `p46=p03`, which gives the wrong number of lines.
- H_1(q) deletes from H(q) a cone (`e = 0, f = a`) and a hyperplane section (`a + c + lambda f = 0`).
  Only some lambda work: those of the form `gamma(gamma - 1)` with `gamma` in `F_q \ {0, 1}` and `2*gamma != 1` (2 and 6 for q = 7; 1, 2, 6 and 9 for q = 11; 2, 4, 6, 7 and 12 for q = 13; seven values for q = 16). Over every lambda for q = 7, 11 and 13, and for q = 16, the deletion leaves a q-regular graph, and only these reach the formula. lambda = -1/4 (gamma = 1/2) gives 2q^2 more vertices, the orders of Bamberg, Bishnoi and Royle; the other nonzero lambda give 4q^2 more, and lambda = 0 more still.
  The `(7, 12)` generator uses lambda = 6 = -1, which has the right form only when gamma^2 - gamma + 1 has a root, as for q = 7 and 13 but not 11.

## Cayley graphs from quaternions

### Over the rationals

- The class-number-one orders are those of discriminant 2 (Hurwitz), 3, 5, 7 and 13: Z<1, i, j, (1+i+j+k)/2> in (-1,-1); Z<1, i, (1+j)/2, (i+k)/2> in (-1,-3) and in (-1,-7); and Z<(1+j+k)/2, (i+2j+k)/4, j, k> in (-2,-5) and in (-2,-13). Up to conjugation by the units they have 7, -, 2, 2, 1 sets for p = 3 and 152, 14, -, 4, 1 for p = 5.
  - Degree 6, all 171 sets, q = 59 to 241. Girth 14 first in PGL(2, 103), on 1092624 vertices (three Hurwitz sets, among them (3 +- 3i +- (j + k))/2, 2j + k, j + 2k). Girth 13 first in PSL(2, 109), on 647460 (two sets of discriminant 3, among them 1 +- 2i, 1 +- i +- k). No girth 15 in PSL(2, q) for q up to 241, and girth 16 first in PGL(2, 233).
  - Degree 4, all 12 sets, q = 11 to 61: girth 13 in PSL(2, 37) (25308), 14 in PGL(2, 29) (24360), 15 in PSL(2, 47) (51888) and 16 in PGL(2, 43) (79464), all larger than the known graphs.
  - Degree 8, the 433 norm-7 sets: girth 12 at best below 15 million vertices, and girth 13 first in PSL(2, 283).

### Over Q(sqrt 5): icosians (degrees 5 and 6)

The integer quaternions can't give degree 5, since the degree minus one must be a prime there. The icosians, the maximal order of (-1, -1) over Q(sqrt 5), have 120 units and class number one. Mod a prime over q they give PGL(2, q) or PSL(2, q) for q = +-1 mod 5, and PSL(2, q^2) for q = +-2 mod 5. Up to conjugation by the units there are 870 sets for P = (2), degree 5, and 7238 for P = (sqrt 5), degree 6 (pi = 2 + phi).

- **Degree 5,** all 870 sets, both primes over q, q up to 151. Bipartite: girth 10 (q = 11, 1320 vertices), 12 (q = 19, 6840; q = 29), 14 (q = 59, one set; q = 61, six sets) and 16 (q = 101, two sets, 1030200 vertices). PSL(2, q): 10 (q = 31), 12 (q = 41), 13 (q = 71, 79, 89), 14 (q = 151), and 12 in PSL(2, 49), so nothing for (5, 13), (5, 14) or (5, 15).
  - One set does best almost everywhere: the five that reduce mod sqrt 5 to a fixed involution of PGL(2, 5) outside PSL(2, 5), an inverse pair and three involutions. It has girth 10, 12, 12, 12, 14, 16, 12, 16, 16, 16 for q = 11, 19, 29, 59, 61, 101, 109, 131, 139, 149; 18 in PGL(2, q) for q = 181, 211, 229, 269 (5929560 vertices for 181); and in PSL(2, q), 15 for q = 191, 241, 271, 281 and 17 for q = 239, 311.
- **Degree 6,** all 7238 sets, for q = 59 to 109 (both primes over q) and 131 to 199 (one prime). Girth 14 first at q = 109 (12 sets, on 1294920 vertices), among them the six pure icosians i +- phi j, j +- phi k, k +- phi i, all involutions. Bipartite girth stays 14 up to q = 199. PSL(2, q): 11 (q = 59, 61), 12 (q = 79, 101), 14 (q = 139, 179, 199) and 13 (q = 181), on 1342740 vertices or more where it is 13 or 14, so nothing for (6, 13).
  - The six pure icosians alone, for every q = +-1 mod 5 below 320: girth 16 first at q = 211 (PGL, 9393720 vertices; also at 251, 269, 271, 311) and girth 15 first at q = 239 (PSL, 6825840; also at 241, 281). Generators that index PSL(2, q) and PGL(2, q) directly take 40 to 55 s for these two, and the check with two automorphisms about as long.
- **Not tried:** other primes P (norms 9, 11, 19, 29 give degrees 10, 12, 20, 30), all sets at larger q, and sets other than the two named ones at q = 211 to 320.

### Over Q(sqrt 2): girth 13 and 14, degree 8

The order is the `Z[sqrt 2]`-span of the binary octahedral group in `(-1, -1)`, with 14853 sets of norm 7 up to conjugation by the units.

- **Search:** every set modulo every prime with residue field `F_q`, `q = +-1 mod 8` up to 310; modulo `F_9`, `F_25`, `F_121` and `F_169`; and modulo products of two residue rings, up to 10.7 million vertices. The best 400 sets were also tried modulo products of three rings, up to 15 million.
  - Odd girth 13 occurs only at q = 263 and 271, both for the cube-invariant set `(1 + sqrt2/2) + (sqrt2/2)(+-i +-j +-k)`.
  - Girth 14 modulo a single prime occurs only in `PGL(2, q)` for q = 239, 257 and 281, at 13.65 million vertices or more. On fewer vertices it needs a composite modulus: `3 * (31, sqrt 2 - 23)` or `(7, sqrt 2 - 3)(41, sqrt 2 - 24)`, both for the set `sqrt2/2 + e1 (1 + sqrt2/2) i + e2 u`, with `u` in `{j, k}`.
  - No girth 15 below 15 million vertices. Norm 9, giving degree 10, reaches girth 12 at best.

### Other fields

- **Q(sqrt 13):** the maximal order of the Hamilton quaternions (24 units, class number one; found by enlarging Hurwitz tensor the integers of the field) gives degree 5 from the inert prime 2 (156 sets) and degree 4 from a prime over 3 (33 sets). Degree 5 has girth 16 in PGL(2, 101), the same order as the icosian graph, and at most 12 for q = 29, 43, 53, 61. Degree 4 has at most girth 13 in PSL(2, 29) and 14 in PSL(2, 43). No gain.
- **Q(sqrt 21), Q(sqrt 29), Q(sqrt 37):** the order built the same way has class number above one, so the method doesn't apply as it stands.

## Random generating sets and coset graphs

### Groups that can't work

- **Abelian derived subgroup** (including `AGL(1, R)` and every metacyclic group): `[x, y]` and `[x^{-1}, y]` commute, which forces a collision of words of length 7 and caps the girth at 14 whenever there are two distinct non-involutive generator pairs.
- **Abelian voltage lifts** are capped lower still (see [below](#cyclic-voltage-lifts)).

### PSL(2, p), SL(2, q) and double covers

- (4, 16): at p = 43 an exhaustive search over all 235,280 pairs of non-involutions found none, though 4 involutions work.
- PSL(2, 41) and PSL(2, 43), radius 7, k = 4: 2 pairs, 1 pair with 2 involutions, and 4 involutions each passed none of 3e6 trials.
- Random sets in PSL(2, p) mostly fail through short power relations, since involutions alone are about 1/p of the group. SL(2, q) for odd q has no involution but -I, so it does far better, at the cost of doubling the group.
- **Arithmetic matters more than the model:** rates depend on the element orders, which divide `q - 1` and `q + 1`.
  - `(4, 15)`: about 5e-4 at q = 37, and none of 2e7 at q = 31.
  - `(4, 16)` covers: about 5e-4 at q = 31, and none at q = 25, 27 or 29 (2e6, 4e7 and 4e7 trials). At q = 29 a third of the failures were generators of order 7 or 14.
  - `(6, 13)`: sets at q = 97 to 113, one per 1 to 25 million trials for q = 97 to 103.
  - `(4, 13)`: none of 3e7 at q = 17.
- **Odd k:** SL(2, q) has no non-central involution.
  - SL(2, 81) extended by the Frobenius `x -> x^9` has involutions, but its elements of order 3 (about 1/81 of the group) stopped 95% of `k = 5`, `D = 7` trials by radius 5, and none of 2e5 passed. In PSL(3, 7), 75% of `k = 5` trials failed by radius 4. Rank-1 groups keep small-order elements rarest.
  - What works for k = 5 is a voltage lift over SL(2, p) of the 2-vertex base with a loop at each vertex and 3 parallel edges, with one voltage per loop, and the identity and two others on the edges. Search it from (0, I) and (1, I). It passes like a Cayley graph of the same group, with twice the vertices. At g = 15 and p = 97, about one trial in 5 million passed.
- **Connection sets invariant under conjugation by an element of odd order s** cut the number of independent short-cycle conditions about s-fold.
  - Degree 8, girth 13, with s = 3: 1.7e-6 at p = 233, about 1e-7 at 223 and under 1.5e-8 at 211.
  - The (5, 15) two-vertex lift with s = 3 found nothing at p = 59, 61 or 67, in 2e7 to 4e7 trials each.

### Metacyclic Frobenius groups `Z_q : Z_m`

With m prime these have no elements of order below m, but the girth is at most 14, as above.

- For k = 6, D = 6 (the radius of the ball around the identity that has to be a tree), m = 13 never passed radius 5, and at order about 2.0e6 m = 211 and 401 passed none of 2e4.
- **The (6, 14) double cover, m = 101:** none of 3e7 at order 632563, though there are sets at 693769.
- Girth 9, k = 8: order 23123 passed none of 1.5e8, and 24k to 26.5k none of 2e7 per group.
- **Small orders fail:** `k = 4`, `D = 6` at 3.2k to 5.7k; `k = 6`, `D = 4` near 3k, and its double cover at 1.7k to 2.4k. q must also be large: `k = 4`, `D = 6` passed 1% at q = 233, m = 29, and nothing at q = 149, m = 37.

### Coset graphs `Cos(G; A, B)`

- **k = 5:** girth 16 at p = 149, and none at 131, 139 or 151. `SL(2, 41) x Z_5` gives a Haar graph of girth 14.
- **Even k** is impossible in `SL(2, p)`, because every subgroup of even order contains `-I`.
- **k = 6,** with a stabilizer of order 3 (`|SL(2, q)|/3` vertices): girth 13 at q = 125, and girth 15 first at q = 281.
- **k = 7, girth 14:** products help. 12 of the 216 pairs in `SL(2, 7) x PSL(2, 7) x SL(2, 7)` work, and 8 of the 1404 in `SL(2, 41) x (F_43 : C_7)`. None of about 150 other products below order 1.9e7 works, nor `SL(2, p)` (p = 211 to 337), `SL(2, p) x Z_7` (p = 83 to 167) or `SL(2, 343)` with a stabilizer of order 21 (girth 12). Factors rich in elements of order 2, 3 or 6 raise the 12-cycle count 2 to 3 times.

### Arc-transitive coset graphs `Cos(G; A, A T A)` of PSL(2, p) and PGL(2, p)

For each prime p, a scan took one A inside PSL(2, p) and the involutions T, in PSL and PGL, for which T times a generator of `A ∩ T A T` is an involution too. It compared cosets by hashes and tried one class of dihedral A, so a range without a hit is no proof that there's nothing in it.

- **A = A5** gives k = 10, 12 or 20, and did best. At k = 20 the smallest primes with girth over 12 were 17659 in PSL and 15329 in PGL, in a scan from p = 14000.
- **A dihedral of order 2k,** with girth over 12: nothing below the bounds here for k = 11 (p = 900 to 2700), 13 (1500 to 4400), 15 (4000 to 9050), 16 (6000 to 9450), 17 (6000 to 9850), 18 (11000 to 12800) or 19 (11000 to 13700). With girth over 14, the same for k = 9 (1000 to 3040), 10 (2000 to 4100) and 11 (4000 to 5930).

## Cyclic voltage lifts

An abelian lift has a zero-voltage closed walk of length `2(a+b+c)` for every theta subgraph with paths of lengths a, b, c. So lifts of K_{k+1} have girth at most 10, and a base with larger girth is needed for larger g.

A min-conflicts search on the voltages failed for (4,13) on the Robertson graph up to n = 12863, (4,14) on PG(2,3) and W(3) up to n = 9680, and (5,11) on the (5,5) amalgam up to n = 13530.

The m needed grows roughly like `W^0.64`, where W is the number of closed non-backtracking walks shorter than g per base vertex (about `k^5` for K_{k+1} and g = 7), so lifts get far from the Moore bound as k grows: about 2.3x for (4,7) and 7.7x for (10,7). Untried: non-abelian voltage groups on these bases, and lifts of a good (k,g-1) or (k,g-2) graph instead of K_{k+1}.

## Published graph collections

- `exoo-et-al-2026`'s repository has no file for (4,9) 270 among its cage and record graphs.
- SuiteSparse, sequence AG-Monien/cage: `cage_9_6` and `cage_10_6` have girth 4, not 6, and several others are larger than known graphs.
- Chord and LCF lists recalled from memory are often wrong, as one for the Robertson graph was, so check the graph.

## Checker limits

The checker runs a numpy bit-parallel search, 512 roots per pass, over edge arrays. Its time without automorphisms grows about as n^2 k. On a laptop:

| (k,g) | vertices | time |
| --- | --- | --- |
| (9,9) | 65536 | 10 s |
| (11,9) | 118098 | 42 s |
| (12,9), (12,12) | 292820, 354312 | 5 min |
| (14,9), (14,12) | 685464, 804468 | 28 min |
| (15,9) | 742586 | 38 min |
| (17,12), H(16) | 2236962 | 5.7 hours |
| (18,12), H(17) | 3017196 | 11.5 hours |

- **Size:** a witness over 500 kB, even with xz -9e, needs a generator. As xz of sparse6, (9,11) on 74368 vertices fits (385 kB), and (9,9) on 65536 doesn't (600 kB).
- **Published files that are too large:** Taghiyev's girth-9 and girth-11 graphs for k = 16 to 20 (Zenodo, doi:10.5281/zenodo.24060987) are files of 58 to 189 MB with 2 to 4.7 million vertices, so they need a generator with automorphisms.
- **Generator output:** the checker reads plain sparse6 all at once, up to 200000000 bytes, which rules out H(19) (at least 209092800 bytes in any vertex order). A witness with automorphisms is read as a stream, so H(19) with the SL(3, 19) automorphisms below is possible (not tried).

### Automorphisms

With automorphisms the checker searches only from one vertex per orbit, so up to a few thousand orbits cost seconds to minutes. What was hard to find:

- **Other elements of G_2(q):** the derivations of Zorn's algebra, solved for over Q, form a 14-dimensional algebra. Its weight vectors for the torus `diag(t1, t2, t3)` on `v` (inverse on `w`) give 12 root elements X, with integer entries, and in all of them `X^2 / 2` is integral and `X^3 = 0`. So `x_r(s) = I + s X + s^2 X^2 / 2` is an automorphism over any field, characteristic 2 included. With weights `(3, 1, -4)` the positive roots are a = 1, b = 2, a + b = 3, 2a + b = 4, 3a + b = 5 and 3a + 2b = 7, and the root groups 3, 4, 5 and 7 (order q^4) fix every neighbour of the flag (point `g = 1`, line spanned by it and `b = 1`), as checked on H(8). To move them to another flag: search the products of the five negative root elements that move the point (q^5 of them, a few seconds with numpy for q = 16) for one taking the point there, then try the q elements of the remaining negative root group for the line, and conjugate.
- **Splices of H(16),** (17,10) and (17,11) 2236960: the splice removes a point and a line, and joins only their neighbours, so the conjugated q^4 group above keeps it. `x_r(1)` and `x_r(t)` for the four roots (8 matrices) give 4890 orbits, and each check takes about 95 s instead of 8 to 14 hours. With only `x_r(1)` the group is much smaller: on H(8), 4886 orbits rather than 258.
- **Dead end, the splices of H_1(16),** (16,10) 2072062 and (16,11) 2072063: of the 1920 collineations found for H_1(16) only 4 keep the splice's point and its pairing of neighbours, leaving about 518000 orbits, roughly a quarter of the 8 to 14 hours. A splice at a flag of H_1(16) with a larger stabilizer might keep more symmetry (not tried).

## Lower bounds from excess arguments

- Kovács 1981 excludes k = l^2 + l + 3 as well as l^2 + l - 1, so it doesn't cover k = 9 or 15. A bound n(15,5) >= 230 attributed to it has no source; Brown 1967 gives 228.
- Derivable but not stated in a source: n(11,6) >= 226 (Biggs-Ito 1980 with Adriaensen-Bamberg-Williford, arXiv:2611.17855, Cor. 2.9) and n(15,6) >= 426 (Bruck-Ryser with Biggs-Ito's k not 5, 7 mod 8 and parity).

## Counting eigenvalues in Lean: where it stops

The method is in the `CageRange*` modules (odd girth) and `CageEven*` (even girth).

- **Odd girth:** in nearly every pair it stops at an integer point that satisfies all the inequalities (floating point), so more excess needs a new inequality. For k = 3 the intervals merge at girth 9 and 15 or the bounds fall short of the known ones.
- **Girth 5, with third moments:** the range for the number of eigenvalues above -1/2 has length roughly proportional to e^(3/2) / sqrt(k), so it shrinks as k grows; whether it contains an integer depends on k. It fails for excess 2 at k = 12, excess 3 at k = 8, 16 and 18, and excess 4 at k = 9 and 13 (floating point).
- **Girth 10:** there are only two counts and the traces fix them, so an order is excluded exactly when they aren't integers. Joint use of several certificates helps only from girth 14 on.
- **Girth 6, 8 and 12:** the method can't exclude the Moore order, and must not, since generalized polygons exist there for prime powers k - 1.
- **Size:** importing `CageFiveTwo` brings a certificate close to the 500 kB limit.
- **Third moments** (`CageWindowThree`, `CageEvenThree`) stop at such points too. Tried on top of them, with no effect at the first open order of 14 odd cells (floating point): tr(F_i(A) F_j(A) B^a) >= 0 for i + j > D and a <= 3; the Kesten-McKay bounds tr(B^(2m)) >= n T_(2m)(e) for m <= 5, which hold because B is the adjacency matrix of an e-regular graph; and, at girth 14 and 16, sum log|Q(x)| >= 0 over the spectrum for about 300 integer polynomials Q of degree up to 14, found by lattice reduction.
- **Size at girth 13 and 15:** a cell's evidence includes its `CageRange_<k>_<g>` modules, and certificates for more than a few further orders, one per order, then exceed 500 kB. Certificates made for the largest order and shifted to the smaller ones (`shiftW` in `CageWindowWalk`) avoid this.
- **Walk rows** (`CageWindowWalk`, `CageEvenWalk`: tr(F_j(A) (B^2 - e)) >= 0 also for j > D) stop at isolated orders. With the conditions of these files the linear program has a solution with integer counts at the first open order of every cell we tried (84 of odd girth, 51 of even girth; floating point), so better certificates alone should not go further. In three cells the larger orders are excluded again: (16,15) is open at excess 59 but not at 60 to 78, (8,16) at 40 but not at 42 to 56, and (20,16) at 150 but not at 152 to 156 (there with the traces of the walks of length 4 and 5 in B as well); these have exact certificates, not in Lean. One more condition at these three orders would give +20, +18 and +8. No effect there: walks up to length 20 (odd girth) or 24 (even girth), walks of length 4 and 5 in B at (8,16), and at (16,15) the edge limits for the far vertices (forest, Alon-Hoory-Linial) and the rows of `link_le`. At (16,15) the solution looks like a graph whose far pairs form disjoint copies of K_59,59 (eigenvalues of B near 59, -59 and 0). It also survives the condition that the nonzero eigenvalues of the integer matrix B + cI have an integer product, sum log|u + c| >= 0, for c = -1, 0, 1 and 2 one at a time and for c = 0 to 3 together (floating point).
- **Walk rows at diameter bounds:** the same rows for the degree-diameter problem (with the matrix of repeated walks) changed none of 136 cells, with moments up to its square (floating point).
- **Pitfall:** in the linear programs for the certificates, the rows for the third moments have entries near 1e-7, the solver's own tolerance, while their multipliers cost about 1e5: scale rows and columns first. When rounding to integers over 10^j, wait until the rounded bound is close to the true one; for orders near 10^9 it passes the test by luck at a much smaller j, where the positivity still fails.
- **Pitfall:** a linear program that samples the windows at grid points approximates the eigenvalue measure from inside and can exclude real graphs. Bernstein control points of the polynomials on pieces of each window approximate it from outside. Tie each window's count to the measure exactly (n times its mass), not within a tolerance.

## Pitfalls in the literature

- Araujo-Pardo-Balbuena-Héger 2010, Theorem 4, gives 1958400 for (15,12), not the survey's 1957376.
- Exoo 1996 (EJC 3, #R30) gives cubic graphs of girths 14, 15, 16 on 492, 1120 and 1400 vertices, which it calls smallest known, but Hoare's 406, S(31)'s 620 and Biggs's 990 were smaller.
- Royle's page dates several records earlier than the sources first used: (4,7) 76, 70, 67; (5,7) 272, 160, 152; (6,7) 504, 294; (7,7) 1332; (4,9) 504, 275; (8,5) 80 (Royle 2001); (12,5) 203; (4,10) 384. Its girth-5 entries before 2001 for k >= 8 are worse than Brown 1967.
