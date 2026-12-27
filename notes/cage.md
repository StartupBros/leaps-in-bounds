# Cages

Generators and search programs mostly aren't kept in the repository. Each certificate's `notes` has enough to rebuild its graph.

## Algebraic constructions

### Girth 5 and 6

- **Girth 5, amalgams:** points `(x,y)` with `x` in `0..k-3`, lines `[m,b]` with `m` in `0..k-3`, and `y, b` in `Z_q` for the smallest prime `q >= max(k-2, 5)`. Join `(x,y) ~ [m,b]` when `y = mx + b`, plus the inner cycles `(x,y) ~ (x,y±1)` and `[m,b] ~ [m,b±2]`. This is `k`-regular of girth 5 on `2(k-2)q` vertices, since a 4-cycle would need `±1 = ±2`. It matches n(5,5) = 30 and n(6,5) = 40, and is 5 to 50% above the records for k = 8..20. With Cayley inner graphs on an abelian group each block can only carry a cycle. Two ways past that: field-based inner graphs from the elliptic-semiplane papers (Funk; Abajo, Araujo-Pardo, Balbuena and others), or the 2(q^2 - 1) graph below with non-Cayley inner graphs.
- **Brown's bounds:** Brown 1967 (CJM), (4.1), gives n(k,5) <= 2q(k-2) for a prime power q >= max(5, k-2), the same as O'Keefe-Wong 1984's Theorem 1. Brown 1967 (J. London Math. Soc.), Theorem (5.3), gives n(k,6) <= 2qk for a prime power q >= k (points and lines of the biaffine plane over GF(q), restricted to `k` slopes and `k` x-values).
- **Projective plane minus a flag, 2(q^2 - 1) vertices, degree q, girth 6:** points (x, y) other than (0, 0) and lines [a, b] other than [0, 0] over GF(q), joined when ax + by = 1. Two vertices fewer than Brown's 2q^2.
- **The same graph with inner graphs, girth 5 ((9,5) 96 with q = 7, (16,5) 336 with q = 13):** add a graph G inside each class of points on a line through the origin and a graph H inside each class of parallel lines. Each class is a copy of Z_(q-1), by the powers of a primitive root. A 4-cycle through two points of a class and two lines of a class needs an edge of G and an edge of H with the same difference up to sign, so any G and H of girth at least 5 with disjoint sets of differences work, Cayley graphs or not. For q = 7: the hexagons 0-1-2-3-4-5 and 0-2-4-1-5-3. For q = 13: two cubic graphs with differences in {1, 2, 3} and in {4, 5, 6}, from a backtracking search over the ways to split the six differences.
- **Baer-subplane deletion (k = 15, 16 at girth 6):** PG(2,16) as the cyclic plane of a perfect difference set mod 273, found by a search over unions of orbits of the multiplier 2. The residue classes mod 13 are 13 disjoint Baer subplanes, and deleting t of them leaves a (17 - t)-regular graph on 42(13 - t) vertices (built for t = 1 and 2).
- **(7,6) 90:** Z_15 acting on three orbits of points and three of lines, from a 3 x 3 table of subsets of Z_15 with sizes 1, 3, 3 in every row and column, found by backtracking in 3 s. The same search with one orbit, for Z_45 and for Z_3 x Z_15 (a relative difference set), found nothing.
- **(8,5) 80:** points and lines are the elements of a group of order 40 with a normal subgroup N of order 5, joined when y = x d for d in a set D of six elements whose quotients d d'^-1 are all different and outside N, with a pentagon added in each coset of N (step 1 for points, step 2 for lines). That needs every element of D to act on N as 1 or -1. The groups Z_5 : Z_8 (any action, Z_40 included) and Z_5 : (Z_4 x Z_2) with the trivial action or an action of order 4 have no such D (exhaustive within this form). Z_5 : (Z_4 x Z_2) with Z_4 acting by inversion has one, and the search stopped there.

### Girth 7

- **(17,7) 8480:** Construction 1 of Abreu, Araujo-Pardo, Balbuena, Labbate and Salas: delete a vertex x of the incidence graph of W(3,16), its neighbours and the neighbours of all but two of them, and add perfect matchings among the neighbours of the deleted vertices.
  - Pitfall: the matchings can't be chosen as freely as Lemma 6 of the paper reads. Two deleted points on different lines through x have q common neighbours besides x, which give lines of their two sets that meet. Labels in increasing order with the 1-factorization {infinity, c}, a + b = 2c (mod 15), gave girth 6 (one attempt).
  - What works: with x = (1,0,0,0) and the form x0 y1 - x1 y0 + x2 y3 - x3 y2, pair the lines on a deleted point (a, 0, 1, m) by the involution v -> (v0 + m v1, v1, v2, v3). In suitable labels by GF(16), the correspondence between the lines on two deleted points is then a translation and the matching for m is x ~ x + m, so matchings with different m share no pair. This uses q even, as the paper's theorem does.
- **`W(q)` opposite a flag (`D(3, q)`) plus a perfect matching never has girth 7:** exact SAT over all cycles of length at most 6 is unsatisfiable for matchings inside classes (q = 4, 8), same-type matchings at distance at least 6 (q = 4), and q = 5. So beating Kiss's `n(q+1, 7) <= 2q^3 + q^2 + 2q` (arXiv:2312.05620, Theorem 11) needs more than `q^2 + 2` vertices of `W(q)` deleted. Adding edges on `B_2(0)` in `W(3, 8)` and `W(3, 16)` can't reach girth 7 either, because generalized quadrangles have diameter 4.

### Girth 8

- **`k = q+1`, q a prime power:** the incidence graph of W(q). Its lines are the totally isotropic lines of PG(3,q) for `x0y1 - x1y0 + x2y3 - x3y2`.
- **`k = q`:** delete from W(q) the points collinear with a point P and the lines meeting a line L through P, leaving `2q^3` vertices. For k = q - 1 also remove a perfect matching.
- **(16,8) 8032:** Bamberg, Bishnoi and Royle's Theorem 4.1 with a Baer subplane of the plane P^perp of W(3,16): 353 points and 353 lines are deleted.
- Gács-Héger 2008, Theorem 5.2, gives 2(k^3 - 2k) vertices for (k,8). The paper wasn't read, so those graphs weren't built.

### Girth 9: class cycles on the split Cayley hexagon

- **The base:** Van Maldeghem's coordinates (Generalized Polygons, 1998, Section 3.5, in the form of De Kaey, Offer and Van Maldeghem, Innov. Incidence Geom. 4, 2006). The points opposite a point p and the lines opposite a line L through p form a q-regular subgraph of H(q), of girth 12 on `2q^5` vertices. The girth-9 certificates' notes give the equations. Each point `(a, l, a', l', x)` has lost the line `[a, l, a', l']`, and the q points that shared it form a class. Lines form classes dually.
- **Class cycles:** add a 2-regular structure inside every class. The only cycles of length at most 8 are then 8-cycles alternating point-class, hexagon and line-class edges, as replacing each run of class edges by the 2-path through the deleted element shows. They fall into two families, solved from one point by computer algebra: A is `(d, e, -d, -e)` with equal a and equal k, and B is `(d, e, d, e)` with `e = alpha^2 d / 2`, empty in characteristic 2. Translations `x ~ x +- c` always close family A, so they give girth 8, as does any structure invariant under a group regular on the points.
- **What works:**
  - q = 13 and 17: `x ~ x +- 1` on point classes and `y ~ y +- D(b)` on line classes, with D nonsquare and properly colouring `b -> b + 1`.
  - q = 11: shift tables from an exact count of both families.
  - q = 16: point classes run through `a^-2 SIGMA + l/a^2 + a'/a` and line classes through TAU, for Hamiltonian cycles SIGMA and TAU of GF(16)'s additive group. Keeping only a, k != 0 gives degree 17 on `2 * 15 * 16^4` vertices, and also dropping a = k = 1 gives degree 16 on `2 * 14 * 16^4`.
- **Dead ends:**
  - Point-line pairs through classmates close cycles of length at most 8.
  - For q <= 8, a class is too small to hold a cycle of length 9.
  - "Secondary" class cycles on further deleted elements, of degree `q + 2 + s` on `2q^4(q - s)` vertices, give girth 7 with simple rules at q = 16.
  - Taghiyev's (9,9) matching on B(8) has a trivial stabilizer, and translation matchings give girth 4 or 6.
  - No 2-factor of far pairs on B(q) is invariant under the unipotent group of order q^4, for q = 4, 5 and 7 (exhaustive search).

### Girth 10 and 11: excision and splicing

- **(3,11) from the Tutte 12-cage:** delete an edge with the four other neighbours of its ends, and suppress the 8 vertices left with degree 2 (112 vertices). Of the four trees on 6 vertices with maximum degree 3, only this one keeps girth 11 (all 6-vertex subtrees were tried).
- **Exact-girth splicing** (`hashimoto-2026-cages`, `https://doi.org/10.5281/zenodo.24858352`, code and Lean 4 proofs at `https://github.com/ramuza0113-sketch/cage-problem-lean4`): vertex-matching (delete a vertex and pair its neighbours: girth `2d -> 2d - 1`, even `k`, `N - 1`), double-matching (`2d -> 2d - 1`, odd `k`, `N - 2`) and bipartite edge-bijection (delete an edge's ends and match their neighbourhoods: `2d -> 2d - 2`, all `k >= 3`, `N - 2`). They apply to any girth-12 graph, such as `H(q)`, its excision `H_1(q)` below, and the `(15, 12)` subgraph of order `1958400` (`araujopardo-balbuena-heger-2010`, Theorem 4).
  - The generators in the repository take other q by adding the field to their table and choosing the base graph and splice. Before changing q, check that the rewritten code still gives the old outputs byte for byte. Those for q = 11 and 13 run in 33 s to 2 min and print 6 to 20 MB; q = 16 takes 334 to 397 s and prints 61 to 73 MB.
- **Repeated edge-bijection splices of `H(q)`:** splices far apart combine, each removing 2 vertices, with the result still `(q + 1)`-regular, bipartite and of girth 10.
  - A randomized greedy search picks a random edge xy and up to 8 to 20 random pairings, and keeps the splice if a bidirectional search (8 layers in all) from the ends of each new edge finds no cycle shorter than 10. Only the new edges need checking, since any new short cycle uses one.
  - It fit 163 splices into H(7), 187 into H(8), 199 into H(9), 274 into H(11), 319 into H(13) (stopped early), 445 into H_1(11) and 552 into H_1(13), in under a minute (q = 7) to about 10 min (q = 11). The counts grow slowly with q, since the constraint is how many edges can be packed far apart in a graph of diameter 6.
  - Choosing each pairing by matching is better: test each of the `q^2` candidate new edges alone, then take a random perfect matching of the compatible pairs. This gave 184 for H(7), 255 for H(8) and 335 for H(9), in minutes. At q = 17 those tests are too slow, and random pairings gave 447 in about 20 min (stopped early).
  - A generator that builds H(q) and applies listed splices needs about 160 bytes a splice.
- **Repeated vertex matchings for girth 11:** in H(7) only 15 fit before every further one closes a cycle shorter than 11 (same-side pairings make odd cycles).
- **Bipartite double covers for even girth:** the tensor product with K_2 has girth equal to the least of the graph's even cycle lengths and twice its odd ones. So a graph of odd girth g with a (g + 1)-cycle gives `n(k, g + 1) <= 2 n(k, g)`. For k = 11, 13 and 15, the girth-9 graphs on `2 q^5` vertices (`taghiyev-2026-11-10-girth-9`, or H(q) opposite a flag plus class cycles) work as bases. Printing the lifted root elations and the layer swap as automorphisms (32 and 38 orbits for k = 13 and 15) cuts the check to 13 s and 47 s.
- **Adding a perfect matching to H(q) opposite a flag** (q-regular, bipartite, `2 q^5` vertices), aiming at `(q + 1, 10) <= 2 q^5`, didn't work. Each point has a few lines at distance 9 (48 for q = 4, 40 for q = 5), and random perfect matchings among those pairs close cycles of length 4 to 8 through two matching edges (q = 4). In D(5, q) (girth 10 with the equations l11 - p11 = l1 p1, l12 - p12 = l11 p1, l21 - p21 = l1 p11, l22 - p22 = l1 p12), the matchings p -> [A p + c] with A diagonal reached girth 8 at best in 2000 trials (q = 5).
- **D(5,q), degree q, girth 10, `2 q^5` vertices:** Lazebnik, Ustimenko and Woldar 1997, Theorem A; used for (7,10) 33614.

- **Cyclic excision with conflict counts for girth 10.** In the quadric model of H(9) below use the matrix with rows (0,0,1), (1,0,0), (0,1,t) over F_3[t]/(t^2+1). Its 1460 orbits of size 91 give a small voltage graph. Delete independent orbits and match the ten neighbours at each deleted vertex, transporting port numbers by the cyclic action. Keep parallel incidences of the quotient distinct even when they lead to the same orbit.
  - At each potential centre count the 10-cycles through each pair of incident edges. The sum for a matching estimates the cost of adding it. These cycles are detected by pairs of length-five non-backtracking walks with distinct first steps meeting at their ends. After a move, update only cycles meeting changed vertices or matching edges. When enumerating from each of j affected locations on a cycle, charge 2520/j at each to avoid double counting. A zero count alone does not certify a simultaneous orbit move.
  - Greedy packing with rollback reached 30 orbits (mt19937 seed 126), small random removals and refills reached 32. To escape, sample low-cost matchings, trace the obstructing cycles to earlier matching edges, undo a small set of orbits hitting those cycles and try to refill. This reached 34 orbits, then 35 allowing repeated quotient neighbours (seed 8127). A short tabu tenure on recently changed orbits reached 37 line orbits (seed 67561). Check any restored centres too. In the final graph each new edge must have disjoint closed radius-four balls from its two ends with that edge omitted. A full girth check also establishes equality.
  - With descending orbit and phase labels, sparse6 has runs of rows of ten 18-bit records. An XZ delta filter at distance 30 bytes before LZMA2 compresses the graph and a shift permutation together to under 100 kB.

### Girth 12

- **`k = q+1`:** the incidence graph of the split Cayley hexagon H(q), which meets the Moore bound. Points are on `X0X4 + X1X5 + X2X6 = X3^2`, and lines are the lines on it with `p12=p34, p54=p32, p20=p35, p65=p30, p01=p36, p46=p31`. The last equation is often misremembered as `p46=p03`, which gives the wrong number of lines. H(q) can also be built from the split octonions.
- **`k = q`, 1-good structures:** Bamberg, Bishnoi and Royle's give 31556, 314116 and 729404 vertices for q = 7, 11 and 13.
- **Bilateral `(1, 0) + (0, 1)` excision, `H_1(q)`:** in any `r`-regular bipartite incidence system, the union of a point-closed `(s, 0)`-structure and a line-closed `(0, s)`-structure is an `s`-good structure with line count `|L_1| + |L_2| - |L_1 cap L_2|`. Pair the conic-cone 4-space `S = {e = 0, f = a}` in `Q(6, q)` (`q^4 + 3q^3 + q^2 + q + 1` lines) with the hyperbolic hyperplane `a + c + lambda f = 0` (`q^3 + 2q^2 + 2q + 1` lines), which share `(q + 1)^2` lines. This gives `n(q, 12) <= 2(q^5 - 3q^3 - q^2)` for every prime power `q >= 4`.
  - **Which lambda:** those of the form `gamma(gamma - 1)` with `gamma` in `F_q \ {0, 1}` and `2*gamma != 1` (2 and 6 for q = 7; 1, 2, 6 and 9 for q = 11; 2, 4, 6, 7 and 12 for q = 13; seven values for q = 16). Over every lambda for q = 7, 11 and 13, and for q = 16, the deletion leaves a q-regular graph, and only these reach the formula. lambda = -1/4 (gamma = 1/2) gives 2q^2 more vertices, the orders of Bamberg, Bishnoi and Royle; the other nonzero lambda give 4q^2 more, and lambda = 0 more still.
  - **Pitfall:** the `(7, 12)` generator uses lambda = 6 = -1, which has the right form only when gamma^2 - gamma + 1 has a root, as for q = 7 and 13 but not 11.
  - **Characteristic 3** (`q = 3^e`): applying the Plucker Tits polarity to `S' = {b = 0, d = a}` gives `3q^3 + 3q^2 + q + 1` lines, `3q^2 + 12q + 1` of them shared with S, so `n(3^e, 12) <= 2(3^{5e} - 5 * 3^{3e} + 11 * 3^e)`.

## Cayley graphs from quaternion orders

### The method

- **Simply transitive sets:** take a maximal order of class number one in a definite quaternion algebra, over Q or a totally real field, and a prime P with totally positive generator pi. The elements of norm a power of pi act on the (N(P) + 1)-regular tree, transitively on vertices, and the units fix a vertex. Any set of N(P) + 1 elements of norm pi that is closed under conjugation up to scalars, and takes that vertex to each of its neighbours, generates a group acting simply transitively on the tree.
- **Reduction:** modulo a prime Q with residue field F_q, this gives a Cayley graph of PGL(2, q) (pi a non-square mod Q, bipartite) or PSL(2, q), with no short cycles except those forced by congruences mod Q. The LPS generators are one choice among many, and other sets often do better at a given q.
- **Girth test:** a search over reduced words from the identity, exact for a Cayley graph. Check record graphs whole.
- **Class number:** Eichler's mass formula. If the mass of one class with the order's unit group already gives the total, the class number is one.

### Over Q (degrees 4, 6 and 8)

- **LPS graphs X^{5,q}** (degree 6), bipartite, for every prime q < 200: girth 6 for q = 7; 8 for 13, 17, 23; 10 for 37, 47; 12 for 43, 53, 67, 73, 83, 97, 103, 107, 113; and 14 for 127, 137, 157, 163, 167, 173, 193, 197. This is 2 * ceil(2 * log_5 q), except for q = 43 and 53, where it is 2 more. The formula puts girth 16 first at q = 283 (22664904 vertices, not built).
- **All sets in all orders:** the class-number-one orders are those of discriminant 2 (Hurwitz), 3, 5, 7 and 13: Z<1, i, j, (1+i+j+k)/2> in (-1,-1); Z<1, i, (1+j)/2, (i+k)/2> in (-1,-3) and in (-1,-7); and Z<(1+j+k)/2, (i+2j+k)/4, j, k> in (-2,-5) and in (-2,-13). Up to conjugation by the units they have 7, -, 2, 2, 1 sets for p = 3 and 152, 14, -, 4, 1 for p = 5.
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

- **The order:** in `(-1, -1)`, the `Z[sqrt 2]`-span of the binary octahedral group (48 units) is maximal, of class number one (proved by the mass formula: `|zeta_K(-1)|/2 = 1/24`). With `pi = 3 + sqrt 2`, of norm 7, there are 14853 sets up to conjugation by the units. To reduce, map `i -> ((0, 1), (-1, 0))` and `j -> ((x, y), (y, -x))` with `x^2 + y^2 = -1`.
- **Search:** every set modulo every prime with residue field `F_q`, `q = +-1 mod 8` up to 310; modulo `F_9`, `F_25`, `F_121` and `F_169`; and modulo products of two residue rings, up to 10.7 million vertices. The best 400 sets were also tried modulo products of three rings, up to 15 million.
  - Odd girth 13 occurs only at q = 263 and 271, both for the cube-invariant set `(1 + sqrt2/2) + (sqrt2/2)(+-i +-j +-k)`.
  - Girth 14 modulo a single prime occurs only in `PGL(2, q)` for q = 239, 257 and 281, at 13.65 million vertices or more. On fewer vertices it needs a composite modulus: `3 * (31, sqrt 2 - 23)` or `(7, sqrt 2 - 3)(41, sqrt 2 - 24)`, both for the set `sqrt2/2 + e1 (1 + sqrt2/2) i + e2 u`, with `u` in `{j, k}`.
  - No girth 15 below 15 million vertices. Norm 9, giving degree 10, reaches girth 12 at best.

### Other fields

- **Q(sqrt 13):** the maximal order of the Hamilton quaternions (24 units, class number one; found by enlarging Hurwitz tensor the integers of the field) gives degree 5 from the inert prime 2 (156 sets) and degree 4 from a prime over 3 (33 sets). Degree 5 has girth 16 in PGL(2, 101), the same order as the icosian graph, and at most 12 for q = 29, 43, 53, 61. Degree 4 has at most girth 13 in PSL(2, 29) and 14 in PSL(2, 43). No gain.
- **Q(sqrt 21), Q(sqrt 29), Q(sqrt 37):** the order built the same way has class number above one, so the method doesn't apply as it stands.

### Composite moduli, kernel splices and one degree less

- **Composite moduli:** by the Chinese remainder theorem, the graphs above can be reduced modulo a product of primes, giving Cayley graphs of products of groups `PGL(2, F)`. The girth of `X^{p,n}` is the least m for which some primitive quaternion of norm `p^m` has `a0` odd and `a1, a2, a3` divisible by `2n`, often above the LPS bound. Examples: `X^{5, 7 * 31}` has girth 16 on 4999680 vertices. The six pure icosians give girth 14 modulo `3 * P11`, the best of all 7238 sets over products of two residue fields, and girth 16 modulo `P11 * P19`.
- **Kernel splice (proved):** take a Cayley graph of girth 2d and even degree, and a normal subgroup N whose quotient Cayley graph has girth at least d + 1. Delete each element n of N, and join `n s` to `n s^-1` for each inverse pair s. The result has girth 2d - 1 on `|G| - |N|` vertices.
- **One degree less (proved):** in a bipartite Cayley graph, the edges `{y, y s}` with y on one side form a perfect matching, and removing it doesn't lower the girth. When the generators have odd order, take instead a perfect matching of the Schreier graph on the q + 1 points of the projective line. Labelling each point with the generator that matches it, the edges `y -- y s` form a perfect matching of the Cayley graph, invariant under the Borel subgroup. From degree 6 to 5 this gives nothing near the known graphs.

## Random generating sets and coset graphs

### Groups that can't work

- **Abelian derived subgroup** (including `AGL(1, R)` and every metacyclic group): `[x, y]` and `[x^{-1}, y]` commute, which forces a collision of words of length 7 and caps the girth at 14 whenever there are two distinct non-involutive generator pairs.
- **Abelian voltage lifts** are capped lower still (see [below](#cyclic-voltage-lifts)).

### PSL(2, p) and PGL(2, p)

- Inverse pairs in `PSL(2, p)`, or in `PGL(2, p) \ PSL(2, p)` for bipartite graphs, reached (7, 10) at p = 29, (5, 13) at p = 83, (5, 14) at p = 73, and (4, 15) and (4, 16) at p = 47.
- **Involutions reach smaller primes:** (4, 16) from 4 involutions at p = 43, where an exhaustive search over all 235,280 non-involution pairs found none; (5, 13) from 2 inverse pairs and 1 involution in `PSL(2, 61)`; and (5, 14) from the same in `PGL(2, 67) \ PSL(2, 67)`.
- PSL(2, 41) and PSL(2, 43), radius 7, k = 4: 2 pairs, 1 pair with 2 involutions, and 4 involutions each passed none of 3e6 trials.

### SL(2, q) and bipartite double covers

Random sets in `PSL(2, p)` mostly fail through short power relations `w^m = 1`: involutions alone are about `1/p` of the group. In `SL(2, q)` (q odd) the only involution is `-I`, so these mostly vanish, at the cost of doubling the group. The search draws random sets, grows the ball of radius `D` around the identity by reduced words in a hash set, and stops at the first repeat; a tree means girth at least `2D + 1`. For `k = 6`, `D = 6` it runs about 20000 trials a second on one core, in about 150 lines of C.

- **Model:** with `P(pass) = e^(-E)`, the rates for `k = 6`, `D = 6` at `q = 127, 151, 181` (1.5e-4, 2.6e-3, 1.7e-2) fit `E = 12.05e6 / |SL(2, q)| + 371 / q`. The first term is close to the number of cyclic classes of reduced words of length at most 12 over the group order, and the second covers the power relations. `PSL(2, p)` at the same p passed 0 of 20000.
- **Arithmetic matters more than the model:** rates depend on the element orders, which divide `q - 1` and `q + 1`.
  - `(4, 15)`: about 5e-4 at q = 37, and none of 2e7 at q = 31.
  - `(4, 16)` covers: about 5e-4 at q = 31, and none at q = 25, 27 or 29 (2e6, 4e7 and 4e7 trials). At q = 29 a third of the failures were generators of order 7 or 14.
  - `(6, 13)`: sets at q = 97 to 113, one per 1 to 25 million trials for q = 97 to 103.
  - `(4, 13)`: none of 3e7 at q = 17.
- **Bipartite double cover:** `Cay(G x Z_2, S x {1})` has girth equal to the least of the even relation lengths of `S` and twice the odd ones. The same ball, keyed by element and depth parity, tests it: a tree of radius `D` gives girth at least `2D + 2`. SL(2, q) is perfect, so it has no bipartite Cayley graphs of its own.
- **Odd k:** SL(2, q) has no non-central involution.
  - SL(2, 81) extended by the Frobenius `x -> x^9` has involutions, but its elements of order 3 (about 1/81 of the group) stopped 95% of `k = 5`, `D = 7` trials by radius 5, and none of 2e5 passed. In PSL(3, 7), 75% of `k = 5` trials failed by radius 4. Rank-1 groups keep small-order elements rarest.
  - What works for k = 5 is a voltage lift over SL(2, p) of the 2-vertex base with a loop at each vertex and 3 parallel edges, with one voltage per loop, and the identity and two others on the edges. Search it from (0, I) and (1, I). It passes like a Cayley graph of the same group, with twice the vertices. At g = 15 and p = 97, about one trial in 5 million passed.
- **Connection sets invariant under conjugation by an element of odd order s** cut the number of independent short-cycle conditions about s-fold.
  - s = 5 raised the k = 10, girth 9 pass rate over `SL(2, 71)` from 8e-6 to 5.8e-3. Even s doesn't help.
  - Degree 8, girth 13, with s = 3: 1.7e-6 at p = 233, about 1e-7 at 223 and under 1.5e-8 at 211.
  - The (5, 15) two-vertex lift with s = 3 found nothing at p = 59, 61 or 67, in 2e7 to 4e7 trials each.

### Metacyclic Frobenius groups `Z_q : Z_m`

With m prime these have no elements of order below m, but the girth is at most 14, as above.

- **k = 6, D = 6:** m = 13 never passed radius 5. At order about 2.0e6, m = 101 passed 6e-4 of trials, against 1.5e-4 for SL(2, 127), and m = 211 and 401 passed none of 2e4.
- **The (6, 14) double cover, m = 101:** sets at orders 816181 and 693769, and none of 3e7 at 632563.
- **Girth 9** suits them, since the order `q m` can be tuned. For `k = 8`, `D = 4`, orders 30k to 38k passed about 1e-6 of trials, and 28177 (q = 1483, m = 19) passed 3 of 1e8. Order 23123 passed none of 1.5e8, and 24k to 26.5k none of 2e7 per group.
- **Small orders fail:** `k = 4`, `D = 6` at 3.2k to 5.7k; `k = 6`, `D = 4` near 3k, and its double cover at 1.7k to 2.4k. q must also be large: `k = 4`, `D = 6` passed 1% at q = 233, m = 29, and nothing at q = 149, m = 37.

### Coset graphs `Cos(G; A, B)`

With A and B of order k meeting trivially, these are bipartite, k-regular on `2|G|/k` vertices, and edge-transitive. The girth is at least `2r + 2` exactly when the alternating words of length at most r are distinct. In `SL(2, p)`, `tr(ab)` fixes a pair of cyclic subgroups up to conjugacy, so each prime gives about p/2 graphs, all of them scanned.

- **k = 5:** girth 16 at p = 149, and none at 131, 139 or 151. `SL(2, 41) x Z_5` gives a Haar graph of girth 14.
- **Even k** is impossible in `SL(2, p)`, because every subgroup of even order contains `-I`.
- **k = 6,** with a stabilizer of order 3 (`|SL(2, q)|/3` vertices): girth 13 at q = 125, and girth 15 first at q = 281.
- **k = 7, girth 14:** products help. 12 of the 216 pairs in `SL(2, 7) x PSL(2, 7) x SL(2, 7)` work, and 8 of the 1404 in `SL(2, 41) x (F_43 : C_7)`. None of about 150 other products below order 1.9e7 works, nor `SL(2, p)` (p = 211 to 337), `SL(2, p) x Z_7` (p = 83 to 167) or `SL(2, 343)` with a stabilizer of order 21 (girth 12). Factors rich in elements of order 2, 3 or 6 raise the 12-cycle count 2 to 3 times.

## Cyclic voltage lifts

Lifts of a small base graph over `Z_m`: K_{k+1} for g <= 10; Petersen, Heawood or the incidence graph of PG(2,3) for larger g; the Robertson graph or the (5,5) amalgam for odd g >= 11.

The search is min-conflicts: fix the voltages on a spanning tree to 0, and for each other edge in random order count, for every voltage, the closed non-backtracking walks shorter than g through that edge that it would make zero. Pick a least-conflict voltage, with 5% random moves. Each m was given 30 to 200 s of CPU, stepping m down by about 7% until it failed.

An abelian lift has a zero-voltage closed walk of length `2(a+b+c)` for every theta subgraph with paths of lengths a, b, c. So lifts of K_{k+1} have girth at most 10, and a base with larger girth is needed for larger g.

What it reached (orders, with a literature value in brackets where one was compared):

| Girth | Base | Values |
| --- | --- | --- |
| 7 | K_{k+1} | (4,7) = 120 (67), (5,7) = 180 (152), (6,7) = 490 (294), (7,7) = 1096, (8,7) = 2142, (9,7) = 4030, (10,7) = 7051, (13,7) = 26040 |
| 9 | K_{k+1} | (3,9) = 60 (58), (4,9) = 325 (270), (5,9) = 1434 |
| 10 | K_{k+1} | (3,10) = 72 (70), (4,10) = 450 (320), (5,10) = 2484 (1296), (6,10) = 11200 |
| 11 | Petersen, Robertson | (3,11) = 220 (112), (4,11) = 2793 |
| 13, 15 | Petersen | (3,13) = 490 (272), (3,15) = 920 (620) |
| 14, 16 | Heawood | (3,14) = 616 (384), (3,16) = 1540 (936) |

It failed for (4,13) on the Robertson graph up to n = 12863, (4,14) on PG(2,3) and W(3) up to n = 9680, and (5,11) on the (5,5) amalgam up to n = 13530.

The m needed grows roughly like `W^0.64`, where W is the number of closed non-backtracking walks shorter than g per base vertex (about `k^5` for K_{k+1} and g = 7), so lifts get far from the Moore bound as k grows: about 2.3x for (4,7) and 7.7x for (10,7). Untried: non-abelian voltage groups on these bases, and lifts of a good (k,g-1) or (k,g-2) graph instead of K_{k+1}.

## Published graph collections

Sources of graphs that can be converted to witnesses (check regularity and girth, keep the vertex numbering, convert to sparse6):

- **Exoo's cage page** (https://isu.indstate.edu/ge/CAGES/): adjacency lists for (3,14), (3,16), (4,7), (4,9), (4,10), (5,10), (7,7), (7,8), (10,5), (12,5) and (13,5), and a 1998 note on girth 5. Its 1999-2003 snapshots list some girth-5 values worse than that note.
- **Exoo et al. 2026** (`exoo-et-al-2026`, arXiv:2511.07247; repository https://github.com/AGT-Kulak/smallRegGirthGraphs, GPL-3.0): graph6 files. Each girth-7 file holds many graphs. Version 3 improves on the journal version for (5,9) (n1056_k5_g9.g6). No file for (4,9) 270 was found among its cage and record graphs.
- **House of Graphs cages page:** rendered by JavaScript, but its text (record table, dated updates, references) is in the script bundle `https://houseofgraphs.org/assets/index-*.js`, linked from the page's HTML. The graphs are at `https://houseofgraphs.org/data/cages/k<k>_g<g>_n<n>.g6` or `.s6`, and include personal communications. Millions's deposit (doi:10.5281/zenodo.24695543) credits its girth-7 construction to A. Canli's repositories (github.com/arhancanli), which weren't read.
- **SuiteSparse Matrix Collection**, sequence AG-Monien/cage (https://cise.ufl.edu/research/sparse/MM/AG-Monien/cage.tar.gz): `cage_3_9.1`, `cage_3_13` and `cage_3_15` are usable. Pitfall: `cage_9_6` and `cage_10_6` have girth 4, not 6. Several others are larger than known graphs.
- **Taghiyev's Zenodo deposits** (CC BY 4.0; doi:10.5281/zenodo.24060987, zenodo.24121626, zenodo.24114698), AI-assisted: sparse6 files for girths 7, 9, 10, 11, 13 and 14. The girth-9 and girth-11 graphs for k = 16..20 are files of 58 to 189 MB with 2 to 4.7 million vertices, most described as built from H(q), so a generator for that construction could build them.
- **LCF notation:** `[-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29]^5` is a cubic graph of girth 10 on 70 vertices. Chord and LCF lists recalled from memory are often wrong, as one for the Robertson graph was, so check the graph.
- Royle's "Cages of higher valency" page is archived 1999-2008; later snapshots weren't retrievable. The scanned copy of Bannai-Ito 1973 couldn't be decoded.

## Checker cost and size limits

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

- **Runs in parallel** slow each other: the splices for q = 13 took 48 to 66 min two or three at a time, against 28 min alone. A C version of the same search gained about tenfold at 300,000 vertices but only 1.6 to 5 times at 800,000.
- **Size:** a witness over 500 kB, even with xz -9e, needs a generator or attestation. As xz of sparse6, (8,9) 38871, (8,11) 39177 and (9,11) 74368 fit (268, 285 and 385 kB), and (9,9) 65536 doesn't (600 kB).
- **Generator output:** the checker reads plain sparse6 all at once, up to 200000000 bytes, which rules out H(19) (at least 209092800 bytes in any vertex order). A witness with automorphisms is read as a stream, so H(19) with the SL(3, 19) automorphisms below is possible (not tried).
- **Screening local changes:** every new short cycle of a spliced graph passes through a new edge, so a search of radius r from each vertex on a new edge finds all cycles of length up to 2r + 1. For H(13) with 319 splices, r = 4 from 8294 vertices took 29 s in C. This doesn't replace the checker, but it decides whether a full run is worth it.

### Automorphisms

A witness can give automorphisms of its graph (see the Cages section of `certificates/README.md`), and the checker then searches only from one vertex per orbit. Up to a few hundred orbits cost about one pass of 512 roots, and a few thousand only a few passes. Groups used so far:

- **Cayley graphs joining x to x s:** left multiplication by group elements. For PGL(2, 157), `[[1, 1], [0, 1]]` and `[[0, 1], [1, 0]]` generate PSL(2, 157), with 2 orbits. A 3869736-vertex check took 20 s instead of 18.7 hours.
- **H(q) in the quadric coordinates of the generators,** with points `(a, v, w)`, `v = (b, c, d)` and `w = (e, f, g)`, and lines from Zorn's vector-matrix product: `(a, v, w) -> (a, A v, A^-T w)` for A in SL(3, q) is an automorphism of the split octonions, so a collineation. The cyclic permutation matrix and `I + E_12` generate SL(3, p) for prime p; for q = 16, `diag(t, 1/t, 1)` is added. This gives 6 orbits (4 of points, 2 of lines). H(16) and H(17) checked in 28 s and 39 s.
- **Other elements of G_2(q):** the derivations of Zorn's algebra, solved for over Q, form a 14-dimensional algebra. Its weight vectors for the torus `diag(t1, t2, t3)` on `v` (inverse on `w`) give 12 root elements X, with integer entries, and in all of them `X^2 / 2` is integral and `X^3 = 0`. So `x_r(s) = I + s X + s^2 X^2 / 2` is an automorphism over any field, characteristic 2 included. With weights `(3, 1, -4)` the positive roots are a = 1, b = 2, a + b = 3, 2a + b = 4, 3a + b = 5 and 3a + 2b = 7, and the root groups 3, 4, 5 and 7 (order q^4) fix every neighbour of the flag (point `g = 1`, line spanned by it and `b = 1`), as checked on H(8). To move them to another flag: search the products of the five negative root elements that move the point (q^5 of them, a few seconds with numpy for q = 16) for one taking the point there, then try the q elements of the remaining negative root group for the line, and conjugate.
- **Splices of H(16),** (17,10) and (17,11) 2236960: the splice removes a point and a line, and joins only their neighbours, so the conjugated q^4 group above keeps it. `x_r(1)` and `x_r(t)` for the four roots (8 matrices) give 4890 orbits, and each check takes about 95 s instead of 8 to 14 hours. With only `x_r(1)` the group is much smaller: on H(8), 4886 orbits rather than 258.
- **H_1(16),** (16,12) 2072064: the collineations that keep the cone S `{e = 0, f = a}` and the hyperplane `a + c + f = 0`. Testing the root and torus elements gives the torus element `(b, c, d) -> (b/t, c, t d)`, `(e, f, g) -> (t e, f, g/t)`, the root group of 3a + 2b, and in characteristic 2 one more involution, x_{-a}(1). These generate a group of order 480, or 1920 with the Frobenius map: 1156 orbits, checked in about 70 s. Over Q the stabilizer in the Lie algebra is 3-dimensional, but the third direction N has a non-integral `N^2 / 2`, so it gives no elements in characteristic 2.
- **Dead end, the splices of H_1(16),** (16,10) 2072062 and (16,11) 2072063: of those 1920 elements only 4 keep the splice's point and its pairing of neighbours, leaving about 518000 orbits, roughly a quarter of the 8 to 14 hours. A splice at a flag of H_1(16) with a larger stabilizer might keep more symmetry (not tried).

## Lower bounds from excess arguments

- Eroh-Schwenk 1999 exclude excess 2 at girth 5 for 5 <= k <= 11.
- Kovács 1981 excludes k = l^2 + l + 3 as well as l^2 + l - 1, so it doesn't cover k = 9 or 15. A bound n(15,5) >= 230 attributed to it has no source; Brown 1967 gives 228.
- Biggs-Ito 1980, Theorem A, excludes excess 3 when k >= 5, so the girth 10, 14 and 16 lower bounds are M + 4 for k >= 5 (M + 3 for k = 4). For k = 3, parity gives n(3,14) >= 258 and n(3,16) >= 514 from the same paper.
- Garbe 2015: no excess 2 at girth 9 for odd k, and at girth 13 for k = 5, 7, 15, 19, giving M + 4 with parity.
- Derivable but not stated in a source: n(11,6) >= 226 (Biggs-Ito 1980 with Adriaensen-Bamberg-Williford, arXiv:2611.17855, Cor. 2.9) and n(15,6) >= 426 (Bruck-Ryser with Biggs-Ito's k not 5, 7 mod 8 and parity).

## Counting eigenvalues at odd girth in Lean

The `CageRange_<k>_<g>` modules prove n(k,g) > M + E, where M is the Moore bound and g = 2D + 1 >= 7, by excluding every order M + e, 0 <= e <= E. The general part is in `CageWindow*` and `CageRange`. Bounding the integer numbers of eigenvalues in short intervals by exact linear certificates is Sitjar's method for diameter 3 below the Moore bound (Zenodo 10.5281/zenodo.25207252, sections 8 and 9); Garbe (arXiv:2611.26037) used the clusters of eigenvalues, with traces against the squared excess matrix, for girths 7 and 11.

- **Intervals.** Let F_i be the non-backtracking walk polynomials and G = F_0 + ... + F_D. For girth at least 2D + 1 the matrices F_0(A), ..., F_D(A) are 0/1 with disjoint supports, so G(A) = J - B, where B is the 0/1 matrix of the pairs at distance more than D, with row sums e. So every eigenvalue x other than k has |G(x)| <= e, which leaves D short intervals around the roots of G.
- **Traces.** tr F_i(A) = 0 for 1 <= i <= 2D and tr(F_i(A) B) = 0 for i <= D, exactly, for every e. The numbers m_i = tr(F_i(A) B²), 1 <= i <= D, are nonnegative, sum to at most (e² - e)n, and m_i <= e n F_i(k). Unlike below the Moore bound, no case analysis of short cycles is needed, and nothing limits e.
- **Certificates.** A combination of F_i, F_i G and F_i (G² - e) that is at least w_s on interval s bounds Σ w_s n_s. Two with weights w and -w exclude the order if no integer lies between the bounds; or several leave a small box of integer points, each of which violates one. Joint use of several goes much further than pairs at girth 13 and 15.
- **Ranges.** The intervals for e also serve for smaller e, with shifted coefficients, so positivity is checked once and only the bounds for each e. The range starts at e = 0, so the Moore graph needs no separate argument.
- **Finding them.** Linear programs in the Hermite basis at the roots of G, as for degree-diameter upper bounds (see [degree-diameter.md](degree-diameter.md)).
- **Controls.** The McGee graph, the (k,5) cages for k = 3 to 6 and other known graphs are not excluded; at (3,7) the search stops at the spectrum of the McGee graph.

Where it stops: in nearly every pair, at an integer point that satisfies all these inequalities (floating point), so more excess needs a new inequality. For k = 3 the intervals merge at girth 9 and 15 or the bounds fall short of the known ones. At girth 5 it gives k² + 4 for k = 14, 16, 18, 20, which Mghirbi and Douglas (Zenodo 10.5281/zenodo.25543056) prove for all k >= 5 except 7 and 57.

### Girth 5: more traces

`CageFiveCount` sharpens this for g = 5, where there are only two intervals, left and right of -1/2, and one integer to pin down: the number p of eigenvalues in the right one.

- **Third moments.** With u = k - 1 - x - x^2, the eigenvalue of B, the certificates also use u^3 and x u^3. This brings in tr(B^3) and tr(AB^3), of which only the signs and tr(AB^2) + tr(B^3) <= (e^2 - e)n are needed. Fourth moments weren't needed for k <= 20.
- **Edges among far vertices.** tr(AB^2) counts, twice, the edges of G inside the sets of e vertices far from a vertex, so it is at most 2 ex(e; C3, C4) n. This is needed for e = 4 (at most three edges), not for e = 3 or 5.
- **Where it works.** The length of the range for p is roughly proportional to e^(3/2) / sqrt(k), so it shrinks as k grows; whether it contains an integer depends on k. It fails for excess 2 at k = 12, excess 3 at k = 8, 16 and 18, and excess 4 at k = 9 and 13 (floating point).
- **Size.** Importing `CageFiveTwo` brings a certificate close to the 500 kB limit, so excess 2 is redone with the new method where possible.

## Counting eigenvalues at even girth in Lean

The `CageEven_<k>_<g>` modules prove the same kind of bound for girth g = 2D, here with D = 5, 7 and 8, by excluding every order M + e from the Moore bound M up. The general part is in `CageEvenGraph`, `CageEvenMat`, `CageEvenCert` and `CageEvenRange`. The method is that of the previous section (Sitjar's), with these changes:

- **Bipartite first.** For an edge uv let T(uv) be the set of vertices at distance less than D from u or v; it has M vertices. If n is below 2M, any two of these sets meet, so the graph is connected, and an edge whose ends are equally far from a root lies on a closed walk of odd length at most 4D - 1. Along such a walk every vertex x is, for some edge, equally far from both ends, at distance at least D, so it lies outside T of that edge. Counting gives n <= (4D - 1)(n - M). So an excess below M/(4D) forces the graph to be bipartite. Biggs-Ito 1980 has this for e <= k - 2, and Filipovski (arXiv:2612.29653) a sharper bound in terms of the shortest odd cycle.
- **Intervals.** Let H = F_(D-1) + F_(D-3) + ... Then H(A) = P - B, where P is the 0/1 matrix of the pairs whose distance has the parity of D - 1, and B is 0/1 with row sums h = e/2. So every eigenvalue other than k and -k has |H(x)| <= h. The spectrum is symmetric, so everything is a statement on y = x² and the counts of about (D - 1)/2 intervals, which halves the integer points and the certificates.
- **Traces.** tr F_i(A) = 0 for 1 <= i <= 2D - 1. The numbers tr(F_i(A) B²), 1 <= i < D, vanish for odd i, are nonnegative, and sum to at most (h² - h)n.
- **Girth 10.** There are only two counts and the traces fix them, so an order is excluded exactly when they aren't integers. Joint use of several certificates helps only from girth 14 on.
- **Controls.** The Moore order at (3,8) and (3,12), where a generalized polygon exists, and a cubic graph of girth 8 on 34 vertices are not excluded.

At girth 6, 8 and 12 the method can't exclude the Moore order, and must not, since generalized polygons exist there for prime powers k - 1.

## Pitfalls in the literature

- Araujo-Pardo-Balbuena-Héger 2010, Theorem 4, gives 1958400 for (15,12), not the survey's 1957376.
- Exoo 1996 (EJC 3, #R30) gives cubic graphs of girths 14, 15, 16 on 492, 1120 and 1400 vertices, which it calls smallest known, but Hoare's 406, S(31)'s 620 and Biggs's 990 were smaller.
- Royle's page dates several records earlier than the sources first used: (4,7) 76, 70, 67; (5,7) 272, 160, 152; (6,7) 504, 294; (7,7) 1332; (4,9) 504, 275; (8,5) 80 (Royle 2001); (12,5) 203; (4,10) 384. Its girth-5 entries before 2001 for k >= 8 are worse than Brown 1967.
