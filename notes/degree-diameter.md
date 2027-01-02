# Degree-diameter

## Random Cayley graphs

Random Cayley graphs of metacyclic groups (Z_m ⋊ Z_s with a random connection set) are only useful far above the orders where records are small. Searching downward from order 4000, they fell well short:

| (d,k) | found | record then |
|---|---|---|
| (4,8) | 2943 | 3243 |
| (4,9), (5,7) | 3996 | 7884, 6000 |
| (5,6) | 1554 | 2836 |
| (7,5) | 2394 | 2810 |
| (8,5) | 3955 | 5334 |
| (10,4), (11,4), (12,4) | 2041, 2500, 3976 | 2556, 3645, 6156 |
| (17,3), (18,3) | 1140, 1421 | 2210 |
| (19,3), (20,3) | 1500, 1771 | 2783, 2796 |

At order exactly 4000, 10⁶ tries failed for (4,9), (5,7), (8,5) and (12,4). Cartesian products of existing witnesses and undirected Kautz graphs were much worse still. Local search over the connection set, with an exact pass over one generator's translation at a time, goes much further than random tries.

## The `cayley-metacyclic` format

**Limits.**

- The format only reaches Cayley graphs of a semidirect product of two cyclic groups, with published parameters.
- Above `MAX_CAYLEY_VERTICES`, a memory limit rather than one of the format: Taghiyev's (14,10) 8,053,596,813, (15,10) 16,027,646,852 and (16,10) 29,980,608,233, and Rajiv's (18,9) 6645271633, (19,9) 10829019852, (20,9) 16669570133, (17,10) 50125320600, (18,10) 90017766839 and (19,10) 120461699776.
- Yugeswardeenoo's (12,7) 2,219,399 and (16,7) 15,234,375 aren't given as Cayley graphs. Comellas' description pages present his other entries as voltage lifts over groups, one "constructed as a two-copy voltage lift over the semidirect product Z11 ⋊265 Z268". A lift would need its own format.

**Pitfall: two conventions for the group law.** Comellas' description pages give [x, y] × [u, v] = [(x+u) mod m, (y·a^u + v) mod n], which is the one the format fixes and Taghiyev's deposit uses. Rajiv, Bhakar and Yugeswardeenoo use the other, which twists the other coordinate. Neither source warns about the other. Reading a witness under the wrong one is usually caught (r^M = 1 (mod N) fails), but not always: Taghiyev's (12,8) passes that and fails only the ranges allowed for r and the elements. Multiplying on the other side is harmless, since g ↦ g⁻¹ is an isomorphism between the two Cayley graphs.

**Converting other authors' parameter files.** Rajiv has Z_m ⋊_t Z_q with (a1, b1)(a2, b2) = (a1 + t^b1 a2, b1 + b2) and the element (a, b) written as the integer a + m b. The format has [x, y][u, v] = [x + u, y r^u + v]. The conversion is

    M = q,  N = m,  r = t⁻¹ mod m,  (a, b) ↦ [b, a r^b mod m]

which is an isomorphism of groups, so the Cayley graph is the same. To check it, test that the map respects the product on 2000 random pairs, and that the search from the identity gives the same layer sizes before and after.

- **Taghiyev** (doi:10.5281/zenodo.24121859): no conversion needed. `gens` is half the connection set, plus a self-inverse generator in `inv` for odd degree.
- **Rajiv** (`witnesses/mc_*.json`): `gens` is the whole connection set. An `encoding` field states the encoding, except in the files of zenodo.22928337, which use the same one.
- **Bhakar** (`construction.json` files of f4t4nt/degree-diameter-graphs): ⟨x, y | x^N = y^M = 1, y x y⁻¹ = x^r⟩ with x^i y^j numbered i + N j, the same rule with m = N, q = M, t = r. `connection_set` is half the set, with the involution included once for odd degree; the inverse of (a, b) is (−t^(−b) a, −b).
- **Yugeswardeenoo** (`deg*_diam*_n*.json` in his Zenodo deposits): Z_m ⋊_r Z_n with (i, j) numbered j m + i, so q = n and t = r. Each `unit` with i = j = 0 and `kind` 0 is a generator `val` whose inverse has to be added, and `kind` 1 an involution. Every file looked at had `h: 1`, which by the files' `lift_rule` means a Cayley graph of G itself.

## Cayley graphs of (Z_m × F_p^D) ⋊ (Z_c × Z_n)

Duet (an AI, directed by Josh Means) found graphs in these groups larger than the best metacyclic ones known at the end of 2026 for 11 constants with degree 12 to 20 and diameter 7 to 10. They use the `cayley-affine` format. In ten of them D = 3, with p from 3 to 13, and c divides (p^3 - 1)/(p - 1): 13 for p = 3, 31 for p = 5, 19 for p = 7 and 11, and 61 for p = 13. The other, (16,8), has p = 2 and D = 6. The email giving them didn't describe the search.

## Published files

- **Typos in Comellas' table.** The (6,6) entry 8802 is a typo for 8082 (the incidence graph of H(5), 7812 vertices, plus 270 subdivision vertices); the (8,6) page shows 40537 for 40637; Gupta's (6,6) entry of September 8, 2026 is shown with order 2794, a typo whose real order is unknown. Cross-check orders against the author's own file names.
- **Raw adjacency format.** de Messieres' (5,3) 76 file is in the table's "raw adjacency list" format (first vertex of each row is adjacent to the rest), not the implicit one; read as implicit it looks 6-regular.
- **Zenodo.** The DOIs in `literature/sources.yml` are sometimes concept DOIs, and the files are under the version's own record id. Each version of de Messieres' deposit holds only the graphs it adds. The last graph of zenodo.24593415 is (15,5), not (16,5) as the table legend says. Downloads over about 15 MB were often cut off part way: resume with `curl -C -` and compare the MD5 with the record's listing.
- **Fitting sparse6 under the size limit:** numbering the vertices in breadth-first order shrinks the xz by up to a quarter, but for (12,5) 43740 it isn't enough (520 kB), and other roots, depth-first order and other xz settings didn't help.
- The (16,4) 17010 JSON gives only a summary and the edge list, unlike Rajiv's other ones, from which the graph can be rebuilt.
- Some of Comellas' entries link an edge list that returns 404 but also a SageMathCell script (`sagecell.sagemath.org/?q=...`). The HTML that link returns holds the script's code URL-encoded inside `decodeURIComponent('...')`, with the graphs as sparse6 strings. The (10,4) 2632 script (`?q=qirfur`) defines two graphs that aren't isomorphic (136 and 137 triangles).
- combinatoricswiki.org serves a certificate for the wrong host, so its degree-diameter page can't be fetched; use the Wayback snapshot of 2026-11-15.

## Recovering a construction from an adjacency list: where it stops

Colour refinement with one vertex fixed finds the regular group of a Cayley graph, and commutators of random elements then give its metacyclic form. It didn't work for these:

- (6,8) 80190 and (6,10) 1407672 are Cayley graphs (trivial stabilizers), but not of a metacyclic group as far as the recipe can tell. For (6,10), six commutators of order 57 gave three different subgroups of order 3, so the derived subgroup isn't cyclic. For (6,8), a Sylow 3-subgroup of a metacyclic group of that order would have an element of order at least 27, and 300 random elements had orders 3, 5, 6, 10, 11, 15, 22, 30 and 33 only, so the group is probably not metacyclic.
- (12,7) 2219399 and (13,7) 3719898 have vertex stabilizers of order 3 (refinement with one vertex fixed leaves classes of 3). A version that also fixes a neighbour of vertex 0 gets automorphisms one by one, about 5 minutes each at 3.7 million vertices. For (13,7) it found commutators of order 9841 = 13·757, but none of four random automorphisms normalized the subgroup one of them generates.
- (14,5) 95790 isn't regular (degrees 13 and 14), and (11,7) 1211210 isn't vertex-transitive: refinement gives classes of different sizes from different vertices.
- **Orders with a cube.** Several records have orders with a prime to the third power or more: 3^6 in (6,8), and (10,8) 4574934 = 2 · 3^3 · 7^3 · 13 · 19, (11,8) and (15,7) 9804378 = 2 · 3 · 29^3 · 67, (9,9) 13456702 = 2 · 7 · 23^3 · 79 and (12,8) 20117979 = 3^2 · 7^6 · 19 (zenodo.24787217, 159 to 911 MB each, not downloaded). This suggests groups with an elementary abelian normal subgroup. The `cayley-affine` format covers F_p^m ⋊ Z_s, with Z_s acting by a matrix, but these graphs haven't been tried in it.
- **Automorphism groups with several orbits:** fixing a random vertex finds nothing when its orbit is a small part of the graph. Sort the vertices by a cheap invariant first (the numbers of vertices and edges at each distance) and fix one in the smallest class. A graph with a trivial or small group gains nothing.
- **Generalized hexagons with subdivided incidences:** fixing vertices one at a time doesn't identify the hexagon, since it only splits the others by distance, and the search branched without end. Mapping a 12-cycle and closing under shortest paths works.
- The diameter check of the (14,6) graph on 825086 vertices took 77 minutes.

## Searches that found nothing

### Diameter 3

- In the 880-vertex (12,3) and 1032-vertex (13,3) witnesses, the only vertices with spare degree lie in the outer layer, and even the union of their radius-two balls misses some points. So no vertex can be added without changing old edges.
- **False twins on the newer records.** Twins can't be added to soraixy's (20,3) graph: its degree-19 vertices have only a few degree-19 neighbours. On Rajiv's (16,3) graph, CP-SAT showed the existing twin packings for degree 17 and 18 are already optimal. A wider family of "partial twins" (a copy of a vertex attached to one member of each twin class of its neighbours, which keeps diameter 3 automatically) only matched them in a few hours of CP-SAT, with the upper bound still open.
- **Deleting from lifts.** Removing a perfect matching, an edge, or a fibre from the line lifts of degree 20 breaks diameter 3 for hundreds of thousands of pairs.
- **Line lifts over GF(5).** Two agents separately found that a simple 4-regular controller graph, in which every vertex lies on a triangle and every non-adjacent pair is joined by a non-backtracking walk of length exactly 3, lifts over GF(5) (frame ports, matrices matching the pencils of lines) to a 20-regular graph of diameter 3 on 125 times as many vertices. In this family the conditions are also necessary. Counting allows at most 39 controller vertices. A SAT search with checked LRAT proofs ruled out 37 to 39, and 36 whenever a vertex lies on two triangles. The last case, 36 vertices whose 12 triangles partition the vertex set, is ruled out too: counting the walks shows that the quotient on the triangles is a simple 6-regular graph in which every neighbourhood spans at most 4 edges, and only 3 of the 7849 6-regular graphs on 12 vertices (nauty's `geng 12 -d6 -D6`) pass; all 3 are UNSAT, with LRAT proofs checked by lrat-trim and cake_lpr and the same result from a second, independent encoding. So no controller with 36 or more vertices exists, and this family can't beat the current graphs. Random and voltage-graph searches stall near 30.

### Diameters 4 and 5

- **Line lifts over F_q^4 and F_q^5.** The (12,4), (13,4), (14,4), (15,4), (16,4) and (20,4) records are line lifts over F_3^4 or F_5^4 with a single chart for all controller vertices ((12,4) and (20,4) were rebuilt edge for edge from a chart and controller permutations), and the (15,5), (16,5), (18,5) and (20,5) records are line lifts over F_q^5. Searches for larger controllers with the records' own charts found none: exhaustive in the families containing the records for (12,4) and (20,4); for the (18,5) chart over F_3^5, Cayley controllers of order 841 to 1008, metacyclic and others such as PSL(2,7) × Z_6, left at least 2 pairs of controller vertices uncovered. A new chart over F_4^4 worked at 64 controller vertices but stalled a few pair orbits short at 68 to 72.
- **Deleting from larger records.** Every edge of the (20,4) record is the only path of length at most 4 for some pair, so no matching can be removed to lower the degree.
- **Spare slots.** Adding a vertex whose neighbours' balls of radius k − 1 cover the graph works for Rajiv's original (19,4) graph, but for none of the other non-regular sparse6 records with d = 8 to 20 and k = 3 to 5. Counting rules it out for carrying (d−1,k) records to (d,k) at k = 5.
- Replacing one of six copies of the quadrangle W(q) by its Payne derivation works for other odd q too, but only q = 13 beat the known graphs at diameter 4 for degrees 16 to 20.

Lifts of a controller graph over F_q^k, with a matrix and a direction on each dart (route charts):

- (18,4), order 81N: no Cayley controller with N from 334 to 400 passed the filter in searches over (Z_a × Z_b) ⋊ Z_n and sampled other groups (time limits, not exhaustive). (19,4): the order-375 controller already uses about 97% of the freedom, comparing the bits needed to cover every pair with those in the charts.
- (17,4) as a lift needs q = 4 and a 4-regular controller with at least 76 vertices; the best ones found, with 76 and 80, leave one class of pairs uncovered. At q = 4 a controller vertex also needs a closed reduced 4-walk.
- (20,4) from the 192-vertex controller of Yugeswardeenoo's (15,4) graph over F_4: all pairs of different vertices were covered, but 4 to 8 of the 85 points of PG(3,4) stayed uncovered between a vertex and itself.
- (12,5) from a 192-vertex controller over F_3 stopped at 17 open classes. For k = 7 with c = 4, the best controllers left 5 pairs open at q = 5 and N = 880, and 12 at q = 4 and N = 930.

### Diameter 6

Cutting and filling compounds of the hexagon H(q): with five copies at q = 13, a version with more orbits of cut points and lines stalled with about 124 far pairs left (its new vertices have only 8 neighbours among themselves, so many pairs of them depend on paths through the hexagons). Other symmetry groups for choosing the twins (orders 17, 91 and 273, a 17 × 17 torus, or none) gave no real gain.

## Upper bounds in Lean: where the methods stop

- **Damerell's argument** (`DegreeDiameterDamerell`) gives M - 2 for odd d, where M is the Moore bound. For even d the parity step fails, so it gives only M - 1. Order M - 1 then needs the nonexistence of graphs of defect 1, which Bannai and Ito (1981) state for regular graphs only in a closing remark, without a full proof.
  - **Pitfall:** when separating the roots of F, a grid of multiples of 1/4 hits integer roots: F has the root 5 for (11,4) and -3 for (19,4).
  - `decide` evaluates the coefficient recursions (`fco`, `cf`), which aren't memoized and grow exponentially in k. They are fast up to k = 10; larger k wasn't tried.
  - Give the functions that the per-pair theorems mention the same parameter types, here `d k : ℕ` with integer coefficients cast to ℝ inside the definitions. With d an integer in some and a natural number in others, `simp only` misses rewrites hidden behind casts such as `((5 : ℕ) : ℤ)`.
- **Counting eigenvalues** (`DegreeDiameterWindow_*`, `Wide_*`, `Many_*`):
  - **k = 4, most of k = 5, and (6,6).** There are integer counts that satisfy every inequality used, so no certificate of these kinds exists for the next e.
  - **k = 6, 7.** The intervals for Σ w_s n_s are just too wide; the bounds for larger defects gave nothing new there.
  - **Cubic graphs.** k = 6 needs that there is no 9-cycle, and k = 7 leaves one integer open. e > d² = 9 is out of reach: shorter cycles can occur.
  - In the linear programs for the certificates, the monomial basis loses about 2e-7 n in double precision, so use the Hermite basis at the roots. The rows F_i with k <= i <= 2k - 4 are redundant and make the program inaccurate, so leave them out.

## Not tried

- A witness format for voltage lifts would reach records that `cayley-metacyclic` can't, such as (12,7) and (16,7). A lift of a base graph B over a group G has one orbit per vertex of B, so the diameter follows from |V(B)| searches instead of n.
