# Three-color Ramsey numbers

## Comparing with known values

The table at ramseygraphs.org misses many known constructions. The Atlas in https://github.com/JuloJC/multicolour-ramsey-numbers (`ATLAS_v25.md`) is often much stronger, and the copy, blow-up, septupling and decupling theorems in the write-ups at ramseygraphs.org give more. Check all of these before treating a coloring as new. Several symmetric colorings found with the methods below beat the first table but not the Atlas: 256 vertices for (4,4,7), 455 for (4,6,6), 1080 for (4,7,7) and 808 for (5,6,6).

## Symmetric colorings

- Fix a permutation group on the vertices and color its orbits of edges. Groups tried: `Z_n` with a multiplier subgroup, `t` blocks of `Z_p` with a multiplier that may also shift the blocks (`t <= 8`, up to 2 fixed points), and `Z_a x Z_b` with a random automorphism.
- Depth-first search with forward checking (when an orbit gets color `c`, test each uncolored orbit for a clique through a representative edge) settles most groups with up to about 45 edge orbits in 1 to 2 seconds. Clique tests that hit a work limit count as failures, so "exhausted" is not a proof.
- Up to a few hundred groups per cell (circulants only for (3,3,t) and (3,4,t)), at sizes up to about 6% above the values compared with, gave nothing for (3,3,5) to (3,3,15), (3,4,t), (3,5,t), (3,6,t), (3,8,8), (4,5,5) to (4,5,8), (5,5,5) to (5,5,9), (6,6,6) to (6,6,8) and (3,9,9). Cells with larger cliques got only 1 to 2 minutes each.

## Adding vertices to a symmetric coloring

- Keep a symmetric coloring fixed, add vertices, require the new colors to be constant on orbits of a subgroup of the multipliers that fixes vertex 0, and solve with SAT, adding clique clauses lazily.
- The order of the subgroup matters more than time. For (3,7,7) from 707 vertices, order 50 allows only 1 new vertex, order 25 allows 7 and rules out 8 (for all 5 base colorings tried), order 10 allows 1 and rules out 2, and order 5 timed out at `r = 1` after 100 seconds.
- For (3,7,8), circulant and block-circulant colorings on 808 vertices extend by 6 with a subgroup of order 50. A seventh was ruled out for 6 base colorings of one group.
- Local search on a single new vertex, with no symmetry, is far weaker: for (3,7,7) it stalled with over 100 bad cliques.
- Lazy SAT over cyclic `Z_t x GF(q)` Paley layers with `q in {37, 89, 97, 109, 281}`, signed Paley layers, and small-circulant reflection orbits (`v -> -v`, `n <= 260`) gave nothing beyond existing bounds.
- Subgroups containing -1 did much worse for (3,7,7) (orders 10 and 50 against 25). The only other odd order there is 5, which was too slow, so a base with an odd multiplier subgroup of order 9 to 21 might allow more vertices.
- Not tried: let part of the base coloring change along with the new edges.

## Pitfalls in the copy constructions

- **Additive labels on distances:** residues may decrease as the actual vertex numbers increase, so enumerate ordered residue sequences.
- **Extending the eight-layer masks:** the common layers of a single group require a separate clique bound.
- **Two successive four-copy constructions:** to lower the limit of the layer color by one, the order of operations matters. For 714 vertices of degree 204 in that color, taking the neighborhood first and then adding vertices retains 6,866 vertices instead of 6,846.

## Upper bounds from counting over six points

A certificate here is a nonnegative combination of squares and of products of the limits that smaller cells put on common neighborhoods of four fixed vertices. These are results of floating-point runs with a cap on the size of the certificate, not proofs: "not found" means that none turned up under the cap.

- With the bounds proved here as inputs, none was found that excludes 71 vertices for (3,4,4) (run not finished) or 56 for (3,3,5).
- For (4,4,4), four fixed vertices gave 197 and not 196. Adding squares over two fixed vertices and products of a limit with a square gives 196, but the Lean theorem `points_wide` doesn't cover those terms.
- For (5,5,5), with (4,4,5) at 414 and (4,5,5) at 1053, the input for (3,5,5) decides: with 326 none was found at 3085, with 307 one was found at 3000.
- Every imported proof module counts toward the 500 kB of evidence. A certificate for a cell with exactly two equal colors takes 27 to 79 kB, so the chain of four cells to (5,5,5) fills the limit.
