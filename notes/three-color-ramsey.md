# Three-color Ramsey numbers

## Comparing with known values

The table at ramseygraphs.org misses many known constructions. The Atlas in https://github.com/JuloJC/multicolour-ramsey-numbers (`ATLAS_v25.md`) is often much stronger, and the copy, blow-up, septupling and decupling theorems in the write-ups at ramseygraphs.org give more. Check all of these before treating a coloring as new. Several symmetric colorings found with the methods below beat the first table but not the Atlas: 256 vertices for (4,4,7), 455 for (4,6,6), 1080 for (4,7,7) and 808 for (5,6,6).

## Symmetric colorings

- Fix a permutation group on the vertices and color its orbits of edges. Groups tried: `Z_n` with a multiplier subgroup, `t` blocks of `Z_p` with a multiplier that may also shift the blocks (`t <= 8`, up to 2 fixed points), and `Z_a x Z_b` with a random automorphism.
- Depth-first search with forward checking (when an orbit gets color `c`, test each uncolored orbit for a clique through a representative edge) settles most groups with up to about 45 edge orbits in 1 to 2 seconds. Clique tests that hit a work limit count as failures, so "exhausted" is not a proof.
- Example: `n = 707` for (3,7,7), multiplier 13 (order 50), 17 orbits, found almost at once.
- Up to a few hundred groups per cell (circulants only for (3,3,t) and (3,4,t)), at sizes up to about 6% above the values compared with, gave nothing for (3,3,5) to (3,3,15), (3,4,t), (3,5,t), (3,6,t), (3,8,8), (4,5,5) to (4,5,8), (5,5,5) to (5,5,9), (6,6,6) to (6,6,8) and (3,9,9). Cells with larger cliques got only 1 to 2 minutes each.

## Adding vertices to a symmetric coloring

- Keep a symmetric coloring on `n` vertices fixed and add `r` vertices, coloring only the new edges. Require the new colors to be constant on orbits of a subgroup of the multipliers that fixes vertex 0.
- Solve with SAT, adding clique clauses lazily: solve, find monochromatic cliques through the new edges, add their clauses, repeat (Glucose 4 through PySAT, with a bitset clique finder in C). Runs of `r = 1` to `8` take seconds when the subgroup has order 20 to 50.
- The order of the subgroup matters more than time. For (3,7,7) from 707 vertices, order 50 allows only 1 new vertex, order 25 allows 7 and rules out 8 (for all 5 base colorings tried), order 10 allows 1 and rules out 2, and order 5 timed out at `r = 1` after 100 seconds.
- For (3,7,8), circulant and block-circulant colorings on 808 vertices extend by 6 with a subgroup of order 50. A seventh was ruled out for 6 base colorings of one group.
- Local search on a single new vertex, with no symmetry, is far weaker: for (3,7,7) it stalled with over 100 bad cliques.
- Extending one vertex at a time while caching all discovered single-vertex forbidden orbit-set clauses across steps (keeping earlier added vertices' base-orbit colors fixed while letting all internal edges among added vertices recolor freely) speeds up deep extensions (`+10` to `+15` vertices) significantly. The same orbit-climbing setup also extends non-circulant `Z_t x H` block-circulant product graphs using the simultaneous `Z_t` block-shift automorphism (which leaves `|V(H)|` vertex orbits).
- Indexing cyclic `Z_t x GF(q)` Paley-layer colorings via the Chinese Remainder Theorem (`k -> (k mod t, k mod q)` when `gcd(t, q) = 1`) turns them into genuine 1D circulants on `Z_{tq}`, enabling fast single-vertex verification and immediate multiplier-subgroup orbit climbing. Lazy-SAT over `Z_t x GF(101)` (3 free orbit colors per layer difference `d`: `x = 0`, `QR`, `NQR`) beats the 1-bit twisted-product template on several `(4, 7, t)` cells; similar sweeps with `q in {37, 89, 97, 109, 281}`, signed Paley layers, and small-circulant reflection orbits (`v -> -v`, `n <= 260`) produced no improvements beyond existing bounds.

## Ideas

- Subgroups containing -1 did much worse for (3,7,7) (orders 10 and 50 against 25). The only other odd order there is 5, which was too slow, so a base with an odd multiplier subgroup of order 9 to 21 might allow more vertices.
- Let part of the base coloring change along with the new edges.

## Additive labels on distances

For an increasing pair of vertices at distance `d = M b + r`, use color 0 outside a chosen set of residues J. On J, use a two-color distance graph at index `b + h(r)`. Two finite tests make this work.

- For color 0, enumerate ordered residue sequences beginning at 0. No forward difference can belong to J. The residue 0 belongs to J, so repetition is impossible. Residues may decrease as the actual vertex numbers increase.
- When x, y and their sum modulo M belong to J, require `h(x) + h(y) = floor((x+y)/M) + h((x+y) mod M)`. The indices then add on any triangle avoiding color 0. A clique in either remaining color maps into the distance graph by measuring indices from its first vertex.

For example, period 12 with residues `0,2,4,5,11` and offsets `0,1,2,2,1` has no allowed color-0 sequence of length 6. On 1192 consecutive vertices the selected indices are between 1 and 100. Color 1 uses the nonzero squares modulo 101 and color 2 the nonsquares. The first forbidden index, 101, would occur at distance 1192.

## Adding vertices to copy constructions

A useful search starts with an existing pattern for copying a graph. Each possible new vertex has a mask of adjacent layers for each color. For each monochromatic subset of new vertices, intersect its masks in that color and bound the size of a clique among old vertices in the intersection. When a color only occurs inside one group of the new vertices and has no edges from that group to old vertices, the group can be an entire clique in that color.

For the eight-layer pattern in the appendix of [Beisel's note](https://www.ramseygraphs.org/pdf/7/beisel-2026-n-copy-constructions.pdf), take a Paley coloring modulo 101. The layer color is 0, the unchanged color is 1, and color 2 initially uses the square differences. For each of the masks `95,207,189,118,252` add five vertices, with edges of color 1 within each group. Bit j, starting at zero, chooses color 2 to layer j when set and color 0 otherwise. Between groups numbered from 0 to 4, use color 2 on pairs (0,4), (1,3), (2,3) and color 0 on the rest. This adds 25 vertices to the eight copies.

A finer search can split a layer into the two signs of a signed Paley double. In either sign, the point at infinity has no nonsquare-color neighbors. A mask restricted to one sign can therefore have a smaller clique bound than a whole layer. In a four-layer cycle, choose a whole layer in the new color, its opposite in the raised color, and opposite sign choices in the unchanged color on the remaining two layers. Use the raised color on the remaining edges to old vertices. With all eight choices, color a pair of new vertices in the new color if their unchanged-color neighborhoods overlap, and in the unchanged color otherwise.

## Extending the eight-layer masks

The five masks `95,207,189,118,252` also work for the tested three-color inputs where the largest clique in the layer color has size two. Let `b` be the forbidden size in the unchanged color. Within each group, take two cliques of size `b-1` in the unchanged color and use the layer color between them. Keep the same masks and colors between groups. This adds `10(b-1)` vertices. To check the layer color, two groups joined in that color have at most one common layer and three have none. For a single group, the common layers require a separate clique bound. The [mask checks](https://github.com/karabou1/leaps-in-bounds/blob/e48dabefce4caf825f6237dc56fc9fb67626451c/ramsey/EXTENSIONS.md) give the details.

## Seven layers over a prime field

Index the first `7q` vertices by their residues modulo 7 and modulo `q`, giving a layer and a column. The [same layer rules and seven extra vertices](https://github.com/karabou1/leaps-in-bounds/blob/e48dabefce4caf825f6237dc56fc9fb67626451c/ramsey/SEED.md) work for `(q,k) = (101,6)` and `(281,8)` to avoid cliques of sizes `(3,k+1,k+1)`. Test triangles directly. For the other two colors, first exclude a clique of size `k` in the square and nonsquare graphs on the columns.

The useful reduction for a putative clique using only the first `7q` vertices depends on whether a column repeats. With distinct columns, translate one vertex to zero and remove it. On the remaining neighborhood, discard column zero and edges within a column, then map each column `x` to its inverse modulo `q`. With a repeated column, translate a same-column pair to `0,y`, remove `y` and use the column itself on zero and the common neighbors. Check edge preservation in each case. Cliques meeting the seven extra vertices need separate tests.

## Signed distance labels

For an ordinary pair at distance `d = M b + r`, the additive label `D = b + h(r)` can encode both a field difference modulo `q` and a relative sign from its parity. Checking `0 < D < 2q` on every selected distance matters. Two equal field coordinates then force `D = q`, so their signs are opposite. A short prefix can use the point at infinity if every prefix pair avoiding color 0 also gets opposite signs. The [signed graph construction](https://github.com/karabou1/leaps-in-bounds/blob/e48dabefce4caf825f6237dc56fc9fb67626451c/ramsey/PROOF.md) uses the period and prefix length pairs `(9,13)` or `(12,13)` for both primes 101 and 281, and `(16,17)` for 101. The exact offsets and prefix codes are in `TEMPLATES` in `check_distance.py`.

## Two successive four-copy constructions

Write `t,a,b` for the maximum allowed clique sizes in colors C, A, B of an `N`-vertex input, with `t >= 1` and `a,b >= 3`. Apply the four-copy rule twice, raising A then B and doubling the C limit each time. For each cyclic row and column shift of `CCCC/BBAA/BBBB/AABB`, add `t` vertices whose colors to the 16 layers follow that shift. Join two added vertices in A if their sets of A-layers are disjoint, and in C otherwise. This gives `16N + 16t` vertices with limits `4t,a+1,b+1`.

To lower the C limit by one, the order of operations matters. Taking the C-neighborhood after adding the vertices gives `9d + 7N + 4 + 4t` vertices for an original C-degree `d`. Taking it first, then adding `16t-4` vertices with [two changes to the incidence rules](https://github.com/karabou1/leaps-in-bounds/blob/e48dabefce4caf825f6237dc56fc9fb67626451c/ramsey/LIFTS.md), gives `9d + 7N + 16t`. For `N = 714, d = 204, t = 2` the second order retains 6,866 vertices instead of 6,846.

## Four-root integer inequalities for the (3,3,4) upper bound

On 31 vertices, order four roots and assign a weight to each of their
27 possible extensions. For each unordered pair of extensions with weights
$x,y$, charge $x^2+y^2+52xy$. The sum over pairs is 26 times the square
of the sum of the weights. This lets a numerical search for positive
semidefinite matrices produce a certificate checked with integers. Round
the factors and recheck every local inequality after rounding.

For a green neighborhood, project the triangle-free three-coloring onto
the green edges only. Keep all three choices for which color becomes green
when a classification permits a color permutation. This reduces the
five-subset sums to 68 masks across orders 14 through 16. For the six-vertex
check, branch on edges in increasing order of the larger endpoint. A
permutation that already improves the assigned prefix prunes a whole
subtree. The proof stores the search tree in preorder and reconstructs
the pruning witnesses in Lean. It checks all 6,084 representatives using
at most 18 integer factors per root type. The decoder only produces
candidate data. The kernel checks coverage and the resulting inequalities.
