# Schur numbers

## Residue templates

Most lower bounds for larger `k` color `Mq + r` by a coloring of fewer colors for `r` in a set `R`, and give the other residues mod `M` new colors, each sum-free mod `M`. The template of the S(8) >= 5372 coloring is `M = 10`, `R = {-7, -6, -1, 0, 1}`, with new colors `{2, 5, 8}` and `{6, 7}` and the integers 1 and 2 patched by hand: `S(k + 2) >= 10 S(k) + 2`.

- With two new colors and all representatives `<= 0` the best is `M = 9`, `9 S(k) + 3`, so a positive representative, which leaves small integers to patch, is worth allowing.
- With three new colors, a backtracking search found `M = 33` with `min(R) = -26` (`S(k + 3) >= 33 S(k) + 6`, as in `rowley-2019`) to be the best for `M = 33`, and nothing for `M = 34` with representatives in `(-34, 0]`. From S(6) >= 538 it gives 17760, below the literature's 17803. The two-color template from S(7) gives less still.
- `m = 4` from S(5) = 160 would need `M >= 111`; 17803 = 111 * 160 + 43 suggests such a template. The plain backtracking search is too slow for `M` that large; a SAT encoding might work.

## Upper bounds on WS(k): the recursion is sharp up to level 3

The proof of WS(k) <= k B(k-1) - 1 (`WeakSchurStrictUpperBound.lean`) bounds sets A of integers in this situation: positive integers are colored with no x + y = z, x != y, in one color; each used color c has a pivot q_c below A with all a - q_c (a in A) of color c; f colors are not used yet. Then |A| <= B(f), where B(0) = 2 and B(f) = f B(f-1) + 2, so 2, 4, 10, 32, 130 for f = 0, ..., 4. Lowering B(3) = 32 would lower every bound from k = 5 on, but for sets of integers of any size it can't be done:

- Take a coloring of the edges of K_m with f colors and no monochromatic triangle, and D = {5^i : i < m}. Let A = D ∪ 2D with pivot 0, give d and 2d (d in D) the used color, and give |x - y|, 2|x - y|, |2x - y| and |2y - x| (x, y in D) the color of the edge xy. These numbers are distinct, and every monochromatic x + y = z has x = y. So |A| = 2(R_f(3) - 1) is reached: 4, 10 and 32 for f = 1, 2, 3, and at least 100 for f = 4.
- That has one used color. More of them don't lower the maximum: for a new color, take a pivot far below A. Its differences lie in a short interval of large numbers, which contains no x + y = z.
- So a bound b on level 4 gives R_4(3) <= b/2 + 1.
- Small searches don't show this. The largest set found with one used color and A inside 1, ..., 80 has 25 elements (24, ..., 48); 26 were excluded only inside 1, ..., 66. The sets of size 32 above use very large integers. Whether level 3 can be lowered for sets that fit in 1, ..., 649 wasn't settled.

## Pitfalls

- Formalpedia's `schur_number_exact` (S(5) = 160) was retired as a defective statement.
- Rowley (arXiv:2011.11292) states WS(10) >= 70778. The v1-v3 value 70782 came from an S(9) value 1 too large.
