# Barnard–Steinerberger autocorrelation constant (Tao's 1c)

Lower bounds are certified by nonnegative step functions on cells `[i/K, (i+1)/K)` (`format: steps`, `json` or `i64le`, with `cells_per_unit: K`); upper bounds need a Lean proof of the statement in `formal/LeapsInBounds/Statements/Autocorrelation.lean`.

## Step functions

- **Structure.** The best functions have a large share of their mass in one cell at the left end (about 22% in rozetyp's and Koshta's, about 40% in Canli's and SeanSagait's), then a gap, then a profile on which the autocorrelation equioscillates at its least value for every shift in `[t_1, 1]`. A step function on `K` cells loses about `0.2/K` against the continuum limit of this family (SeanSagait), so the size limit caps stored witnesses: `K = 98,304` with heights below 2^40 takes about 260 to 300 kB with xz.
- **Exact replays (2026-12-16)**, with the checker here, all matching the exact fractions in Tao's table: rozetyp (`K = 6144`): 0.41032871754918741...; Koshta (24,576): 0.41033335274849...; Julsgaard (98,304): 0.41035389181157...; Patankar's fifth (98,304): 0.41036083390473...; Julner/Escapement (98,304): 0.41037353651879...
- **Piecewise polynomials.** SeanSagait's best certificate is a spike of width 2^-120 plus a piecewise polynomial of degree 20 on 9 intervals, whose autocorrelation is a piecewise polynomial of degree 41, checked by Bernstein subdivision. The checker here reads only step functions; supporting it would need exact piecewise-polynomial autocorrelation and a positivity check on each piece.

## Upper bounds

- Barnard and Steinerberger's bound, `1/(2(1 + θ_0))` with `θ_0 = -min sin(x)/x`, comes from a test-function (Bochner) argument that Madrid and Ramos showed can't be improved within that class, and SeanSagait's mixture of two step functions shows that no argument of the form `min_{[0,1]} f ⋆ f <= ∫ (f ⋆ f) dν` can go below 0.41068. The 2026 improvements (Sonny, Du, Wright) use a nonlinear spike–bulk dual on a periodized circle; Du's and Wright's are Lean 4 proofs against their own statements.
