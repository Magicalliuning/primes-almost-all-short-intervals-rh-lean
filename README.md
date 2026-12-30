# Primes in Almost All Intervals of Length $x^\varepsilon$ under RH (`C07`, Selberg 1943)

Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `SchoenfeldRH@7c447f13`) formalization of Selberg's 1943 theorem proving that under Mathlib's `RiemannHypothesis`, for every $\varepsilon > 0$, almost all integers $1 \le x \le X$ have a prime in $(x, x + x^\varepsilon]$.

- **Challenge statement**: [`ShortIntervalsChallenge.lean`](ShortIntervalsChallenge.lean) (named to avoid module-name collision with `SchoenfeldRH`'s `Challenge`/`Solution`) imports only canonical Mathlib and states `OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main_of_RH`.
- **Upstream RH alignment**: Mathlib's `RiemannHypothesis` is proved unconditionally by `riemannHypothesis` in `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/src/Main.lean`, independently audited at [`https://math.mit.edu/~drew/shortgrh/`](https://math.mit.edu/~drew/shortgrh/)).

## Proof Architecture

1. **`GRHDownstream/ExplicitReal.lean`**: Extends `SchoenfeldRH.Explicit.explicit_formula_mu` (at $\mu = 1$) to real $t \ge 1$ and applies the multiplicative second difference $\Delta_\lambda \psi_1(t)$ ($\lambda = 1 + \delta$).
2. **`GRHDownstream/SelbergMeanSquare.lean`**: Proves local zero density from $\xi'/\xi(5/2 + it)$ and `SchoenfeldRH.P4.hasSum_digamma`, evaluates the Fejér Fourier transform, and proves $\int_{U-1}^{U+1} (1 - |u - U|)\|Z_\delta(u)\|^2\,du \le C \delta^3 (\log(1/\delta))^2$.
3. **`GRHDownstream/C07_PrimesAlmostAllIntervals.lean`**: Eliminates proper prime powers in $O(X^{3/4}\log X)$, applies Chebyshev on pairwise-disjoint intervals $(\log x, \log(x+1/2)]$, and sums dyadically over $[1, X]$.
4. **`ShortIntervalsChallenge.lean` / `ShortIntervalsSolution.lean` / `comparator.json`**: Palomar-compliant Challenge/Solution pair verified by `lake comparator` with Lean's kernel, `nanoda_bin`, and `con-ron`.

## Verification

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```
