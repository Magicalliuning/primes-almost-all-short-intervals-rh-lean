# Primes in Almost All Intervals of Length $x^\varepsilon$ via RH (`C07`, Selberg 1943)

Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `SchoenfeldRH@7c447f13`) formalization of Selberg's 1943 theorem proving that under the Riemann Hypothesis, for every $\varepsilon > 0$, almost all integers $1 \le x \le X$ have a prime in $(x, x + x^\varepsilon]$.

- **Target statement**: `OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main` from [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.lean) (Left to Solve `p-0117`).
- **Explicit-formula library**: [`AndrewVSutherland/schoenfeld-rh-lean`](https://github.com/AndrewVSutherland/schoenfeld-rh-lean) (`7c447f133be3fe12fde0f6129565858d851da0a2`, Apache-2.0).
- **Upstream RH formalization**: Mathlib's `RiemannHypothesis`, proved unconditionally by `lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, `grh-compact/src/Main.lean`: `riemannHypothesis`, independently audited PASS at [`https://math.mit.edu/~drew/shortgrh/`](https://math.mit.edu/~drew/shortgrh/)).

## Proof Architecture

1. **`GRHDownstream/ExplicitReal.lean`**: Extends `SchoenfeldRH.Explicit.explicit_formula_mu` (at $\mu = 1$) to arbitrary real $t \ge 1$ and applies the multiplicative second difference $\Delta_\lambda \psi_1(t) = \psi_1(\lambda^2 t) - (\lambda + 1)\psi_1(\lambda t) + \lambda \psi_1(t)$ ($\lambda = 1 + \delta$). The weight on $\Lambda(n)$ is supported strictly on $(t, \lambda^2 t)$, the linear/constant terms cancel identically, and the trivial zeros contribute $\le 8 / t$.
2. **`GRHDownstream/SelbergMeanSquare.lean`**: Proves local zero density $\sum_\rho m_\rho \frac{2}{4 + (t - \gamma_\rho)^2} \le C_0 \log(|t| + 4)$ from Hadamard's formula for $\xi'/\xi(5/2 + it)$ and the digamma series (`SchoenfeldRH.P4.hasSum_digamma`), evaluates the Fejér Fourier transform $\int_{-1}^1 (1 - |v|) e^{i\xi v} dv = \frac{2(1 - \cos\xi)}{\xi^2} \in [0, \frac{8}{4 + \xi^2}]$, and proves Selberg's Fejér-weighted $L^2$ mean-square bound
   $$\int_{U-1}^{U+1} (1 - |u - U|)\|Z_\delta(u)\|^2\,du \le C \delta^3 (\log(1/\delta))^2 \quad (0 < \delta \le 1/4).$$
3. **`GRHDownstream/C07_PrimesAlmostAllIntervals.lean`**: Reduces to $\varepsilon' = \min(\varepsilon, 1/4)$, eliminates the $O(X^{3/4}\log X)$ integers near proper prime powers $p^k$ ($k \ge 2$), applies Chebyshev on pairwise-disjoint intervals $(\log x, \log(x + 1/2)]$ to bound remaining bad integers in $[X, 2X]$ by $O(X^{1-\varepsilon'}(\log X)^2)$, and sums dyadically over $[1, X]$.
4. **`Audit.lean`**: Exposes `Audit.main` with the verbatim OMA target signature and enforces `#guard_msgs in #print axioms` strictly to `[propext, Classical.choice, Quot.sound]`.

## Verification

Run `./replay.sh` (or `lake build GRHDownstream Audit && lake env lean -DwarningAsError=true -DautoImplicit=false Audit.lean`). All modules compile with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
