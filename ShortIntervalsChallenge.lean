module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Primes in Almost All Intervals of Length $x^\varepsilon$ under RH (Selberg 1943)

This Challenge states Selberg's 1943 theorem on primes in almost all short intervals
$(x, x + x^\varepsilon]$ — matching verbatim
`OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main` from
`lefttosolve2/open-math-agents`
(`statements/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.lean`) — explicitly
conditioned on Mathlib's `RiemannHypothesis`.

The module is named `ShortIntervalsChallenge` (rather than `Challenge`) to avoid top-level
module name collision with the `SchoenfeldRH` dependency, which itself defines `Challenge`
and `Solution`. Only canonical Mathlib modules are imported here.
-/

@[expose] public section

namespace OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117

/-- **Selberg's theorem (1943) under RH**: Assuming Mathlib's `RiemannHypothesis`, for every
real $\varepsilon > 0$, the proportion of integers $1 \le x \le X$ such that the real interval
$(x, x + x^\varepsilon]$ contains no prime tends to $0$ as $X \to \infty$. -/
theorem main_of_RH (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117
