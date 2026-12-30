import GRHDownstream.C07_PrimesAlmostAllIntervals

/-!
# Verbatim Statement & Axiom Audit for Primes in Almost All Short Intervals (OMA C07 / Selberg 1943)

Verifies exact signature alignment with `lefttosolve2/open-math-agents`
(`statements/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.lean`,
`OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main`) under Mathlib's
`RiemannHypothesis` (proved unconditionally by `lsernau/grh-lean@72fead10`,
`grh-compact/src/Main.lean: riemannHypothesis`), and guards `#print axioms` strictly to
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Audit

/-- Exact verbatim statement of
`OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main`
parameterized by Mathlib's `RiemannHypothesis`. -/
theorem main (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0) :=
  OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main_of_RH hRH

/-- info: 'Audit.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main

end Audit
