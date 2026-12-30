module

public import SchoenfeldRH.Explicit.Formula
public import SchoenfeldRH.ZeroSum.Basic

/-!
# Real-variable smoothed explicit formula at μ = 1 and multiplicative second difference

This module extends `SchoenfeldRH.Explicit.explicit_formula_mu` (at `μ = 1`) from `x : ℕ`
to arbitrary real `x ≥ 1`, and applies the multiplicative second difference operator
`Δ_λ f(t) = f(λ² t) - (λ + 1) f(λ t) + λ f(t)` to
`ψ₁(t) = ∑_{1 ≤ n ≤ ⌊t⌋} Λ(n) (t - n)`.

Under `Δ_λ`:
- The weight on `Λ(n)` is supported strictly on `(t, λ² t)`, so if `(t, λ² t)` contains
  no prime power, `Δ_λ ψ₁(t) = 0`.
- The linear and constant terms `-log(2π)(t - 1) - 1/2` and the `-1` parts of `pairE`
  cancel identically.
- Every nontrivial zero `ρ` contributes `t^(ρ+1) * zeroCoeff λ ρ` where
  `zeroCoeff λ ρ = λ (λ^(ρ+1) - 1) (λ^ρ - 1) / (ρ (ρ + 1))`.
- The trivial zero sum is bounded by `8 / t`.
-/

@[expose] public section


open Complex MeasureTheory Set Filter ArithmeticFunction
open SchoenfeldRH SchoenfeldRH.Explicit

namespace GRHDownstream

/-! ### Part 1: Real-variable Perron formula and explicit formula at μ = 1 -/

private lemma cpow_split_real {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    (x : ℂ) ^ s = (((x / (n : ℝ) : ℝ) : ℂ)) ^ s * (n : ℂ) ^ s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast n, ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  congr 1
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hn']

theorem perron_weighted_mu_real (a : ℕ → ℂ) (c μ : ℝ) (hc : 0 < c) (hμ : 1 < c + μ)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((1 - ((n : ℝ) / x) ^ μ : ℝ) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) *
          ((x : ℂ) ^ ((c : ℂ) + t * I) *
            (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) := by
  set F : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * Kmu c μ (x / n) t with hF
  have hxpos : (0 : ℝ) < x := by linarith
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < x / n := fun n hn =>
    div_pos hxpos (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have hpt : ∀ t : ℝ, LSeries a ((c : ℂ) + t * I) *
      ((x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)))
      = ∑' n, F n t := by
    intro t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, hn, ↓reduceIte, LSeries.term_of_ne_zero hn, Kmu]
      have hns : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn (by exact_mod_cast h.1)
      rw [cpow_split_real hxpos hn, div_mul_eq_mul_div, div_eq_iff hns]
      ring
  have hint : ∀ n, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, hn, ↓reduceIte]
      exact (integrable_Kmu hc hμ (hpos n hn)).const_mul _
  set Ik : ℝ := ∫ t : ℝ, ‖1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)‖ with hIk
  have hnorm : ∀ n, ∫ t, ‖F n t‖ = ‖a n‖ / (n : ℝ) ^ c * (x ^ c * Ik) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, Real.zero_rpow hc.ne']
    · simp only [hF, hn, ↓reduceIte, norm_mul, norm_Kmu (hpos n hn)]
      rw [hIk, ← integral_const_mul, ← integral_const_mul]
      congr 1
      funext t
      rw [Real.div_rpow hxpos.le (Nat.cast_nonneg n)]
      ring
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp only [hnorm]
    exact ha.mul_right _
  have hkey : ∀ n, (1 / (2 * Real.pi) : ℂ) * ∫ t, F n t
      = if n ∈ Finset.Icc 1 ⌊x⌋₊ then a n * ((1 - ((n : ℝ) / x) ^ μ : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      exact mul_ne_zero two_ne_zero this
    simp only [hF, hn, ↓reduceIte]
    rw [integral_const_mul, integral_Kmu _ _ _ (hpos n hn) hc hμ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
    · have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hxpos.le).mp (Finset.mem_Icc.mp hmem).2
      have h1 : 1 ≤ x / n := by rw [le_div_iff₀ hn0, one_mul]; exact hle
      simp only [h1, hmem, ↓reduceIte]
      have h2 : (x / n) ^ (-μ) = ((n : ℝ) / x) ^ μ := by
        rw [Real.rpow_neg (hpos n hn).le, ← Real.inv_rpow (hpos n hn).le, inv_div]
      rw [h2]
      field_simp
    · have hlt : ⌊x⌋₊ < n := by
        have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        by_contra hc'
        exact hmem (Finset.mem_Icc.mpr ⟨h1, not_lt.mp hc'⟩)
      have hgt : x < (n : ℝ) := Nat.lt_of_floor_lt hlt
      have h1 : ¬ 1 ≤ x / n := by rw [le_div_iff₀ hn0, one_mul, not_le]; exact hgt
      simp only [h1, hmem, ↓reduceIte, mul_zero]
  rw [funext hpt, ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  simp only [hkey]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · exact Finset.sum_congr rfl fun n hn => by simp [hn]
  · intro n hn
    simp [hn]

theorem explicit_formula_one_real (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ) ∧
    Summable (fun k : ℕ => pairE x 1 (trivZero k)) ∧
    (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = pairE x 1 1 - (Real.log (2 * Real.pi) : ℂ) * ((1 - x⁻¹ : ℝ) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
        - ∑' k : ℕ, pairE x 1 (trivZero k) := by
  classical
  have : Countable {ρ : ℂ // riemannXi ρ = 0} := countable_riemannXi_zeros
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℝ := 3
  have hc : (0 : ℝ) < c := by norm_num
  have hcμ : (1 : ℝ) < c + 1 := by norm_num
  have hcμ0 : (0 : ℝ) < c + 1 := by norm_num
  have hμ1 : (1 : ℂ) + (1 : ℝ) ≠ 0 := by norm_num
  have hxpos : (0 : ℝ) < x := by linarith
  have hne : ∀ k : ℕ, trivZero k + (1 : ℝ) ≠ 0 := by
    intro k h
    have := congrArg Complex.re h
    simp [trivZero_re] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨K, hK0, hK⟩ := integral_norm_pairK_le (δ := 1) one_pos
  set M : ℝ := K * x ^ c * |(1 : ℝ)| * (1 + |(1 : ℝ) - 1|) ^ (1 / 2 : ℝ)
  have hM0 : 0 ≤ M := by positivity
  have hKw : ∀ w : ℂ, w ≠ 0 → w.re ≤ c - 1 →
      Integrable (pairK x c 1 w) ∧ ∫ t : ℝ, ‖pairK x c 1 w t‖ ≤ M * ‖w‖ ^ (-(3 / 2 : ℝ)) :=
    fun w hw0 hw => hK x c 1 hxpos hcμ w hw0 hw
  have hρ : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      (ρ : ℂ) ≠ 0 ∧ (ρ : ℂ).re ≤ c - 1 ∧ (ρ : ℂ).re < c ∧ (ρ : ℂ) + (1 : ℝ) ≠ 0 := by
    intro ρ
    obtain ⟨h0, h1⟩ := riemannXi_zero_re_mem ρ.2
    refine ⟨riemannXi_zero_ne_zero ρ.2, by linarith, by linarith, ?_⟩
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hτ : ∀ k : ℕ, trivZero k ≠ 0 ∧ (trivZero k).re ≤ c - 1 ∧ (trivZero k).re < c := by
    intro k
    have hr := trivZero_re k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨trivZero_ne_zero k, ?_, ?_⟩ <;> rw [hr] <;> linarith
  -- nontrivial zeros
  have hF1int : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      Integrable (fun t => (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c 1 ρ t) :=
    fun ρ => ((hKw ρ (hρ ρ).1 (hρ ρ).2.1).1).const_mul _
  have hF1norm : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c 1 ρ t‖
        = (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c 1 ρ t‖ := by
    intro ρ
    simp_rw [norm_mul, Complex.norm_natCast]
    exact integral_const_mul _ _
  have hsumH := summable_riemannXi_zeros_rpow (τ := 1 + 1 / 2) (by norm_num)
  have hF1sum : Summable fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c 1 ρ t‖ := by
    refine (hsumH.mul_left M).of_nonneg_of_le
      (fun ρ => integral_nonneg fun t => norm_nonneg _) (fun ρ => ?_)
    rw [hF1norm]
    have h := (hKw ρ (hρ ρ).1 (hρ ρ).2.1).2
    have e : ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) = 1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_num
    rw [e] at h
    calc (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c 1 ρ t‖
        ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (M * (1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = M * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) := by ring
  have hS1 := hasSum_integral_of_summable_integral_norm hF1int hF1sum
  have hS1' : HasSum
      (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c 1 ρ t) := by
    have := hS1.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext ρ
    rw [integral_const_mul, integral_pairK x c 1 hx hc hcμ ρ (hρ ρ).2.2.1 (hρ ρ).1 (hρ ρ).2.2.2]
    field_simp
  have hS1i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF1int hF1sum
  -- trivial zeros
  have hF2int : ∀ k : ℕ, Integrable (fun t => pairK x c 1 (trivZero k) t) :=
    fun k => (hKw _ (hτ k).1 (hτ k).2.1).1
  have hsumk : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hF2sum : Summable fun k : ℕ => ∫ t, ‖pairK x c 1 (trivZero k) t‖ := by
    refine (hsumk.mul_left M).of_nonneg_of_le
      (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
    refine (hKw _ (hτ k).1 (hτ k).2.1).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [norm_trivZero]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by norm_num)
  have hS2 := hasSum_integral_of_summable_integral_norm hF2int hF2sum
  have hS2' : HasSum (fun k : ℕ => pairE x 1 (trivZero k))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' k : ℕ, pairK x c 1 (trivZero k) t) := by
    have := hS2.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext k
    rw [integral_pairK x c 1 hx hc hcμ _ (hτ k).2.2 (hτ k).1 (hne k)]
    field_simp
  have hS2i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF2int hF2sum
  refine ⟨hS1'.summable, hS2'.summable, ?_⟩
  have hpt : ∀ t : ℝ, LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) *
        ((x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + (1 : ℝ))))
      = pairK x c 1 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c 1 x t
        - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c 1 ρ t
        - ∑' k : ℕ, pairK x c 1 (trivZero k) t := by
    intro t
    have hre : 1 < ((c : ℂ) + t * I).re := by simp [c]
    have hG : (x : ℂ) ^ ((c : ℂ) + t * I) *
        (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + (1 : ℝ))) = Kmu c 1 x t := rfl
    rw [hG, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div, neg_logDeriv_zeta_eq hre]
    rw [sub_mul, sub_mul, sub_mul, ← tsum_mul_right, ← tsum_mul_right]
    have h1 : (1 / ((c : ℂ) + t * I - 1) + 1 / 1) * Kmu c 1 x t = pairK x c 1 1 t :=
      pair_mul_kappa hc hcμ0 (by simp [c]) one_ne_zero t
    rw [div_one] at h1
    have hρK : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((c : ℂ) + t * I - ρ) + 1 / ρ) * Kmu c 1 x t
          = (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c 1 ρ t := by
      intro ρ
      rw [mul_assoc]
      exact congrArg _ (pair_mul_kappa hc hcμ0 (hρ ρ).2.2.1 (hρ ρ).1 t)
    have hτK : ∀ k : ℕ, (1 / ((c : ℂ) + t * I - trivZero k) + 1 / trivZero k) * Kmu c 1 x t
        = pairK x c 1 (trivZero k) t := fun k => pair_mul_kappa hc hcμ0 (hτ k).2.2 (hτ k).1 t
    rw [h1]
    simp only [hρK, hτK]
  have hP := perron_weighted_mu_real (fun n => (Λ n : ℂ)) c 1 hc hcμ ?_ x hx
  swap
  · have := LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simp [c])
    rw [LSeriesSummable, ← summable_norm_iff] at this
    refine this.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn; simp
    · simp
  simp only [hpt] at hP
  have hA : Integrable (pairK x c 1 1) := (hKw 1 one_ne_zero (by simp [c]; norm_num)).1
  have hB : Integrable (fun t => (Real.log (2 * Real.pi) : ℂ) * Kmu c 1 x t) :=
    (integrable_Kmu hc hcμ hxpos).const_mul _
  have hAB : Integrable (fun t => pairK x c 1 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c 1 x t) :=
    hA.sub hB
  have hABC : Integrable (fun t => pairK x c 1 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c 1 x t
      - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c 1 ρ t) :=
    hAB.sub hS1i
  rw [integral_sub hABC hS2i, integral_sub hAB hS1i,
    integral_sub hA hB, integral_const_mul, integral_Kmu _ _ _ hxpos hc hcμ,
    integral_pairK x c 1 hx hc hcμ 1 (by simp [c]) one_ne_zero hμ1] at hP
  simp only [hx, ↓reduceIte, Real.rpow_one, Real.rpow_neg_one] at hP
  rw [hS1'.tsum_eq, hS2'.tsum_eq]
  have hL : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ) : ℂ)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
  rw [hL, hP]
  field_simp

/-! ### Part 2: `ψ₁(t)` and the multiplicative second difference `Δ_λ` -/

/-- `ψ₁(t) = ∑_{1 ≤ n ≤ ⌊t⌋} Λ(n) * (t - n)`. -/
noncomputable def psi1 (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Λ n : ℝ) * (t - (n : ℝ))

/-- Multiplicative second difference `Δ_λ ψ₁(t) = ψ₁(λ² t) - (λ + 1) ψ₁(λ t) + λ ψ₁(t)`. -/
noncomputable def deltaPsi1 (lam t : ℝ) : ℝ :=
  psi1 (lam ^ 2 * t) - (lam + 1) * psi1 (lam * t) + lam * psi1 t

/-- Zero coefficient `c_w(λ) = λ (λ^(w+1) - 1) (λ^w - 1) / (w (w + 1))`. -/
noncomputable def zeroCoeff (lam : ℝ) (w : ℂ) : ℂ :=
  (lam : ℂ) * ((lam : ℂ) ^ (w + 1) - 1) * ((lam : ℂ) ^ w - 1) / (w * (w + 1))

/-- Oscillatory zero sum `Z_δ(u) = ∑'_ρ m_ρ c_ρ(1+δ) e^{i γ_ρ u}`. -/
noncomputable def zeroOsc (δ u : ℝ) : ℂ :=
  ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
    (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
      Complex.exp (Complex.I * ((ρ : ℂ).im * u : ℝ))

private lemma psi1_eq_sum_max {y M : ℝ} (hy : 0 ≤ y) (hM : y ≤ M) :
    psi1 y = ∑ n ∈ Finset.Icc 1 ⌊M⌋₊, (Λ n : ℝ) * max (y - (n : ℝ)) 0 := by
  unfold psi1
  have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊M⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hM)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hle : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hn).2
    rw [max_eq_left (sub_nonneg.mpr hle)]
  · intro n hn hnot
    have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlt : ⌊y⌋₊ < n := by
      by_contra hc
      exact hnot (Finset.mem_Icc.mpr ⟨h1, not_lt.mp hc⟩)
    have hgt : y < (n : ℝ) := Nat.lt_of_floor_lt hlt
    rw [max_eq_right (by linarith), mul_zero]

/-- If `(t, λ² t)` contains no prime power, then `Δ_λ ψ₁(t) = 0`. -/
theorem deltaPsi1_eq_zero_of_no_primePow {lam t : ℝ} (hlam : 1 < lam) (ht : 1 ≤ t)
    (hno : ∀ n : ℕ, t < (n : ℝ) → (n : ℝ) < lam ^ 2 * t → ¬ IsPrimePow n) :
    deltaPsi1 lam t = 0 := by
  have ht0 : 0 ≤ t := by linarith
  have hlt1 : t ≤ lam * t := by nlinarith
  have hlt2 : lam * t ≤ lam ^ 2 * t := by nlinarith
  unfold deltaPsi1
  rw [psi1_eq_sum_max (by nlinarith : 0 ≤ lam ^ 2 * t) le_rfl,
      psi1_eq_sum_max (by nlinarith : 0 ≤ lam * t) hlt2,
      psi1_eq_sum_max ht0 (hlt1.trans hlt2),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h1 : (n : ℝ) ≤ t
  · have h2 : (n : ℝ) ≤ lam * t := h1.trans hlt1
    have h3 : (n : ℝ) ≤ lam ^ 2 * t := h2.trans hlt2
    rw [max_eq_left (sub_nonneg.mpr h3), max_eq_left (sub_nonneg.mpr h2),
        max_eq_left (sub_nonneg.mpr h1)]
    ring
  · push Not at h1
    by_cases h3 : lam ^ 2 * t ≤ (n : ℝ)
    · have h2 : lam * t ≤ (n : ℝ) := hlt2.trans h3
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · push Not at h3
      have hΛ : Λ n = 0 := by
        simp [ArithmeticFunction.vonMangoldt_apply, hno n h1 h3]
      simp [hΛ]

private lemma mul_pairE_one {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (t : ℂ) * pairE t 1 w = ((t : ℂ) ^ (w + 1) - 1) / (w * (w + 1)) := by
  unfold pairE
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 : (t : ℂ) * (t : ℂ) ^ w = (t : ℂ) ^ (w + 1) := by
    rw [Complex.cpow_add _ _ ht0, Complex.cpow_one, mul_comm]
  have h2 : (t : ℂ) * (t : ℂ) ^ (-(1 : ℂ)) = 1 := by
    rw [Complex.cpow_neg_one, mul_inv_cancel₀ ht0]
  push_cast
  rw [one_mul, mul_div_assoc', mul_sub, h1, h2]

private lemma psi1_explicit {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        (analyticOrderNatAt riemannXi ρ : ℂ) * (((t : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) ∧
    Summable (fun k : ℕ => (((t : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1)))) ∧
    ((psi1 t : ℝ) : ℂ)
      = ((t : ℂ) ^ 2 - 1) / 2 - (Real.log (2 * Real.pi) : ℂ) * ((t : ℂ) - 1)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi ρ : ℂ) *
              (((t : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))
        - ∑' k : ℕ, (((t : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1))) := by
  have htpos : (0 : ℝ) < t := by linarith
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
  obtain ⟨hS1, hS2, heq⟩ := explicit_formula_one_real t ht
  have hS1' : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℂ) *
        (((t : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) := by
    refine (hS1.mul_left (t : ℂ)).congr fun ρ => ?_
    rw [← mul_left_comm, mul_pairE_one htpos]
  have hS2' : Summable (fun k : ℕ =>
      (((t : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1)))) := by
    refine (hS2.mul_left (t : ℂ)).congr fun k => ?_
    exact mul_pairE_one htpos (trivZero k)
  refine ⟨hS1', hS2', ?_⟩
  have hpsi : psi1 t = t * ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Λ n : ℝ) * (1 - (n : ℝ) / t) := by
    unfold psi1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp [htpos.ne']
  rw [hpsi, Complex.ofReal_mul, heq]
  rw [mul_sub, mul_sub, mul_sub, ← tsum_mul_left, ← tsum_mul_left]
  have h1 : (t : ℂ) * pairE t 1 1 = ((t : ℂ) ^ 2 - 1) / 2 := by
    rw [mul_pairE_one htpos 1]
    norm_num
  have h2 : (t : ℂ) * ((Real.log (2 * Real.pi) : ℂ) * ((1 - t⁻¹ : ℝ) : ℂ))
      = (Real.log (2 * Real.pi) : ℂ) * ((t : ℂ) - 1) := by
    push_cast
    rw [mul_left_comm, mul_sub, mul_one, mul_inv_cancel₀ ht0]
  have h3 : (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
      (t : ℂ) * ((analyticOrderNatAt riemannXi ρ : ℂ) * pairE t 1 ρ))
      = ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) *
          (((t : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := by
    refine tsum_congr fun ρ => ?_
    rw [← mul_left_comm, mul_pairE_one htpos]
  have h4 : (∑' k : ℕ, (t : ℂ) * pairE t 1 (trivZero k))
      = ∑' k : ℕ, (((t : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1))) :=
    tsum_congr fun k => mul_pairE_one htpos (trivZero k)
  rw [h1, h2, h3, h4]

private lemma delta_cpow_identity {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (w : ℂ) :
    ((((lam ^ 2 * t : ℝ) : ℂ) ^ (w + 1) - 1) / (w * (w + 1)))
      - ((lam : ℂ) + 1) * ((((lam * t : ℝ) : ℂ) ^ (w + 1) - 1) / (w * (w + 1)))
      + (lam : ℂ) * (((t : ℂ) ^ (w + 1) - 1) / (w * (w + 1)))
    = (t : ℂ) ^ (w + 1) * zeroCoeff lam w := by
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hlam_add : (lam : ℂ) ^ (w + 1) = (lam : ℂ) * (lam : ℂ) ^ w := by
    rw [Complex.cpow_add _ _ hlam0, Complex.cpow_one, mul_comm]
  have h1 : ((lam * t : ℝ) : ℂ) ^ (w + 1) = ((lam : ℂ) * (lam : ℂ) ^ w) * (t : ℂ) ^ (w + 1) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hlam.le ht.le, hlam_add]
  have h2 : ((lam ^ 2 * t : ℝ) : ℂ) ^ (w + 1)
      = ((lam : ℂ) * (lam : ℂ) ^ w) ^ 2 * (t : ℂ) ^ (w + 1) := by
    rw [sq, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (mul_nonneg hlam.le hlam.le) ht.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hlam.le hlam.le, hlam_add, sq]
  rw [h1, h2]
  unfold zeroCoeff
  rw [hlam_add]
  ring

theorem deltaPsi1_explicit {lam t : ℝ} (hlam : 1 < lam) (ht : 1 ≤ t) :
    Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        (analyticOrderNatAt riemannXi ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) * zeroCoeff lam ρ)) ∧
    Summable (fun k : ℕ => (t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)) ∧
    ((deltaPsi1 lam t : ℝ) : ℂ)
      = (((lam * (lam + 1) * (lam - 1) ^ 2 / 2 * t ^ 2 : ℝ)) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) * zeroCoeff lam ρ))
        - ∑' k : ℕ, ((t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)) := by
  have hlam0 : 0 < lam := by linarith
  have ht0 : 0 < t := by linarith
  have hlt1 : 1 ≤ lam * t := by nlinarith
  have hlt2 : 1 ≤ lam ^ 2 * t := by nlinarith
  obtain ⟨hS1_0, hS2_0, heq0⟩ := psi1_explicit ht
  obtain ⟨hS1_1, hS2_1, heq1⟩ := psi1_explicit hlt1
  obtain ⟨hS1_2, hS2_2, heq2⟩ := psi1_explicit hlt2
  have hcomb1 : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℂ) *
          ((((lam ^ 2 * t : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))
        - ((lam : ℂ) + 1) * ((analyticOrderNatAt riemannXi ρ : ℂ) *
          ((((lam * t : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))
        + (lam : ℂ) * ((analyticOrderNatAt riemannXi ρ : ℂ) *
          (((t : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))
      = (analyticOrderNatAt riemannXi ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) * zeroCoeff lam ρ) := by
    intro ρ
    rw [← delta_cpow_identity hlam0 ht0 (ρ : ℂ)]
    ring
  have hcomb2 : ∀ k : ℕ,
      ((((lam ^ 2 * t : ℝ) : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1)))
        - ((lam : ℂ) + 1) *
          ((((lam * t : ℝ) : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1)))
        + (lam : ℂ) *
          (((t : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1)))
      = (t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k) :=
    fun k => delta_cpow_identity hlam0 ht0 (trivZero k)
  have hS1 : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) * zeroCoeff lam ρ)) :=
    ((hS1_2.sub (hS1_1.mul_left ((lam : ℂ) + 1))).add (hS1_0.mul_left (lam : ℂ))).congr hcomb1
  have hS2 : Summable (fun k : ℕ => (t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)) :=
    ((hS2_2.sub (hS2_1.mul_left ((lam : ℂ) + 1))).add (hS2_0.mul_left (lam : ℂ))).congr hcomb2
  refine ⟨hS1, hS2, ?_⟩
  have htsum1 :
      (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) * zeroCoeff lam ρ))
      = (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi ρ : ℂ) *
            ((((lam ^ 2 * t : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))
        - ((lam : ℂ) + 1) * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi ρ : ℂ) *
            ((((lam * t : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))
        + (lam : ℂ) * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi ρ : ℂ) *
            (((t : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hS1_2.tsum_sub (hS1_1.mul_left _)),
        ← ((hS1_2.sub (hS1_1.mul_left _)).tsum_add (hS1_0.mul_left _))]
    exact tsum_congr fun ρ => (hcomb1 ρ).symm
  have htsum2 :
      (∑' k : ℕ, (t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k))
      = (∑' k : ℕ,
          ((((lam ^ 2 * t : ℝ) : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1))))
        - ((lam : ℂ) + 1) * (∑' k : ℕ,
          ((((lam * t : ℝ) : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1))))
        + (lam : ℂ) * (∑' k : ℕ,
          (((t : ℂ) ^ (trivZero k + 1) - 1) / (trivZero k * (trivZero k + 1)))) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hS2_2.tsum_sub (hS2_1.mul_left _)),
        ← ((hS2_2.sub (hS2_1.mul_left _)).tsum_add (hS2_0.mul_left _))]
    exact tsum_congr fun k => (hcomb2 k).symm
  unfold deltaPsi1
  push_cast
  rw [heq2, heq1, heq0, htsum1, htsum2]
  push_cast
  ring

/-! ### Part 3: Trivial zero bound and lower bound on `zeroOsc` -/

private lemma hasSum_inv_succ_mul_succ_succ :
    HasSum (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
      = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hsum]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub hlim

theorem norm_trivZero_delta_le {lam t : ℝ} (hlam1 : 1 < lam) (hlam2 : lam ≤ 2) (ht : 1 ≤ t) :
    ‖∑' k : ℕ, (t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)‖ ≤ 8 / t := by
  have hlam0 : 0 < lam := by linarith
  have ht0 : 0 < t := by linarith
  have hterm : ∀ k : ℕ,
      ‖(t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)‖
        ≤ (8 / t) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hre1 : (trivZero k + 1).re = -(2 * (k : ℝ) + 1) := by
      simp [trivZero_re]; ring
    have hre0 : (trivZero k).re = -(2 * ((k : ℝ) + 1)) := trivZero_re k
    have hnt : ‖(t : ℂ) ^ (trivZero k + 1)‖ ≤ 1 / t := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre1]
      calc t ^ (-(2 * (k : ℝ) + 1))
          ≤ t ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
        _ = 1 / t := by rw [Real.rpow_neg_one, one_div]
    have hnl1 : ‖(lam : ℂ) ^ (trivZero k + 1) - 1‖ ≤ 2 := by
      calc ‖(lam : ℂ) ^ (trivZero k + 1) - 1‖
          ≤ ‖(lam : ℂ) ^ (trivZero k + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = lam ^ (-(2 * (k : ℝ) + 1)) + 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam0, hre1, norm_one]
        _ ≤ lam ^ (0 : ℝ) + 1 := by
            have : lam ^ (-(2 * (k : ℝ) + 1)) ≤ lam ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlam1.le (by linarith)
            linarith
        _ = 2 := by norm_num
    have hnl0 : ‖(lam : ℂ) ^ (trivZero k) - 1‖ ≤ 2 := by
      calc ‖(lam : ℂ) ^ (trivZero k) - 1‖
          ≤ ‖(lam : ℂ) ^ (trivZero k)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = lam ^ (-(2 * ((k : ℝ) + 1))) + 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam0, hre0, norm_one]
        _ ≤ lam ^ (0 : ℝ) + 1 := by
            have : lam ^ (-(2 * ((k : ℝ) + 1))) ≤ lam ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlam1.le (by linarith)
            linarith
        _ = 2 := by norm_num
    have hden : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ‖trivZero k * (trivZero k + 1)‖ := by
      have h1 : ‖trivZero k‖ = 2 * ((k : ℝ) + 1) := norm_trivZero k
      have h2 : ‖trivZero k + 1‖ = 2 * (k : ℝ) + 1 := by
        have e : trivZero k + 1 = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
          unfold trivZero; push_cast; ring
        rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      rw [norm_mul, h1, h2]
      nlinarith
    have hcoeff : ‖zeroCoeff lam (trivZero k)‖ ≤ 8 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      unfold zeroCoeff
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]
      have hnum : lam * ‖(lam : ℂ) ^ (trivZero k + 1) - 1‖ * ‖(lam : ℂ) ^ (trivZero k) - 1‖ ≤ 8 := by
        calc lam * ‖(lam : ℂ) ^ (trivZero k + 1) - 1‖ * ‖(lam : ℂ) ^ (trivZero k) - 1‖
            ≤ 2 * 2 * 2 := by gcongr
          _ = 8 := by norm_num
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    rw [norm_mul]
    calc ‖(t : ℂ) ^ (trivZero k + 1)‖ * ‖zeroCoeff lam (trivZero k)‖
        ≤ (1 / t) * (8 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by gcongr
      _ = (8 / t) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by ring
  have hsum_maj : Summable (fun k : ℕ => (8 / t) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) :=
    hasSum_inv_succ_mul_succ_succ.summable.mul_left (8 / t)
  have hsum_norm : Summable (fun k : ℕ => ‖(t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)‖) :=
    hsum_maj.of_nonneg_of_le (fun k => norm_nonneg _) hterm
  calc ‖∑' k : ℕ, (t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)‖
      ≤ ∑' k : ℕ, ‖(t : ℂ) ^ (trivZero k + 1) * zeroCoeff lam (trivZero k)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (8 / t) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
        hsum_norm.tsum_le_tsum hterm hsum_maj
    _ = (8 / t) * 1 := by rw [tsum_mul_left, hasSum_inv_succ_mul_succ_succ.tsum_eq]
    _ = 8 / t := mul_one _

theorem zeroOsc_lower_of_no_primePow (hRH : RiemannHypothesis) {δ t : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (ht : 1 ≤ t) (hbig : 16 ≤ δ ^ 2 * t ^ 3)
    (hno : ∀ n : ℕ, t < (n : ℝ) → (n : ℝ) < (1 + δ) ^ 2 * t → ¬ IsPrimePow n) :
    (1 / 2) * δ ^ 2 * Real.sqrt t ≤ ‖zeroOsc δ (Real.log t)‖ := by
  have ht0 : 0 < t := by linarith
  have hlam1 : 1 < 1 + δ := by linarith
  have hlam2 : 1 + δ ≤ 2 := by linarith
  obtain ⟨hS1, _, hexp⟩ := deltaPsi1_explicit hlam1 ht
  have hzero : deltaPsi1 (1 + δ) t = 0 := deltaPsi1_eq_zero_of_no_primePow hlam1 ht hno
  rw [hzero, Complex.ofReal_zero] at hexp
  have htriv := norm_trivZero_delta_le hlam1 hlam2 ht
  -- Rewrite the nontrivial zero sum as t^(3/2) * zeroOsc δ (log t)
  have hfac : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) * zeroCoeff (1 + δ) ρ)
      = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          ((analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
            Complex.exp (Complex.I * ((ρ : ℂ).im * Real.log t : ℝ))) := by
    intro ρ
    have hre := riemannXi_zero_re_of_RH hRH ρ.2
    have hρeq : (ρ : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) + (((ρ : ℂ).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre]; norm_num
      · simp
    have hcpow : (t : ℂ) ^ ((ρ : ℂ) + 1)
        = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ρ : ℂ).im * Real.log t : ℝ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
          ← Complex.ofReal_log ht0.le, hρeq, mul_add, Complex.exp_add,
          Real.rpow_def_of_pos ht0, Complex.ofReal_exp]
      congr 1
      · push_cast; ring
      · push_cast; ring
    rw [hcpow]
    ring
  have hZeq : (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℂ) * ((t : ℂ) ^ ((ρ : ℂ) + 1) * zeroCoeff (1 + δ) ρ))
      = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * zeroOsc δ (Real.log t) := by
    unfold zeroOsc
    rw [← tsum_mul_left]
    exact tsum_congr hfac
  -- From 0 = M - Z - T, get M = Z + T, hence ‖M‖ ≤ ‖Z‖ + ‖T‖
  set M : ℝ := (1 + δ) * ((1 + δ) + 1) * ((1 + δ) - 1) ^ 2 / 2 * t ^ 2
  set T : ℂ := ∑' k : ℕ, (t : ℂ) ^ (trivZero k + 1) * zeroCoeff (1 + δ) (trivZero k)
  have hMeq : (M : ℂ) = ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * zeroOsc δ (Real.log t) + T := by
    rw [← hZeq]
    linear_combination -hexp
  have hMpos : δ ^ 2 * t ^ 2 ≤ M := by
    dsimp [M]
    have h1 : (2 : ℝ) ≤ (1 + δ) * ((1 + δ) + 1) := by nlinarith
    have h2 : ((1 + δ) - 1) ^ 2 = δ ^ 2 := by ring
    rw [h2]
    nlinarith [sq_nonneg δ, sq_nonneg t]
  have hMnorm : M ≤ t ^ (3 / 2 : ℝ) * ‖zeroOsc δ (Real.log t)‖ + 8 / t := by
    have h1 : ‖(M : ℂ)‖ ≤ ‖((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * zeroOsc δ (Real.log t)‖ + ‖T‖ := by
      rw [hMeq]; exact norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    linarith
  have htriv_small : 8 / t ≤ (1 / 2) * δ ^ 2 * t ^ 2 := by
    rw [div_le_iff₀ ht0]
    nlinarith
  have hmain : (1 / 2) * δ ^ 2 * t ^ 2 ≤ t ^ (3 / 2 : ℝ) * ‖zeroOsc δ (Real.log t)‖ := by
    linarith
  have hpow : t ^ (2 : ℝ) = t ^ (3 / 2 : ℝ) * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    norm_num
  have hsq : t ^ (2 : ℕ) = t ^ (3 / 2 : ℝ) * Real.sqrt t := by
    rw [← Real.rpow_natCast]; simpa using hpow
  have ht32 : (0 : ℝ) < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
  rw [hsq] at hmain
  nlinarith

end GRHDownstream
