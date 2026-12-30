module

public import GRHDownstream.ExplicitReal
public import SchoenfeldRH.Lemmas.p4.DigammaAux

/-!
# Selberg's Fejér-weighted L² mean-square bound for zero sums under RH

Main results:
1. `re_digamma_line_le`: `Re ψ(5/4 + i t / 2) ≤ log(|t| + 4) + C` via `SchoenfeldRH.P4.hasSum_digamma`.
2. `local_zero_density`: under RH, `∑_{ρ ∈ S} m_ρ * 2 / (4 + (t - γ_ρ)²) ≤ C₀ log(|t| + 4)`.
3. `unit_interval_zero_count`: zeros in `k ≤ |γ| < k + 1` have total multiplicity `≤ 5 C₀ log(k + 4)`.
4. `norm_zeroCoeff_le_sq` and `norm_zeroCoeff_le_inv_norm_sq`: sharp bounds on `zeroCoeff (1 + δ) ρ`.
5. `fejer_integral_re_im`: exact evaluation and nonnegative upper bound for the Fejér Fourier transform.
6. `selberg_mean_square_bound`: under RH,
   `∫_{U-1}^{U+1} (1 - |u - U|) ‖zeroOsc δ u‖² du ≤ C δ³ (log (1/δ))²` for `0 < δ ≤ 1/4`.
-/

@[expose] public section


open Complex MeasureTheory Set Filter ArithmeticFunction
open SchoenfeldRH SchoenfeldRH.Explicit

namespace GRHDownstream

/-! ### Part 1: Elementary telescoping and harmonic bounds -/

private lemma sum_inv_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((max N 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hmax1 : max n 1 = n := max_eq_left hn1
      have hmax2 : max (n + 1) 1 = n + 1 := max_eq_left (by omega)
      rw [hmax1] at ih
      rw [hmax2, Finset.sum_range_succ]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos hpos
        rw [Real.log_div (by positivity) hn_pos.ne', inv_div] at hlog
        have heq : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
          field_simp; ring
        linarith
      push_cast
      linarith

private lemma hasSum_inv_shift_mul (a : ℕ) (ha : 1 ≤ a) :
    HasSum (fun j : ℕ => (1 : ℝ) / (((j : ℝ) + a) * ((j : ℝ) + a + 1))) (1 / (a : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / (((j : ℝ) + a) * ((j : ℝ) + a + 1))
      = 1 / (a : ℝ) - 1 / ((n : ℝ) + a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + a ≠ 0 := by positivity
      have h2 : (n : ℝ) + a + 1 ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hsum]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + a)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + a)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div] using h1
  simpa using tendsto_const_nhds.sub hlim

private lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) h

/-! ### Part 2: Digamma bound on Re(w) = 5/4 and local zero density -/

theorem re_digamma_line_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      (Complex.digamma ((5 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I)).re
        ≤ Real.log (|t| + 4) + C := by
  refine ⟨3 + |Real.eulerMascheroniConstant|, by positivity, fun t => ?_⟩
  set y : ℝ := t / 2
  set w : ℂ := (5 / 4 : ℂ) + (y : ℂ) * Complex.I
  have hw_re : w.re = 5 / 4 := by simp [w]
  have hw_im : w.im = y := by simp [w]
  have hw : 1 / 2 < w.re := by rw [hw_re]; norm_num
  have hsum_c := SchoenfeldRH.P4.hasSum_digamma hw
  have hsum := Complex.hasSum_re hsum_c
  set f : ℕ → ℝ := fun k => (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)).re
  have hf_eq : ∀ k : ℕ, f k = 1 / ((k : ℝ) + 1) - ((k : ℝ) + 5 / 4) / (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2) := by
    intro k
    dsimp [f]
    congr 1
    · have : (1 : ℂ) / ((k : ℂ) + 1) = (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    · rw [one_div, Complex.inv_re, Complex.normSq_apply]
      simp [hw_re, hw_im, sq]
  set N : ℕ := ⌈|y|⌉₊ + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hyN : |y| ≤ (N : ℝ) := by
    have h1 : |y| ≤ (⌈|y|⌉₊ : ℝ) := Nat.le_ceil |y|
    have h2 : (⌈|y|⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hN_le : (N : ℝ) ≤ |t| + 4 := by
    have h1 : (⌈|y|⌉₊ : ℝ) < |y| + 1 := Nat.ceil_lt_add_one (abs_nonneg y)
    have h2 : |y| = |t| / 2 := by simp [y, abs_div]
    have h3 : (N : ℝ) = (⌈|y|⌉₊ : ℝ) + 1 := by simp [N]
    linarith [abs_nonneg t]
  have hsplit : (∑' k : ℕ, f k) = (∑ k ∈ Finset.range N, f k) + ∑' j : ℕ, f (j + N) :=
    (hsum.summable.sum_add_tsum_nat_add N).symm
  -- Head bound
  have hhead : ∑ k ∈ Finset.range N, f k ≤ 1 + Real.log (|t| + 4) := by
    calc ∑ k ∈ Finset.range N, f k
        ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [hf_eq k]
          have hnn : 0 ≤ ((k : ℝ) + 5 / 4) / (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2) := by positivity
          linarith
      _ ≤ 1 + Real.log ((max N 1 : ℕ) : ℝ) := sum_inv_succ_le N
      _ = 1 + Real.log (N : ℝ) := by rw [max_eq_left hN1]
      _ ≤ 1 + Real.log (|t| + 4) := by
          gcongr
  -- Tail bound
  have htail_le : ∀ j : ℕ, f (j + N)
      ≤ 1 / (((j : ℝ) + N + 1) * ((j : ℝ) + N + 2))
        + (N : ℝ) * (1 / (((j : ℝ) + N) * ((j : ℝ) + N + 1))) := by
    intro j
    set k : ℕ := j + N
    have hk_eq : (k : ℝ) = (j : ℝ) + N := by simp [k]
    rw [hf_eq k]
    have hden1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hden2 : (0 : ℝ) < ((k : ℝ) + 5 / 4) ^ 2 + y ^ 2 := by positivity
    have halg : 1 / ((k : ℝ) + 1) - ((k : ℝ) + 5 / 4) / (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2)
        = (1 / 4 * ((k : ℝ) + 5 / 4)) / (((k : ℝ) + 1) * (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2))
          + y ^ 2 / (((k : ℝ) + 1) * (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2)) := by
      field_simp
      ring
    rw [halg]
    have hpart1 : (1 / 4 * ((k : ℝ) + 5 / 4)) / (((k : ℝ) + 1) * (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2))
        ≤ 1 / (((j : ℝ) + N + 1) * ((j : ℝ) + N + 2)) := by
      rw [← hk_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg y, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hpart2 : y ^ 2 / (((k : ℝ) + 1) * (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2))
        ≤ (N : ℝ) * (1 / (((j : ℝ) + N) * ((j : ℝ) + N + 1))) := by
      have hy2 : y ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [← sq_abs y]
        exact sq_le_sq' (by linarith [abs_nonneg y]) hyN
      have hk_ge_N : (N : ℝ) ≤ (k : ℝ) := by rw [hk_eq]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      rw [mul_one_div, ← hk_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcub : (N : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2) := by
        have h1 : (N : ℝ) * (k : ℝ) ≤ ((k : ℝ) + 5 / 4) ^ 2 := by nlinarith
        nlinarith [sq_nonneg y]
      calc y ^ 2 * ((k : ℝ) * ((k : ℝ) + 1))
          ≤ (N : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) := by gcongr
        _ = (N : ℝ) * ((N : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) := by ring
        _ ≤ (N : ℝ) * (((k : ℝ) + 1) * (((k : ℝ) + 5 / 4) ^ 2 + y ^ 2)) := by gcongr
    linarith
  have hsum_m1 : Summable (fun j : ℕ => (1 : ℝ) / (((j : ℝ) + (N + 1 : ℕ)) * ((j : ℝ) + (N + 1 : ℕ) + 1))) :=
    (hasSum_inv_shift_mul (N + 1) (by omega)).summable
  have hsum_m1' : Summable (fun j : ℕ => (1 : ℝ) / (((j : ℝ) + N + 1) * ((j : ℝ) + N + 2))) := by
    refine hsum_m1.congr fun j => ?_
    push_cast; ring_nf
  have hsum_m2 : Summable (fun j : ℕ => (N : ℝ) * (1 / (((j : ℝ) + N) * ((j : ℝ) + N + 1)))) :=
    (hasSum_inv_shift_mul N hN1).summable.mul_left (N : ℝ)
  have hsum_tail : Summable (fun j : ℕ => f (j + N)) :=
    (summable_nat_add_iff N).mpr hsum.summable
  have htail : (∑' j : ℕ, f (j + N)) ≤ 2 := by
    have hle := hsum_tail.tsum_le_tsum htail_le (hsum_m1'.add hsum_m2)
    rw [hsum_m1'.tsum_add hsum_m2, tsum_mul_left, (hasSum_inv_shift_mul N hN1).tsum_eq] at hle
    have hts1 : (∑' j : ℕ, (1 : ℝ) / (((j : ℝ) + N + 1) * ((j : ℝ) + N + 2))) = 1 / ((N : ℝ) + 1) := by
      have := (hasSum_inv_shift_mul (N + 1) (by omega)).tsum_eq
      push_cast at this
      convert this using 1
      refine tsum_congr fun j => ?_
      ring_nf
    rw [hts1] at hle
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hNpos.ne']
    linarith
  have hval : (Complex.digamma w - Complex.digamma 1).re = ∑' k : ℕ, f k := hsum.tsum_eq.symm
  have hd1 : (Complex.digamma 1).re = -Real.eulerMascheroniConstant := by
    rw [Complex.digamma_one]
    simp
  rw [Complex.sub_re, hd1] at hval
  linarith [neg_le_abs Real.eulerMascheroniConstant, hsplit]

theorem local_zero_density (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (t : ℝ) (S : Finset {ρ : ℂ // riemannXi ρ = 0}),
      ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + (t - (ρ : ℂ).im) ^ 2))
        ≤ C₀ * Real.log (|t| + 4) := by
  obtain ⟨Cψ, hCψ0, hdig⟩ := re_digamma_line_le
  have hLsumm : Summable (fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 2 : ℝ) : ℂ) n‖) := by
    have h := LSeriesSummable_vonMangoldt (s := ((5 / 2 : ℝ) : ℂ)) (by simp; norm_num)
    rwa [LSeriesSummable, ← summable_norm_iff] at h
  set CL : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 2 : ℝ) : ℂ) n‖
  have hCL0 : 0 ≤ CL := tsum_nonneg fun n => norm_nonneg _
  refine ⟨CL + 3 + Cψ / 2, by positivity, fun t S => ?_⟩
  set s : ℂ := (5 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 5 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs1 : 1 < s.re := by rw [hs_re]; norm_num
  have hxi : riemannXi s ≠ 0 := riemannXi_ne_zero_of_RH hRH (by rw [hs_re]; norm_num)
  -- Poisson sum at s = 5/2 + i t
  have h1 := Complex.hasSum_re (hasSum_hadamard_riemannXi hxi)
  have h2 := (hasSum_zero_inv_norm_sq hRH).mul_left (1 / 2)
  have h3 := h1.sub h2
  have hpois : HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + (t - (ρ : ℂ).im) ^ 2)))
      (deriv riemannXi s / riemannXi s).re := by
    convert h3 using 1
    · funext ρ
      have hre := riemannXi_zero_re_of_RH hRH ρ.2
      rw [norm_sq_of_re_eq_half hre, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re]
      have e1 : (1 / (s - (ρ : ℂ))).re = 2 / (4 + (t - (ρ : ℂ).im) ^ 2) := by
        rw [one_div, Complex.inv_re, Complex.normSq_apply]
        simp [hs_re, hs_im, hre]
        ring
      have e2 : (1 / (ρ : ℂ)).re = 1 / 2 * (1 / (1 / 4 + (ρ : ℂ).im ^ 2)) := by
        rw [one_div, Complex.inv_re, Complex.normSq_apply, hre]
        ring
      rw [e1, e2]
      ring
    · simp
  have hsum_le : ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + (t - (ρ : ℂ).im) ^ 2))
      ≤ (deriv riemannXi s / riemannXi s).re :=
    sum_le_hasSum S (fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)) hpois
  -- Bound Re(ξ'/ξ(s)) via ζ'/ζ(s) = -L(Λ, s)
  have key := logDeriv_riemannZeta_eq hs1
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  have hξ_eq : deriv riemannXi s / riemannXi s
      = -LSeries (fun n => (Λ n : ℂ)) s + 1 / s + 1 / (s - 1)
        - (Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2 := by
    linear_combination (-1 : ℂ) * key + hL
  have hL_bound : (-LSeries (fun n => (Λ n : ℂ)) s).re ≤ CL := by
    have hre_le : (-LSeries (fun n => (Λ n : ℂ)) s).re ≤ ‖LSeries (fun n => (Λ n : ℂ)) s‖ := by
      calc (-LSeries (fun n => (Λ n : ℂ)) s).re
          ≤ ‖-LSeries (fun n => (Λ n : ℂ)) s‖ := Complex.re_le_norm _
        _ = ‖LSeries (fun n => (Λ n : ℂ)) s‖ := norm_neg _
    have hnorm_eq : ∀ n : ℕ,
        ‖LSeries.term (fun n => (Λ n : ℂ)) s n‖
        = ‖LSeries.term (fun n => (Λ n : ℂ)) ((5 / 2 : ℝ) : ℂ) n‖ := by
      intro n
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs_re]
      simp
    have hLsumm_s : Summable (fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) s n‖) :=
      hLsumm.congr fun n => (hnorm_eq n).symm
    have hts := norm_tsum_le_tsum_norm hLsumm_s
    rw [tsum_congr hnorm_eq] at hts
    exact hre_le.trans hts
  have h1s : (1 / s).re ≤ 1 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hs_re, hs_im]
    have ht2 : 0 ≤ t * t := mul_self_nonneg t
    rw [div_le_one (by linarith)]
    linarith
  have h1s1 : (1 / (s - 1)).re ≤ 1 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hs_re, hs_im, sub_zero]
    have ht2 : 0 ≤ t * t := mul_self_nonneg t
    rw [div_le_one (by linarith)]
    linarith
  have hlogpi : 0 ≤ Real.log Real.pi / 2 := by
    have : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    exact div_nonneg (Real.log_nonneg this.le) (by norm_num)
  have hhalf : s / 2 = (5 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hdig_t : (Complex.digamma (s / 2) / 2).re ≤ (Real.log (|t| + 4) + Cψ) / 2 := by
    have hre_div : (Complex.digamma (s / 2) / 2).re = (Complex.digamma (s / 2)).re / 2 := by
      simp [div_eq_mul_inv]
    rw [hre_div, hhalf]
    linarith [hdig t]
  have hlog1 : 1 ≤ Real.log (|t| + 4) := by
    calc (1 : ℝ) ≤ Real.log 4 := log_four_gt_one.le
      _ ≤ Real.log (|t| + 4) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hξ_re : (deriv riemannXi s / riemannXi s).re ≤ (CL + 3 + Cψ / 2) * Real.log (|t| + 4) := by
    rw [hξ_eq]
    have hre_split :
        (-LSeries (fun n => (Λ n : ℂ)) s + 1 / s + 1 / (s - 1)
          - (Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2).re
        = (-LSeries (fun n => (Λ n : ℂ)) s).re + (1 / s).re + (1 / (s - 1)).re
          - Real.log Real.pi / 2 + (Complex.digamma (s / 2) / 2).re := by
      simp [div_eq_mul_inv]
    rw [hre_split]
    nlinarith
  exact hsum_le.trans hξ_re

theorem unit_interval_zero_count (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ (t : ℝ) (S : Finset {ρ : ℂ // riemannXi ρ = 0}),
        ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + (t - (ρ : ℂ).im) ^ 2))
          ≤ C₀ * Real.log (|t| + 4)) ∧
      (∀ (k : ℕ) (S : Finset {ρ : ℂ // riemannXi ρ = 0}),
        ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ)
        ≤ 5 * C₀ * Real.log ((k : ℝ) + 4)) := by
  obtain ⟨C₀, hC₀, hdens⟩ := local_zero_density hRH
  refine ⟨C₀, hC₀, hdens, fun k S => ?_⟩
  set Sk := S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k)
  have hterm : ∀ ρ ∈ Sk,
      (2 / 5 : ℝ) * (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ)
      ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + ((k : ℝ) - (ρ : ℂ).im) ^ 2))
        + (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + (-(k : ℝ) - (ρ : ℂ).im) ^ 2)) := by
    intro ρ hρ
    have hfl : ⌊|(ρ : ℂ).im|⌋₊ = k := (Finset.mem_filter.mp hρ).2
    have hge : (k : ℝ) ≤ |(ρ : ℂ).im| := hfl ▸ Nat.floor_le (abs_nonneg _)
    have hlt : |(ρ : ℂ).im| < (k : ℝ) + 1 := by
      have := Nat.lt_floor_add_one |(ρ : ℂ).im|
      rw [hfl] at this
      exact this
    have hm : (0 : ℝ) ≤ analyticOrderNatAt riemannXi (ρ : ℂ) := Nat.cast_nonneg _
    have hnn1 : 0 ≤ (2 : ℝ) / (4 + ((k : ℝ) - (ρ : ℂ).im) ^ 2) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) / (4 + (-(k : ℝ) - (ρ : ℂ).im) ^ 2) := by positivity
    have hbound : (2 / 5 : ℝ) ≤ 2 / (4 + ((k : ℝ) - (ρ : ℂ).im) ^ 2)
        + 2 / (4 + (-(k : ℝ) - (ρ : ℂ).im) ^ 2) := by
      by_cases hsign : 0 ≤ (ρ : ℂ).im
      · rw [abs_of_nonneg hsign] at hge hlt
        have hsq : ((k : ℝ) - (ρ : ℂ).im) ^ 2 ≤ 1 := by nlinarith
        have h1 : (2 / 5 : ℝ) ≤ 2 / (4 + ((k : ℝ) - (ρ : ℂ).im) ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
      · push Not at hsign
        rw [abs_of_neg hsign] at hge hlt
        have hsq : (-(k : ℝ) - (ρ : ℂ).im) ^ 2 ≤ 1 := by nlinarith
        have h2 : (2 / 5 : ℝ) ≤ 2 / (4 + (-(k : ℝ) - (ρ : ℂ).im) ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hd1 := hdens (k : ℝ) Sk
  have hd2 := hdens (-(k : ℝ)) Sk
  rw [abs_of_nonneg (Nat.cast_nonneg k)] at hd1
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hd2
  linarith

/-! ### Part 3: Bounds on `zeroCoeff (1 + δ) ρ` -/

private lemma norm_cexp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp (max z.re 0) := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * z)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (z * Complex.exp ((t : ℂ) * z)) (Set.Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have h2 : HasDerivAt f (Complex.exp ((t : ℂ) * z) * z) t := h1.cexp
    rw [mul_comm] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp (max z.re 0) := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * z).re = t * z.re := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    have h1 : t * z.re ≤ t * max z.re 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1
    have h2 : t * max z.re 0 ≤ 1 * max z.re 0 :=
      mul_le_mul_of_nonneg_right ht.2 (le_max_right _ _)
    linarith
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f] using hmv

theorem norm_zeroCoeff_le_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖zeroCoeff (1 + δ) ρ‖ ≤ 16 * δ ^ 2 := by
  set lam : ℝ := 1 + δ
  have hlam1 : 1 < lam := by linarith
  have hlam2 : lam ≤ 2 := by linarith
  have hlam0 : 0 < lam := by linarith
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam1
  have hlog_le : Real.log lam ≤ δ := by
    have := Real.log_le_sub_one_of_pos hlam0
    linarith
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h] at hρ; norm_num at hρ
  have hρ1 : ρ + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hρ] at this
    norm_num at this
  have hpow0 : ‖(lam : ℂ) ^ ρ - 1‖ ≤ 2 * δ * ‖ρ‖ := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam0.ne'),
        ← Complex.ofReal_log hlam0.le]
    have h1 := norm_cexp_sub_one_le ((Real.log lam : ℂ) * ρ)
    have hre : ((Real.log lam : ℂ) * ρ).re = Real.log lam * (1 / 2) := by
      simp [hρ]
    have hre0 : 0 ≤ ((Real.log lam : ℂ) * ρ).re := by rw [hre]; positivity
    rw [max_eq_left hre0, hre, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlog_pos] at h1
    have hexp : Real.exp (Real.log lam * (1 / 2)) ≤ 2 := by
      rw [← Real.rpow_def_of_pos hlam0]
      calc lam ^ (1 / 2 : ℝ) ≤ lam ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1.le (by norm_num)
        _ = lam := Real.rpow_one lam
        _ ≤ 2 := hlam2
    calc ‖Complex.exp ((Real.log lam : ℂ) * ρ) - 1‖
        ≤ Real.log lam * ‖ρ‖ * Real.exp (Real.log lam * (1 / 2)) := h1
      _ ≤ δ * ‖ρ‖ * 2 := by gcongr
      _ = 2 * δ * ‖ρ‖ := by ring
  have hpow1 : ‖(lam : ℂ) ^ (ρ + 1) - 1‖ ≤ 4 * δ * ‖ρ + 1‖ := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam0.ne'),
        ← Complex.ofReal_log hlam0.le]
    have h1 := norm_cexp_sub_one_le ((Real.log lam : ℂ) * (ρ + 1))
    have hre : ((Real.log lam : ℂ) * (ρ + 1)).re = Real.log lam * (3 / 2) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.one_re, hρ, zero_mul, sub_zero]
      ring
    have hre0 : 0 ≤ ((Real.log lam : ℂ) * (ρ + 1)).re := by rw [hre]; positivity
    rw [max_eq_left hre0, hre, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlog_pos] at h1
    have hexp : Real.exp (Real.log lam * (3 / 2)) ≤ 4 := by
      rw [← Real.rpow_def_of_pos hlam0]
      calc lam ^ (3 / 2 : ℝ) ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1.le (by norm_num)
        _ = lam ^ (2 : ℕ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ 2 ^ 2 := by gcongr
        _ = 4 := by norm_num
    calc ‖Complex.exp ((Real.log lam : ℂ) * (ρ + 1)) - 1‖
        ≤ Real.log lam * ‖ρ + 1‖ * Real.exp (Real.log lam * (3 / 2)) := h1
      _ ≤ δ * ‖ρ + 1‖ * 4 := by gcongr
      _ = 4 * δ * ‖ρ + 1‖ := by ring
  unfold zeroCoeff
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam0]
  have hden_pos : 0 < ‖ρ‖ * ‖ρ + 1‖ := mul_pos (norm_pos_iff.mpr hρ0) (norm_pos_iff.mpr hρ1)
  rw [div_le_iff₀ hden_pos]
  calc lam * ‖(lam : ℂ) ^ (ρ + 1) - 1‖ * ‖(lam : ℂ) ^ ρ - 1‖
      ≤ 2 * (4 * δ * ‖ρ + 1‖) * (2 * δ * ‖ρ‖) := by gcongr
    _ = 16 * δ ^ 2 * (‖ρ‖ * ‖ρ + 1‖) := by ring

theorem norm_zeroCoeff_le_inv_norm_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖zeroCoeff (1 + δ) ρ‖ ≤ 30 / ‖ρ‖ ^ 2 := by
  set lam : ℝ := 1 + δ
  have hlam1 : 1 < lam := by linarith
  have hlam2 : lam ≤ 2 := by linarith
  have hlam0 : 0 < lam := by linarith
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h] at hρ; norm_num at hρ
  have hpow0 : ‖(lam : ℂ) ^ ρ - 1‖ ≤ 3 := by
    calc ‖(lam : ℂ) ^ ρ - 1‖
        ≤ ‖(lam : ℂ) ^ ρ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = lam ^ (1 / 2 : ℝ) + 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam0, hρ, norm_one]
      _ ≤ lam ^ (1 : ℝ) + 1 := by
          have : lam ^ (1 / 2 : ℝ) ≤ lam ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlam1.le (by norm_num)
          linarith
      _ ≤ 2 + 1 := by rw [Real.rpow_one]; linarith
      _ = 3 := by norm_num
  have hpow1 : ‖(lam : ℂ) ^ (ρ + 1) - 1‖ ≤ 5 := by
    have hre1 : (ρ + 1).re = 3 / 2 := by simp [hρ]; norm_num
    calc ‖(lam : ℂ) ^ (ρ + 1) - 1‖
        ≤ ‖(lam : ℂ) ^ (ρ + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = lam ^ (3 / 2 : ℝ) + 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hlam0, hre1, norm_one]
      _ ≤ lam ^ (2 : ℝ) + 1 := by
          have : lam ^ (3 / 2 : ℝ) ≤ lam ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlam1.le (by norm_num)
          linarith
      _ ≤ 2 ^ 2 + 1 := by
          have : lam ^ (2 : ℝ) = lam ^ (2 : ℕ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [this]; gcongr
      _ = 5 := by norm_num
  have hnorm_le : ‖ρ‖ ≤ ‖ρ + 1‖ := by
    have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]; nlinarith
    nlinarith [norm_nonneg ρ, norm_nonneg (ρ + 1)]
  unfold zeroCoeff
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam0]
  have hnum : lam * ‖(lam : ℂ) ^ (ρ + 1) - 1‖ * ‖(lam : ℂ) ^ ρ - 1‖ ≤ 30 := by
    calc lam * ‖(lam : ℂ) ^ (ρ + 1) - 1‖ * ‖(lam : ℂ) ^ ρ - 1‖
        ≤ 2 * 5 * 3 := by gcongr
      _ = 30 := by norm_num
  have hden : ‖ρ‖ ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
  have hρ_sq_pos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ0)
  exact div_le_div₀ (by positivity) hnum hρ_sq_pos hden

/-! ### Part 4: Fejér Fourier transform -/

private lemma fejer_integral_const :
    ∫ v in (-1 : ℝ)..1, (1 - |v|) = 1 := by
  have h1 : IntervalIntegrable (fun v : ℝ => 1 - |v|) volume (-1) 0 :=
    (continuous_const.sub continuous_abs).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun v : ℝ => 1 - |v|) volume 0 1 :=
    (continuous_const.sub continuous_abs).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have ha : ∫ v in (-1 : ℝ)..0, (1 - |v|) = ∫ v in (-1 : ℝ)..0, (1 + v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hv
    rw [abs_of_nonpos hv.2]; ring
  have hb : ∫ v in (0 : ℝ)..1, (1 - |v|) = ∫ v in (0 : ℝ)..1, (1 - v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
    rw [abs_of_nonneg hv.1]
  rw [ha, hb]
  have hFa : ∫ v in (-1 : ℝ)..0, (1 + v) = (0 + (0 : ℝ) ^ 2 / 2) - (-1 + (-1 : ℝ) ^ 2 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => v + v ^ 2 / 2) ?_
      ((continuous_const.add continuous_id).intervalIntegrable _ _)
    intro v _
    have := (hasDerivAt_id v).fun_add ((hasDerivAt_pow 2 v).div_const 2)
    simpa [mul_div_cancel_left₀] using this
  have hFb : ∫ v in (0 : ℝ)..1, (1 - v) = (1 - (1 : ℝ) ^ 2 / 2) - (0 - (0 : ℝ) ^ 2 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => v - v ^ 2 / 2) ?_
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
    intro v _
    have := (hasDerivAt_id v).fun_sub ((hasDerivAt_pow 2 v).div_const 2)
    simpa [mul_div_cancel_left₀] using this
  rw [hFa, hFb]
  norm_num

theorem fejer_integral_re_im (ξ : ℝ) :
    (∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * v : ℝ) : ℂ))).im = 0 ∧
    0 ≤ (∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * v : ℝ) : ℂ))).re ∧
    (∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * v : ℝ) : ℂ))).re
      ≤ 8 / (4 + ξ ^ 2) := by
  set g : ℝ → ℂ := fun v => ((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * v : ℝ) : ℂ))
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  by_cases hξ : ξ = 0
  · subst hξ
    have hg0 : ∫ v in (-1 : ℝ)..1, g v = (1 : ℂ) := by
      have heq : ∀ v : ℝ, g v = ((1 - |v| : ℝ) : ℂ) := by intro v; simp [g]
      simp_rw [heq]
      rw [intervalIntegral.integral_ofReal, fejer_integral_const]
      simp
    rw [hg0]
    norm_num
  · have hIξ : Complex.I * (ξ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
    have hsplit : ∫ v in (-1 : ℝ)..1, g v = (∫ v in (-1 : ℝ)..0, g v) + ∫ v in (0 : ℝ)..1, g v :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1)).symm
    have ha : ∫ v in (-1 : ℝ)..0, g v
        = ∫ v in (-1 : ℝ)..0, ((1 + v : ℝ) : ℂ) * Complex.exp ((Complex.I * (ξ : ℂ)) * (v : ℂ)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hv
      dsimp [g]
      rw [abs_of_nonpos hv.2]
      push_cast; ring_nf
    have hb : ∫ v in (0 : ℝ)..1, g v
        = ∫ v in (0 : ℝ)..1, ((1 - v : ℝ) : ℂ) * Complex.exp ((Complex.I * (ξ : ℂ)) * (v : ℂ)) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      dsimp [g]
      rw [abs_of_nonneg hv.1]
      push_cast; ring_nf
    -- Antiderivatives on [-1, 0] and [0, 1]
    set a : ℂ := Complex.I * (ξ : ℂ)
    have ha_ne : a ≠ 0 := hIξ
    let F₂ : ℝ → ℂ := fun v => (((1 + v : ℝ) : ℂ) / a - 1 / a ^ 2) * Complex.exp (a * (v : ℂ))
    let F₁ : ℝ → ℂ := fun v => (((1 - v : ℝ) : ℂ) / a + 1 / a ^ 2) * Complex.exp (a * (v : ℂ))
    have hF₂ : ∀ v ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt F₂ (((1 + v : ℝ) : ℂ) * Complex.exp (a * (v : ℂ))) v := by
      intro v _
      have hd1 : HasDerivAt (fun x : ℝ => (((1 + x : ℝ) : ℂ) / a - 1 / a ^ 2)) (1 / a) v := by
        have h := ((hasDerivAt_const v (1 : ℂ)).add Complex.ofRealCLM.hasDerivAt).div_const a
        simpa [Complex.ofReal_add, Complex.ofReal_one] using h.sub_const (1 / a ^ 2)
      have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ))) (Complex.exp (a * (v : ℂ)) * a) v := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul a
        simpa [mul_one] using h.cexp
      have hmul := hd1.mul hd2
      convert hmul using 1
      field_simp [ha_ne]
      ring
    have hF₁ : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F₁ (((1 - v : ℝ) : ℂ) * Complex.exp (a * (v : ℂ))) v := by
      intro v _
      have hd1 : HasDerivAt (fun x : ℝ => (((1 - x : ℝ) : ℂ) / a + 1 / a ^ 2)) (-1 / a) v := by
        have h := ((hasDerivAt_const v (1 : ℂ)).sub Complex.ofRealCLM.hasDerivAt).div_const a
        simpa [Complex.ofReal_sub, Complex.ofReal_one] using h.add_const (1 / a ^ 2)
      have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ))) (Complex.exp (a * (v : ℂ)) * a) v := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul a
        simpa [mul_one] using h.cexp
      have hmul := hd1.mul hd2
      convert hmul using 1
      field_simp [ha_ne]
      ring
    have hIa := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hIb := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hval : ∫ v in (-1 : ℝ)..1, g v = ((2 * (1 - Real.cos ξ) / ξ ^ 2 : ℝ) : ℂ) := by
      rw [hsplit, ha, hb, hIa, hIb]
      dsimp [F₁, F₂]
      have ha2 : a ^ 2 = -((ξ : ℂ) ^ 2) := by
        dsimp [a]; rw [mul_pow, Complex.I_sq]; ring
      have hcos : Complex.exp a + Complex.exp (a * (-1 : ℂ)) = 2 * Complex.cos (ξ : ℂ) := by
        dsimp [a]
        rw [Complex.cos]
        have e1 : Complex.I * (ξ : ℂ) = (ξ : ℂ) * Complex.I := by ring
        have e2 : Complex.I * (ξ : ℂ) * (-1) = -((ξ : ℂ) * Complex.I) := by ring
        rw [e2, e1]
        ring
      have hξ_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have hξ2 : (ξ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hξ_ne
      push_cast
      simp only [add_zero, sub_zero, add_neg_cancel, sub_self, zero_div, zero_sub, zero_add,
        mul_zero, Complex.exp_zero, mul_one]
      rw [ha2]
      have hcomb : (1 / a - 1 / -((ξ : ℂ) ^ 2)) - -(1 / -((ξ : ℂ) ^ 2)) * Complex.exp (a * -1) +
          (1 / -((ξ : ℂ) ^ 2) * Complex.exp a - (1 / a + 1 / -((ξ : ℂ) ^ 2)))
          = (2 - (Complex.exp a + Complex.exp (a * -1))) / ((ξ : ℂ) ^ 2) := by
        field_simp [ha_ne, hξ2]
        ring
      rw [hcomb, hcos]
      ring
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_⟩
    · have hcos1 : Real.cos ξ ≤ 1 := Real.cos_le_one ξ
      have : 0 ≤ 1 - Real.cos ξ := by linarith
      positivity
    · by_cases hbig : 2 < |ξ|
      · have hξ2 : 4 < ξ ^ 2 := by
          rw [← sq_abs ξ]; nlinarith
        have hcos : -1 ≤ Real.cos ξ := Real.neg_one_le_cos ξ
        have hnum : 2 * (1 - Real.cos ξ) ≤ 4 := by linarith
        calc 2 * (1 - Real.cos ξ) / ξ ^ 2
            ≤ 4 / ξ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg ξ)
          _ ≤ 8 / (4 + ξ ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
      · push Not at hbig
        have hξ2 : ξ ^ 2 ≤ 4 := by
          rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
        have hle1 : 2 * (1 - Real.cos ξ) / ξ ^ 2 ≤ 1 := by
          have hnorm : ‖∫ v in (-1 : ℝ)..1, g v‖ ≤ ∫ v in (-1 : ℝ)..1, ‖g v‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
          have hnorm_g : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ‖g v‖ = 1 - |v| := by
            intro v hv
            dsimp [g]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal,
                mul_one, abs_of_nonneg]
            have : |v| ≤ 1 := abs_le.mpr hv
            linarith
          have hint_eq : ∫ v in (-1 : ℝ)..1, ‖g v‖ = ∫ v in (-1 : ℝ)..1, (1 - |v|) := by
            refine intervalIntegral.integral_congr fun v hv => ?_
            rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
            exact hnorm_g v hv
          rw [hval, Complex.norm_real, Real.norm_eq_abs, hint_eq, fejer_integral_const] at hnorm
          exact (le_abs_self _).trans hnorm
        have h1le : (1 : ℝ) ≤ 8 / (4 + ξ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith

/-! ### Part 5: Finite zero-sum weighted square bound and L² mean-square theorem -/

private lemma sum_Ico_telescope {K M : ℕ} (hK : 4 ≤ K) (hKM : K ≤ M) :
    ∑ k ∈ Finset.Ico K M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 2 / (K : ℝ) := by
  have hsum_ico : ∀ n : ℕ, K ≤ n →
      ∑ k ∈ Finset.Ico K n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))
      = 1 / ((K : ℝ) - 1) - 1 / ((n : ℝ) - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self]
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih]
      push_cast
      ring
  rw [hsum_ico M hKM]
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast (hK.trans hKM)
  have h1 : 1 / ((K : ℝ) - 1) ≤ 2 / (K : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h2 : 0 ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  linarith

private lemma sum_weighted_tail_le (hRH : RiemannHypothesis) {C₀ δ : ℝ} (hC₀ : 0 < C₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hunit : ∀ (k : ℕ) (S : Finset {ρ : ℂ // riemannXi ρ = 0}),
      ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ)
      ≤ 5 * C₀ * Real.log ((k : ℝ) + 4))
    (S : Finset {ρ : ℂ // riemannXi ρ = 0}) {K M : ℕ}
    (hK_ge4 : 4 ≤ K) (hKM : K ≤ M) (hK_ge : 1 / δ ≤ (K : ℝ))
    (hlog_invδ : 1 ≤ Real.log (1 / δ)) (hlogK : Real.log (K : ℝ) ≤ 2 * Real.log (1 / δ)) :
    ∑ k ∈ Finset.Ico K M,
      ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
      ≤ 295000 * C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hfiber : ∀ k ∈ Finset.Ico K M,
      ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
      ≤ (4500 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 + 24) / (K : ℝ) ^ 2) *
          (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    intro k hk
    have hkK : K ≤ k := (Finset.mem_Ico.mp hk).1
    have hk4 : 4 ≤ k := hK_ge4.trans hkK
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkK_r : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
    have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hterm : ∀ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
        ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          ((900 / (k : ℝ) ^ 4) * Real.log ((k : ℝ) + 5)) := by
      intro ρ hρ
      have hfl : ⌊|(ρ : ℂ).im|⌋₊ = k := (Finset.mem_filter.mp hρ).2
      have hre := riemannXi_zero_re_of_RH hRH ρ.2
      have hge : (k : ℝ) ≤ |(ρ : ℂ).im| := hfl ▸ Nat.floor_le (abs_nonneg _)
      have hlt : |(ρ : ℂ).im| < (k : ℝ) + 1 := by
        have := Nat.lt_floor_add_one |(ρ : ℂ).im|
        rwa [hfl] at this
      have hnorm_ge : (k : ℝ) ^ 2 ≤ ‖(ρ : ℂ)‖ ^ 2 := by
        rw [norm_sq_of_re_eq_half hre]
        have : (k : ℝ) ^ 2 ≤ (ρ : ℂ).im ^ 2 := by
          rw [← sq_abs (ρ : ℂ).im]
          exact pow_le_pow_left₀ hk_pos.le hge 2
        linarith
      have hc : ‖zeroCoeff (1 + δ) ρ‖ ≤ 30 / (k : ℝ) ^ 2 :=
        (norm_zeroCoeff_le_inv_norm_sq hδ0 hδ1 hre).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_ge)
      have hc2 : ‖zeroCoeff (1 + δ) ρ‖ ^ 2 ≤ 900 / (k : ℝ) ^ 4 := by
        have : ‖zeroCoeff (1 + δ) ρ‖ ^ 2 ≤ (30 / (k : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
        have e : (30 / (k : ℝ) ^ 2) ^ 2 = 900 / (k : ℝ) ^ 4 := by ring
        linarith
      have hlog_le : Real.log (|(ρ : ℂ).im| + 4) ≤ Real.log ((k : ℝ) + 5) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog0 : 0 ≤ Real.log (|(ρ : ℂ).im| + 4) :=
        Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im])
      calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
          = (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            (‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)) := by ring
        _ ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            ((900 / (k : ℝ) ^ 4) * Real.log ((k : ℝ) + 5)) := by gcongr
    have hlog_sq : (Real.log ((k : ℝ) + 5)) ^ 2 ≤ 2 * (Real.log (K : ℝ)) ^ 2 + 24 * (k : ℝ) / (K : ℝ) := by
      set u : ℝ := ((k : ℝ) + 5) / (K : ℝ)
      have hu1 : 1 ≤ u := by dsimp [u]; rw [one_le_div hKpos]; linarith
      have hlu : Real.log u ≤ 2 * Real.sqrt u := by
        have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
        have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
          rw [Real.log_sqrt (by linarith)]; ring
        linarith
      have hlu2 : (Real.log u) ^ 2 ≤ 4 * u := by
        have h1 : (Real.log u) ^ 2 ≤ (2 * Real.sqrt u) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hu1) hlu 2
        rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
        linarith
      have hsplit_log : Real.log ((k : ℝ) + 5) = Real.log (K : ℝ) + Real.log u := by
        dsimp [u]
        rw [Real.log_div (by positivity) hKpos.ne']
        ring
      have h3k : u ≤ 3 * (k : ℝ) / (K : ℝ) := by
        dsimp [u]
        exact div_le_div_of_nonneg_right (by linarith) hKpos.le
      have hlu2' : (Real.log u) ^ 2 ≤ 12 * (k : ℝ) / (K : ℝ) := by
        calc (Real.log u) ^ 2 ≤ 4 * u := hlu2
          _ ≤ 4 * (3 * (k : ℝ) / (K : ℝ)) := by linarith
          _ = 12 * (k : ℝ) / (K : ℝ) := by ring
      have hsq : (Real.log (K : ℝ) + Real.log u) ^ 2
          ≤ 2 * (Real.log (K : ℝ)) ^ 2 + 2 * (Real.log u) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (K : ℝ) - Real.log u)]
      have h24 : 2 * (12 * (k : ℝ) / (K : ℝ)) = 24 * (k : ℝ) / (K : ℝ) := by ring
      rw [hsplit_log]
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have htele_diff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [hk1_pos.ne', hk_pos.ne']; ring
    have hinv4 : 1 / (k : ℝ) ^ 4 ≤ (1 / (K : ℝ) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      rw [htele_diff, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (K : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hKpos.le hkK_r 2
      have h2 : ((k : ℝ) - 1) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hinv3 : ((k : ℝ) / (K : ℝ)) / (k : ℝ) ^ 4
        ≤ (1 / (K : ℝ) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      rw [htele_diff, one_div_mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (K : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h2 : (K : ℝ) ^ 2 * ((k : ℝ) - 1) * (k : ℝ) ≤ (K : ℝ) * (k : ℝ) ^ 3 := by
        have : (K : ℝ) * ((k : ℝ) - 1) * (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
        nlinarith
      nlinarith
    have hlog5_0 : 0 ≤ Real.log ((k : ℝ) + 5) := Real.log_nonneg (by linarith)
    calc ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
        ≤ (∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ)) *
            ((900 / (k : ℝ) ^ 4) * Real.log ((k : ℝ) + 5)) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ (5 * C₀ * Real.log ((k : ℝ) + 4)) * ((900 / (k : ℝ) ^ 4) * Real.log ((k : ℝ) + 5)) :=
          mul_le_mul_of_nonneg_right (hunit k S) (by positivity)
      _ ≤ (5 * C₀ * Real.log ((k : ℝ) + 5)) * ((900 / (k : ℝ) ^ 4) * Real.log ((k : ℝ) + 5)) := by
          have := Real.log_le_log (by positivity) (by linarith : (k : ℝ) + 4 ≤ (k : ℝ) + 5)
          gcongr
      _ = 4500 * C₀ * ((Real.log ((k : ℝ) + 5)) ^ 2 / (k : ℝ) ^ 4) := by ring
      _ ≤ 4500 * C₀ * ((2 * (Real.log (K : ℝ)) ^ 2 + 24 * ((k : ℝ) / (K : ℝ))) / (k : ℝ) ^ 4) := by
          have : (24 * (k : ℝ) / (K : ℝ)) = 24 * ((k : ℝ) / (K : ℝ)) := by ring
          rw [← this]; gcongr
      _ = 4500 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 * (1 / (k : ℝ) ^ 4)
            + 24 * (((k : ℝ) / (K : ℝ)) / (k : ℝ) ^ 4)) := by ring
      _ ≤ 4500 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 * ((1 / (K : ℝ) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)))
            + 24 * ((1 / (K : ℝ) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)))) := by
          gcongr
      _ = (4500 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 + 24) / (K : ℝ) ^ 2) *
            (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by ring
  have htele : ∑ k ∈ Finset.Ico K M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 2 / (K : ℝ) :=
    sum_Ico_telescope hK_ge4 hKM
  have hKinv : 1 / (K : ℝ) ≤ δ := by
    rw [div_le_iff₀ hKpos]
    have := mul_le_mul_of_nonneg_right hK_ge hδ0.le
    rw [div_mul_cancel₀ _ hδ0.ne'] at this
    linarith
  have hKinv3 : 1 / (K : ℝ) ^ 3 ≤ δ ^ 3 := by
    have h1 : (1 / (K : ℝ)) ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (by positivity) hKinv 3
    simpa [one_div, inv_pow] using h1
  have hlogK_sq : (Real.log (K : ℝ)) ^ 2 ≤ 4 * (Real.log (1 / δ)) ^ 2 := by
    have h0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    have h1 : (Real.log (K : ℝ)) ^ 2 ≤ (2 * Real.log (1 / δ)) ^ 2 :=
      pow_le_pow_left₀ h0 hlogK 2
    linarith
  calc ∑ k ∈ Finset.Ico K M,
        ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
      ≤ ∑ k ∈ Finset.Ico K M,
          (4500 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 + 24) / (K : ℝ) ^ 2) *
            (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := Finset.sum_le_sum hfiber
    _ = (4500 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 + 24) / (K : ℝ) ^ 2) *
          ∑ k ∈ Finset.Ico K M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (4500 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 + 24) / (K : ℝ) ^ 2) * (2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
    _ = 9000 * C₀ * (2 * (Real.log (K : ℝ)) ^ 2 + 24) * (1 / (K : ℝ) ^ 3) := by ring
    _ ≤ 9000 * C₀ * (2 * (4 * (Real.log (1 / δ)) ^ 2) + 24 * (Real.log (1 / δ)) ^ 2) * δ ^ 3 := by
          have h1sq : (1 : ℝ) ≤ (Real.log (1 / δ)) ^ 2 := by nlinarith
          have hbr : 2 * (Real.log (K : ℝ)) ^ 2 + 24 ≤ 2 * (4 * (Real.log (1 / δ)) ^ 2) + 24 * (Real.log (1 / δ)) ^ 2 := by
            nlinarith
          gcongr
    _ = 288000 * C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by ring
    _ ≤ 295000 * C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by
          have : 0 ≤ C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by positivity
          linarith

private lemma sum_weighted_zeroCoeff_sq_le (hRH : RiemannHypothesis) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ (t : ℝ) (S : Finset {ρ : ℂ // riemannXi ρ = 0}),
        ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + (t - (ρ : ℂ).im) ^ 2))
          ≤ C₁ * Real.log (|t| + 4)) ∧
      (∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 → ∀ (S : Finset {ρ : ℂ // riemannXi ρ = 0}),
        ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
          ≤ (320000 * C₁) * δ ^ 3 * (Real.log (1 / δ)) ^ 2) := by
  obtain ⟨C₀, hC₀, hdens, hunit⟩ := unit_interval_zero_count hRH
  refine ⟨C₀, hC₀, hdens, fun δ hδ0 hδ1 S => ?_⟩
  set K : ℕ := ⌈1 / δ⌉₊
  have h1d_ge4 : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hK_ge4 : 4 ≤ K := by
    have : (4 : ℝ) ≤ (K : ℝ) := h1d_ge4.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hK_ge : 1 / δ ≤ (K : ℝ) := Nat.le_ceil (1 / δ)
  have hK_le : (K : ℝ) ≤ 2 / δ := by
    have hlt : (K : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / δ = 1 / δ + 1 / δ := by ring
    linarith
  have hlog_invδ : 1 ≤ Real.log (1 / δ) := by
    calc (1 : ℝ) ≤ Real.log 4 := log_four_gt_one.le
      _ ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h1d_ge4
  have hlogK5 : Real.log ((K : ℝ) + 5) ≤ 3 * Real.log (1 / δ) := by
    have h4 : 4 / δ = 2 / δ + 2 * (1 / δ) := by ring
    have hle : (K : ℝ) + 5 ≤ 4 / δ := by linarith
    have h1 : Real.log ((K : ℝ) + 5) ≤ Real.log (4 / δ) := Real.log_le_log (by positivity) hle
    have h2 : Real.log (4 / δ) = Real.log 4 + Real.log (1 / δ) := by
      rw [show (4 : ℝ) / δ = 4 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 4 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h1d_ge4
    linarith
  have hlogK : Real.log (K : ℝ) ≤ 2 * Real.log (1 / δ) := by
    have h1 : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 5) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 / δ) := Real.log_le_log (by positivity) hK_le
    have h3 : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
      rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  -- Partition S by k = ⌊|γ|⌋₊ ∈ Finset.range M
  set M : ℕ := max K ((S.sup fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊) + 1)
  have hmaps : ∀ ρ ∈ S, ⌊|ρ.1.im|⌋₊ ∈ Finset.range M := by
    intro ρ hρ
    rw [Finset.mem_range]
    have hle : ⌊|ρ.1.im|⌋₊ ≤ S.sup (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊) := Finset.le_sup (f := fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊) hρ
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hKM : K ≤ M := le_max_left _ _
  have hrange_split : Finset.range M = Finset.range K ∪ Finset.Ico K M := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range K) (Finset.Ico K M) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega
  rw [hrange_split, Finset.sum_union hdisj]
  -- Head: k < K
  have hhead : ∑ k ∈ Finset.range K,
      ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
      ≤ 25000 * C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by
    have hfiber : ∀ k ∈ Finset.range K,
        ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
        ≤ 1280 * C₀ * δ ^ 4 * (Real.log ((K : ℝ) + 5)) ^ 2 := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hterm : ∀ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
          ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
            (256 * δ ^ 4 * Real.log ((K : ℝ) + 5)) := by
        intro ρ hρ
        have hfl : ⌊|(ρ : ℂ).im|⌋₊ = k := (Finset.mem_filter.mp hρ).2
        have hre := riemannXi_zero_re_of_RH hRH ρ.2
        have hc : ‖zeroCoeff (1 + δ) ρ‖ ≤ 16 * δ ^ 2 := norm_zeroCoeff_le_sq hδ0 hδ1 hre
        have hc2 : ‖zeroCoeff (1 + δ) ρ‖ ^ 2 ≤ 256 * δ ^ 4 := by
          have : ‖zeroCoeff (1 + δ) ρ‖ ^ 2 ≤ (16 * δ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hc 2
          linarith
        have hlt : |(ρ : ℂ).im| < (k : ℝ) + 1 := by
          have := Nat.lt_floor_add_one |(ρ : ℂ).im|
          rwa [hfl] at this
        have hlog_le : Real.log (|(ρ : ℂ).im| + 4) ≤ Real.log ((K : ℝ) + 5) := by
          refine Real.log_le_log (by positivity) ?_
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt.le
          linarith
        have hlog0 : 0 ≤ Real.log (|(ρ : ℂ).im| + 4) :=
          Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im])
        have hm0 : (0 : ℝ) ≤ analyticOrderNatAt riemannXi (ρ : ℂ) := Nat.cast_nonneg _
        calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
              ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
            = (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
              (‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)) := by ring
          _ ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
              (256 * δ ^ 4 * Real.log ((K : ℝ) + 5)) := by gcongr
      calc ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
              ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
          ≤ (∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
              (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ)) *
              (256 * δ ^ 4 * Real.log ((K : ℝ) + 5)) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
        _ ≤ (5 * C₀ * Real.log ((k : ℝ) + 4)) * (256 * δ ^ 4 * Real.log ((K : ℝ) + 5)) := by
            have hlog5 : 0 ≤ Real.log ((K : ℝ) + 5) := Real.log_nonneg (by linarith)
            exact mul_le_mul_of_nonneg_right (hunit k S) (by positivity)
        _ ≤ (5 * C₀ * Real.log ((K : ℝ) + 5)) * (256 * δ ^ 4 * Real.log ((K : ℝ) + 5)) := by
            have hkK : (k : ℝ) + 4 ≤ (K : ℝ) + 5 := by
              have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt.le
              linarith
            have hlog5 : 0 ≤ Real.log ((K : ℝ) + 5) := Real.log_nonneg (by linarith)
            have hlog_k := Real.log_le_log (by positivity) hkK
            gcongr
        _ = 1280 * C₀ * δ ^ 4 * (Real.log ((K : ℝ) + 5)) ^ 2 := by ring
    calc ∑ k ∈ Finset.range K,
          ∑ ρ ∈ S.filter (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => ⌊|ρ.1.im|⌋₊ = k),
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
              ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4)
        ≤ ∑ _k ∈ Finset.range K, (1280 * C₀ * δ ^ 4 * (Real.log ((K : ℝ) + 5)) ^ 2) :=
          Finset.sum_le_sum hfiber
      _ = (K : ℝ) * (1280 * C₀ * δ ^ 4 * (Real.log ((K : ℝ) + 5)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 / δ) * (1280 * C₀ * δ ^ 4 * (3 * Real.log (1 / δ)) ^ 2) := by
          have hlog0 : 0 ≤ Real.log ((K : ℝ) + 5) := Real.log_nonneg (by linarith)
          have hsq : (Real.log ((K : ℝ) + 5)) ^ 2 ≤ (3 * Real.log (1 / δ)) ^ 2 :=
            pow_le_pow_left₀ hlog0 hlogK5 2
          gcongr
      _ = 23040 * C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by field_simp [hδ0.ne']; ring
      _ ≤ 25000 * C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by
          have : 0 ≤ C₀ * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by positivity
          linarith
  -- Tail: K ≤ k < M
  have htail := sum_weighted_tail_le hRH hC₀ hδ0 hδ1 hunit S hK_ge4 hKM hK_ge hlog_invδ hlogK
  linarith

private lemma finite_zeroOsc_mean_square {C₁ : ℝ}
    (hdens : ∀ (t : ℝ) (S : Finset {ρ : ℂ // riemannXi ρ = 0}),
      ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (2 / (4 + (t - (ρ : ℂ).im) ^ 2))
        ≤ C₁ * Real.log (|t| + 4))
    (δ U : ℝ) (S : Finset {ρ : ℂ // riemannXi ρ = 0}) :
    ∫ u in (U - 1)..(U + 1),
      (1 - |u - U|) *
        ‖∑ ρ ∈ S, (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
          Complex.exp (Complex.I * (((ρ : ℂ).im * u : ℝ) : ℂ))‖ ^ 2
    ≤ 4 * C₁ * ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
        ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4) := by
  let a : {ρ : ℂ // riemannXi ρ = 0} → ℂ := fun ρ =>
    (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
      Complex.exp (Complex.I * (((ρ : ℂ).im * U : ℝ) : ℂ))
  -- Shift u = v + U
  have hshift :
      ∫ u in (U - 1)..(U + 1),
        (1 - |u - U|) *
          ‖∑ ρ ∈ S, (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
            Complex.exp (Complex.I * (((ρ : ℂ).im * u : ℝ) : ℂ))‖ ^ 2
      = ∫ v in (-1 : ℝ)..1,
        (1 - |v|) *
          ‖∑ ρ ∈ S, a ρ * Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ))‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => (1 - |u - U|) *
        ‖∑ ρ ∈ S, (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
          Complex.exp (Complex.I * (((ρ : ℂ).im * u : ℝ) : ℂ))‖ ^ 2)
      (a := -1) (b := 1) U
    have he1 : (-1 : ℝ) + U = U - 1 := by ring
    have he2 : (1 : ℝ) + U = U + 1 := by ring
    rw [he1, he2] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [add_sub_cancel_right]
    have hsum_eq :
        (∑ ρ ∈ S, (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
          Complex.exp (Complex.I * (((ρ : ℂ).im * (v + U) : ℝ) : ℂ)))
        = ∑ ρ ∈ S, a ρ * Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hexp : Complex.exp (Complex.I * (((ρ : ℂ).im * (v + U) : ℝ) : ℂ))
          = Complex.exp (Complex.I * (((ρ : ℂ).im * U : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [a]
      rw [hexp]
      ring
    rw [hsum_eq]
  rw [hshift]
  -- Expand ‖∑_ρ a_ρ e^{i γ_ρ v}‖² as Re of double finite sum
  let pairTerm : {ρ : ℂ // riemannXi ρ = 0} → {ρ : ℂ // riemannXi ρ = 0} → ℝ → ℂ :=
    fun ρ ρ' v =>
      (a ρ * starRingEnd ℂ (a ρ')) *
        (((1 - |v| : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((((ρ : ℂ).im - (ρ' : ℂ).im) * v : ℝ) : ℂ)))
  have hexpand : ∀ v : ℝ,
      (1 - |v|) * ‖∑ ρ ∈ S, a ρ * Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ))‖ ^ 2
      = (∑ ρ ∈ S, ∑ ρ' ∈ S, pairTerm ρ ρ' v).re := by
    intro v
    set Z : ℂ := ∑ ρ ∈ S, a ρ * Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ))
    have hnormsq : ((1 - |v|) * ‖Z‖ ^ 2) = (((1 - |v| : ℝ) : ℂ) * (Z * starRingEnd ℂ Z)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hnormsq]
    congr 1
    dsimp [Z]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    dsimp [pairTerm]
    rw [map_mul, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I * (((ρ' : ℂ).im * v : ℝ) : ℂ))
        = -(Complex.I * (((ρ' : ℂ).im * v : ℝ) : ℂ)) := by
      simp [Complex.conj_ofReal]
    rw [hconj]
    have hexp_mul : Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (((ρ' : ℂ).im * v : ℝ) : ℂ)))
        = Complex.exp (Complex.I * ((((ρ : ℂ).im - (ρ' : ℂ).im) * v : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    calc ((1 - |v| : ℝ) : ℂ) *
          (a ρ * Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (a ρ') * Complex.exp (-(Complex.I * (((ρ' : ℂ).im * v : ℝ) : ℂ)))))
        = a ρ * (starRingEnd ℂ) (a ρ') * (((1 - |v| : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (((ρ : ℂ).im * v : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * (((ρ' : ℂ).im * v : ℝ) : ℂ))))) := by ring
      _ = a ρ * (starRingEnd ℂ) (a ρ') *
            (((1 - |v| : ℝ) : ℂ) * Complex.exp (Complex.I * ((((ρ : ℂ).im - (ρ' : ℂ).im) * v : ℝ) : ℂ))) := by
          rw [hexp_mul]
  simp_rw [hexpand]
  have hint_pair : ∀ ρ ∈ S, ∀ ρ' ∈ S, IntervalIntegrable (pairTerm ρ ρ') volume (-1) 1 := by
    intro ρ _ ρ' _
    dsimp [pairTerm]
    exact Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hint_inner : ∀ ρ ∈ S, IntervalIntegrable (fun v => ∑ ρ' ∈ S, pairTerm ρ ρ' v) volume (-1) 1 :=
    fun ρ _ => Continuous.intervalIntegrable (continuous_finsetSum S fun ρ' _ => by dsimp [pairTerm]; fun_prop) (-1) 1
  have hint_outer : IntervalIntegrable (fun v => ∑ ρ ∈ S, ∑ ρ' ∈ S, pairTerm ρ ρ' v) volume (-1) 1 :=
    Continuous.intervalIntegrable (continuous_finsetSum S fun ρ _ =>
      continuous_finsetSum S fun ρ' _ => by dsimp [pairTerm]; fun_prop) (-1) 1
  -- Pull Re and finite sums out of intervalIntegral
  have hre_comm : (∫ v in (-1 : ℝ)..1, (∑ ρ ∈ S, ∑ ρ' ∈ S, pairTerm ρ ρ' v).re)
      = (∫ v in (-1 : ℝ)..1, ∑ ρ ∈ S, ∑ ρ' ∈ S, pairTerm ρ ρ' v).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_outer)
  rw [hre_comm, intervalIntegral.integral_finsetSum hint_inner]
  simp_rw [Complex.re_sum]
  have hinner_eq : ∀ ρ ∈ S,
      (∫ v in (-1 : ℝ)..1, ∑ ρ' ∈ S, pairTerm ρ ρ' v).re
      = ∑ ρ' ∈ S, (∫ v in (-1 : ℝ)..1, pairTerm ρ ρ' v).re := by
    intro ρ hρ
    rw [intervalIntegral.integral_finsetSum (fun ρ' hρ' => hint_pair ρ hρ ρ' hρ'), Complex.re_sum]
  rw [Finset.sum_congr rfl hinner_eq]
  -- Bound each (ρ, ρ') pair via Fejér Fourier transform and AM-GM
  have hpair_le : ∀ ρ ∈ S, ∀ ρ' ∈ S,
      (∫ v in (-1 : ℝ)..1, pairTerm ρ ρ' v).re
      ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
        ((‖zeroCoeff (1 + δ) ρ‖ ^ 2 + ‖zeroCoeff (1 + δ) ρ'‖ ^ 2) / 2) *
        (8 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)) := by
    intro ρ _ ρ' _
    dsimp [pairTerm]
    rw [intervalIntegral.integral_const_mul]
    set I_fejer : ℂ := ∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((((ρ : ℂ).im - (ρ' : ℂ).im) * v : ℝ) : ℂ))
    obtain ⟨him, hre0, hre_le⟩ := fejer_integral_re_im ((ρ : ℂ).im - (ρ' : ℂ).im)
    have him' : I_fejer.im = 0 := him
    have hre0' : 0 ≤ I_fejer.re := hre0
    have hI_real : I_fejer = ((I_fejer.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him'])
    have ha_norm : ∀ σ : {ρ : ℂ // riemannXi ρ = 0},
        ‖a σ‖ = (analyticOrderNatAt riemannXi (σ : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) σ‖ := by
      intro σ
      dsimp [a]
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hre_bound : (a ρ * starRingEnd ℂ (a ρ') * I_fejer).re ≤ ‖a ρ‖ * ‖a ρ'‖ * I_fejer.re := by
      have hInorm : ‖I_fejer‖ = I_fejer.re := by
        conv_lhs => rw [hI_real]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre0']
      calc (a ρ * starRingEnd ℂ (a ρ') * I_fejer).re
          ≤ ‖a ρ * starRingEnd ℂ (a ρ') * I_fejer‖ := Complex.re_le_norm _
        _ = ‖a ρ‖ * ‖a ρ'‖ * ‖I_fejer‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
        _ = ‖a ρ‖ * ‖a ρ'‖ * I_fejer.re := by rw [hInorm]
    rw [ha_norm ρ, ha_norm ρ'] at hre_bound
    have hamgm : ‖zeroCoeff (1 + δ) ρ‖ * ‖zeroCoeff (1 + δ) ρ'‖
        ≤ (‖zeroCoeff (1 + δ) ρ‖ ^ 2 + ‖zeroCoeff (1 + δ) ρ'‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖zeroCoeff (1 + δ) ρ‖ - ‖zeroCoeff (1 + δ) ρ'‖)]
    calc (a ρ * starRingEnd ℂ (a ρ') * I_fejer).re
        ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) ρ‖ *
            ((analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) ρ'‖) * I_fejer.re := hre_bound
      _ = (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            (‖zeroCoeff (1 + δ) ρ‖ * ‖zeroCoeff (1 + δ) ρ'‖) * I_fejer.re := by ring
      _ ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            ((‖zeroCoeff (1 + δ) ρ‖ ^ 2 + ‖zeroCoeff (1 + δ) ρ'‖ ^ 2) / 2) *
            (8 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)) := by
          gcongr
  -- Sum over ρ, ρ' and exploit symmetry
  have hdouble :
      (∑ ρ ∈ S, ∑ ρ' ∈ S, (∫ v in (-1 : ℝ)..1, pairTerm ρ ρ' v).re)
      ≤ ∑ ρ ∈ S, ∑ ρ' ∈ S,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
          ((‖zeroCoeff (1 + δ) ρ‖ ^ 2 + ‖zeroCoeff (1 + δ) ρ'‖ ^ 2) / 2) *
          (8 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)) :=
    Finset.sum_le_sum fun ρ hρ => Finset.sum_le_sum fun ρ' hρ' => hpair_le ρ hρ ρ' hρ'
  have hsymm :
      (∑ ρ ∈ S, ∑ ρ' ∈ S,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
          ((‖zeroCoeff (1 + δ) ρ‖ ^ 2 + ‖zeroCoeff (1 + δ) ρ'‖ ^ 2) / 2) *
          (8 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)))
      = 4 * ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) ρ‖ ^ 2 *
          (∑ ρ' ∈ S, (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            (2 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2))) := by
    have hsplit_sum :
        (∑ ρ ∈ S, ∑ ρ' ∈ S,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
          ((‖zeroCoeff (1 + δ) ρ‖ ^ 2 + ‖zeroCoeff (1 + δ) ρ'‖ ^ 2) / 2) *
          (8 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)))
        = (∑ ρ ∈ S, ∑ ρ' ∈ S,
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * (4 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)))
          + (∑ ρ ∈ S, ∑ ρ' ∈ S,
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ'‖ ^ 2 * (4 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
      ring
    rw [hsplit_sum]
    have hswap :
        (∑ ρ ∈ S, ∑ ρ' ∈ S,
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ'‖ ^ 2 * (4 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)))
        = ∑ ρ ∈ S, ∑ ρ' ∈ S,
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * (4 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun ρ' _ => ?_
      have hsq : ((ρ' : ℂ).im - (ρ : ℂ).im) ^ 2 = ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2 := by ring
      rw [hsq]; ring
    rw [hswap, ← two_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    ring
  rw [hsymm] at hdouble
  calc (∑ ρ ∈ S, ∑ ρ' ∈ S, (∫ v in (-1 : ℝ)..1, pairTerm ρ ρ' v).re)
      ≤ 4 * ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) ρ‖ ^ 2 *
          (∑ ρ' ∈ S, (analyticOrderNatAt riemannXi (ρ' : ℂ) : ℝ) *
            (2 / (4 + ((ρ : ℂ).im - (ρ' : ℂ).im) ^ 2))) := hdouble
    _ ≤ 4 * ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) ρ‖ ^ 2 *
          (C₁ * Real.log (|(ρ : ℂ).im| + 4)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hdens (ρ : ℂ).im S) (by positivity)
    _ = 4 * C₁ * ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          ‖zeroCoeff (1 + δ) ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 4) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        ring

/-- **Selberg's L² mean-square bound under RH**:
For all `0 < δ ≤ 1/4` and all `U : ℝ`,
`∫_{U-1}^{U+1} (1 - |u - U|) ‖zeroOsc δ u‖² du ≤ C δ³ (log (1/δ))²`. -/
theorem selberg_mean_square_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ U : ℝ), 0 < δ → δ ≤ 1 / 4 →
      IntervalIntegrable (fun u : ℝ => (1 - |u - U|) * ‖zeroOsc δ u‖ ^ 2) volume (U - 1) (U + 1) ∧
      ∫ u in (U - 1)..(U + 1), (1 - |u - U|) * ‖zeroOsc δ u‖ ^ 2
        ≤ C * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hdens, hsum_sq⟩ := sum_weighted_zeroCoeff_sq_le hRH
  refine ⟨8 * C₁ * (320000 * C₁), by positivity, fun δ U hδ0 hδ1 => ?_⟩
  -- Norm summability of zeroOsc coefficients
  let M : {ρ : ℂ // riemannXi ρ = 0} → ℝ := fun ρ =>
    (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) ρ‖
  have hM_summ : Summable M := by
    refine ((summable_zero_inv_norm_sq hRH).mul_left 30).of_nonneg_of_le (fun ρ => by positivity) ?_
    intro ρ
    have hre := riemannXi_zero_re_of_RH hRH ρ.2
    have h1 := norm_zeroCoeff_le_inv_norm_sq hδ0 hδ1 hre
    dsimp [M]
    calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖zeroCoeff (1 + δ) ρ‖
        ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (30 / ‖(ρ : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = 30 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
  have hterm_norm : ∀ (ρ : {ρ : ℂ // riemannXi ρ = 0}) (u : ℝ),
      ‖(analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
        Complex.exp (Complex.I * (((ρ : ℂ).im * u : ℝ) : ℂ))‖ = M ρ := by
    intro ρ u
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp_I_mul_ofReal, mul_one]
  -- Continuity and IntervalIntegrable of the integrand
  have hcont_Z : Continuous (zeroOsc δ) := by
    refine continuous_tsum (fun ρ => by fun_prop) hM_summ fun ρ u => ?_
    exact (hterm_norm ρ u).le
  have hint_Z : IntervalIntegrable (fun u : ℝ => (1 - |u - U|) * ‖zeroOsc δ u‖ ^ 2) volume (U - 1) (U + 1) :=
    ((continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).mul
      ((continuous_norm.comp hcont_Z).pow 2)).intervalIntegrable _ _
  refine ⟨hint_Z, ?_⟩
  -- Pass from finite partial sums S to full zeroOsc δ
  set B : ℝ := 4 * C₁ * ((320000 * C₁) * δ ^ 3 * (Real.log (1 / δ)) ^ 2)
  have htarget : ∫ u in (U - 1)..(U + 1), (1 - |u - U|) * ‖zeroOsc δ u‖ ^ 2 ≤ 2 * B := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε₀ : ℝ := Real.sqrt (η / 2)
    have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
    have hε₀_sq : 2 * ε₀ ^ 2 = η := by
      dsimp [ε₀]; rw [Real.sq_sqrt (by positivity)]; ring
    -- Pick finite S with tail norm sum < ε₀
    have hhas : Tendsto (fun S : Finset {ρ : ℂ // riemannXi ρ = 0} => ∑ ρ ∈ S, M ρ)
        atTop (nhds (∑' ρ, M ρ)) := hM_summ.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨S, hS⟩ := hhas ε₀ hε₀_pos
    have hdist := hS S le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hM_summ.sum_le_tsum S (fun ρ _ => by positivity)))] at hdist
    let ZS : ℝ → ℂ := fun u =>
      ∑ ρ ∈ S, (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
        Complex.exp (Complex.I * (((ρ : ℂ).im * u : ℝ) : ℂ))
    have hdiff : ∀ u : ℝ, ‖zeroOsc δ u - ZS u‖ ≤ ε₀ := by
      intro u
      have hsumm_u : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
          (analyticOrderNatAt riemannXi ρ : ℂ) * zeroCoeff (1 + δ) ρ *
            Complex.exp (Complex.I * (((ρ : ℂ).im * u : ℝ) : ℂ))) :=
        (hM_summ.congr fun ρ => (hterm_norm ρ u).symm).of_norm
      have h1 := hsumm_u.sum_add_tsum_compl (s := S)
      have hsub_eq : zeroOsc δ u - ZS u =
          ∑' x : ↑((S : Set {ρ : ℂ // riemannXi ρ = 0})ᶜ),
            (analyticOrderNatAt riemannXi (x.1 : ℂ) : ℂ) * zeroCoeff (1 + δ) x.1 *
              Complex.exp (Complex.I * (((x.1 : ℂ).im * u : ℝ) : ℂ)) := by
        unfold zeroOsc
        dsimp [ZS]
        exact (eq_sub_of_add_eq' h1).symm
      have htail_norm : Summable (fun x : ↑((S : Set {ρ : ℂ // riemannXi ρ = 0})ᶜ) =>
          ‖(analyticOrderNatAt riemannXi (x.1 : ℂ) : ℂ) * zeroCoeff (1 + δ) x.1 *
            Complex.exp (Complex.I * (((x.1 : ℂ).im * u : ℝ) : ℂ))‖) :=
        (hM_summ.subtype _).congr fun x => (hterm_norm x.1 u).symm
      have htail_M : (∑' x : ↑((S : Set {ρ : ℂ // riemannXi ρ = 0})ᶜ), M x.1)
          = (∑' ρ, M ρ) - ∑ ρ ∈ S, M ρ :=
        eq_sub_of_add_eq' (hM_summ.sum_add_tsum_compl (s := S))
      rw [hsub_eq]
      calc ‖∑' x : ↑((S : Set {ρ : ℂ // riemannXi ρ = 0})ᶜ), _‖
          ≤ ∑' x : ↑((S : Set {ρ : ℂ // riemannXi ρ = 0})ᶜ),
              ‖(analyticOrderNatAt riemannXi (x.1 : ℂ) : ℂ) * zeroCoeff (1 + δ) x.1 *
                Complex.exp (Complex.I * (((x.1 : ℂ).im * u : ℝ) : ℂ))‖ :=
            norm_tsum_le_tsum_norm htail_norm
        _ = ∑' x : ↑((S : Set {ρ : ℂ // riemannXi ρ = 0})ᶜ), M x.1 :=
            tsum_congr fun x => hterm_norm x.1 u
        _ = (∑' ρ, M ρ) - ∑ ρ ∈ S, M ρ := htail_M
        _ ≤ ε₀ := hdist.le
    have hpt : ∀ u ∈ Set.Icc (U - 1) (U + 1),
        (1 - |u - U|) * ‖zeroOsc δ u‖ ^ 2
        ≤ 2 * ((1 - |u - U|) * ‖ZS u‖ ^ 2) + (2 * ε₀ ^ 2) * (1 - |u - U|) := by
      intro u hu
      have hw0 : 0 ≤ 1 - |u - U| := by
        have : |u - U| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        linarith
      have htri : ‖zeroOsc δ u‖ ≤ ‖ZS u‖ + ε₀ := by
        calc ‖zeroOsc δ u‖ = ‖ZS u + (zeroOsc δ u - ZS u)‖ := by ring_nf
          _ ≤ ‖ZS u‖ + ‖zeroOsc δ u - ZS u‖ := norm_add_le _ _
          _ ≤ ‖ZS u‖ + ε₀ := by linarith [hdiff u]
      have hsq : ‖zeroOsc δ u‖ ^ 2 ≤ 2 * ‖ZS u‖ ^ 2 + 2 * ε₀ ^ 2 := by
        have h1 : ‖zeroOsc δ u‖ ^ 2 ≤ (‖ZS u‖ + ε₀) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖ZS u‖ - ε₀)]
      nlinarith
    have hint_ZS : IntervalIntegrable (fun u : ℝ => (1 - |u - U|) * ‖ZS u‖ ^ 2) volume (U - 1) (U + 1) := by
      dsimp [ZS]
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_w : IntervalIntegrable (fun u : ℝ => 1 - |u - U|) volume (U - 1) (U + 1) :=
      (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hint_w_val : ∫ u in (U - 1)..(U + 1), (1 - |u - U|) = 1 := by
      have h := intervalIntegral.integral_comp_add_right (f := fun u : ℝ => 1 - |u - U|) (a := -1) (b := 1) U
      have he1 : (-1 : ℝ) + U = U - 1 := by ring
      have he2 : (1 : ℝ) + U = U + 1 := by ring
      rw [he1, he2] at h
      rw [← h]
      simpa [add_sub_cancel_right] using fejer_integral_const
    have hmono := intervalIntegral.integral_mono_on (by linarith : U - 1 ≤ U + 1)
      hint_Z ((hint_ZS.const_mul 2).add (hint_w.const_mul (2 * ε₀ ^ 2))) hpt
    rw [intervalIntegral.integral_add (hint_ZS.const_mul 2) (hint_w.const_mul (2 * ε₀ ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint_w_val, mul_one, hε₀_sq] at hmono
    have hZS_le : ∫ u in (U - 1)..(U + 1), (1 - |u - U|) * ‖ZS u‖ ^ 2 ≤ B :=
      (finite_zeroOsc_mean_square hdens δ U S).trans
        (mul_le_mul_of_nonneg_left (hsum_sq δ hδ0 hδ1 S) (by positivity))
    linarith
  have hBeq : 2 * B = (8 * C₁ * (320000 * C₁)) * δ ^ 3 * (Real.log (1 / δ)) ^ 2 := by
    dsimp [B]; ring
  linarith

end GRHDownstream
