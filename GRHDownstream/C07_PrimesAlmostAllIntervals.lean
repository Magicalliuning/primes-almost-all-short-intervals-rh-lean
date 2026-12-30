module

public import GRHDownstream.SelbergMeanSquare

/-!
# Primes in almost all intervals of length `x^ε` under RH (OMA C07 / Selberg 1943)

Target verbatim theorem (`lefttosolve2/open-math-agents`,
`statements/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.lean`):
```lean
namespace OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117

theorem main :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0)
```
Here we prove `main_of_RH (hRH : RiemannHypothesis)` in pure Mathlib + `SchoenfeldRH`.
-/

public section


open Complex MeasureTheory Set Filter ArithmeticFunction
open SchoenfeldRH SchoenfeldRH.Explicit

namespace GRHDownstream

open scoped Classical

/-! ### Part 1: Dyadic block sets -/

/-- Integers `x ∈ [X, 2 X]` (with `1 ≤ x`). -/
private noncomputable def dyadicBlock (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun x => X ≤ (x : ℝ))

/-- Integers `x ∈ [X, 2 X]` whose interval `(x, x + x^ε]` contains no prime. -/
private noncomputable def badBlock (ε X : ℝ) : Finset ℕ :=
  (dyadicBlock X).filter (fun x =>
    ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε))

/-- Integers `x ∈ [X, 2 X]` whose interval `(x, x + x^ε]` contains a proper prime power `p^k` (`k ≥ 2`). -/
private noncomputable def properPPBlock (ε X : ℝ) : Finset ℕ :=
  (dyadicBlock X).filter (fun x =>
    ∃ n : ℕ, IsPrimePow n ∧ ¬ n.Prime ∧ (n : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε))

/-- Integers `x ∈ [X, 2 X]` whose interval `(x, x + x^ε]` contains no prime power at all. -/
private noncomputable def zeroPPBlock (ε X : ℝ) : Finset ℕ :=
  (dyadicBlock X).filter (fun x =>
    ¬ ∃ n : ℕ, IsPrimePow n ∧ (n : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε))

private lemma mem_dyadicBlock {X : ℝ} (hX : 1 ≤ X) {x : ℕ} :
    x ∈ dyadicBlock X ↔ X ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * X := by
  simp only [dyadicBlock, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hle⟩, hge⟩
    exact ⟨hge, (Nat.le_floor_iff (by linarith)).mp hle⟩
  · rintro ⟨hge, hle⟩
    refine ⟨⟨?_, (Nat.le_floor_iff (by linarith)).mpr hle⟩, hge⟩
    exact_mod_cast (hX.trans hge)

private lemma badBlock_subset_union (ε X : ℝ) :
    badBlock ε X ⊆ properPPBlock ε X ∪ zeroPPBlock ε X := by
  intro x hx
  simp only [badBlock, properPPBlock, zeroPPBlock, Finset.mem_union, Finset.mem_filter] at hx ⊢
  rcases hx with ⟨hblk, hno_prime⟩
  by_cases hpp : ∃ n : ℕ, IsPrimePow n ∧ (n : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)
  · left
    obtain ⟨n, hn_pp, hn_mem⟩ := hpp
    refine ⟨hblk, n, hn_pp, ?_, hn_mem⟩
    intro hn_prime
    exact hno_prime ⟨n, hn_prime, hn_mem⟩
  · right
    exact ⟨hblk, hpp⟩

/-! ### Part 2: Counting proper prime-power hits in `[X, 2 X]` -/

private lemma properPPBlock_card_le {ε X : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hX : 1 ≤ X) :
    ((properPPBlock ε X).card : ℝ)
      ≤ 24 * X ^ (3 / 4 : ℝ) * (Real.log (4 * X) + 2) := by
  set P : ℕ := Nat.sqrt ⌊4 * X⌋₊
  set K : ℕ := Nat.log 2 ⌊4 * X⌋₊
  set L : ℕ := ⌈(2 * X) ^ (1 / 4 : ℝ)⌉₊
  set box := (Finset.range (P + 1)) ×ˢ ((Finset.range (K + 1)) ×ˢ (Finset.range (L + 1)))
  have hsub : properPPBlock ε X ⊆ box.image (fun t : ℕ × ℕ × ℕ => t.1 ^ t.2.1 - t.2.2) := by
    intro x hx
    simp only [properPPBlock, Finset.mem_filter] at hx
    rcases hx with ⟨hblk, n, hn_pp, hn_notprime, hn_gt, hn_le⟩
    obtain ⟨hX_le_x, hx_le_2X⟩ := (mem_dyadicBlock hX).mp hblk
    obtain ⟨p, k, hp', hk_pos, hpk⟩ := hn_pp
    have hp : p.Prime := Nat.prime_iff.mpr hp'
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hpk
      exact hn_notprime (hpk ▸ hp)
    have hx_rpow_le : (x : ℝ) ^ ε ≤ (2 * X) ^ (1 / 4 : ℝ) := by
      have h1 : (x : ℝ) ^ ε ≤ (2 * X) ^ ε :=
        Real.rpow_le_rpow (by linarith) hx_le_2X hε0.le
      have h2 : (2 * X) ^ ε ≤ (2 * X) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hε1
      exact h1.trans h2
    have h2X_rpow : (2 * X) ^ (1 / 4 : ℝ) ≤ 2 * X := by
      calc (2 * X) ^ (1 / 4 : ℝ) ≤ (2 * X) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 2 * X := Real.rpow_one _
    have hn_le_4X : n ≤ ⌊4 * X⌋₊ := by
      rw [Nat.le_floor_iff (by linarith)]
      linarith
    have hp_le : p ≤ P := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpk
        _ ≤ ⌊4 * X⌋₊ := hn_le_4X
    have hk_le : k ≤ K := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ = n := hpk
        _ ≤ ⌊4 * X⌋₊ := hn_le_4X
    have hx_lt_n : x < n := by exact_mod_cast hn_gt
    set d : ℕ := n - x
    have hd_le : d ≤ L := by
      have h1 : (d : ℝ) ≤ (2 * X) ^ (1 / 4 : ℝ) := by
        have : (d : ℝ) = (n : ℝ) - (x : ℝ) := Nat.cast_sub hx_lt_n.le
        linarith
      have h2 : (d : ℝ) ≤ (L : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    refine Finset.mem_image.mpr ⟨(p, k, d), ?_, ?_⟩
    · simp only [box, Finset.mem_product, Finset.mem_range]
      omega
    · dsimp [d]
      rw [hpk]
      omega
  have hcard : (properPPBlock ε X).card ≤ (P + 1) * ((K + 1) * (L + 1)) := by
    calc (properPPBlock ε X).card
        ≤ (box.image (fun t : ℕ × ℕ × ℕ => t.1 ^ t.2.1 - t.2.2)).card := Finset.card_le_card hsub
      _ ≤ box.card := Finset.card_image_le
      _ = (P + 1) * ((K + 1) * (L + 1)) := by
          simp [box, Finset.card_product, Finset.card_range]
  have hP_le : (P : ℝ) + 1 ≤ 3 * X ^ (1 / 2 : ℝ) := by
    have h1 : (P : ℝ) ^ 2 ≤ 4 * X := by
      have hnat : P * P ≤ ⌊4 * X⌋₊ := Nat.sqrt_le ⌊4 * X⌋₊
      have hnat' : (P : ℝ) * (P : ℝ) ≤ (⌊4 * X⌋₊ : ℝ) := by exact_mod_cast hnat
      have hfl : (⌊4 * X⌋₊ : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
      linarith [sq (P : ℝ)]
    have h2 : (P : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) := by
      have hsq : (2 * X ^ (1 / 2 : ℝ)) ^ 2 = 4 * X := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P), Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ X) (1 / 2 : ℝ)]
    have hX12 : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
    linarith
  have hK_le : (K : ℝ) + 1 ≤ 2 * (Real.log (4 * X) + 2) := by
    have h4X_pos : 1 ≤ ⌊4 * X⌋₊ := by
      rw [Nat.le_floor_iff (by linarith)]; push_cast; linarith
    have hpow : (2 : ℝ) ^ K ≤ 4 * X := by
      have hnat : 2 ^ K ≤ ⌊4 * X⌋₊ := Nat.pow_log_le_self 2 (by omega)
      have hnat' : (2 : ℝ) ^ K ≤ (⌊4 * X⌋₊ : ℝ) := by exact_mod_cast hnat
      exact hnat'.trans (Nat.floor_le (by linarith))
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hK_bound : (K : ℝ) ≤ 2 * Real.log (4 * X) := by nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    linarith
  have hL_le : (L : ℝ) + 1 ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have hlt : (L : ℝ) < (2 * X) ^ (1 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hmul : (2 * X) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have hX14 : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX (by norm_num)
    have h2X : (2 * X) ^ (1 / 4 : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right h2_14 (by positivity)
    linarith
  have hcard_r : ((properPPBlock ε X).card : ℝ) ≤ ((P : ℝ) + 1) * (((K : ℝ) + 1) * ((L : ℝ) + 1)) := by
    exact_mod_cast hcard
  have hX34 : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < X)]
    norm_num
  have hlog_nn : 0 ≤ Real.log (4 * X) + 2 := by
    have : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
    linarith
  calc ((properPPBlock ε X).card : ℝ)
      ≤ ((P : ℝ) + 1) * (((K : ℝ) + 1) * ((L : ℝ) + 1)) := hcard_r
    _ ≤ (3 * X ^ (1 / 2 : ℝ)) * ((2 * (Real.log (4 * X) + 2)) * (4 * X ^ (1 / 4 : ℝ))) := by
        gcongr
    _ = 24 * (X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) * (Real.log (4 * X) + 2) := by ring
    _ = 24 * X ^ (3 / 4 : ℝ) * (Real.log (4 * X) + 2) := by rw [hX34]

/-! ### Part 3: Bounding zero-prime-power bad integers via Selberg's L² estimate -/

set_option maxHeartbeats 400000 in
private lemma zeroPPBlock_card_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε X : ℝ}, 0 < ε → ε ≤ 1 / 4 → 1024 ≤ X → 4 ≤ X ^ ε →
      ((zeroPPBlock ε X).card : ℝ)
        ≤ (384 * C) * X ^ (1 - ε) * (Real.log (8 * X ^ (1 - ε))) ^ 2 := by
  obtain ⟨C, hC, hMS⟩ := selberg_mean_square_bound hRH
  refine ⟨C, hC, fun {ε X} hε0 hε1 hX1024 hXε4 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  set δ : ℝ := (1 / 8) * X ^ (ε - 1)
  have hδ0 : 0 < δ := by positivity
  have hX_ep_le : X ^ (ε - 1) ≤ 1 := by
    calc X ^ (ε - 1) ≤ X ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = 1 := Real.rpow_zero X
  have hδ8 : δ ≤ 1 / 8 := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 / 4 := by linarith
  set U : ℝ := Real.log X + 1 / 2
  obtain ⟨hint_U, hMS_U⟩ := hMS δ U hδ0 hδ1
  let f : ℝ → ℝ := fun u => (1 - |u - U|) * ‖zeroOsc δ u‖ ^ 2
  have hf_int_U : IntegrableOn f (Set.Ioc (U - 1) (U + 1)) volume := hint_U.1
  let J : ℕ → Set ℝ := fun x => Set.Ioc (Real.log (x : ℝ)) (Real.log ((x : ℝ) + 1 / 2))
  -- Every J x lies inside Ioc (U - 1) (U + 1)
  have hJ_sub : ∀ x ∈ zeroPPBlock ε X, J x ⊆ Set.Ioc (U - 1) (U + 1) := by
    intro x hx u hu
    obtain ⟨hX_le_x, hx_le_2X⟩ := (mem_dyadicBlock hX1).mp (Finset.mem_filter.mp hx).1
    have hlog_ge : Real.log X ≤ Real.log (x : ℝ) := Real.log_le_log hXpos hX_le_x
    have h52_lt_e : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlog_52 : Real.log (5 / 2) ≤ 1 := by
      calc Real.log (5 / 2) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h52_lt_e.le
        _ = 1 := Real.log_exp 1
    have hlog_le : Real.log ((x : ℝ) + 1 / 2) ≤ Real.log X + 1 := by
      have h1 : (x : ℝ) + 1 / 2 ≤ X * (5 / 2) := by linarith
      calc Real.log ((x : ℝ) + 1 / 2)
          ≤ Real.log (X * (5 / 2)) := Real.log_le_log (by linarith) h1
        _ = Real.log X + Real.log (5 / 2) := Real.log_mul hXpos.ne' (by norm_num)
        _ ≤ Real.log X + 1 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [U]; linarith [hu.1, hlog_ge]
    · dsimp [U]; linarith [hu.2, hlog_le]
  -- Pairwise disjointness of J x over x ∈ zeroPPBlock ε X
  have hJ_disj : Set.PairwiseDisjoint (zeroPPBlock ε X : Set ℕ) J := by
    intro x hx y hy hxy
    have hxpos : (0 : ℝ) < x := by
      have := ((mem_dyadicBlock hX1).mp (Finset.mem_filter.mp hx).1).1; linarith
    have hypos : (0 : ℝ) < y := by
      have := ((mem_dyadicBlock hX1).mp (Finset.mem_filter.mp hy).1).1; linarith
    rw [Function.onFun, Set.disjoint_left]
    intro u hux huy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hstep : (x : ℝ) + 1 / 2 < (y : ℝ) := by
        have : x + 1 ≤ y := hlt
        have : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast this
        linarith
      have hlog_lt : Real.log ((x : ℝ) + 1 / 2) < Real.log (y : ℝ) :=
        Real.log_lt_log (by linarith) hstep
      linarith [hux.2, huy.1]
    · have hstep : (y : ℝ) + 1 / 2 < (x : ℝ) := by
        have : y + 1 ≤ x := hgt
        have : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast this
        linarith
      have hlog_lt : Real.log ((y : ℝ) + 1 / 2) < Real.log (x : ℝ) :=
        Real.log_lt_log (by linarith) hstep
      linarith [huy.2, hux.1]
  -- Lower bound on ∫ u in J x, f u for each x ∈ zeroPPBlock ε X
  have hJ_lower : ∀ x ∈ zeroPPBlock ε X, δ ^ 4 / 48 ≤ ∫ u in J x, f u := by
    intro x hx
    have hx_mem := Finset.mem_filter.mp hx
    obtain ⟨hX_le_x, hx_le_2X⟩ := (mem_dyadicBlock hX1).mp hx_mem.1
    have hx_noPP := hx_mem.2
    have hx_pos : (0 : ℝ) < x := by linarith
    -- Pointwise lower bound on J x
    have hpt : ∀ u ∈ J x, (1 / 8) * δ ^ 4 * X ≤ f u := by
      intro u hu
      set t : ℝ := Real.exp u
      have ht_ge_x : (x : ℝ) ≤ t := by
        dsimp [t]
        calc (x : ℝ) = Real.exp (Real.log (x : ℝ)) := (Real.exp_log hx_pos).symm
          _ ≤ Real.exp u := Real.exp_le_exp.mpr hu.1.le
      have ht_le : t ≤ (x : ℝ) + 1 / 2 := by
        dsimp [t]
        calc Real.exp u ≤ Real.exp (Real.log ((x : ℝ) + 1 / 2)) := Real.exp_le_exp.mpr hu.2
          _ = (x : ℝ) + 1 / 2 := Real.exp_log (by linarith)
      have ht_ge_X : X ≤ t := hX_le_x.trans ht_ge_x
      have ht1 : 1 ≤ t := hX1.trans ht_ge_X
      -- Check 16 ≤ δ^2 * t^3
      have hbig : 16 ≤ δ ^ 2 * t ^ 3 := by
        have hδX : δ ^ 2 * X ^ 3 = (1 / 64) * X ^ (1 + 2 * ε) := by
          dsimp [δ]
          have h1 : (X ^ (ε - 1)) ^ 2 = X ^ (2 * (ε - 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; push_cast; ring_nf
          have h2 : X ^ (3 : ℕ) = X ^ (3 : ℝ) := (Real.rpow_natCast X 3).symm
          rw [mul_pow, h1, h2, mul_assoc, ← Real.rpow_add hXpos]
          congr 2; norm_num; ring
        have hX_ge : X ≤ X ^ (1 + 2 * ε) := by
          calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
            _ ≤ X ^ (1 + 2 * ε) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        have ht3 : X ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hXpos.le ht_ge_X 3
        calc (16 : ℝ) ≤ (1 / 64) * X := by linarith
          _ ≤ (1 / 64) * X ^ (1 + 2 * ε) := by gcongr
          _ = δ ^ 2 * X ^ 3 := hδX.symm
          _ ≤ δ ^ 2 * t ^ 3 := mul_le_mul_of_nonneg_left ht3 (sq_nonneg δ)
      -- Check no prime power in (t, (1 + δ)^2 * t)
      have hno : ∀ n : ℕ, t < (n : ℝ) → (n : ℝ) < (1 + δ) ^ 2 * t → ¬ IsPrimePow n := by
        intro n hnt hn_lt hn_pp
        have hδX_eq : δ * X = (1 / 8) * X ^ ε := by
          dsimp [δ]
          rw [mul_assoc]
          have : X ^ (ε - 1) * X = X ^ ε := by
            rw [← Real.rpow_add_one hXpos.ne', sub_add_cancel]
          rw [this]
        have h1δ2 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
        have hupper : (1 + δ) ^ 2 * t ≤ (x : ℝ) + (x : ℝ) ^ ε := by
          have h1 : (1 + δ) ^ 2 * t ≤ (1 + 3 * δ) * ((x : ℝ) + 1 / 2) := by
            exact mul_le_mul h1δ2 ht_le (by linarith) (by positivity)
          have h2 : 3 * δ * (x : ℝ) ≤ 6 * (δ * X) := by nlinarith
          have h3 : 1 / 2 + 3 / 2 * δ ≤ (1 / 4) * X ^ ε := by linarith
          have h4 : X ^ ε ≤ (x : ℝ) ^ ε := Real.rpow_le_rpow hXpos.le hX_le_x hε0.le
          nlinarith
        exact hx_noPP ⟨n, hn_pp, by linarith, by linarith⟩
      -- Apply zeroOsc_lower_of_no_primePow
      have hlow := zeroOsc_lower_of_no_primePow hRH hδ0 hδ1 ht1 hbig hno
      rw [Real.log_exp] at hlow
      have hlowX : (1 / 2) * δ ^ 2 * Real.sqrt X ≤ ‖zeroOsc δ u‖ := by
        have hsq : Real.sqrt X ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_ge_X
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hlow
      have hnorm_sq : (1 / 4) * δ ^ 4 * X ≤ ‖zeroOsc δ u‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlowX 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hXpos.le] at hsq
        linarith
      -- Fejér weight ≥ 1/2 on J x
      have hU_dist : |u - U| ≤ 1 / 2 := by
        have hlog_ge : Real.log X ≤ Real.log (x : ℝ) := Real.log_le_log hXpos hX_le_x
        have h52_lt_e : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hlog_52 : Real.log (5 / 2) ≤ 1 := by
          calc Real.log (5 / 2) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h52_lt_e.le
            _ = 1 := Real.log_exp 1
        have hlog_le : Real.log ((x : ℝ) + 1 / 2) ≤ Real.log X + 1 := by
          have h1 : (x : ℝ) + 1 / 2 ≤ X * (5 / 2) := by linarith
          calc Real.log ((x : ℝ) + 1 / 2)
              ≤ Real.log (X * (5 / 2)) := Real.log_le_log (by linarith) h1
            _ = Real.log X + Real.log (5 / 2) := Real.log_mul hXpos.ne' (by norm_num)
            _ ≤ Real.log X + 1 := by linarith
        rw [abs_le]
        dsimp [U]
        exact ⟨by linarith [hu.1, hlog_ge], by linarith [hu.2, hlog_le]⟩
      have hw12 : (1 / 2 : ℝ) ≤ 1 - |u - U| := by linarith
      dsimp [f]
      nlinarith
    -- Integrate the constant lower bound over J x
    have hf_int_Jx : IntegrableOn f (J x) volume := hf_int_U.mono_set (hJ_sub x hx)
    have hconst_int : IntegrableOn (fun _ : ℝ => (1 / 8) * δ ^ 4 * X) (J x) volume :=
      integrableOn_const (by
        dsimp [J]
        exact measure_Ioc_lt_top.ne)
    have hmono := setIntegral_mono_on hconst_int hf_int_Jx measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hlog_lt : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + 1 / 2) :=
      Real.log_le_log hx_pos (by linarith)
    have hvol : (volume (J x)).toReal = Real.log ((x : ℝ) + 1 / 2) - Real.log (x : ℝ) := by
      dsimp [J]
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlog_lt)]
    rw [MeasureTheory.measureReal_def, hvol] at hmono
    have hmeas_lb : 1 / (6 * X) ≤ Real.log ((x : ℝ) + 1 / 2) - Real.log (x : ℝ) := by
      have hdiv : ((x : ℝ) + 1 / 2) / (x : ℝ) > 0 := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos hdiv
      rw [Real.log_div (by linarith) hx_pos.ne', inv_div] at h1
      have h2 : 1 - (x : ℝ) / ((x : ℝ) + 1 / 2) = 1 / (2 * (x : ℝ) + 1) := by
        field_simp [show (x : ℝ) + 1 / 2 ≠ 0 by linarith, show 2 * (x : ℝ) + 1 ≠ 0 by linarith]
        ring
      have h3 : 1 / (6 * X) ≤ 1 / (2 * (x : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hprod : δ ^ 4 / 48 ≤ (Real.log ((x : ℝ) + 1 / 2) - Real.log (x : ℝ)) * ((1 / 8) * δ ^ 4 * X) := by
      calc δ ^ 4 / 48 = (1 / (6 * X)) * ((1 / 8) * δ ^ 4 * X) := by field_simp [hXpos.ne']; ring
        _ ≤ (Real.log ((x : ℝ) + 1 / 2) - Real.log (x : ℝ)) * ((1 / 8) * δ ^ 4 * X) :=
            mul_le_mul_of_nonneg_right hmeas_lb (by positivity)
    linarith
  -- Sum over zeroPPBlock ε X and compare with ∫_{U-1}^{U+1} f
  have hsum_le : ((zeroPPBlock ε X).card : ℝ) * (δ ^ 4 / 48)
      ≤ ∫ u in (U - 1)..(U + 1), f u := by
    have h1 : ((zeroPPBlock ε X).card : ℝ) * (δ ^ 4 / 48)
        ≤ ∑ x ∈ zeroPPBlock ε X, ∫ u in J x, f u := by
      calc ((zeroPPBlock ε X).card : ℝ) * (δ ^ 4 / 48)
          = ∑ _x ∈ zeroPPBlock ε X, (δ ^ 4 / 48) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ zeroPPBlock ε X, ∫ u in J x, f u := Finset.sum_le_sum hJ_lower
    have hbi : ∑ x ∈ zeroPPBlock ε X, ∫ u in J x, f u
        = ∫ u in ⋃ x ∈ zeroPPBlock ε X, J x, f u :=
      (integral_biUnion_finset (zeroPPBlock ε X) (fun _ _ => measurableSet_Ioc) hJ_disj
        (fun x hx => hf_int_U.mono_set (hJ_sub x hx))).symm
    have hunion_sub : (⋃ x ∈ zeroPPBlock ε X, J x) ⊆ Set.Ioc (U - 1) (U + 1) :=
      Set.iUnion₂_subset hJ_sub
    have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (U - 1) (U + 1))] f := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
      dsimp [f]
      have h1 : |u - U| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hset_le : ∫ u in ⋃ x ∈ zeroPPBlock ε X, J x, f u
        ≤ ∫ u in Set.Ioc (U - 1) (U + 1), f u :=
      setIntegral_mono_set hf_int_U hf_nn hunion_sub.eventuallyLE
    have hint_eq : ∫ u in Set.Ioc (U - 1) (U + 1), f u = ∫ u in (U - 1)..(U + 1), f u :=
      (intervalIntegral.integral_of_le (by linarith : U - 1 ≤ U + 1)).symm
    linarith
  -- Combine with Selberg's mean-square bound
  have hcomb : ((zeroPPBlock ε X).card : ℝ) * (δ ^ 4 / 48) ≤ C * δ ^ 3 * (Real.log (1 / δ)) ^ 2 :=
    hsum_le.trans hMS_U
  have hinv_δ : 1 / δ = 8 * X ^ (1 - ε) := by
    dsimp [δ]
    rw [show ε - 1 = -(1 - ε) by ring, Real.rpow_neg hXpos.le]
    field_simp
  have hcard_le : ((zeroPPBlock ε X).card : ℝ) ≤ 48 * C * (Real.log (1 / δ)) ^ 2 / δ := by
    have hδ4 : 0 < δ ^ 4 / 48 := by positivity
    rw [le_div_iff₀ hδ0]
    have hδ3 : 0 < δ ^ 3 := pow_pos hδ0 3
    have : ((zeroPPBlock ε X).card : ℝ) * δ * δ ^ 3 ≤ 48 * C * (Real.log (1 / δ)) ^ 2 * δ ^ 3 := by
      nlinarith
    exact le_of_mul_le_mul_right this hδ3
  calc ((zeroPPBlock ε X).card : ℝ)
      ≤ 48 * C * (Real.log (1 / δ)) ^ 2 / δ := hcard_le
    _ = 48 * C * (1 / δ) * (Real.log (1 / δ)) ^ 2 := by ring
    _ = 48 * C * (8 * X ^ (1 - ε)) * (Real.log (8 * X ^ (1 - ε))) ^ 2 := by rw [hinv_δ]
    _ = (384 * C) * X ^ (1 - ε) * (Real.log (8 * X ^ (1 - ε))) ^ 2 := by ring

/-! ### Part 4: Dyadic block ratio tends to 0 -/

private lemma dyadic_badBlock_tendsto_zero (hRH : RiemannHypothesis) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Filter.Tendsto (fun X : ℝ => ((badBlock ε X).card : ℝ) / X) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hzero⟩ := zeroPPBlock_card_le hRH
  -- Asymptotic upper bound function
  let g : ℝ → ℝ := fun X =>
    24 * ((Real.log 4 + Real.log X + 2) / X ^ (1 / 4 : ℝ))
    + (384 * C) * ((2 * (Real.log 8) ^ 2 + 2 * (Real.log X) ^ 2) / X ^ ε)
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℝ => Real.log X / X ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun X : ℝ => (1 : ℝ) / X ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
      refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
      rw [Real.rpow_neg hX.le, ← one_div]
    have h3 : Filter.Tendsto (fun X : ℝ => Real.log X / X ^ (ε / 2)) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < ε / 2)).tendsto_div_nhds_zero
    have h3sq : Filter.Tendsto (fun X : ℝ => (Real.log X) ^ 2 / X ^ ε) Filter.atTop (nhds 0) := by
      have hsq := h3.pow 2
      rw [zero_pow (by norm_num)] at hsq
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
      rw [div_pow, ← Real.rpow_natCast (X ^ (ε / 2)) 2, ← Real.rpow_mul hX.le]
      congr 2; push_cast; ring
    have h4 : Filter.Tendsto (fun X : ℝ => (1 : ℝ) / X ^ ε) Filter.atTop (nhds 0) := by
      refine (tendsto_rpow_neg_atTop hε0).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
      rw [Real.rpow_neg hX.le, ← one_div]
    have hpart1 : Filter.Tendsto (fun X : ℝ => (Real.log 4 + Real.log X + 2) / X ^ (1 / 4 : ℝ))
        Filter.atTop (nhds 0) := by
      have h := ((h2.const_mul (Real.log 4 + 2)).add h1)
      simp only [mul_zero, add_zero] at h
      refine h.congr fun X => ?_
      ring
    have hpart2 : Filter.Tendsto (fun X : ℝ => (2 * (Real.log 8) ^ 2 + 2 * (Real.log X) ^ 2) / X ^ ε)
        Filter.atTop (nhds 0) := by
      have h := ((h4.const_mul (2 * (Real.log 8) ^ 2)).add (h3sq.const_mul 2))
      simp only [mul_zero, add_zero] at h
      refine h.congr fun X => ?_
      ring
    have hall := (hpart1.const_mul 24).add (hpart2.const_mul (384 * C))
    simpa [g] using hall
  -- Squeeze between 0 and g X eventually
  refine squeeze_zero' ?_ ?_ hg_tendsto
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    positivity
  · have hXε_atTop : Filter.Tendsto (fun X : ℝ => X ^ ε) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hε0
    have hev_Xε : ∀ᶠ X : ℝ in Filter.atTop, 4 ≤ X ^ ε :=
      hXε_atTop.eventually (Filter.eventually_ge_atTop 4)
    filter_upwards [Filter.eventually_ge_atTop (1024 : ℝ), hev_Xε] with X hX1024 hXε4
    have hX1 : 1 ≤ X := by linarith
    have hXpos : 0 < X := by linarith
    have hcard_union : ((badBlock ε X).card : ℝ)
        ≤ ((properPPBlock ε X).card : ℝ) + ((zeroPPBlock ε X).card : ℝ) := by
      have h := (Finset.card_le_card (badBlock_subset_union ε X)).trans (Finset.card_union_le _ _)
      exact_mod_cast h
    have hpp := properPPBlock_card_le hε0 hε1 hX1
    have hzp := hzero hε0 hε1 hX1024 hXε4
    have hpp_div : 24 * X ^ (3 / 4 : ℝ) * (Real.log (4 * X) + 2) / X
        = 24 * ((Real.log 4 + Real.log X + 2) / X ^ (1 / 4 : ℝ)) := by
      have h14 : X ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
      have hXdiv : X ^ (3 / 4 : ℝ) / X = 1 / X ^ (1 / 4 : ℝ) := by
        rw [div_eq_div_iff hXpos.ne' h14, one_mul, ← Real.rpow_add hXpos]
        norm_num
      rw [Real.log_mul (by norm_num) hXpos.ne']
      calc 24 * X ^ (3 / 4 : ℝ) * (Real.log 4 + Real.log X + 2) / X
          = 24 * (X ^ (3 / 4 : ℝ) / X) * (Real.log 4 + Real.log X + 2) := by ring
        _ = 24 * (1 / X ^ (1 / 4 : ℝ)) * (Real.log 4 + Real.log X + 2) := by rw [hXdiv]
        _ = 24 * ((Real.log 4 + Real.log X + 2) / X ^ (1 / 4 : ℝ)) := by ring
    have hzp_div : (384 * C) * X ^ (1 - ε) * (Real.log (8 * X ^ (1 - ε))) ^ 2 / X
        ≤ (384 * C) * ((2 * (Real.log 8) ^ 2 + 2 * (Real.log X) ^ 2) / X ^ ε) := by
      have h2 : X ^ ε ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
      have hXdiv : X ^ (1 - ε) / X = 1 / X ^ ε := by
        rw [div_eq_div_iff hXpos.ne' h2, one_mul, ← Real.rpow_add hXpos,
            show 1 - ε + ε = (1 : ℝ) by ring, Real.rpow_one]
      have hlog_le : Real.log (8 * X ^ (1 - ε)) ≤ Real.log 8 + Real.log X := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hXpos _).ne', Real.log_rpow hXpos]
        have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
        nlinarith
      have hlog0 : 0 ≤ Real.log (8 * X ^ (1 - ε)) := by
        have h1 : 1 ≤ X ^ (1 - ε) := Real.one_le_rpow hX1 (by linarith)
        exact Real.log_nonneg (by linarith)
      have hlog_sq : (Real.log (8 * X ^ (1 - ε))) ^ 2 ≤ 2 * (Real.log 8) ^ 2 + 2 * (Real.log X) ^ 2 := by
        have h1 := pow_le_pow_left₀ hlog0 hlog_le 2
        nlinarith [sq_nonneg (Real.log 8 - Real.log X)]
      have hsimp : (384 * C) * X ^ (1 - ε) * (Real.log (8 * X ^ (1 - ε))) ^ 2 / X
          = (384 * C) * ((Real.log (8 * X ^ (1 - ε))) ^ 2 / X ^ ε) := by
        calc (384 * C) * X ^ (1 - ε) * (Real.log (8 * X ^ (1 - ε))) ^ 2 / X
            = (384 * C) * (X ^ (1 - ε) / X) * (Real.log (8 * X ^ (1 - ε))) ^ 2 := by ring
          _ = (384 * C) * (1 / X ^ ε) * (Real.log (8 * X ^ (1 - ε))) ^ 2 := by rw [hXdiv]
          _ = (384 * C) * ((Real.log (8 * X ^ (1 - ε))) ^ 2 / X ^ ε) := by ring
      rw [hsimp]
      gcongr
    dsimp [g]
    calc ((badBlock ε X).card : ℝ) / X
        ≤ (((properPPBlock ε X).card : ℝ) + ((zeroPPBlock ε X).card : ℝ)) / X :=
          div_le_div_of_nonneg_right hcard_union hXpos.le
      _ = ((properPPBlock ε X).card : ℝ) / X + ((zeroPPBlock ε X).card : ℝ) / X := add_div _ _ _
      _ ≤ 24 * X ^ (3 / 4 : ℝ) * (Real.log (4 * X) + 2) / X
          + (384 * C) * X ^ (1 - ε) * (Real.log (8 * X ^ (1 - ε))) ^ 2 / X := by gcongr
      _ ≤ 24 * ((Real.log 4 + Real.log X + 2) / X ^ (1 / 4 : ℝ))
          + (384 * C) * ((2 * (Real.log 8) ^ 2 + 2 * (Real.log X) ^ 2) / X ^ ε) := by
          rw [hpp_div]; linarith

/-! ### Part 5: Dyadic summation over `[1, X]` -/

private lemma main_of_RH_small (hRH : RiemannHypothesis) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Filter.Tendsto
      (fun X : ℝ =>
        (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
            ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Step 1: pick Y₀ ≥ 1 so that |badBlock ε Y| / Y ≤ η / 4 for all Y ≥ Y₀
  have hdyad := Metric.tendsto_atTop.mp (dyadic_badBlock_tendsto_zero hRH hε0 hε1) (η / 4) (by positivity)
  obtain ⟨Y₁, hY₁⟩ := hdyad
  set Y₀ : ℝ := max Y₁ 1
  have hY₀_1 : 1 ≤ Y₀ := le_max_right _ _
  have hY₀_bound : ∀ Y : ℝ, Y₀ ≤ Y → ((badBlock ε Y).card : ℝ) ≤ (η / 4) * Y := by
    intro Y hY
    have hY_pos : 0 < Y := by linarith
    have hd := hY₁ Y ((le_max_left Y₁ 1).trans hY)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact (div_le_iff₀ hY_pos).mp hd.le
  -- Step 2: pick K ≥ 1 so that (1/2)^K ≤ η / 4
  have hpow0 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hpow0 (η / 4) (by positivity)
  set K : ℕ := max K₁ 1
  have hK_pos : 1 ≤ K := le_max_right _ _
  have h2K_le : (1 / 2 : ℝ) ^ K ≤ η / 4 := by
    have hd := hK₁ K (le_max_left K₁ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  -- Step 3: for all X ≥ 2^K * Y₀, decompose [1, X] into [1, X/2^K] and K dyadic blocks
  refine ⟨max ((2 : ℝ) ^ K * Y₀) 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hXY : (2 : ℝ) ^ K * Y₀ ≤ X := (le_max_left _ _).trans hX
  set S : Set ℕ := {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
    ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)}
  set cover : Finset ℕ :=
    Finset.Icc 1 ⌊X / (2 : ℝ) ^ K⌋₊ ∪
      (Finset.range K).biUnion (fun j => badBlock ε (X / (2 : ℝ) ^ (j + 1)))
  have hS_sub : S ⊆ (cover : Set ℕ) := by
    intro x hx
    rcases hx with ⟨hx1, hxX, hxno⟩
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hsmall : (x : ℝ) < X / (2 : ℝ) ^ K
    · left
      rw [Finset.mem_Icc]
      exact ⟨hx1, (Nat.le_floor_iff (by positivity)).mpr hsmall.le⟩
    · right
      push Not at hsmall
      rw [Finset.mem_biUnion]
      -- Find minimal j ∈ range K with X / 2^(j+1) ≤ x
      set Js : Finset ℕ := (Finset.range K).filter (fun j => X / (2 : ℝ) ^ (j + 1) ≤ (x : ℝ))
      have hJs_ne : Js.Nonempty := by
        refine ⟨K - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        have heq : K - 1 + 1 = K := by omega
        rw [heq]
        exact hsmall
      set j₀ : ℕ := Js.min' hJs_ne
      have hj₀_mem : j₀ ∈ Js := Finset.min'_mem Js hJs_ne
      have hj₀_lt : j₀ < K := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_ge : X / (2 : ℝ) ^ (j₀ + 1) ≤ (x : ℝ) := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_le : (x : ℝ) ≤ 2 * (X / (2 : ℝ) ^ (j₀ + 1)) := by
        by_cases hj0 : j₀ = 0
        · rw [hj0]; norm_num; linarith
        · have hprev_not : j₀ - 1 ∉ Js := fun hmem => by
            have hle := Finset.min'_le Js (j₀ - 1) hmem
            omega
          simp only [Js, Finset.mem_filter, Finset.mem_range] at hprev_not
          have hlt_prev : (x : ℝ) < X / (2 : ℝ) ^ (j₀ - 1 + 1) := by
            by_contra hc
            push Not at hc
            exact hprev_not ⟨by omega, hc⟩
          have heq : j₀ - 1 + 1 = j₀ := by omega
          rw [heq] at hlt_prev
          have h2eq : 2 * (X / (2 : ℝ) ^ (j₀ + 1)) = X / (2 : ℝ) ^ j₀ := by
            rw [pow_succ]; field_simp
          linarith
      refine ⟨j₀, Finset.mem_range.mpr hj₀_lt, ?_⟩
      simp only [badBlock, Finset.mem_filter]
      have hYj_ge : Y₀ ≤ X / (2 : ℝ) ^ (j₀ + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hpow_le : (2 : ℝ) ^ (j₀ + 1) ≤ (2 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc Y₀ * (2 : ℝ) ^ (j₀ + 1) ≤ Y₀ * (2 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_left hpow_le (by linarith)
          _ = (2 : ℝ) ^ K * Y₀ := mul_comm _ _
          _ ≤ X := hXY
      exact ⟨(mem_dyadicBlock (hY₀_1.trans hYj_ge)).mpr ⟨hj₀_ge, hj₀_le⟩, hxno⟩
  have hncard_le : (S.ncard : ℝ) ≤ (cover.card : ℝ) := by
    have h := Set.ncard_le_ncard hS_sub cover.finite_toSet
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have hcover_card : (cover.card : ℝ)
      ≤ ((Finset.Icc 1 ⌊X / (2 : ℝ) ^ K⌋₊).card : ℝ)
        + ∑ j ∈ Finset.range K, ((badBlock ε (X / (2 : ℝ) ^ (j + 1))).card : ℝ) := by
    have h1 : cover.card ≤ (Finset.Icc 1 ⌊X / (2 : ℝ) ^ K⌋₊).card
        + ((Finset.range K).biUnion (fun j => badBlock ε (X / (2 : ℝ) ^ (j + 1)))).card :=
      Finset.card_union_le _ _
    have h2 : ((Finset.range K).biUnion (fun j => badBlock ε (X / (2 : ℝ) ^ (j + 1)))).card
        ≤ ∑ j ∈ Finset.range K, (badBlock ε (X / (2 : ℝ) ^ (j + 1))).card :=
      Finset.card_biUnion_le
    exact_mod_cast (h1.trans (Nat.add_le_add_left h2 _))
  have hhead_le : ((Finset.Icc 1 ⌊X / (2 : ℝ) ^ K⌋₊).card : ℝ) ≤ (η / 4) * X := by
    have hcard_icc : (Finset.Icc 1 ⌊X / (2 : ℝ) ^ K⌋₊).card = ⌊X / (2 : ℝ) ^ K⌋₊ := by
      simp
    rw [hcard_icc]
    have hfl : (⌊X / (2 : ℝ) ^ K⌋₊ : ℝ) ≤ X / (2 : ℝ) ^ K := Nat.floor_le (by positivity)
    have hdiv : X / (2 : ℝ) ^ K = (1 / 2 : ℝ) ^ K * X := by
      rw [one_div, inv_pow, div_eq_inv_mul]
    calc (⌊X / (2 : ℝ) ^ K⌋₊ : ℝ) ≤ (1 / 2 : ℝ) ^ K * X := by linarith
      _ ≤ (η / 4) * X := mul_le_mul_of_nonneg_right h2K_le hXpos.le
  have htail_le : ∑ j ∈ Finset.range K, ((badBlock ε (X / (2 : ℝ) ^ (j + 1))).card : ℝ)
      ≤ (η / 4) * X := by
    have hterm : ∀ j ∈ Finset.range K,
        ((badBlock ε (X / (2 : ℝ) ^ (j + 1))).card : ℝ)
          ≤ (η / 4) * X * (1 / 2 : ℝ) ^ (j + 1) := by
      intro j hj
      have hj_lt : j < K := Finset.mem_range.mp hj
      have hYj_ge : Y₀ ≤ X / (2 : ℝ) ^ (j + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ K :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc Y₀ * (2 : ℝ) ^ (j + 1) ≤ Y₀ * (2 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_left hpow_le (by linarith)
          _ = (2 : ℝ) ^ K * Y₀ := mul_comm _ _
          _ ≤ X := hXY
      have hb := hY₀_bound (X / (2 : ℝ) ^ (j + 1)) hYj_ge
      have heq : (η / 4) * (X / (2 : ℝ) ^ (j + 1)) = (η / 4) * X * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [one_div, inv_pow]; ring
      linarith
    have hgeom : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
      have hsum : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ K := by
        induction K with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [hsum]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
    calc ∑ j ∈ Finset.range K, ((badBlock ε (X / (2 : ℝ) ^ (j + 1))).card : ℝ)
        ≤ ∑ j ∈ Finset.range K, (η / 4) * X * (1 / 2 : ℝ) ^ (j + 1) := Finset.sum_le_sum hterm
      _ = (η / 4) * X * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) := by rw [← Finset.mul_sum]
      _ ≤ (η / 4) * X * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (η / 4) * X := mul_one _
  have htotal : (S.ncard : ℝ) / X ≤ η / 2 := by
    rw [div_le_iff₀ hXpos]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

end GRHDownstream

namespace OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117

/-- **OMA C07 under RH (Selberg 1943)**:
For every `ε > 0`, almost all integers `1 ≤ x ≤ X` have a prime in `(x, x + x^ε]`. -/
theorem main_of_RH (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0) := by
  intro ε hε
  set ε' : ℝ := min ε (1 / 4)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hsmall := GRHDownstream.main_of_RH_small hRH hε'0 hε'1
  refine squeeze_zero' ?_ ?_ hsmall
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have hXpos : 0 < X := by linarith
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    have hsub :
        {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
            ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)}
        ⊆ {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
            ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε')} := by
      rintro x ⟨hx1, hxX, hno⟩
      refine ⟨hx1, hxX, fun ⟨p, hp, hgt, hle⟩ => hno ⟨p, hp, hgt, ?_⟩⟩
      have hx1_r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
      have hrpow : (x : ℝ) ^ ε' ≤ (x : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le hx1_r hε'_le
      linarith
    have hfin : {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
        ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε')}.Finite := by
      refine (Finset.Icc 1 ⌊X⌋₊).finite_toSet.subset ?_
      rintro x ⟨hx1, hxX, _⟩
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hx1, (Nat.le_floor_iff hXpos.le).mpr hxX⟩)
    exact_mod_cast Set.ncard_le_ncard hsub hfin

end OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117
