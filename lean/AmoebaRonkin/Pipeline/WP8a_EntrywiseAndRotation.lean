/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.Basic

/-! # WP8a: Lemmas 7.2, 7.3, and 7.4 (Entrywise Logs, Common-Phase Rotation, Doob Concentration)

Self-contained probabilistic core of Section 7 for multiaffine complex polynomials
`P : (Fin M → ℂ) → ℂ` evaluated at independent bounded anti-concentrated random variables:
1. Lemma 7.2 (`lemma_7_2_entrywise_exp_moment` & `lemma_7_2_rotation_continuity`): uniform
   exponential moment of `|log ‖A_0 + B_1 ξ‖|` and uniform phase-rotation continuity.
2. Multiaffine induction (`multiaffine_ae_ne_zero_and_integrable_log`): every nonzero
   multiaffine polynomial is nonzero a.s. and has integrable `log ‖P(ξ)‖`.
3. Lemma 7.3 (`lemma_7_3_common_phase_rotation`): matched-variable integration + common-phase
   rotation + Jensen's formula + equicontinuity yields `𝔼 log ‖P(ξ)‖ ≥ N φ - o(N)`.
4. Lemma 7.4 (`lemma_7_4_doob_concentration`): Doob martingale resampling + conditional Jensen +
   sub-exponential MGF bound yields `ℙ(log ‖P(ξ)‖ < N(φ - δ)) ≤ exp(-c_δ N)`. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation

open Finset Filter MeasureTheory ProbabilityTheory BigOperators
open scoped Topology ENNReal

/-- A function `P : (Fin M → ℂ) → ℂ` is multiaffine if it is affine in each coordinate separately:
for every `j : Fin M` and `z : Fin M → ℂ`, `t ↦ P (Function.update z j t)` is affine. -/
def IsMultiaffine {M : ℕ} (P : (Fin M → ℂ) → ℂ) : Prop :=
  ∀ (j : Fin M) (z : Fin M → ℂ),
    ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t

/-- Uniform boundedness and anti-concentration for a single random variable `ξ : Ω → ℂ` (eq. (1)). -/
def IsAdmissibleEntry {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω)
    (B0 C0 α : ℝ) (ξ : Ω → ℂ) : Prop :=
  Measurable ξ ∧
  (∀ sample, ‖ξ sample‖ ≤ B0) ∧
  (∀ (z : ℂ) (t : ℝ), 0 < t → t ≤ 1 →
    Pmeas {sample | ‖ξ sample - z‖ ≤ t} ≤ ENNReal.ofReal (C0 * t ^ α))

/-! ### Private Helpers for Lemma 7.2 -/

private lemma exists_dyadic_shell {r t : ℝ} (hr : 0 < r) (hrt : r < t) :
    ∃ n : ℕ, t * ((2 : ℝ)⁻¹) ^ (n + 1) < r ∧ r ≤ t * ((2 : ℝ)⁻¹) ^ n := by
  have ht : 0 < t := lt_trans hr hrt
  have hlim : Tendsto (fun k : ℕ => t * ((2 : ℝ)⁻¹) ^ k) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using h1.const_mul t
  have hex : ∃ k : ℕ, t * ((2 : ℝ)⁻¹) ^ k < r :=
    (hlim.eventually (gt_mem_nhds hr)).exists
  classical
  let k0 := Nat.find hex
  have hk0_lt : t * ((2 : ℝ)⁻¹) ^ k0 < r := Nat.find_spec hex
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk0 : k0 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, pow_zero, mul_one] at hk0_lt
    linarith
  refine ⟨k0 - 1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hk0_pos]
    exact hk0_lt
  · have hmin := Nat.find_min hex (Nat.sub_lt hk0_pos Nat.one_pos)
    exact le_of_not_gt hmin

private lemma entrywise_small_ball_bound {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {B0 C0 α : ℝ} (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α)
    {ξ : Ω → ℂ} (hadm : IsAdmissibleEntry Pmeas B0 C0 α ξ)
    (A0 B1 : ℂ) (hB1 : 1 / (2 * B0) ≤ ‖B1‖)
    {t : ℝ} (ht : 0 < t) :
    Pmeas {sample | ‖A0 + B1 * ξ sample‖ ≤ t} ≤ ENNReal.ofReal (C0 * (2 * B0 * t) ^ α) := by
  by_cases h2t : 2 * B0 * t ≤ 1
  · have hB1_pos : 0 < ‖B1‖ := lt_of_lt_of_le (by positivity) hB1
    have hB1_ne : B1 ≠ 0 := norm_ne_zero_iff.mp hB1_pos.ne'
    have hsub : {sample | ‖A0 + B1 * ξ sample‖ ≤ t} ⊆
        {sample | ‖ξ sample - (-A0 / B1)‖ ≤ 2 * B0 * t} := by
      intro sample hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      have heq : B1 * (ξ sample - (-A0 / B1)) = A0 + B1 * ξ sample := by
        field_simp [hB1_ne]
        ring
      have hnorm : ‖B1‖ * ‖ξ sample - (-A0 / B1)‖ = ‖A0 + B1 * ξ sample‖ := by
        rw [← norm_mul, heq]
      have h1 : ‖ξ sample - (-A0 / B1)‖ ≤ t / ‖B1‖ := by
        rw [le_div_iff₀ hB1_pos]
        linarith
      have h2 : t / ‖B1‖ ≤ 2 * B0 * t := by
        rw [div_le_iff₀ hB1_pos]
        have hmul := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 2 * B0 * t by positivity)
        have hcalc : 2 * B0 * t * (1 / (2 * B0)) = t := by
          have hB0ne : B0 ≠ 0 := by linarith
          field_simp [hB0ne]
        linarith
      exact le_trans h1 h2
    exact le_trans (measure_mono hsub) (hadm.2.2 (-A0 / B1) (2 * B0 * t) (by positivity) h2t)
  · push Not at h2t
    have hpow : (1 : ℝ) ≤ (2 * B0 * t) ^ α :=
      Real.one_le_rpow h2t.le hα.le
    have hge1 : (1 : ℝ) ≤ C0 * (2 * B0 * t) ^ α := by nlinarith
    calc Pmeas {sample | ‖A0 + B1 * ξ sample‖ ≤ t}
        ≤ Pmeas Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (C0 * (2 * B0 * t) ^ α) := ENNReal.ofReal_le_ofReal hge1

private lemma entrywise_ae_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {B0 C0 α : ℝ} (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α)
    {ξ : Ω → ℂ} (hadm : IsAdmissibleEntry Pmeas B0 C0 α ξ)
    {A0 B1 : ℂ} (hmax : max ‖A0‖ ‖B1‖ = 1) :
    ∀ᵐ sample ∂Pmeas, A0 + B1 * ξ sample ≠ 0 := by
  by_cases hB1 : ‖B1‖ < 1 / (2 * B0)
  · refine Filter.Eventually.of_forall fun sample => ?_
    have hlb := (AmoebaRonkin.entrywise_log_clipping_and_continuity.1 A0 B1 (ξ sample) B0
      hB0 hmax (hadm.2.1 sample) hB1).1
    intro h0
    rw [h0, norm_zero] at hlb
    norm_num at hlb
  · push Not at hB1
    rw [ae_iff]
    simp only [not_not]
    have hle : ∀ n : ℕ, Pmeas {sample | A0 + B1 * ξ sample = 0} ≤
        ENNReal.ofReal (C0 * (2 * B0 * ((n : ℝ) + 1)⁻¹) ^ α) := by
      intro n
      have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hsub : {sample | A0 + B1 * ξ sample = 0} ⊆
          {sample | ‖A0 + B1 * ξ sample‖ ≤ ((n : ℝ) + 1)⁻¹} := by
        intro sample hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [hs, norm_zero]
        exact ht.le
      exact le_trans (measure_mono hsub)
        (entrywise_small_ball_bound Pmeas hB0 hC0 hα hadm A0 B1 hB1 ht)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C0 * (2 * B0 * ((n : ℝ) + 1)⁻¹) ^ α))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => 2 * B0 * ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
        simpa using h0.const_mul (2 * B0)
      have h2 : Tendsto (fun n : ℕ => (2 * B0 * ((n : ℝ) + 1)⁻¹) ^ α) atTop (nhds 0) := by
        have hc : Tendsto (fun x : ℝ => x ^ α) (nhds (0 : ℝ)) (nhds ((0 : ℝ) ^ α)) :=
          ((Real.continuous_rpow_const hα.le).continuousAt (x := (0 : ℝ))).tendsto
        rw [Real.zero_rpow hα.ne'] at hc
        exact hc.comp h1
      have h3 : Tendsto (fun n : ℕ => C0 * (2 * B0 * ((n : ℝ) + 1)⁻¹) ^ α) atTop (nhds 0) := by
        simpa using h2.const_mul C0
      have hof : Tendsto ENNReal.ofReal (nhds (0 : ℝ)) (nhds (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      rw [ENNReal.ofReal_zero] at hof
      exact hof.comp h3
    exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

private lemma entrywise_tail_rpow_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {B0 C0 α : ℝ} (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α)
    {ξ : Ω → ℂ} (hadm : IsAdmissibleEntry Pmeas B0 C0 α ξ)
    (A0 B1 : ℂ) (hB1 : 1 / (2 * B0) ≤ ‖B1‖)
    {t : ℝ} (ht : 0 < t) :
    let s0 : ℝ := min 1 (α / 2)
    let r : ℝ := (2 : ℝ) ^ (s0 - α)
    ∫⁻ sample, ({sample | 0 < ‖A0 + B1 * ξ sample‖ ∧ ‖A0 + B1 * ξ sample‖ < t}.indicator
        (fun sample => ENNReal.ofReal ((t / ‖A0 + B1 * ξ sample‖) ^ s0))) sample ∂Pmeas ≤
      ENNReal.ofReal ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r) * t ^ α) := by
  intro s0 r
  have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
  have hs0_le_half : s0 ≤ α / 2 := min_le_right _ _
  have hs0_lt_α : s0 < α := lt_of_le_of_lt hs0_le_half (half_lt_self hα)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  let Z : Ω → ℂ := fun sample => A0 + B1 * ξ sample
  have hZ_meas : Measurable Z := measurable_const.add (measurable_const.mul hadm.1)
  let S : ℕ → Set Ω := fun n =>
    {sample | t * ((2 : ℝ)⁻¹) ^ (n + 1) < ‖Z sample‖ ∧ ‖Z sample‖ ≤ t * ((2 : ℝ)⁻¹) ^ n}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n =>
    (measurableSet_lt measurable_const hZ_meas.norm).inter
      (measurableSet_le hZ_meas.norm measurable_const)
  let c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((2 : ℝ) ^ s0) ^ (n + 1))
  have hpt : ∀ sample,
      ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}.indicator
        (fun sample => ENNReal.ofReal ((t / ‖Z sample‖) ^ s0))) sample ≤
      ∑' n : ℕ, (S n).indicator (fun _ => c n) sample := by
    intro sample
    by_cases hmem : sample ∈ {sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}
    · rw [Set.indicator_of_mem hmem]
      rcases hmem with ⟨hpos, hlt⟩
      rcases exists_dyadic_shell hpos hlt with ⟨n, hn1, hn2⟩
      have hmemn : sample ∈ S n := ⟨hn1, hn2⟩
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [Set.indicator_of_mem hmemn]
      apply ENNReal.ofReal_le_ofReal
      have hdiv : t / ‖Z sample‖ ≤ (2 : ℝ) ^ (n + 1) := by
        rw [div_le_iff₀ hpos]
        have hmul := mul_le_mul_of_nonneg_right hn1.le (show (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) by positivity)
        have hinv : ((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
        calc t = t * (((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ (n + 1)) := by rw [hinv, mul_one]
          _ = t * ((2 : ℝ)⁻¹) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by ring
          _ ≤ ‖Z sample‖ * (2 : ℝ) ^ (n + 1) := hmul
          _ = (2 : ℝ) ^ (n + 1) * ‖Z sample‖ := mul_comm _ _
      calc (t / ‖Z sample‖) ^ s0
          ≤ ((2 : ℝ) ^ (n + 1)) ^ s0 := Real.rpow_le_rpow (by positivity) hdiv hs0_pos.le
        _ = ((2 : ℝ) ^ s0) ^ (n + 1) := by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ s0), ← Real.rpow_mul (by norm_num), mul_comm]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  have hstep1 :
      ∫⁻ sample, ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}.indicator
        (fun sample => ENNReal.ofReal ((t / ‖Z sample‖) ^ s0))) sample ∂Pmeas ≤
      ∑' n : ℕ, c n * Pmeas (S n) := by
    calc ∫⁻ sample, ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}.indicator
            (fun sample => ENNReal.ofReal ((t / ‖Z sample‖) ^ s0))) sample ∂Pmeas
        ≤ ∫⁻ sample, ∑' n : ℕ, (S n).indicator (fun _ => c n) sample ∂Pmeas :=
          lintegral_mono hpt
      _ = ∑' n : ℕ, ∫⁻ sample, (S n).indicator (fun _ => c n) sample ∂Pmeas :=
          lintegral_tsum (fun n => (measurable_const.indicator (hS_meas n)).aemeasurable)
      _ = ∑' n : ℕ, c n * Pmeas (S n) := by
          congr 1; ext n
          rw [lintegral_indicator (hS_meas n), setLIntegral_const]
  have hterm : ∀ n : ℕ, c n * Pmeas (S n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α * t ^ α * r ^ n) := by
    intro n
    have htn : 0 < t * ((2 : ℝ)⁻¹) ^ n := by positivity
    have hP : Pmeas (S n) ≤ ENNReal.ofReal (C0 * (2 * B0 * (t * ((2 : ℝ)⁻¹) ^ n)) ^ α) :=
      le_trans (measure_mono (fun _ h => h.2))
        (entrywise_small_ball_bound Pmeas hB0 hC0 hα hadm A0 B1 hB1 htn)
    calc c n * Pmeas (S n)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ s0) ^ (n + 1)) *
            ENNReal.ofReal (C0 * (2 * B0 * (t * ((2 : ℝ)⁻¹) ^ n)) ^ α) := by gcongr
      _ = ENNReal.ofReal ((((2 : ℝ) ^ s0) ^ (n + 1)) *
            (C0 * (2 * B0 * (t * ((2 : ℝ)⁻¹) ^ n)) ^ α)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α * t ^ α * r ^ n) := by
          congr 1
          have hpow1 : (2 * B0 * (t * ((2 : ℝ)⁻¹) ^ n)) ^ α =
              (2 * B0) ^ α * t ^ α * (((2 : ℝ)⁻¹) ^ n) ^ α := by
            rw [Real.mul_rpow (show (0 : ℝ) ≤ 2 * B0 by positivity) (by positivity),
              Real.mul_rpow (show (0 : ℝ) ≤ t by positivity) (by positivity)]
            ring
          have hpow2 : (((2 : ℝ)⁻¹) ^ n) ^ α = ((2 : ℝ) ^ (-α)) ^ n := by
            rw [← Real.rpow_natCast ((2 : ℝ)⁻¹), ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            congr 1; ring
          have hpow3 : ((2 : ℝ) ^ s0) ^ (n + 1) * ((2 : ℝ) ^ (-α)) ^ n =
              (2 : ℝ) ^ s0 * r ^ n := by
            rw [pow_succ', mul_assoc, ← mul_pow]
            congr 2
            dsimp only [r]
            rw [← Real.rpow_add (by norm_num)]
            ring_nf
          rw [hpow1, hpow2]
          calc ((2 : ℝ) ^ s0) ^ (n + 1) * (C0 * ((2 * B0) ^ α * t ^ α * ((2 : ℝ) ^ (-α)) ^ n))
              = C0 * (2 * B0) ^ α * t ^ α * (((2 : ℝ) ^ s0) ^ (n + 1) * ((2 : ℝ) ^ (-α)) ^ n) := by ring
            _ = C0 * (2 * B0) ^ α * t ^ α * ((2 : ℝ) ^ s0 * r ^ n) := by rw [hpow3]
            _ = (2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α * t ^ α * r ^ n := by ring
  have hsum : HasSum (fun n : ℕ => (2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α * t ^ α * r ^ n)
      ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r) * t ^ α) := by
    have hgeom : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ :=
      hasSum_geometric_of_lt_one hr_pos.le hr_lt_one
    have hmul := hgeom.mul_left ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α * t ^ α)
    convert hmul using 1
    ring
  calc ∫⁻ sample, ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}.indicator
          (fun sample => ENNReal.ofReal ((t / ‖Z sample‖) ^ s0))) sample ∂Pmeas
      ≤ ∑' n : ℕ, c n * Pmeas (S n) := hstep1
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α * t ^ α * r ^ n) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, (2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α * t ^ α * r ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable]
    _ = ENNReal.ofReal ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r) * t ^ α) := by
        rw [hsum.tsum_eq]

/-- **Lemma 7.2(a)** (Uniform exponential moment of `|log ‖A_0 + B_1 ξ‖|`):
For `B0 ≥ 1, C0 ≥ 1, α > 0`, taking `s_0 = min 1 (α / 2) > 0`, there exists `K_exp > 0`
depending only on `(B0, C0, α)` such that for every admissible entry `ξ` and all `A0, B1 ∈ ℂ`
with `max ‖A0‖ ‖B1‖ = 1`, `A0 + B1 ξ ≠ 0` a.s., `log ‖A0 + B1 ξ‖` is integrable, and
`∫ ω, Real.exp (s_0 * |Real.log ‖A0 + B1 * ξ ω‖|) ∂Pmeas ≤ K_exp`. -/
theorem lemma_7_2_entrywise_exp_moment (B0 C0 α : ℝ)
    (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α) :
    let s0 : ℝ := min 1 (α / 2)
    ∃ K_exp : ℝ, 0 < K_exp ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : Ω → ℂ), IsAdmissibleEntry Pmeas B0 C0 α ξ →
      ∀ (A0 B1 : ℂ), max ‖A0‖ ‖B1‖ = 1 →
        (∀ᵐ sample ∂Pmeas, A0 + B1 * ξ sample ≠ 0) ∧
        Integrable (fun sample => Real.log ‖A0 + B1 * ξ sample‖) Pmeas ∧
        Integrable (fun sample => Real.exp (s0 * |Real.log ‖A0 + B1 * ξ sample‖|)) Pmeas ∧
        (∫ sample, Real.exp (s0 * |Real.log ‖A0 + B1 * ξ sample‖|) ∂Pmeas) ≤ K_exp := by
  dsimp only
  set s0 : ℝ := min 1 (α / 2)
  set r : ℝ := (2 : ℝ) ^ (s0 - α)
  have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
  have hs0_le_one : s0 ≤ 1 := min_le_left _ _
  have hs0_lt_α : s0 < α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα)
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  set K_exp : ℝ := (1 + B0) + (2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r)
  have hK_pos : 0 < K_exp := by positivity
  refine ⟨K_exp, hK_pos, ?_⟩
  intro Ω _ Pmeas _ ξ hadm A0 B1 hmax
  have hae_ne : ∀ᵐ sample ∂Pmeas, A0 + B1 * ξ sample ≠ 0 :=
    entrywise_ae_ne_zero Pmeas hB0 hC0 hα hadm hmax
  let Z : Ω → ℂ := fun sample => A0 + B1 * ξ sample
  have hZ_meas : Measurable Z := measurable_const.add (measurable_const.mul hadm.1)
  have hlog_meas : Measurable (fun sample => Real.log ‖Z sample‖) :=
    Real.measurable_log.comp hZ_meas.norm
  have hexp_meas : Measurable (fun sample => Real.exp (s0 * |Real.log ‖Z sample‖|)) :=
    Real.measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp hlog_meas))
  have hA0_le : ‖A0‖ ≤ 1 := by rw [← hmax]; exact le_max_left _ _
  have hB1_le : ‖B1‖ ≤ 1 := by rw [← hmax]; exact le_max_right _ _
  have hZ_ub : ∀ sample, ‖Z sample‖ ≤ 1 + B0 := fun sample => by
    calc ‖A0 + B1 * ξ sample‖
        ≤ ‖A0‖ + ‖B1 * ξ sample‖ := norm_add_le _ _
      _ = ‖A0‖ + ‖B1‖ * ‖ξ sample‖ := by rw [norm_mul]
      _ ≤ 1 + 1 * B0 := by gcongr; exact hadm.2.1 sample
      _ = 1 + B0 := by ring
  have hlintegral_le :
      ∫⁻ sample, ENNReal.ofReal (Real.exp (s0 * |Real.log ‖Z sample‖|)) ∂Pmeas ≤
        ENNReal.ofReal K_exp := by
    by_cases hB1 : ‖B1‖ < 1 / (2 * B0)
    · have hpt : ∀ sample, Real.exp (s0 * |Real.log ‖Z sample‖|) ≤ 1 + B0 := by
        intro sample
        have hclip := AmoebaRonkin.entrywise_log_clipping_and_continuity.1 A0 B1 (ξ sample) B0
          hB0 hmax (hadm.2.1 sample) hB1
        have habs : |Real.log ‖Z sample‖| ≤ Real.log (1 + B0) := by
          rw [abs_le]
          constructor
          · have h2 : (1 + B0)⁻¹ ≤ ‖Z sample‖ := by
              have h2le : (2 : ℝ) ≤ 1 + B0 := by linarith
              calc (1 + B0)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2le
                _ = 1 / 2 := by norm_num
                _ ≤ ‖Z sample‖ := hclip.1
            have := Real.log_le_log (by positivity) h2
            rwa [Real.log_inv] at this
          · exact Real.log_le_log (by linarith [hclip.1]) hclip.2
        have hlog_nn : 0 ≤ Real.log (1 + B0) := Real.log_nonneg (by linarith)
        calc Real.exp (s0 * |Real.log ‖Z sample‖|)
            ≤ Real.exp (1 * Real.log (1 + B0)) := by
              apply Real.exp_le_exp.mpr
              calc s0 * |Real.log ‖Z sample‖| ≤ s0 * Real.log (1 + B0) :=
                    mul_le_mul_of_nonneg_left habs hs0_pos.le
                _ ≤ 1 * Real.log (1 + B0) := mul_le_mul_of_nonneg_right hs0_le_one hlog_nn
          _ = 1 + B0 := by rw [one_mul, Real.exp_log (by linarith)]
      calc ∫⁻ sample, ENNReal.ofReal (Real.exp (s0 * |Real.log ‖Z sample‖|)) ∂Pmeas
          ≤ ∫⁻ _sample, ENNReal.ofReal (1 + B0) ∂Pmeas :=
            lintegral_mono (fun sample => ENNReal.ofReal_le_ofReal (hpt sample))
        _ = ENNReal.ofReal (1 + B0) := by simp
        _ ≤ ENNReal.ofReal K_exp := by
            apply ENNReal.ofReal_le_ofReal
            dsimp only [K_exp]
            linarith [show 0 ≤ (2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r) by positivity]
    · push Not at hB1
      have hae_pt : ∀ᵐ sample ∂Pmeas,
          ENNReal.ofReal (Real.exp (s0 * |Real.log ‖Z sample‖|)) ≤
            ENNReal.ofReal (1 + B0) +
            ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < 1}.indicator
              (fun sample => ENNReal.ofReal ((1 / ‖Z sample‖) ^ s0))) sample := by
        filter_upwards [hae_ne] with sample hne
        have hpos : 0 < ‖Z sample‖ := norm_pos_iff.mpr hne
        by_cases h1 : 1 ≤ ‖Z sample‖
        · refine le_trans ?_ le_self_add
          apply ENNReal.ofReal_le_ofReal
          have hlog_nn : 0 ≤ Real.log ‖Z sample‖ := Real.log_nonneg h1
          have hlog_le : Real.log ‖Z sample‖ ≤ Real.log (1 + B0) :=
            Real.log_le_log hpos (hZ_ub sample)
          calc Real.exp (s0 * |Real.log ‖Z sample‖|)
              = Real.exp (s0 * Real.log ‖Z sample‖) := by rw [abs_of_nonneg hlog_nn]
            _ ≤ Real.exp (1 * Real.log (1 + B0)) := by
                apply Real.exp_le_exp.mpr
                calc s0 * Real.log ‖Z sample‖ ≤ s0 * Real.log (1 + B0) :=
                      mul_le_mul_of_nonneg_left hlog_le hs0_pos.le
                  _ ≤ 1 * Real.log (1 + B0) :=
                      mul_le_mul_of_nonneg_right hs0_le_one (Real.log_nonneg (by linarith))
            _ = 1 + B0 := by rw [one_mul, Real.exp_log (by linarith)]
        · push Not at h1
          have hmem : sample ∈ {sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < 1} := ⟨hpos, h1⟩
          rw [Set.indicator_of_mem hmem]
          refine le_trans ?_ le_add_self
          apply ENNReal.ofReal_le_ofReal
          have hlog_neg : Real.log ‖Z sample‖ ≤ 0 := Real.log_nonpos hpos.le h1.le
          rw [abs_of_nonpos hlog_neg, one_div, Real.rpow_def_of_pos (inv_pos.mpr hpos),
            Real.log_inv]
          apply le_of_eq
          congr 1; ring
      have htail := entrywise_tail_rpow_lintegral Pmeas hB0 hC0 hα hadm A0 B1 hB1 zero_lt_one
      simp only [Real.one_rpow, mul_one] at htail
      calc ∫⁻ sample, ENNReal.ofReal (Real.exp (s0 * |Real.log ‖Z sample‖|)) ∂Pmeas
          ≤ ∫⁻ sample, (ENNReal.ofReal (1 + B0) +
              ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < 1}.indicator
                (fun sample => ENNReal.ofReal ((1 / ‖Z sample‖) ^ s0))) sample) ∂Pmeas :=
            lintegral_mono_ae hae_pt
        _ = (∫⁻ _sample, ENNReal.ofReal (1 + B0) ∂Pmeas) +
              ∫⁻ sample, ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < 1}.indicator
                (fun sample => ENNReal.ofReal ((1 / ‖Z sample‖) ^ s0))) sample ∂Pmeas := by
            refine lintegral_add_left measurable_const _
        _ ≤ ENNReal.ofReal (1 + B0) +
              ENNReal.ofReal ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r)) := by
            simp only [lintegral_const, measure_univ, mul_one]
            exact add_le_add_right htail _
        _ = ENNReal.ofReal K_exp := by
            rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
  have hexp_int : Integrable (fun sample => Real.exp (s0 * |Real.log ‖Z sample‖|)) Pmeas := by
    refine ⟨hexp_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun sample => ‖Real.exp (s0 * |Real.log ‖Z sample‖|)‖ₑ) =
        (fun sample => ENNReal.ofReal (Real.exp (s0 * |Real.log ‖Z sample‖|))) := by
      ext sample
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]
    exact lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top
  have hexp_le : ∫ sample, Real.exp (s0 * |Real.log ‖Z sample‖|) ∂Pmeas ≤ K_exp := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hexp_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK_pos.le hlintegral_le
  have hlog_int : Integrable (fun sample => Real.log ‖Z sample‖) Pmeas := by
    refine Integrable.mono' (hexp_int.const_mul s0⁻¹) hlog_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun sample => ?_
    rw [Real.norm_eq_abs]
    have hlin : s0 * |Real.log ‖Z sample‖| ≤ Real.exp (s0 * |Real.log ‖Z sample‖|) := by
      linarith [Real.add_one_le_exp (s0 * |Real.log ‖Z sample‖|)]
    calc |Real.log ‖Z sample‖| = s0⁻¹ * (s0 * |Real.log ‖Z sample‖|) := by field_simp [hs0_pos.ne']
      _ ≤ s0⁻¹ * Real.exp (s0 * |Real.log ‖Z sample‖|) :=
          mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hs0_pos.le)
  exact ⟨hae_ne, hlog_int, hexp_int, hexp_le⟩

private lemma entrywise_log_clip_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {B0 C0 α : ℝ} (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α)
    {ξ : Ω → ℂ} (hadm : IsAdmissibleEntry Pmeas B0 C0 α ξ)
    {A0 B1 : ℂ} (hmax : max ‖A0‖ ‖B1‖ = 1)
    {t : ℝ} (ht : 0 < t) (ht_half : t < 1 / 2) :
    let s0 : ℝ := min 1 (α / 2)
    let r : ℝ := (2 : ℝ) ^ (s0 - α)
    let C_tail : ℝ := s0⁻¹ * ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r))
    0 ≤ ∫ sample, (Real.log (max t ‖A0 + B1 * ξ sample‖) - Real.log ‖A0 + B1 * ξ sample‖) ∂Pmeas ∧
    ∫ sample, (Real.log (max t ‖A0 + B1 * ξ sample‖) - Real.log ‖A0 + B1 * ξ sample‖) ∂Pmeas ≤
      C_tail * t ^ α := by
  intro s0 r C_tail
  have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
  have hs0_lt_α : s0 < α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα)
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  let Z : Ω → ℂ := fun sample => A0 + B1 * ξ sample
  have hZ_meas : Measurable Z := measurable_const.add (measurable_const.mul hadm.1)
  have hae_ne : ∀ᵐ sample ∂Pmeas, Z sample ≠ 0 :=
    entrywise_ae_ne_zero Pmeas hB0 hC0 hα hadm hmax
  have hnn : ∀ᵐ sample ∂Pmeas, 0 ≤ Real.log (max t ‖Z sample‖) - Real.log ‖Z sample‖ := by
    filter_upwards [hae_ne] with sample hne
    have hpos : 0 < ‖Z sample‖ := norm_pos_iff.mpr hne
    exact sub_nonneg.mpr (Real.log_le_log hpos (le_max_right _ _))
  refine ⟨integral_nonneg_of_ae hnn, ?_⟩
  by_cases hB1 : ‖B1‖ < 1 / (2 * B0)
  · have hzero : ∀ sample, Real.log (max t ‖Z sample‖) - Real.log ‖Z sample‖ = 0 := by
      intro sample
      have hlb := (AmoebaRonkin.entrywise_log_clipping_and_continuity.1 A0 B1 (ξ sample) B0
        hB0 hmax (hadm.2.1 sample) hB1).1
      rw [max_eq_right (le_trans ht_half.le hlb), sub_self]
    simp [Z, hzero]
    positivity
  · push Not at hB1
    have hdiff_meas : Measurable (fun sample => Real.log (max t ‖Z sample‖) - Real.log ‖Z sample‖) :=
      (Real.measurable_log.comp (measurable_const.max hZ_meas.norm)).sub
        (Real.measurable_log.comp hZ_meas.norm)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hdiff_meas.aestronglyMeasurable]
    have hpt : ∀ᵐ sample ∂Pmeas,
        ENNReal.ofReal (Real.log (max t ‖Z sample‖) - Real.log ‖Z sample‖) ≤
        ENNReal.ofReal s0⁻¹ *
          ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}.indicator
            (fun sample => ENNReal.ofReal ((t / ‖Z sample‖) ^ s0))) sample := by
      filter_upwards [hae_ne] with sample hne
      have hpos : 0 < ‖Z sample‖ := norm_pos_iff.mpr hne
      by_cases hlt : ‖Z sample‖ < t
      · have hmem : sample ∈ {sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t} := ⟨hpos, hlt⟩
        rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [max_eq_left hlt.le, ← Real.log_div ht.ne' hpos.ne']
        have hlin : s0 * Real.log (t / ‖Z sample‖) ≤ Real.exp (s0 * Real.log (t / ‖Z sample‖)) := by
          linarith [Real.add_one_le_exp (s0 * Real.log (t / ‖Z sample‖))]
        have hexp_eq : Real.exp (s0 * Real.log (t / ‖Z sample‖)) = (t / ‖Z sample‖) ^ s0 := by
          rw [Real.rpow_def_of_pos (div_pos ht hpos), mul_comm]
        rw [hexp_eq] at hlin
        calc Real.log (t / ‖Z sample‖)
            = s0⁻¹ * (s0 * Real.log (t / ‖Z sample‖)) := by field_simp [hs0_pos.ne']
          _ ≤ s0⁻¹ * (t / ‖Z sample‖) ^ s0 :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
      · push Not at hlt
        rw [max_eq_right hlt, sub_self, ENNReal.ofReal_zero]
        exact bot_le
    have htail := entrywise_tail_rpow_lintegral Pmeas hB0 hC0 hα hadm A0 B1 hB1 ht
    have hlint : ∫⁻ sample, ENNReal.ofReal (Real.log (max t ‖Z sample‖) - Real.log ‖Z sample‖) ∂Pmeas ≤
        ENNReal.ofReal (C_tail * t ^ α) := by
      calc ∫⁻ sample, ENNReal.ofReal (Real.log (max t ‖Z sample‖) - Real.log ‖Z sample‖) ∂Pmeas
          ≤ ∫⁻ sample, ENNReal.ofReal s0⁻¹ *
              ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}.indicator
                (fun sample => ENNReal.ofReal ((t / ‖Z sample‖) ^ s0))) sample ∂Pmeas :=
            lintegral_mono_ae hpt
        _ = ENNReal.ofReal s0⁻¹ *
              ∫⁻ sample, ({sample | 0 < ‖Z sample‖ ∧ ‖Z sample‖ < t}.indicator
                (fun sample => ENNReal.ofReal ((t / ‖Z sample‖) ^ s0))) sample ∂Pmeas :=
            lintegral_const_mul _ (Measurable.indicator
              (ENNReal.measurable_ofReal.comp ((measurable_const.div hZ_meas.norm).pow_const s0))
              ((measurableSet_lt measurable_const hZ_meas.norm).inter
                (measurableSet_lt hZ_meas.norm measurable_const)))
        _ ≤ ENNReal.ofReal s0⁻¹ *
              ENNReal.ofReal ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r) * t ^ α) := by gcongr
        _ = ENNReal.ofReal (C_tail * t ^ α) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [C_tail]; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- **Lemma 7.2(b)** (Uniform phase-rotation continuity):
There exists a modulus `ω : ℝ → ℝ` with `Tendsto ω (nhds 0) (nhds 0)` depending only on
`(B0, C0, α)` such that for every admissible entry `ξ`, all `A0, B1 ∈ ℂ` with
`max ‖A0‖ ‖B1‖ = 1`, and all `τ ∈ ℝ`,
`|∫ log ‖A0 + e^{iτ} B1 ξ‖ - ∫ log ‖A0 + B1 ξ‖| ≤ ω |τ|`. -/
theorem lemma_7_2_rotation_continuity (B0 C0 α : ℝ)
    (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α) :
    ∃ ω : ℝ → ℝ, Tendsto ω (nhds 0) (nhds 0) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : Ω → ℂ), IsAdmissibleEntry Pmeas B0 C0 α ξ →
      ∀ (A0 B1 : ℂ), max ‖A0‖ ‖B1‖ = 1 →
      ∀ τ : ℝ,
        |(∫ sample, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ sample‖ ∂Pmeas) -
         (∫ sample, Real.log ‖A0 + B1 * ξ sample‖ ∂Pmeas)| ≤ ω |τ| := by
  set s0 : ℝ := min 1 (α / 2)
  set r : ℝ := (2 : ℝ) ^ (s0 - α)
  have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
  have hs0_lt_α : s0 < α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hα)
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  rcases lemma_7_2_entrywise_exp_moment B0 C0 α hB0 hC0 hα with ⟨K_exp, hK_pos, hK⟩
  set C_tail : ℝ := s0⁻¹ * ((2 : ℝ) ^ s0 * C0 * (2 * B0) ^ α / (1 - r))
  set C_mod : ℝ := 2 * C_tail + 2 * s0⁻¹ * K_exp * (4 : ℝ) ^ (α / 2)
  let ω : ℝ → ℝ := fun u => B0 * Real.sqrt |u| + C_mod * |u| ^ (α / 2)
  have hω_tendsto : Tendsto ω (nhds 0) (nhds 0) := by
    have hcont : Continuous ω :=
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).add
        (continuous_const.mul ((Real.continuous_rpow_const (half_pos hα).le).comp continuous_abs))
    have h0 : ω 0 = 0 := by
      simp [ω, Real.zero_rpow (half_pos hα).ne']
    have hlim : Tendsto ω (nhds 0) (nhds (ω 0)) := hcont.continuousAt.tendsto
    rwa [h0] at hlim
  refine ⟨ω, hω_tendsto, ?_⟩
  intro Ω _ Pmeas _ ξ hadm A0 B1 hmax τ
  have hphase_norm : ‖Complex.exp (Complex.I * (τ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
  have hmax_rot : max ‖A0‖ ‖Complex.exp (Complex.I * (τ : ℂ)) * B1‖ = 1 := by
    rw [norm_mul, hphase_norm, one_mul]; exact hmax
  have hB1_le1 : ‖B1‖ ≤ 1 := by rw [← hmax]; exact le_max_right _ _
  by_cases hτ0 : τ = 0
  · simp [hτ0, ω, Real.zero_rpow (half_pos hα).ne']
  · have hτ_pos : 0 < |τ| := abs_pos.mpr hτ0
    have hmem0 := hK Pmeas ξ hadm A0 B1 hmax
    have hmemτ := hK Pmeas ξ hadm A0 (Complex.exp (Complex.I * (τ : ℂ)) * B1) hmax_rot
    by_cases hτ_small : |τ| < 1 / 4
    · set t : ℝ := Real.sqrt |τ|
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hτ_pos
      have ht_half : t < 1 / 2 := by
        have h1 : Real.sqrt |τ| < Real.sqrt (1 / 4) :=
          Real.sqrt_lt_sqrt hτ_pos.le hτ_small
        have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      let Z0 : Ω → ℂ := fun sample => A0 + B1 * ξ sample
      let Zτ : Ω → ℂ := fun sample => A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ sample
      have hZ0_meas : Measurable Z0 := measurable_const.add (measurable_const.mul hadm.1)
      have hZτ_meas : Measurable Zτ := measurable_const.add (measurable_const.mul hadm.1)
      have hA0_le1 : ‖A0‖ ≤ 1 := by rw [← hmax]; exact le_max_left _ _
      have hclip0_int : Integrable (fun sample => Real.log (max t ‖Z0 sample‖)) Pmeas := by
        refine Integrable.of_bound (Real.measurable_log.comp (measurable_const.max hZ0_meas.norm)).aestronglyMeasurable
          (max |Real.log t| (Real.log (1 + B0))) (Filter.Eventually.of_forall fun sample => ?_)
        rw [Real.norm_eq_abs, abs_le]
        have hle_ub : max t ‖Z0 sample‖ ≤ 1 + B0 := max_le (by linarith) (by
          calc ‖A0 + B1 * ξ sample‖ ≤ ‖A0‖ + ‖B1‖ * ‖ξ sample‖ := by
                simpa [norm_mul] using norm_add_le A0 (B1 * ξ sample)
            _ ≤ 1 + 1 * B0 := by gcongr; exact hadm.2.1 sample
            _ = 1 + B0 := by ring)
        constructor
        · calc -max |Real.log t| (Real.log (1 + B0)) ≤ -|Real.log t| :=
                neg_le_neg (le_max_left _ _)
            _ ≤ Real.log t := neg_abs_le _
            _ ≤ Real.log (max t ‖Z0 sample‖) := Real.log_le_log ht_pos (le_max_left _ _)
        · exact le_trans (Real.log_le_log (lt_of_lt_of_le ht_pos (le_max_left _ _)) hle_ub)
            (le_max_right _ _)
      have hclipτ_int : Integrable (fun sample => Real.log (max t ‖Zτ sample‖)) Pmeas := by
        refine Integrable.of_bound (Real.measurable_log.comp (measurable_const.max hZτ_meas.norm)).aestronglyMeasurable
          (max |Real.log t| (Real.log (1 + B0))) (Filter.Eventually.of_forall fun sample => ?_)
        rw [Real.norm_eq_abs, abs_le]
        have hle_ub : max t ‖Zτ sample‖ ≤ 1 + B0 := max_le (by linarith) (by
          calc ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ sample‖
              ≤ ‖A0‖ + ‖Complex.exp (Complex.I * (τ : ℂ)) * B1‖ * ‖ξ sample‖ := by
                simpa [norm_mul] using norm_add_le A0 (Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ sample)
            _ ≤ 1 + 1 * B0 := by
                rw [norm_mul, hphase_norm, one_mul]
                gcongr; exact hadm.2.1 sample
            _ = 1 + B0 := by ring)
        constructor
        · calc -max |Real.log t| (Real.log (1 + B0)) ≤ -|Real.log t| :=
                neg_le_neg (le_max_left _ _)
            _ ≤ Real.log t := neg_abs_le _
            _ ≤ Real.log (max t ‖Zτ sample‖) := Real.log_le_log ht_pos (le_max_left _ _)
        · exact le_trans (Real.log_le_log (lt_of_lt_of_le ht_pos (le_max_left _ _)) hle_ub)
            (le_max_right _ _)
      have hsplit :
          (∫ sample, Real.log ‖Zτ sample‖ ∂Pmeas) - (∫ sample, Real.log ‖Z0 sample‖ ∂Pmeas) =
          (∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log (max t ‖Z0 sample‖)) ∂Pmeas) -
          (∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log ‖Zτ sample‖) ∂Pmeas) +
          (∫ sample, (Real.log (max t ‖Z0 sample‖) - Real.log ‖Z0 sample‖) ∂Pmeas) := by
        rw [integral_sub hclipτ_int hclip0_int, integral_sub hclipτ_int hmemτ.2.1,
          integral_sub hclip0_int hmem0.2.1]
        ring
      have hterm1 :
          |∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log (max t ‖Z0 sample‖)) ∂Pmeas| ≤
            B0 * Real.sqrt |τ| := by
        calc |∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log (max t ‖Z0 sample‖)) ∂Pmeas|
            ≤ ∫ sample, |Real.log (max t ‖Zτ sample‖) - Real.log (max t ‖Z0 sample‖)| ∂Pmeas :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _sample, (B0 * Real.sqrt |τ|) ∂Pmeas := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun sample => ?_)
              exact AmoebaRonkin.entrywise_log_clipping_and_continuity.2.2 A0 B1 (ξ sample) B0 τ
                hτ_pos hB1_le1 (hadm.2.1 sample)
          _ = B0 * Real.sqrt |τ| := by simp
      have htail0 := entrywise_log_clip_tail_bound Pmeas hB0 hC0 hα hadm hmax ht_pos ht_half
      have htailτ := entrywise_log_clip_tail_bound Pmeas hB0 hC0 hα hadm hmax_rot ht_pos ht_half
      have htα : t ^ α = |τ| ^ (α / 2) := by
        dsimp only [t]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ_pos.le]
        congr 1; ring
      rw [hsplit]
      have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c => by
        calc |a - b + c| ≤ |a - b| + |c| := abs_add_le _ _
          _ ≤ |a| + |b| + |c| := by linarith [abs_sub a b]
      calc |(∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log (max t ‖Z0 sample‖)) ∂Pmeas) -
              (∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log ‖Zτ sample‖) ∂Pmeas) +
              (∫ sample, (Real.log (max t ‖Z0 sample‖) - Real.log ‖Z0 sample‖) ∂Pmeas)|
          ≤ |∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log (max t ‖Z0 sample‖)) ∂Pmeas| +
            |∫ sample, (Real.log (max t ‖Zτ sample‖) - Real.log ‖Zτ sample‖) ∂Pmeas| +
            |∫ sample, (Real.log (max t ‖Z0 sample‖) - Real.log ‖Z0 sample‖) ∂Pmeas| := htri _ _ _
        _ ≤ B0 * Real.sqrt |τ| + C_tail * t ^ α + C_tail * t ^ α := by
            rw [abs_of_nonneg htailτ.1, abs_of_nonneg htail0.1]
            linarith [hterm1, htailτ.2, htail0.2]
        _ = B0 * Real.sqrt |τ| + (2 * C_tail) * |τ| ^ (α / 2) := by rw [htα]; ring
        _ ≤ ω |τ| := by
            dsimp only [ω, C_mod]
            rw [abs_abs]
            have hnn : 0 ≤ 2 * s0⁻¹ * K_exp * (4 : ℝ) ^ (α / 2) * |τ| ^ (α / 2) := by positivity
            linarith
    · push Not at hτ_small
      have hbd : ∀ (A B : ℂ), max ‖A‖ ‖B‖ = 1 →
          |∫ sample, Real.log ‖A + B * ξ sample‖ ∂Pmeas| ≤ s0⁻¹ * K_exp := by
        intro A B hm
        have hmem := hK Pmeas ξ hadm A B hm
        calc |∫ sample, Real.log ‖A + B * ξ sample‖ ∂Pmeas|
            ≤ ∫ sample, |Real.log ‖A + B * ξ sample‖| ∂Pmeas := abs_integral_le_integral_abs
          _ ≤ ∫ sample, s0⁻¹ * Real.exp (s0 * |Real.log ‖A + B * ξ sample‖|) ∂Pmeas := by
              refine integral_mono hmem.2.1.abs (hmem.2.2.1.const_mul s0⁻¹) (fun sample => ?_)
              have hlin : s0 * |Real.log ‖A + B * ξ sample‖| ≤
                  Real.exp (s0 * |Real.log ‖A + B * ξ sample‖|) := by
                linarith [Real.add_one_le_exp (s0 * |Real.log ‖A + B * ξ sample‖|)]
              calc |Real.log ‖A + B * ξ sample‖|
                  = s0⁻¹ * (s0 * |Real.log ‖A + B * ξ sample‖|) := by field_simp [hs0_pos.ne']
                _ ≤ s0⁻¹ * Real.exp (s0 * |Real.log ‖A + B * ξ sample‖|) :=
                    mul_le_mul_of_nonneg_left hlin (by positivity)
          _ = s0⁻¹ * ∫ sample, Real.exp (s0 * |Real.log ‖A + B * ξ sample‖|) ∂Pmeas :=
              integral_const_mul _ _
          _ ≤ s0⁻¹ * K_exp := mul_le_mul_of_nonneg_left hmem.2.2.2 (by positivity)
      have h4τ : (1 : ℝ) ≤ (4 : ℝ) ^ (α / 2) * |τ| ^ (α / 2) := by
        rw [← Real.mul_rpow (by norm_num) hτ_pos.le]
        exact Real.one_le_rpow (by linarith) (half_pos hα).le
      calc |(∫ sample, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ sample‖ ∂Pmeas) -
            (∫ sample, Real.log ‖A0 + B1 * ξ sample‖ ∂Pmeas)|
          ≤ |∫ sample, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ sample‖ ∂Pmeas| +
            |∫ sample, Real.log ‖A0 + B1 * ξ sample‖ ∂Pmeas| := abs_sub _ _
        _ ≤ s0⁻¹ * K_exp + s0⁻¹ * K_exp :=
            add_le_add (hbd A0 (Complex.exp (Complex.I * (τ : ℂ)) * B1) hmax_rot) (hbd A0 B1 hmax)
        _ = 2 * s0⁻¹ * K_exp * 1 := by ring
        _ ≤ 2 * s0⁻¹ * K_exp * ((4 : ℝ) ^ (α / 2) * |τ| ^ (α / 2)) :=
            mul_le_mul_of_nonneg_left h4τ (by positivity)
        _ ≤ ω |τ| := by
            dsimp only [ω, C_mod]
            rw [abs_abs]
            have hnn1 : 0 ≤ B0 * Real.sqrt |τ| := by positivity
            have hnn2 : 0 ≤ 2 * C_tail * |τ| ^ (α / 2) := by positivity
            linarith

/-! ### Private Helpers for Multiaffine Functions and Product Measures -/

private lemma max_norm_div_eq_one {u0 u1 : ℂ} (hR : 0 < max ‖u0‖ ‖u1‖) :
    max ‖u0 / ((max ‖u0‖ ‖u1‖ : ℝ) : ℂ)‖ ‖u1 / ((max ‖u0‖ ‖u1‖ : ℝ) : ℂ)‖ = 1 := by
  set R : ℝ := max ‖u0‖ ‖u1‖
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  rcases le_total ‖u0‖ ‖u1‖ with h | h
  · have hReq : R = ‖u1‖ := max_eq_right h
    rw [max_eq_right (div_le_div_of_nonneg_right h hR.le), ← hReq, div_self hR.ne']
  · have hReq : R = ‖u0‖ := max_eq_left h
    rw [max_eq_left (div_le_div_of_nonneg_right h hR.le), ← hReq, div_self hR.ne']

private lemma piCongrLeft_const_symm_apply {α β Ω : Type*} [MeasurableSpace Ω]
    (e : α ≃ β) (g : β → Ω) (a : α) :
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm g a = g (e a) := rfl

private lemma piCongrLeft_const_apply {α β Ω : Type*} [MeasurableSpace Ω]
    (e : α ≃ β) (f : α → Ω) (b : β) :
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) e) f b = f (e.symm b) := by
  have h := congrFun ((MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm_apply_apply f) (e.symm b)
  rw [piCongrLeft_const_symm_apply, e.apply_symm_apply] at h
  exact h

private lemma piOptionEquivProd_const_symm_none {ι Ω : Type*} [MeasurableSpace Ω]
    (p : (ι → Ω) × Ω) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).symm p none = p.2 :=
  congrArg Prod.snd ((MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).apply_symm_apply p)

private lemma piOptionEquivProd_const_symm_some {ι Ω : Type*} [MeasurableSpace Ω]
    (p : (ι → Ω) × Ω) (i : ι) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).symm p (some i) = p.1 i :=
  congrFun (congrArg Prod.fst
    ((MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).apply_symm_apply p)) i

private lemma isAdmissibleEntry_const_mul {Ω : Type*} [MeasurableSpace Ω]
    {Pmeas : Measure Ω} {B0 C0 α : ℝ} {ξ : Ω → ℂ}
    (hadm : IsAdmissibleEntry Pmeas B0 C0 α ξ) {c : ℂ} (hc : ‖c‖ = 1) :
    IsAdmissibleEntry Pmeas B0 C0 α (fun sample => c * ξ sample) := by
  have hcne : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc; norm_num at hc
  refine ⟨measurable_const.mul hadm.1, fun sample => ?_, fun z t ht ht1 => ?_⟩
  · rw [norm_mul, hc, one_mul]; exact hadm.2.1 sample
  · have hset : {sample | ‖c * ξ sample - z‖ ≤ t} = {sample | ‖ξ sample - c⁻¹ * z‖ ≤ t} := by
      ext sample
      simp only [Set.mem_ofPred_eq]
      have heq : c * (ξ sample - c⁻¹ * z) = c * ξ sample - z := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
      rw [← heq, norm_mul, hc, one_mul]
    rw [hset]
    exact hadm.2.2 (c⁻¹ * z) t ht ht1

private lemma isMultiaffine_insertNth {M : ℕ} {P : (Fin (M + 1) → ℂ) → ℂ}
    (hP : IsMultiaffine P) (i : Fin (M + 1)) :
    let A0 : (Fin M → ℂ) → ℂ := fun z' => P (Fin.insertNth (α := fun _ => ℂ) i 0 z')
    let B1 : (Fin M → ℂ) → ℂ := fun z' =>
      P (Fin.insertNth (α := fun _ => ℂ) i 1 z') - P (Fin.insertNth (α := fun _ => ℂ) i 0 z')
    (∀ (t : ℂ) (z' : Fin M → ℂ), P (Fin.insertNth (α := fun _ => ℂ) i t z') = A0 z' + B1 z' * t) ∧
    IsMultiaffine A0 ∧ IsMultiaffine B1 := by
  intro A0 B1
  have hlin : ∀ (t : ℂ) (z' : Fin M → ℂ),
      P (Fin.insertNth (α := fun _ => ℂ) i t z') = A0 z' + B1 z' * t := by
    intro t z'
    rcases hP i (Fin.insertNth (α := fun _ => ℂ) i 0 z') with ⟨a, b, hab⟩
    have hupd : ∀ s : ℂ,
        Function.update (Fin.insertNth (α := fun _ => ℂ) i 0 z') i s =
          Fin.insertNth (α := fun _ => ℂ) i s z' := by
      intro s; ext k
      refine Fin.succAboveCases i ?_ ?_ k
      · simp
      · intro j; simp [Fin.succAbove_ne]
    have h0 := hab 0; rw [hupd 0, mul_zero, add_zero] at h0
    have h1 := hab 1; rw [hupd 1, mul_one] at h1
    have ht := hab t; rw [hupd t] at ht
    have hb : b = B1 z' := by dsimp only [B1]; rw [h1, h0]; ring
    rw [ht, ← h0, hb]
  have hupdate_insert : ∀ (c : ℂ) (j : Fin M) (z' : Fin M → ℂ) (t : ℂ),
      Fin.insertNth (α := fun _ => ℂ) i c (Function.update z' j t) =
      Function.update (Fin.insertNth (α := fun _ => ℂ) i c z') (i.succAbove j) t := by
    intro c j z' t
    ext k
    refine Fin.succAboveCases i ?_ ?_ k
    · simp
    · intro l
      by_cases hlj : l = j
      · subst hlj; simp
      · have hne : i.succAbove l ≠ i.succAbove j := fun h => hlj (Fin.succAbove_right_injective h)
        simp [hlj, hne]
  have hma_const : ∀ c : ℂ, IsMultiaffine (fun z' => P (Fin.insertNth (α := fun _ => ℂ) i c z')) := by
    intro c j z'
    rcases hP (i.succAbove j) (Fin.insertNth (α := fun _ => ℂ) i c z') with ⟨a, b, hab⟩
    refine ⟨a, b, fun t => ?_⟩
    dsimp only
    rw [hupdate_insert, hab]
  refine ⟨hlin, hma_const 0, ?_⟩
  intro j z'
  rcases hma_const 1 j z' with ⟨a1, b1, h1⟩
  rcases hma_const 0 j z' with ⟨a0, b0, h0⟩
  refine ⟨a1 - a0, b1 - b0, fun t => ?_⟩
  dsimp only [B1] at *
  have h1' : P (Fin.insertNth (α := fun _ => ℂ) i 1 (Function.update z' j t)) = a1 + b1 * t := h1 t
  have h0' : P (Fin.insertNth (α := fun _ => ℂ) i 0 (Function.update z' j t)) = a0 + b0 * t := h0 t
  rw [h1', h0']
  ring

private lemma isMultiaffine_cons {M : ℕ} {P : (Fin (M + 1) → ℂ) → ℂ} (hP : IsMultiaffine P) :
    let A0 : (Fin M → ℂ) → ℂ := fun z' => P (Fin.cons 0 z')
    let B1 : (Fin M → ℂ) → ℂ := fun z' => P (Fin.cons 1 z') - P (Fin.cons 0 z')
    (∀ (t : ℂ) (z' : Fin M → ℂ), P (Fin.cons t z') = A0 z' + B1 z' * t) ∧
    IsMultiaffine A0 ∧ IsMultiaffine B1 := by
  have h0 := isMultiaffine_insertNth hP 0
  have hcons_eq : ∀ (t : ℂ) (z' : Fin M → ℂ),
      Fin.insertNth (α := fun _ => ℂ) 0 t z' = Fin.cons t z' := fun t z' => by
    ext k; refine Fin.cases ?_ ?_ k <;> simp
  refine ⟨fun t z' => ?_, ?_, ?_⟩
  · simpa only [hcons_eq] using h0.1 t z'
  · have hA : (fun z' => P (Fin.insertNth (α := fun _ => ℂ) 0 0 z')) =
        fun z' => P (Fin.cons 0 z') := by ext z'; rw [hcons_eq]
    exact hA ▸ h0.2.1
  · have hB : (fun z' => P (Fin.insertNth (α := fun _ => ℂ) 0 1 z') -
          P (Fin.insertNth (α := fun _ => ℂ) 0 0 z')) =
        fun z' => P (Fin.cons 1 z') - P (Fin.cons 0 z') := by ext z'; rw [hcons_eq, hcons_eq]
    exact hB ▸ h0.2.2

private lemma isMultiaffine_continuous :
    ∀ {M : ℕ} {P : (Fin M → ℂ) → ℂ}, IsMultiaffine P → Continuous P
  | 0, P, _ => by
    have heq : P = fun _ => P Fin.elim0 := by
      ext z; congr 1; ext i; exact Fin.elim0 i
    rw [heq]; exact continuous_const
  | M + 1, P, hP => by
    have h := isMultiaffine_cons hP
    have hA0 : Continuous (fun z' : Fin M → ℂ => P (Fin.cons 0 z')) :=
      isMultiaffine_continuous h.2.1
    have hB1 : Continuous (fun z' : Fin M → ℂ => P (Fin.cons 1 z') - P (Fin.cons 0 z')) :=
      isMultiaffine_continuous h.2.2
    have heq : P = fun z =>
        P (Fin.cons 0 (Fin.tail z)) +
          (P (Fin.cons 1 (Fin.tail z)) - P (Fin.cons 0 (Fin.tail z))) * z 0 := by
      ext z
      have hcons : Fin.cons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
      simpa [hcons] using h.1 (z 0) (Fin.tail z)
    rw [heq]
    have htail : Continuous (Fin.tail : (Fin (M + 1) → ℂ) → Fin M → ℂ) :=
      continuous_pi fun j => continuous_apply j.succ
    exact (hA0.comp htail).add ((hB1.comp htail).mul (continuous_apply 0))

private lemma isMultiaffine_bounded :
    ∀ {M : ℕ} {P : (Fin M → ℂ) → ℂ} (B0 : ℝ), 0 ≤ B0 → IsMultiaffine P →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Fin M → ℂ, (∀ j, ‖z j‖ ≤ B0) → ‖P z‖ ≤ C
  | 0, P, _, _, _ => by
    refine ⟨max 1 ‖P Fin.elim0‖, le_max_left _ _, fun z _ => ?_⟩
    have hz : z = Fin.elim0 := by ext i; exact Fin.elim0 i
    rw [hz]; exact le_max_right _ _
  | M + 1, P, B0, hB0, hP => by
    have h := isMultiaffine_cons hP
    rcases isMultiaffine_bounded B0 hB0 h.2.1 with ⟨C0, hC0, hbd0⟩
    rcases isMultiaffine_bounded B0 hB0 h.2.2 with ⟨C1, hC1, hbd1⟩
    refine ⟨C0 + C1 * B0, by nlinarith, fun z hz => ?_⟩
    have hcons : Fin.cons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
    have hlin := h.1 (z 0) (Fin.tail z)
    rw [hcons] at hlin
    rw [hlin]
    have htri : ‖P (Fin.cons 0 (Fin.tail z)) +
            (P (Fin.cons 1 (Fin.tail z)) - P (Fin.cons 0 (Fin.tail z))) * z 0‖ ≤
        ‖P (Fin.cons 0 (Fin.tail z))‖ +
            ‖P (Fin.cons 1 (Fin.tail z)) - P (Fin.cons 0 (Fin.tail z))‖ * ‖z 0‖ := by
      simpa [norm_mul] using norm_add_le (P (Fin.cons 0 (Fin.tail z)))
        ((P (Fin.cons 1 (Fin.tail z)) - P (Fin.cons 0 (Fin.tail z))) * z 0)
    exact le_trans htri (add_le_add (hbd0 (Fin.tail z) fun j => hz j.succ)
      (mul_le_mul (hbd1 (Fin.tail z) fun j => hz j.succ) (hz 0) (norm_nonneg _) (by linarith)))

private lemma isMultiaffine_analytic_scale :
    ∀ {M : ℕ} {P : (Fin M → ℂ) → ℂ}, IsMultiaffine P →
      ∀ u : Fin M → ℂ, AnalyticOnNhd ℂ (fun ζ : ℂ => P (fun j => ζ * u j)) Set.univ
  | 0, P, _, u => by
    have heq : (fun ζ : ℂ => P (fun j : Fin 0 => ζ * u j)) = fun _ => P Fin.elim0 := by
      ext ζ; congr 1; ext i; exact Fin.elim0 i
    rw [heq]; exact analyticOnNhd_const
  | M + 1, P, hP, u => by
    have h := isMultiaffine_cons hP
    have hA0 := isMultiaffine_analytic_scale h.2.1 (Fin.tail u)
    have hB1 := isMultiaffine_analytic_scale h.2.2 (Fin.tail u)
    have heq : (fun ζ : ℂ => P (fun j => ζ * u j)) =
        fun ζ => P (Fin.cons 0 (fun j => ζ * Fin.tail u j)) +
          (P (Fin.cons 1 (fun j => ζ * Fin.tail u j)) -
            P (Fin.cons 0 (fun j => ζ * Fin.tail u j))) * (ζ * u 0) := by
      ext ζ
      have hcons : Fin.cons (ζ * u 0) (fun j => ζ * Fin.tail u j) = fun j => ζ * u j := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
      simpa [hcons] using h.1 (ζ * u 0) (fun j => ζ * Fin.tail u j)
    rw [heq]
    exact hA0.add (hB1.mul (analyticOnNhd_id.mul analyticOnNhd_const))

private lemma measure_map_indep_eq_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : ι → Ω → ℂ) (hind : iIndepFun ξ Pmeas) (hmeas : ∀ i, Measurable (ξ i)) :
    Pmeas.map (fun ω i => ξ i ω) =
      (Measure.pi (fun _ : ι => Pmeas)).map (fun ωs i => ξ i (ωs i)) := by
  have : ∀ i, IsProbabilityMeasure (Pmeas.map (ξ i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hmeas i).aemeasurable).mpr inferInstance
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).mp hind,
      Measure.pi_map_pi (fun i => (hmeas i).aemeasurable)]

private lemma entrywise_abs_integral_log_le {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {α : ℝ} (hα : 0 < α)
    {ξ : Ω → ℂ} {K_exp : ℝ}
    (hK : ∀ (A0 B1 : ℂ), max ‖A0‖ ‖B1‖ = 1 →
      (∀ᵐ sample ∂Pmeas, A0 + B1 * ξ sample ≠ 0) ∧
      Integrable (fun sample => Real.log ‖A0 + B1 * ξ sample‖) Pmeas ∧
      Integrable (fun sample => Real.exp ((min 1 (α / 2)) * |Real.log ‖A0 + B1 * ξ sample‖|)) Pmeas ∧
      (∫ sample, Real.exp ((min 1 (α / 2)) * |Real.log ‖A0 + B1 * ξ sample‖|) ∂Pmeas) ≤ K_exp)
    {A0 B1 : ℂ} (hmax : max ‖A0‖ ‖B1‖ = 1) :
    ∫ sample, |Real.log ‖A0 + B1 * ξ sample‖| ∂Pmeas ≤ (min 1 (α / 2))⁻¹ * K_exp := by
  set s0 : ℝ := min 1 (α / 2)
  have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
  have hmem := hK A0 B1 hmax
  calc ∫ sample, |Real.log ‖A0 + B1 * ξ sample‖| ∂Pmeas
      ≤ ∫ sample, s0⁻¹ * Real.exp (s0 * |Real.log ‖A0 + B1 * ξ sample‖|) ∂Pmeas := by
        refine integral_mono hmem.2.1.abs (hmem.2.2.1.const_mul s0⁻¹) (fun sample => ?_)
        have hlin : s0 * |Real.log ‖A0 + B1 * ξ sample‖| ≤
            Real.exp (s0 * |Real.log ‖A0 + B1 * ξ sample‖|) := by
          linarith [Real.add_one_le_exp (s0 * |Real.log ‖A0 + B1 * ξ sample‖|)]
        calc |Real.log ‖A0 + B1 * ξ sample‖|
            = s0⁻¹ * (s0 * |Real.log ‖A0 + B1 * ξ sample‖|) := by field_simp [hs0_pos.ne']
          _ ≤ s0⁻¹ * Real.exp (s0 * |Real.log ‖A0 + B1 * ξ sample‖|) :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = s0⁻¹ * ∫ sample, Real.exp (s0 * |Real.log ‖A0 + B1 * ξ sample‖|) ∂Pmeas :=
        integral_const_mul _ _
    _ ≤ s0⁻¹ * K_exp := mul_le_mul_of_nonneg_left hmem.2.2.2 (by positivity)

private lemma multiaffine_pi_ae_ne_zero_and_integrable_log :
    ∀ {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
      (B0 C0 α : ℝ), 1 ≤ B0 → 1 ≤ C0 → 0 < α →
      ∀ (P : (Fin M → ℂ) → ℂ), IsMultiaffine P → (∃ z, P z ≠ 0) →
      ∀ (ξ : Fin M → Ω → ℂ), (∀ i : Fin M, IsAdmissibleEntry Pmeas B0 C0 α (ξ i)) →
      (∀ᵐ ωs ∂(Measure.pi fun _ : Fin M => Pmeas), P (fun i => ξ i (ωs i)) ≠ 0) ∧
      Integrable (fun ωs => Real.log ‖P (fun i => ξ i (ωs i))‖)
        (Measure.pi fun _ : Fin M => Pmeas)
  | 0, Ω, _, Pmeas, _, B0, C0, α, _, _, _, P, _, ⟨z0, hz0⟩, ξ, _ => by
    have hconst : ∀ z : Fin 0 → ℂ, P z = P z0 := fun z => by
      congr 1; ext i; exact Fin.elim0 i
    refine ⟨Filter.Eventually.of_forall fun ωs => ?_, ?_⟩
    · rw [hconst]; exact hz0
    · have heq : (fun ωs : Fin 0 → Ω => Real.log ‖P (fun i => ξ i (ωs i))‖) =
          fun _ => Real.log ‖P z0‖ := by
        ext ωs; rw [hconst]
      rw [heq]; exact integrable_const _
  | M + 1, Ω, _, Pmeas, _, B0, C0, α, hB0, hC0, hα, P, hP_ma, ⟨z0, hz0⟩, ξ, hadm => by
    set s0 : ℝ := min 1 (α / 2)
    have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
    rcases lemma_7_2_entrywise_exp_moment B0 C0 α hB0 hC0 hα with ⟨K_exp, hK_pos, hK⟩
    have hsplit := isMultiaffine_cons hP_ma
    let A0 : (Fin M → ℂ) → ℂ := fun z' => P (Fin.cons 0 z')
    let B1 : (Fin M → ℂ) → ℂ := fun z' => P (Fin.cons 1 z') - P (Fin.cons 0 z')
    have hlin : ∀ (t : ℂ) (z' : Fin M → ℂ), P (Fin.cons t z') = A0 z' + B1 z' * t := hsplit.1
    have hA0_ma : IsMultiaffine A0 := hsplit.2.1
    have hB1_ma : IsMultiaffine B1 := hsplit.2.2
    let ξ' : Fin M → Ω → ℂ := fun i => ξ i.succ
    have hadm' : ∀ i : Fin M, IsAdmissibleEntry Pmeas B0 C0 α (ξ' i) := fun i => hadm i.succ
    let μ' : Measure (Fin M → Ω) := Measure.pi (fun _ : Fin M => Pmeas)
    let μ : Measure (Fin (M + 1) → Ω) := Measure.pi (fun _ : Fin (M + 1) => Pmeas)
    let eval' : (Fin M → Ω) → (Fin M → ℂ) := fun ω' i => ξ' i (ω' i)
    let R : (Fin M → Ω) → ℝ := fun ω' => max ‖A0 (eval' ω')‖ ‖B1 (eval' ω')‖
    have heval'_meas : Measurable eval' :=
      Measurable.of_eval fun i => (hadm' i).1.comp (measurable_pi_apply i)
    have hA0_meas : Measurable (fun ω' => A0 (eval' ω')) :=
      (isMultiaffine_continuous hA0_ma).measurable.comp heval'_meas
    have hB1_meas : Measurable (fun ω' => B1 (eval' ω')) :=
      (isMultiaffine_continuous hB1_ma).measurable.comp heval'_meas
    have hR_meas : Measurable R := hA0_meas.norm.max hB1_meas.norm
    have hAB_ne : (∃ z', A0 z' ≠ 0) ∨ (∃ z', B1 z' ≠ 0) := by
      by_contra h
      push Not at h
      have hcons : Fin.cons (z0 0) (Fin.tail z0) = z0 := Fin.cons_self_tail z0
      have hval := hlin (z0 0) (Fin.tail z0)
      rw [hcons, h.1 (Fin.tail z0), h.2 (Fin.tail z0), zero_mul, add_zero] at hval
      exact hz0 hval
    rcases isMultiaffine_bounded B0 (by linarith) hA0_ma with ⟨CA, hCA1, hCA⟩
    rcases isMultiaffine_bounded B0 (by linarith) hB1_ma with ⟨CB, hCB1, hCB⟩
    set Cmax : ℝ := max CA CB
    have hCmax1 : 1 ≤ Cmax := le_trans hCA1 (le_max_left _ _)
    have hR_ub : ∀ ω', R ω' ≤ Cmax := fun ω' =>
      max_le (le_trans (hCA (eval' ω') (fun i => (hadm' i).2.1 (ω' i))) (le_max_left _ _))
        (le_trans (hCB (eval' ω') (fun i => (hadm' i).2.1 (ω' i))) (le_max_right _ _))
    have hR_ae_pos_and_int : (∀ᵐ ω' ∂μ', 0 < R ω') ∧ Integrable (fun ω' => Real.log (R ω')) μ' := by
      have helper : ∀ (Q : (Fin M → ℂ) → ℂ), IsMultiaffine Q → (∃ z', Q z' ≠ 0) →
          (∀ ω', ‖Q (eval' ω')‖ ≤ R ω') →
          (∀ᵐ ω' ∂μ', 0 < R ω') ∧ Integrable (fun ω' => Real.log (R ω')) μ' := by
        intro Q hQ_ma hQ_ne hQ_le
        have hih := multiaffine_pi_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
          Q hQ_ma hQ_ne ξ' hadm'
        have hR_pos : ∀ᵐ ω' ∂μ', 0 < R ω' := by
          filter_upwards [hih.1] with ω' hne
          exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (hQ_le ω')
        refine ⟨hR_pos, ?_⟩
        refine Integrable.mono' (hih.2.abs.add (integrable_const (Real.log Cmax)))
          (Real.measurable_log.comp hR_meas).aestronglyMeasurable ?_
        filter_upwards [hih.1] with ω' hne
        have hQpos : 0 < ‖Q (eval' ω')‖ := norm_pos_iff.mpr hne
        have hRpos : 0 < R ω' := lt_of_lt_of_le hQpos (hQ_le ω')
        rw [Real.norm_eq_abs, abs_le]
        dsimp only [Pi.add_apply]
        have hlo : Real.log ‖Q (eval' ω')‖ ≤ Real.log (R ω') := Real.log_le_log hQpos (hQ_le ω')
        have hhi : Real.log (R ω') ≤ Real.log Cmax := Real.log_le_log hRpos (hR_ub ω')
        have hlogC_nn : 0 ≤ Real.log Cmax := Real.log_nonneg hCmax1
        have hneg : -|Real.log ‖Q (eval' ω')‖| ≤ Real.log ‖Q (eval' ω')‖ := neg_abs_le _
        have habs_nn : 0 ≤ |Real.log ‖Q (eval' ω')‖| := abs_nonneg _
        constructor <;> linarith
      rcases hAB_ne with hA | hB
      · exact helper A0 hA0_ma hA (fun ω' => le_max_left _ _)
      · exact helper B1 hB1_ma hB (fun ω' => le_max_right _ _)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => Ω) 0
    have hmp : MeasurePreserving e μ (Pmeas.prod μ') :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => Pmeas) 0
    have he_symm_eval : ∀ (p : Ω × (Fin M → Ω)),
        P (fun i => ξ i (e.symm p i)) = A0 (eval' p.2) + B1 (eval' p.2) * ξ 0 p.1 := by
      intro p
      have hvec : (fun i : Fin (M + 1) => ξ i (e.symm p i)) = Fin.cons (ξ 0 p.1) (eval' p.2) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [e, eval', ξ']
      rw [hvec, hlin]
    have hprod_meas : Measurable (fun p : Ω × (Fin M → Ω) => A0 (eval' p.2) + B1 (eval' p.2) * ξ 0 p.1) :=
      (hA0_meas.comp measurable_snd).add ((hB1_meas.comp measurable_snd).mul ((hadm 0).1.comp measurable_fst))
    have hprod_ae : ∀ᵐ p ∂(Pmeas.prod μ'), A0 (eval' p.2) + B1 (eval' p.2) * ξ 0 p.1 ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      let S0 : Set (Ω × (Fin M → Ω)) := {p | A0 (eval' p.2) + B1 (eval' p.2) * ξ 0 p.1 = 0}
      have hS0_meas : MeasurableSet S0 := measurableSet_eq_fun hprod_meas measurable_const
      have hlint0 : ∫⁻ p, S0.indicator (fun _ => (1 : ℝ≥0∞)) p ∂(Pmeas.prod μ') = 0 := by
        rw [lintegral_prod_symm _ (measurable_const.indicator hS0_meas).aemeasurable]
        refine lintegral_eq_zero_iff (by fun_prop) |>.mpr ?_
        filter_upwards [hR_ae_pos_and_int.1] with ω' hRpos
        let a : ℂ := A0 (eval' ω') / (R ω' : ℂ)
        let b : ℂ := B1 (eval' ω') / (R ω' : ℂ)
        have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hRpos
        have hae0 := (hK Pmeas (ξ 0) (hadm 0) a b hmax_ab).1
        refine lintegral_eq_zero_iff (by fun_prop) |>.mpr ?_
        filter_upwards [hae0] with ω0 hne0
        have hne_full : A0 (eval' ω') + B1 (eval' ω') * ξ 0 ω0 ≠ 0 := by
          intro h0
          apply hne0
          have hRne : (R ω' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
          dsimp only [a, b]
          rw [div_mul_eq_mul_div, ← add_div, h0, zero_div]
        simp [S0, hne_full]
      simpa [lintegral_indicator hS0_meas] using hlint0
    have hprod_int : Integrable (fun p : Ω × (Fin M → Ω) =>
        Real.log ‖A0 (eval' p.2) + B1 (eval' p.2) * ξ 0 p.1‖) (Pmeas.prod μ') := by
      refine ⟨(Real.measurable_log.comp hprod_meas.norm).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hmeas_enorm : Measurable (fun p : Ω × (Fin M → Ω) =>
          ‖Real.log ‖A0 (eval' p.2) + B1 (eval' p.2) * ξ 0 p.1‖‖ₑ) :=
        (Real.measurable_log.comp hprod_meas.norm).enorm
      rw [lintegral_prod_symm _ hmeas_enorm.aemeasurable]
      have hinner : ∀ᵐ ω' ∂μ',
          ∫⁻ ω0, ‖Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξ 0 ω0‖‖ₑ ∂Pmeas ≤
            ‖Real.log (R ω')‖ₑ + ENNReal.ofReal (s0⁻¹ * K_exp) := by
        filter_upwards [hR_ae_pos_and_int.1] with ω' hRpos
        let a : ℂ := A0 (eval' ω') / (R ω' : ℂ)
        let b : ℂ := B1 (eval' ω') / (R ω' : ℂ)
        have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hRpos
        have hmem := hK Pmeas (ξ 0) (hadm 0) a b hmax_ab
        have hpt : ∀ᵐ ω0 ∂Pmeas,
            ‖Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξ 0 ω0‖‖ₑ ≤
              ‖Real.log (R ω')‖ₑ + ‖Real.log ‖a + b * ξ 0 ω0‖‖ₑ := by
          filter_upwards [hmem.1] with ω0 hne0
          have hRne : (R ω' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
          have hfac : A0 (eval' ω') + B1 (eval' ω') * ξ 0 ω0 = (R ω' : ℂ) * (a + b * ξ 0 ω0) := by
            dsimp only [a, b]; field_simp [hRne]
          rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
            Real.log_mul hRpos.ne' (norm_ne_zero_iff.mpr hne0)]
          exact enorm_add_le _ _
        have hbd_ab := entrywise_abs_integral_log_le Pmeas hα (hK Pmeas (ξ 0) (hadm 0)) hmax_ab
        have hlint_ab : ∫⁻ ω0, ‖Real.log ‖a + b * ξ 0 ω0‖‖ₑ ∂Pmeas ≤ ENNReal.ofReal (s0⁻¹ * K_exp) := by
          have heq : (fun ω0 => ‖Real.log ‖a + b * ξ 0 ω0‖‖ₑ) =
              fun ω0 => ENNReal.ofReal |Real.log ‖a + b * ξ 0 ω0‖| := by
            ext ω0; rw [Real.enorm_eq_ofReal_abs]
          rw [heq, ← ofReal_integral_eq_lintegral_ofReal hmem.2.1.abs
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hbd_ab
        calc ∫⁻ ω0, ‖Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξ 0 ω0‖‖ₑ ∂Pmeas
            ≤ ∫⁻ ω0, (‖Real.log (R ω')‖ₑ + ‖Real.log ‖a + b * ξ 0 ω0‖‖ₑ) ∂Pmeas :=
              lintegral_mono_ae hpt
          _ = (∫⁻ _ω0, ‖Real.log (R ω')‖ₑ ∂Pmeas) +
                ∫⁻ ω0, ‖Real.log ‖a + b * ξ 0 ω0‖‖ₑ ∂Pmeas :=
              lintegral_add_left measurable_const _
          _ ≤ ‖Real.log (R ω')‖ₑ + ENNReal.ofReal (s0⁻¹ * K_exp) := by
              simp only [lintegral_const, measure_univ, mul_one]
              exact add_le_add_right hlint_ab _
      calc ∫⁻ ω', ∫⁻ ω0, ‖Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξ 0 ω0‖‖ₑ ∂Pmeas ∂μ'
          ≤ ∫⁻ ω', (‖Real.log (R ω')‖ₑ + ENNReal.ofReal (s0⁻¹ * K_exp)) ∂μ' :=
            lintegral_mono_ae hinner
        _ = (∫⁻ ω', ‖Real.log (R ω')‖ₑ ∂μ') + ENNReal.ofReal (s0⁻¹ * K_exp) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hR_ae_pos_and_int.2.2, ENNReal.ofReal_lt_top⟩
    have hcomp_ae : ∀ᵐ ωs ∂μ, P (fun i => ξ i (ωs i)) ≠ 0 := by
      have h1 := hmp.quasiMeasurePreserving.ae hprod_ae
      filter_upwards [h1] with ωs hωs
      rw [← he_symm_eval (e ωs)] at hωs
      simpa using hωs
    have hcomp_int : Integrable (fun ωs => Real.log ‖P (fun i => ξ i (ωs i))‖) μ := by
      have h1 := hmp.integrable_comp_of_integrable hprod_int
      convert h1 using 1
      ext ωs
      have := he_symm_eval (e ωs)
      simp [← this]
    exact ⟨hcomp_ae, hcomp_int⟩

/-- **Multiaffine induction** (paragraph after Lemma 7.2):
If `P : (Fin M → ℂ) → ℂ` is multiaffine and nonzero (`∃ z, P z ≠ 0`), and `ξ : Fin M → Ω → ℂ`
are independent admissible entries, then `P (fun i => ξ i sample) ≠ 0` a.s. and
`sample ↦ Real.log ‖P (fun i => ξ i sample)‖` is integrable. -/
theorem multiaffine_ae_ne_zero_and_integrable_log {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (B0 C0 α : ℝ) (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α)
    (P : (Fin M → ℂ) → ℂ) (hP_ma : IsMultiaffine P) (hP_ne : ∃ z, P z ≠ 0)
    (ξ : Fin M → Ω → ℂ) (hind : iIndepFun ξ Pmeas)
    (hadm : ∀ i : Fin M, IsAdmissibleEntry Pmeas B0 C0 α (ξ i)) :
    (∀ᵐ sample ∂Pmeas, P (fun i => ξ i sample) ≠ 0) ∧
    Integrable (fun sample => Real.log ‖P (fun i => ξ i sample)‖) Pmeas := by
  have hpi := multiaffine_pi_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
    P hP_ma hP_ne ξ hadm
  have hmap := measure_map_indep_eq_pi Pmeas ξ hind (fun i => (hadm i).1)
  have hmeas_diag : Measurable (fun ω i => ξ i ω) := Measurable.of_eval fun i => (hadm i).1
  have hmeas_prod : Measurable (fun (ωs : Fin M → Ω) i => ξ i (ωs i)) :=
    Measurable.of_eval fun i => (hadm i).1.comp (measurable_pi_apply i)
  have hP_meas : Measurable P := (isMultiaffine_continuous hP_ma).measurable
  have hlogP_meas : Measurable (fun z : Fin M → ℂ => Real.log ‖P z‖) :=
    Real.measurable_log.comp hP_meas.norm
  constructor
  · have hS : MeasurableSet {z : Fin M → ℂ | P z ≠ 0} :=
      (measurableSet_eq_fun hP_meas measurable_const).compl
    have h1 : ∀ᵐ z ∂((Measure.pi fun _ : Fin M => Pmeas).map (fun ωs i => ξ i (ωs i))), P z ≠ 0 :=
      (ae_map_iff hmeas_prod.aemeasurable hS).mpr hpi.1
    rw [← hmap] at h1
    exact (ae_map_iff hmeas_diag.aemeasurable hS).mp h1
  · have h1 : Integrable (fun z : Fin M → ℂ => Real.log ‖P z‖)
        ((Measure.pi fun _ : Fin M => Pmeas).map (fun ωs i => ξ i (ωs i))) :=
      (integrable_map_measure hlogP_meas.aestronglyMeasurable hmeas_prod.aemeasurable).mpr hpi.2
    rw [← hmap] at h1
    exact (integrable_map_measure hlogP_meas.aestronglyMeasurable hmeas_diag.aemeasurable).mp h1

/-! ### Private Helpers for Lemma 7.3 -/

private lemma isMultiaffine_equiv {ι : Type*} [DecidableEq ι] {M : ℕ} (e : Fin M ≃ ι)
    {P : (ι → ℂ) → ℂ}
    (hP : ∀ (j : ι) (z : ι → ℂ), ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t) :
    IsMultiaffine (fun z : Fin M → ℂ => P (z ∘ e.symm)) := by
  intro j z
  rcases hP (e j) (z ∘ e.symm) with ⟨A0, B1, hab⟩
  refine ⟨A0, B1, fun t => ?_⟩
  have hupd : (Function.update z j t) ∘ e.symm = Function.update (z ∘ e.symm) (e j) t := by
    ext x
    by_cases hx : x = e j
    · subst hx; simp
    · have hne : e.symm x ≠ j := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
      simp [hx, hne]
  dsimp only
  rw [hupd, hab]

private lemma sum_alt_fin_succ {m : ℕ} (F : (Fin (m + 1) → ℂ) → ℂ) :
    ∑ s : Finset (Fin (m + 1)), ((-1 : ℂ) ^ ((m + 1) - s.card)) *
        F (fun i => if i ∈ s then (1 : ℂ) else 0) =
    ∑ s' : Finset (Fin m), ((-1 : ℂ) ^ (m - s'.card)) *
        (F (Fin.cons 1 (fun i => if i ∈ s' then (1 : ℂ) else 0)) -
         F (Fin.cons 0 (fun i => if i ∈ s' then (1 : ℂ) else 0))) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ s)]
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  have hmem_pre_erase : ∀ (s : Finset (Fin (m + 1))) (j : Fin m),
      j ∈ (s.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn ↔ j.succ ∈ s := by
    intro s j
    rw [Finset.mem_preimage, Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨Fin.succ_ne_zero j, h⟩⟩
  have hmem_pre : ∀ (s : Finset (Fin (m + 1))) (j : Fin m),
      j ∈ s.preimage Fin.succ (Fin.succ_injective m).injOn ↔ j.succ ∈ s := by
    intro s j; rw [Finset.mem_preimage]
  have h1 : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ s),
      ((-1 : ℂ) ^ ((m + 1) - s.card)) * F (fun i => if i ∈ s then (1 : ℂ) else 0) =
      ∑ s' : Finset (Fin m), ((-1 : ℂ) ^ (m - s'.card)) *
        F (Fin.cons 1 (fun i => if i ∈ s' then (1 : ℂ) else 0)) := by
    refine Finset.sum_bij'
      (fun s _ => (s.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn)
      (fun s' _ => insert 0 (s'.map emb))
      (fun _ _ => Finset.mem_univ _)
      (fun s' _ => by simp)
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        ext x; refine Fin.cases ?_ ?_ x
        · simp [hs]
        · intro j
          simp only [Finset.mem_insert, Finset.mem_map, emb, Function.Embedding.coeFn_mk,
            Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]
          exact hmem_pre_erase s j)
      (fun s' _ => by
        ext j
        rw [hmem_pre_erase]
        simp [emb])
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        let s' := (s.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn
        have hs_eq : s = insert 0 (s'.map emb) := by
          ext x; refine Fin.cases ?_ ?_ x
          · simp [hs]
          · intro j
            simp only [Finset.mem_insert, Finset.mem_map, emb, Function.Embedding.coeFn_mk,
              Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]
            exact (hmem_pre_erase s j).symm
        have h0not : (0 : Fin (m + 1)) ∉ s'.map emb := by simp [emb]
        have hcard : s.card = s'.card + 1 := by
          rw [hs_eq, Finset.card_insert_of_notMem h0not, Finset.card_map]
        have hfun : (fun i => if i ∈ s then (1 : ℂ) else 0) =
            Fin.cons 1 (fun i => if i ∈ s' then (1 : ℂ) else 0) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [hs]
          · intro j; simp [s']
        rw [hcard, Nat.add_sub_add_right, hfun])
  have h2 : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ s),
      ((-1 : ℂ) ^ ((m + 1) - s.card)) * F (fun i => if i ∈ s then (1 : ℂ) else 0) =
      ∑ s' : Finset (Fin m), -(((-1 : ℂ) ^ (m - s'.card)) *
        F (Fin.cons 0 (fun i => if i ∈ s' then (1 : ℂ) else 0))) := by
    refine Finset.sum_bij'
      (fun s _ => s.preimage Fin.succ (Fin.succ_injective m).injOn)
      (fun s' _ => s'.map emb)
      (fun _ _ => Finset.mem_univ _)
      (fun s' _ => by simp [emb])
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        ext x; refine Fin.cases ?_ ?_ x
        · simp [hs, emb]
        · intro j
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
          exact hmem_pre s j)
      (fun s' _ => by
        ext j
        rw [hmem_pre]
        simp [emb])
      (fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        let s' := s.preimage Fin.succ (Fin.succ_injective m).injOn
        have hs_eq : s = s'.map emb := by
          ext x; refine Fin.cases ?_ ?_ x
          · simp [hs, emb]
          · intro j
            simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
            exact (hmem_pre s j).symm
        have hcard : s.card = s'.card := by rw [hs_eq, Finset.card_map]
        have hle : s'.card ≤ m := by simpa using Finset.card_le_univ s'
        have hsub : (m + 1) - s'.card = (m - s'.card) + 1 := by omega
        have hfun : (fun i => if i ∈ s then (1 : ℂ) else 0) =
            Fin.cons 0 (fun i => if i ∈ s' then (1 : ℂ) else 0) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [hs]
          · intro j; simp [s']
        rw [hcard, hsub, pow_succ, hfun]
        ring)
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

private lemma matched_variable_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {B0 C0 α : ℝ} (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α)
    {K_exp : ℝ}
    (hK : ∀ (ξ : Ω → ℂ), IsAdmissibleEntry Pmeas B0 C0 α ξ →
      ∀ (A0 B1 : ℂ), max ‖A0‖ ‖B1‖ = 1 →
      (∀ᵐ sample ∂Pmeas, A0 + B1 * ξ sample ≠ 0) ∧
      Integrable (fun sample => Real.log ‖A0 + B1 * ξ sample‖) Pmeas ∧
      Integrable (fun sample => Real.exp ((min 1 (α / 2)) * |Real.log ‖A0 + B1 * ξ sample‖|)) Pmeas ∧
      (∫ sample, Real.exp ((min 1 (α / 2)) * |Real.log ‖A0 + B1 * ξ sample‖|) ∂Pmeas) ≤ K_exp) :
    ∀ {M_match M_unm : ℕ}
      (P : (Fin M_match ⊕ Fin M_unm → ℂ) → ℂ)
      (Q : (Fin M_unm → ℂ) → ℂ)
      (ξ : Fin M_match ⊕ Fin M_unm → Ω → ℂ),
      (∀ (j : Fin M_match ⊕ Fin M_unm) (z : Fin M_match ⊕ Fin M_unm → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t) →
      IsMultiaffine Q →
      (∀ u : Fin M_unm → ℂ,
        Q u = ∑ s : Finset (Fin M_match),
          ((-1 : ℂ) ^ (M_match - s.card)) *
            P (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)) →
      Q 0 ≠ 0 →
      (∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ i)) →
      (∫ ωu, Real.log ‖Q (fun j => ξ (Sum.inr j) (ωu j))‖ ∂(Measure.pi fun _ : Fin M_unm => Pmeas)) -
        ((min 1 (α / 2))⁻¹ * K_exp) * (M_match : ℝ) ≤
        ∫ ωs, Real.log ‖P (fun i => ξ i (ωs i))‖ ∂(Measure.pi fun _ : Fin M_match ⊕ Fin M_unm => Pmeas)
  | 0, M_unm, P, Q, ξ, _, _, hQ_eq, _, _ => by
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    let e0 : (Fin 0 ⊕ Fin M_unm) ≃ Fin M_unm := Equiv.emptySum (Fin 0) (Fin M_unm)
    let em : (Fin 0 ⊕ Fin M_unm → Ω) ≃ᵐ (Fin M_unm → Ω) :=
      MeasurableEquiv.piCongrLeft (fun _ => Ω) e0
    have hmp : MeasurePreserving em (Measure.pi fun _ : Fin 0 ⊕ Fin M_unm => Pmeas)
        (Measure.pi fun _ : Fin M_unm => Pmeas) := by
      refine ⟨em.measurable, ?_⟩
      simpa [em] using Measure.pi_map_piCongrLeft e0 (fun _ : Fin M_unm => Pmeas)
    have hQ_simp : ∀ u : Fin M_unm → ℂ, Q u = P (Sum.elim Fin.elim0 u) := by
      intro u
      rw [hQ_eq u]
      have hall : ∀ s : Finset (Fin 0), s = ∅ := Finset.eq_empty_of_isEmpty
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hall s
      rw [huniv, Finset.sum_singleton]
      simp only [Finset.card_empty, tsub_zero, pow_zero, one_mul]
      congr 1; ext x; cases x with
      | inl i => exact Fin.elim0 i
      | inr j => rfl
    rw [← hmp.integral_comp']
    apply le_of_eq
    congr 1; ext ωs
    rw [hQ_simp]
    congr 3; ext x; cases x with
    | inl i => exact Fin.elim0 i
    | inr j =>
      change ξ (Sum.inr j) (em ωs j) = ξ (Sum.inr j) (ωs (Sum.inr j))
      rw [piCongrLeft_const_apply]
      rfl
  | m + 1, M_unm, P, Q, ξ, hP_ma, hQ_ma, hQ_eq, hQ0, hadm => by
    set C_int : ℝ := (min 1 (α / 2))⁻¹ * K_exp
    let P0 : (Fin m ⊕ Fin M_unm → ℂ) → ℂ := fun v =>
      P (Sum.elim (Fin.cons 0 (v ∘ Sum.inl)) (v ∘ Sum.inr))
    let P' : (Fin m ⊕ Fin M_unm → ℂ) → ℂ := fun v =>
      P (Sum.elim (Fin.cons 1 (v ∘ Sum.inl)) (v ∘ Sum.inr)) - P0 v
    let ξ' : Fin m ⊕ Fin M_unm → Ω → ℂ := Sum.elim (fun i => ξ (Sum.inl i.succ)) (fun j => ξ (Sum.inr j))
    have hadm' : ∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ' i) := fun i => by
      cases i <;> simp [ξ', hadm]
    have hlin : ∀ (t : ℂ) (v : Fin m ⊕ Fin M_unm → ℂ),
        P (Sum.elim (Fin.cons t (v ∘ Sum.inl)) (v ∘ Sum.inr)) = P0 v + P' v * t := by
      intro t v
      rcases hP_ma (Sum.inl 0) (Sum.elim (Fin.cons 0 (v ∘ Sum.inl)) (v ∘ Sum.inr)) with ⟨a, b, hab⟩
      have hupd : ∀ s : ℂ,
          Function.update (Sum.elim (Fin.cons 0 (v ∘ Sum.inl)) (v ∘ Sum.inr)) (Sum.inl 0) s =
          Sum.elim (Fin.cons s (v ∘ Sum.inl)) (v ∘ Sum.inr) := by
        intro s; ext x; cases x with
        | inl i => refine Fin.cases ?_ ?_ i <;> simp
        | inr j => simp
      have h0 := hab 0; rw [hupd 0, mul_zero, add_zero] at h0
      have h1 := hab 1; rw [hupd 1, mul_one] at h1
      have ht := hab t; rw [hupd t] at ht
      have hb : b = P' v := by dsimp only [P', P0]; rw [h1, h0]; ring
      rw [ht, ← h0, hb]
    have hma_const : ∀ c : ℂ, ∀ (j : Fin m ⊕ Fin M_unm) (v : Fin m ⊕ Fin M_unm → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ,
          P (Sum.elim (Fin.cons c ((Function.update v j t) ∘ Sum.inl))
            ((Function.update v j t) ∘ Sum.inr)) = A0 + B1 * t := by
      intro c j v
      let j' : Fin (m + 1) ⊕ Fin M_unm := Sum.map Fin.succ id j
      rcases hP_ma j' (Sum.elim (Fin.cons c (v ∘ Sum.inl)) (v ∘ Sum.inr)) with ⟨a, b, hab⟩
      refine ⟨a, b, fun t => ?_⟩
      have hupd : Sum.elim (Fin.cons c ((Function.update v j t) ∘ Sum.inl))
            ((Function.update v j t) ∘ Sum.inr) =
          Function.update (Sum.elim (Fin.cons c (v ∘ Sum.inl)) (v ∘ Sum.inr)) j' t := by
        ext x; cases j with
        | inl j0 =>
          cases x with
          | inl i =>
            refine Fin.cases ?_ ?_ i
            · simp [j']
            · intro l
              by_cases hlj : l = j0
              · subst hlj; simp [j']
              · simp [j', (Fin.succ_injective m).ne hlj]
          | inr k => simp [j']
        | inr j0 =>
          cases x with
          | inl i => refine Fin.cases ?_ ?_ i <;> simp [j']
          | inr k =>
            by_cases hkj : k = j0
            · subst hkj; simp [j']
            · simp [j', hkj]
      rw [hupd, hab]
    have hP'_ma : ∀ (j : Fin m ⊕ Fin M_unm) (v : Fin m ⊕ Fin M_unm → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ, P' (Function.update v j t) = A0 + B1 * t := by
      intro j v
      rcases hma_const 1 j v with ⟨a1, b1, h1⟩
      rcases hma_const 0 j v with ⟨a0, b0, h0⟩
      refine ⟨a1 - a0, b1 - b0, fun t => ?_⟩
      dsimp only [P', P0]; rw [h1 t, h0 t]; ring
    have hQ_eq' : ∀ u : Fin M_unm → ℂ,
        Q u = ∑ s' : Finset (Fin m), ((-1 : ℂ) ^ (m - s'.card)) *
          P' (Sum.elim (fun i => if i ∈ s' then (1 : ℂ) else 0) u) := by
      intro u
      rw [hQ_eq u]
      simpa [P', P0, Function.comp_def] using
        sum_alt_fin_succ (fun w : Fin (m + 1) → ℂ => P (Sum.elim w u))
    have hP'_ne : ∃ v, P' v ≠ 0 := by
      by_contra h
      push Not at h
      have h0 := hQ_eq' 0
      simp only [h, mul_zero, Finset.sum_const_zero] at h0
      exact hQ0 h0
    have hP_ne : ∃ z, P z ≠ 0 := by
      rcases hP'_ne with ⟨v, hv⟩
      by_contra h
      push Not at h
      apply hv
      dsimp only [P', P0]
      rw [h, h, sub_self]
    have hih := matched_variable_lower_bound Pmeas hB0 hC0 hα hK P' Q ξ' hP'_ma hQ_ma hQ_eq' hQ0 hadm'
    let eIdx : Fin (m + 1) ⊕ Fin M_unm ≃ Option (Fin m ⊕ Fin M_unm) :=
      { toFun := fun x => match x with
          | Sum.inl i => Fin.cases none (fun j => some (Sum.inl j)) i
          | Sum.inr k => some (Sum.inr k)
        invFun := fun o => match o with
          | none => Sum.inl 0
          | some (Sum.inl j) => Sum.inl j.succ
          | some (Sum.inr k) => Sum.inr k
        left_inv := fun x => by
          cases x with
          | inl i => refine Fin.cases ?_ ?_ i <;> simp
          | inr k => simp
        right_inv := fun o => by
          cases o with
          | none => simp
          | some y => cases y <;> simp }
    let eSplit : (Fin (m + 1) ⊕ Fin M_unm → Ω) ≃ᵐ (Fin m ⊕ Fin M_unm → Ω) × Ω :=
      (MeasurableEquiv.piCongrLeft (fun _ => Ω) eIdx).trans
        (MeasurableEquiv.piOptionEquivProd (fun _ => Ω))
    let μFull : Measure (Fin (m + 1) ⊕ Fin M_unm → Ω) :=
      Measure.pi (fun _ : Fin (m + 1) ⊕ Fin M_unm => Pmeas)
    let μ' : Measure (Fin m ⊕ Fin M_unm → Ω) :=
      Measure.pi (fun _ : Fin m ⊕ Fin M_unm => Pmeas)
    have hmp : MeasurePreserving eSplit μFull (μ'.prod Pmeas) := by
      have hmp1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Ω) eIdx) μFull
          (Measure.pi fun _ : Option (Fin m ⊕ Fin M_unm) => Pmeas) := by
        refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Ω) eIdx).measurable, ?_⟩
        simpa using Measure.pi_map_piCongrLeft eIdx (fun _ : Option (Fin m ⊕ Fin M_unm) => Pmeas)
      have hmp2_symm : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ => Ω)).symm
          (μ'.prod Pmeas) (Measure.pi fun _ : Option (Fin m ⊕ Fin M_unm) => Pmeas) :=
        ⟨(MeasurableEquiv.piOptionEquivProd (fun _ => Ω)).symm.measurable,
          Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin m ⊕ Fin M_unm) => Pmeas)⟩
      exact hmp2_symm.symm.comp hmp1
    have hP_int : Integrable (fun ωs => Real.log ‖P (fun i => ξ i (ωs i))‖) μFull := by
      let ef : Fin ((m + 1) + M_unm) ≃ Fin (m + 1) ⊕ Fin M_unm := finSumFinEquiv.symm
      let em : (Fin ((m + 1) + M_unm) → Ω) ≃ᵐ (Fin (m + 1) ⊕ Fin M_unm → Ω) :=
        MeasurableEquiv.piCongrLeft (fun _ => Ω) ef
      have hmpf : MeasurePreserving em (Measure.pi fun _ => Pmeas) μFull := by
        refine ⟨em.measurable, ?_⟩
        simpa [em] using Measure.pi_map_piCongrLeft ef (fun _ : Fin (m + 1) ⊕ Fin M_unm => Pmeas)
      have hres := multiaffine_pi_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
        (fun z => P (z ∘ ef.symm)) (isMultiaffine_equiv ef hP_ma)
        (by rcases hP_ne with ⟨z, hz⟩; exact ⟨z ∘ ef, by simpa [Function.comp_def] using hz⟩)
        (fun i => ξ (ef i)) (fun i => hadm (ef i))
      have hint_eq : (fun ωs => Real.log ‖P (fun i => ξ i (em ωs i))‖) =
          fun ωs => Real.log ‖P ((fun i => ξ (ef i) (ωs i)) ∘ ef.symm)‖ := by
        ext ωs; congr 3; ext x
        dsimp only [Function.comp_def, em]
        rw [piCongrLeft_const_apply, ef.apply_symm_apply]
      rw [← hmpf.integrable_comp_emb em.measurableEmbedding]
      simpa [Function.comp_def, hint_eq] using hres.2
    have hP'_ae_and_int : (∀ᵐ ω' ∂μ', P' (fun i => ξ' i (ω' i)) ≠ 0) ∧
        Integrable (fun ω' => Real.log ‖P' (fun i => ξ' i (ω' i))‖) μ' := by
      let ef : Fin (m + M_unm) ≃ Fin m ⊕ Fin M_unm := finSumFinEquiv.symm
      let em : (Fin (m + M_unm) → Ω) ≃ᵐ (Fin m ⊕ Fin M_unm → Ω) :=
        MeasurableEquiv.piCongrLeft (fun _ => Ω) ef
      have hmpf : MeasurePreserving em (Measure.pi fun _ => Pmeas) μ' := by
        refine ⟨em.measurable, ?_⟩
        simpa [em] using Measure.pi_map_piCongrLeft ef (fun _ : Fin m ⊕ Fin M_unm => Pmeas)
      have hres := multiaffine_pi_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
        (fun z => P' (z ∘ ef.symm)) (isMultiaffine_equiv ef hP'_ma)
        (by rcases hP'_ne with ⟨v, hv⟩; exact ⟨v ∘ ef, by simpa [Function.comp_def] using hv⟩)
        (fun i => ξ' (ef i)) (fun i => hadm' (ef i))
      have hcomp_eq : ∀ ωs : Fin (m + M_unm) → Ω,
          P' (fun i => ξ' i (em ωs i)) = P' ((fun i => ξ' (ef i) (ωs i)) ∘ ef.symm) := fun ωs => by
        congr 1; ext x
        dsimp only [Function.comp_def, em]
        rw [piCongrLeft_const_apply, ef.apply_symm_apply]
      constructor
      · have h1 := hmpf.symm.quasiMeasurePreserving.ae hres.1
        filter_upwards [h1] with ω' hω'
        rw [← hcomp_eq (em.symm ω')] at hω'
        simpa using hω'
      · rw [← hmpf.integrable_comp_emb em.measurableEmbedding]
        simpa [Function.comp_def, hcomp_eq] using hres.2
    have heSplit_eval : ∀ p : (Fin m ⊕ Fin M_unm → Ω) × Ω,
        P (fun i => ξ i (eSplit.symm p i)) =
        P0 (fun i => ξ' i (p.1 i)) + P' (fun i => ξ' i (p.1 i)) * ξ (Sum.inl 0) p.2 := by
      intro p
      have hvec : (fun i : Fin (m + 1) ⊕ Fin M_unm => ξ i (eSplit.symm p i)) =
          Sum.elim (Fin.cons (ξ (Sum.inl 0) p.2) ((fun i => ξ' i (p.1 i)) ∘ Sum.inl))
            ((fun i => ξ' i (p.1 i)) ∘ Sum.inr) := by
        ext x
        have he_x : eSplit.symm p x =
            (MeasurableEquiv.piOptionEquivProd (fun _ => Ω)).symm p (eIdx x) := rfl
        rw [he_x]
        cases x with
        | inl i =>
          refine Fin.cases ?_ ?_ i
          · change ξ (Sum.inl 0) ((MeasurableEquiv.piOptionEquivProd (fun _ => Ω)).symm p none) =
              ξ (Sum.inl 0) p.2
            rw [piOptionEquivProd_const_symm_none]
          · intro j
            change ξ (Sum.inl j.succ)
              ((MeasurableEquiv.piOptionEquivProd (fun _ => Ω)).symm p (some (Sum.inl j))) =
              ξ (Sum.inl j.succ) (p.1 (Sum.inl j))
            rw [piOptionEquivProd_const_symm_some]
        | inr k =>
          change ξ (Sum.inr k)
            ((MeasurableEquiv.piOptionEquivProd (fun _ => Ω)).symm p (some (Sum.inr k))) =
            ξ (Sum.inr k) (p.1 (Sum.inr k))
          rw [piOptionEquivProd_const_symm_some]
      rw [hvec, hlin]
    have hprod_int : Integrable (fun p : (Fin m ⊕ Fin M_unm → Ω) × Ω =>
        Real.log ‖P0 (fun i => ξ' i (p.1 i)) + P' (fun i => ξ' i (p.1 i)) * ξ (Sum.inl 0) p.2‖)
        (μ'.prod Pmeas) := by
      have h1 := hmp.symm.integrable_comp_of_integrable hP_int
      convert h1 using 1
      ext p; simp [← heSplit_eval p]
    have hstep : (∫ ω', Real.log ‖P' (fun i => ξ' i (ω' i))‖ ∂μ') - C_int ≤
        ∫ ωs, Real.log ‖P (fun i => ξ i (ωs i))‖ ∂μFull := by
      rw [← hmp.symm.integral_comp']
      have heq_f : (fun p : (Fin m ⊕ Fin M_unm → Ω) × Ω =>
          Real.log ‖P (fun i => ξ i (eSplit.symm p i))‖) =
          fun p => Real.log ‖P0 (fun i => ξ' i (p.1 i)) +
            P' (fun i => ξ' i (p.1 i)) * ξ (Sum.inl 0) p.2‖ := by
        ext p; rw [heSplit_eval]
      simp only [heq_f]
      rw [integral_prod _ hprod_int]
      have hae_lb : ∀ᵐ ω' ∂μ',
          Real.log ‖P' (fun i => ξ' i (ω' i))‖ - C_int ≤
            ∫ ω0, Real.log ‖P0 (fun i => ξ' i (ω' i)) +
              P' (fun i => ξ' i (ω' i)) * ξ (Sum.inl 0) ω0‖ ∂Pmeas := by
        filter_upwards [hP'_ae_and_int.1] with ω' hne'
        let u0 : ℂ := P0 (fun i => ξ' i (ω' i))
        let u1 : ℂ := P' (fun i => ξ' i (ω' i))
        let R : ℝ := max ‖u0‖ ‖u1‖
        have hu1_pos : 0 < ‖u1‖ := norm_pos_iff.mpr hne'
        have hR_pos : 0 < R := lt_of_lt_of_le hu1_pos (le_max_right _ _)
        let a : ℂ := u0 / (R : ℂ)
        let b : ℂ := u1 / (R : ℂ)
        have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hR_pos
        have hmem := hK (ξ (Sum.inl 0)) (hadm (Sum.inl 0)) a b hmax_ab
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
        have hcongr : (fun ω0 => Real.log ‖u0 + u1 * ξ (Sum.inl 0) ω0‖) =ᵐ[Pmeas]
            fun ω0 => Real.log R + Real.log ‖a + b * ξ (Sum.inl 0) ω0‖ := by
          filter_upwards [hmem.1] with ω0 hne0
          have hfac : u0 + u1 * ξ (Sum.inl 0) ω0 = (R : ℂ) * (a + b * ξ (Sum.inl 0) ω0) := by
            dsimp only [a, b]; field_simp [hRne]
          rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
            Real.log_mul hR_pos.ne' (norm_ne_zero_iff.mpr hne0)]
        rw [integral_congr_ae hcongr, integral_add (integrable_const _) hmem.2.1]
        simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
        have hbd := entrywise_abs_integral_log_le Pmeas hα
          (hK (ξ (Sum.inl 0)) (hadm (Sum.inl 0))) hmax_ab
        have habs : |∫ ω0, Real.log ‖a + b * ξ (Sum.inl 0) ω0‖ ∂Pmeas| ≤ C_int :=
          le_trans abs_integral_le_integral_abs hbd
        have hlogR : Real.log ‖u1‖ ≤ Real.log R := Real.log_le_log hu1_pos (le_max_right _ _)
        linarith [(abs_le.mp habs).1]
      have hmono : (∫ ω', (Real.log ‖P' (fun i => ξ' i (ω' i))‖ - C_int) ∂μ') ≤
          ∫ ω', (∫ ω0, Real.log ‖P0 (fun i => ξ' i (ω' i)) +
            P' (fun i => ξ' i (ω' i)) * ξ (Sum.inl 0) ω0‖ ∂Pmeas) ∂μ' :=
        integral_mono_ae (hP'_ae_and_int.2.sub (integrable_const C_int))
          hprod_int.integral_prod_left hae_lb
      rw [integral_sub hP'_ae_and_int.2 (integrable_const C_int)] at hmono
      simpa using hmono
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    dsimp only [μFull, μ'] at hstep
    have hih' : (∫ ωu, Real.log ‖Q (fun j => ξ (Sum.inr j) (ωu j))‖
          ∂(Measure.pi fun _ : Fin M_unm => Pmeas)) - C_int * (m : ℝ) ≤
        ∫ ω', Real.log ‖P' (fun i => ξ' i (ω' i))‖
          ∂(Measure.pi fun _ : Fin m ⊕ Fin M_unm => Pmeas) := by
      simpa [ξ', C_int] using hih
    linarith [hih', hstep]

private lemma jensen_poly_circle_lower_bound {M_unm : ℕ}
    (Q : (Fin M_unm → ℂ) → ℂ) (hQ_ma : IsMultiaffine Q) (hQ0 : Q 0 ≠ 0)
    (u : Fin M_unm → ℂ) :
    let g : ℂ → ℂ := fun ζ => Q (fun j => ζ * u j)
    CircleIntegrable (fun z : ℂ => Real.log ‖g z‖) 0 1 ∧
    Real.log ‖Q 0‖ ≤ (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖ := by
  intro g
  have hgan : AnalyticOnNhd ℂ g Set.univ := isMultiaffine_analytic_scale hQ_ma u
  have hgan_ball : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) |1|) :=
    hgan.mono (Set.subset_univ _)
  have hci : CircleIntegrable (fun z : ℂ => Real.log ‖g z‖) 0 1 :=
    (hgan.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  refine ⟨hci, ?_⟩
  have hg0_eq : g 0 = Q 0 := by
    dsimp only [g]; congr 1; ext j; simp
  have hg0 : g 0 ≠ 0 := by rw [hg0_eq]; exact hQ0
  have hj := AnalyticOnNhd.circleAverage_log_norm (c := 0) (R := 1) (f := g) one_ne_zero
    hgan_ball hg0
  have hsum_nn : 0 ≤ ∑ᶠ w,
      (MeromorphicOn.divisor g (Metric.closedBall 0 |1|) w : ℝ) *
        Real.log (1 * ‖(0 : ℂ) - w‖⁻¹) := by
    refine finsum_nonneg fun w => ?_
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) |1|
    · by_cases hw0 : w = 0
      · subst hw0
        have hd0 : MeromorphicOn.divisor g (Metric.closedBall 0 |1|) 0 = 0 := by
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hgan_ball (by simp),
            (hgan 0 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hg0]
          simp
        simp [hd0]
      · have hdiv_nn : 0 ≤ (MeromorphicOn.divisor g (Metric.closedBall 0 |1|) w : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgan_ball w
        have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hwnorm_le1 : ‖w‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hinv_ge1 : 1 ≤ 1 * ‖(0 : ℂ) - w‖⁻¹ := by
          rw [one_mul, zero_sub, norm_neg]
          exact (one_le_inv₀ hwnorm_pos).mpr hwnorm_le1
        exact mul_nonneg hdiv_nn (Real.log_nonneg hinv_ge1)
    · have hd0 : MeromorphicOn.divisor g (Metric.closedBall 0 |1|) w = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw
      simp [hd0]
  have hle : Real.log ‖g 0‖ ≤ Real.circleAverage (fun z => Real.log ‖g z‖) 0 1 := by
    rw [hj]; linarith
  have hca : Real.circleAverage (fun z => Real.log ‖g z‖) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖ := by
    rw [Real.circleAverage_def]
    simp only [smul_eq_mul, circleMap, zero_add, Complex.ofReal_one, one_mul, g]
    congr 2; ext τ; congr 3; ext j; rw [mul_comm (τ : ℂ) Complex.I]
  rw [← hca, ← hg0_eq]
  exact hle

private lemma rotation_telescope_bound {M_unm : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {B0 C0 α : ℝ} (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α)
    {ω : ℝ → ℝ}
    (hω : ∀ (ξ0 : Ω → ℂ), IsAdmissibleEntry Pmeas B0 C0 α ξ0 →
      ∀ (A0 B1 : ℂ), max ‖A0‖ ‖B1‖ = 1 → ∀ τ : ℝ,
        |(∫ sample, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * ξ0 sample‖ ∂Pmeas) -
         (∫ sample, Real.log ‖A0 + B1 * ξ0 sample‖ ∂Pmeas)| ≤ ω |τ|)
    (Q : (Fin M_unm → ℂ) → ℂ) (hQ_ma : IsMultiaffine Q) (hQ_ne : ∃ u, Q u ≠ 0)
    (ξu : Fin M_unm → Ω → ℂ) (hadm : ∀ j : Fin M_unm, IsAdmissibleEntry Pmeas B0 C0 α (ξu j))
    (τ : ℝ) :
    let μu := Measure.pi (fun _ : Fin M_unm => Pmeas)
    |(∫ ωs, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξu j (ωs j))‖ ∂μu) -
     (∫ ωs, Real.log ‖Q (fun j => ξu j (ωs j))‖ ∂μu)| ≤ (M_unm : ℝ) * ω |τ| := by
  intro μu
  have hphase_norm : ‖Complex.exp (Complex.I * (τ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
  cases M_unm with
  | zero =>
    have heq : (fun ωs : Fin 0 → Ω =>
        Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξu j (ωs j))‖) =
        fun ωs => Real.log ‖Q (fun j => ξu j (ωs j))‖ := by
      ext ωs; congr 3; ext j; exact Fin.elim0 j
    simp [heq]
  | succ m =>
    let g : ℕ → ℝ := fun k =>
      ∫ ωs, Real.log ‖Q (fun j =>
        (if j.1 < k then Complex.exp (Complex.I * (τ : ℂ)) else 1) * ξu j (ωs j))‖ ∂μu
    have hg0 : g 0 = ∫ ωs, Real.log ‖Q (fun j => ξu j (ωs j))‖ ∂μu := by
      simp [g]
    have hgm : g (m + 1) =
        ∫ ωs, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξu j (ωs j))‖ ∂μu := by
      simp only [g]
      congr 1; ext ωs; congr 3; ext j; simp [j.2]
    have hstep : ∀ k : ℕ, (hk : k < m + 1) → |g (k + 1) - g k| ≤ ω |τ| := by
      intro k hk
      let j0 : Fin (m + 1) := ⟨k, hk⟩
      let ξk : Fin (m + 1) → Ω → ℂ := fun j ω =>
        (if j.1 < k then Complex.exp (Complex.I * (τ : ℂ)) else 1) * ξu j ω
      let ξk1 : Fin (m + 1) → Ω → ℂ := fun j ω =>
        (if j.1 < k + 1 then Complex.exp (Complex.I * (τ : ℂ)) else 1) * ξu j ω
      have hadm_k : ∀ j, IsAdmissibleEntry Pmeas B0 C0 α (ξk j) := fun j => by
        dsimp only [ξk]; split_ifs
        · exact isAdmissibleEntry_const_mul (hadm j) hphase_norm
        · exact isAdmissibleEntry_const_mul (hadm j) norm_one
      have hadm_k1 : ∀ j, IsAdmissibleEntry Pmeas B0 C0 α (ξk1 j) := fun j => by
        dsimp only [ξk1]; split_ifs
        · exact isAdmissibleEntry_const_mul (hadm j) hphase_norm
        · exact isAdmissibleEntry_const_mul (hadm j) norm_one
      have hres_k := multiaffine_pi_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
        Q hQ_ma hQ_ne ξk hadm_k
      have hres_k1 := multiaffine_pi_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
        Q hQ_ma hQ_ne ξk1 hadm_k1
      have hsplit := isMultiaffine_insertNth hQ_ma j0
      let A0 : (Fin m → ℂ) → ℂ := fun z' => Q (Fin.insertNth (α := fun _ => ℂ) j0 0 z')
      let B1 : (Fin m → ℂ) → ℂ := fun z' =>
        Q (Fin.insertNth (α := fun _ => ℂ) j0 1 z') - Q (Fin.insertNth (α := fun _ => ℂ) j0 0 z')
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) j0
      let μ' : Measure (Fin m → Ω) := Measure.pi (fun _ : Fin m => Pmeas)
      have hmp : MeasurePreserving e μu (Pmeas.prod μ') :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => Pmeas) j0
      let eval' : (Fin m → Ω) → (Fin m → ℂ) := fun ω' l => ξk (j0.succAbove l) (ω' l)
      have heval_k : ∀ p : Ω × (Fin m → Ω),
          Q (fun j => ξk j (e.symm p j)) = A0 (eval' p.2) + B1 (eval' p.2) * ξu j0 p.1 := by
        intro p
        have hvec : (fun j => ξk j (e.symm p j)) =
            Fin.insertNth (α := fun _ => ℂ) j0 (ξu j0 p.1) (eval' p.2) := by
          ext j; refine Fin.succAboveCases j0 ?_ ?_ j
          · simp [e, ξk, j0]
          · intro l; simp [e, eval']
        rw [hvec, hsplit.1]
      have heval_k1 : ∀ p : Ω × (Fin m → Ω),
          Q (fun j => ξk1 j (e.symm p j)) =
          A0 (eval' p.2) + Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' p.2) * ξu j0 p.1 := by
        intro p
        have hvec : (fun j => ξk1 j (e.symm p j)) =
            Fin.insertNth (α := fun _ => ℂ) j0 (Complex.exp (Complex.I * (τ : ℂ)) * ξu j0 p.1) (eval' p.2) := by
          ext j; refine Fin.succAboveCases j0 ?_ ?_ j
          · simp [e, ξk1, j0]
          · intro l
            have hne : (j0.succAbove l).1 ≠ k := fun heq =>
              Fin.succAbove_ne j0 l (Fin.ext heq)
            have hiff : (j0.succAbove l).1 ≤ k ↔ (j0.succAbove l).1 < k := by omega
            simp [e, eval', ξk, ξk1, hiff]
        rw [hvec, hsplit.1]
        ring
      have hint_k : Integrable (fun p : Ω × (Fin m → Ω) =>
          Real.log ‖A0 (eval' p.2) + B1 (eval' p.2) * ξu j0 p.1‖) (Pmeas.prod μ') := by
        have h1 := hmp.symm.integrable_comp_of_integrable hres_k.2
        convert h1 using 1; ext p; simp [← heval_k p]
      have hint_k1 : Integrable (fun p : Ω × (Fin m → Ω) =>
          Real.log ‖A0 (eval' p.2) + Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' p.2) * ξu j0 p.1‖)
          (Pmeas.prod μ') := by
        have h1 := hmp.symm.integrable_comp_of_integrable hres_k1.2
        convert h1 using 1; ext p; simp [← heval_k1 p]
      have hae_Rpos : ∀ᵐ ω' ∂μ', 0 < max ‖A0 (eval' ω')‖ ‖B1 (eval' ω')‖ := by
        have hprod_ne : ∀ᵐ p ∂(Pmeas.prod μ'), A0 (eval' p.2) + B1 (eval' p.2) * ξu j0 p.1 ≠ 0 := by
          have h1 := hmp.symm.quasiMeasurePreserving.ae hres_k.1
          filter_upwards [h1] with p hp
          simpa [heval_k p] using hp
        let Zset : Set (Fin m → Ω) := {ω' | max ‖A0 (eval' ω')‖ ‖B1 (eval' ω')‖ = 0}
        have hsub : (Set.univ ×ˢ Zset) ⊆
            {p : Ω × (Fin m → Ω) | A0 (eval' p.2) + B1 (eval' p.2) * ξu j0 p.1 = 0} := by
          rintro ⟨w, ω'⟩ ⟨_, hω'⟩
          simp only [Zset, Set.mem_ofPred_eq] at hω' ⊢
          have hA0z : A0 (eval' ω') = 0 := norm_eq_zero.mp (le_antisymm (hω' ▸ le_max_left _ _) (norm_nonneg _))
          have hB1z : B1 (eval' ω') = 0 := norm_eq_zero.mp (le_antisymm (hω' ▸ le_max_right _ _) (norm_nonneg _))
          simp [hA0z, hB1z]
        have hZ0 : μ' Zset = 0 := by
          have hprod0 : (Pmeas.prod μ') (Set.univ ×ˢ Zset) = 0 := by
            refine le_antisymm ?_ bot_le
            calc (Pmeas.prod μ') (Set.univ ×ˢ Zset)
                ≤ (Pmeas.prod μ') {p | A0 (eval' p.2) + B1 (eval' p.2) * ξu j0 p.1 = 0} :=
                  measure_mono hsub
              _ = 0 := by simpa [ae_iff] using hprod_ne
          simpa [Measure.prod_prod, measure_univ] using hprod0
        rw [ae_iff]
        have hsub2 : {ω' | ¬(0 < max ‖A0 (eval' ω')‖ ‖B1 (eval' ω')‖)} ⊆ Zset := by
          intro ω' hω'
          simp only [Zset, Set.mem_ofPred_eq] at hω' ⊢
          exact le_antisymm (le_of_not_gt hω') (le_max_of_le_left (norm_nonneg _))
        exact le_antisymm (le_trans (measure_mono hsub2) hZ0.le) bot_le
      have hgk : g k = ∫ ω', ∫ w, Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξu j0 w‖ ∂Pmeas ∂μ' := by
        change ∫ ωs, Real.log ‖Q (fun j => ξk j (ωs j))‖ ∂μu = _
        rw [← hmp.symm.integral_comp']
        have hf_eq : (fun p : Ω × (Fin m → Ω) => Real.log ‖Q (fun j => ξk j (e.symm p j))‖) =
            fun p => Real.log ‖A0 (eval' p.2) + B1 (eval' p.2) * ξu j0 p.1‖ := by
          ext p; rw [heval_k]
        rw [hf_eq]
        exact integral_prod_symm _ hint_k
      have hgk1 : g (k + 1) = ∫ ω', ∫ w,
          Real.log ‖A0 (eval' ω') + Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' ω') * ξu j0 w‖
            ∂Pmeas ∂μ' := by
        change ∫ ωs, Real.log ‖Q (fun j => ξk1 j (ωs j))‖ ∂μu = _
        rw [← hmp.symm.integral_comp']
        have hf_eq : (fun p : Ω × (Fin m → Ω) => Real.log ‖Q (fun j => ξk1 j (e.symm p j))‖) =
            fun p => Real.log ‖A0 (eval' p.2) +
              Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' p.2) * ξu j0 p.1‖ := by
          ext p; rw [heval_k1]
        rw [hf_eq]
        exact integral_prod_symm _ hint_k1
      rw [hgk1, hgk, ← integral_sub hint_k1.integral_prod_right hint_k.integral_prod_right]
      calc |∫ ω', ((∫ w, Real.log ‖A0 (eval' ω') +
              Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' ω') * ξu j0 w‖ ∂Pmeas) -
            (∫ w, Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξu j0 w‖ ∂Pmeas)) ∂μ'|
          ≤ ∫ ω', |(∫ w, Real.log ‖A0 (eval' ω') +
              Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' ω') * ξu j0 w‖ ∂Pmeas) -
            (∫ w, Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξu j0 w‖ ∂Pmeas)| ∂μ' :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ω', ω |τ| ∂μ' := by
            refine integral_mono_ae (hint_k1.integral_prod_right.sub hint_k.integral_prod_right).abs
              (integrable_const _) ?_
            filter_upwards [hae_Rpos] with ω' hRpos
            let R : ℝ := max ‖A0 (eval' ω')‖ ‖B1 (eval' ω')‖
            let a : ℂ := A0 (eval' ω') / (R : ℂ)
            let b : ℂ := B1 (eval' ω') / (R : ℂ)
            have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
            have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hRpos
            have hmax_ab_rot : max ‖a‖ ‖Complex.exp (Complex.I * (τ : ℂ)) * b‖ = 1 := by
              rw [norm_mul, hphase_norm, one_mul]; exact hmax_ab
            rcases lemma_7_2_entrywise_exp_moment B0 C0 α hB0 hC0 hα with ⟨_, _, hK'⟩
            have hmem0 := hK' Pmeas (ξu j0) (hadm j0) a b hmax_ab
            have hmemτ := hK' Pmeas (ξu j0) (hadm j0) a (Complex.exp (Complex.I * (τ : ℂ)) * b) hmax_ab_rot
            have heq0 : ∫ w, Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξu j0 w‖ ∂Pmeas =
                Real.log R + ∫ w, Real.log ‖a + b * ξu j0 w‖ ∂Pmeas := by
              have hcongr : (fun w => Real.log ‖A0 (eval' ω') + B1 (eval' ω') * ξu j0 w‖) =ᵐ[Pmeas]
                  fun w => Real.log R + Real.log ‖a + b * ξu j0 w‖ := by
                filter_upwards [hmem0.1] with w hne0
                have hfac : A0 (eval' ω') + B1 (eval' ω') * ξu j0 w =
                    (R : ℂ) * (a + b * ξu j0 w) := by
                  dsimp only [a, b]; field_simp [hRne]
                rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
                  Real.log_mul hRpos.ne' (norm_ne_zero_iff.mpr hne0)]
              rw [integral_congr_ae hcongr, integral_add (integrable_const _) hmem0.2.1]
              simp
            have heqτ : ∫ w, Real.log ‖A0 (eval' ω') +
                  Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' ω') * ξu j0 w‖ ∂Pmeas =
                Real.log R + ∫ w, Real.log ‖a +
                  Complex.exp (Complex.I * (τ : ℂ)) * b * ξu j0 w‖ ∂Pmeas := by
              have hcongr : (fun w => Real.log ‖A0 (eval' ω') +
                    Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' ω') * ξu j0 w‖) =ᵐ[Pmeas]
                  fun w => Real.log R +
                    Real.log ‖a + Complex.exp (Complex.I * (τ : ℂ)) * b * ξu j0 w‖ := by
                filter_upwards [hmemτ.1] with w hne0
                have hfac : A0 (eval' ω') +
                      Complex.exp (Complex.I * (τ : ℂ)) * B1 (eval' ω') * ξu j0 w =
                    (R : ℂ) * (a + Complex.exp (Complex.I * (τ : ℂ)) * b * ξu j0 w) := by
                  dsimp only [a, b]; field_simp [hRne]
                rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
                  Real.log_mul hRpos.ne' (norm_ne_zero_iff.mpr hne0)]
              rw [integral_congr_ae hcongr, integral_add (integrable_const _) hmemτ.2.1]
              simp
            rw [heqτ, heq0, add_sub_add_left_eq_sub]
            exact hω (ξu j0) (hadm j0) a b hmax_ab τ
        _ = ω |τ| := by simp
    rw [← hgm, ← hg0]
    have htele : g (m + 1) - g 0 = ∑ k ∈ Finset.range (m + 1), (g (k + 1) - g k) :=
      (Finset.sum_range_sub g (m + 1)).symm
    rw [htele]
    calc |∑ k ∈ Finset.range (m + 1), (g (k + 1) - g k)|
        ≤ ∑ k ∈ Finset.range (m + 1), |g (k + 1) - g k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (m + 1), ω |τ| :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = ((m + 1 : ℕ) : ℝ) * ω |τ| := by simp

/-- **Lemma 7.3** (Common-phase rotation lower bound on `𝔼 log ‖P(ξ)‖`):
Let `P` be a multiaffine polynomial in `M_match + M_unm` independent admissible entries
`(ξ_m, ξ_u)`, and let `Q : (Fin M_unm → ℂ) → ℂ` be the coefficient of `∏_{i < M_match} z_i`
in `P` (obtained by taking the linear coefficient in each matched variable). Assume `Q 0 ≠ 0`,
`M_unm ≤ C_deg * N` (`N ≥ 1`), and `sup_{‖z‖ ≤ B0} log ‖Q z‖ ≤ U_Q`. Then there exist constants
`C_int ≥ 0` and modulus `ω_rot` (`Tendsto ω_rot (nhds 0) (nhds 0)`), depending ONLY on
`(B0, C0, α, C_deg)`, such that:
1. `∫ log ‖P(ξ)‖ ≥ ∫ log ‖Q(ξ_u)‖ - C_int * M_match`,
2. For `f(τ) := N⁻¹ ∫ log ‖Q(e^{iτ} ξ_u)‖`, `f` is `IntervalIntegrable` on `[0, 2π]`,
   `N⁻¹ log ‖Q 0‖ ≤ (2π)⁻¹ ∫_0^{2π} f(τ) dτ`, `∀ τ, f τ ≤ N⁻¹ U_Q`, and
   `∀ τ, |f τ - f 0| ≤ ω_rot |τ|`. -/
theorem lemma_7_3_common_phase_rotation (B0 C0 α C_deg : ℝ)
    (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α) (_hCdeg : 0 < C_deg) :
    ∃ (C_int : ℝ) (ω_rot : ℝ → ℝ), 0 ≤ C_int ∧ Tendsto ω_rot (nhds 0) (nhds 0) ∧
      ∀ {M_match M_unm N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (P : (Fin M_match ⊕ Fin M_unm → ℂ) → ℂ)
        (Q : (Fin M_unm → ℂ) → ℂ)
        (ξ : Fin M_match ⊕ Fin M_unm → Ω → ℂ),
        1 ≤ N → (M_unm : ℝ) ≤ C_deg * (N : ℝ) →
        (∀ (j : Fin M_match ⊕ Fin M_unm) (z : Fin M_match ⊕ Fin M_unm → ℂ),
          ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t) →
        IsMultiaffine Q →
        (∀ u : Fin M_unm → ℂ,
          Q u = ∑ s : Finset (Fin M_match),
            ((-1 : ℂ) ^ (M_match - s.card)) *
              P (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)) →
        Q 0 ≠ 0 →
        iIndepFun ξ Pmeas →
        (∀ i, IsAdmissibleEntry Pmeas B0 C0 α (ξ i)) →
        ∀ U_Q : ℝ, (∀ u : Fin M_unm → ℂ, (∀ j, ‖u j‖ ≤ B0) → Q u ≠ 0 → Real.log ‖Q u‖ ≤ U_Q) →
        let f : ℝ → ℝ := fun τ =>
          (N : ℝ)⁻¹ * ∫ sample,
            Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) sample)‖ ∂Pmeas
        (∫ sample, Real.log ‖Q (fun j => ξ (Sum.inr j) sample)‖ ∂Pmeas) -
          C_int * (M_match : ℝ) ≤
          (∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas) ∧
        IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) ∧
        (N : ℝ)⁻¹ * Real.log ‖Q 0‖ ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) / (2 * Real.pi) ∧
        (∀ τ : ℝ, f τ ≤ (N : ℝ)⁻¹ * U_Q) ∧
        (∀ τ : ℝ, |f τ - f 0| ≤ ω_rot |τ|) := by
  set s0 : ℝ := min 1 (α / 2)
  have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
  rcases lemma_7_2_entrywise_exp_moment B0 C0 α hB0 hC0 hα with ⟨K_exp, hK_pos, hK⟩
  rcases lemma_7_2_rotation_continuity B0 C0 α hB0 hC0 hα with ⟨ω, hω_tendsto, hω⟩
  set C_int : ℝ := s0⁻¹ * K_exp
  let ω_rot : ℝ → ℝ := fun r => C_deg * max 0 (ω r)
  have hC_int_nn : 0 ≤ C_int := by positivity
  have hω_rot_tendsto : Tendsto ω_rot (nhds 0) (nhds 0) := by
    have hmax : Tendsto (fun r => max (0 : ℝ) (ω r)) (nhds 0) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hω_tendsto
    simpa [ω_rot] using hmax.const_mul C_deg
  refine ⟨C_int, ω_rot, hC_int_nn, hω_rot_tendsto, ?_⟩
  intro M_match M_unm N Ω _ Pmeas _ P Q ξ hN1 hMunm hP_ma hQ_ma hQ_eq hQ0 hind hadm U_Q hUQ f
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
  have hind_u : iIndepFun (fun j : Fin M_unm => ξ (Sum.inr j)) Pmeas :=
    hind.precomp Sum.inr_injective
  have hadm_u : ∀ j : Fin M_unm, IsAdmissibleEntry Pmeas B0 C0 α (ξ (Sum.inr j)) :=
    fun j => hadm (Sum.inr j)
  have hf_pi : ∀ τ : ℝ,
      (∫ sample, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) sample)‖ ∂Pmeas) =
      ∫ ωu, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) (ωu j))‖
        ∂(Measure.pi fun _ : Fin M_unm => Pmeas) := by
    intro τ
    have hmap_u := measure_map_indep_eq_pi Pmeas (fun j => ξ (Sum.inr j)) hind_u
      (fun j => (hadm_u j).1)
    have hmeas_diag : Measurable (fun ω (j : Fin M_unm) => ξ (Sum.inr j) ω) :=
      Measurable.of_eval fun j => (hadm_u j).1
    have hmeas_prod : Measurable (fun (ωu : Fin M_unm → Ω) j => ξ (Sum.inr j) (ωu j)) :=
      Measurable.of_eval fun j => (hadm_u j).1.comp (measurable_pi_apply j)
    let Gτ : (Fin M_unm → ℂ) → ℝ := fun u =>
      Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖
    have hGτ_meas : Measurable Gτ :=
      Real.measurable_log.comp
        ((isMultiaffine_continuous hQ_ma).measurable.comp
          (Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply j))).norm
    calc ∫ sample, Gτ (fun j => ξ (Sum.inr j) sample) ∂Pmeas
        = ∫ u, Gτ u ∂(Pmeas.map (fun ω j => ξ (Sum.inr j) ω)) :=
          (integral_map hmeas_diag.aemeasurable hGτ_meas.aestronglyMeasurable).symm
      _ = ∫ u, Gτ u ∂((Measure.pi fun _ : Fin M_unm => Pmeas).map (fun ωu j => ξ (Sum.inr j) (ωu j))) := by
          rw [hmap_u]
      _ = ∫ ωu, Gτ (fun j => ξ (Sum.inr j) (ωu j)) ∂(Measure.pi fun _ : Fin M_unm => Pmeas) :=
          integral_map hmeas_prod.aemeasurable hGτ_meas.aestronglyMeasurable
  have hconc1 : (∫ sample, Real.log ‖Q (fun j => ξ (Sum.inr j) sample)‖ ∂Pmeas) -
      C_int * (M_match : ℝ) ≤
      ∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas := by
    have hlb := matched_variable_lower_bound Pmeas hB0 hC0 hα (fun ξ0 h0 => hK Pmeas ξ0 h0)
      P Q ξ hP_ma hQ_ma hQ_eq hQ0 hadm
    have hQ_eq_int : (∫ sample, Real.log ‖Q (fun j => ξ (Sum.inr j) sample)‖ ∂Pmeas) =
        ∫ ωu, Real.log ‖Q (fun j => ξ (Sum.inr j) (ωu j))‖ ∂(Measure.pi fun _ : Fin M_unm => Pmeas) := by
      simpa using hf_pi 0
    have hP_eq_int : (∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas) =
        ∫ ωs, Real.log ‖P (fun i => ξ i (ωs i))‖ ∂(Measure.pi fun _ : Fin M_match ⊕ Fin M_unm => Pmeas) := by
      have hmap := measure_map_indep_eq_pi Pmeas ξ hind (fun i => (hadm i).1)
      have hmeas_diag : Measurable (fun ω i => ξ i ω) := Measurable.of_eval fun i => (hadm i).1
      have hmeas_prod : Measurable (fun (ωs : Fin M_match ⊕ Fin M_unm → Ω) i => ξ i (ωs i)) :=
        Measurable.of_eval fun i => (hadm i).1.comp (measurable_pi_apply i)
      let ef : Fin (M_match + M_unm) ≃ Fin M_match ⊕ Fin M_unm := finSumFinEquiv.symm
      have hP_cont : Continuous P := by
        have hc := isMultiaffine_continuous (isMultiaffine_equiv ef hP_ma)
        have heq : P = (fun z : Fin (M_match + M_unm) → ℂ => P (z ∘ ef.symm)) ∘ (fun w => w ∘ ef) := by
          ext w; simp [Function.comp_def]
        rw [heq]
        exact hc.comp (continuous_pi fun i => continuous_apply (ef i))
      have hGP_meas : Measurable (fun z : Fin M_match ⊕ Fin M_unm → ℂ => Real.log ‖P z‖) :=
        Real.measurable_log.comp hP_cont.measurable.norm
      calc ∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas
          = ∫ z, Real.log ‖P z‖ ∂(Pmeas.map (fun ω i => ξ i ω)) :=
            (integral_map hmeas_diag.aemeasurable hGP_meas.aestronglyMeasurable).symm
        _ = ∫ z, Real.log ‖P z‖ ∂((Measure.pi fun _ => Pmeas).map (fun ωs i => ξ i (ωs i))) := by
            rw [hmap]
        _ = ∫ ωs, Real.log ‖P (fun i => ξ i (ωs i))‖ ∂(Measure.pi fun _ => Pmeas) :=
            integral_map hmeas_prod.aemeasurable hGP_meas.aestronglyMeasurable
    rw [hQ_eq_int, hP_eq_int]
    exact hlb
  have hdiff_all : ∀ τ1 τ2 : ℝ, |f τ1 - f τ2| ≤ ω_rot |τ1 - τ2| := by
    intro τ1 τ2
    have hphase2 : ‖Complex.exp (Complex.I * (τ2 : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ2
    let ξ2 : Fin M_unm → Ω → ℂ := fun j ω => Complex.exp (Complex.I * (τ2 : ℂ)) * ξ (Sum.inr j) ω
    have hadm2 : ∀ j, IsAdmissibleEntry Pmeas B0 C0 α (ξ2 j) :=
      fun j => isAdmissibleEntry_const_mul (hadm_u j) hphase2
    have htele := rotation_telescope_bound Pmeas hB0 hC0 hα
      (fun ξ0 h0 => hω Pmeas ξ0 h0) Q hQ_ma ⟨0, hQ0⟩ ξ2 hadm2 (τ1 - τ2)
    have hshift : ∀ j ω,
        Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * ξ2 j ω =
        Complex.exp (Complex.I * (τ1 : ℂ)) * ξ (Sum.inr j) ω := by
      intro j ω
      dsimp only [ξ2]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hf12 : f τ1 - f τ2 = (N : ℝ)⁻¹ *
        ((∫ ωu, Real.log ‖Q (fun j => Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * ξ2 j (ωu j))‖
            ∂(Measure.pi fun _ : Fin M_unm => Pmeas)) -
         (∫ ωu, Real.log ‖Q (fun j => ξ2 j (ωu j))‖ ∂(Measure.pi fun _ : Fin M_unm => Pmeas))) := by
      dsimp only [f]
      rw [hf_pi τ1, hf_pi τ2, ← mul_sub]
      congr 2
      congr 1; ext ωu; congr 3; ext j; exact (hshift j (ωu j)).symm
    rw [hf12, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ *
          |(∫ ωu, Real.log ‖Q (fun j => Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * ξ2 j (ωu j))‖
              ∂(Measure.pi fun _ : Fin M_unm => Pmeas)) -
           (∫ ωu, Real.log ‖Q (fun j => ξ2 j (ωu j))‖ ∂(Measure.pi fun _ : Fin M_unm => Pmeas))|
        ≤ (N : ℝ)⁻¹ * ((M_unm : ℝ) * ω |τ1 - τ2|) := mul_le_mul_of_nonneg_left htele (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ((M_unm : ℝ) * max 0 (ω |τ1 - τ2|)) := by
          gcongr; exact le_max_right _ _
      _ = ((M_unm : ℝ) / (N : ℝ)) * max 0 (ω |τ1 - τ2|) := by ring
      _ ≤ C_deg * max 0 (ω |τ1 - τ2|) := by
          have hdiv : (M_unm : ℝ) / (N : ℝ) ≤ C_deg := by rw [div_le_iff₀ hN_pos]; exact hMunm
          exact mul_le_mul_of_nonneg_right hdiv (le_max_left _ _)
  have hconc5 : ∀ τ : ℝ, |f τ - f 0| ≤ ω_rot |τ| := fun τ => by
    simpa using hdiff_all τ 0
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hev := hω_rot_tendsto.eventually (gt_mem_nhds hε)
    rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hδ_mem⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hmem : |y - x| ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact lt_of_le_of_lt (hdiff_all y x) (hδ_mem hmem)
  have hconc2 : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) :=
    hf_cont.intervalIntegrable 0 (2 * Real.pi)
  have hconc4 : ∀ τ : ℝ, f τ ≤ (N : ℝ)⁻¹ * U_Q := by
    intro τ
    have hphase : ‖Complex.exp (Complex.I * (τ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
    let ξτ : Fin M_unm → Ω → ℂ := fun j ω => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) ω
    have hind_τ : iIndepFun ξτ Pmeas :=
      hind_u.comp (fun _ z => Complex.exp (Complex.I * (τ : ℂ)) * z)
        (fun _ => measurable_const.mul measurable_id)
    have hadm_τ : ∀ j, IsAdmissibleEntry Pmeas B0 C0 α (ξτ j) :=
      fun j => isAdmissibleEntry_const_mul (hadm_u j) hphase
    have hres := multiaffine_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
      Q hQ_ma ⟨0, hQ0⟩ ξτ hind_τ hadm_τ
    dsimp only [f]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle : ∫ sample, Real.log ‖Q (fun j => ξτ j sample)‖ ∂Pmeas ≤ ∫ _sample, U_Q ∂Pmeas := by
      refine integral_mono_ae hres.2 (integrable_const U_Q) ?_
      filter_upwards [hres.1] with sample hne
      exact hUQ (fun j => ξτ j sample) (fun j => (hadm_τ j).2.1 sample) hne
    simpa [ξτ] using hle
  have hconc3 : (N : ℝ)⁻¹ * Real.log ‖Q 0‖ ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) / (2 * Real.pi) := by
    set U_pos : ℝ := max 0 U_Q
    have hUQ_all : ∀ u : Fin M_unm → ℂ, (∀ j, ‖u j‖ ≤ B0) → Real.log ‖Q u‖ ≤ U_pos := by
      intro u hu
      by_cases h0 : Q u = 0
      · rw [h0, norm_zero, Real.log_zero]; exact le_max_left _ _
      · exact le_trans (hUQ u hu h0) (le_max_right _ _)
    let H : ℝ × Ω → ℝ := fun p =>
      U_pos - Real.log ‖Q (fun j => Complex.exp (Complex.I * (p.1 : ℂ)) * ξ (Sum.inr j) p.2)‖
    have hH_nn : ∀ p, 0 ≤ H p := fun p => by
      dsimp only [H]
      have hbd : ∀ j, ‖Complex.exp (Complex.I * (p.1 : ℂ)) * ξ (Sum.inr j) p.2‖ ≤ B0 := fun j => by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact (hadm_u j).2.1 p.2
      linarith [hUQ_all _ hbd]
    have hH_meas : Measurable H := by
      have harg : Measurable (fun p : ℝ × Ω =>
          fun j : Fin M_unm => Complex.exp (Complex.I * (p.1 : ℂ)) * ξ (Sum.inr j) p.2) :=
        Measurable.of_eval fun j =>
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
            ((hadm_u j).1.comp measurable_snd)
      exact measurable_const.sub
        (Real.measurable_log.comp ((isMultiaffine_continuous hQ_ma).measurable.comp harg).norm)
    let μθ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have htonelli : ∫⁻ τ, (∫⁻ sample, ENNReal.ofReal (H (τ, sample)) ∂Pmeas) ∂μθ =
        ∫⁻ sample, (∫⁻ τ, ENNReal.ofReal (H (τ, sample)) ∂μθ) ∂Pmeas :=
      lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hH_meas).aemeasurable
    have hlhs : ∫⁻ τ, (∫⁻ sample, ENNReal.ofReal (H (τ, sample)) ∂Pmeas) ∂μθ =
        ENNReal.ofReal (∫ τ in (0 : ℝ)..(2 * Real.pi), (U_pos - (N : ℝ) * f τ)) := by
      have hinner : ∀ τ : ℝ,
          ∫⁻ sample, ENNReal.ofReal (H (τ, sample)) ∂Pmeas =
            ENNReal.ofReal (U_pos - (N : ℝ) * f τ) := by
        intro τ
        have hphase : ‖Complex.exp (Complex.I * (τ : ℂ))‖ = 1 := by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
        let ξτ : Fin M_unm → Ω → ℂ := fun j ω => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) ω
        have hind_τ : iIndepFun ξτ Pmeas :=
          hind_u.comp (fun _ z => Complex.exp (Complex.I * (τ : ℂ)) * z)
            (fun _ => measurable_const.mul measurable_id)
        have hadm_τ : ∀ j, IsAdmissibleEntry Pmeas B0 C0 α (ξτ j) :=
          fun j => isAdmissibleEntry_const_mul (hadm_u j) hphase
        have hres := multiaffine_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
          Q hQ_ma ⟨0, hQ0⟩ ξτ hind_τ hadm_τ
        have hHint : Integrable (fun sample => H (τ, sample)) Pmeas :=
          (integrable_const U_pos).sub hres.2
        rw [← ofReal_integral_eq_lintegral_ofReal hHint (Filter.Eventually.of_forall fun sample => hH_nn (τ, sample))]
        congr 1
        dsimp only [H, f]
        rw [integral_sub (integrable_const U_pos) hres.2]
        simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, ξτ]
        rw [mul_inv_cancel_left₀ hN_pos.ne']
      simp_rw [hinner]
      have hcont_g : Continuous (fun τ => U_pos - (N : ℝ) * f τ) :=
        continuous_const.sub (continuous_const.mul hf_cont)
      have hint_g : Integrable (fun τ => U_pos - (N : ℝ) * f τ) μθ :=
        (hcont_g.intervalIntegrable 0 (2 * Real.pi)).1
      have hnn_g : ∀ τ, 0 ≤ U_pos - (N : ℝ) * f τ := fun τ => by
        have h1 : (N : ℝ) * f τ ≤ U_Q := calc
          (N : ℝ) * f τ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * U_Q) := mul_le_mul_of_nonneg_left (hconc4 τ) hN_pos.le
          _ = U_Q := mul_inv_cancel_left₀ hN_pos.ne' U_Q
        linarith [le_max_right (0 : ℝ) U_Q]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Filter.Eventually.of_forall hnn_g),
        intervalIntegral.integral_of_le h2pi_pos.le]
    have hrhs : ∫⁻ sample, (∫⁻ τ, ENNReal.ofReal (H (τ, sample)) ∂μθ) ∂Pmeas ≤
        ENNReal.ofReal (2 * Real.pi * (U_pos - Real.log ‖Q 0‖)) := by
      have hinner : ∀ sample : Ω,
          ∫⁻ τ, ENNReal.ofReal (H (τ, sample)) ∂μθ ≤
            ENNReal.ofReal (2 * Real.pi * (U_pos - Real.log ‖Q 0‖)) := by
        intro sample
        have hj := jensen_poly_circle_lower_bound Q hQ_ma hQ0 (fun j => ξ (Sum.inr j) sample)
        have hci : IntervalIntegrable
            (fun τ => Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) sample)‖)
            MeasureTheory.volume 0 (2 * Real.pi) := by
          have h1 := hj.1
          rw [CircleIntegrable] at h1
          convert h1 using 1
          ext τ; simp [circleMap, mul_comm (τ : ℂ) Complex.I]
        have hHint : Integrable (fun τ => H (τ, sample)) μθ :=
          ((intervalIntegrable_const (c := U_pos)).sub hci).1
        rw [← ofReal_integral_eq_lintegral_ofReal hHint
          (Filter.Eventually.of_forall fun τ => hH_nn (τ, sample)),
          ← intervalIntegral.integral_of_le h2pi_pos.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [H]
        rw [intervalIntegral.integral_sub intervalIntegrable_const hci,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hj2 : 2 * Real.pi * Real.log ‖Q 0‖ ≤
            ∫ τ in (0 : ℝ)..(2 * Real.pi),
              Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * ξ (Sum.inr j) sample)‖ := by
          have := mul_le_mul_of_nonneg_left hj.2 h2pi_pos.le
          rwa [mul_inv_cancel_left₀ h2pi_pos.ne'] at this
        linarith
      calc ∫⁻ sample, (∫⁻ τ, ENNReal.ofReal (H (τ, sample)) ∂μθ) ∂Pmeas
          ≤ ∫⁻ _sample, ENNReal.ofReal (2 * Real.pi * (U_pos - Real.log ‖Q 0‖)) ∂Pmeas :=
            lintegral_mono hinner
        _ = ENNReal.ofReal (2 * Real.pi * (U_pos - Real.log ‖Q 0‖)) := by simp
    have hcomb : ENNReal.ofReal (∫ τ in (0 : ℝ)..(2 * Real.pi), (U_pos - (N : ℝ) * f τ)) ≤
        ENNReal.ofReal (2 * Real.pi * (U_pos - Real.log ‖Q 0‖)) := by
      rw [← hlhs, htonelli]; exact hrhs
    have hnn_rhs : 0 ≤ 2 * Real.pi * (U_pos - Real.log ‖Q 0‖) := by
      have h0le : Real.log ‖Q 0‖ ≤ U_pos :=
        hUQ_all 0 (fun j => by simp; linarith)
      nlinarith
    have hineq := (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hcomb
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hconc2.const_mul (N : ℝ)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hineq
    have hmain : 2 * Real.pi * Real.log ‖Q 0‖ ≤ (N : ℝ) * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ := by
      linarith
    rw [le_div_iff₀ h2pi_pos]
    have := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hN_pos.le)
    calc (N : ℝ)⁻¹ * Real.log ‖Q 0‖ * (2 * Real.pi)
        = (N : ℝ)⁻¹ * (2 * Real.pi * Real.log ‖Q 0‖) := by ring
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) := this
      _ = ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ := inv_mul_cancel_left₀ hN_pos.ne' _
  exact ⟨hconc1, hconc2, hconc3, hconc4, hconc5⟩

/-! ### Private Helpers for Lemma 7.4 (Doob Martingale Concentration) -/

private lemma convexOn_exp_mul_abs {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun t : ℝ => Real.exp (c * |t|)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : c * |a * x + b * y| ≤ a * (c * |x|) + b * (c * |y|) := by
    calc c * |a * x + b * y|
        ≤ c * (|a * x| + |b * y|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hc
      _ = c * (a * |x| + b * |y|) := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * (c * |x|) + b * (c * |y|) := by ring
  calc Real.exp (c * |a * x + b * y|)
      ≤ Real.exp (a * (c * |x|) + b * (c * |y|)) := Real.exp_le_exp.mpr h1
    _ ≤ a * Real.exp (c * |x|) + b * Real.exp (c * |y|) :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma sq_half_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma single_step_mgf_bound {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {s0 K_exp s : ℝ} (hs0 : 0 < s0) (hK : 0 < K_exp) (hs : 0 < s) (hs_le : s ≤ s0 / 4)
    {Δ : Ω → ℝ} (hΔ_int : Integrable Δ Pmeas) (hΔ_zero : ∫ w, Δ w ∂Pmeas = 0)
    (hΔ_exp : ∫⁻ w, ENNReal.ofReal (Real.exp ((s0 / 2) * |Δ w|)) ∂Pmeas ≤ ENNReal.ofReal K_exp) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (-s * Δ w)) ∂Pmeas ≤
      ENNReal.ofReal (Real.exp (((32 / s0 ^ 2) * K_exp) * s ^ 2)) := by
  have hΔ_aem : AEMeasurable Δ Pmeas := hΔ_int.aemeasurable
  have hexp_aem : AEStronglyMeasurable (fun w => Real.exp ((s0 / 2) * |Δ w|)) Pmeas :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp_aemeasurable hΔ_aem
      |>.aestronglyMeasurable
  have hexp_int : Integrable (fun w => Real.exp ((s0 / 2) * |Δ w|)) Pmeas := by
    refine ⟨hexp_aem, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun w => ‖Real.exp ((s0 / 2) * |Δ w|)‖ₑ) =
        fun w => ENNReal.ofReal (Real.exp ((s0 / 2) * |Δ w|)) := by
      ext w; rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]
    exact lt_of_le_of_lt hΔ_exp ENNReal.ofReal_lt_top
  have hexp_le : ∫ w, Real.exp ((s0 / 2) * |Δ w|) ∂Pmeas ≤ K_exp := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp_aem]
    exact ENNReal.toReal_le_of_le_ofReal hK.le hΔ_exp
  have hpt : ∀ w, Real.exp (-s * Δ w) ≤
      1 - s * Δ w + (32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|) := by
    intro w
    have h1 := AmoebaRonkin.subexponential_martingale_tail_optimization.1 (-s * Δ w)
    have habs : |-s * Δ w| = s * |Δ w| := by
      rw [abs_mul, abs_neg, abs_of_pos hs]
    have hsq : (-s * Δ w) ^ 2 = s ^ 2 * |Δ w| ^ 2 := by
      rw [mul_pow, neg_sq, sq_abs]
    have hexp1 : Real.exp (s * |Δ w|) ≤ Real.exp ((s0 / 4) * |Δ w|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs_le (abs_nonneg _))
    have hexp2 : ((s0 / 4) * |Δ w|) ^ 2 / 2 ≤ Real.exp ((s0 / 4) * |Δ w|) :=
      sq_half_le_exp (by positivity)
    have hquad : (-s * Δ w) ^ 2 * Real.exp |-s * Δ w| ≤
        (32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|) := by
      rw [habs, hsq]
      have hid : s ^ 2 * |Δ w| ^ 2 = (32 / s0 ^ 2) * s ^ 2 * (((s0 / 4) * |Δ w|) ^ 2 / 2) := by
        field_simp [hs0.ne']; ring
      rw [hid, mul_assoc]
      calc (32 / s0 ^ 2) * s ^ 2 * ((((s0 / 4) * |Δ w|) ^ 2 / 2) * Real.exp (s * |Δ w|))
          ≤ (32 / s0 ^ 2) * s ^ 2 * (Real.exp ((s0 / 4) * |Δ w|) * Real.exp ((s0 / 4) * |Δ w|)) := by
            gcongr
        _ = (32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|) := by
            rw [← Real.exp_add]; congr 2; ring
    linarith
  have hmgf_aem : AEStronglyMeasurable (fun w => Real.exp (-s * Δ w)) Pmeas :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable hΔ_aem
      |>.aestronglyMeasurable
  have hdom_int : Integrable (fun w => 1 - s * Δ w + (32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|)) Pmeas :=
    ((integrable_const (1 : ℝ)).sub (hΔ_int.const_mul s)).add (hexp_int.const_mul ((32 / s0 ^ 2) * s ^ 2))
  have hmgf_int : Integrable (fun w => Real.exp (-s * Δ w)) Pmeas := by
    refine Integrable.mono' hdom_int hmgf_aem (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt w
  have hint_le : ∫ w, Real.exp (-s * Δ w) ∂Pmeas ≤ Real.exp (((32 / s0 ^ 2) * K_exp) * s ^ 2) := by
    have h1 : ∫ w, Real.exp (-s * Δ w) ∂Pmeas ≤
        ∫ w, (1 - s * Δ w + (32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|)) ∂Pmeas :=
      integral_mono hmgf_int hdom_int hpt
    have hadd : ∫ w, (1 - s * Δ w + (32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|)) ∂Pmeas =
        (∫ w, (1 - s * Δ w) ∂Pmeas) +
        ∫ w, ((32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|)) ∂Pmeas :=
      integral_add ((integrable_const (1 : ℝ)).sub (hΔ_int.const_mul s))
        (hexp_int.const_mul ((32 / s0 ^ 2) * s ^ 2))
    have hsub : ∫ w, (1 - s * Δ w) ∂Pmeas =
        (∫ _w, (1 : ℝ) ∂Pmeas) - ∫ w, (s * Δ w) ∂Pmeas :=
      integral_sub (integrable_const (1 : ℝ)) (hΔ_int.const_mul s)
    rw [hadd, hsub, integral_const_mul, integral_const_mul, hΔ_zero] at h1
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, mul_zero, sub_zero] at h1
    have h2 : 1 + (32 / s0 ^ 2) * s ^ 2 * ∫ w, Real.exp ((s0 / 2) * |Δ w|) ∂Pmeas ≤
        1 + ((32 / s0 ^ 2) * K_exp) * s ^ 2 := by
      have := mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ (32 / s0 ^ 2) * s ^ 2 by positivity)
      linarith
    have h3 : 1 + ((32 / s0 ^ 2) * K_exp) * s ^ 2 ≤ Real.exp (((32 / s0 ^ 2) * K_exp) * s ^ 2) := by
      linarith [Real.add_one_le_exp (((32 / s0 ^ 2) * K_exp) * s ^ 2)]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hmgf_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hint_le

private def splitFinEquiv {M : ℕ} (k : ℕ) (hk : k ≤ M) : Fin M ≃ Fin k ⊕ Fin (M - k) :=
  (finCongr (Nat.add_sub_of_le hk).symm).trans finSumFinEquiv.symm

private def splitPiEquiv {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (hk : k ≤ M) :
    (Fin M → Ω) ≃ᵐ (Fin k → Ω) × (Fin (M - k) → Ω) :=
  (MeasurableEquiv.piCongrLeft (fun _ => Ω) (splitFinEquiv k hk)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Ω))

private lemma splitPiEquiv_measurePreserving {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas] (k : ℕ) (hk : k ≤ M) :
    MeasurePreserving (splitPiEquiv (Ω := Ω) k hk)
      (Measure.pi fun _ : Fin M => Pmeas)
      ((Measure.pi fun _ : Fin k => Pmeas).prod (Measure.pi fun _ : Fin (M - k) => Pmeas)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Ω) (splitFinEquiv k hk))
      (Measure.pi fun _ : Fin M => Pmeas)
      (Measure.pi fun _ : Fin k ⊕ Fin (M - k) => Pmeas) := by
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Ω) (splitFinEquiv k hk)).measurable, ?_⟩
    simpa using Measure.pi_map_piCongrLeft (splitFinEquiv k hk) (fun _ : Fin k ⊕ Fin (M - k) => Pmeas)
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ => Ω))
      (Measure.pi fun _ : Fin k ⊕ Fin (M - k) => Pmeas)
      ((Measure.pi fun _ : Fin k => Pmeas).prod (Measure.pi fun _ : Fin (M - k) => Pmeas)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (M - k) => Pmeas)
  exact h2.comp h1

private lemma splitPiEquiv_symm_apply {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (k : ℕ) (hk : k ≤ M) (x : Fin k → Ω) (y : Fin (M - k) → Ω) (i : Fin M) :
    (splitPiEquiv (Ω := Ω) k hk).symm (x, y) i =
      if h : i.1 < k then x ⟨i.1, h⟩ else y ⟨i.1 - k, by omega⟩ := by
  have h1 : (splitPiEquiv (Ω := Ω) k hk).symm (x, y) i =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => Ω)).symm (x, y) (splitFinEquiv k hk i) := rfl
  rw [h1]
  by_cases h : i.1 < k
  · simp only [h, dite_true]
    have hfin : splitFinEquiv k hk i = Sum.inl ⟨i.1, h⟩ := by
      dsimp only [splitFinEquiv, Equiv.trans_apply]
      apply finSumFinEquiv.injective
      simp [finSumFinEquiv_apply_left, Fin.ext_iff]
    rw [hfin]; rfl
  · simp only [h, dite_false]
    have hfin : splitFinEquiv k hk i = Sum.inr ⟨i.1 - k, by omega⟩ := by
      dsimp only [splitFinEquiv, Equiv.trans_apply]
      apply finSumFinEquiv.injective
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.ext_iff, Fin.val_cast,
        Fin.val_natAdd, finCongr_apply]
      omega
    rw [hfin]; rfl

private lemma doob_resampling_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {r : ℕ} {s0 K_exp : ℝ} (hs0 : 0 < s0) (hK_pos : 0 < K_exp)
    {ξk : Ω → ℂ}
    (hK : ∀ (A0 B1 : ℂ), max ‖A0‖ ‖B1‖ = 1 →
      (∀ᵐ sample ∂Pmeas, A0 + B1 * ξk sample ≠ 0) ∧
      Integrable (fun sample => Real.log ‖A0 + B1 * ξk sample‖) Pmeas ∧
      Integrable (fun sample => Real.exp (s0 * |Real.log ‖A0 + B1 * ξk sample‖|)) Pmeas ∧
      (∫ sample, Real.exp (s0 * |Real.log ‖A0 + B1 * ξk sample‖|) ∂Pmeas) ≤ K_exp)
    {F : Ω → (Fin r → Ω) → ℝ}
    (hF_meas : Measurable (fun p : Ω × (Fin r → Ω) => F p.1 p.2))
    (hF_aff : ∀ᵐ y ∂(Measure.pi fun _ : Fin r => Pmeas),
      ∃ (u0 u1 : ℂ), 0 < max ‖u0‖ ‖u1‖ ∧ ∀ w : Ω, F w y = Real.log ‖u0 + u1 * ξk w‖) :
    let μr := Measure.pi (fun _ : Fin r => Pmeas)
    let ν := Pmeas.prod μr
    ∫⁻ w, (∫⁻ p, ENNReal.ofReal (Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) ∂ν) ∂Pmeas ≤
      ENNReal.ofReal K_exp := by
  intro μr ν
  have hD_meas : Measurable (fun q : Ω × (Ω × (Fin r → Ω)) =>
      ENNReal.ofReal (Real.exp ((s0 / 2) * |F q.1 q.2.2 - F q.2.1 q.2.2|))) := by
    have hF1 : Measurable (fun q : Ω × (Ω × (Fin r → Ω)) => F q.1 q.2.2) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hF2 : Measurable (fun q : Ω × (Ω × (Fin r → Ω)) => F q.2.1 q.2.2) :=
      hF_meas.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp (hF1.sub hF2))))
  have hswap :
      ∫⁻ w, (∫⁻ p, ENNReal.ofReal (Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) ∂ν) ∂Pmeas =
      ∫⁻ y, (∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((s0 / 2) * |F w y - F w' y|)) ∂Pmeas) ∂Pmeas) ∂μr := by
    rw [lintegral_lintegral_swap hD_meas.aemeasurable]
    have hmeas2 : Measurable (fun p : Ω × (Fin r → Ω) =>
        ∫⁻ w, ENNReal.ofReal (Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) ∂Pmeas) :=
      Measurable.lintegral_prod_left' hD_meas
    rw [lintegral_prod_symm _ hmeas2.aemeasurable]
    congr 1; ext y
    have hmeas3 : Measurable (fun p : Ω × Ω =>
        ENNReal.ofReal (Real.exp ((s0 / 2) * |F p.1 y - F p.2 y|))) :=
      hD_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact lintegral_lintegral_swap (hmeas3.comp measurable_swap).aemeasurable
  rw [hswap]
  have hinner_y : ∀ᵐ y ∂μr,
      ∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((s0 / 2) * |F w y - F w' y|)) ∂Pmeas) ∂Pmeas ≤
        ENNReal.ofReal K_exp := by
    filter_upwards [hF_aff] with y ⟨u0, u1, hRpos, hu⟩
    let R : ℝ := max ‖u0‖ ‖u1‖
    let a : ℂ := u0 / (R : ℂ)
    let b : ℂ := u1 / (R : ℂ)
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hRpos
    have hmem := hK a b hmax_ab
    let Y : Ω → ℝ := fun w => Real.log ‖a + b * ξk w‖
    have hFY : ∀ᵐ w ∂Pmeas, F w y = Real.log R + Y w := by
      filter_upwards [hmem.1] with w hne0
      rw [hu w]
      have hfac : u0 + u1 * ξk w = (R : ℂ) * (a + b * ξk w) := by
        dsimp only [a, b]; field_simp [hRne]
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
        Real.log_mul hRpos.ne' (norm_ne_zero_iff.mpr hne0)]
    have hpt_ww' : ∀ᵐ w ∂Pmeas, ∀ᵐ w' ∂Pmeas,
        ENNReal.ofReal (Real.exp ((s0 / 2) * |F w y - F w' y|)) ≤
          ENNReal.ofReal (Real.exp (s0 * |Y w|) / 2) +
          ENNReal.ofReal (Real.exp (s0 * |Y w'|) / 2) := by
      filter_upwards [hFY] with w hw
      filter_upwards [hFY] with w' hw'
      rw [hw, hw', add_sub_add_left_eq_sub, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have habs_le : |Y w - Y w'| ≤ |Y w| + |Y w'| := abs_sub _ _
      have hexp_le : Real.exp ((s0 / 2) * |Y w - Y w'|) ≤
          Real.exp ((s0 / 2) * |Y w|) * Real.exp ((s0 / 2) * |Y w'|) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le (by positivity))
      have hamgm : Real.exp ((s0 / 2) * |Y w|) * Real.exp ((s0 / 2) * |Y w'|) ≤
          Real.exp (s0 * |Y w|) / 2 + Real.exp (s0 * |Y w'|) / 2 := by
        have hsq1 : Real.exp ((s0 / 2) * |Y w|) ^ 2 = Real.exp (s0 * |Y w|) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hsq2 : Real.exp ((s0 / 2) * |Y w'|) ^ 2 = Real.exp (s0 * |Y w'|) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith [sq_nonneg (Real.exp ((s0 / 2) * |Y w|) - Real.exp ((s0 / 2) * |Y w'|))]
      exact le_trans hexp_le hamgm
    have hlint_Y : ∫⁻ w, ENNReal.ofReal (Real.exp (s0 * |Y w|) / 2) ∂Pmeas ≤
        ENNReal.ofReal (K_exp / 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hmem.2.2.1.div_const 2)
        (Filter.Eventually.of_forall fun _ => by positivity), integral_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmem.2.2.2 (by norm_num))
    calc ∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((s0 / 2) * |F w y - F w' y|)) ∂Pmeas) ∂Pmeas
        ≤ ∫⁻ w, (∫⁻ w', (ENNReal.ofReal (Real.exp (s0 * |Y w|) / 2) +
            ENNReal.ofReal (Real.exp (s0 * |Y w'|) / 2)) ∂Pmeas) ∂Pmeas := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt_ww'] with w hw
          exact lintegral_mono_ae hw
      _ = ∫⁻ w, (ENNReal.ofReal (Real.exp (s0 * |Y w|) / 2) +
            ∫⁻ w', ENNReal.ofReal (Real.exp (s0 * |Y w'|) / 2) ∂Pmeas) ∂Pmeas := by
          congr 1; ext w
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ = (∫⁻ w, ENNReal.ofReal (Real.exp (s0 * |Y w|) / 2) ∂Pmeas) +
            ∫⁻ w', ENNReal.ofReal (Real.exp (s0 * |Y w'|) / 2) ∂Pmeas := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (K_exp / 2) + ENNReal.ofReal (K_exp / 2) :=
          add_le_add hlint_Y hlint_Y
      _ = ENNReal.ofReal K_exp := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc ∫⁻ y, (∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((s0 / 2) * |F w y - F w' y|)) ∂Pmeas) ∂Pmeas) ∂μr
      ≤ ∫⁻ _y, ENNReal.ofReal K_exp ∂μr := lintegral_mono_ae hinner_y
    _ = ENNReal.ofReal K_exp := by simp

private lemma doob_jensen_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {r : ℕ} {s0 K_exp : ℝ} (hs0 : 0 < s0)
    {F : Ω → (Fin r → Ω) → ℝ}
    (hF_meas : Measurable (fun p : Ω × (Fin r → Ω) => F p.1 p.2))
    (hF_int : Integrable (fun p : Ω × (Fin r → Ω) => F p.1 p.2)
      (Pmeas.prod (Measure.pi fun _ : Fin r => Pmeas)))
    (hdouble_le :
      ∫⁻ w, (∫⁻ p, ENNReal.ofReal (Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|))
        ∂(Pmeas.prod (Measure.pi fun _ : Fin r => Pmeas))) ∂Pmeas ≤ ENNReal.ofReal K_exp) :
    let μr := Measure.pi (fun _ : Fin r => Pmeas)
    let Δ : Ω → ℝ := fun w => (∫ y, F w y ∂μr) - ∫ p, F p.1 p.2 ∂(Pmeas.prod μr)
    ∫⁻ w, ENNReal.ofReal (Real.exp ((s0 / 2) * |Δ w|)) ∂Pmeas ≤ ENNReal.ofReal K_exp := by
  intro μr Δ
  let ν : Measure (Ω × (Fin r → Ω)) := Pmeas.prod μr
  have hD_meas : Measurable (fun q : Ω × (Ω × (Fin r → Ω)) =>
      ENNReal.ofReal (Real.exp ((s0 / 2) * |F q.1 q.2.2 - F q.2.1 q.2.2|))) := by
    have hF1 : Measurable (fun q : Ω × (Ω × (Fin r → Ω)) => F q.1 q.2.2) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hF2 : Measurable (fun q : Ω × (Ω × (Fin r → Ω)) => F q.2.1 q.2.2) :=
      hF_meas.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp (hF1.sub hF2))))
  have hfin_ae : ∀ᵐ w ∂Pmeas,
      ∫⁻ p, ENNReal.ofReal (Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) ∂ν < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' hD_meas)
      (lt_of_le_of_lt hdouble_le ENNReal.ofReal_lt_top).ne
  have hjensen_ae : ∀ᵐ w ∂Pmeas,
      ENNReal.ofReal (Real.exp ((s0 / 2) * |Δ w|)) ≤
        ∫⁻ p, ENNReal.ofReal (Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) ∂ν := by
    filter_upwards [hF_int.prod_right_ae, hfin_ae] with w hw_int hw_fin
    have h1_int : Integrable (fun p : Ω × (Fin r → Ω) => F w p.2) ν :=
      hw_int.comp_snd (μ := Pmeas)
    have hdiff_int : Integrable (fun p : Ω × (Fin r → Ω) => F w p.2 - F p.1 p.2) ν :=
      h1_int.sub hF_int
    have hΔ_eq : Δ w = ∫ p, (F w p.2 - F p.1 p.2) ∂ν := by
      dsimp only [Δ, ν]
      rw [integral_sub h1_int hF_int]
      congr 1
      rw [integral_prod _ h1_int]
      simp
    have hexp_diff_meas : Measurable (fun p : Ω × (Fin r → Ω) =>
        Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) := by
      have h1 : Measurable (fun p : Ω × (Fin r → Ω) => F w p.2) :=
        hF_meas.comp (measurable_const.prodMk measurable_snd)
      exact Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp (h1.sub hF_meas)))
    have hexp_diff_int : Integrable (fun p : Ω × (Fin r → Ω) =>
        Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) ν := by
      refine ⟨hexp_diff_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun p : Ω × (Fin r → Ω) =>
          ‖Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)‖ₑ) =
          fun p => ENNReal.ofReal (Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|)) := by
        ext p; rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      rw [heq]; exact hw_fin
    have hj := (convexOn_exp_mul_abs (show 0 ≤ s0 / 2 by positivity)).map_integral_le
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      hdiff_int hexp_diff_int
    change Real.exp ((s0 / 2) * |∫ p, (F w p.2 - F p.1 p.2) ∂ν|) ≤
      ∫ p, Real.exp ((s0 / 2) * |F w p.2 - F p.1 p.2|) ∂ν at hj
    rw [← hΔ_eq] at hj
    rw [← ofReal_integral_eq_lintegral_ofReal hexp_diff_int
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hj
  exact le_trans (lintegral_mono_ae hjensen_ae) hdouble_le

private lemma doob_mgf_step {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {s0 K_exp s : ℝ} (hs0 : 0 < s0) (hK_pos : 0 < K_exp) (hs : 0 < s) (hs_le : s ≤ s0 / 4)
    (P : (Fin M → ℂ) → ℂ) (hP_ma : IsMultiaffine P)
    (ξ : Fin M → Ω → ℂ) (hξ_meas : ∀ i, Measurable (ξ i))
    (hK : ∀ (i : Fin M) (A0 B1 : ℂ), max ‖A0‖ ‖B1‖ = 1 →
      (∀ᵐ sample ∂Pmeas, A0 + B1 * ξ i sample ≠ 0) ∧
      Integrable (fun sample => Real.log ‖A0 + B1 * ξ i sample‖) Pmeas ∧
      Integrable (fun sample => Real.exp (s0 * |Real.log ‖A0 + B1 * ξ i sample‖|)) Pmeas ∧
      (∫ sample, Real.exp (s0 * |Real.log ‖A0 + B1 * ξ i sample‖|) ∂Pmeas) ≤ K_exp)
    (hG_ae : ∀ᵐ ωs ∂(Measure.pi fun _ : Fin M => Pmeas), P (fun i => ξ i (ωs i)) ≠ 0)
    (hG_int : Integrable (fun ωs => Real.log ‖P (fun i => ξ i (ωs i))‖)
      (Measure.pi fun _ : Fin M => Pmeas))
    (k : ℕ) (hk : k + 1 ≤ M) (E_G : ℝ) :
    let μ : (n : ℕ) → Measure (Fin n → Ω) := fun n => Measure.pi (fun _ : Fin n => Pmeas)
    let G : (Fin M → Ω) → ℝ := fun ωs => Real.log ‖P (fun i => ξ i (ωs i))‖
    let Hk : (Fin k → Ω) → ℝ := fun x =>
      ∫ y, G ((splitPiEquiv (Ω := Ω) k (Nat.le_of_succ_le hk)).symm (x, y)) ∂(μ (M - k))
    let Hk1 : (Fin (k + 1) → Ω) → ℝ := fun x =>
      ∫ y, G ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm (x, y)) ∂(μ (M - (k + 1)))
    ∫⁻ x', ENNReal.ofReal (Real.exp (-s * (Hk1 x' - E_G))) ∂(μ (k + 1)) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) ∂(μ k)) *
        ENNReal.ofReal (Real.exp (((32 / s0 ^ 2) * K_exp) * s ^ 2)) := by
  intro μ G Hk Hk1
  have hk' : k ≤ M := Nat.le_of_succ_le hk
  let r : ℕ := M - (k + 1)
  have hr_eq : M - k = r + 1 := by omega
  have hG_meas : Measurable G :=
    Real.measurable_log.comp
      ((isMultiaffine_continuous hP_ma).measurable.comp
        (Measurable.of_eval fun i => (hξ_meas i).comp (measurable_pi_apply i))).norm
  have hHk_meas : Measurable Hk := by
    have hsm : StronglyMeasurable (Function.uncurry fun (x : Fin k → Ω) (y : Fin (M - k) → Ω) =>
        G ((splitPiEquiv (Ω := Ω) k hk').symm (x, y))) :=
      (hG_meas.comp (splitPiEquiv (Ω := Ω) k hk').symm.measurable).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hHk1_meas : Measurable Hk1 := by
    have hsm : StronglyMeasurable (Function.uncurry fun (x : Fin (k + 1) → Ω) (y : Fin (M - (k + 1)) → Ω) =>
        G ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm (x, y))) :=
      (hG_meas.comp (splitPiEquiv (Ω := Ω) (k + 1) hk).symm.measurable).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  let eSnoc : (Fin (k + 1) → Ω) ≃ᵐ Ω × (Fin k → Ω) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ω) (Fin.last k)
  have hmp_snoc : MeasurePreserving eSnoc (μ (k + 1)) (Pmeas.prod (μ k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => Pmeas) (Fin.last k)
  let snoc : (Fin k → Ω) → Ω → (Fin (k + 1) → Ω) := fun x w => eSnoc.symm (w, x)
  have hsnoc_last : ∀ (x : Fin k → Ω) (w : Ω), snoc x w (Fin.last k) = w := fun x w => by
    simp [snoc, eSnoc]
  have hsnoc_cast : ∀ (x : Fin k → Ω) (w : Ω) (j : Fin k), snoc x w j.castSucc = x j := fun x w j => by
    have h1 : j.castSucc = (Fin.last k).succAbove j := (congrFun Fin.succAbove_last j).symm
    rw [h1]
    simp [snoc, eSnoc]
  let eTail : (Fin (M - k) → Ω) ≃ᵐ Ω × (Fin r → Ω) :=
    (MeasurableEquiv.piCongrLeft (fun _ => Ω) (finCongr hr_eq)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Ω) 0)
  have hmp_tail : MeasurePreserving eTail (μ (M - k)) (Pmeas.prod (μ r)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Ω) (finCongr hr_eq))
        (μ (M - k)) (μ (r + 1)) := by
      refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => Ω) (finCongr hr_eq)).measurable, ?_⟩
      simpa [μ] using Measure.pi_map_piCongrLeft (finCongr hr_eq) (fun _ : Fin (r + 1) => Pmeas)
    have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Ω) 0)
        (μ (r + 1)) (Pmeas.prod (μ r)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => Pmeas) 0
    exact h2.comp h1
  have heTail_symm_apply : ∀ (w : Ω) (y : Fin r → Ω) (j : Fin (M - k)),
      eTail.symm (w, y) j =
        Fin.cons (α := fun _ => Ω) w y (finCongr hr_eq j) := fun w y j => by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Ω) 0).symm (w, y) (finCongr hr_eq j) = _
    simp
  have hmerge_step : ∀ (x : Fin k → Ω) (w : Ω) (y : Fin r → Ω),
      (splitPiEquiv (Ω := Ω) (k + 1) hk).symm (snoc x w, y) =
      (splitPiEquiv (Ω := Ω) k hk').symm (x, eTail.symm (w, y)) := by
    intro x w y
    ext i
    rw [splitPiEquiv_symm_apply (k + 1) hk, splitPiEquiv_symm_apply k hk']
    by_cases hlt : i.1 < k
    · have hlt1 : i.1 < k + 1 := by omega
      simp only [hlt, hlt1, dite_true]
      have hc : (⟨i.1, hlt1⟩ : Fin (k + 1)) = (⟨i.1, hlt⟩ : Fin k).castSucc := rfl
      rw [hc, hsnoc_cast]
    · by_cases heq : i.1 = k
      · have hlt1 : i.1 < k + 1 := by omega
        simp only [hlt, hlt1, dite_true, dite_false]
        have hlast : (⟨i.1, hlt1⟩ : Fin (k + 1)) = Fin.last k := by ext; exact heq
        rw [hlast, hsnoc_last, heTail_symm_apply]
        have hzero : finCongr hr_eq ⟨i.1 - k, by omega⟩ = (0 : Fin (r + 1)) := by
          ext; simp [heq]
        rw [hzero]; rfl
      · have hnlt1 : ¬(i.1 < k + 1) := by omega
        simp only [hlt, hnlt1, dite_false]
        rw [heTail_symm_apply]
        have hsucc : finCongr hr_eq ⟨i.1 - k, by omega⟩ =
            Fin.succ ⟨i.1 - (k + 1), by omega⟩ := by
          ext; simp; omega
        rw [hsucc]; rfl
  let e3 : (Fin M → Ω) ≃ᵐ (Fin k → Ω) × (Ω × (Fin r → Ω)) :=
    (splitPiEquiv (Ω := Ω) k hk').trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) eTail)
  have hmp3 : MeasurePreserving e3 (μ M) ((μ k).prod (Pmeas.prod (μ r))) :=
    ((MeasurePreserving.id (μ k)).prod hmp_tail).comp (splitPiEquiv_measurePreserving Pmeas k hk')
  have he3_symm : ∀ (x : Fin k → Ω) (w : Ω) (y : Fin r → Ω),
      e3.symm (x, w, y) = (splitPiEquiv (Ω := Ω) (k + 1) hk).symm (snoc x w, y) := fun x w y =>
    (hmerge_step x w y).symm
  let F : (Fin k → Ω) → Ω → (Fin r → Ω) → ℝ :=
    fun x w y => G ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm (snoc x w, y))
  have hF_int_all : Integrable (fun q : (Fin k → Ω) × (Ω × (Fin r → Ω)) => F q.1 q.2.1 q.2.2)
      ((μ k).prod (Pmeas.prod (μ r))) := by
    have h1 := hmp3.symm.integrable_comp_of_integrable hG_int
    convert h1 using 1
    ext ⟨x, w, y⟩
    exact (congrArg G (he3_symm x w y)).symm
  let k0 : Fin M := ⟨k, hk⟩
  have hP_aff_k0 : ∀ (x : Fin k → Ω) (y : Fin r → Ω),
      ∃ (u0 u1 : ℂ), ∀ (w : Ω),
        P (fun i => ξ i ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm (snoc x w, y) i)) = u0 + u1 * ξ k0 w := by
    intro x y
    rcases nonempty_of_measure_ne_zero (by simp : Pmeas Set.univ ≠ 0) with ⟨w0, _⟩
    let zbase : Fin M → ℂ := fun i => ξ i ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm (snoc x w0, y) i)
    rcases hP_ma k0 zbase with ⟨u0, u1, hu⟩
    refine ⟨u0, u1, fun w => ?_⟩
    have hupd : (fun i => ξ i ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm (snoc x w, y) i)) =
        Function.update zbase k0 (ξ k0 w) := by
      ext i
      by_cases hik : i = k0
      · subst hik
        simp only [Function.update_self]
        rw [splitPiEquiv_symm_apply (k + 1) hk]
        have hlt1 : k0.1 < k + 1 := by simp [k0]
        simp only [hlt1, dite_true]
        have hlast : (⟨k0.1, hlt1⟩ : Fin (k + 1)) = Fin.last k := by ext; simp [k0]
        rw [hlast, hsnoc_last]
      · simp only [Function.update_of_ne hik, zbase]
        congr 1
        rw [splitPiEquiv_symm_apply (k + 1) hk, splitPiEquiv_symm_apply (k + 1) hk]
        by_cases hlt : i.1 < k + 1
        · simp only [hlt, dite_true]
          have hilt : i.1 < k := by
            have hne' : i.1 ≠ k := fun h => hik (Fin.ext h)
            omega
          have hc : (⟨i.1, hlt⟩ : Fin (k + 1)) = (⟨i.1, hilt⟩ : Fin k).castSucc := rfl
          rw [hc, hsnoc_cast, hsnoc_cast]
        · simp only [hlt, dite_false]
    rw [hupd, hu]
  have hae_P_ne : ∀ᵐ x ∂(μ k), ∀ᵐ y ∂(μ r),
      ∃ (u0 u1 : ℂ), (0 < max ‖u0‖ ‖u1‖) ∧
        ∀ (w : Ω), F x w y = Real.log ‖u0 + u1 * ξ k0 w‖ := by
    have h1 : ∀ᵐ q ∂((μ k).prod (Pmeas.prod (μ r))),
        P (fun i => ξ i ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm (snoc q.1 q.2.1, q.2.2) i)) ≠ 0 := by
      have ha := hmp3.symm.quasiMeasurePreserving.ae hG_ae
      filter_upwards [ha] with ⟨x, w, y⟩ hne
      rw [he3_symm x w y] at hne
      exact hne
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [h2] with x hx
    have hswap_mp : MeasurePreserving Prod.swap ((μ r).prod Pmeas) (Pmeas.prod (μ r)) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    have h3 := Measure.ae_ae_of_ae_prod (hswap_mp.quasiMeasurePreserving.ae hx)
    filter_upwards [h3] with y hy
    rcases hP_aff_k0 x y with ⟨u0, u1, hu⟩
    refine ⟨u0, u1, ?_, fun w => by dsimp only [F, G]; rw [hu w]⟩
    rcases hy.exists with ⟨w, hw⟩
    simp only [Prod.swap_prod_mk] at hw
    rw [hu w] at hw
    by_contra hmax0
    push Not at hmax0
    have h0 : max ‖u0‖ ‖u1‖ = 0 := le_antisymm hmax0 (le_max_of_le_left (norm_nonneg _))
    have hu0 : u0 = 0 := norm_eq_zero.mp (le_antisymm (h0 ▸ le_max_left _ _) (norm_nonneg _))
    have hu1 : u1 = 0 := norm_eq_zero.mp (le_antisymm (h0 ▸ le_max_right _ _) (norm_nonneg _))
    exact hw (by simp [hu0, hu1])
  have hae_step_mgf : ∀ᵐ x ∂(μ k),
      ∫⁻ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - Hk x))) ∂Pmeas ≤
        ENNReal.ofReal (Real.exp (((32 / s0 ^ 2) * K_exp) * s ^ 2)) := by
    filter_upwards [hF_int_all.prod_right_ae, hae_P_ne] with x hx_int hx_ne
    let ν : Measure (Ω × (Fin r → Ω)) := Pmeas.prod (μ r)
    let Δ : Ω → ℝ := fun w => Hk1 (snoc x w) - Hk x
    have hH_x_eq : Hk x = ∫ p, F x p.1 p.2 ∂ν := by
      dsimp only [Hk, ν]
      rw [← hmp_tail.symm.integral_comp']
      congr 1; ext ⟨w, y⟩; exact (congrArg G (hmerge_step x w y)).symm
    have hH1_int : Integrable (fun w => Hk1 (snoc x w)) Pmeas :=
      hx_int.integral_prod_left
    have hΔ_int : Integrable Δ Pmeas := hH1_int.sub (integrable_const _)
    have hΔ_zero : ∫ w, Δ w ∂Pmeas = 0 := by
      dsimp only [Δ]
      rw [integral_sub hH1_int (integrable_const _)]
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
      rw [hH_x_eq, ← integral_prod _ hx_int]
      exact sub_self _
    have hFx_meas : Measurable (fun p : Ω × (Fin r → Ω) => F x p.1 p.2) :=
      hG_meas.comp ((splitPiEquiv (Ω := Ω) (k + 1) hk).symm.measurable.comp
        ((eSnoc.symm.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))
    have hdouble_le :
        ∫⁻ w, (∫⁻ p, ENNReal.ofReal (Real.exp ((s0 / 2) * |F x w p.2 - F x p.1 p.2|)) ∂ν) ∂Pmeas ≤
          ENNReal.ofReal K_exp :=
      doob_resampling_exp_bound Pmeas hs0 hK_pos (hK k0) hFx_meas hx_ne
    have hΔ_exp : ∫⁻ w, ENNReal.ofReal (Real.exp ((s0 / 2) * |Δ w|)) ∂Pmeas ≤ ENNReal.ofReal K_exp := by
      have hΔ_eq_fun : Δ = fun w => (∫ y, F x w y ∂(μ r)) - ∫ p, F x p.1 p.2 ∂ν := by
        ext w; dsimp only [Δ, Hk1, F]; rw [hH_x_eq]
      rw [hΔ_eq_fun]
      exact doob_jensen_exp_bound Pmeas hs0 hFx_meas hx_int hdouble_le
    exact single_step_mgf_bound Pmeas hs0 hK_pos hs hs_le hΔ_int hΔ_zero hΔ_exp
  have hmeas_lhs : Measurable (fun x' : Fin (k + 1) → Ω =>
      ENNReal.ofReal (Real.exp (-s * (Hk1 x' - E_G)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (hHk1_meas.sub measurable_const)))
  calc ∫⁻ x', ENNReal.ofReal (Real.exp (-s * (Hk1 x' - E_G))) ∂(μ (k + 1))
      = ∫⁻ p, ENNReal.ofReal (Real.exp (-s * (Hk1 (eSnoc.symm p) - E_G)))
          ∂(Pmeas.prod (μ k)) := (hmp_snoc.symm.lintegral_comp hmeas_lhs).symm
    _ = ∫⁻ x, (∫⁻ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - E_G))) ∂Pmeas) ∂(μ k) :=
        lintegral_prod_symm _ (hmeas_lhs.comp eSnoc.symm.measurable).aemeasurable
    _ = ∫⁻ x, (ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) *
          ∫⁻ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - Hk x))) ∂Pmeas) ∂(μ k) := by
        congr 1; ext x
        have hfac : ∀ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - E_G))) =
            ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) *
            ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - Hk x))) := by
          intro w
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        simp_rw [hfac]
        have hmw : Measurable (fun w =>
            ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - Hk x)))) :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
            ((hHk1_meas.comp (eSnoc.symm.measurable.comp
              (measurable_id.prodMk measurable_const))).sub measurable_const)))
        exact lintegral_const_mul _ hmw
    _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) *
          ENNReal.ofReal (Real.exp (((32 / s0 ^ 2) * K_exp) * s ^ 2))) ∂(μ k) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_step_mgf] with x hx
        gcongr
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) ∂(μ k)) *
          ENNReal.ofReal (Real.exp (((32 / s0 ^ 2) * K_exp) * s ^ 2)) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul (hHk_meas.sub measurable_const))))

/-- **Lemma 7.4** (Doob martingale sub-exponential lower-tail bound):
For `(B0, C0, α)` as above, there exist `s_0 > 0` and `C_doob > 0` depending ONLY on `(B0, C0, α)`
such that for ANY nonzero multiaffine polynomial `P : (Fin M → ℂ) → ℂ`, any independent admissible
entries `ξ : Fin M → Ω → ℂ`, any `t_cut : ℝ`, and any `s ∈ (0, s_0 / 4]`,
`Pmeas {sample | Real.log ‖P(ξ sample)‖ < t_cut} ≤
   ENNReal.ofReal (Real.exp (-s * (𝔼 log ‖P(ξ)‖ - t_cut) + C_doob * (M : ℝ) * s ^ 2))`. -/
theorem lemma_7_4_doob_concentration (B0 C0 α : ℝ)
    (hB0 : 1 ≤ B0) (hC0 : 1 ≤ C0) (hα : 0 < α) :
    ∃ (s0 C_doob : ℝ), 0 < s0 ∧ 0 < C_doob ∧
      ∀ {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (P : (Fin M → ℂ) → ℂ) (_hP_ma : IsMultiaffine P) (_hP_ne : ∃ z, P z ≠ 0)
        (ξ : Fin M → Ω → ℂ) (_hind : iIndepFun ξ Pmeas)
        (_hadm : ∀ i : Fin M, IsAdmissibleEntry Pmeas B0 C0 α (ξ i))
        (t_cut s : ℝ), 0 < s → s ≤ s0 / 4 →
        Pmeas {sample | Real.log ‖P (fun i => ξ i sample)‖ < t_cut} ≤
          ENNReal.ofReal (Real.exp
            (-s * ((∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas) - t_cut) +
              C_doob * (M : ℝ) * s ^ 2)) := by
  set s0 : ℝ := min 1 (α / 2)
  have hs0_pos : 0 < s0 := lt_min zero_lt_one (half_pos hα)
  rcases lemma_7_2_entrywise_exp_moment B0 C0 α hB0 hC0 hα with ⟨K_exp, hK_pos, hK⟩
  set C_doob : ℝ := (32 / s0 ^ 2) * K_exp
  have hC_pos : 0 < C_doob := by positivity
  refine ⟨s0, C_doob, hs0_pos, hC_pos, ?_⟩
  intro M Ω _ Pmeas _ P hP_ma hP_ne ξ hind hadm t_cut s hs hs_le
  let μ : (n : ℕ) → Measure (Fin n → Ω) := fun n => Measure.pi (fun _ : Fin n => Pmeas)
  have hP_cont : Continuous P := isMultiaffine_continuous hP_ma
  have hlogP_meas : Measurable (fun z : Fin M → ℂ => Real.log ‖P z‖) :=
    Real.measurable_log.comp hP_cont.measurable.norm
  have hmeas_diag : Measurable (fun ω i => ξ i ω) := Measurable.of_eval fun i => (hadm i).1
  have hmeas_prod : Measurable (fun (ωs : Fin M → Ω) i => ξ i (ωs i)) :=
    Measurable.of_eval fun i => (hadm i).1.comp (measurable_pi_apply i)
  have hmap := measure_map_indep_eq_pi Pmeas ξ hind (fun i => (hadm i).1)
  let G : (Fin M → Ω) → ℝ := fun ωs => Real.log ‖P (fun i => ξ i (ωs i))‖
  have hG_meas : Measurable G := hlogP_meas.comp hmeas_prod
  have hG_ae_int := multiaffine_pi_ae_ne_zero_and_integrable_log Pmeas B0 C0 α hB0 hC0 hα
    P hP_ma hP_ne ξ hadm
  have hmeas_eq : Pmeas {sample | Real.log ‖P (fun i => ξ i sample)‖ < t_cut} =
      μ M {ωs | G ωs < t_cut} := by
    have hS : MeasurableSet {z : Fin M → ℂ | Real.log ‖P z‖ < t_cut} :=
      measurableSet_lt hlogP_meas measurable_const
    calc Pmeas {sample | Real.log ‖P (fun i => ξ i sample)‖ < t_cut}
        = (Pmeas.map (fun ω i => ξ i ω)) {z | Real.log ‖P z‖ < t_cut} :=
          (Measure.map_apply hmeas_diag hS).symm
      _ = ((μ M).map (fun ωs i => ξ i (ωs i))) {z | Real.log ‖P z‖ < t_cut} := by rw [hmap]
      _ = μ M {ωs | G ωs < t_cut} := Measure.map_apply hmeas_prod hS
  have hint_eq : ∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas = ∫ ωs, G ωs ∂(μ M) := by
    calc ∫ sample, Real.log ‖P (fun i => ξ i sample)‖ ∂Pmeas
        = ∫ z, Real.log ‖P z‖ ∂(Pmeas.map (fun ω i => ξ i ω)) :=
          (integral_map hmeas_diag.aemeasurable hlogP_meas.aestronglyMeasurable).symm
      _ = ∫ z, Real.log ‖P z‖ ∂((μ M).map (fun ωs i => ξ i (ωs i))) := by rw [hmap]
      _ = ∫ ωs, G ωs ∂(μ M) :=
          integral_map hmeas_prod.aemeasurable hlogP_meas.aestronglyMeasurable
  rw [hmeas_eq, hint_eq]
  set E_G : ℝ := ∫ ωs, G ωs ∂(μ M)
  let H : ∀ (k : ℕ), k ≤ M → (Fin k → Ω) → ℝ :=
    fun k hk x => ∫ y, G ((splitPiEquiv (Ω := Ω) k hk).symm (x, y)) ∂(μ (M - k))
  have hmgf_ind : ∀ (k : ℕ) (hk : k ≤ M),
      ∫⁻ x, ENNReal.ofReal (Real.exp (-s * (H k hk x - E_G))) ∂(μ k) ≤
        ENNReal.ofReal (Real.exp (C_doob * (k : ℝ) * s ^ 2)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hH0 : ∀ x : Fin 0 → Ω, H 0 hk x = E_G := by
        intro x
        dsimp only [H, E_G]
        let e0 : Fin M ≃ Fin (M - 0) := finCongr (Nat.sub_zero M).symm
        let em : (Fin M → Ω) ≃ᵐ (Fin (M - 0) → Ω) := MeasurableEquiv.piCongrLeft (fun _ => Ω) e0
        have hmp0 : MeasurePreserving em (μ M) (μ (M - 0)) := by
          refine ⟨em.measurable, ?_⟩
          simpa [em, μ] using Measure.pi_map_piCongrLeft e0 (fun _ : Fin (M - 0) => Pmeas)
        have hmeq : ∀ y : Fin (M - 0) → Ω, (splitPiEquiv (Ω := Ω) 0 hk).symm (x, y) = em.symm y := by
          intro y; ext i
          rw [splitPiEquiv_symm_apply 0 hk, piCongrLeft_const_symm_apply]
          simp [e0]
        simp_rw [hmeq]
        exact hmp0.symm.integral_comp' G
      simp only [hH0, sub_self, mul_zero, Real.exp_zero, Nat.cast_zero, zero_mul,
        ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul, le_refl]
    | succ k ih =>
      intro hk
      have hstep := doob_mgf_step Pmeas hs0_pos hK_pos hs hs_le P hP_ma ξ (fun i => (hadm i).1)
        (fun i => hK Pmeas (ξ i) (hadm i)) hG_ae_int.1 hG_ae_int.2 k hk E_G
      calc ∫⁻ x', ENNReal.ofReal (Real.exp (-s * (H (k + 1) hk x' - E_G))) ∂(μ (k + 1))
          ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (H k (Nat.le_of_succ_le hk) x - E_G))) ∂(μ k)) *
              ENNReal.ofReal (Real.exp (C_doob * s ^ 2)) := hstep
        _ ≤ ENNReal.ofReal (Real.exp (C_doob * (k : ℝ) * s ^ 2)) *
              ENNReal.ofReal (Real.exp (C_doob * s ^ 2)) := by gcongr; exact ih _
        _ = ENNReal.ofReal (Real.exp (C_doob * ((k + 1 : ℕ) : ℝ) * s ^ 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; push_cast; ring
  have hHM : ∀ x : Fin M → Ω, H M le_rfl x = G x := by
    intro x
    dsimp only [H]
    have hmeq : ∀ y : Fin (M - M) → Ω, (splitPiEquiv (Ω := Ω) M le_rfl).symm (x, y) = x := fun y => by
      ext i
      rw [splitPiEquiv_symm_apply M le_rfl]
      simp [i.2]
    simp_rw [hmeq]
    simp
  have hmgf_M : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * (G x - E_G))) ∂(μ M) ≤
      ENNReal.ofReal (Real.exp (C_doob * (M : ℝ) * s ^ 2)) := by
    simpa [hHM] using hmgf_ind M le_rfl
  let thr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (s * (E_G - t_cut)))
  have hthr_ne0 : thr ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hthr_ne_top : thr ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {ωs | G ωs < t_cut} ⊆
      {ωs | thr ≤ ENNReal.ofReal (Real.exp (-s * (G ωs - E_G)))} := by
    intro ωs hωs
    simp only [Set.mem_ofPred_eq] at hωs ⊢
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmarkov : thr * μ M {ωs | G ωs < t_cut} ≤
      ENNReal.ofReal (Real.exp (C_doob * (M : ℝ) * s ^ 2)) := by
    calc thr * μ M {ωs | G ωs < t_cut}
        ≤ thr * μ M {ωs | thr ≤ ENNReal.ofReal (Real.exp (-s * (G ωs - E_G)))} := by gcongr
      _ ≤ ∫⁻ ωs, ENNReal.ofReal (Real.exp (-s * (G ωs - E_G))) ∂(μ M) :=
          mul_meas_ge_le_lintegral₀
            (ENNReal.measurable_ofReal.comp
              (Real.measurable_exp.comp (measurable_const.mul (hG_meas.sub measurable_const)))).aemeasurable thr
      _ ≤ ENNReal.ofReal (Real.exp (C_doob * (M : ℝ) * s ^ 2)) := hmgf_M
  have hdiv : μ M {ωs | G ωs < t_cut} ≤
      ENNReal.ofReal (Real.exp (C_doob * (M : ℝ) * s ^ 2)) / thr := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hthr_ne0) (Or.inl hthr_ne_top), mul_comm]
    exact hmarkov
  refine le_trans hdiv ?_
  dsimp only [thr]
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_sub]
  apply le_of_eq
  congr 1; ring

end AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
end
