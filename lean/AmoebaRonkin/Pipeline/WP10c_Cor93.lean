/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Foundations.SchurFrobenius
public import AmoebaRonkin.Foundations.WeylSingularValues
public import AmoebaRonkin.Pipeline.WP1_Ronkin
public import AmoebaRonkin.Pipeline.WP3_LocalVolume
public import AmoebaRonkin.Pipeline.WP5_MeanCharge
public import AmoebaRonkin.Pipeline.WP7_CollarMatching
public import AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
public import AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
public import AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv
public import AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly
public import AmoebaRonkin.Pipeline.WP10a_Cor91
public import AmoebaRonkin.Pipeline.WP10b_Cor92
import AmoebaRonkin.Pipeline.WP4_TorusCutting
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli

/-! # WP10c: Corollary 9.3 (Real and Circular Complex Gaussian Disorder, `d ≥ 2` and `d = 1`)

Proves:
1. `cor_9_3_higher_dim_proof`: Real and circular complex Gaussian disorder in `d ≥ 2`.
2. `cor_9_3_one_dim_proof`: Real and circular complex Gaussian disorder in `d = 1` with fixed-width
   ends or bulk superset. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP10c_Cor93

open Matrix Finset Filter MeasureTheory ProbabilityTheory BigOperators
open scoped Topology ENNReal NNReal Classical
open AmoebaRonkin.Foundations.SchurFrobenius
open AmoebaRonkin.Foundations.WeylSingularValues
open AmoebaRonkin.Pipeline.WP1_Ronkin
open AmoebaRonkin.Pipeline.WP3_LocalVolume
open AmoebaRonkin.Pipeline.WP4_TorusCutting
open AmoebaRonkin.Pipeline.WP5_MeanCharge
open AmoebaRonkin.Pipeline.WP7_CollarMatching
open AmoebaRonkin.Pipeline.WP8a_EntrywiseAndRotation
open AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
open AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv
open AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly
open AmoebaRonkin.Pipeline.WP10a_Cor91
open AmoebaRonkin.Pipeline.WP10b_Cor92

/-! ## Section 1: Single-Entry Gaussian Tail, Anti-Concentration, Moments, and Conditioning -/

private lemma gaussianReal_right_tail_le {v : ℝ≥0} (hv : (0 : ℝ) < (v : ℝ))
    {R : ℝ} (hR : 0 ≤ R) :
    gaussianReal 0 v {x : ℝ | R < x} ≤ ENNReal.ofReal (Real.exp (-R ^ 2 / (2 * (v : ℝ)))) := by
  let t : ℝ := R / (v : ℝ)
  have ht : 0 ≤ t := div_nonneg hR hv.le
  have hsub : {x : ℝ | R < x} ⊆ {x : ℝ | Real.exp (t * R) ≤ Real.exp (t * x)} := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) ht)
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal t
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 v)
    (Eventually.of_forall fun x => (Real.exp_pos (t * x)).le) hint (Real.exp (t * R))
  have hmgf : ∫ x : ℝ, Real.exp (t * x) ∂(gaussianReal 0 v) = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
    simpa [mgf, zero_mul, zero_add] using h
  rw [hmgf] at hmarkov
  have hpos : 0 < Real.exp (t * R) := Real.exp_pos _
  have hle_real : (gaussianReal 0 v {x : ℝ | Real.exp (t * R) ≤ Real.exp (t * x)}).toReal ≤
      Real.exp (-R ^ 2 / (2 * (v : ℝ))) := by
    have hdiv : (gaussianReal 0 v {x : ℝ | Real.exp (t * R) ≤ Real.exp (t * x)}).toReal ≤
        Real.exp ((v : ℝ) * t ^ 2 / 2) / Real.exp (t * R) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact hmarkov
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    dsimp only [t]
    field_simp [hv.ne']
    ring
  have hfin : gaussianReal 0 v {x : ℝ | Real.exp (t * R) ≤ Real.exp (t * x)} ≠ ⊤ :=
    measure_ne_top _ _
  calc gaussianReal 0 v {x : ℝ | R < x}
      ≤ gaussianReal 0 v {x : ℝ | Real.exp (t * R) ≤ Real.exp (t * x)} := measure_mono hsub
    _ = ENNReal.ofReal (gaussianReal 0 v {x : ℝ | Real.exp (t * R) ≤ Real.exp (t * x)}).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (Real.exp (-R ^ 2 / (2 * (v : ℝ)))) := ENNReal.ofReal_le_ofReal hle_real

private lemma gaussianReal_abs_tail_le {v : ℝ≥0} (hv : (0 : ℝ) < (v : ℝ))
    {R : ℝ} (hR : 0 ≤ R) :
    gaussianReal 0 v {x : ℝ | R < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-R ^ 2 / (2 * (v : ℝ)))) := by
  have hsub : {x : ℝ | R < |x|} ⊆ {x : ℝ | R < x} ∪ {x : ℝ | R < -x} := by
    intro x hx
    change R < |x| at hx
    rcases lt_abs.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg : gaussianReal 0 v {x : ℝ | R < -x} = gaussianReal 0 v {x : ℝ | R < x} := by
    have hmap : (gaussianReal (0 : ℝ) v).map (fun x => -x) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    have hmeas : MeasurableSet {x : ℝ | R < x} := measurableSet_lt measurable_const measurable_id
    calc gaussianReal 0 v {x : ℝ | R < -x}
        = ((gaussianReal 0 v).map (fun x => -x)) {x : ℝ | R < x} := by
          rw [Measure.map_apply measurable_neg hmeas]; rfl
      _ = gaussianReal 0 v {x : ℝ | R < x} := by rw [hmap]
  calc gaussianReal 0 v {x : ℝ | R < |x|}
      ≤ gaussianReal 0 v ({x : ℝ | R < x} ∪ {x : ℝ | R < -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 v {x : ℝ | R < x} + gaussianReal 0 v {x : ℝ | R < -x} :=
        measure_union_le _ _
    _ = gaussianReal 0 v {x : ℝ | R < x} + gaussianReal 0 v {x : ℝ | R < x} := by rw [hneg]
    _ ≤ ENNReal.ofReal (Real.exp (-R ^ 2 / (2 * (v : ℝ)))) +
        ENNReal.ofReal (Real.exp (-R ^ 2 / (2 * (v : ℝ)))) :=
        add_le_add (gaussianReal_right_tail_le hv hR) (gaussianReal_right_tail_le hv hR)
    _ = ENNReal.ofReal (2 * Real.exp (-R ^ 2 / (2 * (v : ℝ)))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

private lemma gaussianReal_small_ball_le {v : ℝ≥0} (hv : (1 / 2 : ℝ) ≤ (v : ℝ))
    (a : ℝ) {t : ℝ} (_ht : 0 < t) :
    gaussianReal 0 v {x : ℝ | |x - a| ≤ t} ≤ ENNReal.ofReal (2 * t) := by
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, NNReal.coe_zero] at hv
    linarith
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 v x ≤ 1 := by
    intro x
    rw [gaussianPDF, gaussianPDFReal_def]
    refine ENNReal.ofReal_le_one.mpr ?_
    have h2piv : (1 : ℝ) ≤ 2 * Real.pi * (v : ℝ) := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h2piv
    have hinv : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hsqrt
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hvpos : (0 : ℝ) < (v : ℝ) := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
        ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hset : {x : ℝ | |x - a| ≤ t} = Set.Icc (a - t) (a + t) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, gaussianReal_apply 0 hv_ne]
  calc ∫⁻ x in Set.Icc (a - t) (a + t), gaussianPDF 0 v x
      ≤ ∫⁻ _x in Set.Icc (a - t) (a + t), (1 : ℝ≥0∞) :=
        setLIntegral_mono (measurable_const) fun x _ => hpdf_le x
    _ = volume (Set.Icc (a - t) (a + t)) := by simp
    _ = ENNReal.ofReal (2 * t) := by
        rw [Real.volume_Icc]
        congr 1; ring

private lemma gaussianReal_first_moment_le {v : ℝ≥0} (hv : (v : ℝ) ≤ 1) :
    Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) ∧
    (∫ x : ℝ, |x| ∂(gaussianReal 0 v)) ≤ 2 := by
  have hid_int : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have habs_int : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) := hid_int.norm
  have hsq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by
    have h2 : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
    simpa [Real.norm_eq_abs, sq_abs] using h2.integrable_sq
  have hsq_eq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hle : ∫ x : ℝ, |x| ∂(gaussianReal 0 v) ≤ ∫ x : ℝ, (1 + x ^ 2) ∂(gaussianReal 0 v) := by
    refine integral_mono habs_int ((integrable_const (1 : ℝ)).add hsq_int) fun x => ?_
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  rw [integral_add (integrable_const (1 : ℝ)) hsq_int, hsq_eq] at hle
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
  exact ⟨habs_int, by linarith⟩

private lemma gaussian_entry_properties {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : Ω → ℂ) (hξ : IsStandardRealGaussian Pmeas ξ ∨ IsStandardComplexGaussian Pmeas ξ) :
    Measurable ξ ∧
    (∀ R : ℝ, 0 ≤ R → Pmeas {sample | R < ‖ξ sample‖} ≤ ENNReal.ofReal (4 * Real.exp (-R ^ 2 / 2))) ∧
    (∀ (z : ℂ) (t : ℝ), 0 < t → Pmeas {sample | ‖ξ sample - z‖ ≤ t} ≤ ENNReal.ofReal (2 * t)) ∧
    Integrable (fun sample => ‖ξ sample‖) Pmeas ∧
    (∫ sample, ‖ξ sample‖ ∂Pmeas) ≤ 4 := by
  rcases hξ with ⟨hmeas, him0, hre_law⟩ | ⟨hmeas, _, hre_law, him_law⟩
  · have hre_meas : Measurable (fun sample => (ξ sample).re) := Complex.continuous_re.measurable.comp hmeas
    have hnorm_eq : ∀ sample, ‖ξ sample‖ = |(ξ sample).re| := fun sample => by
      rw [Complex.norm_def, Complex.normSq_apply, him0 sample, mul_zero, add_zero,
        ← sq, Real.sqrt_sq_eq_abs]
    refine ⟨hmeas, ?_, ?_, ?_, ?_⟩
    · intro R hR
      have heq : {sample | R < ‖ξ sample‖} = (fun sample => (ξ sample).re) ⁻¹' {x : ℝ | R < |x|} := by
        ext sample; simp [hnorm_eq sample]
      rw [heq, ← Measure.map_apply hre_meas (measurableSet_lt measurable_const continuous_abs.measurable),
        hre_law]
      have h1 := gaussianReal_abs_tail_le (v := 1) (by norm_num) hR
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [NNReal.coe_one, mul_one]
      linarith [Real.exp_pos (-R ^ 2 / 2)]
    · intro z t ht
      have hsub : {sample | ‖ξ sample - z‖ ≤ t} ⊆
          (fun sample => (ξ sample).re) ⁻¹' {x : ℝ | |x - z.re| ≤ t} := by
        intro sample hsample
        change |(ξ sample).re - z.re| ≤ t
        have hre_le : |(ξ sample - z).re| ≤ ‖ξ sample - z‖ := Complex.abs_re_le_norm _
        simpa using hre_le.trans hsample
      have hms : MeasurableSet {x : ℝ | |x - z.re| ≤ t} :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const
      calc Pmeas {sample | ‖ξ sample - z‖ ≤ t}
          ≤ Pmeas ((fun sample => (ξ sample).re) ⁻¹' {x : ℝ | |x - z.re| ≤ t}) := measure_mono hsub
        _ = (Pmeas.map (fun sample => (ξ sample).re)) {x : ℝ | |x - z.re| ≤ t} :=
            (Measure.map_apply hre_meas hms).symm
        _ = gaussianReal 0 1 {x : ℝ | |x - z.re| ≤ t} := by rw [hre_law]
        _ ≤ ENNReal.ofReal (2 * t) := gaussianReal_small_ball_le (v := 1) (by norm_num) z.re ht
    · have h1 := (gaussianReal_first_moment_le (v := 1) (by norm_num)).1
      rw [← hre_law] at h1
      have h2 := h1.comp_measurable hre_meas
      simpa [Function.comp_def, hnorm_eq] using h2
    · have h1 := gaussianReal_first_moment_le (v := 1) (by norm_num)
      have hint_eq : ∫ sample, ‖ξ sample‖ ∂Pmeas = ∫ x : ℝ, |x| ∂(gaussianReal 0 1) := by
        rw [← hre_law, integral_map hre_meas.aemeasurable continuous_abs.aestronglyMeasurable]
        simp [hnorm_eq]
      rw [hint_eq]; linarith [h1.2]
  · have hre_meas : Measurable (fun sample => (ξ sample).re) := Complex.continuous_re.measurable.comp hmeas
    have him_meas : Measurable (fun sample => (ξ sample).im) := Complex.continuous_im.measurable.comp hmeas
    have hv_pos : (0 : ℝ) < (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ) := by norm_num
    have hv_ge : (1 / 2 : ℝ) ≤ (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ) := by norm_num
    have hv_le : (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ) ≤ 1 := by norm_num
    refine ⟨hmeas, ?_, ?_, ?_, ?_⟩
    · intro R hR
      let R' : ℝ := R / Real.sqrt 2
      have hR' : 0 ≤ R' := div_nonneg hR (Real.sqrt_nonneg 2)
      have hsub : {sample | R < ‖ξ sample‖} ⊆
          ((fun sample => (ξ sample).re) ⁻¹' {x : ℝ | R' < |x|}) ∪
          ((fun sample => (ξ sample).im) ⁻¹' {x : ℝ | R' < |x|}) := by
        intro sample hsample
        change R < ‖ξ sample‖ at hsample
        by_contra hnot
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_lt] at hnot
        have hsq : ‖ξ sample‖ ^ 2 ≤ R ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1 : (ξ sample).re * (ξ sample).re ≤ R' ^ 2 := by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hnot.1 2
          have h2 : (ξ sample).im * (ξ sample).im ≤ R' ^ 2 := by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hnot.2 2
          have hR'sq : R' ^ 2 = R ^ 2 / 2 := by
            dsimp only [R']
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
        have hle : ‖ξ sample‖ ≤ R := by
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR] at this
        linarith
      have hms : MeasurableSet {x : ℝ | R' < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hexp_eq : -R' ^ 2 / (2 * (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ)) = -R ^ 2 / 2 := by
        dsimp only [R']
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hv12 : ((((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by norm_num
        rw [hv12]; ring
      have hre_bd : Pmeas ((fun sample => (ξ sample).re) ⁻¹' {x : ℝ | R' < |x|}) ≤
          ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) := by
        rw [← Measure.map_apply hre_meas hms, hre_law]
        exact (gaussianReal_abs_tail_le hv_pos hR').trans_eq (by rw [hexp_eq])
      have him_bd : Pmeas ((fun sample => (ξ sample).im) ⁻¹' {x : ℝ | R' < |x|}) ≤
          ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) := by
        rw [← Measure.map_apply him_meas hms, him_law]
        exact (gaussianReal_abs_tail_le hv_pos hR').trans_eq (by rw [hexp_eq])
      calc Pmeas {sample | R < ‖ξ sample‖}
          ≤ Pmeas (((fun sample => (ξ sample).re) ⁻¹' {x : ℝ | R' < |x|}) ∪
              ((fun sample => (ξ sample).im) ⁻¹' {x : ℝ | R' < |x|})) := measure_mono hsub
        _ ≤ Pmeas ((fun sample => (ξ sample).re) ⁻¹' {x : ℝ | R' < |x|}) +
            Pmeas ((fun sample => (ξ sample).im) ⁻¹' {x : ℝ | R' < |x|}) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) +
            ENNReal.ofReal (2 * Real.exp (-R ^ 2 / 2)) := add_le_add hre_bd him_bd
        _ = ENNReal.ofReal (4 * Real.exp (-R ^ 2 / 2)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    · intro z t ht
      have hsub : {sample | ‖ξ sample - z‖ ≤ t} ⊆
          (fun sample => (ξ sample).re) ⁻¹' {x : ℝ | |x - z.re| ≤ t} := by
        intro sample hsample
        change |(ξ sample).re - z.re| ≤ t
        have hre_le : |(ξ sample - z).re| ≤ ‖ξ sample - z‖ := Complex.abs_re_le_norm _
        simpa using hre_le.trans hsample
      have hms : MeasurableSet {x : ℝ | |x - z.re| ≤ t} :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const
      calc Pmeas {sample | ‖ξ sample - z‖ ≤ t}
          ≤ Pmeas ((fun sample => (ξ sample).re) ⁻¹' {x : ℝ | |x - z.re| ≤ t}) := measure_mono hsub
        _ = (Pmeas.map (fun sample => (ξ sample).re)) {x : ℝ | |x - z.re| ≤ t} :=
            (Measure.map_apply hre_meas hms).symm
        _ = gaussianReal 0 ((1 : ℝ≥0) / 2) {x : ℝ | |x - z.re| ≤ t} := by rw [hre_law]
        _ ≤ ENNReal.ofReal (2 * t) := gaussianReal_small_ball_le hv_ge z.re ht
    · have h1 := (gaussianReal_first_moment_le hv_le).1
      have hre_int : Integrable (fun sample => |(ξ sample).re|) Pmeas := by
        have h := h1
        rw [← hre_law] at h
        exact h.comp_measurable hre_meas
      have him_int : Integrable (fun sample => |(ξ sample).im|) Pmeas := by
        have h := h1
        rw [← him_law] at h
        exact h.comp_measurable him_meas
      refine Integrable.mono' (hre_int.add him_int) hmeas.norm.aestronglyMeasurable
        (Eventually.of_forall fun sample => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact Complex.norm_le_abs_re_add_abs_im (ξ sample)
    · have h1 := gaussianReal_first_moment_le hv_le
      have hre_int : Integrable (fun sample => |(ξ sample).re|) Pmeas := by
        have h := h1.1; rw [← hre_law] at h; exact h.comp_measurable hre_meas
      have him_int : Integrable (fun sample => |(ξ sample).im|) Pmeas := by
        have h := h1.1; rw [← him_law] at h; exact h.comp_measurable him_meas
      have hnorm_int : Integrable (fun sample => ‖ξ sample‖) Pmeas := by
        refine Integrable.mono' (hre_int.add him_int) hmeas.norm.aestronglyMeasurable
          (Eventually.of_forall fun sample => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact Complex.norm_le_abs_re_add_abs_im (ξ sample)
      have hle : ∫ sample, ‖ξ sample‖ ∂Pmeas ≤
          ∫ sample, (|(ξ sample).re| + |(ξ sample).im|) ∂Pmeas :=
        integral_mono hnorm_int (hre_int.add him_int) fun sample =>
          Complex.norm_le_abs_re_add_abs_im (ξ sample)
      rw [integral_add hre_int him_int] at hle
      have hre_eq : ∫ sample, |(ξ sample).re| ∂Pmeas = ∫ x : ℝ, |x| ∂(gaussianReal 0 ((1 : ℝ≥0) / 2)) := by
        rw [← hre_law, integral_map hre_meas.aemeasurable continuous_abs.aestronglyMeasurable]
      have him_eq : ∫ sample, |(ξ sample).im| ∂Pmeas = ∫ x : ℝ, |x| ∂(gaussianReal 0 ((1 : ℝ≥0) / 2)) := by
        rw [← him_law, integral_map him_meas.aemeasurable continuous_abs.aestronglyMeasurable]
      rw [hre_eq, him_eq] at hle
      linarith [h1.2]

private lemma four_exp_neg_sq_div_two_le_half {T : ℝ} (hT : 3 ≤ T) :
    4 * Real.exp (-T ^ 2 / 2) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (64 : ℝ) ≤ Real.exp 9 := by
    calc (64 : ℝ) ≤ 2 ^ (9 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 9
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq : (9 : ℝ) ≤ T ^ 2 := by nlinarith
  have hexp9 : (8 : ℝ) ≤ Real.exp (T ^ 2 / 2) := by
    have hsq_exp : (64 : ℝ) ≤ (Real.exp (T ^ 2 / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      have hsum : T ^ 2 / 2 + T ^ 2 / 2 = T ^ 2 := by ring
      rw [hsum]
      exact hpow.trans (Real.exp_le_exp.mpr hsq)
    nlinarith [Real.exp_pos (T ^ 2 / 2)]
  have hinv : Real.exp (-T ^ 2 / 2) ≤ 1 / 8 := by
    have heq : -T ^ 2 / 2 = -(T ^ 2 / 2) := by ring
    rw [heq, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp9
  linarith

/-- Uniform truncated-Gaussian law on `ℂ` with truncation radius `T ≥ 3`. All constants (`4, 8, 8`)
are completely independent of `T`. -/
private structure IsUniformTruncatedGaussian (μ : Measure ℂ) (T : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  ae_bound : ∀ᵐ z ∂μ, ‖z‖ ≤ T
  anti : ∀ (a : ℂ) (t : ℝ), 0 < t → μ {z : ℂ | ‖z - a‖ ≤ t} ≤ ENNReal.ofReal (4 * t)
  tail : ∀ R : ℝ, 0 ≤ R → μ {z : ℂ | R < ‖z‖} ≤ ENNReal.ofReal (8 * Real.exp (-R ^ 2 / 2))
  int_norm : Integrable (fun z : ℂ => ‖z‖) μ
  moment1 : (∫ z : ℂ, ‖z‖ ∂μ) ≤ 8

private def truncGaussianMeasure {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) (ξ : Ω → ℂ) (T : ℝ) : Measure ℂ :=
  (Pmeas {sample | ‖ξ sample‖ ≤ T})⁻¹ • (Pmeas.map ξ).restrict (Metric.closedBall (0 : ℂ) T)

private lemma truncGaussianMeasure_isUniform {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : Ω → ℂ) (hξ : IsStandardRealGaussian Pmeas ξ ∨ IsStandardComplexGaussian Pmeas ξ)
    {T : ℝ} (hT : 3 ≤ T) :
    IsUniformTruncatedGaussian (truncGaussianMeasure Pmeas ξ T) T := by
  obtain ⟨hmeas, htail, hanti, hint_norm, hmom1⟩ := gaussian_entry_properties Pmeas ξ hξ
  set B : Set ℂ := Metric.closedBall (0 : ℂ) T
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hpre : ξ ⁻¹' B = {sample | ‖ξ sample‖ ≤ T} := by
    ext sample; simp [B, Metric.mem_closedBall, dist_zero_right]
  have hcompl : {sample | ‖ξ sample‖ ≤ T}ᶜ = {sample | T < ‖ξ sample‖} := by
    ext sample; simp [not_le]
  have hp_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ Pmeas {sample | ‖ξ sample‖ ≤ T} := by
    have htail_half : Pmeas {sample | T < ‖ξ sample‖} ≤ ENNReal.ofReal (1 / 2 : ℝ) :=
      (htail T (by linarith)).trans (ENNReal.ofReal_le_ofReal (four_exp_neg_sq_div_two_le_half hT))
    have hsum : Pmeas {sample | ‖ξ sample‖ ≤ T} + Pmeas {sample | T < ‖ξ sample‖} = 1 := by
      rw [← hcompl, measure_add_measure_compl (hB_meas.preimage hmeas |> fun h => hpre ▸ h), measure_univ]
    have h1 : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    by_contra hlt
    push Not at hlt
    have hstrict : Pmeas {sample | ‖ξ sample‖ ≤ T} + Pmeas {sample | T < ‖ξ sample‖} < 1 := by
      calc Pmeas {sample | ‖ξ sample‖ ≤ T} + Pmeas {sample | T < ‖ξ sample‖}
          < ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) :=
            ENNReal.add_lt_add_of_lt_of_le (by simp) hlt htail_half
        _ = 1 := h1
    exact (ne_of_lt hstrict) hsum
  have hp_pos : (0 : ℝ≥0∞) < Pmeas {sample | ‖ξ sample‖ ≤ T} :=
    lt_of_lt_of_le (by simp) hp_ge
  have hp_ne_zero : Pmeas {sample | ‖ξ sample‖ ≤ T} ≠ 0 := hp_pos.ne'
  have hp_ne_top : Pmeas {sample | ‖ξ sample‖ ≤ T} ≠ ⊤ := measure_ne_top _ _
  have hinv_le : (Pmeas {sample | ‖ξ sample‖ ≤ T})⁻¹ ≤ ENNReal.ofReal 2 := by
    calc (Pmeas {sample | ‖ξ sample‖ ≤ T})⁻¹
        ≤ (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := ENNReal.inv_le_inv.mpr hp_ge
      _ = ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          norm_num
  have hmap_B : (Pmeas.map ξ) B = Pmeas {sample | ‖ξ sample‖ ≤ T} := by
    rw [Measure.map_apply hmeas hB_meas, hpre]
  have hprob : IsProbabilityMeasure (truncGaussianMeasure Pmeas ξ T) := by
    refine ⟨?_⟩
    simp only [truncGaussianMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    rw [show (Pmeas.map ξ) (Metric.closedBall (0 : ℂ) T) = Pmeas {sample | ‖ξ sample‖ ≤ T} from hmap_B]
    exact ENNReal.inv_mul_cancel hp_ne_zero hp_ne_top
  have hae_bound : ∀ᵐ z ∂(truncGaussianMeasure Pmeas ξ T), ‖z‖ ≤ T := by
    rw [ae_iff]
    have hset : {z : ℂ | ¬ ‖z‖ ≤ T} = Bᶜ := by
      ext z; simp [B, Metric.mem_closedBall, dist_zero_right]
    rw [hset]
    simp only [truncGaussianMeasure, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply hB_meas.compl]
    have hinter : Bᶜ ∩ Metric.closedBall (0 : ℂ) T = ∅ := Set.compl_inter_self B
    rw [hinter, measure_empty, mul_zero]
  have hle_two_map : truncGaussianMeasure Pmeas ξ T ≤ ENNReal.ofReal 2 • Pmeas.map ξ := by
    intro s
    simp only [truncGaussianMeasure, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' hinv_le (Measure.restrict_le_self s)
  have hanti_T : ∀ (a : ℂ) (t : ℝ), 0 < t →
      truncGaussianMeasure Pmeas ξ T {z : ℂ | ‖z - a‖ ≤ t} ≤ ENNReal.ofReal (4 * t) := by
    intro a t ht
    have hms : MeasurableSet {z : ℂ | ‖z - a‖ ≤ t} :=
      measurableSet_le (continuous_norm.measurable.comp (measurable_id.sub measurable_const)) measurable_const
    calc truncGaussianMeasure Pmeas ξ T {z : ℂ | ‖z - a‖ ≤ t}
        ≤ ENNReal.ofReal 2 * (Pmeas.map ξ) {z : ℂ | ‖z - a‖ ≤ t} := hle_two_map _
      _ = ENNReal.ofReal 2 * Pmeas {sample | ‖ξ sample - a‖ ≤ t} := by
          rw [Measure.map_apply hmeas hms]; rfl
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * t) := by
          gcongr; exact hanti a t ht
      _ = ENNReal.ofReal (4 * t) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have htail_T : ∀ R : ℝ, 0 ≤ R →
      truncGaussianMeasure Pmeas ξ T {z : ℂ | R < ‖z‖} ≤ ENNReal.ofReal (8 * Real.exp (-R ^ 2 / 2)) := by
    intro R hR
    have hms : MeasurableSet {z : ℂ | R < ‖z‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    calc truncGaussianMeasure Pmeas ξ T {z : ℂ | R < ‖z‖}
        ≤ ENNReal.ofReal 2 * (Pmeas.map ξ) {z : ℂ | R < ‖z‖} := hle_two_map _
      _ = ENNReal.ofReal 2 * Pmeas {sample | R < ‖ξ sample‖} := by
          rw [Measure.map_apply hmeas hms]; rfl
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (4 * Real.exp (-R ^ 2 / 2)) := by
          gcongr; exact htail R hR
      _ = ENNReal.ofReal (8 * Real.exp (-R ^ 2 / 2)) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hint_map : Integrable (fun z : ℂ => ‖z‖) (Pmeas.map ξ) := by
    rw [integrable_map_measure continuous_norm.aestronglyMeasurable hmeas.aemeasurable]
    exact hint_norm
  have hint_T : Integrable (fun z : ℂ => ‖z‖) (truncGaussianMeasure Pmeas ξ T) :=
    (hint_map.smul_measure (by simp : ENNReal.ofReal 2 ≠ ⊤)).mono_measure hle_two_map
  have hmom_T : (∫ z : ℂ, ‖z‖ ∂(truncGaussianMeasure Pmeas ξ T)) ≤ 8 := by
    have h1 : ∫ z : ℂ, ‖z‖ ∂(truncGaussianMeasure Pmeas ξ T) ≤
        ∫ z : ℂ, ‖z‖ ∂(ENNReal.ofReal 2 • Pmeas.map ξ) :=
      integral_mono_measure hle_two_map (Eventually.of_forall fun z => norm_nonneg z)
        (hint_map.smul_measure (by simp : ENNReal.ofReal 2 ≠ ⊤))
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul,
      integral_map hmeas.aemeasurable continuous_norm.aestronglyMeasurable] at h1
    linarith
  exact ⟨hprob, hae_bound, hanti_T, htail_T, hint_T, hmom_T⟩

private lemma isUniformTruncatedGaussian_map_phase {μ : Measure ℂ} {T : ℝ}
    (hμ : IsUniformTruncatedGaussian μ T) (τ : ℝ) :
    IsUniformTruncatedGaussian (μ.map (fun z : ℂ => Complex.exp (Complex.I * (τ : ℂ)) * z)) T := by
  have : IsProbabilityMeasure μ := hμ.prob
  set c : ℂ := Complex.exp (Complex.I * (τ : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
  have hcm : Measurable (fun z : ℂ => c * z) := measurable_const.mul measurable_id
  have hprob : IsProbabilityMeasure (μ.map (fun z : ℂ => c * z)) :=
    ⟨by rw [Measure.map_apply hcm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae_bound : ∀ᵐ z ∂(μ.map (fun z : ℂ => c * z)), ‖z‖ ≤ T := by
    rw [ae_map_iff hcm.aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)]
    filter_upwards [hμ.ae_bound] with z hz
    simpa [norm_mul, hc_norm] using hz
  have hanti : ∀ (a : ℂ) (t : ℝ), 0 < t →
      (μ.map (fun z : ℂ => c * z)) {z : ℂ | ‖z - a‖ ≤ t} ≤ ENNReal.ofReal (4 * t) := by
    intro a t ht
    have hms : MeasurableSet {z : ℂ | ‖z - a‖ ≤ t} :=
      measurableSet_le (continuous_norm.measurable.comp (measurable_id.sub measurable_const)) measurable_const
    rw [Measure.map_apply hcm hms]
    have hpre : (fun z : ℂ => c * z) ⁻¹' {z : ℂ | ‖z - a‖ ≤ t} = {z : ℂ | ‖z - c⁻¹ * a‖ ≤ t} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hcne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
      have heq : ‖c * z - a‖ = ‖z - c⁻¹ * a‖ := by
        calc ‖c * z - a‖ = ‖c * (z - c⁻¹ * a)‖ := by congr 1; field_simp [hcne]
          _ = ‖c‖ * ‖z - c⁻¹ * a‖ := norm_mul _ _
          _ = ‖z - c⁻¹ * a‖ := by rw [hc_norm, one_mul]
      rw [heq]
    rw [hpre]
    exact hμ.anti (c⁻¹ * a) t ht
  have htail : ∀ R : ℝ, 0 ≤ R →
      (μ.map (fun z : ℂ => c * z)) {z : ℂ | R < ‖z‖} ≤ ENNReal.ofReal (8 * Real.exp (-R ^ 2 / 2)) := by
    intro R hR
    have hms : MeasurableSet {z : ℂ | R < ‖z‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    rw [Measure.map_apply hcm hms]
    have hpre : (fun z : ℂ => c * z) ⁻¹' {z : ℂ | R < ‖z‖} = {z : ℂ | R < ‖z‖} := by
      ext z; simp [hc_norm]
    rw [hpre]
    exact hμ.tail R hR
  have hint_norm : Integrable (fun z : ℂ => ‖z‖) (μ.map (fun z : ℂ => c * z)) := by
    rw [integrable_map_measure continuous_norm.aestronglyMeasurable hcm.aemeasurable]
    simpa [Function.comp_def, norm_mul, hc_norm] using hμ.int_norm
  have hmom1 : (∫ z : ℂ, ‖z‖ ∂(μ.map (fun z : ℂ => c * z))) ≤ 8 := by
    rw [integral_map hcm.aemeasurable continuous_norm.aestronglyMeasurable]
    simpa [norm_mul, hc_norm] using hμ.moment1
  exact ⟨hprob, hae_bound, hanti, htail, hint_norm, hmom1⟩

/-- Joint truncation transfer: for `iIndepFun` entries `ξ : ι → Ω → ℂ` and any measurable set
`S ⊆ (ι → ℂ)`, the event `{(fun i => ξ i ω) ∈ S} ∩ {∀ i, ‖ξ i ω‖ ≤ T}` has `Pmeas`-measure at
most `(Measure.pi (fun i => truncGaussianMeasure Pmeas (ξ i) T)) S`. -/
private lemma measure_event_inter_trunc_le_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : ι → Ω → ℂ) (hind : iIndepFun ξ Pmeas)
    (hξ : ∀ i, IsStandardRealGaussian Pmeas (ξ i) ∨ IsStandardComplexGaussian Pmeas (ξ i))
    {T : ℝ} (hT : 3 ≤ T) {S : Set (ι → ℂ)} (hS : MeasurableSet S) :
    Pmeas ({sample | (fun i => ξ i sample) ∈ S} ∩ {sample | ∀ i, ‖ξ i sample‖ ≤ T}) ≤
      (Measure.pi fun i => truncGaussianMeasure Pmeas (ξ i) T) S := by
  have hmeas : ∀ i, Measurable (ξ i) := fun i => (gaussian_entry_properties Pmeas (ξ i) (hξ i)).1
  have hmeas_vec : Measurable (fun sample i => ξ i sample) := Measurable.of_eval hmeas
  set B : Set ℂ := Metric.closedBall (0 : ℂ) T
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set Bpi : Set (ι → ℂ) := Set.univ.pi fun _ => B
  have hBpi_meas : MeasurableSet Bpi := MeasurableSet.univ_pi fun _ => hB_meas
  have hpre : {sample | (fun i => ξ i sample) ∈ S} ∩ {sample | ∀ i, ‖ξ i sample‖ ≤ T} =
      (fun sample i => ξ i sample) ⁻¹' (S ∩ Bpi) := by
    ext sample
    simp [Bpi, B, Metric.mem_closedBall, dist_zero_right]
  have hmap_eq : Pmeas.map (fun sample i => ξ i sample) = Measure.pi (fun i => Pmeas.map (ξ i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).mp hind
  have hrestrict_eq : (Measure.pi fun i => Pmeas.map (ξ i)).restrict Bpi =
      Measure.pi (fun i => (Pmeas.map (ξ i)).restrict B) := by
    have : ∀ i, SigmaFinite ((Pmeas.map (ξ i)).restrict B) := fun i => by
      have : IsProbabilityMeasure (Pmeas.map (ξ i)) :=
        ⟨by rw [Measure.map_apply (hmeas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    have hinter : (Set.univ.pi s) ∩ Bpi = Set.univ.pi fun i => s i ∩ B := by
      ext z; simp [Bpi, forall_and]
    rw [hinter, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.restrict_apply (hs i)]
  have hpi_le : Measure.pi (fun i => (Pmeas.map (ξ i)).restrict B) ≤
      Measure.pi (fun i => truncGaussianMeasure Pmeas (ξ i) T) := by
    have hcoord_eq : ∀ i, (Pmeas.map (ξ i)).restrict B =
        (Pmeas {sample | ‖ξ i sample‖ ≤ T}) • truncGaussianMeasure Pmeas (ξ i) T := by
      intro i
      have hT_unif := truncGaussianMeasure_isUniform Pmeas (ξ i) (hξ i) hT
      have hpre_i : ξ i ⁻¹' B = {sample | ‖ξ i sample‖ ≤ T} := by
        ext sample; simp [B, Metric.mem_closedBall, dist_zero_right]
      have hp_pos : (0 : ℝ≥0∞) < Pmeas {sample | ‖ξ i sample‖ ≤ T} := by
        have h1 := hT_unif.prob.measure_univ
        simp only [truncGaussianMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
          smul_eq_mul] at h1
        rw [show (Pmeas.map (ξ i)) (Metric.closedBall (0 : ℂ) T) = Pmeas {sample | ‖ξ i sample‖ ≤ T} by
          rw [Measure.map_apply (hmeas i) hB_meas, hpre_i]] at h1
        by_contra h0
        rw [not_lt, nonpos_iff_eq_zero] at h0
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1
      have hp_ne_top : Pmeas {sample | ‖ξ i sample‖ ≤ T} ≠ ⊤ := measure_ne_top _ _
      simp only [truncGaussianMeasure, smul_smul, ENNReal.mul_inv_cancel hp_pos.ne' hp_ne_top,
        one_smul]
      rfl
    have : ∀ i, IsProbabilityMeasure (truncGaussianMeasure Pmeas (ξ i) T) :=
      fun i => (truncGaussianMeasure_isUniform Pmeas (ξ i) (hξ i) hT).prob
    have : ∀ i, SigmaFinite ((Pmeas.map (ξ i)).restrict B) := fun i => by
      have : IsProbabilityMeasure (Pmeas.map (ξ i)) :=
        ⟨by rw [Measure.map_apply (hmeas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
    have hsmul_pi : Measure.pi (fun i => (Pmeas.map (ξ i)).restrict B) =
        (∏ i : ι, Pmeas {sample | ‖ξ i sample‖ ≤ T}) •
          Measure.pi (fun i => truncGaussianMeasure Pmeas (ξ i) T) := by
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hcoord_eq i, Measure.smul_apply, smul_eq_mul]
    rw [hsmul_pi]
    intro A
    rw [Measure.smul_apply, smul_eq_mul]
    have hprod_le : (∏ i : ι, Pmeas {sample | ‖ξ i sample‖ ≤ T}) ≤ 1 := by
      calc ∏ i : ι, Pmeas {sample | ‖ξ i sample‖ ≤ T}
          ≤ ∏ _i : ι, (1 : ℝ≥0∞) := Finset.prod_le_prod fun i _ => prob_le_one
        _ = 1 := by simp
    calc (∏ i : ι, Pmeas {sample | ‖ξ i sample‖ ≤ T}) *
          (Measure.pi fun i => truncGaussianMeasure Pmeas (ξ i) T) A
        ≤ 1 * (Measure.pi fun i => truncGaussianMeasure Pmeas (ξ i) T) A := by gcongr
      _ = (Measure.pi fun i => truncGaussianMeasure Pmeas (ξ i) T) A := one_mul _
  calc Pmeas ({sample | (fun i => ξ i sample) ∈ S} ∩ {sample | ∀ i, ‖ξ i sample‖ ≤ T})
      = Pmeas ((fun sample i => ξ i sample) ⁻¹' (S ∩ Bpi)) := by rw [hpre]
    _ = (Pmeas.map (fun sample i => ξ i sample)) (S ∩ Bpi) :=
        (Measure.map_apply hmeas_vec (hS.inter hBpi_meas)).symm
    _ = (Measure.pi fun i => Pmeas.map (ξ i)) (S ∩ Bpi) := by rw [hmap_eq]
    _ = ((Measure.pi fun i => Pmeas.map (ξ i)).restrict Bpi) S := (Measure.restrict_apply hS).symm
    _ = (Measure.pi fun i => (Pmeas.map (ξ i)).restrict B) S := by rw [hrestrict_eq]
    _ ≤ (Measure.pi fun i => truncGaussianMeasure Pmeas (ξ i) T) S := hpi_le S

/-- Standard Gaussian truncation radius `T_L = max 3 (√(10 log(2 N_L)))`. -/
private def gaussTruncRadius (N : ℕ → ℕ) (L : ℕ) : ℝ :=
  max 3 (Real.sqrt (10 * Real.log (2 * (N L : ℝ))))

private lemma gaussTruncRadius_ge_three (N : ℕ → ℕ) (L : ℕ) : 3 ≤ gaussTruncRadius N L :=
  le_max_left _ _

private lemma gaussTruncRadius_ge_one (N : ℕ → ℕ) (L : ℕ) : 1 ≤ gaussTruncRadius N L :=
  (by norm_num : (1 : ℝ) ≤ 3).trans (gaussTruncRadius_ge_three N L)

private lemma gaussian_trunc_union_tail_le {d b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (N : ℕ → ℕ) (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ)
    (hdis : IsGaussianDisorderEnsemble Pmeas activePairs ξ)
    {C_deg : ℝ} (hCdeg : 0 < C_deg) (L : ℕ) (hNL : 1 ≤ N L)
    (hact : ((activePairs L).card : ℝ) ≤ C_deg * (N L : ℝ)) :
    Pmeas {sample | ∃ e ∈ activePairs L, gaussTruncRadius N L < ‖ξ L e sample‖} ≤
      ENNReal.ofReal ((C_deg / 8) / ((N L : ℝ) ^ (4 : ℕ))) := by
  set T : ℝ := gaussTruncRadius N L
  set T0 : ℝ := Real.sqrt (10 * Real.log (2 * (N L : ℝ)))
  have hT0_le_T : T0 ≤ T := le_max_right _ _
  have hT0_nn : 0 ≤ T0 := Real.sqrt_nonneg _
  have hT_nn : 0 ≤ T := by linarith [gaussTruncRadius_ge_three N L]
  have hexp_le : Real.exp (-T ^ 2 / 2) ≤ Real.exp (-T0 ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have hsq : T0 ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hT0_nn hT0_le_T 2
    linarith
  have hsub : {sample | ∃ e ∈ activePairs L, T < ‖ξ L e sample‖} =
      ⋃ e ∈ activePairs L, {sample | T < ‖ξ L e sample‖} := by
    ext sample; simp
  rw [hsub]
  calc Pmeas (⋃ e ∈ activePairs L, {sample | T < ‖ξ L e sample‖})
      ≤ ∑ e ∈ activePairs L, Pmeas {sample | T < ‖ξ L e sample‖} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ activePairs L, ENNReal.ofReal (4 * Real.exp (-T ^ 2 / 2)) :=
        Finset.sum_le_sum fun e he =>
          (gaussian_entry_properties Pmeas (ξ L e) (hdis.2 L e he)).2.1 T hT_nn
    _ = ((activePairs L).card : ℝ≥0∞) * ENNReal.ofReal (4 * Real.exp (-T ^ 2 / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((activePairs L).card : ℝ) * (4 * Real.exp (-T ^ 2 / 2))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((4 * C_deg) * (N L : ℝ) * Real.exp (-T0 ^ 2 / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ((activePairs L).card : ℝ) * (4 * Real.exp (-T ^ 2 / 2)) ≤
            (C_deg * (N L : ℝ)) * (4 * Real.exp (-T0 ^ 2 / 2)) :=
          mul_le_mul hact (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity)
            (by positivity)
        linarith
    _ = ENNReal.ofReal ((C_deg / 8) / ((N L : ℝ) ^ (4 : ℕ))) := by
        have hsplit := (AmoebaRonkin.gaussian_truncation_and_tail_split.1 (N L) (4 * C_deg) hNL).2
        rw [show (4 * C_deg) * (N L : ℝ) * Real.exp (-T0 ^ 2 / 2) =
            (4 * C_deg / 32) / ((N L : ℝ) ^ (4 : ℕ)) from hsplit]
        congr 1; ring

private lemma ae_eventually_truncated {d b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (N : ℕ → ℕ) (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ)
    (hdis : IsGaussianDisorderEnsemble Pmeas activePairs ξ)
    {c1 C_deg : ℝ} (hc1 : 0 < c1) (hCdeg : 0 < C_deg)
    (hN_lb : ∀ᶠ L : ℕ in atTop, 1 ≤ N L ∧ c1 * (L : ℝ) ≤ (N L : ℝ))
    (hact : ∀ᶠ L : ℕ in atTop, ((activePairs L).card : ℝ) ≤ C_deg * (N L : ℝ)) :
    ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop,
      ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ gaussTruncRadius N L := by
  let E_bad : ℕ → Set Ω := fun L =>
    {sample | ∃ e ∈ activePairs L, gaussTruncRadius N L < ‖ξ L e sample‖}
  have hsum_real : Summable (fun L : ℕ => (Pmeas (E_bad L)).toReal) := by
    obtain ⟨L0, hL0⟩ := eventually_atTop.mp (hN_lb.and (hact.and (eventually_gt_atTop 0)))
    have hdom : Summable (fun L : ℕ => ((C_deg / 8) / c1 ^ 4) * (((L : ℝ) ^ (4 : ℕ))⁻¹)) := by
      have h1 : Summable (fun L : ℕ => (1 : ℝ) / ((L : ℝ) ^ (4 : ℕ))) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4)
      simpa [one_div] using h1.mul_left ((C_deg / 8) / c1 ^ 4)
    refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) ?_ ?_ (f := fun L =>
        if L < L0 then (Pmeas (E_bad L)).toReal else ((C_deg / 8) / c1 ^ 4) * (((L : ℝ) ^ (4 : ℕ))⁻¹))
    · intro L
      by_cases hL : L < L0
      · simp [hL]
      · simp only [hL, ↓reduceIte]
        have ⟨⟨hNL, hc1L⟩, hactL, hLpos⟩ := hL0 L (Nat.le_of_not_lt hL)
        have hbd := gaussian_trunc_union_tail_le Pmeas N activePairs ξ hdis hCdeg L hNL hactL
        have htoReal : (Pmeas (E_bad L)).toReal ≤ (C_deg / 8) / ((N L : ℝ) ^ (4 : ℕ)) :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) hbd
        refine htoReal.trans ?_
        have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
        have hpow : (c1 * (L : ℝ)) ^ (4 : ℕ) ≤ (N L : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hc1L 4
        have hdiv : (C_deg / 8) / ((N L : ℝ) ^ (4 : ℕ)) ≤
            (C_deg / 8) / ((c1 * (L : ℝ)) ^ (4 : ℕ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        refine hdiv.trans_eq ?_
        rw [mul_pow]; ring
    · refine hdom.congr_cofinite ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop L0] with L hL
      have : ¬ L < L0 := Nat.not_lt.mpr hL
      simp [this]
  have hsum_ne_top : (∑' L : ℕ, Pmeas (E_bad L)) ≠ ⊤ := by
    have heq : (∑' L : ℕ, Pmeas (E_bad L)) = ENNReal.ofReal (∑' L : ℕ, (Pmeas (E_bad L)).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum_real]
      congr 1; ext L; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
  have hae : ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop, sample ∉ E_bad L := by
    rw [ae_iff]
    have hset : {sample | ¬ ∀ᶠ L : ℕ in atTop, sample ∉ E_bad L} = limsup E_bad atTop := by
      ext sample
      simp [Filter.limsup_eq_iInf_iSup_of_nat, Filter.eventually_atTop]
    rw [hset]
    exact hbc
  filter_upwards [hae] with sample hs
  filter_upwards [hs] with L hL e he
  by_contra hnot
  exact hL ⟨e, he, lt_of_not_ge hnot⟩

/-! ## Section 2: Uniform Truncated-Gaussian Lemmas 7.2(a), 7.2(b), and Multiaffine Integrability -/

private lemma gaussian_entrywise_small_ball {μ : Measure ℂ} {T : ℝ}
    (hμ : IsUniformTruncatedGaussian μ T) {A0 B1 : ℂ} (hmax : max ‖A0‖ ‖B1‖ = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    μ {z : ℂ | ‖A0 + B1 * z‖ ≤ t} ≤ ENNReal.ofReal (20 * Real.sqrt t) := by
  by_cases hB : Real.sqrt t ≤ ‖B1‖
  · have hBpos : 0 < ‖B1‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr ht0) hB
    have hBne : B1 ≠ 0 := norm_pos_iff.mp hBpos
    have hsub : {z : ℂ | ‖A0 + B1 * z‖ ≤ t} ⊆ {z : ℂ | ‖z - (-A0 / B1)‖ ≤ Real.sqrt t} := by
      intro z hz
      change ‖A0 + B1 * z‖ ≤ t at hz
      change ‖z - (-A0 / B1)‖ ≤ Real.sqrt t
      have hfac : A0 + B1 * z = B1 * (z - (-A0 / B1)) := by field_simp [hBne]; ring
      rw [hfac, norm_mul] at hz
      have hdiv : ‖z - (-A0 / B1)‖ ≤ t / ‖B1‖ := (le_div_iff₀' hBpos).mpr hz
      refine hdiv.trans ?_
      calc t / ‖B1‖ ≤ t / Real.sqrt t := div_le_div_of_nonneg_left ht0.le (Real.sqrt_pos.mpr ht0) hB
        _ = Real.sqrt t := Real.div_sqrt
    calc μ {z : ℂ | ‖A0 + B1 * z‖ ≤ t}
        ≤ μ {z : ℂ | ‖z - (-A0 / B1)‖ ≤ Real.sqrt t} := measure_mono hsub
      _ ≤ ENNReal.ofReal (4 * Real.sqrt t) := hμ.anti (-A0 / B1) (Real.sqrt t) (Real.sqrt_pos.mpr ht0)
      _ ≤ ENNReal.ofReal (20 * Real.sqrt t) :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg t])
  · push Not at hB
    have hsub : {z : ℂ | ‖A0 + B1 * z‖ ≤ t} ⊆ {z : ℂ | (3 / 4) / Real.sqrt t < ‖z‖} := by
      intro z hz
      change ‖A0 + B1 * z‖ ≤ t at hz
      change (3 / 4) / Real.sqrt t < ‖z‖
      have hsplit := (AmoebaRonkin.gaussian_truncation_and_tail_split.2.1 A0 B1 z t ht0 ht1 hmax hB hz).2
      have hnum : (3 / 4 : ℝ) ≤ 1 - t := by linarith
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg t)) hsplit
    have hRnn : (0 : ℝ) ≤ (3 / 4) / Real.sqrt t := div_nonneg (by norm_num) (Real.sqrt_nonneg t)
    calc μ {z : ℂ | ‖A0 + B1 * z‖ ≤ t}
        ≤ μ {z : ℂ | (3 / 4) / Real.sqrt t < ‖z‖} := measure_mono hsub
      _ ≤ ENNReal.ofReal (8 * Real.exp (-((3 / 4) / Real.sqrt t) ^ 2 / 2)) := hμ.tail _ hRnn
      _ ≤ ENNReal.ofReal (20 * Real.sqrt t) := by
          apply ENNReal.ofReal_le_ofReal
          have hu_eq : ((3 / 4) / Real.sqrt t) ^ 2 / 2 = (9 / 32 : ℝ) / t := by
            rw [div_pow, Real.sq_sqrt ht0.le]; ring
          have hu_pos : (0 : ℝ) < (9 / 32 : ℝ) / t := by positivity
          have hexp_inv : Real.exp (-((9 / 32 : ℝ) / t)) ≤ ((9 / 32 : ℝ) / t)⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp ((9 / 32 : ℝ) / t)])
          have hsq_lt : Real.sqrt t ≤ 1 / 2 := by
            have : Real.sqrt t ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt ht1.le
            have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            linarith
          have ht_le : t ≤ (1 / 2) * Real.sqrt t := by
            have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
            nlinarith [Real.sqrt_nonneg t]
          have harg : -((3 / 4) / Real.sqrt t) ^ 2 / 2 = -((9 / 32 : ℝ) / t) := by
            rw [neg_div, hu_eq]
          rw [harg]
          have h1 : 8 * Real.exp (-((9 / 32 : ℝ) / t)) ≤ 8 * ((9 / 32 : ℝ) / t)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
          have h2 : 8 * ((9 / 32 : ℝ) / t)⁻¹ = (256 / 9 : ℝ) * t := by field_simp [ht0.ne']; ring
          nlinarith [Real.sqrt_nonneg t]

private lemma gaussian_entrywise_ae_ne_zero {μ : Measure ℂ} {T : ℝ}
    (hμ : IsUniformTruncatedGaussian μ T) {A0 B1 : ℂ} (hmax : max ‖A0‖ ‖B1‖ = 1) :
    ∀ᵐ z ∂μ, A0 + B1 * z ≠ 0 := by
  rw [ae_iff]
  have hle : ∀ n : ℕ, μ {z : ℂ | ¬ A0 + B1 * z ≠ 0} ≤
      ENNReal.ofReal (20 * Real.sqrt ((4 * (n + 2 : ℕ) : ℝ)⁻¹)) := by
    intro n
    have ht0 : (0 : ℝ) < (4 * (n + 2 : ℕ) : ℝ)⁻¹ := by positivity
    have ht1 : (4 * (n + 2 : ℕ) : ℝ)⁻¹ < 1 / 4 := by
      rw [one_div]
      refine inv_strictAnti₀ (by norm_num) ?_
      have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      linarith
    have hsub : {z : ℂ | ¬ A0 + B1 * z ≠ 0} ⊆ {z : ℂ | ‖A0 + B1 * z‖ ≤ (4 * (n + 2 : ℕ) : ℝ)⁻¹} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, not_not] at hz ⊢
      rw [hz, norm_zero]
      exact ht0.le
    exact (measure_mono hsub).trans (gaussian_entrywise_small_ball hμ hmax ht0 ht1)
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (20 * Real.sqrt ((4 * (n + 2 : ℕ) : ℝ)⁻¹)))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => (4 * (n + 2 : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
      have hnat : Tendsto (fun n : ℕ => (4 : ℝ) * ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      exact tendsto_inv_atTop_zero.comp hnat
    have hreal : Tendsto (fun n : ℕ => 20 * Real.sqrt ((4 * (n + 2 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hinv).const_mul 20
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

/-- **Uniform Gaussian Lemma 7.2(a)**: with universal exponent `s0 = 1/4` and universal bound
`K_g = 340` (COMPLETELY INDEPENDENT of `T`), every `IsUniformTruncatedGaussian μ T` satisfies
`∫ exp((1/4) * |log ‖A0 + B1 * z‖|) ∂μ ≤ 340` whenever `max ‖A0‖ ‖B1‖ = 1`. -/
private lemma gaussian_entrywise_exp_moment {μ : Measure ℂ} {T : ℝ}
    (hμ : IsUniformTruncatedGaussian μ T) {A0 B1 : ℂ} (hmax : max ‖A0‖ ‖B1‖ = 1) :
    (∀ᵐ z ∂μ, A0 + B1 * z ≠ 0) ∧
    Integrable (fun z : ℂ => Real.log ‖A0 + B1 * z‖) μ ∧
    Integrable (fun z : ℂ => Real.exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B1 * z‖|)) μ ∧
    (∫ z : ℂ, Real.exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B1 * z‖|) ∂μ) ≤ 340 := by
  have : IsProbabilityMeasure μ := hμ.prob
  have hae_ne : ∀ᵐ z ∂μ, A0 + B1 * z ≠ 0 := gaussian_entrywise_ae_ne_zero hμ hmax
  let Z : ℂ → ℂ := fun z => A0 + B1 * z
  have hZ_meas : Measurable Z := measurable_const.add (measurable_const.mul measurable_id)
  have hA0_le : ‖A0‖ ≤ 1 := hmax ▸ le_max_left _ _
  have hB1_le : ‖B1‖ ≤ 1 := hmax ▸ le_max_right _ _
  have hlog_meas : Measurable (fun z : ℂ => Real.log ‖Z z‖) :=
    Real.measurable_log.comp hZ_meas.norm
  have hexp_meas : Measurable (fun z : ℂ => Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)) :=
    Real.measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp hlog_meas))
  -- Split lintegral into `{1/8 ≤ ‖Z z‖}` and dyadic shells `{2^{-(n+4)} ≤ ‖Z z‖ ≤ 2^{-(n+3)}}`
  set S_hi : Set ℂ := {z : ℂ | (1 / 8 : ℝ) ≤ ‖Z z‖}
  let S_sh : ℕ → Set ℂ := fun n =>
    {z : ℂ | (2 : ℝ) ^ (-(n + 4 : ℤ)) ≤ ‖Z z‖ ∧ ‖Z z‖ ≤ (2 : ℝ) ^ (-(n + 3 : ℤ))}
  have hS_hi_meas : MeasurableSet S_hi := measurableSet_le measurable_const hZ_meas.norm
  have hS_sh_meas : ∀ n, MeasurableSet (S_sh n) := fun n =>
    (measurableSet_le measurable_const hZ_meas.norm).inter
      (measurableSet_le hZ_meas.norm measurable_const)
  have hcover : ∀ᵐ z ∂μ,
      ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)) ≤
        S_hi.indicator (fun z => ENNReal.ofReal (2 + ‖z‖)) z +
        ∑' n : ℕ, (S_sh n).indicator (fun _ => ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n)) z := by
    filter_upwards [hae_ne] with z hz
    have hzn_pos : 0 < ‖Z z‖ := norm_pos_iff.mpr hz
    by_cases hhi : (1 / 8 : ℝ) ≤ ‖Z z‖
    · refine le_trans ?_ le_self_add
      rw [Set.indicator_of_mem (show z ∈ S_hi from hhi)]
      apply ENNReal.ofReal_le_ofReal
      by_cases h1 : 1 ≤ ‖Z z‖
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        have hrpow : Real.exp ((1 / 4 : ℝ) * Real.log ‖Z z‖) = ‖Z z‖ ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hzn_pos, mul_comm]
        rw [hrpow]
        have hpow_le : ‖Z z‖ ^ (1 / 4 : ℝ) ≤ ‖Z z‖ := by
          have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at h
        have hZ_le : ‖Z z‖ ≤ 1 + ‖z‖ := by
          calc ‖A0 + B1 * z‖ ≤ ‖A0‖ + ‖B1 * z‖ := norm_add_le _ _
            _ = ‖A0‖ + ‖B1‖ * ‖z‖ := by rw [norm_mul]
            _ ≤ 1 + 1 * ‖z‖ := add_le_add hA0_le (mul_le_mul_of_nonneg_right hB1_le (norm_nonneg z))
            _ = 1 + ‖z‖ := by ring
        linarith
      · push Not at h1
        rw [abs_of_nonpos (Real.log_nonpos hzn_pos.le h1.le)]
        have hlog_le : -Real.log ‖Z z‖ ≤ Real.log 8 := by
          have : Real.log (1 / 8 : ℝ) ≤ Real.log ‖Z z‖ := Real.log_le_log (by norm_num) hhi
          rw [one_div, Real.log_inv] at this
          linarith
        have h8 : Real.exp ((1 / 4 : ℝ) * Real.log 8) ≤ 2 := by
          have h16 : (1 / 4 : ℝ) * Real.log 8 ≤ Real.log 2 := by
            have : Real.log (8 : ℝ) = 3 * Real.log 2 := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
            rw [this]
            linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          calc Real.exp ((1 / 4 : ℝ) * Real.log 8) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h16
            _ = 2 := Real.exp_log (by norm_num)
        calc Real.exp ((1 / 4 : ℝ) * -Real.log ‖Z z‖)
            ≤ Real.exp ((1 / 4 : ℝ) * Real.log 8) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 2 := h8
          _ ≤ 2 + ‖z‖ := by linarith [norm_nonneg z]
    · push Not at hhi
      have hlog_neg : Real.log ‖Z z‖ < 0 := Real.log_neg hzn_pos (by linarith)
      have hex_n : ∃ n : ℕ, (2 : ℝ) ^ (-(n + 4 : ℤ)) ≤ ‖Z z‖ ∧ ‖Z z‖ ≤ (2 : ℝ) ^ (-(n + 3 : ℤ)) := by
        have hex : ∃ m : ℕ, (1 / 8 : ℝ) / ‖Z z‖ < (2 : ℝ) ^ (m + 1) := by
          obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 8 : ℝ) / ‖Z z‖)
          have hpow : ((m : ℝ)) < (2 : ℝ) ^ (m + 1) := by
            have hlt : (m : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self m
            have hle : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
              exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
            linarith
          exact ⟨m, hm.trans hpow⟩
        classical
        let n := Nat.find hex
        have hn_spec : (1 / 8 : ℝ) / ‖Z z‖ < (2 : ℝ) ^ (n + 1) := Nat.find_spec hex
        have hn_lb : (2 : ℝ) ^ n ≤ (1 / 8 : ℝ) / ‖Z z‖ := by
          cases hn : n with
          | zero =>
            simp only [pow_zero]
            rw [le_div_iff₀ hzn_pos, one_mul]
            exact hhi.le
          | succ m =>
            have hnot := Nat.find_min hex (show m < n by omega)
            push Not at hnot
            exact hnot
        refine ⟨n, ?_, ?_⟩
        · have hrew : (2 : ℝ) ^ (-(n + 4 : ℤ)) = (1 / 8 : ℝ) / (2 : ℝ) ^ (n + 1) := by
            rw [_root_.zpow_neg, show (n + 4 : ℤ) = ((n + 1 + 3 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
            norm_num; ring
          rw [hrew, div_le_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ hzn_pos).mp hn_spec
          linarith
        · have hrew : (2 : ℝ) ^ (-(n + 3 : ℤ)) = (1 / 8 : ℝ) / (2 : ℝ) ^ n := by
            rw [_root_.zpow_neg, show (n + 3 : ℤ) = ((n + 3 : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
            norm_num; ring
          rw [hrew, le_div_iff₀ (by positivity)]
          have h1 := (le_div_iff₀ hzn_pos).mp hn_lb
          linarith
      rcases hex_n with ⟨n, hn_lo, hn_hi⟩
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (ENNReal.le_tsum n)
      simp only [Set.indicator_of_mem (show z ∈ S_sh n from ⟨hn_lo, hn_hi⟩)]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_neg hlog_neg]
      have hlog_bound : -Real.log ‖Z z‖ ≤ ((n + 4 : ℕ) : ℝ) * Real.log 2 := by
        have h1 : Real.log ((2 : ℝ) ^ (-(n + 4 : ℤ))) ≤ Real.log ‖Z z‖ :=
          Real.log_le_log (by positivity) hn_lo
        rw [Real.log_zpow] at h1
        have hcast : ((-(n + 4 : ℤ) : ℤ) : ℝ) = -((n + 4 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at h1
        linarith
      calc Real.exp ((1 / 4 : ℝ) * -Real.log ‖Z z‖)
          ≤ Real.exp ((1 / 4 : ℝ) * (((n + 4 : ℕ) : ℝ) * Real.log 2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            calc Real.exp ((1 / 4 : ℝ) * (((n + 4 : ℕ) : ℝ) * Real.log 2))
                = Real.exp (Real.log 2 + Real.log 2 * ((1 / 4 : ℝ) * (n : ℝ))) := by
                  congr 1; push_cast; ring
              _ = Real.exp (Real.log 2) * Real.exp (Real.log 2 * ((1 / 4 : ℝ) * (n : ℝ))) :=
                  Real.exp_add _ _
              _ = 2 * Real.exp (Real.log 2 * ((1 / 4 : ℝ) * (n : ℝ))) := by rw [← h2]
  -- Bound the lintegral of the RHS by `10 + 320 = 330 ≤ 340`
  have hhi_lint : ∫⁻ z, S_hi.indicator (fun z => ENNReal.ofReal (2 + ‖z‖)) z ∂μ ≤ ENNReal.ofReal 10 := by
    have hmono : ∫⁻ z, S_hi.indicator (fun z => ENNReal.ofReal (2 + ‖z‖)) z ∂μ ≤
        ∫⁻ z, ENNReal.ofReal (2 + ‖z‖) ∂μ :=
      lintegral_mono fun z => Set.indicator_le_self S_hi _ z
    have hint2 : Integrable (fun z : ℂ => 2 + ‖z‖) μ := (integrable_const 2).add hμ.int_norm
    rw [← ofReal_integral_eq_lintegral_ofReal hint2
      (Eventually.of_forall fun z => show (0 : ℝ) ≤ 2 + ‖z‖ by linarith [norm_nonneg z])] at hmono
    refine hmono.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [integral_add (integrable_const 2) hμ.int_norm]
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    linarith [hμ.moment1]
  set q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt : q ≤ 7 / 8 := by
    have h1 : q ^ (4 : ℕ) = 1 / 2 := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h2 : (1 / 2 : ℝ) ≤ (7 / 8 : ℝ) ^ (4 : ℕ) := by norm_num
    by_contra hgt
    push Not at hgt
    have h3 : (7 / 8 : ℝ) ^ (4 : ℕ) < q ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  have hsh_lint : ∀ n : ℕ,
      ∫⁻ z, (S_sh n).indicator (fun _ => ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n)) z ∂μ ≤
        ENNReal.ofReal (40 * q ^ n) := by
    intro n
    rw [lintegral_indicator (hS_sh_meas n), lintegral_const, Measure.restrict_apply_univ]
    have htn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n + 3 : ℤ)) := by positivity
    have htn_lt : (2 : ℝ) ^ (-(n + 3 : ℤ)) < 1 / 4 := by
      have hrew : (2 : ℝ) ^ (-(n + 3 : ℤ)) = ((2 : ℝ) ^ (n + 3))⁻¹ := by
        rw [_root_.zpow_neg, show (n + 3 : ℤ) = ((n + 3 : ℕ) : ℤ) by omega, zpow_natCast]
      rw [hrew, one_div]
      refine inv_strictAnti₀ (by norm_num) ?_
      calc (4 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsub : S_sh n ⊆ {z : ℂ | ‖Z z‖ ≤ (2 : ℝ) ^ (-(n + 3 : ℤ))} := fun z hz => hz.2
    have hmeas_bd : μ (S_sh n) ≤ ENNReal.ofReal (20 * Real.sqrt ((2 : ℝ) ^ (-(n + 3 : ℤ)))) :=
      (measure_mono hsub).trans (gaussian_entrywise_small_ball hμ hmax htn_pos htn_lt)
    calc ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n) * μ (S_sh n)
        ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n) *
          ENNReal.ofReal (20 * Real.sqrt ((2 : ℝ) ^ (-(n + 3 : ℤ)))) := by gcongr
      _ = ENNReal.ofReal ((2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n) *
            (20 * Real.sqrt ((2 : ℝ) ^ (-(n + 3 : ℤ))))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (40 * q ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (-(n + 3 : ℤ))) ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast; linarith
          have hprod_eq : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n = q ^ n := by
            rw [← mul_pow]
            congr 1
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            dsimp only [q]; congr 1; ring
          have h1 : (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n) * (20 * Real.sqrt ((2 : ℝ) ^ (-(n + 3 : ℤ)))) ≤
              (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n) * (20 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) (by positivity)
          linarith [show (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n) * (20 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) =
              40 * q ^ n by rw [← hprod_eq]; ring]
  have hsum_lint : ∫⁻ z, (∑' n : ℕ, (S_sh n).indicator
      (fun _ => ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n)) z) ∂μ ≤ ENNReal.ofReal 320 := by
    rw [lintegral_tsum (fun n => (measurable_const.indicator (hS_sh_meas n)).aemeasurable)]
    have hgeom : Summable (fun n : ℕ => 40 * q ^ n) :=
      (summable_geometric_of_lt_one hq_pos.le (by linarith)).mul_left 40
    calc ∑' n : ℕ, ∫⁻ z, (S_sh n).indicator
            (fun _ => ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n)) z ∂μ
        ≤ ∑' n : ℕ, ENNReal.ofReal (40 * q ^ n) := ENNReal.tsum_le_tsum hsh_lint
      _ = ENNReal.ofReal (∑' n : ℕ, 40 * q ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom).symm
      _ ≤ ENNReal.ofReal 320 := by
          apply ENNReal.ofReal_le_ofReal
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le (by linarith)]
          have h1mq : (1 / 8 : ℝ) ≤ 1 - q := by linarith
          have hinv : (1 - q)⁻¹ ≤ 8 := by
            have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) h1mq
            simpa using this
          linarith
  have htotal_lint : ∫⁻ z, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)) ∂μ ≤
      ENNReal.ofReal 340 := by
    calc ∫⁻ z, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)) ∂μ
        ≤ ∫⁻ z, (S_hi.indicator (fun z => ENNReal.ofReal (2 + ‖z‖)) z +
            ∑' n : ℕ, (S_sh n).indicator
              (fun _ => ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n)) z) ∂μ :=
          lintegral_mono_ae hcover
      _ = (∫⁻ z, S_hi.indicator (fun z => ENNReal.ofReal (2 + ‖z‖)) z ∂μ) +
          (∫⁻ z, (∑' n : ℕ, (S_sh n).indicator
            (fun _ => ENNReal.ofReal (2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n)) z) ∂μ) :=
          lintegral_add_left (Measurable.indicator (ENNReal.measurable_ofReal.comp
            (measurable_const.add continuous_norm.measurable)) hS_hi_meas) _
      _ ≤ ENNReal.ofReal 10 + ENNReal.ofReal 320 := add_le_add hhi_lint hsum_lint
      _ = ENNReal.ofReal 330 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal 340 := ENNReal.ofReal_le_ofReal (by norm_num)
  have hexp_int : Integrable (fun z : ℂ => Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)) μ := by
    refine ⟨hexp_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun z : ℂ => ‖Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)‖ₑ) =
        fun z => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)) := by
      ext z; rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]
    exact lt_of_le_of_lt htotal_lint ENNReal.ofReal_lt_top
  have hlog_int : Integrable (fun z : ℂ => Real.log ‖Z z‖) μ := by
    refine Integrable.mono' (hexp_int.const_mul 4) hlog_meas.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have h1 := Real.add_one_le_exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|)
    linarith
  have hexp_le : (∫ z : ℂ, Real.exp ((1 / 4 : ℝ) * |Real.log ‖Z z‖|) ∂μ) ≤ 340 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hexp_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) htotal_lint
  exact ⟨hae_ne, hlog_int, hexp_int, hexp_le⟩

/-- Universal rotation-continuity modulus for truncated Gaussians (independent of `T`). -/
private def gaussRotModulus (u : ℝ) : ℝ :=
  8 * Real.sqrt |u| + 5440 * |u| ^ (1 / 8 : ℝ)

private lemma gaussRotModulus_tendsto : Tendsto gaussRotModulus (nhds 0) (nhds 0) := by
  have hcont : Continuous gaussRotModulus :=
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).add
      (continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).comp continuous_abs))
  have h0 : gaussRotModulus 0 = 0 := by simp [gaussRotModulus]
  simpa [h0] using hcont.tendsto 0

private lemma gaussRotModulus_nonneg (u : ℝ) : 0 ≤ gaussRotModulus u := by
  unfold gaussRotModulus
  have h1 : 0 ≤ Real.sqrt |u| := Real.sqrt_nonneg _
  have h2 : 0 ≤ |u| ^ (1 / 8 : ℝ) := Real.rpow_nonneg (abs_nonneg u) _
  positivity

/-- **Uniform Gaussian Lemma 7.2(b)** (rotation continuity, uniform in `T`). -/
private lemma gaussian_entrywise_rotation_continuity {μ : Measure ℂ} {T : ℝ}
    (hμ : IsUniformTruncatedGaussian μ T) {A0 B1 : ℂ} (hmax : max ‖A0‖ ‖B1‖ = 1) (τ : ℝ) :
    |(∫ z : ℂ, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖ ∂μ) -
     (∫ z : ℂ, Real.log ‖A0 + B1 * z‖ ∂μ)| ≤ gaussRotModulus |τ| := by
  have : IsProbabilityMeasure μ := hμ.prob
  have hphase : ‖Complex.exp (Complex.I * (τ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
  have hmax_τ : max ‖A0‖ ‖Complex.exp (Complex.I * (τ : ℂ)) * B1‖ = 1 := by
    simpa [norm_mul, hphase] using hmax
  obtain ⟨hae0, hint0, hexp0_int, hexp0_le⟩ := gaussian_entrywise_exp_moment hμ hmax
  obtain ⟨haeτ, hintτ, hexpτ_int, hexpτ_le⟩ := gaussian_entrywise_exp_moment hμ hmax_τ
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_self, abs_zero]
    exact gaussRotModulus_nonneg 0
  have hτ_pos : 0 < |τ| := abs_pos.mpr hτ0
  by_cases hbig : (1 / 16 : ℝ) ≤ |τ|
  · have hbound_log : ∀ {B' : ℂ}, max ‖A0‖ ‖B'‖ = 1 →
        |∫ z : ℂ, Real.log ‖A0 + B' * z‖ ∂μ| ≤ 1360 := by
      intro B' hmax'
      obtain ⟨_, hint', hexp', hexp_le'⟩ := gaussian_entrywise_exp_moment hμ hmax'
      calc |∫ z : ℂ, Real.log ‖A0 + B' * z‖ ∂μ|
          ≤ ∫ z : ℂ, |Real.log ‖A0 + B' * z‖| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ z : ℂ, (4 * Real.exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B' * z‖|)) ∂μ := by
            refine integral_mono hint'.abs (hexp'.const_mul 4) fun z => ?_
            linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B' * z‖|)]
        _ = 4 * ∫ z : ℂ, Real.exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B' * z‖|) ∂μ :=
            integral_const_mul _ _
        _ ≤ 4 * 340 := by linarith
        _ = 1360 := by norm_num
    have h1 := hbound_log hmax_τ
    have h2 := hbound_log hmax
    have hrpow_ge : (1 / 2 : ℝ) ≤ |τ| ^ (1 / 8 : ℝ) := by
      have h16 : (1 / 2 : ℝ) ≤ (1 / 16 : ℝ) ^ (1 / 8 : ℝ) := by
        have hrhs : ((1 / 16 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = 1 / 16 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
          norm_num
        have hpow : (1 / 2 : ℝ) ^ (8 : ℕ) ≤ ((1 / 16 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) := by
          rw [hrhs]; norm_num
        by_contra hlt
        push Not at hlt
        have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : 8 ≠ 0)
        linarith
      exact h16.trans (Real.rpow_le_rpow (by norm_num) hbig (by norm_num))
    have hdiff : |(∫ z : ℂ, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖ ∂μ) -
        (∫ z : ℂ, Real.log ‖A0 + B1 * z‖ ∂μ)| ≤ 2720 := by
      calc _ ≤ |∫ z : ℂ, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖ ∂μ| +
              |∫ z : ℂ, Real.log ‖A0 + B1 * z‖ ∂μ| := abs_sub _ _
        _ ≤ 1360 + 1360 := add_le_add h1 h2
        _ = 2720 := by norm_num
    unfold gaussRotModulus
    rw [abs_abs]
    nlinarith [Real.sqrt_nonneg |τ|]
  · push Not at hbig
    -- Small `|τ| < 1/16`: split at `t = √|τ| ∈ (0, 1/4)`
    set t : ℝ := Real.sqrt |τ|
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hτ_pos
    have ht_lt1 : t < 1 := by
      have : Real.sqrt |τ| < Real.sqrt 1 := Real.sqrt_lt_sqrt (abs_nonneg τ) (by linarith)
      simpa using this
    have htail_clip : ∀ {B' : ℂ}, max ‖A0‖ ‖B'‖ = 1 →
        Integrable (fun z : ℂ => Real.log (max t ‖A0 + B' * z‖)) μ ∧
        |(∫ z : ℂ, Real.log (max t ‖A0 + B' * z‖) ∂μ) -
          (∫ z : ℂ, Real.log ‖A0 + B' * z‖ ∂μ)| ≤ 1360 * |τ| ^ (1 / 8 : ℝ) := by
      intro B' hmax'
      obtain ⟨hae', hint', hexp', hexp_le'⟩ := gaussian_entrywise_exp_moment hμ hmax'
      have hmeas_clip : Measurable (fun z : ℂ => Real.log (max t ‖A0 + B' * z‖)) :=
        Real.measurable_log.comp (measurable_const.max
          (measurable_const.add (measurable_const.mul measurable_id)).norm)
      have hdiff_pt : ∀ᵐ z ∂μ,
          ‖Real.log (max t ‖A0 + B' * z‖) - Real.log ‖A0 + B' * z‖‖ ≤
            4 * t ^ (1 / 4 : ℝ) * Real.exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B' * z‖|) := by
        filter_upwards [hae'] with z hne
        set r : ℝ := ‖A0 + B' * z‖
        have hr_pos : 0 < r := norm_pos_iff.mpr hne
        have hnonneg : 0 ≤ Real.log (max t r) - Real.log r :=
          sub_nonneg.mpr (Real.log_le_log hr_pos (le_max_right t r))
        rw [Real.norm_of_nonneg hnonneg]
        by_cases htr : t ≤ r
        · rw [max_eq_right htr, sub_self]
          positivity
        · push Not at htr
          rw [max_eq_left htr.le, ← Real.log_div ht_pos.ne' hr_pos.ne']
          have hlog_le : Real.log (t / r) ≤ 4 * (t / r) ^ (1 / 4 : ℝ) := by
            have h1 : Real.log ((t / r) ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log (t / r) :=
              Real.log_rpow (div_pos ht_pos hr_pos) (1 / 4 : ℝ)
            have h2 : Real.log ((t / r) ^ (1 / 4 : ℝ)) ≤ (t / r) ^ (1 / 4 : ℝ) :=
              le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos ht_pos hr_pos) _))
                (by linarith)
            linarith
          have hdiv_rpow : (t / r) ^ (1 / 4 : ℝ) = t ^ (1 / 4 : ℝ) * Real.exp ((1 / 4 : ℝ) * |Real.log r|) := by
            rw [Real.div_rpow ht_pos.le hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le,
              Real.rpow_def_of_pos hr_pos]
            have hr_lt1 : r < 1 := htr.trans ht_lt1
            have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
            rw [abs_of_neg hlog_neg]
            congr 2; ring
          rw [hdiv_rpow] at hlog_le
          linarith
      have hdiff_int : Integrable (fun z : ℂ => Real.log (max t ‖A0 + B' * z‖) - Real.log ‖A0 + B' * z‖) μ :=
        Integrable.mono' (hexp'.const_mul (4 * t ^ (1 / 4 : ℝ)))
          (hmeas_clip.aestronglyMeasurable.sub hint'.aestronglyMeasurable) hdiff_pt
      have hclip_int : Integrable (fun z : ℂ => Real.log (max t ‖A0 + B' * z‖)) μ := by
        have heq : (fun z : ℂ => Real.log (max t ‖A0 + B' * z‖)) =
            (fun z : ℂ => (Real.log (max t ‖A0 + B' * z‖) - Real.log ‖A0 + B' * z‖) + Real.log ‖A0 + B' * z‖) := by
          ext z; ring
        rw [heq]
        exact hdiff_int.add hint'
      have hbound : |(∫ z : ℂ, Real.log (max t ‖A0 + B' * z‖) ∂μ) -
          (∫ z : ℂ, Real.log ‖A0 + B' * z‖ ∂μ)| ≤ 1360 * |τ| ^ (1 / 8 : ℝ) := by
        rw [← integral_sub hclip_int hint']
        have h1 : |∫ z : ℂ, (Real.log (max t ‖A0 + B' * z‖) - Real.log ‖A0 + B' * z‖) ∂μ| ≤
            ∫ z : ℂ, ‖Real.log (max t ‖A0 + B' * z‖) - Real.log ‖A0 + B' * z‖‖ ∂μ := by
          simpa [Real.norm_eq_abs] using abs_integral_le_integral_abs
        have h2 : ∫ z : ℂ, ‖Real.log (max t ‖A0 + B' * z‖) - Real.log ‖A0 + B' * z‖‖ ∂μ ≤
            ∫ z : ℂ, (4 * t ^ (1 / 4 : ℝ) * Real.exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B' * z‖|)) ∂μ :=
          integral_mono_ae hdiff_int.norm (hexp'.const_mul (4 * t ^ (1 / 4 : ℝ))) hdiff_pt
        rw [integral_const_mul] at h2
        have ht_rpow : t ^ (1 / 4 : ℝ) = |τ| ^ (1 / 8 : ℝ) := by
          dsimp only [t]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg τ)]
          norm_num
        rw [ht_rpow] at h2
        have h3 : 4 * |τ| ^ (1 / 8 : ℝ) * ∫ z : ℂ, Real.exp ((1 / 4 : ℝ) * |Real.log ‖A0 + B' * z‖|) ∂μ ≤
            1360 * |τ| ^ (1 / 8 : ℝ) := by
          have hnn : 0 ≤ |τ| ^ (1 / 8 : ℝ) := Real.rpow_nonneg (abs_nonneg τ) _
          nlinarith
        exact h1.trans (h2.trans h3)
      exact ⟨hclip_int, hbound⟩
    obtain ⟨hclip0_int, htail0⟩ := htail_clip hmax
    obtain ⟨hclipτ_int, htailτ⟩ := htail_clip hmax_τ
    have hclip_diff : |(∫ z : ℂ, Real.log (max t ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖) ∂μ) -
        (∫ z : ℂ, Real.log (max t ‖A0 + B1 * z‖) ∂μ)| ≤ 8 * Real.sqrt |τ| := by
      rw [← integral_sub hclipτ_int hclip0_int]
      have hB1_le : ‖B1‖ ≤ 1 := hmax ▸ le_max_right _ _
      have hpt : ∀ z : ℂ,
          |Real.log (max t ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖) -
            Real.log (max t ‖A0 + B1 * z‖)| ≤ Real.sqrt |τ| * ‖z‖ := by
        intro z
        have hstep := AmoebaRonkin.entrywise_log_clipping_and_continuity.2.2 A0 B1 z ‖z‖ τ
          hτ_pos hB1_le le_rfl
        simpa [t, mul_comm] using hstep
      calc |∫ z : ℂ, (Real.log (max t ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖) -
              Real.log (max t ‖A0 + B1 * z‖)) ∂μ|
          ≤ ∫ z : ℂ, |Real.log (max t ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖) -
              Real.log (max t ‖A0 + B1 * z‖)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ z : ℂ, (Real.sqrt |τ| * ‖z‖) ∂μ :=
            integral_mono (hclipτ_int.sub hclip0_int).abs (hμ.int_norm.const_mul (Real.sqrt |τ|)) hpt
        _ = Real.sqrt |τ| * ∫ z : ℂ, ‖z‖ ∂μ := integral_const_mul _ _
        _ ≤ Real.sqrt |τ| * 8 := mul_le_mul_of_nonneg_left hμ.moment1 (Real.sqrt_nonneg _)
        _ = 8 * Real.sqrt |τ| := by ring
    have htri : |(∫ z : ℂ, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖ ∂μ) -
        (∫ z : ℂ, Real.log ‖A0 + B1 * z‖ ∂μ)| ≤
        |(∫ z : ℂ, Real.log (max t ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖) ∂μ) -
          (∫ z : ℂ, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖ ∂μ)| +
        |(∫ z : ℂ, Real.log (max t ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖) ∂μ) -
          (∫ z : ℂ, Real.log (max t ‖A0 + B1 * z‖) ∂μ)| +
        |(∫ z : ℂ, Real.log (max t ‖A0 + B1 * z‖) ∂μ) -
          (∫ z : ℂ, Real.log ‖A0 + B1 * z‖ ∂μ)| := by
      set a := ∫ z : ℂ, Real.log ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖ ∂μ
      set b := ∫ z : ℂ, Real.log ‖A0 + B1 * z‖ ∂μ
      set a' := ∫ z : ℂ, Real.log (max t ‖A0 + Complex.exp (Complex.I * (τ : ℂ)) * B1 * z‖) ∂μ
      set b' := ∫ z : ℂ, Real.log (max t ‖A0 + B1 * z‖) ∂μ
      have hid : a - b = -(a' - a) + (a' - b') + (b' - b) := by ring
      rw [hid]
      calc |-(a' - a) + (a' - b') + (b' - b)|
          ≤ |-(a' - a) + (a' - b')| + |b' - b| := abs_add_le _ _
        _ ≤ (|-(a' - a)| + |a' - b'|) + |b' - b| := by gcongr; exact abs_add_le _ _
        _ = |a' - a| + |a' - b'| + |b' - b| := by rw [abs_neg]
    unfold gaussRotModulus
    rw [abs_abs]
    have hnn : 0 ≤ |τ| ^ (1 / 8 : ℝ) := Real.rpow_nonneg (abs_nonneg τ) _
    linarith

/-- **Multiaffine nonvanishing and integrability** on any product of `IsUniformTruncatedGaussian`
measures, lifted directly from `WP8a_EntrywiseAndRotation.multiaffine_ae_ne_zero_and_integrable_log`
via coordinatewise clamping on the full-measure ball `{‖z‖ ≤ T}`. -/
private lemma gaussian_multiaffine_ae_ne_zero_and_integrable_log {M : ℕ}
    (μ : Fin M → Measure ℂ) {T : ℝ} (hT : 3 ≤ T)
    (hμ : ∀ i : Fin M, IsUniformTruncatedGaussian (μ i) T)
    (P : (Fin M → ℂ) → ℂ) (hP_ma : IsMultiaffine P) (hP_ne : ∃ z, P z ≠ 0) :
    (∀ᵐ z ∂(Measure.pi μ), P z ≠ 0) ∧
    Integrable (fun z : Fin M → ℂ => Real.log ‖P z‖) (Measure.pi μ) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).prob
  let clamp : ℂ → ℂ := fun w => if ‖w‖ ≤ T then w else 0
  have hclamp_meas : Measurable clamp :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_id measurable_const
  let ξc : Fin M → (Fin M → ℂ) → ℂ := fun i z => clamp (z i)
  have hind : iIndepFun ξc (Measure.pi μ) := by
    have hbase : iIndepFun (fun (i : Fin M) (z : Fin M → ℂ) => z i) (Measure.pi μ) :=
      iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    exact hbase.comp (fun _ => clamp) (fun _ => hclamp_meas)
  have hcoord_ae : ∀ i : Fin M, ∀ᵐ z ∂(Measure.pi μ), ξc i z = z i := by
    intro i
    have hmp := measurePreserving_eval μ i
    have h1 := hmp.quasiMeasurePreserving.ae (hμ i).ae_bound
    filter_upwards [h1] with z hz
    simp [ξc, clamp, hz]
  have hall_ae : ∀ᵐ z ∂(Measure.pi μ), (fun i => ξc i z) = z := by
    have h2 : ∀ᵐ z ∂(Measure.pi μ), ∀ i : Fin M, ξc i z = z i := ae_all_iff.mpr hcoord_ae
    filter_upwards [h2] with z hz
    ext i; exact hz i
  have hadm : ∀ i : Fin M, IsAdmissibleEntry (Measure.pi μ) T 4 1 (ξc i) := by
    intro i
    refine ⟨hclamp_meas.comp (measurable_pi_apply i), fun z => ?_, fun a t ht _ => ?_⟩
    · dsimp only [ξc, clamp]
      split_ifs with h
      · exact h
      · rw [norm_zero]; linarith
    · have hmeas_eq : (Measure.pi μ) {z | ‖ξc i z - a‖ ≤ t} = (Measure.pi μ) {z | ‖z i - a‖ ≤ t} := by
        refine measure_congr ?_
        filter_upwards [hcoord_ae i] with z hz
        simp [hz]
      rw [hmeas_eq]
      have hms : MeasurableSet {w : ℂ | ‖w - a‖ ≤ t} :=
        measurableSet_le (continuous_norm.measurable.comp (measurable_id.sub measurable_const)) measurable_const
      have hmp := measurePreserving_eval μ i
      have heval : (Measure.pi μ) {z | ‖z i - a‖ ≤ t} = μ i {w : ℂ | ‖w - a‖ ≤ t} :=
        hmp.measure_preimage hms.nullMeasurableSet
      rw [heval]
      simpa [Real.rpow_one] using (hμ i).anti a t ht
  have hres := multiaffine_ae_ne_zero_and_integrable_log (Measure.pi μ) T 4 1
    (by linarith) (by norm_num) zero_lt_one P hP_ma hP_ne ξc hind hadm
  refine ⟨?_, ?_⟩
  · filter_upwards [hres.1, hall_ae] with z hz1 hz2
    rwa [hz2] at hz1
  · refine hres.2.congr ?_
    filter_upwards [hall_ae] with z hz
    rw [hz]

/-! ## Section 3: Uniform Truncated-Gaussian Lemma 7.3 (Common-Phase Rotation) -/

private lemma max_norm_div_eq_one {u0 u1 : ℂ} (hR : 0 < max ‖u0‖ ‖u1‖) :
    max ‖u0 / ((max ‖u0‖ ‖u1‖ : ℝ) : ℂ)‖ ‖u1 / ((max ‖u0‖ ‖u1‖ : ℝ) : ℂ)‖ = 1 := by
  set R : ℝ := max ‖u0‖ ‖u1‖
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  rw [norm_div, norm_div, hRn, div_eq_mul_inv, div_eq_mul_inv,
    ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hR.le), mul_inv_cancel₀ hR.ne']

private lemma piCongrLeft_const_apply {α β Ω : Type*} [MeasurableSpace Ω] (e : α ≃ β)
    (f : α → Ω) (b : β) : MeasurableEquiv.piCongrLeft (fun _ => Ω) e f b = f (e.symm b) := by
  conv_lhs => rw [← Equiv.apply_symm_apply e b]
  change Equiv.piCongrLeft (fun _ => Ω) e f (e (e.symm b)) = f (e.symm b)
  exact Equiv.piCongrLeft_apply_apply (fun _ => Ω) e f (e.symm b)

private lemma piCongrLeft_const_symm_apply {α β Ω : Type*} [MeasurableSpace Ω] (e : α ≃ β)
    (f : β → Ω) (a : α) : (MeasurableEquiv.piCongrLeft (fun _ => Ω) e).symm f a = f (e a) := rfl

private lemma piOptionEquivProd_const_symm_none {ι Ω : Type*} [MeasurableSpace Ω]
    (p : (ι → Ω) × Ω) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).symm p none = p.2 :=
  congrArg Prod.snd ((MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).apply_symm_apply p)

private lemma piOptionEquivProd_const_symm_some {ι Ω : Type*} [MeasurableSpace Ω]
    (p : (ι → Ω) × Ω) (i : ι) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).symm p (some i) = p.1 i :=
  congrFun (congrArg Prod.fst
    ((MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Ω)).apply_symm_apply p)) i

private lemma isMultiaffine_cons {M : ℕ} {P : (Fin (M + 1) → ℂ) → ℂ} (hP : IsMultiaffine P) :
    IsMultiaffine (fun u : Fin M → ℂ => P (Fin.cons 0 u)) ∧
    IsMultiaffine (fun u : Fin M → ℂ => P (Fin.cons 1 u) - P (Fin.cons 0 u)) ∧
    ∀ (t : ℂ) (u : Fin M → ℂ),
      P (Fin.cons t u) = P (Fin.cons 0 u) + (P (Fin.cons 1 u) - P (Fin.cons 0 u)) * t := by
  have hlin : ∀ (t : ℂ) (u : Fin M → ℂ),
      P (Fin.cons t u) = P (Fin.cons 0 u) + (P (Fin.cons 1 u) - P (Fin.cons 0 u)) * t := by
    intro t u
    obtain ⟨A0, B1, hAB⟩ := hP 0 (Fin.cons (α := fun _ => ℂ) 0 u)
    have hupd : ∀ s : ℂ, Function.update (Fin.cons (α := fun _ => ℂ) 0 u) 0 s =
        Fin.cons (α := fun _ => ℂ) s u := fun s => by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    have h0 : P (Fin.cons 0 u) = A0 := by simpa [hupd 0] using hAB 0
    have h1 : P (Fin.cons 1 u) = A0 + B1 := by simpa [hupd 1] using hAB 1
    have ht : P (Fin.cons t u) = A0 + B1 * t := by simpa [hupd t] using hAB t
    rw [ht, h0, h1]; ring
  have hfix : ∀ c : ℂ, IsMultiaffine (fun u : Fin M → ℂ => P (Fin.cons c u)) := by
    intro c j u
    obtain ⟨A0, B1, hAB⟩ := hP j.succ (Fin.cons (α := fun _ => ℂ) c u)
    refine ⟨A0, B1, fun t => ?_⟩
    have hupd : Fin.cons (α := fun _ => ℂ) c (Function.update u j t) =
        Function.update (Fin.cons (α := fun _ => ℂ) c u) j.succ t := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      · intro k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk, Fin.succ_inj]
    dsimp only; rw [hupd]; exact hAB t
  refine ⟨hfix 0, ?_, hlin⟩
  intro j u
  obtain ⟨A0, B1, h1⟩ := hfix 1 j u
  obtain ⟨A0', B1', h0⟩ := hfix 0 j u
  refine ⟨A0 - A0', B1 - B1', fun t => ?_⟩
  dsimp only
  have h1' := h1 t
  have h0' := h0 t
  dsimp only at h1' h0'
  rw [h1', h0']; ring

private lemma isMultiaffine_continuous : ∀ {M : ℕ} {P : (Fin M → ℂ) → ℂ},
    IsMultiaffine P → Continuous P
  | 0, P, _ => by
    have heq : P = fun _ => P 0 := by
      ext x; congr 1; ext i; exact i.elim0
    rw [heq]; exact continuous_const
  | M + 1, P, hP => by
    obtain ⟨h0, h1, hlin⟩ := isMultiaffine_cons hP
    have hc0 : Continuous (fun u : Fin M → ℂ => P (Fin.cons 0 u)) := isMultiaffine_continuous h0
    have hc1 : Continuous (fun u : Fin M → ℂ => P (Fin.cons 1 u) - P (Fin.cons 0 u)) :=
      isMultiaffine_continuous h1
    have heq : P = fun z : Fin (M + 1) → ℂ =>
        P (Fin.cons 0 (Fin.tail z)) +
          (P (Fin.cons 1 (Fin.tail z)) - P (Fin.cons 0 (Fin.tail z))) * z 0 := by
      ext z
      have hcons : Fin.cons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
      simpa [hcons] using hlin (z 0) (Fin.tail z)
    rw [heq]
    have htail : Continuous (fun z : Fin (M + 1) → ℂ => Fin.tail z) :=
      continuous_pi fun i => continuous_apply i.succ
    exact (hc0.comp htail).add ((hc1.comp htail).mul (continuous_apply 0))

private lemma isMultiaffine_analytic_scale : ∀ {M : ℕ} {P : (Fin M → ℂ) → ℂ},
    IsMultiaffine P → ∀ u : Fin M → ℂ,
      AnalyticOnNhd ℂ (fun ζ : ℂ => P (fun j => ζ * u j)) Set.univ
  | 0, P, _, u => by
    have heq : (fun ζ : ℂ => P (fun j : Fin 0 => ζ * u j)) = fun _ => P 0 := by
      ext ζ; congr 1; ext i; exact i.elim0
    rw [heq]; exact analyticOnNhd_const
  | M + 1, P, hP, u => by
    obtain ⟨h0, h1, hlin⟩ := isMultiaffine_cons hP
    have ha0 := isMultiaffine_analytic_scale h0 (Fin.tail u)
    have ha1 := isMultiaffine_analytic_scale h1 (Fin.tail u)
    have heq : (fun ζ : ℂ => P (fun j => ζ * u j)) =
        fun ζ : ℂ => P (Fin.cons 0 (fun j => ζ * Fin.tail u j)) +
          (P (Fin.cons 1 (fun j => ζ * Fin.tail u j)) -
           P (Fin.cons 0 (fun j => ζ * Fin.tail u j))) * (ζ * u 0) := by
      ext ζ
      have hcons : (fun j : Fin (M + 1) => ζ * u j) =
          Fin.cons (ζ * u 0) (fun j => ζ * Fin.tail u j) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]
      rw [hcons]; exact hlin (ζ * u 0) (fun j => ζ * Fin.tail u j)
    rw [heq]
    exact ha0.add (ha1.mul (analyticOnNhd_id.mul analyticOnNhd_const))

private lemma isMultiaffine_equiv {ι : Type*} [DecidableEq ι] {M : ℕ} (e : Fin M ≃ ι)
    {P : (ι → ℂ) → ℂ}
    (hP : ∀ (j : ι) (z : ι → ℂ), ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t) :
    IsMultiaffine (fun w : Fin M → ℂ => P (w ∘ e.symm)) := by
  intro j w
  obtain ⟨A0, B1, hAB⟩ := hP (e j) (w ∘ e.symm)
  refine ⟨A0, B1, fun t => ?_⟩
  have hupd : Function.update w j t ∘ e.symm = Function.update (w ∘ e.symm) (e j) t := by
    ext x
    by_cases hx : x = e j
    · subst hx; simp
    · have hne : e.symm x ≠ j := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
      simp [Function.comp_def, hx, hne]
  dsimp only; rw [hupd]; exact hAB t

private lemma sum_alt_fin_succ {m : ℕ} (F : (Fin (m + 1) → ℂ) → ℂ) :
    (∑ s : Finset (Fin (m + 1)), ((-1 : ℂ) ^ ((m + 1) - s.card)) *
      F (fun i => if i ∈ s then (1 : ℂ) else 0)) =
    ∑ s' : Finset (Fin m), ((-1 : ℂ) ^ (m - s'.card)) *
      (F (Fin.cons 1 (fun i => if i ∈ s' then (1 : ℂ) else 0)) -
       F (Fin.cons 0 (fun i => if i ∈ s' then (1 : ℂ) else 0))) := by
  let S0 : Finset (Finset (Fin (m + 1))) := Finset.univ.filter (fun s => (0 : Fin (m + 1)) ∉ s)
  let S1 : Finset (Finset (Fin (m + 1))) := Finset.univ.filter (fun s => (0 : Fin (m + 1)) ∈ s)
  have hpart : (∑ s : Finset (Fin (m + 1)), ((-1 : ℂ) ^ ((m + 1) - s.card)) *
        F (fun i => if i ∈ s then (1 : ℂ) else 0)) =
      (∑ s ∈ S1, ((-1 : ℂ) ^ ((m + 1) - s.card)) * F (fun i => if i ∈ s then (1 : ℂ) else 0)) +
      (∑ s ∈ S0, ((-1 : ℂ) ^ ((m + 1) - s.card)) * F (fun i => if i ∈ s then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ s)]
  rw [hpart]
  let f0 : Finset (Fin m) → Finset (Fin (m + 1)) := fun s' => s'.image Fin.succ
  let f1 : Finset (Fin m) → Finset (Fin (m + 1)) := fun s' => insert 0 (s'.image Fin.succ)
  have hf0_sum : ∑ s ∈ S0, ((-1 : ℂ) ^ ((m + 1) - s.card)) * F (fun i => if i ∈ s then (1 : ℂ) else 0) =
      ∑ s' : Finset (Fin m), -(((-1 : ℂ) ^ (m - s'.card)) *
        F (Fin.cons 0 (fun i => if i ∈ s' then (1 : ℂ) else 0))) := by
    symm
    refine Finset.sum_nbij' f0 (fun s => Finset.univ.filter fun j : Fin m => j.succ ∈ s)
      ?_ ?_ ?_ ?_ ?_
    · intro s' _; simp [S0, f0]
    · intro s _; exact Finset.mem_univ _
    · intro s' _; ext j; simp [f0]
    · intro s hs
      have h0 : (0 : Fin (m + 1)) ∉ s := (Finset.mem_filter.mp hs).2
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [f0, h0]
      · intro j; simp [f0]
    · intro s' _
      have hcard : (f0 s').card = s'.card := Finset.card_image_of_injective s' (Fin.succ_injective m)
      have hle : s'.card ≤ m := (Finset.card_le_univ s').trans (by simp)
      have hpow : (-1 : ℂ) ^ (m + 1 - (f0 s').card) = -((-1 : ℂ) ^ (m - s'.card)) := by
        rw [hcard, show m + 1 - s'.card = (m - s'.card) + 1 by omega, pow_succ]; ring
      have hvec : (fun i : Fin (m + 1) => if i ∈ f0 s' then (1 : ℂ) else 0) =
          Fin.cons 0 (fun i => if i ∈ s' then (1 : ℂ) else 0) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [f0]
      rw [hpow, hvec]; ring
  have hf1_sum : ∑ s ∈ S1, ((-1 : ℂ) ^ ((m + 1) - s.card)) * F (fun i => if i ∈ s then (1 : ℂ) else 0) =
      ∑ s' : Finset (Fin m), ((-1 : ℂ) ^ (m - s'.card)) *
        F (Fin.cons 1 (fun i => if i ∈ s' then (1 : ℂ) else 0)) := by
    symm
    refine Finset.sum_nbij' f1 (fun s => Finset.univ.filter fun j : Fin m => j.succ ∈ s)
      ?_ ?_ ?_ ?_ ?_
    · intro s' _; simp [S1, f1]
    · intro s _; exact Finset.mem_univ _
    · intro s' _; ext j; simp [f1]
    · intro s hs
      have h0 : (0 : Fin (m + 1)) ∈ s := (Finset.mem_filter.mp hs).2
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [f1, h0]
      · intro j; simp [f1]
    · intro s' _
      have h0n : (0 : Fin (m + 1)) ∉ s'.image Fin.succ := by simp
      have hcard : (f1 s').card = s'.card + 1 := by
        dsimp only [f1]
        rw [Finset.card_insert_of_notMem h0n, Finset.card_image_of_injective s' (Fin.succ_injective m)]
      have hvec : (fun i : Fin (m + 1) => if i ∈ f1 s' then (1 : ℂ) else 0) =
          Fin.cons 1 (fun i => if i ∈ s' then (1 : ℂ) else 0) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [f1]
      rw [hcard, show m + 1 - (s'.card + 1) = m - s'.card by omega, hvec]
  rw [hf1_sum, hf0_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => by ring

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
  have hg0_eq : g 0 = Q 0 := by dsimp only [g]; congr 1; ext j; simp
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
        have hwnorm_le1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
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

/-- Matched-variable lower bound on `Measure.pi μ` (universal constant `C_int = 1360`,
independent of `T`). -/
private lemma matched_variable_lower_bound_gauss :
    ∀ {M_match M_unm : ℕ} (μ : Fin M_match ⊕ Fin M_unm → Measure ℂ)
      {T : ℝ} (_hT : 3 ≤ T) (_hμ : ∀ i, IsUniformTruncatedGaussian (μ i) T)
      (P : (Fin M_match ⊕ Fin M_unm → ℂ) → ℂ)
      (Q : (Fin M_unm → ℂ) → ℂ),
      (∀ (j : Fin M_match ⊕ Fin M_unm) (z : Fin M_match ⊕ Fin M_unm → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t) →
      IsMultiaffine Q →
      (∀ u : Fin M_unm → ℂ,
        Q u = ∑ s : Finset (Fin M_match),
          ((-1 : ℂ) ^ (M_match - s.card)) *
            P (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)) →
      Q 0 ≠ 0 →
      (∫ u, Real.log ‖Q u‖ ∂(Measure.pi fun j : Fin M_unm => μ (Sum.inr j))) -
        1360 * (M_match : ℝ) ≤
        ∫ z, Real.log ‖P z‖ ∂(Measure.pi μ)
  | 0, M_unm, μ, _T, _hT, hμ, P, Q, _, _, hQ_eq, _ => by
    have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).prob
    let e0 : Fin 0 ⊕ Fin M_unm ≃ Fin M_unm := Equiv.emptySum (Fin 0) (Fin M_unm)
    let em : (Fin 0 ⊕ Fin M_unm → ℂ) ≃ᵐ (Fin M_unm → ℂ) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℂ) e0
    have hmp : MeasurePreserving em (Measure.pi μ) (Measure.pi fun j => μ (Sum.inr j)) := by
      refine ⟨em.measurable, ?_⟩
      have hcomp : μ = (fun j : Fin M_unm => μ (Sum.inr j)) ∘ e0 := by
        ext i; cases i with
        | inl k => exact k.elim0
        | inr j => rfl
      conv_lhs => rw [hcomp]
      exact Measure.pi_map_piCongrLeft e0 (fun j : Fin M_unm => μ (Sum.inr j))
    have hPQ : ∀ z : Fin 0 ⊕ Fin M_unm → ℂ, P z = Q (em z) := by
      intro z
      rw [hQ_eq (em z), Fintype.sum_unique]
      have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
      rw [hdef]
      simp only [Nat.zero_sub, pow_zero, one_mul]
      congr 1; ext i
      cases i with
      | inl k => exact k.elim0
      | inr j =>
        change z (Sum.inr j) = em z j
        rw [piCongrLeft_const_apply]; rfl
    have heq_int : ∫ z, Real.log ‖P z‖ ∂(Measure.pi μ) =
        ∫ u, Real.log ‖Q u‖ ∂(Measure.pi fun j => μ (Sum.inr j)) := by
      calc ∫ z, Real.log ‖P z‖ ∂(Measure.pi μ)
          = ∫ z, Real.log ‖Q (em z)‖ ∂(Measure.pi μ) := by simp_rw [hPQ]
        _ = ∫ u, Real.log ‖Q u‖ ∂(Measure.pi fun j => μ (Sum.inr j)) :=
            hmp.integral_comp' (fun u => Real.log ‖Q u‖)
    rw [heq_int]; simp
  | m + 1, M_unm, μ, T, hT, hμ, P, Q, hP_ma, hQ_ma, hQ_eq, hQ0 => by
    have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).prob
    let μ' : Fin m ⊕ Fin M_unm → Measure ℂ := fun i =>
      match i with
      | Sum.inl k => μ (Sum.inl k.succ)
      | Sum.inr j => μ (Sum.inr j)
    have hμ' : ∀ i, IsUniformTruncatedGaussian (μ' i) T := fun i => by
      cases i with
      | inl k => exact hμ (Sum.inl k.succ)
      | inr j => exact hμ (Sum.inr j)
    have : ∀ i, IsProbabilityMeasure (μ' i) := fun i => (hμ' i).prob
    let lift : ℂ → (Fin m ⊕ Fin M_unm → ℂ) → (Fin (m + 1) ⊕ Fin M_unm → ℂ) :=
      fun w x => Sum.elim (Fin.cons w (x ∘ Sum.inl)) (x ∘ Sum.inr)
    let P1 : (Fin m ⊕ Fin M_unm → ℂ) → ℂ := fun x => P (lift 1 x) - P (lift 0 x)
    let A0x : (Fin m ⊕ Fin M_unm → ℂ) → ℂ := fun x => P (lift 0 x)
    have hP_aff_w : ∀ (w : ℂ) (x : Fin m ⊕ Fin M_unm → ℂ), P (lift w x) = A0x x + P1 x * w := by
      intro w x
      obtain ⟨a0, b1, hAB⟩ := hP_ma (Sum.inl 0) (lift 0 x)
      have hupd : ∀ t : ℂ, Function.update (lift 0 x) (Sum.inl 0) t = lift t x := fun t => by
        ext i; cases i with
        | inl k => refine Fin.cases ?_ ?_ k <;> simp [lift]
        | inr j => simp [lift]
      have h0 : P (lift 0 x) = a0 := by simpa [hupd 0] using hAB 0
      have h1 : P (lift 1 x) = a0 + b1 := by simpa [hupd 1] using hAB 1
      have hw : P (lift w x) = a0 + b1 * w := by simpa [hupd w] using hAB w
      rw [hw, show P1 x = b1 by dsimp only [P1]; rw [h1, h0]; ring, show A0x x = a0 from h0]
    have hP1_ma : ∀ (j : Fin m ⊕ Fin M_unm) (x : Fin m ⊕ Fin M_unm → ℂ),
        ∃ (a0 b1 : ℂ), ∀ t : ℂ, P1 (Function.update x j t) = a0 + b1 * t := by
      intro j x
      have hlift_upd : ∀ (c t : ℂ),
          lift c (Function.update x j t) = Function.update (lift c x) (Sum.map Fin.succ id j) t := by
        intro c t; ext i
        cases j with
        | inl j0 =>
          cases i with
          | inl k =>
            refine Fin.cases ?_ ?_ k
            · simp [lift, Function.update_of_ne (Fin.succ_ne_zero j0).symm]
            · intro k'; by_cases hk : k' = j0 <;> simp [lift, hk, Fin.succ_inj]
          | inr r => simp [lift]
        | inr j0 =>
          cases i with
          | inl k => refine Fin.cases ?_ ?_ k <;> simp [lift]
          | inr r => by_cases hr : r = j0 <;> simp [lift, hr]
      obtain ⟨a1, b1, h1⟩ := hP_ma (Sum.map Fin.succ id j) (lift 1 x)
      obtain ⟨a0, b0, h0⟩ := hP_ma (Sum.map Fin.succ id j) (lift 0 x)
      refine ⟨a1 - a0, b1 - b0, fun t => ?_⟩
      dsimp only [P1]; rw [hlift_upd 1 t, hlift_upd 0 t, h1 t, h0 t]; ring
    have hQ_from_P1 : ∀ u : Fin M_unm → ℂ,
        Q u = ∑ s' : Finset (Fin m), ((-1 : ℂ) ^ (m - s'.card)) *
          P1 (Sum.elim (fun i => if i ∈ s' then (1 : ℂ) else 0) u) := by
      intro u
      rw [hQ_eq u]
      have h := sum_alt_fin_succ (fun v : Fin (m + 1) → ℂ => P (Sum.elim v u))
      rw [h]
      refine Finset.sum_congr rfl fun s' _ => ?_
      congr 1
    have hP1_ne : ∃ x, P1 x ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : Q 0 = 0 := by
        rw [hQ_from_P1 0]
        exact Finset.sum_eq_zero fun s' _ => by rw [hall _]; ring
      exact hQ0 h0
    have hP_ne : ∃ z, P z ≠ 0 := by
      rcases hP1_ne with ⟨x, hx⟩
      by_cases h1 : P (lift 1 x) = 0
      · exact ⟨lift 0 x, fun h0 => hx (by dsimp only [P1]; rw [h1, h0, sub_zero])⟩
      · exact ⟨lift 1 x, h1⟩
    -- Equivalence `(Fin (m + 1) ⊕ Fin M_unm → ℂ) ≃ᵐ ℂ × (Fin m ⊕ Fin M_unm → ℂ)`
    let eIdx : Fin (m + 1) ⊕ Fin M_unm ≃ Option (Fin m ⊕ Fin M_unm) :=
      { toFun := fun i => match i with
          | Sum.inl k => Fin.cases none (fun k' => some (Sum.inl k')) k
          | Sum.inr j => some (Sum.inr j)
        invFun := fun o => match o with
          | none => Sum.inl 0
          | some (Sum.inl k') => Sum.inl k'.succ
          | some (Sum.inr j) => Sum.inr j
        left_inv := fun i => by cases i with
          | inl k => refine Fin.cases rfl (fun _ => rfl) k
          | inr j => rfl
        right_inv := fun o => by cases o with
          | none => rfl
          | some x => cases x <;> rfl }
    let eMeas : (Fin (m + 1) ⊕ Fin M_unm → ℂ) ≃ᵐ ℂ × (Fin m ⊕ Fin M_unm → ℂ) :=
      ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) eIdx).trans
        (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ))).trans MeasurableEquiv.prodComm
    have hmp : MeasurePreserving eMeas (Measure.pi μ) ((μ (Sum.inl 0)).prod (Measure.pi μ')) := by
      let μOpt : Option (Fin m ⊕ Fin M_unm) → Measure ℂ := fun o =>
        match o with
        | none => μ (Sum.inl 0)
        | some i => μ' i
      have : ∀ o, IsProbabilityMeasure (μOpt o) := fun o => by
        cases o with
        | none => exact ‹∀ i, IsProbabilityMeasure (μ i)› (Sum.inl 0)
        | some i => exact (hμ' i).prob
      have hμOpt_eq : ∀ i, μOpt (eIdx i) = μ i := fun i => by
        cases i with
        | inl k => refine Fin.cases rfl (fun _ => rfl) k
        | inr j => rfl
      have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) eIdx)
          (Measure.pi μ) (Measure.pi μOpt) := by
        refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℂ) eIdx).measurable, ?_⟩
        have hcomp : μ = μOpt ∘ eIdx := funext fun i => (hμOpt_eq i).symm
        rw [hcomp]
        exact Measure.pi_map_piCongrLeft eIdx μOpt
      have h2_symm : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ)).symm
          ((Measure.pi μ').prod (μ (Sum.inl 0))) (Measure.pi μOpt) :=
        ⟨(MeasurableEquiv.piOptionEquivProd (fun _ => ℂ)).symm.measurable,
          Measure.pi_map_piOptionEquivProd μOpt⟩
      have h2 : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ))
          (Measure.pi μOpt) ((Measure.pi μ').prod (μ (Sum.inl 0))) := h2_symm.symm
      have h3 : MeasurePreserving MeasurableEquiv.prodComm
          ((Measure.pi μ').prod (μ (Sum.inl 0))) ((μ (Sum.inl 0)).prod (Measure.pi μ')) :=
        Measure.measurePreserving_swap
      exact h3.comp (h2.comp h1)
    have heMeas_symm : ∀ (w : ℂ) (x : Fin m ⊕ Fin M_unm → ℂ), eMeas.symm (w, x) = lift w x := by
      intro w x; ext i
      change (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ)).symm (x, w) (eIdx i) = lift w x i
      cases i with
      | inl k => refine Fin.cases ?_ ?_ k
                 · simp [eIdx, lift, piOptionEquivProd_const_symm_none]
                 · intro k'; simp [eIdx, lift, piOptionEquivProd_const_symm_some]
      | inr j => simp [eIdx, lift, piOptionEquivProd_const_symm_some]
    -- Integrability of `log ‖P‖` and `log ‖P1‖` via `gaussian_multiaffine_ae_ne_zero_and_integrable_log`
    let efP : Fin (m + 1 + M_unm) ≃ Fin (m + 1) ⊕ Fin M_unm := finSumFinEquiv.symm
    have hP_int : Integrable (fun z => Real.log ‖P z‖) (Measure.pi μ) := by
      have hres := gaussian_multiaffine_ae_ne_zero_and_integrable_log (fun i => μ (efP i)) hT
        (fun i => hμ (efP i)) (fun w => P (w ∘ efP.symm)) (isMultiaffine_equiv efP hP_ma)
        (by rcases hP_ne with ⟨z, hz⟩; exact ⟨z ∘ efP, by simpa [Function.comp_def] using hz⟩)
      have hmp_ef : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP)
          (Measure.pi fun i => μ (efP i)) (Measure.pi μ) := by
        refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP).measurable, ?_⟩
        exact Measure.pi_map_piCongrLeft efP μ
      have h1 := (hmp_ef.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP).measurableEmbedding
        (g := fun z => Real.log ‖P z‖)).mp
      apply h1
      have hfeq : (fun w => Real.log ‖P ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP) w)‖) =
          (fun w => Real.log ‖P (w ∘ efP.symm)‖) := by
        ext w; congr 3; ext i; exact piCongrLeft_const_apply efP w i
      rw [Function.comp_def, hfeq]; exact hres.2
    let efP1 : Fin (m + M_unm) ≃ Fin m ⊕ Fin M_unm := finSumFinEquiv.symm
    have hP1_ae_int : (∀ᵐ x ∂(Measure.pi μ'), P1 x ≠ 0) ∧
        Integrable (fun x => Real.log ‖P1 x‖) (Measure.pi μ') := by
      have hres := gaussian_multiaffine_ae_ne_zero_and_integrable_log (fun i => μ' (efP1 i)) hT
        (fun i => hμ' (efP1 i)) (fun w => P1 (w ∘ efP1.symm)) (isMultiaffine_equiv efP1 hP1_ma)
        (by rcases hP1_ne with ⟨x, hx⟩; exact ⟨x ∘ efP1, by simpa [Function.comp_def] using hx⟩)
      have hmp_ef : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP1)
          (Measure.pi fun i => μ' (efP1 i)) (Measure.pi μ') := by
        refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP1).measurable, ?_⟩
        exact Measure.pi_map_piCongrLeft efP1 μ'
      refine ⟨?_, ?_⟩
      · have h2 := hmp_ef.symm.quasiMeasurePreserving.ae hres.1
        filter_upwards [h2] with x hx
        have heq : ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP1).symm x) ∘ efP1.symm = x := by
          ext i; simp [piCongrLeft_const_symm_apply]
        simpa [heq] using hx
      · have hfeq : (fun w => Real.log ‖P1 ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP1) w)‖) =
            (fun w => Real.log ‖P1 (w ∘ efP1.symm)‖) := by
          ext w; congr 3; ext i; exact piCongrLeft_const_apply efP1 w i
        exact (hmp_ef.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => ℂ) efP1).measurableEmbedding
          (g := fun x => Real.log ‖P1 x‖)).mp (by rw [Function.comp_def, hfeq]; exact hres.2)
    have hP_prod_int : Integrable (fun p : ℂ × (Fin m ⊕ Fin M_unm → ℂ) => Real.log ‖P (lift p.1 p.2)‖)
        ((μ (Sum.inl 0)).prod (Measure.pi μ')) := by
      have h1 := (hmp.symm.integrable_comp_emb eMeas.symm.measurableEmbedding
        (g := fun z => Real.log ‖P z‖)).mpr hP_int
      simpa [Function.comp_def, heMeas_symm] using h1
    have hFub : ∫ z, Real.log ‖P z‖ ∂(Measure.pi μ) =
        ∫ x, (∫ w, Real.log ‖P (lift w x)‖ ∂(μ (Sum.inl 0))) ∂(Measure.pi μ') := by
      rw [← hmp.symm.integral_comp' (fun z => Real.log ‖P z‖)]
      simp_rw [heMeas_symm]
      exact integral_prod_symm _ hP_prod_int
    have hstep_ae : ∀ᵐ x ∂(Measure.pi μ'),
        Real.log ‖P1 x‖ - 1360 ≤ ∫ w, Real.log ‖P (lift w x)‖ ∂(μ (Sum.inl 0)) := by
      filter_upwards [hP1_ae_int.1] with x hx
      have hR_pos : 0 < max ‖A0x x‖ ‖P1 x‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_right _ _)
      set R : ℝ := max ‖A0x x‖ ‖P1 x‖
      set a : ℂ := A0x x / (R : ℂ)
      set b : ℂ := P1 x / (R : ℂ)
      have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hR_pos
      obtain ⟨hae_w, hint_w, hexp_w, hexp_le_w⟩ := gaussian_entrywise_exp_moment (hμ (Sum.inl 0)) hmax_ab
      have hlog_eq : ∀ᵐ w ∂(μ (Sum.inl 0)),
          Real.log ‖P (lift w x)‖ = Real.log R + Real.log ‖a + b * w‖ := by
        filter_upwards [hae_w] with w hw
        rw [hP_aff_w w x]
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
        have hfac : A0x x + P1 x * w = (R : ℂ) * (a + b * w) := by
          dsimp only [a, b]; field_simp [hRne]
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Real.log_mul hR_pos.ne' (norm_ne_zero_iff.mpr hw)]
      have hint_rew : ∫ w, Real.log ‖P (lift w x)‖ ∂(μ (Sum.inl 0)) =
          Real.log R + ∫ w, Real.log ‖a + b * w‖ ∂(μ (Sum.inl 0)) := by
        rw [integral_congr_ae hlog_eq, integral_add (integrable_const _) hint_w]
        simp [integral_const, probReal_univ]
      have habs_le : |∫ w, Real.log ‖a + b * w‖ ∂(μ (Sum.inl 0))| ≤ 1360 := by
        calc |∫ w, Real.log ‖a + b * w‖ ∂(μ (Sum.inl 0))|
            ≤ ∫ w, |Real.log ‖a + b * w‖| ∂(μ (Sum.inl 0)) := abs_integral_le_integral_abs
          _ ≤ ∫ w, (4 * Real.exp ((1 / 4 : ℝ) * |Real.log ‖a + b * w‖|)) ∂(μ (Sum.inl 0)) := by
              refine integral_mono hint_w.abs (hexp_w.const_mul 4) fun w => ?_
              linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * |Real.log ‖a + b * w‖|)]
          _ = 4 * ∫ w, Real.exp ((1 / 4 : ℝ) * |Real.log ‖a + b * w‖|) ∂(μ (Sum.inl 0)) :=
              integral_const_mul _ _
          _ ≤ 4 * 340 := by linarith
          _ = 1360 := by norm_num
      have hlog_P1_le : Real.log ‖P1 x‖ ≤ Real.log R :=
        Real.log_le_log (norm_pos_iff.mpr hx) (le_max_right _ _)
      rw [hint_rew]
      linarith [(abs_le.mp habs_le).1]
    have hstep_int : (∫ x, Real.log ‖P1 x‖ ∂(Measure.pi μ')) - 1360 ≤
        ∫ z, Real.log ‖P z‖ ∂(Measure.pi μ) := by
      rw [hFub]
      have hsub_int : Integrable (fun x => Real.log ‖P1 x‖ - 1360) (Measure.pi μ') :=
        hP1_ae_int.2.sub (integrable_const 1360)
      have hmono := integral_mono_ae hsub_int hP_prod_int.integral_prod_right hstep_ae
      rw [integral_sub hP1_ae_int.2 (integrable_const 1360)] at hmono
      simpa [integral_const, probReal_univ] using hmono
    have hih := matched_variable_lower_bound_gauss μ' hT hμ' P1 Q hP1_ma hQ_ma hQ_from_P1 hQ0
    have hμ'_inr : (fun j : Fin M_unm => μ' (Sum.inr j)) = (fun j : Fin M_unm => μ (Sum.inr j)) := rfl
    rw [hμ'_inr] at hih
    push_cast
    linarith

/-- Coordinate-by-coordinate rotation telescope on `Measure.pi μ_u`. -/
private lemma rotation_telescope_bound_gauss {M_unm : ℕ}
    (μ_u : Fin M_unm → Measure ℂ) {T : ℝ} (hT : 3 ≤ T)
    (hμ : ∀ j, IsUniformTruncatedGaussian (μ_u j) T)
    (Q : (Fin M_unm → ℂ) → ℂ) (hQ_ma : IsMultiaffine Q) (hQ_ne : ∃ u, Q u ≠ 0) (τ : ℝ) :
    |(∫ u, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖ ∂(Measure.pi μ_u)) -
     (∫ u, Real.log ‖Q u‖ ∂(Measure.pi μ_u))| ≤ (M_unm : ℝ) * gaussRotModulus |τ| := by
  have : ∀ j, IsProbabilityMeasure (μ_u j) := fun j => (hμ j).prob
  set ζ : ℂ := Complex.exp (Complex.I * (τ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by dsimp only [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  let Qk : ℕ → (Fin M_unm → ℂ) → ℂ := fun k u => Q (fun j => if j.1 < k then ζ * u j else u j)
  have hQk_ma : ∀ k, IsMultiaffine (Qk k) := by
    intro k j u
    obtain ⟨A0, B1, hAB⟩ := hQ_ma j (fun i => if i.1 < k then ζ * u i else u i)
    by_cases hjk : j.1 < k
    · refine ⟨A0, B1 * ζ, fun t => ?_⟩
      have heq : (fun i : Fin M_unm => if i.1 < k then ζ * Function.update u j t i else Function.update u j t i) =
          Function.update (fun i => if i.1 < k then ζ * u i else u i) j (ζ * t) := by
        ext i; by_cases hi : i = j
        · subst hi; simp [hjk]
        · simp [hi]
      dsimp only [Qk]; rw [heq, hAB (ζ * t)]; ring
    · refine ⟨A0, B1, fun t => ?_⟩
      have heq : (fun i : Fin M_unm => if i.1 < k then ζ * Function.update u j t i else Function.update u j t i) =
          Function.update (fun i => if i.1 < k then ζ * u i else u i) j t := by
        ext i; by_cases hi : i = j
        · subst hi; simp [hjk]
        · simp [hi]
      dsimp only [Qk]; rw [heq, hAB t]
  have hQk_ne : ∀ k, ∃ u, Qk k u ≠ 0 := by
    intro k
    rcases hQ_ne with ⟨u0, hu0⟩
    refine ⟨fun j => if j.1 < k then ζ⁻¹ * u0 j else u0 j, ?_⟩
    have heq : (fun j : Fin M_unm => if j.1 < k then ζ * (if j.1 < k then ζ⁻¹ * u0 j else u0 j)
        else (if j.1 < k then ζ⁻¹ * u0 j else u0 j)) = u0 := by
      ext j; by_cases h : j.1 < k
      · simp only [h, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
      · simp [h]
    dsimp only [Qk]; rw [heq]; exact hu0
  let Ik : ℕ → ℝ := fun k => ∫ u, Real.log ‖Qk k u‖ ∂(Measure.pi μ_u)
  have hstep : ∀ k, k < M_unm → |Ik (k + 1) - Ik k| ≤ gaussRotModulus |τ| := by
    intro k hk
    let j0 : Fin M_unm := ⟨k, hk⟩
    have hQk_res := gaussian_multiaffine_ae_ne_zero_and_integrable_log μ_u hT hμ (Qk k) (hQk_ma k) (hQk_ne k)
    have hQk1_res := gaussian_multiaffine_ae_ne_zero_and_integrable_log μ_u hT hμ (Qk (k + 1)) (hQk_ma (k + 1)) (hQk_ne (k + 1))
    let eOpt : Fin M_unm ≃ Option {i : Fin M_unm // i ≠ j0} :=
      { toFun := fun i => if h : i = j0 then none else some ⟨i, h⟩
        invFun := fun o => match o with
          | none => j0
          | some x => x.1
        left_inv := fun i => by by_cases h : i = j0 <;> simp [h]
        right_inv := fun o => by cases o with
          | none => simp
          | some x => simp [x.2] }
    let eM : (Fin M_unm → ℂ) ≃ᵐ ℂ × ({i : Fin M_unm // i ≠ j0} → ℂ) :=
      ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) eOpt).trans
        (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ))).trans MeasurableEquiv.prodComm
    let μ_other : {i : Fin M_unm // i ≠ j0} → Measure ℂ := fun x => μ_u x.1
    have hmp_opt : MeasurePreserving eM (Measure.pi μ_u) ((μ_u j0).prod (Measure.pi μ_other)) := by
      let μO : Option {i : Fin M_unm // i ≠ j0} → Measure ℂ := fun o =>
        match o with | none => μ_u j0 | some x => μ_u x.1
      have : ∀ o, IsProbabilityMeasure (μO o) := fun o => by
        cases o with
        | none => exact ‹∀ j, IsProbabilityMeasure (μ_u j)› j0
        | some x => exact ‹∀ j, IsProbabilityMeasure (μ_u j)› x.1
      have hcomp : μ_u = μO ∘ eOpt := by
        ext i; by_cases h : i = j0
        · subst h; simp [eOpt, μO]
        · simp [eOpt, μO, h]
      have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) eOpt)
          (Measure.pi μ_u) (Measure.pi μO) := by
        refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℂ) eOpt).measurable, ?_⟩
        rw [hcomp]; exact Measure.pi_map_piCongrLeft eOpt μO
      have h2_symm : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ)).symm
          ((Measure.pi μ_other).prod (μ_u j0)) (Measure.pi μO) :=
        ⟨(MeasurableEquiv.piOptionEquivProd (fun _ => ℂ)).symm.measurable,
          Measure.pi_map_piOptionEquivProd μO⟩
      have h2 : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ))
          (Measure.pi μO) ((Measure.pi μ_other).prod (μ_u j0)) := h2_symm.symm
      have : ∀ x, IsProbabilityMeasure (μ_other x) := fun x => ‹∀ j, IsProbabilityMeasure (μ_u j)› x.1
      have h3 : MeasurePreserving MeasurableEquiv.prodComm
          ((Measure.pi μ_other).prod (μ_u j0)) ((μ_u j0).prod (Measure.pi μ_other)) :=
        Measure.measurePreserving_swap
      exact h3.comp (h2.comp h1)
    let ins : ℂ → ({i : Fin M_unm // i ≠ j0} → ℂ) → (Fin M_unm → ℂ) := fun w y => eM.symm (w, y)
    have hins_apply : ∀ (w : ℂ) (y : {i : Fin M_unm // i ≠ j0} → ℂ) (i : Fin M_unm),
        ins w y i = if h : i = j0 then w else y ⟨i, h⟩ := by
      intro w y i
      change (MeasurableEquiv.piOptionEquivProd (fun _ => ℂ)).symm (y, w) (eOpt i) = _
      by_cases h : i = j0
      · simp [eOpt, h, piOptionEquivProd_const_symm_none]
      · simp [eOpt, h, piOptionEquivProd_const_symm_some]
    have hQk1_eq : ∀ (w : ℂ) (y : {i : Fin M_unm // i ≠ j0} → ℂ),
        Qk (k + 1) (ins w y) = Qk k (ins (ζ * w) y) := by
      intro w y
      dsimp only [Qk]
      congr 1; ext i
      by_cases hi : i = j0
      · subst hi
        have h1 : j0.1 < k + 1 := by simp [j0]
        have h2 : ¬ j0.1 < k := by simp [j0]
        simp [h1, h2, hins_apply]
      · have hiff : i.1 < k + 1 ↔ i.1 < k := by
          have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          omega
        simp [hiff, hins_apply, hi]
    have hI_k_int : Integrable (fun p : ℂ × ({i : Fin M_unm // i ≠ j0} → ℂ) => Real.log ‖Qk k (ins p.1 p.2)‖)
        ((μ_u j0).prod (Measure.pi μ_other)) := by
      exact (hmp_opt.symm.integrable_comp_emb eM.symm.measurableEmbedding
        (g := fun u => Real.log ‖Qk k u‖)).mpr hQk_res.2
    have hI_k1_int : Integrable (fun p : ℂ × ({i : Fin M_unm // i ≠ j0} → ℂ) => Real.log ‖Qk (k + 1) (ins p.1 p.2)‖)
        ((μ_u j0).prod (Measure.pi μ_other)) := by
      exact (hmp_opt.symm.integrable_comp_emb eM.symm.measurableEmbedding
        (g := fun u => Real.log ‖Qk (k + 1) u‖)).mpr hQk1_res.2
    have hIk_eq : Ik k = ∫ y, (∫ w, Real.log ‖Qk k (ins w y)‖ ∂(μ_u j0)) ∂(Measure.pi μ_other) := by
      dsimp only [Ik]
      rw [← hmp_opt.symm.integral_comp' (fun u => Real.log ‖Qk k u‖)]
      exact integral_prod_symm _ hI_k_int
    have hIk1_eq : Ik (k + 1) = ∫ y, (∫ w, Real.log ‖Qk (k + 1) (ins w y)‖ ∂(μ_u j0)) ∂(Measure.pi μ_other) := by
      dsimp only [Ik]
      rw [← hmp_opt.symm.integral_comp' (fun u => Real.log ‖Qk (k + 1) u‖)]
      exact integral_prod_symm _ hI_k1_int
    have hae_pair : ∀ᵐ p ∂((μ_u j0).prod (Measure.pi μ_other)), Qk k (ins p.1 p.2) ≠ 0 :=
      hmp_opt.symm.quasiMeasurePreserving.ae hQk_res.1
    have hae_y : ∀ᵐ y ∂(Measure.pi μ_other), ∃ w : ℂ, Qk k (ins w y) ≠ 0 := by
      have h1 := Measure.ae_ae_of_ae_prod (hae_pair.mono fun _ h => h)
      -- Swap prod order via `Measure.prod_swap`
      have hswap : ∀ᵐ p ∂((Measure.pi μ_other).prod (μ_u j0)), Qk k (ins p.2 p.1) ≠ 0 :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_pair
      filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
      exact hy.exists
    have hpt_y : ∀ᵐ y ∂(Measure.pi μ_other),
        |(∫ w, Real.log ‖Qk (k + 1) (ins w y)‖ ∂(μ_u j0)) -
         (∫ w, Real.log ‖Qk k (ins w y)‖ ∂(μ_u j0))| ≤ gaussRotModulus |τ| := by
      filter_upwards [hae_y] with y ⟨w0, hw0⟩
      obtain ⟨u0, u1, hu⟩ := hQk_ma k j0 (ins 0 y)
      have hupd_ins : ∀ w : ℂ, Function.update (ins 0 y) j0 w = ins w y := fun w => by
        ext i; by_cases hi : i = j0 <;> simp [hi, hins_apply]
      have haff : ∀ w : ℂ, Qk k (ins w y) = u0 + u1 * w := fun w => by
        rw [← hupd_ins w]; exact hu w
      have hR_pos : 0 < max ‖u0‖ ‖u1‖ := by
        by_contra hle
        push Not at hle
        have h0 : u0 = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
        have h1 : u1 = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
        exact hw0 (by rw [haff w0, h0, h1]; simp)
      set R : ℝ := max ‖u0‖ ‖u1‖
      set a : ℂ := u0 / (R : ℂ)
      set b : ℂ := u1 / (R : ℂ)
      have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hR_pos
      have hmax_abζ : max ‖a‖ ‖ζ * b‖ = 1 := by simpa [norm_mul, hζ_norm] using hmax_ab
      obtain ⟨hae0, hint0, _, _⟩ := gaussian_entrywise_exp_moment (hμ j0) hmax_ab
      obtain ⟨haeζ, hintζ, _, _⟩ := gaussian_entrywise_exp_moment (hμ j0) hmax_abζ
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      have hint0_eq : ∫ w, Real.log ‖Qk k (ins w y)‖ ∂(μ_u j0) =
          Real.log R + ∫ w, Real.log ‖a + b * w‖ ∂(μ_u j0) := by
        have hae_eq : ∀ᵐ w ∂(μ_u j0), Real.log ‖Qk k (ins w y)‖ = Real.log R + Real.log ‖a + b * w‖ := by
          filter_upwards [hae0] with w hw
          rw [haff w, show u0 + u1 * w = (R : ℂ) * (a + b * w) by dsimp only [a, b]; field_simp [hRne],
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
            Real.log_mul hR_pos.ne' (norm_ne_zero_iff.mpr hw)]
        rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hint0]
        simp [integral_const, probReal_univ]
      have hint1_eq : ∫ w, Real.log ‖Qk (k + 1) (ins w y)‖ ∂(μ_u j0) =
          Real.log R + ∫ w, Real.log ‖a + ζ * b * w‖ ∂(μ_u j0) := by
        have hae_eq : ∀ᵐ w ∂(μ_u j0), Real.log ‖Qk (k + 1) (ins w y)‖ = Real.log R + Real.log ‖a + ζ * b * w‖ := by
          filter_upwards [haeζ] with w hw
          rw [hQk1_eq w y, haff (ζ * w),
            show u0 + u1 * (ζ * w) = (R : ℂ) * (a + ζ * b * w) by dsimp only [a, b]; field_simp [hRne],
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
            Real.log_mul hR_pos.ne' (norm_ne_zero_iff.mpr hw)]
        rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hintζ]
        simp [integral_const, probReal_univ]
      rw [hint1_eq, hint0_eq, add_sub_add_left_eq_sub]
      exact gaussian_entrywise_rotation_continuity (hμ j0) hmax_ab τ
    rw [hIk1_eq, hIk_eq, ← integral_sub hI_k1_int.integral_prod_right hI_k_int.integral_prod_right]
    calc |∫ y, ((∫ w, Real.log ‖Qk (k + 1) (ins w y)‖ ∂(μ_u j0)) -
            (∫ w, Real.log ‖Qk k (ins w y)‖ ∂(μ_u j0))) ∂(Measure.pi μ_other)|
        ≤ ∫ y, |(∫ w, Real.log ‖Qk (k + 1) (ins w y)‖ ∂(μ_u j0)) -
            (∫ w, Real.log ‖Qk k (ins w y)‖ ∂(μ_u j0))| ∂(Measure.pi μ_other) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, gaussRotModulus |τ| ∂(Measure.pi μ_other) :=
          integral_mono_ae (hI_k1_int.integral_prod_right.sub hI_k_int.integral_prod_right).abs
            (integrable_const _) hpt_y
      _ = gaussRotModulus |τ| := by simp [integral_const, probReal_univ]
  have htele : ∀ n ≤ M_unm, |Ik n - Ik 0| ≤ (n : ℝ) * gaussRotModulus |τ| := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.le_of_succ_le hn)
      have h2 := hstep n (Nat.lt_of_succ_le hn)
      have htri : |Ik (n + 1) - Ik 0| ≤ |Ik (n + 1) - Ik n| + |Ik n - Ik 0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (Ik (n + 1) - Ik n) (Ik n - Ik 0)
      push_cast; linarith
  have hI0 : Ik 0 = ∫ u, Real.log ‖Q u‖ ∂(Measure.pi μ_u) := by
    dsimp only [Ik, Qk]; simp
  have hIM : Ik M_unm = ∫ u, Real.log ‖Q (fun j => ζ * u j)‖ ∂(Measure.pi μ_u) := by
    dsimp only [Ik, Qk]
    congr 1; ext u; congr 3; ext j; simp [j.2]
  rw [← hIM, ← hI0]
  exact htele M_unm le_rfl

/-- **Uniform Truncated-Gaussian Lemma 7.3** (Common-Phase Rotation on `Measure.pi μ`):
All constants (`C_int = 1360`, `ω_rot r = C_deg * gaussRotModulus r`) are COMPLETELY INDEPENDENT
of the truncation radius `T ≥ 3`. -/
private lemma gaussian_lemma_7_3_common_phase_rotation
    {M_match M_unm N : ℕ} {C_deg T : ℝ} (hT : 3 ≤ T)
    (μ : Fin M_match ⊕ Fin M_unm → Measure ℂ)
    (hμ : ∀ i, IsUniformTruncatedGaussian (μ i) T)
    (P : (Fin M_match ⊕ Fin M_unm → ℂ) → ℂ)
    (Q : (Fin M_unm → ℂ) → ℂ)
    (hN1 : 1 ≤ N) (hMunm : (M_unm : ℝ) ≤ C_deg * (N : ℝ))
    (hP_ma : ∀ (j : Fin M_match ⊕ Fin M_unm) (z : Fin M_match ⊕ Fin M_unm → ℂ),
      ∃ (A0 B1 : ℂ), ∀ t : ℂ, P (Function.update z j t) = A0 + B1 * t)
    (hQ_ma : IsMultiaffine Q)
    (hQ_eq : ∀ u : Fin M_unm → ℂ,
      Q u = ∑ s : Finset (Fin M_match),
        ((-1 : ℂ) ^ (M_match - s.card)) *
          P (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u))
    (hQ0 : Q 0 ≠ 0)
    (U_Q : ℝ) (hUQ : ∀ u : Fin M_unm → ℂ, (∀ j, ‖u j‖ ≤ T) → Q u ≠ 0 → Real.log ‖Q u‖ ≤ U_Q) :
    let μ_u : Fin M_unm → Measure ℂ := fun j => μ (Sum.inr j)
    let f : ℝ → ℝ := fun τ =>
      (N : ℝ)⁻¹ * ∫ u, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖ ∂(Measure.pi μ_u)
    (∫ u, Real.log ‖Q u‖ ∂(Measure.pi μ_u)) - 1360 * (M_match : ℝ) ≤
      (∫ z, Real.log ‖P z‖ ∂(Measure.pi μ)) ∧
    IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) ∧
    (N : ℝ)⁻¹ * Real.log ‖Q 0‖ ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) / (2 * Real.pi) ∧
    (∀ τ : ℝ, f τ ≤ (N : ℝ)⁻¹ * U_Q) ∧
    (∀ τ : ℝ, |f τ - f 0| ≤ C_deg * gaussRotModulus |τ|) := by
  intro μ_u f
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).prob
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
  have hconc1 := matched_variable_lower_bound_gauss μ hT hμ P Q hP_ma hQ_ma hQ_eq hQ0
  have hdiff_all : ∀ τ1 τ2 : ℝ, |f τ1 - f τ2| ≤ C_deg * gaussRotModulus |τ1 - τ2| := by
    intro τ1 τ2
    let μ2 : Fin M_unm → Measure ℂ := fun j =>
      (μ_u j).map (fun z : ℂ => Complex.exp (Complex.I * (τ2 : ℂ)) * z)
    have hμ2 : ∀ j, IsUniformTruncatedGaussian (μ2 j) T := fun j =>
      isUniformTruncatedGaussian_map_phase (hμ (Sum.inr j)) τ2
    have hmp2 : MeasurePreserving (fun u : Fin M_unm → ℂ => fun j => Complex.exp (Complex.I * (τ2 : ℂ)) * u j)
        (Measure.pi μ_u) (Measure.pi μ2) := by
      refine ⟨Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply j), ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      have hmeas_rot : Measurable (fun u : Fin M_unm → ℂ => fun j => Complex.exp (Complex.I * (τ2 : ℂ)) * u j) :=
        Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply j)
      rw [Measure.map_apply hmeas_rot (MeasurableSet.univ_pi hs)]
      have hpre : (fun u : Fin M_unm → ℂ => fun j => Complex.exp (Complex.I * (τ2 : ℂ)) * u j) ⁻¹'
          Set.univ.pi s = Set.univ.pi fun j => (fun z : ℂ => Complex.exp (Complex.I * (τ2 : ℂ)) * z) ⁻¹' s j := by
        ext u; simp
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [μ2]
      exact (Measure.map_apply (measurable_const.mul measurable_id) (hs j)).symm
    have hshift : ∀ u : Fin M_unm → ℂ,
        (fun j => Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * (Complex.exp (Complex.I * (τ2 : ℂ)) * u j)) =
        (fun j => Complex.exp (Complex.I * (τ1 : ℂ)) * u j) := by
      intro u; ext j
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hQ_cont : Continuous Q := isMultiaffine_continuous hQ_ma
    have hf1_eq : ∫ u, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ1 : ℂ)) * u j)‖ ∂(Measure.pi μ_u) =
        ∫ v, Real.log ‖Q (fun j => Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * v j)‖ ∂(Measure.pi μ2) := by
      have hg_meas : Measurable (fun v : Fin M_unm → ℂ =>
          Real.log ‖Q (fun j => Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * v j)‖) :=
        Real.measurable_log.comp
          (hQ_cont.measurable.comp (Measurable.of_eval fun j => measurable_const.mul (measurable_pi_apply j))).norm
      rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hg_meas.aestronglyMeasurable]
      congr 1; ext u; rw [hshift u]
    have hf2_eq : ∫ u, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ2 : ℂ)) * u j)‖ ∂(Measure.pi μ_u) =
        ∫ v, Real.log ‖Q v‖ ∂(Measure.pi μ2) := by
      have hg_meas : Measurable (fun v : Fin M_unm → ℂ => Real.log ‖Q v‖) :=
        Real.measurable_log.comp hQ_cont.measurable.norm
      rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hg_meas.aestronglyMeasurable]
    have htele := rotation_telescope_bound_gauss μ2 hT hμ2 Q hQ_ma ⟨0, hQ0⟩ (τ1 - τ2)
    have hf12 : f τ1 - f τ2 = (N : ℝ)⁻¹ *
        ((∫ v, Real.log ‖Q (fun j => Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * v j)‖ ∂(Measure.pi μ2)) -
         (∫ v, Real.log ‖Q v‖ ∂(Measure.pi μ2))) := by
      dsimp only [f]; rw [hf1_eq, hf2_eq, mul_sub]
    rw [hf12, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc (N : ℝ)⁻¹ *
          |(∫ v, Real.log ‖Q (fun j => Complex.exp (Complex.I * ((τ1 - τ2 : ℝ) : ℂ)) * v j)‖ ∂(Measure.pi μ2)) -
           (∫ v, Real.log ‖Q v‖ ∂(Measure.pi μ2))|
        ≤ (N : ℝ)⁻¹ * ((M_unm : ℝ) * gaussRotModulus |τ1 - τ2|) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
      _ = ((M_unm : ℝ) / (N : ℝ)) * gaussRotModulus |τ1 - τ2| := by ring
      _ ≤ C_deg * gaussRotModulus |τ1 - τ2| := by
          have hdiv : (M_unm : ℝ) / (N : ℝ) ≤ C_deg := (div_le_iff₀ hN_pos).mpr hMunm
          exact mul_le_mul_of_nonneg_right hdiv (gaussRotModulus_nonneg _)
  have hconc5 : ∀ τ : ℝ, |f τ - f 0| ≤ C_deg * gaussRotModulus |τ| := fun τ => by
    simpa using hdiff_all τ 0
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hω_tend : Tendsto (fun r => C_deg * gaussRotModulus r) (nhds 0) (nhds 0) := by
      simpa using gaussRotModulus_tendsto.const_mul C_deg
    have hev := hω_tend.eventually (gt_mem_nhds hε)
    rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hδ_mem⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hmem : |y - x| ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact lt_of_le_of_lt (hdiff_all y x) (hδ_mem hmem)
  have hconc2 : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) :=
    hf_cont.intervalIntegrable 0 (2 * Real.pi)
  -- Helper: a.e. `∀ j, ‖u j‖ ≤ T` under `Measure.pi μ_u`
  have hae_ball : ∀ᵐ u ∂(Measure.pi μ_u), ∀ j : Fin M_unm, ‖u j‖ ≤ T := by
    refine ae_all_iff.mpr fun j => ?_
    exact (measurePreserving_eval μ_u j).quasiMeasurePreserving.ae (hμ (Sum.inr j)).ae_bound
  have hrot_ae_int : ∀ τ : ℝ,
      (∀ᵐ u ∂(Measure.pi μ_u), Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j) ≠ 0) ∧
      Integrable (fun u => Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖) (Measure.pi μ_u) := by
    intro τ
    let Qτ : (Fin M_unm → ℂ) → ℂ := fun u => Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)
    have hQτ_ma : IsMultiaffine Qτ := by
      intro j u
      obtain ⟨A0, B1, hAB⟩ := hQ_ma j (fun i => Complex.exp (Complex.I * (τ : ℂ)) * u i)
      refine ⟨A0, B1 * Complex.exp (Complex.I * (τ : ℂ)), fun t => ?_⟩
      have heq : (fun i : Fin M_unm => Complex.exp (Complex.I * (τ : ℂ)) * Function.update u j t i) =
          Function.update (fun i => Complex.exp (Complex.I * (τ : ℂ)) * u i) j
            (Complex.exp (Complex.I * (τ : ℂ)) * t) := by
        ext i; by_cases hi : i = j <;> simp [hi]
      dsimp only [Qτ]; rw [heq, hAB _]; ring
    have hQτ_ne : ∃ u, Qτ u ≠ 0 := ⟨0, by
      have hz : (fun j : Fin M_unm => Complex.exp (Complex.I * (τ : ℂ)) * (0 : Fin M_unm → ℂ) j) = 0 := by
        ext j; simp
      dsimp only [Qτ]; rw [hz]; exact hQ0⟩
    exact gaussian_multiaffine_ae_ne_zero_and_integrable_log μ_u hT
      (fun j => hμ (Sum.inr j)) Qτ hQτ_ma hQτ_ne
  have hconc4 : ∀ τ : ℝ, f τ ≤ (N : ℝ)⁻¹ * U_Q := by
    intro τ
    have hres := hrot_ae_int τ
    have hphase : ‖Complex.exp (Complex.I * (τ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I τ
    dsimp only [f]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle : ∫ u, Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖ ∂(Measure.pi μ_u) ≤
        ∫ _u, U_Q ∂(Measure.pi μ_u) := by
      refine integral_mono_ae hres.2 (integrable_const U_Q) ?_
      filter_upwards [hres.1, hae_ball] with u hne hbd
      exact hUQ _ (fun j => by simpa [norm_mul, hphase] using hbd j) hne
    simpa [integral_const, probReal_univ] using hle
  have hconc3 : (N : ℝ)⁻¹ * Real.log ‖Q 0‖ ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) / (2 * Real.pi) := by
    set U_pos : ℝ := max 0 U_Q
    have hUQ_all : ∀ u : Fin M_unm → ℂ, (∀ j, ‖u j‖ ≤ T) → Real.log ‖Q u‖ ≤ U_pos := by
      intro u hu
      by_cases h0 : Q u = 0
      · rw [h0, norm_zero, Real.log_zero]; exact le_max_left _ _
      · exact (hUQ u hu h0).trans (le_max_right _ _)
    let clampU : (Fin M_unm → ℂ) → (Fin M_unm → ℂ) := fun u j => if ‖u j‖ ≤ T then u j else 0
    have hclampU_meas : Measurable clampU :=
      Measurable.of_eval fun j =>
        Measurable.ite (measurableSet_le (continuous_norm.measurable.comp (measurable_pi_apply j)) measurable_const)
          (measurable_pi_apply j) measurable_const
    have hclampU_bd : ∀ u j, ‖clampU u j‖ ≤ T := fun u j => by
      dsimp only [clampU]; split_ifs with h
      · exact h
      · rw [norm_zero]; linarith
    have hclampU_ae : ∀ᵐ u ∂(Measure.pi μ_u), clampU u = u := by
      filter_upwards [hae_ball] with u hu
      ext j; simp [clampU, hu j]
    let H : ℝ × (Fin M_unm → ℂ) → ℝ := fun p =>
      U_pos - Real.log ‖Q (fun j => Complex.exp (Complex.I * (p.1 : ℂ)) * clampU p.2 j)‖
    have hH_nn : ∀ p, 0 ≤ H p := fun p => by
      dsimp only [H]
      have hphase : ‖Complex.exp (Complex.I * (p.1 : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I p.1
      have hbd : ∀ j, ‖Complex.exp (Complex.I * (p.1 : ℂ)) * clampU p.2 j‖ ≤ T := fun j => by
        rw [norm_mul, hphase, one_mul]; exact hclampU_bd p.2 j
      linarith [hUQ_all _ hbd]
    have hH_meas : Measurable H := by
      have harg : Measurable (fun p : ℝ × (Fin M_unm → ℂ) =>
          fun j : Fin M_unm => Complex.exp (Complex.I * (p.1 : ℂ)) * clampU p.2 j) :=
        Measurable.of_eval fun j =>
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
            ((measurable_pi_apply j).comp (hclampU_meas.comp measurable_snd))
      exact measurable_const.sub
        (Real.measurable_log.comp ((isMultiaffine_continuous hQ_ma).measurable.comp harg).norm)
    let μθ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have htonelli : ∫⁻ τ, (∫⁻ u, ENNReal.ofReal (H (τ, u)) ∂(Measure.pi μ_u)) ∂μθ =
        ∫⁻ u, (∫⁻ τ, ENNReal.ofReal (H (τ, u)) ∂μθ) ∂(Measure.pi μ_u) :=
      lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hH_meas).aemeasurable
    have hlhs : ∫⁻ τ, (∫⁻ u, ENNReal.ofReal (H (τ, u)) ∂(Measure.pi μ_u)) ∂μθ =
        ENNReal.ofReal (∫ τ in (0 : ℝ)..(2 * Real.pi), (U_pos - (N : ℝ) * f τ)) := by
      have hinner : ∀ τ : ℝ,
          ∫⁻ u, ENNReal.ofReal (H (τ, u)) ∂(Measure.pi μ_u) = ENNReal.ofReal (U_pos - (N : ℝ) * f τ) := by
        intro τ
        have hres := hrot_ae_int τ
        have hH_ae : (fun u => H (τ, u)) =ᵐ[Measure.pi μ_u]
            fun u => U_pos - Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖ := by
          filter_upwards [hclampU_ae] with u hu
          simp [H, hu]
        have hHint : Integrable (fun u => H (τ, u)) (Measure.pi μ_u) :=
          ((integrable_const U_pos).sub hres.2).congr hH_ae.symm
        rw [← ofReal_integral_eq_lintegral_ofReal hHint (Eventually.of_forall fun u => hH_nn (τ, u)),
          integral_congr_ae hH_ae, integral_sub (integrable_const U_pos) hres.2]
        congr 1
        simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, f]
        field_simp [hN_pos.ne']
      simp_rw [hinner]
      have hint_τ : IntegrableOn (fun τ : ℝ => U_pos - (N : ℝ) * f τ) (Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
        ((intervalIntegrable_const.sub (hconc2.const_mul (N : ℝ))).1)
      have hnn_τ : ∀ τ : ℝ, 0 ≤ U_pos - (N : ℝ) * f τ := fun τ => by
        have hmul : (N : ℝ) * f τ ≤ U_Q := by
          calc (N : ℝ) * f τ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * U_Q) :=
                mul_le_mul_of_nonneg_left (hconc4 τ) hN_pos.le
            _ = U_Q := by field_simp [hN_pos.ne']
        linarith [le_max_right (0 : ℝ) U_Q]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_τ (Eventually.of_forall hnn_τ),
        intervalIntegral.integral_of_le h2pi_pos.le]
    have hrhs_le : ∫⁻ u, (∫⁻ τ, ENNReal.ofReal (H (τ, u)) ∂μθ) ∂(Measure.pi μ_u) ≤
        ENNReal.ofReal ((2 * Real.pi) * (U_pos - Real.log ‖Q 0‖)) := by
      have hinner_u : ∀ u : Fin M_unm → ℂ,
          ∫⁻ τ, ENNReal.ofReal (H (τ, u)) ∂μθ ≤
            ENNReal.ofReal ((2 * Real.pi) * (U_pos - Real.log ‖Q 0‖)) := by
        intro u
        obtain ⟨hci, hj⟩ := jensen_poly_circle_lower_bound Q hQ_ma hQ0 (clampU u)
        have hii : IntervalIntegrable (fun τ : ℝ =>
            Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * clampU u j)‖)
            MeasureTheory.volume 0 (2 * Real.pi) := by
          have h1 := hci
          rw [CircleIntegrable] at h1
          simpa [circleMap, zero_add, Complex.ofReal_one, one_mul, mul_comm Complex.I] using h1
        have hHint_u : IntegrableOn (fun τ : ℝ => H (τ, u)) (Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
          (intervalIntegrable_const.sub hii).1
        rw [← ofReal_integral_eq_lintegral_ofReal hHint_u (Eventually.of_forall fun τ => hH_nn (τ, u))]
        apply ENNReal.ofReal_le_ofReal
        rw [← intervalIntegral.integral_of_le h2pi_pos.le,
          intervalIntegral.integral_sub intervalIntegrable_const hii,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hmul : (2 * Real.pi) * Real.log ‖Q 0‖ ≤
            ∫ τ in (0 : ℝ)..(2 * Real.pi),
              Real.log ‖Q (fun j => Complex.exp (Complex.I * (τ : ℂ)) * clampU u j)‖ := by
          have := mul_le_mul_of_nonneg_left hj h2pi_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at this
        linarith
      calc ∫⁻ u, (∫⁻ τ, ENNReal.ofReal (H (τ, u)) ∂μθ) ∂(Measure.pi μ_u)
          ≤ ∫⁻ _u, ENNReal.ofReal ((2 * Real.pi) * (U_pos - Real.log ‖Q 0‖)) ∂(Measure.pi μ_u) :=
            lintegral_mono hinner_u
        _ = ENNReal.ofReal ((2 * Real.pi) * (U_pos - Real.log ‖Q 0‖)) := by simp
    have hineq : ENNReal.ofReal (∫ τ in (0 : ℝ)..(2 * Real.pi), (U_pos - (N : ℝ) * f τ)) ≤
        ENNReal.ofReal ((2 * Real.pi) * (U_pos - Real.log ‖Q 0‖)) := by
      rw [← hlhs, htonelli]; exact hrhs_le
    have hnn_rhs : 0 ≤ (2 * Real.pi) * (U_pos - Real.log ‖Q 0‖) := by
      have h0 : Real.log ‖Q 0‖ ≤ U_pos :=
        hUQ_all 0 (fun j => by simp; linarith)
      exact mul_nonneg h2pi_pos.le (sub_nonneg.mpr h0)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hineq
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hconc2.const_mul (N : ℝ)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hreal
    have hmul : (2 * Real.pi) * Real.log ‖Q 0‖ ≤ (N : ℝ) * ∫ τ in (0 : ℝ)..(2 * Real.pi), f τ := by
      linarith
    rw [le_div_iff₀ h2pi_pos, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    linarith
  exact ⟨hconc1, hconc2, hconc3, hconc4, hconc5⟩

/-! ## Section 4: Uniform Truncated-Gaussian Lemma 7.4 (Doob Martingale Concentration) -/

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
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) hexp_aem]
    exact ENNReal.toReal_le_of_le_ofReal hK.le hΔ_exp
  have hpt : ∀ w, Real.exp (-s * Δ w) ≤
      1 - s * Δ w + (32 / s0 ^ 2) * s ^ 2 * Real.exp ((s0 / 2) * |Δ w|) := by
    intro w
    have h1 := AmoebaRonkin.subexponential_martingale_tail_optimization.1 (-s * Δ w)
    have habs : |-s * Δ w| = s * |Δ w| := by rw [abs_mul, abs_neg, abs_of_pos hs]
    have hsq : (-s * Δ w) ^ 2 = s ^ 2 * |Δ w| ^ 2 := by rw [mul_pow, neg_sq, sq_abs]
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
    refine Integrable.mono' hdom_int hmgf_aem (Eventually.of_forall fun w => ?_)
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
  rw [← ofReal_integral_eq_lintegral_ofReal hmgf_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal hint_le

private def splitFinEquiv {M : ℕ} (k : ℕ) (hk : k ≤ M) : Fin M ≃ Fin k ⊕ Fin (M - k) :=
  (finCongr (Nat.add_sub_of_le hk).symm).trans finSumFinEquiv.symm

private def splitPiEquiv {M : ℕ} (k : ℕ) (hk : k ≤ M) :
    (Fin M → ℂ) ≃ᵐ (Fin k → ℂ) × (Fin (M - k) → ℂ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (splitFinEquiv k hk)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ))

private def μPref {M : ℕ} (μ : Fin M → Measure ℂ) (k : ℕ) (hk : k ≤ M) : Measure (Fin k → ℂ) :=
  Measure.pi fun i : Fin k => μ ⟨i.1, lt_of_lt_of_le i.2 hk⟩

private def μSuff {M : ℕ} (μ : Fin M → Measure ℂ) (k : ℕ) (hk : k ≤ M) : Measure (Fin (M - k) → ℂ) :=
  Measure.pi fun j : Fin (M - k) => μ ⟨k + j.1, by omega⟩

private instance instIsProb_μPref {M : ℕ} (μ : Fin M → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) (hk : k ≤ M) :
    IsProbabilityMeasure (μPref μ k hk) := by
  unfold μPref; infer_instance

private instance instIsProb_μSuff {M : ℕ} (μ : Fin M → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) (hk : k ≤ M) :
    IsProbabilityMeasure (μSuff μ k hk) := by
  unfold μSuff; infer_instance

private lemma splitPiEquiv_symm_apply {M : ℕ} (k : ℕ) (hk : k ≤ M)
    (x : Fin k → ℂ) (y : Fin (M - k) → ℂ) (i : Fin M) :
    (splitPiEquiv k hk).symm (x, y) i =
      if h : i.1 < k then x ⟨i.1, h⟩ else y ⟨i.1 - k, by omega⟩ := by
  have h1 : (splitPiEquiv k hk).symm (x, y) i =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).symm (x, y) (splitFinEquiv k hk i) := rfl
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

private lemma splitPiEquiv_measurePreserving_het {M : ℕ} (μ : Fin M → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) (hk : k ≤ M) :
    MeasurePreserving (splitPiEquiv k hk) (Measure.pi μ) ((μPref μ k hk).prod (μSuff μ k hk)) := by
  let μSum : Fin k ⊕ Fin (M - k) → Measure ℂ := fun s =>
    match s with
    | Sum.inl i => μ ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    | Sum.inr j => μ ⟨k + j.1, by omega⟩
  have hcomp : μ = μSum ∘ splitFinEquiv k hk := by
    ext i
    by_cases h : i.1 < k
    · have hfin : splitFinEquiv k hk i = Sum.inl ⟨i.1, h⟩ := by
        dsimp only [splitFinEquiv, Equiv.trans_apply]
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left, Fin.ext_iff]
      simp [hfin, μSum]
    · have hfin : splitFinEquiv k hk i = Sum.inr ⟨i.1 - k, by omega⟩ := by
        dsimp only [splitFinEquiv, Equiv.trans_apply]
        apply finSumFinEquiv.injective
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.ext_iff, Fin.val_cast,
          Fin.val_natAdd, finCongr_apply]
        omega
      simp only [Function.comp_def, hfin, μSum]
      have hiM : i.1 < M := i.2
      have hEq : (⟨k + (i.1 - k), by omega⟩ : Fin M) = i := Fin.ext (by dsimp only; omega)
      rw [hEq]
  have : ∀ s, IsProbabilityMeasure (μSum s) := fun s => by
    cases s with
    | inl i => exact ‹∀ i, IsProbabilityMeasure (μ i)› _
    | inr j => exact ‹∀ i, IsProbabilityMeasure (μ i)› _
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (splitFinEquiv k hk))
      (Measure.pi μ) (Measure.pi μSum) := by
    refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℂ) (splitFinEquiv k hk)).measurable, ?_⟩
    rw [hcomp]
    exact Measure.pi_map_piCongrLeft (splitFinEquiv k hk) μSum
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ))
      (Measure.pi μSum) ((μPref μ k hk).prod (μSuff μ k hk)) :=
    measurePreserving_sumPiEquivProdPi μSum
  exact h2.comp h1

private lemma doob_resampling_exp_bound_gauss {Y : Type*} [MeasurableSpace Y]
    (νk : Measure ℂ) (μr : Measure Y) [IsProbabilityMeasure μr]
    {T : ℝ} (hνk : IsUniformTruncatedGaussian νk T)
    {F : ℂ → Y → ℝ}
    (hF_meas : Measurable (fun p : ℂ × Y => F p.1 p.2))
    (hF_aff : ∀ᵐ y ∂μr, ∃ (u0 u1 : ℂ), 0 < max ‖u0‖ ‖u1‖ ∧ ∀ w : ℂ, F w y = Real.log ‖u0 + u1 * w‖) :
    let ν := νk.prod μr
    ∫⁻ w, (∫⁻ p, ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) ∂ν) ∂νk ≤
      ENNReal.ofReal 340 := by
  have : IsProbabilityMeasure νk := hνk.prob
  intro ν
  have hD_meas : Measurable (fun q : ℂ × (ℂ × Y) =>
      ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F q.1 q.2.2 - F q.2.1 q.2.2|))) := by
    have hF1 : Measurable (fun q : ℂ × (ℂ × Y) => F q.1 q.2.2) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hF2 : Measurable (fun q : ℂ × (ℂ × Y) => F q.2.1 q.2.2) :=
      hF_meas.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp (hF1.sub hF2))))
  have hswap :
      ∫⁻ w, (∫⁻ p, ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) ∂ν) ∂νk =
      ∫⁻ y, (∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w y - F w' y|)) ∂νk) ∂νk) ∂μr := by
    rw [lintegral_lintegral_swap hD_meas.aemeasurable]
    have hmeas2 : Measurable (fun p : ℂ × Y =>
        ∫⁻ w, ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) ∂νk) :=
      Measurable.lintegral_prod_left' hD_meas
    rw [lintegral_prod_symm _ hmeas2.aemeasurable]
    congr 1; ext y
    have hmeas3 : Measurable (fun p : ℂ × ℂ =>
        ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F p.1 y - F p.2 y|))) :=
      hD_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    exact lintegral_lintegral_swap (hmeas3.comp measurable_swap).aemeasurable
  rw [hswap]
  have hinner_y : ∀ᵐ y ∂μr,
      ∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w y - F w' y|)) ∂νk) ∂νk ≤
        ENNReal.ofReal 340 := by
    filter_upwards [hF_aff] with y ⟨u0, u1, hRpos, hu⟩
    let R : ℝ := max ‖u0‖ ‖u1‖
    let a : ℂ := u0 / (R : ℂ)
    let b : ℂ := u1 / (R : ℂ)
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    have hmax_ab : max ‖a‖ ‖b‖ = 1 := max_norm_div_eq_one hRpos
    obtain ⟨hae, _, hexp_int, hexp_le⟩ := gaussian_entrywise_exp_moment hνk hmax_ab
    let Z : ℂ → ℝ := fun w => Real.log ‖a + b * w‖
    have hFY : ∀ᵐ w ∂νk, F w y = Real.log R + Z w := by
      filter_upwards [hae] with w hne0
      rw [hu w, show u0 + u1 * w = (R : ℂ) * (a + b * w) by dsimp only [a, b]; field_simp [hRne],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
        Real.log_mul hRpos.ne' (norm_ne_zero_iff.mpr hne0)]
    have hpt_ww' : ∀ᵐ w ∂νk, ∀ᵐ w' ∂νk,
        ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w y - F w' y|)) ≤
          ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w|) / 2) +
          ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w'|) / 2) := by
      filter_upwards [hFY] with w hw
      filter_upwards [hFY] with w' hw'
      rw [hw, hw', add_sub_add_left_eq_sub, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have habs_le : |Z w - Z w'| ≤ |Z w| + |Z w'| := abs_sub _ _
      have hexp_le1 : Real.exp ((1 / 8 : ℝ) * |Z w - Z w'|) ≤
          Real.exp ((1 / 8 : ℝ) * |Z w|) * Real.exp ((1 / 8 : ℝ) * |Z w'|) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le (by positivity))
      have hamgm : Real.exp ((1 / 8 : ℝ) * |Z w|) * Real.exp ((1 / 8 : ℝ) * |Z w'|) ≤
          Real.exp ((1 / 4 : ℝ) * |Z w|) / 2 + Real.exp ((1 / 4 : ℝ) * |Z w'|) / 2 := by
        have hsq1 : Real.exp ((1 / 8 : ℝ) * |Z w|) ^ 2 = Real.exp ((1 / 4 : ℝ) * |Z w|) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hsq2 : Real.exp ((1 / 8 : ℝ) * |Z w'|) ^ 2 = Real.exp ((1 / 4 : ℝ) * |Z w'|) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith [sq_nonneg (Real.exp ((1 / 8 : ℝ) * |Z w|) - Real.exp ((1 / 8 : ℝ) * |Z w'|))]
      exact hexp_le1.trans hamgm
    have hlint_Z : ∫⁻ w, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w|) / 2) ∂νk ≤
        ENNReal.ofReal 170 := by
      have hint_half : Integrable (fun w => Real.exp ((1 / 4 : ℝ) * |Z w|) / 2) νk :=
        hexp_int.div_const 2
      rw [← ofReal_integral_eq_lintegral_ofReal hint_half
        (Eventually.of_forall fun _ => by positivity), integral_div]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hZ_meas : Measurable (fun w => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w|) / 2)) :=
      ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp
          (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)).norm)))).div_const 2)
    calc ∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w y - F w' y|)) ∂νk) ∂νk
        ≤ ∫⁻ w, (∫⁻ w', (ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w|) / 2) +
            ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w'|) / 2)) ∂νk) ∂νk :=
          lintegral_mono_ae (hpt_ww'.mono fun _ hw => lintegral_mono_ae hw)
      _ = ∫⁻ w, (ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w|) / 2) +
            ∫⁻ w', ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w'|) / 2) ∂νk) ∂νk := by
          congr 1; ext w
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ = (∫⁻ w, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w|) / 2) ∂νk) +
          ∫⁻ w', ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * |Z w'|) / 2) ∂νk := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal 170 + ENNReal.ofReal 170 := add_le_add hlint_Z hlint_Z
      _ = ENNReal.ofReal 340 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  calc ∫⁻ y, (∫⁻ w, (∫⁻ w', ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w y - F w' y|)) ∂νk) ∂νk) ∂μr
      ≤ ∫⁻ _y, ENNReal.ofReal 340 ∂μr := lintegral_mono_ae hinner_y
    _ = ENNReal.ofReal 340 := by simp

private lemma doob_jensen_exp_bound_gauss {Y : Type*} [MeasurableSpace Y]
    (νk : Measure ℂ) (μr : Measure Y) [IsProbabilityMeasure νk] [IsProbabilityMeasure μr]
    {F : ℂ → Y → ℝ}
    (hF_meas : Measurable (fun p : ℂ × Y => F p.1 p.2))
    (hF_int : Integrable (fun p : ℂ × Y => F p.1 p.2) (νk.prod μr))
    (hdouble_le :
      ∫⁻ w, (∫⁻ p, ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|))
        ∂(νk.prod μr)) ∂νk ≤ ENNReal.ofReal 340) :
    let Δ : ℂ → ℝ := fun w => (∫ y, F w y ∂μr) - ∫ p, F p.1 p.2 ∂(νk.prod μr)
    ∫⁻ w, ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |Δ w|)) ∂νk ≤ ENNReal.ofReal 340 := by
  intro Δ
  let ν : Measure (ℂ × Y) := νk.prod μr
  have hD_meas : Measurable (fun q : ℂ × (ℂ × Y) =>
      ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F q.1 q.2.2 - F q.2.1 q.2.2|))) := by
    have hF1 : Measurable (fun q : ℂ × (ℂ × Y) => F q.1 q.2.2) :=
      hF_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hF2 : Measurable (fun q : ℂ × (ℂ × Y) => F q.2.1 q.2.2) :=
      hF_meas.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp (hF1.sub hF2))))
  have hfin_ae : ∀ᵐ w ∂νk,
      ∫⁻ p, ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) ∂ν < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' hD_meas)
      (lt_of_le_of_lt hdouble_le ENNReal.ofReal_lt_top).ne
  have hjensen_ae : ∀ᵐ w ∂νk,
      ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |Δ w|)) ≤
        ∫⁻ p, ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) ∂ν := by
    filter_upwards [hF_int.prod_right_ae, hfin_ae] with w hw_int hw_fin
    have h1_int : Integrable (fun p : ℂ × Y => F w p.2) ν := hw_int.comp_snd (μ := νk)
    have hdiff_int : Integrable (fun p : ℂ × Y => F w p.2 - F p.1 p.2) ν := h1_int.sub hF_int
    have hΔ_eq : Δ w = ∫ p, (F w p.2 - F p.1 p.2) ∂ν := by
      dsimp only [Δ, ν]
      rw [integral_sub h1_int hF_int]
      congr 1; rw [integral_prod _ h1_int]; simp
    have hexp_diff_meas : Measurable (fun p : ℂ × Y =>
        Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) := by
      have h1 : Measurable (fun p : ℂ × Y => F w p.2) :=
        hF_meas.comp (measurable_const.prodMk measurable_snd)
      exact Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp (h1.sub hF_meas)))
    have hexp_diff_int : Integrable (fun p : ℂ × Y =>
        Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) ν := by
      refine ⟨hexp_diff_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun p : ℂ × Y => ‖Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)‖ₑ) =
          fun p => ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|)) := by
        ext p; rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      rw [heq]; exact hw_fin
    have hj := (convexOn_exp_mul_abs (show (0 : ℝ) ≤ 1 / 8 by norm_num)).map_integral_le
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn
      isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _)
      hdiff_int hexp_diff_int
    change Real.exp ((1 / 8 : ℝ) * |∫ p, (F w p.2 - F p.1 p.2) ∂ν|) ≤
      ∫ p, Real.exp ((1 / 8 : ℝ) * |F w p.2 - F p.1 p.2|) ∂ν at hj
    rw [← hΔ_eq] at hj
    rw [← ofReal_integral_eq_lintegral_ofReal hexp_diff_int
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hj
  exact (lintegral_mono_ae hjensen_ae).trans hdouble_le

private lemma doob_mgf_step_gauss {M : ℕ} (μ : Fin M → Measure ℂ)
    {T s : ℝ} (hμ : ∀ i, IsUniformTruncatedGaussian (μ i) T)
    (hs : 0 < s) (hs_le : s ≤ 1 / 16)
    (P : (Fin M → ℂ) → ℂ) (hP_ma : IsMultiaffine P)
    (hG_ae : ∀ᵐ z ∂(Measure.pi μ), P z ≠ 0)
    (hG_int : Integrable (fun z => Real.log ‖P z‖) (Measure.pi μ))
    (k : ℕ) (hk : k + 1 ≤ M) (E_G : ℝ) :
    let G : (Fin M → ℂ) → ℝ := fun z => Real.log ‖P z‖
    let Hk : (Fin k → ℂ) → ℝ := fun x =>
      ∫ y, G ((splitPiEquiv k (Nat.le_of_succ_le hk)).symm (x, y)) ∂(μSuff μ k (Nat.le_of_succ_le hk))
    let Hk1 : (Fin (k + 1) → ℂ) → ℝ := fun x =>
      ∫ y, G ((splitPiEquiv (k + 1) hk).symm (x, y)) ∂(μSuff μ (k + 1) hk)
    ∫⁻ x', ENNReal.ofReal (Real.exp (-s * (Hk1 x' - E_G))) ∂(μPref μ (k + 1) hk) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) ∂(μPref μ k (Nat.le_of_succ_le hk))) *
        ENNReal.ofReal (Real.exp (174080 * s ^ 2)) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).prob
  intro G Hk Hk1
  have hk' : k ≤ M := Nat.le_of_succ_le hk
  let r : ℕ := M - (k + 1)
  have hr_eq : M - k = r + 1 := by omega
  let idxk : Fin M := ⟨k, hk⟩
  let νk : Measure ℂ := μ idxk
  have hG_meas : Measurable G := Real.measurable_log.comp (isMultiaffine_continuous hP_ma).measurable.norm
  have hHk_meas : Measurable Hk := by
    have hsm : StronglyMeasurable (Function.uncurry fun (x : Fin k → ℂ) (y : Fin (M - k) → ℂ) =>
        G ((splitPiEquiv k hk').symm (x, y))) :=
      (hG_meas.comp (splitPiEquiv k hk').symm.measurable).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hHk1_meas : Measurable Hk1 := by
    have hsm : StronglyMeasurable (Function.uncurry fun (x : Fin (k + 1) → ℂ) (y : Fin (M - (k + 1)) → ℂ) =>
        G ((splitPiEquiv (k + 1) hk).symm (x, y))) :=
      (hG_meas.comp (splitPiEquiv (k + 1) hk).symm.measurable).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  let eSnoc : (Fin (k + 1) → ℂ) ≃ᵐ ℂ × (Fin k → ℂ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) (Fin.last k)
  have hmp_snoc : MeasurePreserving eSnoc (μPref μ (k + 1) hk) (νk.prod (μPref μ k hk')) := by
    have h := measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) => μ ⟨i.1, lt_of_lt_of_le i.2 hk⟩) (Fin.last k)
    have h1 : (fun i : Fin k => μ ⟨((Fin.last k).succAbove i).1, lt_of_lt_of_le ((Fin.last k).succAbove i).2 hk⟩) =
        fun i : Fin k => μ ⟨i.1, lt_of_lt_of_le i.2 hk'⟩ := by
      ext i; congr 1; ext; simp [Fin.succAbove_last]
    have h2 : μ ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).2 hk⟩ = νk := by
      dsimp only [νk, idxk]; congr 1
    rw [h1, h2] at h
    exact h
  let snoc : (Fin k → ℂ) → ℂ → (Fin (k + 1) → ℂ) := fun x w => eSnoc.symm (w, x)
  have hsnoc_last : ∀ (x : Fin k → ℂ) (w : ℂ), snoc x w (Fin.last k) = w := fun x w => by
    simp [snoc, eSnoc]
  have hsnoc_cast : ∀ (x : Fin k → ℂ) (w : ℂ) (j : Fin k), snoc x w j.castSucc = x j := fun x w j => by
    have h1 : j.castSucc = (Fin.last k).succAbove j := (congrFun Fin.succAbove_last j).symm
    rw [h1]; simp [snoc, eSnoc]
  let eTail : (Fin (M - k) → ℂ) ≃ᵐ ℂ × (Fin r → ℂ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finCongr hr_eq)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) 0)
  have hmp_tail : MeasurePreserving eTail (μSuff μ k hk') (νk.prod (μSuff μ (k + 1) hk)) := by
    let μT : Fin (r + 1) → Measure ℂ := fun j => μ ⟨k + j.1, by omega⟩
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finCongr hr_eq))
        (μSuff μ k hk') (Measure.pi μT) := by
      refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℂ) (finCongr hr_eq)).measurable, ?_⟩
      exact Measure.pi_map_piCongrLeft (finCongr hr_eq) μT
    have h2 := measurePreserving_piFinSuccAbove μT 0
    have h2_eq : Measure.pi (fun j : Fin r => μT ((0 : Fin (r + 1)).succAbove j)) = μSuff μ (k + 1) hk := by
      dsimp only [μSuff, μT]
      congr 1; ext j
      have hj : j.1 < r := j.2
      have hEq : (⟨k + ((0 : Fin (r + 1)).succAbove j).1, by omega⟩ : Fin M) =
          ⟨k + 1 + j.1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hEq]
    have h2_0 : μT 0 = νk := by
      dsimp only [μT, νk, idxk]
      have hEq : (⟨k + (0 : Fin (r + 1)).1, by omega⟩ : Fin M) = ⟨k, hk⟩ :=
        Fin.ext (by simp)
      rw [hEq]
    rw [h2_eq, h2_0] at h2
    exact h2.comp h1
  have heTail_symm_apply : ∀ (w : ℂ) (y : Fin r → ℂ) (j : Fin (M - k)),
      eTail.symm (w, y) j = Fin.cons (α := fun _ => ℂ) w y (finCongr hr_eq j) := fun w y j => by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℂ) 0).symm (w, y) (finCongr hr_eq j) = _
    simp
  have hmerge_step : ∀ (x : Fin k → ℂ) (w : ℂ) (y : Fin r → ℂ),
      (splitPiEquiv (k + 1) hk).symm (snoc x w, y) =
      (splitPiEquiv k hk').symm (x, eTail.symm (w, y)) := by
    intro x w y; ext i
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
            (⟨i.1 - (k + 1), by omega⟩ : Fin r).succ := by ext; simp; omega
        rw [hsucc, Fin.cons_succ]
  have hsplit_int : Integrable (fun p : (Fin k → ℂ) × (Fin (M - k) → ℂ) =>
      G ((splitPiEquiv k hk').symm p)) ((μPref μ k hk').prod (μSuff μ k hk')) :=
    ((splitPiEquiv_measurePreserving_het μ k hk').symm.integrable_comp_emb
      (splitPiEquiv k hk').symm.measurableEmbedding (g := G)).mpr hG_int
  have hsplit_ae : ∀ᵐ p ∂((μPref μ k hk').prod (μSuff μ k hk')),
      P ((splitPiEquiv k hk').symm p) ≠ 0 :=
    (splitPiEquiv_measurePreserving_het μ k hk').symm.quasiMeasurePreserving.ae hG_ae
  have hsplit_ae_x : ∀ᵐ x ∂(μPref μ k hk'),
      ∀ᵐ p ∂(νk.prod (μSuff μ (k + 1) hk)),
        P ((splitPiEquiv (k + 1) hk).symm (snoc x p.1, p.2)) ≠ 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hsplit_ae] with x hx
    have h1 := hmp_tail.symm.quasiMeasurePreserving.ae hx
    filter_upwards [h1] with p hp
    rwa [hmerge_step x p.1 p.2]
  have hsplit_int_x : ∀ᵐ x ∂(μPref μ k hk'),
      Integrable (fun p : ℂ × (Fin r → ℂ) => G ((splitPiEquiv (k + 1) hk).symm (snoc x p.1, p.2)))
        (νk.prod (μSuff μ (k + 1) hk)) := by
    filter_upwards [hsplit_int.prod_right_ae] with x hx
    have h1 := (hmp_tail.symm.integrable_comp_emb eTail.symm.measurableEmbedding
      (g := fun y => G ((splitPiEquiv k hk').symm (x, y)))).mpr hx
    exact h1.congr (Eventually.of_forall fun p => by simp [hmerge_step])
  -- Main step: disintegrate `μPref μ (k + 1) hk` via `eSnoc`
  have hlhs_eq : ∫⁻ x', ENNReal.ofReal (Real.exp (-s * (Hk1 x' - E_G))) ∂(μPref μ (k + 1) hk) =
      ∫⁻ x, (∫⁻ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - E_G))) ∂νk) ∂(μPref μ k hk') := by
    have hf_meas : Measurable (fun x' : Fin (k + 1) → ℂ =>
        ENNReal.ofReal (Real.exp (-s * (Hk1 x' - E_G)))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (hHk1_meas.sub measurable_const)))
    rw [← hmp_snoc.symm.lintegral_comp hf_meas]
    exact lintegral_prod_symm _ (hf_meas.comp hmp_snoc.symm.measurable).aemeasurable
  rw [hlhs_eq]
  have hinner_x : ∀ᵐ x ∂(μPref μ k hk'),
      ∫⁻ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - E_G))) ∂νk ≤
        ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) *
          ENNReal.ofReal (Real.exp (174080 * s ^ 2)) := by
    filter_upwards [hsplit_int_x, hsplit_ae_x] with x hx_int hx_ae
    let Fx : ℂ → (Fin r → ℂ) → ℝ := fun w y => G ((splitPiEquiv (k + 1) hk).symm (snoc x w, y))
    have hFx_meas : Measurable (fun p : ℂ × (Fin r → ℂ) => Fx p.1 p.2) :=
      hG_meas.comp ((splitPiEquiv (k + 1) hk).symm.measurable.comp
        ((eSnoc.symm.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))
    have hHk_eq : Hk x = ∫ p, Fx p.1 p.2 ∂(νk.prod (μSuff μ (k + 1) hk)) := by
      dsimp only [Hk, Fx]
      rw [← hmp_tail.symm.integral_comp' (fun y => G ((splitPiEquiv k hk').symm (x, y)))]
      congr 1; ext p; exact (congrArg G (hmerge_step x p.1 p.2)).symm
    let Δx : ℂ → ℝ := fun w => Hk1 (snoc x w) - Hk x
    have hΔx_eq : ∀ w, Δx w = (∫ y, Fx w y ∂(μSuff μ (k + 1) hk)) -
        ∫ p, Fx p.1 p.2 ∂(νk.prod (μSuff μ (k + 1) hk)) := fun w => by
      dsimp only [Δx, Hk1, Fx]; rw [hHk_eq]
    have hΔx_int : Integrable Δx νk := by
      have h1 : Integrable (fun w => ∫ y, Fx w y ∂(μSuff μ (k + 1) hk)) νk := hx_int.integral_prod_left
      exact h1.sub (integrable_const (Hk x))
    have hΔx_zero : ∫ w, Δx w ∂νk = 0 := by
      have h1 : Integrable (fun w => ∫ y, Fx w y ∂(μSuff μ (k + 1) hk)) νk := hx_int.integral_prod_left
      have heq : ∫ w, Δx w ∂νk =
          (∫ w, (∫ y, Fx w y ∂(μSuff μ (k + 1) hk)) ∂νk) - ∫ _w, Hk x ∂νk := by
        simpa [Δx, Hk1, Fx] using integral_sub h1 (integrable_const (Hk x))
      rw [heq, ← integral_prod _ hx_int, ← hHk_eq]
      simp [integral_const, probReal_univ]
    have hFx_aff : ∀ᵐ y ∂(μSuff μ (k + 1) hk),
        ∃ (u0 u1 : ℂ), 0 < max ‖u0‖ ‖u1‖ ∧ ∀ w : ℂ, Fx w y = Real.log ‖u0 + u1 * w‖ := by
      have hswap : ∀ᵐ p ∂((μSuff μ (k + 1) hk).prod νk),
          P ((splitPiEquiv (k + 1) hk).symm (snoc x p.2, p.1)) ≠ 0 :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hx_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
      obtain ⟨w0, hw0⟩ := hy.exists
      obtain ⟨u0, u1, hu⟩ := hP_ma idxk ((splitPiEquiv (k + 1) hk).symm (snoc x 0, y))
      have hupd : ∀ w : ℂ, Function.update ((splitPiEquiv (k + 1) hk).symm (snoc x 0, y)) idxk w =
          (splitPiEquiv (k + 1) hk).symm (snoc x w, y) := fun w => by
        ext i
        rw [splitPiEquiv_symm_apply (k + 1) hk]
        by_cases hi : i = idxk
        · subst hi
          have hlt : idxk.1 < k + 1 := by simp [idxk]
          have hlast : (⟨idxk.1, hlt⟩ : Fin (k + 1)) = Fin.last k := by ext; simp [idxk]
          simp [hlt, hlast, hsnoc_last]
        · simp only [Function.update_of_ne hi, splitPiEquiv_symm_apply (k + 1) hk]
          by_cases hlt1 : i.1 < k + 1
          · simp only [hlt1, dite_true]
            have hlt : i.1 < k := by
              have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
              omega
            have hc : (⟨i.1, hlt1⟩ : Fin (k + 1)) = (⟨i.1, hlt⟩ : Fin k).castSucc := rfl
            rw [hc, hsnoc_cast, hsnoc_cast]
          · simp [hlt1]
      have hRpos : 0 < max ‖u0‖ ‖u1‖ := by
        by_contra hle
        push Not at hle
        have h0 : u0 = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
        have h1 : u1 = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
        exact hw0 (by rw [← hupd w0, hu w0, h0, h1]; simp)
      exact ⟨u0, u1, hRpos, fun w => by dsimp only [Fx, G]; rw [← hupd w, hu w]⟩
    have hdouble := doob_resampling_exp_bound_gauss νk (μSuff μ (k + 1) hk) (hμ idxk) hFx_meas hFx_aff
    have hjensen := doob_jensen_exp_bound_gauss νk (μSuff μ (k + 1) hk) hFx_meas hx_int hdouble
    have hΔ_exp : ∫⁻ w, ENNReal.ofReal (Real.exp ((1 / 4 / 2 : ℝ) * |Δx w|)) ∂νk ≤
        ENNReal.ofReal 340 := by
      have hrew : (fun w => ENNReal.ofReal (Real.exp ((1 / 4 / 2 : ℝ) * |Δx w|))) =
          fun w => ENNReal.ofReal (Real.exp ((1 / 8 : ℝ) * |(∫ y, Fx w y ∂(μSuff μ (k + 1) hk)) -
            ∫ p, Fx p.1 p.2 ∂(νk.prod (μSuff μ (k + 1) hk))|)) := by
        ext w; rw [hΔx_eq w]; norm_num
      rw [hrew]; exact hjensen
    have hmgf := single_step_mgf_bound νk (s0 := 1 / 4) (K_exp := 340) (by norm_num) (by norm_num)
      hs (by linarith) hΔx_int hΔx_zero hΔ_exp
    have hconst_eq : (32 / (1 / 4 : ℝ) ^ 2) * 340 = 174080 := by norm_num
    rw [hconst_eq] at hmgf
    have hfac : ∀ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - E_G))) =
        ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) * ENNReal.ofReal (Real.exp (-s * Δx w)) := by
      intro w
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; dsimp only [Δx]; ring
    simp_rw [hfac]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  calc ∫⁻ x, (∫⁻ w, ENNReal.ofReal (Real.exp (-s * (Hk1 (snoc x w) - E_G))) ∂νk) ∂(μPref μ k hk')
      ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) *
          ENNReal.ofReal (Real.exp (174080 * s ^ 2))) ∂(μPref μ k hk') :=
        lintegral_mono_ae hinner_x
    _ = (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (Hk x - E_G))) ∂(μPref μ k hk')) *
          ENNReal.ofReal (Real.exp (174080 * s ^ 2)) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul (hHk_meas.sub measurable_const))))

/-- **Uniform Truncated-Gaussian Lemma 7.4** (Doob Martingale Concentration on `Measure.pi μ`):
With universal constants `s0 = 1/4` and `C_doob = 174080` (COMPLETELY INDEPENDENT of `T ≥ 3`). -/
private lemma gaussian_lemma_7_4_doob_concentration {M : ℕ}
    (μ : Fin M → Measure ℂ) {T : ℝ} (hT : 3 ≤ T)
    (hμ : ∀ i, IsUniformTruncatedGaussian (μ i) T)
    (P : (Fin M → ℂ) → ℂ) (hP_ma : IsMultiaffine P) (hP_ne : ∃ z, P z ≠ 0)
    (t_cut s : ℝ) (hs : 0 < s) (hs_le : s ≤ 1 / 16) :
    (Measure.pi μ) {z : Fin M → ℂ | Real.log ‖P z‖ < t_cut} ≤
      ENNReal.ofReal (Real.exp
        (-s * ((∫ z, Real.log ‖P z‖ ∂(Measure.pi μ)) - t_cut) + 174080 * (M : ℝ) * s ^ 2)) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).prob
  let G : (Fin M → ℂ) → ℝ := fun z => Real.log ‖P z‖
  have hG_meas : Measurable G := Real.measurable_log.comp (isMultiaffine_continuous hP_ma).measurable.norm
  have hG_ae_int := gaussian_multiaffine_ae_ne_zero_and_integrable_log μ hT hμ P hP_ma hP_ne
  set E_G : ℝ := ∫ z, G z ∂(Measure.pi μ)
  let H : ∀ (k : ℕ), k ≤ M → (Fin k → ℂ) → ℝ :=
    fun k hk x => ∫ y, G ((splitPiEquiv k hk).symm (x, y)) ∂(μSuff μ k hk)
  have hmgf_ind : ∀ (k : ℕ) (hk : k ≤ M),
      ∫⁻ x, ENNReal.ofReal (Real.exp (-s * (H k hk x - E_G))) ∂(μPref μ k hk) ≤
        ENNReal.ofReal (Real.exp (174080 * (k : ℝ) * s ^ 2)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hH0 : ∀ x : Fin 0 → ℂ, H 0 hk x = E_G := by
        intro x
        dsimp only [H, E_G]
        let e0 : Fin M ≃ Fin (M - 0) := finCongr (Nat.sub_zero M).symm
        let em : (Fin M → ℂ) ≃ᵐ (Fin (M - 0) → ℂ) := MeasurableEquiv.piCongrLeft (fun _ => ℂ) e0
        have hmp0 : MeasurePreserving em (Measure.pi μ) (μSuff μ 0 hk) := by
          refine ⟨em.measurable, ?_⟩
          let μ0 : Fin (M - 0) → Measure ℂ := fun j => μ ⟨0 + j.1, by omega⟩
          have : ∀ j, IsProbabilityMeasure (μ0 j) := fun j => ‹∀ i, IsProbabilityMeasure (μ i)› _
          have hcomp : μ = μ0 ∘ e0 := by ext i; simp [μ0, e0]
          conv_lhs => rw [hcomp]
          exact Measure.pi_map_piCongrLeft e0 μ0
        have hmeq : ∀ y : Fin (M - 0) → ℂ, (splitPiEquiv 0 hk).symm (x, y) = em.symm y := by
          intro y; ext i
          rw [splitPiEquiv_symm_apply 0 hk]
          change _ = y (e0 i)
          simp [e0]
        simp_rw [hmeq]
        exact hmp0.symm.integral_comp' G
      simp only [hH0, sub_self, mul_zero, Real.exp_zero, Nat.cast_zero, zero_mul,
        ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul, le_refl]
    | succ k ih =>
      intro hk
      have hstep := doob_mgf_step_gauss μ hμ hs hs_le P hP_ma hG_ae_int.1 hG_ae_int.2 k hk E_G
      calc ∫⁻ x', ENNReal.ofReal (Real.exp (-s * (H (k + 1) hk x' - E_G))) ∂(μPref μ (k + 1) hk)
          ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (-s * (H k (Nat.le_of_succ_le hk) x - E_G)))
              ∂(μPref μ k (Nat.le_of_succ_le hk))) *
            ENNReal.ofReal (Real.exp (174080 * s ^ 2)) := hstep
        _ ≤ ENNReal.ofReal (Real.exp (174080 * (k : ℝ) * s ^ 2)) *
            ENNReal.ofReal (Real.exp (174080 * s ^ 2)) := by
            gcongr; exact ih (Nat.le_of_succ_le hk)
        _ = ENNReal.ofReal (Real.exp (174080 * ((k + 1 : ℕ) : ℝ) * s ^ 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; push_cast; ring
  have hHM : ∀ z : Fin M → ℂ, H M le_rfl z = G z := by
    intro z
    dsimp only [H]
    have hconst : ∀ y : Fin (M - M) → ℂ, (splitPiEquiv M le_rfl).symm (z, y) = z := by
      intro y; ext i
      rw [splitPiEquiv_symm_apply M le_rfl]
      simp [i.2]
    simp_rw [hconst]
    simp [integral_const, probReal_univ]
  have hμPrefM : μPref μ M le_rfl = Measure.pi μ := rfl
  have hmgf_M : ∫⁻ z, ENNReal.ofReal (Real.exp (-s * (G z - E_G))) ∂(Measure.pi μ) ≤
      ENNReal.ofReal (Real.exp (174080 * (M : ℝ) * s ^ 2)) := by
    simpa [hHM, hμPrefM] using hmgf_ind M le_rfl
  set c : ℝ := Real.exp (-s * (t_cut - E_G))
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub : {z : Fin M → ℂ | G z < t_cut} ⊆
      {z : Fin M → ℂ | ENNReal.ofReal c ≤ ENNReal.ofReal (Real.exp (-s * (G z - E_G)))} := by
    intro z hz
    change G z < t_cut at hz
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := Measure.pi μ)
    (f := fun z : Fin M → ℂ => ENNReal.ofReal (Real.exp (-s * (G z - E_G))))
    (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (hG_meas.sub measurable_const)))).aemeasurable
    (ENNReal.ofReal c)
  have hmul_le : ENNReal.ofReal c * (Measure.pi μ) {z : Fin M → ℂ | G z < t_cut} ≤
      ENNReal.ofReal (Real.exp (174080 * (M : ℝ) * s ^ 2)) := by
    calc ENNReal.ofReal c * (Measure.pi μ) {z : Fin M → ℂ | G z < t_cut}
        ≤ ENNReal.ofReal c * (Measure.pi μ)
            {z : Fin M → ℂ | ENNReal.ofReal c ≤ ENNReal.ofReal (Real.exp (-s * (G z - E_G)))} := by
          gcongr
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-s * (G z - E_G))) ∂(Measure.pi μ) := hmarkov
      _ ≤ ENNReal.ofReal (Real.exp (174080 * (M : ℝ) * s ^ 2)) := hmgf_M
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (Measure.pi μ) {z : Fin M → ℂ | G z < t_cut}
      = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * (Measure.pi μ) {z : Fin M → ℂ | G z < t_cut}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (Real.exp (174080 * (M : ℝ) * s ^ 2)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-s * (E_G - t_cut) + 174080 * (M : ℝ) * s ^ 2)) := by
        rw [← ENNReal.ofReal_inv_of_pos hc_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [c]
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1; ring

/-! ## Section 5: General Gaussian Borel–Cantelli Assembly (`d ≥ 2` and `d = 1`) -/

private def finsetSplitEquiv {α : Type*} [DecidableEq α] {A M : Finset α} (hsub : M ⊆ A)
    {kM kU : ℕ} (eM : Fin kM ≃ {x // x ∈ M}) (eU : Fin kU ≃ {x // x ∈ A \ M}) :
    Fin kM ⊕ Fin kU ≃ {x // x ∈ A} where
  toFun s := match s with
    | Sum.inl i => ⟨(eM i).1, hsub (eM i).2⟩
    | Sum.inr j => ⟨(eU j).1, (Finset.mem_sdiff.mp (eU j).2).1⟩
  invFun x :=
    if hm : x.1 ∈ M then Sum.inl (eM.symm ⟨x.1, hm⟩)
    else Sum.inr (eU.symm ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hm⟩⟩)
  left_inv s := by
    cases s with
    | inl i => simp [(eM i).2]
    | inr j =>
      have hnm : (eU j).1 ∉ M := (Finset.mem_sdiff.mp (eU j).2).2
      simp [hnm]
  right_inv x := by
    by_cases hm : x.1 ∈ M <;> simp [hm]

private lemma finsetSplit_reconstruct {α : Type*} [DecidableEq α] {A M : Finset α} (hsub : M ⊆ A)
    {kM kU : ℕ} (eM : Fin kM ≃ {x // x ∈ M}) (eU : Fin kU ≃ {x // x ∈ A \ M})
    (g : α → ℂ) (x : α) (hx : x ∈ A) :
    (if hm : x ∈ M then g ((finsetSplitEquiv hsub eM eU (Sum.inl (eM.symm ⟨x, hm⟩))).1)
     else if hu : x ∈ A \ M then g ((finsetSplitEquiv hsub eM eU (Sum.inr (eU.symm ⟨x, hu⟩))).1)
     else 0) = g x := by
  by_cases hm : x ∈ M
  · simp [hm, finsetSplitEquiv]
  · have hu : x ∈ A \ M := Finset.mem_sdiff.mpr ⟨hx, hm⟩
    simp [hm, hu, finsetSplitEquiv]

private lemma perturbedMatrix_congr_on_active {d b : ℕ} (H : Symbol d b)
    (cells : Finset (Fin d → ℤ))
    (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ε : ℝ) (z1 z2 : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ)
    (h : ∀ e ∈ activePairs, z1 e = z2 e) :
    perturbedMatrix H cells activePairs ε z1 = perturbedMatrix H cells activePairs ε z2 := by
  ext u v
  unfold perturbedMatrix
  simp only [Matrix.of_apply]
  split_ifs with hmem
  · rw [h _ hmem]
  · rfl

/-- **General Gaussian Borel–Cantelli a.s. log-determinant limit** (shared by both `d ≥ 2` and
`d = 1`!). Given a Gaussian disorder ensemble, per-`L` upper bound on the truncation box
`{‖z_e‖ ≤ T_L}`, and per-`L` matched/unmatched polynomial decomposition `Ppoly, Qpoly`, proves
`∀ᵐ sample ∂Pmeas, (∀ᶠ L, D L sample ≠ 0) ∧ Tendsto (fun L => (N L)⁻¹ * Real.log ‖D L sample‖) atTop (nhds φ)`. -/
private lemma gaussian_borel_cantelli_as_limit {d b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (N : ℕ → ℕ)
    (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ)
    (hdis : IsGaussianDisorderEnsemble Pmeas activePairs ξ)
    (D : ℕ → Ω → ℂ)
    (φ c1 C_deg : ℝ)
    (errUp errLow matchRatio : ℕ → ℝ) (L0 : ℕ)
    (hc1 : 0 < c1) (hCdeg : 0 < C_deg)
    (herrUp_tend : Tendsto errUp atTop (nhds 0))
    (herrLow_tend : Tendsto errLow atTop (nhds 0))
    (hmatch_tend : Tendsto matchRatio atTop (nhds 0))
    (hN_lb : ∀ L ≥ L0, 1 ≤ N L ∧ c1 * (L : ℝ) ≤ (N L : ℝ))
    (hact_le : ∀ L ≥ L0, ((activePairs L).card : ℝ) ≤ C_deg * (N L : ℝ))
    (hUp_det : ∀ L ≥ L0, ∀ sample : Ω,
      (∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ gaussTruncRadius N L) →
      D L sample ≠ 0 →
      ((N L : ℝ)⁻¹ * Real.log ‖D L sample‖) ≤ φ + errUp L)
    (hperL : ∀ L ≥ L0,
      ∃ (Mm Mu : ℕ) (eSplit : Fin Mm ⊕ Fin Mu ≃ {e // e ∈ activePairs L})
        (Ppoly : (Fin Mm ⊕ Fin Mu → ℂ) → ℂ) (Qpoly : (Fin Mu → ℂ) → ℂ),
        (∀ (j : Fin Mm ⊕ Fin Mu) (z : Fin Mm ⊕ Fin Mu → ℂ),
          ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t) ∧
        IsMultiaffine Qpoly ∧
        (∀ u : Fin Mu → ℂ,
          Qpoly u = ∑ s : Finset (Fin Mm),
            ((-1 : ℂ) ^ (Mm - s.card)) *
              Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)) ∧
        Qpoly 0 ≠ 0 ∧
        (∀ sample : Ω, Ppoly (fun i => ξ L (eSplit i).1 sample) = D L sample) ∧
        (Mu : ℝ) ≤ C_deg * (N L : ℝ) ∧
        ((Mm + Mu : ℕ) : ℝ) ≤ C_deg * (N L : ℝ) ∧
        (Mm : ℝ) / (N L : ℝ) ≤ matchRatio L ∧
        (∀ z : Fin Mm ⊕ Fin Mu → ℂ,
          (∀ i, ‖z i‖ ≤ gaussTruncRadius N L) → Ppoly z ≠ 0 →
          (N L : ℝ)⁻¹ * Real.log ‖Ppoly z‖ ≤ φ + errUp L) ∧
        φ - errLow L ≤ (N L : ℝ)⁻¹ * Real.log ‖Qpoly 0‖) :
    ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, D L sample ≠ 0) ∧
      Tendsto (fun L : ℕ => (N L : ℝ)⁻¹ * Real.log ‖D L sample‖) atTop (nhds φ) := by
  -- 1. Extract per-L truncated-Gaussian expectation `ELogP L` and failure bounds
  have hperL_prob : ∀ L ≥ L0,
      ∃ (ELogP : ℝ) (f : ℝ → ℝ),
        (Pmeas ({sample | D L sample = 0} ∩ {sample | ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ gaussTruncRadius N L}) = 0) ∧
        IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) ∧
        (∀ τ : ℝ, f τ ≤ φ + errUp L) ∧
        (φ - errLow L ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) / (2 * Real.pi)) ∧
        (∀ τ : ℝ, |f τ - f 0| ≤ C_deg * gaussRotModulus |τ|) ∧
        f 0 - 1360 * matchRatio L ≤ ELogP / (N L : ℝ) ∧
        ELogP / (N L : ℝ) ≤ φ + errUp L ∧
        (∀ (t_cut s : ℝ), 0 < s → s ≤ 1 / 16 →
          Pmeas ({sample | Real.log ‖D L sample‖ < t_cut} ∩
            {sample | ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ gaussTruncRadius N L}) ≤
            ENNReal.ofReal (Real.exp (-s * (ELogP - t_cut) + 174080 * C_deg * s ^ 2 * (N L : ℝ)))) := by
    intro L hL
    obtain ⟨hN1, _⟩ := hN_lb L hL
    have hNpos : (0 : ℝ) < (N L : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
    obtain ⟨Mm, Mu, eSplit, Ppoly, Qpoly, hP_ma, hQ_ma, hQ_def, hQ0_ne, hP_eval, hMunm_le,
      hMtot_le, hmatch_ratio, hP_ub, hQ0_lb⟩ := hperL L hL
    set T : ℝ := gaussTruncRadius N L
    have hT3 : 3 ≤ T := gaussTruncRadius_ge_three N L
    have hT1 : 1 ≤ T := gaussTruncRadius_ge_one N L
    let ξ_split : Fin Mm ⊕ Fin Mu → Ω → ℂ := fun i sample => ξ L (eSplit i).1 sample
    have hind_split : iIndepFun ξ_split Pmeas := (hdis.1 L).precomp eSplit.injective
    have hξ_split : ∀ i, IsStandardRealGaussian Pmeas (ξ_split i) ∨
        IsStandardComplexGaussian Pmeas (ξ_split i) := fun i => hdis.2 L (eSplit i).1 (eSplit i).2
    let μ : Fin Mm ⊕ Fin Mu → Measure ℂ := fun i => truncGaussianMeasure Pmeas (ξ_split i) T
    have hμ : ∀ i, IsUniformTruncatedGaussian (μ i) T := fun i =>
      truncGaussianMeasure_isUniform Pmeas (ξ_split i) (hξ_split i) hT3
    have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).prob
    -- Bound on `Qpoly` via `fourier_matched_coeff_norm_le` with `B0 := T ≥ 1`
    set U_Q : ℝ := (N L : ℝ) * (φ + errUp L)
    have hP_norm_ub : ∀ z : Fin Mm ⊕ Fin Mu → ℂ, (∀ i, ‖z i‖ ≤ T) → ‖Ppoly z‖ ≤ Real.exp U_Q := by
      intro z hz
      by_cases hPz : Ppoly z = 0
      · rw [hPz, norm_zero]; exact (Real.exp_pos _).le
      · have hlog := hP_ub z hz hPz
        have hmul : Real.log ‖Ppoly z‖ ≤ U_Q := by
          have := mul_le_mul_of_nonneg_left hlog hNpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
        rw [← Real.exp_log (norm_pos_iff.mpr hPz)]
        exact Real.exp_le_exp.mpr hmul
    have hQ_ub : ∀ u : Fin Mu → ℂ, (∀ j, ‖u j‖ ≤ T) → Qpoly u ≠ 0 → Real.log ‖Qpoly u‖ ≤ U_Q := by
      intro u hu hQu
      have hnorm : ‖Qpoly u‖ ≤ Real.exp U_Q := by
        rw [hQ_def u]
        exact fourier_matched_coeff_norm_le Ppoly hP_ma T hT1 (Real.exp U_Q) (Real.exp_pos _).le
          hP_norm_ub u hu
      have hlog := Real.log_le_log (norm_pos_iff.mpr hQu) hnorm
      rwa [Real.log_exp] at hlog
    -- Apply Gaussian Lemma 7.3 on `Measure.pi μ`
    obtain ⟨hmatched, hf_int, hf_jensen, hf_ub, hf_rot⟩ :=
      gaussian_lemma_7_3_common_phase_rotation hT3 μ hμ Ppoly Qpoly hN1 hMunm_le hP_ma hQ_ma
        hQ_def hQ0_ne U_Q hQ_ub
    -- Reindex `Ppoly` to `Fin (Mm + Mu)` for nonvanishing + Gaussian Lemma 7.4
    let ef : Fin (Mm + Mu) ≃ Fin Mm ⊕ Fin Mu := finSumFinEquiv.symm
    let Pfin : (Fin (Mm + Mu) → ℂ) → ℂ := fun w => Ppoly (w ∘ ef.symm)
    have hPfin_ma : IsMultiaffine Pfin := isMultiaffine_equiv ef hP_ma
    have hP_ne : ∃ z, Ppoly z ≠ 0 := by
      by_contra hall; push Not at hall
      have hQ0 : Qpoly 0 = 0 := by
        rw [hQ_def 0]; exact Finset.sum_eq_zero fun s _ => by rw [hall _]; ring
      exact hQ0_ne hQ0
    have hPfin_ne : ∃ w, Pfin w ≠ 0 := by
      rcases hP_ne with ⟨z, hz⟩
      exact ⟨z ∘ ef, by simpa [Pfin, Function.comp_def] using hz⟩
    let μfin : Fin (Mm + Mu) → Measure ℂ := fun i => μ (ef i)
    have hμfin : ∀ i, IsUniformTruncatedGaussian (μfin i) T := fun i => hμ (ef i)
    have hmp_ef : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef)
        (Measure.pi μfin) (Measure.pi μ) := by
      refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef).measurable, ?_⟩
      exact Measure.pi_map_piCongrLeft ef μ
    have hPfin_ae_int := gaussian_multiaffine_ae_ne_zero_and_integrable_log μfin hT3 hμfin Pfin hPfin_ma hPfin_ne
    have hP_ae_ne : ∀ᵐ z ∂(Measure.pi μ), Ppoly z ≠ 0 := by
      have h1 := hmp_ef.symm.quasiMeasurePreserving.ae hPfin_ae_int.1
      filter_upwards [h1] with z hz
      have heq : ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef).symm z) ∘ ef.symm = z := by
        ext i; simp [piCongrLeft_const_symm_apply]
      simpa [Pfin, heq] using hz
    have hP_int : Integrable (fun z => Real.log ‖Ppoly z‖) (Measure.pi μ) := by
      have hfeq : (fun w => Real.log ‖Ppoly ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef) w)‖) =
          (fun w => Real.log ‖Pfin w‖) := by
        ext w; dsimp only [Pfin]; congr 3; ext i; exact piCongrLeft_const_apply ef w i
      exact (hmp_ef.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef).measurableEmbedding
        (g := fun z => Real.log ‖Ppoly z‖)).mp (by rw [Function.comp_def, hfeq]; exact hPfin_ae_int.2)
    have hP_cont : Continuous Ppoly := by
      have hc := isMultiaffine_continuous hPfin_ma
      have heq : Ppoly = Pfin ∘ (fun z => z ∘ ef) := by ext z; simp [Pfin, Function.comp_def]
      rw [heq]; exact hc.comp (continuous_pi fun i => continuous_apply (ef i))
    have htrunc_eq : {sample : Ω | ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ T} =
        {sample : Ω | ∀ i : Fin Mm ⊕ Fin Mu, ‖ξ_split i sample‖ ≤ T} := by
      ext sample
      constructor
      · intro h i; exact h (eSplit i).1 (eSplit i).2
      · intro h e he
        have := h (eSplit.symm ⟨e, he⟩)
        simpa [ξ_split] using this
    set ELogP : ℝ := ∫ z, Real.log ‖Ppoly z‖ ∂(Measure.pi μ)
    let f : ℝ → ℝ := fun τ =>
      (N L : ℝ)⁻¹ * ∫ u, Real.log ‖Qpoly (fun j => Complex.exp (Complex.I * (τ : ℂ)) * u j)‖
        ∂(Measure.pi fun j => μ (Sum.inr j))
    refine ⟨ELogP, f, ?_, hf_int, ?_, ?_, hf_rot, ?_, ?_, ?_⟩
    · -- Measure zero of `{D = 0} ∩ trunc`
      have hS_meas : MeasurableSet {z : Fin Mm ⊕ Fin Mu → ℂ | Ppoly z = 0} :=
        isClosed_singleton.preimage hP_cont |>.measurableSet
      have hset_eq : {sample | D L sample = 0} = {sample | (fun i => ξ_split i sample) ∈ {z | Ppoly z = 0}} := by
        ext sample; simp only [Set.mem_ofPred_eq]; rw [hP_eval sample]
      rw [hset_eq, htrunc_eq]
      have hle := measure_event_inter_trunc_le_pi Pmeas ξ_split hind_split hξ_split hT3 hS_meas
      have hzero : (Measure.pi μ) {z : Fin Mm ⊕ Fin Mu → ℂ | Ppoly z = 0} = 0 := by
        simpa [ae_iff] using hP_ae_ne
      exact le_antisymm (hle.trans_eq hzero) bot_le
    · intro τ
      have h4 := hf_ub τ
      have hrew : (N L : ℝ)⁻¹ * U_Q = φ + errUp L := by
        dsimp only [U_Q]; field_simp [hNpos.ne']
      rwa [hrew] at h4
    · exact hQ0_lb.trans hf_jensen
    · -- `f 0 - 1360 * matchRatio L ≤ ELogP / N L`
      have hf0 : f 0 = (N L : ℝ)⁻¹ * ∫ u, Real.log ‖Qpoly u‖ ∂(Measure.pi fun j => μ (Sum.inr j)) := by
        dsimp only [f]; simp
      have hdiv := mul_le_mul_of_nonneg_left hmatched (inv_nonneg.mpr hNpos.le)
      rw [mul_sub, ← hf0] at hdiv
      have hrew1 : (N L : ℝ)⁻¹ * (1360 * (Mm : ℝ)) = 1360 * ((Mm : ℝ) / (N L : ℝ)) := by ring
      have hrew2 : (N L : ℝ)⁻¹ * ELogP = ELogP / (N L : ℝ) := by ring
      rw [hrew1, hrew2] at hdiv
      linarith
    · -- `ELogP / N L ≤ φ + errUp L`
      have hae_ball : ∀ᵐ z ∂(Measure.pi μ), ∀ i, ‖z i‖ ≤ T :=
        ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (hμ i).ae_bound
      have hle : ELogP ≤ U_Q := by
        have h1 : ELogP ≤ ∫ _z, U_Q ∂(Measure.pi μ) := by
          refine integral_mono_ae hP_int (integrable_const U_Q) ?_
          filter_upwards [hP_ae_ne, hae_ball] with z hne hbd
          have hlog := hP_ub z hbd hne
          have := mul_le_mul_of_nonneg_left hlog hNpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
        simpa [integral_const, probReal_univ] using h1
      rw [div_le_iff₀ hNpos]
      dsimp only [U_Q] at hle; linarith
    · -- Doob concentration transferred from `Measure.pi μ` to `Pmeas` on `{trunc}`
      intro t_cut s hs hs_le
      have hS_meas : MeasurableSet {z : Fin Mm ⊕ Fin Mu → ℂ | Real.log ‖Ppoly z‖ < t_cut} :=
        measurableSet_lt (Real.measurable_log.comp hP_cont.measurable.norm) measurable_const
      have hset_eq : {sample | Real.log ‖D L sample‖ < t_cut} =
          {sample | (fun i => ξ_split i sample) ∈ {z | Real.log ‖Ppoly z‖ < t_cut}} := by
        ext sample; simp only [Set.mem_ofPred_eq]; rw [hP_eval sample]
      rw [hset_eq, htrunc_eq]
      have htr := measure_event_inter_trunc_le_pi Pmeas ξ_split hind_split hξ_split hT3 hS_meas
      have hpre_ef : (Measure.pi μ) {z | Real.log ‖Ppoly z‖ < t_cut} =
          (Measure.pi μfin) {w | Real.log ‖Pfin w‖ < t_cut} := by
        have h := hmp_ef.measure_preimage hS_meas.nullMeasurableSet
        have hpre_set : (MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef) ⁻¹' {z | Real.log ‖Ppoly z‖ < t_cut} =
            {w | Real.log ‖Pfin w‖ < t_cut} := by
          ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pfin]
          have heq : (MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef) w = w ∘ ef.symm := by
            ext i; exact piCongrLeft_const_apply ef w i
          rw [heq]
        rw [← hpre_set, h]
      have hint_ef : ELogP = ∫ w, Real.log ‖Pfin w‖ ∂(Measure.pi μfin) := by
        dsimp only [ELogP]
        rw [← hmp_ef.integral_comp' (fun z => Real.log ‖Ppoly z‖)]
        congr 1; ext w; dsimp only [Pfin]
        have heq : (MeasurableEquiv.piCongrLeft (fun _ => ℂ) ef) w = w ∘ ef.symm := by
          ext i; exact piCongrLeft_const_apply ef w i
        rw [heq]
      have hdoob := gaussian_lemma_7_4_doob_concentration μfin hT3 hμfin Pfin hPfin_ma hPfin_ne
        t_cut s hs hs_le
      rw [← hpre_ef, ← hint_ef] at hdoob
      refine (htr.trans hdoob).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have h1 : 174080 * ((Mm + Mu : ℕ) : ℝ) * s ^ 2 ≤ 174080 * C_deg * s ^ 2 * (N L : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hMtot_le (show (0 : ℝ) ≤ 174080 * s ^ 2 by positivity)
        linarith
      linarith
  -- 2. Choose `ELogP_seq` and `f_seq` across `L ≥ L0` and prove `ELogP_seq L / N L → φ`
  have hchoice : ∀ k : ℕ, ∃ (ELogP : ℝ) (f : ℝ → ℝ),
      Pmeas ({sample | D (L0 + k) sample = 0} ∩
        {sample | ∀ e ∈ activePairs (L0 + k), ‖ξ (L0 + k) e sample‖ ≤ gaussTruncRadius N (L0 + k)}) = 0 ∧
      IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) ∧
      (∀ τ : ℝ, f τ ≤ φ + errUp (L0 + k)) ∧
      (φ - errLow (L0 + k) ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), f τ) / (2 * Real.pi)) ∧
      (∀ τ : ℝ, |f τ - f 0| ≤ C_deg * gaussRotModulus |τ|) ∧
      f 0 - 1360 * matchRatio (L0 + k) ≤ ELogP / (N (L0 + k) : ℝ) ∧
      ELogP / (N (L0 + k) : ℝ) ≤ φ + errUp (L0 + k) ∧
      (∀ (t_cut s : ℝ), 0 < s → s ≤ 1 / 16 →
        Pmeas ({sample | Real.log ‖D (L0 + k) sample‖ < t_cut} ∩
          {sample | ∀ e ∈ activePairs (L0 + k), ‖ξ (L0 + k) e sample‖ ≤ gaussTruncRadius N (L0 + k)}) ≤
          ENNReal.ofReal (Real.exp (-s * (ELogP - t_cut) + 174080 * C_deg * s ^ 2 * (N (L0 + k) : ℝ)))) :=
    fun k => hperL_prob (L0 + k) (Nat.le_add_right L0 k)
  choose ELogP_s f_s hzero_s hf_int_s hf_ub_s hf_jensen_s hf_rot_s hEL_lb_s hEL_ub_s hdoob_s using hchoice
  have hshift_atTop : Tendsto (fun k : ℕ => L0 + k) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat L0
  have hf0_tend : Tendsto (fun k : ℕ => f_s k 0) atTop (nhds φ) := by
    have hω_tend : Tendsto (fun r => C_deg * gaussRotModulus r) (nhds 0) (nhds 0) := by
      simpa using gaussRotModulus_tendsto.const_mul C_deg
    exact AmoebaRonkin.jensen_poly_lower_and_equicontinuity_limit.2 φ f_s
      (fun k => errLow (L0 + k)) (fun k => errUp (L0 + k)) (fun r => C_deg * gaussRotModulus r)
      (herrLow_tend.comp hshift_atTop)
      (herrUp_tend.comp hshift_atTop)
      hω_tend hf_int_s hf_ub_s hf_jensen_s hf_rot_s
  have hEL_tend : Tendsto (fun k : ℕ => ELogP_s k / (N (L0 + k) : ℝ)) atTop (nhds φ) := by
    have hlb_tend : Tendsto (fun k : ℕ => f_s k 0 - 1360 * matchRatio (L0 + k)) atTop (nhds φ) := by
      have h1 : Tendsto (fun k : ℕ => 1360 * matchRatio (L0 + k)) atTop (nhds 0) := by
        simpa using (hmatch_tend.comp hshift_atTop).const_mul 1360
      simpa using hf0_tend.sub h1
    have hub_tend : Tendsto (fun k : ℕ => φ + errUp (L0 + k)) atTop (nhds φ) := by
      simpa using tendsto_const_nhds.add (herrUp_tend.comp hshift_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlb_tend hub_tend hEL_lb_s hEL_ub_s
  -- 3. Combine a.s. truncation with per-`k` nonvanishing and Doob concentration via Borel–Cantelli
  have hae_trunc : ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop,
      ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ gaussTruncRadius N L :=
    ae_eventually_truncated Pmeas N activePairs ξ hdis hc1 hCdeg
      (eventually_atTop.mpr ⟨L0, hN_lb⟩) (eventually_atTop.mpr ⟨L0, hact_le⟩)
  have hae_ne : ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop, D L sample ≠ 0 := by
    have hae_zero_k : ∀ k : ℕ, ∀ᵐ sample ∂Pmeas,
        ¬ (D (L0 + k) sample = 0 ∧
          ∀ e ∈ activePairs (L0 + k), ‖ξ (L0 + k) e sample‖ ≤ gaussTruncRadius N (L0 + k)) := by
      intro k
      rw [ae_iff]
      have hset : {sample | ¬ ¬ (D (L0 + k) sample = 0 ∧
          ∀ e ∈ activePairs (L0 + k), ‖ξ (L0 + k) e sample‖ ≤ gaussTruncRadius N (L0 + k))} =
          {sample | D (L0 + k) sample = 0} ∩
          {sample | ∀ e ∈ activePairs (L0 + k), ‖ξ (L0 + k) e sample‖ ≤ gaussTruncRadius N (L0 + k)} := by
        ext sample; simp
      rw [hset]
      exact hzero_s k
    filter_upwards [hae_trunc, ae_all_iff.mpr hae_zero_k] with sample htr hne
    filter_upwards [htr, eventually_ge_atTop L0] with L htrL hLL0
    intro hD0
    have h := hne (L - L0)
    rw [Nat.add_sub_of_le hLL0] at h
    exact h ⟨hD0, htrL⟩
  have hlower_delta : ∀ n : ℕ,
      ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop,
        φ - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (N L : ℝ)⁻¹ * Real.log ‖D L sample‖ := by
    intro n
    set δ : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
    have hδ : 0 < δ := by positivity
    let pFail : ℕ → ℝ → ℝ := fun k d' =>
      (Pmeas ({sample | Real.log ‖D (L0 + k) sample‖ < (N (L0 + k) : ℝ) * (φ - d')} ∩
        {sample | ∀ e ∈ activePairs (L0 + k), ‖ξ (L0 + k) e sample‖ ≤ gaussTruncRadius N (L0 + k)})).toReal
    have hpFail_bd : ∀ (k : ℕ) (s : ℝ), 0 < s → s ≤ (1 / 4 : ℝ) / 4 →
        pFail k δ ≤ Real.exp (-s * (ELogP_s k - (N (L0 + k) : ℝ) * (φ - δ)) +
          174080 * C_deg * s ^ 2 * (N (L0 + k) : ℝ)) := by
      intro k s hs hs_le
      have h1 := hdoob_s k ((N (L0 + k) : ℝ) * (φ - δ)) s hs (by linarith)
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h1
    obtain ⟨c, hc_pos, hc_ev⟩ := AmoebaRonkin.subexponential_martingale_tail_optimization.2
      φ (1 / 4) 174080 C_deg δ (fun k => N (L0 + k)) ELogP_s pFail
      (by norm_num) (by norm_num) hCdeg hδ (fun k => (hN_lb (L0 + k) (Nat.le_add_right L0 k)).1)
      hEL_tend hpFail_bd
    let E_low : ℕ → Set Ω := fun k =>
      {sample | Real.log ‖D (L0 + k) sample‖ < (N (L0 + k) : ℝ) * (φ - δ)} ∩
      {sample | ∀ e ∈ activePairs (L0 + k), ‖ξ (L0 + k) e sample‖ ≤ gaussTruncRadius N (L0 + k)}
    have hsum_real : Summable (fun k : ℕ => pFail k δ) := by
      obtain ⟨k0, hk0⟩ := eventually_atTop.mp hc_ev
      have hq_lt : Real.exp (-(c * c1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hgeom : Summable (fun k : ℕ => (Real.exp (-(c * c1))) ^ k) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt
      refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) ?_ ?_ (f := fun k =>
          if k < k0 then pFail k δ else (Real.exp (-(c * c1))) ^ k)
      · intro k
        by_cases hk : k < k0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have h1 := hk0 k (Nat.le_of_not_lt hk)
          have h2 : c1 * (k : ℝ) ≤ (N (L0 + k) : ℝ) := by
            have hlb := (hN_lb (L0 + k) (Nat.le_add_right L0 k)).2
            have hk_le : (k : ℝ) ≤ ((L0 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k L0
            nlinarith
          refine h1.trans ?_
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          nlinarith
      · refine hgeom.congr_cofinite ?_
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [eventually_ge_atTop k0] with k hk
        have : ¬ k < k0 := Nat.not_lt.mpr hk
        simp [this]
    have hsum_ne_top : (∑' k : ℕ, Pmeas (E_low k)) ≠ ⊤ := by
      have heq : (∑' k : ℕ, Pmeas (E_low k)) = ENNReal.ofReal (∑' k : ℕ, pFail k δ) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum_real]
        congr 1; ext k; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [heq]; exact ENNReal.ofReal_ne_top
    have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
    have hae_k : ∀ᵐ sample ∂Pmeas, ∀ᶠ k : ℕ in atTop, sample ∉ E_low k := by
      rw [ae_iff]
      have hset : {sample | ¬ ∀ᶠ k : ℕ in atTop, sample ∉ E_low k} = limsup E_low atTop := by
        ext sample; simp [Filter.limsup_eq_iInf_iSup_of_nat, Filter.eventually_atTop]
      rw [hset]; exact hbc
    filter_upwards [hae_trunc, hae_k] with sample htr hk_ev
    obtain ⟨k1, hk1⟩ := eventually_atTop.mp hk_ev
    filter_upwards [htr, eventually_ge_atTop (L0 + k1)] with L htrL hLbig
    have hLL0 : L0 ≤ L := le_trans (Nat.le_add_right L0 k1) hLbig
    have hk_ge : k1 ≤ L - L0 := by omega
    have hnot : sample ∉ E_low (L - L0) := hk1 (L - L0) hk_ge
    have hlog_ge : (N L : ℝ) * (φ - δ) ≤ Real.log ‖D L sample‖ := by
      by_contra hlt
      push Not at hlt
      apply hnot
      dsimp only [E_low]
      rw [Nat.add_sub_of_le hLL0]
      exact ⟨hlt, htrL⟩
    have hNpos : (0 : ℝ) < (N L : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hN_lb L hLL0).1
    have := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hNpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at this
  filter_upwards [hae_trunc, hae_ne, ae_all_iff.mpr hlower_delta] with sample htr hne hlow
  refine ⟨hne, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hup_ev : ∀ᶠ L : ℕ in atTop, errUp L < ε := herrUp_tend.eventually (gt_mem_nhds hε)
  have hall := (htr.and hne).and ((hlow n).and (hup_ev.and (eventually_ge_atTop L0)))
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp hall
  refine ⟨L1, fun L hL => ?_⟩
  have ⟨⟨htrL, hneL⟩, hlowL, hupL, hLL0⟩ := hL1 L hL
  have hUpL := hUp_det L hLL0 sample htrL hneL
  rw [Real.dist_eq, abs_lt]
  have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa [one_div] using hn
  constructor <;> linarith

/-! ## Section 6: General Uniform Upper Bound and Schur–Frobenius Second-Moment Bound -/

/-- General uniform upper bound at `φ(E)` (works for ANY `d ≥ 1`, arbitrary Følner `cells L`,
and arbitrary truncation radius `T L ≥ 1`). -/
private lemma uniform_upper_bound_at_phi_general
    {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ) (K : ℕ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (cells : ℕ → Finset (Fin d → ℤ))
    (hcells_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (cells L).card)
    (hfolner : ∀ r : ℕ,
      Tendsto (fun L : ℕ =>
        (((cells L).filter fun x => ∃ δ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(r : ℤ)) (r : ℤ)),
            x + δ ∉ cells L).card : ℝ) / ((cells L).card : ℝ))
        atTop (nhds 0))
    (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ cells L ∧ p.2.1 ∈ cells L ∧ maxDistInt p.1.1 p.2.1 ≤ K)
    (isBulk : Bool) (ε T : ℕ → ℝ)
    (hε_pos : ∀ L, 0 < ε L) (hT_ge : ∀ L, 1 ≤ T L)
    (hpert_small :
      if isBulk then
        Tendsto (fun L => ε L * T L) atTop (nhds 0)
      else
        (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((cells L).card : ℝ)) * (1 + Real.log (1 + T L)))
          atTop (nhds 0)) :
    ∃ errUp : ℕ → ℝ, Tendsto errUp atTop (nhds 0) ∧
      ∀ᶠ L : ℕ in atTop,
        ∀ z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ,
          (∀ e ∈ activePairs L, ‖z e‖ ≤ T L) →
          let D := (perturbedMatrix H (cells L) (activePairs L) (ε L) z -
            E • (1 : Matrix _ _ ℂ)).det
          D ≠ 0 →
          ((cells L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤ amoebaPotentialReal H E + errUp L := by
  obtain ⟨⟨C_tail, β, _, hβ_pos, htail⟩, hint, _, _, _⟩ :=
    lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  have hae_ne : ∀ u : Fin d → ℝ, ∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H E u θ ≠ 0 := by
    intro u
    rw [ae_iff]
    have hzero_le : ∀ n : ℕ,
        torusProbMeasure d {θ : Fin d → ℝ | ¬ charPolySymbol H E u θ ≠ 0} ≤
          ENNReal.ofReal (C_tail * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) := by
      intro n
      have hsub : {θ : Fin d → ℝ | ¬ charPolySymbol H E u θ ≠ 0} ⊆
          {θ : Fin d → ℝ | ‖charPolySymbol H E u θ‖ < ((n + 1 : ℕ) : ℝ)⁻¹} := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq, not_not] at hθ ⊢
        rw [hθ, norm_zero]; positivity
      have hs_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hs_le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact (measure_mono hsub).trans (htail u _ hs_pos hs_le)
    have htend0 : Tendsto (fun n : ℕ => ENNReal.ofReal (C_tail * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β))
        atTop (nhds 0) := by
      have hreal : Tendsto (fun n : ℕ => C_tail * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
          have hc := (Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)).tendsto.comp h1
          simpa [Function.comp_def, Real.zero_rpow hβ_pos.ne'] using hc
        simpa using h2.const_mul C_tail
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact le_antisymm (ge_of_tendsto' htend0 hzero_le) bot_le
  refine exists_vanishing_error_prop
    (fun L η => ∀ z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ,
      (∀ e ∈ activePairs L, ‖z e‖ ≤ T L) →
      let D := (perturbedMatrix H (cells L) (activePairs L) (ε L) z -
        E • (1 : Matrix _ _ ℂ)).det
      D ≠ 0 →
      ((cells L).card : ℝ)⁻¹ * Real.log ‖D‖ ≤ amoebaPotentialReal H E + η) ?_
  intro k
  let η : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hη : 0 < η := by positivity
  have hne_range : (Set.range (ronkinReal H E)).Nonempty := ⟨ronkinReal H E 0, 0, rfl⟩
  obtain ⟨_, ⟨u, rfl⟩, hu_lt⟩ := Real.lt_sInf_add_pos hne_range (show 0 < η / 3 by positivity)
  have htend_Q := tendsto_clipped_singularValues_integral_to_ronkin hb H E u (hint u) (hae_ne u)
  obtain ⟨n, hn⟩ := (htend_Q.eventually (gt_mem_nhds (by linarith : ronkinReal H E u < ronkinReal H E u + η / 3))).exists
  let Q' : ℝ := ((n + 1 : ℕ) : ℝ)
  have hQ' : 0 < Q' := by positivity
  obtain ⟨err, herr_tend, herr_ev⟩ :=
    lemma_7_1_clipped_trace_upper hd hb H E K cells hcells_pos hfolner activePairs hactive_range
      isBulk ε T hε_pos hT_ge hpert_small u Q' hQ'
  have herr_small : ∀ᶠ L : ℕ in atTop, err L < η / 3 :=
    herr_tend.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))
  filter_upwards [herr_ev, herr_small] with L hL herrL z hz D hD
  have hstep := hL z hz hD
  have hphi_eq : amoebaPotentialReal H E = sInf (Set.range (ronkinReal H E)) := rfl
  dsimp only [D] at hstep ⊢
  linarith

/-- **Schur–Frobenius second-moment bound for truncated perturbations**:
for any matrix `M = perturbedMatrix H cells activePairs ε z` with `∀ e ∈ activePairs, ‖z e‖ ≤ T`,
the normalized sum of squared eigenvalue moduli is bounded by
`2 * C_H + 2 * (activePairs.card / (b * cells.card)) * (ε * T)^2`. -/
private lemma schur_frobenius_second_moment_le {d b : ℕ} (hb : 1 ≤ b)
    (H : Symbol d b) (cells : Finset (Fin d → ℤ)) (hcells : 1 ≤ cells.card)
    (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ε T : ℝ) (hε : 0 ≤ ε) (_hT : 0 ≤ T)
    (z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ)
    (hz : ∀ e ∈ activePairs, ‖z e‖ ≤ T) :
    let M := perturbedMatrix H cells activePairs ε z
    let C_H : ℝ := ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ ^ 2
    ((b * cells.card : ℕ) : ℝ)⁻¹ * (M.charpoly.roots.map (fun w : ℂ => ‖w‖ ^ 2)).sum ≤
      2 * C_H + 2 * ((activePairs.card : ℝ) / ((b * cells.card : ℕ) : ℝ)) * (ε * T) ^ 2 := by
  intro M C_H
  let n : ℕ := Fintype.card (Orbital cells b)
  have hn_eq : n = b * cells.card := by simp [n, mul_comm]
  let e : Orbital cells b ≃ Fin n := Fintype.equivFin (Orbital cells b)
  let A : Matrix (Fin n) (Fin n) ℂ := M.reindex e e
  have hchar : A.charpoly = M.charpoly := Matrix.charpoly_reindex e M
  have hschur : (M.charpoly.roots.map (fun w : ℂ => ‖w‖ ^ 2)).sum ≤
      ∑ u : Orbital cells b, ∑ v : Orbital cells b, ‖M u v‖ ^ 2 := by
    rw [← hchar]
    refine (schur_eigNormSqSum_le_frobenius A).trans_eq ?_
    have hsum1 : ∀ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 = ∑ v : Orbital cells b, ‖M (e.symm i) v‖ ^ 2 := by
      intro i
      simpa [A, Matrix.reindex_apply, Matrix.submatrix_apply] using
        (Equiv.sum_comp e.symm (fun v : Orbital cells b => ‖M (e.symm i) v‖ ^ 2))
    simp_rw [hsum1]
    exact Equiv.sum_comp e.symm (fun u : Orbital cells b => ∑ v : Orbital cells b, ‖M u v‖ ^ 2)
  have hentry_le : ∀ u v : Orbital cells b,
      ‖M u v‖ ^ 2 ≤ 2 * ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2 +
        2 * (if ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs then (ε * T) ^ 2 else 0) := by
    intro u v
    dsimp only [M, perturbedMatrix]
    simp only [Matrix.of_apply]
    set a : ℂ := H (u.1.1 - v.1.1) u.2 v.2
    set c : ℂ := if ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs then
        (ε : ℂ) * z ((u.1.1, u.2), (v.1.1, v.2)) else 0
    have htri : ‖a + c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
      have h1 : ‖a + c‖ ≤ ‖a‖ + ‖c‖ := norm_add_le a c
      have h2 : ‖a + c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a‖ - ‖c‖)]
    have hc_sq : ‖c‖ ^ 2 ≤ if ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs then (ε * T) ^ 2 else 0 := by
      dsimp only [c]
      split_ifs with hmem
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
        have h1 : ε * ‖z ((u.1.1, u.2), (v.1.1, v.2))‖ ≤ ε * T :=
          mul_le_mul_of_nonneg_left (hz _ hmem) hε
        exact pow_le_pow_left₀ (by positivity) h1 2
      · simp
    linarith
  have hclean_sum : (∑ u : Orbital cells b, ∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2) ≤
      ((b * cells.card : ℕ) : ℝ) * C_H := by
    have hrow : ∀ u : Orbital cells b,
        (∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2) ≤ C_H := by
      intro u
      have hfilt : (∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2) =
          ∑ v ∈ Finset.univ.filter (fun v : Orbital cells b => u.1.1 - v.1.1 ∈ H.support),
            ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
        have hnot : u.1.1 - v.1.1 ∉ H.support := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hH0 : H (u.1.1 - v.1.1) = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [hH0]
      rw [hfilt]
      let f : Orbital cells b → (Fin d → ℤ) × Fin b := fun v => (u.1.1 - v.1.1, v.2)
      have hfinj : Function.Injective f := by
        intro v1 v2 h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hx : v1.1.1 = v2.1.1 := by
          have := congrArg (fun t => u.1.1 - t) h1
          simpa using this
        exact Prod.ext (Subtype.ext hx) h2
      have hsub_img : (Finset.univ.filter (fun v : Orbital cells b => u.1.1 - v.1.1 ∈ H.support)).image f ⊆
          H.support ×ˢ (Finset.univ : Finset (Fin b)) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
      have h1 : (∑ v ∈ Finset.univ.filter (fun v : Orbital cells b => u.1.1 - v.1.1 ∈ H.support),
            ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2) =
          ∑ p ∈ (Finset.univ.filter (fun v : Orbital cells b => u.1.1 - v.1.1 ∈ H.support)).image f,
            ‖H p.1 u.2 p.2‖ ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ h => hfinj h]
      rw [h1]
      calc ∑ p ∈ (Finset.univ.filter (fun v : Orbital cells b => u.1.1 - v.1.1 ∈ H.support)).image f,
              ‖H p.1 u.2 p.2‖ ^ 2
          ≤ ∑ p ∈ H.support ×ˢ (Finset.univ : Finset (Fin b)), ‖H p.1 u.2 p.2‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => sq_nonneg _
        _ = ∑ k ∈ H.support, ∑ β : Fin b, ‖H k u.2 β‖ ^ 2 := Finset.sum_product _ _ _
        _ ≤ ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact Finset.single_le_sum (f := fun α : Fin b => ∑ β : Fin b, ‖H k α β‖ ^ 2)
              (fun α _ => Finset.sum_nonneg fun β _ => sq_nonneg _)
              (Finset.mem_univ u.2)
    calc ∑ u : Orbital cells b, ∑ v : Orbital cells b, ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2
        ≤ ∑ _u : Orbital cells b, C_H := Finset.sum_le_sum fun u _ => hrow u
      _ = ((b * cells.card : ℕ) : ℝ) * C_H := by
          simp [Finset.sum_const, nsmul_eq_mul, Orbital, mul_comm]
  have hpert_sum :
      (∑ u : Orbital cells b, ∑ v : Orbital cells b,
        if ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs then (ε * T) ^ 2 else 0) ≤
      (activePairs.card : ℝ) * (ε * T) ^ 2 := by
    let pair : Orbital cells b × Orbital cells b → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) :=
      fun p => ((p.1.1.1, p.1.2), (p.2.1.1, p.2.2))
    have hpair_inj : Function.Injective pair := by
      intro p1 p2 h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
      rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
      exact Prod.ext (Prod.ext (Subtype.ext h1a) h1b) (Prod.ext (Subtype.ext h2a) h2b)
    have hrew : (∑ u : Orbital cells b, ∑ v : Orbital cells b,
          if ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs then (ε * T) ^ 2 else 0) =
        ((Finset.univ.filter (fun p : Orbital cells b × Orbital cells b => pair p ∈ activePairs)).card : ℝ) *
          (ε * T) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    have hcard : (Finset.univ.filter (fun p : Orbital cells b × Orbital cells b => pair p ∈ activePairs)).card ≤
        activePairs.card := by
      have hsub : (Finset.univ.filter (fun p : Orbital cells b × Orbital cells b => pair p ∈ activePairs)).image pair ⊆
          activePairs := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      calc (Finset.univ.filter (fun p : Orbital cells b × Orbital cells b => pair p ∈ activePairs)).card
          = ((Finset.univ.filter (fun p : Orbital cells b × Orbital cells b => pair p ∈ activePairs)).image pair).card :=
            (Finset.card_image_of_injective _ hpair_inj).symm
        _ ≤ activePairs.card := Finset.card_le_card hsub
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
  have htot : (M.charpoly.roots.map (fun w : ℂ => ‖w‖ ^ 2)).sum ≤
      2 * (((b * cells.card : ℕ) : ℝ) * C_H) + 2 * ((activePairs.card : ℝ) * (ε * T) ^ 2) := by
    have h1 : (∑ u : Orbital cells b, ∑ v : Orbital cells b, ‖M u v‖ ^ 2) ≤
        ∑ u : Orbital cells b, ∑ v : Orbital cells b,
          (2 * ‖H (u.1.1 - v.1.1) u.2 v.2‖ ^ 2 +
            2 * (if ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs then (ε * T) ^ 2 else 0)) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry_le u v
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith [hschur, hclean_sum, hpert_sum]
  have hbN_pos : (0 : ℝ) < ((b * cells.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hdiv := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hbN_pos.le)
  refine hdiv.trans_eq ?_
  field_simp [hbN_pos.ne']

/-! ## Section 7: Truncation Asymptotics and 1D End-Pair Geometry & Matching Extraction -/

private lemma tendsto_log_div_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℕ => Real.log (L : ℝ) / (L : ℝ) ^ a) atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma collarWidth_div_mul_log_tendsto_zero {d : ℕ} (hd : 2 ≤ d) (w : ℕ → ℝ)
    (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth)) :
    Tendsto (fun L : ℕ => (w L / (L : ℝ)) * Real.log (L : ℝ)) atTop (nhds 0) := by
  have _ := hd
  rcases hw with rfl | ⟨rfl, rfl⟩
  · have ha : (0 : ℝ) < 1 / (2 * ((d : ℝ) + 10)) := by positivity
    refine (tendsto_log_div_rpow_zero ha).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    unfold defaultCollarWidth
    have hsub := (Real.rpow_sub hLpos (1 - 1 / (2 * ((d : ℝ) + 10))) 1).symm
    rw [Real.rpow_one] at hsub
    rw [hsub, show (1 - 1 / (2 * ((d : ℝ) + 10))) - 1 = -(1 / (2 * ((d : ℝ) + 10))) by ring,
      Real.rpow_neg hLpos.le]
    ring
  · have ha : (0 : ℝ) < 1 / 8 := by norm_num
    refine (tendsto_log_div_rpow_zero ha).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    unfold planarCollarWidth
    have hsub := (Real.rpow_sub hLpos (7 / 8 : ℝ) 1).symm
    rw [Real.rpow_one] at hsub
    rw [hsub, show (7 / 8 : ℝ) - 1 = -(1 / 8 : ℝ) by norm_num, Real.rpow_neg hLpos.le]
    ring

private lemma gaussTruncRadius_bounds_ev (N : ℕ → ℕ) {d : ℕ} {c2 : ℝ}
    (_hc2 : 0 < c2) (hN_ub : ∀ᶠ L : ℕ in atTop, (N L : ℝ) ≤ c2 * (L : ℝ) ^ d) :
    ∀ᶠ L : ℕ in atTop,
      (gaussTruncRadius N L) ^ 2 ≤ 9 + 10 * ((d + 1 : ℕ) : ℝ) * Real.log (L : ℝ) ∧
      gaussTruncRadius N L ≤ 3 + Real.sqrt (10 * ((d + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (L : ℝ)) := by
  let Lbig : ℕ := max 3 (Nat.ceil (2 * c2) + 1)
  filter_upwards [hN_ub, eventually_ge_atTop Lbig] with L hNub hL
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have h2c2 : 2 * c2 ≤ (L : ℝ) := by
    have h1 : (Nat.ceil (2 * c2) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hL))
    exact (Nat.le_ceil _).trans h1
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by linarith)
  have h2N_le : 2 * (N L : ℝ) ≤ (L : ℝ) ^ (d + 1) := by
    calc 2 * (N L : ℝ) ≤ 2 * (c2 * (L : ℝ) ^ d) := by linarith
      _ = (2 * c2) * (L : ℝ) ^ d := by ring
      _ ≤ (L : ℝ) * (L : ℝ) ^ d := mul_le_mul_of_nonneg_right h2c2 (pow_nonneg hLpos.le d)
      _ = (L : ℝ) ^ (d + 1) := (pow_succ' (L : ℝ) d).symm
  have h10log : 10 * Real.log (2 * (N L : ℝ)) ≤ 10 * ((d + 1 : ℕ) : ℝ) * Real.log (L : ℝ) := by
    by_cases hN0 : N L = 0
    · rw [hN0, Nat.cast_zero, mul_zero, Real.log_zero, mul_zero]
      positivity
    · have h2N_pos : (0 : ℝ) < 2 * (N L : ℝ) := by
        have : (0 : ℝ) < (N L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        linarith
      have hlog_le : Real.log (2 * (N L : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) * Real.log (L : ℝ) := by
        calc Real.log (2 * (N L : ℝ)) ≤ Real.log ((L : ℝ) ^ (d + 1)) := Real.log_le_log h2N_pos h2N_le
          _ = ((d + 1 : ℕ) : ℝ) * Real.log (L : ℝ) := Real.log_pow (L : ℝ) (d + 1)
      linarith
  have hsq_bd : (gaussTruncRadius N L) ^ 2 ≤ 9 + 10 * ((d + 1 : ℕ) : ℝ) * Real.log (L : ℝ) := by
    unfold gaussTruncRadius
    by_cases hmax : (3 : ℝ) ≤ Real.sqrt (10 * Real.log (2 * (N L : ℝ)))
    · rw [max_eq_right hmax]
      have hnn : 0 ≤ 10 * Real.log (2 * (N L : ℝ)) := by
        by_contra hlt; push Not at hlt
        rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hmax; linarith
      rw [Real.sq_sqrt hnn]; linarith
    · push Not at hmax
      rw [max_eq_left hmax.le]
      have : (0 : ℝ) ≤ 10 * ((d + 1 : ℕ) : ℝ) * Real.log (L : ℝ) := by positivity
      linarith
  have hlin_bd : gaussTruncRadius N L ≤
      3 + Real.sqrt (10 * ((d + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (L : ℝ)) := by
    unfold gaussTruncRadius
    have hnn : 0 ≤ Real.sqrt (10 * ((d + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (L : ℝ)) := by positivity
    refine max_le (by linarith) ?_
    calc Real.sqrt (10 * Real.log (2 * (N L : ℝ)))
        ≤ Real.sqrt (10 * ((d + 1 : ℕ) : ℝ) * Real.log (L : ℝ)) := Real.sqrt_le_sqrt h10log
      _ = Real.sqrt (10 * ((d + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (L : ℝ)) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ 3 + Real.sqrt (10 * ((d + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (L : ℝ)) := by linarith
  exact ⟨hsq_bd, hlin_bd⟩

private lemma tendsto_eps_mul_gaussTruncRadius_zero (N : ℕ → ℕ) {d : ℕ} {c2 : ℝ}
    (hc2 : 0 < c2) (hN_ub : ∀ᶠ L : ℕ in atTop, (N L : ℝ) ≤ c2 * (L : ℝ) ^ d)
    (ε : ℕ → ℝ) (hε_pos : ∀ L, 0 < ε L)
    (hε_bulk : Tendsto (fun L : ℕ => ε L * Real.sqrt (Real.log (L : ℝ))) atTop (nhds 0)) :
    Tendsto ε atTop (nhds 0) ∧ Tendsto (fun L : ℕ => ε L * gaussTruncRadius N L) atTop (nhds 0) := by
  have hε_zero : Tendsto ε atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun L => (hε_pos L).le) ?_ hε_bulk
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with L hL
    have heL : Real.exp 1 ≤ (L : ℝ) := by
      have h1 : (Nat.ceil (Real.exp 1) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ L)
      exact (Nat.le_ceil _).trans h1
    have hlog1 : (1 : ℝ) ≤ Real.log (L : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (L : ℝ) := Real.log_le_log (Real.exp_pos 1) heL
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.log (L : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
    nlinarith [hε_pos L]
  have hprod : Tendsto (fun L : ℕ => ε L * gaussTruncRadius N L) atTop (nhds 0) := by
    have hdom : Tendsto (fun L : ℕ =>
        3 * ε L + Real.sqrt (10 * ((d + 1 : ℕ) : ℝ)) * (ε L * Real.sqrt (Real.log (L : ℝ))))
        atTop (nhds 0) := by
      simpa using (hε_zero.const_mul 3).add (hε_bulk.const_mul (Real.sqrt (10 * ((d + 1 : ℕ) : ℝ))))
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards with L
      have := gaussTruncRadius_ge_one N L
      exact mul_nonneg (hε_pos L).le (by linarith)
    · filter_upwards [gaussTruncRadius_bounds_ev N hc2 hN_ub] with L ⟨_, hlin⟩
      have hmul := mul_le_mul_of_nonneg_left hlin (hε_pos L).le
      linarith
  exact ⟨hε_zero, hprod⟩

private lemma endPairs1D_properties (a0 b0 : ℝ) (cl cr : Bool) (b L M_end : ℕ) :
    (∀ p ∈ endPairs1D a0 b0 cl cr b L M_end,
      p.1.1 ∈ intervalCells a0 b0 cl cr L ∧
      p.2.1 ∈ intervalCells a0 b0 cl cr L ∧
      maxDistInt p.1.1 p.2.1 ≤ M_end) ∧
    ((((endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.1.1) ∪
      (endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.2.1)).card : ℝ) ≤ 2 * (M_end : ℝ)) ∧
    (((endPairs1D a0 b0 cl cr b L M_end).card : ℝ) ≤ 2 * ((M_end * b : ℕ) : ℝ) ^ 2) := by
  let Λ := intervalCells a0 b0 cl cr L
  let lo : ℤ := if cl then Int.ceil ((L : ℝ) * a0) else Int.floor ((L : ℝ) * a0) + 1
  let hi : ℤ := if cr then Int.floor ((L : ℝ) * b0) else Int.ceil ((L : ℝ) * b0) - 1
  let leftEnd := Λ.filter (fun x => x 0 < lo + (M_end : ℤ))
  let rightEnd := Λ.filter (fun x => hi - (M_end : ℤ) < x 0)
  have hlo_le : ∀ x ∈ Λ, lo ≤ x 0 := by
    intro x hx
    have hfilt := (Finset.mem_filter.mp hx).2.1
    cases cl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hfilt
      simp only [lo, Bool.false_eq_true, ↓reduceIte]
      have hlt : Int.floor ((L : ℝ) * a0) < x 0 := (Int.floor_lt).mpr hfilt
      omega
    · simp only [↓reduceIte] at hfilt
      simp only [lo, ↓reduceIte]
      exact Int.ceil_le.mpr hfilt
  have hhi_ge : ∀ x ∈ Λ, x 0 ≤ hi := by
    intro x hx
    have hfilt := (Finset.mem_filter.mp hx).2.2
    cases cr
    · simp only [Bool.false_eq_true, ↓reduceIte] at hfilt
      simp only [hi, Bool.false_eq_true, ↓reduceIte]
      have hlt : x 0 < Int.ceil ((L : ℝ) * b0) := Int.lt_ceil.mpr hfilt
      omega
    · simp only [↓reduceIte] at hfilt
      simp only [hi, ↓reduceIte]
      exact Int.le_floor.mpr hfilt
  have hleft_card : leftEnd.card ≤ M_end := by
    have hinj : Function.Injective (fun x : Fin 1 → ℤ => x 0) := fun x y h => by
      ext i; fin_cases i; exact h
    have hsub : leftEnd.image (fun x => x 0) ⊆ Finset.Ico lo (lo + (M_end : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      exact Finset.mem_Ico.mpr ⟨hlo_le x hx.1, hx.2⟩
    calc leftEnd.card = (leftEnd.image (fun x => x 0)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.Ico lo (lo + (M_end : ℤ))).card := Finset.card_le_card hsub
      _ = M_end := by simp [Int.card_Ico]
  have hright_card : rightEnd.card ≤ M_end := by
    have hinj : Function.Injective (fun x : Fin 1 → ℤ => x 0) := fun x y h => by
      ext i; fin_cases i; exact h
    have hsub : rightEnd.image (fun x => x 0) ⊆ Finset.Ioc (hi - (M_end : ℤ)) hi := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      exact Finset.mem_Ioc.mpr ⟨hx.2, hhi_ge x hx.1⟩
    calc rightEnd.card = (rightEnd.image (fun x => x 0)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.Ioc (hi - (M_end : ℤ)) hi).card := Finset.card_le_card hsub
      _ = M_end := by simp [Int.card_Ioc]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    unfold endPairs1D at hp
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Finset.mem_filter] at h1 h2
      refine ⟨h1.1, h2.1, ?_⟩
      unfold maxDistInt
      refine Finset.sup_le fun j _ => ?_
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have ha1 := hlo_le _ h1.1
      have ha2 := hlo_le _ h2.1
      have hb1 := h1.2
      have hb2 := h2.2
      omega
    · rw [Finset.mem_filter] at h1 h2
      refine ⟨h1.1, h2.1, ?_⟩
      unfold maxDistInt
      refine Finset.sup_le fun j _ => ?_
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have ha1 := hhi_ge _ h1.1
      have ha2 := hhi_ge _ h2.1
      have hb1 := h1.2
      have hb2 := h2.2
      omega
  · have hsub : (endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.1.1) ∪
        (endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.2.1) ⊆ leftEnd ∪ rightEnd := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image] at hx ⊢
      rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · unfold endPairs1D at hp
        simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true] at hp
        rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      · unfold endPairs1D at hp
        simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true] at hp
        rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl h2
        · exact Or.inr h2
    have hcard : ((endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.1.1) ∪
        (endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.2.1)).card ≤ 2 * M_end :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    exact_mod_cast hcard
  · unfold endPairs1D
    have hcard : (((leftEnd ×ˢ (Finset.univ : Finset (Fin b))) ×ˢ (leftEnd ×ˢ (Finset.univ : Finset (Fin b)))) ∪
        ((rightEnd ×ˢ (Finset.univ : Finset (Fin b))) ×ˢ (rightEnd ×ˢ (Finset.univ : Finset (Fin b))))).card ≤
        2 * (M_end * b) ^ 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have h1 : leftEnd.card * b ≤ M_end * b := Nat.mul_le_mul_right b hleft_card
      have h2 : rightEnd.card * b ≤ M_end * b := Nat.mul_le_mul_right b hright_card
      have hsq1 : (leftEnd.card * b) * (leftEnd.card * b) ≤ (M_end * b) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul h1 h1
      have hsq2 : (rightEnd.card * b) * (rightEnd.card * b) ≤ (M_end * b) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul h2 h2
      omega
    exact_mod_cast hcard

private lemma det_single_entry_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M0 : Matrix ι ι ℂ) (r0 c0 : ι) (bval : ℂ) :
    ∃ (A0 B1 : ℂ), ∀ t : ℂ,
      (Matrix.of fun r c => M0 r c + if r = r0 ∧ c = c0 then bval * t else 0).det = A0 + B1 * t := by
  have hterm : ∀ σ : Equiv.Perm ι,
      ∃ (a b : ℂ), ∀ t : ℂ,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0) = a + b * t := by
    intro σ
    by_cases hσ : σ c0 = r0
    · refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ) * (M0 r0 c0 * ∏ i ∈ Finset.univ.erase c0, M0 (σ i) i),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (bval * ∏ i ∈ Finset.univ.erase c0, M0 (σ i) i), fun t => ?_⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
      have hrest :
          ∏ i ∈ Finset.univ.erase c0, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0) =
          ∏ i ∈ Finset.univ.erase c0, M0 (σ i) i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ c0 := Finset.ne_of_mem_erase hi
        simp [hne]
      rw [hrest, hσ]; simp only [and_self, ↓reduceIte]; ring
    · refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, M0 (σ i) i, 0, fun t => ?_⟩
      have hall :
          ∏ i : ι, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0) =
          ∏ i : ι, M0 (σ i) i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = c0
        · subst hi; simp [hσ]
        · simp [hi]
      rw [hall]; ring
  choose a b hab using hterm
  refine ⟨∑ σ : Equiv.Perm ι, a σ, ∑ σ : Equiv.Perm ι, b σ, fun t => ?_⟩
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hsum :
      (∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : ι, (M0 (σ i) i + if σ i = r0 ∧ i = c0 then bval * t else 0)) =
      ∑ σ : Equiv.Perm ι, (a σ + b σ * t) :=
    Finset.sum_congr rfl fun σ _ => hab σ t
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma multiaffine_diag_poly :
    ∀ {m : ℕ} (f : (Fin m → ℂ) → ℂ),
      IsMultiaffine f →
      ∃ p : Polynomial ℂ,
        p.natDegree ≤ m ∧
        (∀ t : ℂ, p.eval t = f (fun _ => t)) ∧
        p.coeff m =
          ∑ s : Finset (Fin m),
            ((-1 : ℂ) ^ (m - s.card)) * f (fun i => if i ∈ s then (1 : ℂ) else 0)
  | 0, f, _ => by
      refine ⟨Polynomial.C (f Fin.elim0), by simp, ?_, ?_⟩
      · intro t; simp only [Polynomial.eval_C]; congr 1; ext i; exact i.elim0
      · simp only [Polynomial.coeff_C_zero, Nat.zero_sub]
        rw [Fintype.sum_unique]
        have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
        rw [hdef]; simp only [pow_zero, one_mul]; congr 1; ext i; exact i.elim0
  | m + 1, f, hf => by
      obtain ⟨hf0, hf1, hlin⟩ := isMultiaffine_cons hf
      obtain ⟨p0, hdeg0, heval0, _⟩ := multiaffine_diag_poly _ hf0
      obtain ⟨p1, hdeg1, heval1, hcoeff1⟩ := multiaffine_diag_poly _ hf1
      refine ⟨p0 + Polynomial.X * p1, ?_, ?_, ?_⟩
      · calc (p0 + Polynomial.X * p1).natDegree ≤ max p0.natDegree (Polynomial.X * p1).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ m + 1 := max_le (by omega)
              ((Polynomial.natDegree_mul_le).trans (by simp; omega))
      · intro t
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, heval0 t, heval1 t]
        have hcons : (fun _ : Fin (m + 1) => t) = Fin.cons (α := fun _ => ℂ) t (fun _ => t) := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons, hlin t (fun _ => t)]; ring
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p0.natDegree < m + 1), zero_add,
          hcoeff1, sum_alt_fin_succ f]

/-- **General matching coefficient extraction for arbitrary cells and matched orbital subsets**
(used for 1D `intervalCells` + `exists_balanced_1d_minor_and_matching`). -/
private lemma matching_coeff_extraction_general {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (cells : Finset (Fin d → ℤ))
    (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (HR HC : Finset (Orbital cells b)) (hcard : HR.card = HC.card)
    (eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC})
    (hMatch_active : ∀ u : {u // u ∈ HR},
      ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs)
    (ε : ℝ) :
    let matchedEdges : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
      Finset.univ.image fun u : {u // u ∈ HR} =>
        ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
    let unmatchedEdges := activePairs \ matchedEdges
    let eM : Fin matchedEdges.card ≃ {e // e ∈ matchedEdges} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let eU : Fin unmatchedEdges.card ≃ {e // e ∈ unmatchedEdges} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let evalMat : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) →
        Matrix (Orbital cells b) (Orbital cells b) ℂ :=
      fun z =>
        perturbedMatrix H cells activePairs ε (fun edge =>
          if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
          else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
          else 0)
    let Ppoly : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → ℂ :=
      fun z => (evalMat z - E • (1 : Matrix _ _ ℂ)).det
    let Qpoly : (Fin unmatchedEdges.card → ℂ) → ℂ := fun u =>
      ∑ s : Finset (Fin matchedEdges.card),
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
          Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
    let retR : Finset (Orbital cells b) := Finset.univ \ HR
    let retC : Finset (Orbital cells b) := Finset.univ \ HC
    let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
    let eC : Fin retR.card ≃ {x // x ∈ retC} :=
      (Fintype.equivFinOfCardEq (by
        have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
        simp [h1])).symm
    let D0 := ((cleanMatrix H cells - E • (1 : Matrix _ _ ℂ)).submatrix
      (fun i => (eR i).1) (fun j => (eC j).1)).det
    matchedEdges.card = HR.card ∧
    (∀ (j : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card) (z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
      ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t) ∧
    IsMultiaffine Qpoly ∧
    ‖Qpoly 0‖ = |ε| ^ matchedEdges.card * ‖D0‖ := by
  intro matchedEdges unmatchedEdges eM eU evalMat Ppoly Qpoly retR retC eR_ret eC_ret D0
  let edgeOf : {u // u ∈ HR} → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) :=
    fun u => ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
  have hedgeOf_inj : Function.Injective edgeOf := by
    intro u1 u2 h
    rcases Prod.mk.inj (Prod.mk.inj h).1 with ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  have hcard_matched : matchedEdges.card = HR.card := by
    change (Finset.univ.image edgeOf).card = HR.card
    rw [Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_univ, Fintype.card_coe]
  have hPpoly_ma :
      ∀ (j : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card)
        (z : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ, Ppoly (Function.update z j t) = A0 + B1 * t := by
    intro j z
    let targetEdge : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) :=
      match j with
      | Sum.inl i => (eM i).1
      | Sum.inr i => (eU i).1
    let orbPair : Orbital cells b × Orbital cells b → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) :=
      fun p => ((p.1.1.1, p.1.2), (p.2.1.1, p.2.2))
    have horbPair_inj : Function.Injective orbPair := by
      intro p1 p2 h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
      rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
      exact Prod.ext (Prod.ext (Subtype.ext h1a) h1b) (Prod.ext (Subtype.ext h2a) h2b)
    let M0 : Matrix (Orbital cells b) (Orbital cells b) ℂ :=
      evalMat (Function.update z j 0) - E • (1 : Matrix (Orbital cells b) (Orbital cells b) ℂ)
    have hcoeff : ∀ (r c : Orbital cells b) (t : ℂ),
        (evalMat (Function.update z j t) - E • (1 : Matrix (Orbital cells b) (Orbital cells b) ℂ)) r c =
          M0 r c + if orbPair (r, c) = targetEdge then (ε : ℂ) * t else 0 := by
      intro r c t
      set e := orbPair (r, c)
      have he_eq : ∀ (w' : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ),
          (evalMat w' - E • (1 : Matrix (Orbital cells b) (Orbital cells b) ℂ)) r c =
            (H (r.1.1 - c.1.1) r.2 c.2 - (E • (1 : Matrix (Orbital cells b) (Orbital cells b) ℂ)) r c) +
              if e ∈ activePairs then
                (ε : ℂ) * (if hm : e ∈ matchedEdges then w' (Sum.inl (eM.symm ⟨e, hm⟩))
                           else if hu : e ∈ unmatchedEdges then w' (Sum.inr (eU.symm ⟨e, hu⟩))
                           else 0)
              else 0 := by
        intro w'
        change (H (r.1.1 - c.1.1) r.2 c.2 +
          if e ∈ activePairs then
            (ε : ℂ) * (if hm : e ∈ matchedEdges then w' (Sum.inl (eM.symm ⟨e, hm⟩))
                       else if hu : e ∈ unmatchedEdges then w' (Sum.inr (eU.symm ⟨e, hu⟩))
                       else 0)
          else 0) - (E • (1 : Matrix _ _ ℂ)) r c = _
        ring
      dsimp only [M0]
      rw [he_eq (Function.update z j t), he_eq (Function.update z j 0)]
      cases j with
      | inl i =>
        have htarget_mem : targetEdge ∈ matchedEdges := (eM i).2
        have htarget_act : targetEdge ∈ activePairs := by
          rcases Finset.mem_image.mp htarget_mem with ⟨u, _, hu⟩
          rw [← hu]; exact hMatch_active u
        by_cases hhit : e = targetEdge
        · rw [hhit]
          have heM_symm : eM.symm ⟨targetEdge, htarget_mem⟩ = i := by
            apply eM.injective; simp [targetEdge]
          simp [htarget_act, htarget_mem, heM_symm]
        · have hnot : ∀ hm : e ∈ matchedEdges,
              Sum.inl (eM.symm ⟨e, hm⟩) ≠ (Sum.inl i : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card) := by
            intro hm heq
            have h1 : eM.symm ⟨e, hm⟩ = i := Sum.inl.inj heq
            have h2 : (⟨e, hm⟩ : {x // x ∈ matchedEdges}) = eM i := by
              rw [← h1, Equiv.apply_symm_apply]
            exact hhit (congrArg Subtype.val h2)
          simp only [hhit, ↓reduceIte, add_zero]
          split_ifs with hact hm hu
          · simp [Function.update_of_ne (hnot hm)]
          · simp [Function.update_of_ne]
          · rfl
          · rfl
      | inr i =>
        have htarget_unm : targetEdge ∈ unmatchedEdges := (eU i).2
        have htarget_act : targetEdge ∈ activePairs := (Finset.mem_sdiff.mp htarget_unm).1
        have htarget_nmat : targetEdge ∉ matchedEdges := (Finset.mem_sdiff.mp htarget_unm).2
        by_cases hhit : e = targetEdge
        · rw [hhit]
          have heU_symm : eU.symm ⟨targetEdge, htarget_unm⟩ = i := by
            apply eU.injective; simp [targetEdge]
          simp [htarget_act, htarget_nmat, htarget_unm, heU_symm]
        · have hnot : ∀ hu : e ∈ unmatchedEdges,
              Sum.inr (eU.symm ⟨e, hu⟩) ≠ (Sum.inr i : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card) := by
            intro hu heq
            have h1 : eU.symm ⟨e, hu⟩ = i := Sum.inr.inj heq
            have h2 : (⟨e, hu⟩ : {x // x ∈ unmatchedEdges}) = eU i := by
              rw [← h1, Equiv.apply_symm_apply]
            exact hhit (congrArg Subtype.val h2)
          simp only [hhit, ↓reduceIte, add_zero]
          split_ifs with hact hm hu
          · simp [Function.update_of_ne]
          · simp [Function.update_of_ne (hnot hu)]
          · rfl
          · rfl
    by_cases hex : ∃ p : Orbital cells b × Orbital cells b, orbPair p = targetEdge
    · rcases hex with ⟨⟨r0, c0⟩, hp0⟩
      obtain ⟨A0, B1, hAB⟩ := det_single_entry_affine M0 r0 c0 (ε : ℂ)
      refine ⟨A0, B1, fun t => ?_⟩
      have hmat : evalMat (Function.update z j t) - E • (1 : Matrix _ _ ℂ) =
          Matrix.of fun r c => M0 r c + if r = r0 ∧ c = c0 then (ε : ℂ) * t else 0 := by
        ext r c
        rw [hcoeff r c t, Matrix.of_apply]
        have hiff : orbPair (r, c) = targetEdge ↔ r = r0 ∧ c = c0 := by
          rw [← hp0, horbPair_inj.eq_iff, Prod.mk.injEq]
        simp [hiff]
      simp only [Ppoly, hmat]
      exact hAB t
    · refine ⟨M0.det, 0, fun t => ?_⟩
      have hmat : evalMat (Function.update z j t) - E • (1 : Matrix _ _ ℂ) = M0 := by
        ext r c; rw [hcoeff r c t]
        have hne : orbPair (r, c) ≠ targetEdge := fun h => hex ⟨(r, c), h⟩
        simp [hne]
      simp [Ppoly, hmat]
  have hQpoly_ma : IsMultiaffine Qpoly := by
    intro j u
    have hterm : ∀ s : Finset (Fin matchedEdges.card),
        ∃ (A0 B1 : ℂ), ∀ t : ℂ,
          ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
            Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t)) =
          A0 + B1 * t := by
      intro s
      obtain ⟨A0, B1, hAB⟩ := hPpoly_ma (Sum.inr j) (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
      refine ⟨((-1 : ℂ) ^ (matchedEdges.card - s.card)) * A0,
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) * B1, fun t => ?_⟩
      have hupd : Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t) =
          Function.update (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u) (Sum.inr j) t := by
        ext x; cases x with
        | inl _ => simp
        | inr k => by_cases hk : k = j <;> simp [hk]
      rw [hupd, hAB t]; ring
    choose A B hAB using hterm
    refine ⟨∑ s, A s, ∑ s, B s, fun t => ?_⟩
    simp only [Qpoly]
    have : (∑ s : Finset (Fin matchedEdges.card),
        ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
          Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) (Function.update u j t))) =
        ∑ s, (A s + B s * t) := Finset.sum_congr rfl fun s _ => hAB s t
    rw [this, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hQ0 : ‖Qpoly 0‖ = |ε| ^ matchedEdges.card * ‖D0‖ := by
    let m := matchedEdges.card
    let k := retR.card
    let eRetR : {x // x ∈ retR} ≃ {u : Orbital cells b // u ∉ HR} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        invFun := fun u => ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eRetC : {x // x ∈ retC} ≃ {v : Orbital cells b // v ∉ HC} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        invFun := fun v => ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let eHR_m : Fin m ≃ {u // u ∈ HR} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_matched.symm)).symm
    let eHC_m : Fin m ≃ {v // v ∈ HC} := eHR_m.trans eMatch
    let N := Fintype.card (Orbital cells b)
    let eOrb : Fin N ≃ Orbital cells b := (Fintype.equivFin (Orbital cells b)).symm
    let eR : Fin k ⊕ Fin m ≃ Fin N :=
      ((eR_ret.trans eRetR).sumCongr eHR_m).trans
        (((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ HR))).trans eOrb.symm)
    let eC : Fin k ⊕ Fin m ≃ Fin N :=
      ((eC_ret.trans eRetC).sumCongr eHC_m).trans
        (((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ HC))).trans eOrb.symm)
    let A : Matrix (Fin N) (Fin N) ℂ :=
      (cleanMatrix H cells - E • (1 : Matrix _ _ ℂ)).submatrix eOrb eOrb
    let f : (Fin m → ℂ) → ℂ := fun x => Ppoly (Sum.elim x 0)
    have hf_ma : IsMultiaffine f := by
      intro j x
      obtain ⟨A0, B1, hAB⟩ := hPpoly_ma (Sum.inl j) (Sum.elim x (0 : Fin unmatchedEdges.card → ℂ))
      refine ⟨A0, B1, fun t => ?_⟩
      have hupd : Sum.elim (Function.update x j t) (0 : Fin unmatchedEdges.card → ℂ) =
          Function.update (Sum.elim x (0 : Fin unmatchedEdges.card → ℂ)) (Sum.inl j) t := by
        ext i; cases i with
        | inl r => by_cases hr : r = j <;> simp [hr]
        | inr _ => simp
      simp only [f, hupd]; exact hAB t
    obtain ⟨p, _, hp_eval, hp_coeff⟩ := multiaffine_diag_poly f hf_ma
    let q : Polynomial ℂ := (matchedPerturbPolyMatrix A (ε : ℂ) eR eC).det
    have hq_eval : ∀ t : ℂ, q.eval t = f (fun _ => t) := by
      intro t
      have h1 : q.eval t = ((matchedPerturbPolyMatrix A (ε : ℂ) eR eC).map (Polynomial.evalRingHom t)).det := by
        simp only [q, ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
      rw [h1]
      have hmat_eq :
          (matchedPerturbPolyMatrix A (ε : ℂ) eR eC).map (Polynomial.evalRingHom t) =
            (evalMat (Sum.elim (fun _ => t) 0) - E • (1 : Matrix _ _ ℂ)).submatrix eOrb eOrb := by
        ext i j
        simp only [Matrix.map_apply, matchedPerturbPolyMatrix, Matrix.of_apply,
          Polynomial.coe_evalRingHom, Matrix.submatrix_apply, Matrix.sub_apply,
          evalMat, perturbedMatrix, cleanMatrix, A]
        set edge := (((eOrb i).1.1, (eOrb i).2), ((eOrb j).1.1, (eOrb j).2))
        have hadd_eq :
            (Polynomial.eval t
              (match eR.symm i, eC.symm j with
               | Sum.inr a, Sum.inr b => if a = b then Polynomial.C (ε : ℂ) * Polynomial.X else 0
               | _, _ => 0)) =
            (if edge ∈ activePairs then
               (ε : ℂ) *
                 (if hm : edge ∈ matchedEdges then
                    (Sum.elim (fun _ : Fin m => t) (0 : Fin unmatchedEdges.card → ℂ))
                      (Sum.inl (eM.symm ⟨edge, hm⟩))
                  else if hu : edge ∈ unmatchedEdges then
                    (Sum.elim (fun _ : Fin m => t) (0 : Fin unmatchedEdges.card → ℂ))
                      (Sum.inr (eU.symm ⟨edge, hu⟩))
                  else 0)
             else 0) := by
          have hiff :
              (∃ a : Fin m, eR.symm i = Sum.inr a ∧ eC.symm j = Sum.inr a) ↔ edge ∈ matchedEdges := by
            constructor
            · rintro ⟨a, haR, haC⟩
              have hi : eOrb i = (eHR_m a).1 := by
                have h := congrArg eR haR; rw [Equiv.apply_symm_apply] at h; rw [h]; simp [eR]
              have hj : eOrb j = (eMatch (eHR_m a)).1 := by
                have h := congrArg eC haC; rw [Equiv.apply_symm_apply] at h; rw [h]; simp [eC, eHC_m]
              change edge ∈ Finset.univ.image edgeOf
              refine Finset.mem_image.mpr ⟨eHR_m a, Finset.mem_univ _, ?_⟩
              simp [edge, edgeOf, hi, hj]
            · intro hmem
              rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
              refine ⟨eHR_m.symm u, ?_, ?_⟩
              · rw [Equiv.symm_apply_eq]
                have hi : eOrb i = u.1 := by
                  rcases Prod.mk.inj (Prod.mk.inj hu).1 with ⟨h1, h2⟩
                  exact Prod.ext (Subtype.ext h1.symm) h2.symm
                apply eOrb.injective; simp [eR, hi]
              · rw [Equiv.symm_apply_eq]
                have hj : eOrb j = (eMatch u).1 := by
                  rcases Prod.mk.inj (Prod.mk.inj hu).2 with ⟨h1, h2⟩
                  exact Prod.ext (Subtype.ext h1.symm) h2.symm
                apply eOrb.injective; simp [eC, eHC_m, hj]
          by_cases hm : edge ∈ matchedEdges
          · have hact : edge ∈ activePairs := by
              rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
              rw [← hu]; exact hMatch_active u
            obtain ⟨a, haR, haC⟩ := hiff.mpr hm
            simp [haR, haC, hact, hm]
          · have hnot : ¬ ∃ a : Fin m, eR.symm i = Sum.inr a ∧ eC.symm j = Sum.inr a :=
              mt hiff.mp hm
            have hlhs :
                Polynomial.eval t
                  (match eR.symm i, eC.symm j with
                   | Sum.inr a, Sum.inr b => if a = b then Polynomial.C (ε : ℂ) * Polynomial.X else 0
                   | _, _ => 0) = 0 := by
              cases hR : eR.symm i with
              | inl _ => simp
              | inr a =>
                cases hC : eC.symm j with
                | inl _ => simp
                | inr b =>
                  have hne : a ≠ b := fun h => hnot ⟨a, hR, h ▸ hC⟩
                  simp [hne]
            rw [hlhs]; simp [hm]
        rw [Polynomial.eval_add, Polynomial.eval_C]
        have hstep : ∀ a b c d : ℂ, c = d → a - b + c = (a + d) - b := fun a b c d h => by rw [h]; ring
        refine hstep _ _ _ _ ?_
        convert hadd_eq
        cases eR.symm i <;> cases eC.symm j <;> simp
      rw [hmat_eq]
      exact Matrix.det_submatrix_equiv_self eOrb _
    have hqp : q = p := Polynomial.funext fun t => by rw [hq_eval t, hp_eval t]
    have hQ_eq : Qpoly 0 = q.coeff m := by rw [hqp, hp_coeff]
    rw [hQ_eq]
    have hextr := AmoebaRonkin.multiaffine_matched_coefficient_extraction.{0}.2 A (ε : ℂ) eR eC
    rw [hextr, Complex.norm_real]
    congr 1
    refine congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => ‖M.det‖) ?_
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, A, eR, eC, eRetR, eRetC,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl,
      Equiv.sumCompl_apply_inr, Equiv.apply_symm_apply]
    rfl
  exact ⟨hcard_matched, hPpoly_ma, hQpoly_ma, hQ0⟩

/-! ## Section 8: Complete Proofs of Corollary 9.3(a) (`d ≥ 2`) and Corollary 9.3(b) (`d = 1`) -/

set_option maxHeartbeats 600000 in
/-- Fixed-energy a.s. log-determinant convergence for `d ≥ 2` Gaussian disorder when `0 ∈ conv(supp P_E)`. -/
private lemma fixed_energy_gaussian_higher_dim
    (d b r0 : ℕ) (m M D : ℝ)
    (hd : 2 ≤ d) (hb : 1 ≤ b) (_hr0 : 1 ≤ r0)
    (hm : 0 < m) (hM : m ≤ M) (hD : 0 ≤ D)
    (K : ℕ) (hK : collarRangeThreshold d b r0 m M D ≤ K)
    (H : Symbol d b) (hH : symbolRange H ≤ r0)
    (P : RadialProfile d) (hPm : P.m = m) (hPM : P.M = M) (hPD : P.D = D)
    (w : ℕ → ℝ) (hw : w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth))
    (isBulk : Bool) (ε : ℕ → ℝ)
    (hε_pos : ∀ L : ℕ, 0 < ε L)
    (hAmp : Tendsto (fun L : ℕ => (w L / (L : ℝ)) * |Real.log (ε L)|) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ)
    (hdis : IsGaussianDisorderEnsemble Pmeas
      (fun L => if isBulk then activeOrbitalPairs (latticeCells P L) b K
        else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K) ξ)
    (hpert_small :
      let activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
        fun L => if isBulk then activeOrbitalPairs (latticeCells P L) b K
          else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K
      let T : ℕ → ℝ := gaussTruncRadius (fun L => (latticeCells P L).card)
      if isBulk then Tendsto (fun L => ε L * T L) atTop (nhds 0)
      else (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((latticeCells P L).card : ℝ)) * (1 + Real.log (1 + T L))) atTop (nhds 0))
    (E : ℂ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ, charPolySymbol H E u θ =
      ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    let activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
      fun L => if isBulk then activeOrbitalPairs (latticeCells P L) b K
        else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K
    let X : (L : ℕ) → Ω →
        Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
      fun L sample => perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) (fun e => ξ L e sample)
    ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
      Tendsto (fun L : ℕ =>
        ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
  intro activePairs X
  set N : ℕ → ℕ := fun L => (latticeCells P L).card
  set T : ℕ → ℝ := gaussTruncRadius N
  set φ : ℝ := amoebaPotentialReal H E
  obtain ⟨⟨c1, _, hc1_pos, _, hc1_ev⟩, _, ⟨C_S, hCS_pos, hCS_ev⟩, ⟨C_strip, hCstrip_pos, hCstrip_ev⟩⟩ :=
    latticeCells_volume_and_collar_bounds hd (symbolRange H) (by unfold symbolRange; omega) P w hw
  have hw_ratio : Tendsto (fun L : ℕ => w L / (L : ℝ)) atTop (nhds 0) :=
    collarWidth_div_tendsto_zero hd w hw
  have hN_ge_one : ∀ᶠ L : ℕ in atTop, 1 ≤ N L := by
    filter_upwards [hc1_ev, eventually_gt_atTop (Nat.ceil (c1⁻¹) + 1)] with L hL hLbig
    have hL1 : (1 : ℝ) ≤ c1 * (L : ℝ) ^ d := by
      have hLge : c1⁻¹ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (by omega : Nat.ceil (c1⁻¹) < L))
      have h1 : 1 < c1 * (L : ℝ) := by
        have := mul_lt_mul_of_pos_left hLge hc1_pos
        rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
      have hpow : (L : ℝ) ≤ (L : ℝ) ^ d := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
      nlinarith
    exact_mod_cast (hL1.trans hL.1)
  let C_deg : ℝ := (b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ d + 1
  have hCdeg_pos : 0 < C_deg := by positivity
  have hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ latticeCells P L ∧ p.2.1 ∈ latticeCells P L ∧ maxDistInt p.1.1 p.2.1 ≤ K := by
    intro L p hp
    cases isBulk
    · simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
        Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(Finset.mem_filter.mp hp.1.1.1).1, (Finset.mem_filter.mp hp.1.2.1).1, hp.2⟩
    · simp only [activePairs, ↓reduceIte, activeOrbitalPairs, Finset.mem_filter,
        Finset.mem_product] at hp
      exact ⟨hp.1.1.1, hp.1.2.1, hp.2⟩
  have hactive_card_le : ∀ L, ((activePairs L).card : ℝ) ≤ C_deg * (N L : ℝ) := by
    intro L
    have hsub : activePairs L ⊆ activeOrbitalPairs (latticeCells P L) b K := by
      cases isBulk
      · intro p hp
        simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
          Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨(Finset.mem_filter.mp hp.1.1.1).1, hp.1.1.2⟩,
          ⟨(Finset.mem_filter.mp hp.1.2.1).1, hp.1.2.2⟩⟩, hp.2⟩
      · exact Finset.Subset.rfl
    have h1 : ((activePairs L).card : ℝ) ≤ ((activeOrbitalPairs (latticeCells P L) b K).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h2 := card_activeOrbitalPairs_le (b := b) (latticeCells P L) K
    have hNnn : (0 : ℝ) ≤ (N L : ℝ) := Nat.cast_nonneg _
    dsimp only [C_deg] at *; nlinarith
  obtain ⟨errUp, herrUp_tend, herrUp_ev⟩ :=
    uniform_upper_bound_at_phi_general (by omega) hb H E K S c hS hc_ne hexp hzero
      (latticeCells P) hN_ge_one (latticeCells_folner hd P) activePairs hactive_range
      isBulk ε T hε_pos (gaussTruncRadius_ge_one N) hpert_small
  have hminor_match :
      ∃ err5 : ℕ → ℝ, Tendsto err5 atTop (nhds 0) ∧
        ∀ᶠ L : ℕ in atTop,
          ∃ (I : AllowedCoreMinor P (symbolRange H) w L b),
            0 < minorDetNorm H E I 0 ∧
            ((coreCells P w L).card : ℝ) * φ - err5 L * ((latticeCells P L).card : ℝ) ≤
              Real.log (minorDetNorm H E I 0) ∧
            let UR : Finset (Orbital (latticeCells P L) b) :=
              Finset.univ.filter fun u =>
                u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
            let UC : Finset (Orbital (latticeCells P L) b) :=
              Finset.univ.filter fun v =>
                v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
            ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
              ∀ u : {u // u ∈ UR},
                ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs L := by
    have hK_H : collarRangeThreshold d b (symbolRange H) P.m P.M P.D ≤ K := by
      rw [hPm, hPM, hPD]
      exact (collarRangeThreshold_mono_r0 hm hM hD hH).trans hK
    have hpair_mem : ∀ (L : ℕ) (x y : Fin d → ℤ) (α1 α2 : Fin b),
        x ∈ collarCells P (symbolRange H) w L →
        y ∈ collarCells P (symbolRange H) w L →
        maxDistInt x y ≤ collarRangeThreshold d b (symbolRange H) P.m P.M P.D →
        ((x, α1), (y, α2)) ∈ activePairs L := by
      intro L x y α1 α2 hx hy hdist
      have hdistK : maxDistInt x y ≤ K := hdist.trans hK_H
      cases isBulk
      · simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
          Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨⟨hx, hy⟩, hdistK⟩
      · simp only [activePairs, ↓reduceIte, activeOrbitalPairs,
          Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1⟩, hdistK⟩
    rcases hw with rfl | ⟨rfl, rfl⟩
    · obtain ⟨C_patch, err5, hCp_pos, herr5_tend, h5_ev⟩ :=
        exists_balanced_large_core_minor hd hb H E S c hS hc_ne hexp hzero P
      have hrH : 1 ≤ symbolRange H := by unfold symbolRange; omega
      have h7_ev := lemma_6_1_bounded_range_matching (r0 := symbolRange H) hd hb hrH P C_patch hCp_pos
      refine ⟨err5, herr5_tend, ?_⟩
      filter_upwards [h5_ev, h7_ev] with L h5 h7
      rcases h5 with ⟨I, hdet_pos, hlog_lb, hpatch⟩
      rcases h7 I hpatch with ⟨eMatch, hmatch⟩
      exact ⟨I, hdet_pos, hlog_lb, eMatch, fun u =>
        hpair_mem L u.1.1.1 (eMatch u).1.1.1 u.1.2 (eMatch u).1.2
          (hmatch u).1 (hmatch u).2.1 (hmatch u).2.2⟩
    · obtain ⟨C_patch, err5, hCp_pos, herr5_tend, h5_ev⟩ :=
        exists_balanced_large_core_minor_planar hb H E S c hS hc_ne hexp hzero P
      have hrH : 1 ≤ symbolRange H := by unfold symbolRange; omega
      have h7_ev := lemma_6_1_planar_matching (r0 := symbolRange H) hb hrH P C_patch hCp_pos
      refine ⟨err5, herr5_tend, ?_⟩
      filter_upwards [h5_ev, h7_ev] with L h5 h7
      rcases h5 with ⟨I, hdet_pos, hlog_lb, hpatch⟩
      rcases h7 I hpatch with ⟨eMatch, hmatch⟩
      exact ⟨I, hdet_pos, hlog_lb, eMatch, fun u =>
        hpair_mem L u.1.1.1 (eMatch u).1.1.1 u.1.2 (eMatch u).1.2
          (hmatch u).1 (hmatch u).2.1 (hmatch u).2.2⟩
  obtain ⟨err5, herr5_tend, hminor_ev⟩ := hminor_match
  have hgood_ev : ∀ᶠ L : ℕ in atTop,
      1 ≤ L ∧ 1 ≤ N L ∧ c1 * (L : ℝ) ^ d ≤ (N L : ℝ) ∧
      (((latticeCells P L) \ (coreCells P w L)).card : ℝ) ≤ C_S * w L * (L : ℝ) ^ (d - 1) ∧
      ((holeStrip P (symbolRange H) w L).card : ℝ) ≤ C_strip * (L : ℝ) ^ (d - 1) ∧
      (∀ z : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ,
        (∀ e ∈ activePairs L, ‖z e‖ ≤ T L) →
        let D := (perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) z -
          E • (1 : Matrix _ _ ℂ)).det
        D ≠ 0 → (N L : ℝ)⁻¹ * Real.log ‖D‖ ≤ φ + errUp L) ∧
      (∃ (I : AllowedCoreMinor P (symbolRange H) w L b),
        0 < minorDetNorm H E I 0 ∧
        ((coreCells P w L).card : ℝ) * φ - err5 L * (N L : ℝ) ≤ Real.log (minorDetNorm H E I 0) ∧
        let UR : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun u =>
            u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
        let UC : Finset (Orbital (latticeCells P L) b) :=
          Finset.univ.filter fun v =>
            v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
        ∃ eMatch : {u // u ∈ UR} ≃ {v // v ∈ UC},
          ∀ u : {u // u ∈ UR},
            ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs L) := by
    filter_upwards [eventually_ge_atTop 1, hN_ge_one, hc1_ev, hCS_ev, hCstrip_ev, herrUp_ev,
      hminor_ev] with L h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3.1, h4, h5, h6, h7⟩
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hgood_ev
  set C_match_ratio : ℝ := (b : ℝ) * (C_S + C_strip) / c1
  let errLow_seq : ℕ → ℝ := fun L =>
    (C_S / c1) * (w L / (L : ℝ)) * |φ| + |err5 L| + C_match_ratio * ((w L / (L : ℝ)) * |Real.log (ε L)|)
  have herrLow_tend : Tendsto errLow_seq atTop (nhds 0) := by
    have h1 : Tendsto (fun L => (C_S / c1) * (w L / (L : ℝ)) * |φ|) atTop (nhds 0) := by
      simpa using ((hw_ratio.const_mul (C_S / c1)).mul_const |φ|)
    have h2 : Tendsto (fun L => |err5 L|) atTop (nhds 0) := by
      simpa [Function.comp_def] using (continuous_abs.tendsto 0).comp herr5_tend
    have h3 : Tendsto (fun L => C_match_ratio * ((w L / (L : ℝ)) * |Real.log (ε L)|)) atTop (nhds 0) := by
      simpa using hAmp.const_mul C_match_ratio
    simpa [errLow_seq] using (h1.add h2).add h3
  refine gaussian_borel_cantelli_as_limit Pmeas N activePairs ξ hdis
    (fun L sample => (X L sample - E • (1 : Matrix _ _ ℂ)).det) φ c1 C_deg
    errUp errLow_seq (fun L => C_match_ratio * (w L / (L : ℝ))) L0
    hc1_pos hCdeg_pos herrUp_tend herrLow_tend (by simpa using hw_ratio.const_mul C_match_ratio)
    (fun L hL => by
      obtain ⟨hL1, hN1, hc1L, _, _, _, _⟩ := hL0 L hL
      refine ⟨hN1, ?_⟩
      have hpow : (L : ℝ) ≤ (L : ℝ) ^ d := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ (Nat.one_le_cast.mpr hL1) (by omega)
      nlinarith [hc1_pos])
    (fun L _ => hactive_card_le L)
    (fun L hL sample htr hnz => (hL0 L hL).2.2.2.2.2.1 (fun e => ξ L e sample) htr hnz) ?_
  intro L hL
  obtain ⟨hL1, hN1, hc1L, hCSL, hStripL, hUpL, ⟨I, hdet_pos, hlog_lb, eMatch, hMatch_act⟩⟩ := hL0 L hL
  let UR : Finset (Orbital (latticeCells P L) b) :=
    Finset.univ.filter fun u =>
      u.1.1 ∉ coreCells P w L ∨ ∃ h : u.1.1 ∈ coreCells P w L, (⟨u.1.1, h⟩, u.2) ∈ I.HR
  let UC : Finset (Orbital (latticeCells P L) b) :=
    Finset.univ.filter fun v =>
      v.1.1 ∉ coreCells P w L ∨ ∃ h : v.1.1 ∈ coreCells P w L, (⟨v.1.1, h⟩, v.2) ∈ I.HC
  have hUR_card_le : (UR.card : ℝ) ≤ (b : ℝ) * (C_S + C_strip) * w L * (L : ℝ) ^ (d - 1) := by
    let S_sites : Finset (Fin d → ℤ) :=
      ((latticeCells P L) \ (coreCells P w L)) ∪ holeStrip P (symbolRange H) w L
    have hUR_sub : UR ⊆ (Finset.univ.filter fun u : Orbital (latticeCells P L) b => u.1.1 ∈ S_sites) := by
      intro u hu; rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hu.2 with hnotA | ⟨_, hHR⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨u.1.2, hnotA⟩)
      · exact Finset.mem_union_right _ (I.hHR_strip _ hHR)
    have hcard_sites : (Finset.univ.filter fun u : Orbital (latticeCells P L) b => u.1.1 ∈ S_sites).card ≤
        S_sites.card * b := by
      let emb : {u : Orbital (latticeCells P L) b // u.1.1 ∈ S_sites} → (Fin d → ℤ) × Fin b :=
        fun u => (u.1.1.1, u.1.2)
      have hinj : Function.Injective emb := fun x y hxy =>
        Subtype.ext (Prod.ext (Subtype.ext (congrArg (Prod.fst : (Fin d → ℤ) × Fin b → Fin d → ℤ) hxy))
          (congrArg (Prod.snd : (Fin d → ℤ) × Fin b → Fin b) hxy))
      rw [← Fintype.card_subtype]
      have hsub_img : Finset.univ.image emb ⊆ S_sites ×ˢ (Finset.univ : Finset (Fin b)) := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
        exact Finset.mem_product.mpr ⟨u.2, Finset.mem_univ _⟩
      calc Fintype.card {u : Orbital (latticeCells P L) b // u.1.1 ∈ S_sites}
          = (Finset.univ.image emb).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ (S_sites ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_le_card hsub_img
        _ = S_sites.card * b := by simp [Finset.card_product]
    have hS_le : (S_sites.card : ℝ) ≤ (C_S + C_strip) * w L * (L : ℝ) ^ (d - 1) := by
      have h1 : (S_sites.card : ℝ) ≤ (((latticeCells P L) \ (coreCells P w L)).card : ℝ) +
          ((holeStrip P (symbolRange H) w L).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hw1 : 1 ≤ w L := collarWidth_ge_one w hw L hL1
      nlinarith [hCstrip_pos, pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ)) (d - 1)]
    have hcard_UR : (UR.card : ℝ) ≤ (S_sites.card : ℝ) * (b : ℝ) := by
      exact_mod_cast (Finset.card_le_card hUR_sub).trans hcard_sites
    nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))]
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNposR : (0 : ℝ) < (N L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLd : (L : ℝ) ^ d = (L : ℝ) * (L : ℝ) ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1, pow_succ']
  have hw_nn : 0 ≤ w L := zero_le_one.trans (collarWidth_ge_one w hw L hL1)
  have hUR_ratio : (UR.card : ℝ) / (N L : ℝ) ≤ C_match_ratio * (w L / (L : ℝ)) := by
    have hden_pos : 0 < c1 * (L : ℝ) ^ d := mul_pos hc1_pos (pow_pos hLposR d)
    calc (UR.card : ℝ) / (N L : ℝ)
        ≤ ((b : ℝ) * (C_S + C_strip) * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
          div_le_div₀ (by positivity) hUR_card_le hden_pos hc1L
      _ = C_match_ratio * (w L / (L : ℝ)) := by
          dsimp only [C_match_ratio]; rw [hLd]
          have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
          field_simp [h1, hLposR.ne', hc1_pos.ne']
  have hlogD0_lb : φ - errLow_seq L ≤
      (N L : ℝ)⁻¹ * ((UR.card : ℝ) * Real.log (ε L) + Real.log (minorDetNorm H E I 0)) := by
    have hcore_sub : coreCells P w L ⊆ latticeCells P L := fun x hx => (Finset.mem_filter.mp hx).1
    have hcard_split : ((coreCells P w L).card : ℝ) =
        (N L : ℝ) - (((latticeCells P L) \ (coreCells P w L)).card : ℝ) := by
      have hcast : (((latticeCells P L) \ (coreCells P w L)).card : ℝ) +
          ((coreCells P w L).card : ℝ) = (N L : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hcore_sub
      linarith
    have hshell_ratio : (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / (N L : ℝ) ≤
        (C_S / c1) * (w L / (L : ℝ)) := by
      have hden_pos : 0 < c1 * (L : ℝ) ^ d := mul_pos hc1_pos (pow_pos hLposR d)
      calc _ ≤ (C_S * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
            div_le_div₀ (by positivity) hCSL hden_pos hc1L
        _ = (C_S / c1) * (w L / (L : ℝ)) := by
            rw [hLd]
            have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
            field_simp [h1, hLposR.ne', hc1_pos.ne']
    have h1 : (N L : ℝ)⁻¹ * Real.log (minorDetNorm H E I 0) ≥
        φ - (C_S / c1) * (w L / (L : ℝ)) * |φ| - |err5 L| := by
      have hdiv := mul_le_mul_of_nonneg_left hlog_lb (inv_nonneg.mpr hNposR.le)
      have hrew : (N L : ℝ)⁻¹ * (((coreCells P w L).card : ℝ) * φ - err5 L * (N L : ℝ)) =
          ((coreCells P w L).card : ℝ) / (N L : ℝ) * φ - err5 L := by
        rw [mul_sub, div_eq_inv_mul]
        have hcancel : (N L : ℝ)⁻¹ * (err5 L * (N L : ℝ)) = err5 L := by
          rw [mul_comm (err5 L), ← mul_assoc, inv_mul_cancel₀ hNposR.ne', one_mul]
        rw [hcancel]; ring
      rw [hrew, hcard_split, sub_div, div_self hNposR.ne'] at hdiv
      have hphi_err : (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / (N L : ℝ) * φ ≤
          (C_S / c1) * (w L / (L : ℝ)) * |φ| := by
        calc _ ≤ (((latticeCells P L) \ (coreCells P w L)).card : ℝ) / (N L : ℝ) * |φ| :=
              mul_le_mul_of_nonneg_left (le_abs_self φ) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ ≤ (C_S / c1) * (w L / (L : ℝ)) * |φ| :=
              mul_le_mul_of_nonneg_right hshell_ratio (abs_nonneg φ)
      linarith [le_abs_self (err5 L)]
    have h2 : (N L : ℝ)⁻¹ * ((UR.card : ℝ) * Real.log (ε L)) ≥
        -C_match_ratio * ((w L / (L : ℝ)) * |Real.log (ε L)|) := by
      have hrew : (N L : ℝ)⁻¹ * ((UR.card : ℝ) * Real.log (ε L)) =
          ((UR.card : ℝ) / (N L : ℝ)) * Real.log (ε L) := by ring
      rw [hrew]
      have hle1 : -((UR.card : ℝ) / (N L : ℝ)) * |Real.log (ε L)| ≤
          ((UR.card : ℝ) / (N L : ℝ)) * Real.log (ε L) := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (ε L)))
          (div_nonneg (Nat.cast_nonneg UR.card) (Nat.cast_nonneg (N L)))
        linarith
      have hle2 : ((UR.card : ℝ) / (N L : ℝ)) * |Real.log (ε L)| ≤
          C_match_ratio * (w L / (L : ℝ)) * |Real.log (ε L)| :=
        mul_le_mul_of_nonneg_right hUR_ratio (abs_nonneg _)
      linarith
    dsimp only [errLow_seq]; rw [mul_add]; linarith
  have hextr := matching_coeff_extraction_Q0 H E P (symbolRange H) w L (activePairs L)
    I UR UC rfl rfl eMatch hMatch_act (ε L)
  set matchedEdges : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
    Finset.univ.image fun u : {u // u ∈ UR} => ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
  set unmatchedEdges := activePairs L \ matchedEdges
  let eM : Fin matchedEdges.card ≃ {e // e ∈ matchedEdges} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eU : Fin unmatchedEdges.card ≃ {e // e ∈ unmatchedEdges} := (Fintype.equivFinOfCardEq (by simp)).symm
  let evalMat : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) →
      Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
    fun z => perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) (fun edge =>
      if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
      else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
      else 0)
  let Ppoly : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → ℂ :=
    fun z => (evalMat z - E • (1 : Matrix _ _ ℂ)).det
  let Qpoly : (Fin unmatchedEdges.card → ℂ) → ℂ := fun u =>
    ∑ s : Finset (Fin matchedEdges.card),
      ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
        Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
  rcases hextr with ⟨hm_card, hP_ma, hQ_ma, hQ0_norm⟩
  have hmatch_sub : matchedEdges ⊆ activePairs L := by
    intro edge hedge; rcases Finset.mem_image.mp hedge with ⟨u, _, rfl⟩; exact hMatch_act u
  let eSplit : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card ≃ {e // e ∈ activePairs L} :=
    finsetSplitEquiv hmatch_sub eM eU
  refine ⟨matchedEdges.card, unmatchedEdges.card, eSplit, Ppoly, Qpoly, hP_ma, hQ_ma,
    (fun _ => rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < ‖Qpoly 0‖ := by
      rw [hQ0_norm]; exact mul_pos (pow_pos (abs_pos.mpr (hε_pos L).ne') _) hdet_pos
    exact norm_pos_iff.mp hpos
  · intro sample
    exact congrArg (fun M => (M - E • (1 : Matrix _ _ ℂ)).det)
      (perturbedMatrix_congr_on_active H (latticeCells P L) (activePairs L) (ε L) _ _
        (fun edge hmem => finsetSplit_reconstruct hmatch_sub eM eU (fun e => ξ L e sample) edge hmem))
  · exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans (hactive_card_le L)
  · have h1 := Finset.card_sdiff_add_card_eq_card hmatch_sub
    have heq : matchedEdges.card + unmatchedEdges.card = (activePairs L).card := by
      dsimp only [unmatchedEdges]; omega
    rw [heq]; exact hactive_card_le L
  · rw [hm_card]; exact hUR_ratio
  · intro z hz hPz
    let zEdge : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ := fun edge =>
      if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
      else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
      else 0
    have hzEdge : ∀ edge ∈ activePairs L, ‖zEdge edge‖ ≤ T L := by
      intro edge hedge
      by_cases hm : edge ∈ matchedEdges
      · simp only [zEdge, hm, ↓reduceDIte]; exact hz _
      · have hu : edge ∈ unmatchedEdges := Finset.mem_sdiff.mpr ⟨hedge, hm⟩
        simp only [zEdge, hm, hu, ↓reduceDIte]; exact hz _
    exact hUpL zEdge hzEdge hPz
  · have hlogQ0 : Real.log ‖Qpoly 0‖ =
        (UR.card : ℝ) * Real.log (ε L) + Real.log (minorDetNorm H E I 0) := by
      rw [hQ0_norm, hm_card,
        Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr (hε_pos L).ne')) hdet_pos.ne',
        Real.log_pow, abs_of_pos (hε_pos L)]
    rw [hlogQ0]; exact hlogD0_lb

set_option maxHeartbeats 600000 in
/-- **Proof of Corollary 9.3(a)** (`cor_9_3_gaussian_disorder_higher_dim`). -/
theorem cor_9_3_higher_dim_proof
    (d b r0 : ℕ) (m M D : ℝ)
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hr0 : 1 ≤ r0)
    (hm : 0 < m) (hM : m ≤ M) (hD : 0 ≤ D) :
    ∃ Kstar : ℕ,
      ∀ (K : ℕ), Kstar ≤ K →
      ∀ (H : Symbol d b), symbolRange H ≤ r0 →
      ∀ (P : RadialProfile d), P.m = m → P.M = M → P.D = D →
      ∀ (w : ℕ → ℝ), (w = defaultCollarWidth d ∨ (d = 2 ∧ w = planarCollarWidth)) →
      ∀ (isBulk : Bool) (ε : ℕ → ℝ),
        (∀ L : ℕ, 0 < ε L) →
        (if isBulk then
            Tendsto (fun L : ℕ => ε L * Real.sqrt (Real.log (L : ℝ))) atTop (nhds 0)
          else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C) →
        Tendsto (fun L : ℕ => (w L / (L : ℝ)) * |Real.log (ε L)|) atTop (nhds 0) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ),
        let activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
          fun L =>
            if isBulk then activeOrbitalPairs (latticeCells P L) b K
            else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K
        IsGaussianDisorderEnsemble Pmeas activePairs ξ →
        let X : (L : ℕ) → Ω →
            Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
          fun L sample => perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) (fun e => ξ L e sample)
        (∀ E : ℂ, ∀ᵐ sample ∂Pmeas,
          Tendsto (fun L : ℕ =>
            (((latticeCells P L).card : ℝ)⁻¹ : EReal) *
              logAbsDetEReal (X L sample - E • (1 : Matrix _ _ ℂ)).det)
            atTop (nhds (amoebaPotentialEReal H E))) ∧
        (∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
          Tendsto (fun L : ℕ =>
            ((latticeCells P L).card : ℝ)⁻¹ *
              Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
            atTop (nhds (amoebaPotentialReal H E))) ∧
        (∃ μ_lim : Measure ℂ,
          IsProbabilityMeasure μ_lim ∧
          IsDistributionalLaplacianPotential b (amoebaPotentialReal H) μ_lim ∧
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  refine ⟨collarRangeThreshold d b r0 m M D, ?_⟩
  intro K hK H hH P hPm hPM hPD w hw isBulk ε hε_pos hε_mode hAmp Ω _ Pmeas _ ξ activePairs hdis X
  set N : ℕ → ℕ := fun L => (latticeCells P L).card
  set T : ℕ → ℝ := gaussTruncRadius N
  obtain ⟨⟨c1, c2, hc1_pos, hc2_pos, hc1_ev⟩, ⟨C_B, hCB_pos, hCB_ev⟩, _, _⟩ :=
    latticeCells_volume_and_collar_bounds hd (symbolRange H) (by unfold symbolRange; omega) P w hw
  have hw_ratio : Tendsto (fun L : ℕ => w L / (L : ℝ)) atTop (nhds 0) :=
    collarWidth_div_tendsto_zero hd w hw
  have hw_log : Tendsto (fun L : ℕ => (w L / (L : ℝ)) * Real.log (L : ℝ)) atTop (nhds 0) :=
    collarWidth_div_mul_log_tendsto_zero hd w hw
  have hN_ub : ∀ᶠ L : ℕ in atTop, (N L : ℝ) ≤ c2 * (L : ℝ) ^ d :=
    hc1_ev.mono fun _ h => h.2
  have hN_ge_one : ∀ᶠ L : ℕ in atTop, 1 ≤ N L := by
    filter_upwards [hc1_ev, eventually_gt_atTop (Nat.ceil (c1⁻¹) + 1)] with L hL hLbig
    have hL1 : (1 : ℝ) ≤ c1 * (L : ℝ) ^ d := by
      have hLge : c1⁻¹ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (by omega : Nat.ceil (c1⁻¹) < L))
      have h1 : 1 < c1 * (L : ℝ) := by
        have := mul_lt_mul_of_pos_left hLge hc1_pos
        rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
      have hpow : (L : ℝ) ≤ (L : ℝ) ^ d := by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
      nlinarith
    exact_mod_cast (hL1.trans hL.1)
  have hN_lin_lb : ∀ᶠ L : ℕ in atTop, 1 ≤ N L ∧ c1 * (L : ℝ) ≤ (N L : ℝ) := by
    filter_upwards [hN_ge_one, hc1_ev, eventually_ge_atTop 1] with L hN1 hL hL1
    refine ⟨hN1, ?_⟩
    have hpow : (L : ℝ) ≤ (L : ℝ) ^ d := by
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ d := pow_le_pow_right₀ (Nat.one_le_cast.mpr hL1) (by omega)
    nlinarith [hL.1, hc1_pos]
  let C_deg : ℝ := (b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ d + 1
  have hCdeg_pos : 0 < C_deg := by positivity
  have hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ latticeCells P L ∧ p.2.1 ∈ latticeCells P L ∧ maxDistInt p.1.1 p.2.1 ≤ K := by
    intro L p hp
    cases isBulk
    · simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
        Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(Finset.mem_filter.mp hp.1.1.1).1, (Finset.mem_filter.mp hp.1.2.1).1, hp.2⟩
    · simp only [activePairs, ↓reduceIte, activeOrbitalPairs, Finset.mem_filter,
        Finset.mem_product] at hp
      exact ⟨hp.1.1.1, hp.1.2.1, hp.2⟩
  have hactive_card_le : ∀ L, ((activePairs L).card : ℝ) ≤ C_deg * (N L : ℝ) := by
    intro L
    have hsub : activePairs L ⊆ activeOrbitalPairs (latticeCells P L) b K := by
      cases isBulk
      · intro p hp
        simp only [activePairs, Bool.false_eq_true, ↓reduceIte, activeOrbitalPairs,
          Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨(Finset.mem_filter.mp hp.1.1.1).1, hp.1.1.2⟩,
          ⟨(Finset.mem_filter.mp hp.1.2.1).1, hp.1.2.2⟩⟩, hp.2⟩
      · exact Finset.Subset.rfl
    have h1 : ((activePairs L).card : ℝ) ≤ ((activeOrbitalPairs (latticeCells P L) b K).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h2 := card_activeOrbitalPairs_le (b := b) (latticeCells P L) K
    have hNnn : (0 : ℝ) ≤ (N L : ℝ) := Nat.cast_nonneg _
    dsimp only [C_deg] at *; nlinarith
  have hw_Tsq : Tendsto (fun L : ℕ => (w L / (L : ℝ)) * (T L) ^ 2) atTop (nhds 0) := by
    have hdom : Tendsto (fun L : ℕ =>
        9 * (w L / (L : ℝ)) + 10 * ((d + 1 : ℕ) : ℝ) * ((w L / (L : ℝ)) * Real.log (L : ℝ)))
        atTop (nhds 0) := by
      simpa using (hw_ratio.const_mul 9).add (hw_log.const_mul (10 * ((d + 1 : ℕ) : ℝ)))
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards with L
      have hw_nn : 0 ≤ w L := by
        rcases hw with rfl | ⟨rfl, rfl⟩
        · unfold defaultCollarWidth; positivity
        · unfold planarCollarWidth; positivity
      exact mul_nonneg (div_nonneg hw_nn (Nat.cast_nonneg L)) (sq_nonneg _)
    · filter_upwards [gaussTruncRadius_bounds_ev N hc2_pos hN_ub] with L ⟨hsq, _⟩
      have hw_nn : 0 ≤ w L := by
        rcases hw with rfl | ⟨rfl, rfl⟩
        · unfold defaultCollarWidth; positivity
        · unfold planarCollarWidth; positivity
      have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hw_nn (Nat.cast_nonneg L))
      linarith
  have hpert_small :
      if isBulk then
        Tendsto (fun L => ε L * T L) atTop (nhds 0)
      else
        (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((latticeCells P L).card : ℝ)) * (1 + Real.log (1 + T L)))
          atTop (nhds 0) := by
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode ⊢
      refine ⟨hε_mode, ?_⟩
      have hdom : Tendsto (fun L : ℕ =>
          (C_B / c1) * (w L / (L : ℝ) + (w L / (L : ℝ)) * (T L) ^ 2)) atTop (nhds 0) := by
        simpa using (hw_ratio.add hw_Tsq).const_mul (C_B / c1)
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards with L
        have hT1 := gaussTruncRadius_ge_one N L
        have hlog : 0 ≤ 1 + Real.log (1 + T L) := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + T L)]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog
      · filter_upwards [hc1_ev, hCB_ev, eventually_gt_atTop 0] with L hL hB hLpos
        have hsub : (activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1) ⊆
            collarCells P (symbolRange H) w L := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_image, activePairs, Bool.false_eq_true,
            ↓reduceIte, activeOrbitalPairs, Finset.mem_filter, Finset.mem_product] at hx
          rcases hx with ⟨p, ⟨⟨hp1, _⟩, _⟩, rfl⟩ | ⟨p, ⟨⟨_, hp2⟩, _⟩, rfl⟩
          · exact hp1.1
          · exact hp2.1
        have hcard_le : (((activePairs L).image (fun p => p.1.1) ∪
            (activePairs L).image (fun p => p.2.1)).card : ℝ) ≤ C_B * w L * (L : ℝ) ^ (d - 1) :=
          (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hB
        have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
        have hden_pos : 0 < c1 * (L : ℝ) ^ d := mul_pos hc1_pos (pow_pos hLposR d)
        have hLd : (L : ℝ) ^ d = (L : ℝ) * (L : ℝ) ^ (d - 1) := by
          have hd1 : d = (d - 1) + 1 := by omega
          conv_lhs => rw [hd1, pow_succ']
        have hw_nn : 0 ≤ w L := by
          rcases hw with rfl | ⟨rfl, rfl⟩
          · unfold defaultCollarWidth; positivity
          · unfold planarCollarWidth; positivity
        have hratio :
            (((activePairs L).image (fun p => p.1.1) ∪
              (activePairs L).image (fun p => p.2.1)).card : ℝ) / ((latticeCells P L).card : ℝ) ≤
            (C_B / c1) * (w L / (L : ℝ)) := by
          calc _ ≤ (C_B * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
                div_le_div₀ (by positivity) hcard_le hden_pos hL.1
            _ = (C_B / c1) * (w L / (L : ℝ)) := by
                rw [hLd]
                have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
                field_simp [h1, hLposR.ne', hc1_pos.ne']
        have hT1 := gaussTruncRadius_ge_one N L
        have hlog_le : 1 + Real.log (1 + T L) ≤ 1 + (T L) ^ 2 := by
          have h1 : Real.log (1 + T L) ≤ T L := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + T L by linarith)]
          nlinarith
        have hlog_nn : 0 ≤ 1 + Real.log (1 + T L) := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + T L)]
        calc _ ≤ ((C_B / c1) * (w L / (L : ℝ))) * (1 + (T L) ^ 2) :=
              mul_le_mul hratio hlog_le hlog_nn (by positivity)
          _ = (C_B / c1) * (w L / (L : ℝ) + (w L / (L : ℝ)) * (T L) ^ 2) := by ring
    · simp only [↓reduceIte] at hε_mode ⊢
      exact (tendsto_eps_mul_gaussTruncRadius_zero N hc2_pos hN_ub ε hε_pos hε_mode).2
  have hae_trunc : ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop,
      ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ T L :=
    ae_eventually_truncated Pmeas N activePairs ξ hdis hc1_pos hCdeg_pos hN_lin_lb
      (Eventually.of_forall hactive_card_le)
  have hfixed_conv := fun E S c hS hc_ne hexp hzero =>
    fixed_energy_gaussian_higher_dim d b r0 m M D hd hb hr0 hm hM hD K hK H hH P hPm hPM hPD
      w hw isBulk ε hε_pos hAmp Pmeas ξ hdis hpert_small E S c hS hc_ne hexp hzero
  -- Part 1: Every fixed `E : ℂ` in `EReal`
  have hEveryE : ∀ E : ℂ, ∀ᵐ sample ∂Pmeas,
      Tendsto (fun L : ℕ =>
        (((latticeCells P L).card : ℝ)⁻¹ : EReal) *
          logAbsDetEReal (X L sample - E • (1 : Matrix _ _ ℂ)).det)
        atTop (nhds (amoebaPotentialEReal H E)) := by
    intro E
    obtain ⟨S, c, hc_ne, _, _, hexp⟩ := charPolySymbol_laurent_expansion H E
    by_cases hcase : S = ∅ ∨
        (0 : Fin d → ℝ) ∉ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
    · filter_upwards [hae_trunc] with sample htr
      exact tendsto_neg_infty_of_empty_or_not_convexHull (by omega) hb H E K S c hc_ne hexp hcase
        (latticeCells P) hN_ge_one (latticeCells_folner hd P) activePairs hactive_range
        isBulk ε T hε_pos (gaussTruncRadius_ge_one N) hpert_small (fun L e => ξ L e sample) htr
    · push Not at hcase
      rcases hcase with ⟨hSne, hzero⟩
      have hphi_eq := amoebaPotentialEReal_eq_coe_of_convexHull H E S c hSne hc_ne hexp hzero
      filter_upwards [hfixed_conv E S c hSne hc_ne hexp hzero] with sample ⟨hD, htend⟩
      rw [hphi_eq]
      exact tendsto_ereal_of_tendsto_real N (fun L => (X L sample - E • (1 : Matrix _ _ ℂ)).det)
        (amoebaPotentialReal H E) hD htend
  -- Part 2: Planar-a.e. `E` via Fubini
  have hPlanar : ∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
    have hae_E : ∀ᵐ E : ℂ ∂(volume : Measure ℂ), constCoeffCharPoly H E ≠ 0 := by
      have hmeas0 : (volume : Measure ℂ) {E : ℂ | constCoeffCharPoly H E = 0} = 0 :=
        (constCoeffCharPoly_zeros_finite H).measure_zero volume
      exact ae_iff.mpr (by simpa using hmeas0)
    have hX_meas : ∀ L i j, Measurable (fun sample => X L sample i j) := by
      intro L i j
      unfold X perturbedMatrix
      simp only [Matrix.of_apply]
      by_cases hmem : ((i.1.1, i.2), (j.1.1, j.2)) ∈ activePairs L
      · simp only [hmem, ↓reduceIte]
        exact measurable_const.add (measurable_const.mul
          (gaussian_entry_properties Pmeas (ξ L _ ) (hdis.2 L _ hmem)).1)
      · simp only [hmem, ↓reduceIte, add_zero]; exact measurable_const
    refine fubini_fixedE_to_ae_omega_ae_E Pmeas N X hX_meas
      (amoebaPotentialReal H) (measurable_amoebaPotentialReal H) ?_
    filter_upwards [hae_E] with E hE
    obtain ⟨S, c, hc_ne, hc_out, hc0, hexp⟩ := charPolySymbol_laurent_expansion H E
    have h0S : (0 : Fin d → ℤ) ∈ S := by
      by_contra hnot; exact hE (hc0 ▸ hc_out 0 hnot)
    have hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      apply subset_convexHull
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, h0S, ?_⟩)
      ext j; simp [siteToReal]
    filter_upwards [hfixed_conv E S c ⟨0, h0S⟩ hc_ne hexp hzero] with sample hs
    exact hs.2
  -- Part 3: Weak spectral law via Schur–Frobenius second-moment bound on `hae_trunc`
  refine ⟨hEveryE, hPlanar, ?_⟩
  have hpert_moment_zero :
      Tendsto (fun L : ℕ => ((activePairs L).card : ℝ) / ((b * N L : ℕ) : ℝ) * (ε L * T L) ^ 2)
        atTop (nhds 0) := by
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode
      rcases hε_mode with ⟨C_ε, hCε⟩
      set C_ε' : ℝ := max 0 C_ε
      set C_K : ℝ := (b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ d
      have hdom : Tendsto (fun L : ℕ => ((C_K * C_B / ((b : ℝ) * c1)) * C_ε' ^ 2) *
          ((w L / (L : ℝ)) * (T L) ^ 2)) atTop (nhds 0) := by
        have h := hw_Tsq.const_mul ((C_K * C_B / ((b : ℝ) * c1)) * C_ε' ^ 2)
        rwa [mul_zero] at h
      refine squeeze_zero'
        (Eventually.of_forall fun _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
        ?_ hdom
      filter_upwards [hc1_ev, hCB_ev, eventually_gt_atTop 0] with L hL hB hLpos
      have hact_le : ((activePairs L).card : ℝ) ≤ C_K * (C_B * w L * (L : ℝ) ^ (d - 1)) := by
        have h1 : ((activePairs L).card : ℝ) ≤ C_K * ((collarCells P (symbolRange H) w L).card : ℝ) := by
          change ((activeOrbitalPairs (collarCells P (symbolRange H) w L) b K).card : ℝ) ≤
            ((b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ d) * ((collarCells P (symbolRange H) w L).card : ℝ)
          exact card_activeOrbitalPairs_le (b := b) (collarCells P (symbolRange H) w L) K
        exact h1.trans (mul_le_mul_of_nonneg_left hB (by positivity))
      have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hden_pos : 0 < (b : ℝ) * (c1 * (L : ℝ) ^ d) := by positivity
      have hLd : (L : ℝ) ^ d = (L : ℝ) * (L : ℝ) ^ (d - 1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd1, pow_succ']
      have hw_nn : 0 ≤ w L := by
        rcases hw with rfl | ⟨rfl, rfl⟩
        · unfold defaultCollarWidth; positivity
        · unfold planarCollarWidth; positivity
      have hratio : ((activePairs L).card : ℝ) / ((b * N L : ℕ) : ℝ) ≤
          (C_K * C_B / ((b : ℝ) * c1)) * (w L / (L : ℝ)) := by
        rw [Nat.cast_mul]
        calc _ ≤ (C_K * (C_B * w L * (L : ℝ) ^ (d - 1))) / ((b : ℝ) * (c1 * (L : ℝ) ^ d)) :=
              div_le_div₀ (by positivity) hact_le hden_pos (mul_le_mul_of_nonneg_left hL.1 hb_pos.le)
          _ = (C_K * C_B / ((b : ℝ) * c1)) * (w L / (L : ℝ)) := by
              rw [hLd]
              have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
              field_simp [h1, hLposR.ne', hc1_pos.ne', hb_pos.ne']
      have hε_sq : (ε L * T L) ^ 2 ≤ C_ε' ^ 2 * (T L) ^ 2 := by
        rw [mul_pow]
        have hle : ε L ≤ C_ε' := (hCε L).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hε_pos L).le hle 2) (sq_nonneg _)
      calc _ ≤ ((C_K * C_B / ((b : ℝ) * c1)) * (w L / (L : ℝ))) * (C_ε' ^ 2 * (T L) ^ 2) :=
            mul_le_mul hratio hε_sq (sq_nonneg _) (by positivity)
        _ = ((C_K * C_B / ((b : ℝ) * c1)) * C_ε' ^ 2) * ((w L / (L : ℝ)) * (T L) ^ 2) := by ring
    · simp only [↓reduceIte] at hε_mode
      have hεT := (tendsto_eps_mul_gaussTruncRadius_zero N hc2_pos hN_ub ε hε_pos hε_mode).2
      have hdom : Tendsto (fun L : ℕ => C_deg * (ε L * T L) ^ 2) atTop (nhds 0) := by
        have hsq : Tendsto (fun L : ℕ => (ε L * T L) ^ 2) atTop (nhds 0) := by
          have h := hεT.pow 2
          rwa [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
        have h := hsq.const_mul C_deg
        rwa [mul_zero] at h
      refine squeeze_zero'
        (Eventually.of_forall fun _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
        ?_ hdom
      filter_upwards [hN_ge_one] with L hNL
      have hNpos : (0 : ℝ) < (N L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNL)
      have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
      have hratio : ((activePairs L).card : ℝ) / ((b * N L : ℕ) : ℝ) ≤ C_deg := by
        rw [Nat.cast_mul, div_le_iff₀ (mul_pos hb_pos hNpos)]
        have h1 := hactive_card_le L
        nlinarith [hNpos]
      exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hmoment_of_trunc : ∀ sample : Ω,
      (∀ᶠ L : ℕ in atTop, ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ T L) →
      ∃ C2 : ℝ, ∀ᶠ L : ℕ in atTop,
        ((b * N L : ℕ) : ℝ)⁻¹ * ((X L sample).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ C2 := by
    intro sample htr
    let C_H : ℝ := ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ ^ 2
    refine ⟨2 * C_H + 2, ?_⟩
    have hsmall : ∀ᶠ L : ℕ in atTop,
        ((activePairs L).card : ℝ) / ((b * N L : ℕ) : ℝ) * (ε L * T L) ^ 2 ≤ 1 :=
      (hpert_moment_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    filter_upwards [hN_ge_one, htr, hsmall] with L hNL htrL hsmL
    have hsf := schur_frobenius_second_moment_le hb H (latticeCells P L) hNL (activePairs L)
      (ε L) (T L) (hε_pos L).le (by linarith [gaussTruncRadius_ge_one N L])
      (fun e => ξ L e sample) htrL
    dsimp only [X] at hsf ⊢
    linarith
  have hgood_sample : ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ T L) ∧
      (∀ᵐ E : ℂ ∂(volume : Measure ℂ),
        Tendsto (fun L : ℕ =>
          ((latticeCells P L).card : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
          atTop (nhds (amoebaPotentialReal H E))) :=
    hae_trunc.and hPlanar
  obtain ⟨sample0, htr0, hplan0⟩ := hgood_sample.exists
  have hcard : ∀ L, Fintype.card (Orbital (latticeCells P L) b) = b * N L := fun L => by
    simp [Orbital, N, mul_comm]
  obtain ⟨μ_lim, hμ_prob, hμ_lap, _⟩ :=
    deterministic_potential_to_weak_spectral_law hb N hcard hN_ge_one
      (fun L => X L sample0) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment_of_trunc sample0 htr0) hplan0
  refine ⟨μ_lim, hμ_prob, hμ_lap, ?_⟩
  filter_upwards [hgood_sample] with sample ⟨htr, hplan⟩
  obtain ⟨μ_s, hμs_prob, hμs_lap, hμs_weak⟩ :=
    deterministic_potential_to_weak_spectral_law hb N hcard hN_ge_one
      (fun L => X L sample) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment_of_trunc sample htr) hplan
  have heq : μ_s = μ_lim :=
    @unique_measure_of_distributionalLaplacian b (amoebaPotentialReal H) μ_s μ_lim hμs_prob hμ_prob
      hμs_lap hμ_lap
  rwa [← heq]

set_option maxHeartbeats 600000 in
/-- Fixed-energy a.s. log-determinant convergence for `d = 1` Gaussian disorder when `0 ∈ conv(supp P_E)`. -/
private lemma fixed_energy_gaussian_one_dim
    (b r0 : ℕ) (a0 b0 : ℝ) (cl cr : Bool)
    (hb : 1 ≤ b) (hr0 : 1 ≤ r0) (hab : a0 < b0)
    (M_end : ℕ) (hMend : r0 ≤ M_end)
    (H : Symbol 1 b) (hH : symbolRange H ≤ r0)
    (isBulk : Bool) (K : ℕ)
    (activePairs : ℕ → Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b)))
    (hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ intervalCells a0 b0 cl cr L ∧ p.2.1 ∈ intervalCells a0 b0 cl cr L ∧
      maxDistInt p.1.1 p.2.1 ≤ (if isBulk then K else M_end))
    (hend_sub_active : ∀ L, endPairs1D a0 b0 cl cr b L M_end ⊆ activePairs L)
    (ε : ℕ → ℝ) (hε_pos : ∀ L : ℕ, 0 < ε L)
    (hAmp : Tendsto (fun L : ℕ => |Real.log (ε L)| / (L : ℝ)) atTop (nhds 0))
    {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    (ξ : ℕ → ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → Ω → ℂ)
    (hdis : IsGaussianDisorderEnsemble Pmeas activePairs ξ)
    {C_deg : ℝ} (hCdeg_pos : 0 < C_deg)
    (hactive_card_le : ∀ᶠ L : ℕ in atTop,
      ((activePairs L).card : ℝ) ≤ C_deg * ((intervalCells a0 b0 cl cr L).card : ℝ))
    (hpert_small :
      let T : ℕ → ℝ := gaussTruncRadius (fun L => (intervalCells a0 b0 cl cr L).card)
      if isBulk then Tendsto (fun L => ε L * T L) atTop (nhds 0)
      else (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((intervalCells a0 b0 cl cr L).card : ℝ)) * (1 + Real.log (1 + T L))) atTop (nhds 0))
    (E : ℂ) (S : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin 1 → ℝ, charPolySymbol H E u θ =
      ∑ k ∈ S, c k * Complex.exp (∑ j : Fin 1, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin 1 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ))) :
    let X : (L : ℕ) → Ω →
        Matrix (Orbital (intervalCells a0 b0 cl cr L) b)
          (Orbital (intervalCells a0 b0 cl cr L) b) ℂ :=
      fun L sample =>
        perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) (fun e => ξ L e sample)
    ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
      Tendsto (fun L : ℕ =>
        ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
          Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
  intro X
  set N : ℕ → ℕ := fun L => (intervalCells a0 b0 cl cr L).card
  set T : ℕ → ℝ := gaussTruncRadius N
  set φ : ℝ := amoebaPotentialReal H E
  let K_eff : ℕ := if isBulk then K else M_end
  obtain ⟨⟨c1, _, hc1_pos, _, hc1_ev⟩, hfolner⟩ := intervalCells_volume_and_folner a0 b0 cl cr hab
  have hN_ge_one : ∀ᶠ L : ℕ in atTop, 1 ≤ (intervalCells a0 b0 cl cr L).card := by
    filter_upwards [hc1_ev, eventually_gt_atTop (Nat.ceil (c1⁻¹) + 1)] with L hL hLbig
    have hLge : c1⁻¹ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (by omega : Nat.ceil (c1⁻¹) < L))
    have h1 : 1 < c1 * (L : ℝ) := by
      have := mul_lt_mul_of_pos_left hLge hc1_pos
      rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
    exact_mod_cast (h1.le.trans hL.1)
  obtain ⟨errUp, herrUp_tend, herrUp_ev⟩ :=
    uniform_upper_bound_at_phi_general le_rfl hb H E K_eff S c hS hc_ne hexp hzero
      (intervalCells a0 b0 cl cr) hN_ge_one hfolner activePairs hactive_range
      isBulk ε T hε_pos (gaussTruncRadius_ge_one N) hpert_small
  obtain ⟨err1d, herr1d_tend, h1d_ev⟩ :=
    exists_balanced_1d_minor_and_matching b r0 a0 b0 cl cr hb hr0 hab M_end hMend H hH
      E S c hS hc_ne hexp hzero
  have hgood_ev : ∀ᶠ L : ℕ in atTop,
      1 ≤ L ∧ 1 ≤ N L ∧ c1 * (L : ℝ) ≤ (N L : ℝ) ∧
      ((activePairs L).card : ℝ) ≤ C_deg * (N L : ℝ) ∧
      (∀ z : ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → ℂ,
        (∀ e ∈ activePairs L, ‖z e‖ ≤ T L) →
        let D := (perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) z -
          E • (1 : Matrix _ _ ℂ)).det
        D ≠ 0 → (N L : ℝ)⁻¹ * Real.log ‖D‖ ≤ φ + errUp L) ∧
      (let Λ := intervalCells a0 b0 cl cr L
       ∃ (HR HC : Finset (Orbital Λ b)) (hcard : HR.card = HC.card)
         (eMatch : {u // u ∈ HR} ≃ {v // v ∈ HC}),
         HR.card ≤ 2 * b * r0 ∧
         (∀ u : {u // u ∈ HR},
           ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈
             endPairs1D a0 b0 cl cr b L M_end) ∧
         (let retR : Finset (Orbital Λ b) := Finset.univ \ HR
          let retC : Finset (Orbital Λ b) := Finset.univ \ HC
          let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
          let eC : Fin retR.card ≃ {x // x ∈ retC} :=
            (Fintype.equivFinOfCardEq (by
              have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
              simp [h1])).symm
          let D0 := ((cleanMatrix H Λ - E • (1 : Matrix _ _ ℂ)).submatrix
            (fun i => (eR i).1) (fun j => (eC j).1)).det
          0 < ‖D0‖ ∧
          (Λ.card : ℝ) * φ - err1d L * (Λ.card : ℝ) ≤ Real.log ‖D0‖)) := by
    filter_upwards [eventually_ge_atTop 1, hN_ge_one, hc1_ev, hactive_card_le, herrUp_ev, h1d_ev]
      with L h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3.1, h4, h5, h6⟩
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hgood_ev
  set C_m : ℝ := ((2 * b * r0 : ℕ) : ℝ) / c1
  let errLow_seq : ℕ → ℝ := fun L => |err1d L| + C_m * (|Real.log (ε L)| / (L : ℝ))
  have herrLow_tend : Tendsto errLow_seq atTop (nhds 0) := by
    have h1 : Tendsto (fun L => |err1d L|) atTop (nhds 0) := by
      simpa [Function.comp_def] using (continuous_abs.tendsto 0).comp herr1d_tend
    have h2 : Tendsto (fun L => C_m * (|Real.log (ε L)| / (L : ℝ))) atTop (nhds 0) := by
      have h := hAmp.const_mul C_m; rwa [mul_zero] at h
    have h12 := h1.add h2
    rwa [add_zero] at h12
  have hmatch_tend : Tendsto (fun L : ℕ => C_m * (L : ℝ)⁻¹) atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C_m
    rwa [mul_zero] at h
  refine gaussian_borel_cantelli_as_limit Pmeas N activePairs ξ hdis
    (fun L sample => (X L sample - E • (1 : Matrix _ _ ℂ)).det) φ c1 C_deg
    errUp errLow_seq (fun L => C_m * (L : ℝ)⁻¹) L0
    hc1_pos hCdeg_pos herrUp_tend herrLow_tend hmatch_tend
    (fun L hL => ⟨(hL0 L hL).2.1, (hL0 L hL).2.2.1⟩)
    (fun L hL => (hL0 L hL).2.2.2.1)
    (fun L hL sample htr hnz => (hL0 L hL).2.2.2.2.1 (fun e => ξ L e sample) htr hnz) ?_
  intro L hL
  obtain ⟨hL1, hN1, hc1L, hactL, hUpL, ⟨HR, HC, hcard, eMatch, hHR_le, hMatch_end, hD0_pos, hD0_lb⟩⟩ := hL0 L hL
  have hMatch_act : ∀ u : {u // u ∈ HR},
      ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2)) ∈ activePairs L :=
    fun u => hend_sub_active L (hMatch_end u)
  have hextr := matching_coeff_extraction_general H E (intervalCells a0 b0 cl cr L) (activePairs L) HR HC hcard
    eMatch hMatch_act (ε L)
  set matchedEdges : Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b)) :=
    Finset.univ.image fun u : {u // u ∈ HR} => ((u.1.1.1, u.1.2), ((eMatch u).1.1.1, (eMatch u).1.2))
  set unmatchedEdges := activePairs L \ matchedEdges
  let eM : Fin matchedEdges.card ≃ {e // e ∈ matchedEdges} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eU : Fin unmatchedEdges.card ≃ {e // e ∈ unmatchedEdges} := (Fintype.equivFinOfCardEq (by simp)).symm
  let evalMat : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) →
      Matrix (Orbital (intervalCells a0 b0 cl cr L) b) (Orbital (intervalCells a0 b0 cl cr L) b) ℂ :=
    fun z => perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) (fun edge =>
      if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
      else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
      else 0)
  let Ppoly : (Fin matchedEdges.card ⊕ Fin unmatchedEdges.card → ℂ) → ℂ :=
    fun z => (evalMat z - E • (1 : Matrix _ _ ℂ)).det
  let Qpoly : (Fin unmatchedEdges.card → ℂ) → ℂ := fun u =>
    ∑ s : Finset (Fin matchedEdges.card),
      ((-1 : ℂ) ^ (matchedEdges.card - s.card)) *
        Ppoly (Sum.elim (fun i => if i ∈ s then (1 : ℂ) else 0) u)
  rcases hextr with ⟨hm_card, hP_ma, hQ_ma, hQ0_norm⟩
  have hmatch_sub : matchedEdges ⊆ activePairs L := by
    intro edge hedge; rcases Finset.mem_image.mp hedge with ⟨u, _, rfl⟩; exact hMatch_act u
  let eSplit : Fin matchedEdges.card ⊕ Fin unmatchedEdges.card ≃ {e // e ∈ activePairs L} :=
    finsetSplitEquiv hmatch_sub eM eU
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNposR : (0 : ℝ) < (N L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHR_ratio : (HR.card : ℝ) / (N L : ℝ) ≤ C_m * (L : ℝ)⁻¹ := by
    have hHR_cast : (HR.card : ℝ) ≤ ((2 * b * r0 : ℕ) : ℝ) := Nat.cast_le.mpr hHR_le
    calc (HR.card : ℝ) / (N L : ℝ) ≤ ((2 * b * r0 : ℕ) : ℝ) / (c1 * (L : ℝ)) :=
          div_le_div₀ (by positivity) hHR_cast (mul_pos hc1_pos hLposR) hc1L
      _ = C_m * (L : ℝ)⁻¹ := by dsimp only [C_m]; ring
  set retR : Finset (Orbital (intervalCells a0 b0 cl cr L) b) := Finset.univ \ HR
  set retC : Finset (Orbital (intervalCells a0 b0 cl cr L) b) := Finset.univ \ HC
  let eR : Fin retR.card ≃ {x // x ∈ retR} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eC : Fin retR.card ≃ {x // x ∈ retC} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : retR.card = retC.card := by simp [retR, retC, Finset.card_sdiff, hcard]
      simp [h1])).symm
  set D0 : ℂ := ((cleanMatrix H (intervalCells a0 b0 cl cr L) - E • (1 : Matrix _ _ ℂ)).submatrix
    (fun i => (eR i).1) (fun j => (eC j).1)).det
  have hQ0_norm' : ‖Qpoly 0‖ = |ε L| ^ matchedEdges.card * ‖D0‖ := hQ0_norm
  have hD0_pos' : 0 < ‖D0‖ := hD0_pos
  have hD0_lb' : (N L : ℝ) * φ - err1d L * (N L : ℝ) ≤ Real.log ‖D0‖ := hD0_lb
  refine ⟨matchedEdges.card, unmatchedEdges.card, eSplit, Ppoly, Qpoly, hP_ma, hQ_ma,
    (fun _ => rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < ‖Qpoly 0‖ := by
      rw [hQ0_norm']; exact mul_pos (pow_pos (abs_pos.mpr (hε_pos L).ne') _) hD0_pos'
    exact norm_pos_iff.mp hpos
  · intro sample
    exact congrArg (fun M => (M - E • (1 : Matrix _ _ ℂ)).det)
      (perturbedMatrix_congr_on_active H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) _ _
        (fun edge hmem => finsetSplit_reconstruct hmatch_sub eM eU (fun e => ξ L e sample) edge hmem))
  · exact (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hactL
  · have h1 := Finset.card_sdiff_add_card_eq_card hmatch_sub
    have heq : matchedEdges.card + unmatchedEdges.card = (activePairs L).card := by
      dsimp only [unmatchedEdges]; omega
    rw [heq]; exact hactL
  · rw [hm_card]; exact hHR_ratio
  · intro z hz hPz
    let zEdge : ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → ℂ := fun edge =>
      if hm : edge ∈ matchedEdges then z (Sum.inl (eM.symm ⟨edge, hm⟩))
      else if hu : edge ∈ unmatchedEdges then z (Sum.inr (eU.symm ⟨edge, hu⟩))
      else 0
    have hzEdge : ∀ edge ∈ activePairs L, ‖zEdge edge‖ ≤ T L := by
      intro edge hedge
      by_cases hm : edge ∈ matchedEdges
      · simp only [zEdge, hm, ↓reduceDIte]; exact hz _
      · have hu : edge ∈ unmatchedEdges := Finset.mem_sdiff.mpr ⟨hedge, hm⟩
        simp only [zEdge, hm, hu, ↓reduceDIte]; exact hz _
    exact hUpL zEdge hzEdge hPz
  · have hlogQ0 : Real.log ‖Qpoly 0‖ = (HR.card : ℝ) * Real.log (ε L) + Real.log ‖D0‖ := by
      rw [hQ0_norm', hm_card,
        Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr (hε_pos L).ne')) hD0_pos'.ne',
        Real.log_pow, abs_of_pos (hε_pos L)]
    rw [hlogQ0, mul_add]
    have h1 : φ - |err1d L| ≤ (N L : ℝ)⁻¹ * Real.log ‖D0‖ := by
      have hdiv := mul_le_mul_of_nonneg_left hD0_lb' (inv_nonneg.mpr hNposR.le)
      have hrew : (N L : ℝ)⁻¹ * ((N L : ℝ) * φ - err1d L * (N L : ℝ)) = φ - err1d L := by
        rw [mul_sub]
        have h1 : (N L : ℝ)⁻¹ * ((N L : ℝ) * φ) = φ := by
          rw [← mul_assoc, inv_mul_cancel₀ hNposR.ne', one_mul]
        have h2 : (N L : ℝ)⁻¹ * (err1d L * (N L : ℝ)) = err1d L := by
          rw [mul_comm (err1d L), ← mul_assoc, inv_mul_cancel₀ hNposR.ne', one_mul]
        rw [h1, h2]
      rw [hrew] at hdiv
      linarith [le_abs_self (err1d L)]
    have h2 : -C_m * (|Real.log (ε L)| / (L : ℝ)) ≤ (N L : ℝ)⁻¹ * ((HR.card : ℝ) * Real.log (ε L)) := by
      have hrew : (N L : ℝ)⁻¹ * ((HR.card : ℝ) * Real.log (ε L)) =
          ((HR.card : ℝ) / (N L : ℝ)) * Real.log (ε L) := by ring
      rw [hrew]
      have hle1 : -((HR.card : ℝ) / (N L : ℝ)) * |Real.log (ε L)| ≤
          ((HR.card : ℝ) / (N L : ℝ)) * Real.log (ε L) := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (ε L)))
          (show (0 : ℝ) ≤ (HR.card : ℝ) / (N L : ℝ) by positivity)
        linarith
      have hle2 : ((HR.card : ℝ) / (N L : ℝ)) * |Real.log (ε L)| ≤
          C_m * (L : ℝ)⁻¹ * |Real.log (ε L)| :=
        mul_le_mul_of_nonneg_right hHR_ratio (abs_nonneg _)
      have hrew2 : C_m * (L : ℝ)⁻¹ * |Real.log (ε L)| = C_m * (|Real.log (ε L)| / (L : ℝ)) := by ring
      linarith
    dsimp only [errLow_seq]; linarith

set_option maxHeartbeats 600000 in
/-- **Proof of Corollary 9.3(b)** (`cor_9_3_gaussian_disorder_one_dim`). -/
theorem cor_9_3_one_dim_proof
    (b r0 : ℕ) (a0 b0 : ℝ) (cl cr : Bool)
    (hb : 1 ≤ b) (hr0 : 1 ≤ r0) (hab : a0 < b0) :
    ∃ Mstar : ℕ,
      ∀ (M_end : ℕ), Mstar ≤ M_end →
      ∀ (H : Symbol 1 b), symbolRange H ≤ r0 →
      ∀ (isBulk : Bool) (K : ℕ), (isBulk = true → M_end ≤ K + 1) →
      ∀ (activePairs : ℕ → Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b))),
        (if isBulk then
            ∀ L : ℕ, endPairs1D a0 b0 cl cr b L M_end ⊆ activePairs L ∧
              activePairs L ⊆ activeOrbitalPairs (intervalCells a0 b0 cl cr L) b K
          else
            ∀ L : ℕ, activePairs L = endPairs1D a0 b0 cl cr b L M_end) →
      ∀ (ε : ℕ → ℝ),
        (∀ L : ℕ, 0 < ε L) →
        (if isBulk then
            Tendsto (fun L : ℕ => ε L * Real.sqrt (Real.log (L : ℝ))) atTop (nhds 0)
          else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C) →
        Tendsto (fun L : ℕ => |Real.log (ε L)| / (L : ℝ)) atTop (nhds 0) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : ℕ → ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → Ω → ℂ),
        IsGaussianDisorderEnsemble Pmeas activePairs ξ →
        let X : (L : ℕ) → Ω →
            Matrix (Orbital (intervalCells a0 b0 cl cr L) b)
              (Orbital (intervalCells a0 b0 cl cr L) b) ℂ :=
          fun L sample =>
            perturbedMatrix H (intervalCells a0 b0 cl cr L) (activePairs L) (ε L) (fun e => ξ L e sample)
        (∀ E : ℂ, ∀ᵐ sample ∂Pmeas,
          Tendsto (fun L : ℕ =>
            (((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ : EReal) *
              logAbsDetEReal (X L sample - E • (1 : Matrix _ _ ℂ)).det)
            atTop (nhds (amoebaPotentialEReal H E))) ∧
        (∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
          Tendsto (fun L : ℕ =>
            ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
              Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
            atTop (nhds (amoebaPotentialReal H E))) ∧
        (∃ μ_lim : Measure ℂ,
          IsProbabilityMeasure μ_lim ∧
          IsDistributionalLaplacianPotential b (amoebaPotentialReal H) μ_lim ∧
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  refine ⟨r0, ?_⟩
  intro M_end hMend H hH isBulk K _hK activePairs hactive ε hε_pos hε_mode hAmp Ω _ Pmeas _ ξ hdis X
  set N : ℕ → ℕ := fun L => (intervalCells a0 b0 cl cr L).card
  set T : ℕ → ℝ := gaussTruncRadius N
  obtain ⟨⟨c1, c2, hc1_pos, hc2_pos, hc1_ev⟩, hfolner⟩ :=
    intervalCells_volume_and_folner a0 b0 cl cr hab
  have hN_ub : ∀ᶠ L : ℕ in atTop, (N L : ℝ) ≤ c2 * (L : ℝ) ^ (1 : ℕ) :=
    hc1_ev.mono fun _ h => by simpa using h.2
  have hN_ge_one : ∀ᶠ L : ℕ in atTop, 1 ≤ (intervalCells a0 b0 cl cr L).card := by
    filter_upwards [hc1_ev, eventually_gt_atTop (Nat.ceil (c1⁻¹) + 1)] with L hL hLbig
    have hLge : c1⁻¹ < (L : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (by omega : Nat.ceil (c1⁻¹) < L))
    have h1 : 1 < c1 * (L : ℝ) := by
      have := mul_lt_mul_of_pos_left hLge hc1_pos
      rwa [mul_inv_cancel₀ hc1_pos.ne'] at this
    exact_mod_cast (h1.le.trans hL.1)
  have hN_lin_lb : ∀ᶠ L : ℕ in atTop, 1 ≤ N L ∧ c1 * (L : ℝ) ≤ (N L : ℝ) :=
    hN_ge_one.and (hc1_ev.mono fun _ h => h.1)
  let K_eff : ℕ := if isBulk then K else M_end
  have hactive_range : ∀ L p, p ∈ activePairs L →
      p.1.1 ∈ intervalCells a0 b0 cl cr L ∧ p.2.1 ∈ intervalCells a0 b0 cl cr L ∧ maxDistInt p.1.1 p.2.1 ≤ K_eff := by
    intro L p hp
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hactive
      rw [hactive L] at hp
      simpa [K_eff] using (endPairs1D_properties a0 b0 cl cr b L M_end).1 p hp
    · simp only [↓reduceIte] at hactive
      have hsub := (hactive L).2 hp
      simp only [activeOrbitalPairs, Finset.mem_filter, Finset.mem_product] at hsub
      exact ⟨hsub.1.1.1, hsub.1.2.1, hsub.2⟩
  have hend_sub_active : ∀ L, endPairs1D a0 b0 cl cr b L M_end ⊆ activePairs L := by
    intro L
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hactive
      rw [hactive L]
    · simp only [↓reduceIte] at hactive
      exact (hactive L).1
  let C_deg : ℝ := (b : ℝ) ^ 2 * ((2 * K_eff + 1 : ℕ) : ℝ) ^ (1 : ℕ) + 2 * ((M_end * b : ℕ) : ℝ) ^ 2 + 1
  have hCdeg_pos : 0 < C_deg := by positivity
  have hactive_card_le : ∀ᶠ L : ℕ in atTop, ((activePairs L).card : ℝ) ≤ C_deg * (N L : ℝ) := by
    filter_upwards [hN_ge_one] with L hNL
    have hN1 : (1 : ℝ) ≤ (N L : ℝ) := Nat.one_le_cast.mpr hNL
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hactive
      rw [hactive L]
      have h1 := (endPairs1D_properties a0 b0 cl cr b L M_end).2.2
      have hC_ge : 2 * ((M_end * b : ℕ) : ℝ) ^ 2 ≤ C_deg := by
        dsimp only [C_deg]
        have : (0 : ℝ) ≤ (b : ℝ) ^ 2 * ((2 * K_eff + 1 : ℕ) : ℝ) ^ (1 : ℕ) := by positivity
        linarith
      nlinarith [sq_nonneg ((M_end * b : ℕ) : ℝ)]
    · simp only [↓reduceIte] at hactive
      have h1 : ((activePairs L).card : ℝ) ≤ ((activeOrbitalPairs (intervalCells a0 b0 cl cr L) b K).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (hactive L).2)
      have h2 := card_activeOrbitalPairs_le (b := b) (intervalCells a0 b0 cl cr L) K
      have hC_ge : (b : ℝ) ^ 2 * ((2 * K + 1 : ℕ) : ℝ) ^ (1 : ℕ) ≤ C_deg := by
        dsimp only [C_deg, K_eff]
        simp only [↓reduceIte]
        have : (0 : ℝ) ≤ 2 * ((M_end * b : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      nlinarith
  have hlog_div_L : Tendsto (fun L : ℕ => Real.log (L : ℝ) / (L : ℝ)) atTop (nhds 0) := by
    simpa [Real.rpow_one] using tendsto_log_div_rpow_zero zero_lt_one
  have hTsq_div_L : Tendsto (fun L : ℕ => (T L) ^ 2 / (L : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdom : Tendsto (fun L : ℕ => 9 * (L : ℝ)⁻¹ + 20 * (Real.log (L : ℝ) / (L : ℝ))) atTop (nhds 0) := by
      have h1 := hinv.const_mul 9; rw [mul_zero] at h1
      have h2 := hlog_div_L.const_mul 20; rw [mul_zero] at h2
      have h12 := h1.add h2; rwa [add_zero] at h12
    refine squeeze_zero' (Eventually.of_forall fun L => div_nonneg (sq_nonneg _) (Nat.cast_nonneg L))
      ?_ hdom
    filter_upwards [gaussTruncRadius_bounds_ev N hc2_pos hN_ub, eventually_gt_atTop 0] with L ⟨hsq, _⟩ hLpos
    have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
    have hdiv := div_le_div_of_nonneg_right hsq hLposR.le
    refine hdiv.trans_eq ?_
    norm_num; ring
  have hpert_small :
      if isBulk then
        Tendsto (fun L => ε L * T L) atTop (nhds 0)
      else
        (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
        Tendsto (fun L =>
          ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
            ((intervalCells a0 b0 cl cr L).card : ℝ)) * (1 + Real.log (1 + T L)))
          atTop (nhds 0) := by
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode ⊢
      refine ⟨hε_mode, ?_⟩
      have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hdom : Tendsto (fun L : ℕ =>
          (2 * (M_end : ℝ) / c1) * ((L : ℝ)⁻¹ + (T L) ^ 2 / (L : ℝ))) atTop (nhds 0) := by
        have h12 := hinv.add hTsq_div_L; rw [add_zero] at h12
        have h := h12.const_mul (2 * (M_end : ℝ) / c1); rwa [mul_zero] at h
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards with L
        have hT1 := gaussTruncRadius_ge_one N L
        have hlog : 0 ≤ 1 + Real.log (1 + T L) := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + T L)]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlog
      · filter_upwards [hc1_ev, eventually_gt_atTop 0] with L hL hLpos
        simp only [Bool.false_eq_true, ↓reduceIte] at hactive
        rw [hactive L]
        have hcard_le := (endPairs1D_properties a0 b0 cl cr b L M_end).2.1
        have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
        have hratio : (((endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.1.1) ∪
            (endPairs1D a0 b0 cl cr b L M_end).image (fun p => p.2.1)).card : ℝ) / (N L : ℝ) ≤
            (2 * (M_end : ℝ) / c1) * (L : ℝ)⁻¹ := by
          calc _ ≤ (2 * (M_end : ℝ)) / (c1 * (L : ℝ)) :=
                div_le_div₀ (by positivity) hcard_le (mul_pos hc1_pos hLposR) hL.1
            _ = (2 * (M_end : ℝ) / c1) * (L : ℝ)⁻¹ := by ring
        have hT1 := gaussTruncRadius_ge_one N L
        have hlog_le : 1 + Real.log (1 + T L) ≤ 1 + (T L) ^ 2 := by
          have h1 : Real.log (1 + T L) ≤ T L := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + T L by linarith)]
          nlinarith
        have hlog_nn : 0 ≤ 1 + Real.log (1 + T L) := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + T L)]
        calc _ ≤ ((2 * (M_end : ℝ) / c1) * (L : ℝ)⁻¹) * (1 + (T L) ^ 2) :=
              mul_le_mul hratio hlog_le hlog_nn (by positivity)
          _ = (2 * (M_end : ℝ) / c1) * ((L : ℝ)⁻¹ + (T L) ^ 2 / (L : ℝ)) := by ring
    · simp only [↓reduceIte] at hε_mode ⊢
      exact (tendsto_eps_mul_gaussTruncRadius_zero N hc2_pos hN_ub ε hε_pos hε_mode).2
  have hae_trunc : ∀ᵐ sample ∂Pmeas, ∀ᶠ L : ℕ in atTop,
      ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ T L :=
    ae_eventually_truncated Pmeas N activePairs ξ hdis hc1_pos hCdeg_pos hN_lin_lb hactive_card_le
  have hfixed_conv := fun E S c hS hc_ne hexp hzero =>
    fixed_energy_gaussian_one_dim b r0 a0 b0 cl cr hb hr0 hab M_end hMend H hH isBulk K
      activePairs hactive_range hend_sub_active ε hε_pos hAmp Pmeas ξ hdis hCdeg_pos
      hactive_card_le hpert_small E S c hS hc_ne hexp hzero
  -- Part 1: Every fixed `E : ℂ` in `EReal`
  have hEveryE : ∀ E : ℂ, ∀ᵐ sample ∂Pmeas,
      Tendsto (fun L : ℕ =>
        (((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ : EReal) *
          logAbsDetEReal (X L sample - E • (1 : Matrix _ _ ℂ)).det)
        atTop (nhds (amoebaPotentialEReal H E)) := by
    intro E
    obtain ⟨S, c, hc_ne, _, _, hexp⟩ := charPolySymbol_laurent_expansion H E
    by_cases hcase : S = ∅ ∨
        (0 : Fin 1 → ℝ) ∉ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ))
    · filter_upwards [hae_trunc] with sample htr
      dsimp only [X]
      exact tendsto_neg_infty_of_empty_or_not_convexHull le_rfl hb H E K_eff S c hc_ne hexp hcase
        (intervalCells a0 b0 cl cr) hN_ge_one hfolner activePairs hactive_range
        isBulk ε T hε_pos (gaussTruncRadius_ge_one N) hpert_small (fun L e => ξ L e sample) htr
    · push Not at hcase
      rcases hcase with ⟨hSne, hzero⟩
      have hphi_eq := amoebaPotentialEReal_eq_coe_of_convexHull H E S c hSne hc_ne hexp hzero
      filter_upwards [hfixed_conv E S c hSne hc_ne hexp hzero] with sample ⟨hD, htend⟩
      rw [hphi_eq]
      exact tendsto_ereal_of_tendsto_real N (fun L => (X L sample - E • (1 : Matrix _ _ ℂ)).det)
        (amoebaPotentialReal H E) hD htend
  -- Part 2: Planar-a.e. `E` via Fubini
  have hPlanar : ∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ =>
        ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
          Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
        atTop (nhds (amoebaPotentialReal H E)) := by
    have hae_E : ∀ᵐ E : ℂ ∂(volume : Measure ℂ), constCoeffCharPoly H E ≠ 0 := by
      have hmeas0 : (volume : Measure ℂ) {E : ℂ | constCoeffCharPoly H E = 0} = 0 :=
        (constCoeffCharPoly_zeros_finite H).measure_zero volume
      exact ae_iff.mpr (by simpa using hmeas0)
    have hX_meas : ∀ L i j, Measurable (fun sample => X L sample i j) := by
      intro L i j
      unfold X perturbedMatrix
      simp only [Matrix.of_apply]
      by_cases hmem : ((i.1.1, i.2), (j.1.1, j.2)) ∈ activePairs L
      · simp only [hmem, ↓reduceIte]
        exact measurable_const.add (measurable_const.mul
          (gaussian_entry_properties Pmeas (ξ L _) (hdis.2 L _ hmem)).1)
      · simp only [hmem, ↓reduceIte, add_zero]; exact measurable_const
    refine fubini_fixedE_to_ae_omega_ae_E Pmeas N X hX_meas
      (amoebaPotentialReal H) (measurable_amoebaPotentialReal H) ?_
    filter_upwards [hae_E] with E hE
    obtain ⟨S, c, hc_ne, hc_out, hc0, hexp⟩ := charPolySymbol_laurent_expansion H E
    have h0S : (0 : Fin 1 → ℤ) ∈ S := by
      by_contra hnot; exact hE (hc0 ▸ hc_out 0 hnot)
    have hzero : (0 : Fin 1 → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) := by
      apply subset_convexHull
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, h0S, ?_⟩)
      ext j; simp [siteToReal]
    filter_upwards [hfixed_conv E S c ⟨0, h0S⟩ hc_ne hexp hzero] with sample hs
    exact hs.2
  -- Part 3: Weak spectral law via Schur–Frobenius second-moment bound on `hae_trunc`
  refine ⟨hEveryE, hPlanar, ?_⟩
  have hpert_moment_zero :
      Tendsto (fun L : ℕ => ((activePairs L).card : ℝ) / ((b * N L : ℕ) : ℝ) * (ε L * T L) ^ 2)
        atTop (nhds 0) := by
    cases isBulk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode hactive
      rcases hε_mode with ⟨C_ε, hCε⟩
      set C_ε' : ℝ := max 0 C_ε
      have hdom : Tendsto (fun L : ℕ =>
          ((2 * ((M_end * b : ℕ) : ℝ) ^ 2 / ((b : ℝ) * c1)) * C_ε' ^ 2) * ((T L) ^ 2 / (L : ℝ)))
          atTop (nhds 0) := by
        have h := hTsq_div_L.const_mul ((2 * ((M_end * b : ℕ) : ℝ) ^ 2 / ((b : ℝ) * c1)) * C_ε' ^ 2)
        rwa [mul_zero] at h
      refine squeeze_zero'
        (Eventually.of_forall fun _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
        ?_ hdom
      filter_upwards [hc1_ev, eventually_gt_atTop 0] with L hL hLpos
      rw [hactive L]
      have hact_le := (endPairs1D_properties a0 b0 cl cr b L M_end).2.2
      have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hratio : ((endPairs1D a0 b0 cl cr b L M_end).card : ℝ) / ((b * N L : ℕ) : ℝ) ≤
          (2 * ((M_end * b : ℕ) : ℝ) ^ 2 / ((b : ℝ) * c1)) * (L : ℝ)⁻¹ := by
        rw [Nat.cast_mul]
        calc _ ≤ (2 * ((M_end * b : ℕ) : ℝ) ^ 2) / ((b : ℝ) * (c1 * (L : ℝ))) :=
              div_le_div₀ (by positivity) hact_le (by positivity) (mul_le_mul_of_nonneg_left hL.1 hb_pos.le)
          _ = (2 * ((M_end * b : ℕ) : ℝ) ^ 2 / ((b : ℝ) * c1)) * (L : ℝ)⁻¹ := by ring
      have hε_sq : (ε L * T L) ^ 2 ≤ C_ε' ^ 2 * (T L) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hε_pos L).le ((hCε L).trans (le_max_right _ _)) 2) (sq_nonneg _)
      calc _ ≤ ((2 * ((M_end * b : ℕ) : ℝ) ^ 2 / ((b : ℝ) * c1)) * (L : ℝ)⁻¹) * (C_ε' ^ 2 * (T L) ^ 2) :=
            mul_le_mul hratio hε_sq (sq_nonneg _) (by positivity)
        _ = ((2 * ((M_end * b : ℕ) : ℝ) ^ 2 / ((b : ℝ) * c1)) * C_ε' ^ 2) * ((T L) ^ 2 / (L : ℝ)) := by ring
    · simp only [↓reduceIte] at hε_mode
      have hεT := (tendsto_eps_mul_gaussTruncRadius_zero N hc2_pos hN_ub ε hε_pos hε_mode).2
      have hdom : Tendsto (fun L : ℕ => C_deg * (ε L * T L) ^ 2) atTop (nhds 0) := by
        have hsq : Tendsto (fun L : ℕ => (ε L * T L) ^ 2) atTop (nhds 0) := by
          have h := hεT.pow 2
          rwa [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
        have h := hsq.const_mul C_deg
        rwa [mul_zero] at h
      refine squeeze_zero'
        (Eventually.of_forall fun _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
        ?_ hdom
      filter_upwards [hN_ge_one, hactive_card_le] with L hNL hactL
      have hNpos : (0 : ℝ) < (N L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNL)
      have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
      have hratio : ((activePairs L).card : ℝ) / ((b * N L : ℕ) : ℝ) ≤ C_deg := by
        rw [Nat.cast_mul, div_le_iff₀ (mul_pos hb_pos hNpos)]
        nlinarith [hNpos]
      exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hmoment_of_trunc : ∀ sample : Ω,
      (∀ᶠ L : ℕ in atTop, ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ T L) →
      ∃ C2 : ℝ, ∀ᶠ L : ℕ in atTop,
        ((b * N L : ℕ) : ℝ)⁻¹ * ((X L sample).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ C2 := by
    intro sample htr
    let C_H : ℝ := ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ ^ 2
    refine ⟨2 * C_H + 2, ?_⟩
    have hsmall : ∀ᶠ L : ℕ in atTop,
        ((activePairs L).card : ℝ) / ((b * N L : ℕ) : ℝ) * (ε L * T L) ^ 2 ≤ 1 :=
      (hpert_moment_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
    filter_upwards [hN_ge_one, htr, hsmall] with L hNL htrL hsmL
    have hsf := schur_frobenius_second_moment_le hb H (intervalCells a0 b0 cl cr L) hNL (activePairs L)
      (ε L) (T L) (hε_pos L).le (by linarith [gaussTruncRadius_ge_one N L])
      (fun e => ξ L e sample) htrL
    dsimp only [X] at hsf ⊢
    linarith
  have hgood_sample : ∀ᵐ sample ∂Pmeas,
      (∀ᶠ L : ℕ in atTop, ∀ e ∈ activePairs L, ‖ξ L e sample‖ ≤ T L) ∧
      (∀ᵐ E : ℂ ∂(volume : Measure ℂ),
        Tendsto (fun L : ℕ =>
          ((intervalCells a0 b0 cl cr L).card : ℝ)⁻¹ *
            Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
          atTop (nhds (amoebaPotentialReal H E))) :=
    hae_trunc.and hPlanar
  obtain ⟨sample0, htr0, hplan0⟩ := hgood_sample.exists
  have hcard : ∀ L, Fintype.card (Orbital (intervalCells a0 b0 cl cr L) b) = b * N L := fun L => by
    simp [Orbital, N, mul_comm]
  obtain ⟨μ_lim, hμ_prob, hμ_lap, _⟩ :=
    deterministic_potential_to_weak_spectral_law hb N hcard hN_ge_one
      (fun L => X L sample0) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment_of_trunc sample0 htr0) hplan0
  refine ⟨μ_lim, hμ_prob, hμ_lap, ?_⟩
  filter_upwards [hgood_sample] with sample ⟨htr, hplan⟩
  obtain ⟨μ_s, hμs_prob, hμs_lap, hμs_weak⟩ :=
    deterministic_potential_to_weak_spectral_law hb N hcard hN_ge_one
      (fun L => X L sample) (amoebaPotentialReal H) (measurable_amoebaPotentialReal H)
      (hmoment_of_trunc sample htr) hplan
  have heq : μ_s = μ_lim :=
    @unique_measure_of_distributionalLaplacian b (amoebaPotentialReal H) μ_s μ_lim hμs_prob hμ_prob
      hμs_lap hμ_lap
  rwa [← heq]

end AmoebaRonkin.Pipeline.WP10c_Cor93
end
