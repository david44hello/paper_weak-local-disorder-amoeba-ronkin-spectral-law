/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Foundations.GreenLaplacian

/-! # WP9a: Section 8 Passage from Potential Convergence to Weak Spectral Law

Proves the deterministic and probabilistic passage from planar-a.e. convergence of normalized
log-determinants `N_L⁻¹ log |det(X_L - E I)| → φ(E)` plus a uniform second-moment bound on
eigenvalues `(b N_L)⁻¹ ∑ |λ_j|^2 ≤ C_2` to:
1. Uniform local `L^2` (hence `L^1_loc`) convergence on every compact disk `𝒟 ⊂ ℂ`.
2. Distributional convergence against all `ψ ∈ C_c^∞(ℂ, ℝ)` via `integral_log_sub_laplacian`.
3. Tightness + Prokhorov + Riesz–Markov–Kakutani + `C_c^∞` density yielding a unique Borel
   probability measure `μ_lim` satisfying `IsDistributionalLaplacianPotential b φ μ_lim` and
   `WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X_L)) μ_lim`.

Works identically for bounded ensembles (Theorem 1 & Corollary 9.2) and Gaussian ensembles
(Corollary 9.3, where Schur–Frobenius gives the uniform second-moment bound). -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv

open Matrix Finset Filter MeasureTheory Laplacian
open scoped Topology ContDiff ENNReal

section Helpers

open scoped NNReal Convolution CompactlySupported
open AmoebaRonkin.Foundations.GreenLaplacian

/-! ### 1. Smooth bump-convolution approximation and distributional Laplacian uniqueness -/

private def bumpSeq (n : ℕ) : ContDiffBump (0 : ℂ) where
  rIn := ((n : ℝ) + 2)⁻¹
  rOut := ((n : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := inv_strictAnti₀ (by positivity) (by linarith)

private lemma bumpSeq_rOut_tendsto :
    Tendsto (fun n : ℕ => (bumpSeq n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private lemma unique_measure_of_distributionalLaplacian_aux {b : ℕ} {φ : ℂ → ℝ}
    {μ₁ μ₂ : Measure ℂ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsDistributionalLaplacianPotential b φ μ₁)
    (h₂ : IsDistributionalLaplacianPotential b φ μ₂) :
    μ₁ = μ₂ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let ψ : ℕ → ℂ → ℝ := fun n =>
    ((bumpSeq n).normed (volume : Measure ℂ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℂ)]
      (f : ℂ → ℝ))
  have hψ_smooth (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    ((bumpSeq n).hasCompactSupport_normed (μ := (volume : Measure ℂ))).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (bumpSeq n).contDiff_normed f.continuous.locallyIntegrable
  have hψ_supp (n : ℕ) : HasCompactSupport (ψ n) :=
    ((bumpSeq n).hasCompactSupport_normed (μ := (volume : Measure ℂ))).convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) f.hasCompactSupport
  have hψ_tendsto (z : ℂ) : Tendsto (fun n : ℕ => ψ n z) atTop (𝓝 (f z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous bumpSeq_rOut_tendsto f.continuous z
  have hψ_bound (n : ℕ) (z : ℂ) : ‖ψ n z‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
    have h_int : Integrable (fun t : ℂ =>
        (bumpSeq n).normed (volume : Measure ℂ) t * ‖f.toBoundedContinuousFunction‖)
        (volume : Measure ℂ) :=
      ((bumpSeq n).integrable_normed (μ := (volume : Measure ℂ))).mul_const _
    calc
      ‖ψ n z‖ = ‖∫ t : ℂ, (bumpSeq n).normed (volume : Measure ℂ) t • f (z - t)‖ := rfl
      _ ≤ ∫ t : ℂ, (bumpSeq n).normed (volume : Measure ℂ) t * ‖f.toBoundedContinuousFunction‖ := by
        refine norm_integral_le_of_norm_le h_int (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg ((bumpSeq n).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left
          (f.toBoundedContinuousFunction.norm_coe_le_norm (z - t))
          ((bumpSeq n).nonneg_normed t)
      _ = (∫ t : ℂ, (bumpSeq n).normed (volume : Measure ℂ) t) *
            ‖f.toBoundedContinuousFunction‖ := integral_mul_const _ _
      _ = ‖f.toBoundedContinuousFunction‖ := by
        rw [(bumpSeq n).integral_normed (μ := (volume : Measure ℂ)), one_mul]
  have h_dom (μ : Measure ℂ) [IsProbabilityMeasure μ] :
      Tendsto (fun n : ℕ => ∫ z : ℂ, ψ n z ∂μ) atTop (𝓝 (∫ z : ℂ, f z ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun _ : ℂ => ‖f.toBoundedContinuousFunction‖)
      (fun n => (hψ_smooth n).continuous.aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall (hψ_bound n))
      (Eventually.of_forall hψ_tendsto)
  have heq (n : ℕ) : ∫ z : ℂ, ψ n z ∂μ₁ = ∫ z : ℂ, ψ n z ∂μ₂ :=
    (h₁.2 (ψ n) (hψ_smooth n) (hψ_supp n)).trans (h₂.2 (ψ n) (hψ_smooth n) (hψ_supp n)).symm
  have ht₁ := h_dom μ₁
  simp_rw [heq] at ht₁
  exact tendsto_nhds_unique ht₁ (h_dom μ₂)

/-! ### 2. Empirical spectral measure, characteristic polynomial roots, and multiset sums -/

private lemma multiset_dirac_sum_univ (s : Multiset ℂ) :
    (s.map Measure.dirac).sum Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp [ih, add_comm]

private lemma integrable_multiset_dirac_sum (s : Multiset ℂ) (g : ℂ → ℝ) :
    Integrable g (s.map Measure.dirac).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact integrable_add_measure.mpr ⟨integrable_dirac (by simp), ih⟩

private lemma integral_multiset_dirac_sum (s : Multiset ℂ) (g : ℂ → ℝ) :
    ∫ z, g z ∂(s.map Measure.dirac).sum = (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_multiset_dirac_sum t g),
      integral_dirac, ih]

private lemma charpoly_roots_card {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) :
    A.charpoly.roots.card = Fintype.card κ := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, A.charpoly_natDegree_eq_dim]

private lemma empiricalSpectralMeasure_isProbability {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 1 ≤ Fintype.card κ) (A : Matrix κ κ ℂ) :
    IsProbabilityMeasure (empiricalSpectralMeasure A) := by
  refine ⟨?_⟩
  simp only [empiricalSpectralMeasure, Measure.smul_apply, smul_eq_mul,
    multiset_dirac_sum_univ, charpoly_roots_card]
  have hne0 : (Fintype.card κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

private lemma integral_empiricalSpectralMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (g : ℂ → ℝ) :
    ∫ z, g z ∂(empiricalSpectralMeasure A) =
      (Fintype.card κ : ℝ)⁻¹ * (A.charpoly.roots.map g).sum := by
  simp only [empiricalSpectralMeasure, integral_smul_measure, smul_eq_mul,
    integral_multiset_dirac_sum, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma multiset_norm_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map (fun z : ℂ => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma real_log_multiset_prod (s : Multiset ℝ) (hs : ∀ x ∈ s, x ≠ 0) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    have ht_ne : ∀ x ∈ t, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have ht_prod : t.prod ≠ 0 := by
      intro h0
      rcases Multiset.prod_eq_zero_iff.mp h0 with hmem
      exact ht_ne 0 hmem rfl
    rw [Real.log_mul ha ht_prod, ih ht_ne]

private lemma norm_det_sub_smul_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (E : ℂ) :
    ‖(A - E • (1 : Matrix κ κ ℂ)).det‖ = (A.charpoly.roots.map (fun a : ℂ => ‖E - a‖)).prod := by
  have hmat : A - E • (1 : Matrix κ κ ℂ) = -(Matrix.scalar κ E - A) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, sub_eq_add_neg, add_comm]
  rw [hmat, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← Matrix.eval_charpoly,
    (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic E,
    multiset_norm_prod, Multiset.map_map]
  rfl

private lemma ae_log_norm_det_eq_roots_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) :
    ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Real.log ‖(A - E • (1 : Matrix κ κ ℂ)).det‖ =
        (A.charpoly.roots.map (fun a : ℂ => Real.log ‖E - a‖)).sum := by
  have hae : ∀ᵐ E : ℂ ∂(volume : Measure ℂ), E ∉ (A.charpoly.roots.toFinset : Set ℂ) := by
    rw [ae_iff]
    have hset : {E : ℂ | ¬ E ∉ (A.charpoly.roots.toFinset : Set ℂ)} =
        (A.charpoly.roots.toFinset : Set ℂ) := by
      ext E
      simp
    rw [hset]
    exact A.charpoly.roots.toFinset.finite_toSet.countable.measure_zero (volume : Measure ℂ)
  filter_upwards [hae] with E hE
  rw [norm_det_sub_smul_one]
  rw [real_log_multiset_prod]
  · rw [Multiset.map_map]; rfl
  · intro x hx
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    apply norm_ne_zero_iff.mpr
    intro hsub
    apply hE
    rw [sub_eq_zero] at hsub
    subst hsub
    exact Multiset.mem_toFinset.mpr ha

private lemma integrable_multiset_sum {α : Type*} (s : Multiset α) (g : α → ℂ → ℝ)
    (μ : Measure ℂ) (hg : ∀ a ∈ s, Integrable (g a) μ) :
    Integrable (fun E => (s.map (fun a => g a E)).sum) μ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hg a (Multiset.mem_cons_self a t)).add
      (ih (fun b hb => hg b (Multiset.mem_cons_of_mem hb)))

private lemma integral_multiset_sum {α : Type*} (s : Multiset α) (g : α → ℂ → ℝ)
    (μ : Measure ℂ) (hg : ∀ a ∈ s, Integrable (g a) μ) :
    ∫ E, (s.map (fun a => g a E)).sum ∂μ = (s.map (fun a => ∫ E, g a E ∂μ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add (hg a (Multiset.mem_cons_self a t))
      (integrable_multiset_sum t g μ (fun b hb => hg b (Multiset.mem_cons_of_mem hb))),
      ih (fun b hb => hg b (Multiset.mem_cons_of_mem hb))]

private lemma multiset_sum_map_const_add_mul (r : Multiset ℂ) (C₁ C₂ : ℝ) :
    (r.map (fun a : ℂ => C₁ + C₂ * ‖a‖ ^ 2)).sum =
      (r.card : ℝ) * C₁ + C₂ * (r.map (fun a : ℂ => ‖a‖ ^ 2)).sum := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp [ih]
    ring

/-! ### 3. Local `L^2` bounds for `log ‖E - a‖` and uniform integrability -/

private lemma log_sq_le {t : ℝ} (ht : 0 < t) : (Real.log t) ^ 2 ≤ 8 * (t + t⁻¹) := by
  let u := Real.sqrt t
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have hu_sq : u ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log t = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]
    ring
  have hu_ub := Real.log_le_sub_one_of_pos hu
  have hu_lb := Real.one_sub_inv_le_log_of_pos hu
  have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu
  have h1 : -(u + u⁻¹) ≤ Real.log u := by linarith
  have h2 : Real.log u ≤ u + u⁻¹ := by linarith
  have hsq_u : (Real.log u) ^ 2 ≤ (u + u⁻¹) ^ 2 := by nlinarith
  have h_amgm : (u + u⁻¹) ^ 2 ≤ 2 * (u ^ 2 + (u⁻¹) ^ 2) := by
    nlinarith [sq_nonneg (u - u⁻¹)]
  have hinv_sq : (u⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hu_sq]
  rw [hlog]
  nlinarith

private lemma log_norm_sq_integrableOn_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => (Real.log ‖z‖) ^ 2) (Metric.ball 0 R) := by
  apply integrableOn_ball_of_norm_le_rpow (C := 8 * (R ^ 2 + 1)) (α := 1)
    (by norm_num : 1 ≤ Module.finrank ℝ ℂ) (by norm_num : (1 : ℝ) < Module.finrank ℝ ℂ)
  · filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg_one]
    by_cases he : z = 0
    · simp [he]
    · have hp : 0 < ‖z‖ := norm_pos_iff.mpr he
      have hr : ‖z‖ < R := by simpa using hz
      calc
        (Real.log ‖z‖) ^ 2 ≤ 8 * (‖z‖ + ‖z‖⁻¹) := log_sq_le hp
        _ ≤ 8 * (R ^ 2 + 1) * ‖z‖⁻¹ := by
          rw [← div_eq_mul_inv]
          apply (le_div_iff₀ hp).mpr
          have hmul : 8 * (‖z‖ + ‖z‖⁻¹) * ‖z‖ = 8 * (‖z‖ ^ 2 + 1) := by field_simp
          rw [hmul]
          nlinarith
  · exact ((Real.measurable_log.comp continuous_norm.measurable).pow_const 2).aestronglyMeasurable

private lemma log_sub_sq_integrableOn_ball (R : ℝ) (a : ℂ) :
    IntegrableOn (fun E : ℂ => (Real.log ‖E - a‖) ^ 2) (Metric.ball 0 R) := by
  let R' : ℝ := |R| + ‖a‖ + 1
  let bound : ℂ → ℝ := fun E =>
    (Metric.ball (0 : ℂ) R').indicator (fun w => (Real.log ‖w‖) ^ 2) (E - a)
  have hbound : Integrable bound (volume : Measure ℂ) :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (log_norm_sq_integrableOn_ball R')).comp_sub_right a
  apply (integrable_indicator_iff measurableSet_ball).mp
  refine hbound.mono' ?_ (Eventually.of_forall fun E => ?_)
  · exact (((Real.measurable_log.comp
      (continuous_id.sub continuous_const).norm.measurable).pow_const 2).indicator
        measurableSet_ball).aestronglyMeasurable
  · by_cases hE : E ∈ Metric.ball (0 : ℂ) R
    · have hEr : ‖E‖ < R := by simpa using hE
      have hEa : E - a ∈ Metric.ball (0 : ℂ) R' := by
        simp only [Metric.mem_ball, dist_zero_right, R']
        have h1 : ‖E - a‖ ≤ ‖E‖ + ‖a‖ := norm_sub_le E a
        have h2 : R ≤ |R| := le_abs_self R
        linarith
      simp only [bound, Set.indicator_of_mem hE, Set.indicator_of_mem hEa]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    · simp only [bound, Set.indicator_of_notMem hE, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

private lemma setIntegral_log_sub_sq_le {R : ℝ} (hR : 0 < R) (a : ℂ) :
    ∫ E in Metric.ball (0 : ℂ) R, (Real.log ‖E - a‖) ^ 2 ≤
      (∫ w in Metric.ball (0 : ℂ) (R + max (2 * R) 2), (Real.log ‖w‖) ^ 2) +
        (4 * (volume : Measure ℂ).real (Metric.ball (0 : ℂ) R)) * ‖a‖ ^ 2 := by
  let MR : ℝ := max (2 * R) 2
  have hC1_nonneg : 0 ≤ ∫ w in Metric.ball (0 : ℂ) (R + MR), (Real.log ‖w‖) ^ 2 :=
    setIntegral_nonneg measurableSet_ball (fun _ _ => sq_nonneg _)
  have hC2_nonneg : 0 ≤ (4 * (volume : Measure ℂ).real (Metric.ball (0 : ℂ) R)) * ‖a‖ ^ 2 := by
    positivity
  by_cases ha : ‖a‖ ≤ MR
  · have hstep : ∫ E in Metric.ball (0 : ℂ) R, (Real.log ‖E - a‖) ^ 2 ≤
        ∫ w in Metric.ball (0 : ℂ) (R + MR), (Real.log ‖w‖) ^ 2 := by
      rw [← integral_indicator measurableSet_ball,
        ← integral_add_right_eq_self
          ((Metric.ball (0 : ℂ) R).indicator (fun E : ℂ => (Real.log ‖E - a‖) ^ 2)) a,
        ← integral_indicator measurableSet_ball]
      refine integral_mono
        (((integrable_indicator_iff measurableSet_ball).mpr
          (log_sub_sq_integrableOn_ball R a)).comp_add_right a)
        ((integrable_indicator_iff measurableSet_ball).mpr
          (log_norm_sq_integrableOn_ball (R + MR)))
        (fun w => ?_)
      by_cases hw : w + a ∈ Metric.ball (0 : ℂ) R
      · have hwr : ‖w + a‖ < R := by simpa using hw
        have hw' : w ∈ Metric.ball (0 : ℂ) (R + MR) := by
          simp only [Metric.mem_ball, dist_zero_right]
          have h1 : ‖w‖ ≤ ‖w + a‖ + ‖a‖ := by
            simpa [add_sub_cancel_right] using norm_sub_le (w + a) a
          linarith
        simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw', add_sub_cancel_right]
      · simp only [Set.indicator_of_notMem hw]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) w
    linarith
  · have ha' : MR < ‖a‖ := lt_of_not_ge ha
    have ha2R : 2 * R < ‖a‖ := lt_of_le_of_lt (le_max_left _ _) ha'
    have ha2 : 2 < ‖a‖ := lt_of_le_of_lt (le_max_right _ _) ha'
    have hstep : ∫ E in Metric.ball (0 : ℂ) R, (Real.log ‖E - a‖) ^ 2 ≤
        (4 * (volume : Measure ℂ).real (Metric.ball (0 : ℂ) R)) * ‖a‖ ^ 2 := by
      calc
        ∫ E in Metric.ball (0 : ℂ) R, (Real.log ‖E - a‖) ^ 2 ≤
            ∫ _ in Metric.ball (0 : ℂ) R, (4 * ‖a‖ ^ 2) := by
          refine setIntegral_mono_on (log_sub_sq_integrableOn_ball R a)
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball (fun E hE => ?_)
          have hEr : ‖E‖ < R := by simpa using hE
          have htri1 : ‖a‖ ≤ ‖E - a‖ + ‖E‖ := by
            calc ‖a‖ = ‖(a - E) + E‖ := by rw [sub_add_cancel]
              _ ≤ ‖a - E‖ + ‖E‖ := norm_add_le _ _
              _ = ‖E - a‖ + ‖E‖ := by rw [norm_sub_rev]
          have htri2 : ‖E - a‖ ≤ ‖E‖ + ‖a‖ := norm_sub_le E a
          have hgt1 : 1 < ‖E - a‖ := by linarith
          have hlog_nonneg : 0 ≤ Real.log ‖E - a‖ := Real.log_nonneg hgt1.le
          have hlog_le : Real.log ‖E - a‖ ≤ 2 * ‖a‖ := by
            have hub := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hgt1)
            linarith
          nlinarith
        _ = (4 * (volume : Measure ℂ).real (Metric.ball (0 : ℂ) R)) * ‖a‖ ^ 2 := by
          simp [smul_eq_mul]
          ring
    linarith

private lemma uniformIntegrable_one_of_sq_integral_le
    {μ : Measure ℂ} [IsFiniteMeasure μ]
    (v : ℕ → ℂ → ℝ)
    (hv_meas : ∀ k, AEStronglyMeasurable (v k) μ)
    (hv_sq_int : ∀ k, Integrable (fun E => (v k E) ^ 2) μ)
    {B : ℝ} (_hB : 0 ≤ B)
    (hv_sq_le : ∀ k, ∫ E, (v k E) ^ 2 ∂μ ≤ B) :
    UniformIntegrable v 1 μ := by
  have hB_lt : (ENNReal.ofReal B) ^ ((2 : ℝ)⁻¹) < (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  let C : ℝ≥0 := ((ENNReal.ofReal B) ^ ((2 : ℝ)⁻¹)).toNNReal
  have hC_coe : (C : ℝ≥0∞) = (ENNReal.ofReal B) ^ ((2 : ℝ)⁻¹) :=
    ENNReal.coe_toNNReal hB_lt.ne
  have hv_L2 (k : ℕ) : eLpNorm (v k) 2 μ ≤ (C : ℝ≥0∞) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hv_meas k)]
    simp only [ENNReal.toReal_ofNat, one_div, hC_coe]
    gcongr
    have heq : (fun E : ℂ => ‖v k E‖ₑ ^ (2 : ℝ)) =
        (fun E : ℂ => ENNReal.ofReal ((v k E) ^ 2)) := by
      ext E
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [Real.enorm_eq_ofReal_abs, h2, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hv_sq_int k)
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hv_sq_le k)
  have hv_L1_restrict (k : ℕ) {s : Set ℂ} (hs : MeasurableSet s) :
      eLpNorm (v k) 1 (μ.restrict s) ≤ (C : ℝ≥0∞) * (μ s) ^ ((2 : ℝ)⁻¹) := by
    calc
      eLpNorm (v k) 1 (μ.restrict s) ≤
          eLpNorm (v k) 2 (μ.restrict s) *
            (μ.restrict s Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hv_meas k).restrict
      _ ≤ (C : ℝ≥0∞) * (μ s) ^ ((2 : ℝ)⁻¹) := by
        have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ := by norm_num
        rw [hexp, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hv_L2 k)
  refine ⟨unifIntegrable_iff'.mpr fun ε hε => ?_, ?_⟩
  · let ε' : ℝ≥0∞ := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    have hε'_ne_top : ε' ≠ (⊤ : ℝ≥0∞) := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have hC1_ne_zero : (C : ℝ≥0∞) + 1 ≠ 0 := by simp
    have hC1_ne_top : (C : ℝ≥0∞) + 1 ≠ (⊤ : ℝ≥0∞) := by finiteness
    let δ : ℝ≥0∞ := (ε' / ((C : ℝ≥0∞) + 1)) ^ (2 : ℝ)
    have hδ_pos : 0 < δ :=
      ENNReal.rpow_pos (ENNReal.div_pos hε'_pos.ne' hC1_ne_top)
        (ENNReal.div_ne_top hε'_ne_top hC1_ne_zero)
    refine ⟨δ, hδ_pos, fun k s hs hμs => ?_⟩
    calc
      eLpNorm (v k) 1 (μ.restrict s) ≤ (C : ℝ≥0∞) * (μ s) ^ ((2 : ℝ)⁻¹) := hv_L1_restrict k hs
      _ ≤ ((C : ℝ≥0∞) + 1) * δ ^ ((2 : ℝ)⁻¹) := by
        gcongr
        exact le_self_add
      _ = ((C : ℝ≥0∞) + 1) * (ε' / ((C : ℝ≥0∞) + 1)) := by
        dsimp only [δ]
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      _ = ε' := ENNReal.mul_div_cancel hC1_ne_zero hC1_ne_top
      _ ≤ ε := min_le_left _ _
  · have hfin : (C : ℝ≥0∞) * (μ Set.univ) ^ ((2 : ℝ)⁻¹) < (⊤ : ℝ≥0∞) := by
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ)
    refine ⟨((C : ℝ≥0∞) * (μ Set.univ) ^ ((2 : ℝ)⁻¹)).toNNReal, fun k => ?_⟩
    rw [ENNReal.coe_toNNReal hfin.ne]
    simpa [Measure.restrict_univ] using hv_L1_restrict k MeasurableSet.univ

/-! ### 4. Joint measurability of `det (X L sample - E • 1)` -/

private lemma measurable_det_sub_smul {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ]
    (Y : Ω → Matrix κ κ ℂ) (hY : ∀ i j, Measurable (fun sample => Y sample i j)) :
    Measurable (fun p : Ω × ℂ => (Y p.1 - p.2 • (1 : Matrix κ κ ℂ)).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ => ?_
  have hprod : Measurable (fun p : Ω × ℂ => ∏ i : κ, (Y p.1 - p.2 • (1 : Matrix κ κ ℂ)) (σ i) i) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hY (σ i) i).comp measurable_fst).sub (measurable_snd.mul measurable_const)
  simpa only [Units.smul_def, zsmul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

end Helpers

/-- **Deterministic Section 8 spectral-law passage**:
Let `M : (L : ℕ) → Matrix (ι L) (ι L) ℂ` be a sequence of complex square matrices with
`Fintype.card (ι L) = b * N L` (`b ≥ 1`, `N L ≥ 1` eventually) and a measurable target potential
`φ : ℂ → ℝ` such that:
1. Uniform second-moment eigenvalue bound:
   `∃ C2 : ℝ, ∀ᶠ L : ℕ in atTop, ((b * N L : ℕ) : ℝ)⁻¹ * ((M L).charpoly.roots.map (fun λ : ℂ => ‖λ‖ ^ 2)).sum ≤ C2`.
2. Planar-a.e. normalized log-determinant convergence:
   `∀ᵐ E : ℂ ∂(volume : Measure ℂ), Tendsto (fun L : ℕ => (N L : ℝ)⁻¹ * Real.log ‖(M L - E • 1).det‖) atTop (nhds (φ E))`.

Then there exists a (unique) Borel probability measure `μ_lim` on `ℂ` satisfying
`IsDistributionalLaplacianPotential b φ μ_lim` and
`WeaklyConvergesTo (fun L => empiricalSpectralMeasure (M L)) μ_lim`. -/
theorem deterministic_potential_to_weak_spectral_law
    {b : ℕ} (hb : 1 ≤ b)
    {ι : ℕ → Type*} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (N : ℕ → ℕ) (hcard : ∀ L, Fintype.card (ι L) = b * N L)
    (hN_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ N L)
    (M : (L : ℕ) → Matrix (ι L) (ι L) ℂ)
    (φ : ℂ → ℝ) (hφ_meas : Measurable φ)
    (hM_moment : ∃ C2 : ℝ, ∀ᶠ L : ℕ in atTop,
      ((b * N L : ℕ) : ℝ)⁻¹ * ((M L).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ C2)
    (hpot : ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ => (N L : ℝ)⁻¹ * Real.log ‖(M L - E • (1 : Matrix (ι L) (ι L) ℂ)).det‖)
        atTop (nhds (φ E))) :
    ∃ μ_lim : Measure ℂ,
      IsProbabilityMeasure μ_lim ∧
      IsDistributionalLaplacianPotential b φ μ_lim ∧
      WeaklyConvergesTo (fun L => empiricalSpectralMeasure (M L)) μ_lim := by
  have _ := hφ_meas
  open AmoebaRonkin.Foundations.GreenLaplacian in
  open scoped NNReal in
  rcases hM_moment with ⟨C2_raw, hC2_ev⟩
  let C2 : ℝ := max C2_raw 0
  have hC2_nonneg : 0 ≤ C2 := le_max_right _ _
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℕ, ∀ L ≥ L₀,
      1 ≤ N L ∧
        ((b * N L : ℕ) : ℝ)⁻¹ * ((M L).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ C2 := by
    rcases eventually_atTop.mp (hN_pos.and hC2_ev) with ⟨L₀, hL₀⟩
    exact ⟨L₀, fun L hL => ⟨(hL₀ L hL).1, (hL₀ L hL).2.trans (le_max_left _ _)⟩⟩
  let u : ℕ → ℂ → ℝ := fun L E =>
    (N L : ℝ)⁻¹ * Real.log ‖(M L - E • (1 : Matrix (ι L) (ι L) ℂ)).det‖
  have hu_meas (L : ℕ) : Measurable (u L) := by
    have hdet : Measurable (fun E : ℂ => (M L - E • (1 : Matrix (ι L) (ι L) ℂ)).det) :=
      (measurable_det_sub_smul (Ω := ℂ) (fun _ => M L) (fun _ _ => measurable_const)).comp
        (measurable_id.prodMk measurable_id)
    exact measurable_const.mul (Real.measurable_log.comp hdet.norm)
  -- Shifted sequence `k ↦ k + L₀` where every term has `1 ≤ N` and second moment `≤ C2`
  let v : ℕ → ℂ → ℝ := fun k => u (k + L₀)
  have hcard_pos (k : ℕ) : 1 ≤ Fintype.card (ι (k + L₀)) := by
    rw [hcard (k + L₀)]
    exact Nat.mul_pos hb (hL₀ (k + L₀) (Nat.le_add_left L₀ k)).1
  have hprob (k : ℕ) : IsProbabilityMeasure (empiricalSpectralMeasure (M (k + L₀))) :=
    empiricalSpectralMeasure_isProbability (hcard_pos k) (M (k + L₀))
  let ν : ℕ → ProbabilityMeasure ℂ := fun k =>
    ⟨empiricalSpectralMeasure (M (k + L₀)), hprob k⟩
  -- Step 1a: Uniform `L^2(ball 0 R)` bound and `L^1(ball 0 R)` convergence for every `R > 0`
  have h_ball_L1 : ∀ R : ℝ, 0 < R →
      let μ_R : Measure ℂ := (volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) R)
      MemLp φ 1 μ_R ∧
      (∀ k : ℕ, MemLp (v k) 1 μ_R) ∧
      Tendsto (fun k : ℕ => eLpNorm (v k - φ) 1 μ_R) atTop (𝓝 0) := by
    intro R hR_pos μ_R
    have : Fact ((volume : Measure ℂ) (Metric.ball (0 : ℂ) R) < (⊤ : ℝ≥0∞)) :=
      ⟨measure_ball_lt_top⟩
    let C₁ : ℝ := ∫ w in Metric.ball (0 : ℂ) (R + max (2 * R) 2), (Real.log ‖w‖) ^ 2
    let C₂ : ℝ := 4 * (volume : Measure ℂ).real (Metric.ball (0 : ℂ) R)
    have hC₁_nonneg : 0 ≤ C₁ := setIntegral_nonneg measurableSet_ball (fun _ _ => sq_nonneg _)
    have hC₂_nonneg : 0 ≤ C₂ := by positivity
    let B_sq : ℝ := (b : ℝ) ^ 2 * (C₁ + C₂ * C2)
    have hB_sq_nonneg : 0 ≤ B_sq := by positivity
    have hv_sq (k : ℕ) :
        Integrable (fun E : ℂ => (v k E) ^ 2) μ_R ∧ ∫ E : ℂ, (v k E) ^ 2 ∂μ_R ≤ B_sq := by
      let L := k + L₀
      have hNL : 1 ≤ N L := (hL₀ L (Nat.le_add_left L₀ k)).1
      have hmom : ((b * N L : ℕ) : ℝ)⁻¹ *
          ((M L).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum ≤ C2 :=
        (hL₀ L (Nat.le_add_left L₀ k)).2
      let r := (M L).charpoly.roots
      have hr_card : r.card = b * N L := by
        rw [charpoly_roots_card, hcard L]
      have hNL_pos : (0 : ℝ) < (N L : ℝ) := by exact_mod_cast hNL
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      let dom : ℂ → ℝ := fun E =>
        (N L : ℝ)⁻¹ ^ 2 * ((r.card : ℝ) * (r.map (fun a : ℂ => (Real.log ‖E - a‖) ^ 2)).sum)
      have hdom_int : Integrable dom μ_R := by
        refine (integrable_multiset_sum r (fun a E => (Real.log ‖E - a‖) ^ 2) μ_R
          (fun a _ => log_sub_sq_integrableOn_ball R a)).const_mul (r.card : ℝ) |>.const_mul _
      have hae_le : ∀ᵐ E : ℂ ∂μ_R, (v k E) ^ 2 ≤ dom E := by
        filter_upwards [ae_restrict_of_ae (ae_log_norm_det_eq_roots_sum (M L))] with E hE
        change ((N L : ℝ)⁻¹ * Real.log ‖(M L - E • (1 : Matrix (ι L) (ι L) ℂ)).det‖) ^ 2 ≤ dom E
        dsimp only [dom]
        rw [hE, mul_pow]
        gcongr
        have hcs := Multiset.sq_sum_le_card_mul_sum_sq (r.map (fun a : ℂ => Real.log ‖E - a‖))
        simpa [Multiset.map_map] using hcs
      have hv_sq_int : Integrable (fun E : ℂ => (v k E) ^ 2) μ_R := by
        refine hdom_int.mono' (((hu_meas L).pow_const 2).aestronglyMeasurable) ?_
        filter_upwards [hae_le] with E hE
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hE
      refine ⟨hv_sq_int, ?_⟩
      calc
        ∫ E : ℂ, (v k E) ^ 2 ∂μ_R ≤ ∫ E : ℂ, dom E ∂μ_R :=
          integral_mono_ae hv_sq_int hdom_int hae_le
        _ = (N L : ℝ)⁻¹ ^ 2 * ((r.card : ℝ) *
              (r.map (fun a : ℂ => ∫ E : ℂ, (Real.log ‖E - a‖) ^ 2 ∂μ_R)).sum) := by
          dsimp only [dom]
          rw [integral_const_mul, integral_const_mul,
            integral_multiset_sum r (fun a E => (Real.log ‖E - a‖) ^ 2) μ_R
              (fun a _ => log_sub_sq_integrableOn_ball R a)]
        _ ≤ (N L : ℝ)⁻¹ ^ 2 * ((r.card : ℝ) *
              (r.map (fun a : ℂ => C₁ + C₂ * ‖a‖ ^ 2)).sum) := by
          gcongr
          exact Multiset.sum_map_le_sum_map _ _ fun a _ => setIntegral_log_sub_sq_le hR_pos a
        _ = (b : ℝ) ^ 2 * (C₁ + C₂ *
              (((b * N L : ℕ) : ℝ)⁻¹ * (r.map (fun a : ℂ => ‖a‖ ^ 2)).sum)) := by
          rw [multiset_sum_map_const_add_mul, hr_card]
          push_cast
          field_simp [hNL_pos.ne', hb_pos.ne']
        _ ≤ B_sq := by
          dsimp only [B_sq]
          gcongr
    have hUI : UniformIntegrable v 1 μ_R :=
      uniformIntegrable_one_of_sq_integral_le v
        (fun k => (hu_meas (k + L₀)).aestronglyMeasurable)
        (fun k => (hv_sq k).1) hB_sq_nonneg (fun k => (hv_sq k).2)
    have hv_ae : ∀ᵐ E : ℂ ∂μ_R, Tendsto (fun k : ℕ => v k E) atTop (𝓝 (φ E)) := by
      filter_upwards [ae_restrict_of_ae hpot] with E hE
      exact (tendsto_add_atTop_iff_nat L₀).mpr hE
    have hφ_Lp : MemLp φ 1 μ_R := hUI.memLp_of_ae_tendsto hv_ae
    have hv_L1 : Tendsto (fun k : ℕ => eLpNorm (v k - φ) 1 μ_R) atTop (𝓝 0) :=
      tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
        (fun k => (hUI.memLp k).aestronglyMeasurable) hφ_Lp hUI.1 hv_ae
    exact ⟨hφ_Lp, fun k => hUI.memLp k, hv_L1⟩
  have hφ_locInt : LocallyIntegrable φ (volume : Measure ℂ) := by
    intro z
    refine ⟨Metric.ball (0 : ℂ) (‖z‖ + 1),
      Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball]),
      memLp_one_iff_integrable.mp (h_ball_L1 (‖z‖ + 1) (by positivity)).1⟩
  -- Step 1b: Distributional convergence against every `ψ ∈ C_c^∞(ℂ, ℝ)`
  have h_dist_conv : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun k : ℕ => ∫ z : ℂ, ψ z ∂(ν k : Measure ℂ)) atTop
        (𝓝 ((2 * Real.pi * (b : ℝ))⁻¹ * ∫ E : ℂ, φ E * (Δ ψ E))) := by
    intro ψ hψ hc
    have hΔ_cont : Continuous (Δ ψ) := (laplacian_smooth hψ).continuous
    have hΔ_supp : HasCompactSupport (Δ ψ) := laplacian_compact hψ hc
    obtain ⟨R, hR_pos, hR_sub⟩ := hΔ_supp.isBounded.subset_ball_lt 0 (0 : ℂ)
    obtain ⟨BΔ, hBΔ⟩ := hΔ_supp.exists_bound_of_continuous hΔ_cont
    have hBΔ_nonneg : 0 ≤ BΔ := (norm_nonneg (Δ ψ 0)).trans (hBΔ 0)
    let μ_R : Measure ℂ := (volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) R)
    obtain ⟨hφ_Lp, hvk_Lp, hv_L1⟩ := h_ball_L1 R hR_pos
    -- Upgrade `L^1(ball 0 R)` convergence of `v k → φ` to integral convergence against `Δ ψ`
    have h_int_conv :
        Tendsto (fun k : ℕ => ∫ E : ℂ, v k E * (Δ ψ E)) atTop
          (𝓝 (∫ E : ℂ, φ E * (Δ ψ E))) := by
      have hφ_int_R : Integrable φ μ_R := memLp_one_iff_integrable.mp hφ_Lp
      have h_toReal : Tendsto (fun k : ℕ => (eLpNorm (v k - φ) 1 μ_R).toReal) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv_L1
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hB_lim : Tendsto (fun k : ℕ => BΔ * (eLpNorm (v k - φ) 1 μ_R).toReal) atTop (𝓝 0) := by
        simpa using h_toReal.const_mul BΔ
      filter_upwards [(tendsto_order.mp hB_lim).2 ε hε] with k hk
      have hvk_int_R : Integrable (v k) μ_R := memLp_one_iff_integrable.mp (hvk_Lp k)
      have h_eq_R (g : ℂ → ℝ) :
          ∫ E : ℂ, g E * (Δ ψ E) = ∫ E : ℂ, g E * (Δ ψ E) ∂μ_R := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro E hE
        have h0 : Δ ψ E = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hE (hR_sub hmem))
        simp [h0]
      rw [h_eq_R (v k), h_eq_R φ, Real.dist_eq]
      have hvk_mul : Integrable (fun E : ℂ => v k E * Δ ψ E) μ_R :=
        (hvk_int_R.norm.mul_const BΔ).mono'
          ((hvk_int_R.aestronglyMeasurable).mul hΔ_cont.aestronglyMeasurable)
          (Eventually.of_forall fun E => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hBΔ E) (norm_nonneg _))
      have hφ_mul : Integrable (fun E : ℂ => φ E * Δ ψ E) μ_R :=
        (hφ_int_R.norm.mul_const BΔ).mono'
          ((hφ_int_R.aestronglyMeasurable).mul hΔ_cont.aestronglyMeasurable)
          (Eventually.of_forall fun E => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hBΔ E) (norm_nonneg _))
      have hdiff_int : Integrable (fun E : ℂ => ‖v k E - φ E‖) μ_R :=
        (hvk_int_R.sub hφ_int_R).norm
      have hsub_eq : (∫ E : ℂ, v k E * Δ ψ E ∂μ_R) - (∫ E : ℂ, φ E * Δ ψ E ∂μ_R) =
          ∫ E : ℂ, (v k E - φ E) * Δ ψ E ∂μ_R := by
        simpa [sub_mul] using (integral_sub hvk_mul hφ_mul).symm
      rw [hsub_eq, ← Real.norm_eq_abs]
      have heLp_eq : ∫ E : ℂ, ‖v k E - φ E‖ ∂μ_R = (eLpNorm (v k - φ) 1 μ_R).toReal := by
        change ∫ E : ℂ, ‖(v k - φ) E‖ ∂μ_R = (eLpNorm (v k - φ) 1 μ_R).toReal
        rw [eLpNorm_one_eq_lintegral_enorm
          (hvk_int_R.aestronglyMeasurable.sub hφ_int_R.aestronglyMeasurable),
          integral_norm_eq_lintegral_enorm
            (hvk_int_R.aestronglyMeasurable.sub hφ_int_R.aestronglyMeasurable)]
      calc
        ‖∫ E : ℂ, (v k E - φ E) * Δ ψ E ∂μ_R‖ ≤
            ∫ E : ℂ, ‖v k E - φ E‖ * BΔ ∂μ_R := by
          refine norm_integral_le_of_norm_le (hdiff_int.mul_const BΔ)
            (Eventually.of_forall fun E => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hBΔ E) (norm_nonneg _)
        _ = BΔ * ∫ E : ℂ, ‖v k E - φ E‖ ∂μ_R := by
          rw [integral_mul_const, mul_comm]
        _ = BΔ * (eLpNorm (v k - φ) 1 μ_R).toReal := by rw [heLp_eq]
        _ < ε := hk
    -- Link `∫ E, v k E * Δ ψ E` to `∫ z, ψ z ∂(ν k)` via Green's identity
    have h_green (k : ℕ) :
        ∫ E : ℂ, v k E * (Δ ψ E) =
          (2 * Real.pi * (b : ℝ)) * ∫ z : ℂ, ψ z ∂(ν k : Measure ℂ) := by
      let L := k + L₀
      have hNL : 1 ≤ N L := (hL₀ L (Nat.le_add_left L₀ k)).1
      have hNL_pos : (0 : ℝ) < (N L : ℝ) := by exact_mod_cast hNL
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      let r := (M L).charpoly.roots
      have hae : ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
          v k E * (Δ ψ E) =
            (N L : ℝ)⁻¹ * (r.map (fun a : ℂ => Real.log ‖E - a‖ * (Δ ψ E))).sum := by
        filter_upwards [ae_log_norm_det_eq_roots_sum (M L)] with E hE
        change ((N L : ℝ)⁻¹ * Real.log ‖(M L - E • (1 : Matrix (ι L) (ι L) ℂ)).det‖) * (Δ ψ E) = _
        rw [hE, mul_assoc, Multiset.sum_map_mul_right]
      rw [integral_congr_ae hae, integral_const_mul,
        integral_multiset_sum r (fun a E => Real.log ‖E - a‖ * (Δ ψ E)) (volume : Measure ℂ)
          (fun a _ => log_sub_mul_integrable hΔ_cont hΔ_supp a)]
      have hmap : r.map (fun a : ℂ => ∫ E : ℂ, Real.log ‖E - a‖ * (Δ ψ E)) =
          r.map (fun a : ℂ => (2 * Real.pi) * ψ a) := by
        congr 1
        ext a
        exact integral_log_sub_laplacian hψ hc a
      rw [hmap, Multiset.sum_map_mul_left]
      change (N L : ℝ)⁻¹ * ((2 * Real.pi) * (r.map ψ).sum) =
        (2 * Real.pi * (b : ℝ)) * ∫ z : ℂ, ψ z ∂(empiricalSpectralMeasure (M L))
      rw [integral_empiricalSpectralMeasure, hcard L]
      push_cast
      dsimp only [r]
      field_simp [hNL_pos.ne', hb_pos.ne']
    have h2pi_b_ne : 2 * Real.pi * (b : ℝ) ≠ 0 := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      positivity
    have h_scaled := h_int_conv.const_mul (2 * Real.pi * (b : ℝ))⁻¹
    refine h_scaled.congr fun k => ?_
    rw [h_green k, inv_mul_cancel_left₀ h2pi_b_ne]
  -- Step 2: Tightness and Prokhorov compactness of `{ν k}` via the uniform second-moment bound
  let K : ℕ → Set ℂ := fun n => Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)
  let C2_nn : ℝ≥0 := ⟨C2, hC2_nonneg⟩
  let tail : ℕ → ℝ≥0 := fun n => C2_nn / ((n : ℝ≥0) + 1) ^ 2
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    change Tendsto (fun n : ℕ => C2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0)
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul C2
  have hK_compact (n : ℕ) : IsCompact (K n) := isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)
  have hK_mono : Monotone K := fun m n hmn =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1)
  let 𝓚 : Set (ProbabilityMeasure ℂ) := {μ : ProbabilityMeasure ℂ | ∀ n, μ (K n)ᶜ ≤ tail n}
  have h𝓚_compact : IsCompact 𝓚 :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le htail_lim hK_compact
      (Or.inr hK_mono)
  have hν_mem (k : ℕ) : ν k ∈ 𝓚 := by
    intro n
    rw [← NNReal.coe_le_coe, ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    change (ν k : Measure ℂ).real (K n)ᶜ ≤ C2 / ((n : ℝ) + 1) ^ 2
    have hr_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [le_div_iff₀ hr_pos]
    have hmeas_Kc : MeasurableSet (K n)ᶜ := (hK_compact n).isClosed.measurableSet.compl
    have hint_sq : Integrable (fun z : ℂ => ‖z‖ ^ 2) (ν k : Measure ℂ) := by
      dsimp only [ν, empiricalSpectralMeasure]
      have hcard_ne : (Fintype.card (ι (k + L₀)) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hcard_pos k))
      exact (integrable_multiset_dirac_sum _ _).smul_measure (ENNReal.inv_ne_top.mpr hcard_ne)
    calc
      (ν k : Measure ℂ).real (K n)ᶜ * ((n : ℝ) + 1) ^ 2 =
          ∫ _ in (K n)ᶜ, ((n : ℝ) + 1) ^ 2 ∂(ν k : Measure ℂ) := by
        simp [smul_eq_mul]
      _ ≤ ∫ z in (K n)ᶜ, ‖z‖ ^ 2 ∂(ν k : Measure ℂ) := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hint_sq.integrableOn hmeas_Kc (fun z hz => ?_)
        have hgt : (n : ℝ) + 1 < ‖z‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
        nlinarith
      _ ≤ ∫ z : ℂ, ‖z‖ ^ 2 ∂(ν k : Measure ℂ) :=
        setIntegral_le_integral hint_sq (Eventually.of_forall fun _ => sq_nonneg _)
      _ = ((b * N (k + L₀) : ℕ) : ℝ)⁻¹ *
            (((M (k + L₀)).charpoly.roots.map (fun z : ℂ => ‖z‖ ^ 2)).sum) := by
        change ∫ z : ℂ, ‖z‖ ^ 2 ∂(empiricalSpectralMeasure (M (k + L₀))) = _
        rw [integral_empiricalSpectralMeasure, hcard (k + L₀)]
      _ ≤ C2 := (hL₀ (k + L₀) (Nat.le_add_left L₀ k)).2
  -- Step 3: Every ultrafilter refining `atTop` converges to a probability measure satisfying
  -- `IsDistributionalLaplacianPotential b φ`
  have h_ultra_lim (g : Ultrafilter ℕ) (hg : (g : Filter ℕ) ≤ atTop) :
      ∃ μ' : ProbabilityMeasure ℂ,
        Tendsto ν (g : Filter ℕ) (𝓝 μ') ∧
        IsDistributionalLaplacianPotential b φ (μ' : Measure ℂ) := by
    have hmem : 𝓚 ∈ Ultrafilter.map ν g :=
      Ultrafilter.mem_map.mpr (Filter.univ_mem' hν_mem)
    obtain ⟨μ', -, hμ'_lim⟩ := h𝓚_compact.ultrafilter_le_nhds' (Ultrafilter.map ν g) hmem
    have hν_g : Tendsto ν (g : Filter ℕ) (𝓝 μ') := hμ'_lim
    refine ⟨μ', hν_g, hφ_locInt, fun ψ hψ hc => ?_⟩
    let ψ_cc : CompactlySupportedContinuousMap ℂ ℝ := ⟨⟨ψ, hψ.continuous⟩, hc⟩
    have h1 : Tendsto (fun k : ℕ => ∫ z : ℂ, ψ z ∂(ν k : Measure ℂ))
        (g : Filter ℕ) (𝓝 (∫ z : ℂ, ψ z ∂(μ' : Measure ℂ))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_g)
        ψ_cc.toBoundedContinuousFunction
    have h2 : Tendsto (fun k : ℕ => ∫ z : ℂ, ψ z ∂(ν k : Measure ℂ))
        (g : Filter ℕ) (𝓝 ((2 * Real.pi * (b : ℝ))⁻¹ * ∫ E : ℂ, φ E * (Δ ψ E))) :=
      (h_dist_conv ψ hψ hc).mono_left hg
    exact tendsto_nhds_unique h1 h2
  -- Step 4: Pin down `μ_lim` via `hyperfilter ℕ`, and deduce full-sequence weak convergence
  -- by uniqueness of the distributional Laplacian limit
  obtain ⟨μ_lim, -, hμ_lim_pot⟩ := h_ultra_lim (Filter.hyperfilter ℕ) Nat.hyperfilter_le_atTop
  have hν_tendsto : Tendsto ν atTop (𝓝 μ_lim) := by
    rw [Filter.tendsto_iff_ultrafilter]
    intro g hg
    obtain ⟨μ', hμ'_lim, hμ'_pot⟩ := h_ultra_lim g hg
    have heq : (μ' : Measure ℂ) = (μ_lim : Measure ℂ) :=
      unique_measure_of_distributionalLaplacian_aux hμ'_pot hμ_lim_pot
    rwa [ProbabilityMeasure.toMeasure_injective heq] at hμ'_lim
  refine ⟨(μ_lim : Measure ℂ), μ_lim.prop, hμ_lim_pot, fun f => ?_⟩
  have hf_shift : Tendsto (fun k : ℕ => ∫ z : ℂ, f z ∂(empiricalSpectralMeasure (M (k + L₀))))
      atTop (𝓝 (∫ z : ℂ, f z ∂(μ_lim : Measure ℂ))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tendsto) f
  exact (tendsto_add_atTop_iff_nat L₀).mp hf_shift

/-- Uniqueness of a Borel probability measure determined by its distributional Laplacian potential
`IsDistributionalLaplacianPotential b φ μ` (by `C_c^∞` density in `C_c(ℂ, ℝ)`). -/
theorem unique_measure_of_distributionalLaplacian {b : ℕ} {φ : ℂ → ℝ}
    {μ₁ μ₂ : Measure ℂ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsDistributionalLaplacianPotential b φ μ₁)
    (h₂ : IsDistributionalLaplacianPotential b φ μ₂) :
    μ₁ = μ₂ :=
  unique_measure_of_distributionalLaplacian_aux h₁ h₂

/-- **Probabilistic Fubini upgrade** (Section 8):
Given a measurable family of matrices `X : (L : ℕ) → Ω → Matrix (ι L) (ι L) ℂ` and a countable-set
or finite-set complement of energies `E` at which `N_L⁻¹ log ‖det(X_L - E I)‖ → φ(E)` a.s.,
Fubini on `Ω × ℂ` (exhausted by compact disks) produces the reversed a.s.-in-`ω`, a.e.-in-`E`
quantifier order `∀ᵐ ω, ∀ᵐ E, Tendsto ...`. -/
theorem fubini_fixedE_to_ae_omega_ae_E
    {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
    {ι : ℕ → Type*} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (N : ℕ → ℕ)
    (X : (L : ℕ) → Ω → Matrix (ι L) (ι L) ℂ)
    (hX_meas : ∀ L i j, Measurable (fun sample => X L sample i j))
    (φ : ℂ → ℝ) (hφ_meas : Measurable φ)
    (hfixed : ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      ∀ᵐ sample ∂Pmeas,
        Tendsto (fun L : ℕ => (N L : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix (ι L) (ι L) ℂ)).det‖)
          atTop (nhds (φ E))) :
    ∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
      Tendsto (fun L : ℕ => (N L : ℝ)⁻¹ * Real.log ‖(X L sample - E • (1 : Matrix (ι L) (ι L) ℂ)).det‖)
        atTop (nhds (φ E)) := by
  have hmeas_set : MeasurableSet
      {p : Ω × ℂ |
        Tendsto (fun L : ℕ =>
          (N L : ℝ)⁻¹ * Real.log ‖(X L p.1 - p.2 • (1 : Matrix (ι L) (ι L) ℂ)).det‖)
          atTop (𝓝 (φ p.2))} := by
    refine MeasureTheory.measurableSet_tendsto_fun (fun L => ?_) (hφ_meas.comp measurable_snd)
    exact measurable_const.mul
      (Real.measurable_log.comp (measurable_det_sub_smul (X L) (hX_meas L)).norm)
  exact (Measure.ae_ae_comm hmeas_set).mpr hfixed

end AmoebaRonkin.Pipeline.WP9a_DistributionalWeakConv
end
