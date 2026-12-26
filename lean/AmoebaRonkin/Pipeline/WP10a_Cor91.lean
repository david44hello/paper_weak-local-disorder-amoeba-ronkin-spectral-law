/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Paper.Statements
public import AmoebaRonkin.Foundations.WeylSingularValues
public import AmoebaRonkin.Pipeline.WP1_Ronkin
public import AmoebaRonkin.Pipeline.WP3_LocalVolume
public import AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
public import AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly

/-! # WP10a: Corollary 9.1 (Every Fixed Complex Energy, Including `⊥ = -∞`)

Proves Corollary 9.1 (`cor_9_1_proof`) and exports the general extended-real helpers
shared with Corollaries 9.2 and 9.3:
- `amoebaPotentialEReal_eq_coe_of_convexHull`: when `0 ∈ conv(supp P_E)`, `φ_EReal(E) = (φ(E) : EReal)`.
- `tendsto_ereal_of_tendsto_real`: lifts real a.s. log-determinant convergence to `EReal`.
- `tendsto_neg_infty_of_empty_or_not_convexHull`: handles `P_E ≡ 0` and `0 ∉ conv(supp P_E)`
  uniformly across ALL `d ≥ 1`, arbitrary Følner cell families, and arbitrary truncation bounds `T L`
  (covering Corollaries 9.1, 9.2, 9.3(a), and 9.3(b) at once!). -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP10a_Cor91

open Matrix Finset Filter MeasureTheory ProbabilityTheory BigOperators
open scoped Topology ENNReal InnerProductSpace Classical
open AmoebaRonkin.Foundations.WeylSingularValues
open AmoebaRonkin.Pipeline.WP1_Ronkin
open AmoebaRonkin.Pipeline.WP3_LocalVolume
open AmoebaRonkin.Pipeline.WP8b_UpperBoundAndMatching
open AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly

/-- Standard 1D torus integral of `e^{i m t}` over `(0, 2π]` normalized by `(2π)⁻¹`. -/
private lemma integral_torus_exp_one (m : ℤ) :
    ∫ t : ℝ, Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ)))
      ∂(ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) =
      if m = 0 then (1 : ℂ) else 0 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr h2pi_pos.le),
    Complex.real_smul, ← intervalIntegral.integral_of_le h2pi_pos.le]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ↓reduceIte]
    have hne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
    push_cast
    field_simp [hne]
  · simp only [hm, ↓reduceIte]
    have hcoeff : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hrew : (fun t : ℝ => Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ)))) =
        (fun t : ℝ => Complex.exp ((Complex.I * (m : ℂ)) * (t : ℂ))) := by
      ext t; ring_nf
    rw [hrew, integral_exp_mul_complex hcoeff]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    push_cast at hexp
    simp [hexp]

/-- Multi-dimensional torus Fourier orthogonality on `torusProbMeasure d`. -/
private lemma integral_torus_exp {d : ℕ} (m : Fin d → ℤ) :
    ∫ θ : Fin d → ℝ, Complex.exp (∑ j : Fin d, ((m j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ)))
      ∂(torusProbMeasure d) = if m = 0 then (1 : ℂ) else 0 := by
  let μ1 : Measure ℝ :=
    ENNReal.ofReal (2 * Real.pi)⁻¹ • (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hprob1 : IsProbabilityMeasure μ1 := by
    refine ⟨?_⟩
    simp only [μ1, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hprod : (fun θ : Fin d → ℝ =>
      Complex.exp (∑ j : Fin d, ((m j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ)))) =
      (fun θ : Fin d → ℝ => ∏ j : Fin d, Complex.exp (Complex.I * ((m j : ℂ) * (θ j : ℂ)))) := by
    ext θ
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring_nf
  rw [hprod]
  unfold torusProbMeasure
  change (∫ θ : Fin d → ℝ,
      ∏ j : Fin d, Complex.exp (Complex.I * ((m j : ℂ) * (θ j : ℂ))) ∂Measure.pi (fun _ : Fin d => μ1)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun j (t : ℝ) => Complex.exp (Complex.I * ((m j : ℂ) * (t : ℂ))))]
  have hstep : (∏ j : Fin d, ∫ t : ℝ, Complex.exp (Complex.I * ((m j : ℂ) * (t : ℂ))) ∂μ1) =
      ∏ j : Fin d, (if m j = 0 then (1 : ℂ) else 0) :=
    Finset.prod_congr rfl fun j _ => integral_torus_exp_one (m j)
  rw [hstep]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hex : ∃ j : Fin d, m j ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Whenever `P_E` has nonempty Laurent support `S` (even if `0 ∉ conv S`), `log ‖P_E(e^{u + iθ})‖`
is integrable on `𝕋^d` and `P_E(e^{u + iθ}) ≠ 0` for a.e. `θ`, proved in 15 lines by shifting an
exponent `k0 ∈ S` to `0` and invoking `WP1_Ronkin.lemma_2_1_of_constCoeff_ne_zero` on a `1 × 1` symbol. -/
lemma integrable_log_and_ae_ne_zero_of_nonempty {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (u : Fin d → ℝ) :
    Integrable (fun θ => Real.log ‖charPolySymbol H E u θ‖) (torusProbMeasure d) ∧
    (∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H E u θ ≠ 0) := by
  have : IsProbabilityMeasure (torusProbMeasure d) := torusProbMeasure_isProbability d
  obtain ⟨k0, hk0⟩ := hS
  -- Build a `1 × 1` symbol `H_sc` shifting `k0` to `0` so `constCoeffCharPoly H_sc 0 = c k0 ≠ 0`
  let H_sc : Symbol d 1 :=
    Finsupp.onFinset (S.image fun k => k - k0)
      (fun m => if m + k0 ∈ S then Matrix.of (fun _ _ => c (m + k0)) else 0)
      (by
        intro m hm
        have hmem : m + k0 ∈ S := by
          by_contra hnot; exact hm (by simp [hnot])
        exact Finset.mem_image.mpr ⟨m + k0, hmem, add_sub_cancel_right m k0⟩)
  have hchar_sc : ∀ u' θ : Fin d → ℝ,
      charPolySymbol H_sc 0 u' θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * ((u' j : ℂ) + Complex.I * (θ j : ℂ))) := by
    intro u' θ
    unfold charPolySymbol evalSymbolExp
    simp only [zero_smul, sub_zero, Matrix.det_fin_one, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hsub : H_sc.support ⊆ S.image (fun k => k - k0) := Finsupp.support_onFinset_subset
    rw [Finset.sum_subset hsub (fun m _ hm => by
      have h0 : H_sc m = 0 := Finsupp.notMem_support_iff.mp hm
      simp [h0])]
    rw [Finset.sum_image (fun k1 _ k2 _ h => by
      have := congrArg (· + k0) h
      simpa using this)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k - k0) + k0 = k := sub_add_cancel k k0
    simp only [H_sc, Finsupp.onFinset_apply, hk', hk, ↓reduceIte, Matrix.of_apply]
    ring
  have hconst_sc : constCoeffCharPoly H_sc 0 = c k0 := by
    unfold constCoeffCharPoly
    simp_rw [hchar_sc 0]
    have hint_k : ∀ k ∈ S,
        Integrable (fun θ : Fin d → ℝ =>
          c k * Complex.exp (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ j : ℂ))))
          (torusProbMeasure d) := fun k _ => by
      have hcont : Continuous (fun θ : Fin d → ℝ =>
          c k * Complex.exp (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ j : ℂ)))) := by
        refine continuous_const.mul (Complex.continuous_exp.comp ?_)
        exact continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_apply j))))
      have hbd : ∀ θ : Fin d → ℝ,
          ‖c k * Complex.exp (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ j : ℂ)))‖ ≤ ‖c k‖ := by
        intro θ
        rw [norm_mul, Complex.norm_exp]
        have hre : (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ j : ℂ))).re = 0 := by
          rw [Complex.re_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp
        rw [hre, Real.exp_zero, mul_one]
      exact (integrable_const ‖c k‖).mono' hcont.aestronglyMeasurable (Eventually.of_forall hbd)
    simp only [Pi.zero_apply, Complex.ofReal_zero]
    rw [MeasureTheory.integral_finsetSum S hint_k]
    have hterm : ∀ k ∈ S,
        (∫ θ : Fin d → ℝ,
          c k * Complex.exp (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ j : ℂ)))
          ∂(torusProbMeasure d)) = if k = k0 then c k else 0 := by
      intro k _
      rw [MeasureTheory.integral_const_mul]
      have harg : (fun θ : Fin d → ℝ =>
          Complex.exp (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * ((0 : ℂ) + Complex.I * (θ j : ℂ)))) =
          (fun θ : Fin d → ℝ =>
          Complex.exp (∑ j : Fin d, (((k - k0) j : ℤ) : ℂ) * (Complex.I * (θ j : ℂ)))) := by
        ext θ; simp
      rw [harg, integral_torus_exp (k - k0)]
      by_cases hkk0 : k = k0
      · subst hkk0; simp
      · have hne : k - k0 ≠ 0 := sub_ne_zero.mpr hkk0
        simp [hkk0, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S k0]
    simp [hk0]
  have hconst_ne : constCoeffCharPoly H_sc 0 ≠ 0 := hconst_sc ▸ hc_ne k0 hk0
  obtain ⟨⟨C_t, β, _, hβ_pos, htail⟩, hint_sc, _, _, _⟩ :=
    lemma_2_1_of_constCoeff_ne_zero H_sc 0 hconst_ne
  -- Relation `charPolySymbol H E u θ = exp(⟨k0, u + i θ⟩) * charPolySymbol H_sc 0 u θ`
  have hrel : ∀ θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        Complex.exp (∑ j : Fin d, ((k0 j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))) *
          charPolySymbol H_sc 0 u θ := by
    intro θ
    rw [hexp u θ, hchar_sc u θ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have hae_sc : ∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H_sc 0 u θ ≠ 0 := by
    rw [ae_iff]
    have hzero_le : ∀ n : ℕ,
        torusProbMeasure d {θ : Fin d → ℝ | ¬ charPolySymbol H_sc 0 u θ ≠ 0} ≤
          ENNReal.ofReal (C_t * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) := by
      intro n
      have hsub : {θ : Fin d → ℝ | ¬ charPolySymbol H_sc 0 u θ ≠ 0} ⊆
          {θ : Fin d → ℝ | ‖charPolySymbol H_sc 0 u θ‖ < ((n + 1 : ℕ) : ℝ)⁻¹} := by
        intro θ hθ
        simp only [Set.mem_ofPred_eq, not_not] at hθ ⊢
        rw [hθ, norm_zero]; positivity
      have hs_le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact (measure_mono hsub).trans (htail u _ (by positivity) hs_le)
    have htend0 : Tendsto (fun n : ℕ => ENNReal.ofReal (C_t * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β))
        atTop (nhds 0) := by
      have hreal : Tendsto (fun n : ℕ => C_t * (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ β) atTop (nhds 0) := by
          have hc := (Real.continuousAt_rpow_const 0 β (Or.inr hβ_pos.le)).tendsto.comp h1
          simpa [Function.comp_def, Real.zero_rpow hβ_pos.ne'] using hc
        simpa using h2.const_mul C_t
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using hcomp
    exact le_antisymm (ge_of_tendsto' htend0 hzero_le) bot_le
  have hae_H : ∀ᵐ θ ∂(torusProbMeasure d), charPolySymbol H E u θ ≠ 0 := by
    filter_upwards [hae_sc] with θ hθ
    rw [hrel θ]
    exact mul_ne_zero (Complex.exp_ne_zero _) hθ
  have hlog_ae : (fun θ => Real.log ‖charPolySymbol H E u θ‖) =ᵐ[torusProbMeasure d]
      (fun θ => euclidDot (siteToReal k0) u + Real.log ‖charPolySymbol H_sc 0 u θ‖) := by
    filter_upwards [hae_sc] with θ hθ
    rw [hrel θ, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))
      (norm_ne_zero_iff.mpr hθ), Complex.norm_exp, Real.log_exp]
    congr 1
    rw [Complex.re_sum]
    unfold euclidDot siteToReal
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  exact ⟨((integrable_const _).add (hint_sc u)).congr hlog_ae.symm, hae_H⟩

/-- When `0 ∈ conv(supp P_E)`, `amoebaPotentialEReal H E = (amoebaPotentialReal H E : EReal)`. -/
lemma amoebaPotentialEReal_eq_coe_of_convexHull {d b : ℕ} (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hS : S.Nonempty) (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hzero : (0 : Fin d → ℝ) ∈ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    amoebaPotentialEReal H E = (amoebaPotentialReal H E : EReal) := by
  have : IsProbabilityMeasure (torusProbMeasure d) := torusProbMeasure_isProbability d
  obtain ⟨_, _, hbdd, _, _⟩ := lemma_2_1_ronkin_properties H E S c hS hc_ne hexp hzero
  have hronk : ∀ u : Fin d → ℝ, ronkinEReal H E u = (ronkinReal H E u : EReal) := by
    intro u
    have hae := (integrable_log_and_ae_ne_zero_of_nonempty H E S c hS hc_ne hexp u).2
    have hne_all : ¬ ∀ θ : Fin d → ℝ, charPolySymbol H E u θ = 0 := by
      intro hall
      have h0 : torusProbMeasure d Set.univ = 0 := by
        have hsub : (Set.univ : Set (Fin d → ℝ)) ⊆ {θ | ¬ charPolySymbol H E u θ ≠ 0} :=
          fun θ _ => not_not.mpr (hall θ)
        exact le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) bot_le
      rw [measure_univ] at h0
      exact one_ne_zero h0
    unfold ronkinEReal
    simp only [hne_all, ↓reduceIte]
  unfold amoebaPotentialEReal amoebaPotentialReal
  simp_rw [hronk]
  set L : EReal := ⨅ u : Fin d → ℝ, (ronkinReal H E u : EReal)
  set φ : ℝ := sInf (Set.range (ronkinReal H E))
  have hge : (φ : EReal) ≤ L :=
    le_iInf fun u => EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨u, rfl⟩)
  have hle_top : L ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ 0)
  have hne_bot : L ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
  have hL_eq : L = (L.toReal : EReal) := (EReal.coe_toReal hle_top hne_bot).symm
  have hle : L ≤ (φ : EReal) := by
    rw [hL_eq, EReal.coe_le_coe_iff]
    refine le_csInf ⟨ronkinReal H E 0, 0, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    have hu : (L.toReal : EReal) ≤ (ronkinReal H E u : EReal) := hL_eq ▸ iInf_le _ u
    exact EReal.coe_le_coe_iff.mp hu
  exact le_antisymm hle hge

/-- Lift real log-determinant convergence to `EReal` convergence when `D L ≠ 0` eventually. -/
lemma tendsto_ereal_of_tendsto_real (N : ℕ → ℕ) (D : ℕ → ℂ) (φ : ℝ)
    (hD : ∀ᶠ L : ℕ in atTop, D L ≠ 0)
    (htend : Tendsto (fun L : ℕ => (N L : ℝ)⁻¹ * Real.log ‖D L‖) atTop (nhds φ)) :
    Tendsto (fun L : ℕ => (((N L : ℝ)⁻¹ : EReal) * logAbsDetEReal (D L))) atTop (nhds (φ : EReal)) := by
  have hcoe : Tendsto (fun L : ℕ => (((N L : ℝ)⁻¹ * Real.log ‖D L‖ : ℝ) : EReal)) atTop (nhds (φ : EReal)) :=
    (continuous_coe_real_ereal.tendsto φ).comp htend
  refine hcoe.congr' ?_
  filter_upwards [hD] with L hDL
  simp only [logAbsDetEReal, hDL, ↓reduceIte, EReal.coe_mul, EReal.coe_inv]

/-- When `S = ∅` or `0 ∉ conv(S.image siteToReal)`, `amoebaPotentialEReal H E = ⊥`, AND for any
`B : ℝ` there exist `(u, Q')` with `Q' > 0` such that the clipped singular-value torus integral
is `≤ B`. -/
lemma empty_or_not_convexHull_potential_and_clip {d b : ℕ} (hb : 1 ≤ b) (H : Symbol d b) (E : ℂ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hcase : S = ∅ ∨
      (0 : Fin d → ℝ) ∉ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    amoebaPotentialEReal H E = ⊥ ∧
    ∀ B : ℝ, ∃ (u : Fin d → ℝ) (Q' : ℝ), 0 < Q' ∧
      (∫ θ, (∑ i : Fin b,
        clipLog Q' ((Matrix.toEuclideanLin
          (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ))).singularValues i))
        ∂(torusProbMeasure d)) ≤ B := by
  have : IsProbabilityMeasure (torusProbMeasure d) := torusProbMeasure_isProbability d
  by_cases hS : S = ∅
  · subst hS
    have hzero_all : ∀ u θ : Fin d → ℝ, charPolySymbol H E u θ = 0 := fun u θ => by
      rw [hexp u θ]; simp
    have hbot : amoebaPotentialEReal H E = ⊥ := by
      refine le_antisymm ?_ bot_le
      have h0 : ronkinEReal H E 0 = ⊥ := by unfold ronkinEReal; simp [hzero_all 0]
      exact (iInf_le _ 0).trans_eq h0
    refine ⟨hbot, fun B => ?_⟩
    -- At `u = 0`, every singular value is bounded by `M0`, and `det = 0` forces some singular value to be `0`
    let Z : (Fin d → ℝ) → Matrix (Fin b) (Fin b) ℂ :=
      fun θ => evalSymbolExp H 0 θ - E • (1 : Matrix (Fin b) (Fin b) ℂ)
    let M0 : ℝ := 1 + (b : ℝ) * ‖E‖ + ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖
    have hM0_ge : 1 ≤ M0 := by
      have h1 : 0 ≤ (b : ℝ) * ‖E‖ := mul_nonneg (Nat.cast_nonneg b) (norm_nonneg E)
      have h2 : 0 ≤ ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    let Q' : ℝ := max 1 (-B + (b : ℝ) * Real.log M0)
    have hQ'_pos : 0 < Q' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨0, Q', hQ'_pos, ?_⟩
    have hpt : ∀ θ : Fin d → ℝ,
        (∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i)) ≤ B := by
      intro θ
      have hsv_le : ∀ i : Fin b, (Matrix.toEuclideanLin (Z θ)).singularValues i ≤ M0 := by
        intro i
        -- Bound operator norm by sum of entry norms ≤ M0
        let T := Matrix.toEuclideanLin (Z θ)
        have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin b)) = b := by simp [finrank_euclideanSpace]
        let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
        let x := e i
        have hx_norm : ‖x‖ = 1 := e.orthonormal.1 i
        have hTx : ‖T x‖ = T.singularValues i := by
          have h1 : ((‖T x‖ ^ 2 : ℝ) : ℂ) = ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℂ := by
            rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp
          have h2 : (LinearMap.adjoint T ∘ₗ T) x = ((T.singularValues i ^ 2 : ℝ) : ℂ) • x := by
            rw [T.sq_singularValues_fin hn i]
            exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
          rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm] at h1
          have hsq : ‖T x‖ ^ 2 = T.singularValues i ^ 2 := Complex.ofReal_injective (by simpa using h1)
          nlinarith [norm_nonneg (T x), T.singularValues_nonneg i]
        have hTx_le : ‖T x‖ ≤ ∑ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖ := by
          have hcoord : ∀ α : Fin b, ‖(T x).ofLp α‖ ≤ ∑ β : Fin b, ‖Z θ α β‖ := fun α => by
            change ‖∑ β : Fin b, Z θ α β * x.ofLp β‖ ≤ ∑ β : Fin b, ‖Z θ α β‖
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le x β).trans_eq hx_norm)
          have hsum_sq : ‖T x‖ ≤ ∑ α : Fin b, ‖(T x).ofLp α‖ := by
            rw [EuclideanSpace.norm_eq]
            have hsq : ∑ α : Fin b, ‖(T x).ofLp α‖ ^ 2 ≤ (∑ α : Fin b, ‖(T x).ofLp α‖) ^ 2 := by
              have hnn : ∀ α : Fin b, 0 ≤ ‖(T x).ofLp α‖ := fun _ => norm_nonneg _
              calc
                ∑ α : Fin b, ‖(T x).ofLp α‖ ^ 2
                    ≤ ∑ α : Fin b, ‖(T x).ofLp α‖ * (∑ β : Fin b, ‖(T x).ofLp β‖) :=
                      Finset.sum_le_sum fun α _ => by
                        rw [sq]
                        exact mul_le_mul_of_nonneg_left
                          (Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ α)) (hnn α)
                _ = (∑ α : Fin b, ‖(T x).ofLp α‖) ^ 2 := by rw [← Finset.sum_mul, sq]
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          exact hsum_sq.trans (Finset.sum_le_sum fun α _ => hcoord α)
        have hZ_sum : ∑ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖ ≤
            (b : ℝ) * ‖E‖ + ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := by
          have h1 : ∀ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖ ≤
              ‖E‖ + ∑ β : Fin b, ∑ k ∈ H.support, ‖H k α β‖ := by
            intro α
            have h2 : ∑ β : Fin b, ‖Z θ α β‖ ≤
                (∑ β : Fin b, ‖E * (1 : Matrix (Fin b) (Fin b) ℂ) α β‖) +
                ∑ β : Fin b, ∑ k ∈ H.support, ‖H k α β‖ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun β _ => ?_
              have hsub : ‖Z θ α β‖ ≤ ‖(evalSymbolExp H 0 θ) α β‖ + ‖E * (1 : Matrix (Fin b) (Fin b) ℂ) α β‖ :=
                norm_sub_le _ _
              have hev : ‖(evalSymbolExp H 0 θ) α β‖ ≤ ∑ k ∈ H.support, ‖H k α β‖ := by
                simp only [evalSymbolExp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [norm_mul, Complex.norm_exp]
                have hre : (∑ j : Fin d, ((k j : ℤ) : ℂ) * (((0 : Fin d → ℝ) j : ℂ) + Complex.I * (θ j : ℂ))).re = 0 := by
                  rw [Complex.re_sum]; refine Finset.sum_eq_zero fun j _ => by simp
                rw [hre, Real.exp_zero, one_mul]
              linarith
            have hdiag : ∑ β : Fin b, ‖E * (1 : Matrix (Fin b) (Fin b) ℂ) α β‖ = ‖E‖ := by
              rw [Finset.sum_eq_single α]
              · simp
              · intro β _ hne; simp [Matrix.one_apply_ne hne.symm]
              · intro h; exact absurd (Finset.mem_univ α) h
            linarith
          calc
            ∑ α : Fin b, ∑ β : Fin b, ‖Z θ α β‖
                ≤ ∑ α : Fin b, (‖E‖ + ∑ β : Fin b, ∑ k ∈ H.support, ‖H k α β‖) :=
                  Finset.sum_le_sum fun α _ => h1 α
            _ = (b : ℝ) * ‖E‖ + ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := by
                rw [Finset.sum_add_distrib]
                congr 1
                · simp
                · calc
                    ∑ α : Fin b, ∑ β : Fin b, ∑ k ∈ H.support, ‖H k α β‖
                        = ∑ α : Fin b, ∑ k ∈ H.support, ∑ β : Fin b, ‖H k α β‖ :=
                          Finset.sum_congr rfl fun α _ => Finset.sum_comm
                    _ = ∑ k ∈ H.support, ∑ α : Fin b, ∑ β : Fin b, ‖H k α β‖ := Finset.sum_comm
        linarith [hTx, hTx_le, hZ_sum]
      -- Some singular value is `0` because `det(Z θ) = charPolySymbol H E 0 θ = 0`
      have hex0 : ∃ i0 : Fin b, (Matrix.toEuclideanLin (Z θ)).singularValues i0 = 0 := by
        have hprod : ∏ i : Fin b, (Matrix.toEuclideanLin (Z θ)).singularValues i = 0 := by
          have h1 := norm_det_eq_prod_singularValues (Z θ)
          have hdet0 : (Z θ).det = 0 := hzero_all 0 θ
          simpa [hdet0, Fin.prod_univ_eq_prod_range] using h1.symm
        obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod
        exact ⟨i0, hi0⟩
      obtain ⟨i0, hi0⟩ := hex0
      have hsum_split :
          (∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i)) =
          clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i0) +
          ∑ i ∈ Finset.univ.erase i0, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)).symm
      rw [hsum_split, hi0]
      have hclip0 : clipLog Q' 0 = -Q' := by unfold clipLog; simp
      have hrest : ∑ i ∈ Finset.univ.erase i0, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i) ≤
          (b : ℝ) * Real.log M0 := by
        have h1 : ∑ i ∈ Finset.univ.erase i0, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i) ≤
            ∑ _i ∈ Finset.univ.erase i0, Real.log M0 :=
          Finset.sum_le_sum fun i _ => clipLog_le_log hQ'_pos.le hM0_ge (hsv_le i)
        have hcard : ((Finset.univ.erase i0 : Finset (Fin b)).card : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset i0 Finset.univ)).trans (by simp)
        have hlogM_nn : 0 ≤ Real.log M0 := Real.log_nonneg hM0_ge
        calc
          _ ≤ ((Finset.univ.erase i0 : Finset (Fin b)).card : ℝ) * Real.log M0 := by simpa using h1
          _ ≤ (b : ℝ) * Real.log M0 := mul_le_mul_of_nonneg_right hcard hlogM_nn
      have hQ_ge : -B + (b : ℝ) * Real.log M0 ≤ Q' := le_max_right _ _
      linarith [hclip0, hrest, hQ_ge]
    -- Integrability of bounded continuous integrand on `torusProbMeasure d`
    have hint_F : Integrable (fun θ => ∑ i : Fin b,
        clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i)) (torusProbMeasure d) := by
      have hbd : ∀ θ, ‖∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i)‖ ≤
          |B| + (b : ℝ) * Q' := by
        intro θ
        rw [Real.norm_eq_abs, abs_le]
        have hlow : -((b : ℝ) * Q') ≤ ∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i) := by
          calc
            -((b : ℝ) * Q') = ∑ _i : Fin b, (-Q') := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ => clipLog_ge_neg Q' _
        have hhigh : ∑ i : Fin b, clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i) ≤ B := hpt θ
        have hbQ_nn : 0 ≤ (b : ℝ) * Q' := mul_nonneg (Nat.cast_nonneg b) hQ'_pos.le
        exact ⟨by linarith [abs_nonneg B], by linarith [le_abs_self B]⟩
      -- `AEStronglyMeasurable` from continuity of `clipLog` and `singularValues`.
      have hmeas : AEStronglyMeasurable (fun θ => ∑ i : Fin b,
          clipLog Q' ((Matrix.toEuclideanLin (Z θ)).singularValues i)) (torusProbMeasure d) := by
        exact (WP9b_Theorem1Assembly.continuous_clipLog_evalSymbol H E 0 Q').aestronglyMeasurable
      exact (integrable_const _).mono' hmeas (Eventually.of_forall hbd)
    have hle_int := integral_mono hint_F (integrable_const B) hpt
    simpa [Z] using hle_int
  · -- Case 2: `S.Nonempty` and `0 ∉ convexHull ℝ (S.image siteToReal)`
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hnotzero : (0 : Fin d → ℝ) ∉ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
      hcase.resolve_left hS
    obtain ⟨v, _, hv_bot⟩ :=
      (convex_hull_zero_separation_dichotomy (S.image siteToReal) (hSne.image siteToReal)).2 hnotzero
    let M_c : ℝ := ∑ k ∈ S, ‖c k‖
    have hMc_pos : 0 < M_c := by
      obtain ⟨k0, hk0⟩ := hSne
      exact lt_of_lt_of_le (norm_pos_iff.mpr (hc_ne k0 hk0))
        (Finset.single_le_sum (fun k _ => norm_nonneg (c k)) hk0)
    have hronk_le : ∀ t : ℝ,
        ronkinReal H E (t • v) ≤
          Real.log M_c + (S.image siteToReal).sup' (hSne.image siteToReal) (fun k => euclidDot k (t • v)) := by
      intro t
      obtain ⟨hint_t, hae_t⟩ := integrable_log_and_ae_ne_zero_of_nonempty H E S c hSne hc_ne hexp (t • v)
      have hae_le : ∀ᵐ θ ∂(torusProbMeasure d),
          Real.log ‖charPolySymbol H E (t • v) θ‖ ≤
            Real.log M_c + (S.image siteToReal).sup' (hSne.image siteToReal) (fun k => euclidDot k (t • v)) := by
        filter_upwards [hae_t] with θ hθ
        set supVal := (S.image siteToReal).sup' (hSne.image siteToReal) (fun k => euclidDot k (t • v))
        have hnorm_le : ‖charPolySymbol H E (t • v) θ‖ ≤ M_c * Real.exp supVal := by
          rw [hexp (t • v) θ]
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, Complex.norm_exp]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          apply Real.exp_le_exp.mpr
          have hre : (∑ j : Fin d, ((k j : ℤ) : ℂ) * (((t • v) j : ℂ) + Complex.I * (θ j : ℂ))).re =
              euclidDot (siteToReal k) (t • v) := by
            rw [Complex.re_sum]; unfold euclidDot siteToReal
            refine Finset.sum_congr rfl fun j _ => by simp
          rw [hre]
          exact Finset.le_sup' (f := fun x => euclidDot x (t • v)) (Finset.mem_image_of_mem siteToReal hk)
        have hlog := Real.log_le_log (norm_pos_iff.mpr hθ) hnorm_le
        rwa [Real.log_mul hMc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hint_le := integral_mono_ae hint_t (integrable_const _) hae_le
      simpa [ronkinReal] using hint_le
    have hbot : amoebaPotentialEReal H E = ⊥ := by
      refine le_antisymm ?_ bot_le
      rw [le_bot_iff]
      by_contra hne
      have hne_top : amoebaPotentialEReal H E ≠ ⊤ := by
        have h0 : amoebaPotentialEReal H E ≤ ronkinEReal H E 0 := iInf_le _ 0
        unfold ronkinEReal at h0
        split_ifs at h0
        · exact ne_top_of_le_ne_top bot_ne_top h0
        · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h0
      let B0 : ℝ := (amoebaPotentialEReal H E).toReal - 1
      obtain ⟨t, ht⟩ := ((hv_bot (Real.log M_c)).eventually (eventually_le_atBot B0)).exists
      have hle_B0 : amoebaPotentialEReal H E ≤ (B0 : EReal) := by
        have h1 : amoebaPotentialEReal H E ≤ ronkinEReal H E (t • v) := iInf_le _ (t • v)
        unfold ronkinEReal at h1
        split_ifs at h1
        · exact h1.trans bot_le
        · exact h1.trans (EReal.coe_le_coe_iff.mpr ((hronk_le t).trans ht))
      have hEq : amoebaPotentialEReal H E = ((amoebaPotentialEReal H E).toReal : EReal) :=
        (EReal.coe_toReal hne_top hne).symm
      rw [hEq, EReal.coe_le_coe_iff] at hle_B0
      linarith
    refine ⟨hbot, fun B => ?_⟩
    obtain ⟨t, ht⟩ := ((hv_bot (Real.log M_c)).eventually (eventually_le_atBot (B - 1))).exists
    obtain ⟨hint_t, hae_t⟩ := integrable_log_and_ae_ne_zero_of_nonempty H E S c hSne hc_ne hexp (t • v)
    have htend := tendsto_clipped_singularValues_integral_to_ronkin hb H E (t • v) hint_t hae_t
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (by linarith [hronk_le t] : ronkinReal H E (t • v) < B))).exists
    exact ⟨t • v, ((n + 1 : ℕ) : ℝ), by positivity, hn.le⟩

/-- **General `⊥ = -∞` convergence lemma** (works for ALL `d ≥ 1`, arbitrary Følner `cells L`,
and arbitrary truncation bounds `T L` — shared by Corollaries 9.1, 9.2, 9.3(a), and 9.3(b)!). -/
theorem tendsto_neg_infty_of_empty_or_not_convexHull
    {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b)
    (H : Symbol d b) (E : ℂ) (K : ℕ)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hc_ne : ∀ k ∈ S, c k ≠ 0)
    (hexp : ∀ u θ : Fin d → ℝ,
      charPolySymbol H E u θ =
        ∑ k ∈ S, c k * Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))))
    (hcase : S = ∅ ∨
      (0 : Fin d → ℝ) ∉ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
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
          atTop (nhds 0))
    (z : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ)
    (hz_ev : ∀ᶠ L : ℕ in atTop, ∀ e ∈ activePairs L, ‖z L e‖ ≤ T L) :
    Tendsto (fun L : ℕ =>
      (((cells L).card : ℝ)⁻¹ : EReal) *
        logAbsDetEReal (perturbedMatrix H (cells L) (activePairs L) (ε L) (z L) -
          E • (1 : Matrix _ _ ℂ)).det)
      atTop (nhds (amoebaPotentialEReal H E)) := by
  obtain ⟨hbot, hclip⟩ := empty_or_not_convexHull_potential_and_clip hb H E S c hc_ne hexp hcase
  rw [hbot, nhds_bot_basis.tendsto_right_iff]
  intro a ha
  let B : ℝ := if a = ⊤ then 0 else a.toReal
  have hB_le : (B : EReal) ≤ a := by
    by_cases htop : a = ⊤
    · subst htop; exact le_top
    · simp only [B, htop, ↓reduceIte]
      rw [EReal.coe_toReal htop ha.ne']
  obtain ⟨u, Q', hQ'_pos, hint_le⟩ := hclip (B - 2)
  obtain ⟨err, herr_tend, herr_ev⟩ :=
    lemma_7_1_clipped_trace_upper hd hb H E K cells hcells_pos hfolner activePairs hactive_range
      isBulk ε T hε_pos hT_ge hpert_small u Q' hQ'_pos
  have herr_small : ∀ᶠ L : ℕ in atTop, err L < 1 :=
    herr_tend.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hcells_pos, hz_ev, herr_ev, herr_small] with L hNL hzL h71 herrL
  set D := (perturbedMatrix H (cells L) (activePairs L) (ε L) (z L) - E • (1 : Matrix _ _ ℂ)).det
  have hinv_pos : (0 : ℝ) < ((cells L).card : ℝ)⁻¹ := by
    have : (0 : ℝ) < ((cells L).card : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlt_B : (((cells L).card : ℝ)⁻¹ : EReal) * logAbsDetEReal D < (B : EReal) := by
    rw [← EReal.coe_inv]
    by_cases hD : D = 0
    · simp only [logAbsDetEReal, hD, ↓reduceIte]
      rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hinv_pos)]
      exact EReal.bot_lt_coe B
    · have hreal := h71 (z L) hzL hD
      have hlt : ((cells L).card : ℝ)⁻¹ * Real.log ‖D‖ < B := by linarith
      simp only [logAbsDetEReal, hD, ↓reduceIte]
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
      exact hlt
  exact lt_of_lt_of_le hlt_B hB_le

/-- **Complete proof of Corollary 9.1** (`cor_9_1_every_fixed_energy`). -/
theorem cor_9_1_proof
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
        (if isBulk then Tendsto ε atTop (nhds 0) else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C) →
        Tendsto (fun L : ℕ => (w L / (L : ℝ)) * |Real.log (ε L)|) atTop (nhds 0) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ),
        let activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
          fun L =>
            if isBulk then activeOrbitalPairs (latticeCells P L) b K
            else activeOrbitalPairs (collarCells P (symbolRange H) w L) b K
        IsBoundedDisorderEnsemble Pmeas activePairs ξ →
        let X : (L : ℕ) → Ω →
            Matrix (Orbital (latticeCells P L) b) (Orbital (latticeCells P L) b) ℂ :=
          fun L sample => perturbedMatrix H (latticeCells P L) (activePairs L) (ε L) (fun e => ξ L e sample)
        ∀ E : ℂ, ∀ᵐ sample ∂Pmeas,
          Tendsto (fun L : ℕ =>
            (((latticeCells P L).card : ℝ)⁻¹ : EReal) *
              logAbsDetEReal (X L sample - E • (1 : Matrix _ _ ℂ)).det)
            atTop (nhds (amoebaPotentialEReal H E)) := by
  refine ⟨WP7_CollarMatching.collarRangeThreshold d b r0 m M D, ?_⟩
  intro K hK H hH P hPm hPM hPD w hw isBulk ε hε_pos hε_mode hAmp Ω _ Pmeas _ ξ activePairs hdis X E
  obtain ⟨S, c, hc_ne, _, _, hexp⟩ := charPolySymbol_laurent_expansion H E
  by_cases hcase : S = ∅ ∨
      (0 : Fin d → ℝ) ∉ convexHull ℝ ((S.image siteToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
  · rcases hdis with ⟨B0, C0, α, hB0, _, _, _, _, hbound, _⟩
    obtain ⟨⟨c1, _, hc1_pos, _, hc1_ev⟩, ⟨C_B, hCB_pos, hCB_ev⟩, _, _⟩ :=
      latticeCells_volume_and_collar_bounds hd (symbolRange H) (by unfold symbolRange; omega) P w hw
    have hcells_pos : ∀ᶠ L : ℕ in atTop, 1 ≤ (latticeCells P L).card := by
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
    have hpert_small :
        if isBulk then
          Tendsto (fun L => ε L * B0) atTop (nhds 0)
        else
          (∃ C : ℝ, ∀ L, ε L ≤ C) ∧
          Tendsto (fun L =>
            ((((activePairs L).image (fun p => p.1.1) ∪ (activePairs L).image (fun p => p.2.1)).card : ℝ) /
              ((latticeCells P L).card : ℝ)) * (1 + Real.log (1 + B0)))
            atTop (nhds 0) := by
      cases isBulk
      · simp only [Bool.false_eq_true, ↓reduceIte] at hε_mode ⊢
        refine ⟨hε_mode, ?_⟩
        have hdom : Tendsto (fun L : ℕ =>
            (C_B / c1) * (w L / (L : ℝ)) * (1 + Real.log (1 + B0))) atTop (nhds 0) := by
          simpa using (((collarWidth_div_tendsto_zero hd w hw).const_mul (C_B / c1)).mul_const
            (1 + Real.log (1 + B0)))
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards with L
          have hlog : 0 ≤ 1 + Real.log (1 + B0) := by
            linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + B0)]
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
            calc
              _ ≤ (C_B * w L * (L : ℝ) ^ (d - 1)) / (c1 * (L : ℝ) ^ d) :=
                div_le_div₀ (by positivity) hcard_le hden_pos hL.1
              _ = (C_B / c1) * (w L / (L : ℝ)) := by
                rw [hLd]
                have h1 : (L : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hLposR (d - 1)).ne'
                have h2 : (L : ℝ) ≠ 0 := hLposR.ne'
                have h3 : c1 ≠ 0 := hc1_pos.ne'
                field_simp [h1, h2, h3]
          have hlog : 0 ≤ 1 + Real.log (1 + B0) := by
            linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + B0)]
          exact mul_le_mul_of_nonneg_right hratio hlog
      · simp only [↓reduceIte] at hε_mode ⊢
        simpa using hε_mode.mul_const B0
    exact Eventually.of_forall fun sample =>
      tendsto_neg_infty_of_empty_or_not_convexHull (by omega) hb H E K S c hc_ne hexp hcase
        (latticeCells P) hcells_pos (latticeCells_folner hd P) activePairs hactive_range
        isBulk ε (fun _ => B0) hε_pos (fun _ => hB0) hpert_small
        (fun L e => ξ L e sample) (Eventually.of_forall fun L e he => hbound L e he sample)
  · push Not at hcase
    rcases hcase with ⟨hSne, hzero⟩
    have hphi_eq := amoebaPotentialEReal_eq_coe_of_convexHull H E S c hSne hc_ne hexp hzero
    have hconv := fixed_energy_as_convergence_of_convexHull d b r0 m M D hd hb hr0 hm hM hD
      K hK H hH P hPm hPM hPD w hw isBulk ε hε_pos hε_mode hAmp Pmeas ξ hdis E S c hSne hc_ne hexp hzero
    filter_upwards [hconv] with sample ⟨hD, htend⟩
    rw [hphi_eq]
    exact tendsto_ereal_of_tendsto_real (fun L => (latticeCells P L).card)
      (fun L => (X L sample - E • (1 : Matrix _ _ ℂ)).det) (amoebaPotentialReal H E) hD htend

end AmoebaRonkin.Pipeline.WP10a_Cor91
end
