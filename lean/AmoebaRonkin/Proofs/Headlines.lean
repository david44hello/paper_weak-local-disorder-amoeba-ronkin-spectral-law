/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Core
public import AmoebaRonkin.Defs.Inputs
import AmoebaRonkin.Proofs.Section2GeometryTilts
import AmoebaRonkin.Proofs.Section7DetRotation
import AmoebaRonkin.Proofs.Section5DPPAndFlow
import AmoebaRonkin.Proofs.Section8ExtBenchmarks

/-! # Non-Vacuity Witnesses & Conditional Headline Theorem Deductions -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Proofs.Headlines

open Filter Finset MeasureTheory

private lemma log_div_add_one_tendsto_zero :
    Tendsto (fun L : ℕ => Real.log ((L + 2 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := fun L : ℕ => (2 : ℝ) / Real.sqrt ((L + 1 : ℕ) : ℝ))
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL1 : (2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ L + 1 by omega)
    have hL2 : ((L + 2 : ℕ) : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) := by
      have : L + 2 ≤ 2 * (L + 1) := by omega
      exact_mod_cast this
    have hL2_ge1 : (1 : ℝ) ≤ ((L + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L + 2 by omega)
    have hsqrt_pos : 0 < Real.sqrt ((L + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog_nn : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg hL2_ge1
    rw [Real.norm_of_nonneg (div_nonneg hlog_nn (by linarith))]
    have hlog_le : Real.log ((L + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      have h1 : Real.log ((L + 2 : ℕ) : ℝ) ≤ Real.log (2 * ((L + 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith) hL2
      have h2 : Real.log (2 * ((L + 1 : ℕ) : ℝ)) = Real.log 2 + 2 * Real.log (Real.sqrt ((L + 1 : ℕ) : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by linarith), Real.log_sqrt (by linarith)]; ring
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h4 : Real.log (Real.sqrt ((L + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    calc Real.log ((L + 2 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
        ≤ (2 * Real.sqrt ((L + 1 : ℕ) : ℝ)) / ((L + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlog_le (by linarith)
      _ = 2 / Real.sqrt ((L + 1 : ℕ) : ℝ) := by
          have hsq : Real.sqrt ((L + 1 : ℕ) : ℝ) * Real.sqrt ((L + 1 : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt (by linarith)
          rw [div_eq_div_iff (by linarith) (ne_of_gt hsqrt_pos), mul_assoc, hsq]
  · have h1 : Tendsto (fun L : ℕ => ((L + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun L : ℕ => Real.sqrt ((L + 1 : ℕ) : ℝ)) atTop atTop :=
      Filter.tendsto_atTop.mpr (fun b => by
        filter_upwards [Filter.tendsto_atTop.mp h1 ((max b 0) ^ 2)] with L hL
        have h := Real.sqrt_le_sqrt hL
        rw [Real.sqrt_sq (le_max_right b 0)] at h
        exact le_trans (le_max_left b 0) h)
    have h3 : Tendsto (fun L : ℕ => (2 : ℝ) * (Real.sqrt ((L + 1 : ℕ) : ℝ))⁻¹) atTop (nhds (2 * 0)) :=
      (tendsto_inv_atTop_zero.comp h2).const_mul 2
    simpa [div_eq_mul_inv] using h3

theorem nv_amoeba_ronkin_input_proof :
    Nonempty (AmoebaRonkinInput Unit) := by
  have h1 : Tendsto (fun L : ℕ => ((L + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
  refine ⟨{
    μ := Measure.dirac ()
    d := 2
    hd := le_rfl
    b := 1
    hb := le_rfl
    φ := 1
    N := fun L => L + 1
    hN_pos := fun L => Nat.succ_pos L
    hN_growth := ⟨1, zero_lt_one, fun L => by simp⟩
    mStar := fun _ => 1
    eps := fun L => 1 / ((L + 2 : ℕ) : ℝ)
    heps_pos := fun L => by positivity
    hmStar_ratio := by simpa [one_div] using h1
    hAmp := by
      have hEq : (fun L : ℕ => ((1 : ℕ) : ℝ) * |Real.log (1 / ((L + 2 : ℕ) : ℝ))| / ((L + 1 : ℕ) : ℝ)) =
          (fun L : ℕ => Real.log ((L + 2 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) := by
        ext L
        rw [Nat.cast_one, one_mul, one_div, Real.log_inv, abs_neg,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L + 2 by omega)))]
      rw [hEq]
      exact log_div_add_one_tendsto_zero
    D0 := fun L => Real.exp ((L + 1 : ℕ) : ℝ)
    hD0_pos := fun L => Real.exp_pos _
    errD0 := fun _ => 0
    herrD0 := tendsto_const_nhds
    hD0_lb := fun L => by
      have hne : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
      rw [Real.log_exp, div_self hne, sub_zero]
    f := fun _ _ => 1
    errUp := fun _ => 0
    herrUp := tendsto_const_nhds
    hf_upper := fun _ _ => by simp
    hf_int := fun L => by
      have hNpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        div_self h2pi, pow_one]
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp, one_div, Real.log_inv]
      have hlog_nn : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ L + 2 by omega))
      rw [div_le_one hNpos]
      linarith
    hf_intble := fun _ => intervalIntegrable_const
    ω := fun _ => 0
    hω_zero := tendsto_const_nhds
    hf_equicont := fun _ _ => by simp
    Cint := 0
    hCint_nonneg := le_rfl
    ELogP := fun L => ((L + 1 : ℕ) : ℝ)
    hELogP_lb := fun L => by
      have hne : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
      rw [div_self hne]; simp
    hELogP_ub := fun L => by
      have hne : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
      rw [div_self hne]; simp
    s0 := 1
    hs0_pos := zero_lt_one
    C1 := 1
    hC1_pos := zero_lt_one
    C2 := 1
    hC2_pos := zero_lt_one
    logDet := fun L _ => ((L + 1 : ℕ) : ℝ)
    hlogDet_ub := fun L _ => by
      have hne : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
      rw [div_self hne]; simp
    hlogDet_doob := fun δ hδ L _ _ _ => by
      have hEmpty : {ω : Unit | ((L + 1 : ℕ) : ℝ) < ((L + 1 : ℕ) : ℝ) * (1 - δ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      rw [hEmpty, measure_empty]
      exact zero_le
  }⟩

theorem nv_fixed_energy_input_proof :
    Nonempty (FixedEnergyInput 2) := by
  refine ⟨{
    Sexp := {![1, 0], ![0, 1], ![-1, -1]}
    hSexp := by simp
    coeff := fun _ => 1
    hcoeff_ne := fun _ _ => one_ne_zero
    R := fun u => ({![1, 0], ![0, 1], ![-1, -1]} : Finset (Fin 2 → ℝ)).sup' (by simp) (fun k => euclidDot k u)
    Cup := 0
    hR_ub := fun u => by simp
  }⟩

theorem nv_one_dim_end_disorder_input_proof :
    Nonempty OneDimEndDisorderInput := by
  refine ⟨{
    φ := 0
    R := fun _ => 0
    hR_inf := fun ε hε => ⟨0, by linarith⟩
    n := fun L => L + 1
    hn_pos := fun L => Nat.succ_pos L
    pMin := 1
    hpMin_pos := zero_lt_one
    pG := fun _ => 1
    hpG_lb := fun _ => le_rfl
    hpG_le := fun _ => le_rfl
    errTilt := fun _ _ => 0
    herrTilt := fun _ => tendsto_const_nhds
    balLogD0 := fun _ => 0
    hBal_markov := fun _ _ => by simp
    mEnd := 1
    eps := fun _ => 1
    heps_pos := fun _ => zero_lt_one
    hAmp1D := by simp
  }⟩

theorem nv_gaussian_disorder_input_proof :
    Nonempty GaussianDisorderInput := by
  refine ⟨{
    N := fun L => L + 1
    hN_pos := fun L => Nat.succ_pos L
    Cent := 1
    hCent_pos := zero_lt_one
    w := fun _ => 0
    hw_nonneg := fun _ => le_rfl
    hw_log := by simp
    hN_poly := ⟨1, 1, zero_lt_one, fun L => by simp⟩
  }⟩

theorem nv_structural_control_input_proof :
    Nonempty (StructuralControlInput 2) := by
  set E0 : ℂ := (4 / 10 : ℝ) + (3 / 10 : ℝ) * Complex.I
  have hE0_norm : ‖E0‖ = 1 / 2 := by
    have hsq : Complex.normSq E0 = (1 / 2 : ℝ) ^ 2 := by
      simp [E0, Complex.normSq_apply]; norm_num
    rw [Complex.norm_def, hsq, Real.sqrt_sq (by norm_num)]
  refine ⟨{
    hd := by omega
    E := E0
    hE_pos := by rw [hE0_norm]; norm_num
    hE_lt := by rw [hE0_norm]; norm_num
    RC := fun _ => 0
    hRC_min := fun _ => le_rfl
    δ0 := 1
    hδ0_pos := zero_lt_one
    hRC_const := fun _ _ => rfl
  }⟩

private lemma borel_cantelli_of_exp_decay {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Set Ω) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ᶠ L in atTop, μ (E L) ≤ ENNReal.ofReal (Real.exp (-c * ((L + 1 : ℕ) : ℝ)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, ω ∉ E L := by
  rcases Filter.eventually_atTop.mp hbound with ⟨L0, hL0⟩
  set r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos (-c)
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun L : ℕ => r ^ (L + 1)) :=
    (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1).comp_injective (add_left_injective 1)
  have hbad_zero : μ {ω | ¬ ∀ᶠ L in atTop, ω ∉ E L} = 0 := by
    apply le_antisymm _ zero_le
    have hle_tail : ∀ M : ℕ, L0 ≤ M →
        μ {ω | ¬ ∀ᶠ L in atTop, ω ∉ E L} ≤ ENNReal.ofReal (∑' k : ℕ, r ^ (M + k + 1)) := by
      intro M hM
      have hsub : {ω | ¬ ∀ᶠ L in atTop, ω ∉ E L} ⊆ ⋃ k : ℕ, E (M + k) := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, not_exists, not_forall, not_not] at hω
        rcases hω M with ⟨L, hML, hEL⟩
        refine Set.mem_iUnion.mpr ⟨L - M, ?_⟩
        rwa [Nat.add_sub_of_le hML]
      calc μ {ω | ¬ ∀ᶠ L in atTop, ω ∉ E L}
          ≤ μ (⋃ k : ℕ, E (M + k)) := measure_mono hsub
        _ ≤ ∑' k : ℕ, μ (E (M + k)) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ (M + k + 1)) := by
            apply ENNReal.tsum_le_tsum
            intro k
            have h1 := hL0 (M + k) (by omega)
            have hexp : Real.exp (-c * ((M + k + 1 : ℕ) : ℝ)) = r ^ (M + k + 1) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            rwa [hexp] at h1
        _ = ENNReal.ofReal (∑' k : ℕ, r ^ (M + k + 1)) := by
            symm
            exact ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg (le_of_lt hr_pos) _)
              (hgeom.comp_injective (add_right_injective M))
    have htail_zero : Tendsto (fun M : ℕ => ENNReal.ofReal (∑' k : ℕ, r ^ (M + k + 1))) atTop (nhds 0) := by
      have hEq : (fun M : ℕ => ∑' k : ℕ, r ^ (M + k + 1)) =
          (fun M : ℕ => r ^ (M + 1) * (1 - r)⁻¹) := by
        ext M
        have h1 : (fun k : ℕ => r ^ (M + k + 1)) = fun k : ℕ => r ^ (M + 1) * r ^ k := by
          ext k; rw [← pow_add]; congr 1; omega
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1]
      have hreal : Tendsto (fun M : ℕ => ∑' k : ℕ, r ^ (M + k + 1)) atTop (nhds 0) := by
        rw [hEq]
        have hp : Tendsto (fun M : ℕ => r ^ (M + 1)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr_pos) hr_lt1).comp (tendsto_add_atTop_nat 1)
        simpa using hp.mul_const (1 - r)⁻¹
      have ht : Tendsto (ENNReal.ofReal ∘ fun M : ℕ => ∑' k : ℕ, r ^ (M + k + 1)) atTop (nhds 0) := by
        simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      exact ht
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htail_zero
      (Filter.eventually_atTop.mpr ⟨L0, hle_tail⟩)
  rwa [MeasureTheory.ae_iff]

theorem thm_1_amoeba_ronkin_spectral_law_proof
    {Ω : Type} [MeasurableSpace Ω] (inp : AmoebaRonkinInput Ω) :
    Tendsto (fun L => inp.f L 0) atTop (nhds inp.φ) ∧
    Tendsto (fun L => inp.ELogP L / (inp.N L : ℝ)) atTop (nhds inp.φ) ∧
    (∀ δ > 0, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ L in atTop,
        inp.μ {ω | inp.logDet L ω < (inp.N L : ℝ) * (inp.φ - δ)} ≤
          ENNReal.ofReal (Real.exp (-c * (inp.N L : ℝ)))) ∧
    (∀ᵐ ω ∂inp.μ, Tendsto (fun L => inp.logDet L ω / (inp.N L : ℝ)) atTop (nhds inp.φ)) := by
  set errLow : ℕ → ℝ := fun L => inp.errD0 L + ((inp.mStar L : ℝ) * |Real.log (inp.eps L)|) / (inp.N L : ℝ)
  have herrLow : Tendsto errLow atTop (nhds 0) := by
    simpa [errLow] using inp.herrD0.add inp.hAmp
  have hf_low : ∀ L, inp.φ - errLow L ≤ (∫ τ in (0 : ℝ)..(2 * Real.pi), inp.f L τ) / (2 * Real.pi) := by
    intro L
    have hNpos : (0 : ℝ) < (inp.N L : ℝ) := by exact_mod_cast inp.hN_pos L
    have hQ0 : Real.log ((inp.eps L) ^ (inp.mStar L) * inp.D0 L) / (inp.N L : ℝ) =
        ((inp.mStar L : ℝ) * Real.log (inp.eps L)) / (inp.N L : ℝ) + Real.log (inp.D0 L) / (inp.N L : ℝ) := by
      rw [Real.log_mul (pow_ne_zero _ (ne_of_gt (inp.heps_pos L))) (ne_of_gt (inp.hD0_pos L)),
        Real.log_pow, add_div]
    have habs : -(((inp.mStar L : ℝ) * |Real.log (inp.eps L)|) / (inp.N L : ℝ)) ≤
        ((inp.mStar L : ℝ) * Real.log (inp.eps L)) / (inp.N L : ℝ) := by
      rw [← neg_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
      have h1 : -|Real.log (inp.eps L)| ≤ Real.log (inp.eps L) := neg_abs_le _
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (inp.mStar L))
      linarith
    have hlb : inp.φ - errLow L ≤ Real.log ((inp.eps L) ^ (inp.mStar L) * inp.D0 L) / (inp.N L : ℝ) := by
      rw [hQ0]
      dsimp only [errLow]
      linarith [inp.hD0_lb L]
    exact le_trans hlb (inp.hf_int L)
  have hf0 : Tendsto (fun L => inp.f L 0) atTop (nhds inp.φ) :=
    Proofs.Section7DetRotation.jensen_poly_lower_and_equicontinuity_limit_proof.2
      inp.φ inp.f errLow inp.errUp inp.ω herrLow inp.herrUp inp.hω_zero
      inp.hf_intble inp.hf_upper hf_low inp.hf_equicont
  have hELogP : Tendsto (fun L => inp.ELogP L / (inp.N L : ℝ)) atTop (nhds inp.φ) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun L => inp.f L 0 - inp.Cint * ((inp.mStar L : ℝ) / (inp.N L : ℝ)))
      (h := fun L => inp.φ + inp.errUp L)
    · simpa using hf0.sub (inp.hmStar_ratio.const_mul inp.Cint)
    · simpa using tendsto_const_nhds.add inp.herrUp
    · exact inp.hELogP_lb
    · exact inp.hELogP_ub
  have hConc : ∀ δ > 0, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ L in atTop,
        inp.μ {ω | inp.logDet L ω < (inp.N L : ℝ) * (inp.φ - δ)} ≤
          ENNReal.ofReal (Real.exp (-c * (inp.N L : ℝ))) := by
    intro δ hδ
    have hOpt := Proofs.Section7DetRotation.subexponential_martingale_tail_optimization_proof.2
      inp.φ inp.s0 inp.C1 inp.C2 δ inp.N inp.ELogP
      (fun L d => (inp.μ {ω | inp.logDet L ω < (inp.N L : ℝ) * (inp.φ - d)}).toReal)
      inp.hs0_pos inp.hC1_pos inp.hC2_pos hδ inp.hN_pos hELogP
      (fun L s hs1 hs2 => by
        have hμ := inp.hlogDet_doob δ hδ L s hs1 hs2
        exact ENNReal.toReal_le_of_le_ofReal (le_of_lt (Real.exp_pos _)) hμ)
    rcases hOpt with ⟨c, hc, hev⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev] with L hL
    have hfin : inp.μ {ω | inp.logDet L ω < (inp.N L : ℝ) * (inp.φ - δ)} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (inp.hlogDet_doob δ hδ L (inp.s0 / 4) (div_pos inp.hs0_pos (by norm_num)) le_rfl)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hL
  have hAS : ∀ᵐ ω ∂inp.μ, Tendsto (fun L => inp.logDet L ω / (inp.N L : ℝ)) atTop (nhds inp.φ) := by
    rcases inp.hN_growth with ⟨cN, hcN_pos, hcN⟩
    have hEach : ∀ k : ℕ, ∀ᵐ ω ∂inp.μ,
        ∀ᶠ L in atTop, ¬ (inp.logDet L ω < (inp.N L : ℝ) * (inp.φ - (1 : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
      intro k
      have hδ : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      rcases hConc _ hδ with ⟨c, hc, hev⟩
      apply borel_cantelli_of_exp_decay inp.μ _ (c * cN) (mul_pos hc hcN_pos)
      filter_upwards [hev] with L hL
      refine le_trans hL (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have h1 := mul_le_mul_of_nonneg_left (hcN L) (le_of_lt hc)
      linarith
    have hAll : ∀ᵐ ω ∂inp.μ, ∀ k : ℕ,
        ∀ᶠ L in atTop, ¬ (inp.logDet L ω < (inp.N L : ℝ) * (inp.φ - (1 : ℝ) / ((k + 1 : ℕ) : ℝ))) :=
      ae_all_iff.mpr hEach
    filter_upwards [hAll] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hevUp := (Metric.tendsto_atTop.mp inp.herrUp) ε hε
    rcases Filter.eventually_atTop.mp (hω k) with ⟨N1, hN1⟩
    rcases hevUp with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun L hL => ?_⟩
    have hL1 : N1 ≤ L := le_trans (le_max_left _ _) hL
    have hL2 : N2 ≤ L := le_trans (le_max_right _ _) hL
    have hNpos : (0 : ℝ) < (inp.N L : ℝ) := by exact_mod_cast inp.hN_pos L
    have hlb : inp.φ - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ inp.logDet L ω / (inp.N L : ℝ) := by
      have h1 := not_lt.mp (hN1 L hL1)
      rw [le_div_iff₀ hNpos]
      linarith
    have hub : inp.logDet L ω / (inp.N L : ℝ) < inp.φ + ε := by
      have h1 := hN2 L hL2
      rw [Real.dist_eq, sub_zero] at h1
      have h2 := lt_of_le_of_lt (le_abs_self _) h1
      linarith [inp.hlogDet_ub L ω]
    rw [Real.dist_eq, abs_lt]
    push_cast at hlb
    exact ⟨by linarith, by linarith⟩
  exact ⟨hf0, hELogP, hConc, hAS⟩

theorem cor_9_1_every_fixed_energy_dichotomy_proof
    {d : ℕ} (inp : FixedEnergyInput d) :
    ((0 : Fin d → ℝ) ∈ convexHull ℝ (inp.Sexp : Set (Fin d → ℝ)) →
      (∃ cMin : ℝ, 0 < cMin ∧ ∀ k ∈ inp.Sexp, cMin ≤ ‖inp.coeff k‖) ∧
      (∀ u : Fin d → ℝ, ∃ k ∈ inp.Sexp, 0 ≤ euclidDot k u)) ∧
    ((0 : Fin d → ℝ) ∉ convexHull ℝ (inp.Sexp : Set (Fin d → ℝ)) →
      ∃ v : Fin d → ℝ, Tendsto (fun t : ℝ => inp.R (t • v)) atTop atBot) := by
  have hDich := Proofs.Section8ExtBenchmarks.convex_hull_zero_separation_dichotomy_proof inp.Sexp inp.hSexp
  refine ⟨?_, ?_⟩
  · intro hIn
    refine ⟨?_, hDich.1 hIn⟩
    refine ⟨inp.Sexp.inf' inp.hSexp (fun k => ‖inp.coeff k‖), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro k hk
      exact norm_pos_iff.mpr (inp.hcoeff_ne k hk)
    · intro k hk
      exact Finset.inf'_le (fun k => ‖inp.coeff k‖) hk
  · intro hOut
    rcases hDich.2 hOut with ⟨v, _, hTend⟩
    refine ⟨v, tendsto_atBot_mono (fun t => inp.hR_ub (t • v)) (hTend inp.Cup)⟩

theorem cor_9_2_one_dim_fixed_width_ends_proof
    (inp : OneDimEndDisorderInput) :
    (∀ ε > 0, ∀ᶠ L in atTop, inp.φ - ε ≤ inp.balLogD0 L / (inp.n L : ℝ)) ∧
    (∀ ε > 0, ∀ᶠ L in atTop,
      inp.φ - ε ≤ (inp.balLogD0 L + (inp.mEnd : ℝ) * Real.log (inp.eps L)) / (inp.n L : ℝ)) := by
  have hBase : ∀ ε > 0, ∀ᶠ L in atTop, inp.φ - ε ≤ inp.balLogD0 L / (inp.n L : ℝ) :=
    Proofs.Section8ExtBenchmarks.one_dim_balanced_minor_markov_bound_proof.{0}.2
      inp.φ inp.pMin inp.R inp.pG (fun L => inp.balLogD0 L / (inp.n L : ℝ)) inp.errTilt
      inp.hpMin_pos inp.hR_inf (fun L => ⟨inp.hpG_lb L, inp.hpG_le L⟩) inp.herrTilt inp.hBal_markov
  refine ⟨hBase, ?_⟩
  intro ε hε
  have h1 := hBase (ε / 2) (by linarith)
  have h2 := Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp inp.hAmp1D) (ε / 2) (by linarith))
  filter_upwards [h1, h2] with L hL1 hL2
  have hnpos : (0 : ℝ) < (inp.n L : ℝ) := by exact_mod_cast inp.hn_pos L
  rw [Real.dist_eq, sub_zero] at hL2
  have h3 : ((inp.mEnd : ℝ) * |Real.log (inp.eps L)|) / (inp.n L : ℝ) < ε / 2 :=
    lt_of_le_of_lt (le_abs_self _) hL2
  have h4 : -(((inp.mEnd : ℝ) * |Real.log (inp.eps L)|) / (inp.n L : ℝ)) ≤
      ((inp.mEnd : ℝ) * Real.log (inp.eps L)) / (inp.n L : ℝ) := by
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hnpos)
    have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (inp.eps L))) (Nat.cast_nonneg inp.mEnd)
    linarith
  rw [add_div]
  linarith

theorem cor_9_3_gaussian_disorder_extension_proof
    (inp : GaussianDisorderInput) :
    (∀ L : ℕ,
      let T : ℝ := Real.sqrt (10 * Real.log (2 * (inp.N L : ℝ)))
      inp.Cent * (inp.N L : ℝ) * Real.exp (-T ^ 2 / 2) =
        (inp.Cent / 32) / ((inp.N L : ℝ) ^ (4 : ℕ))) ∧
    Tendsto (fun L =>
      (inp.w L / ((L + 1 : ℕ) : ℝ)) *
        (1 + Real.log (1 + Real.sqrt (10 * Real.log (2 * (inp.N L : ℝ)))))) atTop (nhds 0) := by
  refine ⟨fun L => (Proofs.Section7DetRotation.gaussian_truncation_and_tail_split_proof.1
    (inp.N L) inp.Cent (inp.hN_pos L)).2, ?_⟩
  rcases inp.hN_poly with ⟨Cdeg, deg, hCdeg, hPoly⟩
  exact Proofs.Section7DetRotation.gaussian_truncation_and_tail_split_proof.2.2
    inp.N inp.w Cdeg deg hCdeg inp.hN_pos hPoly inp.hw_nonneg inp.hw_log

theorem thm_structural_controls_and_crease_benchmarks_proof
    {d : ℕ} (inp : StructuralControlInput d) :
    (decoupledTwoBandRonkin inp.E 0 = 0 ∧
      2 * Real.log ‖inp.E‖ < decoupledTwoBandRonkin inp.E 0) ∧
    (let RH : (Fin d → ℝ) → ℝ := fun u => |u ⟨0, inp.hd⟩| + inp.RC u
     let e0 : Fin d → ℝ := Pi.single ⟨0, inp.hd⟩ 1
     (∀ u, RH 0 ≤ RH u) ∧
     (∀ t : ℝ, 0 < t → t ≤ inp.δ0 → (RH (t • e0) - RH 0) / t = 1) ∧
     (∀ t : ℝ, -inp.δ0 ≤ t → t < 0 → (RH (t • e0) - RH 0) / t = -1)) :=
  ⟨Proofs.Section8ExtBenchmarks.decoupled_twoband_ronkin_and_shift_contrast_proof.2.1
      inp.E inp.hE_pos inp.hE_lt,
    Proofs.Section8ExtBenchmarks.multiband_crease_symmetry_and_forward_diff_proof.{0, 0}.2.1
      inp.hd inp.RC inp.δ0 inp.hδ0_pos inp.hRC_min inp.hRC_const⟩

end AmoebaRonkin.Proofs.Headlines
end
