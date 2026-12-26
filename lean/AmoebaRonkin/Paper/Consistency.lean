/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import AmoebaRonkin.Defs.Model

/-! # Concrete Non-Vacuity and Consistency Witness for the Main Statements

Constructs an explicit physical system — the 2D scalar three-hop symbol
`F(z_1, z_2) = z_1 + z_2 + (z_1 z_2)^{-1}` on the unit square (`ρ ≡ 1`, `c = 0`), with
amplitude `ε_L = 1 / (L + 2)` and genuine i.i.d. `Uniform(0, 1)` (respectively `𝒩(0, 1)`)
probability spaces via `Measure.infinitePi` — and proves separate lemmas inhabiting the symbol,
domain (`d = 2` unit square), amplitude schedule (for bounded disorder and Gaussian collar), and
infinite-product bounded and Gaussian disorder hypotheses in `d = 2` (it does not construct 1D
intervals/end blocks or check `ε_L √(log L) → 0`). -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

/-- Unit square radial profile in dimension `d ≥ 1` (`c = 0`, `ρ ≡ 1`, `m = M = 1`, `D = 0`). -/
def unitSquareProfile (d : ℕ) : RadialProfile d where
  c := 0
  ρ := fun _ => 1
  m := 1
  M := 1
  D := 0
  hm := zero_lt_one
  hM := le_rfl
  hD := le_rfl
  hlo := fun _ _ => le_rfl
  hhi := fun _ _ => le_rfl
  hlip := fun _ _ _ _ => by simp

/-- The 2D scalar three-hop benchmark symbol `F(z_1, z_2) = z_1 + z_2 + (z_1 z_2)^{-1}`
(Figure 1 and Section 10.1 of the paper). -/
def threeHopSymbol : Symbol 2 1 :=
  Finsupp.single (![1, 0] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ) +
  Finsupp.single (![0, 1] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ) +
  Finsupp.single (![-1, -1] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ)

lemma symbolRange_threeHopSymbol_le : symbolRange threeHopSymbol ≤ 2 := by
  unfold symbolRange threeHopSymbol
  have hsub :
      (Finsupp.single (![1, 0] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ) +
       Finsupp.single (![0, 1] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ) +
       Finsupp.single (![-1, -1] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ)).support ⊆
      ({![1, 0], ![0, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by
    intro k hk
    have h1 := Finsupp.support_add hk
    simp only [mem_union] at h1
    rcases h1 with h12 | h3
    · have h2 := Finsupp.support_add h12
      simp only [mem_union] at h2
      rcases h2 with h1' | h2'
      · have := Finsupp.support_single_subset h1'
        simp only [mem_singleton] at this
        simp [this]
      · have := Finsupp.support_single_subset h2'
        simp only [mem_singleton] at this
        simp [this]
    · have := Finsupp.support_single_subset h3
      simp only [mem_singleton] at this
      simp [this]
  have hsup :
      (Finsupp.single (![1, 0] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ) +
       Finsupp.single (![0, 1] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ) +
       Finsupp.single (![-1, -1] : Fin 2 → ℤ) (1 : Matrix (Fin 1) (Fin 1) ℂ)).support.sup
        (fun k => Finset.univ.sup (fun j : Fin 2 => (k j).natAbs)) ≤ 1 := by
    refine Finset.sup_le fun k hk => ?_
    have hk' := hsub hk
    simp only [mem_insert, mem_singleton] at hk'
    rcases hk' with rfl | rfl | rfl <;>
    · refine Finset.sup_le fun j _ => ?_
      fin_cases j <;> decide
  exact Nat.add_le_add_left hsup 1

/-- Concrete uniform-on-`(0, 1]` probability measure on `ℝ`. -/
def unitIntervalProb : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitIntervalProb := by
  constructor
  simp [unitIntervalProb, Real.volume_Ioc]

/-- Index type for independent entries across all sizes `L` and directed orbital pairs. -/
abbrev EntryIndex (d b : ℕ) := ℕ × ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)

/-- Concrete i.i.d. `Uniform(0, 1]` probability space for `IsBoundedDisorderEnsemble`. -/
def uniformDisorderMeasure (d b : ℕ) : Measure (EntryIndex d b → ℝ) :=
  Measure.infinitePi (fun _ : EntryIndex d b => unitIntervalProb)

instance (d b : ℕ) : IsProbabilityMeasure (uniformDisorderMeasure d b) := by
  unfold uniformDisorderMeasure
  infer_instance

/-- Clamped `Uniform(0, 1]` entry variable coerced into `ℂ`. -/
def uniformDisorderRV {d b : ℕ} (L : ℕ)
    (e : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b))
    (sample : EntryIndex d b → ℝ) : ℂ :=
  ((max 0 (min 1 (sample (L, e))) : ℝ) : ℂ)

lemma uniformDisorder_isBounded {d b : ℕ}
    (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b))) :
    IsBoundedDisorderEnsemble (uniformDisorderMeasure d b) activePairs
      (uniformDisorderRV (d := d) (b := b)) := by
  refine ⟨1, 2, 1, le_rfl, by norm_num, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro L e _
    have h1 : Measurable (fun sample : EntryIndex d b → ℝ => sample (L, e)) :=
      measurable_pi_apply (L, e)
    have h2 : Measurable (fun x : ℝ => ((max 0 (min 1 x) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_const.max (measurable_const.min measurable_id))
    exact h2.comp h1
  · intro L
    have hind : iIndepFun (fun idx : EntryIndex d b => fun sample : EntryIndex d b → ℝ => sample idx)
        (uniformDisorderMeasure d b) := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun idx => measurable_pi_apply idx)]
      have hmap : ∀ idx : EntryIndex d b,
          (uniformDisorderMeasure d b).map (fun sample => sample idx) = unitIntervalProb := fun idx =>
        Measure.infinitePi_map_eval (μ := fun _ : EntryIndex d b => unitIntervalProb) idx
      simp only [hmap]
      have hid : (fun (sample : EntryIndex d b → ℝ) (idx : EntryIndex d b) => sample idx) = id := rfl
      rw [hid, Measure.map_id]
      rfl
    have hcomp := hind.comp (fun _ => fun x : ℝ => ((max 0 (min 1 x) : ℝ) : ℂ))
      (fun _ => Complex.continuous_ofReal.measurable.comp
        (measurable_const.max (measurable_const.min measurable_id)))
    exact hcomp.precomp (g := fun e : {p // p ∈ activePairs L} => (L, e.1))
      (fun e1 e2 h => Subtype.ext (Prod.mk.inj h).2)
  · intro L e _ sample
    rw [uniformDisorderRV, Complex.norm_real, Real.norm_eq_abs]
    have h0 : (0 : ℝ) ≤ max 0 (min 1 (sample (L, e))) := le_max_left _ _
    have h1 : max 0 (min 1 (sample (L, e))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_of_nonneg h0]
    exact h1
  · intro L e _ z t ht _
    have hmp : MeasurePreserving (fun sample : EntryIndex d b → ℝ => sample (L, e))
        (uniformDisorderMeasure d b) unitIntervalProb :=
      measurePreserving_eval_infinitePi (fun _ : EntryIndex d b => unitIntervalProb) (L, e)
    have hsub : {sample : EntryIndex d b → ℝ | ‖uniformDisorderRV L e sample - z‖ ≤ t} ⊆
        (fun sample : EntryIndex d b → ℝ => sample (L, e)) ⁻¹'
          ((Set.Ioc (0 : ℝ) 1)ᶜ ∪ Set.Icc (z.re - t) (z.re + t)) := by
      intro sample hs
      by_cases hmem : sample (L, e) ∈ Set.Ioc (0 : ℝ) 1
      · right
        have hclamp : max 0 (min 1 (sample (L, e))) = sample (L, e) := by
          rw [min_eq_right hmem.2, max_eq_right (le_of_lt hmem.1)]
        have hre : |sample (L, e) - z.re| ≤ t := by
          have h1 : |((uniformDisorderRV L e sample - z).re)| ≤ ‖uniformDisorderRV L e sample - z‖ :=
            Complex.abs_re_le_norm _
          have h2 : (uniformDisorderRV L e sample - z).re = sample (L, e) - z.re := by
            simp [uniformDisorderRV, hclamp]
          rw [h2] at h1
          exact h1.trans hs
        rw [abs_le] at hre
        exact ⟨by linarith, by linarith⟩
      · left
        exact hmem
    calc
      uniformDisorderMeasure d b {sample | ‖uniformDisorderRV L e sample - z‖ ≤ t}
          ≤ uniformDisorderMeasure d b ((fun sample => sample (L, e)) ⁻¹'
              ((Set.Ioc (0 : ℝ) 1)ᶜ ∪ Set.Icc (z.re - t) (z.re + t))) := measure_mono hsub
      _ = unitIntervalProb ((Set.Ioc (0 : ℝ) 1)ᶜ ∪ Set.Icc (z.re - t) (z.re + t)) := by
            rw [hmp.measure_preimage (MeasurableSet.union measurableSet_Ioc.compl measurableSet_Icc).nullMeasurableSet]
      _ ≤ unitIntervalProb (Set.Ioc (0 : ℝ) 1)ᶜ + unitIntervalProb (Set.Icc (z.re - t) (z.re + t)) :=
            measure_union_le _ _
      _ = 0 + unitIntervalProb (Set.Icc (z.re - t) (z.re + t)) := by
            simp [unitIntervalProb]
      _ ≤ volume (Set.Icc (z.re - t) (z.re + t)) := by
            rw [zero_add]
            exact Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (2 * t ^ (1 : ℝ)) := by
            rw [Real.volume_Icc, Real.rpow_one]
            congr 1
            ring

/-- Concrete i.i.d. standard real Gaussian probability space for `IsGaussianDisorderEnsemble`. -/
def gaussianDisorderMeasure (d b : ℕ) : Measure (EntryIndex d b → ℝ) :=
  Measure.infinitePi (fun _ : EntryIndex d b => gaussianReal 0 1)

instance (d b : ℕ) : IsProbabilityMeasure (gaussianDisorderMeasure d b) := by
  unfold gaussianDisorderMeasure
  infer_instance

/-- Real Gaussian entry variable coerced into `ℂ`. -/
def gaussianDisorderRV {d b : ℕ} (L : ℕ)
    (e : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b))
    (sample : EntryIndex d b → ℝ) : ℂ :=
  (sample (L, e) : ℂ)

lemma gaussianDisorder_isGaussian {d b : ℕ}
    (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b))) :
    IsGaussianDisorderEnsemble (gaussianDisorderMeasure d b) activePairs
      (gaussianDisorderRV (d := d) (b := b)) := by
  constructor
  · intro L
    have hind : iIndepFun (fun idx : EntryIndex d b => fun sample : EntryIndex d b → ℝ => sample idx)
        (gaussianDisorderMeasure d b) := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun idx => measurable_pi_apply idx)]
      have hmap : ∀ idx : EntryIndex d b,
          (gaussianDisorderMeasure d b).map (fun sample => sample idx) = gaussianReal 0 1 := fun idx =>
        Measure.infinitePi_map_eval (μ := fun _ : EntryIndex d b => gaussianReal 0 1) idx
      simp only [hmap]
      have hid : (fun (sample : EntryIndex d b → ℝ) (idx : EntryIndex d b) => sample idx) = id := rfl
      rw [hid, Measure.map_id]
      rfl
    have hcomp := hind.comp (fun _ => fun x : ℝ => (x : ℂ))
      (fun _ => Complex.continuous_ofReal.measurable)
    exact hcomp.precomp (g := fun e : {p // p ∈ activePairs L} => (L, e.1))
      (fun e1 e2 h => Subtype.ext (Prod.mk.inj h).2)
  · intro L e _
    left
    refine ⟨Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (L, e)), ?_, ?_⟩
    · intro sample; simp [gaussianDisorderRV]
    · have hfn : (fun sample : EntryIndex d b → ℝ => (gaussianDisorderRV L e sample).re) =
          (fun sample => sample (L, e)) := by
        ext sample; simp [gaussianDisorderRV]
      rw [hfn]
      exact Measure.infinitePi_map_eval (μ := fun _ : EntryIndex d b => gaussianReal 0 1) (L, e)

/-- Amplitude `ε_L = (L + 2)⁻¹` satisfies positivity, decay, and `(w(L)/L) |log ε_L| → 0`
for any `w(L) = L^α` with `α < 1` (covering both `defaultCollarWidth d` and `planarCollarWidth`). -/
lemma invAddTwo_amplitude_hypotheses (α : ℝ) (hα : α < 1) :
    let ε : ℕ → ℝ := fun L => ((L : ℝ) + 2)⁻¹
    (∀ L : ℕ, 0 < ε L) ∧
    Tendsto ε atTop (nhds 0) ∧
    (∃ C : ℝ, ∀ L : ℕ, ε L ≤ C) ∧
    Tendsto (fun L : ℕ => (((L : ℝ) ^ α) / (L : ℝ)) * |Real.log (ε L)|) atTop (nhds 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L; positivity
  · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · refine ⟨1, fun L => ?_⟩
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
  · have hpos : 0 < 1 - α := sub_pos.mpr hα
    have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ (1 - α)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero
    have hlog' : Tendsto (fun L : ℕ => Real.log ((L : ℝ) + 2) / ((L : ℝ) + 2) ^ (1 - α)) atTop (nhds 0) :=
      hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun L : ℕ => (((L : ℝ) + 2) / (L : ℝ)) ^ (1 - α)) atTop (nhds 1) := by
      have h1 : Tendsto (fun L : ℕ => (1 : ℝ) + 2 / (L : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun L : ℕ => ((L : ℝ) + 2) / (L : ℝ)) atTop (nhds 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with L hL
        have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
        field_simp [hLr]
      have h3 : ContinuousAt (fun x : ℝ => x ^ (1 - α)) 1 :=
        Real.continuousAt_rpow_const 1 (1 - α) (Or.inl one_ne_zero)
      have h4 := h3.tendsto.comp h2
      simpa [Function.comp_def] using h4
    have hprod : Tendsto (fun L : ℕ =>
        (Real.log ((L : ℝ) + 2) / ((L : ℝ) + 2) ^ (1 - α)) * (((L : ℝ) + 2) / (L : ℝ)) ^ (1 - α))
        atTop (nhds 0) := by
      simpa using hlog'.mul hratio
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hL2pos : (0 : ℝ) < (L : ℝ) + 2 := by linarith
    have hlog_ge : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith)
    rw [Real.log_inv, abs_neg, abs_of_nonneg hlog_ge]
    rw [Real.div_rpow (le_of_lt hL2pos) (le_of_lt hLpos)]
    have hne : ((L : ℝ) + 2) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hL2pos _).ne'
    have hrpow : (L : ℝ) ^ α / (L : ℝ) = ((L : ℝ) ^ (1 - α))⁻¹ := by
      rw [Real.rpow_sub hLpos, Real.rpow_one, inv_div]
    rw [hrpow]
    field_simp [hne]

end AmoebaRonkin
end
