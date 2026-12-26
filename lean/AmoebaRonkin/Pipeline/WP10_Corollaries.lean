/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Model
public import AmoebaRonkin.Pipeline.WP10a_Cor91
public import AmoebaRonkin.Pipeline.WP10b_Cor92
public import AmoebaRonkin.Pipeline.WP10c_Cor93

/-! # WP10: Section 9 Corollaries (`Corollary 9.1`, `Corollary 9.2`, `Corollary 9.3`)

Re-exports the proofs of all three Section 9 corollaries from their modular pipeline files:
- `cor_9_1_proof` (`WP10a_Cor91`): Every fixed energy `E ∈ ℂ` in `EReal` allowing `⊥ = -∞`.
- `cor_9_2_proof` (`WP10b_Cor92`): 1D multiband sections on any bounded interval `(a0, b0)`
  (`cl cr : Bool`) with fixed-width disordered ends or bulk superset.
- `cor_9_3_higher_dim_proof` & `cor_9_3_one_dim_proof` (`WP10c_Cor93`): Real and circular complex
  Gaussian disorder in `d ≥ 2` and `d = 1`. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Pipeline.WP10_Corollaries

open Matrix Finset Filter MeasureTheory ProbabilityTheory BigOperators
open scoped Topology ENNReal

/-- **Proof of Corollary 9.1** (`cor_9_1_every_fixed_energy`). -/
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
            atTop (nhds (amoebaPotentialEReal H E)) :=
  WP10a_Cor91.cor_9_1_proof d b r0 m M D hd hb hr0 hm hM hD

/-- **Proof of Corollary 9.2** (`cor_9_2_one_dim_fixed_width_ends`). -/
theorem cor_9_2_proof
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
        (if isBulk then Tendsto ε atTop (nhds 0) else ∃ C : ℝ, ∀ L : ℕ, ε L ≤ C) →
        Tendsto (fun L : ℕ => |Real.log (ε L)| / (L : ℝ)) atTop (nhds 0) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) [IsProbabilityMeasure Pmeas]
        (ξ : ℕ → ((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b) → Ω → ℂ),
        IsBoundedDisorderEnsemble Pmeas activePairs ξ →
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
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) :=
  WP10b_Cor92.cor_9_2_proof b r0 a0 b0 cl cr hb hr0 hab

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
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) :=
  WP10c_Cor93.cor_9_3_higher_dim_proof d b r0 m M D hd hb hr0 hm hM hD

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
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) :=
  WP10c_Cor93.cor_9_3_one_dim_proof b r0 a0 b0 cl cr hb hr0 hab

end AmoebaRonkin.Pipeline.WP10_Corollaries
end
