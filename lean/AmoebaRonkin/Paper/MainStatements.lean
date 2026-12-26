/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Model
import AmoebaRonkin.Pipeline.WP9b_Theorem1Assembly
import AmoebaRonkin.Pipeline.WP10_Corollaries

/-! # Real-Object Main Theorem Statements

Exact formalizations of the four main results of *Weak Local Disorder Restores the
Amoeba–Ronkin Spectral Law in Non-Hermitian Lattices*:
- `thm_1_universal_amoeba_ronkin_spectral_law` (Theorem 1, §1.1)
- `cor_9_1_every_fixed_energy` (Corollary 9.1, §9)
- `cor_9_2_one_dim_fixed_width_ends` (Corollary 9.2, §9)
- `cor_9_3_gaussian_disorder_higher_dim` and `cor_9_3_gaussian_disorder_one_dim` (Corollary 9.3, §9)

Every statement is written directly on the paper's actual finite-range matrix Laurent symbols,
Lipschitz-radial domains, lattice sections, independent local disorder ensembles, empirical
eigenvalue measures, and distributional Laplacian. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin.Paper

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

/-- **Theorem 1** (Universal amoeba–Ronkin spectral law under vanishing local disorder, §1.1):
For every dimension `d ≥ 2`, band count `b ≥ 1`, hopping range bound `r_0 ≥ 1`, and radial
profile bounds `0 < m ≤ M`, `D ≥ 0`, there exists a fixed range threshold
`K_* = K_*(d, b, r_0, m, M, D)` such that for every integer `K ≥ K_*`, every finite-range
`b × b` matrix Laurent symbol `H` with `symbolRange H ≤ r_0`, every positive Lipschitz-radial
domain `P` with bounds `(m, M, D)`, collar width `w(L) = L^{1 - 1/(2(d+10))}` (or `w(L) = L^{7/8}`
in `d = 2`), either (1) boundary-collar disorder on `B_L` with `0 < ε_L ≤ C` or (2) local bulk
disorder on `Λ_L` with `ε_L → 0`, under `(w(L)/L) |log ε_L| → 0` and independent uniformly bounded
uniformly anti-concentrated entries `ξ_e` (eq. (1)), the perturbed matrix `X_L = T_L + ε_L Ξ_L`
satisfies almost surely:
1. at every fixed nonexceptional energy `E ∈ ℂ` (`[z^0] P_E ≠ 0`), eventually `det(X_L - E I) ≠ 0`
   and `N⁻¹ log |det(X_L - E I)| → φ(E)`;
2. jointly for planar Lebesgue-a.e. `E ∈ ℂ`, `N⁻¹ log |det(X_L - E I)| → φ(E)`;
3. weak convergence of the empirical spectral measure `(b N)⁻¹ ∑ δ_{λ_j(X_L)}` to a Borel
   probability measure `μ_lim` satisfying `μ_lim = (2 π b)⁻¹ Δ_E φ` (which determines `μ_lim`
   uniquely). -/
theorem thm_1_universal_amoeba_ronkin_spectral_law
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
        (∀ E : ℂ, constCoeffCharPoly H E ≠ 0 →
          ∀ᵐ sample ∂Pmeas,
            (∀ᶠ L : ℕ in atTop, (X L sample - E • (1 : Matrix _ _ ℂ)).det ≠ 0) ∧
            Tendsto (fun L : ℕ =>
              ((latticeCells P L).card : ℝ)⁻¹ *
                Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
              atTop (nhds (amoebaPotentialReal H E))) ∧
        (∀ᵐ sample ∂Pmeas, ∀ᵐ E : ℂ ∂(volume : Measure ℂ),
          Tendsto (fun L : ℕ =>
            ((latticeCells P L).card : ℝ)⁻¹ *
              Real.log ‖(X L sample - E • (1 : Matrix _ _ ℂ)).det‖)
            atTop (nhds (amoebaPotentialReal H E))) ∧
        (∃ μ_lim : Measure ℂ,
          IsProbabilityMeasure μ_lim ∧
          IsDistributionalLaplacianPotential b (amoebaPotentialReal H) μ_lim ∧
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) :=
  Pipeline.WP9b_Theorem1Assembly.thm_1_proof d b r0 m M D hd hb hr0 hm hM hD

/-- **Corollary 9.1** (Every fixed energy, with extended-real values, §9):
Under the exact hypotheses of Theorem 1, for EVERY fixed complex energy `E ∈ ℂ` (without the
nonexceptional condition `[z^0] P_E ≠ 0`), the normalized extended-real log-determinant
`N⁻¹ log |det(X_L - E I)| ∈ [-∞, ∞)` converges almost surely in `EReal` to the extended-real
amoeba potential `amoebaPotentialEReal H E` (allowing the value `⊥ = -∞`, with null set
possibly depending on `E`). -/
theorem cor_9_1_every_fixed_energy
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
  Pipeline.WP10_Corollaries.cor_9_1_proof d b r0 m M D hd hb hr0 hm hM hD

/-- **Corollary 9.2** (One-dimensional multiband sections with fixed-width disordered ends, §9):
For `d = 1`, any band count `b ≥ 1`, any bounded interval with endpoints `a_0 < b_0` (open,
closed, or half-open, controlled by `cl cr : Bool`), and any finite-range `b × b` matrix Laurent
symbol `H` with `symbolRange H ≤ r_0`, there exists a fixed end width `M_*` such that for any
`M_end ≥ M_*`, adding `ε_L ξ_e` either (1) on all directed orbital pairs within the left `M_end`
sites or within the right `M_end` sites (no cross-end edges) with `0 < ε_L ≤ C`, or (2) on any
fixed-range bulk pair family `activePairs L` with `endPairs1D ⊆ activePairs L ⊆ activeOrbitalPairs K`
(for `K + 1 ≥ M_end`) and `ε_L → 0`, under `|log ε_L| / L → 0` and independent bounded
anti-concentrated disorder (eq. (1)), yields almost-sure potential convergence at every fixed
`E ∈ ℂ` (in `EReal`, combining Corollary 9.2 with the argument of Corollary 9.1 in `d = 1`),
jointly at planar-a.e. `E`, and weak convergence of the empirical spectral measure to a Borel
probability measure `μ_lim = (2 π b)⁻¹ Δ_E φ`. -/
theorem cor_9_2_one_dim_fixed_width_ends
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
  Pipeline.WP10_Corollaries.cor_9_2_proof b r0 a0 b0 cl cr hb hr0 hab

/-- **Corollary 9.3(a)** (Real and circular complex Gaussian disorder in `d ≥ 2`, §9):
In dimensions `d ≥ 2`, independent standard real Gaussian or standard circular complex Gaussian
entries may be used in the collar (under `(w/L)|log ε_L| → 0` and `0 < ε_L ≤ C`) or in the bulk
(assuming additionally `ε_L √(log L) → 0`), yielding the same almost-sure fixed-`E` (`EReal`),
planar-a.e., and weak empirical spectral measure convergence as Theorem 1 and Corollary 9.1. -/
theorem cor_9_3_gaussian_disorder_higher_dim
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
  Pipeline.WP10_Corollaries.cor_9_3_higher_dim_proof d b r0 m M D hd hb hr0 hm hM hD

/-- **Corollary 9.3(b)** (Real and circular complex Gaussian disorder in `d = 1`, §9):
In dimension `d = 1` on any bounded interval with endpoints `a_0 < b_0` (open, closed, or
half-open), independent standard real Gaussian or standard circular complex Gaussian entries may
be used on fixed-width ends (under `|log ε_L| / L → 0` and `0 < ε_L ≤ C`) or in any fixed-range
bulk support containing both end blocks (`K + 1 ≥ M_end`, assuming additionally
`ε_L √(log L) → 0`), yielding the same almost-sure fixed-`E` (`EReal`), planar-a.e., and weak
empirical spectral measure convergence as Corollary 9.2. -/
theorem cor_9_3_gaussian_disorder_one_dim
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
  Pipeline.WP10_Corollaries.cor_9_3_one_dim_proof b r0 a0 b0 cl cr hb hr0 hab

end AmoebaRonkin.Paper
end
