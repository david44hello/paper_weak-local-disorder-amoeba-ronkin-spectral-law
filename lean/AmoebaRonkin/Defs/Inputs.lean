/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AmoebaRonkin.Defs.Core

/-! # Legacy Abstract Input Interfaces for Supporting Deductions

This file packages legacy abstract input structures used only by the five superseded supporting
deductions in `AmoebaRonkin/Paper/Statements.lean`. The five compared main theorems in
`AmoebaRonkin/Paper/MainStatements.lean` do not import this file and prove the random-matrix
theorems directly in Lean. Non-vacuity of every legacy structure is proved in the `nv_*`
consistency witnesses. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin

open Filter Finset MeasureTheory

/-- Input interface for Theorem 1 (Section 1.1 & Sections 5–8) at a fixed energy on a measure
space `(Ω, μ)`: packages linear-or-faster cell growth `N_L ≥ c_N (L + 1)`, the large core minor
`D_0` (from projection-DPP concentration, Lemma 5.1), collar matching cardinality `m_*` and
perturbation amplitude `ε_L` satisfying `(m_*/N) |log ε_L| → 0`, the uniform upper bound on
`f_L(τ) = N⁻¹ 𝔼 log |Q(e^{iτ} ξ)|` and `logDet L ω / N L` (Lemma 7.1), the unit-circle Jensen
integral lower bound and equicontinuity modulus (Lemmas 7.2–7.3), the matched-variable
integration bound relating `𝔼 log |P|` to `f_L(0)`, and the Doob martingale lower-deviation
Markov bound (Lemma 7.4). Used only by the superseded supporting deduction in
`AmoebaRonkin/Paper/Statements.lean`; the compared theorem
`AmoebaRonkin.Paper.thm_1_universal_amoeba_ronkin_spectral_law` proves the full random-matrix
theorem directly without this structure. -/
structure AmoebaRonkinInput (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  d : ℕ
  hd : 2 ≤ d
  b : ℕ
  hb : 1 ≤ b
  φ : ℝ
  N : ℕ → ℕ
  hN_pos : ∀ L, 1 ≤ N L
  hN_growth : ∃ cN : ℝ, 0 < cN ∧ ∀ L, cN * ((L + 1 : ℕ) : ℝ) ≤ (N L : ℝ)
  mStar : ℕ → ℕ
  eps : ℕ → ℝ
  heps_pos : ∀ L, 0 < eps L
  hmStar_ratio : Tendsto (fun L => (mStar L : ℝ) / (N L : ℝ)) atTop (nhds 0)
  hAmp : Tendsto (fun L => ((mStar L : ℝ) * |Real.log (eps L)|) / (N L : ℝ)) atTop (nhds 0)
  D0 : ℕ → ℝ
  hD0_pos : ∀ L, 0 < D0 L
  errD0 : ℕ → ℝ
  herrD0 : Tendsto errD0 atTop (nhds 0)
  hD0_lb : ∀ L, φ - errD0 L ≤ Real.log (D0 L) / (N L : ℝ)
  f : ℕ → ℝ → ℝ
  errUp : ℕ → ℝ
  herrUp : Tendsto errUp atTop (nhds 0)
  hf_upper : ∀ L τ, f L τ ≤ φ + errUp L
  hf_int : ∀ L,
    Real.log ((eps L) ^ (mStar L) * D0 L) / (N L : ℝ) ≤
      (∫ τ in (0 : ℝ)..(2 * Real.pi), f L τ) / (2 * Real.pi)
  hf_intble : ∀ L, IntervalIntegrable (f L) MeasureTheory.volume 0 (2 * Real.pi)
  ω : ℝ → ℝ
  hω_zero : Tendsto ω (nhds 0) (nhds 0)
  hf_equicont : ∀ L τ, |f L τ - f L 0| ≤ ω |τ|
  Cint : ℝ
  hCint_nonneg : 0 ≤ Cint
  ELogP : ℕ → ℝ
  hELogP_lb : ∀ L, f L 0 - Cint * ((mStar L : ℝ) / (N L : ℝ)) ≤ ELogP L / (N L : ℝ)
  hELogP_ub : ∀ L, ELogP L / (N L : ℝ) ≤ φ + errUp L
  s0 : ℝ
  hs0_pos : 0 < s0
  C1 : ℝ
  hC1_pos : 0 < C1
  C2 : ℝ
  hC2_pos : 0 < C2
  logDet : ℕ → Ω → ℝ
  hlogDet_ub : ∀ L ω, logDet L ω / (N L : ℝ) ≤ φ + errUp L
  hlogDet_doob : ∀ δ > 0, ∀ L, ∀ s, 0 < s → s ≤ s0 / 4 →
    μ {ω | logDet L ω < (N L : ℝ) * (φ - δ)} ≤
      ENNReal.ofReal (Real.exp (-s * (ELogP L - (N L : ℝ) * (φ - δ)) + C1 * C2 * s ^ 2 * (N L : ℝ)))

/-- Input interface for Corollary 9.1 (surviving-coefficient vs. negative-ray dichotomy for a
nonzero symbol `P_E ≢ 0`, excluding the identically zero case `P_E ≡ 0`): packages a nonempty
finite exponent support `S_exp ⊂ ℝ^d`, nonzero Laurent coefficients `c_k`, and an upper bound
`R(u) ≤ C_up + max_{k ∈ S_exp} ⟨k, u⟩`. -/
structure FixedEnergyInput (d : ℕ) where
  Sexp : Finset (Fin d → ℝ)
  hSexp : Sexp.Nonempty
  coeff : (Fin d → ℝ) → ℂ
  hcoeff_ne : ∀ k ∈ Sexp, coeff k ≠ 0
  R : (Fin d → ℝ) → ℝ
  Cup : ℝ
  hR_ub : ∀ u : Fin d → ℝ, R u ≤ Cup + Sexp.sup' hSexp (fun k => euclidDot k u)

/-- Input interface for Corollary 9.2 (1D multiband sections with fixed-width disordered ends):
packages a fixed balanced minor log-magnitude `balLogD0 L` per size `L` (e.g., maximizing
`log |D_0|` over the finite balanced set) satisfying the balanced-event Markov lower bound
`R t - (R t - φ) / pG L - errTilt t L ≤ balLogD0 L / n L` for every fixed tilt `t` with
`t`-dependent error `errTilt t L → 0`, uniform balance probability floor `pG L ≥ pMin > 0`,
and the 1D amplitude condition `mEnd * |log (eps L)| / n L → 0`. -/
structure OneDimEndDisorderInput where
  φ : ℝ
  R : ℝ → ℝ
  hR_inf : ∀ ε > 0, ∃ t : ℝ, R t ≤ φ + ε
  n : ℕ → ℕ
  hn_pos : ∀ L, 1 ≤ n L
  pMin : ℝ
  hpMin_pos : 0 < pMin
  pG : ℕ → ℝ
  hpG_lb : ∀ L, pMin ≤ pG L
  hpG_le : ∀ L, pG L ≤ 1
  errTilt : ℝ → ℕ → ℝ
  herrTilt : ∀ t, Tendsto (errTilt t) atTop (nhds 0)
  balLogD0 : ℕ → ℝ
  hBal_markov : ∀ t L,
    R t - (R t - φ) / pG L - errTilt t L ≤ balLogD0 L / (n L : ℝ)
  mEnd : ℕ
  eps : ℕ → ℝ
  heps_pos : ∀ L, 0 < eps L
  hAmp1D : Tendsto (fun L => ((mEnd : ℝ) * |Real.log (eps L)|) / (n L : ℝ)) atTop (nhds 0)

/-- Input interface for Corollary 9.3 (real and complex Gaussian disorder in arbitrary dimension):
packages system sizes `N L ≥ 1` with polynomial growth `N L ≤ Cdeg * (L + 1)^deg` for some
degree `deg : ℕ`, entry-count constant `Cent > 0`, and collar widths `w L ≥ 0` with
`(w L / (L + 1)) * log (L + 1) → 0`. -/
structure GaussianDisorderInput where
  N : ℕ → ℕ
  hN_pos : ∀ L, 1 ≤ N L
  Cent : ℝ
  hCent_pos : 0 < Cent
  w : ℕ → ℝ
  hw_nonneg : ∀ L, 0 ≤ w L
  hw_log : Tendsto (fun L => (w L / ((L + 1 : ℕ) : ℝ)) * Real.log ((L + 1 : ℕ) : ℝ)) atTop (nhds 0)
  hN_poly : ∃ (Cdeg : ℝ) (deg : ℕ), 0 < Cdeg ∧ ∀ L, (N L : ℝ) ≤ Cdeg * (((L + 1 : ℕ) : ℝ) ^ deg)

/-- Input interface for Section 8 & Section 10.1 structural controls and non-differentiable
multiband crease benchmarks: packages a nonzero probe energy `E` inside the unit disk
(`0 < ‖E‖ < 1`) for the Ronkin function `decoupledTwoBandRonkin E` together with a base
function `R_C` minimized at `0` and locally constant on `‖u‖ ≤ δ0` for the crease
`R_H(u) = |u_0| + R_C(u)`. Clean nilpotent spectra and unit-circle pushforward are not
represented inside this legacy benchmark structure. -/
structure StructuralControlInput (d : ℕ) where
  hd : 1 ≤ d
  E : ℂ
  hE_pos : 0 < ‖E‖
  hE_lt : ‖E‖ < 1
  RC : (Fin d → ℝ) → ℝ
  hRC_min : ∀ u : Fin d → ℝ, RC 0 ≤ RC u
  δ0 : ℝ
  hδ0_pos : 0 < δ0
  hRC_const : ∀ u : Fin d → ℝ, ‖u‖ ≤ δ0 → RC u = RC 0

end AmoebaRonkin
end
