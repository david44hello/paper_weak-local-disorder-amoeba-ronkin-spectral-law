/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The spectral law of a locally closed pair of opposite shifts

Order one orbital chain forward and the other backward. Only the two turns
of the resulting cycle mix orbitals, each at a single end of the chain.
This deterministic model extends the two-band example of Section 8.
It does not assert the full random lattice law of Theorem 1.
-/

@[expose] public section
noncomputable section

namespace LoopSpectrum
open Filter
open scoped Topology

/-- Two oppositely ordered chains of length L+1. -/
abbrev Site (L : ℕ) := Fin (2 * (L + 1))

/-- Diagonal potential v and directed hopping weights w, including both turns. -/
def loopMatrix {L : ℕ} (v w : Site L → ℂ) : Matrix (Site L) (Site L) ℂ :=
  Matrix.diagonal v + Matrix.of fun i j => if j = finRotate (2 * (L + 1)) i then w i else 0

/-- Geometric mean of the hopping moduli, zero if any link is missing. -/
def radius {L : ℕ} (w : Site L → ℂ) : ℝ :=
  ‖∏ i, w i‖ ^ ((2 * ((L : ℝ) + 1))⁻¹)

/-- Average over the eigenvalues with algebraic multiplicities. -/
def spectralMean {L : ℕ} (A : Matrix (Site L) (Site L) ℂ) (f : ℂ → ℂ) : ℂ :=
  (A.charpoly.roots.map f).sum / (2 * ((L : ℂ) + 1))

/-- For arbitrary complex hopping weights with limiting geometric mean r ≥ 0
and uniformly vanishing diagonal, all eigenvalue moduli converge uniformly to r.
The empirical spectral measures converge against every continuous test to
uniform measure on that circle (the point mass at zero when r = 0).
Off the limiting circle the normalized log determinant tends to
log(max(r, ‖E‖)), the per-orbital two-band Ronkin minimum for r = 1. -/
theorem local_loop_spectral_law (v w : ∀ L, Site L → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ i, ‖v L i‖ ≤ ε)
    (hw : Tendsto (fun L => radius (w L)) atTop (𝓝 r)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ z ∈ (loopMatrix (v L) (w L)).charpoly.roots, |‖z‖ - r| ≤ ε) ∧
    (∀ f : ℂ → ℂ, Continuous f →
      Tendsto (fun L => spectralMean (loopMatrix (v L) (w L)) f)
        atTop (𝓝 (Real.circleAverage f 0 r))) ∧
    (∀ E : ℂ, ‖E‖ ≠ r →
      Tendsto (fun L => Real.log ‖(loopMatrix (v L) (w L)).charpoly.eval E‖ /
        (2 * ((L : ℝ) + 1))) atTop (𝓝 (Real.log (max r ‖E‖)))) := by
  sorry

end LoopSpectrum
