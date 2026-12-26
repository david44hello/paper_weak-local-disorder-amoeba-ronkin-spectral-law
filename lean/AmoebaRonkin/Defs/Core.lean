/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Hall.Basic

/-! # Core Mathematical Definitions for *Weak Local Disorder Restores the Amoeba–Ronkin Spectral Law*

Definitions for the supporting results in AmoebaRonkin.Paper.Statements. -/

@[expose] public section
noncomputable section

namespace AmoebaRonkin

open Matrix Finset Polynomial

/-! ## Section 1–2: Positive Lipschitz Radial Maps & Euclidean Inner Products -/

/-- Positively homogeneous radial map `F(x) = ρ(x / ‖x‖_∞) · x` associated with a radial profile
`ρ : (Fin d → ℝ) → ℝ` on the unit max-norm sphere `Σ = ∂[-1, 1]^d` (Section 1.1). -/
def radialMap {d : ℕ} (ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  if x = 0 then 0 else ρ (‖x‖⁻¹ • x) • x

/-- Explicit inverse `F⁻¹(y) = (ρ(y / ‖y‖_∞))⁻¹ · y` of `radialMap ρ` (Section 2). -/
def radialMapInv {d : ℕ} (ρ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  if y = 0 then 0 else (ρ (‖y‖⁻¹ • y))⁻¹ • y

/-- Standard Euclidean dot product on `Fin d → ℝ`. -/
def euclidDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Standard Euclidean `ℓ²`-norm on `Fin d → ℝ`. -/
def euclidNorm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (u i) ^ 2)

/-! ## Section 3 & 7: Tilted Matrices, Submatrices & Matched Edge Polynomials -/

/-- Diagonal exponential tilt of a finite complex submatrix `A.submatrix r c` by `g : ι → ℝ`:
`(i, j)`-entry is `exp(g(r i) - g(c j)) * A (r i) (c j)` (Sections 2–3). -/
def subTiltMatrix {ι : Type*} {k : ℕ} (g : ι → ℝ) (A : Matrix ι ι ℂ)
    (r c : Fin k → ι) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => Complex.exp (((g (r i) - g (c j) : ℝ) : ℂ)) * A (r i) (c j)

/-- Univariate polynomial matrix `X(t)` adding `ε · t` along `m` matched entries
`(eR (Sum.inr j), eC (Sum.inr j))` of a matrix `A` over a commutative ring `R`
(Section 7 and Section 10.2). -/
def matchedPerturbPolyMatrix {R : Type*} [CommRing R] {k m N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (ε : R)
    (eR eC : Fin k ⊕ Fin m ≃ Fin N) : Matrix (Fin N) (Fin N) (Polynomial R) :=
  Matrix.of fun i j =>
    Polynomial.C (A i j) +
      match eR.symm i, eC.symm j with
      | Sum.inr a, Sum.inr b => if a = b then Polynomial.C ε * Polynomial.X else 0
      | _, _ => 0

/-! ## Section 6: Collar Capacity & Flow Definitions -/

/-- Discrete cell-port upper bound constant `C_H = b (20 C_F)^d (1 + C_F r_0)^d` (Section 6). -/
def collarPortConst (d b : ℕ) (CF r0 : ℝ) : ℝ :=
  (b : ℝ) * (20 * CF) ^ d * (1 + CF * r0) ^ d

/-- Discrete cell-capacity lower bound constant `c_S = (16 C_F)^{-d}` (Section 6). -/
def collarCellConst (d : ℕ) (CF : ℝ) : ℝ :=
  ((16 * CF) ^ d)⁻¹

/-- Radial layer-splitting vertical flow `f_j = (1 - j / H_lay) * s_col` leaving layer `j`
(Section 6). -/
def radialLayerFlow (Hlay : ℕ) (sCol : ℝ) (j : ℕ) : ℝ :=
  (1 - (j : ℝ) / (Hlay : ℝ)) * sCol

/-- 1D line-averaging prefix-sum flow on a finite line of length `n` (Section 6). -/
def prefixLineFlow {n : ℕ} (a : Fin n → ℝ) (k : Fin n) : ℝ :=
  let μ : ℝ := (∑ i : Fin n, a i) / (n : ℝ)
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), (a i - μ)

/-- Doubly stochastic `n × n` real matrix (Section 6). -/
def IsDoublyStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j : Fin n, P i j = 1) ∧ (∀ j, ∑ i : Fin n, P i j = 1)

/-! ## Section 8 & 10: Decoupled Benchmark, Coupled Multiband Symbols & Forward Differences -/

/-- Exact Ronkin function `R_{D, E}(u_1) = max(u_1, log |E|) + max(-u_1, log |E|)` of the
decoupled two-band symbol `D(z) = diag(z_1, z_1^{-1})` for `E ≠ 0` (Section 8). -/
def decoupledTwoBandRonkin (E : ℂ) (u1 : ℝ) : ℝ :=
  max u1 (Real.log ‖E‖) + max (-u1) (Real.log ‖E‖)

/-- Coupled two-band benchmark symbol `H_2(z)` (Section 10.1). -/
def coupledH2 {R : Type*} [CommRing R] (z1 z1Inv c2 : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1 - z1; (1 - z1Inv) * c2, 0]

/-- Coupled three-band benchmark symbol `H_3(z)` (Section 10.1). -/
def coupledH3 {R : Type*} [CommRing R] (z1 z1Inv c3 : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1 - z1, 0; 0, 0, 1 - z1Inv; c3, 0, 0]

/-- `m`-th forward difference at `0` of a function `f : ℕ → R` (Section 10.2):
`Δ^m f(0) = ∑_{j=0}^m (-1)^{m - j} C(m, j) f(j)`. -/
def forwardDiffZero {R : Type*} [CommRing R] (m : ℕ) (f : ℕ → R) : R :=
  ∑ j ∈ Finset.range (m + 1), ((-1 : R) ^ (m - j)) * ((Nat.choose m j : ℕ) : R) * f j

end AmoebaRonkin
end
