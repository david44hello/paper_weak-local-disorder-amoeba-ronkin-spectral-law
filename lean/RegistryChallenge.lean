/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Fintype.Pi

/-! # Independent Challenge Statements

Standalone Lean statements for all five compared main results of
*Weak Local Disorder Restores the Amoeba–Ronkin Spectral Law in Non-Hermitian Lattices*:
- `AmoebaRonkin.Paper.thm_1_universal_amoeba_ronkin_spectral_law` (Theorem 1, §1.1)
- `AmoebaRonkin.Paper.cor_9_1_every_fixed_energy` (Corollary 9.1, §9)
- `AmoebaRonkin.Paper.cor_9_2_one_dim_fixed_width_ends` (Corollary 9.2, §9)
- `AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_higher_dim` (Corollary 9.3, `d ≥ 2`, §9)
- `AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_one_dim` (Corollary 9.3, `d = 1`, §9)
-/

@[expose] public section
noncomputable section

namespace AmoebaRonkin

/-- Explicit inverse `F⁻¹(y) = (ρ(y / ‖y‖_∞))⁻¹ · y` of `radialMap ρ` (Section 2). -/
def radialMapInv {d : ℕ} (ρ : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  if y = 0 then 0 else (ρ (‖y‖⁻¹ • y))⁻¹ • y

section ModelDefs

open Matrix Finset Filter MeasureTheory ProbabilityTheory Laplacian
open scoped Classical ContDiff NNReal ENNReal Topology

/-- A finite-range `b × b` complex matrix Laurent symbol in dimension `d`:
`H(z) = ∑_{k ∈ ℤ^d} H_k z^k` with finitely many nonzero matrix coefficients `H_k`. -/
abbrev Symbol (d b : ℕ) := (Fin d → ℤ) →₀ Matrix (Fin b) (Fin b) ℂ

/-- Hopping range `r_0 = 1 + max({0} ∪ {‖k‖_∞ : H_k ≠ 0})` (Section 1.1). -/
def symbolRange {d b : ℕ} (H : Symbol d b) : ℕ :=
  1 + H.support.sup (fun k => Finset.univ.sup (fun j : Fin d => (k j).natAbs))

/-- Evaluation of the Laurent symbol at `z = e^{u + i θ} ∈ (ℂ \ {0})^d` (Section 1.1). -/
def evalSymbolExp {d b : ℕ} (H : Symbol d b) (u θ : Fin d → ℝ) : Matrix (Fin b) (Fin b) ℂ :=
  ∑ k ∈ H.support,
    Complex.exp (∑ j : Fin d, ((k j : ℤ) : ℂ) * ((u j : ℂ) + Complex.I * (θ j : ℂ))) • H k

/-- Characteristic Laurent polynomial `P_E(e^{u + i θ}) = det(H(e^{u + i θ}) - E I_b)`. -/
def charPolySymbol {d b : ℕ} (H : Symbol d b) (E : ℂ) (u θ : Fin d → ℝ) : ℂ :=
  (evalSymbolExp H u θ - E • (1 : Matrix (Fin b) (Fin b) ℂ)).det

/-- Normalized Haar probability measure on `(0, 2π]^d` modeling `dm(θ)` on `𝕋^d`. -/
def torusProbMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))

/-- Constant term `[z^0] P_E(z)` extracted by Haar averaging over `𝕋^d` at `u = 0`. -/
def constCoeffCharPoly {d b : ℕ} (H : Symbol d b) (E : ℂ) : ℂ :=
  ∫ θ, charPolySymbol H E 0 θ ∂(torusProbMeasure d)

/-- Real-valued Ronkin function `R_E(u) = ∫_{𝕋^d} log |P_E(e^{u + i θ})| dm(θ)` (Section 1.1). -/
def ronkinReal {d b : ℕ} (H : Symbol d b) (E : ℂ) (u : Fin d → ℝ) : ℝ :=
  ∫ θ, Real.log ‖charPolySymbol H E u θ‖ ∂(torusProbMeasure d)

/-- Real-valued amoeba potential `φ(E) = inf_{u ∈ ℝ^d} R_E(u)` (Section 1.1). -/
def amoebaPotentialReal {d b : ℕ} (H : Symbol d b) (E : ℂ) : ℝ :=
  sInf (Set.range (ronkinReal H E))

/-- Extended-real Ronkin function in `EReal`, returning `⊥ = -∞` when `P_E ≡ 0` (Corollary 9.1). -/
def ronkinEReal {d b : ℕ} (H : Symbol d b) (E : ℂ) (u : Fin d → ℝ) : EReal :=
  if ∀ θ : Fin d → ℝ, charPolySymbol H E u θ = 0 then (⊥ : EReal)
  else (ronkinReal H E u : EReal)

/-- Extended-real amoeba potential `φ(E) = inf_{u ∈ ℝ^d} R_E(u) ∈ [-∞, ∞)` (Corollary 9.1). -/
def amoebaPotentialEReal {d b : ℕ} (H : Symbol d b) (E : ℂ) : EReal :=
  ⨅ u : Fin d → ℝ, ronkinEReal H E u

/-- Extended-real `log |z|`, sending `0` to `⊥ = -∞` so zero determinants never hit `Real.log 0 = 0`. -/
def logAbsDetEReal (z : ℂ) : EReal :=
  if z = 0 then (⊥ : EReal) else (Real.log ‖z‖ : EReal)

/-- A positive Lipschitz radial profile `ρ : Σ → [m, M]` with center `c ∈ ℝ^d` and Lipschitz
constant `D ≥ 0` on the unit max-norm sphere `Σ = ∂[-1, 1]^d` (Section 1.1). -/
structure RadialProfile (d : ℕ) where
  c : Fin d → ℝ
  ρ : (Fin d → ℝ) → ℝ
  m : ℝ
  M : ℝ
  D : ℝ
  hm : 0 < m
  hM : m ≤ M
  hD : 0 ≤ D
  hlo : ∀ σ : Fin d → ℝ, ‖σ‖ = 1 → m ≤ ρ σ
  hhi : ∀ σ : Fin d → ℝ, ‖σ‖ = 1 → ρ σ ≤ M
  hlip : ∀ σ τ : Fin d → ℝ, ‖σ‖ = 1 → ‖τ‖ = 1 → |ρ σ - ρ τ| ≤ D * ‖σ - τ‖

/-- Coerce an integer lattice site `x : Fin d → ℤ` to `Fin d → ℝ`. -/
def siteToReal {d : ℕ} (x : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (x i : ℝ)

/-- Integer `ℓ^∞` (maximum-norm) distance between two lattice cells `x, y ∈ ℤ^d`. -/
def maxDistInt {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (x i - y i).natAbs)

/-- Finite lattice sample `Λ_L = L Ω ∩ ℤ^d` at scale `L : ℕ` (Section 1.1). -/
def latticeCells {d : ℕ} (P : RadialProfile d) (L : ℕ) : Finset (Fin d → ℤ) :=
  let R : ℤ := Int.ceil ((P.M + ‖P.c‖) * (L : ℝ)) + 2
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-R) R)).filter (fun x =>
    ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ))

/-- Default sublinear boundary collar width `w(L) = L^{1 - 1 / (2(d + 10))}` (Section 1.1). -/
def defaultCollarWidth (d L : ℕ) : ℝ :=
  (L : ℝ) ^ (1 - 1 / (2 * ((d : ℝ) + 10)))

/-- Improved planar (`d = 2`) boundary collar width `w(L) = L^{7/8}` (Theorem 1 & Remark 6.2). -/
def planarCollarWidth (L : ℕ) : ℝ :=
  (L : ℝ) ^ ((7 : ℝ) / 8)

/-- Interior core `A_L = {x ∈ Λ_L : ‖F⁻¹(x - L c)‖_∞ < L - w(L)}` (Section 1.1). -/
def coreCells {d : ℕ} (P : RadialProfile d) (w : ℕ → ℝ) (L : ℕ) : Finset (Fin d → ℤ) :=
  (latticeCells P L).filter (fun x =>
    ‖radialMapInv P.ρ (siteToReal x - (L : ℝ) • P.c)‖ < (L : ℝ) - w L)

/-- Boundary collar `B_L = (Λ_L \ A_L) ∪ {x ∈ A_L : dist_∞(x, ℤ^d \ A_L) ≤ 2 r_0}` (Section 1.1). -/
def collarCells {d : ℕ} (P : RadialProfile d) (r0 : ℕ) (w : ℕ → ℝ) (L : ℕ) : Finset (Fin d → ℤ) :=
  let Λ := latticeCells P L
  let A := coreCells P w L
  let Rbuf : ℤ := (2 * r0 : ℕ)
  let nbhd := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-Rbuf) Rbuf)
  Λ.filter (fun x => x ∉ A ∨ ∃ δ ∈ nbhd, x + δ ∉ A)

/-- 1D lattice section `Λ_L = L·I ∩ ℤ` of a bounded interval `I` with endpoints `a0 < b0`;
`cl` / `cr` indicate whether the left / right endpoint belongs to `I` (Corollary 9.2). -/
def intervalCells (a0 b0 : ℝ) (cl cr : Bool) (L : ℕ) : Finset (Fin 1 → ℤ) :=
  let R : ℤ := Int.ceil ((max |a0| |b0|) * (L : ℝ)) + 2
  (Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-R) R)).filter (fun x =>
    (if cl then (L : ℝ) * a0 ≤ (x 0 : ℝ) else (L : ℝ) * a0 < (x 0 : ℝ)) ∧
    (if cr then (x 0 : ℝ) ≤ (L : ℝ) * b0 else (x 0 : ℝ) < (L : ℝ) * b0))

/-- Left/right fixed-width `M_end`-site end pairs in 1D (no edge joins opposite ends; Corollary 9.2). -/
def endPairs1D (a0 b0 : ℝ) (cl cr : Bool) (b L M_end : ℕ) :
    Finset (((Fin 1 → ℤ) × Fin b) × ((Fin 1 → ℤ) × Fin b)) :=
  let Λ := intervalCells a0 b0 cl cr L
  let lo : ℤ := if cl then Int.ceil ((L : ℝ) * a0) else Int.floor ((L : ℝ) * a0) + 1
  let hi : ℤ := if cr then Int.floor ((L : ℝ) * b0) else Int.ceil ((L : ℝ) * b0) - 1
  let leftEnd := Λ.filter (fun x => x 0 < lo + (M_end : ℤ))
  let rightEnd := Λ.filter (fun x => hi - (M_end : ℤ) < x 0)
  let orbLeft := leftEnd ×ˢ (Finset.univ : Finset (Fin b))
  let orbRight := rightEnd ×ˢ (Finset.univ : Finset (Fin b))
  (orbLeft ×ˢ orbLeft) ∪ (orbRight ×ˢ orbRight)

/-- Orbital index type `(x, α)` with `x ∈ cells` and band `α : Fin b`. -/
abbrev Orbital {d : ℕ} (cells : Finset (Fin d → ℤ)) (b : ℕ) :=
  {x : Fin d → ℤ // x ∈ cells} × Fin b

/-- Clean open-boundary finite section `(T_L)_{(x, α), (y, β)} = (H_{x - y})_{α, β}`. -/
def cleanMatrix {d b : ℕ} (H : Symbol d b) (cells : Finset (Fin d → ℤ)) :
    Matrix (Orbital cells b) (Orbital cells b) ℂ :=
  Matrix.of fun u v => H (u.1.1 - v.1.1) u.2 v.2

/-- Active directed orbital pairs within maximum-norm distance `K` on a subset `region ⊆ cells`. -/
def activeOrbitalPairs {d : ℕ} (region : Finset (Fin d → ℤ)) (b K : ℕ) :
    Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)) :=
  let orbs := region ×ˢ (Finset.univ : Finset (Fin b))
  (orbs ×ˢ orbs).filter (fun p => maxDistInt p.1.1 p.2.1 ≤ K)

/-- Perturbed matrix `X_L = T_L + ε_L Ξ_L` supported on `activePairs` (Theorem 1 & Corollaries). -/
def perturbedMatrix {d b : ℕ} (H : Symbol d b) (cells : Finset (Fin d → ℤ))
    (activePairs : Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ε : ℝ) (ξ : ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → ℂ) :
    Matrix (Orbital cells b) (Orbital cells b) ℂ :=
  Matrix.of fun u v =>
    H (u.1.1 - v.1.1) u.2 v.2 +
      if ((u.1.1, u.2), (v.1.1, v.2)) ∈ activePairs then
        (ε : ℂ) * ξ ((u.1.1, u.2), (v.1.1, v.2))
      else 0

/-- Uniformly bounded, uniformly anti-concentrated independent disorder ensemble (eq. (1)). -/
def IsBoundedDisorderEnsemble {d b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω)
    (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ) : Prop :=
  ∃ (B0 C0 α : ℝ), 1 ≤ B0 ∧ 1 ≤ C0 ∧ 0 < α ∧
    (∀ L e, e ∈ activePairs L → Measurable (ξ L e)) ∧
    (∀ L, iIndepFun (fun e : {p // p ∈ activePairs L} => ξ L e.1) Pmeas) ∧
    (∀ L e, e ∈ activePairs L → ∀ sample, ‖ξ L e sample‖ ≤ B0) ∧
    (∀ L e, e ∈ activePairs L → ∀ (z : ℂ) (t : ℝ), 0 < t → t ≤ 1 →
      Pmeas {sample | ‖ξ L e sample - z‖ ≤ t} ≤ ENNReal.ofReal (C0 * t ^ α))

/-- Standard real Gaussian entry `ξ ∈ ℝ ⊂ ℂ` with law `𝒩(0, 1)` (Corollary 9.3). -/
def IsStandardRealGaussian {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) (X : Ω → ℂ) : Prop :=
  Measurable X ∧ (∀ sample, (X sample).im = 0) ∧
    Pmeas.map (fun sample => (X sample).re) = gaussianReal 0 1

/-- Standard circular complex Gaussian entry `ξ = Re + i Im` with independent `𝒩(0, 1/2)` parts
(Corollary 9.3). -/
def IsStandardComplexGaussian {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) (X : Ω → ℂ) : Prop :=
  Measurable X ∧
    IndepFun (fun sample => (X sample).re) (fun sample => (X sample).im) Pmeas ∧
    Pmeas.map (fun sample => (X sample).re) = gaussianReal 0 ((1 : ℝ≥0) / 2) ∧
    Pmeas.map (fun sample => (X sample).im) = gaussianReal 0 ((1 : ℝ≥0) / 2)

/-- Independent Gaussian disorder ensemble (Corollary 9.3). -/
def IsGaussianDisorderEnsemble {d b : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pmeas : Measure Ω)
    (activePairs : ℕ → Finset (((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b)))
    (ξ : ℕ → ((Fin d → ℤ) × Fin b) × ((Fin d → ℤ) × Fin b) → Ω → ℂ) : Prop :=
  (∀ L, iIndepFun (fun e : {p // p ∈ activePairs L} => ξ L e.1) Pmeas) ∧
    (∀ L e, e ∈ activePairs L →
      IsStandardRealGaussian Pmeas (ξ L e) ∨ IsStandardComplexGaussian Pmeas (ξ L e))

/-- Empirical eigenvalue measure `(card ι)⁻¹ ∑_{λ ∈ roots(charpoly M)} δ_λ` counting eigenvalues
with algebraic multiplicity (Section 1.1). -/
def empiricalSpectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Measure ℂ :=
  ((Fintype.card ι : ENNReal)⁻¹) • (M.charpoly.roots.map Measure.dirac).sum

/-- Weak convergence of a sequence of Borel measures `μ_L` to `μ_lim` against all bounded
continuous real-valued test functions `f ∈ C_b(ℂ, ℝ)`. -/
def WeaklyConvergesTo (μ : ℕ → Measure ℂ) (μ_lim : Measure ℂ) : Prop :=
  ∀ f : BoundedContinuousFunction ℂ ℝ,
    Tendsto (fun L : ℕ => ∫ z, f z ∂(μ L)) atTop (nhds (∫ z, f z ∂μ_lim))

/-- Distributional Laplacian characterization `μ = (2 π b)⁻¹ Δ_E φ` against all smooth compactly
supported real test functions `ψ ∈ C_c^∞(ℂ, ℝ)`, with local integrability of `φ` made explicit
(Section 1.1 & Section 8). -/
def IsDistributionalLaplacianPotential (b : ℕ) (φ : ℂ → ℝ) (μ : Measure ℂ) : Prop :=
  LocallyIntegrable φ (volume : Measure ℂ) ∧
  ∀ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    ∫ E : ℂ, ψ E ∂μ = (2 * Real.pi * (b : ℝ))⁻¹ * ∫ E : ℂ, φ E * (Δ ψ E)

end ModelDefs
end AmoebaRonkin

namespace AmoebaRonkin.Paper

open Matrix Finset Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

/-- **Theorem 1** (Universal amoeba–Ronkin spectral law under vanishing local disorder, §1.1). -/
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
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  sorry

/-- **Corollary 9.1** (Every fixed energy, with extended-real values, §9). -/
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
            atTop (nhds (amoebaPotentialEReal H E)) := by
  sorry

/-- **Corollary 9.2** (One-dimensional multiband sections with fixed-width disordered ends, §9). -/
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
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  sorry

/-- **Corollary 9.3(a)** (Real and circular complex Gaussian disorder in `d ≥ 2`, §9). -/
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
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  sorry

/-- **Corollary 9.3(b)** (Real and circular complex Gaussian disorder in `d = 1`, §9). -/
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
          ∀ᵐ sample ∂Pmeas, WeaklyConvergesTo (fun L => empiricalSpectralMeasure (X L sample)) μ_lim) := by
  sorry

end AmoebaRonkin.Paper
end
