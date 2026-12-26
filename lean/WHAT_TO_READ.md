# Formalization guide: Amoeba–Ronkin spectral law under weak local disorder

Start with [the independent statement module](RegistryChallenge.lean) and [the solution entry point](RegistrySolution.lean). Five main theorems are compared via [comparator.json](comparator.json):

- `AmoebaRonkin.Paper.thm_1_universal_amoeba_ronkin_spectral_law` (Theorem 1, Section 1.1)
- `AmoebaRonkin.Paper.cor_9_1_every_fixed_energy` (Corollary 9.1, Section 9)
- `AmoebaRonkin.Paper.cor_9_2_one_dim_fixed_width_ends` (Corollary 9.2, Section 9)
- `AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_higher_dim` (Corollary 9.3, d ≥ 2, Section 9)
- `AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_one_dim` (Corollary 9.3, d = 1, Section 9)

The deterministic two-chain cycle theorem `LoopSpectrum.local_loop_spectral_law` (an additional extension of the Section 8 two-band example) remains proved in [RegistrySolution.lean](RegistrySolution.lean) outside the comparison.

Comments and guides in this library are short summaries. What is proved is the Lean statement in each declaration.

## Mathematical model

All definitions used by the five main random-matrix theorems live in [AmoebaRonkin/Defs/Model.lean](AmoebaRonkin/Defs/Model.lean) (together with `radialMapInv` in [AmoebaRonkin/Defs/Core.lean](AmoebaRonkin/Defs/Core.lean)) and are reproduced verbatim in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Symbols and potentials:** finite-range b × b matrix Laurent symbols `Symbol d b`, hopping range `symbolRange`, evaluation `evalSymbolExp`, characteristic Laurent polynomial `charPolySymbol`, Haar torus measure `torusProbMeasure`, Ronkin function `ronkinReal`, amoeba potential `amoebaPotentialReal`, and extended-real counterparts `ronkinEReal`, `amoebaPotentialEReal`, `logAbsDetEReal`.
- **Geometry:** positive Lipschitz-radial domains `RadialProfile d`, lattice sections `latticeCells`, interior core `coreCells`, sublinear boundary collar `collarCells` (widths `defaultCollarWidth` and planar `planarCollarWidth`), and 1D open/closed/half-open interval sections `intervalCells` with fixed-width end pairs `endPairs1D`.
- **Operators and disorder:** clean open-boundary finite sections `cleanMatrix`, perturbed sections `perturbedMatrix`, uniformly anti-concentrated ensembles with measurable, pointwise uniformly bounded active entries independent within each size `IsBoundedDisorderEnsemble`, and standard real or circular complex Gaussian ensembles `IsGaussianDisorderEnsemble`.
- **Spectral limits:** algebraic-multiplicity empirical eigenvalue measures `empiricalSpectralMeasure`, weak convergence `WeaklyConvergesTo` against bounded continuous functions, and distributional Laplacian characterization `IsDistributionalLaplacianPotential` (including explicit local integrability of the limiting potential).

## Proof architecture

The complete proof of Theorem 1 and Corollaries 9.1–9.3 is organized into five foundational modules and thirteen pipeline modules plus the corollary re-export module `WP10_Corollaries.lean` under `AmoebaRonkin/`:

| Module | Role |
|---|---|
| `Foundations/GreenLaplacian.lean` | Distributional identity (2π)⁻¹ Δ log \|z − λ\| = δ_λ via polar integration and convolution |
| `Foundations/CauchyBinet.lean` | Rectangular Cauchy–Binet determinant identity |
| `Foundations/FischerDet.lean` | Positive-definite block determinant and Hadamard–Fischer bounds |
| `Foundations/WeylSingularValues.lean` | Clipped log-singular-value monotonicity and perturbation bounds |
| `Foundations/SchurFrobenius.lean` | Schur triangularization and the eigenvalue–Frobenius bound |
| `Pipeline/WP1_Ronkin.lean` | Convexity and Lipschitz continuity of the Ronkin function and integrability of its logarithmic torus integrand at each tilt under the energy condition in Lemma 2.1 |
| `Pipeline/WP3_LocalVolume.lean` | Bi-Lipschitz radial geometry, volume and collar estimates with sign-cell gradients in Lemma 2.2, and local cell counts (Section 2) |
| `Pipeline/WP4_TorusCutting.lean` | Periodic-box torus cutting and tilted minor factorization (Lemma 3.1) |
| `Pipeline/WP5_MeanCharge.lean` | Ball-minimizer optimality and mean boundary-charge control (Section 4) |
| `Pipeline/WP6_ProjectionDPP.lean` | Projection determinantal point process sampling and Chernoff bounds (Lemma 5.1) |
| `Pipeline/WP7_CollarMatching.lean` | Angular macro-box capacity, radial flow splitting, and Hall collar matching (Lemma 6.1, Remark 6.2) |
| `Pipeline/WP8a_EntrywiseAndRotation.lean` | Entrywise exponential moments, common-phase rotation, and Doob martingale concentration (Lemmas 7.2–7.4) |
| `Pipeline/WP8b_UpperBoundAndMatching.lean` | Uniform clipped-trace upper estimate, matched-edge extraction, and spectral radius bound (Lemma 7.1) |
| `Pipeline/WP9a_DistributionalWeakConv.lean` | Distributional Laplacian identification and weak convergence of empirical spectral measures (Section 8) |
| `Pipeline/WP9b_Theorem1Assembly.lean` | Følner limit and assembly of Theorem 1 (fixed energy with nonzero constant coefficient, planar-a.e. Fubini, weak convergence) |
| `Pipeline/WP10a_Cor91.lean` | Extended-real fixed-energy dichotomy for every complex energy (Corollary 9.1) |
| `Pipeline/WP10b_Cor92.lean` | One-dimensional multiband intervals with sufficiently wide fixed end blocks with disorder (Corollary 9.2) |
| `Pipeline/WP10c_Cor93.lean` | Real and circular complex Gaussian disorder in d ≥ 2 and d = 1 (Corollary 9.3) |

[AmoebaRonkin/Paper/Consistency.lean](AmoebaRonkin/Paper/Consistency.lean) provides explicit non-vacuity witnesses in d = 2: the 2D three-hop symbol on the open square `(-1,1)²` of side two, genuine i.i.d. Uniform(0, 1] and standard real Gaussian product probability spaces via `Measure.infinitePi`, and the amplitude schedule ε_L = 1/(L + 2) (satisfying positivity, decay, and all collar-width conditions).

[AmoebaRonkin/Paper/Statements.lean](AmoebaRonkin/Paper/Statements.lean) retains the 28 supporting declarations and structural benchmark results from earlier versions, and [RegistrySolution.lean](RegistrySolution.lean) retains the standalone Mathlib proof of `LoopSpectrum.local_loop_spectral_law` alongside `AmoebaRonkin.Paper.MainStatements`. In the supporting Section 10.1 examples, Lean assumes four steps from the paper. Minimization uses invariance and zero orbit average. The crease slopes use minimality and local constancy of R_C at zero. Lean proves the deductions from these premises. None of the five compared proofs uses them.

## Third-party Apache-2.0 attributions

- `AmoebaRonkin/Foundations/GreenLaplacian.lean` adapts the planar logarithmic Green identity from [`openai/math`](https://github.com/openai/math) (`OAI/Analysis/HotSpots/Green.lean`), Apache License 2.0.
- `AmoebaRonkin/Foundations/CauchyBinet.lean` adapts the rectangular Cauchy–Binet formula from [`physlib`](https://github.com/Timeroot/physlib) (`QuantumInfo/ForMathlib/Majorization.lean`), Apache License 2.0.

## Checking the code

Follow [How to verify](README.md). The [claim map](CLAIM_MAP.tsv) and [axiom probes](PrintAxioms.lean) cover all 38 mapped declarations (the 5 compared main theorems, `LoopSpectrum.local_loop_spectral_law`, 4 real-object consistency witnesses, and 28 supporting declarations). Every proved declaration depends strictly on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`. Use `lake comparator --paranoid` for extended comparison and `bash scripts/kernel_replay.sh` for full multi-checker kernel replay.

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
