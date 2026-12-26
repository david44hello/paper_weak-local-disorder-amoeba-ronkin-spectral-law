# Weak local disorder restores the amoeba–Ronkin spectral law

In non-Hermitian lattice systems above one dimension, open-boundary spectra can depend sensitively on sample shape even when the bulk hopping symbol is fixed. **Does arbitrarily weak local disorder restore a geometry-independent spectral law?**

Lean proves the full main theorems of the paper directly on finite-range matrix Laurent symbols, positive Lipschitz-radial domains, open-boundary block Toeplitz sections, and independent local disorder ensembles:

- **Theorem 1** (`AmoebaRonkin.Paper.thm_1_universal_amoeba_ronkin_spectral_law`): in every dimension d ≥ 2 and band count b ≥ 1 on open positive Lipschitz-radial domains, adding independent uniformly bounded, uniformly anti-concentrated disorder on all orbital pairs within a fixed range K ≥ K_* (either in a vanishing-volume boundary collar of width w(L) = L^{1 − 1/(2(d+10))}, or L^{7/8} when d = 2, with 0 < ε_L ≤ C, or in the bulk with 0 < ε_L → 0), under (w(L)/L)|log ε_L| → 0, forces almost-sure convergence of the normalized log-determinant to the amoeba–Ronkin potential φ(E) at every fixed nonexceptional energy and jointly at planar-a.e. energy, together with weak convergence of the empirical spectral measure to (2πb)⁻¹ Δ_E φ.
- **Corollary 9.1** (`AmoebaRonkin.Paper.cor_9_1_every_fixed_energy`): extends fixed-energy almost-sure log-determinant convergence in the extended reals to every complex energy E ∈ ℂ, including the −∞ branch when P_E ≡ 0 or 0 ∉ conv(supp P_E).
- **Corollary 9.2** (`AmoebaRonkin.Paper.cor_9_2_one_dim_fixed_width_ends`): establishes the one-dimensional multiband spectral law on open, closed, or half-open intervals under independent uniformly bounded, uniformly anti-concentrated disorder on fixed-width end blocks of M_end ≥ M_* sites (0 < ε_L ≤ C) or a range-K bulk support containing them (0 < ε_L → 0), with |log ε_L|/L → 0.
- **Corollary 9.3** (`AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_higher_dim`, `AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_one_dim`): extends both the d ≥ 2 and d = 1 theorems to independent standard real or circular complex Gaussian disorder (requiring ε_L √(log L) → 0 in bulk mode).
- **Supporting deterministic opposite-shifts cycle** (`LoopSpectrum.local_loop_spectral_law`, proved in `lean/RegistrySolution.lean` outside the comparison): proves uniform radial convergence, continuous-test circle-average limits, and off-circle log-determinant limits for two oppositely directed chains joined by local turns.

[Paper](https://doi.org/10.5281/zenodo.25550555) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [How to verify](lean/README.md)

The guide in the [`lean` folder](lean/README.md) explains the formalization structure, consistency witnesses, supporting library, and verification commands.

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
