# Weak Local Disorder Restores the Amoeba–Ronkin Spectral Law in Non-Hermitian Lattices

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 13, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25168453](https://doi.org/10.5281/zenodo.25168453) | [Hexagon 2612.01825](https://hexagonmath.org/2612.01825)

## Summary

In non-Hermitian lattice systems above one dimension, open-boundary spectra can depend dramatically on sample shape even for fixed bulk hoppings. We prove that for every dimension d >= 2, finite band count b >= 1, finite-range matrix Laurent symbol H(z), and homothetic domain L*Omega with a positive Lipschitz radial profile (including all bounded convex bodies, convex polygons, disks, and octahedra), independent weak local perturbations on all directed orbital pairs within a fixed range K >= K_* restore the universal amoeba–Ronkin spectral law almost surely. Whenever (w/L)|log epsilon_L| -> 0, both vanishing-volume boundary-collar disorder (width w = L^(1 - 1/(2(d+10))), or L^(7/8) in d = 2) and vanishing local bulk disorder force almost-sure convergence N^(-1) log|det(X_L - E I)| -> phi(E) (for each fixed E and jointly at planar-a.e. E) and weak convergence of the empirical spectral measure to (2*pi*b)^(-1) Delta_E phi, without assuming differentiability, uniqueness, or attainment of the Ronkin minimum. Corollaries cover fixed-width ends in d = 1 and Gaussian noise. Elementary steps of the proofs are verified in Lean.

## Repository Contents

- `amoeba_ronkin_spectral_law_v2.pdf` — Manuscript (`v2`, 19 pages; MD5 `7c45924eba7fe093f6096dae43085a0c`)
- `amoeba_ronkin_spectral_law_v2.tex` — Public LaTeX source (MD5 `9164b1f971b1b8aba3f8666fc7578269`)
- `replay/` and `finite_sections_v010.tar.gz` — Reproducible numerical verification archive (unchanged from v1)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Formal Verification Companion

Elementary steps of the proofs are formalized in Lean 4 at the tagged companion [`tree/v2.01/lean`](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/tree/v2.01/lean) (Apache-2.0). Theorem 1 is not formalized.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).
