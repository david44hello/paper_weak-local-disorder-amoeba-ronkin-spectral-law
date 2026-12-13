# Weak Local Disorder Restores the Amoeba–Ronkin Spectral Law in Non-Hermitian Lattices

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.03` (December 13, 2026)

## Abstract

In non-Hermitian lattice systems above one dimension, open-boundary spectra can depend dramatically on sample shape even for fixed bulk hoppings. We prove that for every dimension $d \ge 2$, finite band count $b \ge 1$, finite-range matrix Laurent symbol $H(z)$, and homothetic domain $L\Omega$ with a positive Lipschitz radial profile (including all bounded convex bodies, convex polygons, disks, and octahedra), independent weak local perturbations on all directed orbital pairs within a fixed range $K \ge K_*$ restore the universal amoeba–Ronkin spectral law almost surely. Whenever $(w/L)|\log\epsilon_L| \to 0$, both vanishing-volume boundary-collar disorder (width $w = L^{1-1/(2(d+10))}$, or $L^{7/8}$ in $d=2$) and vanishing local bulk disorder force almost-sure convergence $N^{-1}\log|\det(X_L-EI)| \to \varphi(E)$ (for each fixed $E$ and jointly at planar-a.e. $E$) and weak convergence of the empirical spectral measure to $(2\pi b)^{-1}\Delta_E\varphi$, without assuming differentiability, uniqueness, or attainment of the Ronkin minimum. Corollaries cover fixed-width ends in $d=1$ and Gaussian noise.

## Files

- `amoeba_ronkin_S016_v1.03_75bdd81f.pdf` — Preprint PDF (`19` pages, `v1.03`)
- `amoeba_ronkin_S016_v1.03.tex` — LaTeX source (`v1.03`)
- `finite_sections_v010.tar.gz` — Self-contained reproducibility archive for the numerical benchmarks and exact integer Jordan-block checks
- `replay/` — Unpacked reproducibility suite (`replay.py`, `ronkin.py`, `coefficient.py`, `diamond_zero.py`, `sweep.py`, `inspect_sweep.py`, `SHA256SUMS`, and `reference/`)

## Reproducing the Numerical Benchmarks & Exact Integer Checks

```bash
cd replay
sha256sum -c SHA256SUMS
python3 replay.py --workers 8 --out recheck
```

See `replay/README.md` for details on the CPU replay and optional GPU sweep. The proof of the main theorem does not depend on any finite calculation in this archive.

## Rights

All rights reserved.
