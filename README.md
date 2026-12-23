# Weak Local Disorder Restores the Amoeba–Ronkin Spectral Law in Non-Hermitian Lattices

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/FCRCH.FDXRN  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25550555  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25168453  
**Preprint (Hexagon):** https://hexagonmath.org/2612.01825

## Summary

In non-Hermitian lattice systems above one dimension, open-boundary spectra can depend dramatically on sample shape even for fixed bulk hoppings. We prove that for every dimension d >= 2, finite band count b >= 1, finite-range matrix Laurent symbol H(z), and homothetic domain L*Omega with a positive Lipschitz radial profile (including all bounded convex bodies, convex polygons, disks, and octahedra), independent weak local perturbations on all directed orbital pairs within a fixed range K >= K_* restore the universal amoeba–Ronkin spectral law almost surely. Whenever (w/L)|log epsilon_L| -> 0, both vanishing-volume boundary-collar disorder (width w = L^(1 - 1/(2(d+10))), or L^(7/8) in d = 2) and vanishing local bulk disorder force almost-sure convergence N^(-1) log|det(X_L - E I)| -> phi(E) (for each fixed E and jointly at planar-a.e. E) and weak convergence of the empirical spectral measure to (2*pi*b)^(-1) Delta_E phi, without assuming differentiability, uniqueness, or attainment of the Ronkin minimum. Corollaries cover fixed-width ends in d = 1 and Gaussian noise.

## Repository Contents

- `weak_local_disorder_amoeba_ronkin_spectral_law_v4.pdf` — preprint PDF (`v4`, 20 pages)
- `weak_local_disorder_amoeba_ronkin_spectral_law_v4.tex` — LaTeX source (`v4`)
- `replay/` and `finite_sections_v010.tar.gz` — Reproducible numerical verification archive (unchanged from v1)
- `CITATION.cff` — Machine-readable citation metadata
- `SHA256SUMS` — SHA-256 checksums for tracked files on `main`

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000026&version=1 ). The one checked statement (a deterministic spectral law for two opposite shifts joined by one link at each end, with complex weights whose geometric mean converges and a diagonal that tends uniformly to zero, which extends the two-band example in Section 8) is proved unconditionally using only Lean's three standard axioms. Theorem 1, Lemmas 2.1, 2.2, 3.1, 4.1, 5.1, 6.1, and 7.1–7.4, and Corollaries 9.1–9.3 are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in `lean/CLAIM_MAP.tsv` at tag `v2.01`.

## Rights

- Manuscript (`main`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (tag `v2.01`): Licensed under the Apache License, Version 2.0 (see `LICENSE` at tag `v2.01`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:27:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:19:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
