# Weak Local Disorder Restores the Amoeba–Ronkin Spectral Law in Non-Hermitian Lattices

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/FCRCH.FDXRN  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25645242  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25168453  
**Hexagon Math:** https://hexagonmath.org/2612.01825

## Abstract

In non-Hermitian lattice systems above one dimension, open-boundary spectra can depend dramatically on sample shape even for fixed bulk hoppings. We prove that for every dimension d >= 2, finite band count b >= 1, finite-range matrix Laurent symbol H(z), and homothetic domain L*Omega with a positive Lipschitz radial profile (including all bounded convex bodies, convex polygons, disks, and octahedra), independent weak local perturbations on all directed orbital pairs within a fixed range K >= K_* restore the universal amoeba–Ronkin spectral law almost surely. Whenever (w/L)|log epsilon_L| -> 0, both vanishing-volume boundary-collar disorder (width w = L^(1 - 1/(2(d+10))), or L^(7/8) in d = 2) and vanishing local bulk disorder force almost-sure convergence N^(-1) log|det(X_L - E I)| -> phi(E) (for each fixed E and jointly at planar-a.e. E) and weak convergence of the empirical spectral measure to (2*pi*b)^(-1) Delta_E phi, without assuming differentiability, uniqueness, or attainment of the Ronkin minimum. Corollaries cover fixed-width ends in d = 1 and Gaussian noise.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/tree/main/lean (all 5 main theorems—Theorem 1 and Corollaries 9.1, 9.2, 9.3 for d >= 2, and 9.3 for d = 1—checked with lake comparator and nanoda 0.4.32). Theorem numbers follow version 4 (unchanged in version 5). All five compared main theorems—AmoebaRonkin.Paper.thm_1_universal_amoeba_ronkin_spectral_law (Theorem 1, Section 1.1), AmoebaRonkin.Paper.cor_9_1_every_fixed_energy (Corollary 9.1, Section 9), AmoebaRonkin.Paper.cor_9_2_one_dim_fixed_width_ends (Corollary 9.2, Section 9), AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_higher_dim (Corollary 9.3, d >= 2, Section 9), and AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_one_dim (Corollary 9.3, d = 1, Section 9)—are stated in RegistryChallenge.lean, listed in comparator.json and proved unconditionally using only Lean's three standard axioms, with no external theorem hypotheses, no cited axioms, no own proof steps of the paper assumed, no custom axioms, no native_decide, and no sorry outside RegistryChallenge.lean. For d >= 2, the theorems are stated on open positive Lipschitz-radial domains (< L open-domain convention) with boundary collar width w = L^(1 - 1/(2(d+10))) (or w = L^(7/8) when d = 2); the closed-boundary (<= L) variant and the Section 1.1 remark that bounded convex bodies (including convex polygons, disks, and octahedra) belong to this class are not stated. Not formalized as compared declarations: internal versions of Lemmas 2.1–7.4 (with sign-cell gradients in Lemma 2.2), the Section 8 counterexample with diagonal-only noise, the Section 8 comparison of local with dense noise, Section 10 numerical values, and Open Questions 11.1–11.4 (Section 11). Outside the comparison, RegistrySolution.lean retains the deterministic opposite-shifts cycle theorem LoopSpectrum.local_loop_spectral_law (from the earlier v2.01 release), AmoebaRonkin/Paper/Statements.lean retains 28 supporting declarations (18 helper lemmas including conditional deductions for Section 10.1, 5 older deductions from assumed input structures, and 5 non-vacuity witnesses inhabiting those structures), and AmoebaRonkin/Paper/Consistency.lean holds 4 consistency/inhabitation lemmas (38 mapped declarations total, all depending strictly on Lean's three standard axioms).

In the supporting Section 10.1 examples, Lean assumes four steps from the paper. Minimization uses invariance and zero orbit average. The crease slopes use minimality and local constancy of R_C at zero. Lean proves the deductions from these premises. None of the five compared proofs uses them.

Theorem numbers as in version 5 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weak-local-disorder-amoeba-ronkin-spectral-law/

## Contents

- `paper/weak_local_disorder_amoeba_ronkin_spectral_law_v5.pdf`: the paper (v5, 19 pages).
- `paper/weak_local_disorder_amoeba_ronkin_spectral_law_v5.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/blob/main/timestamps/v3/SHA256SUMS.txt) (27 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 13:27:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:19:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 02:25:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981632** (`2026-12-26 03:16:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
