<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weak-local-disorder-amoeba-ronkin-spectral-law/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization of the amoeba–Ronkin spectral law under weak local disorder

Theorem numbers as in version 4 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_weak-local-disorder-amoeba-ronkin-spectral-law).

The [independent statement module](RegistryChallenge.lean) states all five compared main theorems directly on Mathlib without importing the proof library:

1. `AmoebaRonkin.Paper.thm_1_universal_amoeba_ronkin_spectral_law` (Theorem 1, Section 1.1)
2. `AmoebaRonkin.Paper.cor_9_1_every_fixed_energy` (Corollary 9.1, Section 9)
3. `AmoebaRonkin.Paper.cor_9_2_one_dim_fixed_width_ends` (Corollary 9.2, Section 9)
4. `AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_higher_dim` (Corollary 9.3, d ≥ 2, Section 9)
5. `AmoebaRonkin.Paper.cor_9_3_gaussian_disorder_one_dim` (Corollary 9.3, d = 1, Section 9)

**Scope and assumptions:** Theorem 1 and Corollaries 9.1–9.3 (both d ≥ 2 and d = 1) are proved directly using only Lean's three standard axioms, with no external theorem hypotheses. For d ≥ 2, the theorems are stated on open positive Lipschitz-radial domains with boundary collar width w = L^(1 − 1/(2(d+10))) (or w = L^(7/8) when d = 2); the closed-boundary variant and the remark that bounded convex bodies belong to this class are not stated. Internal versions of Lemmas 2.1–7.4 use sign-cell gradients in Lemma 2.2 and lie outside the comparison. The Section 8 counterexample with diagonal-only noise, the Section 8 comparison of local with dense noise, and Section 10 numerical values are not stated. Outside the comparison, `RegistrySolution.lean` retains the deterministic opposite-shifts cycle theorem `LoopSpectrum.local_loop_spectral_law` and `AmoebaRonkin/Paper/Statements.lean` retains 28 supporting declarations (18 helper lemmas including conditional deductions for Section 10.1, 5 older deductions from assumed input structures, and 5 non-vacuity witnesses inhabiting those structures).

In the supporting Section 10.1 examples, Lean assumes four steps from the paper. Minimization uses invariance and zero orbit average. The crease slopes use minimality and local constancy of R_C at zero. Lean proves the deductions from these premises. None of the five compared proofs uses them.

The [guide](WHAT_TO_READ.md) explains the mathematical model, the proof architecture, the consistency witnesses, the supporting declarations, and third-party Apache-2.0 attributions.

## How to verify

Install Lean through elan, Git, Bash, Python 3, and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module contains five deliberate comparison placeholders. The proof module and supporting library contain none. The command checks the frozen statement hashes, scans all Lean sources, builds `AmoebaRonkin`, `RegistrySolution`, and `RegistryChallenge`, audits axiom dependencies for all 38 mapped declarations against Lean's three standard axioms, and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` (or `lake comparator --paranoid`) here to compare `RegistrySolution` against `RegistryChallenge`.

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
