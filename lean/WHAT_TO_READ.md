# Spectral limits of a pair of opposite shifts

Start with [the independent statement](RegistryChallenge.lean). The [proof](RegistrySolution.lean) uses Mathlib directly. The only compared theorem is `LoopSpectrum.local_loop_spectral_law`.

## How local links change the spectrum

There are L+1 cells and two orbitals per cell. Read the first chain from left to right and the second from right to left. With n = 2(L+1), row i has diagonal entry vᵢ and weight wᵢ in column i+1 modulo n. Row L connects the two orbitals on the right. Row n−1 connects them on the left. The wrap in the index therefore connects two orbitals in a single cell.

Write R for the nth root of the modulus of the product of all weights. The assumptions are that maxᵢ |vᵢ| tends to zero and R tends to r ≥ 0. The theorem allows complex weights of different sizes and phases, including zeros. It requires no randomness. For unit internal weights and end links a and b, R = |ab|^(1/n). Three examples illustrate the dependence on the links.

| End links | Limiting radius | Limiting probability measure |
|---|---|---|
| Either link absent at every length | 0 | Point mass at zero |
| Both links equal to 1/(L+1) | 1 | Uniform on the unit circle |
| Both links equal to exp(−c(L+1)), c > 0 | exp(−c) | Uniform on the smaller circle |

These substitutions illustrate the theorem. Section 8 of [the paper](https://doi.org/10.5281/zenodo.25168453) contrasts decoupled shifts with the two-band Ronkin prediction. When r = 1, the proved off-circle potential log(max(1, |E|)) is half the paper’s value per cell. This equality of formulas is the interpretation of the limit. The theorem extends that example with just two turns. Corollary 9.2 allows arbitrary multiband symbols and uses random perturbations throughout fixed end regions. The comparison covers neither that corollary in full nor the higher-dimensional random Theorem 1.

## Proof

**The determinant controls each root.** A permutation contributing to det(zI−A) can fix a row or move it to its successor. Moving one forces the successor to move, hence all rows move. The two terms give

```text
p(z) = ∏ᵢ (z − vᵢ) − ∏ᵢ wᵢ.
```

At each root the geometric mean of |z − vᵢ| equals R. Bounding each factor from above and below gives ||z|−R| ≤ maxᵢ |vᵢ|. The argument also works when a link vanishes.

**Power sums determine the angular limit.** Enumerate all roots xᵢ with algebraic multiplicity. For k ≥ 0 form the weighted sum Wₖ of products of n−1 factors, omitting factor i and multiplying by xᵢᵏ. Then W₀ = p′ and the coefficient of degree n−1 in Wₖ is the power sum Sₖ. The recurrence Wₖ₊₁ = X Wₖ − Sₖ p shows that changing only the constant term of p leaves Sₖ unchanged for k < n. Thus every fixed positive power has the same late spectral mean as the corresponding power of the vanishing diagonal. Mathlib’s complex mean-value theorem gives the matching circle mean.

**Continuous tests.** Conjugation gives the opposite powers. On the limiting circle, each pair z times its complex conjugate contributes r². A strict bound for a continuous function on that circle holds eventually at all roots, since the exceptional set in a fixed closed disk is compact and stays away from the circle. This proves convergence for mixed powers and permits uniform approximation on the circle alone. Mathlib’s complex Stone–Weierstrass induction applies to the algebra of multipliers preserving convergence of all mixed moments. This step includes the point mass when r = 0.

**The log potential.** For |E| ≠ r choose δ = ||E|−r|/2. The continuous test log(max(δ, |z−E|)) clips the distance before taking its logarithm. On the limiting circle and at all sufficiently late roots the distance is already at least δ. Factoring the monic characteristic polynomial and applying Mathlib’s log circle-average formula proves the limit. No limit on the circle is asserted.

## Supporting mathematics

The [claim map](CLAIM_MAP.tsv) relates the comparison and 28 [supporting declarations](AmoebaRonkin/Paper/Statements.lean) to the source text, version 1.03. The [definitions](AmoebaRonkin/Defs/Core.lean) and [five input structures](AmoebaRonkin/Defs/Inputs.lean) belong only to the supporting library.

Eighteen results cover geometric, determinant, analytic and probabilistic steps under their displayed hypotheses. For example, the matched determinant has degree **at most** m. The Bernoulli calculation bounds the Chernoff product. The equicontinuity argument takes the circle-average lower bound as a hypothesis. Five consistency witnesses show that each input structure has an instance. They do not construct the physical ensemble. The other five declarations use those structures.

| Supporting deduction | Input and boundary |
|---|---|
| Theorem 1 | Given growth, amplitude, minor, integral, uniform upper, continuity and lower-tail bounds, the abstract fixed-energy observable converges almost surely after normalization. Constructing the lattice data, the planar almost-everywhere step and distributional Laplacian argument remain external. |
| Corollary 9.1 | A nonempty exponent support with nonzero coefficients and an upper envelope gives the coefficient and separation alternatives. |
| Corollary 9.2 | A supplied balanced minor inequality for every fixed tilt and a uniform positive lower bound for the event weights give asymptotic lower bounds. |
| Corollary 9.3 | Polynomial size growth and a collar-width condition give a scaled exponential identity and a vanishing error scale. Gaussian tail integration and spectral transfer remain external. |
| Structural controls | An energy strictly inside the punctured unit disk gives the explicit two-band gap. A minimized, locally constant base gives the opposite one-sided slopes. |

## Checking the code

Follow [How to verify](README.md). The [probes](PrintAxioms.lean) report dependencies for all 29 declarations. The permitted axioms are propositional extensionality, classical choice and quotient soundness. The challenge has one intentional placeholder and is excluded from proof replay. Use `lake comparator --paranoid` for the extended comparison.

With the checkers, ripgrep and GNU time installed, `bash scripts/kernel_replay.sh` replays the library and solution and checks their export. Seven runs on the Lean 4.35.0 export passed. They used `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --verified`, `con-ron --verified` and NanoDa, both the bundled binary and a separate run of version 0.4.32. The two NanoDa runs used the same configuration. Each reported zero type-checking errors and a diagnostic about printing the axioms. The replay script runs the bundled version. A separate 0.4.32 binary can read the same generated `export.ndjson.nanoda.json` file.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
