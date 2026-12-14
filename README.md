# Spectral limits of two opposite shifts coupled locally at their ends

Two open chains carry signals in opposite directions. Joining them at each end makes a single directed cycle. **How small can those two links be and still spread the eigenvalues around the unit circle?**

For unit internal hops, two nonzero turns whose log moduli grow sublinearly in the chain length suffice. Even a complex diagonal tending uniformly to zero is allowed. Leaving one turn absent at every length gives a point mass at zero instead.

Lean proves a more general deterministic result. Suppose the diagonal vanishes uniformly and the geometric mean of the moduli of all directed weights tends to r ≥ 0. All eigenvalue moduli approach r uniformly. Counting multiplicity, every continuous complex test has limiting spectral mean equal to its uniform average on the radius-r circle. For |E| ≠ r the log modulus of the characteristic polynomial per orbital tends to log(max(r, |E|)).

[Paper](https://doi.org/10.5281/zenodo.25168453) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The comparison extends the two-band example in Section 8. At r = 1 the log limit is half the paper’s per-cell Ronkin minimum. The general random lattice law and the full fixed-width end-disorder corollary are outside this comparison. The [supporting library](lean/AmoebaRonkin/Paper/Statements.lean) records separate results with their own hypotheses.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
