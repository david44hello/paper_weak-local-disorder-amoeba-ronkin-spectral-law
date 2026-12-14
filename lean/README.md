# Spectral limits of two locally coupled opposite shifts

See [the paper](https://doi.org/10.5281/zenodo.25168453), Section 8 and Corollary 9.2.

The [single comparison](RegistryChallenge.lean) extends the two-band example to a deterministic cycle of length 2(L+1) with arbitrary complex directed weights. Assume their geometric mean in modulus tends to r ≥ 0 and the complex diagonal vanishes uniformly. Lean proves uniform convergence of all eigenvalue moduli to r and convergence of every continuous complex test average to the radius-r circle average, with a point mass at r = 0. For |E| ≠ r the normalized log modulus of the characteristic polynomial tends to log(max(r, |E|)) per orbital.

The [guide](WHAT_TO_READ.md) explains the proof and the 28 supporting declarations. Five use explicit input structures. The comparison leaves out the general random lattice theorem and the full end-disorder corollary.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module contains one deliberate placeholder. The proof and supporting library contain none. The command audits the axiom dependencies of all 29 mapped declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution with the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
