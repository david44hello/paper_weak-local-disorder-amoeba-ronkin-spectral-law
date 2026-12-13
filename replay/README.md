# Finite-section reproducibility archive
## version 0.10 — 20261213__14::26 ET. Arithmetic checks, deterministic probes and a retained accelerator observation.

## CPU replay

Use a fresh extraction of this archive. The reference CPU run used Python 3.14, NumPy 2.3.5, SciPy 1.16.3 and python-flint 0.9.0. Keep Python assertions enabled. The command verifies input hashes, regenerates the interval enclosures and matching records, checks two exact characteristic polynomials, reconstructs the table and repeats 204 of the primary log determinants on CPU. It creates the output directory. Choose a smaller positive worker count to reduce memory use.

```sh
python3 replay.py --workers 8 --out recheck
```

For a quick input and implementation test add `--test` and use a fresh output name. Exact comparisons of stored files assume the same software versions and matching order. A different valid matching or the last printed interval digits may change across library versions. Investigate any discrepancy. The log determinant cross-platform tolerance in the checker is 1e−9 per cell. The measured reference discrepancy was below 3.2e−14.

## Optional independent accelerator rerun

The reference accelerator run used an NVIDIA L4 with PyTorch 2.14.1+cu130 and NumPy 2.4.6. It also uses SciPy and threadpoolctl. The GPU is required for the following command only. The worker generates its matrices from public formulas and embedded seeds.

```sh
COLAB_OUTPUT_DIR="$PWD/fresh_accelerator" python3 sweep.py
```

The output consists of meta.json and sweep.jsonl. To summarize regenerated records, run from that fresh output directory.

```sh
REPLAY_THREADS=8 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 ../inspect_sweep.py
```

## Reading the records

- The first potential in each row is the primary probe. meta.json lists energies in order as real and imaginary parts. All potentials are per cell, with natural logarithms.
- The models are F (three hops), D (two opposite shifts), H2 and H3 (coupled two and three orbital examples). Use terms() in sweep.py for the exact hopping conventions. Clean, diagonal, fixed, sqrt, wide, bulk and bulk2 policies are defined in policies(). The support mask uses a strict depth cutoff. The same complex phases are reused between policies at fixed shape, L and repetition.
- A null log determinant records a nonfinite result. All 42 occur on the secondary zero-energy probe for the clean three-hop symbol. The Schur and direct eigenvalue diagnostics are unreliable for defective examples. The primary table uses LU.
- coefficient.py uses row and column indices starting at zero. Geometry labels and ordered matches are explicit in reference/integer/. H2 and H3 integer arithmetic scales the entire shifted matrix by five. Fields direct and modular distinguish exact integer interpolation from modular interpolation. A null direct field means only the modular extraction was requested.
- ronkin.py supplies outward enclosures. Its per-chunk files are scratch and may be discarded after replay. The two endpoint strings in potentials.json preserve more detail than the rounded human-readable ball string.
- The convergence theorem does not depend on any finite calculation here. These experiments do not establish sufficiency of one-layer noise or a clean-disk limit.

