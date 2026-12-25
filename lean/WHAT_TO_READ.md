# Reading Guide

Theorem numbers as in version 1 of the paper (*Bugeaud's (2023) Problem on Linear Forms in Arbitrarily Many p-adic Logarithms Solved*, [doi:10.5281/zenodo.25629747](https://doi.org/10.5281/zenodo.25629747)).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Structure of the proof library

All shared definitions live in `BugeaudPadicLogs/Defs.lean` and are copied verbatim, in the same order, into `RegistryChallenge.lean`.

1. **`BugeaudPadicLogs/Defs.lean`**: `logPlus`, `weilHeight` (normalized absolute logarithmic Weil height via Mathlib's `Height.logHeight₁`), `weilHeightStar`, `padicOrd`, `ramificationIdxOver`, `padicValNormalized`, `IsLocalCongOne`, `IsPrimitiveVec`, and `NotRootOfUnity`.
2. **`BugeaudPadicLogs/Lattice.lean`**: Section 2 lattice geometry — ball volume bounds (`lem_balls_*`), codimension-dependent saturated section reduction (`lem_reduction`), quotient-coordinate dual basis (`lem_quotient`), and coset lower bounds (`lem_coset`), using Minkowski's second theorem (`External/Minkowski/`).
3. **`BugeaudPadicLogs/Bezout.lean`**: Proposition 3.1 (`prop_bezout`) — isolated-zero Bezout inequality with localized lengths over an algebraically closed field of characteristic zero, proved via homogeneous systems of parameters, Cohen–Macaulay regular sequences, Herbrand-quotient length multiplicativity, and graded prime filtrations (`External/Algebra/YuPadicGraded.lean`).
4. **`BugeaudPadicLogs/FullRankBezout.lean`, `FullRankSlice.lean`, `FullRank.lean`**: Proposition 3.2 (`prop_full_rank`) — generic linear slicing, bidegree Bézout bounds over function fields, and full row rank of the higher-rank derivative interpolation determinant on `ℂ^k × ℂˣ`, combining the stabilizer dimension bound, `External/Algebra/YuPadicTaylor.lean`, `prop_bezout`, and the lattice coset/ball counts from `Lattice.lean`.
5. **`BugeaudPadicLogs/Hadamard.lean`, `GlobalHeight.lean`, `ColTransform.lean`, `HeightTools.lean`**: Section 4 interpolation machinery — complex Hadamard determinant inequality, global Weil height product estimates (finite and infinite places), nonnegative triangular polynomial column transformations `F_t(X)`, and `p`-adic/Weil height utilities.
6. **`BugeaudPadicLogs/PadicMain.lean`**: Theorem 1.1 (`thm_padic_lattice_proof`), combining the rank-uniform interpolation determinant, `p`-adic Taylor truncation (`External/Padic/YuPadicSeries.lean`), and the product formula.
7. **`BugeaudPadicLogs/BugeaudMain.lean`**: Theorem 1.2 (`thm_bugeaud_proof`), deducing both (1.4) and (1.5) unconditionally from Theorem 1.1 via weighted-lattice rescaling, valuation/residue-kernel sublattice descent, and torsion handling.
8. **`BugeaudPadicLogs/ComplexMain.lean`**: Theorem 1.3 (`thm_complex_proof`), lifting complex arguments into an augmented rank-`(r + 2)` lattice and combining `prop_full_rank` with the nonnegative column weights of `ColTransform.lean`.
9. **`BugeaudPadicLogs/DiophantineCor.lean`**: Corollary 1.4 (`cor_diophantine_proof`), partitioning `(m, n)` into one `2`-adic regime (via Theorem 1.2) and two Archimedean regimes (via Theorem 1.3 in rank 4).
10. **`BugeaudPadicLogs/Paper/Statements.lean`**: wires the four compared declarations (`thm_padic_lattice`, `thm_bugeaud`, `thm_complex`, `cor_diophantine`) directly to their proofs.

## Sources and bundled modules

Under `BugeaudPadicLogs/External/`, the repository carries only the Apache-2.0 supporting modules needed by this proof (with original copyright and license headers preserved):

- `External/Minkowski/`: `Init.lean`, `Minimum.lean`, `MinkowskiSecond.lean` (successive minima and Minkowski's second theorem, by Samuel Schlesinger, Karn Seth, and Abdulrahman Diaa).
- `External/Algebra/`: `DFinsuppExtendDomain.lean`, `DirectSumInternal.lean`, `GradedQuotient.lean`, `HomogeneousQuotient.lean`, `SubmoduleIndependent.lean`, `YuPadicGraded.lean`, `YuPadicTaylor.lean` (graded algebra quotients, homogeneous prime filtrations, and higher-order Taylor multiplicity bounds; adapted from Tau Ceti).
- `External/Padic/`: `YuPadicLocalCore.lean`, `YuPadicSeries.lean` (local `p`-adic power-series convergence and truncation; adapted from Tau Ceti).

## Scope and conventions

All four compared propositions encode the numerical inequalities and the stated uniform dependencies of positive constants; effective computability of those constants (established in the paper) is not encoded as a separate predicate in the Lean propositions. In `CLAIM_MAP.tsv`, `hypotheses = none` means zero external assumed results beyond the mathematical hypotheses stated inside each theorem.

## Verification checks

- **Lean 4 (`v4.37.1`)**: compiles `BugeaudPadicLogs`, `RegistrySolution`, and `PrintAxioms` cleanly under default `200,000` heartbeats with zero `sorry`s and zero custom axioms (`[propext, Classical.choice, Quot.sound]`). `RegistryChallenge.lean` intentionally contains the four `sorry` comparison placeholders required by `lake comparator`.
- **`lake comparator`**: verifies in standard and `--paranoid` modes that every compared theorem in `RegistrySolution` matches the corresponding declaration in `RegistryChallenge` definitionally and uses only permitted axioms.
- **`nanoda`**: independent external proof checker re-verifying the exported Lean environment.
- **`./scripts/check.sh`**: checks `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources for forbidden constructs, builds all targets, and audits `PrintAxioms.lean` against `CLAIM_MAP.tsv`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
