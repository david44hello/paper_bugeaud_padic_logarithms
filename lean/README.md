<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs compile cleanly under Lean's kernel | passed |
| nanoda | an independent proof checker re-verified the exported environment | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bugeaud_padic_logarithms/
<!-- LIVE-LINKS-END -->

# Bugeaud's (2023) Problem on Linear Forms in Arbitrarily Many p-adic Logarithms Solved

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bugeaud_padic_logarithms).

## What is proved

All four main results of version 1 of the paper are proved unconditionally in Lean 4 (`v4.37.1`), with zero custom axioms and zero external assumptions:

- **Theorem 1.1** (`BugeaudPadicLogs.thm_padic_lattice`): general p-adic exponent-lattice bound with rank factor `(C₀ r^(5/2))^r`.
- **Theorem 1.2** (`BugeaudPadicLogs.thm_bugeaud`): unconditional resolution of Bugeaud's Problem 1.5, proving both the main bound (1.4) and the refined bound (1.5) without any p-adic unit condition or multiplicative independence hypothesis.
- **Theorem 1.3** (`BugeaudPadicLogs.thm_complex`): unified Archimedean complex-place lattice bound with rank factor `(C₀ r^(5/2))^r`.
- **Corollary 1.4** (`BugeaudPadicLogs.cor_diophantine`): uniform exponent bound `q ≤ C_eff h*(A) (log p) log(log p)` for `2^m + 6^n + 1 = A p^ℓ y^q` with prime `p ≥ 5`, positive rational `A`, nonnegative integers `m, n, ℓ`, and integers `y, q ≥ 2`.

## Assumptions and unformalized items

- **Assumed results:** none (0 cited hypotheses, 0 custom axioms, 0 external computer checks).
- **Not in Lean:** All four compared propositions encode the numerical inequalities and the stated uniform dependencies of positive constants `C₀`, `C₁`, `C_eff`; effective computability of those constants (established in the paper) is not encoded as a separate predicate in the Lean propositions.

## Files

| File | Content |
| --- | --- |
| [RegistryChallenge.lean](RegistryChallenge.lean) | self-contained definitions and the four compared main results, with open proofs |
| [BugeaudPadicLogs/Paper/Statements.lean](BugeaudPadicLogs/Paper/Statements.lean) | the four main results wired directly to their proofs |
| [BugeaudPadicLogs/](BugeaudPadicLogs) | full proof library covering lattice reduction, isolated-zero Bezout, full row rank, global heights, column transformations, and all four main proofs |
| [CLAIM_MAP.tsv](CLAIM_MAP.tsv) | places in the paper and Lean declaration names |
| [WHAT_TO_READ.md](WHAT_TO_READ.md) | guide to the proof architecture, sources, and checks |

## How to verify

Install Lean through elan, Git, Bash, Python 3, and GNU coreutils. From this directory run:

```bash
./scripts/check.sh
```

The first run downloads the pinned Mathlib (`v4.37.1`). The last line is:

```text
PASS Build, source scan and mapped declaration audit.
```

`lake comparator` compares the proofs in `RegistrySolution` with the statements in `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
