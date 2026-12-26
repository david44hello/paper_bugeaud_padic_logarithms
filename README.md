# Bugeaud's (2023) Problem on Linear Forms in Arbitrarily Many p-adic Logarithms Solved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/VSTTS.QSFKK  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25643685  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25629746

## Abstract

We resolve Problem 1.5 of Bugeaud (2023) unconditionally for every number of logarithms n ≥ 2, removing the secondary alternative in Kunrui Yu's p-adic linear forms in logarithms estimate whenever |bₙ| = 1. Specifically, for nonzero algebraic numbers α₁, …, αₙ in a number field of degree d₀, rational integers b₁, …, bₙ with |bₙ| = 1 and α₁^(b₁) ··· αₙ^(bₙ) ≠ 1, and any prime p, we prove vₚ(α₁^(b₁) ··· αₙ^(bₙ) - 1) < C₁^n n^(3n) p^(d₀) H log max{3, B₀/Hₙ} with an effectively computable constant C₁ = C₁(d₀), without requiring vₚ(αᵢ) = 0 or multiplicative independence. This bound is deduced from a general p-adic exponent-lattice estimate with rank factor (C₀ r^(5/2))^r, proved by extending the Gouillon–Chim derivative interpolation determinant to arbitrary rank, combining codimension-dependent saturated section reduction with an isolated-zero Bézout bound with local multiplicities. The same engine yields a matching Archimedean complex-place lattice bound with rank factor (C₀ r^(5/2))^r. As an application to Bugeaud's Section 5.3 exponential equation 2^m + 6^n + 1 = A p^ℓ y^q for any prime p ≥ 5, we eliminate the previous obstruction and establish the effective bound q ≪ h*(A)(log p) log log p independently of y.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bugeaud_padic_logarithms/tree/main/lean (all 4 compared main theorems and corollaries are checked with lake comparator and nanoda 0.4.32). Theorem 1.1 (BugeaudPadicLogs.thm_padic_lattice), Theorem 1.2 (BugeaudPadicLogs.thm_bugeaud, proving both bounds (1.4) and (1.5) unconditionally for every n >= 2 and |b_{n-1}| = 1 without p-adic unit or multiplicative-independence hypotheses), Theorem 1.3 (BugeaudPadicLogs.thm_complex), and Corollary 1.4 (BugeaudPadicLogs.cor_diophantine) are proved unconditionally from Lean's three standard axioms alone, with no external theorem inputs, no custom axioms, no native_decide, and no own steps of this paper assumed (using Apache-2.0 Minkowski and p-adic helper modules attributed in NOTICE). Note on Lean statements: all four theorems formalize the inequalities and stated uniform dependencies of positive constants C_0, C_1, and C_eff; effective computability of those constants (established in the paper) is not encoded as a separate predicate in Lean.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bugeaud_padic_logarithms/

## Contents

- `paper/bugeaud_padic_logarithms_v2.pdf`: the paper (v2, 20 pages).
- `paper/bugeaud_padic_logarithms_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bugeaud_padic_logarithms/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_bugeaud_padic_logarithms/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 13:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bugeaud_padic_logarithms/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bugeaud_padic_logarithms/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 00:55:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981623** (`2026-12-26 01:07:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
