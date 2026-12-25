# Bugeaud's (2023) Problem on Linear Forms in Arbitrarily Many p-adic Logarithms Solved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/VSTTS.QSFKK  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25629747  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25629746

## Abstract

We resolve Problem 1.5 of Bugeaud (2023) unconditionally for every number of logarithms n ≥ 2, removing the secondary alternative in Kunrui Yu's p-adic linear forms in logarithms estimate whenever |bₙ| = 1. Specifically, for nonzero algebraic numbers α₁, …, αₙ in a number field of degree d₀, rational integers b₁, …, bₙ with |bₙ| = 1 and α₁^(b₁) ··· αₙ^(bₙ) ≠ 1, and any prime p, we prove vₚ(α₁^(b₁) ··· αₙ^(bₙ) - 1) < C₁^n n^(3n) p^(d₀) H log max{3, B₀/Hₙ} with an effectively computable constant C₁ = C₁(d₀), without requiring vₚ(αᵢ) = 0 or multiplicative independence. This bound is deduced from a general p-adic exponent-lattice estimate with rank factor (C₀ r^(5/2))^r, proved by extending the Gouillon–Chim derivative interpolation determinant to arbitrary rank, combining codimension-dependent saturated section reduction with an isolated-zero Bézout bound with local multiplicities. The same engine yields a matching Archimedean complex-place lattice bound with rank factor (C₀ r^(5/2))^r. As an application to Bugeaud's Section 5.3 exponential equation 2^m + 6^n + 1 = A p^ℓ y^q for any prime p ≥ 5, we eliminate the previous obstruction and establish the effective bound q ≪ h*(A)(log p) log log p independently of y.

## Contents

- `paper/bugeaud_padic_logarithms_v1.pdf`: the paper (v1, 20 pages).
- `paper/bugeaud_padic_logarithms_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 13:05:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
