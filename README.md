# Bugeaud's (2023) Problem on Linear Forms in Arbitrarily Many p-adic Logarithms Solved

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25629747](https://doi.org/10.5281/zenodo.25629747)).

What is in this repository:

- [`lean/`](lean/README.md): self-contained Lean 4 (`v4.37.1`) proof library, verification script, and comparison entry for all four main results of the paper (Theorems 1.1, 1.2, 1.3, and Corollary 1.4).

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has all definitions and the four compared main results. It imports Mathlib only. The library in `lean/BugeaudPadicLogs/` proves all four unconditionally from Mathlib.

| Paper | Lean | Result | External assumptions |
| --- | --- | --- | --- |
| Theorem 1.1 | `thm_padic_lattice` | General p-adic exponent-lattice bound with rank factor (C₀ r^(5/2))^r, covolume V, and A + 1 + log⁺(‖b‖ / V) for every full Euclidean lattice Λ with λ₁(Λ) ≥ c, homomorphism χ : Λ → Eˣ with h(χ(s)) ≤ C A ‖s‖ and χ(s) ≡ 1 (mod 𝔭^a) locally, and primitive b ∈ Λ with non-torsion z = χ(b). | none |
| Theorem 1.2 | `thm_bugeaud` | Unconditional resolution of Bugeaud's Problem 1.5 for every n ≥ 2, prime p, number field E of degree d₀, prime ideal 𝔭 above p, tuple α : Fin n → Eˣ, and exponents b : Fin n → ℤ (0-based indexing) with abs(b_{n-1}) = 1 and z ≠ 1, proving both the main bound (1.4) and the refined bound (1.5). | none |
| Theorem 1.3 | `thm_complex` | Unified Archimedean complex-place lattice bound log⁺(1 / abs(σ(z) - 1)) ≤ (C₀ r^(5/2))^r V (1 + log⁺(‖b‖ / V)) for every complex embedding σ : E →+* ℂ, full Euclidean lattice Λ with λ₁(Λ) ≥ c, homomorphism χ : Λ → Eˣ with h(χ(s)) ≤ C ‖s‖, and b ∈ Λ with non-torsion z = χ(b). | none |
| Corollary 1.4 | `cor_diophantine` | Uniform exponent bound q ≤ C_eff h*(A) (log p) log(log p) for Bugeaud's Section 5.3 exponential Diophantine equation 2^m + 6^n + 1 = A p^ℓ y^q with prime p ≥ 5, positive rational A, nonnegative integers m, n, ℓ, and integers y, q ≥ 2. | none |

All four compared propositions encode the numerical inequalities and the stated uniform dependencies of positive constants; effective computability of those constants (established in the paper) is not encoded as a separate predicate in the Lean propositions.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
