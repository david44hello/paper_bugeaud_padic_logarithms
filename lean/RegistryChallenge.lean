-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Challenge Statements for Bugeaud's (2023) Problem on Linear Forms in Arbitrarily Many p-adic Logarithms

Self-contained definitions and statements of Theorems 1.1, 1.2, 1.3 and Corollary 1.4.
-/

@[expose] public section

open scoped NumberField
open MeasureTheory

namespace BugeaudPadicLogs

/-- Positive part of the natural logarithm: `log⁺ x = max 0 (log x)`. -/
noncomputable def logPlus (x : ℝ) : ℝ :=
  max 0 (Real.log x)

/-- Absolute logarithmic Weil height on a number field `E`:
`h(α) = (1 / [E : ℚ]) * ∑_v d_v log max(1, |α|_v)`. -/
noncomputable def weilHeight {E : Type*} [Field E] [NumberField E] (α : E) : ℝ :=
  Height.logHeight₁ α / (Module.finrank ℚ E : ℝ)

/-- Modified absolute logarithmic height `h*(α) = max(1, h(α))`. -/
noncomputable def weilHeightStar {E : Type*} [Field E] [NumberField E] (α : E) : ℝ :=
  max 1 (weilHeight α)

/-- Normalized discrete valuation `ord_𝔭(x) : ℤ` at a finite prime ideal `v` of `𝓞 E`,
normalized by `ord_𝔭(𝔭) = 1`. This integer-valued function represents the discrete order on
nonzero field elements (`+∞` at `0` is outside `ℤ`); every compared occurrence is applied to a
nonzero element. -/
noncomputable def padicOrd {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (x : E) : ℤ :=
  -(WithZero.log (v.valuation E x))

/-- Ramification index `e(𝔭 | p)` of a finite prime ideal `v` of `𝓞 E` over `ℤ`. -/
noncomputable def ramificationIdxOver {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) : ℕ :=
  v.asIdeal.ramificationIdx ℤ

/-- Normalized `p`-adic valuation `v_p(x) = ord_𝔭(x) / e(𝔭 | p)` (normalized by `v_p(p) = 1`). -/
noncomputable def padicValNormalized {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (x : E) : ℝ :=
  (padicOrd v x : ℝ) / (ramificationIdxOver v : ℝ)

/-- Local congruence `x ≡ 1 (mod 𝔭^a)` in `E_𝔭`: `v.valuation E (x - 1) ≤ exp(-a)`
(equivalently, `x = 1` or `a ≤ ord_𝔭(x - 1)`). -/
def IsLocalCongOne {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (a : ℕ) (x : E) : Prop :=
  v.valuation E (x - 1) ≤ WithZero.exp (-(a : ℤ))

/-- Primitivity of a nonzero vector `b` in a Euclidean lattice `Λ`:
`b ≠ 0` and `n • w = b` for `n : ℤ`, `w : Λ` implies `IsUnit n`. -/
def IsPrimitiveVec {r : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) (b : Λ) : Prop :=
  (b : EuclideanSpace ℝ (Fin r)) ≠ 0 ∧ ∀ (n : ℤ) (w : Λ), n • w = b → IsUnit n

/-- An element `z` of a field `E` is not a root of unity: `z ^ n ≠ 1` for every `n > 0`. -/
def NotRootOfUnity {E : Type*} [Field E] (z : E) : Prop :=
  ∀ n : ℕ, 0 < n → z ^ n ≠ 1

/-- **Theorem 1.1 (`thm:padic-lattice`, General `p`-adic exponent-lattice bound).**
For every number field degree `d₀ ≥ 1` and constants `c > 0`, `C > 0`, there exists `C₀ > 0`
(depending only on `d₀`, `c`, `C`) such that for every number field `E` with `[E : ℚ] = d₀`,
every finite prime ideal `v` of `𝓞 E` with `P = log (N𝔭)`, every integer `a ≥ 1` (`A = a P`),
every rank `r ≥ 1`, every discrete full Euclidean lattice `Λ ⊆ ℝ^r` with covolume `V` and
minimum `λ₁(Λ) ≥ c`, every group homomorphism `χ : Λ → Eˣ` satisfying `h(χ(s)) ≤ C A ‖s‖` and
`χ(s) ≡ 1 (mod 𝔭^a)` locally for all `s ∈ Λ`, and every primitive vector `b ∈ Λ` with `B = ‖b‖`
such that `z = χ(b)` is not a root of unity (`L = 1 + log⁺(B / V)`), one has
`ord_𝔭(z - 1) * P ≤ (C₀ * r^(5/2))^r * V * (A + L)`. -/
theorem thm_padic_lattice
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E = d₀ →
      ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
        (a : ℕ), 1 ≤ a →
      ∀ (r : ℕ), 1 ≤ r →
      ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
        [DiscreteTopology Λ] [IsZLattice ℝ Λ],
        (∀ s : Λ, (s : EuclideanSpace ℝ (Fin r)) ≠ 0 → c ≤ ‖(s : EuclideanSpace ℝ (Fin r))‖) →
      ∀ (χ : Multiplicative Λ →* Eˣ),
        (∀ s : Λ,
          weilHeight (χ (Multiplicative.ofAdd s) : E) ≤
            C * ((a : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) *
              ‖(s : EuclideanSpace ℝ (Fin r))‖) →
        (∀ s : Λ, IsLocalCongOne v a (χ (Multiplicative.ofAdd s) : E)) →
      ∀ (b : Λ), IsPrimitiveVec Λ b →
        NotRootOfUnity (χ (Multiplicative.ofAdd b) : E) →
        (padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) : ℝ) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
          (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
            ZLattice.covolume Λ volume *
            ((a : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
              (1 + logPlus (‖(b : EuclideanSpace ℝ (Fin r))‖ / ZLattice.covolume Λ volume))) := by
  sorry

/-- **Theorem 1.2 (`thm:bugeaud`, Unconditional resolution of Bugeaud's Problem 1.5).**
For every number field degree `d₀ ≥ 1`, there exists `C₁ > 0` (depending only on `d₀`) such that
for every integer `n ≥ 2`, every rational prime `p`, every number field `E` with `[E : ℚ] = d₀`,
every finite prime ideal `v` of `𝓞 E` lying above `p` (`(p : 𝓞 E) ∈ v.asIdeal`), every tuple
`α : Fin n → Eˣ`, and every exponent tuple `b : Fin n → ℤ` with `|b_{n-1}| = 1` and
`z = ∏ i, (α i : E)^(b i) ≠ 1`, setting `H_i = max(1, h(α_i))`, `H = ∏ i, H_i`, and
`B₀ = max(3, max_i |b_i|)`, both the main bound (1.4)
`v_p(z - 1) < C₁^n * n^(3n) * p^(d₀) * H * log(max(3, B₀ / H_{n-1}))`
and the refined bound (1.5)
`ord_𝔭(z - 1) ≤ C₁^n * n^(3n) * N𝔭 * H * (1 + log⁺(√(∑ b_i^2 H_i^2) / (H * N𝔭)))`
hold without any `p`-adic unit condition or multiplicative independence hypothesis. -/
theorem thm_bugeaud
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (n : ℕ) (hn : 2 ≤ n) (p : ℕ), p.Prime →
      ∀ (E : Type) [Field E] [NumberField E],
        Module.finrank ℚ E = d₀ →
        ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)),
          (p : 𝓞 E) ∈ v.asIdeal →
        ∀ (α : Fin n → Eˣ) (b : Fin n → ℤ),
          (b ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩).natAbs = 1 →
          (∏ i : Fin n, (α i : E) ^ (b i)) ≠ 1 →
          let z : E := ∏ i : Fin n, (α i : E) ^ (b i)
          let H : Fin n → ℝ := fun i => weilHeightStar (α i : E)
          let Hprod : ℝ := ∏ i : Fin n, H i
          let B₀ : ℝ := (max 3 (Finset.univ.sup fun i : Fin n => (b i).natAbs) : ℕ)
          padicValNormalized v (z - 1) <
            C₁ ^ n * (n : ℝ) ^ (3 * n) * (p : ℝ) ^ d₀ * Hprod *
              Real.log (max 3 (B₀ / H ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩)) ∧
          (padicOrd v (z - 1) : ℝ) ≤
            C₁ ^ n * (n : ℝ) ^ (3 * n) * (Ideal.absNorm v.asIdeal : ℝ) * Hprod *
              (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
                (Hprod * (Ideal.absNorm v.asIdeal : ℝ)))) := by
  sorry

/-- **Theorem 1.3 (`thm:complex`, Unified Archimedean complex-place lattice bound).**
For every number field degree `d₀ ≥ 1` and constants `c > 0`, `C > 0`, there exists `C₀ > 0`
(depending only on `d₀`, `c`, `C`) such that for every number field `E` with `[E : ℚ] = d₀`,
every complex embedding `σ : E →+* ℂ`, every rank `r ≥ 1`, every discrete full Euclidean lattice
`Λ ⊆ ℝ^r` with covolume `V` and minimum `λ₁(Λ) ≥ c`, every group homomorphism `χ : Λ → Eˣ`
satisfying `h(χ(s)) ≤ C ‖s‖` for all `s ∈ Λ`, and every vector `b ∈ Λ` with `B = ‖b‖` such that
`z = χ(b)` is not a root of unity (`L = 1 + log⁺(B / V)`), one has
`log⁺(1 / |σ(z) - 1|) ≤ (C₀ * r^(5/2))^r * V * L`. -/
theorem thm_complex
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E = d₀ →
      ∀ (σ : E →+* ℂ) (r : ℕ), 1 ≤ r →
      ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
        [DiscreteTopology Λ] [IsZLattice ℝ Λ],
        (∀ s : Λ, (s : EuclideanSpace ℝ (Fin r)) ≠ 0 → c ≤ ‖(s : EuclideanSpace ℝ (Fin r))‖) →
      ∀ (χ : Multiplicative Λ →* Eˣ),
        (∀ s : Λ, weilHeight (χ (Multiplicative.ofAdd s) : E) ≤
          C * ‖(s : EuclideanSpace ℝ (Fin r))‖) →
      ∀ (b : Λ),
        NotRootOfUnity (χ (Multiplicative.ofAdd b) : E) →
        logPlus (1 / ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖) ≤
          (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
            ZLattice.covolume Λ volume *
            (1 + logPlus (‖(b : EuclideanSpace ℝ (Fin r))‖ / ZLattice.covolume Λ volume)) := by
  sorry

/-- **Corollary 1.4 (`cor:diophantine`, Bugeaud's §5.3 exponential Diophantine equation).**
There exists an absolute constant `C_eff > 0` such that for every prime `p ≥ 5`, every positive
rational `A > 0`, and all nonnegative integers `m, n, ℓ` and integers `y ≥ 2`, `q ≥ 2` satisfying
`2^m + 6^n + 1 = A * p^ℓ * y^q`, one has
`q ≤ C_eff * h*(A) * (log p) * log(log p)`. -/
theorem cor_diophantine :
    ∃ C_eff : ℝ, 0 < C_eff ∧
    ∀ (p : ℕ), p.Prime → 5 ≤ p →
      ∀ (A : ℚ), 0 < A →
      ∀ (m n ℓ y q : ℕ), 2 ≤ y → 2 ≤ q →
        ((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) = A * (p : ℚ) ^ ℓ * (y : ℚ) ^ q →
        (q : ℝ) ≤ C_eff * weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
  sorry

end BugeaudPadicLogs
