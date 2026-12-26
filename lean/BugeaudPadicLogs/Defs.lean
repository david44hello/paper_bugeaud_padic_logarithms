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
# Shared Definitions for the paper

This module collects all definitions referenced by the formal statements of Theorems 1.1–1.3
and Corollary 1.4.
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

end BugeaudPadicLogs
