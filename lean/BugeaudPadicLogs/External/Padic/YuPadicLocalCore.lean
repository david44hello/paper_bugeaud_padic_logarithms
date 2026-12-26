module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Local $\mathfrak{p}$-Adic Analysis for Kunrui Yu's Theorem

This module provides the (under standard Lean axioms) local $\mathfrak{p}$-adic machinery needed in
the proof of
Kunrui Yu's bound `NumberField.yu_padicLogarithms_bound`:

1. Exact ramification/inertia valuation bridge for height-one primes `v` of `𝓞 K` lying over a
   rational prime `p`, together with the `v`-adic Liouville evaluation bound from `TauCeti`.
2. The `ρ`-free prime-power step choice `(q, r_k, ρ)` satisfying `1/2 ≤ ρ`, `q / ρ ≤ 2`,
   `(e / (p - 1)) / ρ ≤ 1`, `ρ ≤ 2 e`, `1 / (ρ f log p) ≤ 2 / log 3`, and
   `q / (ρ f log p) ≤ 2 / log 2`, together with exact Lifting-the-Exponent and root-of-unity
   exclusion on `v.adicCompletion K`.
-/

public section

open IsDedekindDomain Filter Topology BigOperators
open scoped NumberField WithZero

namespace NumberField.YuPadic

section ValuationBridge

variable {K : Type*} [Field K] [NumberField K]

/-- Additive `v`-adic order on `K`, definitionally equal to `NumberField.padicOrder v`. -/
noncomputable def localOrder (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  -WithZero.log (v.valuation K x)

/-- Additive `v`-adic order on the completion `v.adicCompletion K`. -/
noncomputable def compOrder (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) : ℤ :=
  -WithZero.log (Valued.v x)

@[simp]
theorem localOrder_zero (v : HeightOneSpectrum (𝓞 K)) : localOrder v 0 = 0 := by
  simp [localOrder]

@[simp]
theorem localOrder_one (v : HeightOneSpectrum (𝓞 K)) : localOrder v 1 = 0 := by
  simp [localOrder]

@[simp]
theorem compOrder_zero (v : HeightOneSpectrum (𝓞 K)) : compOrder v 0 = 0 := by
  simp [compOrder]

@[simp]
theorem compOrder_one (v : HeightOneSpectrum (𝓞 K)) : compOrder v 1 = 0 := by
  simp [compOrder]

@[simp]
theorem compOrder_neg (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    compOrder v (-x) = compOrder v x := by
  simp [compOrder]

@[simp]
theorem compOrder_inv (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    compOrder v x⁻¹ = -compOrder v x := by
  simp [compOrder]

@[simp]
theorem compOrder_algebraMap (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    compOrder v (algebraMap K (v.adicCompletion K) x) = localOrder v x := by
  rw [compOrder, localOrder]
  exact congrArg (fun z ↦ -WithZero.log z)
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x)

theorem compOrder_mul (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    compOrder v (x * y) = compOrder v x + compOrder v y := by
  rw [compOrder, compOrder, compOrder, map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem compOrder_div (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    compOrder v (x / y) = compOrder v x - compOrder v y := by
  rw [compOrder, compOrder, compOrder, map_div₀,
    WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem compOrder_pow (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (n : ℕ) :
    compOrder v (x ^ n) = (n : ℤ) * compOrder v x := by
  simp [compOrder, map_pow]

theorem compOrder_zpow (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (n : ℤ) :
    compOrder v (x ^ n) = n * compOrder v x := by
  simp [compOrder, map_zpow₀]

theorem valued_eq_exp_neg_compOrder (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K}
    (hx : x ≠ 0) :
    Valued.v x = WithZero.exp (-compOrder v x) := by
  rw [compOrder, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

theorem valued_le_exp_neg_iff (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (m : ℤ) :
    Valued.v x ≤ WithZero.exp (-m) ↔ x = 0 ∨ m ≤ compOrder v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valued_eq_exp_neg_compOrder v hx, WithZero.exp_le_exp]
    simp [hx]

theorem valued_lt_exp_neg_iff (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (m : ℤ) :
    Valued.v x < WithZero.exp (-m) ↔ x = 0 ∨ m < compOrder v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valued_eq_exp_neg_compOrder v hx, WithZero.exp_lt_exp]
    simp [hx]

theorem valued_le_exp_neg_of_real_le (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K)
    {r : ℝ} (h : x ≠ 0 → r ≤ (compOrder v x : ℝ)) :
    Valued.v x ≤ WithZero.exp (-⌈r⌉) := by
  rw [valued_le_exp_neg_iff]
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (Int.ceil_le.mpr (h hx))

theorem real_le_compOrder_of_valued_le (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K}
    (hx : x ≠ 0) {m : ℤ} (h : Valued.v x ≤ WithZero.exp (-m)) :
    (m : ℝ) ≤ (compOrder v x : ℝ) := by
  have hm : m ≤ compOrder v x := ((valued_le_exp_neg_iff v x m).mp h).resolve_left hx
  exact_mod_cast hm

theorem valued_add_le_exp_neg (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K} {m : ℤ}
    (hx : Valued.v x ≤ WithZero.exp (-m)) (hy : Valued.v y ≤ WithZero.exp (-m)) :
    Valued.v (x + y) ≤ WithZero.exp (-m) :=
  (Valuation.map_add_le_max' _ x y).trans (max_le hx hy)

theorem valued_sub_le_exp_neg (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K} {m : ℤ}
    (hx : Valued.v x ≤ WithZero.exp (-m)) (hy : Valued.v y ≤ WithZero.exp (-m)) :
    Valued.v (x - y) ≤ WithZero.exp (-m) := by
  rw [sub_eq_add_neg]
  exact valued_add_le_exp_neg v hx (by simpa using hy)

theorem valued_mul_le_exp_neg (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K} {m₁ m₂ : ℤ}
    (hx : Valued.v x ≤ WithZero.exp (-m₁)) (hy : Valued.v y ≤ WithZero.exp (-m₂)) :
    Valued.v (x * y) ≤ WithZero.exp (-(m₁ + m₂)) := by
  rw [map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hx hy

theorem valued_sum_le_exp_neg {ι : Type*} (v : HeightOneSpectrum (𝓞 K)) (s : Finset ι)
    (f : ι → v.adicCompletion K) (m : ℤ)
    (hf : ∀ i ∈ s, Valued.v (f i) ≤ WithZero.exp (-m)) :
    Valued.v (∑ i ∈ s, f i) ≤ WithZero.exp (-m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valued_add_le_exp_neg v (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem valued_intCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Valued.v (n : v.adicCompletion K) ≤ 1 := by
  have h1 : (n : v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) (n : 𝓞 K) := by
    simp
  rw [h1]
  exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v (n : 𝓞 K)

private theorem valued_natCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Valued.v (n : v.adicCompletion K) ≤ 1 := by
  simpa using valued_intCast_le_one v (n : ℤ)

theorem compOrder_add_eq_left_of_lt (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hlt : Valued.v y < Valued.v x) :
    x + y ≠ 0 ∧ compOrder v (x + y) = compOrder v x := by
  have hval : Valued.v (x + y) = Valued.v x := Valuation.map_add_eq_of_lt_left _ hlt
  have hne : x + y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact (Valuation.ne_zero_iff _).2 hx hval.symm
  exact ⟨hne, by simp [compOrder, hval]⟩

theorem valued_add_eq_of_lt_compOrder (v : HeightOneSpectrum (𝓞 K)) {x y : v.adicCompletion K}
    (hx : x ≠ 0) (hy : y = 0 ∨ compOrder v x < compOrder v y) :
    Valued.v (x + y) = Valued.v x := by
  rcases hy with rfl | hlt
  · simp
  · refine Valuation.map_add_eq_of_lt_left _ ?_
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [map_zero, valued_eq_exp_neg_compOrder v hx]
      exact WithZero.zero_lt_coe _
    · rw [valued_eq_exp_neg_compOrder v hx, valued_eq_exp_neg_compOrder v hy0, WithZero.exp_lt_exp]
      omega

/-- Exact `v`-adic valuation of a rational prime `p` when `v.asIdeal` lies above `(p)`. -/
theorem valuation_natCast_prime (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    v.valuation K (p : K) = WithZero.exp (-(v.asIdeal.ramificationIdx ℤ : ℤ)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let vp : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, Ideal.span_singleton_prime hpZ.ne_zero |>.mpr hpZ,
      by simp [hp.ne_zero]⟩
  let _ : v.asIdeal.LiesOver vp.asIdeal := ⟨hv.symm⟩
  have h1 := HeightOneSpectrum.valuation_liesOver (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K) vp v (p : ℚ)
  have hpval : vp.valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
    change vp.valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg vp hpZ.ne_zero]
    have hspan : (Ideal.span {(p : ℤ)} : Ideal ℤ) = vp.asIdeal := rfl
    rw [hspan, Associates.count_self vp.associates_irreducible]
    simp
  rw [hpval, ← WithZero.exp_nsmul, map_natCast] at h1
  simpa using h1.symm

theorem localOrder_natCast_prime (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    localOrder v (p : K) = (v.asIdeal.ramificationIdx ℤ : ℤ) := by
  rw [localOrder, valuation_natCast_prime v hp hv, WithZero.log_exp, neg_neg]

theorem compOrder_natCast_prime (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    compOrder v (p : v.adicCompletion K) = (v.asIdeal.ramificationIdx ℤ : ℤ) := by
  have hcast : (p : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (p : K) := by simp
  rw [hcast, compOrder_algebraMap, localOrder_natCast_prime v hp hv]

theorem valuation_intCast_eq_one_of_not_dvd (v : HeightOneSpectrum (𝓞 K)) {p : ℕ}
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {m : ℤ} (hm : ¬ ((p : ℤ) ∣ m)) :
    v.valuation K (m : K) = 1 := by
  have hm_not_mem : (m : 𝓞 K) ∉ v.asIdeal := by
    intro hmem
    have h1 : m ∈ Ideal.under ℤ v.asIdeal := by
      change algebraMap ℤ (𝓞 K) m ∈ v.asIdeal
      simpa using hmem
    rw [hv, Ideal.mem_span_singleton] at h1
    exact hm h1
  have hcast : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hm_not_mem

theorem compOrder_intCast_eq (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {m : ℤ} (hm : m ≠ 0) :
    compOrder v (m : v.adicCompletion K) =
      (v.asIdeal.ramificationIdx ℤ : ℤ) * (padicValInt p m : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Infinite (𝓞 K) := Infinite.of_injective ((Int.cast : ℤ → 𝓞 K)) (Int.cast_injective)
  have hcast : (m : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (m : K) := by simp
  rw [hcast, compOrder_algebraMap]
  set k : ℕ := multiplicity p m.natAbs
  have hk_eq : padicValInt p m = k := rfl
  have hdvd : (p : ℤ) ^ k ∣ m := by
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hm)).mpr le_rfl
  obtain ⟨u, hu⟩ := hdvd
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact hm hu
  have hndvd : ¬ ((p : ℤ) ∣ u) := by
    intro ⟨w, hw⟩
    have hpow : (p : ℤ) ^ (k + 1) ∣ m := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    have hle : k + 1 ≤ multiplicity p m.natAbs := by
      rw [← multiplicity_dvd_iff_le (p := p) (Int.natAbs_ne_zero.mpr hm)]
      rw [← Nat.cast_pow, Int.natCast_dvd] at hpow
      exact hpow
    omega
  have hvu : v.valuation K (u : K) = 1 := valuation_intCast_eq_one_of_not_dvd v hv hndvd
  have hmK : (m : K) = (p : K) ^ k * (u : K) := by exact_mod_cast hu
  rw [localOrder, hmK, map_mul, map_pow, hvu, mul_one, valuation_natCast_prime v hp hv,
    ← WithZero.exp_nsmul, WithZero.log_exp, hk_eq]
  simp [mul_comm]

theorem compOrder_natCast_eq (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) {m : ℕ} (hm : m ≠ 0) :
    compOrder v (m : v.adicCompletion K) =
      (v.asIdeal.ramificationIdx ℤ : ℤ) * (multiplicity p m : ℤ) := by
  have hmZ : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simpa [padicValInt.of_nat] using compOrder_intCast_eq v hp hv hmZ

/-- Exact formula `Ideal.absNorm v.asIdeal = p ^ f` for `v` lying over `(p)`. -/
theorem absNorm_asIdeal_eq_pow_inertiaDeg (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)}) :
    Ideal.absNorm v.asIdeal = p ^ v.asIdeal.inertiaDeg ℤ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Infinite (𝓞 K) := Infinite.of_injective ((Int.cast : ℤ → 𝓞 K)) (Int.cast_injective)
  let _ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hv.symm⟩
  exact (Ideal.pow_inertiaDeg p v.asIdeal).symm


end ValuationBridge

end NumberField.YuPadic
