-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Triangular Column Transformation (Lemma 4.1)

Formalizes Section 4 of the paper: Chim's triangular binomial column transformation `F_t(x)`,
row scaling `R₀^i` with `R₀ = lcm(1, ..., b₀)`, integrality of `R₀^i [x^i] F_t(j + x)`,
Chebyshev's bound `log R₀ ≤ 3 b₀`, and the size bound `≤ exp(8 δ log(e/δ) K J)`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace BugeaudPadicLogs

/-- `R₀ = lcm(1, 2, ..., b₀)` (equals `1` for `b₀ = 0`). -/
def lcmUpto (b₀ : ℕ) : ℕ :=
  (Finset.Icc 1 b₀).lcm id

/-- Generalized rising binomial polynomial `∏_{r=1}^m (x + r) / m!` in `ℚ[x]`. -/
noncomputable def risingBinomPoly (m : ℕ) : Polynomial ℚ :=
  ((m.factorial : ℚ)⁻¹ : ℚ) • ∏ r ∈ Finset.Icc 1 m, (Polynomial.X + Polynomial.C (r : ℚ))

/-- Chim's degree-`t` polynomial `F_t(x) = C(x + b₀, b₀)^q * C(x + v₀, v₀)` where
`t = q * b₀ + v₀` (`0 ≤ v₀ < b₀`, for `b₀ ≥ 1`). -/
noncomputable def chimPoly (b₀ t : ℕ) : Polynomial ℚ :=
  (risingBinomPoly b₀) ^ (t / b₀) * risingBinomPoly (t % b₀)

lemma lcmUpto_pos (b₀ : ℕ) : 0 < lcmUpto b₀ := by
  exact Nat.lcmUpto_pos b₀

lemma dvd_lcmUpto {b₀ r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ b₀) : r ∣ lcmUpto b₀ := by
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)

private lemma prod_X_add_C_monic (s : Finset ℕ) :
    (∏ r ∈ s, (Polynomial.X + Polynomial.C (r : ℚ))).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_add_C (r : ℚ))

private lemma prod_X_add_C_natDegree (s : Finset ℕ) :
    (∏ r ∈ s, (Polynomial.X + Polynomial.C (r : ℚ))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rw [(Polynomial.monic_X_add_C (a : ℚ)).natDegree_mul (prod_X_add_C_monic s)]
    rw [Polynomial.natDegree_X_add_C, ih]
    omega

private lemma risingBinomPoly_natDegree (m : ℕ) :
    (risingBinomPoly m).natDegree = m := by
  rw [risingBinomPoly, ← Polynomial.C_mul']
  have hf : ((m.factorial : ℚ)⁻¹ : ℚ) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [Polynomial.natDegree_C_mul hf, prod_X_add_C_natDegree, Nat.card_Icc]
  omega

private lemma risingBinomPoly_leadingCoeff (m : ℕ) :
    (risingBinomPoly m).leadingCoeff = ((m.factorial : ℚ)⁻¹ : ℚ) := by
  rw [Polynomial.leadingCoeff, risingBinomPoly_natDegree]
  rw [risingBinomPoly, Polynomial.coeff_smul, smul_eq_mul]
  have hdeg : (∏ r ∈ Finset.Icc 1 m, (Polynomial.X + Polynomial.C (r : ℚ))).natDegree = m := by
    rw [prod_X_add_C_natDegree, Nat.card_Icc]; omega
  have hlc : (∏ r ∈ Finset.Icc 1 m, (Polynomial.X + Polynomial.C (r : ℚ))).coeff m = 1 := by
    have hmon := (prod_X_add_C_monic (Finset.Icc 1 m)).leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hmon
    exact hmon
  rw [hlc, mul_one]

private lemma risingBinomPoly_leadingCoeff_pos (m : ℕ) :
    0 < (risingBinomPoly m).leadingCoeff := by
  rw [risingBinomPoly_leadingCoeff]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))

private lemma risingBinomPoly_ne_zero (m : ℕ) :
    risingBinomPoly m ≠ 0 := by
  intro h
  have := risingBinomPoly_leadingCoeff_pos m
  rw [h, Polynomial.leadingCoeff_zero] at this
  exact lt_irrefl 0 this

lemma chimPoly_natDegree {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (t : ℕ) :
    (chimPoly b₀ t).natDegree = t := by
  rw [chimPoly, Polynomial.natDegree_mul
    (pow_ne_zero _ (risingBinomPoly_ne_zero b₀))
    (risingBinomPoly_ne_zero (t % b₀))]
  rw [Polynomial.natDegree_pow, risingBinomPoly_natDegree, risingBinomPoly_natDegree]
  have := Nat.div_add_mod t b₀
  linarith

private lemma chimPoly_natDegree_all (b₀ t : ℕ) :
    (chimPoly b₀ t).natDegree = t := by
  rcases Nat.eq_zero_or_pos b₀ with rfl | hb₀
  · simp [chimPoly, risingBinomPoly_natDegree]
  · exact chimPoly_natDegree hb₀ t

private lemma coeff_nonneg_mul {P Q : Polynomial ℚ}
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) (k : ℕ) :
    0 ≤ (P * Q).coeff k := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hP x.1) (hQ x.2))

private lemma coeff_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ (f i).coeff k) :
    ∀ k, 0 ≤ (∏ i ∈ s, f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha]
    exact coeff_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) k

private lemma risingBinomPoly_coeff_nonneg (m k : ℕ) :
    0 ≤ (risingBinomPoly m).coeff k := by
  rw [risingBinomPoly, Polynomial.coeff_smul, smul_eq_mul]
  apply mul_nonneg
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · apply coeff_nonneg_prod
    intro r _ j
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    apply add_nonneg
    · split_ifs <;> norm_num
    · split_ifs
      · exact Nat.cast_nonneg r
      · norm_num

private lemma coeff_nonneg_pow {P : Polynomial ℚ} (hP : ∀ k, 0 ≤ P.coeff k) (n k : ℕ) :
    0 ≤ (P ^ n).coeff k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ]
    exact coeff_nonneg_mul ih hP k

lemma chimPoly_coeff_nonneg {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (t k : ℕ) :
    0 ≤ (chimPoly b₀ t).coeff k := by
  rw [chimPoly]
  exact coeff_nonneg_mul (coeff_nonneg_pow (risingBinomPoly_coeff_nonneg b₀) (t / b₀))
    (risingBinomPoly_coeff_nonneg (t % b₀)) k

lemma chimPoly_leadingCoeff_pos {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (t : ℕ) :
    0 < (chimPoly b₀ t).coeff t := by
  have hd := chimPoly_natDegree hb₀ t
  have hlc : (chimPoly b₀ t).coeff t = (chimPoly b₀ t).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hd]
  rw [hlc, chimPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow]
  exact mul_pos (pow_pos (risingBinomPoly_leadingCoeff_pos b₀) _)
    (risingBinomPoly_leadingCoeff_pos (t % b₀))

private lemma factorial_pow_mul_factorial_dvd (b₀ q v₀ : ℕ) :
    b₀.factorial ^ q * v₀.factorial ∣ (q * b₀ + v₀).factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : b₀.factorial ^ (q + 1) * v₀.factorial =
        (b₀.factorial ^ q * v₀.factorial) * b₀.factorial := by ring
    rw [h1]
    have h2 : (q + 1) * b₀ + v₀ = (q * b₀ + v₀) + b₀ := by ring
    rw [h2]
    exact dvd_trans (Nat.mul_dvd_mul_right ih b₀.factorial)
      (Nat.factorial_mul_factorial_dvd_factorial_add (q * b₀ + v₀) b₀)

private lemma int_coeff_mul {P Q : Polynomial ℚ}
    (hP : ∀ k, ∃ z : ℤ, P.coeff k = (z : ℚ))
    (hQ : ∀ k, ∃ z : ℤ, Q.coeff k = (z : ℚ)) :
    ∀ k, ∃ z : ℤ, (P * Q).coeff k = (z : ℚ) := by
  intro k
  rw [Polynomial.coeff_mul]
  choose fP hfP using hP
  choose fQ hfQ using hQ
  refine ⟨∑ x ∈ Finset.antidiagonal k, fP x.1 * fQ x.2, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hfP, hfQ]

private lemma int_coeff_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, ∀ k, ∃ z : ℤ, (f i).coeff k = (z : ℚ)) :
    ∀ k, ∃ z : ℤ, (∏ i ∈ s, f i).coeff k = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  | @insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha]
    exact int_coeff_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) k

private lemma int_coeff_pow {P : Polynomial ℚ}
    (hP : ∀ k, ∃ z : ℤ, P.coeff k = (z : ℚ)) (n : ℕ) :
    ∀ k, ∃ z : ℤ, (P ^ n).coeff k = (z : ℚ) := by
  induction n with
  | zero =>
    intro k
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  | succ n ih =>
    intro k
    rw [pow_succ]
    exact int_coeff_mul ih hP k

private lemma factorial_mul_risingBinomPoly_int (m : ℕ) :
    ∀ k, ∃ z : ℤ, (Polynomial.C (m.factorial : ℚ) * risingBinomPoly m).coeff k = (z : ℚ) := by
  have hEq : Polynomial.C (m.factorial : ℚ) * risingBinomPoly m =
      ∏ r ∈ Finset.Icc 1 m, (Polynomial.X + Polynomial.C (r : ℚ)) := by
    rw [risingBinomPoly, ← Polynomial.C_mul', ← mul_assoc, ← Polynomial.C_mul]
    have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [mul_inv_cancel₀ hf, Polynomial.C_1, one_mul]
  rw [hEq]
  apply int_coeff_prod
  intro r _ k
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨1, by simp⟩
  · by_cases hk0 : k = 0
    · subst hk0
      exact ⟨(r : ℤ), by simp⟩
    · refine ⟨0, ?_⟩
      simp [hk1, hk0, eq_comm]

/-- Common denominator of coefficients of `F_t` divides `t!`: `t! * [x^k] F_t(x) ∈ ℤ`. -/
lemma chimPoly_mul_factorial_int {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (t k : ℕ) :
    ∃ z : ℤ, ((t.factorial : ℚ) * (chimPoly b₀ t).coeff k) = (z : ℚ) := by
  set q := t / b₀
  set v₀ := t % b₀
  have ht_eq : q * b₀ + v₀ = t := by
    dsimp [q, v₀]
    rw [Nat.mul_comm, Nat.div_add_mod]
  rcases factorial_pow_mul_factorial_dvd b₀ q v₀ with ⟨c, hc⟩
  rw [ht_eq] at hc
  have hpoly : Polynomial.C ((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) * chimPoly b₀ t =
      (Polynomial.C (b₀.factorial : ℚ) * risingBinomPoly b₀) ^ q *
      (Polynomial.C (v₀.factorial : ℚ) * risingBinomPoly v₀) := by
    rw [chimPoly, mul_pow]
    push_cast
    simp only [Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hint := int_coeff_mul
    (int_coeff_pow (factorial_mul_risingBinomPoly_int b₀) q)
    (factorial_mul_risingBinomPoly_int v₀) k
  rw [← hpoly, Polynomial.coeff_C_mul] at hint
  rcases hint with ⟨z₀, hz₀⟩
  refine ⟨(c : ℤ) * z₀, ?_⟩
  rw [hc]
  push_cast
  calc ((b₀.factorial : ℚ) ^ q * (v₀.factorial : ℚ) * (c : ℚ)) * (chimPoly b₀ t).coeff k
      = (c : ℚ) * (((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) * (chimPoly b₀ t).coeff k) := by
        push_cast; ring
    _ = (c : ℚ) * (z₀ : ℚ) := by rw [hz₀]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma taylor_monomial_coeff (r a : ℚ) (n i : ℕ) :
    (Polynomial.taylor r (Polynomial.monomial n a)).coeff i =
      a * (Nat.choose n i : ℚ) * r ^ (n - i) := by
  rw [Polynomial.taylor_apply, Polynomial.monomial_comp]
  have hmul : Polynomial.C a * (Polynomial.X + Polynomial.C r) ^ n =
      Polynomial.C a * ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((Nat.choose n k : ℚ) * r ^ (n - k)) * Polynomial.X ^ k := by
    congr 1
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
    calc Polynomial.X ^ k * Polynomial.C (r ^ (n - k)) * Polynomial.C (Nat.choose n k : ℚ)
        = (Polynomial.C (Nat.choose n k : ℚ) * Polynomial.C (r ^ (n - k))) * Polynomial.X ^ k := by
          ring
      _ = Polynomial.C ((Nat.choose n k : ℚ) * r ^ (n - k)) * Polynomial.X ^ k := by
          rw [← Polynomial.C_mul]
  rw [hmul, Polynomial.coeff_C_mul, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single i]
    · simp [mul_assoc]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi'
      exfalso
      exact hi' (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    have hsum0 : (∑ x ∈ Finset.range (n + 1),
        (Nat.choose n x : ℚ) * r ^ (n - x) * (if i = x then (1 : ℚ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hki : i ≠ k := by
        have hk' := Finset.mem_range.mp hk
        omega
      simp [hki]
    rw [hsum0, mul_zero]

private lemma taylor_coeff_eq_sum (P : Polynomial ℚ) (r : ℚ) (N i : ℕ)
    (hN : P.natDegree ≤ N) :
    (Polynomial.taylor r P).coeff i =
      ∑ t' ∈ Finset.range (N + 1), P.coeff t' * (Nat.choose t' i : ℚ) * r ^ (t' - i) := by
  have hP : P = ∑ t' ∈ Finset.range (N + 1), Polynomial.monomial t' (P.coeff t') := by
    ext k
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ≤ N
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk
        simp [hmk]
      · intro hk'
        exfalso
        exact hk' (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      refine (Finset.sum_eq_zero fun m hm => ?_).symm
      have hmk : m ≠ k := by
        have hm' := Finset.mem_range.mp hm
        omega
      simp [hmk]
  conv_lhs => rw [hP]
  rw [map_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  exact taylor_monomial_coeff r (P.coeff t') t' i

/-- Binomial column-combination identity:
`∑_{t'=0}^t ([x^{t'}] F_t) * C(t', i) * j^(t' - i) = [x^i] F_t(j + x)`. -/
lemma sum_chimCoeff_choose_mul_pow (b₀ t i j : ℕ) :
    ∑ t' ∈ Finset.range (t + 1),
      (chimPoly b₀ t).coeff t' * (Nat.choose t' i : ℚ) * (j : ℚ) ^ (t' - i) =
      (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i := by
  exact (taylor_coeff_eq_sum (chimPoly b₀ t) (j : ℚ) t i
    (le_of_eq (chimPoly_natDegree_all b₀ t))).symm

/-! ### Helper lemmas for Lemma 4.1(i) (`lem_col_transform_int`) -/

/-
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]

private lemma coeff_prod_X_add_C {ι : Type*} [DecidableEq ι]
=======
private lemma prod_X_add_C_eq_sum_powerset {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (c : ι → ℕ) :
    ∏ s ∈ U, (Polynomial.X + Polynomial.C ((c s : ℕ) : ℚ)) =
      ∑ S ∈ U.powerset,
        Polynomial.C ((∏ s ∈ S, c s : ℕ) : ℚ) * Polynomial.X ^ (U.card - S.card) := by
  induction U using Finset.induction_on with
  | empty =>
    simp
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]

private lemma coeff_prod_X_add_C {ι : Type*} [DecidableEq ι]
=======
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
=======
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]
-/

private lemma prod_X_add_C_eq_sum_powerset {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (c : ι → ℕ) :
    ∏ s ∈ U, (Polynomial.X + Polynomial.C ((c s : ℕ) : ℚ)) =
      ∑ S ∈ U.powerset,
        Polynomial.C ((∏ s ∈ S, c s : ℕ) : ℚ) * Polynomial.X ^ (U.card - S.card) := by
  induction U using Finset.induction_on with
  | empty =>
    simp
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS, Finset.card_insert_of_notMem haS,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ]
        push_cast
        rw [Polynomial.C_mul]
        ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
      have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
      rw [← h1, ← h2, hEq]

private lemma coeff_prod_X_add_C {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (c : ι → ℕ) (i : ℕ) (hi : i ≤ U.card) :
    (∏ s ∈ U, (Polynomial.X + Polynomial.C ((c s : ℕ) : ℚ))).coeff i =
      ∑ S ∈ U.powersetCard (U.card - i), ((∏ s ∈ S, c s : ℕ) : ℚ) := by
  rw [prod_X_add_C_eq_sum_powerset, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfilter : Finset.filter (fun S => i = U.card - S.card) U.powerset =
      U.powersetCard (U.card - i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSU, hiS⟩
      have hScard : S.card ≤ U.card := Finset.card_le_card hSU
      exact ⟨hSU, by omega⟩
    · rintro ⟨hSU, hScard⟩
      exact ⟨hSU, by omega⟩
  rw [hfilter]

private lemma card_dvd_in_Icc (j m d : ℕ) (hd : 0 < d) :
    m / d ≤ ((Finset.Icc 1 m).filter (fun r => d ∣ j + r)).card := by
  have hsub : (Finset.Ioc (j / d) ((j + m) / d)).image (fun k => k * d - j) ⊆
      (Finset.Icc 1 m).filter (fun r => d ∣ j + r) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hjk : j < k * d := Nat.lt_mul_of_div_lt hk.1 hd
    have hkm : k * d ≤ j + m := (Nat.le_div_iff_mul_le hd).mp hk.2
    refine ⟨⟨by omega, by omega⟩, ⟨k, ?_⟩⟩
    have hadd : j + (k * d - j) = k * d := Nat.add_sub_of_le (le_of_lt hjk)
    rw [hadd, Nat.mul_comm]
  have hinj : Set.InjOn (fun k => k * d - j) (Finset.Ioc (j / d) ((j + m) / d) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hEq
    dsimp at hEq
    rw [Finset.mem_coe, Finset.mem_Ioc] at hk₁ hk₂
    have hjk₁ : j < k₁ * d := Nat.lt_mul_of_div_lt hk₁.1 hd
    have hjk₂ : j < k₂ * d := Nat.lt_mul_of_div_lt hk₂.1 hd
    have hmul : k₁ * d = k₂ * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  calc m / d ≤ (j + m) / d - j / d := by
        have h1 : (j / d + m / d) * d ≤ j + m := by
          rw [Nat.add_mul]
          exact Nat.add_le_add (Nat.div_mul_le_self j d) (Nat.div_mul_le_self m d)
        have h2 : j / d + m / d ≤ (j + m) / d := (Nat.le_div_iff_mul_le hd).mpr h1
        omega
    _ = (Finset.Ioc (j / d) ((j + m) / d)).card := (Nat.card_Ioc _ _).symm
    _ = ((Finset.Ioc (j / d) ((j + m) / d)).image (fun k => k * d - j)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 m).filter (fun r => d ∣ j + r)).card := Finset.card_le_card hsub

private lemma factorization_mul_apply {a b : ℕ} (p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  simp [Nat.factorization_mul ha hb]

private lemma factorization_pow_apply (a k p : ℕ) :
    (a ^ k).factorization p = k * a.factorization p := by
  simp [Nat.factorization_pow]

private lemma factorization_prod_apply {ι : Type*} (p : ℕ)
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization p = ∑ x ∈ s, (f x).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [factorization_mul_apply p ha0 hs0, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma factorization_ge_card_Ico (p n B : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ((Finset.Ico 1 B).filter (fun e => p ^ e ∣ n)).card ≤ n.factorization p := by
  have hsub : (Finset.Ico 1 B).filter (fun e => p ^ e ∣ n) ⊆
      Finset.Icc 1 (n.factorization p) := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Ico] at he
    rw [Finset.mem_Icc]
    exact ⟨he.1.1, (hp.pow_dvd_iff_le_factorization hn).mp he.2⟩
  calc ((Finset.Ico 1 B).filter (fun e => p ^ e ∣ n)).card
      ≤ (Finset.Icc 1 (n.factorization p)).card := Finset.card_le_card hsub
    _ = n.factorization p := by rw [Nat.card_Icc]; omega

private lemma taylor_risingBinomPoly (j m : ℕ) :
    Polynomial.C (m.factorial : ℚ) * Polynomial.taylor (j : ℚ) (risingBinomPoly m) =
      ∏ r ∈ Finset.Icc 1 m, (Polynomial.X + Polynomial.C ((j + r : ℕ) : ℚ)) := by
  have h1 : Polynomial.C (m.factorial : ℚ) * risingBinomPoly m =
      ∏ r ∈ Finset.Icc 1 m, (Polynomial.X + Polynomial.C (r : ℚ)) := by
    rw [risingBinomPoly, ← Polynomial.C_mul', ← mul_assoc, ← Polynomial.C_mul]
    have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [mul_inv_cancel₀ hf, Polynomial.C_1, one_mul]
  have htay : Polynomial.taylor (j : ℚ) (Polynomial.C (m.factorial : ℚ) * risingBinomPoly m) =
      Polynomial.C (m.factorial : ℚ) * Polynomial.taylor (j : ℚ) (risingBinomPoly m) := by
    simp only [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.C_comp]
  rw [← htay, h1]
  simp only [Polynomial.taylor_apply, Polynomial.prod_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  refine Finset.prod_congr rfl fun r _ => ?_
  push_cast
  rw [Polynomial.C_add]
  ring

private noncomputable def chimIndexSet (b₀ q v₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range q ×ˢ Finset.Icc 1 b₀) ∪ ({q} ×ˢ Finset.Icc 1 v₀)

private lemma chimIndexSet_disjoint (b₀ q v₀ : ℕ) :
    Disjoint (Finset.range q ×ˢ Finset.Icc 1 b₀) ({q} ×ˢ Finset.Icc 1 v₀) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_product, Finset.mem_range] at hx1
  rw [Finset.mem_product, Finset.mem_singleton] at hx2
  omega

private lemma chimIndexSet_card (b₀ q v₀ : ℕ) :
    (chimIndexSet b₀ q v₀).card = q * b₀ + v₀ := by
  rw [chimIndexSet, Finset.card_union_of_disjoint (chimIndexSet_disjoint b₀ q v₀)]
  simp [Nat.card_Icc]

private lemma taylor_chimPoly_mul_denom (b₀ j t : ℕ) :
    let q := t / b₀
    let v₀ := t % b₀
    Polynomial.C ((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) *
        Polynomial.taylor (j : ℚ) (chimPoly b₀ t) =
      ∏ s ∈ chimIndexSet b₀ q v₀, (Polynomial.X + Polynomial.C ((j + s.2 : ℕ) : ℚ)) := by
  intro q v₀
  have hpoly : Polynomial.C ((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) *
      Polynomial.taylor (j : ℚ) (chimPoly b₀ t) =
      (Polynomial.C (b₀.factorial : ℚ) * Polynomial.taylor (j : ℚ) (risingBinomPoly b₀)) ^ q *
      (Polynomial.C (v₀.factorial : ℚ) * Polynomial.taylor (j : ℚ) (risingBinomPoly v₀)) := by
    simp only [chimPoly, Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.pow_comp]
    rw [mul_pow]
    push_cast
    simp only [Polynomial.C_mul, Polynomial.C_pow]
    ring
  rw [hpoly, taylor_risingBinomPoly, taylor_risingBinomPoly]
  rw [chimIndexSet, Finset.prod_union (chimIndexSet_disjoint b₀ q v₀)]
  congr 1
  · rw [Finset.prod_product]
    simp [Finset.prod_const, Finset.card_range]
  · rw [Finset.prod_product]
    simp

private lemma chim_subset_dvd (b₀ i j t : ℕ) (hb₀ : 1 ≤ b₀) (hi : i ≤ t)
    (S : Finset (ℕ × ℕ))
    (hS : S ∈ (chimIndexSet b₀ (t / b₀) (t % b₀)).powersetCard
      ((chimIndexSet b₀ (t / b₀) (t % b₀)).card - i)) :
    b₀.factorial ^ (t / b₀) * (t % b₀).factorial ∣
      (lcmUpto b₀) ^ i * ∏ s ∈ S, (j + s.2) := by
  set q := t / b₀
  set v₀ := t % b₀
  set U := chimIndexSet b₀ q v₀
  have hv₀_lt : v₀ < b₀ := Nat.mod_lt t (by omega)
  have hUcard : U.card = t := by
    rw [chimIndexSet_card]
    dsimp [q, v₀]
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [Finset.mem_powersetCard] at hS
  have hd_ne : b₀.factorial ^ q * v₀.factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  have hn_ne : (lcmUpto b₀) ^ i * ∏ s ∈ S, (j + s.2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lcmUpto_pos b₀))
    · refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
      have hsU : s ∈ chimIndexSet b₀ q v₀ := hS.1 hs
      rw [chimIndexSet, Finset.mem_union, Finset.mem_product, Finset.mem_product] at hsU
      rcases hsU with ⟨_, hs2⟩ | ⟨_, hs2⟩
      · rw [Finset.mem_Icc] at hs2; omega
      · rw [Finset.mem_Icc] at hs2; omega
  rw [← Nat.factorization_prime_le_iff_dvd hd_ne hn_ne]
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  set B := Nat.log p b₀ + 1
  have hlog_b₀ : Nat.log p b₀ < B := Nat.lt_succ_self _
  have hlog_v₀ : Nat.log p v₀ < B :=
    Nat.lt_succ_of_le (Nat.log_mono_right (le_of_lt hv₀_lt))
  have hLHS : (b₀.factorial ^ q * v₀.factorial).factorization p =
      ∑ e ∈ Finset.Ico 1 B, (q * (b₀ / p ^ e) + v₀ / p ^ e) := by
    rw [factorization_mul_apply p (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      factorization_pow_apply,
      Nat.factorization_def b₀.factorial hp, Nat.factorization_def v₀.factorial hp,
      padicValNat_factorial hlog_b₀, padicValNat_factorial hlog_v₀,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hLHS]
  have hR0_ne : (lcmUpto b₀) ^ i ≠ 0 :=
    pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lcmUpto_pos b₀))
  have hprod_ne : ∏ s ∈ S, (j + s.2) ≠ 0 :=
    fun h => hn_ne (by rw [h, mul_zero])
  rw [factorization_mul_apply p hR0_ne hprod_ne,
    factorization_pow_apply,
    factorization_prod_apply p S (fun s => j + s.2) (fun s hs => by
      have hsU : s ∈ chimIndexSet b₀ q v₀ := hS.1 hs
      rw [chimIndexSet, Finset.mem_union, Finset.mem_product, Finset.mem_product] at hsU
      rcases hsU with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> { rw [Finset.mem_Icc] at hs2; omega })]
  have hR0_val : B - 1 ≤ (lcmUpto b₀).factorization p := by
    rcases Nat.eq_zero_or_pos (Nat.log p b₀) with hlog0 | hlog_pos
    · dsimp [B]; omega
    · have hpow1 : 1 ≤ p ^ Nat.log p b₀ := Nat.one_le_pow _ _ hp.pos
      have hpow_le : p ^ Nat.log p b₀ ≤ b₀ :=
        Nat.pow_log_le_self p (by omega)
      have hdvd : p ^ Nat.log p b₀ ∣ lcmUpto b₀ := dvd_lcmUpto hpow1 hpow_le
      have hle := (hp.pow_dvd_iff_le_factorization
        (Nat.pos_iff_ne_zero.mp (lcmUpto_pos b₀))).mp hdvd
      dsimp [B]; omega
  have hS_sum : ∑ e ∈ Finset.Ico 1 B, ((S.filter (fun s => p ^ e ∣ j + s.2)).card) ≤
      ∑ s ∈ S, (j + s.2).factorization p := by
    calc ∑ e ∈ Finset.Ico 1 B, (S.filter (fun s => p ^ e ∣ j + s.2)).card
        = ∑ e ∈ Finset.Ico 1 B, ∑ s ∈ S, (if p ^ e ∣ j + s.2 then 1 else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
      _ = ∑ s ∈ S, ∑ e ∈ Finset.Ico 1 B, (if p ^ e ∣ j + s.2 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ s ∈ S, ((Finset.Ico 1 B).filter (fun e => p ^ e ∣ j + s.2)).card := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ s ∈ S, (j + s.2).factorization p := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs_ne : j + s.2 ≠ 0 := by
            have hsU : s ∈ chimIndexSet b₀ q v₀ := hS.1 hs
            rw [chimIndexSet, Finset.mem_union, Finset.mem_product, Finset.mem_product] at hsU
            rcases hsU with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> { rw [Finset.mem_Icc] at hs2; omega }
          exact factorization_ge_card_Ico p (j + s.2) B hp hs_ne
  have hiB : ∑ _e ∈ Finset.Ico 1 B, i = i * (B - 1) := by
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
  calc ∑ e ∈ Finset.Ico 1 B, (q * (b₀ / p ^ e) + v₀ / p ^ e)
      ≤ ∑ e ∈ Finset.Ico 1 B, (i + (S.filter (fun s => p ^ e ∣ j + s.2)).card) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hd_pos : 0 < p ^ e := Nat.pow_pos hp.pos
        have hU_count : q * (b₀ / p ^ e) + v₀ / p ^ e ≤
            (U.filter (fun s => p ^ e ∣ j + s.2)).card := by
          dsimp [U, chimIndexSet]
          rw [Finset.filter_union,
            Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter (chimIndexSet_disjoint b₀ q v₀))]
          apply Nat.add_le_add
          · have hprod_filt : ((Finset.range q ×ˢ Finset.Icc 1 b₀).filter
                (fun s => p ^ e ∣ j + s.2)).card =
                q * ((Finset.Icc 1 b₀).filter (fun r => p ^ e ∣ j + r)).card := by
              have hEq : (Finset.range q ×ˢ Finset.Icc 1 b₀).filter (fun s => p ^ e ∣ j + s.2) =
                  Finset.range q ×ˢ ((Finset.Icc 1 b₀).filter (fun r => p ^ e ∣ j + r)) := by
                ext ⟨a, r⟩
                simp [Finset.mem_filter, Finset.mem_product, and_assoc]
              rw [hEq, Finset.card_product, Finset.card_range]
            rw [hprod_filt]
            exact Nat.mul_le_mul_left q (card_dvd_in_Icc j b₀ (p ^ e) hd_pos)
          · have hprod_filt : (({q} ×ˢ Finset.Icc 1 v₀).filter
                (fun s => p ^ e ∣ j + s.2)).card =
                ((Finset.Icc 1 v₀).filter (fun r => p ^ e ∣ j + r)).card := by
              have hEq : ({q} ×ˢ Finset.Icc 1 v₀).filter (fun s => p ^ e ∣ j + s.2) =
                  ({q} : Finset ℕ) ×ˢ ((Finset.Icc 1 v₀).filter (fun r => p ^ e ∣ j + r)) := by
                ext ⟨a, r⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
                  Finset.mem_Icc]
                tauto
              rw [hEq, Finset.card_product, Finset.card_singleton, one_mul]
            rw [hprod_filt]
            exact card_dvd_in_Icc j v₀ (p ^ e) hd_pos
        have hdiff : (U.filter (fun s => p ^ e ∣ j + s.2)).card ≤
            (U \ S).card + (S.filter (fun s => p ^ e ∣ j + s.2)).card := by
          have hsub : U.filter (fun s => p ^ e ∣ j + s.2) ⊆
              (U \ S) ∪ S.filter (fun s => p ^ e ∣ j + s.2) := by
            intro s hs
            rw [Finset.mem_filter] at hs
            rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
            by_cases hsS : s ∈ S
            · exact Or.inr ⟨hsS, hs.2⟩
            · exact Or.inl ⟨hs.1, hsS⟩
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hUS_card : (U \ S).card = i := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.1, hS.2, hUcard]
          omega
        omega
    _ = (∑ _e ∈ Finset.Ico 1 B, i) +
          ∑ e ∈ Finset.Ico 1 B, (S.filter (fun s => p ^ e ∣ j + s.2)).card :=
        Finset.sum_add_distrib
    _ ≤ i * (lcmUpto b₀).factorization p + ∑ s ∈ S, (j + s.2).factorization p := by
        rw [hiB]
        exact Nat.add_le_add (Nat.mul_le_mul_left i hR0_val) hS_sum

/-- **Lemma 4.1(i):** `R₀^i * [x^i] F_t(j + x) ∈ ℤ_≥0` for all `i, j, t` (`b₀ ≥ 1`). -/
theorem lem_col_transform_int {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (i j t : ℕ) :
    ∃ n : ℕ, ((lcmUpto b₀ : ℚ) ^ i * (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i) = (n : ℚ) := by
  by_cases hi : i ≤ t
  · set q := t / b₀
    set v₀ := t % b₀
    set U := chimIndexSet b₀ q v₀
    have hUcard : U.card = t := by
      rw [chimIndexSet_card]
      dsimp [q, v₀]
      rw [Nat.mul_comm, Nat.div_add_mod]
    have htay := taylor_chimPoly_mul_denom b₀ j t
    have hcoeff := congr_arg (fun P => P.coeff i) htay
    simp only [Polynomial.coeff_C_mul] at hcoeff
    rw [coeff_prod_X_add_C U (fun s => j + s.2) i (by omega)] at hcoeff
    have hdvd_all : ∀ S, ∃ m : ℕ, S ∈ U.powersetCard (U.card - i) →
        (lcmUpto b₀) ^ i * (∏ s ∈ S, (j + s.2)) =
          (b₀.factorial ^ q * v₀.factorial) * m := by
      intro S
      by_cases hS : S ∈ U.powersetCard (U.card - i)
      · rcases chim_subset_dvd b₀ i j t hb₀ hi S hS with ⟨m, hm⟩
        exact ⟨m, fun _ => hm⟩
      · exact ⟨0, fun h => False.elim (hS h)⟩
    choose f hf using hdvd_all
    refine ⟨∑ S ∈ U.powersetCard (U.card - i), f S, ?_⟩
    have hd_ne : ((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
    apply mul_left_cancel₀ hd_ne
    calc ((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) *
          ((lcmUpto b₀ : ℚ) ^ i * (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i)
        = (lcmUpto b₀ : ℚ) ^ i *
            (((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) *
              (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i) := by ring
      _ = (lcmUpto b₀ : ℚ) ^ i *
            ∑ S ∈ U.powersetCard (U.card - i), ((∏ s ∈ S, (j + s.2) : ℕ) : ℚ) := by
          rw [hcoeff]
      _ = ∑ S ∈ U.powersetCard (U.card - i),
            ((lcmUpto b₀ : ℚ) ^ i * ((∏ s ∈ S, (j + s.2) : ℕ) : ℚ)) := by
          rw [Finset.mul_sum]
      _ = ∑ S ∈ U.powersetCard (U.card - i),
            (((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) * (f S : ℚ)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hEq := congr_arg (Nat.cast (R := ℚ)) (hf S hS)
          push_cast at hEq ⊢
          exact hEq
      _ = ((b₀.factorial ^ q * v₀.factorial : ℕ) : ℚ) *
            ((∑ S ∈ U.powersetCard (U.card - i), f S : ℕ) : ℚ) := by
          rw [← Finset.mul_sum]
          push_cast
          rfl
  · refine ⟨0, ?_⟩
    rw [← sum_chimCoeff_choose_mul_pow]
    have hzero : ∑ t' ∈ Finset.range (t + 1),
        (chimPoly b₀ t).coeff t' * (Nat.choose t' i : ℚ) * (j : ℚ) ^ (t' - i) = 0 := by
      refine Finset.sum_eq_zero fun t' ht' => ?_
      have ht'_lt : t' < i := by
        have := Finset.mem_range.mp ht'
        omega
      rw [Nat.choose_eq_zero_of_lt ht'_lt]
      simp
    rw [hzero]
    simp

/-! ### Helper lemmas for Lemma 4.1(ii) (`lem_col_transform_log_lcm`) -/

private lemma log_two_lt : Real.log 2 < (3 : ℝ) / 4 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h1 : (2 : ℝ) < (1 + (3 : ℝ) / 4 / 5) ^ 5 := by norm_num
  have hbase : 1 + (3 : ℝ) / 4 / 5 ≤ Real.exp ((3 : ℝ) / 4 / 5) := by
    linarith [Real.add_one_le_exp ((3 : ℝ) / 4 / 5)]
  have h2 : (1 + (3 : ℝ) / 4 / 5) ^ 5 ≤ (Real.exp ((3 : ℝ) / 4 / 5)) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hbase 5
  have h3 : (Real.exp ((3 : ℝ) / 4 / 5)) ^ 5 = Real.exp ((3 : ℝ) / 4) := by
    rw [← Real.exp_nat_mul 5 ((3 : ℝ) / 4 / 5)]
    congr 1
    norm_num
  linarith

private lemma log_four_lt : Real.log 4 < (3 : ℝ) / 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  linarith [log_two_lt]

/-- **Lemma 4.1(ii):** Chebyshev bound `log R₀ ≤ 3 * b₀` for every `b₀ ≥ 1`. -/
theorem lem_col_transform_log_lcm {b₀ : ℕ} (hb₀ : 1 ≤ b₀) :
    Real.log (lcmUpto b₀ : ℝ) ≤ 3 * (b₀ : ℝ) := by
  have hlcm_eq : lcmUpto b₀ = Nat.lcmUpto b₀ := rfl
  rw [hlcm_eq, ← Chebyshev.psi_eq_log_lcmUpto]
  by_cases hb16 : 16 ≤ b₀
  · have hx1 : (1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
    have hx16 : (16 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb16
    have hpsi := Chebyshev.psi_le hx1
    have hlog4 : Real.log 4 * (b₀ : ℝ) ≤ (3 / 2 : ℝ) * (b₀ : ℝ) := by
      gcongr
      exact le_of_lt log_four_lt
    have hx_pos : (0 : ℝ) < (b₀ : ℝ) := by positivity
    have hsqrt_mul : (b₀ : ℝ).sqrt * (b₀ : ℝ).sqrt = (b₀ : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hx_pos)
    have hterm2 : 2 * (b₀ : ℝ).sqrt * Real.log (b₀ : ℝ) ≤ (3 / 2 : ℝ) * (b₀ : ℝ) := by
      set u := ((b₀ : ℝ).sqrt).sqrt
      have hu_ge2 : 2 ≤ u := by
        have hsqrt4 : (4 : ℝ) ≤ (b₀ : ℝ).sqrt := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hu_sq : u ^ 2 = (b₀ : ℝ).sqrt := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsq4 : u ^ 4 = (b₀ : ℝ) := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = ((b₀ : ℝ).sqrt) ^ 2 := by rw [hu_sq]
          _ = (b₀ : ℝ) := Real.sq_sqrt (le_of_lt hx_pos)
      have hlog_eq : Real.log (b₀ : ℝ) = 4 * Real.log u := by
        conv_lhs => rw [← hsq4]
        rw [Real.log_pow]
        norm_num
      have hlog_u : Real.log u ≤ (3 / 16 : ℝ) * u ^ 2 := by
        have hdiv : u = 2 * (u / 2) := by ring
        have hlog_split : Real.log u = Real.log 2 + Real.log (u / 2) := by
          conv_lhs => rw [hdiv]
          exact Real.log_mul (by norm_num) (by linarith)
        have hlog_half : Real.log (u / 2) ≤ u / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        have hquad : (3 / 4 : ℝ) + (u / 2 - 1) ≤ (3 / 16 : ℝ) * u ^ 2 := by
          have hfactor : (3 / 16 : ℝ) * u ^ 2 - ((3 / 4 : ℝ) + (u / 2 - 1)) =
              (3 * u - 2) * (u - 2) / 16 := by ring
          linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * u - 2)
            (by linarith : (0 : ℝ) ≤ u - 2)]
        linarith [log_two_lt]
      have hlog_b : Real.log (b₀ : ℝ) ≤ (3 / 4 : ℝ) * (b₀ : ℝ).sqrt := by
        linarith [hu_sq]
      calc 2 * (b₀ : ℝ).sqrt * Real.log (b₀ : ℝ)
          ≤ 2 * (b₀ : ℝ).sqrt * ((3 / 4 : ℝ) * (b₀ : ℝ).sqrt) := by
            gcongr
        _ = (3 / 2 : ℝ) * ((b₀ : ℝ).sqrt * (b₀ : ℝ).sqrt) := by ring
        _ = (3 / 2 : ℝ) * (b₀ : ℝ) := by rw [hsqrt_mul]
    linarith
  · rw [Chebyshev.psi_eq_log_lcmUpto]
    have hlt16 : b₀ < 16 := Nat.lt_of_not_ge hb16
    have hlcm_le : Nat.lcmUpto b₀ ≤ 8 ^ b₀ := by
      interval_cases b₀ <;> decide
    have h8_le : (8 : ℝ) ^ b₀ ≤ Real.exp (3 * (b₀ : ℝ)) := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have h8 : (8 : ℝ) ^ b₀ = ((2 : ℝ) ^ 3) ^ b₀ := by norm_num
      rw [h8, ← pow_mul]
      calc (2 : ℝ) ^ (3 * b₀) ≤ (Real.exp 1) ^ (3 * b₀) :=
            pow_le_pow_left₀ (by norm_num) hexp1 _
        _ = Real.exp (((3 * b₀ : ℕ) : ℝ) * 1) := (Real.exp_nat_mul (3 * b₀) (1 : ℝ)).symm
        _ = Real.exp (3 * (b₀ : ℝ)) := by push_cast; ring
    have hpos : (0 : ℝ) < (Nat.lcmUpto b₀ : ℝ) :=
      Nat.cast_pos.mpr (Nat.lcmUpto_pos b₀)
    rw [← Real.exp_le_exp, Real.exp_log hpos]
    exact le_trans (by exact_mod_cast hlcm_le) h8_le

/-! ### Helper lemmas for Lemma 4.1(iii) (`lem_col_transform_size`) -/

private lemma taylor_coeff_nonneg {P : Polynomial ℚ} (hP : ∀ k, 0 ≤ P.coeff k)
    {r : ℚ} (hr : 0 ≤ r) (i : ℕ) :
    0 ≤ (Polynomial.taylor r P).coeff i := by
  rw [taylor_coeff_eq_sum P r P.natDegree i (le_refl _)]
  refine Finset.sum_nonneg fun t' _ => ?_
  exact mul_nonneg (mul_nonneg (hP t') (Nat.cast_nonneg _)) (pow_nonneg hr _)

private lemma coeff_le_eval_one {P : Polynomial ℚ} (hP : ∀ k, 0 ≤ P.coeff k) (i : ℕ) :
    P.coeff i ≤ P.eval 1 := by
  by_cases hi : i ≤ P.natDegree
  · rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    have hmem : i ∈ Finset.range (P.natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact Finset.single_le_sum (fun k _ => hP k) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]
    rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact Finset.sum_nonneg fun k _ => hP k

private lemma choose_succ_mul (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ n ih =>
    rcases k with _ | k
    · simp [Nat.choose_one_right, Nat.choose_zero_right]
    · rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      have ih1 := ih k
      have ih2 := ih (k + 1)
      have hch : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      calc (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) * (k + 1 + 1)
          = Nat.choose (n + 1) (k + 1) * (k + 1) + Nat.choose (n + 1) (k + 1) +
              Nat.choose (n + 1) (k + 1 + 1) * (k + 1 + 1) := by ring
        _ = (n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1) +
              (n + 1) * Nat.choose n (k + 1) := by rw [ih1, ih2]
        _ = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) +
              Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by rw [← hch]
        _ = (n + 1 + 1) * Nat.choose (n + 1) (k + 1) := by ring

private lemma eval_risingBinomPoly_nat' (x m : ℕ) :
    (risingBinomPoly m).eval (x : ℚ) = (Nat.choose (x + m) m : ℚ) := by
  rw [risingBinomPoly, ← Polynomial.C_mul', Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]
  have heval : (∏ r ∈ Finset.Icc 1 m,
      (Polynomial.X + Polynomial.C (r : ℚ)).eval (x : ℚ)) =
      ((∏ r ∈ Finset.Icc 1 m, (x + r) : ℕ) : ℚ) := by
    push_cast
    refine Finset.prod_congr rfl fun r _ => ?_
    simp
  rw [heval]
  clear heval
  have hprod_choose : ∏ r ∈ Finset.Icc 1 m, (x + r) = Nat.choose (x + m) m * m.factorial := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
      have hch : Nat.choose (x + (m + 1)) (m + 1) * (m + 1) =
          (x + m + 1) * Nat.choose (x + m) m := by
        have h2 : x + (m + 1) = (x + m) + 1 := by omega
        rw [h2, choose_succ_mul (x + m) m]
      calc (x + (m + 1)) * ((x + m).choose m * m.factorial)
          = ((x + m + 1) * (x + m).choose m) * m.factorial := by ring
        _ = ((x + (m + 1)).choose (m + 1) * (m + 1)) * m.factorial := by rw [← hch]
        _ = (x + (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) := by ring
  rw [hprod_choose]
  push_cast
  have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hf]

private lemma choose_add_mono (a : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Nat.choose (a + m₁) m₁ ≤ Nat.choose (a + m₂) m₂ := by
  induction hm with
  | refl => exact le_refl _
  | @step m _ ih =>
    apply le_trans ih
    have h : a + (m + 1) = (a + m) + 1 := by omega
    rw [h, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

private lemma pow_div_factorial_le_exp (r : ℕ) :
    (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have h : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
      clear hr
      induction r with
      | zero => simp
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one]
          rw [div_le_one (Real.exp_pos 1)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
          have hbase_le : 1 + 1 / (r : ℝ) ≤ Real.exp (1 / (r : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (r : ℝ))]
          have h1 : (1 + 1 / (r : ℝ)) ^ r ≤ Real.exp 1 := by
            calc (1 + 1 / (r : ℝ)) ^ r
                ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
                  pow_le_pow_left₀ (by positivity) hbase_le r
              _ = Real.exp ((r : ℝ) * (1 / (r : ℝ))) :=
                  (Real.exp_nat_mul r (1 / (r : ℝ))).symm
              _ = Real.exp 1 := by rw [mul_one_div_cancel (ne_of_gt hr_pos)]
          have hbase : ((r + 1 : ℕ) : ℝ) / Real.exp 1 =
              ((r : ℝ) / Real.exp 1) * (1 + 1 / (r : ℝ)) := by
            push_cast
            field_simp [ne_of_gt hr_pos, ne_of_gt (Real.exp_pos 1)]
          have hstep : (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) =
              (((r + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (r : ℝ)) ^ r *
                ((r : ℝ) / Real.exp 1) ^ r := by
            calc (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)
                = (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ r * (((r + 1 : ℕ) : ℝ) / Real.exp 1) :=
                  pow_succ _ _
              _ = (((r : ℝ) / Real.exp 1) * (1 + 1 / (r : ℝ))) ^ r *
                    (((r + 1 : ℕ) : ℝ) / Real.exp 1) := by
                  congr 1
                  rw [hbase]
              _ = (((r + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (r : ℝ)) ^ r *
                    ((r : ℝ) / Real.exp 1) ^ r := by
                  rw [mul_pow]; ring
          rw [hstep, Nat.factorial_succ, Nat.cast_mul]
          have hmul1 : (1 + 1 / (r : ℝ)) ^ r * ((r : ℝ) / Real.exp 1) ^ r ≤
              Real.exp 1 * (r.factorial : ℝ) :=
            mul_le_mul h1 ih (pow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos 1))
          calc (((r + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (r : ℝ)) ^ r *
                ((r : ℝ) / Real.exp 1) ^ r
              = (((r + 1 : ℕ) : ℝ) / Real.exp 1) *
                  ((1 + 1 / (r : ℝ)) ^ r * ((r : ℝ) / Real.exp 1) ^ r) := by ring
            _ ≤ (((r + 1 : ℕ) : ℝ) / Real.exp 1) * (Real.exp 1 * (r.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hmul1 (by positivity)
            _ = (((r + 1 : ℕ) : ℝ) / Real.exp 1 * Real.exp 1) * (r.factorial : ℝ) := by ring
            _ = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
                rw [div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos 1))]
    rw [div_pow] at h
    have hf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have he_pos : (0 : ℝ) < (Real.exp 1) ^ r := pow_pos (Real.exp_pos 1) r
    rw [div_le_iff₀ he_pos] at h
    rw [div_le_iff₀ hf_pos]
    have hexp_r : (Real.exp 1) ^ r = Real.exp (r : ℝ) := by
      rw [← Real.exp_nat_mul r (1 : ℝ), mul_one]
    rw [← hexp_r, mul_comm]
    exact h

private lemma choose_mul_factorial_le_pow (N r : ℕ) :
    Nat.choose N r * r.factorial ≤ N ^ r := by
  induction r generalizing N with
  | zero => simp
  | succ r ih =>
    rcases N with _ | N
    · simp
    · calc (N + 1).choose (r + 1) * (r + 1).factorial
          = ((N + 1).choose (r + 1) * (r + 1)) * r.factorial := by
            rw [Nat.factorial_succ]; ring
        _ = ((N + 1) * N.choose r) * r.factorial := by rw [choose_succ_mul N r]
        _ = (N + 1) * (N.choose r * r.factorial) := by ring
        _ ≤ (N + 1) * N ^ r := Nat.mul_le_mul_left (N + 1) (ih N)
        _ ≤ (N + 1) * (N + 1) ^ r :=
            Nat.mul_le_mul_left (N + 1) (Nat.pow_le_pow_left (Nat.le_succ N) r)
        _ = (N + 1) ^ (r + 1) := by rw [pow_succ']

private lemma choose_le_exp_mul_div_pow (N r : ℕ) (hr : 1 ≤ r) :
    (Nat.choose N r : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (r : ℝ)) ^ r := by
  have hdesc : Nat.choose N r * r.factorial ≤ N ^ r :=
    choose_mul_factorial_le_pow N r
  have hdesc_real : (Nat.choose N r : ℝ) * (r.factorial : ℝ) ≤ (N : ℝ) ^ r := by
    exact_mod_cast hdesc
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h1 : (Nat.choose N r : ℝ) ≤ (N : ℝ) ^ r / (r.factorial : ℝ) :=
    (le_div_iff₀ hf_pos).mpr hdesc_real
  have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
    have hexp_r : (Real.exp 1) ^ r = Real.exp (r : ℝ) := by
      rw [← Real.exp_nat_mul r (1 : ℝ), mul_one]
    rw [hexp_r]
    exact pow_div_factorial_le_exp r
  calc (Nat.choose N r : ℝ)
      ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := h1
    _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((N : ℝ) / (r : ℝ)) ^ r := by
        rw [div_pow]
        field_simp [ne_of_gt (pow_pos hr_pos r), ne_of_gt hf_pos]
    _ ≤ (Real.exp 1) ^ r * ((N : ℝ) / (r : ℝ)) ^ r := by
        gcongr
    _ = (Real.exp 1 * (N : ℝ) / (r : ℝ)) ^ r := by
        rw [← mul_pow, mul_div_assoc]

private lemma log_three_le : Real.log 3 ≤ (6 : ℝ) / 5 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hbase8 : 1 + (6 : ℝ) / 5 / 8 ≤ Real.exp ((6 : ℝ) / 5 / 8) := by
    linarith [Real.add_one_le_exp ((6 : ℝ) / 5 / 8)]
  have h1_8 : (1 + (6 : ℝ) / 5 / 8) ^ 8 ≤ (Real.exp ((6 : ℝ) / 5 / 8)) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) hbase8 8
  have h2_8 : (Real.exp ((6 : ℝ) / 5 / 8)) ^ 8 = Real.exp ((6 : ℝ) / 5) := by
    rw [← Real.exp_nat_mul 8 ((6 : ℝ) / 5 / 8)]
    congr 1
    norm_num
  have h3_8 : (3 : ℝ) ≤ (1 + (6 : ℝ) / 5 / 8) ^ 8 := by norm_num
  linarith

/-- **Lemma 4.1(iii):** Upper bound on transformed column factors:
for `1 ≤ K`, `1 ≤ J`, `0 < δ ≤ 1`, `2 ≤ δ * J`, `b₀ = ⌊δ * J⌋`, `i ≤ K`, `j < J`, `t ≤ δ * K * J`:
`R₀^i * [x^i] F_t(j + x) ≤ R₀^K * F_t(j + 1) ≤ exp(8 * δ * log(e / δ) * K * J)`. -/
theorem lem_col_transform_size {K J i j t : ℕ} {δ : ℝ}
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδJ : 2 ≤ δ * (J : ℝ))
    (hi : i ≤ K) (hj : j < J) (ht : (t : ℝ) ≤ δ * (K : ℝ) * (J : ℝ)) :
    let b₀ : ℕ := Nat.floor (δ * (J : ℝ))
    ((lcmUpto b₀ : ℝ) ^ i * ((Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℝ)) ≤
      Real.exp (8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
  intro b₀
  have hb₀2 : 2 ≤ b₀ := Nat.le_floor hδJ
  have hb₀1 : 1 ≤ b₀ := by omega
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb₀_le : (b₀ : ℝ) ≤ δ * (J : ℝ) := Nat.floor_le (by positivity)
  have hb₀_gt : δ * (J : ℝ) - 1 < (b₀ : ℝ) := Nat.sub_one_lt_floor (δ * (J : ℝ))
  have hb₀_ge_half : δ * (J : ℝ) / 2 ≤ (b₀ : ℝ) := by linarith
  -- Step 1: Bound (lcmUpto b₀ : ℝ) ^ i ≤ Real.exp (3 * δ * K * J)
  have hlcm_ge1 : (1 : ℝ) ≤ (lcmUpto b₀ : ℝ) :=
    Nat.one_le_cast.mpr (lcmUpto_pos b₀)
  have hlcm_pow_le : (lcmUpto b₀ : ℝ) ^ i ≤ Real.exp (3 * δ * (K : ℝ) * (J : ℝ)) := by
    calc (lcmUpto b₀ : ℝ) ^ i
        ≤ (lcmUpto b₀ : ℝ) ^ K := pow_le_pow_right₀ hlcm_ge1 hi
      _ = (Real.exp (Real.log (lcmUpto b₀ : ℝ))) ^ K := by
          rw [Real.exp_log (by linarith)]
      _ = Real.exp ((K : ℝ) * Real.log (lcmUpto b₀ : ℝ)) :=
          (Real.exp_nat_mul K (Real.log (lcmUpto b₀ : ℝ))).symm
      _ ≤ Real.exp ((K : ℝ) * (3 * (b₀ : ℝ))) := by
          gcongr
          exact lem_col_transform_log_lcm hb₀1
      _ ≤ Real.exp (3 * δ * (K : ℝ) * (J : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          nlinarith
  -- Step 2: Bound [x^i] F_t(j + x) ≤ F_t(j + 1)
  have htay_nonneg : ∀ k, 0 ≤ (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff k :=
    taylor_coeff_nonneg (chimPoly_coeff_nonneg hb₀1 t) (Nat.cast_nonneg j)
  have hcoeff_le_eval_q : (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i ≤
      Polynomial.eval ((j + 1 : ℕ) : ℚ) (chimPoly b₀ t) := by
    have h1 := coeff_le_eval_one htay_nonneg i
    rw [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at h1
    have hj1 : (1 : ℚ) + (j : ℚ) = ((j + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hj1] at h1
    exact h1
  set q := t / b₀
  set v₀ := t % b₀
  have hv₀_le : v₀ ≤ b₀ := le_of_lt (Nat.mod_lt t (by omega))
  have heval_chim : Polynomial.eval ((j + 1 : ℕ) : ℚ) (chimPoly b₀ t) =
      (Nat.choose (j + 1 + b₀) b₀ : ℚ) ^ q * (Nat.choose (j + 1 + v₀) v₀ : ℚ) := by
    rw [chimPoly, Polynomial.eval_mul, Polynomial.eval_pow,
      eval_risingBinomPoly_nat', eval_risingBinomPoly_nat']
  have hchoose_v₀ : Nat.choose (j + 1 + v₀) v₀ ≤ Nat.choose (j + 1 + b₀) b₀ :=
    choose_add_mono (j + 1) hv₀_le
  have heval_le_pow : ((Polynomial.eval ((j + 1 : ℕ) : ℚ) (chimPoly b₀ t) : ℚ) : ℝ) ≤
      (Nat.choose (j + 1 + b₀) b₀ : ℝ) ^ (q + 1) := by
    rw [heval_chim]
    push_cast
    rw [pow_succ]
    gcongr
  -- Step 3: Bound Nat.choose (j + 1 + b₀) b₀ ≤ (3 * e / δ) ^ b₀
  have hj1_le_J : (j + 1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
  have hJ_le : (J : ℝ) ≤ 2 * (b₀ : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hratio : ((j + 1 + b₀ : ℕ) : ℝ) / (b₀ : ℝ) ≤ 3 / δ := by
    push_cast
    have h1 : (j + 1 : ℝ) + (b₀ : ℝ) ≤ 2 * (b₀ : ℝ) / δ + (b₀ : ℝ) := by linarith
    have h2 : (2 * (b₀ : ℝ) / δ + (b₀ : ℝ)) / (b₀ : ℝ) = 2 / δ + 1 := by
      field_simp [ne_of_gt hb₀_pos, ne_of_gt hδ0]
    have h3 : 2 / δ + 1 ≤ 3 / δ := by
      rw [div_add_one (ne_of_gt hδ0)]
      gcongr
      linarith
    calc ((j : ℝ) + 1 + (b₀ : ℝ)) / (b₀ : ℝ)
        ≤ (2 * (b₀ : ℝ) / δ + (b₀ : ℝ)) / (b₀ : ℝ) := by gcongr
      _ = 2 / δ + 1 := h2
      _ ≤ 3 / δ := h3
  have hchoose_bound : (Nat.choose (j + 1 + b₀) b₀ : ℝ) ≤ (3 * Real.exp 1 / δ) ^ b₀ := by
    calc (Nat.choose (j + 1 + b₀) b₀ : ℝ)
        ≤ (Real.exp 1 * ((j + 1 + b₀ : ℕ) : ℝ) / (b₀ : ℝ)) ^ b₀ :=
          choose_le_exp_mul_div_pow (j + 1 + b₀) b₀ hb₀1
      _ = (Real.exp 1 * (((j + 1 + b₀ : ℕ) : ℝ) / (b₀ : ℝ))) ^ b₀ := by
          rw [mul_div_assoc]
      _ ≤ (Real.exp 1 * (3 / δ)) ^ b₀ := by
          gcongr
      _ = (3 * Real.exp 1 / δ) ^ b₀ := by
          congr 1
          ring
  -- Step 4: Bound (3 * e / δ) ^ (b₀ * (q + 1)) ≤ exp (5 * δ * log(e / δ) * K * J)
  have hlog_ed_ge1 : 1 ≤ Real.log (Real.exp 1 / δ) := by
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hδ0), Real.log_exp]
    have hlog_δ_nonpos : Real.log δ ≤ 0 := Real.log_nonpos (le_of_lt hδ0) hδ1
    linarith
  have h3ed_pos : 0 < 3 * Real.exp 1 / δ := by positivity
  have hlog_3ed : Real.log (3 * Real.exp 1 / δ) ≤
      (11 / 5 : ℝ) * Real.log (Real.exp 1 / δ) := by
    have hsplit : 3 * Real.exp 1 / δ = 3 * (Real.exp 1 / δ) := by ring
    rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
    linarith [log_three_le, hlog_ed_ge1]
  have hqb_le : ((b₀ * (q + 1) : ℕ) : ℝ) ≤ 2 * δ * (K : ℝ) * (J : ℝ) := by
    have hqb_nat : b₀ * q ≤ t := Nat.mul_div_le t b₀
    have hqb_add : b₀ * (q + 1) ≤ t + b₀ := by linarith
    have hqb_real : ((b₀ * (q + 1) : ℕ) : ℝ) ≤ (t : ℝ) + (b₀ : ℝ) := by
      exact_mod_cast hqb_add
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    have hδJ_nonneg : 0 ≤ δ * (J : ℝ) := by positivity
    nlinarith
  have hcoeff_real_le : ((Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℝ) ≤
      Real.exp (5 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
    calc ((Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℝ)
        ≤ ((Polynomial.eval ((j + 1 : ℕ) : ℚ) (chimPoly b₀ t) : ℚ) : ℝ) := by
          exact_mod_cast hcoeff_le_eval_q
      _ ≤ (Nat.choose (j + 1 + b₀) b₀ : ℝ) ^ (q + 1) := heval_le_pow
      _ ≤ ((3 * Real.exp 1 / δ) ^ b₀) ^ (q + 1) := by
          gcongr
      _ = (3 * Real.exp 1 / δ) ^ (b₀ * (q + 1)) := (pow_mul _ _ _).symm
      _ = (Real.exp (Real.log (3 * Real.exp 1 / δ))) ^ (b₀ * (q + 1)) := by
          rw [Real.exp_log h3ed_pos]
      _ = Real.exp (((b₀ * (q + 1) : ℕ) : ℝ) * Real.log (3 * Real.exp 1 / δ)) :=
          (Real.exp_nat_mul (b₀ * (q + 1)) (Real.log (3 * Real.exp 1 / δ))).symm
      _ ≤ Real.exp ((2 * δ * (K : ℝ) * (J : ℝ)) *
            ((11 / 5 : ℝ) * Real.log (Real.exp 1 / δ))) := by
          apply Real.exp_le_exp.mpr
          have hlog3ed_nonneg : 0 ≤ Real.log (3 * Real.exp 1 / δ) := by
            rw [show 3 * Real.exp 1 / δ = 3 * (Real.exp 1 / δ) by ring,
              Real.log_mul (by norm_num) (by positivity)]
            have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
            linarith
          exact mul_le_mul hqb_le hlog_3ed hlog3ed_nonneg (by positivity)
      _ ≤ Real.exp (5 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hKJ_nonneg : 0 ≤ δ * (K : ℝ) * (J : ℝ) := by positivity
          nlinarith
  -- Step 5: Combine Step 1 and Step 4
  have hcoeff_nonneg : (0 : ℝ) ≤ ((Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℝ) := by
    exact_mod_cast htay_nonneg i
  calc (lcmUpto b₀ : ℝ) ^ i * ((Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℝ)
      ≤ Real.exp (3 * δ * (K : ℝ) * (J : ℝ)) *
          Real.exp (5 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
        exact mul_le_mul hlcm_pow_le hcoeff_real_le hcoeff_nonneg (Real.exp_nonneg _)
    _ = Real.exp (3 * δ * (K : ℝ) * (J : ℝ) +
          5 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hKJ_nonneg : 0 ≤ δ * (K : ℝ) * (J : ℝ) := by positivity
        nlinarith

end BugeaudPadicLogs
