-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# Hadamard Determinant Inequality and Ultrametric Determinant Bound

Proves Hadamard's determinant inequality for complex matrices in column `ℓ²` and logarithmic forms,
together with the ultrametric determinant upper bound at every finite place of a number field.
-/

@[expose] public section

open scoped BigOperators NumberField

namespace BugeaudPadicLogs

/-- **Hadamard's determinant inequality** in column `ℓ²` form for complex matrices:
`‖det A‖ ≤ ∏ j, √(∑ i, ‖A i j‖²)`. -/
theorem norm_det_le_prod_col_l2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := by
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  let b₀ : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℂ
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim v
  have hA : b₀.toBasis.toMatrix v = A := by
    ext _ _
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  have hdet : A.det = b₀.toBasis.det b * b.toBasis.det v := by
    rw [← hA, ← b₀.toBasis.toMatrix_mul_toMatrix b.toBasis v, Matrix.det_mul,
      OrthonormalBasis.coe_toBasis, ← Module.Basis.det_apply, ← Module.Basis.det_apply]
  calc
    ‖A.det‖ = ‖b₀.toBasis.det b‖ * ‖b.toBasis.det v‖ := by
      rw [hdet, norm_mul]
    _ = ‖b.toBasis.det v‖ := by
      rw [b₀.det_to_matrix_orthonormalBasis b, one_mul]
    _ = ∏ j : Fin n, ‖inner ℂ (b j) (v j)‖ := by
      rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim v, norm_prod]
    _ ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_)
      calc
        ‖inner ℂ (b j) (v j)‖ ≤ ‖b j‖ * ‖v j‖ := norm_inner_le_norm (𝕜 := ℂ) (b j) (v j)
        _ = ‖v j‖ := by rw [b.norm_eq_one j, one_mul]
        _ = Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := EuclideanSpace.norm_eq (𝕜 := ℂ) (v j)

/-- Logarithmic Hadamard bound for a nonzero determinant of an `M × M` complex matrix (`M ≥ 1`):
`log ‖det A‖ ≤ (M / 2) * log M + ∑ j, log (max 1 (sup_i ‖A i j‖))`. -/
theorem log_norm_det_le_hadamard {M : ℕ} (hM : 1 ≤ M) (A : Matrix (Fin M) (Fin M) ℂ)
    (hdet : A.det ≠ 0) (colBound : Fin M → ℝ)
    (hcol_pos : ∀ j, 1 ≤ colBound j)
    (hcol : ∀ i j, ‖A i j‖ ≤ colBound j) :
    Real.log ‖A.det‖ ≤
      ((M : ℝ) / 2) * Real.log (M : ℝ) + ∑ j : Fin M, Real.log (colBound j) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr hM)
  have hcol_nonneg : ∀ j, 0 ≤ colBound j := fun j ↦ zero_le_one.trans (hcol_pos j)
  have hcol_ne : ∀ j, colBound j ≠ 0 := fun j ↦ (zero_lt_one.trans_le (hcol_pos j)).ne'
  have hcol_sqrt : ∀ j : Fin M,
      Real.sqrt (∑ i : Fin M, ‖A i j‖ ^ 2) ≤ Real.sqrt (M : ℝ) * colBound j := by
    intro j
    rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (hcol_nonneg j))]
    calc
      ∑ i : Fin M, ‖A i j‖ ^ 2 ≤ ∑ _i : Fin M, colBound j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol i j) 2
      _ = (M : ℝ) * colBound j ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt (M : ℝ) * colBound j) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_pos.le]
  have hbound : ‖A.det‖ ≤ Real.sqrt (M : ℝ) ^ M * ∏ j : Fin M, colBound j := by
    calc
      ‖A.det‖ ≤ ∏ j : Fin M, Real.sqrt (∑ i : Fin M, ‖A i j‖ ^ 2) :=
        norm_det_le_prod_col_l2 A
      _ ≤ ∏ j : Fin M, (Real.sqrt (M : ℝ) * colBound j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) (fun j _ ↦ hcol_sqrt j)
      _ = (∏ _j : Fin M, Real.sqrt (M : ℝ)) * ∏ j : Fin M, colBound j :=
        Finset.prod_mul_distrib
      _ = Real.sqrt (M : ℝ) ^ M * ∏ j : Fin M, colBound j := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsqrt_pow_ne : Real.sqrt (M : ℝ) ^ M ≠ 0 :=
    pow_ne_zero M (Real.sqrt_pos.mpr hM_pos).ne'
  have hprod_ne : (∏ j : Fin M, colBound j) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ zero_lt_one.trans_le (hcol_pos j)).ne'
  calc
    Real.log ‖A.det‖ ≤ Real.log (Real.sqrt (M : ℝ) ^ M * ∏ j : Fin M, colBound j) :=
      Real.log_le_log (norm_pos_iff.mpr hdet) hbound
    _ = Real.log (Real.sqrt (M : ℝ) ^ M) + Real.log (∏ j : Fin M, colBound j) :=
      Real.log_mul hsqrt_pow_ne hprod_ne
    _ = (M : ℝ) * (Real.log (M : ℝ) / 2) + ∑ j : Fin M, Real.log (colBound j) := by
      rw [Real.log_pow, Real.log_sqrt hM_pos.le, Real.log_prod fun j _ ↦ hcol_ne j]
    _ = ((M : ℝ) / 2) * Real.log (M : ℝ) + ∑ j : Fin M, Real.log (colBound j) := by
      ring

/-- Ultrametric determinant bound at any finite place `w` of a number field `E`:
if `w (A i j) ≤ B j` for all `i, j` (with `0 ≤ B j`), then `w (det A) ≤ ∏ j, B j`. -/
theorem finitePlace_det_le {E : Type*} [Field E] [NumberField E]
    (w : NumberField.FinitePlace E) {M : ℕ} (A : Matrix (Fin M) (Fin M) E)
    (B : Fin M → ℝ) (hB : ∀ j, 0 ≤ B j) (hA : ∀ i j, w (A i j) ≤ B j) :
    w A.det ≤ ∏ j : Fin M, B j := by
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin M))) (f : Equiv.Perm (Fin M) → E),
      (∀ σ ∈ s, w (f σ) ≤ ∏ j : Fin M, B j) →
      w (∑ σ ∈ s, f σ) ≤ ∏ j : Fin M, B j := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      rw [Finset.sum_empty, map_zero]
      exact Finset.prod_nonneg fun j _ ↦ hB j
    | cons σ s _ ih =>
      intro hf
      rw [Finset.sum_cons]
      refine (w.add_le _ _).trans (max_le (hf σ (Finset.mem_cons_self σ s)) ?_)
      exact ih fun τ hτ ↦ hf τ (Finset.mem_cons_of_mem hτ)
  rw [Matrix.det_apply']
  refine hsum Finset.univ _ fun σ _ ↦ ?_
  have hsign : w ((Equiv.Perm.sign σ : ℤ) : E) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, Units.val_one, Int.cast_one, map_one]
    · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg_eq_map, map_one]
  rw [map_mul, hsign, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg w _) (fun j _ ↦ hA (σ j) j)

end BugeaudPadicLogs
