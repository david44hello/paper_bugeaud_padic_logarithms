-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.Defs
public import BugeaudPadicLogs.FullRank
public import BugeaudPadicLogs.GlobalHeight
public import BugeaudPadicLogs.HeightTools
public import BugeaudPadicLogs.Lattice
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of Theorem 1.3 (Unified Archimedean Complex-Place Lattice Bound, Section 6)

Augments the rank-`r` lattice `Λ` by the lifted argument and an auxiliary integer coordinate to a
rank-`(r+2)` lattice `Λ̃`, applies the shared derivative interpolation engine (`Lattice`,
`FullRank`, `GlobalHeight`), and combines the complex Taylor-tail bound with the nonnegative
coefficients of `F_t(x)` and Hadamard's inequality.
-/

@[expose] public section

open scoped BigOperators NumberField
open MeasureTheory

namespace BugeaudPadicLogs

section Helpers

/-- Embed `(s, θ, m) ∈ ℝ^r × ℝ × ℝ` into `EuclideanSpace ℝ (Fin (r + 2))`. -/
private noncomputable def augVec {r : ℕ} (s : EuclideanSpace ℝ (Fin r)) (θ m : ℝ) :
    EuclideanSpace ℝ (Fin (r + 2)) :=
  WithLp.toLp 2 fun i : Fin (r + 2) =>
    if h : i.1 < r then s ⟨i.1, h⟩
    else if i.1 = r then θ
    else m

/-- Project `EuclideanSpace ℝ (Fin (r + 2))` onto its first `r` coordinates. -/
private noncomputable def augFst {r : ℕ} :
    EuclideanSpace ℝ (Fin (r + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 fun i : Fin r => x ⟨i.1, by omega⟩
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

/-- `(r)`-th coordinate (`θ`) of `EuclideanSpace ℝ (Fin (r + 2))`. -/
private noncomputable def augTheta {r : ℕ} :
    EuclideanSpace ℝ (Fin (r + 2)) →ₗ[ℝ] ℝ where
  toFun x := x ⟨r, by omega⟩
  map_add' x y := rfl
  map_smul' a x := rfl

/-- `(r + 1)`-th coordinate (`m`) of `EuclideanSpace ℝ (Fin (r + 2))`. -/
private noncomputable def augLast {r : ℕ} :
    EuclideanSpace ℝ (Fin (r + 2)) →ₗ[ℝ] ℝ where
  toFun x := x ⟨r + 1, by omega⟩
  map_add' x y := rfl
  map_smul' a x := rfl

private lemma augVec_eq_self {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + 2))) :
    augVec (augFst x) (augTheta x) (augLast x) = x := by
  ext i
  change (if h : i.1 < r then x ⟨i.1, by omega⟩
    else if i.1 = r then x ⟨r, by omega⟩
    else x ⟨r + 1, by omega⟩) = x i
  by_cases h1 : i.1 < r
  · rw [dif_pos h1]
  · rw [dif_neg h1]
    by_cases h2 : i.1 = r
    · rw [if_pos h2]
      have hi : (⟨r, by omega⟩ : Fin (r + 2)) = i := Fin.ext h2.symm
      rw [hi]
    · rw [if_neg h2]
      have h3 : r + 1 = i.1 := by omega
      have hi : (⟨r + 1, by omega⟩ : Fin (r + 2)) = i := Fin.ext h3
      rw [hi]

private lemma augFst_augVec {r : ℕ} (s : EuclideanSpace ℝ (Fin r)) (θ m : ℝ) :
    augFst (augVec s θ m) = s := by
  ext i
  change (augVec s θ m) ⟨i.1, by omega⟩ = s i
  simp [augVec, i.isLt]

private lemma augTheta_augVec {r : ℕ} (s : EuclideanSpace ℝ (Fin r)) (θ m : ℝ) :
    augTheta (augVec s θ m) = θ := by
  change (augVec s θ m) ⟨r, by omega⟩ = θ
  simp [augVec]

private lemma augLast_augVec {r : ℕ} (s : EuclideanSpace ℝ (Fin r)) (θ m : ℝ) :
    augLast (augVec s θ m) = m := by
  change (augVec s θ m) ⟨r + 1, by omega⟩ = m
  simp [augVec, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega]

private lemma augVec_add {r : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin r)) (θ₁ θ₂ m₁ m₂ : ℝ) :
    augVec (s₁ + s₂) (θ₁ + θ₂) (m₁ + m₂) = augVec s₁ θ₁ m₁ + augVec s₂ θ₂ m₂ := by
  ext i
  simp only [augVec, PiLp.add_apply]
  split_ifs <;> simp

private lemma augVec_smul {r : ℕ} (a : ℝ) (s : EuclideanSpace ℝ (Fin r)) (θ m : ℝ) :
    augVec (a • s) (a * θ) (a * m) = a • augVec s θ m := by
  ext i
  simp only [augVec, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma augVec_zero {r : ℕ} :
    augVec (0 : EuclideanSpace ℝ (Fin r)) 0 0 = 0 := by
  ext i
  simp only [augVec, PiLp.zero_apply]
  split_ifs <;> simp

private lemma norm_sq_augVec {r : ℕ} (s : EuclideanSpace ℝ (Fin r)) (θ m : ℝ) :
    ‖augVec s θ m‖ ^ 2 = ‖s‖ ^ 2 + θ ^ 2 + m ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum : ∀ (f : Fin (r + 2) → ℝ),
      ∑ i : Fin (r + 2), f i =
        (∑ i : Fin r, f ⟨i.1, by omega⟩) + f ⟨r, by omega⟩ + f ⟨r + 1, by omega⟩ := by
    intro f
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    congr 2
  rw [hsum]
  simp only [augVec, Real.norm_eq_abs, sq_abs]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  · simp
  · simp [show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega]

private lemma norm_augFst_le {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + 2))) :
    ‖augFst x‖ ≤ ‖x‖ := by
  have hsq : ‖augFst x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := norm_sq_augVec (augFst x) (augTheta x) (augLast x)
    rw [augVec_eq_self] at hx
    nlinarith [sq_nonneg (augTheta x), sq_nonneg (augLast x)]
  nlinarith [norm_nonneg (augFst x), norm_nonneg x]

private lemma abs_augTheta_le {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + 2))) :
    |augTheta x| ≤ ‖x‖ := by
  have hsq : (augTheta x) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := norm_sq_augVec (augFst x) (augTheta x) (augLast x)
    rw [augVec_eq_self] at hx
    nlinarith [sq_nonneg ‖augFst x‖, sq_nonneg (augLast x)]
  have : |augTheta x| ^ 2 ≤ ‖x‖ ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (augTheta x), norm_nonneg x]

private lemma abs_augLast_le {r : ℕ} (x : EuclideanSpace ℝ (Fin (r + 2))) :
    |augLast x| ≤ ‖x‖ := by
  have hsq : (augLast x) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := norm_sq_augVec (augFst x) (augTheta x) (augLast x)
    rw [augVec_eq_self] at hx
    nlinarith [sq_nonneg ‖augFst x‖, sq_nonneg (augTheta x)]
  have : |augLast x| ^ 2 ≤ ‖x‖ ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (augLast x), norm_nonneg x]

private lemma norm_augVec_le {r : ℕ} (s : EuclideanSpace ℝ (Fin r)) (θ m : ℝ) :
    ‖augVec s θ m‖ ≤ ‖s‖ + |θ| + |m| := by
  have hsq : ‖augVec s θ m‖ ^ 2 ≤ (‖s‖ + |θ| + |m|) ^ 2 := by
    rw [norm_sq_augVec]
    have h1 : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
    have h2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    nlinarith [norm_nonneg s, abs_nonneg θ, abs_nonneg m]
  nlinarith [norm_nonneg (augVec s θ m), norm_nonneg s, abs_nonneg θ, abs_nonneg m]

/-- Complex exponential difference bound:
`‖exp w₁ - exp w₂‖ ≤ ‖w₁ - w₂‖ * exp (max ‖w₁‖ ‖w₂‖)`. -/
private lemma norm_exp_sub_exp_le (w₁ w₂ : ℂ) :
    ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ ‖w₁ - w₂‖ * Real.exp (max ‖w₁‖ ‖w₂‖) := by
  let g : ℝ → ℂ := fun t => Complex.exp ((1 - (t : ℂ)) * w₂ + (t : ℂ) * w₁)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((w₁ - w₂) * g t) (Set.Icc (0 : ℝ) 1) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * w₂ + (s : ℂ) * w₁) (w₁ - w₂) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (1 - (s : ℂ)) * w₂) (-1 * w₂) t :=
        (h1.const_sub 1).mul_const w₂
      have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * w₁) (1 * w₁) t := h1.mul_const w₁
      convert h2.add h3 using 1
      ring
    have hexp := hlin.cexp
    have hmul : g t * (w₁ - w₂) = (w₁ - w₂) * g t := mul_comm _ _
    rw [hmul] at hexp
    exact hexp.hasDerivWithinAt
  have hg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(w₁ - w₂) * g t‖ ≤ ‖w₁ - w₂‖ * Real.exp (max ‖w₁‖ ‖w₂‖) := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    gcongr
    have hnorm1 : ‖(1 - (t : ℂ))‖ = 1 - t := by
      have hcast : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    have hnorm2 : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      ((1 - (t : ℂ)) * w₂ + (t : ℂ) * w₁).re
        ≤ ‖(1 - (t : ℂ)) * w₂ + (t : ℂ) * w₁‖ := Complex.re_le_norm _
      _ ≤ ‖(1 - (t : ℂ)) * w₂‖ + ‖(t : ℂ) * w₁‖ := norm_add_le _ _
      _ = (1 - t) * ‖w₂‖ + t * ‖w₁‖ := by rw [norm_mul, norm_mul, hnorm1, hnorm2]
      _ ≤ (1 - t) * max ‖w₁‖ ‖w₂‖ + t * max ‖w₁‖ ‖w₂‖ := by
        gcongr
        · linarith [ht.2]
        · exact le_max_right _ _
        · exact ht.1
        · exact le_max_left _ _
      _ = max ‖w₁‖ ‖w₂‖ := by ring
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_bound (convex_Icc (0 : ℝ) 1) h0 h1
  have hg1 : g 1 = Complex.exp w₁ := by simp [g]
  have hg0 : g 0 = Complex.exp w₂ := by simp [g]
  rw [hg1, hg0] at hmv
  simpa using hmv

/-- Complex logarithm bound near `1`: if `‖z - 1‖ ≤ 1 / 2`, then
`Complex.exp (Complex.log z) = z`, `|(Complex.log z).im| ≤ π / 2`, and
`‖Complex.log z‖ ≤ 2 * ‖z - 1‖`. -/
private lemma complex_log_near_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    Complex.exp (Complex.log z) = z ∧
    |(Complex.log z).im| ≤ Real.pi / 2 ∧
    ‖Complex.log z‖ ≤ 2 * ‖z - 1‖ := by
  have hz_re : (1 : ℝ) / 2 ≤ z.re := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 1)
    linarith [(abs_le.mp (h1.trans hz)).1]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hz_re
    linarith
  have hexp : Complex.exp (Complex.log z) = z := Complex.exp_log hz_ne
  have him : |(Complex.log z).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im, abs_le]
    exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith))).le,
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))).le⟩
  refine ⟨hexp, him, ?_⟩
  let u : ℂ := Complex.log z
  have htrig : (u.re ^ 2 + u.im ^ 2) ≤ 4 * ‖z - 1‖ ^ 2 := by
    have hzim : z = Complex.exp u := hexp.symm
    have hnorm_z : ‖z‖ = Real.exp u.re := by
      rw [hzim, Complex.norm_exp]
    have hre_z : z.re = Real.exp u.re * Real.cos u.im := by
      rw [hzim, Complex.exp_re]
    have him_z : z.im = Real.exp u.re * Real.sin u.im := by
      rw [hzim, Complex.exp_im]
    have hnorm_sub_sq : ‖z - 1‖ ^ 2 = (Real.exp u.re - 1) ^ 2 +
        2 * Real.exp u.re * (1 - Real.cos u.im) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
        hre_z, him_z]
      have hcs : Real.cos u.im ^ 2 + Real.sin u.im ^ 2 = 1 := Real.cos_sq_add_sin_sq u.im
      nlinarith [hcs]
    have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp u.re := by
      rw [← hnorm_z]
      exact hz_re.trans (Complex.re_le_norm z)
    have hre_part : u.re ^ 2 ≤ 4 * (Real.exp u.re - 1) ^ 2 := by
      by_cases hpos_re : 0 ≤ u.re
      · have h1 : u.re ≤ Real.exp u.re - 1 := by
          linarith [Real.add_one_le_exp u.re]
        have h2 : u.re ^ 2 ≤ (Real.exp u.re - 1) ^ 2 :=
          pow_le_pow_left₀ hpos_re h1 2
        nlinarith
      · push_neg at hpos_re
        have h1 : -u.re ≤ Real.exp (-u.re) - 1 := by
          linarith [Real.add_one_le_exp (-u.re)]
        have h2 : Real.exp (-u.re) - 1 = (1 - Real.exp u.re) / Real.exp u.re := by
          rw [Real.exp_neg]
          field_simp [ne_of_gt (Real.exp_pos u.re)]
        have h3 : (1 - Real.exp u.re) / Real.exp u.re ≤ 2 * (1 - Real.exp u.re) := by
          have h1e : 0 ≤ 1 - Real.exp u.re := by
            linarith [Real.exp_lt_one_iff.mpr hpos_re]
          rw [div_le_iff₀ (Real.exp_pos u.re)]
          nlinarith
        have h4 : -u.re ≤ 2 * (1 - Real.exp u.re) := by linarith
        have h5 : (-u.re) ^ 2 ≤ (2 * (1 - Real.exp u.re)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h4 2
        nlinarith
    have him_part : u.im ^ 2 ≤ 4 * (2 * Real.exp u.re * (1 - Real.cos u.im)) := by
      have hhalf_le : |u.im / 2| ≤ 1 := by
        rw [abs_div, abs_two]
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        have him_eq : u.im = (Complex.log z).im := rfl
        rw [him_eq]
        linarith
      have hcos_half := Real.cos_bound (x := u.im / 2) hhalf_le
      have hcos_upper : Real.cos (u.im / 2) ≤
          1 - (u.im / 2) ^ 2 / 2 + |u.im / 2| ^ 4 * (5 / 96) := by
        linarith [(abs_le.mp hcos_half).2]
      have hpow4 : |u.im / 2| ^ 4 ≤ (u.im / 2) ^ 2 := by
        have hsq_abs : |u.im / 2| ^ 2 = (u.im / 2) ^ 2 := sq_abs _
        have hle1 : |u.im / 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (u.im / 2)]
        have h4eq : |u.im / 2| ^ 4 = (|u.im / 2| ^ 2) * (|u.im / 2| ^ 2) := by ring
        rw [h4eq, hsq_abs]
        nlinarith [sq_nonneg (u.im / 2)]
      have hcos_half_le : Real.cos (u.im / 2) ≤ 1 - (u.im / 2) ^ 2 * (43 / 96) := by
        nlinarith
      have hcos_half_nonneg : 0 ≤ Real.cos (u.im / 2) := by
        refine Real.cos_nonneg_of_mem_Icc ?_
        have him_eq : u.im = (Complex.log z).im := rfl
        have h1 := abs_le.mp him
        rw [← him_eq] at h1
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos_double : Real.cos u.im = 2 * Real.cos (u.im / 2) ^ 2 - 1 := by
        have h2 : u.im = 2 * (u.im / 2) := by ring
        nth_rw 1 [h2]
        exact Real.cos_two_mul (u.im / 2)
      have hcos_sq_le : Real.cos (u.im / 2) ^ 2 ≤ (1 - (u.im / 2) ^ 2 * (43 / 96)) ^ 2 :=
        pow_le_pow_left₀ hcos_half_nonneg hcos_half_le 2
      have hsub_ge : (1 : ℝ) - Real.cos u.im ≥ u.im ^ 2 / 4 := by
        have hu_sq_le : (u.im / 2) ^ 2 ≤ 1 := by
          have hsq_abs : |u.im / 2| ^ 2 = (u.im / 2) ^ 2 := sq_abs _
          nlinarith [abs_nonneg (u.im / 2)]
        nlinarith [sq_nonneg ((u.im / 2) ^ 2)]
      nlinarith [sq_nonneg u.im]
    linarith
  have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [← hsq] at htrig
  have h4 : ‖u‖ ^ 2 ≤ (2 * ‖z - 1‖) ^ 2 := by linarith
  nlinarith [norm_nonneg u, norm_nonneg (z - 1)]

private lemma pow_div_factorial_real_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum_le : ∑ m ∈ Finset.range (n + 1), x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hsingle : x ^ n / (n.factorial : ℝ) ≤
      ∑ m ∈ Finset.range (n + 1), x ^ m / (m.factorial : ℝ) :=
    Finset.single_le_sum (f := fun m : ℕ => x ^ m / (m.factorial : ℝ))
      (fun m _ => div_nonneg (pow_nonneg hx m) (Nat.cast_nonneg _)) hmem
  exact hsingle.trans hsum_le

/-- Exponential Taylor tail bound: if `1 ≤ a₀` and `‖w‖ ≤ (a₀ : ℝ) / Real.exp 4`, then
`‖Complex.exp w - ∑ a ∈ Finset.range a₀, w ^ a / (a.factorial : ℂ)‖ ≤ 2 * Real.exp (-3 * (a₀ : ℝ))`. -/
private lemma norm_exp_sub_partial_sum_le {w : ℂ} {a₀ : ℕ} (ha₀ : 1 ≤ a₀)
    (hw : ‖w‖ ≤ (a₀ : ℝ) / Real.exp 4) :
    ‖Complex.exp w - ∑ a ∈ Finset.range a₀, w ^ a / (a.factorial : ℂ)‖ ≤
      2 * Real.exp (-3 * (a₀ : ℝ)) := by
  have hterm : ∀ k : ℕ, ‖w ^ (a₀ + k) / ((a₀ + k).factorial : ℂ)‖ ≤
      Real.exp (-3 * (a₀ : ℝ)) * ((1 : ℝ) / 2) ^ k := by
    intro k
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hm_pos : 0 < a₀ + k := by omega
    have hm_real_pos : (0 : ℝ) < ((a₀ + k : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
    have hstirling : (((a₀ + k : ℕ) : ℝ) / Real.exp 1) ^ (a₀ + k) ≤ ((a₀ + k).factorial : ℝ) := by
      rw [div_pow]
      have h1 := pow_div_factorial_real_le_exp (le_of_lt hm_real_pos) (a₀ + k)
      have hexp_pow : (Real.exp 1) ^ (a₀ + k) = Real.exp ((a₀ + k : ℕ) : ℝ) := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexp_pow]
      have hfac_pos : (0 : ℝ) < ((a₀ + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hexp_pos : (0 : ℝ) < Real.exp ((a₀ + k : ℕ) : ℝ) := Real.exp_pos _
      rw [div_le_iff₀ hexp_pos]
      rw [div_le_iff₀ hfac_pos] at h1
      linarith
    have hbase_le : ‖w‖ ≤ ((a₀ + k : ℕ) : ℝ) / Real.exp 4 := by
      refine hw.trans ?_
      gcongr
      exact_mod_cast Nat.le_add_right a₀ k
    calc
      ‖w‖ ^ (a₀ + k) / ((a₀ + k).factorial : ℝ)
        ≤ (((a₀ + k : ℕ) : ℝ) / Real.exp 4) ^ (a₀ + k) /
            ((((a₀ + k : ℕ) : ℝ) / Real.exp 1) ^ (a₀ + k)) := by
          refine div_le_div₀ (pow_nonneg (by positivity) _)
            (pow_le_pow_left₀ (norm_nonneg w) hbase_le _)
            (pow_pos (div_pos hm_real_pos (Real.exp_pos 1)) _) hstirling
      _ = (Real.exp (-3)) ^ (a₀ + k) := by
          rw [← div_pow]
          congr 1
          have hne : ((a₀ + k : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_real_pos
          rw [div_div_div_cancel_left' _ _ hne, ← Real.exp_sub]
          norm_num
      _ = Real.exp (-3 * (a₀ : ℝ)) * (Real.exp (-3)) ^ k := by
          rw [pow_add, ← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ Real.exp (-3 * (a₀ : ℝ)) * ((1 : ℝ) / 2) ^ k := by
          gcongr
          have h2 : (2 : ℝ) ≤ Real.exp 3 := by
            have := Real.add_one_le_exp (3 : ℝ)
            linarith
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
          simpa using h2
  have hexp_eq : Complex.exp w = ∑' n : ℕ, w ^ n / (n.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hsumm : Summable (fun n : ℕ => w ^ n / (n.factorial : ℂ)) := by
    simpa using (NormedSpace.expSeries_div_summable (𝔸 := ℂ) w)
  have hshift : Complex.exp w - ∑ a ∈ Finset.range a₀, w ^ a / (a.factorial : ℂ) =
      ∑' k : ℕ, w ^ (a₀ + k) / ((a₀ + k).factorial : ℂ) := by
    rw [hexp_eq, ← hsumm.sum_add_tsum_nat_add a₀]
    simp [add_comm a₀]
  rw [hshift]
  have hsumm_shift : Summable (fun k : ℕ => ‖w ^ (a₀ + k) / ((a₀ + k).factorial : ℂ)‖) := by
    exact (hsumm.comp_injective (add_right_injective a₀)).norm
  have hgeom : Summable (fun k : ℕ => Real.exp (-3 * (a₀ : ℝ)) * ((1 : ℝ) / 2) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    ‖∑' k : ℕ, w ^ (a₀ + k) / ((a₀ + k).factorial : ℂ)‖
      ≤ ∑' k : ℕ, ‖w ^ (a₀ + k) / ((a₀ + k).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsumm_shift
    _ ≤ ∑' k : ℕ, Real.exp (-3 * (a₀ : ℝ)) * ((1 : ℝ) / 2) ^ k :=
        hsumm_shift.tsum_le_tsum hterm hgeom
    _ = Real.exp (-3 * (a₀ : ℝ)) * ∑' k : ℕ, ((1 : ℝ) / 2) ^ k := tsum_mul_left
    _ = 2 * Real.exp (-3 * (a₀ : ℝ)) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

/-- Determinant bound for `A + E` when `A` has small rank:
if `A, E : Matrix (Fin M) (Fin M) ℂ` (`1 ≤ M`), `A` factors through `Fin N` with `2 * N < M`,
and for all `i, j`, `‖A i j‖ ≤ B_A * W j` and `‖E i j‖ ≤ B_E * W j` with `1 ≤ W j`,
`1 ≤ B_A`, `0 < B_E ≤ 1`, then
`‖(A + E).det‖ ≤ (2 : ℝ) ^ M * ((M : ℝ) ^ ((M : ℝ) / 2)) * B_A ^ M * B_E ^ ((M : ℝ) / 2) * ∏ j, W j`. -/
private lemma norm_det_add_low_rank_le
    {M N : ℕ} (hM : 1 ≤ M) (hMN : 2 * N < M)
    (A E : Matrix (Fin M) (Fin M) ℂ)
    (φ : Fin M → Fin N → ℂ) (ψ : Fin N → Fin M → ℂ)
    (hA_fact : ∀ i j, A i j = ∑ l : Fin N, φ i l * ψ l j)
    {B_A B_E : ℝ} (hBA : 1 ≤ B_A) (hBE0 : 0 < B_E) (hBE1 : B_E ≤ 1)
    (W : Fin M → ℝ) (hW1 : ∀ j, 1 ≤ W j)
    (hA_bound : ∀ i j, ‖A i j‖ ≤ B_A * W j)
    (hE_bound : ∀ i j, ‖E i j‖ ≤ B_E * W j) :
    ‖(A + E).det‖ ≤
      (2 : ℝ) ^ M * ((M : ℝ) ^ ((M : ℝ) / 2)) * B_A ^ M *
        (Real.rpow B_E ((M : ℝ) / 2)) * ∏ j : Fin M, W j := by
  let colChoice (S : Finset (Fin M)) : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.of fun i j => if j ∈ S then A i j else E i j
  have hdet_expand : (A + E).det = ∑ S : Finset (Fin M), (colChoice S).det := by
    have hrow_expand : ∀ (U : Finset (Fin M)) (F : Finset (Fin M)), Disjoint U F →
        (Matrix.of fun j i =>
          if j ∈ U then (A i j + E i j) else if j ∈ F then A i j else E i j).det =
          ∑ S ∈ U.powerset, (Matrix.of fun j i => if j ∈ S ∪ F then A i j else E i j).det := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro F _
        simp
      | @insert a U ha ih =>
        intro F hUF
        have haF : a ∉ F := Finset.disjoint_left.mp hUF (Finset.mem_insert_self a U)
        have hUF' : Disjoint U F :=
          Finset.disjoint_of_subset_left (Finset.subset_insert a U) hUF
        rw [Finset.powerset_insert]
        have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
          exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
        rw [Finset.sum_union hdisj, Finset.sum_image]
        · let M_base : Matrix (Fin M) (Fin M) ℂ :=
            Matrix.of fun j i =>
              if j ∈ U then (A i j + E i j) else if j ∈ F then A i j else E i j
          have hinsert_eq :
              (Matrix.of fun j i =>
                if j ∈ insert a U then (A i j + E i j) else if j ∈ F then A i j else E i j) =
                M_base.updateRow a ((fun i => A i a) + (fun i => E i a)) := by
            ext j i
            by_cases hja : j = a
            · subst hja; simp [M_base]
            · simp [M_base, hja]
          have hE_eq : M_base.updateRow a (fun i => E i a) = M_base := by
            ext j i
            by_cases hja : j = a
            · subst hja; simp [M_base, ha, haF]
            · simp [M_base, hja]
          have hA_eq : M_base.updateRow a (fun i => A i a) =
              Matrix.of fun j i =>
                if j ∈ U then (A i j + E i j) else if j ∈ insert a F then A i j else E i j := by
            ext j i
            by_cases hja : j = a
            · subst hja; simp [M_base, ha]
            · simp [M_base, hja]
          have hUF_ins : Disjoint U (insert a F) :=
            Finset.disjoint_insert_right.mpr ⟨ha, hUF'⟩
          rw [hinsert_eq, Matrix.det_updateRow_add, hE_eq, hA_eq,
            ih F hUF', ih (insert a F) hUF_ins, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun S _ => ?_
          have hunion : S ∪ insert a F = insert a S ∪ F := by
            ext x; simp [or_left_comm]
          simp only [hunion]
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have h1 : (insert a S₁).erase a = S₁ := Finset.erase_insert ha₁
          have h2 : (insert a S₂).erase a = S₂ := Finset.erase_insert ha₂
          rw [← h1, ← h2, hEq]
    have htr : (A + E).det = ((A + E).transpose).det := (Matrix.det_transpose (A + E)).symm
    rw [htr]
    have htop := hrow_expand Finset.univ ∅ (Finset.disjoint_empty_right _)
    have htop_lhs :
        (Matrix.of fun j i =>
          if j ∈ (Finset.univ : Finset (Fin M)) then (A i j + E i j)
          else if j ∈ (∅ : Finset (Fin M)) then A i j else E i j) = (A + E).transpose := by
      ext j i; simp
    rw [htop_lhs] at htop
    rw [htop]
    have hpow : (Finset.univ : Finset (Fin M)).powerset = Finset.univ := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.union_empty]
    rw [← Matrix.det_transpose (colChoice S)]
    rfl
  have hvanish : ∀ S : Finset (Fin M), N < S.card → (colChoice S).det = 0 := by
    intro S hSN
    -- Rows of `(colChoice S)ᵀ` indexed by `j ∈ S` are `i ↦ A i j = ∑ l, φ i l * ψ l j`,
    -- so `S` vectors lie in the image of `Fin N → ℂ`, hence are linearly dependent since `N < S.card`.
    let Lmap : (Fin N → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
      { toFun := fun v i => ∑ l : Fin N, φ i l * v l
        map_add' := fun u v => by
          ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext i; simp [Finset.mul_sum, mul_left_comm] }
    let g : S → (Fin N → ℂ) := fun j l => ψ l j.1
    have hnot_li : ¬ LinearIndependent ℂ (Lmap ∘ g) := by
      intro hli
      have hli_g : LinearIndependent ℂ g := LinearIndependent.of_comp Lmap hli
      have hcard := hli_g.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hcard
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    rcases hnot_li with ⟨c, hc_sum, j₀, hj₀⟩
    let cFull : Fin M → ℂ := fun j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
    let rowFn : Fin M → (Fin M → ℂ) := fun j i => (colChoice S).transpose j i
    have hdep : ∑ j : Fin M, cFull j • rowFn j = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      have hsub : ∑ j : Fin M, cFull j * rowFn j i =
          ∑ j ∈ S, cFull j * rowFn j i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
        simp [cFull, hjS]
      have hatt : ∑ j ∈ S, cFull j * rowFn j i =
          ∑ j : S, cFull j.1 * rowFn j.1 i :=
        (Finset.sum_attach S (fun j => cFull j * rowFn j i)).symm
      rw [hsub, hatt]
      have hcongr : ∑ j : S, cFull j.1 * rowFn j.1 i =
          ∑ j : S, c j * (Lmap (g j)) i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [cFull, j.2, ↓reduceDIte, rowFn, Matrix.transpose_apply, colChoice,
          Matrix.of_apply, ↓reduceIte, Lmap, g, LinearMap.coe_mk, AddHom.coe_mk, hA_fact]
      rw [hcongr]
      have hval := congr_fun hc_sum i
      simpa [Finset.sum_apply, Function.comp_apply] using hval
    have hnot_li_full : ¬ LinearIndependent ℂ rowFn := by
      rw [Fintype.not_linearIndependent_iff]
      refine ⟨cFull, hdep, j₀.1, ?_⟩
      simpa [cFull, j₀.2] using hj₀
    rw [← Matrix.det_transpose]
    exact Matrix.det_eq_zero_of_not_linearIndependent_rows hnot_li_full
  have hterm_bound : ∀ S : Finset (Fin M), S.card ≤ N →
      ‖(colChoice S).det‖ ≤
        ((M : ℝ) ^ ((M : ℝ) / 2)) * B_A ^ M *
          (Real.rpow B_E ((M : ℝ) / 2)) * ∏ j : Fin M, W j := by
    intro S hSN
    have hhad := norm_det_le_prod_col_l2 (colChoice S)
    have hcol_each : ∀ j : Fin M,
        Real.sqrt (∑ i : Fin M, ‖colChoice S i j‖ ^ 2) ≤
          Real.sqrt (M : ℝ) * (if j ∈ S then B_A else B_E) * W j := by
      intro j
      have hW_pos : 0 ≤ W j := le_trans zero_le_one (hW1 j)
      by_cases hjS : j ∈ S
      · simp only [hjS, ↓reduceIte]
        have hsum_le : ∑ i : Fin M, ‖colChoice S i j‖ ^ 2 ≤
            (M : ℝ) * (B_A * W j) ^ 2 := by
          calc ∑ i : Fin M, ‖colChoice S i j‖ ^ 2
              ≤ ∑ _i : Fin M, (B_A * W j) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hij : colChoice S i j = A i j := by simp [colChoice, hjS]
                rw [hij]
                exact pow_le_pow_left₀ (norm_nonneg _) (hA_bound i j) 2
            _ = (M : ℝ) * (B_A * W j) ^ 2 := by simp [Finset.card_fin]
        have hBAW : 0 ≤ B_A * W j := mul_nonneg (le_trans zero_le_one hBA) hW_pos
        calc Real.sqrt (∑ i : Fin M, ‖colChoice S i j‖ ^ 2)
            ≤ Real.sqrt ((M : ℝ) * (B_A * W j) ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt (M : ℝ) * Real.sqrt ((B_A * W j) ^ 2) :=
              Real.sqrt_mul (Nat.cast_nonneg M) _
          _ = Real.sqrt (M : ℝ) * B_A * W j := by
              rw [Real.sqrt_sq hBAW]; ring
      · simp only [hjS, ↓reduceIte]
        have hsum_le : ∑ i : Fin M, ‖colChoice S i j‖ ^ 2 ≤
            (M : ℝ) * (B_E * W j) ^ 2 := by
          calc ∑ i : Fin M, ‖colChoice S i j‖ ^ 2
              ≤ ∑ _i : Fin M, (B_E * W j) ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hij : colChoice S i j = E i j := by simp [colChoice, hjS]
                rw [hij]
                exact pow_le_pow_left₀ (norm_nonneg _) (hE_bound i j) 2
            _ = (M : ℝ) * (B_E * W j) ^ 2 := by simp [Finset.card_fin]
        have hBEW : 0 ≤ B_E * W j := mul_nonneg (le_of_lt hBE0) hW_pos
        calc Real.sqrt (∑ i : Fin M, ‖colChoice S i j‖ ^ 2)
            ≤ Real.sqrt ((M : ℝ) * (B_E * W j) ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt (M : ℝ) * Real.sqrt ((B_E * W j) ^ 2) :=
              Real.sqrt_mul (Nat.cast_nonneg M) _
          _ = Real.sqrt (M : ℝ) * B_E * W j := by
              rw [Real.sqrt_sq hBEW]; ring
    have hprod_le :
        ∏ j : Fin M, Real.sqrt (∑ i : Fin M, ‖colChoice S i j‖ ^ 2) ≤
          ∏ j : Fin M, (Real.sqrt (M : ℝ) * (if j ∈ S then B_A else B_E) * W j) := by
      have hprod_aux : ∀ (s : Finset (Fin M)),
          ∏ j ∈ s, Real.sqrt (∑ i : Fin M, ‖colChoice S i j‖ ^ 2) ≤
            ∏ j ∈ s, (Real.sqrt (M : ℝ) * (if j ∈ S then B_A else B_E) * W j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul (hcol_each a) ih
            (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _) ?_
          have hW_pos : 0 ≤ W a := le_trans zero_le_one (hW1 a)
          have hBABE : 0 ≤ (if a ∈ S then B_A else B_E) := by
            split_ifs
            · exact le_trans zero_le_one hBA
            · exact le_of_lt hBE0
          exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hBABE) hW_pos
      exact hprod_aux Finset.univ
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_le
    have hsqrtM : (∏ _j : Fin M, Real.sqrt (M : ℝ)) = (M : ℝ) ^ ((M : ℝ) / 2) := by
      simp only [Finset.prod_const, Finset.card_fin]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hM_pos)]
      congr 1
      ring
    have hprod_BABE :
        (∏ j : Fin M, (if j ∈ S then B_A else B_E)) ≤
          B_A ^ M * Real.rpow B_E ((M : ℝ) / 2) := by
      have hsplit_prod :
          (∏ j : Fin M, (if j ∈ S then B_A else B_E)) =
            B_A ^ S.card * B_E ^ (M - S.card) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        have h1 : (∏ j ∈ S, (if j ∈ S then B_A else B_E)) = B_A ^ S.card := by
          rw [Finset.prod_congr rfl (fun j hj => if_pos hj), Finset.prod_const]
        have hcard_sdiff : (Finset.univ \ S).card = M - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have h2 : (∏ j ∈ Finset.univ \ S, (if j ∈ S then B_A else B_E)) =
            B_E ^ (M - S.card) := by
          rw [Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_sdiff.mp hj).2),
            Finset.prod_const, hcard_sdiff]
        rw [h1, h2]
        ring
      rw [hsplit_prod]
      have hBA_pow : B_A ^ S.card ≤ B_A ^ M :=
        pow_le_pow_right₀ hBA (by have := S.card_le_univ; simpa using this)
      have hBE_pow : B_E ^ (M - S.card) ≤ Real.rpow B_E ((M : ℝ) / 2) := by
        rw [← Real.rpow_natCast B_E (M - S.card)]
        have hexp_ge : (M : ℝ) / 2 ≤ ((M - S.card : ℕ) : ℝ) := by
          have hScard_le : S.card ≤ M := by have := S.card_le_univ; simpa using this
          rw [Nat.cast_sub hScard_le]
          have h2N : 2 * (S.card : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 2 * S.card < M)
          linarith
        exact Real.rpow_le_rpow_of_exponent_ge hBE0 hBE1 hexp_ge
      exact mul_le_mul hBA_pow hBE_pow (pow_nonneg (le_of_lt hBE0) _)
        (pow_nonneg (le_trans zero_le_one hBA) _)
    rw [hsqrtM] at hprod_le
    have hW_prod_nonneg : 0 ≤ ∏ j : Fin M, W j :=
      Finset.prod_nonneg fun j _ => le_trans zero_le_one (hW1 j)
    have hM_rpow_nonneg : 0 ≤ (M : ℝ) ^ ((M : ℝ) / 2) :=
      Real.rpow_nonneg (Nat.cast_nonneg M) _
    refine hhad.trans (hprod_le.trans ?_)
    have hmul1 :
        (M : ℝ) ^ ((M : ℝ) / 2) * (∏ j : Fin M, (if j ∈ S then B_A else B_E)) ≤
          (M : ℝ) ^ ((M : ℝ) / 2) * (B_A ^ M * Real.rpow B_E ((M : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hprod_BABE hM_rpow_nonneg
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 hW_prod_nonneg
    linarith
  rw [hdet_expand]
  calc ‖∑ S : Finset (Fin M), (colChoice S).det‖
      ≤ ∑ S : Finset (Fin M), ‖(colChoice S).det‖ := norm_sum_le _ _
    _ ≤ ∑ _S : Finset (Fin M),
          (((M : ℝ) ^ ((M : ℝ) / 2)) * B_A ^ M *
            (Real.rpow B_E ((M : ℝ) / 2)) * ∏ j : Fin M, W j) := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hSN : S.card ≤ N
        · exact hterm_bound S hSN
        · push_neg at hSN
          rw [hvanish S hSN, norm_zero]
          have h1 : 0 ≤ (M : ℝ) ^ ((M : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg M) _
          have h2 : 0 ≤ B_A ^ M := pow_nonneg (le_trans zero_le_one hBA) _
          have h3 : 0 ≤ Real.rpow B_E ((M : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hBE0) _
          have h4 : 0 ≤ ∏ j : Fin M, W j :=
            Finset.prod_nonneg fun j _ => le_trans zero_le_one (hW1 j)
          positivity
    _ = (2 : ℝ) ^ M * ((M : ℝ) ^ ((M : ℝ) / 2)) * B_A ^ M *
          (Real.rpow B_E ((M : ℝ) / 2)) * ∏ j : Fin M, W j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- Augmented lattice construction (Section 6.1): given a full discrete rank-`r` lattice `Λ`,
character `χ : Multiplicative Λ →* Eˣ`, embedding `σ : E →+* ℂ`, and vector `b ∈ Λ` with
`‖σ (χ b) - 1‖ ≤ 1 / 2`, produces the rank-`(r + 2)` lattice `Λ₀` with covolume `2 * π * V`,
minimum `≥ min c 1`, primitive vector `b₀` with `‖b‖ ≤ ‖b₀‖ ≤ ‖b‖ + π + 1`, character `ψ` with
`ψ b₀ = χ b` and `weilHeight (ψ s) ≤ C * ‖s‖`, and `ℝ`-linear map `f_lin : ℝ^(r+2) →ₗ[ℝ] ℂ`
satisfying `exp (f_lin s) = σ (ψ s)` on `Λ₀`, `‖f_lin x‖ ≤ (d₀ * C + 1) * ‖x‖`, and
`‖f_lin b₀‖ ≤ 2 * ‖σ (χ b) - 1‖`. -/
private lemma covolume_euclideanSpace_eq_det {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (bL : Module.Basis (Fin n) ℤ L) :
    ZLattice.covolume L volume =
      |(Matrix.of fun (i j : Fin n) => (bL i : EuclideanSpace ℝ (Fin n)) j).det| := by
  let eL : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hf : MeasurePreserving eL volume volume := PiLp.volume_preserving_toLp (Fin n)
  rw [← ZLattice.covolume_comap L volume volume hf]
  let L_pi : Submodule ℤ (Fin n → ℝ) := ZLattice.comap ℝ L eL.toLinearMap
  let b_pi : Module.Basis (Fin n) ℤ L_pi := bL.ofZLatticeComap ℝ L eL.toLinearEquiv
  rw [ZLattice.covolume_eq_det L_pi b_pi]
  congr 2

private lemma det_augmented_matrix {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (θv : Fin r → ℝ) :
    (Matrix.of fun (i j : Fin (r + 2)) =>
      if hi : i.1 < r then
        if hj : j.1 < r then M ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if j.1 = r then θv ⟨i.1, hi⟩
        else 0
      else if i.1 = r then
        if j.1 = r then 2 * Real.pi else 0
      else
        if j.1 < r then 0 else if j.1 = r then 0 else (1 : ℝ)).det =
      2 * Real.pi * M.det := by
  let A1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun (i j : Fin (r + 1)) =>
      if hi : i.1 < r then
        if hj : j.1 < r then M ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else θv ⟨i.1, hi⟩
      else
        if j.1 = r then 2 * Real.pi else 0
  let A2 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
    Matrix.of fun (i j : Fin (r + 2)) =>
      if hi : i.1 < r then
        if hj : j.1 < r then M ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if j.1 = r then θv ⟨i.1, hi⟩
        else 0
      else if i.1 = r then
        if j.1 = r then 2 * Real.pi else 0
      else
        if j.1 < r then 0 else if j.1 = r then 0 else (1 : ℝ)
  have hstep2 : A2.det = A1.det := by
    rw [Matrix.det_succ_row A2 (Fin.last (r + 1))]
    have hlast_only : ∀ j : Fin (r + 2),
        A2 (Fin.last (r + 1)) j = if j = Fin.last (r + 1) then 1 else 0 := by
      intro j
      change (if h : (r + 1) < r then _ else if r + 1 = r then _ else
        if j.1 < r then 0 else if j.1 = r then 0 else (1 : ℝ)) = _
      rw [dif_neg (by omega), if_neg (by omega)]
      by_cases hj_last : j = Fin.last (r + 1)
      · rw [if_pos hj_last, hj_last]
        simp [Fin.last, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega]
      · rw [if_neg hj_last]
        have hj_lt : j.1 < r + 1 := by
          have := j.isLt
          have hne : j.1 ≠ r + 1 := fun h => hj_last (Fin.ext h)
          omega
        by_cases hjr : j.1 < r
        · simp [hjr]
        · have hj_eq : j.1 = r := by omega
          simp [hjr, hj_eq]
    rw [Finset.sum_eq_single (Fin.last (r + 1))]
    · rw [hlast_only (Fin.last (r + 1)), if_pos rfl]
      have hsign : (-1 : ℝ) ^ ((Fin.last (r + 1) : ℕ) + (Fin.last (r + 1) : ℕ)) = 1 := by
        have heven : Even ((r + 1) + (r + 1)) := ⟨r + 1, rfl⟩
        simpa [Fin.last] using heven.neg_one_pow
      rw [hsign, one_mul, one_mul]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.coe_castSucc, A2, A1,
        Matrix.of_apply]
      by_cases hi : i.1 < r
      · rw [dif_pos hi, dif_pos hi]
        by_cases hj : j.1 < r
        · rw [dif_pos hj, dif_pos hj]
        · rw [dif_neg hj, dif_neg hj]
          have hj_eq : j.1 = r := by have := j.isLt; omega
          rw [if_pos hj_eq]
      · rw [dif_neg hi, dif_neg hi]
        have hi_eq : i.1 = r := by have := i.isLt; omega
        rw [if_pos hi_eq]
    · intro j _ hj_ne
      rw [hlast_only j, if_neg hj_ne, mul_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hstep1 : A1.det = 2 * Real.pi * M.det := by
    rw [Matrix.det_succ_row A1 (Fin.last r)]
    have hlast_only : ∀ j : Fin (r + 1),
        A1 (Fin.last r) j = if j = Fin.last r then 2 * Real.pi else 0 := by
      intro j
      change (if hi : r < r then _ else if j.1 = r then 2 * Real.pi else 0) = _
      rw [dif_neg (by omega)]
      by_cases hj_last : j = Fin.last r
      · rw [if_pos hj_last, hj_last]; simp [Fin.last]
      · have hne : j.1 ≠ r := fun h => hj_last (Fin.ext h)
        rw [if_neg hne, if_neg hj_last]
    rw [Finset.sum_eq_single (Fin.last r)]
    · rw [hlast_only (Fin.last r), if_pos rfl]
      have hsign : (-1 : ℝ) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
        have heven : Even (r + r) := ⟨r, rfl⟩
        simpa [Fin.last] using heven.neg_one_pow
      rw [hsign, one_mul]
      congr 2
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.coe_castSucc, A1,
        Matrix.of_apply, i.isLt, j.isLt, ↓reduceDIte]
    · intro j _ hj_ne
      rw [hlast_only j, if_neg hj_ne, mul_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  exact hstep2.trans hstep1

private lemma exp_arg_mul_I_eq {z : ℂ} (hz : z ≠ 0) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
  have hexp_log_norm : Complex.exp (Real.log ‖z‖ : ℂ) = (‖z‖ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hnorm_pos]
  have hlog2 : Complex.exp ((Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I) = z := by
    have hEq : (Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I = Complex.log z := by
      rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im]
    rw [hEq, Complex.exp_log hz]
  rw [Complex.exp_add, hexp_log_norm] at hlog2
  exact eq_div_of_mul_eq hnorm_ne (by rw [mul_comm]; exact hlog2)

private lemma exists_int_two_pi_eq_of_exp_eq {α β : ℝ}
    (h : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) :
    ∃ k : ℤ, α - β = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have him := congr_arg Complex.im hk
  have h1 : ((α : ℂ) * Complex.I).im = α := by simp
  have h2 : ((β : ℂ) * Complex.I + (k : ℂ) * (2 * ↑Real.pi * Complex.I)).im =
      β + (k : ℝ) * (2 * Real.pi) := by
    have hcast : (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.add_im, hcast]
    simp
  linarith

private lemma exists_augmented_lattice
    {E : Type} [Field E] [NumberField E] {d₀ : ℕ} (hd₀_eq : Module.finrank ℚ E = d₀)
    (σ : E →+* ℂ) {r : ℕ} (hr : 1 ≤ r) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hmin : ∀ s : Λ, (s : EuclideanSpace ℝ (Fin r)) ≠ 0 → c ≤ ‖(s : EuclideanSpace ℝ (Fin r))‖)
    (χ : Multiplicative Λ →* Eˣ)
    (hχ : ∀ s : Λ, weilHeight (χ (Multiplicative.ofAdd s) : E) ≤
      C * ‖(s : EuclideanSpace ℝ (Fin r))‖)
    (b : Λ) (hb_near : ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖ ≤ 1 / 2) :
    ∃ (Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin (r + 2))))
      (_ : DiscreteTopology Λ₀) (_ : IsZLattice ℝ Λ₀)
      (b₀ : Λ₀)
      (ψ : Multiplicative Λ₀ →* Eˣ)
      (f_lin : EuclideanSpace ℝ (Fin (r + 2)) →ₗ[ℝ] ℂ),
      ZLattice.covolume Λ₀ volume = 2 * Real.pi * ZLattice.covolume Λ volume ∧
      (∀ s : Λ₀, (s : EuclideanSpace ℝ (Fin (r + 2))) ≠ 0 →
        min c 1 ≤ ‖(s : EuclideanSpace ℝ (Fin (r + 2)))‖) ∧
      IsPrimitiveVec Λ₀ b₀ ∧
      ‖(b : EuclideanSpace ℝ (Fin r))‖ ≤ ‖(b₀ : EuclideanSpace ℝ (Fin (r + 2)))‖ ∧
      ‖(b₀ : EuclideanSpace ℝ (Fin (r + 2)))‖ ≤
        ‖(b : EuclideanSpace ℝ (Fin r))‖ + Real.pi + 1 ∧
      ψ (Multiplicative.ofAdd b₀) = χ (Multiplicative.ofAdd b) ∧
      (∀ s : Λ₀, weilHeight (ψ (Multiplicative.ofAdd s) : E) ≤
        C * ‖(s : EuclideanSpace ℝ (Fin (r + 2)))‖) ∧
      (∀ s : Λ₀, Complex.exp (f_lin (s : EuclideanSpace ℝ (Fin (r + 2)))) =
        σ (ψ (Multiplicative.ofAdd s) : E)) ∧
      (∀ x : EuclideanSpace ℝ (Fin (r + 2)),
        ‖f_lin x‖ ≤ ((d₀ : ℝ) * C + 1) * ‖x‖) ∧
      ‖f_lin (b₀ : EuclideanSpace ℝ (Fin (r + 2)))‖ ≤
        2 * ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖ := by
  classical
  -- Choose a `ℤ`-basis of `Λ` indexed by `Fin r`.
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let b_raw := Module.Free.chooseBasis ℤ Λ
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = r := by
    have h1 := Module.finrank_eq_card_basis (b_raw.ofZLatticeBasis ℝ Λ)
    rw [finrank_euclideanSpace, Fintype.card_fin] at h1
    exact h1.symm
  let eIdx : Fin r ≃ Module.Free.ChooseBasisIndex ℤ Λ :=
    (Fintype.equivFinOfCardEq hcard_idx).symm.trans (Equiv.refl _) |>.symm.symm
  let bΛ : Module.Basis (Fin r) ℤ Λ := b_raw.reindex (Fintype.equivFinOfCardEq hcard_idx)
  let bℝ : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) := bΛ.ofZLatticeBasis ℝ Λ
  -- Helper: `σ (χ s) ≠ 0` for every `s : Λ`.
  have hσχ_ne : ∀ s : Λ, σ (χ (Multiplicative.ofAdd s) : E) ≠ 0 := by
    intro s
    exact map_ne_zero_of_mem_nonZeroDivisors σ σ.injective
      (mem_nonZeroDivisors_of_ne_zero (Units.ne_zero _))
  let θ_bas : Fin r → ℝ := fun i =>
    Complex.arg (σ (χ (Multiplicative.ofAdd (bΛ i)) : E))
  -- Construct `R = r + 2` vectors in `EuclideanSpace ℝ (Fin (r + 2))`.
  let vAug : Fin (r + 2) → EuclideanSpace ℝ (Fin (r + 2)) := fun i =>
    if hi : i.1 < r then augVec (bΛ ⟨i.1, hi⟩ : EuclideanSpace ℝ (Fin r)) (θ_bas ⟨i.1, hi⟩) 0
    else if i.1 = r then augVec 0 (2 * Real.pi) 0
    else augVec 0 0 1
  -- Show `vAug` is `ℝ`-linearly independent, hence a `Basis` of `EuclideanSpace ℝ (Fin (r + 2))`.
  have hvAug_li : LinearIndependent ℝ vAug := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- First project via `augFst` to get `g i = 0` for `i < r`.
    have hfst : augFst (∑ i : Fin (r + 2), g i • vAug i) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at hfst
    have hfst_sum : ∑ i : Fin r, g ⟨i.1, by omega⟩ • (bℝ i) = 0 := by
      have hsplit : ∀ (f : Fin (r + 2) → EuclideanSpace ℝ (Fin r)),
          ∑ i : Fin (r + 2), f i =
            (∑ i : Fin r, f ⟨i.1, by omega⟩) + f ⟨r, by omega⟩ + f ⟨r + 1, by omega⟩ := by
        intro f
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        congr 2
      rw [hsplit] at hfst
      have hr_zero : augFst (g ⟨r, by omega⟩ • vAug ⟨r, by omega⟩) = 0 := by
        rw [map_smul]
        have hv : vAug ⟨r, by omega⟩ = augVec 0 (2 * Real.pi) 0 := by
          simp [vAug]
        rw [hv, augFst_augVec, smul_zero]
      have hr1_zero : augFst (g ⟨r + 1, by omega⟩ • vAug ⟨r + 1, by omega⟩) = 0 := by
        rw [map_smul]
        have hv : vAug ⟨r + 1, by omega⟩ = augVec 0 0 1 := by
          simp [vAug, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega]
        rw [hv, augFst_augVec, smul_zero]
      rw [hr_zero, hr1_zero, add_zero, add_zero] at hfst
      convert hfst using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hv : vAug ⟨i.1, by omega⟩ = augVec (bΛ i : EuclideanSpace ℝ (Fin r)) (θ_bas i) 0 := by
        simp [vAug, i.isLt]
      have hb_eq : bℝ i = (bΛ i : EuclideanSpace ℝ (Fin r)) := by simp [bℝ]
      rw [hv, augFst_augVec, hb_eq]
    have hg_lt : ∀ i : Fin r, g ⟨i.1, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bℝ.linearIndependent _ hfst_sum
    -- Next project via `augLast` to get `g ⟨r + 1, _⟩ = 0`.
    have hlast : augLast (∑ i : Fin (r + 2), g i • vAug i) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at hlast
    have hg_last : g ⟨r + 1, by omega⟩ = 0 := by
      have hsplit : ∀ (f : Fin (r + 2) → ℝ),
          ∑ i : Fin (r + 2), f i =
            (∑ i : Fin r, f ⟨i.1, by omega⟩) + f ⟨r, by omega⟩ + f ⟨r + 1, by omega⟩ := by
        intro f
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        congr 2
      rw [hsplit] at hlast
      have h1 : ∑ i : Fin r, augLast (g ⟨i.1, by omega⟩ • vAug ⟨i.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hg_lt i, zero_smul, map_zero]
      have h2 : augLast (g ⟨r, by omega⟩ • vAug ⟨r, by omega⟩) = 0 := by
        rw [map_smul]
        have hv : vAug ⟨r, by omega⟩ = augVec 0 (2 * Real.pi) 0 := by simp [vAug]
        rw [hv, augLast_augVec, smul_zero]
      have h3 : augLast (g ⟨r + 1, by omega⟩ • vAug ⟨r + 1, by omega⟩) = g ⟨r + 1, by omega⟩ := by
        rw [map_smul]
        have hv : vAug ⟨r + 1, by omega⟩ = augVec 0 0 1 := by
          simp [vAug, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega]
        rw [hv, augLast_augVec, smul_eq_mul, mul_one]
      linarith
    -- Finally project via `augTheta` to get `g ⟨r, _⟩ = 0`.
    have htheta : augTheta (∑ i : Fin (r + 2), g i • vAug i) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at htheta
    have hg_r : g ⟨r, by omega⟩ = 0 := by
      have hsplit : ∀ (f : Fin (r + 2) → ℝ),
          ∑ i : Fin (r + 2), f i =
            (∑ i : Fin r, f ⟨i.1, by omega⟩) + f ⟨r, by omega⟩ + f ⟨r + 1, by omega⟩ := by
        intro f
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        congr 2
      rw [hsplit] at htheta
      have h1 : ∑ i : Fin r, augTheta (g ⟨i.1, by omega⟩ • vAug ⟨i.1, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hg_lt i, zero_smul, map_zero]
      have h2 : augTheta (g ⟨r, by omega⟩ • vAug ⟨r, by omega⟩) =
          g ⟨r, by omega⟩ * (2 * Real.pi) := by
        rw [map_smul]
        have hv : vAug ⟨r, by omega⟩ = augVec 0 (2 * Real.pi) 0 := by simp [vAug]
        rw [hv, augTheta_augVec, smul_eq_mul]
      have h3 : augTheta (g ⟨r + 1, by omega⟩ • vAug ⟨r + 1, by omega⟩) = 0 := by
        rw [hg_last, zero_smul, map_zero]
      have hmul0 : g ⟨r, by omega⟩ * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right (by positivity)
    intro i
    by_cases h1 : i.1 < r
    · have hi : i = ⟨i.1, by omega⟩ := Fin.ext rfl
      rw [hi]; exact hg_lt ⟨i.1, h1⟩
    · by_cases h2 : i.1 = r
      · have hi : i = ⟨r, by omega⟩ := Fin.ext h2
        rw [hi]; exact hg_r
      · have hi3 : i.1 = r + 1 := by have := i.isLt; omega
        have hi : i = ⟨r + 1, by omega⟩ := Fin.ext hi3
        rw [hi]; exact hg_last
  let bAugℝ : Module.Basis (Fin (r + 2)) ℝ (EuclideanSpace ℝ (Fin (r + 2))) :=
    basisOfLinearIndependentOfCardEqFinrank hvAug_li (by simp)
  have hbAugℝ_apply : ∀ i, bAugℝ i = vAug i := by
    intro i; simp [bAugℝ]
  let Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin (r + 2))) :=
    Submodule.span ℤ (Set.range bAugℝ)
  haveI : DiscreteTopology Λ₀ := inferInstance
  haveI : IsZLattice ℝ Λ₀ := by
    refine ⟨?_⟩
    rw [Submodule.span_span_of_tower]
    exact bAugℝ.span_eq
  -- Explicit characterization of membership in `Λ₀`:
  -- `x ∈ Λ₀ ↔ augFst x ∈ Λ ∧ (∃ m : ℤ, augLast x = m) ∧ Complex.exp (augTheta x * I) = ...`
  have hmem_Λ₀ : ∀ x : EuclideanSpace ℝ (Fin (r + 2)),
      x ∈ Λ₀ ↔
        ∃ (s : Λ) (m : ℤ),
          augFst x = (s : EuclideanSpace ℝ (Fin r)) ∧
          augLast x = (m : ℝ) ∧
          Complex.exp ((augTheta x : ℂ) * Complex.I) =
            σ (χ (Multiplicative.ofAdd s) : E) /
              (‖σ (χ (Multiplicative.ofAdd s) : E)‖ : ℂ) := by
    intro x
    rw [bAugℝ.mem_span_iff_repr_mem ℤ]
    constructor
    · intro hrepr
      choose c hc using hrepr
      have hx_sum : x = ∑ i : Fin (r + 2), (c i : ℝ) • vAug i := by
        conv_lhs => rw [← bAugℝ.sum_repr x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hc i, hbAugℝ_apply]
        simp
      have hsplit : ∀ {M : Type} [AddCommMonoid M] (f : Fin (r + 2) → M),
          ∑ i : Fin (r + 2), f i =
            (∑ i : Fin r, f ⟨i.1, by omega⟩) + f ⟨r, by omega⟩ + f ⟨r + 1, by omega⟩ := by
        intro M _ f
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        congr 2
      let s : Λ := ∑ i : Fin r, c ⟨i.1, by omega⟩ • bΛ i
      refine ⟨s, c ⟨r + 1, by omega⟩, ?_, ?_, ?_⟩
      · rw [hx_sum, map_sum, hsplit]
        have hr0 : augFst ((c ⟨r, by omega⟩ : ℝ) • vAug ⟨r, by omega⟩) = 0 := by
          rw [map_smul]; simp [vAug, augFst_augVec]
        have hr10 : augFst ((c ⟨r + 1, by omega⟩ : ℝ) • vAug ⟨r + 1, by omega⟩) = 0 := by
          rw [map_smul]
          simp [vAug, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega, augFst_augVec]
        rw [hr0, hr10, add_zero, add_zero]
        simp only [s, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        have hv : vAug ⟨i.1, by omega⟩ = augVec (bΛ i : EuclideanSpace ℝ (Fin r)) (θ_bas i) 0 := by
          simp [vAug, i.isLt]
        rw [hv, augFst_augVec, Int.cast_smul_eq_zsmul]
      · rw [hx_sum, map_sum, hsplit]
        have h1 : ∑ i : Fin r, augLast ((c ⟨i.1, by omega⟩ : ℝ) • vAug ⟨i.1, by omega⟩) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul]
          have hv : vAug ⟨i.1, by omega⟩ =
              augVec (bΛ i : EuclideanSpace ℝ (Fin r)) (θ_bas i) 0 := by
            simp [vAug, i.isLt]
          rw [hv, augLast_augVec, smul_zero]
        have h2 : augLast ((c ⟨r, by omega⟩ : ℝ) • vAug ⟨r, by omega⟩) = 0 := by
          rw [map_smul]; simp [vAug, augLast_augVec]
        have h3 : augLast ((c ⟨r + 1, by omega⟩ : ℝ) • vAug ⟨r + 1, by omega⟩) =
            (c ⟨r + 1, by omega⟩ : ℝ) := by
          rw [map_smul]
          simp [vAug, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega, augLast_augVec]
        linarith
      · have hθ_eq : augTheta x =
            (∑ i : Fin r, (c ⟨i.1, by omega⟩ : ℝ) * θ_bas i) +
              (c ⟨r, by omega⟩ : ℝ) * (2 * Real.pi) := by
          rw [hx_sum, map_sum, hsplit]
          have h3 : augTheta ((c ⟨r + 1, by omega⟩ : ℝ) • vAug ⟨r + 1, by omega⟩) = 0 := by
            rw [map_smul]
            simp [vAug, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega, augTheta_augVec]
          have h2 : augTheta ((c ⟨r, by omega⟩ : ℝ) • vAug ⟨r, by omega⟩) =
              (c ⟨r, by omega⟩ : ℝ) * (2 * Real.pi) := by
            rw [map_smul]; simp [vAug, augTheta_augVec]
          have h1 : ∑ i : Fin r, augTheta ((c ⟨i.1, by omega⟩ : ℝ) • vAug ⟨i.1, by omega⟩) =
              ∑ i : Fin r, (c ⟨i.1, by omega⟩ : ℝ) * θ_bas i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul]
            have hv : vAug ⟨i.1, by omega⟩ =
                augVec (bΛ i : EuclideanSpace ℝ (Fin r)) (θ_bas i) 0 := by
              simp [vAug, i.isLt]
            rw [hv, augTheta_augVec, smul_eq_mul]
          linarith
        rw [hθ_eq]
        push_cast
        rw [add_mul, Complex.exp_add]
        have hper : Complex.exp ((c ⟨r, by omega⟩ : ℂ) * (2 * ↑Real.pi) * Complex.I) = 1 := by
          have hrew : (c ⟨r, by omega⟩ : ℂ) * (2 * ↑Real.pi) * Complex.I =
              (c ⟨r, by omega⟩ : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
          rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
        rw [hper, mul_one, Finset.sum_mul, Complex.exp_sum]
        have hunit_hom : ∀ (t : Λ),
            σ (χ (Multiplicative.ofAdd t) : E) / (‖σ (χ (Multiplicative.ofAdd t) : E)‖ : ℂ) =
              ∏ i : Fin r,
                (σ (χ (Multiplicative.ofAdd (bΛ i)) : E) /
                  (‖σ (χ (Multiplicative.ofAdd (bΛ i)) : E)‖ : ℂ)) ^ (bΛ.repr t i) := by
          intro t
          let uHom : Multiplicative Λ →* ℂˣ :=
            { toFun := fun w =>
                Units.mk0 (σ (χ w : E) / (‖σ (χ w : E)‖ : ℂ)) (by
                  have hne : σ (χ w : E) ≠ 0 := hσχ_ne (Multiplicative.toAdd w)
                  exact div_ne_zero hne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)))
              map_one' := by
                ext; simp
              map_mul' := fun w₁ w₂ => by
                ext
                simp only [Units.val_mul, Units.val_mk0, map_mul, Units.val_mul,
                  Complex.norm_mul, Complex.ofReal_mul]
                ring }
          have ht_sum : t = ∑ i : Fin r, (bΛ.repr t i) • bΛ i := (bΛ.sum_repr t).symm
          have hm : Multiplicative.ofAdd t =
              ∏ i : Fin r, (Multiplicative.ofAdd (bΛ i)) ^ (bΛ.repr t i) := by
            conv_lhs => rw [ht_sum]
            rw [ofAdd_sum]
            refine Finset.prod_congr rfl fun i _ => ?_
            rfl
          have hu := congr_arg (fun u : ℂˣ => (u : ℂ)) (congr_arg uHom hm)
          change (uHom (Multiplicative.ofAdd t) : ℂ) = _
          rw [hu]
          simp only [Units.coe_prod, map_prod, map_zpow, Units.val_zpow_eq_zpow_val, uHom,
            MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
        have hs_repr : ∀ i : Fin r, bΛ.repr s i = c ⟨i.1, by omega⟩ := by
          intro i
          have hfin_apply : ∀ (S : Finset (Fin r)) (f : Fin r → (Fin r →₀ ℤ)) (a : Fin r),
              (∑ j ∈ S, f j) a = ∑ j ∈ S, f j a := by
            intro S f a
            induction S using Finset.induction_on with
            | empty => simp
            | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
          simp only [s, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.smul_single,
            smul_eq_mul, mul_one]
          rw [hfin_apply]
          simp [Finsupp.single_apply]
        rw [hunit_hom s]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hs_repr i]
        have hbase : Complex.exp ((θ_bas i : ℂ) * Complex.I) =
            σ (χ (Multiplicative.ofAdd (bΛ i)) : E) /
              (‖σ (χ (Multiplicative.ofAdd (bΛ i)) : E)‖ : ℂ) :=
          exp_arg_mul_I_eq (hσχ_ne (bΛ i))
        rw [← hbase, ← Complex.exp_int_mul]
        congr 1
        ring
    · rintro ⟨s, m, hfst, hlast, hexp⟩
      -- Decompose `s = ∑ i, a_i • bΛ i`, then `augTheta x - ∑ a_i θ_bas i` is `k * (2π)`.
      let a : Fin r → ℤ := bΛ.repr s
      have hs_eq : s = ∑ i : Fin r, a i • bΛ i := (bΛ.sum_repr s).symm
      have hexp_sum : Complex.exp (((∑ i : Fin r, (a i : ℝ) * θ_bas i : ℝ) : ℂ) * Complex.I) =
          σ (χ (Multiplicative.ofAdd s) : E) /
            (‖σ (χ (Multiplicative.ofAdd s) : E)‖ : ℂ) := by
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
        let uHom : Multiplicative Λ →* ℂˣ :=
          { toFun := fun w =>
              Units.mk0 (σ (χ w : E) / (‖σ (χ w : E)‖ : ℂ)) (by
                have hne : σ (χ w : E) ≠ 0 := hσχ_ne (Multiplicative.toAdd w)
                exact div_ne_zero hne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)))
            map_one' := by ext; simp
            map_mul' := fun w₁ w₂ => by
              ext
              simp only [Units.val_mul, Units.val_mk0, map_mul, Units.val_mul,
                Complex.norm_mul, Complex.ofReal_mul]
              ring }
        have hm : Multiplicative.ofAdd s =
            ∏ i : Fin r, (Multiplicative.ofAdd (bΛ i)) ^ (a i) := by
          conv_lhs => rw [hs_eq]
          rw [ofAdd_sum]
          rfl
        have hu := congr_arg (fun u : ℂˣ => (u : ℂ)) (congr_arg uHom hm)
        change _ = (uHom (Multiplicative.ofAdd s) : ℂ)
        rw [hu]
        simp only [Units.coe_prod, map_prod, map_zpow, Units.val_zpow_eq_zpow_val, uHom,
          MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← exp_arg_mul_I_eq (hσχ_ne (bΛ i)), ← Complex.exp_int_mul]
        congr 1; ring
      rcases exists_int_two_pi_eq_of_exp_eq (hexp.trans hexp_sum.symm) with ⟨k, hk⟩
      let c : Fin (r + 2) → ℤ := fun i =>
        if hi : i.1 < r then a ⟨i.1, hi⟩
        else if i.1 = r then k
        else m
      have hx_eq : x = ∑ i : Fin (r + 2), (c i : ℝ) • bAugℝ i := by
        have hsplit : ∀ {M : Type} [AddCommMonoid M] (f : Fin (r + 2) → M),
            ∑ i : Fin (r + 2), f i =
              (∑ i : Fin r, f ⟨i.1, by omega⟩) + f ⟨r, by omega⟩ + f ⟨r + 1, by omega⟩ := by
          intro M _ f
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          congr 2
        let rhs := ∑ i : Fin (r + 2), (c i : ℝ) • bAugℝ i
        change x = rhs
        rw [← augVec_eq_self x, ← augVec_eq_self rhs]
        congr 1
        · rw [hfst]
          simp only [rhs, map_sum, hbAugℝ_apply]
          rw [hsplit]
          have hr0 : augFst ((c ⟨r, by omega⟩ : ℝ) • vAug ⟨r, by omega⟩) = 0 := by
            rw [map_smul]; simp [vAug, augFst_augVec]
          have hr10 : augFst ((c ⟨r + 1, by omega⟩ : ℝ) • vAug ⟨r + 1, by omega⟩) = 0 := by
            rw [map_smul]
            simp [vAug, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega, augFst_augVec]
          rw [hr0, hr10, add_zero, add_zero]
          conv_lhs => rw [hs_eq]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          have hv : vAug ⟨i.1, by omega⟩ =
              augVec (bΛ i : EuclideanSpace ℝ (Fin r)) (θ_bas i) 0 := by
            simp [vAug, i.isLt]
          have hc_i : c ⟨i.1, by omega⟩ = a i := by simp [c, i.isLt]
          rw [hv, hc_i, augFst_augVec, Int.cast_smul_eq_zsmul]
        · simp only [rhs, map_sum, hbAugℝ_apply]
          rw [hsplit]
          have h3 : augTheta ((c ⟨r + 1, by omega⟩ : ℝ) • vAug ⟨r + 1, by omega⟩) = 0 := by
            rw [map_smul]
            simp [vAug, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega, augTheta_augVec]
          have h2 : augTheta ((c ⟨r, by omega⟩ : ℝ) • vAug ⟨r, by omega⟩) =
              (k : ℝ) * (2 * Real.pi) := by
            rw [map_smul]; simp [vAug, c, augTheta_augVec]
          have h1 : ∑ i : Fin r, augTheta ((c ⟨i.1, by omega⟩ : ℝ) • vAug ⟨i.1, by omega⟩) =
              ∑ i : Fin r, (a i : ℝ) * θ_bas i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul]
            have hv : vAug ⟨i.1, by omega⟩ =
                augVec (bΛ i : EuclideanSpace ℝ (Fin r)) (θ_bas i) 0 := by
              simp [vAug, i.isLt]
            have hc_i : c ⟨i.1, by omega⟩ = a i := by simp [c, i.isLt]
            rw [hv, hc_i, augTheta_augVec, smul_eq_mul]
          linarith
        · rw [hlast]
          simp only [rhs, map_sum, hbAugℝ_apply]
          rw [hsplit]
          have h1 : ∑ i : Fin r, augLast ((c ⟨i.1, by omega⟩ : ℝ) • vAug ⟨i.1, by omega⟩) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [map_smul]
            have hv : vAug ⟨i.1, by omega⟩ =
                augVec (bΛ i : EuclideanSpace ℝ (Fin r)) (θ_bas i) 0 := by
              simp [vAug, i.isLt]
            rw [hv, augLast_augVec, smul_zero]
          have h2 : augLast ((c ⟨r, by omega⟩ : ℝ) • vAug ⟨r, by omega⟩) = 0 := by
            rw [map_smul]; simp [vAug, augLast_augVec]
          have h3 : augLast ((c ⟨r + 1, by omega⟩ : ℝ) • vAug ⟨r + 1, by omega⟩) = (m : ℝ) := by
            rw [map_smul]
            simp [vAug, c, show ¬(r + 1 < r) by omega, show ¬(r + 1 = r) by omega, augLast_augVec]
          linarith
      intro i
      refine ⟨c i, ?_⟩
      have hfin_apply : ∀ (S : Finset (Fin (r + 2))) (f : Fin (r + 2) → (Fin (r + 2) →₀ ℝ))
          (a : Fin (r + 2)), (∑ j ∈ S, f j) a = ∑ j ∈ S, f j a := by
        intro S f a
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
      rw [hx_eq, map_sum]
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hfin_apply]
      simp [Finsupp.single_apply]
  -- Construct `ℤ`-basis `bΛ₀` of `Λ₀`.
  have hvAug_li_Z : LinearIndependent ℤ bAugℝ := bAugℝ.linearIndependent.restrict_scalars' ℤ
  let bΛ₀ : Module.Basis (Fin (r + 2)) ℤ Λ₀ := Module.Basis.span hvAug_li_Z
  -- Covolume of `Λ₀`:
  have hcovol : ZLattice.covolume Λ₀ volume = 2 * Real.pi * ZLattice.covolume Λ volume := by
    rw [covolume_euclideanSpace_eq_det Λ₀ bΛ₀, covolume_euclideanSpace_eq_det Λ bΛ]
    let MΛ : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun (i j : Fin r) => (bΛ i : EuclideanSpace ℝ (Fin r)) j
    have hmat_eq :
        (Matrix.of fun (i j : Fin (r + 2)) =>
          (bΛ₀ i : EuclideanSpace ℝ (Fin (r + 2))) j) =
        (Matrix.of fun (i j : Fin (r + 2)) =>
          if hi : i.1 < r then
            if hj : j.1 < r then MΛ ⟨i.1, hi⟩ ⟨j.1, hj⟩
            else if j.1 = r then θ_bas ⟨i.1, hi⟩
            else 0
          else if i.1 = r then
            if j.1 = r then 2 * Real.pi else 0
          else
            if j.1 < r then 0 else if j.1 = r then 0 else (1 : ℝ)) := by
      ext i j
      have hcoe : (bΛ₀ i : EuclideanSpace ℝ (Fin (r + 2))) = vAug i := by
        rw [Module.Basis.coe_span_apply, hbAugℝ_apply]
      rw [Matrix.of_apply, Matrix.of_apply, hcoe]
      by_cases hi : i.1 < r
      · simp only [vAug, hi, ↓reduceDIte, augVec, MΛ, Matrix.of_apply]
      · by_cases hi_r : i.1 = r
        · simp only [vAug, hi, ↓reduceDIte, hi_r, ↓reduceIte, augVec]
          by_cases hj : j.1 < r
          · have hjr : j.1 ≠ r := by omega
            simp [hj, hjr]
          · simp [hj]
        · simp only [vAug, hi, ↓reduceDIte, hi_r, ↓reduceIte, augVec]
          by_cases hj : j.1 < r <;> simp [hj]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    rw [hmat_eq, det_augmented_matrix MΛ θ_bas, abs_mul, abs_of_pos h2pi_pos]
  -- Minimum of `Λ₀`:
  have hmin₀ : ∀ s : Λ₀, (s : EuclideanSpace ℝ (Fin (r + 2))) ≠ 0 →
      min c 1 ≤ ‖(s : EuclideanSpace ℝ (Fin (r + 2)))‖ := by
    intro s hs_ne
    rcases (hmem_Λ₀ s.1).mp s.2 with ⟨s₁, m, hfst, hlast, hexp⟩
    by_cases hs₁ : (s₁ : EuclideanSpace ℝ (Fin r)) ≠ 0
    · calc min c 1 ≤ c := min_le_left c 1
        _ ≤ ‖(s₁ : EuclideanSpace ℝ (Fin r))‖ := hmin s₁ hs₁
        _ = ‖augFst s.1‖ := by rw [hfst]
        _ ≤ ‖(s : EuclideanSpace ℝ (Fin (r + 2)))‖ := norm_augFst_le s.1
    · push_neg at hs₁
      by_cases hm : m ≠ 0
      · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
          have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := Int.cast_le.mpr h1
          simpa [Int.cast_abs] using h2
        calc min c 1 ≤ 1 := min_le_right c 1
          _ ≤ |(m : ℝ)| := hm1
          _ = |augLast s.1| := by rw [hlast]
          _ ≤ ‖(s : EuclideanSpace ℝ (Fin (r + 2)))‖ := abs_augLast_le s.1
      · push_neg at hm
        -- Then `s₁ = 0` and `m = 0`, so `exp(θ I) = 1`, hence `θ = k * 2π` with `k ≠ 0`!
        have hs₁_sub : s₁ = 0 := Subtype.ext hs₁
        rw [hs₁_sub] at hexp
        have hexp1 : Complex.exp ((augTheta s.1 : ℂ) * Complex.I) = 1 := by
          simpa using hexp
        have hexp0 : Complex.exp ((0 : ℂ) * Complex.I) = 1 := by simp
        rcases exists_int_two_pi_eq_of_exp_eq (hexp1.trans hexp0.symm) with ⟨k, hk⟩
        have hk_ne : k ≠ 0 := by
          intro hk0
          apply hs_ne
          rw [← augVec_eq_self s.1, hfst, hs₁, hlast, hm, Int.cast_zero]
          have hθ0 : augTheta s.1 = 0 := by simp [hk0] at hk; linarith
          rw [hθ0, augVec_zero]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
          have h2 : ((1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := Int.cast_le.mpr h1
          simpa [Int.cast_abs] using h2
        have hθ_ge : 1 ≤ |augTheta s.1| := by
          have hθ_eq : augTheta s.1 = (k : ℝ) * (2 * Real.pi) := by linarith
          have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
          rw [hθ_eq, abs_mul, abs_of_pos h2pi_pos]
          have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
          nlinarith
        calc min c 1 ≤ 1 := min_le_right c 1
          _ ≤ |augTheta s.1| := hθ_ge
          _ ≤ ‖(s : EuclideanSpace ℝ (Fin (r + 2)))‖ := abs_augTheta_le s.1
  -- Define `b₀ = (b, θ₀, 1) ∈ Λ₀` where `θ₀ = (Complex.log (σ (χ b))).im`.
  let zb : ℂ := σ (χ (Multiplicative.ofAdd b) : E)
  obtain ⟨hzb_exp, hzb_im, hzb_log_norm⟩ := complex_log_near_one hb_near
  let θ₀ : ℝ := (Complex.log zb).im
  have hb₀_mem : augVec (b : EuclideanSpace ℝ (Fin r)) θ₀ 1 ∈ Λ₀ := by
    rw [hmem_Λ₀]
    refine ⟨b, 1, augFst_augVec _ _ _, by simp [augLast_augVec], ?_⟩
    rw [augTheta_augVec]
    have hθ₀_arg : θ₀ = Complex.arg zb := Complex.log_im zb
    rw [hθ₀_arg]
    exact exp_arg_mul_I_eq (hσχ_ne b)
  let b₀ : Λ₀ := ⟨augVec (b : EuclideanSpace ℝ (Fin r)) θ₀ 1, hb₀_mem⟩
  have hb₀_prim : IsPrimitiveVec Λ₀ b₀ := by
    refine ⟨?_, ?_⟩
    · intro h0
      have hlast0 : augLast (b₀ : EuclideanSpace ℝ (Fin (r + 2))) = 0 := by
        rw [h0, map_zero]
      have hlast1 : augLast (b₀ : EuclideanSpace ℝ (Fin (r + 2))) = 1 :=
        augLast_augVec _ _ _
      linarith
    · intro n w hnw
      rcases (hmem_Λ₀ w.1).mp w.2 with ⟨_, mw, _, hlast_w, _⟩
      have hlast_eq := congr_arg augLast (congr_arg Subtype.val hnw)
      simp only [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ,
        map_smul, smul_eq_mul, hlast_w] at hlast_eq
      rw [show augLast (b₀ : EuclideanSpace ℝ (Fin (r + 2))) = 1 from augLast_augVec _ _ _]
        at hlast_eq
      have hnm : n * mw = 1 := by exact_mod_cast hlast_eq
      exact isUnit_iff_exists_inv.mpr ⟨mw, hnm⟩
  have hb₀_norm_ge :
      ‖(b : EuclideanSpace ℝ (Fin r))‖ ≤ ‖(b₀ : EuclideanSpace ℝ (Fin (r + 2)))‖ := by
    simpa [b₀, augFst_augVec] using norm_augFst_le b₀.1
  have hb₀_norm_le :
      ‖(b₀ : EuclideanSpace ℝ (Fin (r + 2)))‖ ≤
        ‖(b : EuclideanSpace ℝ (Fin r))‖ + Real.pi + 1 := by
    calc ‖(b₀ : EuclideanSpace ℝ (Fin (r + 2)))‖
        ≤ ‖(b : EuclideanSpace ℝ (Fin r))‖ + |θ₀| + |(1 : ℝ)| := norm_augVec_le _ _ _
      _ ≤ ‖(b : EuclideanSpace ℝ (Fin r))‖ + Real.pi / 2 + 1 := by
          rw [abs_one]
          linarith [hzb_im]
      _ ≤ ‖(b : EuclideanSpace ℝ (Fin r))‖ + Real.pi + 1 := by
          linarith [Real.pi_pos]
  -- Projection `projΛ : Λ₀ →+ Λ` since `augFst s ∈ Λ` for every `s ∈ Λ₀`.
  have hproj_mem : ∀ s : Λ₀, augFst s.1 ∈ Λ := by
    intro s
    rcases (hmem_Λ₀ s.1).mp s.2 with ⟨s₁, _, hfst, _, _⟩
    rw [hfst]
    exact s₁.2
  let projΛ : Λ₀ →+ Λ :=
    { toFun := fun s => ⟨augFst s.1, hproj_mem s⟩
      map_zero' := by ext; simp
      map_add' := fun s₁ s₂ => by ext; simp }
  let ψ : Multiplicative Λ₀ →* Eˣ :=
    χ.comp (AddMonoidHom.toMultiplicative projΛ)
  have hψ_apply : ∀ s : Λ₀,
      ψ (Multiplicative.ofAdd s) = χ (Multiplicative.ofAdd ⟨augFst s.1, hproj_mem s⟩) :=
    fun _ => rfl
  have hψ_b₀ : ψ (Multiplicative.ofAdd b₀) = χ (Multiplicative.ofAdd b) := by
    rw [hψ_apply]
    congr 2
    ext
    simp [b₀, augFst_augVec]
  have hψ_height : ∀ s : Λ₀,
      weilHeight (ψ (Multiplicative.ofAdd s) : E) ≤
        C * ‖(s : EuclideanSpace ℝ (Fin (r + 2)))‖ := by
    intro s
    rw [hψ_apply]
    calc weilHeight (χ (Multiplicative.ofAdd ⟨augFst s.1, hproj_mem s⟩) : E)
        ≤ C * ‖augFst s.1‖ := hχ ⟨augFst s.1, hproj_mem s⟩
      _ ≤ C * ‖s.1‖ := mul_le_mul_of_nonneg_left (norm_augFst_le s.1) (le_of_lt hC)
  -- Construct `f_lin : EuclideanSpace ℝ (Fin (r + 2)) →ₗ[ℝ] ℂ`.
  -- First construct the real part `g_re : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ` such that
  -- `g_re s = Real.log ‖σ (χ s)‖` for all `s ∈ Λ`!
  -- Wait: for `‖g_re x‖ ≤ d₀ * C * ‖x‖`, can we get `(d₀ * C) * ‖x‖` for ALL `x ∈ ℝ^r`, not just `Λ`?
  -- YES! Because `Λ` is a lattice and `Real.log ‖σ (χ (N • s))‖ = N * Real.log ‖σ (χ s)‖`!
  -- By homogeneity + density of `ℚ • Λ` in `ℝ^r`! Let's prove that cleanly!
  let logNormHom : Λ →+ ℝ :=
    { toFun := fun s => Real.log ‖σ (χ (Multiplicative.ofAdd s) : E)‖
      map_zero' := by simp
      map_add' := fun s₁ s₂ => by
        have h1 := hσχ_ne s₁
        have h2 := hσχ_ne s₂
        rw [ofAdd_add, map_mul, Units.val_mul, map_mul, Complex.norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)] }
  let g_re : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ :=
    bℝ.constr ℝ (fun i => logNormHom (bΛ i))
  have hg_re_on_Λ : ∀ s : Λ, g_re (s : EuclideanSpace ℝ (Fin r)) = logNormHom s := by
    intro s
    have hs_eq : s = ∑ i : Fin r, (bΛ.repr s i) • bΛ i := (bΛ.sum_repr s).symm
    conv_lhs => rw [hs_eq]
    conv_rhs => rw [hs_eq]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hb_eq : (bΛ i : EuclideanSpace ℝ (Fin r)) = bℝ i := by
      simp [bℝ]
    rw [hb_eq, Module.Basis.constr_basis]
  have hg_re_bound_Λ : ∀ s : Λ,
      |g_re (s : EuclideanSpace ℝ (Fin r))| ≤ (d₀ : ℝ) * C * ‖(s : EuclideanSpace ℝ (Fin r))‖ := by
    intro s
    rw [hg_re_on_Λ]
    calc |Real.log ‖σ (χ (Multiplicative.ofAdd s) : E)‖|
        ≤ (Module.finrank ℚ E : ℝ) * weilHeight (χ (Multiplicative.ofAdd s) : E) :=
          abs_log_norm_embedding_le σ (Units.ne_zero _)
      _ = (d₀ : ℝ) * weilHeight (χ (Multiplicative.ofAdd s) : E) := by rw [hd₀_eq]
      _ ≤ (d₀ : ℝ) * (C * ‖(s : EuclideanSpace ℝ (Fin r))‖) :=
          mul_le_mul_of_nonneg_left (hχ s) (Nat.cast_nonneg d₀)
      _ = (d₀ : ℝ) * C * ‖(s : EuclideanSpace ℝ (Fin r))‖ := by ring
  -- Extend `|g_re x| ≤ d₀ * C * ‖x‖` from `Λ` to all `x ∈ ℝ^r` via rational approximation in `bℝ`!
  have hg_re_bound : ∀ x : EuclideanSpace ℝ (Fin r),
      |g_re x| ≤ (d₀ : ℝ) * C * ‖x‖ := by
    intro x
    by_contra hlt
    push_neg at hlt
    -- `g_re` and `norm` are continuous on finite-dimensional `EuclideanSpace ℝ (Fin r)`.
    let diffFn : EuclideanSpace ℝ (Fin r) → ℝ := fun y => |g_re y| - (d₀ : ℝ) * C * ‖y‖
    have hcont : Continuous diffFn :=
      (LinearMap.continuous_of_finiteDimensional g_re).abs.sub
        (continuous_const.mul continuous_norm)
    have hpos : 0 < diffFn x := sub_pos.mpr hlt
    -- Approximate `bℝ.repr x i` by rationals `q i` closely enough that `diffFn (∑ q i • bℝ i) > 0`.
    let mapCoord : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r) := fun u => ∑ i : Fin r, u i • bℝ i
    have hcont_coord : Continuous (diffFn ∘ mapCoord) := by
      refine hcont.comp ?_
      fun_prop
    have hx_coord : mapCoord (fun i => bℝ.repr x i) = x := bℝ.sum_repr x
    have hopen : IsOpen ((diffFn ∘ mapCoord) ⁻¹' Set.Ioi 0) :=
      isOpen_Ioi.preimage hcont_coord
    have hmem_open : (fun i : Fin r => bℝ.repr x i) ∈ (diffFn ∘ mapCoord) ⁻¹' Set.Ioi 0 := by
      change 0 < diffFn (mapCoord (fun i => bℝ.repr x i))
      rw [hx_coord]
      exact hpos
    rw [Metric.isOpen_iff] at hopen
    rcases hopen _ hmem_open with ⟨ε, hε, hball⟩
    have hrat : ∀ i : Fin r, ∃ q : ℚ, |(q : ℝ) - bℝ.repr x i| < ε / 2 := by
      intro i
      rcases exists_rat_btwn (show bℝ.repr x i - ε / 2 < bℝ.repr x i + ε / 2 by linarith) with
        ⟨q, hq1, hq2⟩
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hrat
    have hq_mem : (fun i : Fin r => (q i : ℝ)) ∈ Metric.ball (fun i => bℝ.repr x i) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      exact (hq i).trans (by linarith)
    have hq_pos : 0 < diffFn (mapCoord (fun i => (q i : ℝ))) := hball hq_mem
    -- Clear denominators of `q : Fin r → ℚ` with `D = ∏ i, (q i).den > 0`.
    let D : ℕ := ∏ i : Fin r, (q i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
    have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hDq_int : ∀ i : Fin r, ∃ m : ℤ, (D : ℝ) * (q i : ℝ) = (m : ℝ) := by
      intro i
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(q i).num * (k : ℤ), ?_⟩
      rw [hk, Rat.cast_def]
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      push_cast
      field_simp [hden_ne]
    choose m hm using hDq_int
    let sQ : Λ := ∑ i : Fin r, m i • bΛ i
    have hsQ_coe : (sQ : EuclideanSpace ℝ (Fin r)) =
        (D : ℝ) • mapCoord (fun i => (q i : ℝ)) := by
      simp only [sQ, Submodule.coe_sum, Submodule.coe_smul_of_tower, mapCoord, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb_eq : (bΛ i : EuclideanSpace ℝ (Fin r)) = bℝ i := by simp [bℝ]
      rw [hb_eq, smul_smul, ← Int.cast_smul_eq_zsmul ℝ, ← hm i]
    have hdiff_sQ : diffFn (sQ : EuclideanSpace ℝ (Fin r)) =
        (D : ℝ) * diffFn (mapCoord (fun i => (q i : ℝ))) := by
      simp only [diffFn, hsQ_coe, map_smul, smul_eq_mul, abs_mul,
        abs_of_pos hD_real_pos, norm_smul, Real.norm_eq_abs]
      ring
    have hle0 : diffFn (sQ : EuclideanSpace ℝ (Fin r)) ≤ 0 :=
      sub_nonpos.mpr (hg_re_bound_Λ sQ)
    nlinarith
  let f_lin : EuclideanSpace ℝ (Fin (r + 2)) →ₗ[ℝ] ℂ :=
    Complex.ofRealLI.toLinearMap.comp (g_re.comp augFst) +
      (LinearMap.id.smulRight Complex.I).comp (Complex.ofRealLI.toLinearMap.comp augTheta)
  have hf_lin_apply : ∀ x : EuclideanSpace ℝ (Fin (r + 2)),
      f_lin x = (g_re (augFst x) : ℂ) + (augTheta x : ℂ) * Complex.I := by
    intro x
    rfl
  have hf_lin_exp : ∀ s : Λ₀,
      Complex.exp (f_lin (s : EuclideanSpace ℝ (Fin (r + 2)))) =
        σ (ψ (Multiplicative.ofAdd s) : E) := by
    intro s
    rcases (hmem_Λ₀ s.1).mp s.2 with ⟨s₁, _, hfst, _, hexp⟩
    rw [hf_lin_apply, hfst, hg_re_on_Λ s₁, Complex.exp_add, hexp]
    have hψ_eq : ψ (Multiplicative.ofAdd s) = χ (Multiplicative.ofAdd s₁) := by
      rw [hψ_apply]
      congr 2
      exact Subtype.ext hfst
    rw [hψ_eq]
    have hne : σ (χ (Multiplicative.ofAdd s₁) : E) ≠ 0 := hσχ_ne s₁
    have hnorm_pos : 0 < ‖σ (χ (Multiplicative.ofAdd s₁) : E)‖ := norm_pos_iff.mpr hne
    have hexp_re : Complex.exp ((logNormHom s₁ : ℝ) : ℂ) =
        (‖σ (χ (Multiplicative.ofAdd s₁) : E)‖ : ℂ) := by
      change Complex.exp ((Real.log ‖σ (χ (Multiplicative.ofAdd s₁) : E)‖ : ℝ) : ℂ) = _
      rw [← Complex.ofReal_exp, Real.exp_log hnorm_pos]
    rw [hexp_re]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos))
  have hf_lin_norm : ∀ x : EuclideanSpace ℝ (Fin (r + 2)),
      ‖f_lin x‖ ≤ ((d₀ : ℝ) * C + 1) * ‖x‖ := by
    intro x
    rw [hf_lin_apply]
    calc ‖(g_re (augFst x) : ℂ) + (augTheta x : ℂ) * Complex.I‖
        ≤ ‖(g_re (augFst x) : ℂ)‖ + ‖(augTheta x : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |g_re (augFst x)| + |augTheta x| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one]
      _ ≤ (d₀ : ℝ) * C * ‖augFst x‖ + ‖x‖ :=
          add_le_add (hg_re_bound (augFst x)) (abs_augTheta_le x)
      _ ≤ (d₀ : ℝ) * C * ‖x‖ + ‖x‖ := by
          have h1 : (d₀ : ℝ) * C * ‖augFst x‖ ≤ (d₀ : ℝ) * C * ‖x‖ :=
            mul_le_mul_of_nonneg_left (norm_augFst_le x)
              (mul_nonneg (Nat.cast_nonneg d₀) (le_of_lt hC))
          linarith
      _ = ((d₀ : ℝ) * C + 1) * ‖x‖ := by ring
  have hf_lin_b₀ :
      ‖f_lin (b₀ : EuclideanSpace ℝ (Fin (r + 2)))‖ ≤
        2 * ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖ := by
    have hfb₀_eq : f_lin (b₀ : EuclideanSpace ℝ (Fin (r + 2))) = Complex.log zb := by
      rw [hf_lin_apply]
      change (g_re (augFst (augVec (b : EuclideanSpace ℝ (Fin r)) θ₀ 1)) : ℂ) +
        (augTheta (augVec (b : EuclideanSpace ℝ (Fin r)) θ₀ 1) : ℂ) * Complex.I = Complex.log zb
      rw [augFst_augVec, augTheta_augVec, hg_re_on_Λ b]
      change (Real.log ‖zb‖ : ℂ) + ((Complex.log zb).im : ℂ) * Complex.I = Complex.log zb
      rw [← Complex.log_re zb, Complex.re_add_im]
    rw [hfb₀_eq]
    exact hzb_log_norm
  exact ⟨Λ₀, inferInstance, inferInstance, b₀, ψ, f_lin, hcovol, hmin₀, hb₀_prim,
    hb₀_norm_ge, hb₀_norm_le, hψ_b₀, hψ_height, hf_lin_exp, hf_lin_norm, hf_lin_b₀⟩

private lemma covolume_eq_norm_of_rank_one_primitive
    {k : ℕ} (hk : k = 1)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b) :
    ZLattice.covolume Λ volume = ‖(b : EuclideanSpace ℝ (Fin k))‖ := by
  subst hk
  classical
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let bZ_raw := Module.Free.chooseBasis ℤ Λ
  let bR_raw := Module.Basis.ofZLatticeBasis ℝ Λ bZ_raw
  have hcard_raw : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = 1 := by
    have h1 := Module.finrank_eq_card_basis bR_raw
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
      simp [finrank_euclideanSpace]
    exact h1.symm.trans h2
  let e_idx : Fin 1 ≃ Module.Free.ChooseBasisIndex ℤ Λ := (Fintype.equivOfCardEq hcard_raw).symm
  let g : Λ := bZ_raw (e_idx 0)
  have hspan_g : ∀ x : Λ, ∃ m : ℤ, x = m • g := by
    intro x
    refine ⟨bZ_raw.repr x (e_idx 0), ?_⟩
    have hx := bZ_raw.sum_repr x
    have huniq : Finset.univ = ({e_idx 0} : Finset (Module.Free.ChooseBasisIndex ℤ Λ)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      have : e_idx.symm i = 0 := Subsingleton.elim _ _
      simpa using congr_arg e_idx this
    rw [huniq, Finset.sum_singleton] at hx
    exact hx.symm
  obtain ⟨nb, hnb⟩ := hspan_g b
  have hnb_unit : IsUnit nb := hb.2 nb g hnb.symm
  obtain ⟨u, hu⟩ := hnb_unit
  have hspan_b : Submodule.span ℤ (Set.range fun _ : Fin 1 => b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨m, rfl⟩ := hspan_g x
    have hgb : g = (u⁻¹ : ℤˣ).1 • b := by
      rw [hnb, smul_smul, ← hu]
      have : (u⁻¹ : ℤˣ).1 * (u : ℤˣ).1 = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [this, one_smul]
    rw [hgb, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hli_b : LinearIndependent ℤ (fun _ : Fin 1 => b) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Fin.sum_univ_one] at hf
    have hval : f 0 • (b : EuclideanSpace ℝ (Fin 1)) = 0 := congr_arg Subtype.val hf
    rw [← Int.cast_smul_eq_zsmul ℝ] at hval
    rcases smul_eq_zero.mp hval with h0 | hb0
    · exact_mod_cast h0
    · exact absurd hb0 hb.1
  let b_basis : Module.Basis (Fin 1) ℤ Λ := Module.Basis.mk hli_b hspan_b.ge
  rw [covolume_euclideanSpace_eq_det Λ b_basis, Matrix.det_fin_one]
  have hb0 : (b_basis 0 : EuclideanSpace ℝ (Fin 1)) = (b : EuclideanSpace ℝ (Fin 1)) := by
    simp [b_basis]
  simp only [Matrix.of_apply, hb0]
  have hnorm : ‖(b : EuclideanSpace ℝ (Fin 1))‖ = |(b : EuclideanSpace ℝ (Fin 1)) 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  exact hnorm.symm

private lemma complex_log_bound_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (le_of_lt hx)]; ring
  linarith

private lemma complex_log_div_self_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log (2 * x) / x ≤ 2 := by
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ hx0]
  have h1 : Real.log (2 * x) ≤ 2 * x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

private lemma complex_global_rhs_lt
    {k K J M_card : ℕ} (hk2 : 2 ≤ k) (hK_ge_k : k ≤ K) (hJ1 : 1 ≤ J)
    (hM_card : M_card = J * Nat.choose (K + k) k)
    {L' S δ δ₀ Q₀ Z₀ C_tot : ℝ}
    (hC_tot : 0 < C_tot) (hL'_ge1 : 1 ≤ L')
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδ₀_small : δ₀ ≤ (Real.log 2 / (61440 * C_tot + 1)) ^ 2)
    (hQ₀_gt : 5120 * C_tot + 1 ≤ Q₀)
    (hZ₀100 : 100 ≤ Z₀)
    (hZ₀_C : (15360 * C_tot / Real.log 2 + 1) ^ 2 ≤ Z₀)
    (hJ_ge_expr : Z₀ * (k : ℝ) ^ 4 * (1 + L') ≤ (J : ℝ))
    (hδ_eq : δ = δ₀ / (k : ℝ) ^ 2)
    (hS_eq : S = (K : ℝ) / (Q₀ * (k : ℝ) ^ 2)) :
    C_tot * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
      Real.log (M_card : ℝ) + (k : ℝ) * (J : ℝ) * S +
      δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) <
      (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_ge : Real.log 2 ≤ (1 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hQ₀_pos : 0 < Q₀ := by linarith only [hQ₀_gt, hC_tot]
  have hJ_ge_Z0k4 : Z₀ * (k : ℝ) ^ 4 ≤ (J : ℝ) := by
    have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 4 := by positivity
    nlinarith only [hL'_ge1, hnn, hJ_ge_expr]
  have hM_pos : (0 : ℝ) < (M_card : ℝ) := by
    have : 1 ≤ M_card := by
      rw [hM_card]; exact Nat.mul_pos hJ1 (Nat.choose_pos (by omega))
    exact_mod_cast (by omega : 0 < M_card)
  have hKJ_pos : 0 < (K : ℝ) * (J : ℝ) := by positivity
  rw [← div_lt_div_iff_of_pos_right hKJ_pos]
  have hterm1 : (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) / ((K : ℝ) * (J : ℝ)) ≤
      4 / (Z₀ * (k : ℝ)) := by
    have h1 : L' / (J : ℝ) ≤ 1 / (Z₀ * (k : ℝ) ^ 4) := by
      rw [div_le_div_iff₀ hJ_pos (by positivity)]
      have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 4 := by positivity
      nlinarith only [hnn, hJ_ge_expr]
    have h2 : (k : ℝ) * Real.log (2 * (k : ℝ)) / (J : ℝ) ≤ 3 / (Z₀ * (k : ℝ)) := by
      have hlog_le : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 2 * (k : ℝ) by positivity)
        linarith only [h]
      rw [div_le_div_iff₀ hJ_pos (by positivity)]
      have hstep1 : (k : ℝ) * Real.log (2 * (k : ℝ)) * (Z₀ * (k : ℝ)) ≤ 2 * Z₀ * (k : ℝ) ^ 3 := by
        have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hlog_le hnn
        linarith only [hmul]
      have hstep2 : 2 * Z₀ * (k : ℝ) ^ 3 ≤ 3 * (Z₀ * (k : ℝ) ^ 4) := by
        have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 3 := by positivity
        nlinarith only [hk2R, hnn]
      linarith only [hstep1, hstep2, hJ_ge_Z0k4]
    have hsimp : (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) / ((K : ℝ) * (J : ℝ)) =
        L' / (J : ℝ) + (k : ℝ) * Real.log (2 * (k : ℝ)) / (J : ℝ) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hJ_pos]
    have h1' : 1 / (Z₀ * (k : ℝ) ^ 4) ≤ 1 / (Z₀ * (k : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 :=
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hk2R]) (by norm_num)
      exact mul_le_mul_of_nonneg_left hk_le_k4 (by linarith only [hZ₀100])
    have hadd : 1 / (Z₀ * (k : ℝ)) + 3 / (Z₀ * (k : ℝ)) = 4 / (Z₀ * (k : ℝ)) := by ring
    linarith only [hsimp, h1, h1', h2, hadd]
  have hterm2 : Real.log (M_card : ℝ) / ((K : ℝ) * (J : ℝ)) ≤
      (2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) / (k : ℝ) := by
    have hM_le_prod : (M_card : ℝ) ≤ (J : ℝ) * (2 * (K : ℝ)) ^ k := by
      rw [hM_card, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)
      have hch : Nat.choose (K + k) k ≤ (K + k) ^ k := Nat.choose_le_pow (K + k) k
      have hKk : K + k ≤ 2 * K := by omega
      calc (Nat.choose (K + k) k : ℝ) ≤ ((K + k : ℕ) : ℝ) ^ k := by exact_mod_cast hch
        _ ≤ ((2 * K : ℕ) : ℝ) ^ k := by exact_mod_cast Nat.pow_le_pow_left hKk k
        _ = (2 * (K : ℝ)) ^ k := by push_cast; rfl
    have hlogM_le : Real.log (M_card : ℝ) ≤ Real.log (J : ℝ) + (k : ℝ) * Real.log (2 * (K : ℝ)) := by
      calc Real.log (M_card : ℝ)
          ≤ Real.log ((J : ℝ) * (2 * (K : ℝ)) ^ k) := Real.log_le_log hM_pos hM_le_prod
        _ = Real.log (J : ℝ) + Real.log ((2 * (K : ℝ)) ^ k) :=
            Real.log_mul (ne_of_gt hJ_pos) (ne_of_gt (pow_pos (by positivity) k))
        _ = Real.log (J : ℝ) + (k : ℝ) * Real.log (2 * (K : ℝ)) := by rw [Real.log_pow]
    have hpart1 : Real.log (J : ℝ) / ((K : ℝ) * (J : ℝ)) ≤
        2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) := by
      have hlogJ : Real.log (J : ℝ) ≤ 2 * Real.sqrt (J : ℝ) := complex_log_bound_sqrt hJ_pos
      have hsqJ_pos : 0 < Real.sqrt (J : ℝ) := Real.sqrt_pos.mpr hJ_pos
      have hsqJ_ge : Real.sqrt Z₀ * (k : ℝ) ^ 2 ≤ Real.sqrt (J : ℝ) := by
        calc Real.sqrt Z₀ * (k : ℝ) ^ 2
            = Real.sqrt (Z₀ * ((k : ℝ) ^ 2) ^ 2) := by
              rw [Real.sqrt_mul (by linarith only [hZ₀100]), Real.sqrt_sq (by positivity)]
          _ = Real.sqrt (Z₀ * (k : ℝ) ^ 4) := by ring_nf
          _ ≤ Real.sqrt (J : ℝ) := Real.sqrt_le_sqrt hJ_ge_Z0k4
      have h1 : Real.log (J : ℝ) / (J : ℝ) ≤ 2 / (Real.sqrt Z₀ * (k : ℝ) ^ 2) := by
        calc Real.log (J : ℝ) / (J : ℝ)
            ≤ (2 * Real.sqrt (J : ℝ)) / (J : ℝ) :=
              div_le_div_of_nonneg_right hlogJ (le_of_lt hJ_pos)
          _ = 2 / Real.sqrt (J : ℝ) := by
              rw [div_eq_div_iff (ne_of_gt hJ_pos) (ne_of_gt hsqJ_pos), mul_assoc,
                Real.mul_self_sqrt (le_of_lt hJ_pos)]
          _ ≤ 2 / (Real.sqrt Z₀ * (k : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqJ_ge
      have hK_ge : Real.log 2 ≤ (K : ℝ) :=
        le_trans hA_ge (by exact_mod_cast hK1)
      calc Real.log (J : ℝ) / ((K : ℝ) * (J : ℝ))
          = (Real.log (J : ℝ) / (J : ℝ)) / (K : ℝ) := by ring
        _ ≤ (2 / (Real.sqrt Z₀ * (k : ℝ) ^ 2)) / Real.log 2 :=
            div_le_div₀ (by positivity) h1 hlog2_pos hK_ge
        _ ≤ 2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) := by
            have hsimp1 : (2 / (Real.sqrt Z₀ * (k : ℝ) ^ 2)) / Real.log 2 =
                2 / (Real.log 2 * Real.sqrt Z₀ * (k : ℝ) ^ 2) := by ring
            have hsimp2 : 2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) =
                2 / (Real.log 2 * Real.sqrt Z₀ * (k : ℝ)) := by ring
            rw [hsimp1, hsimp2]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
            exact mul_le_mul_of_nonneg_left hk_le_k2 (by positivity)
    have hpart2 : (k : ℝ) * Real.log (2 * (K : ℝ)) / ((K : ℝ) * (J : ℝ)) ≤
        2 / (Real.log 2 * Z₀) / (k : ℝ) := by
      have hlogK : Real.log (2 * (K : ℝ)) / (K : ℝ) ≤ 2 :=
        complex_log_div_self_le (by exact_mod_cast hK1)
      have hJ_ge_l : Real.log 2 * (Z₀ * (k : ℝ) ^ 4) ≤ (J : ℝ) := by
        have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 4 := by positivity
        nlinarith only [hA_ge, hnn, hJ_ge_Z0k4]
      calc (k : ℝ) * Real.log (2 * (K : ℝ)) / ((K : ℝ) * (J : ℝ))
          = (k : ℝ) * (Real.log (2 * (K : ℝ)) / (K : ℝ)) / (J : ℝ) := by ring
        _ ≤ (k : ℝ) * 2 / (Real.log 2 * (Z₀ * (k : ℝ) ^ 4)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogK (by positivity))
              (by positivity) hJ_ge_l
        _ ≤ 2 / (Real.log 2 * Z₀) / (k : ℝ) := by
            have hsimp1 : (k : ℝ) * 2 / (Real.log 2 * (Z₀ * (k : ℝ) ^ 4)) =
                2 / (Real.log 2 * Z₀ * (k : ℝ) ^ 3) := by
              field_simp [ne_of_gt hk_pos]
            have hsimp2 : 2 / (Real.log 2 * Z₀) / (k : ℝ) =
                2 / (Real.log 2 * Z₀ * (k : ℝ)) := by ring
            rw [hsimp1, hsimp2]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 :=
              calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith only [hk2R]) (by norm_num)
            exact mul_le_mul_of_nonneg_left hk_le_k3 (by positivity)
    have hdiv_le : Real.log (M_card : ℝ) / ((K : ℝ) * (J : ℝ)) ≤
        Real.log (J : ℝ) / ((K : ℝ) * (J : ℝ)) +
          (k : ℝ) * Real.log (2 * (K : ℝ)) / ((K : ℝ) * (J : ℝ)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlogM_le (le_of_lt hKJ_pos)
    have hadd_div : 2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) +
        2 / (Real.log 2 * Z₀) / (k : ℝ) =
        (2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) / (k : ℝ) := by ring
    linarith only [hdiv_le, hpart1, hpart2, hadd_div]
  have hterm3 : (k : ℝ) * (J : ℝ) * S / ((K : ℝ) * (J : ℝ)) = 1 / (Q₀ * (k : ℝ)) := by
    rw [hS_eq]
    field_simp [ne_of_gt hK_pos, ne_of_gt hJ_pos, ne_of_gt hk_pos, ne_of_gt hQ₀_pos]
  have hterm4 : δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) / ((K : ℝ) * (J : ℝ)) ≤
      12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ)) := by
    have hsimp : δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) / ((K : ℝ) * (J : ℝ)) =
        δ * Real.log (Real.exp 1 / δ) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hJ_pos]
    rw [hsimp]
    have hlog_ed : Real.log (Real.exp 1 / δ) =
        Real.log (Real.exp 1 / δ₀) + 2 * Real.log (k : ℝ) := by
      have heq : Real.exp 1 / δ = (Real.exp 1 / δ₀) * (k : ℝ) ^ 2 := by
        rw [hδ_eq]; field_simp [ne_of_gt hδ₀0, ne_of_gt hk_pos]
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog_ed0 : Real.log (Real.exp 1 / δ₀) ≤ 4 / Real.sqrt δ₀ := by
      have h1 := complex_log_bound_sqrt (show 0 < Real.exp 1 / δ₀ by positivity)
      have hsqe : Real.sqrt (Real.exp 1) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        exact le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
      rw [Real.sqrt_div (le_of_lt (Real.exp_pos 1))] at h1
      have h2 : 2 * (Real.sqrt (Real.exp 1) / Real.sqrt δ₀) ≤ 2 * (2 / Real.sqrt δ₀) := by gcongr
      have h4 : 2 * (2 / Real.sqrt δ₀) = 4 / Real.sqrt δ₀ := by ring
      linarith only [h1, h2, h4]
    have hlogk : 2 * Real.log (k : ℝ) ≤ 2 * (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hk_pos; linarith only [h]
    have hnum : δ * Real.log (Real.exp 1 / δ) ≤ 12 * Real.sqrt δ₀ / (k : ℝ) := by
      rw [hlog_ed, mul_add]
      have hsqd : δ₀ / Real.sqrt δ₀ = Real.sqrt δ₀ := by
        rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hδ₀0)), Real.mul_self_sqrt (le_of_lt hδ₀0)]
      have h1 : δ * Real.log (Real.exp 1 / δ₀) ≤ 4 * Real.sqrt δ₀ / (k : ℝ) := by
        calc δ * Real.log (Real.exp 1 / δ₀)
            ≤ (δ₀ / (k : ℝ) ^ 2) * (4 / Real.sqrt δ₀) := by
              rw [hδ_eq]; exact mul_le_mul_of_nonneg_left hlog_ed0 (by positivity)
          _ = 4 * (δ₀ / Real.sqrt δ₀) / (k : ℝ) ^ 2 := by ring
          _ = 4 * Real.sqrt δ₀ / (k : ℝ) ^ 2 := by rw [hsqd]
          _ ≤ 4 * Real.sqrt δ₀ / (k : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hk_pos (by nlinarith only [hk2R])
      have h2 : δ * (2 * Real.log (k : ℝ)) ≤ 2 * Real.sqrt δ₀ / (k : ℝ) := by
        have hd_le_sq : δ₀ ≤ Real.sqrt δ₀ := by
          have hsq := Real.mul_self_sqrt (le_of_lt hδ₀0)
          have hsq1 : Real.sqrt δ₀ ≤ 1 := by rw [Real.sqrt_le_one]; exact hδ₀1
          have hsq_nn : 0 ≤ Real.sqrt δ₀ := Real.sqrt_nonneg _
          nlinarith only [hsq, hsq1, hsq_nn]
        calc δ * (2 * Real.log (k : ℝ))
            ≤ (δ₀ / (k : ℝ) ^ 2) * (2 * (k : ℝ)) := by
              rw [hδ_eq]; exact mul_le_mul_of_nonneg_left hlogk (by positivity)
          _ = 2 * δ₀ / (k : ℝ) := by field_simp [ne_of_gt hk_pos]
          _ ≤ 2 * Real.sqrt δ₀ / (k : ℝ) := by gcongr
      have hnn : 0 ≤ 6 * Real.sqrt δ₀ / (k : ℝ) := by positivity
      have hadd : 4 * Real.sqrt δ₀ / (k : ℝ) + 2 * Real.sqrt δ₀ / (k : ℝ) +
          6 * Real.sqrt δ₀ / (k : ℝ) = 12 * Real.sqrt δ₀ / (k : ℝ) := by ring
      linarith only [h1, h2, hnn, hadd]
    calc δ * Real.log (Real.exp 1 / δ)
        ≤ 12 * Real.sqrt δ₀ / (k : ℝ) := hnum
      _ = (12 * Real.sqrt δ₀ / (k : ℝ)) / 1 := (div_one _).symm
      _ ≤ (12 * Real.sqrt δ₀ / (k : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2_pos hA_ge
      _ = 12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ)) := by ring
  have hC_t1 : C_tot * (4 / (Z₀ * (k : ℝ))) < 1 / (2560 * (k : ℝ)) := by
    have hZ_gt : 15360 * C_tot / Real.log 2 + 1 ≤ Real.sqrt Z₀ := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hZ₀100])]
      exact hZ₀_C
    have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hZ_gt' : 15360 * C_tot < Z₀ := by
      have hsq1 : 1 ≤ Real.sqrt Z₀ := by
        rw [Real.le_sqrt (by norm_num) (by linarith only [hZ₀100])]; linarith only [hZ₀100]
      have hsq_le : Real.sqrt Z₀ ≤ Z₀ := by
        have hsq := Real.mul_self_sqrt (show 0 ≤ Z₀ by linarith only [hZ₀100])
        nlinarith only [hsq, hsq1]
      have hlt1 : 15360 * C_tot < 15360 * C_tot / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]; nlinarith only [hC_tot, hlog2_lt1]
      linarith only [hlt1, hZ_gt, hsq_le]
    rw [show C_tot * (4 / (Z₀ * (k : ℝ))) = (4 * C_tot / Z₀) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    rw [div_lt_iff₀ (by linarith only [hZ₀100])]
    linarith only [hZ_gt', hC_tot]
  have hC_t2 : C_tot * ((2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) / (k : ℝ)) <
      1 / (2560 * (k : ℝ)) := by
    have hZ_sq : 15360 * C_tot / Real.log 2 + 1 ≤ Real.sqrt Z₀ := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hZ₀100])]
      exact hZ₀_C
    have hsq_le_Z : Real.sqrt Z₀ ≤ Z₀ := by
      have h1 : 1 ≤ Real.sqrt Z₀ := by
        rw [Real.le_sqrt (by norm_num) (by linarith only [hZ₀100])]; linarith only [hZ₀100]
      have hsq := Real.mul_self_sqrt (show 0 ≤ Z₀ by linarith only [hZ₀100])
      nlinarith only [hsq, h1]
    have hfrac1 : 2 / (Real.log 2 * Real.sqrt Z₀) < 1 / (7680 * C_tot) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : 15360 * C_tot < Real.log 2 * Real.sqrt Z₀ := by
        have hmul := mul_le_mul_of_nonneg_left hZ_sq (le_of_lt hlog2_pos)
        have hsimp : Real.log 2 * (15360 * C_tot / Real.log 2 + 1) = 15360 * C_tot + Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]
        linarith only [hmul, hsimp, hlog2_pos]
      linarith only [h1]
    have hfrac2 : 2 / (Real.log 2 * Z₀) ≤ 2 / (Real.log 2 * Real.sqrt Z₀) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hsq_le_Z (le_of_lt hlog2_pos)
    rw [show C_tot * ((2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) / (k : ℝ)) =
        (C_tot * (2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀))) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    have hsum : C_tot * (2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) <
        C_tot * (2 / (7680 * C_tot)) := by
      refine mul_lt_mul_of_pos_left ?_ hC_tot
      have h2f : 1 / (7680 * C_tot) + 1 / (7680 * C_tot) = 2 / (7680 * C_tot) := by ring
      linarith only [hfrac1, hfrac2, h2f]
    have heq : C_tot * (2 / (7680 * C_tot)) = 1 / 3840 := by field_simp [ne_of_gt hC_tot]; norm_num
    linarith only [hsum, heq]
  have hC_t3 : C_tot * (1 / (Q₀ * (k : ℝ))) < 1 / (2560 * (k : ℝ)) := by
    rw [show C_tot * (1 / (Q₀ * (k : ℝ))) = (C_tot / Q₀) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    rw [div_lt_iff₀ hQ₀_pos]
    linarith only [hQ₀_gt, hC_tot]
  have hC_t4 : C_tot * (12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ))) < 1 / (2560 * (k : ℝ)) := by
    have hsqd : Real.sqrt δ₀ ≤ Real.log 2 / (61440 * C_tot + 1) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, hδ₀_small⟩
    rw [show C_tot * (12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ))) =
        (12 * C_tot * Real.sqrt δ₀ / Real.log 2) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    calc 12 * C_tot * Real.sqrt δ₀ / Real.log 2
        ≤ 12 * C_tot * (Real.log 2 / (61440 * C_tot + 1)) / Real.log 2 := by gcongr
      _ = 12 * C_tot / (61440 * C_tot + 1) := by field_simp [ne_of_gt hlog2_pos]
      _ < 1 / 2560 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hC_tot]
  have h1 : C_tot * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
        Real.log (M_card : ℝ) + (k : ℝ) * (J : ℝ) * S +
        δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) / ((K : ℝ) * (J : ℝ)) =
      C_tot * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) / ((K : ℝ) * (J : ℝ)) +
        Real.log (M_card : ℝ) / ((K : ℝ) * (J : ℝ)) +
        (k : ℝ) * (J : ℝ) * S / ((K : ℝ) * (J : ℝ)) +
        δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) / ((K : ℝ) * (J : ℝ))) := by ring
  have h2 : (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) / ((K : ℝ) * (J : ℝ)) =
      1 / (640 * (k : ℝ)) := by field_simp [ne_of_gt hKJ_pos]
  rw [h1, h2]
  have hsum := add_le_add (add_le_add (add_le_add hterm1 hterm2) (le_of_eq hterm3)) hterm4
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hC_tot)
  have hfour : 1 / (2560 * (k : ℝ)) + 1 / (2560 * (k : ℝ)) + 1 / (2560 * (k : ℝ)) +
      1 / (2560 * (k : ℝ)) = 1 / (640 * (k : ℝ)) := by ring
  linarith only [hmul, hC_t1, hC_t2, hC_t3, hC_t4, hfour]

/-- Polynomial basis factorization of the truncated complex matrix `𝒜̃₀`. -/
private lemma trunc_transformed_factorization_complex
    {k K J T U b₀ : ℕ} (hk : 2 ≤ k)
    {ColS : Type*}
    (y : ColS → Fin (k - 1) → ℤ)
    (g_coeff : Fin (k - 1) → ℂ)
    (cols : RowIdx k K J → ColS × Fin (T + 1)) :
    let g : (Fin (k - 1) → ℤ) → ℂ := fun yv => ∑ r : Fin (k - 1), (yv r : ℂ) * g_coeff r
    let truncRaw : RowIdx k K J → ColS → ℕ → ℂ := fun row s t' =>
      if t' < row.i then 0
      else (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) *
        ∑ H ∈ Finset.range U,
          if t' - row.i ≤ H then
            (row.j : ℂ) ^ H * (g (y s)) ^ (H - (t' - row.i)) /
              (((H - (t' - row.i)).factorial : ℕ) : ℂ)
          else 0
    let A_tilde : Matrix (RowIdx k K J) (RowIdx k K J) ℂ :=
      Matrix.of fun row col =>
        (lcmUpto b₀ : ℂ) ^ row.i *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : ℂ) * truncRaw row (cols col).1 t'
    ∃ (N : ℕ) (φ : RowIdx k K J → Fin N → ℂ) (ψ_f : Fin N → RowIdx k K J → ℂ),
      N = (K + U + 1) * Nat.choose (K + k - 1) (k - 1) ∧
      ∀ row col, A_tilde row col = ∑ l : Fin N, φ row l * ψ_f l col := by
  classical
  intro g truncRaw A_tilde
  let ExpIdx := { β : Fin (k - 1) → Fin (K + 1) // ∑ r, (β r).1 ≤ K }
  let κ := Fin (K + U + 1) × ExpIdx
  have hcard_exp : Fintype.card ExpIdx = Nat.choose (K + (k - 1)) (k - 1) := by
    have hk1 : 1 ≤ k - 1 := by omega
    have hrow := card_rowIdx (k - 1) K 1 hk1
    let e : ExpIdx ≃ RowIdx (k - 1) K 1 :=
      { toFun := fun ⟨β, hβ⟩ =>
          ⟨⟨fun r => β ⟨r.1, by omega⟩, β ⟨k - 2, by omega⟩, 0⟩, by
            have hsum : (∑ r : Fin (k - 1 - 1), (β ⟨r.1, by omega⟩).1) +
                (β ⟨k - 2, by omega⟩).1 = ∑ r : Fin (k - 1), (β r).1 := by
              have hcast : ∀ n : ℕ, ∀ f : Fin (n + 1) → ℕ,
                  (∑ r : Fin n, f ⟨r.1, by omega⟩) + f ⟨n, by omega⟩ = ∑ r : Fin (n + 1), f r := by
                intro n f
                rw [Fin.sum_univ_castSucc]
                rfl
              let β' : Fin ((k - 2) + 1) → ℕ := fun r => (β ⟨r.1, by omega⟩).1
              have h1 := hcast (k - 2) β'
              have h2 : ∑ r : Fin ((k - 2) + 1), β' r = ∑ r : Fin (k - 1), (β r).1 := by
                refine Finset.sum_nbij' (fun r => ⟨r.1, by omega⟩) (fun r => ⟨r.1, by omega⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun _ _ => rfl)
              have h3 : ∑ r : Fin (k - 1 - 1), (β ⟨r.1, by omega⟩).1 =
                  ∑ r : Fin (k - 2), β' ⟨r.1, by omega⟩ := by
                refine Finset.sum_nbij' (fun r => ⟨r.1, by omega⟩) (fun r => ⟨r.1, by omega⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun _ _ => rfl)
              rw [h3, ← h2]
              exact h1
            rw [hsum]; exact hβ⟩
        invFun := fun ⟨⟨ν, i, _⟩, h⟩ =>
          ⟨fun r => if hr : r.1 < k - 1 - 1 then ν ⟨r.1, hr⟩ else i, by
            have hsum : (∑ r : Fin (k - 1),
                (if hr : r.1 < k - 1 - 1 then ν ⟨r.1, hr⟩ else i).1) =
                (∑ r : Fin (k - 1 - 1), (ν r).1) + i.1 := by
              have hcast : ∀ n : ℕ, ∀ f : Fin (n + 1) → ℕ,
                  ∑ r : Fin (n + 1), f r = (∑ r : Fin n, f ⟨r.1, by omega⟩) + f ⟨n, by omega⟩ := by
                intro n f; rw [Fin.sum_univ_castSucc]; rfl
              let f' : Fin ((k - 2) + 1) → ℕ := fun r =>
                (if hr : r.1 < k - 1 - 1 then ν ⟨r.1, hr⟩ else i).1
              have h2 : ∑ r : Fin (k - 1), (if hr : r.1 < k - 1 - 1 then ν ⟨r.1, hr⟩ else i).1 =
                  ∑ r : Fin ((k - 2) + 1), f' r := by
                refine Finset.sum_nbij' (fun r => ⟨r.1, by omega⟩) (fun r => ⟨r.1, by omega⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun _ _ => rfl)
              rw [h2, hcast (k - 2) f']
              have hlast : f' ⟨k - 2, by omega⟩ = i.1 := by
                simp only [f']
                have hnot : ¬ (k - 2 < k - 1 - 1) := by omega
                simp [hnot]
              have hfront : ∑ r : Fin (k - 2), f' ⟨r.1, by omega⟩ =
                  ∑ r : Fin (k - 1 - 1), (ν r).1 := by
                refine Finset.sum_nbij' (fun r => ⟨r.1, by omega⟩) (fun r => ⟨r.1, by omega⟩)
                  (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) ?_
                intro r _
                simp only [f']
                have hlt : r.1 < k - 1 - 1 := by omega
                simp [hlt]
              rw [hlast, hfront]
            rw [hsum]; exact h⟩
        left_inv := fun ⟨β, _⟩ => by
          refine Subtype.ext (funext fun r => ?_)
          by_cases hr : r.1 < k - 1 - 1
          · simp only [hr, dite_true]
          · simp only [hr, dite_false]
            congr 1; apply Fin.ext; dsimp; have := r.2; omega
        right_inv := fun ⟨⟨ν, i, j⟩, _⟩ => by
          refine Subtype.ext (Prod.ext (funext fun r => ?_) (Prod.ext ?_ (Subsingleton.elim 0 j)))
          · simp only [r.2, dite_true]
          · have hnot : ¬ (k - 2 < k - 1 - 1) := by omega
            simp only [hnot, dite_false] }
    rw [Fintype.card_congr e, hrow, one_mul]
  have hcard_κ : Fintype.card κ = (K + U + 1) * Nat.choose (K + k - 1) (k - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_exp]
    have hadd : K + (k - 1) = K + k - 1 := by omega
    rw [hadd]
  let PolyY := MvPolynomial (Fin (k - 1)) ℂ
  let gPoly : PolyY := ∑ r : Fin (k - 1), MvPolynomial.C (g_coeff r) * MvPolynomial.X r
  let binomPoly : (Fin (k - 1) → ℕ) → PolyY := fun ν =>
    ∏ r : Fin (k - 1),
      (∏ q ∈ Finset.range (ν r), (MvPolynomial.X r - MvPolynomial.C (q : ℂ))) *
        MvPolynomial.C (((ν r).factorial : ℂ)⁻¹)
  let fPoly : RowIdx k K J → Polynomial PolyY := fun row =>
    Polynomial.C (binomPoly row.nu) *
      ((Polynomial.X - Polynomial.C gPoly) ^ row.i *
        Polynomial.C (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹))) *
      ∑ H ∈ Finset.range U,
        Polynomial.C (MvPolynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ))) * Polynomial.X ^ H
  let toFinsupp : ExpIdx → (Fin (k - 1) →₀ ℕ) := fun β =>
    Finsupp.equivFunOnFinite.symm (fun r => (β.1 r).1)
  have hgPoly_deg : gPoly.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun r _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hbinom_deg : ∀ ν : Fin (k - 1) → ℕ, (binomPoly ν).totalDegree ≤ ∑ r, ν r := by
    intro ν
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    refine Finset.sum_le_sum fun r _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    calc ∑ q ∈ Finset.range (ν r), (MvPolynomial.X r - MvPolynomial.C (q : ℂ)).totalDegree
        ≤ ∑ _q ∈ Finset.range (ν r), 1 := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [sub_eq_add_neg]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · simp [MvPolynomial.totalDegree_X]
          · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; omega
      _ = ν r := by simp
  have hpow_deg : ∀ (i d : ℕ), (((Polynomial.X - Polynomial.C gPoly) ^ i).coeff d).totalDegree ≤ i := by
    intro i
    induction i with
    | zero =>
      intro d
      simp only [pow_zero, Polynomial.coeff_one]
      split_ifs <;> simp
    | succ i ih =>
      intro d
      rw [pow_succ, mul_sub, mul_comm _ Polynomial.X, Polynomial.coeff_sub,
        Polynomial.coeff_mul_C]
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · cases d with
        | zero => simp
        | succ d =>
          rw [Polynomial.coeff_X_mul]
          exact le_trans (ih d) (Nat.le_succ i)
      · rw [MvPolynomial.totalDegree_neg]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (ih d) hgPoly_deg)
  have hfPoly_coeff_deg : ∀ (row : RowIdx k K J) (d : ℕ),
      ((fPoly row).coeff d).totalDegree ≤ K := by
    intro row d
    have hrowK : (∑ r, row.nu r) + row.i ≤ K := row.2
    have hcoeff : (fPoly row).coeff d =
        ∑ H ∈ Finset.range U,
          if H ≤ d then
            binomPoly row.nu *
              (((Polynomial.X - Polynomial.C gPoly) ^ row.i).coeff (d - H) *
                MvPolynomial.C ((row.i.factorial : ℂ)⁻¹)) *
              MvPolynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ))
          else 0 := by
      simp only [fPoly, Finset.mul_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun H _ => ?_
      have hrearr :
          Polynomial.C (binomPoly row.nu) *
            ((Polynomial.X - Polynomial.C gPoly) ^ row.i *
              Polynomial.C (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹))) *
            (Polynomial.C (MvPolynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ))) * Polynomial.X ^ H) =
          (Polynomial.C (binomPoly row.nu) *
            (((Polynomial.X - Polynomial.C gPoly) ^ row.i *
              Polynomial.C (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹))) *
            Polynomial.C (MvPolynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ))))) * Polynomial.X ^ H := by
        ring
      rw [hrearr, Polynomial.coeff_mul_X_pow']
      split_ifs with hHd
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
        ring
      · rfl
    rw [hcoeff]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun H _ => ?_)
    split_ifs
    · have h1 : (binomPoly row.nu).totalDegree ≤ ∑ r, row.nu r := hbinom_deg row.nu
      have h2 : (((Polynomial.X - Polynomial.C gPoly) ^ row.i).coeff (d - H)).totalDegree ≤ row.i :=
        hpow_deg row.i (d - H)
      have h3 : MvPolynomial.totalDegree (binomPoly row.nu *
          (((Polynomial.X - Polynomial.C gPoly) ^ row.i).coeff (d - H) *
            MvPolynomial.C ((row.i.factorial : ℂ)⁻¹)) *
          MvPolynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ))) ≤
          (binomPoly row.nu).totalDegree +
            (((Polynomial.X - Polynomial.C gPoly) ^ row.i).coeff (d - H)).totalDegree := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, add_zero]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ?_ _)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, add_zero]
      omega
    · simp
  have hfPoly_natDeg : ∀ row : RowIdx k K J, (fPoly row).natDegree ≤ K + U := by
    intro row
    have hiK : row.i ≤ K := by have := row.2; dsimp only [RowIdx.i]; omega
    have hdeg1 : ((Polynomial.X - Polynomial.C gPoly) ^ row.i).natDegree ≤ row.i := by
      refine le_trans (Polynomial.natDegree_pow_le) ?_
      have h1 : (Polynomial.X - Polynomial.C gPoly).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      calc row.i * (Polynomial.X - Polynomial.C gPoly).natDegree ≤ row.i * 1 :=
            Nat.mul_le_mul_left _ h1
        _ = row.i := mul_one _
    have hdeg2 : (∑ H ∈ Finset.range U,
        (Polynomial.C (MvPolynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ)) : PolyY) *
          Polynomial.X ^ H)).natDegree ≤ U := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun H hH => ?_
      have hHU : H ≤ U := le_of_lt (Finset.mem_range.mp hH)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_X_pow_le H) hHU)
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hdeg_left : (Polynomial.C (binomPoly row.nu) *
        ((Polynomial.X - Polynomial.C gPoly) ^ row.i *
          Polynomial.C (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) : PolyY))).natDegree ≤ row.i := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact hdeg1
    have hsum_deg := Nat.add_le_add hdeg_left hdeg2
    omega
  let P_raw : RowIdx k K J → κ → ℂ := fun row idx =>
    ((fPoly row).coeff idx.1.1).coeff (toFinsupp idx.2)
  let Q_raw : κ → ColS → ℕ → ℂ := fun idx s t' =>
    (t'.factorial : ℂ) *
      (∏ r : Fin (k - 1), (y s r : ℂ) ^ (idx.2.1 r).1) *
      (Polynomial.taylor (g (y s)) (Polynomial.X ^ idx.1.1)).coeff t'
  let P : RowIdx k K J → κ → ℂ := fun row idx => (lcmUpto b₀ : ℂ) ^ row.i * P_raw row idx
  let Q : κ → RowIdx k K J → ℂ := fun idx col =>
    ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
      ((chimPoly b₀ (cols col).2.1).coeff t' : ℂ) * Q_raw idx (cols col).1 t'
  have hfactor_raw : ∀ (row : RowIdx k K J) (s : ColS) (t' : ℕ),
      ∑ idx : κ, P_raw row idx * Q_raw idx s t' = truncRaw row s t' := by
    intro row s t'
    let evalY : PolyY →+* ℂ := MvPolynomial.eval (fun r => (y s r : ℂ))
    have hsum_eq : ∑ idx : κ, P_raw row idx * Q_raw idx s t' =
        (t'.factorial : ℂ) *
          (Polynomial.taylor (g (y s)) ((fPoly row).map evalY)).coeff t' := by
      have hf_expand : (fPoly row).map evalY =
          ∑ d : Fin (K + U + 1),
            Polynomial.C (evalY ((fPoly row).coeff d.1)) * Polynomial.X ^ d.1 := by
        ext n
        rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
        by_cases hn : n < K + U + 1
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro d _ hd
            have hne : n ≠ d.1 := fun h => hd (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · have hgt : (fPoly row).natDegree < n := lt_of_le_of_lt (hfPoly_natDeg row) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
          · intro d _
            have hne : n ≠ d.1 := by omega
            simp [hne]
      have heval_coeff : ∀ d : Fin (K + U + 1),
          evalY ((fPoly row).coeff d.1) =
            ∑ β : ExpIdx, P_raw row (d, β) * ∏ r : Fin (k - 1), (y s r : ℂ) ^ (β.1 r).1 := by
        intro d
        rw [MvPolynomial.eval_eq']
        have hsupp : ((fPoly row).coeff d.1).support ⊆ Finset.univ.image toFinsupp := by
          intro m hm
          have hdeg_m : m.sum (fun _ e => e) ≤ K :=
            le_trans (MvPolynomial.le_totalDegree hm) (hfPoly_coeff_deg row d.1)
          have hsum_m : ∑ r : Fin (k - 1), m r ≤ K := by
            simpa [Finsupp.sum_fintype] using hdeg_m
          refine Finset.mem_image.mpr ⟨⟨fun r => ⟨m r, by
            have hle : m r ≤ ∑ j : Fin (k - 1), m j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            omega⟩, hsum_m⟩, Finset.mem_univ _, ?_⟩
          ext r; simp [toFinsupp]
        rw [Finset.sum_subset hsupp]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun β _ => ?_
            simp only [P_raw, toFinsupp]
            congr 1
          · intro β₁ _ β₂ _ heq
            apply Subtype.ext; funext r
            apply Fin.ext
            have := congr_fun (congr_arg (fun f : Fin (k - 1) →₀ ℕ => (f : Fin (k - 1) → ℕ)) heq) r
            simpa [toFinsupp] using this
        · intro m _ hm
          simp [MvPolynomial.notMem_support_iff.mp hm]
      rw [hf_expand, map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.coeff_C_mul, heval_coeff d,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Q_raw]
      ring
    have hmap_eval : (fPoly row).map evalY =
        Polynomial.C (mvIntBinom (y s) row.nu : ℂ) *
          ((Polynomial.X - Polynomial.C (g (y s))) ^ row.i *
            Polynomial.C ((row.i.factorial : ℂ)⁻¹)) *
          ∑ H ∈ Finset.range U,
            Polynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ)) * Polynomial.X ^ H := by
      have hbinom_eval : evalY (binomPoly row.nu) = (mvIntBinom (y s) row.nu : ℂ) := by
        simp only [binomPoly, mvIntBinom, map_prod, map_mul, map_sub, Int.cast_prod]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hdvd : ((row.nu r).factorial : ℤ) ∣
            ∏ q ∈ Finset.range (row.nu r), (y s r - (q : ℤ)) := by
          set νr := row.nu r
          by_cases hy : 0 ≤ y s r
          · obtain ⟨yy, hyy⟩ := Int.eq_ofNat_of_zero_le hy
            rw [hyy]
            by_cases hlt : yy < νr
            · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by ring)]; exact dvd_zero _
            · push Not at hlt
              have hprod : (∏ q ∈ Finset.range νr, ((yy : ℤ) - (q : ℤ))) = (Nat.descFactorial yy νr : ℤ) := by
                clear hlt
                induction νr with
                | zero => simp
                | succ νr ih =>
                  rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
                  by_cases hle : νr ≤ yy
                  · push_cast [Nat.cast_sub hle]; ring
                  · push Not at hle
                    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hle]
              rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
              push_cast; exact dvd_mul_right _ _
          · push Not at hy
            obtain ⟨m, hm⟩ : ∃ m : ℕ, y s r = -(m : ℤ) := ⟨(-y s r).toNat, by omega⟩
            rw [hm]
            have hprod : ∏ q ∈ Finset.range νr, (-(m : ℤ) - (q : ℤ)) =
                (-1 : ℤ) ^ νr * (Nat.ascFactorial m νr : ℤ) := by
              induction νr with
              | zero => simp
              | succ νr ih => rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, pow_succ]; push_cast; ring
            rw [hprod]
            refine dvd_mul_of_dvd_right ?_ _
            have hasc : Nat.ascFactorial m νr = Nat.descFactorial (m + νr - 1) νr := by
              cases νr with
              | zero => simp
              | succ νr =>
                rw [show m + (νr + 1) - 1 = m + νr by omega]
                have hprod1 : Nat.ascFactorial m (νr + 1) = ∏ q ∈ Finset.range (νr + 1), (m + q) := by
                  induction (νr + 1) with
                  | zero => simp
                  | succ t ih => rw [Nat.ascFactorial_succ, Finset.prod_range_succ, ih]; ring
                rw [hprod1, Nat.descFactorial_eq_prod_range]
                refine Finset.prod_nbij' (fun q => νr - q) (fun q => νr - q) ?_ ?_ ?_ ?_ ?_
                · intro q hq; rw [Finset.mem_range] at hq ⊢; omega
                · intro q hq; rw [Finset.mem_range] at hq ⊢; omega
                · intro q hq; rw [Finset.mem_range] at hq; omega
                · intro q hq; rw [Finset.mem_range] at hq; omega
                · intro q hq; rw [Finset.mem_range] at hq; omega
            rw [hasc, Nat.descFactorial_eq_factorial_mul_choose]
            push_cast; exact dvd_mul_right _ _
        obtain ⟨k_int, hk_int⟩ := hdvd
        have hfac_ne_Z : ((row.nu r).factorial : ℤ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_ne_C : ((row.nu r).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hdiv_Z : intBinom (y s r) (row.nu r) = k_int := by
          unfold intBinom
          rw [hk_int, Int.mul_ediv_cancel_left _ hfac_ne_Z]
        rw [hdiv_Z]
        have hk_C : (∏ q ∈ Finset.range (row.nu r), ((y s r : ℂ) - (q : ℂ))) =
            ((row.nu r).factorial : ℂ) * (k_int : ℂ) := by
          have := congr_arg (Int.cast (R := ℂ)) hk_int
          simpa [Int.cast_prod] using this
        have heval_l :
            (∏ x ∈ Finset.range (row.nu r),
              (evalY (MvPolynomial.X r) - evalY (MvPolynomial.C (x : ℂ)))) *
              evalY (MvPolynomial.C (((row.nu r).factorial : ℂ)⁻¹)) =
            (∏ q ∈ Finset.range (row.nu r), ((y s r : ℂ) - (q : ℂ))) *
              (((row.nu r).factorial : ℂ)⁻¹) := by
          dsimp only [evalY, PolyY]
          simp_rw [MvPolynomial.eval_X, MvPolynomial.eval_C]
        rw [heval_l, hk_C, mul_assoc, mul_comm (k_int : ℂ), ← mul_assoc, mul_inv_cancel₀ hfac_ne_C, one_mul]
      have hg_eval : evalY gPoly = g (y s) := by
        dsimp only [gPoly, g, evalY, PolyY]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
      simp only [fPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_sum, hbinom_eval, hg_eval]
      dsimp only [evalY, PolyY]
      simp_rw [MvPolynomial.eval_C]
    rw [hsum_eq, hmap_eval]
    rw [Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_mul, Polynomial.taylor_pow,
      map_sub, Polynomial.taylor_C, Polynomial.taylor_C, Polynomial.taylor_C,
      Polynomial.taylor_X, map_sum]
    rw [add_sub_cancel_right, map_sum]
    have hcoeff_taylor :
        (Polynomial.C (mvIntBinom (y s) row.nu : ℂ) *
          (Polynomial.X ^ row.i * Polynomial.C ((row.i.factorial : ℂ)⁻¹)) *
          ∑ H ∈ Finset.range U,
            Polynomial.taylor (g (y s))
              (Polynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ)) * Polynomial.X ^ H)).coeff t' =
        if t' < row.i then 0
        else (mvIntBinom (y s) row.nu : ℂ) * ((row.i.factorial : ℂ)⁻¹) *
          ∑ H ∈ Finset.range U,
            ((row.j : ℂ) ^ H / (H.factorial : ℂ)) *
              ((H.choose (t' - row.i) : ℂ) * (g (y s)) ^ (H - (t' - row.i))) := by
      have hrearr :
          Polynomial.C (mvIntBinom (y s) row.nu : ℂ) *
            (Polynomial.X ^ row.i * Polynomial.C ((row.i.factorial : ℂ)⁻¹)) *
            ∑ H ∈ Finset.range U,
              Polynomial.taylor (g (y s))
                (Polynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ)) * Polynomial.X ^ H) =
          Polynomial.C ((mvIntBinom (y s) row.nu : ℂ) * ((row.i.factorial : ℂ)⁻¹)) *
            (Polynomial.X ^ row.i *
              ∑ H ∈ Finset.range U,
                Polynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ)) *
                  (Polynomial.X + Polynomial.C (g (y s))) ^ H) := by
        rw [Polynomial.C_mul]
        have hsum_t : ∀ H, Polynomial.taylor (g (y s))
            (Polynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ)) * Polynomial.X ^ H) =
            Polynomial.C ((row.j : ℂ) ^ H / (H.factorial : ℂ)) *
              (Polynomial.X + Polynomial.C (g (y s))) ^ H := fun H => by
          rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_C, Polynomial.taylor_X]
        simp_rw [hsum_t]
        ring
      rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      by_cases hlt : t' < row.i
      · simp [hlt, not_le.mpr hlt]
      · simp only [hlt, not_lt.mp hlt, ite_false, ite_true]
        congr 1
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [Polynomial.coeff_C_mul]
        congr 1
        rw [add_pow, Polynomial.finsetSum_coeff]
        have hterm : ∀ m ∈ Finset.range (H + 1),
            (Polynomial.X ^ m * Polynomial.C (g (y s)) ^ (H - m) * (H.choose m : Polynomial ℂ)).coeff
              (t' - row.i) =
            if m = t' - row.i then (H.choose m : ℂ) * (g (y s)) ^ (H - m) else 0 := by
          intro m _
          have hpoly : Polynomial.X ^ m * Polynomial.C (g (y s)) ^ (H - m) *
              (H.choose m : Polynomial ℂ) =
              Polynomial.C ((H.choose m : ℂ) * (g (y s)) ^ (H - m)) * Polynomial.X ^ m := by
            rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast]; ring
          rw [hpoly, Polynomial.coeff_C_mul_X_pow]
          by_cases hm : m = t' - row.i
          · subst hm; simp
          · simp [hm, Ne.symm hm]
        rw [Finset.sum_congr rfl hterm]
        by_cases hle : t' - row.i ≤ H
        · rw [Finset.sum_ite_eq']
          simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hle)]
        · rw [Finset.sum_eq_zero]
          · simp [Nat.choose_eq_zero_of_lt (not_le.mp hle)]
          · intro m hm
            rw [ite_eq_right_iff]
            intro heq
            exact absurd (heq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (not_le.mpr (not_le.mp hle))
    rw [hcoeff_taylor]
    simp only [truncRaw]
    split_ifs with hlt
    · ring
    · push Not at hlt
      have hfac_i_ne : (row.i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hchoose_t : (t'.factorial : ℂ) * (row.i.factorial : ℂ)⁻¹ =
          (Nat.choose t' row.i : ℂ) * ((t' - row.i).factorial : ℂ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hlt
        have hcast : (Nat.choose t' row.i : ℂ) * (row.i.factorial : ℂ) * ((t' - row.i).factorial : ℂ) =
            (t'.factorial : ℂ) := by exact_mod_cast hnat
        calc (t'.factorial : ℂ) * (row.i.factorial : ℂ)⁻¹
            = ((Nat.choose t' row.i : ℂ) * (row.i.factorial : ℂ) * ((t' - row.i).factorial : ℂ)) *
                (row.i.factorial : ℂ)⁻¹ := by rw [hcast]
          _ = (Nat.choose t' row.i : ℂ) * ((t' - row.i).factorial : ℂ) *
                ((row.i.factorial : ℂ) * (row.i.factorial : ℂ)⁻¹) := by ring
          _ = (Nat.choose t' row.i : ℂ) * ((t' - row.i).factorial : ℂ) := by
                rw [mul_inv_cancel₀ hfac_i_ne, mul_one]
      have hpre_eq : (t'.factorial : ℂ) * ((mvIntBinom (y s) row.nu : ℂ) * (row.i.factorial : ℂ)⁻¹) =
          (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) * ((t' - row.i).factorial : ℂ) := by
        calc (t'.factorial : ℂ) * ((mvIntBinom (y s) row.nu : ℂ) * (row.i.factorial : ℂ)⁻¹)
            = (mvIntBinom (y s) row.nu : ℂ) * ((t'.factorial : ℂ) * (row.i.factorial : ℂ)⁻¹) := by ring
          _ = (mvIntBinom (y s) row.nu : ℂ) * ((Nat.choose t' row.i : ℂ) * ((t' - row.i).factorial : ℂ)) := by
                rw [hchoose_t]
          _ = (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) * ((t' - row.i).factorial : ℂ) := by ring
      calc (t'.factorial : ℂ) *
              ((mvIntBinom (y s) row.nu : ℂ) * (row.i.factorial : ℂ)⁻¹ *
                ∑ H ∈ Finset.range U,
                  (row.j : ℂ) ^ H / (H.factorial : ℂ) *
                    ((H.choose (t' - row.i) : ℂ) * g (y s) ^ (H - (t' - row.i))))
          = ((t'.factorial : ℂ) * ((mvIntBinom (y s) row.nu : ℂ) * (row.i.factorial : ℂ)⁻¹)) *
              ∑ H ∈ Finset.range U,
                (row.j : ℂ) ^ H / (H.factorial : ℂ) *
                  ((H.choose (t' - row.i) : ℂ) * g (y s) ^ (H - (t' - row.i))) := by rw [← mul_assoc]
        _ = (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) *
              ∑ H ∈ Finset.range U,
                ((t' - row.i).factorial : ℂ) *
                  ((row.j : ℂ) ^ H / (H.factorial : ℂ) *
                    ((H.choose (t' - row.i) : ℂ) * g (y s) ^ (H - (t' - row.i)))) := by
              rw [hpre_eq, mul_assoc, Finset.mul_sum]
        _ = (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) *
              ∑ H ∈ Finset.range U,
                if t' - row.i ≤ H then
                  (row.j : ℂ) ^ H * g (y s) ^ (H - (t' - row.i)) /
                    (((H - (t' - row.i)).factorial : ℕ) : ℂ)
                else 0 := by
            congr 1
            refine Finset.sum_congr rfl fun H _ => ?_
            split_ifs with hH
            · have hfac_H_ne : (H.factorial : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hfac_d_ne : (((H - (t' - row.i)).factorial : ℕ) : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hnat := Nat.choose_mul_factorial_mul_factorial hH
              have hcast : (H.choose (t' - row.i) : ℂ) * ((t' - row.i).factorial : ℂ) *
                  (((H - (t' - row.i)).factorial : ℕ) : ℂ) = (H.factorial : ℂ) := by
                exact_mod_cast hnat
              have hfrac : ((t' - row.i).factorial : ℂ) * (H.choose (t' - row.i) : ℂ) / (H.factorial : ℂ) =
                  (((H - (t' - row.i)).factorial : ℕ) : ℂ)⁻¹ := by
                rw [div_eq_iff hfac_H_ne, ← hcast]
                calc ((t' - row.i).factorial : ℂ) * (H.choose (t' - row.i) : ℂ)
                    = (((H - (t' - row.i)).factorial : ℕ) : ℂ)⁻¹ *
                        ((H.choose (t' - row.i) : ℂ) * ((t' - row.i).factorial : ℂ)) *
                        (((H - (t' - row.i)).factorial : ℕ) : ℂ) := by
                          rw [mul_comm (((H - (t' - row.i)).factorial : ℕ) : ℂ)⁻¹, mul_assoc,
                            inv_mul_cancel₀ hfac_d_ne, mul_one, mul_comm]
                  _ = _ := by ring
              calc ((t' - row.i).factorial : ℂ) *
                      ((row.j : ℂ) ^ H / (H.factorial : ℂ) *
                        ((H.choose (t' - row.i) : ℂ) * g (y s) ^ (H - (t' - row.i))))
                  = ((row.j : ℂ) ^ H * g (y s) ^ (H - (t' - row.i))) *
                      (((t' - row.i).factorial : ℂ) * (H.choose (t' - row.i) : ℂ) / (H.factorial : ℂ)) := by
                        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
                _ = ((row.j : ℂ) ^ H * g (y s) ^ (H - (t' - row.i))) *
                      (((H - (t' - row.i)).factorial : ℕ) : ℂ)⁻¹ := by rw [hfrac]
                _ = (row.j : ℂ) ^ H * g (y s) ^ (H - (t' - row.i)) /
                      (((H - (t' - row.i)).factorial : ℕ) : ℂ) := by rw [div_eq_mul_inv]
            · simp [Nat.choose_eq_zero_of_lt (not_le.mp hH)]
  let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun row l => P row (eκ l), fun l col => Q (eκ l) col, hcard_κ, ?_⟩
  intro row col
  rw [Equiv.sum_comp eκ (fun idx => P row idx * Q idx col)]
  simp only [A_tilde, Matrix.of_apply, P, Q]
  calc (lcmUpto b₀ : ℂ) ^ row.i *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : ℂ) * truncRaw row (cols col).1 t'
      = (lcmUpto b₀ : ℂ) ^ row.i *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : ℂ) *
              ∑ idx : κ, P_raw row idx * Q_raw idx (cols col).1 t' := by
        simp_rw [hfactor_raw]
    _ = ∑ idx : κ, ((lcmUpto b₀ : ℂ) ^ row.i * P_raw row idx) *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : ℂ) * Q_raw idx (cols col).1 t' := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => ?_
        refine Finset.sum_congr rfl fun t' _ => ?_
        ring

/-- Complex determinant upper bound via truncation, positive column weights, and Hadamard. -/
private lemma complex_det_log_norm_upper
    {E : Type*} [Field E] [NumberField E] (σ : E →+* ℂ)
    {k K J T U b₀ : ℕ} (hk2 : 2 ≤ k) (hK1 : 1 ≤ K) (hJ1 : 1 ≤ J) (hU4 : 4 ≤ U) (hb₀1 : 1 ≤ b₀)
    {δ B₀ v_cov S C_bin C_f C_proj Y : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδJ_ge2 : 2 ≤ δ * (J : ℝ))
    (hT_le : (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ))
    (hT_le_U2 : (T : ℝ) ≤ (U : ℝ) / 2)
    (hU_le : (U : ℝ) ≤ ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ))
    (hJ_big : 16 * (k : ℝ) ≤ (J : ℝ))
    (hv_pos : 0 < v_cov) (hB₀_nn : 0 ≤ B₀) (hS_nn : 0 ≤ S) (hSK : S ≤ (K : ℝ))
    (hC_bin : 0 < C_bin) (hC_f : 0 < C_f) (hC_proj : 0 < C_proj)
    (hY_ge : 4 * (K : ℝ) * (J : ℝ) ≤ Y)
    (hCf_tail : C_f * (k : ℝ) * (J : ℝ) * S ≤ (U : ℝ) / (2 * Real.exp 4))
    (hCf_half : C_f * (k : ℝ) * (J : ℝ) * S ≤ (1 / 2 : ℝ) * (K : ℝ) * (J : ℝ))
    (hCproj_le : C_proj * (k : ℝ) * (J : ℝ) * S ≤ (K : ℝ) * (J : ℝ))
    (hb₀_eq : b₀ = Nat.floor (δ * (J : ℝ)))
    {ColS : Type*}
    (y : ColS → Fin (k - 1) → ℤ)
    (ψ_val : ColS → E)
    (f_val : ColS → ℂ)
    (g_coeff : Fin (k - 1) → ℂ)
    (hbinom_bound : ∀ (s : ColS) (ν : Fin (k - 1) → ℕ), ∑ r, ν r ≤ K →
      |(mvIntBinom (y s) ν : ℝ)| ≤
        Real.exp (C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v_cov)) + (k : ℝ) * Real.log (2 * (k : ℝ)))))
    (hf_exp : ∀ s : ColS, Complex.exp (f_val s) = σ (ψ_val s))
    (hf_norm : ∀ s : ColS, ‖f_val s‖ ≤ C_f * (k : ℝ) * S)
    (hg_norm : ∀ s : ColS, ‖∑ r : Fin (k - 1), (y s r : ℂ) * g_coeff r‖ ≤ C_f * (k : ℝ) * S)
    (hfg_diff : ∀ s : ColS,
      ‖f_val s - ∑ r : Fin (k - 1), (y s r : ℂ) * g_coeff r‖ ≤
        C_proj * (k : ℝ) * S * Real.exp (-Y))
    (cols : RowIdx k K J → ColS × Fin (T + 1))
    (hΔ_ne : (Matrix.of fun (row col : RowIdx k K J) =>
      transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
        row.nu row.i row.j (cols col).2.1).det ≠ 0) :
    let M_card := Fintype.card (RowIdx k K J)
    let L' := 1 + logPlus (B₀ / v_cov)
    let Δ : E := (Matrix.of fun (row col : RowIdx k K J) =>
      transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
        row.nu row.i row.j (cols col).2.1).det
    Real.log ‖σ Δ‖ / (M_card : ℝ) ≤
      -(U : ℝ) / 2 + Real.log 2 + (1 / 2 : ℝ) * Real.log (M_card : ℝ) +
        C_f * (k : ℝ) * (J : ℝ) * S +
        C_bin * (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
        8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) := by
  classical
  intro M_card L' Δ
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hM_card_eq : M_card = J * Nat.choose (K + k) k := card_rowIdx k K J hk1
  have hM1 : 1 ≤ M_card := by
    rw [hM_card_eq]; exact Nat.mul_pos hJ1 (Nat.choose_pos (by omega))
  have hM_pos : (0 : ℝ) < (M_card : ℝ) := by exact_mod_cast (by omega : 0 < M_card)
  let g : (Fin (k - 1) → ℤ) → ℂ := fun yv => ∑ r : Fin (k - 1), (yv r : ℂ) * g_coeff r
  let truncRaw : RowIdx k K J → ColS → ℕ → ℂ := fun row s t' =>
    if t' < row.i then 0
    else (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) *
      ∑ H ∈ Finset.range U,
        if t' - row.i ≤ H then
          (row.j : ℂ) ^ H * (g (y s)) ^ (H - (t' - row.i)) /
            (((H - (t' - row.i)).factorial : ℕ) : ℂ)
        else 0
  let M_tilde : Matrix (RowIdx k K J) (RowIdx k K J) ℂ :=
    Matrix.of fun row col =>
      σ (transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
        row.nu row.i row.j (cols col).2.1)
  let A_tilde : Matrix (RowIdx k K J) (RowIdx k K J) ℂ :=
    Matrix.of fun row col =>
      (lcmUpto b₀ : ℂ) ^ row.i *
        ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
          ((chimPoly b₀ (cols col).2.1).coeff t' : ℂ) * truncRaw row (cols col).1 t'
  -- Step 1: Factorization of A_tilde with N < M_card / 2
  obtain ⟨N, φ, ψ_f, hN_eq, hA_fact⟩ :=
    trunc_transformed_factorization_complex hk2 y g_coeff cols
  have h2N_lt_M : 2 * N < M_card := by
    rw [hN_eq, hM_card_eq]
    have hchoose_pos : 0 < Nat.choose (K + k - 1) (k - 1) := Nat.choose_pos (by omega)
    have habsorb : k * Nat.choose (K + k) k = (K + k) * Nat.choose (K + k - 1) (k - 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ K + k by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ K + k - 1 by omega)
      have hsub1 : K + k - k = K := by omega
      have hsub2 : K + k - 1 - (k - 1) = K := by omega
      rw [hsub1] at h1; rw [hsub2] at h2
      have hfk : k.factorial = k * (k - 1).factorial := by
        cases k with | zero => omega | succ m => simp [Nat.factorial_succ]
      have hfKk : (K + k).factorial = (K + k) * (K + k - 1).factorial := by
        cases h : K + k with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      have hpos : 0 < (k - 1).factorial * K.factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have heq : (k * Nat.choose (K + k) k) * ((k - 1).factorial * K.factorial) =
          ((K + k) * Nat.choose (K + k - 1) (k - 1)) * ((k - 1).factorial * K.factorial) := by
        calc (k * Nat.choose (K + k) k) * ((k - 1).factorial * K.factorial)
            = Nat.choose (K + k) k * (k * (k - 1).factorial) * K.factorial := by ring
          _ = Nat.choose (K + k) k * k.factorial * K.factorial := by rw [← hfk]
          _ = (K + k).factorial := h1
          _ = (K + k) * (K + k - 1).factorial := hfKk
          _ = (K + k) * (Nat.choose (K + k - 1) (k - 1) * (k - 1).factorial * K.factorial) := by
                rw [← h2]
          _ = ((K + k) * Nat.choose (K + k - 1) (k - 1)) * ((k - 1).factorial * K.factorial) := by
                ring
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    suffices h : 2 * k * (K + U + 1) < J * (K + k) by
      have h1 : k * (2 * ((K + U + 1) * Nat.choose (K + k - 1) (k - 1))) =
          (2 * k * (K + U + 1)) * Nat.choose (K + k - 1) (k - 1) := by ring
      have h2 : k * (J * Nat.choose (K + k) k) =
          (J * (K + k)) * Nat.choose (K + k - 1) (k - 1) := by
        calc k * (J * Nat.choose (K + k) k) = J * (k * Nat.choose (K + k) k) := by ring
          _ = J * ((K + k) * Nat.choose (K + k - 1) (k - 1)) := by rw [habsorb]
          _ = (J * (K + k)) * Nat.choose (K + k - 1) (k - 1) := by ring
      have hlt := Nat.mul_lt_mul_of_pos_right h hchoose_pos
      rw [← h1, ← h2] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hreal : (2 * k * (K + U + 1) : ℝ) < (J : ℝ) * ((K : ℝ) + (k : ℝ)) := by
      have hU_b : (2 : ℝ) * (k : ℝ) * (U : ℝ) ≤ (1 / 20 : ℝ) * (K : ℝ) * (J : ℝ) := by
        have h2kη : (2 : ℝ) * (k : ℝ) * ((1 : ℝ) / (40 * (k : ℝ))) = 1 / 20 := by
          field_simp [ne_of_gt hk_pos]; ring
        calc (2 : ℝ) * (k : ℝ) * (U : ℝ)
            ≤ (2 : ℝ) * (k : ℝ) * (((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ)) :=
              mul_le_mul_of_nonneg_left hU_le (by positivity)
          _ = ((2 : ℝ) * (k : ℝ) * ((1 : ℝ) / (40 * (k : ℝ)))) * ((K : ℝ) * (J : ℝ)) := by ring
          _ = (1 / 20 : ℝ) * (K : ℝ) * (J : ℝ) := by rw [h2kη]; ring
      have hK_plus1 : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
        have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        linarith only [hK1R]
      have h1 : (2 : ℝ) * (k : ℝ) * ((K : ℝ) + 1) ≤ (1 / 4 : ℝ) * (K : ℝ) * (J : ℝ) := by
        have hKJ := mul_le_mul_of_nonneg_left hJ_big (le_of_lt hK_pos)
        nlinarith only [hK_plus1, hKJ, hk_pos]
      have hJk : (0 : ℝ) < (J : ℝ) * (k : ℝ) := by positivity
      have hKJ_pos : (0 : ℝ) < (K : ℝ) * (J : ℝ) := by positivity
      have hexp1 : (2 : ℝ) * (k : ℝ) * ((K : ℝ) + (U : ℝ) + 1) =
          (2 : ℝ) * (k : ℝ) * ((K : ℝ) + 1) + (2 : ℝ) * (k : ℝ) * (U : ℝ) := by ring
      have hexp2 : (J : ℝ) * ((K : ℝ) + (k : ℝ)) = (K : ℝ) * (J : ℝ) + (J : ℝ) * (k : ℝ) := by ring
      linarith only [hU_b, h1, hJk, hKJ_pos, hexp1, hexp2]
    exact_mod_cast hreal
  -- Step 2: Uniform entry bounds on A_tilde and (M_tilde - A_tilde)
  let B_A : ℝ := Real.exp (C_f * (k : ℝ) * (J : ℝ) * S)
  let B_E : ℝ := Real.exp (-(U : ℝ))
  let W_val : ℝ := Real.exp (C_bin * (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
    8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ))
  have hBA1 : 1 ≤ B_A := Real.one_le_exp (by positivity)
  have hBE0 : 0 < B_E := Real.exp_pos _
  have hBE1 : B_E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) U])
  have hW1 : 1 ≤ W_val := by
    refine Real.one_le_exp (add_nonneg ?_ ?_)
    · have hL'1 : 1 ≤ L' := by linarith [logPlus_nonneg (B₀ / v_cov)]
      have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) := by
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        exact Real.log_nonneg (by linarith)
      positivity
    · have hlog_ed : 0 ≤ Real.log (Real.exp 1 / δ) := by
        refine Real.log_nonneg ?_
        rw [one_le_div hδ0]
        linarith [Real.add_one_le_exp (1 : ℝ), hδ1]
      positivity
  -- Helper: uniform bracket bound for raw entry error and raw entry size
  have hraw_err : ∀ (row : RowIdx k K J) (s : ColS) (t' : ℕ), t' ≤ T →
      ‖σ (interpEntry (y s) (ψ_val s) row.nu row.i row.j t') - truncRaw row s t'‖ ≤
        B_E * |(mvIntBinom (y s) row.nu : ℝ)| *
          (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i) := by
    intro row s t' ht'T
    unfold interpEntry
    dsimp only [truncRaw]
    split_ifs with hlt
    · simp only [map_zero, sub_self, norm_zero]
      positivity
    · push Not at hlt
      set q := t' - row.i
      have hq_le_T : q ≤ T := le_trans (Nat.sub_le t' row.i) ht'T
      have htrunc_eq :
          (∑ H ∈ Finset.range U,
            if q ≤ H then (row.j : ℂ) ^ H * g (y s) ^ (H - q) / (((H - q).factorial : ℕ) : ℂ)
            else 0) =
          (row.j : ℂ) ^ q *
            ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun H => H - q) (fun N => N + q) ?_ ?_ ?_ ?_ ?_
        · intro H hH
          rw [Finset.mem_filter, Finset.mem_range] at hH
          exact Finset.mem_range.mpr (by omega)
        · intro N hN
          rw [Finset.mem_range] at hN
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro H hH
          rw [Finset.mem_filter] at hH; omega
        · intro N _; omega
        · intro H hH
          rw [Finset.mem_filter] at hH
          rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hH.2]
      have hσ_interp : σ ((mvIntBinom (y s) row.nu : E) * (Nat.choose t' row.i : E) *
          (row.j : E) ^ q * (ψ_val s) ^ row.j) =
          (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) *
            (row.j : ℂ) ^ q * Complex.exp ((row.j : ℂ) * f_val s) := by
        rw [σ.map_mul, σ.map_mul, σ.map_mul, σ.map_pow, σ.map_pow,
          map_intCast σ, map_natCast σ, map_natCast σ, ← hf_exp s, ← Complex.exp_nat_mul]
      rw [hσ_interp, htrunc_eq]
      have hfactor :
          (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) *
              (row.j : ℂ) ^ q * Complex.exp ((row.j : ℂ) * f_val s) -
            (mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) *
              ((row.j : ℂ) ^ q * ∑ N ∈ Finset.range (U - q),
                ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)) =
          ((mvIntBinom (y s) row.nu : ℂ) * (Nat.choose t' row.i : ℂ) * (row.j : ℂ) ^ q) *
            ((Complex.exp ((row.j : ℂ) * f_val s) - Complex.exp ((row.j : ℂ) * g (y s))) +
              (Complex.exp ((row.j : ℂ) * g (y s)) -
                ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ))) := by
        ring
      rw [hfactor, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast,
        norm_pow, Complex.norm_natCast]
      have hj_le_J : (row.j : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_of_lt row.1.2.2.2
      have hnorm_jf : ‖(row.j : ℂ) * f_val s‖ ≤ C_f * (k : ℝ) * (J : ℝ) * S := by
        rw [norm_mul, Complex.norm_natCast]
        calc (row.j : ℝ) * ‖f_val s‖ ≤ (J : ℝ) * (C_f * (k : ℝ) * S) :=
              mul_le_mul hj_le_J (hf_norm s) (norm_nonneg _) (by positivity)
          _ = C_f * (k : ℝ) * (J : ℝ) * S := by ring
      have hnorm_jg : ‖(row.j : ℂ) * g (y s)‖ ≤ C_f * (k : ℝ) * (J : ℝ) * S := by
        rw [norm_mul, Complex.norm_natCast]
        calc (row.j : ℝ) * ‖g (y s)‖ ≤ (J : ℝ) * (C_f * (k : ℝ) * S) :=
              mul_le_mul hj_le_J (hg_norm s) (norm_nonneg _) (by positivity)
          _ = C_f * (k : ℝ) * (J : ℝ) * S := by ring
      have hpart1 : ‖Complex.exp ((row.j : ℂ) * f_val s) - Complex.exp ((row.j : ℂ) * g (y s))‖ ≤
          Real.exp (-2 * (K : ℝ) * (J : ℝ)) := by
        have h1 := norm_exp_sub_exp_le ((row.j : ℂ) * f_val s) ((row.j : ℂ) * g (y s))
        have hdiff : ‖(row.j : ℂ) * f_val s - (row.j : ℂ) * g (y s)‖ ≤
            C_proj * (k : ℝ) * (J : ℝ) * S * Real.exp (-Y) := by
          rw [← mul_sub, norm_mul, Complex.norm_natCast]
          calc (row.j : ℝ) * ‖f_val s - g (y s)‖
              ≤ (J : ℝ) * (C_proj * (k : ℝ) * S * Real.exp (-Y)) :=
                mul_le_mul hj_le_J (hfg_diff s) (norm_nonneg _) (by positivity)
            _ = C_proj * (k : ℝ) * (J : ℝ) * S * Real.exp (-Y) := by ring
        have hmax : max ‖(row.j : ℂ) * f_val s‖ ‖(row.j : ℂ) * g (y s)‖ ≤
            (1 / 2 : ℝ) * (K : ℝ) * (J : ℝ) :=
          max_le (le_trans hnorm_jf hCf_half) (le_trans hnorm_jg hCf_half)
        have hKJ_exp : (K : ℝ) * (J : ℝ) ≤ Real.exp ((K : ℝ) * (J : ℝ)) := by
          linarith [Real.add_one_le_exp ((K : ℝ) * (J : ℝ))]
        calc ‖Complex.exp ((row.j : ℂ) * f_val s) - Complex.exp ((row.j : ℂ) * g (y s))‖
            ≤ ‖(row.j : ℂ) * f_val s - (row.j : ℂ) * g (y s)‖ *
                Real.exp (max ‖(row.j : ℂ) * f_val s‖ ‖(row.j : ℂ) * g (y s)‖) := h1
          _ ≤ (C_proj * (k : ℝ) * (J : ℝ) * S * Real.exp (-Y)) *
                Real.exp ((1 / 2 : ℝ) * (K : ℝ) * (J : ℝ)) :=
              mul_le_mul hdiff (Real.exp_le_exp.mpr hmax) (by positivity) (by positivity)
          _ ≤ ((K : ℝ) * (J : ℝ)) * Real.exp (-Y) *
                Real.exp ((1 / 2 : ℝ) * (K : ℝ) * (J : ℝ)) := by
              have h1' := mul_le_mul_of_nonneg_right hCproj_le (le_of_lt (Real.exp_pos (-Y)))
              exact mul_le_mul_of_nonneg_right h1' (le_of_lt (Real.exp_pos _))
          _ ≤ Real.exp ((K : ℝ) * (J : ℝ)) * Real.exp (-Y) *
                Real.exp ((1 / 2 : ℝ) * (K : ℝ) * (J : ℝ)) := by
              gcongr
          _ = Real.exp ((K : ℝ) * (J : ℝ) + (-Y) + (1 / 2 : ℝ) * (K : ℝ) * (J : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ Real.exp (-2 * (K : ℝ) * (J : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hKJ_nn : 0 ≤ (K : ℝ) * (J : ℝ) := by positivity
              linarith only [hY_ge, hKJ_nn]
      have ha0_ge : (U : ℝ) / 2 ≤ ((U - q : ℕ) : ℝ) := by
        have hq_le_U : q ≤ U := by
          have : (T : ℝ) ≤ (U : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) U, hT_le_U2]
          have hTU : T ≤ U := by exact_mod_cast this
          omega
        rw [Nat.cast_sub hq_le_U]
        have hqR : (q : ℝ) ≤ (T : ℝ) := by exact_mod_cast hq_le_T
        linarith only [hqR, hT_le_U2]
      have ha0_pos : 1 ≤ U - q := by
        have hU4R : (4 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU4
        have : (1 : ℝ) ≤ ((U - q : ℕ) : ℝ) := by linarith only [ha0_ge, hU4R]
        exact_mod_cast this
      have hpart2 : ‖Complex.exp ((row.j : ℂ) * g (y s)) -
          ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)‖ ≤
          2 * Real.exp (-(3 / 2 : ℝ) * (U : ℝ)) := by
        have hwg : ‖(row.j : ℂ) * g (y s)‖ ≤ ((U - q : ℕ) : ℝ) / Real.exp 4 := by
          calc ‖(row.j : ℂ) * g (y s)‖ ≤ C_f * (k : ℝ) * (J : ℝ) * S := hnorm_jg
            _ ≤ (U : ℝ) / (2 * Real.exp 4) := hCf_tail
            _ = ((U : ℝ) / 2) / Real.exp 4 := by ring
            _ ≤ ((U - q : ℕ) : ℝ) / Real.exp 4 :=
                div_le_div_of_nonneg_right ha0_ge (le_of_lt (Real.exp_pos 4))
        calc ‖Complex.exp ((row.j : ℂ) * g (y s)) -
                ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)‖
            ≤ 2 * Real.exp (-3 * ((U - q : ℕ) : ℝ)) :=
              norm_exp_sub_partial_sum_le ha0_pos hwg
          _ ≤ 2 * Real.exp (-(3 / 2 : ℝ) * (U : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              linarith only [ha0_ge]
      have hbracket :
          ‖(Complex.exp ((row.j : ℂ) * f_val s) - Complex.exp ((row.j : ℂ) * g (y s))) +
            (Complex.exp ((row.j : ℂ) * g (y s)) -
              ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ))‖ ≤
          B_E := by
        have hU_le_KJ : (U : ℝ) ≤ (K : ℝ) * (J : ℝ) := by
          have hk1R : (1 : ℝ) ≤ 40 * (k : ℝ) := by
            have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          have h1 : (1 : ℝ) / (40 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk1R
          have h2 : ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ) ≤ (K : ℝ) * (J : ℝ) := by
            have hKJ_nn : 0 ≤ (K : ℝ) * (J : ℝ) := by positivity
            nlinarith only [h1, hKJ_nn]
          linarith only [hU_le, h2]
        have hexp2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
          rw [← Real.exp_nat_mul] at h2
          norm_num at h2 ⊢
          exact h2
        have hU4R : (4 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU4
        have hexp_half : Real.exp (-(U : ℝ) / 2) ≤ 1 / 4 := by
          calc Real.exp (-(U : ℝ) / 2) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith only [hU4R])
            _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
            _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hexp2_ge4
            _ = 1 / 4 := by norm_num
        have hexp_full : Real.exp (-(U : ℝ)) ≤ 1 / 4 := by
          calc Real.exp (-(U : ℝ)) ≤ Real.exp (-(U : ℝ) / 2) :=
                Real.exp_le_exp.mpr (by linarith only [hU4R])
            _ ≤ 1 / 4 := hexp_half
        calc ‖(Complex.exp ((row.j : ℂ) * f_val s) - Complex.exp ((row.j : ℂ) * g (y s))) +
                (Complex.exp ((row.j : ℂ) * g (y s)) -
                  ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ))‖
            ≤ ‖Complex.exp ((row.j : ℂ) * f_val s) - Complex.exp ((row.j : ℂ) * g (y s))‖ +
              ‖Complex.exp ((row.j : ℂ) * g (y s)) -
                ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ Real.exp (-2 * (K : ℝ) * (J : ℝ)) + 2 * Real.exp (-(3 / 2 : ℝ) * (U : ℝ)) :=
              add_le_add hpart1 hpart2
          _ ≤ Real.exp (-2 * (U : ℝ)) + 2 * Real.exp (-(3 / 2 : ℝ) * (U : ℝ)) :=
              add_le_add (Real.exp_le_exp.mpr (by linarith only [hU_le_KJ])) le_rfl
          _ = Real.exp (-(U : ℝ)) * (Real.exp (-(U : ℝ)) + 2 * Real.exp (-(U : ℝ) / 2)) := by
              rw [mul_add, ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp (-(U : ℝ))) 2,
                mul_assoc, ← Real.exp_add]
              congr 2 <;> ring
          _ ≤ Real.exp (-(U : ℝ)) * (1 / 4 + 2 * (1 / 4)) := by
              refine mul_le_mul_of_nonneg_left (by linarith only [hexp_full, hexp_half])
                (le_of_lt (Real.exp_pos _))
          _ ≤ B_E := by
              dsimp only [B_E]
              nlinarith [Real.exp_pos (-(U : ℝ))]
      have hpre_nn : 0 ≤ |(mvIntBinom (y s) row.nu : ℝ)| *
          (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q := by positivity
      calc |(mvIntBinom (y s) row.nu : ℝ)| * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q *
              ‖(Complex.exp ((row.j : ℂ) * f_val s) - Complex.exp ((row.j : ℂ) * g (y s))) +
                (Complex.exp ((row.j : ℂ) * g (y s)) -
                  ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ))‖
          ≤ |(mvIntBinom (y s) row.nu : ℝ)| * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q * B_E :=
            mul_le_mul_of_nonneg_left hbracket hpre_nn
        _ = B_E * |(mvIntBinom (y s) row.nu : ℝ)| * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q := by
            ring
  have hraw_size : ∀ (row : RowIdx k K J) (s : ColS) (t' : ℕ),
      ‖truncRaw row s t'‖ ≤
        B_A * |(mvIntBinom (y s) row.nu : ℝ)| *
          (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i) := by
    intro row s t'
    dsimp only [truncRaw]
    split_ifs with hlt
    · simp only [norm_zero]; positivity
    · push Not at hlt
      set q := t' - row.i
      have htrunc_eq :
          (∑ H ∈ Finset.range U,
            if q ≤ H then (row.j : ℂ) ^ H * g (y s) ^ (H - q) / (((H - q).factorial : ℕ) : ℂ)
            else 0) =
          (row.j : ℂ) ^ q *
            ∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun H => H - q) (fun N => N + q) ?_ ?_ ?_ ?_ ?_
        · intro H hH
          rw [Finset.mem_filter, Finset.mem_range] at hH
          exact Finset.mem_range.mpr (by omega)
        · intro N hN
          rw [Finset.mem_range] at hN
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro H hH
          rw [Finset.mem_filter] at hH; omega
        · intro N _; omega
        · intro H hH
          rw [Finset.mem_filter] at hH
          rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hH.2]
      rw [htrunc_eq, ← mul_assoc, norm_mul, norm_mul, norm_mul, Complex.norm_intCast,
        Complex.norm_natCast, norm_pow, Complex.norm_natCast]
      have hj_le_J : (row.j : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_of_lt row.1.2.2.2
      have hnorm_jg : ‖(row.j : ℂ) * g (y s)‖ ≤ C_f * (k : ℝ) * (J : ℝ) * S := by
        rw [norm_mul, Complex.norm_natCast]
        calc (row.j : ℝ) * ‖g (y s)‖ ≤ (J : ℝ) * (C_f * (k : ℝ) * S) :=
              mul_le_mul hj_le_J (hg_norm s) (norm_nonneg _) (by positivity)
          _ = C_f * (k : ℝ) * (J : ℝ) * S := by ring
      have hsum_le : ‖∑ N ∈ Finset.range (U - q),
          ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)‖ ≤ B_A := by
        calc ‖∑ N ∈ Finset.range (U - q),
                ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)‖
            ≤ ∑ N ∈ Finset.range (U - q),
                ‖((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)‖ := norm_sum_le _ _
          _ = ∑ N ∈ Finset.range (U - q),
                ‖(row.j : ℂ) * g (y s)‖ ^ N / (N.factorial : ℝ) := by
              refine Finset.sum_congr rfl fun N _ => ?_
              rw [norm_div, norm_pow, Complex.norm_natCast]
          _ ≤ Real.exp ‖(row.j : ℂ) * g (y s)‖ := Real.sum_le_exp_of_nonneg (norm_nonneg _) _
          _ ≤ B_A := Real.exp_le_exp.mpr hnorm_jg
      have hpre_nn : 0 ≤ |(mvIntBinom (y s) row.nu : ℝ)| *
          (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q := by positivity
      calc |(mvIntBinom (y s) row.nu : ℝ)| * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q *
              ‖∑ N ∈ Finset.range (U - q), ((row.j : ℂ) * g (y s)) ^ N / (N.factorial : ℂ)‖
          ≤ |(mvIntBinom (y s) row.nu : ℝ)| * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q * B_A :=
            mul_le_mul_of_nonneg_left hsum_le hpre_nn
        _ = B_A * |(mvIntBinom (y s) row.nu : ℝ)| * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ q := by
            ring
  -- Helper: column weight sum bound
  have hcol_weight : ∀ (row col : RowIdx k K J),
      (lcmUpto b₀ : ℝ) ^ row.i *
        ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
          ((chimPoly b₀ (cols col).2.1).coeff t' : ℝ) *
            (|(mvIntBinom (y (cols col).1) row.nu : ℝ)| *
              (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i)) ≤
      W_val := by
    intro row col
    set s := (cols col).1
    set t := (cols col).2.1
    have ht_le_T : t ≤ T := Nat.lt_succ_iff.mp (cols col).2.2
    have hpull : (lcmUpto b₀ : ℝ) ^ row.i *
        ∑ t' ∈ Finset.range (t + 1),
          ((chimPoly b₀ t).coeff t' : ℝ) *
            (|(mvIntBinom (y s) row.nu : ℝ)| * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i)) =
        |(mvIntBinom (y s) row.nu : ℝ)| *
          ((lcmUpto b₀ : ℝ) ^ row.i *
            (((Polynomial.taylor (row.j : ℚ) (chimPoly b₀ t)).coeff row.i : ℚ) : ℝ)) := by
      have hsum_q := sum_chimCoeff_choose_mul_pow b₀ t row.i row.j
      have hsum_r : (((Polynomial.taylor (row.j : ℚ) (chimPoly b₀ t)).coeff row.i : ℚ) : ℝ) =
          ∑ t' ∈ Finset.range (t + 1),
            ((chimPoly b₀ t).coeff t' : ℝ) * (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i) := by
        rw [← hsum_q]; push_cast; rfl
      rw [hsum_r, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => by ring
    rw [hpull]
    have hnu_le : ∑ r, row.nu r ≤ K := by
      have := row.2; dsimp only [RowIdx.nu, RowIdx.i] at *; omega
    have hi_le : row.i ≤ K := by
      have := row.2; dsimp only [RowIdx.i] at *; omega
    have hj_lt : row.j < J := row.1.2.2.2
    have ht_real : (t : ℝ) ≤ δ * (K : ℝ) * (J : ℝ) :=
      le_trans (by exact_mod_cast ht_le_T) hT_le
    have h1 := hbinom_bound s row.nu hnu_le
    have h2_raw := lem_col_transform_size hK1 hJ1 hδ0 hδ1 hδJ_ge2 hi_le hj_lt ht_real
    have h2 : (lcmUpto b₀ : ℝ) ^ row.i *
        (((Polynomial.taylor (row.j : ℚ) (chimPoly b₀ t)).coeff row.i : ℚ) : ℝ) ≤
        Real.exp (8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
      rw [hb₀_eq]; exact h2_raw
    have h2_nn : 0 ≤ (lcmUpto b₀ : ℝ) ^ row.i *
        (((Polynomial.taylor (row.j : ℚ) (chimPoly b₀ t)).coeff row.i : ℚ) : ℝ) := by
      obtain ⟨n, hn⟩ := lem_col_transform_int hb₀1 row.i row.j t
      have hcast : (lcmUpto b₀ : ℝ) ^ row.i *
          (((Polynomial.taylor (row.j : ℚ) (chimPoly b₀ t)).coeff row.i : ℚ) : ℝ) = (n : ℝ) := by
        have := congr_arg (Rat.cast (K := ℝ)) hn
        simpa using this
      rw [hcast]; positivity
    calc |(mvIntBinom (y s) row.nu : ℝ)| *
            ((lcmUpto b₀ : ℝ) ^ row.i *
              (((Polynomial.taylor (row.j : ℚ) (chimPoly b₀ t)).coeff row.i : ℚ) : ℝ))
        ≤ Real.exp (C_bin * (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ)))) *
            Real.exp (8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) :=
          mul_le_mul h1 h2 h2_nn (by positivity)
      _ = W_val := (Real.exp_add _ _).symm
  have hE_bound : ∀ row col : RowIdx k K J, ‖M_tilde row col - A_tilde row col‖ ≤ B_E * W_val := by
    intro row col
    set s := (cols col).1
    set t := (cols col).2.1
    have htT : t ≤ T := Nat.lt_succ_iff.mp (cols col).2.2
    have hM_eq : M_tilde row col =
        (lcmUpto b₀ : ℂ) ^ row.i *
          ∑ t' ∈ Finset.range (t + 1),
            ((chimPoly b₀ t).coeff t' : ℂ) * σ (interpEntry (y s) (ψ_val s) row.nu row.i row.j t') := by
      simp only [M_tilde, Matrix.of_apply, transformedEntry_eq_sum]
      rw [σ.map_mul, σ.map_pow, map_natCast σ, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [σ.map_mul, map_ratCast]
    have hsub : M_tilde row col - A_tilde row col =
        (lcmUpto b₀ : ℂ) ^ row.i *
          ∑ t' ∈ Finset.range (t + 1),
            ((chimPoly b₀ t).coeff t' : ℂ) *
              (σ (interpEntry (y s) (ψ_val s) row.nu row.i row.j t') - truncRaw row s t') := by
      rw [hM_eq]
      simp only [A_tilde, Matrix.of_apply]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t' _ => by ring
    rw [hsub, norm_mul, norm_pow, Complex.norm_natCast]
    calc (lcmUpto b₀ : ℝ) ^ row.i *
            ‖∑ t' ∈ Finset.range (t + 1),
              ((chimPoly b₀ t).coeff t' : ℂ) *
                (σ (interpEntry (y s) (ψ_val s) row.nu row.i row.j t') - truncRaw row s t')‖
        ≤ (lcmUpto b₀ : ℝ) ^ row.i *
            ∑ t' ∈ Finset.range (t + 1),
              ‖((chimPoly b₀ t).coeff t' : ℂ) *
                (σ (interpEntry (y s) (ψ_val s) row.nu row.i row.j t') - truncRaw row s t')‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (lcmUpto b₀ : ℝ) ^ row.i *
            ∑ t' ∈ Finset.range (t + 1),
              ((chimPoly b₀ t).coeff t' : ℝ) *
                (B_E * |(mvIntBinom (y s) row.nu : ℝ)| *
                  (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' ht' => ?_) (by positivity)
          have ht'_le_T : t' ≤ T := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')) htT
          have hc_nn : (0 : ℝ) ≤ ((chimPoly b₀ t).coeff t' : ℝ) := by
            exact_mod_cast chimPoly_coeff_nonneg hb₀1 t t'
          rw [norm_mul, Complex.norm_ratCast, abs_of_nonneg hc_nn]
          exact mul_le_mul_of_nonneg_left (hraw_err row s t' ht'_le_T) hc_nn
      _ = B_E * ((lcmUpto b₀ : ℝ) ^ row.i *
            ∑ t' ∈ Finset.range (t + 1),
              ((chimPoly b₀ t).coeff t' : ℝ) *
                (|(mvIntBinom (y s) row.nu : ℝ)| *
                  (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => by ring
      _ ≤ B_E * W_val := mul_le_mul_of_nonneg_left (hcol_weight row col) (le_of_lt hBE0)
  have hA_bound : ∀ row col : RowIdx k K J, ‖A_tilde row col‖ ≤ B_A * W_val := by
    intro row col
    set s := (cols col).1
    set t := (cols col).2.1
    simp only [A_tilde, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_natCast]
    calc (lcmUpto b₀ : ℝ) ^ row.i *
            ‖∑ t' ∈ Finset.range (t + 1), ((chimPoly b₀ t).coeff t' : ℂ) * truncRaw row s t'‖
        ≤ (lcmUpto b₀ : ℝ) ^ row.i *
            ∑ t' ∈ Finset.range (t + 1), ‖((chimPoly b₀ t).coeff t' : ℂ) * truncRaw row s t'‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (lcmUpto b₀ : ℝ) ^ row.i *
            ∑ t' ∈ Finset.range (t + 1),
              ((chimPoly b₀ t).coeff t' : ℝ) *
                (B_A * |(mvIntBinom (y s) row.nu : ℝ)| *
                  (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t' _ => ?_) (by positivity)
          have hc_nn : (0 : ℝ) ≤ ((chimPoly b₀ t).coeff t' : ℝ) := by
            exact_mod_cast chimPoly_coeff_nonneg hb₀1 t t'
          rw [norm_mul, Complex.norm_ratCast, abs_of_nonneg hc_nn]
          exact mul_le_mul_of_nonneg_left (hraw_size row s t') hc_nn
      _ = B_A * ((lcmUpto b₀ : ℝ) ^ row.i *
            ∑ t' ∈ Finset.range (t + 1),
              ((chimPoly b₀ t).coeff t' : ℝ) *
                (|(mvIntBinom (y s) row.nu : ℝ)| *
                  (Nat.choose t' row.i : ℝ) * (row.j : ℝ) ^ (t' - row.i))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => by ring
      _ ≤ B_A * W_val := mul_le_mul_of_nonneg_left (hcol_weight row col) (by linarith only [hBA1])
  -- Step 3: Reindex to Fin M_card and apply norm_det_add_low_rank_le
  let eM : Fin M_card ≃ RowIdx k K J := (Fintype.equivFin (RowIdx k K J)).symm
  let A_fin : Matrix (Fin M_card) (Fin M_card) ℂ := Matrix.reindex eM.symm eM.symm A_tilde
  let E_fin : Matrix (Fin M_card) (Fin M_card) ℂ :=
    Matrix.reindex eM.symm eM.symm (M_tilde - A_tilde)
  have hsum_fin : (A_fin + E_fin).det = σ Δ := by
    have hadd : A_fin + E_fin = Matrix.reindex eM.symm eM.symm M_tilde := by
      ext i j; simp [A_fin, E_fin]
    rw [hadd, Matrix.det_reindex_self]
    let M_E : Matrix (RowIdx k K J) (RowIdx k K J) E :=
      Matrix.of fun row col =>
        transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
          row.nu row.i row.j (cols col).2.1
    have h1 : M_tilde = σ.mapMatrix M_E := Matrix.ext fun row col => rfl
    rw [h1, ← RingHom.map_det]
  have hdet_bound := norm_det_add_low_rank_le hM1 h2N_lt_M A_fin E_fin
    (fun i l => φ (eM i) l) (fun l j => ψ_f l (eM j))
    (fun i j => hA_fact (eM i) (eM j))
    hBA1 hBE0 hBE1 (fun _ => W_val) (fun _ => hW1)
    (fun i j => hA_bound (eM i) (eM j))
    (fun i j => hE_bound (eM i) (eM j))
  rw [hsum_fin, Finset.prod_const, Finset.card_fin] at hdet_bound
  -- Step 4: Take Real.log and divide by M_card
  have hσΔ_ne : σ Δ ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hΔ_ne
  have hσΔ_pos : 0 < ‖σ Δ‖ := norm_pos_iff.mpr hσΔ_ne
  have hlog_le := Real.log_le_log hσΔ_pos hdet_bound
  have hlog_rhs :
      Real.log ((2 : ℝ) ^ M_card * ((M_card : ℝ) ^ ((M_card : ℝ) / 2)) * B_A ^ M_card *
          (Real.rpow B_E ((M_card : ℝ) / 2)) * W_val ^ M_card) =
        (M_card : ℝ) * (-(U : ℝ) / 2 + Real.log 2 + (1 / 2 : ℝ) * Real.log (M_card : ℝ) +
          C_f * (k : ℝ) * (J : ℝ) * S +
          C_bin * (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
          8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ M_card := by positivity
    have hp2 : (0 : ℝ) < (M_card : ℝ) ^ ((M_card : ℝ) / 2) := Real.rpow_pos_of_pos hM_pos _
    have hp3 : (0 : ℝ) < B_A ^ M_card := pow_pos (by linarith only [hBA1]) _
    have hp4 : (0 : ℝ) < B_E ^ ((M_card : ℝ) / 2) := Real.rpow_pos_of_pos hBE0 _
    have hp5 : (0 : ℝ) < W_val ^ M_card := pow_pos (by linarith only [hW1]) _
    rw [show Real.rpow B_E ((M_card : ℝ) / 2) = B_E ^ ((M_card : ℝ) / 2) from rfl,
      Real.log_mul (by positivity) (ne_of_gt hp5),
      Real.log_mul (by positivity) (ne_of_gt hp4),
      Real.log_mul (by positivity) (ne_of_gt hp3),
      Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2),
      Real.log_pow, Real.log_rpow hM_pos, Real.log_pow, Real.log_rpow hBE0, Real.log_pow]
    dsimp only [B_A, B_E, W_val]
    rw [Real.log_exp, Real.log_exp, Real.log_exp]
    ring
  rw [hlog_rhs] at hlog_le
  rw [div_le_iff₀ hM_pos]
  linarith only [hlog_le]

private lemma complex_coeff_absorb
    {k R : ℕ} (hk2 : 2 ≤ k) (hkR : k ≤ R)
    {D₀ F₀ Z₀ K_red C_base C_aug : ℝ}
    (hD₀1 : 1 ≤ D₀) (hF₀1 : 1 ≤ F₀) (hZ₀100 : 100 ≤ Z₀)
    (hK_red1 : 1 ≤ K_red)
    (h16Z : 16 * Z₀ ≤ C_base)
    (hCaug_ge : C_base * K_red * max D₀ F₀ * 16 ≤ C_aug) :
    16 * Z₀ * (k : ℝ) ^ 4 * (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * K_red *
        (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k) ≤
      (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by
  have hk4_le_16k : (k : ℝ) ^ 4 ≤ 16 ^ k := by
    have hnat : k ^ 4 ≤ 16 ^ k := by
      clear * - hk2
      induction k, hk2 using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        calc (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ = 16 * n ^ 4 := by ring
          _ ≤ 16 * 16 ^ n := Nat.mul_le_mul_left 16 ih
          _ = 16 ^ (n + 1) := by rw [pow_succ, mul_comm]
    exact_mod_cast hnat
  have hFk_le : (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k ≤ (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    refine mul_le_mul (le_max_right D₀ F₀)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkR) (by norm_num))
      (by positivity) (by positivity)
  have hD_le : (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k) ≤
      (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (R - k)
    exact mul_le_mul_of_nonneg_right (le_max_left D₀ F₀) (by positivity)
  have h16Z_le : 16 * Z₀ * K_red ≤ C_base * K_red :=
    mul_le_mul_of_nonneg_right h16Z (by linarith only [hK_red1])
  have h1_le_CK : 1 ≤ C_base * K_red :=
    one_le_mul_of_one_le_of_one_le (by linarith only [h16Z, hZ₀100]) hK_red1
  have hpow_comb : (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ k *
      (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k) =
      (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by
    rw [← pow_add, Nat.add_sub_cancel' hkR]
  have h16_le : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hkR
  have hCK_le : C_base * K_red ≤ (C_base * K_red) ^ R := le_self_pow₀ h1_le_CK (by omega)
  calc 16 * Z₀ * (k : ℝ) ^ 4 * (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * K_red *
          (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k)
      = (16 * Z₀ * K_red) * (k : ℝ) ^ 4 *
          ((F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k)) := by ring
    _ ≤ (C_base * K_red) * 16 ^ k *
          ((max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ k *
            (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k)) := by gcongr
    _ = (C_base * K_red) * 16 ^ k * (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by
        rw [hpow_comb]
    _ ≤ (C_base * K_red) ^ R * 16 ^ R * (max D₀ F₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by gcongr
    _ = ((C_base * K_red * max D₀ F₀ * 16) * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by
        refine pow_le_pow_left₀ (by positivity) ?_ R
        exact mul_le_mul_of_nonneg_right hCaug_ge (by positivity)

private lemma complex_r_plus_two_absorb {r : ℕ} (hr : 1 ≤ r) {C_aug C_extra : ℝ}
    (hC_aug : 1 ≤ C_aug) (hC_extra : 1 ≤ C_extra) :
    C_extra * (C_aug * ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ^ (r + 2) ≤
      ((C_extra * C_aug ^ 3 * 124416) * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr2_le : ((r + 2 : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by
    push_cast; linarith only [hr1]
  have hr2_pow : ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ (3 : ℝ) ^ ((5 : ℝ) / 2) * (r : ℝ) ^ ((5 : ℝ) / 2) := by
    calc ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)
        ≤ (3 * (r : ℝ)) ^ ((5 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hr2_le (by norm_num)
      _ = (3 : ℝ) ^ ((5 : ℝ) / 2) * (r : ℝ) ^ ((5 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
  have h3_52 : (3 : ℝ) ^ ((5 : ℝ) / 2) ≤ 16 := by
    have h1 : (3 : ℝ) ^ ((5 : ℝ) / 2) ≤ (3 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (3 : ℝ) ^ (3 : ℝ) = (27 : ℝ) := by norm_num
    -- Wait: 3^(5/2) = 9 * sqrt 3 ≤ 9 * 2 = 18! Let's bound by 16? No, 9*1.732 = 15.588 ≤ 16!
    -- Even easier: (3^(5/2))^2 = 3^5 = 243 ≤ 256 = 16^2!
    have hsq : ((3 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (243 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((5 : ℝ) / 2), hsq]
  have hbase_le : C_aug * ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤
      (C_aug * 16) * (r : ℝ) ^ ((5 : ℝ) / 2) := by
    calc C_aug * ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)
        ≤ C_aug * ((3 : ℝ) ^ ((5 : ℝ) / 2) * (r : ℝ) ^ ((5 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hr2_pow (by positivity)
      _ ≤ C_aug * (16 * (r : ℝ) ^ ((5 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3_52 (by positivity)) (by positivity)
      _ = (C_aug * 16) * (r : ℝ) ^ ((5 : ℝ) / 2) := by ring
  have hr2_sq : (((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = ((r + 2 : ℕ) : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr5_le : ((r + 2 : ℕ) : ℝ) ^ 5 ≤ 243 * 32 ^ r := by
    have hr_le_2r : r ≤ 2 ^ r := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hr5_nat : r ^ 5 ≤ 32 ^ r := by
      calc r ^ 5 ≤ (2 ^ r) ^ 5 := Nat.pow_le_pow_left hr_le_2r 5
        _ = (2 ^ 5) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 32 ^ r := by norm_num
    calc ((r + 2 : ℕ) : ℝ) ^ 5 ≤ (3 * (r : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hr2_le 5
      _ = 243 * (r : ℝ) ^ 5 := by ring
      _ ≤ 243 * (32 : ℝ) ^ r := by exact_mod_cast Nat.mul_le_mul_left 243 hr5_nat
  have h1 : C_extra * (C_aug * ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ^ (r + 2) =
      C_extra * C_aug ^ 2 * (((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 *
        (C_aug * ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
    rw [pow_add, mul_pow]; ring
  rw [h1, hr2_sq]
  have h243_le : (243 : ℝ) ≤ (243 : ℝ) ^ r := le_self_pow₀ (by norm_num) (by omega)
  have hCex_le : C_extra ≤ C_extra ^ r := le_self_pow₀ hC_extra (by omega)
  have hCaug2_le : C_aug ^ 2 ≤ (C_aug ^ 2) ^ r := le_self_pow₀ (one_le_pow₀ hC_aug) (by omega)
  calc C_extra * C_aug ^ 2 * ((r + 2 : ℕ) : ℝ) ^ 5 *
          (C_aug * ((r + 2 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ^ r
      ≤ C_extra * C_aug ^ 2 * (243 * (32 : ℝ) ^ r) *
          ((C_aug * 16) * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
        gcongr
    _ = (C_extra * C_aug ^ 2 * 243) * (32 : ℝ) ^ r *
          ((C_aug * 16) * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by ring
    _ ≤ (C_extra ^ r * (C_aug ^ 2) ^ r * (243 : ℝ) ^ r) * (32 : ℝ) ^ r *
          ((C_aug * 16) * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by gcongr
    _ = ((C_extra * C_aug ^ 3 * 124416) * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
        rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1; ring

private lemma complex_bound_Y_lt_four_KJ
    {E : Type} [Field E] [NumberField E] (σ : E →+* ℂ)
    {d₀ R k K J T U b₀_p : ℕ} (hk2 : 2 ≤ k) (hK_ge_k : k ≤ K) (hK1 : 1 ≤ K) (hJ1 : 1 ≤ J)
    (hU4 : 4 ≤ U) (hb₀1 : 1 ≤ b₀_p)
    {c₀ C C₆ C_bin C_f C_proj C_tot δ₀ Q₀ Z₀ δ S B₀ v_cov L' Y : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hC₆ : 0 < C₆) (hC_bin : 0 < C_bin)
    (hC_f : 0 < C_f) (hC_proj : 0 < C_proj) (hC_tot : 0 < C_tot)
    (hC_f_eq : C_f = 2 * ((d₀ : ℝ) * C + 1))
    (hC_proj_eq : C_proj = 4 / c₀)
    (hC_tot_eq : C_tot = C₆ + C_bin + 8 + C_f + 2)
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδ₀_small : δ₀ ≤ (Real.log 2 / (61440 * C_tot + 1)) ^ 2)
    (hQ₀ : 1 ≤ Q₀) (hQ₀_Ctot : 5120 * C_tot + 1 ≤ Q₀)
    (hQ₀_Cf : 160 * Real.exp 4 * C_f ≤ Q₀) (hQ₀_Cproj : C_proj ≤ Q₀)
    (hZ₀100 : 100 ≤ Z₀) (hZ₀_C : (15360 * C_tot / Real.log 2 + 1) ^ 2 ≤ Z₀)
    (hδ_eq : δ = δ₀ / (k : ℝ) ^ 2)
    (hS_eq : S = (K : ℝ) / (Q₀ * (k : ℝ) ^ 2))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδJ_ge2 : 2 ≤ δ * (J : ℝ))
    (hT_le : (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ))
    (hT_le_U2 : (T : ℝ) ≤ (U : ℝ) / 2)
    (hU_ge_half : ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ) / 2 ≤ (U : ℝ))
    (hU_le : (U : ℝ) ≤ ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ))
    (hJ_ge_expr : Z₀ * (k : ℝ) ^ 4 * (1 + L') ≤ (J : ℝ))
    (hJ_ge_Z0k4 : Z₀ * (k : ℝ) ^ 4 ≤ (J : ℝ))
    (hJ_big : 16 * (k : ℝ) ≤ (J : ℝ))
    (hv_cov_pos : 0 < v_cov) (hB₀_ge_c₀ : c₀ ≤ B₀) (hL'_ge1 : 1 ≤ L')
    (hL'_eq : L' = 1 + logPlus (B₀ / v_cov))
    (hb₀_eq : b₀_p = Nat.floor (δ * (J : ℝ)))
    (Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin R)))
    (b₀ : Λ₀) (ψ₀ : Multiplicative Λ₀ →* Eˣ)
    (f_lin : EuclideanSpace ℝ (Fin R) →ₗ[ℝ] ℂ)
    (ι : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin R))
    (Λ_fin : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ_fin] [IsZLattice ℝ Λ_fin]
    (b_fin : Λ_fin)
    (hι_mem : ∀ x ∈ Λ_fin, ι x ∈ Λ₀)
    (hιb : ι (b_fin : EuclideanSpace ℝ (Fin k)) = (b₀ : EuclideanSpace ℝ (Fin R)))
    (hB_fin_eq : ‖(b_fin : EuclideanSpace ℝ (Fin k))‖ = B₀)
    (hψ₀_ht : ∀ s : Λ₀, weilHeight (ψ₀ (Multiplicative.ofAdd s) : E) ≤
      C * ‖(s : EuclideanSpace ℝ (Fin R))‖)
    (hf_lin_exp : ∀ s : Λ₀, Complex.exp (f_lin (s : EuclideanSpace ℝ (Fin R))) =
      σ (ψ₀ (Multiplicative.ofAdd s) : E))
    (hf_lin_norm : ∀ x : EuclideanSpace ℝ (Fin R), ‖f_lin x‖ ≤ ((d₀ : ℝ) * C + 1) * ‖x‖)
    (hf_lin_b₀_exp : ‖f_lin (b₀ : EuclideanSpace ℝ (Fin R))‖ ≤ 2 * Real.exp (-Y))
    (y : Λ_fin →+ (Fin (k - 1) → ℤ))
    (hy_bound : ∀ (s : Λ_fin) (j : Fin (k - 1)),
      |(y s j : ℝ)| ≤ (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) *
        (‖(b_fin : EuclideanSpace ℝ (Fin k))‖ / v_cov) * ‖(s : EuclideanSpace ℝ (Fin k))‖)
    (w_lift : Fin (k - 1) → Λ_fin)
    (hdecomp_s : ∀ s : Λ_fin, ∃ m_s : ℤ,
      s = m_s • b_fin + ∑ idx : Fin (k - 1), (y s idx) • w_lift idx)
    (hbinom_bound : ∀ (s : sumsetKPlusOne Λ_fin S) (ν : Fin (k - 1) → ℕ), ∑ r, ν r ≤ K →
      |(mvIntBinom (y s.1) ν : ℝ)| ≤
        Real.exp (C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v_cov)) + (k : ℝ) * Real.log (2 * (k : ℝ)))))
    (cols : RowIdx k K J → sumsetKPlusOne Λ_fin S × Fin (T + 1))
    (hΔ_ne : (Matrix.of fun (row col : RowIdx k K J) =>
      transformedEntry b₀_p (y (cols col).1.1)
        (ψ₀ (Multiplicative.ofAdd ⟨ι (cols col).1.1.1, hι_mem _ (cols col).1.1.2⟩) : E)
        row.nu row.i row.j (cols col).2.1).det ≠ 0)
    (hglob_raw :
      -((NumberField.InfinitePlace.mk σ).mult : ℝ) *
          Real.log ‖σ (Matrix.of fun (row col : RowIdx k K J) =>
            transformedEntry b₀_p (y (cols col).1.1)
              (ψ₀ (Multiplicative.ofAdd ⟨ι (cols col).1.1.1, hι_mem _ (cols col).1.1.2⟩) : E)
              row.nu row.i row.j (cols col).2.1).det‖ /
          (Fintype.card (RowIdx k K J) : ℝ) ≤
        C₆ * ((K : ℝ) * ((1 + logPlus (B₀ / v_cov)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
          Real.log (Fintype.card (RowIdx k K J) : ℝ) + 1 * (k : ℝ) * (J : ℝ) * S +
          δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ))) :
    Y < 4 * (K : ℝ) * (J : ℝ) := by
  classical
  by_contra hY_ge
  push Not at hY_ge
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hc₀ hB₀_ge_c₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS_nn : 0 ≤ S := by rw [hS_eq]; positivity
  have hSK : S ≤ (K : ℝ) := by
    rw [hS_eq, div_le_iff₀ (by positivity)]
    have hQ1 : 1 ≤ Q₀ * (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
      nlinarith only [hQ₀, this]
    nlinarith only [hQ1, hK_pos]
  let f_fin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℂ := f_lin.comp ι.toLinearMap
  let f₀ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℂ :=
    { toFun := fun x => f_fin x - ((@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) x / B₀ ^ 2 : ℝ) : ℂ) *
        f_fin (b_fin : EuclideanSpace ℝ (Fin k))
      map_add' := fun x₁ x₂ => by
        rw [map_add, inner_add_right, add_div, Complex.ofReal_add]
        ring
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, map_smul, inner_smul_right, mul_div_assoc,
          Complex.real_smul, Complex.ofReal_mul]
        ring }
  have hf₀_apply : ∀ x : EuclideanSpace ℝ (Fin k),
      f₀ x = f_fin x - ((@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) x / B₀ ^ 2 : ℝ) : ℂ) *
        f_fin (b_fin : EuclideanSpace ℝ (Fin k)) := fun _ => rfl
  have hf₀_b : f₀ (b_fin : EuclideanSpace ℝ (Fin k)) = 0 := by
    rw [hf₀_apply, real_inner_self_eq_norm_sq, hB_fin_eq, div_self (pow_ne_zero 2 (ne_of_gt hB₀_pos))]
    simp
  have hf₀_norm : ∀ x : EuclideanSpace ℝ (Fin k), ‖f₀ x‖ ≤ ((d₀ : ℝ) * C + 1) * ‖x‖ := by
    intro x
    let α : ℝ := @inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) x / B₀ ^ 2
    have hrew : f₀ x = f_fin (x - α • (b_fin : EuclideanSpace ℝ (Fin k))) := by
      rw [hf₀_apply, map_sub, map_smul, Complex.real_smul]
    rw [hrew]
    have horth_norm : ‖x - α • (b_fin : EuclideanSpace ℝ (Fin k))‖ ≤ ‖x‖ := by
      have hsq : ‖x - α • (b_fin : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hB_fin_eq, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm]
        have hB0ne : B₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hB₀_pos)
        have hcalc : -2 * (α * @inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) x) +
            α ^ 2 * B₀ ^ 2 = -(@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) x) ^ 2 / B₀ ^ 2 := by
          dsimp only [α]; field_simp [hB0ne]; ring
        have hnonpos : -(@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) x) ^ 2 / B₀ ^ 2 ≤ 0 := by
          rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith only [hcalc, hnonpos]
      nlinarith [norm_nonneg (x - α • (b_fin : EuclideanSpace ℝ (Fin k))), norm_nonneg x]
    calc ‖f_fin (x - α • (b_fin : EuclideanSpace ℝ (Fin k)))‖
        = ‖f_lin (ι (x - α • (b_fin : EuclideanSpace ℝ (Fin k))))‖ := rfl
      _ ≤ ((d₀ : ℝ) * C + 1) * ‖ι (x - α • (b_fin : EuclideanSpace ℝ (Fin k)))‖ := hf_lin_norm _
      _ = ((d₀ : ℝ) * C + 1) * ‖x - α • (b_fin : EuclideanSpace ℝ (Fin k))‖ := by rw [ι.norm_map]
      _ ≤ ((d₀ : ℝ) * C + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_left horth_norm (by positivity)
  let g_coeff : Fin (k - 1) → ℂ := fun idx => f₀ (w_lift idx : EuclideanSpace ℝ (Fin k))
  have hg_eq_f₀ : ∀ s : Λ_fin,
      ∑ idx : Fin (k - 1), (y s idx : ℂ) * g_coeff idx =
        f₀ (s : EuclideanSpace ℝ (Fin k)) := by
    intro s
    obtain ⟨m_s, hm_s⟩ := hdecomp_s s
    have hs_coe : (s : EuclideanSpace ℝ (Fin k)) =
        (m_s : ℝ) • (b_fin : EuclideanSpace ℝ (Fin k)) +
          ∑ idx : Fin (k - 1), ((y s idx : ℤ) : ℝ) • (w_lift idx : EuclideanSpace ℝ (Fin k)) := by
      conv_lhs => rw [hm_s]
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Int.cast_smul_eq_zsmul]
    rw [hs_coe, map_add, map_smul, hf₀_b, smul_zero, zero_add, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, Complex.real_smul]
    simp [g_coeff]
  have hsumset_norm : ∀ s : sumsetKPlusOne Λ_fin S,
      ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ ≤ ((k + 1 : ℝ) * S) := by
    intro ⟨s, f, hf_norm, hs_eq⟩
    change ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ ((k + 1 : ℝ) * S)
    rw [hs_eq]
    have hval : ((∑ i : Fin (k + 1), f i : Λ_fin) : EuclideanSpace ℝ (Fin k)) =
        ∑ i : Fin (k + 1), (f i : EuclideanSpace ℝ (Fin k)) := by simp
    rw [hval]
    calc ‖∑ i : Fin (k + 1), (f i : EuclideanSpace ℝ (Fin k))‖
        ≤ ∑ i : Fin (k + 1), ‖(f i : EuclideanSpace ℝ (Fin k))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (k + 1), S := Finset.sum_le_sum fun i _ => hf_norm i
      _ = ((k + 1 : ℝ) * S) := by simp
  have hk1_le_2k : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by linarith only [hk2R]
  have hf_exp_s : ∀ s : sumsetKPlusOne Λ_fin S,
      Complex.exp (f_fin (s.1 : EuclideanSpace ℝ (Fin k))) =
        σ (ψ₀ (Multiplicative.ofAdd ⟨ι s.1.1, hι_mem _ s.1.2⟩) : E) := by
    intro s
    exact hf_lin_exp ⟨ι s.1.1, hι_mem _ s.1.2⟩
  have hf_norm_s : ∀ s : sumsetKPlusOne Λ_fin S,
      ‖f_fin (s.1 : EuclideanSpace ℝ (Fin k))‖ ≤ C_f * (k : ℝ) * S := by
    intro s
    calc ‖f_fin (s.1 : EuclideanSpace ℝ (Fin k))‖
        = ‖f_lin (ι s.1.1)‖ := rfl
      _ ≤ ((d₀ : ℝ) * C + 1) * ‖ι s.1.1‖ := hf_lin_norm _
      _ = ((d₀ : ℝ) * C + 1) * ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ := by rw [ι.norm_map]
      _ ≤ ((d₀ : ℝ) * C + 1) * ((k + 1 : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (hsumset_norm s) (by positivity)
      _ ≤ ((d₀ : ℝ) * C + 1) * (2 * (k : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1_le_2k hS_nn) (by positivity)
      _ = C_f * (k : ℝ) * S := by rw [hC_f_eq]; ring
  have hg_norm_s : ∀ s : sumsetKPlusOne Λ_fin S,
      ‖∑ idx : Fin (k - 1), (y s.1 idx : ℂ) * g_coeff idx‖ ≤ C_f * (k : ℝ) * S := by
    intro s
    rw [hg_eq_f₀ s.1]
    calc ‖f₀ (s.1 : EuclideanSpace ℝ (Fin k))‖
        ≤ ((d₀ : ℝ) * C + 1) * ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ := hf₀_norm _
      _ ≤ ((d₀ : ℝ) * C + 1) * ((k + 1 : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (hsumset_norm s) (by positivity)
      _ ≤ ((d₀ : ℝ) * C + 1) * (2 * (k : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk1_le_2k hS_nn) (by positivity)
      _ = C_f * (k : ℝ) * S := by rw [hC_f_eq]; ring
  have hfg_diff_s : ∀ s : sumsetKPlusOne Λ_fin S,
      ‖f_fin (s.1 : EuclideanSpace ℝ (Fin k)) -
          ∑ idx : Fin (k - 1), (y s.1 idx : ℂ) * g_coeff idx‖ ≤
        C_proj * (k : ℝ) * S * Real.exp (-Y) := by
    intro s
    rw [hg_eq_f₀ s.1, hf₀_apply, sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (pow_pos hB₀_pos 2)]
    have hcs : |@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) (s.1 : EuclideanSpace ℝ (Fin k))| ≤
        B₀ * ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [← hB_fin_eq]; exact abs_real_inner_le_norm _ _
    have hfb : ‖f_fin (b_fin : EuclideanSpace ℝ (Fin k))‖ ≤ 2 * Real.exp (-Y) := by
      have h1 : f_fin (b_fin : EuclideanSpace ℝ (Fin k)) = f_lin (b₀ : EuclideanSpace ℝ (Fin R)) := by
        simp [f_fin, hιb]
      rw [h1]
      exact hf_lin_b₀_exp
    have hdiv_le : |@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) (s.1 : EuclideanSpace ℝ (Fin k))| /
        B₀ ^ 2 ≤ (1 / c₀) * ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ := by
      calc |@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) (s.1 : EuclideanSpace ℝ (Fin k))| / B₀ ^ 2
          ≤ (B₀ * ‖(s.1 : EuclideanSpace ℝ (Fin k))‖) / B₀ ^ 2 :=
            div_le_div_of_nonneg_right hcs (by positivity)
        _ = ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ / B₀ := by
            rw [pow_two, mul_div_mul_left _ _ (ne_of_gt hB₀_pos)]
        _ ≤ ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ / c₀ :=
            div_le_div_of_nonneg_left (norm_nonneg _) hc₀ hB₀_ge_c₀
        _ = (1 / c₀) * ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ := by ring
    calc |@inner ℝ _ _ (b_fin : EuclideanSpace ℝ (Fin k)) (s.1 : EuclideanSpace ℝ (Fin k))| / B₀ ^ 2 *
            ‖f_fin (b_fin : EuclideanSpace ℝ (Fin k))‖
        ≤ ((1 / c₀) * ‖(s.1 : EuclideanSpace ℝ (Fin k))‖) * (2 * Real.exp (-Y)) :=
          mul_le_mul hdiv_le hfb (norm_nonneg _) (by positivity)
      _ ≤ ((1 / c₀) * ((k + 1 : ℝ) * S)) * (2 * Real.exp (-Y)) := by gcongr; exact hsumset_norm s
      _ ≤ ((1 / c₀) * (2 * (k : ℝ) * S)) * (2 * Real.exp (-Y)) := by gcongr
      _ = C_proj * (k : ℝ) * S * Real.exp (-Y) := by rw [hC_proj_eq]; ring
  have hCf_tail : C_f * (k : ℝ) * (J : ℝ) * S ≤ (U : ℝ) / (2 * Real.exp 4) := by
    have h1 : C_f * (k : ℝ) * (J : ℝ) * S = (C_f / Q₀) * ((K : ℝ) * (J : ℝ) / (k : ℝ)) := by
      rw [hS_eq]; field_simp [ne_of_gt hk_pos, show (0 : ℝ) < Q₀ by linarith only [hQ₀]]
    have h2 : C_f / Q₀ ≤ 1 / (160 * Real.exp 4) := by
      rw [div_le_div_iff₀ (by linarith only [hQ₀]) (by positivity)]
      linarith only [hQ₀_Cf]
    have h3 : (1 / (160 * Real.exp 4)) * ((K : ℝ) * (J : ℝ) / (k : ℝ)) =
        (((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ) / 2) / (2 * Real.exp 4) := by ring
    calc C_f * (k : ℝ) * (J : ℝ) * S
        = (C_f / Q₀) * ((K : ℝ) * (J : ℝ) / (k : ℝ)) := h1
      _ ≤ (1 / (160 * Real.exp 4)) * ((K : ℝ) * (J : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ) / 2) / (2 * Real.exp 4) := h3
      _ ≤ (U : ℝ) / (2 * Real.exp 4) :=
          div_le_div_of_nonneg_right hU_ge_half (by positivity)
  have hCf_half : C_f * (k : ℝ) * (J : ℝ) * S ≤ (1 / 2 : ℝ) * (K : ℝ) * (J : ℝ) := by
    have h1 : (U : ℝ) / (2 * Real.exp 4) ≤ (U : ℝ) := by
      have hexp4 : (1 : ℝ) ≤ 2 * Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      exact div_le_self (Nat.cast_nonneg U) hexp4
    have h2 : (U : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) * (J : ℝ) := by
      have hη_le : (1 : ℝ) / (40 * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hk2R]
      have h3 : ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) * (J : ℝ) := by
        gcongr
      linarith only [hU_le, h3]
    linarith only [hCf_tail, h1, h2]
  have hCproj_le : C_proj * (k : ℝ) * (J : ℝ) * S ≤ (K : ℝ) * (J : ℝ) := by
    have h1 : C_proj * (k : ℝ) * (J : ℝ) * S = (C_proj / Q₀) * ((K : ℝ) * (J : ℝ) / (k : ℝ)) := by
      rw [hS_eq]; field_simp [ne_of_gt hk_pos, show (0 : ℝ) < Q₀ by linarith only [hQ₀]]
    have h2 : C_proj / Q₀ ≤ 1 := by rw [div_le_one (by linarith only [hQ₀])]; exact hQ₀_Cproj
    have h3 : (K : ℝ) * (J : ℝ) / (k : ℝ) ≤ (K : ℝ) * (J : ℝ) :=
      div_le_self (by positivity) (by linarith only [hk2R])
    calc C_proj * (k : ℝ) * (J : ℝ) * S
        = (C_proj / Q₀) * ((K : ℝ) * (J : ℝ) / (k : ℝ)) := h1
      _ ≤ 1 * ((K : ℝ) * (J : ℝ)) := mul_le_mul h2 h3 (by positivity) zero_le_one
      _ = (K : ℝ) * (J : ℝ) := one_mul _
  set M_card : ℕ := Fintype.card (RowIdx k K J)
  have hM_card : M_card = J * Nat.choose (K + k) k := card_rowIdx k K J hk1
  set Δ : E := (Matrix.of fun (row col : RowIdx k K J) =>
    transformedEntry b₀_p (y (cols col).1.1)
      (ψ₀ (Multiplicative.ofAdd ⟨ι (cols col).1.1.1, hι_mem _ (cols col).1.1.2⟩) : E)
      row.nu row.i row.j (cols col).2.1).det
  have hlog_upper := complex_det_log_norm_upper σ hk2 hK1 hJ1 hU4 hb₀1 hδ0 hδ1 hδJ_ge2 hT_le
    hT_le_U2 hU_le hJ_big hv_cov_pos (le_of_lt hB₀_pos) hS_nn hSK hC_bin hC_f hC_proj hY_ge
    hCf_tail hCf_half hCproj_le hb₀_eq
    (fun s : sumsetKPlusOne Λ_fin S => y s.1)
    (fun s : sumsetKPlusOne Λ_fin S => (ψ₀ (Multiplicative.ofAdd ⟨ι s.1.1, hι_mem _ s.1.2⟩) : E))
    (fun s : sumsetKPlusOne Λ_fin S => f_fin (s.1 : EuclideanSpace ℝ (Fin k)))
    g_coeff hbinom_bound hf_exp_s hf_norm_s hg_norm_s hfg_diff_s cols hΔ_ne
  set RHS_core : ℝ := (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
    Real.log (M_card : ℝ) + (k : ℝ) * (J : ℝ) * S +
    δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)
  have hk4_ge16 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
    nlinarith only [hk2sq]
  have hM_ge2 : 2 ≤ M_card := by
    rw [hM_card]
    have hJ2 : 2 ≤ J := by
      have : (2 : ℝ) ≤ (J : ℝ) := by nlinarith only [hJ_ge_Z0k4, hZ₀100, hk4_ge16]
      exact_mod_cast this
    have hch1 : 1 ≤ Nat.choose (K + k) k := Nat.choose_pos (by omega)
    exact le_trans hJ2 (Nat.le_mul_of_pos_right J hch1)
  have hlogM_ge_log2 : Real.log 2 ≤ Real.log (M_card : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge2)
  have hRHS_core_nn : 0 ≤ RHS_core := by
    have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith only [hk2R])
    have hlogM_nn : 0 ≤ Real.log (M_card : ℝ) := le_trans (le_of_lt hlog2_pos) hlogM_ge_log2
    have hlog_ed : 0 ≤ Real.log (Real.exp 1 / δ) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hδ0]; linarith [Real.add_one_le_exp (1 : ℝ), hδ1]
    dsimp only [RHS_core]
    have hL'_nn : 0 ≤ L' := by linarith only [hL'_ge1]
    positivity
  have hneg_log_le : -Real.log ‖σ Δ‖ / (M_card : ℝ) ≤ C₆ * RHS_core := by
    have hglob' : -((NumberField.InfinitePlace.mk σ).mult : ℝ) * Real.log ‖σ Δ‖ / (M_card : ℝ) ≤
        C₆ * RHS_core := by
      dsimp only [RHS_core, M_card, Δ]
      rw [hL'_eq]
      simpa only [one_mul] using hglob_raw
    by_cases hneg : -Real.log ‖σ Δ‖ / (M_card : ℝ) ≤ 0
    · exact hneg.trans (mul_nonneg (le_of_lt hC₆) hRHS_core_nn)
    · push Not at hneg
      have hmult1 : (1 : ℝ) ≤ ((NumberField.InfinitePlace.mk σ).mult : ℝ) :=
        NumberField.InfinitePlace.one_le_mult
      have hrew : -((NumberField.InfinitePlace.mk σ).mult : ℝ) * Real.log ‖σ Δ‖ / (M_card : ℝ) =
          ((NumberField.InfinitePlace.mk σ).mult : ℝ) * (-Real.log ‖σ Δ‖ / (M_card : ℝ)) := by ring
      rw [hrew] at hglob'
      have h1 : -Real.log ‖σ Δ‖ / (M_card : ℝ) ≤
          ((NumberField.InfinitePlace.mk σ).mult : ℝ) * (-Real.log ‖σ Δ‖ / (M_card : ℝ)) :=
        le_mul_of_one_le_left (le_of_lt hneg) hmult1
      exact h1.trans hglob'
  have hlog_upper' : Real.log ‖σ Δ‖ / (M_card : ℝ) ≤
      -(U : ℝ) / 2 + Real.log 2 + (1 / 2 : ℝ) * Real.log (M_card : ℝ) +
        C_f * (k : ℝ) * (J : ℝ) * S +
        C_bin * (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
        8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) := by
    dsimp only [M_card, Δ]
    rw [hL'_eq]
    exact hlog_upper
  have hU2_le : (U : ℝ) / 2 ≤ C_tot * RHS_core := by
    have hterm_log : Real.log 2 + (1 / 2 : ℝ) * Real.log (M_card : ℝ) ≤
        2 * Real.log (M_card : ℝ) := by linarith only [hlogM_ge_log2, hlog2_pos]
    have hA1 : 0 ≤ (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) := by
      have : 0 ≤ Real.log (2 * (k : ℝ)) := Real.log_nonneg (by linarith only [hk2R])
      have : 0 ≤ L' := by linarith only [hL'_ge1]
      positivity
    have hA2 : 0 ≤ Real.log (M_card : ℝ) := le_trans (le_of_lt hlog2_pos) hlogM_ge_log2
    have hA3 : 0 ≤ (k : ℝ) * (J : ℝ) * S := by positivity
    have hA4 : 0 ≤ δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) := by
      have : 0 ≤ Real.log (Real.exp 1 / δ) := by
        refine Real.log_nonneg ?_; rw [one_le_div hδ0]; linarith [Real.add_one_le_exp (1 : ℝ), hδ1]
      positivity
    have hsum_neg : -(Real.log ‖σ Δ‖ / (M_card : ℝ)) = -Real.log ‖σ Δ‖ / (M_card : ℝ) := by ring
    have hcomb : (U : ℝ) / 2 ≤
        C₆ * RHS_core + (2 * Real.log (M_card : ℝ) + C_f * ((k : ℝ) * (J : ℝ) * S) +
          C_bin * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ)))) +
          8 * (δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ))) := by
      linarith only [hlog_upper', hneg_log_le, hsum_neg, hterm_log]
    have hdom : 2 * Real.log (M_card : ℝ) + C_f * ((k : ℝ) * (J : ℝ) * S) +
        C_bin * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ)))) +
        8 * (δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) ≤
        (C_bin + 8 + C_f + 2) * RHS_core := by
      dsimp only [RHS_core]
      nlinarith only [hA1, hA2, hA3, hA4, hC_bin, hC_f]
    have hCtot_eq' : C_tot = C₆ + (C_bin + 8 + C_f + 2) := by rw [hC_tot_eq]; ring
    rw [hCtot_eq', add_mul]
    linarith only [hcomb, hdom]
  have hU2_ge : (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) ≤ (U : ℝ) / 2 := by
    have h1 : ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ) / 4 =
        (K : ℝ) * (J : ℝ) / (160 * (k : ℝ)) := by ring
    have h2 : (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) ≤ (K : ℝ) * (J : ℝ) / (160 * (k : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      linarith only [hk_pos]
    linarith only [hU_ge_half, h1, h2]
  have hrhs_lt : C_tot * RHS_core < (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) :=
    complex_global_rhs_lt hk2 hK_ge_k hJ1 hM_card hC_tot hL'_ge1 hδ₀0 hδ₀1 hδ₀_small
      hQ₀_Ctot hZ₀100 hZ₀_C hJ_ge_expr hδ_eq hS_eq
  linarith only [hU2_ge, hU2_le, hrhs_lt]

private lemma complex_case_k_eq_one
    {E : Type} [Field E] [NumberField E] (σ : E →+* ℂ)
    {d₀ R : ℕ} (hfin : Module.finrank ℚ E = d₀) (hR1 : 1 ≤ R)
    {c₀ C D₀ F₀ Z₀ K_red C_base C_aug D V₀ B₀ v_cov L' Y : ℝ}
    (hc₀ : 0 < c₀) (hD₀1 : 1 ≤ D₀) (hZ₀100 : 100 ≤ Z₀) (hK_red1 : 1 ≤ K_red)
    (hC_aug1 : 1 ≤ C_aug) (hD1 : 1 ≤ D) (hD_eq : D = D₀ * (R : ℝ) ^ ((5 : ℝ) / 2))
    (hCbase_left : (d₀ : ℝ) * (C + 1 / c₀ + 1) ≤ C_base)
    (hCbase_right : 16 * Z₀ ≤ C_base)
    (hCaug_right : C_base * K_red * max D₀ F₀ * 16 ≤ C_aug)
    (hV₀_pos : 0 < V₀) (hv_cov_pos : 0 < v_cov) (hB₀_ge_c₀ : c₀ ≤ B₀)
    (hL'_ge1 : 1 ≤ L') (hv_eq_B0 : v_cov = B₀)
    {z : E} (hz_ne1 : z ≠ 1) (hY_eq : Y = logPlus (1 / ‖σ z - 1‖))
    (hht_b : weilHeight z ≤ C * v_cov)
    (hcost' : v_cov * (1 + L') ≤ K_red * D ^ (R - 1) * V₀ * (1 + (1 + logPlus (B₀ / V₀)))) :
    Y ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R * V₀ * (1 + (1 + logPlus (B₀ / V₀))) := by
  have hA1_ge : Real.log 2 ≤ (1 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hv_ge_c0 : c₀ ≤ v_cov := by rw [hv_eq_B0]; exact hB₀_ge_c₀
  have hliou := logPlus_inv_norm_sub_one_le σ hz_ne1
  rw [hfin, ← hY_eq] at hliou
  have hbound1 : Y ≤ (d₀ : ℝ) * (C * v_cov + Real.log 2) :=
    le_trans hliou (by gcongr)
  have hbound2 : (d₀ : ℝ) * (C * v_cov + Real.log 2) ≤ C_base * v_cov * (1 + L') := by
    have h1_le_vc : 1 ≤ (1 / c₀) * v_cov := by
      rw [one_div_mul_eq_div, one_le_div hc₀]; exact hv_ge_c0
    have hlog2_le : Real.log 2 ≤ (1 / c₀) * v_cov := le_trans hA1_ge h1_le_vc
    have hstep1 : C * v_cov + Real.log 2 ≤ (C + 1 / c₀ + 1) * v_cov * (1 + L') := by
      have hL'_nn : 0 ≤ L' := by linarith only [hL'_ge1]
      have hnn : 0 ≤ C * v_cov * L' + (1 / c₀) * v_cov * L' + v_cov * (1 + L') := by
        have hC_nn : 0 ≤ C * v_cov := le_trans (weilHeight_nonneg z) hht_b
        have h1 : 0 ≤ C * v_cov * L' := mul_nonneg hC_nn hL'_nn
        have h2 : 0 ≤ (1 / c₀) * v_cov * L' := by positivity
        have h3 : 0 ≤ v_cov * (1 + L') := by positivity
        linarith only [h1, h2, h3]
      linarith only [hlog2_le, hnn]
    calc (d₀ : ℝ) * (C * v_cov + Real.log 2)
        ≤ (d₀ : ℝ) * ((C + 1 / c₀ + 1) * v_cov * (1 + L')) :=
          mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg d₀)
      _ = ((d₀ : ℝ) * (C + 1 / c₀ + 1)) * (v_cov * (1 + L')) := by ring
      _ ≤ C_base * (v_cov * (1 + L')) := by
          have hL'_nn : 0 ≤ L' := by linarith only [hL'_ge1]
          exact mul_le_mul_of_nonneg_right hCbase_left (by positivity)
      _ = C_base * v_cov * (1 + L') := by ring
  have hCaug_ge_k1 : C_base * K_red * D ^ (R - 1) ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by
    have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have hR52 : (1 : ℝ) ≤ (R : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hR1R (by norm_num)
    have h1_CB : 1 ≤ C_base := by linarith only [hCbase_right, hZ₀100]
    have h1_DF : 1 ≤ max D₀ F₀ := le_trans hD₀1 (le_max_left _ _)
    have hD_le : D ≤ C_aug * (R : ℝ) ^ ((5 : ℝ) / 2) := by
      have hD0_le : D₀ ≤ C_aug := by
        have h3 : D₀ ≤ max D₀ F₀ := le_max_left _ _
        have hCBKr : 1 ≤ C_base * K_red := one_le_mul_of_one_le_of_one_le h1_CB hK_red1
        have hDF16 : max D₀ F₀ ≤ C_base * K_red * max D₀ F₀ * 16 := by
          calc max D₀ F₀ = 1 * max D₀ F₀ * 1 := by ring
            _ ≤ (C_base * K_red) * max D₀ F₀ * 16 := by gcongr; norm_num
        linarith only [h3, hDF16, hCaug_right]
      rw [hD_eq]
      exact mul_le_mul_of_nonneg_right hD0_le (by positivity)
    have hCK_le : C_base * K_red ≤ C_aug * (R : ℝ) ^ ((5 : ℝ) / 2) := by
      have hCK_le_Caug : C_base * K_red ≤ C_aug := by
        have : C_base * K_red ≤ C_base * K_red * max D₀ F₀ * 16 := by
          calc C_base * K_red = C_base * K_red * 1 * 1 := by ring
            _ ≤ C_base * K_red * max D₀ F₀ * 16 := by gcongr; norm_num
        linarith only [this, hCaug_right]
      calc C_base * K_red = C_base * K_red * 1 := by ring
        _ ≤ C_aug * (R : ℝ) ^ ((5 : ℝ) / 2) :=
            mul_le_mul hCK_le_Caug hR52 zero_le_one (by linarith only [hC_aug1])
    calc C_base * K_red * D ^ (R - 1)
        ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) * (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - 1) :=
          mul_le_mul hCK_le (pow_le_pow_left₀ (by linarith only [hD1]) hD_le _) (by positivity) (by positivity)
      _ = (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (1 + (R - 1)) := by rw [pow_add, pow_one]
      _ = (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R := by rw [Nat.add_sub_cancel' hR1]
  have hV0_nn : 0 ≤ V₀ * (1 + (1 + logPlus (B₀ / V₀))) := by
    have := logPlus_nonneg (B₀ / V₀); positivity
  calc Y ≤ C_base * (v_cov * (1 + L')) := by linarith only [hbound1, hbound2]
    _ ≤ C_base * (K_red * D ^ (R - 1) * V₀ * (1 + (1 + logPlus (B₀ / V₀)))) :=
        mul_le_mul_of_nonneg_left hcost' (by linarith only [hCbase_right, hZ₀100])
    _ = (C_base * K_red * D ^ (R - 1)) * (V₀ * (1 + (1 + logPlus (B₀ / V₀)))) := by ring
    _ ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R * (V₀ * (1 + (1 + logPlus (B₀ / V₀)))) :=
        mul_le_mul_of_nonneg_right hCaug_ge_k1 hV0_nn
    _ = _ := by ring

private lemma complex_finish_ge_two
    {k R K J : ℕ} (hk2 : 2 ≤ k) (hkR : k ≤ R)
    {D₀ F₀ Z₀ K_red C_base C_aug v_cov V₀ B₀ L' Y : ℝ}
    (hD₀1 : 1 ≤ D₀) (hF₀1 : 1 ≤ F₀) (hZ₀100 : 100 ≤ Z₀) (hK_red1 : 1 ≤ K_red)
    (h16Z : 16 * Z₀ ≤ C_base) (hCaug_ge : C_base * K_red * max D₀ F₀ * 16 ≤ C_aug)
    (hv_cov_pos : 0 < v_cov) (hV₀_pos : 0 < V₀) (hL'_ge1 : 1 ≤ L')
    (hFk_v_ge : (k : ℝ) ≤ (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * v_cov)
    (hK_eq : K = Nat.ceil ((F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * v_cov))
    (hJ_eq : J = Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L' / 1)))
    (hY_lt : Y < 4 * (K : ℝ) * (J : ℝ))
    (hcost : v_cov * (1 + L') ≤ K_red * (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k) * V₀ *
      (1 + (1 + logPlus (B₀ / V₀)))) :
    Y ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R * V₀ * (1 + (1 + logPlus (B₀ / V₀))) := by
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk4_ge16 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
    nlinarith only [hk2sq]
  set F_k : ℝ := (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k
  have hK_le : (K : ℝ) ≤ 2 * (F_k * v_cov) := by
    rw [hK_eq]
    have h1 : (Nat.ceil (F_k * v_cov) : ℝ) < F_k * v_cov + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ F_k * v_cov := by linarith only [hFk_v_ge, hk2R]
    linarith only [h1, h2]
  have hJ_le : (J : ℝ) ≤ 2 * (Z₀ * (k : ℝ) ^ 4 * (1 + L')) := by
    rw [hJ_eq, div_one]
    have hL'_nn : 0 ≤ L' := by linarith only [hL'_ge1]
    have h1 : (Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L')) : ℝ) <
        Z₀ * (k : ℝ) ^ 4 * (1 + L') + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ Z₀ * (k : ℝ) ^ 4 * (1 + L') := by
      have h100 : (100 : ℝ) ≤ Z₀ * (k : ℝ) ^ 4 := by nlinarith only [hZ₀100, hk4_ge16]
      nlinarith only [hL'_ge1, h100]
    linarith only [h1, h2]
  have hY_le_v : Y ≤ 16 * Z₀ * (k : ℝ) ^ 4 * F_k * (v_cov * (1 + L')) := by
    have h4KJ : 4 * (K : ℝ) * (J : ℝ) ≤
        4 * (2 * (F_k * v_cov)) * (2 * (Z₀ * (k : ℝ) ^ 4 * (1 + L'))) := by gcongr
    have heq : 4 * (2 * (F_k * v_cov)) * (2 * (Z₀ * (k : ℝ) ^ 4 * (1 + L'))) =
        16 * Z₀ * (k : ℝ) ^ 4 * F_k * (v_cov * (1 + L')) := by ring
    linarith only [hY_lt, h4KJ, heq]
  have habsorb := complex_coeff_absorb hk2 hkR hD₀1 hF₀1 hZ₀100 hK_red1 h16Z hCaug_ge
  have hV0_nn : 0 ≤ V₀ * (1 + (1 + logPlus (B₀ / V₀))) := by
    have := logPlus_nonneg (B₀ / V₀); positivity
  calc Y ≤ 16 * Z₀ * (k : ℝ) ^ 4 * F_k * (v_cov * (1 + L')) := hY_le_v
    _ ≤ 16 * Z₀ * (k : ℝ) ^ 4 * F_k *
          (K_red * (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k) * V₀ *
            (1 + (1 + logPlus (B₀ / V₀)))) :=
        mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (16 * Z₀ * (k : ℝ) ^ 4 * F_k * K_red * (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k)) *
          (V₀ * (1 + (1 + logPlus (B₀ / V₀)))) := by ring
    _ ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R * (V₀ * (1 + (1 + logPlus (B₀ / V₀)))) :=
        mul_le_mul_of_nonneg_right habsorb hV0_nn
    _ = _ := by ring

end Helpers

/-- **Theorem 1.3 (`thm:complex`):** Unified Archimedean complex-place lattice bound. -/
theorem thm_complex_proof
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
  classical
  -- Step 1: Fix rank-independent constants in noncircular order.
  let c₀ : ℝ := min c 1
  have hc₀ : 0 < c₀ := lt_min hc zero_lt_one
  have hc₀1 : c₀ ≤ 1 := min_le_right c 1
  obtain ⟨C₆, hC₆, hglob_inf⟩ := lem_global_height_product_infinite d₀ hd₀ C hC
  obtain ⟨C_bin, hC_bin, hbinom_thm⟩ := lem_global_height_binom
  let C_f : ℝ := 2 * ((d₀ : ℝ) * C + 1)
  have hC_f : 0 < C_f := by positivity
  let C_proj : ℝ := 4 / c₀
  have hC_proj : 0 < C_proj := by positivity
  let C_tot : ℝ := C₆ + C_bin + 8 + C_f + 2
  have hC_tot : 0 < C_tot := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA1_ge : Real.log 2 ≤ (1 : ℝ) := by linarith [Real.log_two_lt_d9]
  let δ₀ : ℝ := min (1 / 160) ((Real.log 2 / (61440 * C_tot + 1)) ^ 2)
  have hδ₀0 : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀1 : δ₀ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hδ₀_160 : δ₀ ≤ 1 / 160 := min_le_left _ _
  have hδ₀_small : δ₀ ≤ (Real.log 2 / (61440 * C_tot + 1)) ^ 2 := min_le_right _ _
  let Q₀ : ℝ := max 1 (max (5120 * C_tot + 1) (max (160 * Real.exp 4 * C_f) C_proj))
  have hQ₀ : 1 ≤ Q₀ := le_max_left _ _
  have hQ₀_Ctot : 5120 * C_tot + 1 ≤ Q₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hQ₀_Cf : 160 * Real.exp 4 * C_f ≤ Q₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hQ₀_Cproj : C_proj ≤ Q₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨D₀Star, F₀Star, Z₀Star, hD₀Star, hF₀Star, hZ₀Star, hfull_rank⟩ :=
    prop_full_rank hc₀ hδ₀0 hδ₀1 hQ₀
  let D₀ : ℝ := max D₀Star 1
  let F₀ : ℝ := max F₀Star (max 1 (1 / c₀))
  let Z₀ : ℝ := max Z₀Star (max 100 (max (4 / δ₀) ((15360 * C_tot / Real.log 2 + 1) ^ 2)))
  have hD₀_ge : D₀Star ≤ D₀ := le_max_left _ _
  have hF₀_ge : F₀Star ≤ F₀ := le_max_left _ _
  have hZ₀_ge : Z₀Star ≤ Z₀ := le_max_left _ _
  have hD₀1 : 1 ≤ D₀ := le_max_right _ _
  have hF₀1 : 1 ≤ F₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ₀100 : 100 ≤ Z₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ₀_δ : 4 / δ₀ ≤ Z₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hZ₀_C : (15360 * C_tot / Real.log 2 + 1) ^ 2 ≤ Z₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let K_red : ℝ := 1 + (Real.exp 1 * Real.log 2)⁻¹
  have hK_red1 : 1 ≤ K_red := by
    have hnn : 0 ≤ (Real.exp 1 * Real.log 2)⁻¹ := by positivity
    linarith only [hnn]
  let C_base : ℝ := max ((d₀ : ℝ) * (C + 1 / c₀ + 1)) (16 * Z₀)
  let C_aug : ℝ := max 1 (C_base * K_red * max D₀ F₀ * 16)
  have hC_aug1 : 1 ≤ C_aug := le_max_left _ _
  let C_L : ℝ := 2 + logPlus (1 + (Real.pi + 1) / c)
  have hC_L1 : 1 ≤ C_L := by linarith [logPlus_nonneg (1 + (Real.pi + 1) / c)]
  let C_extra : ℝ := (2 * Real.pi) * C_L
  have hC_extra1 : 1 ≤ C_extra := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h2pi hC_L1
  let C₀ : ℝ := max (1 / c) (C_extra * C_aug ^ 3 * 124416)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₀, hC₀, ?_⟩
  -- Introduce problem parameters
  intro E _ _ hfin σ r hr Λ _ _ hmin_Λ χ hχ_ht b hb_nru
  set V : ℝ := ZLattice.covolume Λ volume
  set B : ℝ := ‖(b : EuclideanSpace ℝ (Fin r))‖
  set L : ℝ := 1 + logPlus (B / V)
  set Y : ℝ := logPlus (1 / ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖)
  have hL1 : 1 ≤ L := by linarith [logPlus_nonneg (B / V)]
  have hV_lb : (c / Real.sqrt (r : ℝ)) ^ r ≤ V := lem_balls_covol_ge hr Λ hc hmin_Λ
  have hV_pos : 0 < V := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    exact lt_of_lt_of_le (by positivity) hV_lb
  -- Case 0: Y < 1 (automatic from V ≥ (c / √r)^r and C₀ ≥ 1 / c)
  by_cases hY_lt1 : Y < 1
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hC0c : 1 ≤ C₀ * c := by
      have : 1 / c ≤ C₀ := le_max_left _ _
      rwa [div_le_iff₀ hc] at this
    have hpow_ge1 : 1 ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (c / Real.sqrt (r : ℝ)) ^ r := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have hpow_eq : (r : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (r : ℝ) = (r : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hr_pos]; norm_num
      have hrearr : C₀ * (r : ℝ) ^ ((5 : ℝ) / 2) * (c / Real.sqrt (r : ℝ)) =
          (C₀ * c) * ((r : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (r : ℝ)) := by ring
      rw [hrearr, hpow_eq]
      nlinarith [one_le_pow₀ hr1 (n := 2)]
    have h1 : 1 ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * L := by
      calc (1 : ℝ) ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (c / Real.sqrt (r : ℝ)) ^ r := hpow_ge1
        _ ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V :=
            mul_le_mul_of_nonneg_left hV_lb (by positivity)
        _ = (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * 1 := (mul_one _).symm
        _ ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * L :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
    linarith only [hY_lt1, h1]
  -- Now assume Y ≥ 1, so ‖σ z - 1‖ = exp(-Y) ≤ exp(-1) ≤ 1 / 2
  push Not at hY_lt1
  have hz_ne1 : (χ (Multiplicative.ofAdd b) : E) ≠ 1 := by
    simpa using hb_nru 1 Nat.one_pos
  have hσz_ne1 : ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro heq
    apply hz_ne1
    exact σ.injective (by rw [heq, map_one])
  have hσz_pos : 0 < ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hσz_ne1)
  have hY_eq_log : Y = Real.log (1 / ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖) := by
    unfold Y logPlus at *
    by_cases hle : Real.log (1 / ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖) ≤ 0
    · rw [max_eq_left hle] at hY_lt1; linarith
    · push Not at hle; exact max_eq_right (le_of_lt hle)
  have hnorm_eq_exp : ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖ = Real.exp (-Y) := by
    rw [hY_eq_log, one_div, Real.log_inv, neg_neg, Real.exp_log hσz_pos]
  have hb_near : ‖σ (χ (Multiplicative.ofAdd b) : E) - 1‖ ≤ 1 / 2 := by
    rw [hnorm_eq_exp]
    have h1 : Real.exp (-Y) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    exact h1.trans h3
  have hb_ne0 : (b : EuclideanSpace ℝ (Fin r)) ≠ 0 := by
    intro hb0
    have hb_sub : b = 0 := Subtype.ext hb0
    apply hz_ne1
    rw [hb_sub, ofAdd_zero, map_one, Units.val_one]
  have hB_ge_c : c ≤ B := hmin_Λ b hb_ne0
  -- Step 2: Argument-lift lattice augmentation (Section 6.1)
  obtain ⟨Λ₀, _, _, b₀, ψ₀, f_lin, hcovol₀, hmin₀, hb₀_prim, hb₀_ge, hb₀_le, hψ₀_b₀,
    hψ₀_ht, hf_lin_exp, hf_lin_norm, hf_lin_b₀⟩ :=
    exists_augmented_lattice hfin σ hr hc hC Λ hmin_Λ χ hχ_ht b hb_near
  let R : ℕ := r + 2
  have hR1 : 1 ≤ R := by omega
  set V₀ : ℝ := ZLattice.covolume Λ₀ volume
  set B₀ : ℝ := ‖(b₀ : EuclideanSpace ℝ (Fin R))‖
  have hV₀_pos : 0 < V₀ := by rw [hcovol₀]; positivity
  have hB₀_ge_c₀ : c₀ ≤ B₀ := hmin₀ b₀ hb₀_prim.1
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hc₀ hB₀_ge_c₀
  -- Relate V₀ * (1 + (1 + logPlus (B₀ / V₀))) to C_extra * V * L
  have hV0L0_le : V₀ * (1 + (1 + logPlus (B₀ / V₀))) ≤ C_extra * V * L := by
    have hB0_ratio : B₀ / V₀ ≤ (1 + (Real.pi + 1) / c) * (B / V) := by
      have hB0_mul : B₀ ≤ (1 + (Real.pi + 1) / c) * B := by
        have h1 : Real.pi + 1 ≤ ((Real.pi + 1) / c) * B := by
          have := mul_le_mul_of_nonneg_left hB_ge_c (show 0 ≤ (Real.pi + 1) / c by positivity)
          rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at this
        linarith only [hb₀_le, h1]
      have hV_le_V0 : V ≤ V₀ := by
        rw [hcovol₀]
        have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        nlinarith only [h2pi, hV_pos]
      calc B₀ / V₀ ≤ ((1 + (Real.pi + 1) / c) * B) / V₀ :=
            div_le_div_of_nonneg_right hB0_mul (le_of_lt hV₀_pos)
        _ ≤ ((1 + (Real.pi + 1) / c) * B) / V :=
            div_le_div_of_nonneg_left (by positivity) hV_pos hV_le_V0
        _ = (1 + (Real.pi + 1) / c) * (B / V) := by ring
    have hlp_le : logPlus (B₀ / V₀) ≤ logPlus (1 + (Real.pi + 1) / c) + logPlus (B / V) := by
      have h1 : logPlus (B₀ / V₀) ≤ logPlus ((1 + (Real.pi + 1) / c) * (B / V)) :=
        logPlus_mono (by positivity) hB0_ratio
      exact h1.trans (logPlus_mul_le (by positivity) (by positivity))
    have hL0_le : 1 + (1 + logPlus (B₀ / V₀)) ≤ C_L * L := by
      have hlp_nn := logPlus_nonneg (B / V)
      have hlp_c_nn := logPlus_nonneg (1 + (Real.pi + 1) / c)
      dsimp only [C_L, L]
      nlinarith only [hlp_le, hlp_nn, hlp_c_nn]
    calc V₀ * (1 + (1 + logPlus (B₀ / V₀)))
        ≤ V₀ * (C_L * L) := mul_le_mul_of_nonneg_left hL0_le (le_of_lt hV₀_pos)
      _ = C_extra * V * L := by rw [hcovol₀]; dsimp only [C_extra]; ring
  -- Helper to convert any (C_aug * R^(5/2))^R * V₀ * (1 + (1 + logPlus (B₀ / V₀))) bound to goal
  have hfinish_R : ∀ hbound : Y ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R * V₀ *
      (1 + (1 + logPlus (B₀ / V₀))),
      Y ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * L := by
    intro hbound
    have h1 := complex_r_plus_two_absorb hr hC_aug1 hC_extra1
    have hC0_ge : C_extra * C_aug ^ 3 * 124416 ≤ C₀ := le_max_right _ _
    have h2 : ((C_extra * C_aug ^ 3 * 124416) * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r ≤
        (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
      refine pow_le_pow_left₀ (by positivity) ?_ r
      exact mul_le_mul_of_nonneg_right hC0_ge (by positivity)
    have hVL_nn : 0 ≤ V * L := by positivity
    calc Y ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R * (V₀ * (1 + (1 + logPlus (B₀ / V₀)))) := by
          linarith only [hbound]
      _ ≤ (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R * (C_extra * V * L) :=
          mul_le_mul_of_nonneg_left hV0L0_le (by positivity)
      _ = (C_extra * (C_aug * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ R) * (V * L) := by ring
      _ ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (V * L) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hVL_nn
      _ = (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * L := by ring
  -- Step 3: Apply section reduction (Lemma 2.2) to (Λ₀, b₀) with A = 1
  set D : ℝ := D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)
  have hD1 : 1 ≤ D := by
    have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have hpow1 : (1 : ℝ) ≤ (R : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hR1R (by norm_num)
    nlinarith
  obtain ⟨k, hk1, hkR, ι, Λ_fin, _, _, b_fin, hsat, hιb, hb_fin_prim, hmin_fin,
    hmin_sub, hcov_ratio, hcost⟩ :=
    lem_reduction hR1 Λ₀ hc₀ hmin₀ b₀ hb₀_prim hD1 hA1_ge
  set v_cov : ℝ := ZLattice.covolume Λ_fin volume
  have hv_cov_pos : 0 < v_cov := by
    have h1 := lem_balls_covol_ge hk1 Λ_fin hc₀ hmin_fin
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact lt_of_lt_of_le (by positivity) h1
  have hB_fin_eq : ‖(b_fin : EuclideanSpace ℝ (Fin k))‖ = B₀ := by
    rw [← ι.norm_map, hιb]
  set L' : ℝ := 1 + logPlus (‖(b_fin : EuclideanSpace ℝ (Fin k))‖ / v_cov)
  have hL'_ge1 : 1 ≤ L' := by linarith [logPlus_nonneg (‖(b_fin : EuclideanSpace ℝ (Fin k))‖ / v_cov)]
  -- Restrict ψ₀ and f_lin to Λ_fin via ι
  let ιAdd : Λ_fin →+ Λ₀ :=
    { toFun := fun s => ⟨ι s.1, hsat.1 s.1 s.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hιAdd_b : ιAdd b_fin = b₀ := Subtype.ext hιb
  let ψ_fin : Multiplicative Λ_fin →* Eˣ := ψ₀.comp ιAdd.toMultiplicative
  have hψ_fin_b : ψ_fin (Multiplicative.ofAdd b_fin) = χ (Multiplicative.ofAdd b) := by
    simp [ψ_fin, AddMonoidHom.coe_toMultiplicative, hιAdd_b, hψ₀_b₀]
  have hψ_fin_nru : NotRootOfUnity (ψ_fin (Multiplicative.ofAdd b_fin) : E) := by
    rw [hψ_fin_b]; exact hb_nru
  -- Step 4: Split into k = 1 vs k ≥ 2
  by_cases hk_eq1 : k = 1
  · refine hfinish_R ?_
    have hv_eq_B0 : v_cov = B₀ := by
      rw [← hB_fin_eq]
      exact covolume_eq_norm_of_rank_one_primitive hk_eq1 Λ_fin b_fin hb_fin_prim
    have hht_b : weilHeight (χ (Multiplicative.ofAdd b) : E) ≤ C * v_cov := by
      rw [← hψ₀_b₀, hv_eq_B0]; exact hψ₀_ht b₀
    have hcost' : v_cov * (1 + L') ≤ K_red * D ^ (R - 1) * V₀ * (1 + (1 + logPlus (B₀ / V₀))) := by
      simpa [hk_eq1, K_red, v_cov, L', hB_fin_eq, B₀, V₀] using hcost
    exact complex_case_k_eq_one σ hfin hR1 hc₀ hD₀1 hZ₀100 hK_red1 hC_aug1 hD1 rfl
      (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
      hV₀_pos hv_cov_pos hB₀_ge_c₀ hL'_ge1 hv_eq_B0 hz_ne1 rfl hht_b hcost'
  -- Case k ≥ 2
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  -- Quotient coordinates y : Λ_fin →+ (Fin (k - 1) → ℤ)
  have hmin_sub_k1 : ∀ (ι' : EuclideanSpace ℝ (Fin (k - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin (k - 1))))
      [DiscreteTopology Λ'] [IsZLattice ℝ Λ'],
      IsSaturatedSublattice Λ_fin b_fin ι' Λ' →
      v_cov < ZLattice.covolume Λ' volume := by
    intro ι' Λ' _ _ hsat'
    have hlt := hmin_sub (k - 1) (by omega) (by omega) ι' Λ' hsat'
    have hsub1 : k - (k - 1) = 1 := by omega
    rw [hsub1, pow_one] at hlt
    have : v_cov ≤ D * v_cov := le_mul_of_one_le_left (le_of_lt hv_cov_pos) hD1
    linarith
  obtain ⟨y, hy_surj, hy_ker, hy_bound⟩ := lem_quotient hk2 Λ_fin b_fin hb_fin_prim hmin_sub_k1
  let w_lift : Fin (k - 1) → Λ_fin := fun idx =>
    Classical.choose (hy_surj (Pi.single idx 1))
  have hw_lift : ∀ idx : Fin (k - 1), y (w_lift idx) = Pi.single idx 1 :=
    fun idx => Classical.choose_spec (hy_surj (Pi.single idx 1))
  have hdecomp_s : ∀ s : Λ_fin, ∃ m_s : ℤ,
      s = m_s • b_fin + ∑ idx : Fin (k - 1), (y s idx) • w_lift idx := by
    intro s
    have hker : y (s - ∑ idx : Fin (k - 1), (y s idx) • w_lift idx) = 0 := by
      rw [map_sub, map_sum]
      ext j
      simp only [Pi.sub_apply, Finset.sum_apply, map_zsmul, hw_lift, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, sub_self, Pi.zero_apply]
    obtain ⟨m_s, hm_s⟩ := (hy_ker _).mp hker
    exact ⟨m_s, by rw [← hm_s]; abel⟩
  -- Parameters (with A = 1)
  set F_k : ℝ := (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k
  set K : ℕ := Nat.ceil (F_k * v_cov)
  set Q : ℝ := Q₀ * (k : ℝ) ^ 2
  set S : ℝ := (K : ℝ) / Q
  set J : ℕ := Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L' / 1))
  set δ : ℝ := δ₀ / (k : ℝ) ^ 2
  set T : ℕ := Nat.floor (δ * (K : ℝ) * (J : ℝ))
  set η : ℝ := (1 : ℝ) / (40 * (k : ℝ))
  set U : ℕ := Nat.floor (η * (K : ℝ) * (J : ℝ))
  set b₀_p : ℕ := Nat.floor (δ * (J : ℝ))
  -- Parameter bounds
  have hFk_v_ge : (k : ℝ) ≤ F_k * v_cov := by
    have hcov_lb := lem_balls_covol_ge hk1 Λ_fin hc₀ hmin_fin
    have hF0_c : 1 ≤ F₀ * c₀ := by
      have : 1 / c₀ ≤ F₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      rwa [div_le_iff₀ hc₀] at this
    have hbase : (k : ℝ) ≤ F₀ * (k : ℝ) ^ ((5 : ℝ) / 2) * (c₀ / Real.sqrt (k : ℝ)) := by
      have hpow_eq : (k : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (k : ℝ) = (k : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hk_pos]; norm_num
      have hrearr : F₀ * (k : ℝ) ^ ((5 : ℝ) / 2) * (c₀ / Real.sqrt (k : ℝ)) =
          (F₀ * c₀) * ((k : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (k : ℝ)) := by ring
      rw [hrearr, hpow_eq]
      nlinarith only [hF0_c, hk2R]
    calc (k : ℝ) ≤ (k : ℝ) ^ k := le_self_pow₀ (by linarith only [hk2R]) (by omega)
      _ ≤ (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2) * (c₀ / Real.sqrt (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = F_k * (c₀ / Real.sqrt (k : ℝ)) ^ k := by rw [mul_pow]
      _ ≤ F_k * v_cov := mul_le_mul_of_nonneg_left hcov_lb (by positivity)
  have hK_ge_k : k ≤ K := by
    have h1 : (k : ℝ) ≤ (K : ℝ) := le_trans hFk_v_ge (Nat.le_ceil _)
    exact_mod_cast h1
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hJ_ge_expr : Z₀ * (k : ℝ) ^ 4 * (1 + L') ≤ (J : ℝ) := by
    have h1 : Z₀ * (k : ℝ) ^ 4 * (1 + L' / 1) ≤ (J : ℝ) := Nat.le_ceil _
    rwa [div_one] at h1
  have hJ_ge_Z0k4 : Z₀ * (k : ℝ) ^ 4 ≤ (J : ℝ) := by
    have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 4 := by positivity
    nlinarith only [hL'_ge1, hnn, hJ_ge_expr]
  have hk4_ge16 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
    nlinarith only [hk2sq]
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ (J : ℝ) := by nlinarith only [hJ_ge_Z0k4, hZ₀100, hk4_ge16]
    exact_mod_cast this
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ_big : 16 * (k : ℝ) ≤ (J : ℝ) := by
    have h100 : 100 * (k : ℝ) ^ 4 ≤ (J : ℝ) := by nlinarith only [hJ_ge_Z0k4, hZ₀100, hk4_ge16]
    have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 :=
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hk2R]) (by norm_num)
    nlinarith only [h100, hk_le_k4, hk_pos]
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith only [hδ₀1, hk2R]
  have hδJ_ge2 : 2 ≤ δ * (J : ℝ) := by
    have h1 : δ * (Z₀ * (k : ℝ) ^ 4) = δ₀ * Z₀ * (k : ℝ) ^ 2 := by
      simp only [δ]; field_simp [ne_of_gt hk_pos]
    have h2 : 4 ≤ δ₀ * Z₀ := by rwa [div_le_iff₀ hδ₀0, mul_comm] at hZ₀_δ
    have h3 : δ * (Z₀ * (k : ℝ) ^ 4) ≤ δ * (J : ℝ) :=
      mul_le_mul_of_nonneg_left hJ_ge_Z0k4 (le_of_lt hδ0)
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
    nlinarith only [h1, h2, h3, hk2sq]
  have hb₀1 : 1 ≤ b₀_p := by
    have : 2 ≤ b₀_p := Nat.le_floor (by exact_mod_cast hδJ_ge2); omega
  have hηKJ_ge40 : 40 ≤ η * (K : ℝ) * (J : ℝ) := by
    have h1 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_k
    have h2 : 100 * (k : ℝ) ^ 4 ≤ (J : ℝ) := by nlinarith only [hJ_ge_Z0k4, hZ₀100, hk4_ge16]
    have h3 : η * (k : ℝ) * (100 * (k : ℝ) ^ 4) = (5 / 2 : ℝ) * (k : ℝ) ^ 4 := by
      simp only [η]; field_simp [ne_of_gt hk_pos]; ring
    have h4 : η * (k : ℝ) * (100 * (k : ℝ) ^ 4) ≤ η * (K : ℝ) * (J : ℝ) := by gcongr
    linarith only [h3, h4, hk4_ge16]
  have hU_ge_half : η * (K : ℝ) * (J : ℝ) / 2 ≤ (U : ℝ) := by
    have h1 : η * (K : ℝ) * (J : ℝ) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
    linarith only [h1, hηKJ_ge40]
  have hU_le : (U : ℝ) ≤ η * (K : ℝ) * (J : ℝ) := Nat.floor_le (by positivity)
  have hU4 : 4 ≤ U := by
    have : (4 : ℝ) ≤ (U : ℝ) := by linarith only [hU_ge_half, hηKJ_ge40]
    exact_mod_cast this
  have hT_le : (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ) := Nat.floor_le (by positivity)
  have hT_le_U2 : (T : ℝ) ≤ (U : ℝ) / 2 := by
    have hδ_le_η4 : δ ≤ η / 4 := by
      simp only [δ, η]
      have h1 : δ₀ / (k : ℝ) ^ 2 ≤ (1 / 160) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hδ₀_160 (by positivity)
      have h2 : (1 / 160 : ℝ) / (k : ℝ) ^ 2 ≤ (1 / (40 * (k : ℝ))) / 4 := by
        rw [div_div, div_div, show (160 : ℝ) * (k : ℝ) ^ 2 = (160 * (k : ℝ)) * (k : ℝ) by ring,
          show (40 : ℝ) * (k : ℝ) * 4 = 160 * (k : ℝ) by ring]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith only [hk2R]
      linarith only [h1, h2]
    calc (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ) := hT_le
      _ ≤ (η / 4) * (K : ℝ) * (J : ℝ) := by gcongr
      _ = (η * (K : ℝ) * (J : ℝ) / 2) / 2 := by ring
      _ ≤ (U : ℝ) / 2 := by linarith only [hU_ge_half]
  -- Step 5: Full row rank (Proposition 3.2) + nonzero minor of ℳ̃
  have hfull_raw := hfull_rank hD₀_ge hF₀_ge hZ₀_ge hk2 hkR Λ_fin hmin_fin b_fin hb_fin_prim
    hmin_sub y hy_ker ψ_fin hψ_fin_nru hA1_ge
  let _ : Fintype (sumsetKPlusOne Λ_fin S) := (sumsetKPlusOne_finite Λ_fin S).fintype
  have hfull_fin : ∀ c_vec : RowIdx k K J → E,
      (∀ (s : sumsetKPlusOne Λ_fin S) (t : Fin (T + 1)),
        ∑ row : RowIdx k K J,
          c_vec row * interpEntry (y s.1) (ψ_fin (Multiplicative.ofAdd s.1) : E)
            row.nu row.i row.j t.1 = 0) → c_vec = 0 := by
    intro c_vec hc_vec
    refine hfull_raw c_vec fun s hs t => hc_vec ⟨s, hs⟩ t
  obtain ⟨cols, hΔ_ne⟩ := exists_nonzero_minor_transformed hb₀1
    (fun s : sumsetKPlusOne Λ_fin S => y s.1)
    (fun s : sumsetKPlusOne Λ_fin S => (ψ_fin (Multiplicative.ofAdd s.1) : E))
    hfull_fin
  -- Step 6: Contradiction proof that Y < 4 * K * J
  have hY_lt : Y < 4 * (K : ℝ) * (J : ℝ) := by
    have hS_nn : 0 ≤ S := by positivity
    have hSK : S ≤ (K : ℝ) := by
      rw [div_le_iff₀ (by positivity : 0 < Q)]
      have hQ1 : 1 ≤ Q := by
        simp only [Q]; have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
        nlinarith only [hQ₀, this]
      nlinarith only [hQ1, hK_pos]
    have hsumset_norm : ∀ s : sumsetKPlusOne Λ_fin S,
        ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ ≤ ((k + 1 : ℝ) * S) := by
      intro ⟨s, f, hf_norm, hs_eq⟩
      change ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ ((k + 1 : ℝ) * S)
      rw [hs_eq]
      have hval : ((∑ i : Fin (k + 1), f i : Λ_fin) : EuclideanSpace ℝ (Fin k)) =
          ∑ i : Fin (k + 1), (f i : EuclideanSpace ℝ (Fin k)) := by simp
      rw [hval]
      calc ‖∑ i : Fin (k + 1), (f i : EuclideanSpace ℝ (Fin k))‖
          ≤ ∑ i : Fin (k + 1), ‖(f i : EuclideanSpace ℝ (Fin k))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (k + 1), S := Finset.sum_le_sum fun i _ => hf_norm i
        _ = ((k + 1 : ℝ) * S) := by simp
    have hys_b : ∀ (s : sumsetKPlusOne Λ_fin S) (idx : Fin (k - 1)),
        |(y s.1 idx : ℝ)| ≤
          (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v_cov) * ((k + 1 : ℝ) * S) := by
      intro s idx
      have h1 := hy_bound s.1 idx
      rw [hB_fin_eq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hsumset_norm s) (by positivity))
    have hψh_b : ∀ s : sumsetKPlusOne Λ_fin S,
        weilHeight (ψ₀ (Multiplicative.ofAdd ⟨ι s.1.1, hsat.1 _ s.1.2⟩) : E) ≤
          C * 1 * ((k + 1 : ℝ) * S) := by
      intro s
      have h1 := hψ₀_ht ⟨ι s.1.1, hsat.1 _ s.1.2⟩
      have hnorm : ‖((⟨ι s.1.1, hsat.1 _ s.1.2⟩ : Λ₀) : EuclideanSpace ℝ (Fin R))‖ =
          ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ := ι.norm_map s.1.1
      rw [hnorm] at h1
      rw [mul_one]
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hsumset_norm s) (by positivity))
    have hglob_raw := hglob_inf E hfin σ hk2 hK1 hJ1 hδ0 hδ1 hδJ_ge2 hT_le hA1_ge hv_cov_pos
      (le_of_lt hB₀_pos) hS_nn hSK
      (fun s : sumsetKPlusOne Λ_fin S => y s.1)
      (fun s : sumsetKPlusOne Λ_fin S =>
        (ψ₀ (Multiplicative.ofAdd ⟨ι s.1.1, hsat.1 _ s.1.2⟩) : E))
      hys_b hψh_b cols hΔ_ne
    have hf_lin_b₀_exp : ‖f_lin (b₀ : EuclideanSpace ℝ (Fin R))‖ ≤ 2 * Real.exp (-Y) := by
      rw [← hnorm_eq_exp]; exact hf_lin_b₀
    exact complex_bound_Y_lt_four_KJ σ hk2 hK_ge_k hK1 hJ1 hU4 hb₀1
      hc₀ hC hC₆ hC_bin hC_f hC_proj hC_tot rfl rfl rfl
      hδ₀0 hδ₀1 hδ₀_small hQ₀ hQ₀_Ctot hQ₀_Cf hQ₀_Cproj hZ₀100 hZ₀_C
      rfl rfl hδ0 hδ1 hδJ_ge2 hT_le hT_le_U2 hU_ge_half hU_le
      hJ_ge_expr hJ_ge_Z0k4 hJ_big hv_cov_pos hB₀_ge_c₀ hL'_ge1 (by simp only [L', hB_fin_eq]) rfl
      Λ₀ b₀ ψ₀ f_lin ι Λ_fin b_fin hsat.1 hιb hB_fin_eq
      hψ₀_ht hf_lin_exp hf_lin_norm hf_lin_b₀_exp
      y hy_bound w_lift hdecomp_s
      (fun s ν hν => hbinom_thm hk2 hK1 hv_cov_pos (le_of_lt hB₀_pos) hS_nn hSK
        (y s.1) (hys_b s) ν hν)
      cols hΔ_ne hglob_raw
  -- Step 7: Conclude from Y < 4 * K * J and lemma 2.2 cost bound
  refine hfinish_R ?_
  have hcost' : v_cov * (1 + L') ≤
      K_red * (D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)) ^ (R - k) * V₀ * (1 + (1 + logPlus (B₀ / V₀))) := by
    simpa [K_red, D, v_cov, L', hB_fin_eq, B₀, V₀] using hcost
  exact complex_finish_ge_two hk2 hkR hD₀1 hF₀1 hZ₀100 hK_red1
    (le_max_right _ _) (le_max_right _ _)
    hv_cov_pos hV₀_pos hL'_ge1 hFk_v_ge rfl rfl hY_lt hcost'

end BugeaudPadicLogs
