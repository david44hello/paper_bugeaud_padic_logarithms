-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.BugeaudMain
public import BugeaudPadicLogs.ComplexMain
public import BugeaudPadicLogs.Defs
public import BugeaudPadicLogs.HeightTools

/-!
# Proof of Corollary 1.4 (Bugeaud's §5.3 Exponential Diophantine Equation, Section 7)

Deduces `q ≤ C_eff * h*(A) * (log p) * log(log p)` for every solution to
`2^m + 6^n + 1 = A * p^ℓ * y^q` (`p ≥ 5` prime, `A ∈ ℚ_{>0}`, `m, n, ℓ ≥ 0`, `y, q ≥ 2`)
via the three-regime split using Theorem 1.2 (at `p = 2`, `n = 3`) and Theorem 1.3 (at `r = 4`).
-/

@[expose] public section

open scoped BigOperators NumberField

namespace BugeaudPadicLogs

private lemma bound_of_le_const_mul_height
    {K : ℝ} (hK : 0 ≤ K) {p q : ℕ} (hp5 : 5 ≤ p) {A : ℚ}
    (hq : (q : ℝ) ≤ K * weilHeightStar A) :
    (q : ℝ) ≤ (K / (Real.log 5 * Real.log (Real.log 5))) *
      weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
  have hlog5_gt1 : (1 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hloglog5_pos : 0 < Real.log (Real.log 5) := Real.log_pos hlog5_gt1
  have hlogp : Real.log 5 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp5)
  have hloglogp : Real.log (Real.log 5) ≤ Real.log (Real.log (p : ℝ)) :=
    Real.log_le_log (by linarith) hlogp
  have hprod : Real.log 5 * Real.log (Real.log 5) ≤
      Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) :=
    mul_le_mul hlogp hloglogp hloglog5_pos.le (by linarith)
  have hdenom_pos : 0 < Real.log 5 * Real.log (Real.log 5) := by positivity
  have h1 : (1 : ℝ) ≤ (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) /
      (Real.log 5 * Real.log (Real.log 5)) := by
    calc (1 : ℝ)
        = (Real.log 5 * Real.log (Real.log 5)) /
            (Real.log 5 * Real.log (Real.log 5)) := (div_self hdenom_pos.ne').symm
      _ ≤ (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) /
            (Real.log 5 * Real.log (Real.log 5)) :=
          div_le_div_of_nonneg_right hprod hdenom_pos.le
  have hstar_nonneg : 0 ≤ weilHeightStar A := (weilHeightStar_pos A).le
  calc (q : ℝ)
      ≤ (K * weilHeightStar A) * 1 := by linarith
    _ ≤ (K * weilHeightStar A) * ((Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) /
          (Real.log 5 * Real.log (Real.log 5))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hstar_nonneg)
    _ = (K / (Real.log 5 * Real.log (Real.log 5))) *
          weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
        ring

private lemma inversion_core {D X : ℝ} (hD : 2 ≤ D)
    (hX : X ≤ D * Real.log (max 3 X)) :
    X ≤ 2 * D * Real.log (2 * D) := by
  have h2D_gt3 : (3 : ℝ) < 2 * D := by linarith
  have hexp_lt : Real.exp 1 < 2 * D := lt_trans Real.exp_one_lt_three h2D_gt3
  have h1_lt_log : 1 < Real.log (2 * D) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  set X₀ : ℝ := 2 * D * Real.log (2 * D)
  have h2D_lt_X₀ : 2 * D < X₀ := by
    dsimp [X₀]
    nlinarith
  have hX₀_gt3 : 3 < X₀ := lt_trans h2D_gt3 h2D_lt_X₀
  have hX₀_pos : 0 < X₀ := by linarith
  by_contra! hlt
  have hmax : max (3 : ℝ) X = X := max_eq_right (le_of_lt (lt_trans hX₀_gt3 hlt))
  rw [hmax] at hX
  have hX_pos : 0 < X := lt_trans hX₀_pos hlt
  have hlog2D_lt : Real.log (2 * D) < 2 * D := by
    have hsub := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * D)
    linarith
  have hX₀_lt_sq : X₀ < (2 * D) * (2 * D) := by
    dsimp [X₀]
    nlinarith
  have hlogX₀ : Real.log X₀ ≤ 2 * Real.log (2 * D) := by
    calc Real.log X₀
        ≤ Real.log ((2 * D) * (2 * D)) := Real.log_le_log hX₀_pos (le_of_lt hX₀_lt_sq)
      _ = Real.log (2 * D) + Real.log (2 * D) := Real.log_mul (by linarith) (by linarith)
      _ = 2 * Real.log (2 * D) := by ring
  have hDlogX₀ : D * Real.log X₀ ≤ X₀ := by
    dsimp [X₀]
    nlinarith
  have hratio_pos : 0 < X / X₀ := div_pos hX_pos hX₀_pos
  have hlog_ratio : Real.log (X / X₀) ≤ X / X₀ - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hDlog_ratio : D * Real.log (X / X₀) < X - X₀ := by
    have h1 : D * Real.log (X / X₀) ≤ D * (X / X₀ - 1) :=
      mul_le_mul_of_nonneg_left hlog_ratio (by linarith)
    have h2 : D * (X / X₀ - 1) = (D / X₀) * (X - X₀) := by
      calc D * (X / X₀ - 1)
          = (D * X) / X₀ - D := by ring
        _ = (D * X) / X₀ - (D / X₀) * X₀ := by rw [div_mul_cancel₀ D hX₀_pos.ne']
        _ = (D / X₀) * (X - X₀) := by ring
    have h3 : D / X₀ < 1 := (div_lt_one hX₀_pos).mpr (by linarith)
    have h4 : (D / X₀) * (X - X₀) < 1 * (X - X₀) :=
      mul_lt_mul_of_pos_right h3 (by linarith)
    linarith
  have hlogX_split : Real.log X = Real.log X₀ + Real.log (X / X₀) := by
    calc Real.log X
        = Real.log (X₀ * (X / X₀)) := congr_arg Real.log (mul_div_cancel₀ X hX₀_pos.ne').symm
      _ = Real.log X₀ + Real.log (X / X₀) := Real.log_mul hX₀_pos.ne' hratio_pos.ne'
  have hDlogX : D * Real.log X < X := by
    rw [hlogX_split, mul_add]
    linarith
  linarith

private noncomputable def invConst (C : ℝ) : ℝ :=
  4 * C * (Real.log (4 * C) / Real.log (Real.log 5) + 1)

private lemma invConst_pos {C : ℝ} (hC : 1 ≤ C) : 0 < invConst C := by
  unfold invConst
  have h4C : (1 : ℝ) < 4 * C := by linarith
  have hlog4C : 0 < Real.log (4 * C) := Real.log_pos h4C
  have hlog5 : (1 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hloglog5 : 0 < Real.log (Real.log 5) := Real.log_pos hlog5
  positivity

private lemma inversion_bound {C t X : ℝ} (hC : 1 ≤ C) (ht : Real.log 5 ≤ t)
    (hX : X ≤ C * t * Real.log (max 3 X)) :
    X ≤ invConst C * t * Real.log t := by
  have hlog5 : (3 : ℝ) / 2 < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hD : 2 ≤ 2 * C * t := by nlinarith
  have hlog_nonneg : 0 ≤ Real.log (max 3 X) :=
    Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 3) (le_max_left 3 X))
  have hX' : X ≤ (2 * C * t) * Real.log (max 3 X) := by
    have hCt : C * t ≤ 2 * C * t := by nlinarith
    exact le_trans hX (mul_le_mul_of_nonneg_right hCt hlog_nonneg)
  have hcore : X ≤ 2 * (2 * C * t) * Real.log (2 * (2 * C * t)) :=
    inversion_core hD hX'
  have h4C_gt1 : (1 : ℝ) < 4 * C := by linarith
  have hlog4C_pos : 0 < Real.log (4 * C) := Real.log_pos h4C_gt1
  have hloglog5_pos : 0 < Real.log (Real.log 5) := Real.log_pos (by linarith)
  have hloglog_le : Real.log (Real.log 5) ≤ Real.log t :=
    Real.log_le_log (by linarith) ht
  have hlog_split : Real.log (2 * (2 * C * t)) = Real.log (4 * C) + Real.log t := by
    rw [show 2 * (2 * C * t) = (4 * C) * t by ring,
      Real.log_mul (by linarith) (by linarith)]
  have hlog4C_le :
      Real.log (4 * C) ≤ (Real.log (4 * C) / Real.log (Real.log 5)) * Real.log t := by
    have hdiv_nonneg : 0 ≤ Real.log (4 * C) / Real.log (Real.log 5) := by positivity
    calc Real.log (4 * C)
        = (Real.log (4 * C) / Real.log (Real.log 5)) * Real.log (Real.log 5) :=
            (div_mul_cancel₀ _ hloglog5_pos.ne').symm
      _ ≤ (Real.log (4 * C) / Real.log (Real.log 5)) * Real.log t :=
            mul_le_mul_of_nonneg_left hloglog_le hdiv_nonneg
  have hlog_bound :
      Real.log (2 * (2 * C * t)) ≤
        (Real.log (4 * C) / Real.log (Real.log 5) + 1) * Real.log t := by
    rw [hlog_split]
    linarith
  calc X
      ≤ (4 * C * t) * Real.log (2 * (2 * C * t)) := by
          simpa only [show 2 * (2 * C * t) = 4 * C * t by ring] using hcore
    _ ≤ (4 * C * t) * ((Real.log (4 * C) / Real.log (Real.log 5) + 1) * Real.log t) :=
          mul_le_mul_of_nonneg_left hlog_bound (by linarith)
    _ = invConst C * t * Real.log t := by
          unfold invConst
          ring

private lemma weilHeight_natCast {k : ℕ} (hk : 1 ≤ k) :
    weilHeight (k : ℚ) = Real.log (k : ℝ) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [weilHeight_rat_eq (k : ℚ) hk0, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast,
    Nat.cast_one]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [max_eq_left hk1]

private lemma weilHeightStar_of_five_le {p : ℕ} (hp : 5 ≤ p) :
    weilHeightStar (p : ℚ) = Real.log (p : ℝ) := by
  unfold weilHeightStar
  rw [weilHeight_natCast (by omega)]
  have h1 : (1 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have h2 : Real.log 5 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  exact max_eq_right (by linarith)

private lemma weilHeightStar_le_inv_log_two_mul_log {y : ℕ} (hy : 2 ≤ y) :
    weilHeightStar (y : ℚ) ≤ (Real.log 2)⁻¹ * Real.log (y : ℝ) := by
  unfold weilHeightStar
  rw [weilHeight_natCast (by omega)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogy : Real.log 2 ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  refine max_le ?_ ?_
  · calc (1 : ℝ)
        = (Real.log 2)⁻¹ * Real.log 2 := by
            rw [mul_comm, mul_inv_cancel₀ hlog2_pos.ne']
      _ ≤ (Real.log 2)⁻¹ * Real.log (y : ℝ) :=
            mul_le_mul_of_nonneg_left hlogy (inv_nonneg.mpr hlog2_pos.le)
  · calc Real.log (y : ℝ)
        = ((Real.log 2 * (Real.log 2)⁻¹)) * Real.log (y : ℝ) := by
            rw [mul_inv_cancel₀ hlog2_pos.ne', one_mul]
      _ = (Real.log 2)⁻¹ * (Real.log 2 * Real.log (y : ℝ)) := by ring
      _ ≤ (Real.log 2)⁻¹ * (1 * Real.log (y : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlog2_pos.le)
            exact mul_le_mul_of_nonneg_right hlog2_lt1.le (by linarith)
      _ = (Real.log 2)⁻¹ * Real.log (y : ℝ) := by ring

private noncomputable def placeTwoRat : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
  IsDedekindDomain.HeightOneSpectrum.comap
    (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) Rat.ringOfIntegersEquiv.surjective
    { asIdeal := Ideal.span {(2 : ℤ)}
      isPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
        (Nat.prime_iff_prime_int.mp Nat.prime_two)
      ne_bot := by simp [Ideal.span_singleton_eq_bot] }

private lemma two_mem_placeTwoRat : (2 : 𝓞 ℚ) ∈ placeTwoRat.asIdeal := by
  change Rat.ringOfIntegersEquiv (2 : 𝓞 ℚ) ∈ Ideal.span {(2 : ℤ)}
  rw [map_ofNat]
  exact Ideal.mem_span_singleton_self (2 : ℤ)

private lemma min_le_padicValNormalized_placeTwoRat (m n : ℕ) :
    (min m n : ℝ) ≤
      padicValNormalized placeTwoRat (((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) - 1) := by
  set z : ℚ := (2 : ℚ) ^ m + (6 : ℚ) ^ n + 1
  set k : ℕ := min m n
  set u : ℕ := 2 ^ (m - k) + 2 ^ (n - k) * 3 ^ n
  have hz_ne1 : z ≠ 1 := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m + (6 : ℚ) ^ n := by positivity
    dsimp [z]
    linarith
  have hnat : 2 ^ m + 6 ^ n = 2 ^ k * u := by
    have hkm : k + (m - k) = m := by omega
    have hkn : k + (n - k) = n := by omega
    have h6 : 6 ^ n = 2 ^ n * 3 ^ n := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.mul_pow]
    calc 2 ^ m + 6 ^ n
        = 2 ^ (k + (m - k)) + 2 ^ (k + (n - k)) * 3 ^ n := by rw [hkm, hkn, h6]
      _ = 2 ^ k * 2 ^ (m - k) + (2 ^ k * 2 ^ (n - k)) * 3 ^ n := by rw [pow_add, pow_add]
      _ = 2 ^ k * u := by dsimp [u]; ring
  let x : 𝓞 ℚ := (2 : 𝓞 ℚ) ^ k * (u : 𝓞 ℚ)
  have hx_mem : x ∈ placeTwoRat.asIdeal ^ k :=
    Ideal.mul_mem_right (u : 𝓞 ℚ) (placeTwoRat.asIdeal ^ k)
      (Ideal.pow_mem_pow two_mem_placeTwoRat k)
  have hx_cast : algebraMap (𝓞 ℚ) ℚ x = z - 1 := by
    dsimp [x, z]
    rw [map_mul, map_pow, map_ofNat, map_natCast, add_sub_cancel_right]
    have hq : ((2 ^ m + 6 ^ n : ℕ) : ℚ) = ((2 ^ k * u : ℕ) : ℚ) := congr_arg Nat.cast hnat
    push_cast at hq
    exact hq.symm
  have hcong : IsLocalCongOne placeTwoRat k z := by
    unfold IsLocalCongOne
    rw [← hx_cast, placeTwoRat.valuation_of_algebraMap, placeTwoRat.intValuation_le_pow_iff_mem]
    exact hx_mem
  have hord : (k : ℤ) ≤ padicOrd placeTwoRat (z - 1) := by
    rcases (isLocalCongOne_iff placeTwoRat k z).mp hcong with h1 | hle
    · exact absurd h1 hz_ne1
    · exact hle
  have hram : ramificationIdxOver placeTwoRat = 1 := by
    have h1 : 1 ≤ ramificationIdxOver placeTwoRat := ramificationIdxOver_pos placeTwoRat
    have h2 : ramificationIdxOver placeTwoRat ≤ Module.finrank ℚ ℚ :=
      ramificationIdxOver_le_finrank placeTwoRat
    rw [Module.finrank_self] at h2
    omega
  unfold padicValNormalized
  rw [hram, Nat.cast_one, div_one]
  exact_mod_cast hord

private noncomputable def bugeaudRawConst (C₁ : ℝ) : ℝ :=
  max 1 (4 * (Real.log 6) ^ 2 / (Real.log 2) ^ 2 * C₁ ^ 3 * (3 : ℝ) ^ 9 * 2)

private noncomputable def bugeaudEffConst (C₁ : ℝ) : ℝ :=
  max ((6 / Real.log 2) / (Real.log 5 * Real.log (Real.log 5)))
    (invConst (bugeaudRawConst C₁))

private lemma bugeaudEffConst_pos (C₁ : ℝ) : 0 < bugeaudEffConst C₁ :=
  lt_of_lt_of_le (invConst_pos (le_max_left 1 _)) (le_max_right _ _)

private lemma case_bugeaud
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁_rat : ∀ (α : Fin 3 → ℚˣ) (b : Fin 3 → ℤ),
      (b 2).natAbs = 1 →
      (∏ i : Fin 3, (α i : ℚ) ^ (b i)) ≠ 1 →
      padicValNormalized placeTwoRat ((∏ i : Fin 3, (α i : ℚ) ^ (b i)) - 1) <
        C₁ ^ 3 * ((3 : ℕ) : ℝ) ^ (3 * 3) * ((2 : ℕ) : ℝ) ^ 1 *
          (∏ i : Fin 3, weilHeightStar (α i : ℚ)) *
          Real.log (max 3 (((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) /
            weilHeightStar (α 2 : ℚ))))
    {p : ℕ} (hp5 : 5 ≤ p)
    {A : ℚ} (hA : 0 < A)
    {m n ℓ y q : ℕ} (hy : 2 ≤ y) (hq : 2 ≤ q) (hℓ : ℓ < q)
    (h1a : 2 ^ m ≤ 6 ^ (2 * n)) (h1b : 6 ^ (2 * n) ≤ 2 ^ (4 * m))
    (heq : ((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) = A * (p : ℚ) ^ ℓ * (y : ℚ) ^ q) :
    (q : ℝ) ≤
      bugeaudEffConst C₁ * weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlogy_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have hlogy_pos : 0 < Real.log (y : ℝ) := lt_of_lt_of_le hlog2_pos hlogy_ge
  have heq_real : (2 : ℝ) ^ m + (6 : ℝ) ^ n + 1 = (A : ℝ) * (p : ℝ) ^ ℓ * (y : ℝ) ^ q := by
    exact_mod_cast heq
  have hlhs_le : (2 : ℝ) ^ m + (6 : ℝ) ^ n + 1 ≤ 3 * (6 : ℝ) ^ (max m n) := by
    have h2m : (2 : ℝ) ^ m ≤ (6 : ℝ) ^ (max m n) :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
        (pow_le_pow_right₀ (by norm_num) (le_max_left m n))
    have h6n : (6 : ℝ) ^ n ≤ (6 : ℝ) ^ (max m n) :=
      pow_le_pow_right₀ (by norm_num) (le_max_right m n)
    have h1 : (1 : ℝ) ≤ (6 : ℝ) ^ (max m n) := one_le_pow₀ (by norm_num)
    linarith
  have hrhs_ge :
      Real.exp (-weilHeight A) * (y : ℝ) ^ q ≤ (A : ℝ) * (p : ℝ) ^ ℓ * (y : ℝ) ^ q := by
    have hA_low : Real.exp (-weilHeight A) ≤ (A : ℝ) := (exp_neg_weilHeight_le_rat hA).1
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ℓ :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    have hAp : Real.exp (-weilHeight A) * 1 ≤ (A : ℝ) * (p : ℝ) ^ ℓ :=
      mul_le_mul hA_low hp_ge1 zero_le_one (by positivity)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right hAp (by positivity : (0 : ℝ) ≤ (y : ℝ) ^ q)
  have hyq_le : (y : ℝ) ^ q ≤ 3 * (6 : ℝ) ^ (max m n) * Real.exp (weilHeight A) := by
    have hrhs_le : (A : ℝ) * (p : ℝ) ^ ℓ * (y : ℝ) ^ q ≤ 3 * (6 : ℝ) ^ (max m n) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right (le_trans hrhs_ge hrhs_le)
      (Real.exp_pos (weilHeight A)).le
    have hexp_cancel : Real.exp (-weilHeight A) * (y : ℝ) ^ q * Real.exp (weilHeight A) =
        (y : ℝ) ^ q := by
      calc Real.exp (-weilHeight A) * (y : ℝ) ^ q * Real.exp (weilHeight A)
          = (Real.exp (-weilHeight A) * Real.exp (weilHeight A)) * (y : ℝ) ^ q := by ring
        _ = Real.exp (-weilHeight A + weilHeight A) * (y : ℝ) ^ q := by rw [← Real.exp_add]
        _ = (y : ℝ) ^ q := by simp
    rw [hexp_cancel] at hmul
    exact hmul
  have hqlogy_le :
      (q : ℝ) * Real.log (y : ℝ) ≤ 3 * weilHeightStar A + (max m n : ℝ) * Real.log 6 := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (y : ℝ) ^ q) hyq_le
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_max,
      Real.log_exp] at hlog
    have hlog3 : Real.log 3 < 2 := lt_trans Real.log_three_lt_d9 (by norm_num)
    have hstar1 : (1 : ℝ) ≤ weilHeightStar A := one_le_weilHeightStar A
    have hstar2 : weilHeight A ≤ weilHeightStar A := weilHeight_le_weilHeightStar A
    linarith
  by_cases hsmall : (q : ℝ) * Real.log (y : ℝ) ≤ 6 * weilHeightStar A
  · have hq_le : (q : ℝ) ≤ (6 / Real.log 2) * weilHeightStar A := by
      have h1 : (q : ℝ) * Real.log 2 ≤ 6 * weilHeightStar A :=
        le_trans (mul_le_mul_of_nonneg_left hlogy_ge (Nat.cast_nonneg q)) hsmall
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlog2_pos.le)
      have h3 : (q : ℝ) * Real.log 2 * (Real.log 2)⁻¹ = (q : ℝ) := by
        rw [mul_assoc, mul_inv_cancel₀ hlog2_pos.ne', mul_one]
      rw [h3] at h2
      linarith [show 6 * weilHeightStar A * (Real.log 2)⁻¹ =
        (6 / Real.log 2) * weilHeightStar A by ring]
    have hbd := bound_of_le_const_mul_height (by positivity) hp5 hq_le
    have hle_eff :
        (6 / Real.log 2) / (Real.log 5 * Real.log (Real.log 5)) ≤ bugeaudEffConst C₁ :=
      le_max_left _ _
    have hrhs_nonneg :
        0 ≤ weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
      have hlog5 : (1 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
      have hlogp : Real.log 5 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp5)
      have hloglogp : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
      have hstar_pos : 0 < weilHeightStar A := weilHeightStar_pos A
      positivity
    calc (q : ℝ)
        ≤ ((6 / Real.log 2) / (Real.log 5 * Real.log (Real.log 5))) *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) := by
            linarith
      _ ≤ bugeaudEffConst C₁ *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_eff hrhs_nonneg
      _ = bugeaudEffConst C₁ * weilHeightStar A *
            Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
            ring
  · push_neg at hsmall
    have hm_le_n : (m : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) * Real.log 6 := by
      have h1 : (2 : ℝ) ^ m ≤ (6 : ℝ) ^ (2 * n) := by exact_mod_cast h1a
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h2
      linarith
    have hn_le_m : (n : ℝ) * Real.log 6 ≤ 2 * (m : ℝ) * Real.log 2 := by
      have h1 : (6 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (4 * m) := by exact_mod_cast h1b
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_ofNat] at h2
      linarith
    set K₁ : ℝ := 2 * (Real.log 6) ^ 2 / Real.log 2
    have hmax_le_min : (max m n : ℝ) * Real.log 6 ≤ K₁ * (min m n : ℝ) := by
      rcases le_total m n with hmn | hnm
      · have hmax_eq : (max m n : ℝ) = (n : ℝ) := by exact_mod_cast max_eq_right hmn
        have hmin_eq : (min m n : ℝ) = (m : ℝ) := by exact_mod_cast min_eq_left hmn
        rw [hmax_eq, hmin_eq]
        have hlog26 : Real.log 2 ≤ Real.log 6 :=
          Real.log_le_log (by norm_num) (by norm_num)
        have hK1_ge : 2 * Real.log 2 ≤ K₁ := by
          have hsq : 2 * (Real.log 2) ^ 2 ≤ 2 * (Real.log 6) ^ 2 := by nlinarith
          have hdiv := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hlog2_pos.le)
          have hlhs : 2 * (Real.log 2) ^ 2 * (Real.log 2)⁻¹ = 2 * Real.log 2 := by
            calc 2 * (Real.log 2) ^ 2 * (Real.log 2)⁻¹
                = (2 * Real.log 2) * (Real.log 2 * (Real.log 2)⁻¹) := by ring
              _ = 2 * Real.log 2 := by rw [mul_inv_cancel₀ hlog2_pos.ne', mul_one]
          rw [hlhs] at hdiv
          dsimp [K₁]
          linarith [show 2 * (Real.log 6) ^ 2 * (Real.log 2)⁻¹ =
            2 * (Real.log 6) ^ 2 / Real.log 2 by ring]
        calc (n : ℝ) * Real.log 6
            ≤ 2 * (m : ℝ) * Real.log 2 := hn_le_m
          _ = (2 * Real.log 2) * (m : ℝ) := by ring
          _ ≤ K₁ * (m : ℝ) := mul_le_mul_of_nonneg_right hK1_ge (Nat.cast_nonneg m)
      · have hmax_eq : (max m n : ℝ) = (m : ℝ) := by exact_mod_cast max_eq_left hnm
        have hmin_eq : (min m n : ℝ) = (n : ℝ) := by exact_mod_cast min_eq_right hnm
        rw [hmax_eq, hmin_eq]
        have hmul := mul_le_mul_of_nonneg_right hm_le_n
          (show 0 ≤ Real.log 6 / Real.log 2 by positivity)
        have hlhs : (m : ℝ) * Real.log 2 * (Real.log 6 / Real.log 2) =
            (m : ℝ) * Real.log 6 := by
          calc (m : ℝ) * Real.log 2 * (Real.log 6 / Real.log 2)
              = (m : ℝ) * ((Real.log 6 / Real.log 2) * Real.log 2) := by ring
            _ = (m : ℝ) * Real.log 6 := by rw [div_mul_cancel₀ _ hlog2_pos.ne']
        rw [hlhs] at hmul
        refine le_trans hmul ?_
        dsimp [K₁]
        linarith [show 2 * (n : ℝ) * Real.log 6 * (Real.log 6 / Real.log 2) =
          (2 * (Real.log 6) ^ 2 / Real.log 2) * (n : ℝ) by ring]
    have hqlogy_le_min : (q : ℝ) * Real.log (y : ℝ) ≤ 2 * K₁ * (min m n : ℝ) := by
      linarith
    let α : Fin 3 → ℚˣ :=
      ![Units.mk0 (y : ℚ) (by positivity),
        Units.mk0 (p : ℚ) (by positivity),
        Units.mk0 A hA.ne']
    let b : Fin 3 → ℤ := ![(q : ℤ), (ℓ : ℤ), 1]
    have hα0 : (α 0 : ℚ) = (y : ℚ) := rfl
    have hα1 : (α 1 : ℚ) = (p : ℚ) := rfl
    have hα2 : (α 2 : ℚ) = A := rfl
    have hb0 : b 0 = (q : ℤ) := rfl
    have hb1 : b 1 = (ℓ : ℤ) := rfl
    have hb2 : b 2 = 1 := rfl
    have hprod_eq :
        (∏ i : Fin 3, (α i : ℚ) ^ (b i)) = ((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) := by
      rw [Fin.prod_univ_three, hα0, hα1, hα2, hb0, hb1, hb2,
        zpow_natCast, zpow_natCast, zpow_one, heq]
      ring
    have hz_ne1 : (∏ i : Fin 3, (α i : ℚ) ^ (b i)) ≠ 1 := by
      rw [hprod_eq]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ m + (6 : ℚ) ^ n := by positivity
      linarith
    have hbug := hC₁_rat α b rfl hz_ne1
    rw [hprod_eq] at hbug
    have hval_ge :
        (min m n : ℝ) ≤
          padicValNormalized placeTwoRat (((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) - 1) :=
      min_le_padicValNormalized_placeTwoRat m n
    have hHprod_le :
        (∏ i : Fin 3, weilHeightStar (α i : ℚ)) ≤
          ((Real.log 2)⁻¹ * Real.log (y : ℝ)) * Real.log (p : ℝ) * weilHeightStar A := by
      rw [Fin.prod_univ_three, hα0, hα1, hα2, weilHeightStar_of_five_le hp5]
      have hy_star := weilHeightStar_le_inv_log_two_mul_log hy
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hA_star : 0 < weilHeightStar A := weilHeightStar_pos A
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hy_star hlogp_pos.le) hA_star.le
    have hsup_le : (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) ≤ q := by
      refine Finset.sup_le fun i _ => ?_
      rcases i with ⟨_ | _ | _ | i', hi⟩
      · change ((q : ℤ)).natAbs ≤ q
        rw [Int.natAbs_natCast]
      · change ((ℓ : ℤ)).natAbs ≤ q
        rw [Int.natAbs_natCast]
        omega
      · change ((1 : ℤ)).natAbs ≤ q
        omega
      · omega
    set X : ℝ := (q : ℝ) / weilHeightStar A
    have hB0_max :
        max 3 (((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) /
          weilHeightStar (α 2 : ℚ)) ≤ max 3 X := by
      rw [hα2]
      have hB_le :
          ((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) ≤
            max (3 : ℝ) (q : ℝ) := by
        have hnat : max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) ≤ max 3 q :=
          max_le_max_left 3 hsup_le
        have hcast :
            ((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) ≤
              ((max 3 q : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [Nat.cast_max, Nat.cast_ofNat] using hcast
      have hstar_ge1 : (1 : ℝ) ≤ weilHeightStar A := one_le_weilHeightStar A
      refine max_le (le_max_left 3 X) ?_
      have hdiv_le :
          ((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) /
            weilHeightStar A ≤ max (3 : ℝ) (q : ℝ) / weilHeightStar A :=
        div_le_div_of_nonneg_right hB_le (by linarith)
      refine le_trans hdiv_le ?_
      rcases le_total (q : ℝ) 3 with hq3 | h3q
      · rw [max_eq_left hq3]
        exact le_trans (div_le_self (by norm_num) hstar_ge1) (le_max_left 3 X)
      · rw [max_eq_right h3q]
        exact le_max_right 3 X
    have hlog_max_le :
        Real.log (max 3 (((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) /
          weilHeightStar (α 2 : ℚ))) ≤ Real.log (max 3 X) :=
      Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left 3 _)) hB0_max
    have hlog_max_nonneg : 0 ≤ Real.log (max 3 X) :=
      Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 3) (le_max_left 3 X))
    have hHprod_nonneg : 0 ≤ ∏ i : Fin 3, weilHeightStar (α i : ℚ) :=
      Finset.prod_nonneg fun i _ => (weilHeightStar_pos _).le
    have hval_le :
        (min m n : ℝ) ≤
          C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 *
            (((Real.log 2)⁻¹ * Real.log (y : ℝ)) * Real.log (p : ℝ) * weilHeightStar A) *
            Real.log (max 3 X) := by
      have h1 : padicValNormalized placeTwoRat (((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) - 1) ≤
          C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 *
            (∏ i : Fin 3, weilHeightStar (α i : ℚ)) *
            Real.log (max 3 (((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) /
              weilHeightStar (α 2 : ℚ))) := by
        have hbug' := le_of_lt hbug
        norm_num at hbug' ⊢
        exact hbug'
      have h2 :
          C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 *
            (∏ i : Fin 3, weilHeightStar (α i : ℚ)) *
            Real.log (max 3 (((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) /
              weilHeightStar (α 2 : ℚ))) ≤
          C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 *
            (∏ i : Fin 3, weilHeightStar (α i : ℚ)) * Real.log (max 3 X) :=
        mul_le_mul_of_nonneg_left hlog_max_le (by positivity)
      have h3 :
          C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 *
            (∏ i : Fin 3, weilHeightStar (α i : ℚ)) * Real.log (max 3 X) ≤
          C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 *
            (((Real.log 2)⁻¹ * Real.log (y : ℝ)) * Real.log (p : ℝ) * weilHeightStar A) *
            Real.log (max 3 X) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHprod_le (by positivity)) hlog_max_nonneg
      exact le_trans hval_ge (le_trans h1 (le_trans h2 h3))
    have hK1_nonneg : 0 ≤ 2 * K₁ := by dsimp [K₁]; positivity
    have hcomb := le_trans hqlogy_le_min (mul_le_mul_of_nonneg_left hval_le hK1_nonneg)
    have hstar_pos : 0 < weilHeightStar A := weilHeightStar_pos A
    have hX_mul :
        (X * weilHeightStar A) * Real.log (y : ℝ) ≤
          (bugeaudRawConst C₁ * Real.log (p : ℝ) * Real.log (max 3 X) * weilHeightStar A) *
            Real.log (y : ℝ) := by
      have hq_eq : (q : ℝ) = X * weilHeightStar A :=
        (div_mul_cancel₀ (q : ℝ) hstar_pos.ne').symm
      rw [← hq_eq]
      refine le_trans hcomb ?_
      have hraw :
          4 * (Real.log 6) ^ 2 / (Real.log 2) ^ 2 * C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 ≤
            bugeaudRawConst C₁ := le_max_right _ _
      have heq_alg :
          2 * K₁ * (C₁ ^ 3 * (3 : ℝ) ^ 9 * 2 *
            (((Real.log 2)⁻¹ * Real.log (y : ℝ)) * Real.log (p : ℝ) * weilHeightStar A) *
            Real.log (max 3 X)) =
          (4 * (Real.log 6) ^ 2 / (Real.log 2) ^ 2 * C₁ ^ 3 * (3 : ℝ) ^ 9 * 2) *
            (Real.log (p : ℝ) * Real.log (max 3 X) * weilHeightStar A * Real.log (y : ℝ)) := by
        dsimp [K₁]
        ring
      rw [heq_alg]
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hfac_nonneg :
          0 ≤ Real.log (p : ℝ) * Real.log (max 3 X) * weilHeightStar A * Real.log (y : ℝ) := by
        positivity
      calc (4 * (Real.log 6) ^ 2 / (Real.log 2) ^ 2 * C₁ ^ 3 * (3 : ℝ) ^ 9 * 2) *
            (Real.log (p : ℝ) * Real.log (max 3 X) * weilHeightStar A * Real.log (y : ℝ))
          ≤ bugeaudRawConst C₁ *
              (Real.log (p : ℝ) * Real.log (max 3 X) * weilHeightStar A * Real.log (y : ℝ)) :=
            mul_le_mul_of_nonneg_right hraw hfac_nonneg
        _ = (bugeaudRawConst C₁ * Real.log (p : ℝ) * Real.log (max 3 X) * weilHeightStar A) *
              Real.log (y : ℝ) := by ring
    have hX_star :
        X * weilHeightStar A ≤
          (bugeaudRawConst C₁ * Real.log (p : ℝ) * Real.log (max 3 X)) * weilHeightStar A :=
      le_of_mul_le_mul_right hX_mul hlogy_pos
    have hX_bound :
        X ≤ bugeaudRawConst C₁ * Real.log (p : ℝ) * Real.log (max 3 X) :=
      le_of_mul_le_mul_right hX_star hstar_pos
    have hlogp_ge5 : Real.log 5 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp5)
    have hinv := inversion_bound (C := bugeaudRawConst C₁) (le_max_left 1 _) hlogp_ge5 hX_bound
    have hmul_back := mul_le_mul_of_nonneg_right hinv hstar_pos.le
    have hq_eq : X * weilHeightStar A = (q : ℝ) := div_mul_cancel₀ (q : ℝ) hstar_pos.ne'
    rw [hq_eq] at hmul_back
    have hle_eff : invConst (bugeaudRawConst C₁) ≤ bugeaudEffConst C₁ := le_max_right _ _
    have hrhs_nonneg :
        0 ≤ weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
      have hlog5 : (1 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
      have hloglogp : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
      positivity
    calc (q : ℝ)
        ≤ invConst (bugeaudRawConst C₁) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) *
            weilHeightStar A := hmul_back
      _ = invConst (bugeaudRawConst C₁) *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) := by
            ring
      _ ≤ bugeaudEffConst C₁ *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_eff hrhs_nonneg
      _ = bugeaudEffConst C₁ * weilHeightStar A *
            Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
            ring

private def ComplexRat4Bound (C₀ : ℝ) : Prop :=
  ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 4))) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    (∀ s : Λ, (s : EuclideanSpace ℝ (Fin 4)) ≠ 0 → (1 : ℝ) ≤ ‖(s : EuclideanSpace ℝ (Fin 4))‖) →
    ∀ (χ : Multiplicative Λ →* ℚˣ),
      (∀ s : Λ, weilHeight (χ (Multiplicative.ofAdd s) : ℚ) ≤
        (1 : ℝ) * ‖(s : EuclideanSpace ℝ (Fin 4))‖) →
    ∀ (b : Λ),
      NotRootOfUnity (χ (Multiplicative.ofAdd b) : ℚ) →
      logPlus (1 / ‖(Rat.castHom ℂ) (χ (Multiplicative.ofAdd b) : ℚ) - 1‖) ≤
        (C₀ * ((4 : ℕ) : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 *
          ZLattice.covolume Λ MeasureTheory.volume *
          (1 + logPlus (‖(b : EuclideanSpace ℝ (Fin 4))‖ /
            ZLattice.covolume Λ MeasureTheory.volume))

private lemma complex_diag4_bound
    {C₀ : ℝ} (hC₀_pos : 0 < C₀) (hC₀ : ComplexRat4Bound C₀)
    (α : Fin 4 → ℚˣ) (H : Fin 4 → ℝ) (b : Fin 4 → ℤ)
    (hH1 : ∀ i, 1 ≤ H i)
    (hHα : ∀ i, weilHeight (α i : ℚ) ≤ H i)
    (hb3 : b 3 ≠ 0)
    (hz1 : (1 : ℚ) < ∏ i : Fin 4, (α i : ℚ) ^ (b i)) :
    logPlus (1 / |((∏ i : Fin 4, (α i : ℚ) ^ (b i) : ℚ) : ℝ) - 1|) ≤
      (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 * (∏ i : Fin 4, (2 * H i)) *
        (1 + logPlus ((∑ i : Fin 4, (2 * H i) * ((b i).natAbs : ℝ)) /
          (∏ i : Fin 4, (2 * H i)))) := by
  let ob : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    EuclideanSpace.basisFun (Fin 4) ℝ
  let b₀ : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := ob.toBasis
  have h2H_pos : ∀ i : Fin 4, 0 < 2 * H i := fun i => by linarith [hH1 i]
  let u : Fin 4 → ℝˣ := fun i => Units.mk0 (2 * H i) (h2H_pos i).ne'
  let bℝ : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := b₀.unitsSMul u
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℤ (Set.range bℝ)
  haveI : DiscreteTopology Λ := by dsimp [Λ]; infer_instance
  haveI : IsZLattice ℝ Λ := by dsimp [Λ]; infer_instance
  let bℤ : Module.Basis (Fin 4) ℤ Λ := bℝ.restrictScalars ℤ
  have hcoord : ∀ (s : Λ) (i : Fin 4),
      (s : EuclideanSpace ℝ (Fin 4)) i = (2 * H i) * ((bℤ.repr s i : ℤ) : ℝ) := by
    intro s i
    have h1 : (algebraMap ℤ ℝ) (bℤ.repr s i) = bℝ.repr (s : EuclideanSpace ℝ (Fin 4)) i :=
      bℝ.restrictScalars_repr_apply ℤ s i
    rw [eq_intCast] at h1
    have h2 : bℝ.repr (s : EuclideanSpace ℝ (Fin 4)) i =
        (2 * H i)⁻¹ * (s : EuclideanSpace ℝ (Fin 4)) i := by
      dsimp [bℝ, b₀, ob, u]
      rw [Module.Basis.repr_unitsSMul, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
        smul_eq_mul]
    rw [h2] at h1
    have hne : 2 * H i ≠ 0 := (h2H_pos i).ne'
    calc (s : EuclideanSpace ℝ (Fin 4)) i
        = ((2 * H i) * (2 * H i)⁻¹) * (s : EuclideanSpace ℝ (Fin 4)) i := by
            rw [mul_inv_cancel₀ hne, one_mul]
      _ = (2 * H i) * ((2 * H i)⁻¹ * (s : EuclideanSpace ℝ (Fin 4)) i) := by ring
      _ = (2 * H i) * ((bℤ.repr s i : ℤ) : ℝ) := by rw [← h1]
  have hcovol : ZLattice.covolume Λ MeasureTheory.volume = ∏ i : Fin 4, (2 * H i) := by
    have hfd : MeasureTheory.IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain bℝ)
        MeasureTheory.volume := by
      dsimp [Λ]
      exact ZSpan.isAddFundamentalDomain bℝ MeasureTheory.volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ MeasureTheory.volume hfd,
      ZSpan.measureReal_fundamentalDomain bℝ MeasureTheory.volume b₀,
      MeasureTheory.measureReal_congr
        (ZSpan.fundamentalDomain_ae_parallelepiped b₀ MeasureTheory.volume)]
    have hdet : b₀.det bℝ = ∏ i : Fin 4, (2 * H i) := by
      dsimp [bℝ, u]
      rw [b₀.det_unitsSMul_self]
      exact Finset.prod_congr rfl fun i _ => Units.val_mk0 (h2H_pos i).ne'
    have hprod_pos : 0 < ∏ i : Fin 4, (2 * H i) :=
      Finset.prod_pos fun i _ => h2H_pos i
    rw [hdet, abs_of_pos hprod_pos]
    dsimp only [b₀]
    rw [ob.coe_toBasis, MeasureTheory.measureReal_def, ob.volume_parallelepiped,
      ENNReal.toReal_one, mul_one]
  have hmin : ∀ s : Λ, (s : EuclideanSpace ℝ (Fin 4)) ≠ 0 →
      (1 : ℝ) ≤ ‖(s : EuclideanSpace ℝ (Fin 4))‖ := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => hs (by simp [h])
    have hrepr_ne : bℤ.repr s ≠ 0 := fun h => hs0 (bℤ.repr.injective (by simp [h]))
    have hex : ∃ i₀ : Fin 4, bℤ.repr s i₀ ≠ 0 := by
      by_contra! hall
      apply hrepr_ne
      ext i
      exact hall i
    rcases hex with ⟨i₀, hi₀⟩
    have hnat1 : 1 ≤ (bℤ.repr s i₀).natAbs := Int.natAbs_pos.mpr hi₀
    have hreal1 : (1 : ℝ) ≤ ((bℤ.repr s i₀).natAbs : ℝ) := by exact_mod_cast hnat1
    have hsq_coord : (1 : ℝ) ≤ ((s : EuclideanSpace ℝ (Fin 4)) i₀) ^ 2 := by
      rw [hcoord s i₀, mul_pow]
      have habs_sq : (((bℤ.repr s i₀).natAbs : ℝ)) ^ 2 = ((bℤ.repr s i₀ : ℤ) : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      rw [← habs_sq]
      have h2H_ge1 : (1 : ℝ) ≤ 2 * H i₀ := by linarith [hH1 i₀]
      have hsq1 : (1 : ℝ) ≤ (2 * H i₀) ^ 2 := one_le_pow₀ h2H_ge1
      have hsq2 : (1 : ℝ) ≤ (((bℤ.repr s i₀).natAbs : ℝ)) ^ 2 := one_le_pow₀ hreal1
      simpa only [one_mul] using mul_le_mul hsq1 hsq2 zero_le_one (sq_nonneg _)
    have hsum_ge : ((s : EuclideanSpace ℝ (Fin 4)) i₀) ^ 2 ≤
        ∑ i : Fin 4, ((s : EuclideanSpace ℝ (Fin 4)) i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    have hnorm_sq : (1 : ℝ) ≤ ‖(s : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      linarith
    nlinarith [norm_nonneg (s : EuclideanSpace ℝ (Fin 4))]
  let χ : Multiplicative Λ →* ℚˣ :=
    { toFun := fun m => ∏ i : Fin 4, (α i) ^ (bℤ.repr (Multiplicative.toAdd m) i)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, map_add, Finsupp.coe_add, Pi.add_apply, zpow_add,
          Finset.prod_mul_distrib] }
  have hheight : ∀ s : Λ,
      weilHeight (χ (Multiplicative.ofAdd s) : ℚ) ≤
        (1 : ℝ) * ‖(s : EuclideanSpace ℝ (Fin 4))‖ := by
    intro s
    have hcoe : (χ (Multiplicative.ofAdd s) : ℚ) =
        ∏ i : Fin 4, (α i : ℚ) ^ (bℤ.repr s i) := by
      dsimp [χ]
      rw [Units.coe_prod]
      exact Finset.prod_congr rfl fun i _ => Units.val_zpow_eq_zpow_val (α i) (bℤ.repr s i)
    rw [hcoe]
    have hwh : weilHeight (∏ i : Fin 4, (α i : ℚ) ^ (bℤ.repr s i)) ≤
        ∑ i : Fin 4, ((bℤ.repr s i).natAbs : ℝ) * H i := by
      refine le_trans (weilHeight_prod_zpow_le (fun i => (α i : ℚ)) (fun i => bℤ.repr s i)) ?_
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (hHα i) (Nat.cast_nonneg _)
    set x : Fin 4 → ℝ := fun i => ((bℤ.repr s i).natAbs : ℝ) * H i
    have hx_nonneg : ∀ i, 0 ≤ x i := fun i =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hH1 i])
    have hx_sq : ∀ i : Fin 4, ((s : EuclideanSpace ℝ (Fin 4)) i) ^ 2 = 4 * (x i) ^ 2 := by
      intro i
      rw [hcoord s i]
      dsimp [x]
      have habs_sq : (((bℤ.repr s i).natAbs : ℝ)) ^ 2 = ((bℤ.repr s i : ℤ) : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      calc ((2 * H i) * ((bℤ.repr s i : ℤ) : ℝ)) ^ 2
          = 4 * (H i) ^ 2 * ((bℤ.repr s i : ℤ) : ℝ) ^ 2 := by ring
        _ = 4 * (H i) ^ 2 * (((bℤ.repr s i).natAbs : ℝ)) ^ 2 := by rw [← habs_sq]
        _ = 4 * (((bℤ.repr s i).natAbs : ℝ) * H i) ^ 2 := by ring
    have hsum_sq : (∑ i : Fin 4, x i) ^ 2 ≤ ‖(s : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [hx_sq]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hdiff :
          (4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 + 4 * (x 2) ^ 2 + 4 * (x 3) ^ 2) -
              (x 0 + x 1 + x 2 + x 3) ^ 2 =
            (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 +
              (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 2 - x 3) ^ 2 := by
        ring
      have hdiff_nonneg :
          0 ≤ (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 +
              (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 2 - x 3) ^ 2 := by
        positivity
      linarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin 4, x i := Finset.sum_nonneg fun i _ => hx_nonneg i
    have hsum_le : ∑ i : Fin 4, x i ≤ ‖(s : EuclideanSpace ℝ (Fin 4))‖ := by
      nlinarith [norm_nonneg (s : EuclideanSpace ℝ (Fin 4))]
    linarith
  let b_vec : Λ := bℤ.equivFun.symm b
  have hb_repr : ∀ i : Fin 4, bℤ.repr b_vec i = b i := by
    intro i
    change bℤ.equivFun b_vec i = b i
    exact congr_fun (bℤ.equivFun.apply_symm_apply b) i
  have hχb : (χ (Multiplicative.ofAdd b_vec) : ℚ) = ∏ i : Fin 4, (α i : ℚ) ^ (b i) := by
    dsimp [χ]
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hb_repr i, Units.val_zpow_eq_zpow_val]
  have hnotroot : NotRootOfUnity (χ (Multiplicative.ofAdd b_vec) : ℚ) := by
    rw [hχb]
    intro n hn
    exact ne_of_gt (one_lt_pow₀ hz1 hn.ne')
  have hmain := hC₀ Λ hmin χ hheight b_vec hnotroot
  have hσ : ‖(Rat.castHom ℂ) (χ (Multiplicative.ofAdd b_vec) : ℚ) - 1‖ =
      |((∏ i : Fin 4, (α i : ℚ) ^ (b i) : ℚ) : ℝ) - 1| := by
    rw [hχb, Rat.coe_castHom]
    have hsub : ((∏ i : Fin 4, (α i : ℚ) ^ (b i) : ℚ) : ℂ) - 1 =
        (((∏ i : Fin 4, (α i : ℚ) ^ (b i) - 1 : ℚ)) : ℂ) := by
      push_cast
      rfl
    rw [hsub, Complex.norm_ratCast, Rat.cast_sub, Rat.cast_one]
  have hb_ne0 : (b_vec : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro h0
    have hc3 := hcoord b_vec 3
    rw [h0, hb_repr 3] at hc3
    have hzero3 : ((0 : EuclideanSpace ℝ (Fin 4)) 3) = 0 := rfl
    rw [hzero3] at hc3
    have hb3_real : (b 3 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb3
    exact mul_ne_zero (h2H_pos 3).ne' hb3_real hc3.symm
  have hbnorm_pos : 0 < ‖(b_vec : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.mpr hb_ne0
  have hbnorm_le : ‖(b_vec : EuclideanSpace ℝ (Fin 4))‖ ≤
      ∑ i : Fin 4, (2 * H i) * ((b i).natAbs : ℝ) := by
    set t : Fin 4 → ℝ := fun i => (2 * H i) * ((b i).natAbs : ℝ)
    have ht_nonneg : ∀ i, 0 ≤ t i := fun i => mul_nonneg (h2H_pos i).le (Nat.cast_nonneg _)
    have ht_sq : ∀ i : Fin 4, ((b_vec : EuclideanSpace ℝ (Fin 4)) i) ^ 2 = (t i) ^ 2 := by
      intro i
      rw [hcoord b_vec i, hb_repr i]
      dsimp [t]
      have habs_sq : (((b i).natAbs : ℝ)) ^ 2 = (b i : ℝ) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      calc ((2 * H i) * (b i : ℝ)) ^ 2
          = 4 * (H i) ^ 2 * (b i : ℝ) ^ 2 := by ring
        _ = 4 * (H i) ^ 2 * (((b i).natAbs : ℝ)) ^ 2 := by rw [← habs_sq]
        _ = ((2 * H i) * ((b i).natAbs : ℝ)) ^ 2 := by ring
    have hsq : ‖(b_vec : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ (∑ i : Fin 4, t i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [ht_sq]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hdiff :
          (t 0 + t 1 + t 2 + t 3) ^ 2 -
              ((t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 + (t 3) ^ 2) =
            2 * (t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3) := by
        ring
      have h0 := ht_nonneg 0
      have h1 := ht_nonneg 1
      have h2 := ht_nonneg 2
      have h3 := ht_nonneg 3
      have hdiff_nonneg :
          0 ≤ 2 * (t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3) := by
        positivity
      linarith
    have hsum_t_nonneg : 0 ≤ ∑ i : Fin 4, t i := Finset.sum_nonneg fun i _ => ht_nonneg i
    nlinarith
  have hV_pos : 0 < ∏ i : Fin 4, (2 * H i) := Finset.prod_pos fun i _ => h2H_pos i
  rw [hσ, hcovol, Nat.cast_ofNat] at hmain
  have hlp_mono :
      logPlus (‖(b_vec : EuclideanSpace ℝ (Fin 4))‖ / ∏ i : Fin 4, (2 * H i)) ≤
        logPlus ((∑ i : Fin 4, (2 * H i) * ((b i).natAbs : ℝ)) / ∏ i : Fin 4, (2 * H i)) :=
    logPlus_mono (div_pos hbnorm_pos hV_pos) (div_le_div_of_nonneg_right hbnorm_le hV_pos.le)
  have hfac_nonneg : 0 ≤ (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 * (∏ i : Fin 4, (2 * H i)) := by
    positivity
  exact le_trans hmain (mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg)

private noncomputable def archRawConst (C₀ : ℝ) : ℝ :=
  max 1 (384 * Real.log 6 / Real.log 2 * (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4)

private noncomputable def archEffConst (C₀ : ℝ) : ℝ :=
  max ((8 / Real.log 2) / (Real.log 5 * Real.log (Real.log 5)))
    (invConst (archRawConst C₀))

private lemma case_archimedean
    {C₀ : ℝ} (hC₀_pos : 0 < C₀) (hC₀ : ComplexRat4Bound C₀)
    {p : ℕ} (hp5 : 5 ≤ p)
    {A : ℚ} (hA : 0 < A)
    {a b e₁ e₂ ℓ y q : ℕ}
    (ha2 : 2 ≤ a) (ha6 : a ≤ 6) (hb1 : 1 ≤ b)
    (hy : 2 ≤ y) (hq : 2 ≤ q) (hℓ : ℓ < q)
    (hdom : b ^ (2 * e₂) < a ^ e₁)
    (heq : ((a : ℚ) ^ e₁ + (b : ℚ) ^ e₂ + 1 : ℚ) = A * (p : ℚ) ^ ℓ * (y : ℚ) ^ q) :
    (q : ℝ) ≤
      archEffConst C₀ * weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogy_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have hlogp_ge5 : Real.log 5 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp5)
  have hlog5_gt1 : (1 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set S : ℝ := Real.log (y : ℝ) + ((ℓ : ℝ) / (q : ℝ)) * Real.log (p : ℝ)
  have hS_ge : Real.log 2 ≤ S := by
    dsimp [S]
    have hnonneg : 0 ≤ ((ℓ : ℝ) / (q : ℝ)) * Real.log (p : ℝ) := by positivity
    linarith
  have hS_pos : 0 < S := lt_of_lt_of_le hlog2_pos hS_ge
  have hbe_sq_eq : (b ^ e₂) ^ 2 = b ^ (2 * e₂) := by
    rw [← pow_mul, mul_comm]
  have hbe_le_sq : b ^ e₂ ≤ (b ^ e₂) ^ 2 := by
    rw [sq]
    simpa only [mul_one] using Nat.mul_le_mul_left (b ^ e₂) (Nat.one_le_pow e₂ b hb1)
  have hbe_lt_ae : b ^ e₂ < a ^ e₁ :=
    lt_of_le_of_lt (hbe_sq_eq ▸ hbe_le_sq) hdom
  have hae_gt1 : 1 < a ^ e₁ :=
    lt_of_le_of_lt (Nat.one_le_pow (2 * e₂) b hb1) hdom
  have heq_real : (a : ℝ) ^ e₁ + (b : ℝ) ^ e₂ + 1 = (A : ℝ) * (p : ℝ) ^ ℓ * (y : ℝ) ^ q := by
    exact_mod_cast heq
  have hae_lt_rhs : (a : ℝ) ^ e₁ < (A : ℝ) * ((p : ℝ) ^ ℓ * (y : ℝ) ^ q) := by
    have hpos : (0 : ℝ) < (b : ℝ) ^ e₂ + 1 := by positivity
    linarith
  have hrhs_le_3ae : (A : ℝ) * ((p : ℝ) ^ ℓ * (y : ℝ) ^ q) ≤ 3 * (a : ℝ) ^ e₁ := by
    have h1 : (b : ℝ) ^ e₂ ≤ (a : ℝ) ^ e₁ := by exact_mod_cast hbe_lt_ae.le
    have h2 : (1 : ℝ) ≤ (a : ℝ) ^ e₁ := by exact_mod_cast hae_gt1.le
    linarith
  have hlog_py : Real.log ((p : ℝ) ^ ℓ * (y : ℝ) ^ q) = (q : ℝ) * S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    dsimp [S]
    calc (ℓ : ℝ) * Real.log (p : ℝ) + (q : ℝ) * Real.log (y : ℝ)
        = (q : ℝ) * Real.log (y : ℝ) + ((q : ℝ) * ((ℓ : ℝ) / (q : ℝ))) * Real.log (p : ℝ) := by
            rw [mul_div_cancel₀ (ℓ : ℝ) hq_pos.ne']
            ring
      _ = (q : ℝ) * (Real.log (y : ℝ) + ((ℓ : ℝ) / (q : ℝ)) * Real.log (p : ℝ)) := by ring
  have hA_bounds := exp_neg_weilHeight_le_rat hA
  have he1_upper_raw : (e₁ : ℝ) * Real.log (a : ℝ) ≤ weilHeightStar A + (q : ℝ) * S := by
    have h1 : (a : ℝ) ^ e₁ ≤ Real.exp (weilHeight A) * ((p : ℝ) ^ ℓ * (y : ℝ) ^ q) :=
      le_trans hae_lt_rhs.le
        (mul_le_mul_of_nonneg_right hA_bounds.2 (by positivity))
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, hlog_py] at h2
    have hstar : weilHeight A ≤ weilHeightStar A := weilHeight_le_weilHeightStar A
    linarith
  have he1_lower_raw : (q : ℝ) * S - 3 * weilHeightStar A ≤ (e₁ : ℝ) * Real.log (a : ℝ) := by
    have h1 : Real.exp (-weilHeight A) * ((p : ℝ) ^ ℓ * (y : ℝ) ^ q) ≤ 3 * (a : ℝ) ^ e₁ :=
      le_trans (mul_le_mul_of_nonneg_right hA_bounds.1 (by positivity)) hrhs_le_3ae
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, hlog_py,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have hlog3 : Real.log 3 < 2 := lt_trans Real.log_three_lt_d9 (by norm_num)
    have hstar1 : (1 : ℝ) ≤ weilHeightStar A := one_le_weilHeightStar A
    have hstar2 : weilHeight A ≤ weilHeightStar A := weilHeight_le_weilHeightStar A
    linarith
  have hrhs_nonneg :
      0 ≤ weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
    have hloglogp : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
    have hstar_pos : 0 < weilHeightStar A := weilHeightStar_pos A
    positivity
  by_cases hsmall : (q : ℝ) * S ≤ 8 * weilHeightStar A
  · have hq_le : (q : ℝ) ≤ (8 / Real.log 2) * weilHeightStar A := by
      have h1 : (q : ℝ) * Real.log 2 ≤ 8 * weilHeightStar A :=
        le_trans (mul_le_mul_of_nonneg_left hS_ge (Nat.cast_nonneg q)) hsmall
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlog2_pos.le)
      have h3 : (q : ℝ) * Real.log 2 * (Real.log 2)⁻¹ = (q : ℝ) := by
        rw [mul_assoc, mul_inv_cancel₀ hlog2_pos.ne', mul_one]
      rw [h3] at h2
      linarith [show 8 * weilHeightStar A * (Real.log 2)⁻¹ =
        (8 / Real.log 2) * weilHeightStar A by ring]
    have hbd := bound_of_le_const_mul_height (by positivity) hp5 hq_le
    have hle_eff :
        (8 / Real.log 2) / (Real.log 5 * Real.log (Real.log 5)) ≤ archEffConst C₀ :=
      le_max_left _ _
    calc (q : ℝ)
        ≤ ((8 / Real.log 2) / (Real.log 5 * Real.log (Real.log 5))) *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) := by
            linarith
      _ ≤ archEffConst C₀ *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_eff hrhs_nonneg
      _ = archEffConst C₀ * weilHeightStar A *
            Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
            ring
  · push_neg at hsmall
    have he1_low : (1 / 2) * ((q : ℝ) * S) ≤ (e₁ : ℝ) * Real.log (a : ℝ) := by linarith
    have he1_high : (e₁ : ℝ) * Real.log (a : ℝ) ≤ (3 / 2) * ((q : ℝ) * S) := by linarith
    set k₁ : ℕ := e₁ / q
    set r₁ : ℕ := e₁ % q
    have hr₁_lt : r₁ < q := Nat.mod_lt e₁ (by omega)
    have he₁_div : k₁ * q + r₁ = e₁ := by
      dsimp [k₁, r₁]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod e₁ q
    let α : Fin 4 → ℚˣ :=
      ![Units.mk0 (a : ℚ) (by positivity),
        Units.mk0 (p : ℚ) (by positivity),
        Units.mk0 ((y : ℚ) / (a : ℚ) ^ k₁) (by positivity),
        Units.mk0 A hA.ne']
    let b_exp : Fin 4 → ℤ := ![-(r₁ : ℤ), (ℓ : ℤ), (q : ℤ), 1]
    have hα0 : (α 0 : ℚ) = (a : ℚ) := rfl
    have hα1 : (α 1 : ℚ) = (p : ℚ) := rfl
    have hα2 : (α 2 : ℚ) = (y : ℚ) / (a : ℚ) ^ k₁ := rfl
    have hα3 : (α 3 : ℚ) = A := rfl
    have hb0 : b_exp 0 = -(r₁ : ℤ) := rfl
    have hb1' : b_exp 1 = (ℓ : ℤ) := rfl
    have hb2 : b_exp 2 = (q : ℤ) := rfl
    have hb3 : b_exp 3 = 1 := rfl
    have hz_eq :
        (∏ i : Fin 4, (α i : ℚ) ^ (b_exp i)) = 1 + ((b : ℚ) ^ e₂ + 1) / (a : ℚ) ^ e₁ := by
      rw [Fin.prod_univ_four, hα0, hα1, hα2, hα3, hb0, hb1', hb2, hb3,
        zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, zpow_one,
        div_pow, ← pow_mul]
      have ha_r1_ne : (a : ℚ) ^ r₁ ≠ 0 := by positivity
      have ha_kq_ne : (a : ℚ) ^ (k₁ * q) ≠ 0 := by positivity
      have ha_e1_ne : (a : ℚ) ^ e₁ ≠ 0 := by positivity
      apply mul_right_cancel₀ ha_e1_ne
      have hpow_split : (a : ℚ) ^ e₁ = (a : ℚ) ^ (k₁ * q) * (a : ℚ) ^ r₁ := by
        rw [← he₁_div, pow_add]
      have hlhs :
          (((a : ℚ) ^ r₁)⁻¹ * (p : ℚ) ^ ℓ * ((y : ℚ) ^ q / (a : ℚ) ^ (k₁ * q)) * A) *
            (a : ℚ) ^ e₁ = (a : ℚ) ^ e₁ + (b : ℚ) ^ e₂ + 1 := by
        calc (((a : ℚ) ^ r₁)⁻¹ * (p : ℚ) ^ ℓ * ((y : ℚ) ^ q / (a : ℚ) ^ (k₁ * q)) * A) *
              (a : ℚ) ^ e₁
            = (((a : ℚ) ^ r₁)⁻¹ * (p : ℚ) ^ ℓ * ((y : ℚ) ^ q / (a : ℚ) ^ (k₁ * q)) * A) *
                ((a : ℚ) ^ (k₁ * q) * (a : ℚ) ^ r₁) := by rw [hpow_split]
          _ = ((a : ℚ) ^ r₁ * ((a : ℚ) ^ r₁)⁻¹) *
                (((y : ℚ) ^ q / (a : ℚ) ^ (k₁ * q)) * (a : ℚ) ^ (k₁ * q)) *
                (A * (p : ℚ) ^ ℓ) := by ring
          _ = 1 * (y : ℚ) ^ q * (A * (p : ℚ) ^ ℓ) := by
                rw [mul_inv_cancel₀ ha_r1_ne, div_mul_cancel₀ _ ha_kq_ne]
          _ = A * (p : ℚ) ^ ℓ * (y : ℚ) ^ q := by ring
          _ = (a : ℚ) ^ e₁ + (b : ℚ) ^ e₂ + 1 := heq.symm
      have hrhs :
          (1 + ((b : ℚ) ^ e₂ + 1) / (a : ℚ) ^ e₁) * (a : ℚ) ^ e₁ =
            (a : ℚ) ^ e₁ + (b : ℚ) ^ e₂ + 1 := by
        calc (1 + ((b : ℚ) ^ e₂ + 1) / (a : ℚ) ^ e₁) * (a : ℚ) ^ e₁
            = (a : ℚ) ^ e₁ + (((b : ℚ) ^ e₂ + 1) / (a : ℚ) ^ e₁) * (a : ℚ) ^ e₁ := by ring
          _ = (a : ℚ) ^ e₁ + ((b : ℚ) ^ e₂ + 1) := by rw [div_mul_cancel₀ _ ha_e1_ne]
          _ = (a : ℚ) ^ e₁ + (b : ℚ) ^ e₂ + 1 := by ring
      rw [hlhs, hrhs]
    have hz1 : (1 : ℚ) < ∏ i : Fin 4, (α i : ℚ) ^ (b_exp i) := by
      rw [hz_eq]
      have hpos : (0 : ℚ) < ((b : ℚ) ^ e₂ + 1) / (a : ℚ) ^ e₁ := by positivity
      linarith
    have hlogPlus_low :
        (1 / 8) * ((q : ℝ) * S) ≤
          logPlus (1 / |((∏ i : Fin 4, (α i : ℚ) ^ (b_exp i) : ℚ) : ℝ) - 1|) := by
      set Δ : ℝ := |((∏ i : Fin 4, (α i : ℚ) ^ (b_exp i) : ℚ) : ℝ) - 1|
      have hΔ_eq : Δ = ((b : ℝ) ^ e₂ + 1) / (a : ℝ) ^ e₁ := by
        dsimp [Δ]
        rw [hz_eq]
        push_cast
        rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      have hΔ_pos : 0 < Δ := by
        rw [hΔ_eq]
        positivity
      set sqA : ℝ := Real.sqrt ((a : ℝ) ^ e₁)
      have hsqA_ge1 : 1 ≤ sqA := by
        dsimp [sqA]
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hae_gt1.le)
      have hsqA_pos : 0 < sqA := lt_of_lt_of_le zero_lt_one hsqA_ge1
      have hbe_le_sqA : (b : ℝ) ^ e₂ ≤ sqA := by
        have hdom_real : ((b : ℝ) ^ e₂) ^ 2 ≤ (a : ℝ) ^ e₁ := by
          have hdom_nat : (b ^ e₂) ^ 2 ≤ a ^ e₁ := (hbe_sq_eq ▸ hdom).le
          exact_mod_cast hdom_nat
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ e₂)]
        exact Real.sqrt_le_sqrt hdom_real
      have hΔ_le : Δ ≤ 2 / sqA := by
        rw [hΔ_eq]
        have hae_sq : (a : ℝ) ^ e₁ = sqA * sqA :=
          (Real.mul_self_sqrt (by positivity)).symm
        rw [hae_sq]
        have hnum : (b : ℝ) ^ e₂ + 1 ≤ 2 * sqA := by linarith
        have h1 : ((b : ℝ) ^ e₂ + 1) / (sqA * sqA) ≤ (2 * sqA) / (sqA * sqA) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have h2 : (2 * sqA) / (sqA * sqA) = 2 / sqA := by
          apply mul_right_cancel₀ (mul_ne_zero hsqA_pos.ne' hsqA_pos.ne')
          rw [div_mul_cancel₀ _ (mul_ne_zero hsqA_pos.ne' hsqA_pos.ne')]
          calc 2 * sqA
              = ((2 / sqA) * sqA) * sqA := by rw [div_mul_cancel₀ 2 hsqA_pos.ne']
            _ = (2 / sqA) * (sqA * sqA) := by ring
        rwa [h2] at h1
      have hinv_ge : sqA / 2 ≤ 1 / Δ := by
        have h1 : Δ * sqA ≤ 2 := by
          have hm := mul_le_mul_of_nonneg_right hΔ_le hsqA_pos.le
          rwa [div_mul_cancel₀ 2 hsqA_pos.ne'] at hm
        have h2 := mul_le_mul_of_nonneg_right h1
          (show 0 ≤ (2 : ℝ)⁻¹ * Δ⁻¹ by positivity)
        have hl : (Δ * sqA) * (2⁻¹ * Δ⁻¹) = sqA / 2 := by
          calc (Δ * sqA) * (2⁻¹ * Δ⁻¹)
              = (Δ * Δ⁻¹) * (sqA / 2) := by ring
            _ = sqA / 2 := by rw [mul_inv_cancel₀ hΔ_pos.ne', one_mul]
        have hr : 2 * ((2 : ℝ)⁻¹ * Δ⁻¹) = 1 / Δ := by
          calc 2 * ((2 : ℝ)⁻¹ * Δ⁻¹)
              = ((2 : ℝ) * 2⁻¹) * (1 / Δ) := by ring
            _ = 1 / Δ := by rw [mul_inv_cancel₀ (by norm_num), one_mul]
        rw [hl, hr] at h2
        exact h2
      have hlog_ge : Real.log (sqA / 2) ≤ logPlus (1 / Δ) :=
        le_trans (Real.log_le_log (by positivity) hinv_ge) (log_le_logPlus (1 / Δ))
      have hlog_sqA : Real.log (sqA / 2) =
          ((e₁ : ℝ) * Real.log (a : ℝ)) / 2 - Real.log 2 := by
        rw [Real.log_div hsqA_pos.ne' (by norm_num)]
        dsimp [sqA]
        rw [Real.log_sqrt (by positivity), Real.log_pow]
      have hstar_ge1 : (1 : ℝ) ≤ weilHeightStar A := one_le_weilHeightStar A
      linarith
    let H : Fin 4 → ℝ :=
      ![max 1 (Real.log (a : ℝ)),
        Real.log (p : ℝ),
        max 1 (weilHeight ((y : ℚ) / (a : ℚ) ^ k₁)),
        weilHeightStar A]
    have hH0 : H 0 = max 1 (Real.log (a : ℝ)) := rfl
    have hH1_eq : H 1 = Real.log (p : ℝ) := rfl
    have hH2 : H 2 = max 1 (weilHeight ((y : ℚ) / (a : ℚ) ^ k₁)) := rfl
    have hH3 : H 3 = weilHeightStar A := rfl
    have hH1 : ∀ i : Fin 4, 1 ≤ H i := by
      intro i
      rcases i with ⟨_ | _ | _ | _ | i', hi⟩
      · exact le_max_left 1 _
      · change 1 ≤ Real.log (p : ℝ)
        linarith
      · exact le_max_left 1 _
      · exact one_le_weilHeightStar A
      · omega
    have hHα : ∀ i : Fin 4, weilHeight (α i : ℚ) ≤ H i := by
      intro i
      rcases i with ⟨_ | _ | _ | _ | i', hi⟩
      · change weilHeight (a : ℚ) ≤ max 1 (Real.log (a : ℝ))
        rw [weilHeight_natCast (by omega)]
        exact le_max_right 1 _
      · change weilHeight (p : ℚ) ≤ Real.log (p : ℝ)
        rw [weilHeight_natCast (by omega)]
      · change weilHeight ((y : ℚ) / (a : ℚ) ^ k₁) ≤
          max 1 (weilHeight ((y : ℚ) / (a : ℚ) ^ k₁))
        exact le_max_right 1 _
      · exact weilHeight_le_weilHeightStar A
      · omega
    have hhb3 : b_exp 3 ≠ 0 := by
      rw [hb3]
      norm_num
    have hcomp := complex_diag4_bound hC₀_pos hC₀ α H b_exp hH1 hHα hhb3 hz1
    have hH0_le : H 0 ≤ Real.log 6 := by
      rw [hH0]
      have h56 : Real.log 5 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
      have ha_le6 : Real.log (a : ℝ) ≤ Real.log 6 :=
        Real.log_le_log (by positivity) (by exact_mod_cast ha6)
      exact max_le (by linarith) ha_le6
    have hH2_le : H 2 ≤ (3 / (2 * Real.log 2)) * S := by
      rw [hH2]
      have h1_le : (1 : ℝ) ≤ (3 / (2 * Real.log 2)) * S := by
        have hinvS : (1 : ℝ) ≤ (Real.log 2)⁻¹ * S := by
          calc (1 : ℝ)
              = (Real.log 2)⁻¹ * Real.log 2 := by
                  rw [mul_comm, mul_inv_cancel₀ hlog2_pos.ne']
            _ ≤ (Real.log 2)⁻¹ * S :=
                  mul_le_mul_of_nonneg_left hS_ge (inv_nonneg.mpr hlog2_pos.le)
        have hthree_halves : (Real.log 2)⁻¹ * S ≤ (3 / (2 * Real.log 2)) * S := by
          have hpos_inv : 0 < (Real.log 2)⁻¹ * S := by positivity
          linarith [show (3 / (2 * Real.log 2)) * S = (3 / 2) * ((Real.log 2)⁻¹ * S) by ring]
        exact le_trans hinvS hthree_halves
      refine max_le h1_le ?_
      refine le_trans (weilHeight_nat_div_pow_le (by omega : 1 ≤ y) (by omega : 1 ≤ a)) ?_
      have hS_le_scaled : (3 / 2) * S ≤ (3 / (2 * Real.log 2)) * S := by
        have hdiff : (3 / (2 * Real.log 2)) * S - (3 / 2) * S =
            (3 / 2) * S * ((1 - Real.log 2) * (Real.log 2)⁻¹) := by
          calc (3 / (2 * Real.log 2)) * S - (3 / 2) * S
              = (3 / 2) * S * ((Real.log 2)⁻¹ - 1) := by ring
            _ = (3 / 2) * S * ((Real.log 2)⁻¹ - Real.log 2 * (Real.log 2)⁻¹) := by
                  rw [mul_inv_cancel₀ hlog2_pos.ne']
            _ = (3 / 2) * S * ((1 - Real.log 2) * (Real.log 2)⁻¹) := by ring
        have hpos_rhs : 0 ≤ (3 / 2) * S * ((1 - Real.log 2) * (Real.log 2)⁻¹) :=
          mul_nonneg (by positivity)
            (mul_nonneg (by linarith) (inv_nonneg.mpr hlog2_pos.le))
        linarith
      refine max_le ?_ ?_
      · have hlogy_le_S : Real.log (y : ℝ) ≤ S := by
          dsimp [S]
          have hnonneg : 0 ≤ ((ℓ : ℝ) / (q : ℝ)) * Real.log (p : ℝ) := by positivity
          linarith
        exact le_trans (by linarith : Real.log (y : ℝ) ≤ (3 / 2) * S) hS_le_scaled
      · have hk1q_le : k₁ * q ≤ e₁ := by omega
        have hk1q_real : (k₁ : ℝ) * (q : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast hk1q_le
        have hloga_nonneg : 0 ≤ Real.log (a : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
        have hmul_q :
            ((k₁ : ℝ) * Real.log (a : ℝ)) * (q : ℝ) ≤ ((3 / 2) * S) * (q : ℝ) := by
          calc ((k₁ : ℝ) * Real.log (a : ℝ)) * (q : ℝ)
              = ((k₁ : ℝ) * (q : ℝ)) * Real.log (a : ℝ) := by ring
            _ ≤ (e₁ : ℝ) * Real.log (a : ℝ) :=
                  mul_le_mul_of_nonneg_right hk1q_real hloga_nonneg
            _ ≤ (3 / 2) * ((q : ℝ) * S) := he1_high
            _ = ((3 / 2) * S) * (q : ℝ) := by ring
        exact le_trans (le_of_mul_le_mul_right hmul_q hq_pos) hS_le_scaled
    set V : ℝ := ∏ i : Fin 4, (2 * H i)
    have hV_eq : V = 16 * H 0 * H 1 * H 2 * H 3 := by
      dsimp [V]
      rw [Fin.prod_univ_four]
      ring
    have hV_pos : 0 < V := Finset.prod_pos fun i _ => by linarith [hH1 i]
    have hV_le :
        V ≤ (24 * Real.log 6 / Real.log 2) * S * Real.log (p : ℝ) * weilHeightStar A := by
      rw [hV_eq, hH1_eq, hH3]
      have h0_nonneg : 0 ≤ H 0 := by linarith [hH1 0]
      have h2_nonneg : 0 ≤ H 2 := by linarith [hH1 2]
      have hstar_pos : 0 < weilHeightStar A := weilHeightStar_pos A
      have h02 : H 0 * H 2 ≤ Real.log 6 * ((3 / (2 * Real.log 2)) * S) :=
        mul_le_mul hH0_le hH2_le h2_nonneg (Real.log_pos (by norm_num)).le
      have hmul := mul_le_mul_of_nonneg_right h02
        (show 0 ≤ 16 * Real.log (p : ℝ) * weilHeightStar A by positivity)
      linarith [show 16 * H 0 * Real.log (p : ℝ) * H 2 * weilHeightStar A =
          (H 0 * H 2) * (16 * Real.log (p : ℝ) * weilHeightStar A) by ring,
        show Real.log 6 * ((3 / (2 * Real.log 2)) * S) *
          (16 * Real.log (p : ℝ) * weilHeightStar A) =
          (24 * Real.log 6 / Real.log 2) * S * Real.log (p : ℝ) * weilHeightStar A by ring]
    have hstar_pos : 0 < weilHeightStar A := weilHeightStar_pos A
    set X : ℝ := (q : ℝ) / weilHeightStar A
    have hX_pos : 0 < X := div_pos hq_pos hstar_pos
    set M : ℝ := max 1 X
    have hM_ge1 : 1 ≤ M := le_max_left 1 X
    have hq_le_MH3 : (q : ℝ) ≤ M * H 3 := by
      rw [hH3]
      calc (q : ℝ)
          = X * weilHeightStar A := (div_mul_cancel₀ (q : ℝ) hstar_pos.ne').symm
        _ ≤ M * weilHeightStar A :=
              mul_le_mul_of_nonneg_right (le_max_right 1 X) hstar_pos.le
    set S_num : ℝ := ∑ i : Fin 4, (2 * H i) * ((b_exp i).natAbs : ℝ)
    have hS_num_eq :
        S_num = 2 * H 0 * (r₁ : ℝ) + 2 * H 1 * (ℓ : ℝ) + 2 * H 2 * (q : ℝ) + 2 * H 3 := by
      dsimp [S_num]
      rw [Fin.sum_univ_four, hb0, hb1', hb2, hb3,
        Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
      change (2 * H 0) * (r₁ : ℝ) + (2 * H 1) * (ℓ : ℝ) +
          (2 * H 2) * (q : ℝ) + (2 * H 3) * ((1 : ℕ) : ℝ) = _
      push_cast
      ring
    have hS_num_pos : 0 < S_num := by
      rw [hS_num_eq]
      have h0p : 0 ≤ 2 * H 0 * (r₁ : ℝ) := by have := hH1 0; positivity
      have h1p : 0 ≤ 2 * H 1 * (ℓ : ℝ) := by have := hH1 1; positivity
      have h2p : 0 ≤ 2 * H 2 * (q : ℝ) := by have := hH1 2; positivity
      have h3p : 0 < 2 * H 3 := by linarith [hH1 3]
      linarith
    have hS_num_le : S_num ≤ M * V := by
      rw [hS_num_eq, hV_eq]
      have h0_ge1 := hH1 0
      have h1_ge1 := hH1 1
      have h2_ge1 := hH1 2
      have h3_ge1 := hH1 3
      have hr1_le_q : (r₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr₁_lt.le
      have hℓ_le_q : (ℓ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hℓ.le
      have h12 : (1 : ℝ) ≤ H 1 * H 2 := by
        simpa only [one_mul] using mul_le_mul h1_ge1 h2_ge1 zero_le_one (by linarith)
      have h02 : (1 : ℝ) ≤ H 0 * H 2 := by
        simpa only [one_mul] using mul_le_mul h0_ge1 h2_ge1 zero_le_one (by linarith)
      have h01 : (1 : ℝ) ≤ H 0 * H 1 := by
        simpa only [one_mul] using mul_le_mul h0_ge1 h1_ge1 zero_le_one (by linarith)
      have h012 : (1 : ℝ) ≤ H 0 * H 1 * H 2 := by
        simpa only [one_mul] using mul_le_mul h01 h2_ge1 zero_le_one (by linarith)
      have ht0 : 2 * H 0 * (r₁ : ℝ) ≤ 4 * M * H 0 * H 1 * H 2 * H 3 := by
        have ha : 2 * H 0 * (r₁ : ℝ) ≤ 2 * H 0 * (M * H 3) :=
          mul_le_mul_of_nonneg_left (le_trans hr1_le_q hq_le_MH3) (by linarith)
        have hb : (2 * M * H 0 * H 3) * 1 ≤ (2 * M * H 0 * H 3) * (H 1 * H 2) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
        have hc : 0 ≤ M * H 0 * H 1 * H 2 * H 3 := by positivity
        linarith
      have ht1 : 2 * H 1 * (ℓ : ℝ) ≤ 4 * M * H 0 * H 1 * H 2 * H 3 := by
        have ha : 2 * H 1 * (ℓ : ℝ) ≤ 2 * H 1 * (M * H 3) :=
          mul_le_mul_of_nonneg_left (le_trans hℓ_le_q hq_le_MH3) (by linarith)
        have hb : (2 * M * H 1 * H 3) * 1 ≤ (2 * M * H 1 * H 3) * (H 0 * H 2) :=
          mul_le_mul_of_nonneg_left h02 (by positivity)
        have hc : 0 ≤ M * H 0 * H 1 * H 2 * H 3 := by positivity
        linarith
      have ht2 : 2 * H 2 * (q : ℝ) ≤ 4 * M * H 0 * H 1 * H 2 * H 3 := by
        have ha : 2 * H 2 * (q : ℝ) ≤ 2 * H 2 * (M * H 3) :=
          mul_le_mul_of_nonneg_left hq_le_MH3 (by linarith)
        have hb : (2 * M * H 2 * H 3) * 1 ≤ (2 * M * H 2 * H 3) * (H 0 * H 1) :=
          mul_le_mul_of_nonneg_left h01 (by positivity)
        have hc : 0 ≤ M * H 0 * H 1 * H 2 * H 3 := by positivity
        linarith
      have ht3 : 2 * H 3 ≤ 4 * M * H 0 * H 1 * H 2 * H 3 := by
        have ha : 2 * H 3 ≤ 2 * H 3 * M := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hM_ge1 (by linarith)
        have hb : (2 * M * H 3) * 1 ≤ (2 * M * H 3) * (H 0 * H 1 * H 2) :=
          mul_le_mul_of_nonneg_left h012 (by positivity)
        have hc : 0 ≤ M * H 0 * H 1 * H 2 * H 3 := by positivity
        linarith
      linarith
    have hratio_le : S_num / V ≤ max 1 X := by
      have h1 := div_le_div_of_nonneg_right hS_num_le hV_pos.le
      rwa [mul_div_assoc, div_self hV_pos.ne', mul_one] at h1
    have h1_add_lp : 1 + logPlus (S_num / V) ≤ 2 * Real.log (max 3 X) := by
      have hmono := logPlus_mono (div_pos hS_num_pos hV_pos) hratio_le
      have hstep : 1 + logPlus (S_num / V) ≤ 1 + logPlus (max 1 X) := by linarith
      exact le_trans hstep (one_add_logPlus_le_two_log_max_three X hX_pos)
    have hlog_max_nonneg : 0 ≤ Real.log (max 3 X) :=
      Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 3) (le_max_left 3 X))
    have hchain :
        (1 / 8) * ((q : ℝ) * S) ≤
          (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 *
            ((24 * Real.log 6 / Real.log 2) * S * Real.log (p : ℝ) * weilHeightStar A) *
            (2 * Real.log (max 3 X)) := by
      have h1 := le_trans hlogPlus_low hcomp
      have h2 :
          (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 * V * (1 + logPlus (S_num / V)) ≤
            (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 * V * (2 * Real.log (max 3 X)) :=
        mul_le_mul_of_nonneg_left h1_add_lp (by positivity)
      have h3 :
          (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 * V * (2 * Real.log (max 3 X)) ≤
            (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 *
              ((24 * Real.log 6 / Real.log 2) * S * Real.log (p : ℝ) * weilHeightStar A) *
              (2 * Real.log (max 3 X)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV_le (by positivity)) (by positivity)
      exact le_trans h1 (le_trans h2 h3)
    have hX_mul :
        X * (weilHeightStar A * S) ≤
          (archRawConst C₀ * Real.log (p : ℝ) * Real.log (max 3 X)) *
            (weilHeightStar A * S) := by
      have hq_eq : (q : ℝ) = X * weilHeightStar A :=
        (div_mul_cancel₀ (q : ℝ) hstar_pos.ne').symm
      have h8 :
          X * (weilHeightStar A * S) ≤
            (384 * Real.log 6 / Real.log 2 * (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4) *
              (Real.log (p : ℝ) * Real.log (max 3 X) * (weilHeightStar A * S)) := by
        have hmul8 := mul_le_mul_of_nonneg_left hchain (by norm_num : (0 : ℝ) ≤ 8)
        rw [hq_eq] at hmul8
        calc X * (weilHeightStar A * S)
            = 8 * ((1 / 8) * ((X * weilHeightStar A) * S)) := by ring
          _ ≤ 8 * ((C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 *
                ((24 * Real.log 6 / Real.log 2) * S * Real.log (p : ℝ) * weilHeightStar A) *
                (2 * Real.log (max 3 X))) := hmul8
          _ = (384 * Real.log 6 / Real.log 2 * (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4) *
                (Real.log (p : ℝ) * Real.log (max 3 X) * (weilHeightStar A * S)) := by
              ring
      have hraw :
          384 * Real.log 6 / Real.log 2 * (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4 ≤
            archRawConst C₀ := le_max_right _ _
      have hfac_nonneg :
          0 ≤ Real.log (p : ℝ) * Real.log (max 3 X) * (weilHeightStar A * S) := by
        positivity
      calc X * (weilHeightStar A * S)
          ≤ (384 * Real.log 6 / Real.log 2 * (C₀ * (4 : ℝ) ^ ((5 : ℝ) / 2)) ^ 4) *
              (Real.log (p : ℝ) * Real.log (max 3 X) * (weilHeightStar A * S)) := h8
        _ ≤ archRawConst C₀ *
              (Real.log (p : ℝ) * Real.log (max 3 X) * (weilHeightStar A * S)) :=
            mul_le_mul_of_nonneg_right hraw hfac_nonneg
        _ = (archRawConst C₀ * Real.log (p : ℝ) * Real.log (max 3 X)) *
              (weilHeightStar A * S) := by ring
    have hX_bound : X ≤ archRawConst C₀ * Real.log (p : ℝ) * Real.log (max 3 X) :=
      le_of_mul_le_mul_right hX_mul (mul_pos hstar_pos hS_pos)
    have hinv := inversion_bound (C := archRawConst C₀) (le_max_left 1 _) hlogp_ge5 hX_bound
    have hmul_back := mul_le_mul_of_nonneg_right hinv hstar_pos.le
    have hq_eq : X * weilHeightStar A = (q : ℝ) := div_mul_cancel₀ (q : ℝ) hstar_pos.ne'
    rw [hq_eq] at hmul_back
    have hle_eff : invConst (archRawConst C₀) ≤ archEffConst C₀ := le_max_right _ _
    calc (q : ℝ)
        ≤ invConst (archRawConst C₀) * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) *
            weilHeightStar A := hmul_back
      _ = invConst (archRawConst C₀) *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) := by
            ring
      _ ≤ archEffConst C₀ *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_right hle_eff hrhs_nonneg
      _ = archEffConst C₀ * weilHeightStar A *
            Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
            ring

/-- **Corollary 1.4 (`cor:diophantine`):** Bugeaud's §5.3 exponential Diophantine equation. -/
theorem cor_diophantine_proof :
    ∃ C_eff : ℝ, 0 < C_eff ∧
    ∀ (p : ℕ), p.Prime → 5 ≤ p →
      ∀ (A : ℚ), 0 < A →
      ∀ (m n ℓ y q : ℕ), 2 ≤ y → 2 ≤ q →
        ((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) = A * (p : ℚ) ^ ℓ * (y : ℚ) ^ q →
        (q : ℝ) ≤ C_eff * weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := thm_bugeaud_proof 1 le_rfl
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    thm_complex_proof 1 le_rfl 1 1 zero_lt_one zero_lt_one
  have hC₁_rat : ∀ (α : Fin 3 → ℚˣ) (b : Fin 3 → ℤ),
      (b 2).natAbs = 1 →
      (∏ i : Fin 3, (α i : ℚ) ^ (b i)) ≠ 1 →
      padicValNormalized placeTwoRat ((∏ i : Fin 3, (α i : ℚ) ^ (b i)) - 1) <
        C₁ ^ 3 * ((3 : ℕ) : ℝ) ^ (3 * 3) * ((2 : ℕ) : ℝ) ^ 1 *
          (∏ i : Fin 3, weilHeightStar (α i : ℚ)) *
          Real.log (max 3 (((max 3 (Finset.univ.sup fun i : Fin 3 => (b i).natAbs) : ℕ) : ℝ) /
            weilHeightStar (α 2 : ℚ))) :=
    fun α b hb1 hne =>
      (hC₁ 3 (by omega) 2 Nat.prime_two ℚ (Module.finrank_self ℚ)
        placeTwoRat two_mem_placeTwoRat α b hb1 hne).1
  have hC₀_rat : ComplexRat4Bound C₀ :=
    hC₀ ℚ (Module.finrank_self ℚ) (Rat.castHom ℂ) 4 (by omega)
  refine ⟨max (bugeaudEffConst C₁) (archEffConst C₀),
    lt_of_lt_of_le (bugeaudEffConst_pos C₁) (le_max_left _ _), ?_⟩
  intro p _hp hp5 A hA m n ℓ y q hy hq heq
  set k₀ : ℕ := ℓ / q
  set ℓ' : ℕ := ℓ % q
  set y' : ℕ := p ^ k₀ * y
  have hℓ' : ℓ' < q := Nat.mod_lt ℓ (by omega)
  have hy' : 2 ≤ y' := by
    dsimp [y']
    have hp_pow : 1 ≤ p ^ k₀ := Nat.one_le_pow k₀ p (by omega)
    calc 2 = 1 * 2 := by norm_num
      _ ≤ p ^ k₀ * y := Nat.mul_le_mul hp_pow hy
  have hdiv : k₀ * q + ℓ' = ℓ := by
    dsimp [k₀, ℓ']
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ℓ q
  have heq' : ((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ) = A * (p : ℚ) ^ ℓ' * (y' : ℚ) ^ q := by
    dsimp [y']
    push_cast
    rw [mul_pow, ← pow_mul]
    calc ((2 : ℚ) ^ m + (6 : ℚ) ^ n + 1 : ℚ)
        = A * (p : ℚ) ^ ℓ * (y : ℚ) ^ q := heq
      _ = A * (p : ℚ) ^ (k₀ * q + ℓ') * (y : ℚ) ^ q := by rw [hdiv]
      _ = A * ((p : ℚ) ^ (k₀ * q) * (p : ℚ) ^ ℓ') * (y : ℚ) ^ q := by rw [pow_add]
      _ = A * (p : ℚ) ^ ℓ' * ((p : ℚ) ^ (k₀ * q) * (y : ℚ) ^ q) := by ring
  have hrhs_nonneg :
      0 ≤ weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
    have hlog5 : (1 : ℝ) < Real.log 5 := lt_trans (by norm_num) Real.log_five_gt_d9
    have hlogp : Real.log 5 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp5)
    have hloglogp : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
    have hstar_pos : 0 < weilHeightStar A := weilHeightStar_pos A
    positivity
  by_cases h2 : 6 ^ (2 * n) < 2 ^ m
  · have harch := case_archimedean hC₀_pos hC₀_rat hp5 hA
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 6) (by omega : 1 ≤ 6) hy' hq hℓ' h2 heq'
    calc (q : ℝ)
        ≤ archEffConst C₀ *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) := by
            linarith
      _ ≤ max (bugeaudEffConst C₁) (archEffConst C₀) *
            (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nonneg
      _ = max (bugeaudEffConst C₁) (archEffConst C₀) * weilHeightStar A *
            Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
            ring
  · by_cases h3 : 2 ^ (2 * m) < 6 ^ n
    · have heq_swap : ((6 : ℚ) ^ n + (2 : ℚ) ^ m + 1 : ℚ) =
          A * (p : ℚ) ^ ℓ' * (y' : ℚ) ^ q := by
        linarith
      have harch := case_archimedean hC₀_pos hC₀_rat hp5 hA
        (by omega : 2 ≤ 6) (by omega : 6 ≤ 6) (by omega : 1 ≤ 2) hy' hq hℓ' h3 heq_swap
      calc (q : ℝ)
          ≤ archEffConst C₀ *
              (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) := by
              linarith
        _ ≤ max (bugeaudEffConst C₁) (archEffConst C₀) *
              (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nonneg
        _ = max (bugeaudEffConst C₁) (archEffConst C₀) * weilHeightStar A *
              Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
              ring
    · have h1a : 2 ^ m ≤ 6 ^ (2 * n) := Nat.le_of_not_lt h2
      have h3' : 6 ^ n ≤ 2 ^ (2 * m) := Nat.le_of_not_lt h3
      have h1b : 6 ^ (2 * n) ≤ 2 ^ (4 * m) := by
        have h4m : 2 * m * 2 = 4 * m := by omega
        calc 6 ^ (2 * n)
            = (6 ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ≤ (2 ^ (2 * m)) ^ 2 := Nat.pow_le_pow_left h3' 2
          _ = 2 ^ (4 * m) := by rw [← pow_mul, h4m]
      have hbug := case_bugeaud hC₁_pos hC₁_rat hp5 hA hy' hq hℓ' h1a h1b heq'
      calc (q : ℝ)
          ≤ bugeaudEffConst C₁ *
              (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) := by
              linarith
        _ ≤ max (bugeaudEffConst C₁) (archEffConst C₀) *
              (weilHeightStar A * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nonneg
        _ = max (bugeaudEffConst C₁) (archEffConst C₀) * weilHeightStar A *
              Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) := by
              ring

end BugeaudPadicLogs
