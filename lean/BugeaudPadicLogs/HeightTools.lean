-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.Defs
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.RingTheory.RamificationInertia.Inertia

/-!
# Height, Product Formula, Liouville, and Valuation Tools

Helper lemmas for `weilHeight`, `weilHeightStar`, `padicOrd`, `ramificationIdxOver`,
`padicValNormalized`, `IsLocalCongOne`, and `logPlus`.
-/

@[expose] public section

open scoped NumberField BigOperators Classical
open IsDedekindDomain

namespace BugeaudPadicLogs

section LogPlus

lemma logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x :=
  le_max_left 0 _

lemma log_le_logPlus (x : ℝ) : Real.log x ≤ logPlus x :=
  le_max_right 0 _

lemma logPlus_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logPlus x ≤ logPlus y :=
  max_le_max_left 0 (Real.log_le_log hx hxy)

lemma logPlus_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logPlus (x * y) ≤ logPlus x + logPlus y := by
  unfold logPlus
  rw [Real.log_mul hx.ne' hy.ne']
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma logPlus_eq_zero_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : logPlus x = 0 := by
  unfold logPlus
  exact max_eq_left (Real.log_nonpos hx0.le hx1)

lemma one_add_logPlus_le_two_log_max_three (x : ℝ) (hx : 0 < x) :
    1 + logPlus (max 1 x) ≤ 2 * Real.log (max 3 x) := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    linarith [Real.add_one_le_exp (-1 / 6)]
  have h2 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  have h3 : Real.exp (-1 / 6 : ℝ) ^ 6 * Real.exp 1 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have h0 : (6 : ℕ) * (-1 / 6 : ℝ) + 1 = 0 := by norm_num
    rw [h0, Real.exp_zero]
  have h4 : (5 / 6 : ℝ) ^ 6 * Real.exp 1 ≤ 1 := by
    calc (5 / 6 : ℝ) ^ 6 * Real.exp 1
        ≤ Real.exp (-1 / 6 : ℝ) ^ 6 * Real.exp 1 :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
      _ = 1 := h3
  have hexp : Real.exp 1 ≤ 3 := by
    have h5 : (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
    have h6 : (1 / 3 : ℝ) * Real.exp 1 ≤ (5 / 6 : ℝ) ^ 6 * Real.exp 1 :=
      mul_le_mul_of_nonneg_right h5 (Real.exp_pos 1).le
    linarith
  have hlog3 : 1 ≤ Real.log (max 3 x) := by
    calc (1 : ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
      _ ≤ Real.log (max 3 x) := Real.log_le_log (by norm_num) (le_max_left 3 x)
  have hmax_pos : 0 < max 1 x := lt_max_of_lt_right hx
  have hlp : logPlus (max 1 x) ≤ Real.log (max 3 x) := by
    unfold logPlus
    refine max_le (le_trans (by norm_num) hlog3) ?_
    exact Real.log_le_log hmax_pos (max_le_max_right x (by norm_num))
  linarith

end LogPlus

section WeilHeight

variable {E : Type*} [Field E] [NumberField E]

lemma weilHeight_nonneg (α : E) : 0 ≤ weilHeight α := by
  unfold weilHeight
  exact div_nonneg (Real.log_nonneg (Height.one_le_mulHeight₁ α)) (Nat.cast_nonneg _)

lemma one_le_weilHeightStar (α : E) : 1 ≤ weilHeightStar α :=
  le_max_left 1 _

lemma weilHeight_le_weilHeightStar (α : E) : weilHeight α ≤ weilHeightStar α :=
  le_max_right 1 _

lemma weilHeightStar_pos (α : E) : 0 < weilHeightStar α :=
  lt_of_lt_of_le zero_lt_one (one_le_weilHeightStar α)

lemma weilHeight_one : weilHeight (1 : E) = 0 := by
  simp [weilHeight, Height.logHeight₁_one]

lemma weilHeight_inv (α : E) : weilHeight α⁻¹ = weilHeight α := by
  simp only [weilHeight, Height.logHeight₁_inv]

lemma weilHeight_mul_le (α β : E) : weilHeight (α * β) ≤ weilHeight α + weilHeight β := by
  unfold weilHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le α β) (Nat.cast_nonneg _)

lemma weilHeight_pow (α : E) (n : ℕ) : weilHeight (α ^ n) = (n : ℝ) * weilHeight α := by
  simp only [weilHeight, Height.logHeight₁_pow, mul_div_assoc]

lemma weilHeight_zpow (α : E) (n : ℤ) : weilHeight (α ^ n) = (n.natAbs : ℝ) * weilHeight α := by
  simp only [weilHeight, Height.logHeight₁_zpow, mul_div_assoc]

lemma weilHeight_prod_zpow_le {ι : Type*} [Fintype ι] (α : ι → E) (b : ι → ℤ) :
    weilHeight (∏ i, α i ^ b i) ≤ ∑ i, (b i).natAbs * weilHeight (α i) := by
  suffices ∀ s : Finset ι,
      weilHeight (∏ i ∈ s, α i ^ b i) ≤ ∑ i ∈ s, ((b i).natAbs : ℝ) * weilHeight (α i) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [weilHeight_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ← weilHeight_zpow]
    have hmul := weilHeight_mul_le (α i ^ b i) (∏ j ∈ s, α j ^ b j)
    linarith

private lemma hasFiniteSupport_posLog_finitePlace (x : E) :
    (fun v : NumberField.FinitePlace E ↦ Real.posLog (v x)).HasFiniteSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport, Function.support]
  · refine (NumberField.FinitePlace.hasFiniteMulSupport hx).subset fun v hv ↦ ?_
    simp only [Function.mem_support, ne_eq] at hv
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1
    exact hv (by rw [h1, Real.posLog_one])

lemma weilHeight_sub_one_le (α : E) : weilHeight (α - 1) ≤ weilHeight α + Real.log 2 := by
  have hfin : (∑ᶠ v : NumberField.FinitePlace E, Real.posLog (v (α - 1))) ≤
      ∑ᶠ v : NumberField.FinitePlace E, Real.posLog (v α) := by
    refine finsum_le_finsum (hasFiniteSupport_posLog_finitePlace (α - 1))
      (hasFiniteSupport_posLog_finitePlace α) fun v ↦ ?_
    have hv1 : v (α - 1) ≤ max (v α) 1 := by
      have h := NumberField.FinitePlace.add_le v α (-1)
      rwa [← sub_eq_add_neg, map_neg_eq_map, map_one] at h
    have hv2 : Real.posLog (v (α - 1)) ≤ Real.posLog (max (v α) 1) :=
      Real.posLog_le_posLog (by linarith [apply_nonneg v (α - 1)]) hv1
    rcases le_total (v α) 1 with hle | hge
    · rw [max_eq_right hle, Real.posLog_one] at hv2
      exact hv2.trans Real.posLog_nonneg
    · rwa [max_eq_left hge] at hv2
  have hinf_each : ∀ v : NumberField.InfinitePlace E,
      (v.mult : ℝ) * Real.posLog (v (α - 1)) ≤
        (v.mult : ℝ) * Real.posLog (v α) + (v.mult : ℝ) * Real.log 2 := by
    intro v
    have h1 : Real.posLog (v (α - 1)) ≤ Real.posLog (v α) + Real.log 2 := by
      rw [← v.norm_embedding_eq (α - 1), ← v.norm_embedding_eq α, map_sub, map_one,
        sub_eq_add_neg]
      simpa using Real.posLog_norm_add_le (v.embedding α) (-1 : ℂ)
    calc (v.mult : ℝ) * Real.posLog (v (α - 1))
        ≤ (v.mult : ℝ) * (Real.posLog (v α) + Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (v.mult : ℝ) * Real.posLog (v α) + (v.mult : ℝ) * Real.log 2 := mul_add _ _ _
  have hinf : (∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.posLog (v (α - 1))) ≤
      (∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.posLog (v α)) +
        (Module.finrank ℚ E : ℝ) * Real.log 2 := by
    calc (∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.posLog (v (α - 1)))
        ≤ ∑ v : NumberField.InfinitePlace E,
            ((v.mult : ℝ) * Real.posLog (v α) + (v.mult : ℝ) * Real.log 2) :=
          Finset.sum_le_sum fun v _ ↦ hinf_each v
      _ = (∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.posLog (v α)) +
            (∑ v : NumberField.InfinitePlace E, (v.mult : ℝ)) * Real.log 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.posLog (v α)) +
            (Module.finrank ℚ E : ℝ) * Real.log 2 := by
          rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
  have hlogH : Height.logHeight₁ (α - 1) ≤
      Height.logHeight₁ α + (Module.finrank ℚ E : ℝ) * Real.log 2 := by
    rw [NumberField.logHeight₁_eq (α - 1), NumberField.logHeight₁_eq α]
    linarith
  have hd : (0 : ℝ) < Module.finrank ℚ E := Nat.cast_pos.mpr Module.finrank_pos
  unfold weilHeight
  calc Height.logHeight₁ (α - 1) / (Module.finrank ℚ E : ℝ)
      ≤ (Height.logHeight₁ α + (Module.finrank ℚ E : ℝ) * Real.log 2) /
          (Module.finrank ℚ E : ℝ) :=
        div_le_div_of_nonneg_right hlogH hd.le
    _ = Height.logHeight₁ α / (Module.finrank ℚ E : ℝ) + Real.log 2 := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne']

lemma weilHeight_of_isRootOfUnity {z : E} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    weilHeight z = 0 := by
  have h : (n : ℝ) * weilHeight z = 0 := by
    rw [← weilHeight_pow, hz, weilHeight_one]
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

lemma weilHeight_rat_eq (q : ℚ) (hq : q ≠ 0) :
    weilHeight q = Real.log (max (q.num.natAbs : ℝ) (q.den : ℝ)) := by
  if h0 : q = 0 then exact absurd h0 hq else
  simp only [weilHeight, Rat.logHeight₁_eq_log_max, Module.finrank_self, Nat.cast_one, div_one,
    Nat.cast_max]

lemma exp_neg_weilHeight_le_rat {A : ℚ} (hA : 0 < A) :
    Real.exp (-weilHeight A) ≤ (A : ℝ) ∧ (A : ℝ) ≤ Real.exp (weilHeight A) := by
  have hnum_pos : 0 < A.num := Rat.num_pos.mpr hA
  have hden_pos : 0 < A.den := A.den_pos
  set M : ℝ := max (A.num.natAbs : ℝ) (A.den : ℝ)
  have hn1 : (1 : ℝ) ≤ (A.num.natAbs : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnum_pos.ne')
  have hd1 : (1 : ℝ) ≤ (A.den : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hden_pos
  have hnM : (A.num.natAbs : ℝ) ≤ M := le_max_left _ _
  have hdM : (A.den : ℝ) ≤ M := le_max_right _ _
  have hd0 : (0 : ℝ) < (A.den : ℝ) := lt_of_lt_of_le zero_lt_one hd1
  have hM_pos : 0 < M := hd0.trans_le hdM
  have hw : weilHeight A = Real.log M := weilHeight_rat_eq A hA.ne'
  have hA_eq : (A : ℝ) = (A.num.natAbs : ℝ) / (A.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have hnat : (A.num.natAbs : ℤ) = A.num := Int.natAbs_of_nonneg hnum_pos.le
    calc (A.num : ℝ) = ((A.num.natAbs : ℤ) : ℝ) := by rw [hnat]
      _ = (A.num.natAbs : ℝ) := Int.cast_natCast A.num.natAbs
  rw [hw, Real.exp_neg, Real.exp_log hM_pos, hA_eq]
  constructor
  · rw [inv_eq_one_div, div_le_div_iff₀ hM_pos hd0, one_mul]
    calc (A.den : ℝ) ≤ 1 * M := by linarith
      _ ≤ (A.num.natAbs : ℝ) * M := mul_le_mul_of_nonneg_right hn1 hM_pos.le
  · rw [div_le_iff₀ hd0]
    calc (A.num.natAbs : ℝ) ≤ M * 1 := by linarith
      _ ≤ M * (A.den : ℝ) := mul_le_mul_of_nonneg_left hd1 hM_pos.le

lemma weilHeight_nat_div_pow_le {y b k : ℕ} (hy : 1 ≤ y) (hb : 1 ≤ b) :
    weilHeight ((y : ℚ) / (b : ℚ) ^ k) ≤ max (Real.log (y : ℝ)) ((k : ℝ) * Real.log (b : ℝ)) := by
  set N : ℕ := b ^ k
  have hN : 1 ≤ N := Nat.one_le_pow k b hb
  set q : ℚ := (y : ℚ) / (b : ℚ) ^ k
  have hy_pos : (0 : ℚ) < y := Nat.cast_pos.mpr hy
  have hb_pos : (0 : ℚ) < b := Nat.cast_pos.mpr hb
  have hq_pos : 0 < q := div_pos hy_pos (pow_pos hb_pos k)
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (y : ℚ) / (N : ℚ) := by
    rw [q.num_div_den]
    simp [q, N]
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hcross_rat : (q.num : ℚ) * (N : ℚ) = (y : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hqd_ne hN_ne).mp hq_eq
  have hcross : q.num * (N : ℤ) = (y : ℤ) * (q.den : ℤ) := by
    exact_mod_cast hcross_rat
  have hdvd_num : q.num.natAbs ∣ y := by
    have h1 : q.num ∣ (y : ℤ) :=
      q.isCoprime_num_den.dvd_of_dvd_mul_right ⟨(N : ℤ), hcross.symm⟩
    simpa using Int.natAbs_dvd_natAbs.mpr h1
  have hdvd_den : q.den ∣ N := by
    have h2 : (q.den : ℤ) ∣ (N : ℤ) :=
      q.isCoprime_num_den.symm.dvd_of_dvd_mul_left ⟨(y : ℤ), by linarith⟩
    exact Int.natCast_dvd_natCast.mp h2
  have hnum_le : (q.num.natAbs : ℝ) ≤ (y : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hy hdvd_num
  have hden_le : (q.den : ℝ) ≤ ((b : ℝ) ^ k) := by
    have h := Nat.le_of_dvd hN hdvd_den
    simpa [N] using (Nat.cast_le (α := ℝ)).mpr h
  have hmax_pos : (0 : ℝ) < max (q.num.natAbs : ℝ) (q.den : ℝ) :=
    lt_max_of_lt_right (Nat.cast_pos.mpr q.den_pos)
  rw [weilHeight_rat_eq q hq_pos.ne']
  calc Real.log (max (q.num.natAbs : ℝ) (q.den : ℝ))
      ≤ Real.log (max (y : ℝ) ((b : ℝ) ^ k)) :=
        Real.log_le_log hmax_pos (max_le_max hnum_le hden_le)
    _ ≤ max (Real.log (y : ℝ)) ((k : ℝ) * Real.log (b : ℝ)) := by
        rcases le_total (y : ℝ) ((b : ℝ) ^ k) with hle | hge
        · rw [max_eq_right hle, Real.log_pow]
          exact le_max_right _ _
        · rw [max_eq_left hge]
          exact le_max_left _ _

end WeilHeight

section ValuationAndProductFormula

variable {E : Type*} [Field E] [NumberField E]

lemma absNorm_pos (v : HeightOneSpectrum (𝓞 E)) : 0 < Ideal.absNorm v.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)

lemma two_le_absNorm (v : HeightOneSpectrum (𝓞 E)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : 0 < Ideal.absNorm v.asIdeal := absNorm_pos v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  omega

lemma log_two_le_log_absNorm (v : HeightOneSpectrum (𝓞 E)) :
    Real.log 2 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast two_le_absNorm v)

private lemma under_eq_span_of_mem_aux (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hvp : (p : 𝓞 E) ∈ v.asIdeal) :
    Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hp_prime : Ideal.IsPrime (Ideal.span {(p : ℤ)}) :=
    (Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp hp)
  have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
    hp_prime.isMaximal (mt Ideal.span_singleton_eq_bot.mp hp0)
  refine (hp_max.eq_of_le (Ideal.IsPrime.under ℤ v.asIdeal).ne_top ?_).symm
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under, map_natCast]
  exact hvp

lemma ramificationIdxOver_pos (v : HeightOneSpectrum (𝓞 E)) :
    1 ≤ ramificationIdxOver v := by
  obtain ⟨p, _, _, hvp, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  set p₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hunder : Ideal.under ℤ v.asIdeal = p₀ := under_eq_span_of_mem_aux v hp hvp
  haveI : v.asIdeal.LiesOver p₀ := ⟨hunder.symm⟩
  have hmap : p₀.map (algebraMap ℤ (𝓞 E)) = Ideal.span {(p : 𝓞 E)} := by
    simp [p₀, Ideal.map_span]
  have hpS : p₀.map (algebraMap ℤ (𝓞 E)) ≠ ⊥ := by
    rw [hmap]
    exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hle : p₀.map (algebraMap ℤ (𝓞 E)) ≤ v.asIdeal := by
    rw [hmap, Ideal.span_singleton_le_iff_mem]
    exact hvp
  unfold ramificationIdxOver
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' p₀ v.asIdeal hpS]
  exact Nat.one_le_iff_ne_zero.mpr
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hpS v.isPrime hle)

lemma ramificationIdxOver_le_finrank (v : HeightOneSpectrum (𝓞 E)) :
    ramificationIdxOver v ≤ Module.finrank ℚ E := by
  obtain ⟨p, n, hn, hvp, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  set p₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hunder : Ideal.under ℤ v.asIdeal = p₀ := under_eq_span_of_mem_aux v hp hvp
  haveI : v.asIdeal.LiesOver p₀ := ⟨hunder.symm⟩
  have hmap : p₀.map (algebraMap ℤ (𝓞 E)) = Ideal.span {(p : 𝓞 E)} := by
    simp [p₀, Ideal.map_span]
  have hpS : p₀.map (algebraMap ℤ (𝓞 E)) ≠ ⊥ := by
    rw [hmap]
    exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hle : Ideal.span {(p : 𝓞 E)} ≤ v.asIdeal ^ ramificationIdxOver v := by
    unfold ramificationIdxOver
    rw [← hmap, ← Ideal.ramificationIdx'_eq_ramificationIdx' p₀ v.asIdeal hpS]
    exact Ideal.le_pow_ramificationIdx'
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_pow, hnorm, ← pow_mul, Ideal.absNorm_span_natCast,
    NumberField.RingOfIntegers.rank] at hdvd
  have hpow_le : p ^ (n * ramificationIdxOver v) ≤ p ^ Module.finrank ℚ E :=
    Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  have hmul_le : n * ramificationIdxOver v ≤ Module.finrank ℚ E :=
    (pow_le_pow_iff_right₀ hp.one_lt).mp hpow_le
  calc ramificationIdxOver v
      = 1 * ramificationIdxOver v := (one_mul _).symm
    _ ≤ n * ramificationIdxOver v := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)
    _ ≤ Module.finrank ℚ E := hmul_le

lemma absNorm_le_prime_pow_finrank (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hvp : (p : 𝓞 E) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℚ E := by
  have hle : Ideal.span {(p : 𝓞 E)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hvp
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hdvd
  exact Nat.le_of_dvd (pow_pos hp.pos _) hdvd

lemma exists_prime_under (v : HeightOneSpectrum (𝓞 E)) :
    ∃ p : ℕ, p.Prime ∧ Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} := by
  obtain ⟨p, _, _, hvp, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  exact ⟨p, hp, under_eq_span_of_mem_aux v hp hvp⟩

lemma under_eq_span_of_mem (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hvp : (p : 𝓞 E) ∈ v.asIdeal) :
    Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} :=
  under_eq_span_of_mem_aux v hp hvp

lemma isLocalCongOne_iff (v : HeightOneSpectrum (𝓞 E)) (a : ℕ) (x : E) :
    IsLocalCongOne v a x ↔ x = 1 ∨ (a : ℤ) ≤ padicOrd v (x - 1) := by
  unfold IsLocalCongOne padicOrd
  rcases eq_or_ne x 1 with rfl | hx
  · simp [zero_le]
  · have hv : v.valuation E (x - 1) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hx)
    rw [← WithZero.log_le_iff_le_exp hv]
    constructor
    · intro h
      exact Or.inr (by omega)
    · rintro (rfl | h)
      · exact absurd rfl hx
      · omega

lemma padicOrd_mul (v : HeightOneSpectrum (𝓞 E)) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicOrd v (x * y) = padicOrd v x + padicOrd v y := by
  unfold padicOrd
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvy : v.valuation E y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_mul, WithZero.log_mul hvx hvy, neg_add]

lemma padicOrd_zpow (v : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) (n : ℤ) :
    padicOrd v (x ^ n) = n * padicOrd v x := by
  if h0 : x = 0 then exact absurd h0 hx else
  unfold padicOrd
  rw [map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, Int.cast_id, mul_neg]

lemma padicOrd_pow_prime_step (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hvp : (p : 𝓞 E) ∈ v.asIdeal) {u : E} (hu : 1 ≤ padicOrd v (u - 1)) (hu1 : u ≠ 1)
    (hup : u ^ p ≠ 1) :
    padicOrd v (u - 1) + 1 ≤ padicOrd v (u ^ p - 1) := by
  set t : E := u - 1
  set a : ℤ := padicOrd v t
  have ht0 : t ≠ 0 := sub_ne_zero.mpr hu1
  have hvt0 : v.valuation E t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
  have hup0 : u ^ p - 1 ≠ 0 := sub_ne_zero.mpr hup
  have hvup0 : v.valuation E (u ^ p - 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hup0
  have hvt_eq : v.valuation E t = WithZero.exp (-a) := by
    simp [a, padicOrd, WithZero.exp_log hvt0]
  have hvp_val : v.intValuation (p : 𝓞 E) ≤ WithZero.exp (-1 : ℤ) := by
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, v.intValuation_le_pow_iff_mem]
    simpa using hvp
  have hexpand : u ^ p - 1 = ∑ i ∈ Finset.range p, t ^ (i + 1) * (p.choose (i + 1) : E) := by
    have hu_eq : u = t + 1 := (sub_add_cancel u 1).symm
    rw [hu_eq, add_pow, Finset.sum_range_succ']
    simp
  suffices hval : v.valuation E (u ^ p - 1) ≤ WithZero.exp (-(a + 1)) by
    have hlog : WithZero.log (v.valuation E (u ^ p - 1)) ≤ -(a + 1) :=
      (WithZero.log_le_iff_le_exp hvup0).mpr hval
    unfold padicOrd
    change a + 1 ≤ -WithZero.log (v.valuation E (u ^ p - 1))
    omega
  rw [hexpand]
  refine (v.valuation E).map_sum_le fun i hi ↦ ?_
  have hi_le : i + 1 ≤ p := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  rw [Valuation.map_mul, Valuation.map_pow, hvt_eq, ← WithZero.exp_nsmul, nsmul_eq_mul]
  rcases Nat.lt_or_eq_of_le hi_le with hlt | heq
  · have hdvd_choose : p ∣ p.choose (i + 1) := by
      have hmul : p * (p - 1).choose i = p.choose (i + 1) * (i + 1) := by
        have h := Nat.add_one_mul_choose_eq (p - 1) i
        rwa [Nat.sub_add_cancel (Nat.Prime.one_le hp)] at h
      have hdvd_mul : p ∣ p.choose (i + 1) * (i + 1) := ⟨(p - 1).choose i, hmul.symm⟩
      rcases (Nat.Prime.dvd_mul hp).mp hdvd_mul with h1 | h2
      · exact h1
      · exact absurd (Nat.le_of_dvd (Nat.zero_lt_succ i) h2) (not_le_of_gt hlt)
    obtain ⟨c, hc⟩ := hdvd_choose
    have hchoose_val : v.valuation E (p.choose (i + 1) : E) ≤ WithZero.exp (-1 : ℤ) := by
      rw [hc, ← map_natCast (algebraMap (𝓞 E) E), v.valuation_of_algebraMap, Nat.cast_mul,
        Valuation.map_mul]
      calc v.intValuation (p : 𝓞 E) * v.intValuation (c : 𝓞 E)
          ≤ WithZero.exp (-1 : ℤ) * 1 :=
            mul_le_mul' hvp_val (v.intValuation_le_one _)
        _ = WithZero.exp (-1 : ℤ) := mul_one _
    calc WithZero.exp (((i + 1 : ℕ) : ℤ) * -a) * v.valuation E (p.choose (i + 1) : E)
        ≤ WithZero.exp (((i + 1 : ℕ) : ℤ) * -a) * WithZero.exp (-1 : ℤ) :=
          mul_le_mul' (le_refl _) hchoose_val
      _ = WithZero.exp (((i + 1 : ℕ) : ℤ) * -a + -1) := (WithZero.exp_add _ _).symm
      _ ≤ WithZero.exp (-(a + 1)) := by
          rw [WithZero.exp_le_exp, mul_neg]
          have hi1 : (1 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := by omega
          have hia : 1 * a ≤ ((i + 1 : ℕ) : ℤ) * a :=
            mul_le_mul_of_nonneg_right hi1 (by linarith [hu])
          linarith [hia]
  · rw [heq, Nat.choose_self, Nat.cast_one, Valuation.map_one, mul_one, WithZero.exp_le_exp,
      mul_neg]
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast Nat.Prime.two_le hp
    have hpa : 2 * a ≤ (p : ℤ) * a := mul_le_mul_of_nonneg_right hp2 (by linarith [hu])
    linarith [hu, hpa]

lemma padicOrd_pow_ge (v : HeightOneSpectrum (𝓞 E)) {u : E} {m : ℕ} (hm : 1 ≤ m)
    (hu : 1 ≤ padicOrd v (u - 1)) (hu1 : u ≠ 1) (hum : u ^ m ≠ 1) :
    padicOrd v (u - 1) ≤ padicOrd v (u ^ m - 1) := by
  if hm0 : m = 0 then omega else
  have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hvu_sub : v.valuation E (u - 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu_sub
  have hum_sub : u ^ m - 1 ≠ 0 := sub_ne_zero.mpr hum
  have hvum_sub : v.valuation E (u ^ m - 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hum_sub
  have hvu1 : v.valuation E (u - 1) ≤ 1 := by
    have hlog : WithZero.log (v.valuation E (u - 1)) ≤ 0 := by
      unfold padicOrd at hu
      omega
    simpa using (WithZero.log_le_iff_le_exp hvu_sub).mp hlog
  have hvu : v.valuation E u ≤ 1 := by
    have hu_eq : u = (u - 1) + 1 := (sub_add_cancel u 1).symm
    rw [hu_eq]
    exact (v.valuation E).map_add_le hvu1 (by simp)
  have hsum : v.valuation E (∑ i ∈ Finset.range m, u ^ i) ≤ 1 := by
    refine (v.valuation E).map_sum_le fun i _ ↦ ?_
    rw [Valuation.map_pow]
    exact pow_le_one' hvu i
  have hval_le : v.valuation E (u ^ m - 1) ≤ v.valuation E (u - 1) := by
    rw [← mul_geom_sum u m, Valuation.map_mul]
    calc v.valuation E (u - 1) * v.valuation E (∑ i ∈ Finset.range m, u ^ i)
        ≤ v.valuation E (u - 1) * 1 := mul_le_mul' (le_refl _) hsum
      _ = v.valuation E (u - 1) := mul_one _
  have hlog_le : WithZero.log (v.valuation E (u ^ m - 1)) ≤
      WithZero.log (v.valuation E (u - 1)) :=
    (WithZero.log_le_log hvum_sub hvu_sub).mpr hval_le
  unfold padicOrd
  omega

private lemma log_finitePlace_mk (v : HeightOneSpectrum (𝓞 E)) {Δ : E} (hΔ : Δ ≠ 0) :
    Real.log (NumberField.FinitePlace.mk v Δ) =
      -(padicOrd v Δ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hvΔ : v.valuation E Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hΔ
  rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hvΔ]
  push_cast
  rw [Real.log_zpow]
  simp [padicOrd]

private lemma log_product_formula {Δ : E} (hΔ : Δ ≠ 0) :
    (∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log (w Δ)) +
      (∑ᶠ w : NumberField.FinitePlace E, Real.log (w Δ)) = 0 := by
  have hpf := NumberField.prod_abs_eq_one hΔ
  have hne : (∏ w : NumberField.InfinitePlace E, w Δ ^ w.mult) *
      (∏ᶠ w : NumberField.FinitePlace E, w Δ) ≠ 0 := by
    rw [hpf]
    exact one_ne_zero
  have hlog := congrArg Real.log hpf
  rw [Real.log_one, Real.log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (NumberField.InfinitePlace.pos_iff.mpr hΔ).ne'),
    Real.log_finprod (fun w ↦ NumberField.FinitePlace.pos_iff.mpr hΔ)] at hlog
  simpa only [Real.log_pow] using hlog

/-- Product formula in logarithmic form at a finite place `v`:
`ord_𝔭(Δ) * log(N𝔭) = ∑_{w : InfinitePlace E} w.mult * log(w Δ) + ∑ᶠ_{w ≠ v} log(w Δ)`. -/
lemma product_formula_finite (v : HeightOneSpectrum (𝓞 E)) {Δ : E} (hΔ : Δ ≠ 0) :
    (padicOrd v Δ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log (w Δ)) +
      ∑ᶠ w : NumberField.FinitePlace E,
        if w = NumberField.FinitePlace.mk v then (0 : ℝ) else Real.log (w Δ) := by
  set w₀ : NumberField.FinitePlace E := NumberField.FinitePlace.mk v
  have hf : (fun w : NumberField.FinitePlace E ↦ Real.log (w Δ)).HasFiniteSupport := by
    refine (NumberField.FinitePlace.hasFiniteMulSupport hΔ).subset fun w hw ↦ ?_
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1
    exact hw (by rw [h1, Real.log_one])
  set g₁ : NumberField.FinitePlace E → ℝ := fun w ↦ if w = w₀ then Real.log (w Δ) else 0
  set g₂ : NumberField.FinitePlace E → ℝ := fun w ↦ if w = w₀ then 0 else Real.log (w Δ)
  have hg₁ : g₁.HasFiniteSupport := by
    refine hf.subset fun w hw ↦ ?_
    simp only [Function.mem_support, ne_eq, g₁] at hw ⊢
    split_ifs at hw with h
    · exact hw
    · exact absurd rfl hw
  have hg₂ : g₂.HasFiniteSupport := by
    refine hf.subset fun w hw ↦ ?_
    simp only [Function.mem_support, ne_eq, g₂] at hw ⊢
    split_ifs at hw with h
    · exact absurd rfl hw
    · exact hw
  have hfg : (∑ᶠ w : NumberField.FinitePlace E, Real.log (w Δ)) =
      (∑ᶠ w, g₁ w) + ∑ᶠ w, g₂ w := by
    rw [← finsum_add_distrib hg₁ hg₂]
    refine finsum_congr fun w ↦ ?_
    simp only [g₁, g₂]
    split_ifs <;> simp
  have hg₁_eq : (∑ᶠ w, g₁ w) = Real.log (w₀ Δ) := by
    rw [finsum_eq_single g₁ w₀ (fun w hw ↦ if_neg hw)]
    simp [g₁]
  have hpf := log_product_formula hΔ
  rw [hfg, hg₁_eq, log_finitePlace_mk v hΔ] at hpf
  linarith

/-- Product formula in logarithmic form at an infinite place `v₀` induced by `σ : E →+* ℂ`:
`-d_{v₀} * log|σ Δ| = ∑_{w ≠ v₀} w.mult * log(w Δ) + ∑ᶠ_{w : FinitePlace E} log(w Δ)`. -/
lemma product_formula_infinite (σ : E →+* ℂ) {Δ : E} (hΔ : Δ ≠ 0) :
    -((NumberField.InfinitePlace.mk σ).mult : ℝ) * Real.log ‖σ Δ‖ =
      (∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk σ),
        (w.mult : ℝ) * Real.log (w Δ)) +
      ∑ᶠ w : NumberField.FinitePlace E, Real.log (w Δ) := by
  have hpf := log_product_formula hΔ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (NumberField.InfinitePlace.mk σ)),
    NumberField.InfinitePlace.apply] at hpf
  linarith

private lemma finrank_mul_weilHeight (x : E) :
    (Module.finrank ℚ E : ℝ) * weilHeight x = Height.logHeight₁ x := by
  unfold weilHeight
  have hd : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  exact mul_div_cancel₀ _ hd

private lemma log_finitePlace_le_logHeight₁ (w₀ : NumberField.FinitePlace E) (y : E) :
    Real.log (w₀ y) ≤ Height.logHeight₁ y := by
  have h1 : Real.log (w₀ y) ≤ Real.posLog (w₀ y) := le_max_right 0 _
  set g : NumberField.FinitePlace E → ℝ := fun w ↦ if w = w₀ then Real.posLog (w y) else 0
  have hg_supp : g.HasFiniteSupport := by
    refine (hasFiniteSupport_posLog_finitePlace y).subset fun w hw ↦ ?_
    simp only [Function.mem_support, ne_eq, g] at hw ⊢
    split_ifs at hw with h
    · exact hw
    · exact absurd rfl hw
  have h2 : Real.posLog (w₀ y) ≤ ∑ᶠ w : NumberField.FinitePlace E, Real.posLog (w y) := by
    have hge : (∑ᶠ w, g w) = Real.posLog (w₀ y) := by
      rw [finsum_eq_single g w₀ (fun w hw ↦ if_neg hw)]
      simp [g]
    rw [← hge]
    refine finsum_le_finsum hg_supp (hasFiniteSupport_posLog_finitePlace y) fun w ↦ ?_
    simp only [g]
    split_ifs with h
    · exact le_rfl
    · exact Real.posLog_nonneg
  have h3 : 0 ≤ ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.posLog (w y) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [NumberField.logHeight₁_eq y]
  linarith

/-- `|ord_𝔭(x)| * log(N𝔭) ≤ d₀ * h(x)` for `x ≠ 0`. -/
lemma abs_padicOrd_mul_log_absNorm_le (v : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) :
    |(padicOrd v x : ℝ)| * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (Module.finrank ℚ E : ℝ) * weilHeight x := by
  rw [finrank_mul_weilHeight]
  set w₀ : NumberField.FinitePlace E := NumberField.FinitePlace.mk v
  have h_pos : Real.log (w₀ x) ≤ Height.logHeight₁ x :=
    log_finitePlace_le_logHeight₁ w₀ x
  have h_neg : -Real.log (w₀ x) ≤ Height.logHeight₁ x := by
    calc -Real.log (w₀ x)
        = Real.log ((w₀ x)⁻¹) := (Real.log_inv _).symm
      _ = Real.log (w₀ x⁻¹) := by rw [map_inv₀]
      _ ≤ Height.logHeight₁ x⁻¹ := log_finitePlace_le_logHeight₁ w₀ x⁻¹
      _ = Height.logHeight₁ x := Height.logHeight₁_inv x
  have habs : |Real.log (w₀ x)| ≤ Height.logHeight₁ x :=
    abs_le.mpr ⟨by linarith, h_pos⟩
  have hlog_nonneg : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    le_trans (Real.log_nonneg (by norm_num)) (log_two_le_log_absNorm v)
  have heq : |Real.log (w₀ x)| =
      |(padicOrd v x : ℝ)| * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [show w₀ = NumberField.FinitePlace.mk v from rfl, log_finitePlace_mk v hx,
      abs_mul, abs_neg, abs_of_nonneg hlog_nonneg]
  rwa [← heq]

private lemma log_norm_embedding_le_logHeight₁ (σ : E →+* ℂ) (y : E) :
    Real.log ‖σ y‖ ≤ Height.logHeight₁ y := by
  set w₀ : NumberField.InfinitePlace E := NumberField.InfinitePlace.mk σ
  have h1 : Real.log ‖σ y‖ ≤ Real.posLog (w₀ y) := by
    rw [show w₀ y = ‖σ y‖ from NumberField.InfinitePlace.apply σ y]
    exact le_max_right 0 _
  have h2 : Real.posLog (w₀ y) ≤ (w₀.mult : ℝ) * Real.posLog (w₀ y) := by
    have hm : (1 : ℝ) ≤ (w₀.mult : ℝ) := NumberField.InfinitePlace.one_le_mult
    calc Real.posLog (w₀ y) = 1 * Real.posLog (w₀ y) := (one_mul _).symm
      _ ≤ (w₀.mult : ℝ) * Real.posLog (w₀ y) :=
        mul_le_mul_of_nonneg_right hm Real.posLog_nonneg
  have h3 : (w₀.mult : ℝ) * Real.posLog (w₀ y) ≤
      ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.posLog (w y) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]
    have hrest : 0 ≤ ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.posLog (w y) :=
      Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    linarith
  have h4 : 0 ≤ ∑ᶠ w : NumberField.FinitePlace E, Real.posLog (w y) :=
    finsum_nonneg fun _ ↦ Real.posLog_nonneg
  rw [NumberField.logHeight₁_eq y]
  linarith

/-- `|log|σ(x)|| ≤ d₀ * h(x)` for `x ≠ 0` and any embedding `σ : E →+* ℂ`. -/
lemma abs_log_norm_embedding_le (σ : E →+* ℂ) {x : E} (hx : x ≠ 0) :
    |Real.log ‖σ x‖| ≤ (Module.finrank ℚ E : ℝ) * weilHeight x := by
  if h0 : x = 0 then exact absurd h0 hx else
  rw [finrank_mul_weilHeight]
  have h_pos : Real.log ‖σ x‖ ≤ Height.logHeight₁ x :=
    log_norm_embedding_le_logHeight₁ σ x
  have h_neg : -Real.log ‖σ x‖ ≤ Height.logHeight₁ x := by
    calc -Real.log ‖σ x‖
        = Real.log (‖σ x‖⁻¹) := (Real.log_inv _).symm
      _ = Real.log ‖(σ x)⁻¹‖ := by rw [norm_inv]
      _ = Real.log ‖σ x⁻¹‖ := by rw [map_inv₀]
      _ ≤ Height.logHeight₁ x⁻¹ := log_norm_embedding_le_logHeight₁ σ x⁻¹
      _ = Height.logHeight₁ x := Height.logHeight₁_inv x
  exact abs_le.mpr ⟨by linarith, h_pos⟩

/-- Liouville bound at a finite place: `ord_𝔭(z - 1) * log(N𝔭) ≤ d₀ * (h(z) + log 2)` for `z ≠ 1`. -/
lemma padicOrd_sub_one_mul_log_le (v : HeightOneSpectrum (𝓞 E)) {z : E} (hz : z ≠ 1) :
    (padicOrd v (z - 1) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (Module.finrank ℚ E : ℝ) * (weilHeight z + Real.log 2) := by
  have h1 := abs_padicOrd_mul_log_absNorm_le v (sub_ne_zero.mpr hz)
  have h2 := weilHeight_sub_one_le z
  have h3 : (padicOrd v (z - 1) : ℝ) ≤ |(padicOrd v (z - 1) : ℝ)| := le_abs_self _
  have hlog : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    le_trans (Real.log_nonneg (by norm_num)) (log_two_le_log_absNorm v)
  calc (padicOrd v (z - 1) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ |(padicOrd v (z - 1) : ℝ)| * Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        mul_le_mul_of_nonneg_right h3 hlog
    _ ≤ (Module.finrank ℚ E : ℝ) * weilHeight (z - 1) := h1
    _ ≤ (Module.finrank ℚ E : ℝ) * (weilHeight z + Real.log 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- Liouville bound at an infinite place: `log⁺(1 / |σ z - 1|) ≤ d₀ * (h(z) + log 2)` for `z ≠ 1`. -/
lemma logPlus_inv_norm_sub_one_le (σ : E →+* ℂ) {z : E} (hz : z ≠ 1) :
    logPlus (1 / ‖σ z - 1‖) ≤ (Module.finrank ℚ E : ℝ) * (weilHeight z + Real.log 2) := by
  have h1 := abs_log_norm_embedding_le σ (sub_ne_zero.mpr hz)
  have h2 := weilHeight_sub_one_le z
  have hσ : σ (z - 1) = σ z - 1 := by simp
  have hlp : logPlus (1 / ‖σ z - 1‖) ≤ |Real.log ‖σ (z - 1)‖| := by
    unfold logPlus
    refine max_le (abs_nonneg _) ?_
    rw [← hσ, one_div, Real.log_inv]
    calc -Real.log ‖σ (z - 1)‖
        ≤ |-Real.log ‖σ (z - 1)‖| := le_abs_self _
      _ = |Real.log ‖σ (z - 1)‖| := abs_neg _
  calc logPlus (1 / ‖σ z - 1‖)
      ≤ |Real.log ‖σ (z - 1)‖| := hlp
    _ ≤ (Module.finrank ℚ E : ℝ) * weilHeight (z - 1) := h1
    _ ≤ (Module.finrank ℚ E : ℝ) * (weilHeight z + Real.log 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

end ValuationAndProductFormula

end BugeaudPadicLogs
