-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.Defs
public import BugeaudPadicLogs.External.Minkowski.MinkowskiSecond
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Codimension-Dependent Section Reduction, Quotient Coordinates, and Coset Covering (Section 2)

Formalizes Lemmas 2.1, 2.2, 2.3, and 2.4 of the paper using Minkowski's second theorem
from `BugeaudPadicLogs.External.Minkowski.MinkowskiSecond`.
-/

@[expose] public section

open MeasureTheory Metric Set Submodule
open scoped BigOperators

namespace BugeaudPadicLogs

/-- Volume of the closed Euclidean unit ball in `ℝ^j`: `κ_j = vol(B_j(0, 1))`. -/
noncomputable def unitBallVol (j : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin j)) 1)

/-- Predicate that a full discrete lattice `Λ' ⊆ ℝ^i` embedded via a linear isometry
`ι : ℝ^i →ₗᵢ[ℝ] ℝ^k` is a saturated sublattice of `Λ ⊆ ℝ^k` containing `b`. -/
def IsSaturatedSublattice {i k : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    (b : Λ)
    (ι : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i))) : Prop :=
  (∀ x ∈ Λ', ι x ∈ Λ) ∧
  (∀ x : EuclideanSpace ℝ (Fin i), ι x ∈ Λ → x ∈ Λ') ∧
  (∃ b' ∈ Λ', ι b' = (b : EuclideanSpace ℝ (Fin k)))

section Lemma21

private lemma unitBallVol_zero : unitBallVol 0 = 1 := by
  simp [unitBallVol, measureReal_def, volume_euclideanSpace_eq_dirac,
    Measure.dirac_apply_of_mem (Metric.mem_closedBall_self zero_le_one)]

private lemma unitBallVol_pos (j : ℕ) : 0 < unitBallVol j :=
  ENNReal.toReal_pos
    (measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin j)) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

/-- **Lemma 2.1(i), part 1:** `κ_j ≥ (2 / √j)^j` for every `j ≥ 1`. -/
theorem lem_balls_vol_ge {j : ℕ} (hj : 1 ≤ j) :
    (2 / Real.sqrt (j : ℝ)) ^ j ≤ unitBallVol j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := 1 / Real.sqrt (j : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  let a : Fin j → ℝ := fun _ => -c
  let b : Fin j → ℝ := fun _ => c
  have hab : a ≤ b := fun _ => by dsimp [a, b]; linarith
  have hsub : (@WithLp.ofLp 2 (Fin j → ℝ)) ⁻¹' Set.Icc a b ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin j)) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, one_pow]
    have hcoord : ∀ i : Fin j, (x i) ^ 2 ≤ c ^ 2 := fun i => by
      rw [sq_le_sq, abs_of_nonneg hc_nonneg]
      exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
    calc ∑ i : Fin j, (x i) ^ 2
      _ ≤ ∑ _i : Fin j, c ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = (j : ℝ) * c ^ 2 := by simp
      _ = 1 := by
        dsimp [c]
        rw [div_pow, one_pow, Real.sq_sqrt hj_pos.le]
        exact mul_one_div_cancel hj_pos.ne'
  have hmeas : volume.real ((@WithLp.ofLp 2 (Fin j → ℝ)) ⁻¹' Set.Icc a b) ≤ unitBallVol j :=
    measureReal_mono hsub measure_closedBall_lt_top.ne
  have hpre : volume.real ((@WithLp.ofLp 2 (Fin j → ℝ)) ⁻¹' Set.Icc a b) =
      volume.real (Set.Icc a b) :=
    (PiLp.volume_preserving_ofLp (Fin j)).measureReal_preimage measurableSet_Icc.nullMeasurableSet
  have hbox : volume.real (Set.Icc a b) = (2 / Real.sqrt (j : ℝ)) ^ j := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal hab]
    simp only [a, b, c, sub_neg_eq_add, Finset.prod_const, Finset.card_fin]
    congr 1
    ring
  linarith

private lemma exp_neg_half_le_sqrt_one_sub_inv_pow {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-(1 : ℝ) / 2) ≤ (Real.sqrt (1 - 1 / ((m + 1 : ℕ) : ℝ))) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_sub : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  have h_nonneg : 0 ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by rw [h1_sub]; positivity
  rw [← sq_le_sq₀ (Real.exp_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) m)]
  have hlhs : (Real.exp (-(1 : ℝ) / 2)) ^ 2 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hrhs : ((Real.sqrt (1 - 1 / ((m + 1 : ℕ) : ℝ))) ^ m) ^ 2 =
      ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt h_nonneg, h1_sub]
  rw [hlhs, hrhs]
  have hexp : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    have hstep : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
      have heq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 := by
        push_cast
        field_simp
        ring
      rw [heq]
      exact Real.add_one_le_exp (1 / (m : ℝ))
    calc (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m
      _ ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) hstep m
      _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']
  have hprod1 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  have hprod2 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hm_pos.ne', div_self hm1_pos.ne', one_pow]
  have h_pos_ratio : 0 < ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hexp h_pos_ratio.le]

/-- **Lemma 2.1(i), part 2:** `κ_j / κ_{j-1} ≥ 2 * exp(-1/2) / √j` for every `j ≥ 1`. -/
theorem lem_balls_vol_ratio_ge {j : ℕ} (hj : 1 ≤ j) :
    (2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt (j : ℝ) ≤
      unitBallVol j / unitBallVol (j - 1) := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [Nat.sub_self, unitBallVol_zero, div_one, Nat.cast_one, Real.sqrt_one, div_one]
    have h1 : (2 : ℝ) ≤ unitBallVol 1 := by
      simpa using lem_balls_vol_ge (le_refl 1)
    have hexp : Real.exp (-(1 : ℝ) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    have hm : 1 ≤ m := by omega
    simp only [Nat.add_sub_cancel]
    have hj_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let c : ℝ := 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)
    have hc_pos : 0 < c := by positivity
    let r : ℝ := Real.sqrt (1 - 1 / ((m + 1 : ℕ) : ℝ))
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
      refine Real.sq_sqrt ?_
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ this hj_pos.le
      linarith
    let Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin m) :=
      Prod.map id (@WithLp.toLp 2 (Fin m → ℝ)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ∘
          (@WithLp.ofLp 2 (Fin (m + 1) → ℝ))
    have hΦ_mp : MeasurePreserving Φ volume volume :=
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))).comp
        ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).comp
          (PiLp.volume_preserving_ofLp (Fin (m + 1))))
    let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
      Set.Icc (-c) c ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_closedBall
    have hsub : Φ ⁻¹' S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      intro x hx
      rcases hx with ⟨hx1, hx2⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, one_pow]
      have h0_sq : (x 0) ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
        have h0_abs : |x 0| ≤ c := abs_le.mpr hx1
        have hc_sq : c ^ 2 = 1 / ((m + 1 : ℕ) : ℝ) := by
          dsimp [c]
          rw [div_pow, one_pow, Real.sq_sqrt hj_pos.le]
        rw [← hc_sq, sq_le_sq, abs_of_nonneg hc_pos.le]
        exact h0_abs
      have htail_sq : ∑ i : Fin m, (x i.succ) ^ 2 ≤ r ^ 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx2
        have hnorm_sq := sq_le_sq₀ (norm_nonneg (Φ x).2) hr_nonneg |>.mpr hx2
        rwa [EuclideanSpace.real_norm_sq_eq] at hnorm_sq
      linarith [hr_sq]
    have hvol_le : volume.real S ≤ unitBallVol (m + 1) := by
      rw [← hΦ_mp.measureReal_preimage hS_meas.nullMeasurableSet]
      exact measureReal_mono hsub measure_closedBall_lt_top.ne
    have hvol_S : volume.real S =
        (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (r ^ m * unitBallVol m) := by
      dsimp [S]
      rw [Measure.volume_eq_prod, MeasureTheory.measureReal_prod_prod,
        Real.volume_real_Icc_of_le (by linarith),
        Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin m)) hr_nonneg,
        finrank_euclideanSpace_fin]
      dsimp [c, unitBallVol]
      ring
    have hrm : Real.exp (-(1 : ℝ) / 2) ≤ r ^ m := exp_neg_half_le_sqrt_one_sub_inv_pow hm
    have hvm_pos : 0 < unitBallVol m := unitBallVol_pos m
    rw [le_div_iff₀ hvm_pos]
    calc (2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt ((m + 1 : ℕ) : ℝ) * unitBallVol m
      _ = (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (Real.exp (-(1 : ℝ) / 2) * unitBallVol m) := by
        ring
      _ ≤ (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (r ^ m * unitBallVol m) := by
        gcongr
      _ = volume.real S := hvol_S.symm
      _ ≤ unitBallVol (m + 1) := hvol_le

private lemma zlattice_ne_bot {k : ℕ} (hk : 1 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Λ ≠ ⊥ := by
  intro hbot
  have hspan : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin k))) = ⊤ := IsZLattice.span_top
  rw [hbot, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_mem : e0 ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by
    rw [hspan]
    trivial
  rw [Submodule.mem_bot] at he0_mem
  have : e0 ⟨0, by omega⟩ = 0 := by rw [he0_mem]; rfl
  simp [e0] at this

open scoped Pointwise in
/-- **Lemma 2.1(ii), part 1:** `covol(Λ) ≥ (c₀ / √k)^k` when `λ₁(Λ) ≥ c₀ > 0`. -/
theorem lem_balls_covol_ge {k : ℕ} (hk : 1 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmin : ∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖) :
    (c₀ / Real.sqrt (k : ℝ)) ^ k ≤ ZLattice.covolume Λ volume := by
  let Ω : Set (EuclideanSpace ℝ (Fin k)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (c₀ / 2)
  have hdisj : ∀ l₁ l₂ : Λ, l₁ ≠ l₂ →
      Disjoint ((l₁ : EuclideanSpace ℝ (Fin k)) +ᵥ Ω)
        ((l₂ : EuclideanSpace ℝ (Fin k)) +ᵥ Ω) := by
    intro l₁ l₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases hx₂ with ⟨u₂, hu₂, heq⟩
    rw [Metric.mem_ball, dist_zero_right] at hu₁ hu₂
    have hsub_ne : ((l₁ - l₂ : Λ) : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
      rw [Submodule.coe_sub, sub_ne_zero]
      exact Subtype.coe_ne_coe.mpr hne
    have hge : c₀ ≤ ‖((l₁ - l₂ : Λ) : EuclideanSpace ℝ (Fin k))‖ := hmin (l₁ - l₂) hsub_ne
    have hdiff : ((l₁ - l₂ : Λ) : EuclideanSpace ℝ (Fin k)) = u₂ - u₁ := by
      rw [Submodule.coe_sub]
      dsimp only [vadd_eq_add] at heq
      calc (l₁ : EuclideanSpace ℝ (Fin k)) - (l₂ : EuclideanSpace ℝ (Fin k))
        _ = ((l₁ : EuclideanSpace ℝ (Fin k)) + u₁) - (l₂ : EuclideanSpace ℝ (Fin k)) - u₁ := by
          abel
        _ = ((l₂ : EuclideanSpace ℝ (Fin k)) + u₂) - (l₂ : EuclideanSpace ℝ (Fin k)) - u₁ := by
          rw [← heq]
        _ = u₂ - u₁ := by abel
    have hlt : ‖((l₁ - l₂ : Λ) : EuclideanSpace ℝ (Fin k))‖ < c₀ := by
      rw [hdiff]
      calc ‖u₂ - u₁‖ ≤ ‖u₂‖ + ‖u₁‖ := norm_sub_le u₂ u₁
        _ < c₀ / 2 + c₀ / 2 := add_lt_add hu₂ hu₁
        _ = c₀ := by ring
    linarith
  have hblich : volume.real Ω ≤ ZLattice.covolume Λ volume :=
    Cslib.ForMathlib.ZLattice.measure_le_covolume_of_pairwise_disjoint_vadd Λ volume
      measurableSet_ball hdisj
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hvol_Ω : volume.real Ω = (c₀ / 2) ^ k * unitBallVol k := by
    dsimp [Ω, unitBallVol]
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume
          (0 : EuclideanSpace ℝ (Fin k)) (c₀ / 2),
      Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin k)) (by positivity),
      finrank_euclideanSpace_fin]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (c₀ / Real.sqrt (k : ℝ)) ^ k
    _ = (c₀ / 2) ^ k * (2 / Real.sqrt (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ (c₀ / 2) ^ k * unitBallVol k := by
      gcongr
      exact lem_balls_vol_ge hk
    _ = volume.real Ω := hvol_Ω.symm
    _ ≤ ZLattice.covolume Λ volume := hblich

/-- **Lemma 2.1(ii), part 2:** `λ_k(Λ) ≤ c₀ * (c₀⁻¹ * √k)^k * covol(Λ)` by Minkowski's second theorem. -/
theorem lem_balls_min_last_le {k : ℕ} (hk : 1 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmin : ∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖) :
    ZLattice.successiveMinimum Λ k ≤
      c₀ * (c₀⁻¹ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume := by
  have hmink := Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le Λ volume
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hprod_eq :
      (∏ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))),
          ZLattice.successiveMinimum Λ (i.val + 1)) =
        ∏ i : Fin k, ZLattice.successiveMinimum Λ (i.val + 1) :=
    Fintype.prod_equiv (finCongr hfinrank) _ _ fun _ => rfl
  rw [hprod_eq] at hmink
  rw [hfinrank] at hmink
  have hne_bot : Λ ≠ ⊥ := zlattice_ne_bot hk Λ
  have hmin_le : c₀ ≤ ZLattice.minimum Λ :=
    (ZLattice.le_minimum_iff hne_bot).mpr fun v hv hv0 => hmin ⟨v, hv⟩ hv0
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Fin.prod_univ_castSucc] at hmink
  simp only [Fin.coe_castSucc, Fin.val_last] at hmink
  have hfactors : c₀ ^ m ≤ ∏ i : Fin m, ZLattice.successiveMinimum Λ (i.val + 1) := by
    calc c₀ ^ m
      _ = ∏ _i : Fin m, c₀ := by simp
      _ ≤ ∏ i : Fin m, ZLattice.successiveMinimum Λ (i.val + 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ => hc₀.le) fun i _ => ?_
        exact hmin_le.trans (ZLattice.minimum_le_successiveMinimum Λ hne_bot (by omega)
          (by rw [finrank_euclideanSpace_fin]; omega))
  have hlam_nonneg : 0 ≤ ZLattice.successiveMinimum Λ (m + 1) :=
    ZLattice.successiveMinimum_nonneg Λ (m + 1)
  have hvol_ge : (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ unitBallVol (m + 1) :=
    lem_balls_vol_ge (by omega)
  have hstep :
      c₀ ^ m * ZLattice.successiveMinimum Λ (m + 1) *
          (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤
        (2 : ℝ) ^ (m + 1) * ZLattice.covolume Λ volume := by
    calc c₀ ^ m * ZLattice.successiveMinimum Λ (m + 1) *
            (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
      _ ≤ (∏ i : Fin m, ZLattice.successiveMinimum Λ (i.val + 1)) *
            ZLattice.successiveMinimum Λ (m + 1) * unitBallVol (m + 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hfactors hlam_nonneg) hvol_ge
          (by positivity) ?_
        exact mul_nonneg (Finset.prod_nonneg fun i _ =>
          ZLattice.successiveMinimum_nonneg Λ (i.val + 1)) hlam_nonneg
      _ ≤ (2 : ℝ) ^ (m + 1) * ZLattice.covolume Λ volume := hmink
  have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let K : ℝ := c₀ * (c₀⁻¹ * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
  have hK_pos : 0 < K := by positivity
  have hcancel : c₀ ^ m * (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * K =
      (2 : ℝ) ^ (m + 1) := by
    dsimp [K]
    have h1 : c₀ ^ m * c₀ = c₀ ^ (m + 1) := (pow_succ c₀ m).symm
    calc c₀ ^ m * (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) *
            (c₀ * (c₀⁻¹ * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1))
      _ = (c₀ ^ m * c₀) * ((2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
            (c₀⁻¹ * Real.sqrt ((m + 1 : ℕ) : ℝ))) ^ (m + 1) := by
        rw [mul_pow]
        ring
      _ = (c₀ * ((2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
            (c₀⁻¹ * Real.sqrt ((m + 1 : ℕ) : ℝ)))) ^ (m + 1) := by
        rw [h1, ← mul_pow]
      _ = (2 : ℝ) ^ (m + 1) := by
        congr 1
        field_simp [hc₀.ne', hsqrt_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right hstep hK_pos.le
  have hlhs_eq :
      c₀ ^ m * ZLattice.successiveMinimum Λ (m + 1) *
          (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * K =
        (2 : ℝ) ^ (m + 1) * ZLattice.successiveMinimum Λ (m + 1) := by
    calc c₀ ^ m * ZLattice.successiveMinimum Λ (m + 1) *
            (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * K
      _ = (c₀ ^ m * (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * K) *
            ZLattice.successiveMinimum Λ (m + 1) := by ring
      _ = (2 : ℝ) ^ (m + 1) * ZLattice.successiveMinimum Λ (m + 1) := by rw [hcancel]
  rw [hlhs_eq] at hmul
  have hrhs_eq : (2 : ℝ) ^ (m + 1) * ZLattice.covolume Λ volume * K =
      (2 : ℝ) ^ (m + 1) * (K * ZLattice.covolume Λ volume) := by ring
  rw [hrhs_eq] at hmul
  exact le_of_mul_le_mul_left hmul (by positivity)

private def voronoiCell {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E) : Set E :=
  {x : E | ∀ t : Λ, ‖x‖ ≤ ‖x - (t : E)‖}

private lemma voronoiCell_isClosed {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E) :
    IsClosed (voronoiCell Λ) := by
  have heq : voronoiCell Λ = ⋂ t : Λ, {x : E | ‖x‖ ≤ ‖x - (t : E)‖} := by
    ext x
    simp [voronoiCell]
  rw [heq]
  exact isClosed_iInter fun t =>
    isClosed_le continuous_norm (continuous_norm.comp (continuous_id.sub continuous_const))

private lemma voronoiCell_measurableSet {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (Λ : Submodule ℤ E) :
    MeasurableSet (voronoiCell Λ) :=
  (voronoiCell_isClosed Λ).measurableSet

private lemma exists_vadd_mem_voronoiCell {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (x : E) :
    ∃ g : Λ, g +ᵥ x ∈ voronoiCell Λ := by
  classical
  let A : Set E := {s : E | s ∈ Λ ∧ ‖s‖ ≤ 2 * ‖x‖}
  have hAfin : A.Finite := Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le Λ (2 * ‖x‖)
  have h0_mem : (0 : E) ∈ hAfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨Λ.zero_mem, by simp [norm_nonneg]⟩
  obtain ⟨s, hs_mem, hs_min⟩ :=
    Finset.exists_min_image hAfin.toFinset (fun s : E => ‖x - s‖) ⟨0, h0_mem⟩
  have hs_le_x : ‖x - s‖ ≤ ‖x‖ := by
    simpa using hs_min 0 h0_mem
  have hs_Λ : s ∈ Λ := ((Set.Finite.mem_toFinset hAfin).mp hs_mem).1
  refine ⟨-⟨s, hs_Λ⟩, ?_⟩
  intro t
  have hvadd : (-⟨s, hs_Λ⟩ : Λ) +ᵥ x = x - s := by
    change -s + x = x - s
    abel
  rw [hvadd]
  have hrew : x - s - (t : E) = x - (s + (t : E)) := by abel
  rw [hrew]
  let s' : E := s + (t : E)
  have hs'_Λ : s' ∈ Λ := Λ.add_mem hs_Λ t.2
  by_cases hle : ‖s'‖ ≤ 2 * ‖x‖
  · refine hs_min s' ?_
    rw [Set.Finite.mem_toFinset]
    exact ⟨hs'_Λ, hle⟩
  · push_neg at hle
    have htri : ‖s'‖ ≤ ‖x‖ + ‖x - s'‖ := by
      calc ‖s'‖ = ‖x - (x - s')‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - s'‖ := norm_sub_le _ _
    linarith

open scoped Pointwise in
private lemma voronoiCell_isAddFundamentalDomain {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsAddFundamentalDomain Λ (voronoiCell Λ) volume where
  nullMeasurableSet := (voronoiCell_measurableSet Λ).nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall (exists_vadd_mem_voronoiCell Λ)
  aedisjoint := by
    intro g₁ g₂ hne
    let E := EuclideanSpace ℝ (Fin n)
    let u : E := (g₂ : E) - (g₁ : E)
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne.symm)
    let p : E := (1 / 2 : ℝ) • ((g₁ : E) + (g₂ : E))
    let H : AffineSubspace ℝ E := AffineSubspace.mk' p (ℝ ∙ u)ᗮ
    have hsub : (g₁ +ᵥ voronoiCell Λ) ∩ (g₂ +ᵥ voronoiCell Λ) ⊆ (H : Set E) := by
      intro x ⟨hx₁, hx₂⟩
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases hx₂ with ⟨y₂, hy₂, heq⟩
      change (g₂ : E) + y₂ = (g₁ : E) + y₁ at heq
      have hy₁_eq : y₁ = ((g₁ : E) + y₁) - (g₁ : E) := by abel
      have hy₂_eq : y₂ = ((g₁ : E) + y₁) - (g₂ : E) := by
        rw [← heq]
        abel
      have h1 : ‖((g₁ : E) + y₁) - (g₁ : E)‖ ≤ ‖((g₁ : E) + y₁) - (g₂ : E)‖ := by
        have h := hy₁ (g₂ - g₁)
        rw [Submodule.coe_sub] at h
        convert h using 2 <;> abel
      have h2 : ‖((g₁ : E) + y₁) - (g₂ : E)‖ ≤ ‖((g₁ : E) + y₁) - (g₁ : E)‖ := by
        have h := hy₂ (g₁ - g₂)
        rw [Submodule.coe_sub] at h
        rw [← hy₂_eq]
        convert h using 2
        rw [hy₂_eq]
        abel
      have hnorm : ‖((g₁ : E) + y₁) - (g₁ : E)‖ = ‖((g₁ : E) + y₁) - (g₂ : E)‖ :=
        le_antisymm h1 h2
      have hinner0 : inner ℝ ((((g₁ : E) + y₁) - (g₁ : E)) + (((g₁ : E) + y₁) - (g₂ : E)))
          ((((g₁ : E) + y₁) - (g₁ : E)) - (((g₁ : E) + y₁) - (g₂ : E))) = 0 :=
        (real_inner_add_sub_eq_zero_iff _ _).mpr hnorm
      have hdiff_u : ((((g₁ : E) + y₁) - (g₁ : E)) - (((g₁ : E) + y₁) - (g₂ : E))) = u := by
        dsimp [u]
        abel
      have hsum_p : ((((g₁ : E) + y₁) - (g₁ : E)) + (((g₁ : E) + y₁) - (g₂ : E))) =
          (2 : ℝ) • (((g₁ : E) + y₁) - p) := by
        dsimp [p]
        have h2p : (2 : ℝ) • ((1 / 2 : ℝ) • ((g₁ : E) + (g₂ : E))) = (g₁ : E) + (g₂ : E) := by
          rw [smul_smul]
          norm_num
        rw [smul_sub, h2p, two_smul]
        abel
      rw [hdiff_u, hsum_p, real_inner_smul_left] at hinner0
      have hxp0 : inner ℝ (((g₁ : E) + y₁) - p) u = 0 := by linarith
      change (g₁ : E) + y₁ ∈ H
      rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact hxp0
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hpu : p + u ∈ H := by
        rw [htop]
        exact AffineSubspace.mem_top ℝ E (p + u)
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
        Submodule.mem_orthogonal_singleton_iff_inner_left, inner_self_eq_zero] at hpu
      exact hu_ne hpu
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne_top)

private lemma volume_real_voronoiCell_eq_covolume {n : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    volume.real (voronoiCell Λ) = ZLattice.covolume Λ volume :=
  (ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
    (voronoiCell_isAddFundamentalDomain Λ)).symm

private lemma exists_mem_lattice_norm_sub_le {k : ℕ} (hk : 1 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (x : EuclideanSpace ℝ (Fin k)) :
    ∃ s ∈ Λ, ‖x - s‖ ≤ (k : ℝ) * ZLattice.successiveMinimum Λ k / 2 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hli, hv_mem, hv_norm⟩ :=
    ZLattice.exists_linearIndependent_norm_le_successiveMinimum Λ
      (by rw [finrank_euclideanSpace_fin])
  let bv : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hbv : ∀ i : Fin k, bv i = v i := fun i => by
    simp [bv, coe_basisOfLinearIndependentOfCardEqFinrank]
  let m : Fin k → ℤ := fun i => ⌊bv.repr x i + 1 / 2⌋
  let s : EuclideanSpace ℝ (Fin k) := ∑ i : Fin k, m i • v i
  have hs_mem : s ∈ Λ := Λ.sum_mem fun i _ => Λ.smul_mem (m i) (hv_mem i)
  refine ⟨s, hs_mem, ?_⟩
  have hx_eq : x = ∑ i : Fin k, bv.repr x i • v i := by
    conv_lhs => rw [← bv.sum_repr x]
    simp_rw [hbv]
  have hdiff : x - s = ∑ i : Fin k, (bv.repr x i - (m i : ℝ)) • v i := by
    conv_lhs => rw [hx_eq]
    dsimp [s]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, Int.cast_smul_eq_zsmul ℝ]
  rw [hdiff]
  have hround : ∀ i : Fin k, |bv.repr x i - (m i : ℝ)| ≤ 1 / 2 := fun i => by
    dsimp [m]
    have h1 : (⌊bv.repr x i + 1 / 2⌋ : ℝ) ≤ bv.repr x i + 1 / 2 := Int.floor_le _
    have h2 : bv.repr x i + 1 / 2 < (⌊bv.repr x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have hlam_nonneg : 0 ≤ ZLattice.successiveMinimum Λ k :=
    ZLattice.successiveMinimum_nonneg Λ k
  calc ‖∑ i : Fin k, (bv.repr x i - (m i : ℝ)) • v i‖
    _ ≤ ∑ i : Fin k, ‖(bv.repr x i - (m i : ℝ)) • v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, |bv.repr x i - (m i : ℝ)| * ‖v i‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin k, (1 / 2 : ℝ) * ZLattice.successiveMinimum Λ k := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul (hround i) (hv_norm i) (norm_nonneg _) (by norm_num)
    _ = (k : ℝ) * ZLattice.successiveMinimum Λ k / 2 := by
      simp
      ring

private lemma voronoiCell_subset_closedBall {k : ℕ} (hk : 1 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    voronoiCell Λ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin k))
        ((k : ℝ) * ZLattice.successiveMinimum Λ k / 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨s, hs_mem, hs_le⟩ := exists_mem_lattice_norm_sub_le hk Λ x
  exact (hx ⟨s, hs_mem⟩).trans hs_le

private lemma bernoulli_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h1a : 0 ≤ 1 - a := by linarith
    calc 1 - ((n : ℝ) + 1) * a
      _ ≤ 1 - ((n : ℝ) + 1) * a + (n : ℝ) * a ^ 2 := by
        have : 0 ≤ (n : ℝ) * a ^ 2 := by positivity
        linarith
      _ = (1 - (n : ℝ) * a) * (1 - a) := by ring
      _ ≤ (1 - a) ^ n * (1 - a) := mul_le_mul_of_nonneg_right ih h1a

open scoped Pointwise in
/-- **Lemma 2.1(iii):** Lattice ball lower count `#Σ ≥ κ_k * S^k / (2 * covol(Λ))`
whenever `k * λ_k(Λ) / 2 ≤ S / (2 * k)`. -/
theorem lem_balls_card_ge {k : ℕ} (hk : 1 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {S : ℝ} (hS : 0 < S)
    (hcover : (k : ℝ) * ZLattice.successiveMinimum Λ k / 2 ≤ S / (2 * (k : ℝ))) :
    let ballSet : Set (EuclideanSpace ℝ (Fin k)) := {s | s ∈ Λ ∧ ‖s‖ ≤ S}
    ballSet.Finite ∧
      unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume) ≤ (ballSet.ncard : ℝ) := by
  classical
  intro ballSet
  have hfin : ballSet.Finite := Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le Λ S
  refine ⟨hfin, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let a : ℝ := 1 / (2 * (k : ℝ))
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let r : ℝ := S * (1 - a)
  have hr_nonneg : 0 ≤ r := by
    have : 0 ≤ 1 - a := by linarith
    positivity
  have hcov_sub :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r ⊆
        ⋃ u ∈ hfin.toFinset, (u +ᵥ voronoiCell Λ) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    obtain ⟨g, hg⟩ := exists_vadd_mem_voronoiCell Λ x
    let s : Λ := -g
    have hxs_vor : x - (s : EuclideanSpace ℝ (Fin k)) ∈ voronoiCell Λ := by
      have hv : g +ᵥ x = x - (s : EuclideanSpace ℝ (Fin k)) := by
        change (g : EuclideanSpace ℝ (Fin k)) + x = x - -(g : EuclideanSpace ℝ (Fin k))
        abel
      rwa [← hv]
    have hxs_norm : ‖x - (s : EuclideanSpace ℝ (Fin k))‖ ≤ S * a := by
      have h1 := Metric.mem_closedBall.mp (voronoiCell_subset_closedBall hk Λ hxs_vor)
      rw [dist_zero_right] at h1
      have h2 : S / (2 * (k : ℝ)) = S * a := by dsimp [a]; ring
      linarith
    have hs_norm : ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S := by
      calc ‖(s : EuclideanSpace ℝ (Fin k))‖
        _ = ‖x - (x - (s : EuclideanSpace ℝ (Fin k)))‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - (s : EuclideanSpace ℝ (Fin k))‖ := norm_sub_le _ _
        _ ≤ S * (1 - a) + S * a := add_le_add hx hxs_norm
        _ = S := by ring
    have hs_in : (s : EuclideanSpace ℝ (Fin k)) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨s.2, hs_norm⟩
    refine Set.mem_iUnion₂.mpr ⟨(s : EuclideanSpace ℝ (Fin k)), hs_in, ?_⟩
    exact ⟨x - (s : EuclideanSpace ℝ (Fin k)), hxs_vor, by simp [vadd_eq_add]⟩
  have hvor_lt_top : volume (voronoiCell Λ) < ⊤ :=
    (measure_mono (voronoiCell_subset_closedBall hk Λ)).trans_lt measure_closedBall_lt_top
  have hunion_ne_top : volume (⋃ u ∈ hfin.toFinset, (u +ᵥ voronoiCell Λ)) ≠ ⊤ := by
    refine ne_of_lt ((measure_biUnion_finset_le hfin.toFinset _).trans_lt ?_)
    refine ENNReal.sum_lt_top.mpr fun u _ => ?_
    simpa [measure_vadd] using hvor_lt_top
  have hvol_le :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤
        (ballSet.ncard : ℝ) * ZLattice.covolume Λ volume := by
    calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r)
      _ ≤ volume.real (⋃ u ∈ hfin.toFinset, (u +ᵥ voronoiCell Λ)) :=
        measureReal_mono hcov_sub hunion_ne_top
      _ ≤ ∑ u ∈ hfin.toFinset, volume.real (u +ᵥ voronoiCell Λ) :=
        measureReal_biUnion_finset_le _ _
      _ = ∑ _u ∈ hfin.toFinset, ZLattice.covolume Λ volume := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [measureReal_def, measure_vadd, ← measureReal_def,
          volume_real_voronoiCell_eq_covolume Λ]
      _ = (ballSet.ncard : ℝ) * ZLattice.covolume Λ volume := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card ballSet hfin]
  have hvol_r :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
        unitBallVol k * S ^ k * (1 - a) ^ k := by
    rw [Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin k)) hr_nonneg,
      finrank_euclideanSpace_fin]
    dsimp [r, unitBallVol]
    rw [mul_pow]
    ring
  have hbern : (1 / 2 : ℝ) ≤ (1 - a) ^ k := by
    have hb := bernoulli_sub ha0 (by linarith) k
    have hka : (k : ℝ) * a = 1 / 2 := by
      dsimp [a]
      field_simp [hk_pos.ne']
    linarith
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  rw [div_le_iff₀ (by positivity : 0 < 2 * ZLattice.covolume Λ volume)]
  have hmain : unitBallVol k * S ^ k * (1 / 2 : ℝ) ≤
      (ballSet.ncard : ℝ) * ZLattice.covolume Λ volume := by
    calc unitBallVol k * S ^ k * (1 / 2 : ℝ)
      _ ≤ unitBallVol k * S ^ k * (1 - a) ^ k :=
        mul_le_mul_of_nonneg_left hbern
          (mul_nonneg (unitBallVol_pos k).le (pow_nonneg hS.le k))
      _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) r) := hvol_r.symm
      _ ≤ (ballSet.ncard : ℝ) * ZLattice.covolume Λ volume := hvol_le
  linarith

end Lemma21

section Lemma22

private lemma logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x :=
  le_max_left 0 _

private lemma logPlus_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logPlus (x * y) ≤ logPlus x + logPlus y := by
  unfold logPlus
  rw [Real.log_mul hx.ne' hy.ne']
  exact max_le (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
    (add_le_add (le_max_right 0 _) (le_max_right 0 _))

private lemma mul_neg_log_le_exp_inv {x : ℝ} (hx : 0 < x) :
    x * (-Real.log x) ≤ (Real.exp 1)⁻¹ := by
  have hy_pos : 0 < (Real.exp 1 * x)⁻¹ := by positivity
  have hlog := Real.log_le_sub_one_of_pos hy_pos
  rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp] at hlog
  have h1 : -Real.log x ≤ (Real.exp 1 * x)⁻¹ := by linarith
  calc x * (-Real.log x)
    _ ≤ x * (Real.exp 1 * x)⁻¹ := mul_le_mul_of_nonneg_left h1 hx.le
    _ = (Real.exp 1)⁻¹ := by
      rw [mul_inv, mul_comm (Real.exp 1)⁻¹ x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

private lemma volume_cost_bound {v V₀ B M A : ℝ}
    (hv : 0 < v) (hV₀ : 0 < V₀) (hB : 0 < B) (hM : 1 ≤ M)
    (hratio : v / V₀ ≤ M) (hA : Real.log 2 ≤ A) :
    v * (A + (1 + logPlus (B / v))) ≤
      (1 + (Real.exp 1 * Real.log 2)⁻¹) * M * V₀ * (A + (1 + logPlus (B / V₀))) := by
  let x : ℝ := v / V₀
  have hx_pos : 0 < x := div_pos hv hV₀
  have hv_eq : v = x * V₀ := (div_mul_cancel₀ v hV₀.ne').symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL₀_nonneg : 0 ≤ logPlus (B / V₀) := logPlus_nonneg _
  let K₀ : ℝ := A + (1 + logPlus (B / V₀))
  have hK₀_ge : Real.log 2 ≤ K₀ := by dsimp [K₀]; linarith
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le hlog2_pos hK₀_ge
  have hBv_eq : B / v = (B / V₀) * x⁻¹ := by
    dsimp [x]
    field_simp [hv.ne', hV₀.ne']
  have hlp_le : logPlus (B / v) ≤ logPlus (B / V₀) + logPlus x⁻¹ := by
    rw [hBv_eq]
    exact logPlus_mul_le (div_pos hB hV₀) (inv_pos.mpr hx_pos)
  have hcoeff_nonneg : 0 ≤ (Real.exp 1 * Real.log 2)⁻¹ := by positivity
  by_cases hx1 : 1 ≤ x
  · have hlp_inv : logPlus x⁻¹ = 0 := by
      unfold logPlus
      rw [max_eq_left_iff, Real.log_inv]
      have : 0 ≤ Real.log x := Real.log_nonneg hx1
      linarith
    rw [hlp_inv, add_zero] at hlp_le
    calc v * (A + (1 + logPlus (B / v)))
      _ ≤ v * K₀ := by
        refine mul_le_mul_of_nonneg_left ?_ hv.le
        dsimp [K₀]
        linarith
      _ = (x * V₀) * K₀ := by rw [hv_eq]
      _ ≤ (M * V₀) * K₀ := by gcongr
      _ = 1 * (M * V₀ * K₀) := by ring
      _ ≤ (1 + (Real.exp 1 * Real.log 2)⁻¹) * (M * V₀ * K₀) := by
        gcongr
        linarith
      _ = (1 + (Real.exp 1 * Real.log 2)⁻¹) * M * V₀ * K₀ := by ring
  · push_neg at hx1
    have hlp_inv : logPlus x⁻¹ = -Real.log x := by
      unfold logPlus
      rw [Real.log_inv, max_eq_right_iff]
      have : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx1.le
      linarith
    rw [hlp_inv] at hlp_le
    have hxe : x * (-Real.log x) ≤ (Real.exp 1)⁻¹ := mul_neg_log_le_exp_inv hx_pos
    have hexp_le : (Real.exp 1)⁻¹ ≤ (Real.exp 1 * Real.log 2)⁻¹ * K₀ := by
      calc (Real.exp 1)⁻¹
        _ = (Real.exp 1 * Real.log 2)⁻¹ * Real.log 2 := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ hlog2_pos.ne', mul_one]
        _ ≤ (Real.exp 1 * Real.log 2)⁻¹ * K₀ :=
          mul_le_mul_of_nonneg_left hK₀_ge hcoeff_nonneg
    calc v * (A + (1 + logPlus (B / v)))
      _ ≤ v * (K₀ + (-Real.log x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hv.le
        dsimp [K₀]
        linarith
      _ = (x * V₀) * (K₀ + (-Real.log x)) := by rw [hv_eq]
      _ = V₀ * (x * K₀ + x * (-Real.log x)) := by ring
      _ ≤ V₀ * (1 * K₀ + (Real.exp 1)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hxe) hV₀.le
        exact mul_le_mul_of_nonneg_right hx1.le hK₀_pos.le
      _ ≤ V₀ * (1 * K₀ + (Real.exp 1 * Real.log 2)⁻¹ * K₀) := by gcongr
      _ = (1 + (Real.exp 1 * Real.log 2)⁻¹) * 1 * V₀ * K₀ := by ring
      _ ≤ (1 + (Real.exp 1 * Real.log 2)⁻¹) * M * V₀ * K₀ := by
        have : 0 ≤ (1 + (Real.exp 1 * Real.log 2)⁻¹) := by positivity
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM this) hV₀.le) hK₀_pos.le

private lemma lem_reduction_aux :
    ∀ (R : ℕ), 1 ≤ R →
      ∀ (Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin R))) [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
        {c₀ : ℝ}, 0 < c₀ →
        (∀ s : Λ₀, (s : EuclideanSpace ℝ (Fin R)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin R))‖) →
        ∀ (b₀ : Λ₀), IsPrimitiveVec Λ₀ b₀ →
        ∀ {D : ℝ}, 1 ≤ D →
        ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ R)
          (ι : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin R))
          (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
          (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
          (b : Λ),
          IsSaturatedSublattice Λ₀ b₀ ι Λ ∧
          ι (b : EuclideanSpace ℝ (Fin k)) = (b₀ : EuclideanSpace ℝ (Fin R)) ∧
          IsPrimitiveVec Λ b ∧
          (∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖) ∧
          (∀ (i : ℕ), 1 ≤ i → i < k →
            ∀ (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
              (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
              [DiscreteTopology Λ'] [IsZLattice ℝ Λ'],
              IsSaturatedSublattice Λ b ι' Λ' →
              D ^ (k - i) * ZLattice.covolume Λ volume < ZLattice.covolume Λ' volume) ∧
          ZLattice.covolume Λ volume / ZLattice.covolume Λ₀ volume ≤ D ^ (R - k) := by
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro hR Λ₀ _ _ c₀ hc₀ hmin b₀ hb₀ D hD
    by_cases hminimal :
        ∀ (i : ℕ), 1 ≤ i → i < R →
          ∀ (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin R))
            (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
            [DiscreteTopology Λ'] [IsZLattice ℝ Λ'],
            IsSaturatedSublattice Λ₀ b₀ ι' Λ' →
            D ^ (R - i) * ZLattice.covolume Λ₀ volume < ZLattice.covolume Λ' volume
    · refine ⟨R, hR, le_rfl, LinearIsometry.id, Λ₀, inferInstance, inferInstance, b₀, ?_, rfl,
        hb₀, hmin, hminimal, ?_⟩
      · exact ⟨fun _ hx => hx, fun _ hx => hx, ⟨(b₀ : EuclideanSpace ℝ (Fin R)), b₀.2, rfl⟩⟩
      · rw [Nat.sub_self, pow_zero, div_self (ZLattice.covolume_ne_zero Λ₀ volume)]
    · push_neg at hminimal
      rcases hminimal with ⟨i, hi1, hiR, ι₁, Λ₁, hdisc₁, hlat₁, hsat₁, hcov₁⟩
      letI : DiscreteTopology Λ₁ := hdisc₁
      letI : IsZLattice ℝ Λ₁ := hlat₁
      rcases hsat₁.2.2 with ⟨b₁_val, hb₁_mem, hb₁_eq⟩
      let b₁ : Λ₁ := ⟨b₁_val, hb₁_mem⟩
      have hmin₁ : ∀ s : Λ₁, (s : EuclideanSpace ℝ (Fin i)) ≠ 0 →
          c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin i))‖ := by
        intro s hs_ne
        have hι_ne : ι₁ (s : EuclideanSpace ℝ (Fin i)) ≠ 0 := fun h0 =>
          hs_ne (ι₁.injective (by simpa using h0))
        have h := hmin ⟨ι₁ (s : EuclideanSpace ℝ (Fin i)), hsat₁.1 _ s.2⟩ hι_ne
        simpa only [ι₁.norm_map] using h
      have hb₁_prim : IsPrimitiveVec Λ₁ b₁ := by
        refine ⟨?_, ?_⟩
        · intro h0
          apply hb₀.1
          rw [← hb₁_eq]
          change ι₁ (b₁ : EuclideanSpace ℝ (Fin i)) = 0
          rw [h0, map_zero]
        · intro n w hnw
          let w₀ : Λ₀ := ⟨ι₁ (w : EuclideanSpace ℝ (Fin i)), hsat₁.1 _ w.2⟩
          apply hb₀.2 n w₀
          ext1
          change n • ι₁ (w : EuclideanSpace ℝ (Fin i)) = (b₀ : EuclideanSpace ℝ (Fin R))
          rw [← map_zsmul]
          change ι₁ ((n • w : Λ₁) : EuclideanSpace ℝ (Fin i)) = _
          rw [hnw]
          exact hb₁_eq
      obtain ⟨k, hk1, hki, ι₂, Λ, hdisc₂, hlat₂, b, hsat₂, hb₂_eq, hb_prim, hmin_Λ, hmin_sub,
          hcov₂⟩ := ih i hiR hi1 Λ₁ hc₀ hmin₁ b₁ hb₁_prim hD
      letI : DiscreteTopology Λ := hdisc₂
      letI : IsZLattice ℝ Λ := hlat₂
      let ι : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin R) := ι₁.comp ι₂
      have hιb : ι (b : EuclideanSpace ℝ (Fin k)) = (b₀ : EuclideanSpace ℝ (Fin R)) := by
        change ι₁ (ι₂ (b : EuclideanSpace ℝ (Fin k))) = _
        rw [hb₂_eq]
        exact hb₁_eq
      refine ⟨k, hk1, hki.trans hiR.le, ι, Λ, hdisc₂, hlat₂, b, ?_, hιb, hb_prim, hmin_Λ,
        hmin_sub, ?_⟩
      · refine ⟨fun x hx => hsat₁.1 _ (hsat₂.1 x hx),
          fun x hx => hsat₂.2.1 x (hsat₁.2.1 (ι₂ x) hx),
          ⟨(b : EuclideanSpace ℝ (Fin k)), b.2, hιb⟩⟩
      · have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
        have hV₀_pos : 0 < ZLattice.covolume Λ₀ volume := ZLattice.covolume_pos Λ₀ volume
        have hV₁_pos : 0 < ZLattice.covolume Λ₁ volume := ZLattice.covolume_pos Λ₁ volume
        have hratio₁ : ZLattice.covolume Λ₁ volume / ZLattice.covolume Λ₀ volume ≤ D ^ (R - i) :=
          (div_le_iff₀ hV₀_pos).mpr hcov₁
        calc ZLattice.covolume Λ volume / ZLattice.covolume Λ₀ volume
          _ = (ZLattice.covolume Λ volume / ZLattice.covolume Λ₁ volume) *
                (ZLattice.covolume Λ₁ volume / ZLattice.covolume Λ₀ volume) := by
            field_simp [hV₀_pos.ne', hV₁_pos.ne']
            try ring
          _ ≤ D ^ (i - k) * D ^ (R - i) :=
            mul_le_mul hcov₂ hratio₁ (by positivity) (by positivity)
          _ = D ^ (i - k + (R - i)) := (pow_add D (i - k) (R - i)).symm
          _ = D ^ (R - k) := by congr 1; omega

/-- **Lemma 2.2 (Codimension-dependent saturated section reduction).**
Given a rank-`R` lattice `Λ₀` with minimum `≥ c₀ > 0`, a primitive vector `b ∈ Λ₀`,
threshold `D ≥ 1`, and `A ≥ log 2`, there exists a saturated sublattice `Λ` of rank `k ∈ [1, R]`
containing `b` satisfying minimality `covol(Λ') > D^(k - i) * covol(Λ)` for all proper saturated
sublattices `Λ' ∋ b` of rank `i < k`, together with the volume-cost inequality (2.1). -/
theorem lem_reduction {R : ℕ} (hR : 1 ≤ R)
    (Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin R))) [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmin : ∀ s : Λ₀, (s : EuclideanSpace ℝ (Fin R)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin R))‖)
    (b₀ : Λ₀) (hb₀ : IsPrimitiveVec Λ₀ b₀)
    {D A : ℝ} (hD : 1 ≤ D) (hA : Real.log 2 ≤ A) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ R)
      (ι : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin R))
      (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
      (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
      (b : Λ),
      IsSaturatedSublattice Λ₀ b₀ ι Λ ∧
      ι (b : EuclideanSpace ℝ (Fin k)) = (b₀ : EuclideanSpace ℝ (Fin R)) ∧
      IsPrimitiveVec Λ b ∧
      (∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖) ∧
      (∀ (i : ℕ), 1 ≤ i → i < k →
        ∀ (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
          (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
          [DiscreteTopology Λ'] [IsZLattice ℝ Λ'],
          IsSaturatedSublattice Λ b ι' Λ' →
          D ^ (k - i) * ZLattice.covolume Λ volume < ZLattice.covolume Λ' volume) ∧
      ZLattice.covolume Λ volume / ZLattice.covolume Λ₀ volume ≤ D ^ (R - k) ∧
      ZLattice.covolume Λ volume *
          (A + (1 + logPlus (‖(b : EuclideanSpace ℝ (Fin k))‖ / ZLattice.covolume Λ volume))) ≤
        (1 + (Real.exp 1 * Real.log 2)⁻¹) * D ^ (R - k) * ZLattice.covolume Λ₀ volume *
          (A + (1 + logPlus (‖(b₀ : EuclideanSpace ℝ (Fin R))‖ / ZLattice.covolume Λ₀ volume))) := by
  obtain ⟨k, hk1, hkR, ι, Λ, hdisc, hlat, b, hsat, hιb, hb_prim, hmin_Λ, hmin_sub, hratio⟩ :=
    lem_reduction_aux R hR Λ₀ hc₀ hmin b₀ hb₀ hD
  letI : DiscreteTopology Λ := hdisc
  letI : IsZLattice ℝ Λ := hlat
  refine ⟨k, hk1, hkR, ι, Λ, hdisc, hlat, b, hsat, hιb, hb_prim, hmin_Λ, hmin_sub, hratio, ?_⟩
  have hnorm_eq : ‖(b : EuclideanSpace ℝ (Fin k))‖ = ‖(b₀ : EuclideanSpace ℝ (Fin R))‖ := by
    rw [← hιb, ι.norm_map]
  rw [hnorm_eq]
  exact volume_cost_bound
    (ZLattice.covolume_pos Λ volume)
    (ZLattice.covolume_pos Λ₀ volume)
    (norm_pos_iff.mpr hb₀.1)
    (one_le_pow₀ hD)
    hratio
    hA

end Lemma22

section Lemma23

private noncomputable def zlatticeBasis {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    Module.Basis (Fin n) ℤ L :=
  (Module.Free.chooseBasis ℤ L).reindex
    (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L,
        finrank_euclideanSpace_fin, Fintype.card_fin]))

private lemma covolume_eq_abs_det_orthonormal {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin n) ℤ L) (ob : OrthonormalBasis (Fin n) ℝ E) :
    ZLattice.covolume L volume =
      |(Matrix.of fun i j : Fin n => inner ℝ (ob i) (b j : E)).det| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b ob.toBasis]
  have hvol1 : volume.real (ZSpan.fundamentalDomain ob.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped ob.toBasis volume)]
    simp [measureReal_def, OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped ob]
  rw [hvol1, mul_one, Module.Basis.det_apply]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

private lemma det_cons_row_zero {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h0 : ∀ j : Fin m, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin m, (-1 : ℝ) ^ (j.succ : ℕ) * A 0 j.succ *
      (A.submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [h0 j]
  rw [hrest, add_zero]
  simp [Fin.succAbove_zero]

private lemma det_cons_col_zero {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h0 : ∀ i : Fin m, A i.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [← Matrix.det_transpose, det_cons_row_zero A.transpose (fun i => h0 i)]
  rw [Matrix.transpose_apply, ← Matrix.transpose_submatrix, Matrix.det_transpose]

private lemma exists_orthonormal_first {m k : ℕ} (hmk : m + 1 = k)
    (u : EuclideanSpace ℝ (Fin k)) (hu : u ≠ 0) :
    ∃ ob : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin k)),
      ob 0 = ‖u‖⁻¹ • u := by
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin k) := fun _ => ‖u‖⁻¹ • u
  let s : Set (Fin (m + 1)) := {0}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun _ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij =>
      False.elim (hij (Subtype.ext (hi.trans hj.symm)))⟩
    simp [s, v, Set.domRestrict, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Fintype.card (Fin (m + 1)) := by
    simp [hmk]
  obtain ⟨ob, hob⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨ob, hob 0 (Set.mem_singleton 0)⟩

private noncomputable def projPerp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) :
    E →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (fun j : Fin m => ob.repr x j.succ)
  map_add' x y := by ext j; simp
  map_smul' r x := by ext j; simp

private lemma projPerp_apply {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) (x : E) (j : Fin m) :
    projPerp ob x j = inner ℝ (ob j.succ) x := by
  change ob.repr x j.succ = _
  rw [OrthonormalBasis.repr_apply_apply]

private lemma norm_projPerp_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) (x : E) :
    ‖projPerp ob x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← ob.repr.norm_map x,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have : 0 ≤ (ob.repr x 0) ^ 2 := sq_nonneg _
  dsimp [projPerp]
  linarith

private noncomputable def consZeroLinear (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y := WithLp.toLp 2 (@Fin.cons m (fun _ => ℝ) 0 y.ofLp)
  map_add' y₁ y₂ := by
    ext p
    cases p using Fin.cases <;> simp
  map_smul' r y := by
    ext p
    cases p using Fin.cases <;> simp

private noncomputable def consZeroIsometry (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toLinearMap := consZeroLinear m
  norm_map' y := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [consZeroLinear]

private noncomputable def embedPerp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] E :=
  ob.repr.symm.toLinearIsometry.comp (consZeroIsometry m)

private lemma projPerp_embedPerp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) (y : EuclideanSpace ℝ (Fin m)) :
    projPerp ob (embedPerp ob y) = y := by
  ext j
  change ob.repr (embedPerp ob y) j.succ = y j
  dsimp [embedPerp]
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma decomp_ob_zero_embedPerp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) (x : E) :
    x = (ob.repr x 0) • ob 0 + embedPerp ob (projPerp ob x) := by
  have h : ob.repr x = ob.repr ((ob.repr x 0) • ob 0 + embedPerp ob (projPerp ob x)) := by
    ext p
    rw [map_add, map_smul, ob.repr_self]
    dsimp [embedPerp]
    rw [LinearIsometryEquiv.apply_symm_apply]
    cases p using Fin.cases with
    | zero =>
      simp [consZeroIsometry, consZeroLinear, PiLp.single_apply]
    | succ j =>
      have hne : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
      simp [consZeroIsometry, consZeroLinear, PiLp.single_apply, hne, projPerp]
  exact ob.repr.injective h

private lemma inner_embedPerp_left {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) (y : EuclideanSpace ℝ (Fin m)) (x : E) :
    inner ℝ (embedPerp ob y) x = inner ℝ y (projPerp ob x) := by
  rw [← ob.repr.inner_map_map (embedPerp ob y) x]
  dsimp [embedPerp]
  rw [LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [consZeroIsometry, consZeroLinear, projPerp]

private lemma projPerp_eq_zero_of_ob_zero {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) {u : E} (hu : u ≠ 0)
    (hob0 : ob 0 = ‖u‖⁻¹ • u) :
    projPerp ob u = 0 := by
  have hu_eq : u = ‖u‖ • ob 0 := by
    rw [hob0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  ext j
  rw [projPerp_apply, hu_eq, real_inner_smul_right,
    ob.orthonormal.2 (Fin.succ_ne_zero j), mul_zero]
  rfl

private lemma inner_ob_zero_self {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ob : OrthonormalBasis (Fin (m + 1)) ℝ E) {u : E} (hu : u ≠ 0)
    (hob0 : ob 0 = ‖u‖⁻¹ • u) :
    inner ℝ (ob 0) u = ‖u‖ := by
  rw [hob0, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul]

private lemma exists_primitive_divisor {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : L) (hv : (v : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    ∃ (u₀ : L) (d : ℕ),
      1 ≤ d ∧
      v = (d : ℤ) • u₀ ∧
      IsPrimitiveVec L u₀ ∧
      ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖ := by
  let bL := zlatticeBasis L
  let c : Fin n → ℤ := fun i => bL.repr v i
  let d : ℕ := Finset.univ.gcd fun i : Fin n => (c i).natAbs
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hall : ∀ i : Fin n, c i = 0 := fun i => by
      have h0 := (Finset.gcd_eq_zero_iff.mp hd0) i (Finset.mem_univ i)
      exact Int.natAbs_eq_zero.mp h0
    apply hv
    have hv_zero : v = 0 := by
      rw [← bL.sum_repr v]
      exact Finset.sum_eq_zero fun i _ => by change c i • bL i = 0; rw [hall i, zero_smul]
    simp [hv_zero]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd_ne
  have hdvd : ∀ i : Fin n, (d : ℤ) ∣ c i := fun i =>
    Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let c₀ : Fin n → ℤ := fun i => c i / (d : ℤ)
  have hc_eq : ∀ i : Fin n, (d : ℤ) * c₀ i = c i := fun i =>
    Int.mul_ediv_cancel' (hdvd i)
  let u₀ : L := ∑ i : Fin n, c₀ i • bL i
  have hv_eq : v = (d : ℤ) • u₀ := by
    conv_lhs => rw [← bL.sum_repr v]
    dsimp [u₀]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul, hc_eq i]
  have hu₀_ne : (u₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h0
    apply hv
    have : (v : EuclideanSpace ℝ (Fin n)) = (d : ℤ) • (u₀ : EuclideanSpace ℝ (Fin n)) := by
      exact_mod_cast congrArg Subtype.val hv_eq
    rw [this, h0, smul_zero]
  have hu₀_repr : ∀ i : Fin n, bL.repr u₀ i = c₀ i := fun i => by
    dsimp [u₀]
    rw [map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_apply, hji]
    · simp
  have hu₀_prim : IsPrimitiveVec L u₀ := by
    refine ⟨hu₀_ne, ?_⟩
    intro m w hmw
    have hm_dvd : m.natAbs * d ∣ d := by
      refine Finset.dvd_gcd fun i _ => ?_
      have hcoord : m * bL.repr w i = c₀ i := by
        rw [← hu₀_repr i, ← hmw, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hmul : (m * (d : ℤ)) * bL.repr w i = c i := by
        calc (m * (d : ℤ)) * bL.repr w i
          _ = (d : ℤ) * (m * bL.repr w i) := by ring
          _ = (d : ℤ) * c₀ i := by rw [hcoord]
          _ = c i := hc_eq i
      have h1 : ((m * (d : ℤ)) * bL.repr w i).natAbs = (c i).natAbs :=
        congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact ⟨(bL.repr w i).natAbs, h1.symm⟩
    have hm1 : m.natAbs ∣ 1 := by
      refine Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < d) ?_
      simpa using hm_dvd
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hm1)
  have hnorm : ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ ≤ ‖(v : EuclideanSpace ℝ (Fin n))‖ := by
    have hv_coe : (v : EuclideanSpace ℝ (Fin n)) = ((d : ℤ) : ℝ) • (u₀ : EuclideanSpace ℝ (Fin n)) := by
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact congrArg Subtype.val hv_eq
    rw [hv_coe, norm_smul, Real.norm_eq_abs, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg d)]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    calc ‖(u₀ : EuclideanSpace ℝ (Fin n))‖
      _ = 1 * ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ := (one_mul _).symm
      _ ≤ (d : ℝ) * ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ :=
        mul_le_mul_of_nonneg_right hd_ge1 (norm_nonneg _)
  exact ⟨u₀, d, hd1, hv_eq, hu₀_prim, hnorm⟩

private lemma primitive_extend_basis {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : L) (hb : IsPrimitiveVec L b) :
    ∃ e : Module.Basis (Fin n) ℤ L, e ⟨0, by omega⟩ = b := by
  classical
  let bL := zlatticeBasis L
  let N : Submodule ℤ L := Submodule.span ℤ ({b} : Set L)
  let ⟨r, snf⟩ := N.smithNormalForm bL
  let map1 : (Fin 1 → ℤ) →ₗ[ℤ] N :=
    { toFun := fun c => ⟨c 0 • b, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)⟩
      map_add' := fun c₁ c₂ => by ext1; simp [add_smul]
      map_smul' := fun m c => by ext1; simp [mul_smul] }
  have hmap1_bij : Function.Bijective map1 := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ h12
      ext i
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0]
      have hval : ((c₁ 0 - c₂ 0 : ℤ) : ℝ) • (b : EuclideanSpace ℝ (Fin n)) = 0 := by
        have heq : c₁ 0 • (b : EuclideanSpace ℝ (Fin n)) =
            c₂ 0 • (b : EuclideanSpace ℝ (Fin n)) :=
          congrArg (fun x : N => (x.1 : EuclideanSpace ℝ (Fin n))) h12
        rw [Int.cast_sub, sub_smul, Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ,
          heq, sub_self]
      rcases smul_eq_zero.mp hval with h0 | hb0
      · have : c₁ 0 - c₂ 0 = 0 := by exact_mod_cast h0
        omega
      · exact False.elim (hb.1 hb0)
    · intro y
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
      exact ⟨fun _ => c, Subtype.ext hc⟩
  let bN1 : Module.Basis (Fin 1) ℤ N :=
    Module.Basis.ofEquivFun (LinearEquiv.ofBijective map1 hmap1_bij).symm
  have hr1 : r = 1 := by
    have h1 := Module.finrank_eq_card_basis snf.bN
    have h2 := Module.finrank_eq_card_basis bN1
    simpa using h1.symm.trans h2
  subst hr1
  let b_N : N := ⟨b, Submodule.mem_span_singleton_self b⟩
  have hbN_eq : b_N = (snf.bN.repr b_N 0) • snf.bN 0 := by
    conv_lhs => rw [← snf.bN.sum_repr b_N, Fin.sum_univ_one]
  let u : ℤ := snf.bN.repr b_N 0 * snf.a 0
  have hb_smul : u • snf.bM (snf.f 0) = b := by
    dsimp [u]
    rw [mul_smul, ← snf.snf 0]
    exact (congrArg Subtype.val hbN_eq).symm
  have hu : IsUnit u := hb.2 u (snf.bM (snf.f 0)) hb_smul
  let w : Fin n → ℤ := fun j => if j = snf.f 0 then u else 1
  have hw : ∀ j : Fin n, IsUnit (w j) := fun j => by
    dsimp [w]
    split_ifs
    · exact hu
    · exact isUnit_one
  let i0 : Fin n := ⟨0, by omega⟩
  let e : Module.Basis (Fin n) ℤ L :=
    (snf.bM.isUnitSMul hw).reindex (Equiv.swap i0 (snf.f 0))
  refine ⟨e, ?_⟩
  change e i0 = b
  simp [e, Module.Basis.reindex_apply, Module.Basis.isUnitSMul_apply, w, hb_smul]

private noncomputable def rieszVec {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r : Fin m => f (EuclideanSpace.basisFun (Fin m) ℝ r))

private lemma inner_rieszVec {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (rieszVec f) x = f x := by
  have hx : x = ∑ r : Fin m, x r • EuclideanSpace.basisFun (Fin m) ℝ r :=
    ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x).symm
  conv_rhs => rw [hx, map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp [rieszVec]
  rw [map_smul, smul_eq_mul]
  simp [mul_comm]

private lemma exists_short_zbasis :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
        {lam : ℝ} (_ : 0 ≤ lam)
        (v : Fin m → EuclideanSpace ℝ (Fin m)),
        LinearIndependent ℝ v → (∀ i, v i ∈ Γ) → (∀ i, ‖v i‖ ≤ lam) →
        ∃ ub : Module.Basis (Fin m) ℤ Γ,
          ∀ i : Fin m, ‖(ub i : EuclideanSpace ℝ (Fin m))‖ ≤ (m : ℝ) * lam := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m' ih =>
    intro _ Γ _ _ lam hlam v hv_li hv_mem hv_norm
    rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
    · let ub := zlatticeBasis Γ
      refine ⟨ub, fun i => ?_⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0]
      let v₀ : Γ := ⟨v 0, hv_mem 0⟩
      have hv₀_eq : v₀ = (ub.repr v₀ 0) • ub 0 := by
        conv_lhs => rw [← ub.sum_repr v₀]
        refine Finset.sum_eq_single 0 (fun j _ hj => ?_) (by simp)
        exact False.elim (hj (Fin.ext (by omega)))
      have hv₀_coe : v 0 = ((ub.repr v₀ 0 : ℤ) : ℝ) • (ub 0 : EuclideanSpace ℝ (Fin 1)) := by
        rw [Int.cast_smul_eq_zsmul ℝ]
        exact congrArg Subtype.val hv₀_eq
      have hc_ne : ub.repr v₀ 0 ≠ 0 := by
        intro hc0
        apply hv_li.ne_zero 0
        rw [hv₀_coe, hc0]
        simp
      have hc_abs : (1 : ℝ) ≤ |((ub.repr v₀ 0 : ℤ) : ℝ)| := by
        have : 1 ≤ (ub.repr v₀ 0).natAbs :=
          Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hc_ne)
        have hcast : ((ub.repr v₀ 0).natAbs : ℝ) = |((ub.repr v₀ 0 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← hcast]
        exact_mod_cast this
      calc ‖(ub 0 : EuclideanSpace ℝ (Fin 1))‖
        _ = 1 * ‖(ub 0 : EuclideanSpace ℝ (Fin 1))‖ := (one_mul _).symm
        _ ≤ |((ub.repr v₀ 0 : ℤ) : ℝ)| * ‖(ub 0 : EuclideanSpace ℝ (Fin 1))‖ :=
          mul_le_mul_of_nonneg_right hc_abs (norm_nonneg _)
        _ = ‖v 0‖ := by rw [hv₀_coe, norm_smul, Real.norm_eq_abs]
        _ ≤ ((0 + 1 : ℕ) : ℝ) * lam := by simpa using hv_norm 0
    · classical
      have hm' : 1 ≤ m' := hm'_pos
      haveI : Nonempty (Fin m') := ⟨⟨0, by omega⟩⟩
      let v₀ : Γ := ⟨v 0, hv_mem 0⟩
      obtain ⟨u₀, d, hd1, hv₀_eq, hu₀_prim, hu₀_le_v0⟩ :=
        exists_primitive_divisor (by omega) Γ v₀ (hv_li.ne_zero 0)
      have hu₀_norm : ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖ ≤ lam :=
        hu₀_le_v0.trans (hv_norm 0)
      obtain ⟨g, hg0⟩ := primitive_extend_basis (by omega) Γ u₀ hu₀_prim
      change g 0 = u₀ at hg0
      obtain ⟨ob, hob0⟩ :=
        exists_orthonormal_first rfl (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) hu₀_prim.1
      let w : Fin m' → EuclideanSpace ℝ (Fin m') :=
        fun j => projPerp ob (g j.succ : EuclideanSpace ℝ (Fin (m' + 1)))
      have hcov_Γ := covolume_eq_abs_det_orthonormal Γ g ob
      let A_mat : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
        Matrix.of fun i j => inner ℝ (ob i) (g j : EuclideanSpace ℝ (Fin (m' + 1)))
      have hcol0 : ∀ i : Fin m', A_mat i.succ 0 = 0 := fun i => by
        dsimp [A_mat]
        rw [hg0, ← projPerp_apply, projPerp_eq_zero_of_ob_zero ob hu₀_prim.1 hob0]
        rfl
      have hA00 : A_mat 0 0 = ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖ := by
        dsimp [A_mat]
        rw [hg0]
        exact inner_ob_zero_self ob hu₀_prim.1 hob0
      let M_sub : Matrix (Fin m') (Fin m') ℝ := A_mat.submatrix Fin.succ Fin.succ
      have hdet_A : A_mat.det = ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖ * M_sub.det := by
        rw [det_cons_col_zero A_mat hcol0, hA00]
      have hM_sub_ne : M_sub.det ≠ 0 := by
        intro h0
        have hcov0 : ZLattice.covolume Γ volume = 0 := by
          rw [hcov_Γ]
          change |A_mat.det| = 0
          rw [hdet_A, h0, mul_zero, abs_zero]
        exact ZLattice.covolume_ne_zero Γ volume hcov0
      have hw_li : LinearIndependent ℝ w := by
        have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hM_sub_ne
        have hcol_eq : (WithLp.linearEquiv 2 ℝ (Fin m' → ℝ)).symm ∘ M_sub.col = w := by
          ext j i
          change A_mat i.succ j.succ =
            projPerp ob (g j.succ : EuclideanSpace ℝ (Fin (m' + 1))) i
          dsimp [A_mat]
          rw [projPerp_apply]
        rw [← hcol_eq]
        exact hcols.map' (WithLp.linearEquiv 2 ℝ (Fin m' → ℝ)).symm.toLinearMap
          (LinearEquiv.ker _)
      let bw : Module.Basis (Fin m') ℝ (EuclideanSpace ℝ (Fin m')) :=
        basisOfLinearIndependentOfCardEqFinrank hw_li (by simp)
      have hbw_apply : ∀ j : Fin m', bw j = w j := fun j => by
        simp [bw, coe_basisOfLinearIndependentOfCardEqFinrank]
      let Γ' : Submodule ℤ (EuclideanSpace ℝ (Fin m')) := Submodule.span ℤ (Set.range bw)
      letI : DiscreteTopology Γ' :=
        inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range bw)))
      letI : IsZLattice ℝ Γ' :=
        inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range bw)))
      let bw_Z : Module.Basis (Fin m') ℤ Γ' := bw.restrictScalars ℤ
      have hproj_mem : ∀ s : Γ, projPerp ob (s : EuclideanSpace ℝ (Fin (m' + 1))) ∈ Γ' := by
        intro s
        have hs_sum : (s : EuclideanSpace ℝ (Fin (m' + 1))) =
            (g.repr s 0) • (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) +
              ∑ j : Fin m', (g.repr s j.succ) • (g j.succ : EuclideanSpace ℝ (Fin (m' + 1))) := by
          have := congrArg Subtype.val (g.sum_repr s)
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at this
          rw [← this, Fin.sum_univ_succ, hg0]
        rw [hs_sum, map_add, map_zsmul,
          projPerp_eq_zero_of_ob_zero ob hu₀_prim.1 hob0, smul_zero, zero_add, map_sum]
        refine Γ'.sum_mem fun j _ => ?_
        rw [map_zsmul]
        refine Γ'.smul_mem _ ?_
        change w j ∈ Γ'
        rw [← hbw_apply j]
        exact Submodule.subset_span (Set.mem_range_self j)
      let v' : Fin m' → EuclideanSpace ℝ (Fin m') := fun j => projPerp ob (v j.succ)
      have hv'_mem : ∀ j : Fin m', v' j ∈ Γ' := fun j => hproj_mem ⟨v j.succ, hv_mem j.succ⟩
      have hv'_norm : ∀ j : Fin m', ‖v' j‖ ≤ lam := fun j =>
        (norm_projPerp_le ob (v j.succ)).trans (hv_norm j.succ)
      have hv'_li : LinearIndependent ℝ v' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hproj0 : projPerp ob (∑ j : Fin m', c j • v j.succ) = 0 := by
          rw [map_sum]
          simpa [v', map_smul] using hc
        let x := ∑ j : Fin m', c j • v j.succ
        have hx_decomp := decomp_ob_zero_embedPerp ob x
        rw [hproj0, (embedPerp ob).map_zero, add_zero, hob0, smul_smul] at hx_decomp
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hv0_coe : v 0 = (d : ℝ) • (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) := by
          have h := congrArg Subtype.val hv₀_eq
          rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at h
          exact h
        have hu0_v0 : (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) = (d : ℝ)⁻¹ • v 0 := by
          rw [hv0_coe, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
        let α : ℝ := (ob.repr x 0 * ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖⁻¹) * (d : ℝ)⁻¹
        have hx_eq : x = α • v 0 := by
          calc x = (ob.repr x 0 * ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖⁻¹) •
                (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) := hx_decomp
            _ = (ob.repr x 0 * ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖⁻¹) • ((d : ℝ)⁻¹ • v 0) := by
              rw [hu0_v0]
            _ = α • v 0 := by rw [smul_smul]
        let c_ext : Fin (m' + 1) → ℝ := Fin.cons (-α) c
        have hrel : ∑ p : Fin (m' + 1), c_ext p • v p = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [c_ext, Fin.cons_zero, Fin.cons_succ, neg_smul]
          change -(α • v 0) + x = 0
          rw [hx_eq]
          abel
        intro j
        exact Fintype.linearIndependent_iff.mp hv_li c_ext hrel j.succ
      obtain ⟨wb, hwb_norm⟩ := ih hm' Γ' hlam v' hv'_li hv'_mem hv'_norm
      let s_tilde : Fin m' → Γ := fun j => ∑ r : Fin m', (bw_Z.repr (wb j) r) • g r.succ
      have hs_tilde_proj : ∀ j : Fin m',
          projPerp ob (s_tilde j : EuclideanSpace ℝ (Fin (m' + 1))) =
            (wb j : EuclideanSpace ℝ (Fin m')) := by
        intro j
        dsimp [s_tilde]
        rw [Submodule.coe_sum, map_sum]
        have hwb_eq := congrArg Subtype.val (bw_Z.sum_repr (wb j))
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hwb_eq
        rw [← hwb_eq]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Submodule.coe_smul_of_tower, map_zsmul]
        congr 1
        change w r = (bw.restrictScalars ℤ r : EuclideanSpace ℝ (Fin m'))
        rw [Module.Basis.restrictScalars_apply, hbw_apply r]
      let B_u : ℝ := ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖
      have hBu_pos : 0 < B_u := norm_pos_iff.mpr hu₀_prim.1
      let q : Fin m' → ℤ := fun j =>
        ⌊ob.repr (s_tilde j : EuclideanSpace ℝ (Fin (m' + 1))) 0 / B_u + 1 / 2⌋
      let u_tail : Fin m' → Γ := fun j => s_tilde j - q j • u₀
      have hu_tail_proj : ∀ j : Fin m',
          projPerp ob (u_tail j : EuclideanSpace ℝ (Fin (m' + 1))) =
            (wb j : EuclideanSpace ℝ (Fin m')) := by
        intro j
        simp only [u_tail, Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_zsmul,
          projPerp_eq_zero_of_ob_zero ob hu₀_prim.1 hob0, smul_zero, sub_zero, hs_tilde_proj j]
      have hu_tail_norm : ∀ j : Fin m',
          ‖(u_tail j : EuclideanSpace ℝ (Fin (m' + 1)))‖ ≤ ((m' + 1 : ℕ) : ℝ) * lam := by
        intro j
        have hdecomp :=
          decomp_ob_zero_embedPerp ob (u_tail j : EuclideanSpace ℝ (Fin (m' + 1)))
        rw [hu_tail_proj j] at hdecomp
        have hob_u0 : ob.repr (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) 0 = B_u := by
          rw [OrthonormalBasis.repr_apply_apply]
          exact inner_ob_zero_self ob hu₀_prim.1 hob0
        let t := ob.repr (s_tilde j : EuclideanSpace ℝ (Fin (m' + 1))) 0
        have hcoord0 :
            ob.repr (u_tail j : EuclideanSpace ℝ (Fin (m' + 1))) 0 =
              B_u * (t / B_u - (q j : ℝ)) := by
          simp only [u_tail, t, Submodule.coe_sub, Submodule.coe_smul_of_tower,
            ← Int.cast_smul_eq_zsmul ℝ, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
            hob_u0, smul_eq_mul]
          rw [mul_sub, mul_div_cancel₀ _ hBu_pos.ne', mul_comm B_u]
        have hround : |t / B_u - (q j : ℝ)| ≤ 1 / 2 := by
          dsimp [q, t]
          have h1 :=
            Int.floor_le (ob.repr (s_tilde j : EuclideanSpace ℝ (Fin (m' + 1))) 0 / B_u + 1 / 2)
          have h2 :=
            Int.lt_floor_add_one
              (ob.repr (s_tilde j : EuclideanSpace ℝ (Fin (m' + 1))) 0 / B_u + 1 / 2)
          rw [abs_le]
          constructor <;> linarith
        have h0_le : |ob.repr (u_tail j : EuclideanSpace ℝ (Fin (m' + 1))) 0| ≤ lam := by
          rw [hcoord0, abs_mul, abs_of_pos hBu_pos]
          calc B_u * |t / B_u - (q j : ℝ)|
            _ ≤ lam * (1 / 2) := mul_le_mul hu₀_norm hround (abs_nonneg _) hlam
            _ ≤ lam := by linarith
        rw [hdecomp]
        calc ‖(ob.repr (u_tail j : EuclideanSpace ℝ (Fin (m' + 1))) 0) • ob 0 +
                embedPerp ob (wb j : EuclideanSpace ℝ (Fin m'))‖
          _ ≤ ‖(ob.repr (u_tail j : EuclideanSpace ℝ (Fin (m' + 1))) 0) • ob 0‖ +
                ‖embedPerp ob (wb j : EuclideanSpace ℝ (Fin m'))‖ :=
            norm_add_le _ _
          _ = |ob.repr (u_tail j : EuclideanSpace ℝ (Fin (m' + 1))) 0| +
                ‖(wb j : EuclideanSpace ℝ (Fin m'))‖ := by
            rw [norm_smul, Real.norm_eq_abs, ob.orthonormal.1 0, mul_one,
              (embedPerp ob).norm_map]
          _ ≤ lam + (m' : ℝ) * lam := add_le_add h0_le (hwb_norm j)
          _ = ((m' + 1 : ℕ) : ℝ) * lam := by push_cast; ring
      let u_vec : Fin (m' + 1) → Γ := Fin.cons u₀ u_tail
      let L_map : (Fin (m' + 1) → ℤ) →ₗ[ℤ] Γ :=
        { toFun := fun c => ∑ p : Fin (m' + 1), c p • u_vec p
          map_add' := fun c₁ c₂ => by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
      have hL_bij : Function.Bijective L_map := by
        refine ⟨?_, ?_⟩
        · intro c₁ c₂ h12
          have h0 : L_map (c₁ - c₂) = 0 := by rw [map_sub, sub_eq_zero]; exact h12
          let d_c := c₁ - c₂
          have hproj0 : ∑ j : Fin m', d_c j.succ • wb j = 0 := by
            apply Subtype.coe_injective
            have hval :=
              congrArg (fun s : Γ => projPerp ob (s : EuclideanSpace ℝ (Fin (m' + 1)))) h0
            dsimp [L_map, u_vec] at hval
            rw [Fin.sum_univ_succ, Fin.cons_zero, Submodule.coe_add, Submodule.coe_smul_of_tower,
              Submodule.coe_sum, map_add, map_zsmul,
              projPerp_eq_zero_of_ob_zero ob hu₀_prim.1 hob0,
              smul_zero, zero_add, map_sum] at hval
            simp only [Fin.cons_succ, Submodule.coe_smul_of_tower, map_zsmul,
              hu_tail_proj] at hval
            simpa [d_c, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
          have htail0 : ∀ j : Fin m', d_c j.succ = 0 :=
            Fintype.linearIndependent_iff.mp wb.linearIndependent (fun j => d_c j.succ) hproj0
          have hc0_zero : d_c 0 = 0 := by
            dsimp [L_map, u_vec] at h0
            rw [Fin.sum_univ_succ] at h0
            simp only [Fin.cons_zero, Fin.cons_succ] at h0
            change d_c 0 • u₀ + ∑ j : Fin m', d_c j.succ • u_tail j = 0 at h0
            have hsum0 : ∑ j : Fin m', d_c j.succ • u_tail j = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [htail0 j, zero_smul]
            rw [hsum0, add_zero] at h0
            have hcoe : ((d_c 0 : ℤ) : ℝ) • (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) = 0 := by
              rw [Int.cast_smul_eq_zsmul ℝ]
              exact congrArg Subtype.val h0
            rcases smul_eq_zero.mp hcoe with hz | hu0
            · exact_mod_cast hz
            · exact False.elim (hu₀_prim.1 hu0)
          ext p
          have hdp : d_c p = 0 := by
            cases p using Fin.cases with
            | zero => exact hc0_zero
            | succ j => exact htail0 j
          dsimp [d_c] at hdp
          omega
        · intro s
          let y : Γ' := ⟨projPerp ob (s : EuclideanSpace ℝ (Fin (m' + 1))), hproj_mem s⟩
          let a : Fin m' → ℤ := fun j => wb.repr y j
          let s' : Γ := s - ∑ j : Fin m', a j • u_tail j
          have hs'_proj : projPerp ob (s' : EuclideanSpace ℝ (Fin (m' + 1))) = 0 := by
            simp only [s', Submodule.coe_sub, map_sub, Submodule.coe_sum, map_sum,
              Submodule.coe_smul_of_tower, map_zsmul, hu_tail_proj]
            have hy := congrArg Subtype.val (wb.sum_repr y)
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hy
            dsimp [a, y] at hy ⊢
            rw [hy, sub_self]
          have hs'_sum : (s' : EuclideanSpace ℝ (Fin (m' + 1))) =
              (g.repr s' 0) • (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) +
                ∑ r : Fin m',
                  (g.repr s' r.succ) • (g r.succ : EuclideanSpace ℝ (Fin (m' + 1))) := by
            have := congrArg Subtype.val (g.sum_repr s')
            simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at this
            rw [← this, Fin.sum_univ_succ, hg0]
          have hgr0 : ∀ r : Fin m', g.repr s' r.succ = 0 := by
            have hp := congrArg (projPerp ob) hs'_sum
            rw [hs'_proj, map_add, map_zsmul,
              projPerp_eq_zero_of_ob_zero ob hu₀_prim.1 hob0, smul_zero, zero_add, map_sum] at hp
            have hp' : ∑ r : Fin m', ((g.repr s' r.succ : ℤ) : ℝ) • bw r = 0 := by
              simpa [map_zsmul, Int.cast_smul_eq_zsmul ℝ, hbw_apply] using hp.symm
            intro r
            have := Fintype.linearIndependent_iff.mp bw.linearIndependent _ hp' r
            exact_mod_cast this
          have hs'_eq : s' = (g.repr s' 0) • u₀ := by
            conv_lhs => rw [← g.sum_repr s', Fin.sum_univ_succ, hg0]
            have : ∑ r : Fin m', (g.repr s' r.succ) • g r.succ = 0 :=
              Finset.sum_eq_zero fun r _ => by rw [hgr0 r, zero_smul]
            rw [this, add_zero]
          refine ⟨Fin.cons (g.repr s' 0) a, ?_⟩
          dsimp [L_map, u_vec]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← hs'_eq]
          dsimp [s']
          abel
      let ub : Module.Basis (Fin (m' + 1)) ℤ Γ :=
        Module.Basis.ofEquivFun (LinearEquiv.ofBijective L_map hL_bij).symm
      refine ⟨ub, fun p => ?_⟩
      have hub_eq : ub p = u_vec p := by
        rw [show (ub : Fin (m' + 1) → Γ) = _ from Module.Basis.coe_ofEquivFun _]
        change L_map (Pi.single p 1) = u_vec p
        dsimp [L_map]
        rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hrp
          simp [Pi.single_apply, hrp]
        · simp
      rw [hub_eq]
      cases p using Fin.cases with
      | zero =>
        dsimp [u_vec]
        calc ‖(u₀ : EuclideanSpace ℝ (Fin (m' + 1)))‖
          _ ≤ 1 * lam := by linarith
          _ ≤ ((m' + 1 : ℕ) : ℝ) * lam := by
            refine mul_le_mul_of_nonneg_right ?_ hlam
            exact_mod_cast (by omega : 1 ≤ m' + 1)
      | succ j =>
        exact hu_tail_norm j

/-- **Lemma 2.3 (Integral quotient coordinates).**
For a rank-`k` (`k ≥ 2`) lattice `Λ` containing a primitive vector `b` such that every proper
saturated rank-`(k-1)` sublattice containing `b` has covolume `> covol(Λ)`, there exists a
surjective homomorphism `y : Λ →+ (Fin (k - 1) → ℤ)` with `ker y = ℤ b` and
`|y_j(s)| ≤ k * (√k)^(k-1) * (‖b‖ / covol(Λ)) * ‖s‖`. -/
theorem lem_quotient {k : ℕ} (hk : 2 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b)
    (hmin_sub : ∀ (ι' : EuclideanSpace ℝ (Fin (k - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin (k - 1))))
      [DiscreteTopology Λ'] [IsZLattice ℝ Λ'],
      IsSaturatedSublattice Λ b ι' Λ' →
      ZLattice.covolume Λ volume < ZLattice.covolume Λ' volume) :
    ∃ y : Λ →+ (Fin (k - 1) → ℤ),
      Function.Surjective y ∧
      (∀ s : Λ, y s = 0 ↔ ∃ m : ℤ, s = m • b) ∧
      (∀ (s : Λ) (j : Fin (k - 1)),
        |(y s j : ℝ)| ≤
          (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) *
            (‖(b : EuclideanSpace ℝ (Fin k))‖ / ZLattice.covolume Λ volume) *
            ‖(s : EuclideanSpace ℝ (Fin k))‖) := by
  classical
  let m : ℕ := k - 1
  have hm : 1 ≤ m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hmk : m + 1 = k := Nat.sub_add_cancel (by omega)
  let B : ℝ := ‖(b : EuclideanSpace ℝ (Fin k))‖
  have hB_pos : 0 < B := norm_pos_iff.mpr hb.1
  have hv_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  obtain ⟨e_k, he_k0⟩ := primitive_extend_basis (by omega) Λ b hb
  let e : Module.Basis (Fin (m + 1)) ℤ Λ := e_k.reindex (finCongr hmk.symm)
  have he0 : e 0 = b := by
    dsimp [e]
    rw [Module.Basis.reindex_apply]
    exact he_k0
  obtain ⟨ob, hob0⟩ := exists_orthonormal_first hmk (b : EuclideanSpace ℝ (Fin k)) hb.1
  let w : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun j => projPerp ob (e j.succ : EuclideanSpace ℝ (Fin k))
  let A_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j => inner ℝ (ob i) (e j : EuclideanSpace ℝ (Fin k))
  have hcov_Λ : ZLattice.covolume Λ volume = |A_mat.det| :=
    covolume_eq_abs_det_orthonormal Λ e ob
  have hcol0 : ∀ i : Fin m, A_mat i.succ 0 = 0 := fun i => by
    dsimp [A_mat]
    rw [he0, ← projPerp_apply, projPerp_eq_zero_of_ob_zero ob hb.1 hob0]
    rfl
  have hA00 : A_mat 0 0 = B := by
    dsimp [A_mat, B]
    rw [he0]
    exact inner_ob_zero_self ob hb.1 hob0
  let M_perp : Matrix (Fin m) (Fin m) ℝ := A_mat.submatrix Fin.succ Fin.succ
  have hdet_A : A_mat.det = B * M_perp.det := by
    rw [det_cons_col_zero A_mat hcol0, hA00]
  have hcov_prod : ZLattice.covolume Λ volume = B * |M_perp.det| := by
    rw [hcov_Λ, hdet_A, abs_mul, abs_of_pos hB_pos]
  have hM_perp_ne : M_perp.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hcov_prod
    exact hv_pos.ne' hcov_prod
  have hw_li : LinearIndependent ℝ w := by
    have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hM_perp_ne
    have hcol_eq : (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm ∘ M_perp.col = w := by
      ext j i
      change A_mat i.succ j.succ = projPerp ob (e j.succ : EuclideanSpace ℝ (Fin k)) i
      dsimp [A_mat]
      rw [projPerp_apply]
    rw [← hcol_eq]
    exact hcols.map' (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  let bw : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfLinearIndependentOfCardEqFinrank hw_li (by simp)
  have hbw_apply : ∀ j : Fin m, bw j = w j := fun j => by
    simp [bw, coe_basisOfLinearIndependentOfCardEqFinrank]
  let u_dual : Fin m → EuclideanSpace ℝ (Fin m) := fun i => rieszVec (bw.coord i)
  have hdual_pair : ∀ i j : Fin m, inner ℝ (u_dual i) (bw j) = if i = j then 1 else 0 := by
    intro i j
    dsimp [u_dual]
    rw [inner_rieszVec, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, eq_comm]
  have hu_dual_li : LinearIndependent ℝ u_dual := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : inner ℝ (∑ r : Fin m, c r • u_dual r) (bw i) = 0 := by rw [hc, inner_zero_left]
    rw [sum_inner] at h0
    simp only [real_inner_smul_left, hdual_pair, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  let bw_dual : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfLinearIndependentOfCardEqFinrank hu_dual_li (by simp)
  have hbw_dual_apply : ∀ i : Fin m, bw_dual i = u_dual i := fun i => by
    simp [bw_dual, coe_basisOfLinearIndependentOfCardEqFinrank]
  let Γ : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℤ (Set.range bw_dual)
  letI : DiscreteTopology Γ :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range bw_dual)))
  letI : IsZLattice ℝ Γ :=
    inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range bw_dual)))
  let bw_dual_Z : Module.Basis (Fin m) ℤ Γ := bw_dual.restrictScalars ℤ
  have hbw_dual_Z_coe : ∀ i : Fin m, (bw_dual_Z i : EuclideanSpace ℝ (Fin m)) = bw_dual i :=
    fun i => bw_dual.restrictScalars_apply ℤ i
  have hcov_Γ : ZLattice.covolume Γ volume = B / ZLattice.covolume Λ volume := by
    have h1 := covolume_eq_abs_det_orthonormal Γ bw_dual_Z (EuclideanSpace.basisFun (Fin m) ℝ)
    let M_dual : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j : Fin m =>
        inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) (bw_dual_Z j : EuclideanSpace ℝ (Fin m))
    have hprod_mat : M_dual.transpose * M_perp = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hpair : ∑ r : Fin m, (bw_dual i) r * (bw j) r = if i = j then 1 else 0 := by
        rw [← hdual_pair i j, ← hbw_dual_apply i, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← hpair]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hd_entry : M_dual r i = (bw_dual i) r := by
        dsimp [M_dual]
        rw [hbw_dual_Z_coe i, EuclideanSpace.basisFun_inner]
      have hp_entry : M_perp r j = (bw j) r := by
        rw [hbw_apply j]
        change A_mat r.succ j.succ = projPerp ob (e j.succ : EuclideanSpace ℝ (Fin k)) r
        dsimp [A_mat]
        rw [projPerp_apply]
      rw [Matrix.transpose_apply, hd_entry, hp_entry]
    have hdet_one : |M_dual.det| * |M_perp.det| = 1 := by
      have := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => |M.det|) hprod_mat
      simpa [Matrix.det_mul, Matrix.det_transpose, abs_mul] using this
    rw [h1]
    change |M_dual.det| = B / ZLattice.covolume Λ volume
    rw [hcov_prod, eq_div_iff (mul_ne_zero hB_pos.ne' (abs_ne_zero.mpr hM_perp_ne))]
    calc |M_dual.det| * (B * |M_perp.det|)
      _ = B * (|M_dual.det| * |M_perp.det|) := by ring
      _ = B * 1 := by rw [hdet_one]
      _ = B := mul_one B
  have hΓ_min : ∀ u : Γ, (u : EuclideanSpace ℝ (Fin m)) ≠ 0 →
      (1 : ℝ) ≤ ‖(u : EuclideanSpace ℝ (Fin m))‖ := by
    intro u hu_ne
    obtain ⟨u₀, _d, _hd1, _hu_eq, hu₀_prim, hu₀_le_u⟩ :=
      exists_primitive_divisor hm Γ u hu_ne
    obtain ⟨ub₀, hub₀_0⟩ := primitive_extend_basis hm Γ u₀ hu₀_prim
    let i0_m : Fin m := ⟨0, by omega⟩
    change ub₀ i0_m = u₀ at hub₀_0
    let c₀ : Fin m → ℤ := fun j => bw_dual_Z.repr u₀ j
    let r : Fin m → ℤ := fun j => ub₀.coord i0_m (bw_dual_Z j)
    have hbezout : ∑ j : Fin m, r j * c₀ j = 1 := by
      have h1 : ub₀.coord i0_m u₀ = 1 := by
        rw [← hub₀_0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      conv_rhs => rw [← h1]
      conv_rhs => rw [← bw_dual_Z.sum_repr u₀]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [r, c₀]
      rw [map_zsmul, Int.zsmul_eq_mul, mul_comm]
    have hu₀_inner : ∀ j : Fin m, inner ℝ (u₀ : EuclideanSpace ℝ (Fin m)) (bw j) = (c₀ j : ℝ) := by
      intro j
      have hu₀_sum := congrArg Subtype.val (bw_dual_Z.sum_repr u₀)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbw_dual_Z_coe] at hu₀_sum
      rw [← hu₀_sum, sum_inner]
      simp only [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hbw_dual_apply, hdual_pair,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c₀]
    let w₀ : EuclideanSpace ℝ (Fin k) := embedPerp ob (u₀ : EuclideanSpace ℝ (Fin m))
    have hw₀_norm : ‖w₀‖ = ‖(u₀ : EuclideanSpace ℝ (Fin m))‖ := (embedPerp ob).norm_map _
    have hw₀_pos : 0 < ‖w₀‖ := by
      rw [hw₀_norm]
      exact norm_pos_iff.mpr hu₀_prim.1
    have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp hw₀_pos.ne'
    let φ : Λ →ₗ[ℤ] ℤ := ∑ j : Fin m, c₀ j • e.coord j.succ
    have hφ_e0 : φ (e 0) = 0 := by
      dsimp [φ]
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        (Fin.succ_ne_zero j).symm]
    have hφ_esucc : ∀ j : Fin m, φ (e j.succ) = c₀ j := by
      intro j
      dsimp [φ]
      rw [LinearMap.sum_apply]
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Fin.succ_inj]
    have hw₀_inner_Λ : ∀ s : Λ, inner ℝ w₀ (s : EuclideanSpace ℝ (Fin k)) = (φ s : ℝ) := by
      intro s
      have hs_sum := congrArg Subtype.val (e.sum_repr s)
      have hφ_sum := congrArg (fun x : Λ => (φ x : ℝ)) (e.sum_repr s)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hs_sum
      simp only [map_sum, map_smul, map_zsmul, smul_eq_mul, Int.zsmul_eq_mul,
        Int.cast_sum, Int.cast_mul] at hφ_sum
      rw [← hs_sum, ← hφ_sum, inner_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
      rw [hφ_e0, Int.cast_zero, mul_zero, zero_add]
      have h0_term : inner ℝ w₀ ((e.repr s 0) • (e 0 : EuclideanSpace ℝ (Fin k))) = 0 := by
        rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, he0]
        dsimp [w₀]
        rw [inner_embedPerp_left, projPerp_eq_zero_of_ob_zero ob hb.1 hob0, inner_zero_right,
          mul_zero]
      rw [h0_term, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hφ_esucc j]
      dsimp [w₀]
      rw [inner_embedPerp_left]
      change ((e.repr s j.succ : ℤ) : ℝ) * inner ℝ (u₀ : EuclideanSpace ℝ (Fin m)) (w j) = _
      rw [← hbw_apply j, hu₀_inner j]
    let s_star : Λ := ∑ j : Fin m, r j • e j.succ
    have hφ_star : φ s_star = 1 := by
      dsimp [s_star]
      rw [map_sum]
      simp only [map_smul, map_zsmul, hφ_esucc, smul_eq_mul, Int.zsmul_eq_mul]
      exact hbezout
    obtain ⟨ob_w, hob_w0⟩ := exists_orthonormal_first hmk w₀ hw₀_ne
    let ι' : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := embedPerp ob_w
    let Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := ZLattice.comap ℝ Λ ι'.toLinearMap
    letI : DiscreteTopology Λ' :=
      ZLattice.comap_discreteTopology ℝ Λ (e := ι'.toLinearMap) ι'.continuous ι'.injective
    have hker_eq_range : ∀ x : EuclideanSpace ℝ (Fin k),
        inner ℝ w₀ x = 0 ↔ ∃ y : EuclideanSpace ℝ (Fin m), ι' y = x := by
      intro x
      constructor
      · intro hx0
        refine ⟨projPerp ob_w x, ?_⟩
        have hrepr0 : ob_w.repr x 0 = 0 := by
          rw [OrthonormalBasis.repr_apply_apply, hob_w0, real_inner_smul_left, hx0, mul_zero]
        have hdec := decomp_ob_zero_embedPerp ob_w x
        rw [hrepr0, zero_smul, zero_add] at hdec
        exact hdec.symm
      · rintro ⟨y, rfl⟩
        have hw₀_eq : w₀ = ‖w₀‖ • ob_w 0 := by
          rw [hob_w0, smul_smul, mul_inv_cancel₀ hw₀_pos.ne', one_smul]
        rw [hw₀_eq, real_inner_smul_left]
        have : inner ℝ (ob_w 0) (embedPerp ob_w y) = 0 := by
          rw [← ob_w.repr.inner_map_map, ob_w.repr_self]
          dsimp [embedPerp]
          rw [LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_single_left]
          simp [consZeroIsometry, consZeroLinear]
        rw [this, mul_zero]
    have hspan_Λ' : Submodule.span ℝ (Λ' : Set (EuclideanSpace ℝ (Fin m))) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hιy_mem : ι' y ∈ Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin k))) := by
        rw [IsZLattice.span_top]
        trivial
      let e_R : Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin k)) :=
        e.ofZLatticeBasis ℝ Λ
      have hιy_sum := (e_R.sum_repr (ι' y)).symm
      have he_R_apply : ∀ p : Fin (m + 1), e_R p = (e p : EuclideanSpace ℝ (Fin k)) :=
        fun p => e.ofZLatticeBasis_apply ℝ Λ p
      simp_rw [he_R_apply] at hιy_sum
      have hα_sum0 : ∑ p : Fin (m + 1), e_R.repr (ι' y) p * (φ (e p) : ℝ) = 0 := by
        have h0 : inner ℝ w₀ (ι' y) = 0 := (hker_eq_range (ι' y)).mpr ⟨y, rfl⟩
        conv_lhs at h0 => rw [hιy_sum, inner_sum]
        rw [← h0]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [real_inner_smul_right, hw₀_inner_Λ (e p)]
      have hex_yp : ∀ p : Fin (m + 1),
          ∃ yp ∈ Λ', ((e p - φ (e p) • s_star : Λ) : EuclideanSpace ℝ (Fin k)) = ι' yp := by
        intro p
        have hφ0 : φ (e p - φ (e p) • s_star) = 0 := by
          simp only [map_sub, map_smul, map_zsmul, hφ_star, smul_eq_mul, Int.zsmul_eq_mul,
            mul_one, sub_self]
        have hin0 :
            inner ℝ w₀ ((e p - φ (e p) • s_star : Λ) : EuclideanSpace ℝ (Fin k)) = 0 := by
          rw [hw₀_inner_Λ, hφ0, Int.cast_zero]
        obtain ⟨yp, hyp⟩ := (hker_eq_range _).mp hin0
        have hyp_mem : yp ∈ Λ' := by
          change ι' yp ∈ Λ
          rw [hyp]
          exact (e p - φ (e p) • s_star).2
        exact ⟨yp, hyp_mem, hyp.symm⟩
      choose yp hyp_mem hyp_eq using hex_yp
      have hy_eq : y = ∑ p : Fin (m + 1), e_R.repr (ι' y) p • yp p := by
        apply ι'.injective
        rw [map_sum]
        simp_rw [map_smul]
        change ι' y = ∑ p : Fin (m + 1), e_R.repr (ι' y) p • ι' (yp p)
        conv_lhs => rw [hιy_sum]
        have hrewrite :
            ∑ p : Fin (m + 1), e_R.repr (ι' y) p • (e p : EuclideanSpace ℝ (Fin k)) =
              (∑ p : Fin (m + 1), e_R.repr (ι' y) p • ι' (yp p)) +
                (∑ p : Fin (m + 1), e_R.repr (ι' y) p * (φ (e p) : ℝ)) •
                  (s_star : EuclideanSpace ℝ (Fin k)) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hep : (e p : EuclideanSpace ℝ (Fin k)) =
              ι' (yp p) + (φ (e p) : ℝ) • (s_star : EuclideanSpace ℝ (Fin k)) := by
            have := hyp_eq p
            rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ] at this
            rw [← this]
            abel
          rw [hep, smul_add, smul_smul]
        rw [hrewrite, hα_sum0, zero_smul, add_zero]
      rw [hy_eq]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hyp_mem p))
    letI : IsZLattice ℝ Λ' := ⟨hspan_Λ'⟩
    let b' : Module.Basis (Fin m) ℤ Λ' := zlatticeBasis Λ'
    let u_new : Fin (m + 1) → Λ :=
      Fin.cons s_star (fun j : Fin m => ⟨ι' (b' j : EuclideanSpace ℝ (Fin m)), (b' j).2⟩)
    let L_new : (Fin (m + 1) → ℤ) →ₗ[ℤ] Λ :=
      { toFun := fun c => ∑ p : Fin (m + 1), c p • u_new p
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun q c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hφ_unew_succ : ∀ j : Fin m, φ (u_new j.succ) = 0 := by
      intro j
      have hin0 : inner ℝ w₀ (u_new j.succ : EuclideanSpace ℝ (Fin k)) = 0 :=
        (hker_eq_range _).mpr ⟨(b' j : EuclideanSpace ℝ (Fin m)), rfl⟩
      rw [hw₀_inner_Λ] at hin0
      exact_mod_cast hin0
    have hL_new_bij : Function.Bijective L_new := by
      refine ⟨?_, ?_⟩
      · intro c₁ c₂ h12
        have h0 : L_new (c₁ - c₂) = 0 := by rw [map_sub, sub_eq_zero]; exact h12
        let d_c := c₁ - c₂
        have hc0 : d_c 0 = 0 := by
          have hφ0 := congrArg φ h0
          dsimp [L_new, u_new] at hφ0
          rw [Fin.sum_univ_succ, map_add, map_sum] at hφ0
          simp only [Fin.cons_zero, Fin.cons_succ, map_smul, map_zsmul, hφ_star,
            show ∀ j : Fin m, φ ⟨ι' (b' j : EuclideanSpace ℝ (Fin m)), (b' j).2⟩ = 0
              from hφ_unew_succ,
            smul_eq_mul, Int.zsmul_eq_mul, mul_one, mul_zero, smul_zero,
            Finset.sum_const_zero, add_zero, map_zero] at hφ0
          exact hφ0
        have htail0 : ∀ j : Fin m, d_c j.succ = 0 := by
          dsimp [L_new, u_new] at h0
          rw [Fin.sum_univ_succ] at h0
          simp only [Fin.cons_zero, Fin.cons_succ] at h0
          change d_c 0 • s_star + ∑ j : Fin m, d_c j.succ • u_new j.succ = 0 at h0
          rw [hc0, zero_smul, zero_add] at h0
          have hcoe := congrArg Subtype.val h0
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] at hcoe
          have hι0 : ι' (∑ j : Fin m, d_c j.succ • (b' j : EuclideanSpace ℝ (Fin m))) = 0 := by
            rw [map_sum]
            simpa [u_new, map_zsmul] using hcoe
          have hsum_b' : ∑ j : Fin m, d_c j.succ • b' j = 0 := by
            apply Subtype.coe_injective
            simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
              ι'.injective (hι0.trans (map_zero ι').symm)
          exact Fintype.linearIndependent_iff.mp b'.linearIndependent (fun j => d_c j.succ) hsum_b'
        ext p
        have hdp : d_c p = 0 := by
          cases p using Fin.cases with
          | zero => exact hc0
          | succ j => exact htail0 j
        dsimp [d_c] at hdp
        omega
      · intro s
        let s' : Λ := s - φ s • s_star
        have hφ_s' : φ s' = 0 := by
          dsimp [s']
          simp only [map_sub, map_smul, map_zsmul, hφ_star, smul_eq_mul, Int.zsmul_eq_mul,
            mul_one, sub_self]
        have hin0 : inner ℝ w₀ (s' : EuclideanSpace ℝ (Fin k)) = 0 := by
          rw [hw₀_inner_Λ, hφ_s', Int.cast_zero]
        obtain ⟨y, hy_eq⟩ := (hker_eq_range _).mp hin0
        have hy_mem : y ∈ Λ' := by
          change ι' y ∈ Λ
          rw [hy_eq]
          exact s'.2
        let y_L : Λ' := ⟨y, hy_mem⟩
        refine ⟨Fin.cons (φ s) (fun j => b'.repr y_L j), ?_⟩
        apply Subtype.coe_injective
        dsimp [L_new, u_new]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_sum]
        have hy_sum :=
          congrArg (fun z : Λ' => ι' (z : EuclideanSpace ℝ (Fin m))) (b'.sum_repr y_L)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
          map_zsmul] at hy_sum
        rw [hy_sum]
        change (φ s) • (s_star : EuclideanSpace ℝ (Fin k)) + ι' y =
          (s : EuclideanSpace ℝ (Fin k))
        rw [hy_eq]
        simp only [s', Submodule.coe_sub, Submodule.coe_smul_of_tower]
        abel
    let e_new : Module.Basis (Fin (m + 1)) ℤ Λ :=
      Module.Basis.ofEquivFun (LinearEquiv.ofBijective L_new hL_new_bij).symm
    have he_new_apply : ∀ p : Fin (m + 1), e_new p = u_new p := by
      intro p
      rw [show (e_new : Fin (m + 1) → Λ) = _ from Module.Basis.coe_ofEquivFun _]
      change L_new (Pi.single p 1) = u_new p
      dsimp [L_new]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Pi.single_apply, hqp]
      · simp
    let B_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i p => inner ℝ (ob_w i) (e_new p : EuclideanSpace ℝ (Fin k))
    have hcov_new : ZLattice.covolume Λ volume = |B_mat.det| :=
      covolume_eq_abs_det_orthonormal Λ e_new ob_w
    have hrow0 : ∀ j : Fin m, B_mat 0 j.succ = 0 := by
      intro j
      dsimp [B_mat]
      rw [he_new_apply j.succ, hob_w0, real_inner_smul_left]
      have : inner ℝ w₀ (u_new j.succ : EuclideanSpace ℝ (Fin k)) = 0 :=
        (hker_eq_range _).mpr ⟨(b' j : EuclideanSpace ℝ (Fin m)), rfl⟩
      rw [this, mul_zero]
    have hB00 : B_mat 0 0 = ‖w₀‖⁻¹ := by
      dsimp [B_mat]
      rw [he_new_apply 0, hob_w0, real_inner_smul_left]
      simp only [u_new, Fin.cons_zero]
      rw [hw₀_inner_Λ s_star, hφ_star, Int.cast_one, mul_one]
    have hsub_eq : B_mat.submatrix Fin.succ Fin.succ =
        Matrix.of fun i j : Fin m =>
          inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) (b' j : EuclideanSpace ℝ (Fin m)) := by
      ext i j
      change inner ℝ (ob_w i.succ) (e_new j.succ : EuclideanSpace ℝ (Fin k)) =
        inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i) (b' j : EuclideanSpace ℝ (Fin m))
      rw [he_new_apply j.succ, EuclideanSpace.basisFun_inner]
      simp only [u_new, Fin.cons_succ, ι']
      rw [← projPerp_apply, projPerp_embedPerp]
    have hcov_Λ' : ZLattice.covolume Λ' volume = ‖w₀‖ * ZLattice.covolume Λ volume := by
      have h1 := covolume_eq_abs_det_orthonormal Λ' b' (EuclideanSpace.basisFun (Fin m) ℝ)
      rw [hcov_new, det_cons_row_zero B_mat hrow0, hB00, hsub_eq, abs_mul,
        abs_of_pos (inv_pos.mpr hw₀_pos), ← h1, ← mul_assoc,
        mul_inv_cancel₀ hw₀_pos.ne', one_mul]
    have hsat' : IsSaturatedSublattice Λ b ι' Λ' := by
      refine ⟨fun x hx => hx, fun x hx => hx, ?_⟩
      have hin_b : inner ℝ w₀ (b : EuclideanSpace ℝ (Fin k)) = 0 := by
        rw [hw₀_inner_Λ b, ← he0, hφ_e0, Int.cast_zero]
      obtain ⟨b', hb'⟩ := (hker_eq_range _).mp hin_b
      exact ⟨b', by change ι' b' ∈ Λ; rw [hb']; exact b.2, hb'⟩
    have hlt := hmin_sub ι' Λ' hsat'
    rw [hcov_Λ'] at hlt
    have h1_lt : 1 < ‖w₀‖ := by
      nlinarith [hv_pos]
    linarith [hw₀_norm, hu₀_le_u]
  have hlam_Γ : ZLattice.successiveMinimum Γ m ≤
      (Real.sqrt (m : ℝ)) ^ m * (B / ZLattice.covolume Λ volume) := by
    have h := lem_balls_min_last_le hm Γ zero_lt_one hΓ_min
    rw [hcov_Γ] at h
    simpa using h
  obtain ⟨v_Γ, hv_Γ_li, hv_Γ_mem, hv_Γ_norm⟩ :=
    ZLattice.exists_linearIndependent_norm_le_successiveMinimum Γ
      (by rw [finrank_euclideanSpace_fin])
  obtain ⟨ub, hub_norm⟩ :=
    exists_short_zbasis m hm Γ (ZLattice.successiveMinimum_nonneg Γ m)
      v_Γ hv_Γ_li hv_Γ_mem hv_Γ_norm
  let A_int : Fin m → Fin m → ℤ := fun i r => bw_dual_Z.repr (ub i) r
  let B_inv : Fin m → Fin m → ℤ := fun r i => ub.repr (bw_dual_Z r) i
  have hBA : ∀ p r : Fin m, ∑ i : Fin m, B_inv p i * A_int i r = if p = r then 1 else 0 := by
    intro p r
    have hsum : bw_dual_Z p = ∑ q : Fin m, (∑ i : Fin m, B_inv p i * A_int i q) • bw_dual_Z q := by
      conv_lhs => rw [← ub.sum_repr (bw_dual_Z p)]
      have h2 : ∀ i : Fin m, ub i = ∑ q : Fin m, A_int i q • bw_dual_Z q :=
        fun i => (bw_dual_Z.sum_repr (ub i)).symm
      simp_rw [show ∀ i, ub.repr (bw_dual_Z p) i = B_inv p i from fun _ => rfl]
      conv_lhs =>
        arg 2
        ext i
        rw [h2 i, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ => (mul_smul _ _ _).symm
    have hrepr := congrArg (fun g : Γ => bw_dual_Z.repr g r) hsum
    simp only [Module.Basis.repr_self, Finsupp.single_apply, map_sum, map_smul,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrepr
    simpa [eq_comm] using hrepr.symm
  have hAB : ∀ i j : Fin m, ∑ r : Fin m, A_int i r * B_inv r j = if i = j then 1 else 0 := by
    intro i j
    have hsum : ub i = ∑ q : Fin m, (∑ r : Fin m, A_int i r * B_inv r q) • ub q := by
      conv_lhs => rw [← bw_dual_Z.sum_repr (ub i)]
      have h2 : ∀ r : Fin m, bw_dual_Z r = ∑ q : Fin m, B_inv r q • ub q :=
        fun r => (ub.sum_repr (bw_dual_Z r)).symm
      simp_rw [show ∀ r, bw_dual_Z.repr (ub i) r = A_int i r from fun _ => rfl]
      conv_lhs =>
        arg 2
        ext r
        rw [h2 r, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ => (mul_smul _ _ _).symm
    have hrepr := congrArg (fun g : Γ => ub.repr g j) hsum
    simp only [Module.Basis.repr_self, Finsupp.single_apply, map_sum, map_smul,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrepr
    simpa [eq_comm] using hrepr.symm
  let y : Λ →+ (Fin m → ℤ) :=
    { toFun := fun s i => ∑ r : Fin m, A_int i r * e.repr s r.succ
      map_zero' := by ext i; simp
      map_add' := fun s₁ s₂ => by
        ext i
        simp [mul_add, Finset.sum_add_distrib] }
  refine ⟨y, ?_, ?_, ?_⟩
  · intro t
    let z : Fin m → ℤ := fun r => ∑ j : Fin m, B_inv r j * t j
    let s : Λ := ∑ p : Fin m, z p • e p.succ
    refine ⟨s, ?_⟩
    have hs_repr : ∀ r : Fin m, e.repr s r.succ = z r := by
      intro r
      dsimp [s]
      rw [map_sum]
      simp [map_smul, map_zsmul, Module.Basis.repr_self, Finsupp.single_apply, Fin.succ_inj]
    ext i
    change ∑ r : Fin m, A_int i r * e.repr s r.succ = t i
    simp_rw [hs_repr, z, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ r : Fin m, A_int i r * (B_inv r j * t j)
      _ = ∑ j : Fin m, (∑ r : Fin m, A_int i r * B_inv r j) * t j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
      _ = t i := by simp [hAB]
  · intro s
    constructor
    · intro hys
      have htail0 : ∀ p : Fin m, e.repr s p.succ = 0 := by
        intro p
        have h0 : ∑ i : Fin m, B_inv p i * y s i = 0 := by
          rw [hys]
          simp
        dsimp [y] at h0
        simp_rw [Finset.mul_sum] at h0
        rw [Finset.sum_comm] at h0
        have hsimp : ∑ r : Fin m, ∑ i : Fin m, B_inv p i * (A_int i r * e.repr s r.succ) =
            e.repr s p.succ := by
          calc ∑ r : Fin m, ∑ i : Fin m, B_inv p i * (A_int i r * e.repr s r.succ)
            _ = ∑ r : Fin m, (∑ i : Fin m, B_inv p i * A_int i r) * e.repr s r.succ := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp_rw [← mul_assoc]
              rw [← Finset.sum_mul]
            _ = e.repr s p.succ := by simp [hBA]
        rw [hsimp] at h0
        exact h0
      refine ⟨e.repr s 0, ?_⟩
      conv_lhs => rw [← e.sum_repr s, Fin.sum_univ_succ, he0]
      have : ∑ p : Fin m, (e.repr s p.succ) • e p.succ = 0 :=
        Finset.sum_eq_zero fun p _ => by rw [htail0 p, zero_smul]
      rw [this, add_zero]
    · rintro ⟨c, rfl⟩
      ext i
      rw [← he0]
      change ∑ r : Fin m, A_int i r * e.repr (c • e 0) r.succ = 0
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [map_smul, map_zsmul, Module.Basis.repr_self, Finsupp.single_apply,
        (Fin.succ_ne_zero r).symm]
  · intro s j
    have hy_inner : (y s j : ℝ) =
        inner ℝ (ub j : EuclideanSpace ℝ (Fin m))
          (projPerp ob (s : EuclideanSpace ℝ (Fin k))) := by
      have hub_sum := congrArg Subtype.val (bw_dual_Z.sum_repr (ub j))
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbw_dual_Z_coe] at hub_sum
      have hs_proj : projPerp ob (s : EuclideanSpace ℝ (Fin k)) =
          ∑ r : Fin m, ((e.repr s r.succ : ℤ) : ℝ) • bw r := by
        have hs_sum := congrArg Subtype.val (e.sum_repr s)
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hs_sum
        rw [← hs_sum, Fin.sum_univ_succ, map_add, map_zsmul, he0,
          projPerp_eq_zero_of_ob_zero ob hb.1 hob0, smul_zero, zero_add, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ, hbw_apply r]
      rw [← hub_sum, hs_proj, sum_inner]
      dsimp [y, A_int]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, inner_sum]
      simp only [real_inner_smul_right, hbw_dual_apply, hdual_pair, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hub_j_bound :
        ‖(ub j : EuclideanSpace ℝ (Fin m))‖ ≤
          (k : ℝ) * (Real.sqrt (k : ℝ)) ^ m * (B / ZLattice.covolume Λ volume) := by
      have hmk_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m ≤ k)
      have hsqrt_le : (Real.sqrt (m : ℝ)) ^ m ≤ (Real.sqrt (k : ℝ)) ^ m :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hmk_le) m
      calc ‖(ub j : EuclideanSpace ℝ (Fin m))‖
        _ ≤ (m : ℝ) * ZLattice.successiveMinimum Γ m := hub_norm j
        _ ≤ (m : ℝ) * ((Real.sqrt (m : ℝ)) ^ m * (B / ZLattice.covolume Λ volume)) :=
          mul_le_mul_of_nonneg_left hlam_Γ (Nat.cast_nonneg m)
        _ ≤ (k : ℝ) * ((Real.sqrt (k : ℝ)) ^ m * (B / ZLattice.covolume Λ volume)) := by
          refine mul_le_mul hmk_le ?_ (by positivity) (Nat.cast_nonneg k)
          exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
        _ = (k : ℝ) * (Real.sqrt (k : ℝ)) ^ m * (B / ZLattice.covolume Λ volume) := by ring
    rw [hy_inner]
    calc |inner ℝ (ub j : EuclideanSpace ℝ (Fin m))
            (projPerp ob (s : EuclideanSpace ℝ (Fin k)))|
      _ ≤ ‖(ub j : EuclideanSpace ℝ (Fin m))‖ *
            ‖projPerp ob (s : EuclideanSpace ℝ (Fin k))‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ ‖(ub j : EuclideanSpace ℝ (Fin m))‖ * ‖(s : EuclideanSpace ℝ (Fin k))‖ :=
        mul_le_mul_of_nonneg_left (norm_projPerp_le ob _) (norm_nonneg _)
      _ ≤ ((k : ℝ) * (Real.sqrt (k : ℝ)) ^ m * (B / ZLattice.covolume Λ volume)) *
            ‖(s : EuclideanSpace ℝ (Fin k))‖ :=
        mul_le_mul_of_nonneg_right hub_j_bound (norm_nonneg _)

end Lemma23

section Lemma24

private lemma unitBallVol_ratio_iter {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    ((2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt (k : ℝ)) ^ (k - i) ≤
      unitBallVol k / unitBallVol i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  clear hik
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    simp [div_self (unitBallVol_pos i).ne']
  | succ d ih =>
    have hik_le : i + d ≤ i + (d + 1) := by omega
    have hsqrt_le : Real.sqrt ((i + d : ℕ) : ℝ) ≤ Real.sqrt ((i + (d + 1) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hik_le)
    have hsqrt_pos : 0 < Real.sqrt ((i + d : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hbase_le :
        (2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt ((i + (d + 1) : ℕ) : ℝ) ≤
          (2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt ((i + d : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    have ih' :
        ((2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt ((i + (d + 1) : ℕ) : ℝ)) ^ d ≤
          unitBallVol (i + d) / unitBallVol i :=
      (pow_le_pow_left₀ (by positivity) hbase_le d).trans ih
    have hstep := lem_balls_vol_ratio_ge (j := i + d + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    rw [pow_succ]
    calc ((2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt ((i + (d + 1) : ℕ) : ℝ)) ^ d *
            ((2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt ((i + (d + 1) : ℕ) : ℝ))
      _ ≤ (unitBallVol (i + d) / unitBallVol i) *
            (unitBallVol (i + d + 1) / unitBallVol (i + d)) := by
        refine mul_le_mul ih' ?_ (by positivity)
          (div_nonneg (unitBallVol_pos _).le (unitBallVol_pos _).le)
        simpa [Nat.add_assoc] using hstep
      _ = unitBallVol (i + (d + 1)) / unitBallVol i := by
        have hpos : 0 < unitBallVol (i + d) := unitBallVol_pos _
        rw [← Nat.add_assoc]
        field_simp [hpos.ne', (unitBallVol_pos i).ne']
        try ring

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith

private lemma finset_net_bound {i : ℕ} (hi : 1 ≤ i)
    (T : Finset (EuclideanSpace ℝ (Fin i)))
    (z₀ : EuclideanSpace ℝ (Fin i)) {S r_net : ℝ} (hS : 0 < S) (hr : 0 < r_net)
    (hT : ∀ w ∈ T, ‖w - z₀‖ ≤ S) :
    ∃ M ⊆ T,
      (M.card : ℝ) ≤ (1 + 2 * S / r_net) ^ i ∧
      ∀ w ∈ T, ∃ x ∈ M, ‖w - x‖ ≤ r_net := by
  classical
  let sepPred : Finset (EuclideanSpace ℝ (Fin i)) → Prop :=
    fun M => ∀ x ∈ M, ∀ y ∈ M, x ≠ y → r_net < ‖x - y‖
  let candidates := T.powerset.filter sepPred
  have hcand_ne : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T, ?_⟩⟩
    intro x hx
    exact False.elim (Finset.notMem_empty x hx)
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image candidates Finset.card hcand_ne
  have hM_sub : M ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
  have hM_sep : sepPred M := (Finset.mem_filter.mp hM_mem).2
  have hcover : ∀ w ∈ T, ∃ x ∈ M, ‖w - x‖ ≤ r_net := by
    intro w hw
    by_contra! hfar
    have hw_not_mem : w ∉ M := by
      intro hwM
      have := hfar w hwM
      rw [sub_self, norm_zero] at this
      linarith
    have hins_mem : insert w M ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huM
        · exact hw
        · exact hM_sub huM
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxM <;>
          rcases Finset.mem_insert.mp hy with rfl | hyM
        · exact False.elim (hxy rfl)
        · exact hfar y hyM
        · rw [norm_sub_rev]
          exact hfar x hxM
        · exact hM_sep x hxM y hyM hxy
    have hle := hM_max (insert w M) hins_mem
    rw [Finset.card_insert_of_notMem hw_not_mem] at hle
    omega
  haveI : Nonempty (Fin i) := ⟨⟨0, by omega⟩⟩
  have hdisj : Set.PairwiseDisjoint (M : Set (EuclideanSpace ℝ (Fin i)))
      (fun x => Metric.ball x (r_net / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro u hux huy
    rw [Metric.mem_ball, dist_eq_norm] at hux huy
    have hsep := hM_sep x hx y hy hxy
    have htri : ‖x - y‖ ≤ ‖u - x‖ + ‖u - y‖ := by
      calc ‖x - y‖ = ‖(u - y) - (u - x)‖ := by congr 1; abel
        _ ≤ ‖u - y‖ + ‖u - x‖ := norm_sub_le _ _
        _ = ‖u - x‖ + ‖u - y‖ := add_comm _ _
    linarith
  have hsub_ball : (⋃ x ∈ M, Metric.ball x (r_net / 2)) ⊆
      Metric.closedBall z₀ (S + r_net / 2) := by
    intro u hu
    rcases Set.mem_iUnion₂.mp hu with ⟨x, hxM, hux⟩
    rw [Metric.mem_ball, dist_eq_norm] at hux
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖u - z₀‖ = ‖(u - x) + (x - z₀)‖ := by congr 1; abel
      _ ≤ ‖u - x‖ + ‖x - z₀‖ := norm_add_le _ _
      _ ≤ r_net / 2 + S := add_le_add hux.le (hT x (hM_sub hxM))
      _ = S + r_net / 2 := add_comm _ _
  have hunion_eq :
      volume.real (⋃ x ∈ M, Metric.ball x (r_net / 2)) =
        (M.card : ℝ) * ((r_net / 2) ^ i * unitBallVol i) := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    have hball_vol : ∀ x : EuclideanSpace ℝ (Fin i),
        volume.real (Metric.ball x (r_net / 2)) = (r_net / 2) ^ i * unitBallVol i := by
      intro x
      rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x (r_net / 2),
        Measure.addHaar_real_closedBall_center volume x (r_net / 2),
        Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin i)) (by positivity),
        finrank_euclideanSpace_fin]
      rfl
    simp_rw [hball_vol, Finset.sum_const, nsmul_eq_mul]
  have hbig_vol :
      volume.real (Metric.closedBall z₀ (S + r_net / 2)) =
        (S + r_net / 2) ^ i * unitBallVol i := by
    rw [Measure.addHaar_real_closedBall_center volume z₀ (S + r_net / 2),
      Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin i)) (by positivity),
      finrank_euclideanSpace_fin]
    rfl
  have hvol_ineq :
      (M.card : ℝ) * ((r_net / 2) ^ i * unitBallVol i) ≤
        (S + r_net / 2) ^ i * unitBallVol i := by
    rw [← hunion_eq, ← hbig_vol]
    exact measureReal_mono hsub_ball measure_closedBall_lt_top.ne
  have hpos_unit : 0 < (r_net / 2) ^ i * unitBallVol i :=
    mul_pos (pow_pos (by positivity) i) (unitBallVol_pos i)
  have hcard_le : (M.card : ℝ) ≤ (1 + 2 * S / r_net) ^ i := by
    rw [← le_div_iff₀ hpos_unit] at hvol_ineq
    refine hvol_ineq.trans (le_of_eq ?_)
    have hvi : unitBallVol i ≠ 0 := (unitBallVol_pos i).ne'
    have hr2 : (r_net / 2) ≠ 0 := by positivity
    calc ((S + r_net / 2) ^ i * unitBallVol i) / ((r_net / 2) ^ i * unitBallVol i)
      _ = (S + r_net / 2) ^ i / (r_net / 2) ^ i :=
        mul_div_mul_right _ _ hvi
      _ = ((S + r_net / 2) / (r_net / 2)) ^ i := (div_pow _ _ i).symm
      _ = (1 + 2 * S / r_net) ^ i := by
        congr 1
        field_simp [hr.ne']
        try ring
  exact ⟨M, hM_sub, hcard_le, hcover⟩

private lemma finset_subspace_pack_bound {i : ℕ} (hi : 1 ≤ i)
    (U : Finset (EuclideanSpace ℝ (Fin i)))
    {R₀ c₀ : ℝ} (hR₀ : 0 < R₀) (hc₀ : 0 < c₀)
    (hU_norm : ∀ u ∈ U, ‖u‖ ≤ R₀)
    (hU_sep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → c₀ ≤ ‖u₁ - u₂‖)
    (hdim : Module.finrank ℝ ↥(Submodule.span ℝ (U : Set (EuclideanSpace ℝ (Fin i)))) < i) :
    (U.card : ℝ) ≤ (2 * R₀ / c₀ + 1) ^ (i - 1) := by
  classical
  let W := Submodule.span ℝ (U : Set (EuclideanSpace ℝ (Fin i)))
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp only [Nat.sub_self, pow_zero]
    have hd0 : Module.finrank ℝ W = 0 := by dsimp [W]; omega
    have hU_sub0 : U ⊆ ({0} : Finset (EuclideanSpace ℝ (Fin 1))) := by
      intro u hu
      rw [Finset.mem_singleton]
      let uW : W := ⟨u, Submodule.subset_span (Finset.mem_coe.mpr hu)⟩
      let obW := stdOrthonormalBasis ℝ W
      have huW0 : uW = 0 := by
        rw [← obW.sum_repr uW]
        refine Finset.sum_eq_zero fun r _ => ?_
        have := r.isLt
        omega
      exact congrArg Subtype.val huW0
    have hcard : U.card ≤ 1 := (Finset.card_le_card hU_sub0).trans (by simp)
    exact_mod_cast hcard
  · let m : ℕ := i - 1
    have hm : 1 ≤ m := by omega
    let d : ℕ := Module.finrank ℝ W
    have hdm : d ≤ m := by dsimp [d, m, W]; omega
    let obW : OrthonormalBasis (Fin d) ℝ W := stdOrthonormalBasis ℝ W
    let pad : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
      { toLinearMap :=
          { toFun := fun y =>
              WithLp.toLp 2 (fun j : Fin m => if hj : j.val < d then y ⟨j.val, hj⟩ else 0)
            map_add' := fun y₁ y₂ => by
              ext j
              simp only [PiLp.add_apply, PiLp.toLp_apply]
              split_ifs <;> simp
            map_smul' := fun r y => by
              ext j
              simp only [PiLp.smul_apply, PiLp.toLp_apply, RingHom.id_apply]
              split_ifs <;> simp }
        norm_map' := fun y => by
          refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          change ∑ j : Fin m, (if hj : j.val < d then y ⟨j.val, hj⟩ else 0) ^ 2 =
            ∑ r : Fin d, (y r) ^ 2
          let f : Fin m → ℝ := fun j => if hj : j.val < d then (y ⟨j.val, hj⟩) ^ 2 else 0
          have hlhs : ∑ j : Fin m, (if hj : j.val < d then y ⟨j.val, hj⟩ else 0) ^ 2 =
              ∑ j : Fin m, f j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [f]
            split_ifs <;> simp
          rw [hlhs]
          have himg : ∑ j ∈ Finset.univ.image (Fin.castLE hdm), f j = ∑ r : Fin d, (y r) ^ 2 := by
            rw [Finset.sum_image fun a _ b _ hab => Fin.castLE_injective hdm hab]
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp [f]
            rw [if_pos r.isLt]
          rw [← himg]
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_).symm
          dsimp [f]
          split_ifs with hlt
          · exfalso
            apply hj_not
            exact Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · rfl }
    let ψ : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := pad.comp obW.repr.toLinearIsometry
    let f_emb : EuclideanSpace ℝ (Fin i) → EuclideanSpace ℝ (Fin m) :=
      fun u => if hu : u ∈ W then ψ ⟨u, hu⟩ else 0
    have hf_on : ∀ u (hu : u ∈ U),
        f_emb u = ψ ⟨u, Submodule.subset_span (Finset.mem_coe.mpr hu)⟩ :=
      fun u hu => dif_pos (Submodule.subset_span (Finset.mem_coe.mpr hu))
    have hf_inj : Set.InjOn f_emb (U : Set (EuclideanSpace ℝ (Fin i))) := by
      intro u₁ hu₁ u₂ hu₂ h12
      rw [hf_on u₁ hu₁, hf_on u₂ hu₂] at h12
      exact congrArg Subtype.val (ψ.injective h12)
    let U' : Finset (EuclideanSpace ℝ (Fin m)) := U.image f_emb
    have hcard_eq : U'.card = U.card := Finset.card_image_of_injOn hf_inj
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (U' : Set (EuclideanSpace ℝ (Fin m)))
        (fun z => Metric.ball z (c₀ / 2)) := by
      intro z₁ hz₁ z₂ hz₂ hz_ne
      rcases Finset.mem_image.mp hz₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨u₂, hu₂, rfl⟩
      have hu_ne : u₁ ≠ u₂ := fun h => hz_ne (congrArg f_emb h)
      have hdist : c₀ ≤ ‖f_emb u₁ - f_emb u₂‖ := by
        rw [hf_on u₁ hu₁, hf_on u₂ hu₂, ← ψ.map_sub, ψ.norm_map]
        exact hU_sep u₁ hu₁ u₂ hu₂ hu_ne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      rw [Metric.mem_ball, dist_eq_norm] at hy₁ hy₂
      have htri : ‖f_emb u₁ - f_emb u₂‖ ≤ ‖y - f_emb u₁‖ + ‖y - f_emb u₂‖ := by
        calc ‖f_emb u₁ - f_emb u₂‖ = ‖(y - f_emb u₂) - (y - f_emb u₁)‖ := by congr 1; abel
          _ ≤ ‖y - f_emb u₂‖ + ‖y - f_emb u₁‖ := norm_sub_le _ _
          _ = ‖y - f_emb u₁‖ + ‖y - f_emb u₂‖ := add_comm _ _
      linarith
    have hsub_ball : (⋃ z ∈ U', Metric.ball z (c₀ / 2)) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R₀ + c₀ / 2) := by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨z, hzU', hyz⟩
      rcases Finset.mem_image.mp hzU' with ⟨u, huU, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hyz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hfnorm : ‖f_emb u‖ ≤ R₀ := by
        rw [hf_on u huU, ψ.norm_map]
        exact hU_norm u huU
      calc ‖y‖ = ‖(y - f_emb u) + f_emb u‖ := by congr 1; abel
        _ ≤ ‖y - f_emb u‖ + ‖f_emb u‖ := norm_add_le _ _
        _ ≤ c₀ / 2 + R₀ := add_le_add hyz.le hfnorm
        _ = R₀ + c₀ / 2 := add_comm _ _
    have hunion_eq :
        volume.real (⋃ z ∈ U', Metric.ball z (c₀ / 2)) =
          (U.card : ℝ) * ((c₀ / 2) ^ m * unitBallVol m) := by
      rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
        (fun _ _ => measure_ball_lt_top.ne)]
      have hball_vol : ∀ z : EuclideanSpace ℝ (Fin m),
          volume.real (Metric.ball z (c₀ / 2)) = (c₀ / 2) ^ m * unitBallVol m := by
        intro z
        rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume z (c₀ / 2),
          Measure.addHaar_real_closedBall_center volume z (c₀ / 2),
          Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin m)) (by positivity),
          finrank_euclideanSpace_fin]
        rfl
      simp_rw [hball_vol, Finset.sum_const, nsmul_eq_mul, hcard_eq]
    have hbig_vol :
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R₀ + c₀ / 2)) =
          (R₀ + c₀ / 2) ^ m * unitBallVol m := by
      rw [Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin m)) (by positivity),
        finrank_euclideanSpace_fin]
      rfl
    have hvol_ineq :
        (U.card : ℝ) * ((c₀ / 2) ^ m * unitBallVol m) ≤
          (R₀ + c₀ / 2) ^ m * unitBallVol m := by
      rw [← hunion_eq, ← hbig_vol]
      exact measureReal_mono hsub_ball measure_closedBall_lt_top.ne
    have hpos_unit : 0 < (c₀ / 2) ^ m * unitBallVol m :=
      mul_pos (pow_pos (by positivity) m) (unitBallVol_pos m)
    rw [← le_div_iff₀ hpos_unit] at hvol_ineq
    refine hvol_ineq.trans (le_of_eq ?_)
    calc ((R₀ + c₀ / 2) ^ m * unitBallVol m) / ((c₀ / 2) ^ m * unitBallVol m)
      _ = (R₀ + c₀ / 2) ^ m / (c₀ / 2) ^ m :=
        mul_div_mul_right _ _ (unitBallVol_pos m).ne'
      _ = ((R₀ + c₀ / 2) / (c₀ / 2)) ^ m := (div_pow _ _ m).symm
      _ = (2 * R₀ / c₀ + 1) ^ m := by
        congr 1
        field_simp [hc₀.ne']
        try ring

open scoped Pointwise in
/-- **Lemma 2.4 (Coset covering count).**
There exist `C₂, C₃ > 0` depending only on `c₀ > 0` such that if `Σ = {s ∈ Λ | ‖s‖ ≤ S}` is
partitioned into `N` classes each contained in a single coset of a proper saturated sublattice
`Λ'` of rank `i ∈ [1, k - 1]` and covolume `v_i > D^(k-i) * covol(Λ)`, then either
`N ≥ (D * S / (C₂ * √k))^(k - i)` (dense case) or
`N ≥ S^(k - i + 1) / ((C₃ * √k)^k * covol(Λ))` (sparse case). -/
theorem lem_coset {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧
    ∀ {k i : ℕ}, 2 ≤ k → 1 ≤ i → i < k →
      ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
        (∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖) →
      ∀ {D S : ℝ}, 1 ≤ D → (k : ℝ) ^ 2 ≤ S →
        (k : ℝ) * ZLattice.successiveMinimum Λ k / 2 ≤ S / (2 * (k : ℝ)) →
      ∀ (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
        (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i))) [DiscreteTopology Λ'] [IsZLattice ℝ Λ'],
        (∀ x ∈ Λ', ι' x ∈ Λ) →
        (∀ x : EuclideanSpace ℝ (Fin i), ι' x ∈ Λ → x ∈ Λ') →
        D ^ (k - i) * ZLattice.covolume Λ volume < ZLattice.covolume Λ' volume →
      ∀ {N : ℕ} (cls : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} → Fin N),
        (∀ a b, cls a = cls b → ∃ w ∈ Λ', a.1 - b.1 = ι' w) →
        (D * S / (C₂ * Real.sqrt (k : ℝ))) ^ (k - i) ≤ (N : ℝ) ∨
        S ^ (k - i + 1) / ((C₃ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume) ≤ (N : ℝ) := by
  classical
  let C₂ : ℝ := Real.exp 1
  let C₃ : ℝ := 20 * (1 + c₀⁻¹)
  have hC₃_pos : 0 < C₃ := by dsimp [C₃]; positivity
  refine ⟨C₂, C₃, Real.exp_pos 1, hC₃_pos, ?_⟩
  intro k i hk hi hik Λ _ _ hmin D S hD hk2S hcover ι' Λ' _ _ hΛ'_to_Λ _hΛ_to_Λ' hcov_sub N cls hcls
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hk2S
  let ballSet : Set (EuclideanSpace ℝ (Fin k)) := {s | s ∈ Λ ∧ ‖s‖ ≤ S}
  obtain ⟨hfin, hcard_ge⟩ := lem_balls_card_ge (by omega) Λ hS_pos hcover
  change ballSet.Finite at hfin
  change unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume) ≤ (ballSet.ncard : ℝ) at hcard_ge
  letI : Fintype ballSet := hfin.fintype
  have hcard_univ : ((Finset.univ : Finset ballSet).card : ℝ) = (ballSet.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Finset.card_univ]
  have hpigeonhole : ∀ {M_bnd : ℝ}, 0 < M_bnd →
      (∀ c : Fin N, ((Finset.univ.filter (fun a : ballSet => cls a = c)).card : ℝ) ≤ M_bnd) →
      (unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume)) / M_bnd ≤ (N : ℝ) := by
    intro M_bnd hM_pos hfib
    rw [div_le_iff₀ hM_pos]
    refine hcard_ge.trans ?_
    rw [← hcard_univ]
    have hpart : (Finset.univ : Finset ballSet).card =
        ∑ c : Fin N, (Finset.univ.filter (fun a : ballSet => cls a = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp
      · intro c₁ _ c₂ _ hc_ne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha₁ ha₂
        rw [Finset.mem_filter] at ha₁ ha₂
        exact hc_ne (ha₁.2.symm.trans ha₂.2)
    rw [hpart, Nat.cast_sum]
    calc ∑ c : Fin N, ((Finset.univ.filter (fun a : ballSet => cls a = c)).card : ℝ)
      _ ≤ ∑ _c : Fin N, M_bnd := Finset.sum_le_sum fun c _ => hfib c
      _ = (N : ℝ) * M_bnd := by simp
  let K_sub : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.range ι'.toLinearMap
  have hfiber_embed : ∀ c : Fin N,
      ∃ (z₀ : EuclideanSpace ℝ (Fin i)) (T : Finset (EuclideanSpace ℝ (Fin i))),
        T.card = (Finset.univ.filter (fun a : ballSet => cls a = c)).card ∧
        (∀ w ∈ T, w ∈ Λ' ∧ ‖w - z₀‖ ≤ S) := by
    intro c
    let Fc := Finset.univ.filter (fun a : ballSet => cls a = c)
    by_cases hne : Fc.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hp₀_mem : K_sub.starProjection a₀.1 ∈ K_sub := Submodule.starProjection_apply_mem _ _
      obtain ⟨x₀, hx₀⟩ := LinearMap.mem_range.mp hp₀_mem
      have hex_w : ∀ a : ballSet, a ∈ Fc → ∃ w ∈ Λ', a.1 - a₀.1 = ι' w := by
        intro a ha
        exact hcls a a₀ ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha₀).2.symm)
      let f_w : ballSet → EuclideanSpace ℝ (Fin i) := fun a =>
        if ha : a ∈ Fc then (hex_w a ha).choose else 0
      have hf_w_spec : ∀ a ∈ Fc, f_w a ∈ Λ' ∧ a.1 - a₀.1 = ι' (f_w a) := by
        intro a ha
        simp only [f_w, dif_pos ha]
        exact (hex_w a ha).choose_spec
      have hf_w_inj : Set.InjOn f_w (Fc : Set ballSet) := by
        intro a₁ ha₁ a₂ ha₂ h12
        apply Subtype.ext
        have h1 := (hf_w_spec a₁ ha₁).2
        have h2 := (hf_w_spec a₂ ha₂).2
        rw [h12] at h1
        calc a₁.1 = (a₁.1 - a₀.1) + a₀.1 := (sub_add_cancel _ _).symm
          _ = (a₂.1 - a₀.1) + a₀.1 := by rw [h1.trans h2.symm]
          _ = a₂.1 := sub_add_cancel _ _
      let T := Fc.image f_w
      refine ⟨-x₀, T, Finset.card_image_of_injOn hf_w_inj, ?_⟩
      intro w hwT
      rcases Finset.mem_image.mp hwT with ⟨a, haFc, rfl⟩
      obtain ⟨hw_mem, hw_eq⟩ := hf_w_spec a haFc
      refine ⟨hw_mem, ?_⟩
      have ha_eq : a.1 = a₀.1 + ι' (f_w a) := by rw [← hw_eq]; abel
      have hproj_a : K_sub.starProjection a.1 = ι' (x₀ + f_w a) := by
        rw [ha_eq, map_add, ← hx₀]
        have hι_in : ι' (f_w a) ∈ K_sub := LinearMap.mem_range_self _ _
        rw [K_sub.starProjection_eq_self_iff.mpr hι_in]
        change ι' x₀ + ι' (f_w a) = ι' (x₀ + f_w a)
        rw [← ι'.map_add]
      calc ‖f_w a - (-x₀)‖ = ‖x₀ + f_w a‖ := by congr 1; abel
        _ = ‖ι' (x₀ + f_w a)‖ := (ι'.norm_map _).symm
        _ = ‖K_sub.starProjection a.1‖ := by rw [hproj_a]
        _ ≤ ‖a.1‖ := K_sub.norm_starProjection_apply_le a.1
        _ ≤ S := a.2.2
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, ∅, by change 0 = Fc.card; rw [hne]; rfl,
        fun w hw => False.elim (Finset.notMem_empty w hw)⟩
  have hv_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hvi_pos : 0 < ZLattice.covolume Λ' volume := ZLattice.covolume_pos Λ' volume
  by_cases hcase : ZLattice.successiveMinimum Λ' i ≤ S / (k : ℝ) ^ 2
  · left
    let M_bnd : ℝ := Real.exp (1 / 2) * unitBallVol i * S ^ i / ZLattice.covolume Λ' volume
    have hM_pos : 0 < M_bnd := by
      dsimp [M_bnd]
      exact div_pos (mul_pos (mul_pos (Real.exp_pos _) (unitBallVol_pos i)) (pow_pos hS_pos i))
        hvi_pos
    have hfib : ∀ c : Fin N,
        ((Finset.univ.filter (fun a : ballSet => cls a = c)).card : ℝ) ≤ M_bnd := by
      intro c
      obtain ⟨z₀, T, hT_card, hT_spec⟩ := hfiber_embed c
      rw [← hT_card]
      have hfund := voronoiCell_isAddFundamentalDomain Λ'
      have haedisj : Set.Pairwise (T : Set (EuclideanSpace ℝ (Fin i)))
          (Function.onFun (AEDisjoint volume) (fun w => w +ᵥ voronoiCell Λ')) := by
        intro w₁ hw₁ w₂ hw₂ hne
        have hl_ne : (⟨w₁, (hT_spec w₁ hw₁).1⟩ : Λ') ≠ ⟨w₂, (hT_spec w₂ hw₂).1⟩ :=
          fun h => hne (congrArg Subtype.val h)
        exact hfund.aedisjoint hl_ne
      have hvor_rad : ∀ y ∈ voronoiCell Λ', ‖y‖ ≤ S / (2 * (k : ℝ)) := by
        intro y hy
        have h1 := Metric.mem_closedBall.mp (voronoiCell_subset_closedBall hi Λ' hy)
        rw [dist_zero_right] at h1
        have hik_cast : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik.le
        calc ‖y‖
          _ ≤ (i : ℝ) * ZLattice.successiveMinimum Λ' i / 2 := h1
          _ ≤ (k : ℝ) * (S / (k : ℝ) ^ 2) / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hik_cast hcase (ZLattice.successiveMinimum_nonneg Λ' i) hk_pos.le)
              (by norm_num)
          _ = S / (2 * (k : ℝ)) := by
            field_simp [hk_pos.ne']
            try ring
      have hsub : (⋃ w ∈ T, (w +ᵥ voronoiCell Λ')) ⊆
          Metric.closedBall z₀ (S * (1 + 1 / (2 * (k : ℝ)))) := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨w, hwT, y, hy, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖(w + y) - z₀‖ = ‖(w - z₀) + y‖ := by congr 1; abel
          _ ≤ ‖w - z₀‖ + ‖y‖ := norm_add_le _ _
          _ ≤ S + S / (2 * (k : ℝ)) := add_le_add (hT_spec w hwT).2 (hvor_rad y hy)
          _ = S * (1 + 1 / (2 * (k : ℝ))) := by ring
      have hvor_lt : volume (voronoiCell Λ') < ⊤ :=
        (measure_mono (voronoiCell_subset_closedBall hi Λ')).trans_lt measure_closedBall_lt_top
      have hunion_eq :
          volume.real (⋃ w ∈ T, (w +ᵥ voronoiCell Λ')) =
            (T.card : ℝ) * ZLattice.covolume Λ' volume := by
        rw [measureReal_biUnion_finset₀ haedisj
          (fun w _ => ((voronoiCell_isClosed Λ').vadd w).measurableSet.nullMeasurableSet)
          (fun w _ => by simpa [measure_vadd] using hvor_lt.ne)]
        have hvadd_vol : ∀ w : EuclideanSpace ℝ (Fin i),
            volume.real (w +ᵥ voronoiCell Λ') = ZLattice.covolume Λ' volume := by
          intro w
          rw [measureReal_def, measure_vadd, ← measureReal_def,
            volume_real_voronoiCell_eq_covolume Λ']
        simp_rw [hvadd_vol, Finset.sum_const, nsmul_eq_mul]
      have hbig_vol :
          volume.real (Metric.closedBall z₀ (S * (1 + 1 / (2 * (k : ℝ))))) =
            (1 + 1 / (2 * (k : ℝ))) ^ i * unitBallVol i * S ^ i := by
        rw [Measure.addHaar_real_closedBall_center volume z₀ _,
          Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin i)) (by positivity),
          finrank_euclideanSpace_fin, mul_pow]
        dsimp [unitBallVol]
        ring
      have hexp_bound : (1 + 1 / (2 * (k : ℝ))) ^ i ≤ Real.exp (1 / 2) := by
        calc (1 + 1 / (2 * (k : ℝ))) ^ i
          _ = (1 / (2 * (k : ℝ)) + 1) ^ i := by ring_nf
          _ ≤ (Real.exp (1 / (2 * (k : ℝ)))) ^ i :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) i
          _ = Real.exp ((i : ℝ) * (1 / (2 * (k : ℝ)))) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (1 / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik.le
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
      have hineq : (T.card : ℝ) * ZLattice.covolume Λ' volume ≤
          Real.exp (1 / 2) * unitBallVol i * S ^ i := by
        calc (T.card : ℝ) * ZLattice.covolume Λ' volume
          _ = volume.real (⋃ w ∈ T, (w +ᵥ voronoiCell Λ')) := hunion_eq.symm
          _ ≤ volume.real (Metric.closedBall z₀ (S * (1 + 1 / (2 * (k : ℝ))))) :=
            measureReal_mono hsub measure_closedBall_lt_top.ne
          _ = (1 + 1 / (2 * (k : ℝ))) ^ i * unitBallVol i * S ^ i := hbig_vol
          _ ≤ Real.exp (1 / 2) * unitBallVol i * S ^ i := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp_bound (unitBallVol_pos i).le)
              (pow_nonneg hS_pos.le i)
      exact (le_div_iff₀ hvi_pos).mpr hineq
    have hN_ge := hpigeonhole hM_pos hfib
    refine le_trans ?_ hN_ge
    have hki_pos : 1 ≤ k - i := by omega
    have h2exp_ge1 : (1 : ℝ) ≤ 2 * Real.exp (1 / 2) := by
      have : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
      linarith
    have hinv_pow : ((2 * Real.exp (1 / 2))⁻¹) ^ (k - i) ≤ (2 * Real.exp (1 / 2))⁻¹ :=
      pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ h2exp_ge1) (by omega)
    have hvol_iter := unitBallVol_ratio_iter hi hik.le
    have hcov_ratio : D ^ (k - i) ≤ ZLattice.covolume Λ' volume / ZLattice.covolume Λ volume :=
      (le_div_iff₀ hv_pos).mpr hcov_sub.le
    have hS_split : S ^ k / S ^ i = S ^ (k - i) := by
      have hk_eq : k = (k - i) + i := (Nat.sub_add_cancel hik.le).symm
      conv_lhs => rw [hk_eq, pow_add]
      exact mul_div_cancel_right₀ _ (pow_ne_zero i hS_pos.ne')
    have hbase_id :
        D * S / (C₂ * Real.sqrt (k : ℝ)) =
          (2 * Real.exp (1 / 2))⁻¹ * D *
            ((2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt (k : ℝ)) * S := by
      dsimp [C₂]
      have hexp1 : Real.exp 1 = Real.exp (1 / 2) / Real.exp (-(1 : ℝ) / 2) := by
        rw [← Real.exp_sub]
        norm_num
      rw [hexp1]
      field_simp [(Real.exp_pos (1 / 2)).ne', (Real.exp_pos (-(1 : ℝ) / 2)).ne',
        (Real.sqrt_pos.mpr hk_pos).ne']
      try ring
    calc (D * S / (C₂ * Real.sqrt (k : ℝ))) ^ (k - i)
      _ = ((2 * Real.exp (1 / 2))⁻¹) ^ (k - i) * D ^ (k - i) *
            ((2 * Real.exp (-(1 : ℝ) / 2)) / Real.sqrt (k : ℝ)) ^ (k - i) * S ^ (k - i) := by
        rw [hbase_id, mul_pow, mul_pow, mul_pow]
      _ ≤ (2 * Real.exp (1 / 2))⁻¹ *
            (ZLattice.covolume Λ' volume / ZLattice.covolume Λ volume) *
            (unitBallVol k / unitBallVol i) * (S ^ k / S ^ i) := by
        rw [hS_split]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hS_pos.le _)
        refine mul_le_mul ?_ hvol_iter (by positivity) (by positivity)
        exact mul_le_mul hinv_pow hcov_ratio (pow_nonneg hD_pos.le _) (by positivity)
      _ = (unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume)) / M_bnd := by
        dsimp [M_bnd]
        field_simp [hv_pos.ne', hvi_pos.ne', (unitBallVol_pos i).ne',
          (Real.exp_pos (1 / 2)).ne', (pow_ne_zero i hS_pos.ne')]
        try ring
  · right
    push_neg at hcase
    let M_bnd : ℝ := C₃ ^ k * S ^ (i - 1)
    have hM_pos : 0 < M_bnd := by dsimp [M_bnd]; positivity
    have hΛ'_min : ∀ u ∈ Λ', u ≠ 0 → c₀ ≤ ‖u‖ := by
      intro u hu hu_ne
      have hι_ne : ι' u ≠ 0 := fun h0 => hu_ne (ι'.injective (by simpa using h0))
      have h := hmin ⟨ι' u, hΛ'_to_Λ u hu⟩ hι_ne
      simpa only [ι'.norm_map] using h
    have hfib : ∀ c : Fin N,
        ((Finset.univ.filter (fun a : ballSet => cls a = c)).card : ℝ) ≤ M_bnd := by
      intro c
      obtain ⟨z₀, T, hT_card, hT_spec⟩ := hfiber_embed c
      rw [← hT_card]
      let r_net : ℝ := S / (2 * (k : ℝ) ^ 2)
      have hr_pos : 0 < r_net := by positivity
      obtain ⟨M, hM_sub, hM_card, hM_cover⟩ :=
        finset_net_bound hi T z₀ hS_pos hr_pos (fun w hw => (hT_spec w hw).2)
      have hM_card' : (M.card : ℝ) ≤ (5 * (k : ℝ) ^ 2) ^ i := by
        have heq : 1 + 2 * S / r_net = 1 + 4 * (k : ℝ) ^ 2 := by
          dsimp [r_net]
          field_simp [hS_pos.ne', hk_pos.ne']
          try ring
        rw [heq] at hM_card
        have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          nlinarith
        exact hM_card.trans (pow_le_pow_left₀ (by positivity) (by linarith) i)
      let B_x : EuclideanSpace ℝ (Fin i) → Finset (EuclideanSpace ℝ (Fin i)) :=
        fun x => T.filter (fun w => ‖w - x‖ ≤ r_net)
      have hT_sub_biUnion : T ⊆ M.biUnion B_x := by
        intro w hw
        obtain ⟨x, hxM, hwx⟩ := hM_cover w hw
        exact Finset.mem_biUnion.mpr ⟨x, hxM, Finset.mem_filter.mpr ⟨hw, hwx⟩⟩
      have hBx_bound : ∀ x ∈ M,
          ((B_x x).card : ℝ) ≤ ((1 + c₀⁻¹) * (S / (k : ℝ) ^ 2)) ^ (i - 1) := by
        intro x hxM
        have hx_Λ' : x ∈ Λ' := (hT_spec x (hM_sub hxM)).1
        let U : Finset (EuclideanSpace ℝ (Fin i)) := (B_x x).image (fun w => w - x)
        have hU_card : U.card = (B_x x).card := by
          refine Finset.card_image_of_injOn ?_
          intro w₁ _ w₂ _ h12
          dsimp only at h12
          calc w₁ = (w₁ - x) + x := (sub_add_cancel _ _).symm
            _ = (w₂ - x) + x := by rw [h12]
            _ = w₂ := sub_add_cancel _ _
        have hU_Λ' : ∀ u ∈ U, u ∈ Λ' := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
          exact Λ'.sub_mem (hT_spec w (Finset.mem_filter.mp hw).1).1 hx_Λ'
        have hU_norm : ∀ u ∈ U, ‖u‖ ≤ r_net := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
          exact (Finset.mem_filter.mp hw).2
        have hU_sep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → c₀ ≤ ‖u₁ - u₂‖ := by
          intro u₁ hu₁ u₂ hu₂ hne
          exact hΛ'_min (u₁ - u₂) (Λ'.sub_mem (hU_Λ' u₁ hu₁) (hU_Λ' u₂ hu₂))
            (sub_ne_zero.mpr hne)
        have hU_dim : Module.finrank ℝ
            ↥(Submodule.span ℝ (U : Set (EuclideanSpace ℝ (Fin i)))) < i := by
          by_contra! hge
          obtain ⟨B_sub, hBA, hspB, hliB⟩ :=
            exists_linearIndependent ℝ (U : Set (EuclideanSpace ℝ (Fin i)))
          have := hliB.finite
          have : Fintype B_sub := Fintype.ofFinite B_sub
          have hiB : i ≤ Fintype.card B_sub := by
            rwa [← hspB, ← Subtype.range_coe (s := B_sub), finrank_span_eq_card hliB] at hge
          let f_emb : Fin i ↪ B_sub :=
            (Fin.castLEEmb hiB).trans (Fintype.equivFin B_sub).symm.toEmbedding
          have hlam_le : ZLattice.successiveMinimum Λ' i ≤ r_net :=
            ZLattice.successiveMinimum_le_of_linearIndependent
              (hliB.comp f_emb f_emb.injective)
              (fun j => hU_Λ' (f_emb j).1 (hBA (f_emb j).2))
              hr_pos.le
              (fun j => hU_norm (f_emb j).1 (hBA (f_emb j).2))
          have hr_lt : r_net < S / (k : ℝ) ^ 2 := by
            have hr_eq : r_net = (S / (k : ℝ) ^ 2) / 2 := by dsimp [r_net]; ring
            have : 0 < S / (k : ℝ) ^ 2 := by positivity
            linarith
          linarith
        have hpack := finset_subspace_pack_bound hi U hr_pos hc₀ hU_norm hU_sep hU_dim
        rw [hU_card] at hpack
        refine hpack.trans ?_
        have heq_base : 2 * r_net / c₀ + 1 = c₀⁻¹ * (S / (k : ℝ) ^ 2) + 1 := by
          dsimp [r_net]
          field_simp [hc₀.ne', hk_pos.ne']
          try ring
        rw [heq_base]
        have hSk2_ge1 : (1 : ℝ) ≤ S / (k : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hk2S
        refine pow_le_pow_left₀ (by positivity) ?_ (i - 1)
        linarith
      have hT_le_sum : (T.card : ℝ) ≤
          (M.card : ℝ) * ((1 + c₀⁻¹) * (S / (k : ℝ) ^ 2)) ^ (i - 1) := by
        have hnat : T.card ≤ ∑ x ∈ M, (B_x x).card :=
          (Finset.card_le_card hT_sub_biUnion).trans Finset.card_biUnion_le
        calc (T.card : ℝ)
          _ ≤ ∑ x ∈ M, ((B_x x).card : ℝ) := by exact_mod_cast hnat
          _ ≤ ∑ _x ∈ M, ((1 + c₀⁻¹) * (S / (k : ℝ) ^ 2)) ^ (i - 1) :=
            Finset.sum_le_sum hBx_bound
          _ = (M.card : ℝ) * ((1 + c₀⁻¹) * (S / (k : ℝ) ^ 2)) ^ (i - 1) := by simp
      have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel hi).symm
      have hcancel_k2 :
          (5 * (k : ℝ) ^ 2) ^ i * ((1 + c₀⁻¹) * (S / (k : ℝ) ^ 2)) ^ (i - 1) =
            5 ^ i * (k : ℝ) ^ 2 * (1 + c₀⁻¹) ^ (i - 1) * S ^ (i - 1) := by
        conv_lhs => rw [hi_eq]
        rw [mul_pow, pow_succ ((k : ℝ) ^ 2) (i - 1), mul_pow]
        have hprod : ((k : ℝ) ^ 2) ^ (i - 1) * (S / (k : ℝ) ^ 2) ^ (i - 1) = S ^ (i - 1) := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        calc 5 ^ (i - 1 + 1) * (((k : ℝ) ^ 2) ^ (i - 1) * (k : ℝ) ^ 2) *
                ((1 + c₀⁻¹) ^ (i - 1) * (S / (k : ℝ) ^ 2) ^ (i - 1))
          _ = 5 ^ (i - 1 + 1) * (k : ℝ) ^ 2 * (1 + c₀⁻¹) ^ (i - 1) *
                (((k : ℝ) ^ 2) ^ (i - 1) * (S / (k : ℝ) ^ 2) ^ (i - 1)) := by ring
          _ = 5 ^ i * (k : ℝ) ^ 2 * (1 + c₀⁻¹) ^ (i - 1) * S ^ (i - 1) := by
            rw [hprod, ← hi_eq]
      have hk2_le_4k : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
        have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := nat_le_two_pow k
        calc (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk2 2
          _ = ((2 : ℝ) ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
          _ = (4 : ℝ) ^ k := by norm_num
      have h5_le : (5 : ℝ) ^ i ≤ (5 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) hik.le
      have hc0_le : (1 + c₀⁻¹) ^ (i - 1) ≤ (1 + c₀⁻¹) ^ k :=
        pow_le_pow_right₀ (by linarith [inv_pos.mpr hc₀]) (by omega)
      calc (T.card : ℝ)
        _ ≤ (5 * (k : ℝ) ^ 2) ^ i * ((1 + c₀⁻¹) * (S / (k : ℝ) ^ 2)) ^ (i - 1) :=
          hT_le_sum.trans (mul_le_mul_of_nonneg_right hM_card' (by positivity))
        _ = 5 ^ i * (k : ℝ) ^ 2 * (1 + c₀⁻¹) ^ (i - 1) * S ^ (i - 1) := hcancel_k2
        _ ≤ (5 ^ k * 4 ^ k * (1 + c₀⁻¹) ^ k) * S ^ (i - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul ?_ hc0_le (by positivity) (by positivity)
          exact mul_le_mul h5_le hk2_le_4k (by positivity) (by positivity)
        _ = C₃ ^ k * S ^ (i - 1) := by
          dsimp [C₃]
          rw [mul_pow, show (20 : ℝ) ^ k = 5 ^ k * 4 ^ k by
            rw [← mul_pow]; norm_num]
    have hN_ge := hpigeonhole hM_pos hfib
    refine le_trans ?_ hN_ge
    have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hvol_ge : (1 / Real.sqrt (k : ℝ)) ^ k ≤ unitBallVol k / 2 := by
      have h1 := lem_balls_vol_ge (j := k) (by omega)
      rw [div_pow, one_pow]
      rw [div_pow] at h1
      have hsqrt_k_pos : 0 < (Real.sqrt (k : ℝ)) ^ k :=
        pow_pos (Real.sqrt_pos.mpr hk_pos) k
      calc 1 / (Real.sqrt (k : ℝ)) ^ k
        _ ≤ ((2 : ℝ) ^ k / 2) / (Real.sqrt (k : ℝ)) ^ k := by
          refine div_le_div_of_nonneg_right ?_ hsqrt_k_pos.le
          linarith
        _ = ((2 : ℝ) ^ k / (Real.sqrt (k : ℝ)) ^ k) / 2 := by ring
        _ ≤ unitBallVol k / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
    have hS_split : S ^ (k - i + 1) * S ^ (i - 1) = S ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    calc S ^ (k - i + 1) / ((C₃ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume)
      _ = (S ^ (k - i + 1) * S ^ (i - 1)) /
            ((Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume * (C₃ ^ k * S ^ (i - 1))) := by
        rw [mul_pow C₃ (Real.sqrt (k : ℝ)) k]
        field_simp [(pow_pos hS_pos (i - 1)).ne', hv_pos.ne',
          (pow_pos hsqrt_pos k).ne', (pow_pos hC₃_pos k).ne']
        try ring
      _ = ((1 / Real.sqrt (k : ℝ)) ^ k * S ^ k / ZLattice.covolume Λ volume) / M_bnd := by
        rw [hS_split, div_pow, one_pow]
        dsimp [M_bnd]
        field_simp [hv_pos.ne', (pow_pos hsqrt_pos k).ne', hM_pos.ne']
        try ring
      _ ≤ ((unitBallVol k / 2) * S ^ k / ZLattice.covolume Λ volume) / M_bnd :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hvol_ge (pow_nonneg hS_pos.le k))
            hv_pos.le)
          hM_pos.le
      _ = (unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume)) / M_bnd := by
        congr 1
        ring

end Lemma24

end BugeaudPadicLogs
