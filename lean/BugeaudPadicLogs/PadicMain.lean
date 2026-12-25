-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.Defs
public import BugeaudPadicLogs.External.Padic.YuPadicSeries
public import BugeaudPadicLogs.FullRank
public import BugeaudPadicLogs.GlobalHeight
public import BugeaudPadicLogs.HeightTools
public import BugeaudPadicLogs.Lattice
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Proof of Theorem 1.1 (General `p`-adic Exponent-Lattice Bound, Section 5.1)

Combines section reduction (`Lattice`), full row rank (`FullRank`), triangular column
transformation and global height (`GlobalHeight`), and local `𝔭`-adic `exp`/`log` truncation
(`External.Padic.YuPadicSeries`) to prove Theorem 1.1.
-/

@[expose] public section

open scoped BigOperators NumberField
open MeasureTheory IsDedekindDomain NumberField.YuPadic

namespace BugeaudPadicLogs

section Helpers

private lemma covolume_eq_norm_of_rank_one_primitive
    {k : ℕ} (hk : k = 1)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b) :
    ZLattice.covolume Λ volume = ‖(b : EuclideanSpace ℝ (Fin k))‖ := by
  subst hk
  classical
  -- Obtain a ℤ-basis of Λ and show it has cardinality 1.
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
  -- Since b is primitive, b = ± g, so b itself generates Λ.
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
  let b0 : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.basisFun (Fin 1) ℝ
  rw [ZLattice.covolume_eq_det_mul_measureReal Λ volume b_basis b0.toBasis]
  have hvol : volume.real (ZSpan.fundamentalDomain b0.toBasis) = 1 := by
    rw [Measure.real, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b0.toBasis volume),
      show (⇑b0.toBasis : Fin 1 → EuclideanSpace ℝ (Fin 1)) = ⇑b0 from b0.coe_toBasis,
      b0.volume_parallelepiped, ENNReal.toReal_one]
  rw [hvol, mul_one]
  have hdet : b0.toBasis.det (Subtype.val ∘ ⇑b_basis) =
      (b : EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply]
    simp [b0, b_basis, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [hdet]
  have hnorm : ‖(b : EuclideanSpace ℝ (Fin 1))‖ = |(b : EuclideanSpace ℝ (Fin 1)) 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  exact hnorm.symm

private lemma det_add_eq_sum_powerset {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    (A B : Matrix ι ι F) :
    (A + B).det =
      ∑ T : Finset ι, (Matrix.of fun i j => if j ∈ T then B i j else A i j).det := by
  suffices h : ∀ (S : Finset ι) (M : Matrix ι ι F),
      (Matrix.of fun i j => if j ∈ S then A i j + B i j else M i j).det =
      ∑ T ∈ S.powerset,
        (Matrix.of fun i j => if j ∈ S then (if j ∈ T then B i j else A i j) else M i j).det by
    have h1 := h Finset.univ A
    have hA : (Matrix.of fun i j => if j ∈ (Finset.univ : Finset ι) then A i j + B i j else A i j) =
        A + B := by
      ext i j; simp
    rw [hA] at h1
    rw [h1]
    refine Finset.sum_congr (by simp) fun T _ => ?_
    congr 1; ext i j; simp
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro M
    simp
  | @insert a s ha ih =>
    intro M
    let M0 : Matrix ι ι F := Matrix.of fun i j => if j ∈ s then A i j + B i j else M i j
    have hupd :
        (Matrix.of fun i j => if j ∈ insert a s then A i j + B i j else M i j) =
        M0.updateCol a ((fun i => A i a) + (fun i => B i a)) := by
      ext i j
      by_cases hja : j = a
      · subst hja; simp [M0]
      · simp [M0, hja]
    rw [hupd, Matrix.det_updateCol_add]
    have hM1 : M0.updateCol a (fun i => A i a) =
        Matrix.of fun i j => if j ∈ s then A i j + B i j else (M.updateCol a (fun i => A i a)) i j := by
      ext i j
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [M0, hja]
    have hM2 : M0.updateCol a (fun i => B i a) =
        Matrix.of fun i j => if j ∈ s then A i j + B i j else (M.updateCol a (fun i => B i a)) i j := by
      ext i j
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [M0, hja]
    rw [hM1, hM2, ih, ih, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      · refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        congr 1; ext i j
        by_cases hja : j = a
        · subst hja; simp [ha, haT]
        · simp [hja]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT => ?_
          congr 1; ext i j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [hja]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congr_arg (fun U => Finset.erase U a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a T))

private lemma orderGe_det_add_of_factor
    {E : Type*} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : Matrix ι κ (v.adicCompletion E)) (Q : Matrix κ ι (v.adicCompletion E))
    (B : Matrix ι ι (v.adicCompletion E)) {α : ℝ} (hα : 0 ≤ α)
    (hA0 : ∀ i j, OrderGe v ((P * Q) i j) 0)
    (hB : ∀ i j, OrderGe v (B i j) α) :
    OrderGe v (P * Q + B).det (((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) * α) := by
  rw [det_add_eq_sum_powerset]
  refine OrderGe.sum Finset.univ _ _ fun T _ => ?_
  let D : Matrix ι ι (v.adicCompletion E) :=
    Matrix.of fun i j => if j ∈ T then B i j else (P * Q) i j
  by_cases hsmall : T.card < Fintype.card ι - Fintype.card κ
  · -- D has a nonzero kernel vector because Q restricted to Tᶜ has dim > card κ.
    have hdet0 : D.det = 0 := by
      let S_out := { j : ι // j ∉ T }
      have hcard_out : Fintype.card κ < Fintype.card S_out := by
        have h1 : Fintype.card S_out = (Finset.univ \ T).card := by
          rw [Fintype.card_subtype]
          congr 1; ext j; simp
        have h2 : (Finset.univ \ T).card = Fintype.card ι - T.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      let φ : (S_out → v.adicCompletion E) →ₗ[v.adicCompletion E] (κ → v.adicCompletion E) :=
        { toFun := fun u a => ∑ j : S_out, Q a j.1 * u j
          map_add' := fun u₁ u₂ => by
            funext a; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring }
      have hnot_inj : ¬ Function.Injective φ := by
        intro hinj
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_pi, Module.finrank_pi] at hle
        omega
      have hker_ne : LinearMap.ker φ ≠ ⊥ := by
        intro hbot
        exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
      obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      rw [LinearMap.mem_ker] at hu_mem
      let u' : ι → v.adicCompletion E := fun j => if hj : j ∉ T then u ⟨j, hj⟩ else 0
      have hu'_ne : u' ≠ 0 := by
        intro h0
        apply hu_ne
        funext ⟨j, hj⟩
        have := congr_fun h0 j
        simpa [u', hj] using this
      have hmul0 : D.mulVec u' = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, Pi.zero_apply]
        have h1 : (∑ j : S_out, (P * Q) i j.1 * u j) =
            ∑ j : ι, (if j ∈ T then B i j else (P * Q) i j) * u' j := by
          have hfilt : ∑ j : ι, (if j ∈ T then B i j else (P * Q) i j) * u' j =
              ∑ j ∈ Finset.univ.filter (fun j : ι => j ∉ T), (P * Q) i j * u' j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j ∈ T <;> simp [u', hj]
          rw [hfilt]
          refine Finset.sum_bij (fun (j : S_out) _ => j.1)
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ => by simp [u', j.2])
        rw [← h1]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        have ha0 : ∑ j : S_out, Q a j.1 * u j = 0 := congr_fun hu_mem a
        calc ∑ j : S_out, P i a * Q a j.1 * u j
            = P i a * ∑ j : S_out, Q a j.1 * u j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [ha0, mul_zero]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u', hu'_ne, hmul0⟩
    show OrderGe v D.det _
    rw [hdet0]
    exact orderGe_zero v _
  · push Not at hsmall
    show OrderGe v D.det _
    rw [Matrix.det_apply']
    refine OrderGe.sum Finset.univ _ _ fun σ _ => ?_
    have hsign : OrderGe v (↑↑(Equiv.Perm.sign σ) : v.adicCompletion E) 0 :=
      orderGe_intCast v _
    have hprod : OrderGe v (∏ j : ι, D (σ j) j) (∑ j : ι, if j ∈ T then α else 0) := by
      refine OrderGe.prod Finset.univ _ _ fun j _ => ?_
      simp only [D, Matrix.of_apply]
      split_ifs
      · exact hB (σ j) j
      · exact hA0 (σ j) j
    have hcomb := hsign.mul hprod
    refine hcomb.mono ?_
    rw [zero_add, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) hα

private lemma pow_prime_pow_order {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {a : ℕ} (ha : 1 ≤ a) {u : E} (hu : IsLocalCongOne v a u) :
    ∀ t : ℕ, u ^ (p ^ t) = 1 ∨ (a + t : ℤ) ≤ padicOrd v (u ^ (p ^ t) - 1) := by
  have hvp : (p : 𝓞 E) ∈ v.asIdeal := by
    have hmem : (p : ℤ) ∈ Ideal.under ℤ v.asIdeal := by
      rw [hv]; exact Ideal.subset_span (Set.mem_singleton _)
    simpa [Ideal.mem_comap] using hmem
  intro t
  induction t with
  | zero =>
    simp only [pow_zero, pow_one]
    have h := (isLocalCongOne_iff v a u).mp hu
    simpa using h
  | succ t ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h1 | hord
    · left; rw [h1, one_pow]
    · by_cases hp1 : (u ^ p ^ t) ^ p = 1
      · exact Or.inl hp1
      · right
        have hne1 : u ^ p ^ t ≠ 1 := fun h => hp1 (by rw [h, one_pow])
        have hstep := padicOrd_pow_prime_step v hp hvp (u := u ^ p ^ t) (by omega) hne1 hp1
        omega

private lemma orderGe_zpow_sub_one {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {u : v.adicCompletion E} {M : ℝ}
    (hM1 : 1 ≤ M) (hu : OrderGe v (u - 1) M) (m : ℤ) :
    OrderGe v (u ^ m - 1) M := by
  have hu0 : OrderGe v u 0 := by
    have h1 : u = (u - 1) + 1 := by ring
    rw [h1]
    exact (hu.mono (by linarith)).add (orderGe_one v)
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at hu
    have hord : M ≤ (compOrder v (-1 : v.adicCompletion E) : ℝ) := hu.le_compOrder (by simp)
    simp only [compOrder_neg, compOrder_one, Int.cast_zero] at hord
    linarith
  have hu_inv : OrderGe v (u⁻¹ - 1) M := by
    have heq : u⁻¹ - 1 = -(u - 1) / u := by field_simp [hu_ne]; ring
    rw [heq]
    have hcomp_u : compOrder v u = 0 := by
      have hadd := valued_add_eq_of_lt_compOrder v (x := (1 : v.adicCompletion E)) (y := u - 1)
        one_ne_zero (by
          by_cases h0 : u - 1 = 0
          · exact Or.inl h0
          · right
            have := hu.le_compOrder h0
            simp only [compOrder_one]
            exact_mod_cast (by linarith : (0 : ℝ) < (compOrder v (u - 1) : ℝ)))
      have hu_eq : 1 + (u - 1) = u := by ring
      rw [hu_eq, map_one, valued_eq_exp_neg_compOrder v hu_ne] at hadd
      have h0 : -compOrder v u = 0 := WithZero.exp_injective (by simpa [WithZero.exp_zero] using hadd)
      omega
    have hneg : OrderGe v (-(u - 1)) M := (orderGe_neg_iff v (u - 1) M).mpr hu
    have hdiv := orderGe_div hneg hu_ne (show (compOrder v u : ℝ) ≤ 0 by rw [hcomp_u]; simp)
    simpa using hdiv
  have hnat : ∀ (x : v.adicCompletion E), OrderGe v (x - 1) M → OrderGe v x 0 →
      ∀ n : ℕ, OrderGe v (x ^ n - 1) M := by
    intro x hx hx0 n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : x ^ (n + 1) - 1 = x ^ n * (x - 1) + (x ^ n - 1) := by ring
      rw [heq]
      have h1 : OrderGe v (x ^ n * (x - 1)) M := by
        simpa using (hx0.pow n).mul hx
      exact h1.add ih
  have hu_inv0 : OrderGe v u⁻¹ 0 := by
    have h1 : u⁻¹ = (u⁻¹ - 1) + 1 := by ring
    rw [h1]
    exact (hu_inv.mono (by linarith)).add (orderGe_one v)
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm, zpow_natCast]
    exact hnat u hu hu0 m.natAbs
  · rw [hm, zpow_neg, zpow_natCast, ← inv_pow]
    exact hnat u⁻¹ hu_inv hu_inv0 m.natAbs

private lemma localOrder_eq_padicOrd {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (x : E) :
    localOrder v x = padicOrd v x := by
  by_cases hx : x = 0
  · subst hx; simp [localOrder_zero, padicOrd]
  · have hne : algebraMap E (v.adicCompletion E) x ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap E (v.adicCompletion E)).injective).mpr hx
    have h1 := valued_eq_exp_neg_compOrder v hne
    have hval_eq : Valued.v (algebraMap E (v.adicCompletion E) x) = v.valuation E x :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
    rw [compOrder_algebraMap, hval_eq] at h1
    have h2 : v.valuation E x = WithZero.exp (-padicOrd v x) := by
      unfold padicOrd
      rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]
    have h3 := WithZero.exp_injective (h1.symm.trans h2)
    omega

private lemma orderGe_exp_trunc_diff {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hv_under : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {a U T q : ℕ} (ha : 1 ≤ a) (hU1 : 1 ≤ U) (hq_le_T : q ≤ T) (hT_le_U : (T : ℝ) ≤ (U : ℝ))
    {R_ord : ℝ}
    (hR_margin : (a : ℝ) / 2 ≤ R_ord - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1))
    (hR_disk : ∀ x : v.adicCompletion E, OrderGe v x R_ord → InExpDisk v p x)
    {b_val z : v.adicCompletion E} (hb_ord : OrderGe v (b_val - 1) ((a : ℝ) * (U : ℝ)))
    (hz_ord : OrderGe v z R_ord) (m : ℤ) :
    OrderGe v
      ((b_val ^ m - 1) * padicExp v z +
        (padicExp v z - ∑ N ∈ Finset.range (U - q), z ^ N / (N.factorial : v.adicCompletion E)))
      ((a : ℝ) * ((U : ℝ) - (T : ℝ)) / 2) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hz_disk : InExpDisk v p z := hR_disk z hz_ord
  have hexp_summable := summable_padicExp v hp hv_under hz_disk
  have hexp_ord0 : OrderGe v (padicExp v z) 0 := by
    rw [padicExp_eq_tsum]
    refine OrderGe.tsum hexp_summable fun N => ?_
    refine (orderGe_exp_term v hp hv_under hz_ord N).mono ?_
    have h1 : 0 ≤ (a : ℝ) / 2 := by positivity
    exact mul_nonneg (Nat.cast_nonneg N) (le_trans h1 hR_margin)
  have hpiece1 : OrderGe v ((b_val ^ m - 1) * padicExp v z) ((a : ℝ) * ((U : ℝ) - (T : ℝ)) / 2) := by
    have haU1 : (1 : ℝ) ≤ (a : ℝ) * (U : ℝ) := by
      have : 1 ≤ a * U := Nat.mul_pos ha hU1
      exact_mod_cast this
    have hzpow := orderGe_zpow_sub_one v haU1 hb_ord m
    refine (hzpow.mul hexp_ord0).mono ?_
    rw [add_zero]
    have hT0 : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have hU0 : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
    nlinarith only [ha_pos, hU0, hT0]
  have hpiece2 : OrderGe v
      (padicExp v z - ∑ N ∈ Finset.range (U - q), z ^ N / (N.factorial : v.adicCompletion E))
      ((a : ℝ) * ((U : ℝ) - (T : ℝ)) / 2) := by
    have htail : padicExp v z -
        ∑ N ∈ Finset.range (U - q), z ^ N / (N.factorial : v.adicCompletion E) =
        ∑' N : ℕ, z ^ (N + (U - q)) / (((N + (U - q)).factorial : ℕ) : v.adicCompletion E) := by
      rw [padicExp_eq_tsum, ← hexp_summable.sum_add_tsum_nat_add (U - q)]
      ring
    rw [htail]
    refine OrderGe.tsum ((summable_nat_add_iff (U - q)).mpr hexp_summable) fun N => ?_
    refine (orderGe_exp_term v hp hv_under hz_ord (N + (U - q))).mono ?_
    have hN_ge : (U : ℝ) - (T : ℝ) ≤ ((N + (U - q) : ℕ) : ℝ) := by
      have h1 : U - T ≤ N + (U - q) := by omega
      have hTU : T ≤ U := by exact_mod_cast hT_le_U
      have h2 : ((U - T : ℕ) : ℝ) ≤ ((N + (U - q) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hTU] at h2
      exact h2
    have hUT_nn : 0 ≤ (U : ℝ) - (T : ℝ) := by linarith only [hT_le_U]
    calc (a : ℝ) * ((U : ℝ) - (T : ℝ)) / 2
        = ((U : ℝ) - (T : ℝ)) * ((a : ℝ) / 2) := by ring
      _ ≤ ((N + (U - q) : ℕ) : ℝ) * (R_ord - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)) :=
          mul_le_mul hN_ge hR_margin (by positivity) (by positivity)
  exact hpiece1.add hpiece2

private lemma padic_log_bound_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (le_of_lt hx)]; ring
  linarith

private lemma padic_log_div_self_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log (2 * x) / x ≤ 2 := by
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ hx0]
  have h1 : Real.log (2 * x) ≤ 2 * x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

private lemma padic_global_rhs_lt
    {k K J M_card : ℕ} (hk2 : 2 ≤ k) (hK_ge_k : k ≤ K) (hJ1 : 1 ≤ J)
    (hM_card : M_card = J * Nat.choose (K + k) k)
    {A L' S δ δ₀ Q₀ Z₀ C₆ : ℝ}
    (hC₆ : 0 < C₆) (hA_ge : Real.log 2 ≤ A) (hL'_ge1 : 1 ≤ L')
    (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδ₀_small : δ₀ ≤ (Real.log 2 / (61440 * C₆ + 1)) ^ 2)
    (hQ₀_gt : 5120 * C₆ + 1 ≤ Q₀)
    (hZ₀100 : 100 ≤ Z₀)
    (hZ₀_C6 : (15360 * C₆ / Real.log 2 + 1) ^ 2 ≤ Z₀)
    (hJ_ge_expr : Z₀ * (k : ℝ) ^ 4 * (1 + L' / A) ≤ (J : ℝ))
    (hδ_eq : δ = δ₀ / (k : ℝ) ^ 2)
    (hS_eq : S = (K : ℝ) / (Q₀ * (k : ℝ) ^ 2)) :
    C₆ * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
      Real.log (M_card : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
      δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) <
      A * (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_pos : 0 < A := lt_of_lt_of_le hlog2_pos hA_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hQ₀_pos : 0 < Q₀ := by linarith only [hQ₀_gt, hC₆]
  have hJ_ge_Z0k4 : Z₀ * (k : ℝ) ^ 4 ≤ (J : ℝ) := by
    have hdiv : 0 ≤ L' / A := div_nonneg (by linarith only [hL'_ge1]) (le_of_lt hA_pos)
    have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 4 := by positivity
    nlinarith only [hdiv, hnn, hJ_ge_expr]
  have hM_pos : (0 : ℝ) < (M_card : ℝ) := by
    have : 1 ≤ M_card := by
      rw [hM_card]; exact Nat.mul_pos hJ1 (Nat.choose_pos (by omega))
    exact_mod_cast (by omega : 0 < M_card)
  have hAKJ_pos : 0 < A * (K : ℝ) * (J : ℝ) := by positivity
  rw [← div_lt_div_iff_of_pos_right hAKJ_pos]
  have hterm1 : (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) / (A * (K : ℝ) * (J : ℝ)) ≤
      4 / (Z₀ * (k : ℝ)) := by
    have h1 : L' / (A * (J : ℝ)) ≤ 1 / (Z₀ * (k : ℝ) ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hLA : Z₀ * (k : ℝ) ^ 4 * (L' / A) ≤ (J : ℝ) := by
        have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 4 := by positivity
        nlinarith only [hnn, hJ_ge_expr]
      have hLA' := mul_le_mul_of_nonneg_right hLA (le_of_lt hA_pos)
      have heq : Z₀ * (k : ℝ) ^ 4 * (L' / A) * A = L' * (Z₀ * (k : ℝ) ^ 4) := by
        field_simp [ne_of_gt hA_pos]
      linarith only [hLA', heq]
    have h2 : (k : ℝ) * Real.log (2 * (k : ℝ)) / (A * (J : ℝ)) ≤ 3 / (Z₀ * (k : ℝ)) := by
      have hlog_le : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 2 * (k : ℝ) by positivity)
        linarith only [h]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hA_J : Real.log 2 * (Z₀ * (k : ℝ) ^ 4) ≤ A * (J : ℝ) :=
        mul_le_mul hA_ge hJ_ge_Z0k4 (by positivity) (le_of_lt hA_pos)
      have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9; linarith only [h]
      have hstep1 : (k : ℝ) * Real.log (2 * (k : ℝ)) * (Z₀ * (k : ℝ)) ≤ 2 * Z₀ * (k : ℝ) ^ 3 := by
        have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hlog_le hnn
        linarith only [hmul]
      have hstep2 : 2 * Z₀ * (k : ℝ) ^ 3 ≤ 3 * (Real.log 2 * (Z₀ * (k : ℝ) ^ 4)) := by
        have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 3 := by positivity
        have h32 : (2 : ℝ) ≤ 3 * Real.log 2 * (k : ℝ) := by nlinarith only [hlog2_half, hk2R]
        have hmul := mul_le_mul_of_nonneg_right h32 hnn
        linarith only [hmul]
      linarith only [hstep1, hstep2, hA_J]
    have hsimp : (K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) / (A * (K : ℝ) * (J : ℝ)) =
        L' / (A * (J : ℝ)) + (k : ℝ) * Real.log (2 * (k : ℝ)) / (A * (J : ℝ)) := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hA_pos, ne_of_gt hJ_pos]
    have h1' : 1 / (Z₀ * (k : ℝ) ^ 4) ≤ 1 / (Z₀ * (k : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 :=
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hk2R]) (by norm_num)
      exact mul_le_mul_of_nonneg_left hk_le_k4 (by linarith only [hZ₀100])
    have hadd : 1 / (Z₀ * (k : ℝ)) + 3 / (Z₀ * (k : ℝ)) = 4 / (Z₀ * (k : ℝ)) := by ring
    linarith only [hsimp, h1, h1', h2, hadd]
  have hterm2 : Real.log (M_card : ℝ) / (A * (K : ℝ) * (J : ℝ)) ≤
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
    have hpart1 : Real.log (J : ℝ) / (A * (K : ℝ) * (J : ℝ)) ≤
        2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) := by
      have hlogJ : Real.log (J : ℝ) ≤ 2 * Real.sqrt (J : ℝ) := padic_log_bound_sqrt hJ_pos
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
      have hAK_ge : Real.log 2 * 1 ≤ A * (K : ℝ) :=
        mul_le_mul hA_ge (by exact_mod_cast hK1) (by norm_num) (le_of_lt hA_pos)
      calc Real.log (J : ℝ) / (A * (K : ℝ) * (J : ℝ))
          = (Real.log (J : ℝ) / (J : ℝ)) / (A * (K : ℝ)) := by ring
        _ ≤ (2 / (Real.sqrt Z₀ * (k : ℝ) ^ 2)) / (Real.log 2) := by
            refine div_le_div₀ (by positivity) h1 hlog2_pos (by linarith only [hAK_ge])
        _ ≤ 2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) := by
            have hsimp1 : (2 / (Real.sqrt Z₀ * (k : ℝ) ^ 2)) / Real.log 2 =
                2 / (Real.log 2 * Real.sqrt Z₀ * (k : ℝ) ^ 2) := by ring
            have hsimp2 : 2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) =
                2 / (Real.log 2 * Real.sqrt Z₀ * (k : ℝ)) := by ring
            rw [hsimp1, hsimp2]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
            exact mul_le_mul_of_nonneg_left hk_le_k2 (by positivity)
    have hpart2 : (k : ℝ) * Real.log (2 * (K : ℝ)) / (A * (K : ℝ) * (J : ℝ)) ≤
        2 / (Real.log 2 * Z₀) / (k : ℝ) := by
      have hlogK : Real.log (2 * (K : ℝ)) / (K : ℝ) ≤ 2 :=
        padic_log_div_self_le (by exact_mod_cast hK1)
      have hAJ : Real.log 2 * (Z₀ * (k : ℝ) ^ 4) ≤ A * (J : ℝ) :=
        mul_le_mul hA_ge hJ_ge_Z0k4 (by positivity) (le_of_lt hA_pos)
      calc (k : ℝ) * Real.log (2 * (K : ℝ)) / (A * (K : ℝ) * (J : ℝ))
          = (k : ℝ) * (Real.log (2 * (K : ℝ)) / (K : ℝ)) / (A * (J : ℝ)) := by ring
        _ ≤ (k : ℝ) * 2 / (Real.log 2 * (Z₀ * (k : ℝ) ^ 4)) := by
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogK (by positivity))
              (by positivity) hAJ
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
    have hdiv_le : Real.log (M_card : ℝ) / (A * (K : ℝ) * (J : ℝ)) ≤
        Real.log (J : ℝ) / (A * (K : ℝ) * (J : ℝ)) +
          (k : ℝ) * Real.log (2 * (K : ℝ)) / (A * (K : ℝ) * (J : ℝ)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlogM_le (le_of_lt hAKJ_pos)
    have hadd_div : 2 / (Real.log 2 * Real.sqrt Z₀) / (k : ℝ) +
        2 / (Real.log 2 * Z₀) / (k : ℝ) =
        (2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) / (k : ℝ) := by ring
    linarith only [hdiv_le, hpart1, hpart2, hadd_div]
  have hterm3 : A * (k : ℝ) * (J : ℝ) * S / (A * (K : ℝ) * (J : ℝ)) = 1 / (Q₀ * (k : ℝ)) := by
    rw [hS_eq]
    field_simp [ne_of_gt hA_pos, ne_of_gt hK_pos, ne_of_gt hJ_pos, ne_of_gt hk_pos, ne_of_gt hQ₀_pos]
  have hterm4 : δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) / (A * (K : ℝ) * (J : ℝ)) ≤
      12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ)) := by
    have hsimp : δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) / (A * (K : ℝ) * (J : ℝ)) =
        δ * Real.log (Real.exp 1 / δ) / A := by
      field_simp [ne_of_gt hK_pos, ne_of_gt hJ_pos, ne_of_gt hA_pos]
    rw [hsimp]
    have hlog_ed : Real.log (Real.exp 1 / δ) =
        Real.log (Real.exp 1 / δ₀) + 2 * Real.log (k : ℝ) := by
      have heq : Real.exp 1 / δ = (Real.exp 1 / δ₀) * (k : ℝ) ^ 2 := by
        rw [hδ_eq]; field_simp [ne_of_gt hδ₀0, ne_of_gt hk_pos]
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog_ed0 : Real.log (Real.exp 1 / δ₀) ≤ 4 / Real.sqrt δ₀ := by
      have h1 := padic_log_bound_sqrt (show 0 < Real.exp 1 / δ₀ by positivity)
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
          _ ≤ 4 * Real.sqrt δ₀ / (k : ℝ) := by
              refine div_le_div_of_nonneg_left (by positivity) hk_pos (by nlinarith only [hk2R])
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
    calc δ * Real.log (Real.exp 1 / δ) / A
        ≤ (12 * Real.sqrt δ₀ / (k : ℝ)) / Real.log 2 :=
          div_le_div₀ (by positivity) hnum hlog2_pos hA_ge
      _ = 12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ)) := by ring
  have hC6_t1 : C₆ * (4 / (Z₀ * (k : ℝ))) < 1 / (2560 * (k : ℝ)) := by
    have hZ_gt : 15360 * C₆ / Real.log 2 + 1 ≤ Real.sqrt Z₀ := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hZ₀100])]
      exact hZ₀_C6
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h := Real.log_two_lt_d9; linarith only [h]
    have hZ_gt' : 15360 * C₆ < Z₀ := by
      have hsq1 : 1 ≤ Real.sqrt Z₀ := by
        rw [Real.le_sqrt (by norm_num) (by linarith only [hZ₀100])]; linarith only [hZ₀100]
      have hsq_le : Real.sqrt Z₀ ≤ Z₀ := by
        have hsq := Real.mul_self_sqrt (show 0 ≤ Z₀ by linarith only [hZ₀100])
        nlinarith only [hsq, hsq1]
      have hlt1 : 15360 * C₆ < 15360 * C₆ / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]; nlinarith only [hC₆, hlog2_lt1]
      linarith only [hlt1, hZ_gt, hsq_le]
    rw [show C₆ * (4 / (Z₀ * (k : ℝ))) = (4 * C₆ / Z₀) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    rw [div_lt_iff₀ (by linarith only [hZ₀100])]
    linarith only [hZ_gt', hC₆]
  have hC6_t2 : C₆ * ((2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) / (k : ℝ)) <
      1 / (2560 * (k : ℝ)) := by
    have hsqZ_pos : 0 < Real.sqrt Z₀ := Real.sqrt_pos.mpr (by linarith only [hZ₀100])
    have hZ_sq : 15360 * C₆ / Real.log 2 + 1 ≤ Real.sqrt Z₀ := by
      rw [Real.le_sqrt (by positivity) (by linarith only [hZ₀100])]
      exact hZ₀_C6
    have hsq_le_Z : Real.sqrt Z₀ ≤ Z₀ := by
      have h1 : 1 ≤ Real.sqrt Z₀ := by
        rw [Real.le_sqrt (by norm_num) (by linarith only [hZ₀100])]; linarith only [hZ₀100]
      have hsq := Real.mul_self_sqrt (show 0 ≤ Z₀ by linarith only [hZ₀100])
      nlinarith only [hsq, h1]
    have hfrac1 : 2 / (Real.log 2 * Real.sqrt Z₀) < 1 / (7680 * C₆) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : 15360 * C₆ < Real.log 2 * Real.sqrt Z₀ := by
        have hmul := mul_le_mul_of_nonneg_left hZ_sq (le_of_lt hlog2_pos)
        have hsimp : Real.log 2 * (15360 * C₆ / Real.log 2 + 1) = 15360 * C₆ + Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]
        linarith only [hmul, hsimp, hlog2_pos]
      linarith only [h1]
    have hfrac2 : 2 / (Real.log 2 * Z₀) ≤ 2 / (Real.log 2 * Real.sqrt Z₀) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hsq_le_Z (le_of_lt hlog2_pos)
    rw [show C₆ * ((2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) / (k : ℝ)) =
        (C₆ * (2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀))) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    have hsum : C₆ * (2 / (Real.log 2 * Real.sqrt Z₀) + 2 / (Real.log 2 * Z₀)) <
        C₆ * (2 / (7680 * C₆)) := by
      refine mul_lt_mul_of_pos_left ?_ hC₆
      have h2f : 1 / (7680 * C₆) + 1 / (7680 * C₆) = 2 / (7680 * C₆) := by ring
      linarith only [hfrac1, hfrac2, h2f]
    have heq : C₆ * (2 / (7680 * C₆)) = 1 / 3840 := by field_simp [ne_of_gt hC₆]; norm_num
    linarith only [hsum, heq]
  have hC6_t3 : C₆ * (1 / (Q₀ * (k : ℝ))) < 1 / (2560 * (k : ℝ)) := by
    rw [show C₆ * (1 / (Q₀ * (k : ℝ))) = (C₆ / Q₀) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    rw [div_lt_iff₀ hQ₀_pos]
    linarith only [hQ₀_gt, hC₆]
  have hC6_t4 : C₆ * (12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ))) < 1 / (2560 * (k : ℝ)) := by
    have hsqd : Real.sqrt δ₀ ≤ Real.log 2 / (61440 * C₆ + 1) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, hδ₀_small⟩
    rw [show C₆ * (12 * Real.sqrt δ₀ / (Real.log 2 * (k : ℝ))) =
        (12 * C₆ * Real.sqrt δ₀ / Real.log 2) / (k : ℝ) by ring,
      show 1 / (2560 * (k : ℝ)) = (1 / 2560) / (k : ℝ) by ring]
    refine div_lt_div_of_pos_right ?_ hk_pos
    calc 12 * C₆ * Real.sqrt δ₀ / Real.log 2
        ≤ 12 * C₆ * (Real.log 2 / (61440 * C₆ + 1)) / Real.log 2 := by gcongr
      _ = 12 * C₆ / (61440 * C₆ + 1) := by field_simp [ne_of_gt hlog2_pos]
      _ < 1 / 2560 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hC₆]
  have h1 : C₆ * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
        Real.log (M_card : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
        δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) / (A * (K : ℝ) * (J : ℝ)) =
      C₆ * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) / (A * (K : ℝ) * (J : ℝ)) +
        Real.log (M_card : ℝ) / (A * (K : ℝ) * (J : ℝ)) +
        A * (k : ℝ) * (J : ℝ) * S / (A * (K : ℝ) * (J : ℝ)) +
        δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) / (A * (K : ℝ) * (J : ℝ))) := by ring
  have h2 : A * (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) / (A * (K : ℝ) * (J : ℝ)) =
      1 / (640 * (k : ℝ)) := by field_simp [ne_of_gt hAKJ_pos]
  rw [h1, h2]
  have hsum := add_le_add (add_le_add (add_le_add hterm1 hterm2) (le_of_eq hterm3)) hterm4
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hC₆)
  have hfour : 1 / (2560 * (k : ℝ)) + 1 / (2560 * (k : ℝ)) + 1 / (2560 * (k : ℝ)) +
      1 / (2560 * (k : ℝ)) = 1 / (640 * (k : ℝ)) := by ring
  linarith only [hmul, hC6_t1, hC6_t2, hC6_t3, hC6_t4, hfour]

/-- Polynomial basis factorization of the truncated `p`-adic matrix `𝒜̃₀`. -/
private lemma trunc_transformed_factorization
    {E : Type*} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))
    {k K J T U b₀ : ℕ} (hk : 2 ≤ k)
    {ColS : Type*}
    (y : ColS → Fin (k - 1) → ℤ)
    (g_coeff : Fin (k - 1) → v.adicCompletion E)
    (cols : RowIdx k K J → ColS × Fin (T + 1)) :
    let F := v.adicCompletion E
    let g : (Fin (k - 1) → ℤ) → F := fun yv => ∑ r : Fin (k - 1), (yv r : F) * g_coeff r
    let truncRaw : RowIdx k K J → ColS → ℕ → F := fun row s t' =>
      if t' < row.i then 0
      else (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) *
        ∑ H ∈ Finset.range U,
          if t' - row.i ≤ H then
            (row.j : F) ^ H * (g (y s)) ^ (H - (t' - row.i)) /
              (((H - (t' - row.i)).factorial : ℕ) : F)
          else 0
    let A_tilde : Matrix (RowIdx k K J) (RowIdx k K J) F :=
      Matrix.of fun row col =>
        (lcmUpto b₀ : F) ^ row.i *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : F) * truncRaw row (cols col).1 t'
    ∃ (κ : Type) (_ : Fintype κ),
      Fintype.card κ = (K + U + 1) * Nat.choose (K + k - 1) (k - 1) ∧
      ∃ (P : Matrix (RowIdx k K J) κ F) (Q : Matrix κ (RowIdx k K J) F),
        A_tilde = P * Q := by
  classical
  intro F g truncRaw A_tilde
  have : CharZero F :=
    charZero_of_injective_algebraMap (algebraMap E F).injective
  let ExpIdx := { β : Fin (k - 1) → Fin (K + 1) // ∑ r, (β r).1 ≤ K }
  let κ := Fin (K + U + 1) × ExpIdx
  -- Prove card ExpIdx = Nat.choose (K + k - 1) (k - 1) using card_rowIdx with J = 1
  have hcard_exp : Fintype.card ExpIdx = Nat.choose (K + (k - 1)) (k - 1) := by
    have hk1 : 1 ≤ k - 1 := by omega
    have hrow := card_rowIdx (k - 1) K 1 hk1
    -- Actually prove directly via card_rowIdx: RowIdx k K 1 has card C(K + k, k),
    -- so RowIdx (k - 1) K 1 has card C(K + k - 1, k - 1) — let's build an equiv!
    have hsub : k - 1 - 1 + 1 = k - 1 := by omega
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
              have hk2 : k - 1 = (k - 2) + 1 := by omega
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
  refine ⟨κ, inferInstance, hcard_κ, ?_⟩
  -- Build polynomial f_row ∈ Polynomial (MvPolynomial (Fin (k - 1)) F)
  let PolyY := MvPolynomial (Fin (k - 1)) F
  let gPoly : PolyY := ∑ r : Fin (k - 1), MvPolynomial.C (g_coeff r) * MvPolynomial.X r
  let binomPoly : (Fin (k - 1) → ℕ) → PolyY := fun ν =>
    ∏ r : Fin (k - 1),
      (∏ q ∈ Finset.range (ν r), (MvPolynomial.X r - MvPolynomial.C (q : F))) *
        MvPolynomial.C (((ν r).factorial : F)⁻¹)
  let fPoly : RowIdx k K J → Polynomial PolyY := fun row =>
    Polynomial.C (binomPoly row.nu) *
      ((Polynomial.X - Polynomial.C gPoly) ^ row.i *
        Polynomial.C (MvPolynomial.C ((row.i.factorial : F)⁻¹))) *
      ∑ H ∈ Finset.range U,
        Polynomial.C (MvPolynomial.C ((row.j : F) ^ H / (H.factorial : F))) * Polynomial.X ^ H
  let toFinsupp : ExpIdx → (Fin (k - 1) →₀ ℕ) := fun β =>
    Finsupp.equivFunOnFinite.symm (fun r => (β.1 r).1)
  -- Degree bounds on fPoly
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
    calc ∑ q ∈ Finset.range (ν r), (MvPolynomial.X r - MvPolynomial.C (q : F)).totalDegree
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
    -- Expand fPoly row as C (binomPoly row.nu * C (i!⁻¹)) * (X - C gPoly)^i * ∑_H C(...) X^H
    have hcoeff : (fPoly row).coeff d =
        ∑ H ∈ Finset.range U,
          if H ≤ d then
            binomPoly row.nu *
              (((Polynomial.X - Polynomial.C gPoly) ^ row.i).coeff (d - H) *
                MvPolynomial.C ((row.i.factorial : F)⁻¹)) *
              MvPolynomial.C ((row.j : F) ^ H / (H.factorial : F))
          else 0 := by
      simp only [fPoly, Finset.mul_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun H _ => ?_
      have hrearr :
          Polynomial.C (binomPoly row.nu) *
            ((Polynomial.X - Polynomial.C gPoly) ^ row.i *
              Polynomial.C (MvPolynomial.C ((row.i.factorial : F)⁻¹))) *
            (Polynomial.C (MvPolynomial.C ((row.j : F) ^ H / (H.factorial : F))) * Polynomial.X ^ H) =
          (Polynomial.C (binomPoly row.nu) *
            (((Polynomial.X - Polynomial.C gPoly) ^ row.i *
              Polynomial.C (MvPolynomial.C ((row.i.factorial : F)⁻¹))) *
            Polynomial.C (MvPolynomial.C ((row.j : F) ^ H / (H.factorial : F))))) * Polynomial.X ^ H := by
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
            MvPolynomial.C ((row.i.factorial : F)⁻¹)) *
          MvPolynomial.C ((row.j : F) ^ H / (H.factorial : F))) ≤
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
        (Polynomial.C (MvPolynomial.C ((row.j : F) ^ H / (H.factorial : F)) : PolyY) *
          Polynomial.X ^ H)).natDegree ≤ U := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun H hH => ?_
      have hHU : H ≤ U := le_of_lt (Finset.mem_range.mp hH)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_X_pow_le H) hHU)
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hdeg_left : (Polynomial.C (binomPoly row.nu) *
        ((Polynomial.X - Polynomial.C gPoly) ^ row.i *
          Polynomial.C (MvPolynomial.C ((row.i.factorial : F)⁻¹) : PolyY))).natDegree ≤ row.i := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact hdeg1
    have hsum_deg := Nat.add_le_add hdeg_left hdeg2
    omega
  -- Define P and Q
  let P_raw : RowIdx k K J → κ → F := fun row idx =>
    ((fPoly row).coeff idx.1.1).coeff (toFinsupp idx.2)
  let Q_raw : κ → ColS → ℕ → F := fun idx s t' =>
    (t'.factorial : F) *
      (∏ r : Fin (k - 1), (y s r : F) ^ (idx.2.1 r).1) *
      (Polynomial.taylor (g (y s)) (Polynomial.X ^ idx.1.1)).coeff t'
  let P : Matrix (RowIdx k K J) κ F :=
    Matrix.of fun row idx => (lcmUpto b₀ : F) ^ row.i * P_raw row idx
  let Q : Matrix κ (RowIdx k K J) F :=
    Matrix.of fun idx col =>
      ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
        ((chimPoly b₀ (cols col).2.1).coeff t' : F) * Q_raw idx (cols col).1 t'
  refine ⟨P, Q, ?_⟩
  -- Key identity: for every row, s, t', ∑ idx, P_raw row idx * Q_raw idx s t' = truncRaw row s t'
  have hfactor_raw : ∀ (row : RowIdx k K J) (s : ColS) (t' : ℕ),
      ∑ idx : κ, P_raw row idx * Q_raw idx s t' = truncRaw row s t' := by
    intro row s t'
    let evalY : PolyY →+* F := MvPolynomial.eval (fun r => (y s r : F))
    -- Part A: ∑ idx, P_raw row idx * Q_raw idx s t' = t'! * [x^{t'}] taylor(g(y s))((fPoly row).map evalY)
    have hsum_eq : ∑ idx : κ, P_raw row idx * Q_raw idx s t' =
        (t'.factorial : F) *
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
            ∑ β : ExpIdx, P_raw row (d, β) * ∏ r : Fin (k - 1), (y s r : F) ^ (β.1 r).1 := by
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
    -- Part B: Compute t'! * [x^{t'}] taylor(g(y s))((fPoly row).map evalY) = truncRaw row s t'
    have hmap_eval : (fPoly row).map evalY =
        Polynomial.C (mvIntBinom (y s) row.nu : F) *
          ((Polynomial.X - Polynomial.C (g (y s))) ^ row.i *
            Polynomial.C ((row.i.factorial : F)⁻¹)) *
          ∑ H ∈ Finset.range U,
            Polynomial.C ((row.j : F) ^ H / (H.factorial : F)) * Polynomial.X ^ H := by
      have hbinom_eval : evalY (binomPoly row.nu) = (mvIntBinom (y s) row.nu : F) := by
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
        have hfac_ne_F : ((row.nu r).factorial : F) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hdiv_Z : intBinom (y s r) (row.nu r) = k_int := by
          unfold intBinom
          rw [hk_int, Int.mul_ediv_cancel_left _ hfac_ne_Z]
        rw [hdiv_Z]
        have hk_F : (∏ q ∈ Finset.range (row.nu r), ((y s r : F) - (q : F))) =
            ((row.nu r).factorial : F) * (k_int : F) := by
          have := congr_arg (Int.cast (R := F)) hk_int
          simpa [Int.cast_prod] using this
        have heval_l :
            (∏ x ∈ Finset.range (row.nu r),
              (evalY (MvPolynomial.X r) - evalY (MvPolynomial.C (x : F)))) *
              evalY (MvPolynomial.C (((row.nu r).factorial : F)⁻¹)) =
            (∏ q ∈ Finset.range (row.nu r), ((y s r : F) - (q : F))) *
              (((row.nu r).factorial : F)⁻¹) := by
          dsimp only [evalY, PolyY]
          simp_rw [MvPolynomial.eval_X, MvPolynomial.eval_C]
        rw [heval_l, hk_F, mul_assoc, mul_comm (k_int : F), ← mul_assoc, mul_inv_cancel₀ hfac_ne_F, one_mul]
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
        (Polynomial.C (mvIntBinom (y s) row.nu : F) *
          (Polynomial.X ^ row.i * Polynomial.C ((row.i.factorial : F)⁻¹)) *
          ∑ H ∈ Finset.range U,
            Polynomial.taylor (g (y s))
              (Polynomial.C ((row.j : F) ^ H / (H.factorial : F)) * Polynomial.X ^ H)).coeff t' =
        if t' < row.i then 0
        else (mvIntBinom (y s) row.nu : F) * ((row.i.factorial : F)⁻¹) *
          ∑ H ∈ Finset.range U,
            ((row.j : F) ^ H / (H.factorial : F)) *
              ((H.choose (t' - row.i) : F) * (g (y s)) ^ (H - (t' - row.i))) := by
      have hrearr :
          Polynomial.C (mvIntBinom (y s) row.nu : F) *
            (Polynomial.X ^ row.i * Polynomial.C ((row.i.factorial : F)⁻¹)) *
            ∑ H ∈ Finset.range U,
              Polynomial.taylor (g (y s))
                (Polynomial.C ((row.j : F) ^ H / (H.factorial : F)) * Polynomial.X ^ H) =
          Polynomial.C ((mvIntBinom (y s) row.nu : F) * ((row.i.factorial : F)⁻¹)) *
            (Polynomial.X ^ row.i *
              ∑ H ∈ Finset.range U,
                Polynomial.C ((row.j : F) ^ H / (H.factorial : F)) *
                  (Polynomial.X + Polynomial.C (g (y s))) ^ H) := by
        rw [Polynomial.C_mul]
        have hsum_t : ∀ H, Polynomial.taylor (g (y s))
            (Polynomial.C ((row.j : F) ^ H / (H.factorial : F)) * Polynomial.X ^ H) =
            Polynomial.C ((row.j : F) ^ H / (H.factorial : F)) *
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
            (Polynomial.X ^ m * Polynomial.C (g (y s)) ^ (H - m) * (H.choose m : Polynomial F)).coeff
              (t' - row.i) =
            if m = t' - row.i then (H.choose m : F) * (g (y s)) ^ (H - m) else 0 := by
          intro m _
          have hpoly : Polynomial.X ^ m * Polynomial.C (g (y s)) ^ (H - m) *
              (H.choose m : Polynomial F) =
              Polynomial.C ((H.choose m : F) * (g (y s)) ^ (H - m)) * Polynomial.X ^ m := by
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
      have hfac_i_ne : (row.i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_ti_ne : ((t' - row.i).factorial : F) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hchoose_t : (t'.factorial : F) * (row.i.factorial : F)⁻¹ =
          (Nat.choose t' row.i : F) * ((t' - row.i).factorial : F) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hlt
        have hcast : (Nat.choose t' row.i : F) * (row.i.factorial : F) * ((t' - row.i).factorial : F) =
            (t'.factorial : F) := by exact_mod_cast hnat
        calc (t'.factorial : F) * (row.i.factorial : F)⁻¹
            = ((Nat.choose t' row.i : F) * (row.i.factorial : F) * ((t' - row.i).factorial : F)) *
                (row.i.factorial : F)⁻¹ := by rw [hcast]
          _ = (Nat.choose t' row.i : F) * ((t' - row.i).factorial : F) *
                ((row.i.factorial : F) * (row.i.factorial : F)⁻¹) := by ring
          _ = (Nat.choose t' row.i : F) * ((t' - row.i).factorial : F) := by
                rw [mul_inv_cancel₀ hfac_i_ne, mul_one]
      have hpre_eq : (t'.factorial : F) * ((mvIntBinom (y s) row.nu : F) * (row.i.factorial : F)⁻¹) =
          (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) * ((t' - row.i).factorial : F) := by
        calc (t'.factorial : F) * ((mvIntBinom (y s) row.nu : F) * (row.i.factorial : F)⁻¹)
            = (mvIntBinom (y s) row.nu : F) * ((t'.factorial : F) * (row.i.factorial : F)⁻¹) := by ring
          _ = (mvIntBinom (y s) row.nu : F) * ((Nat.choose t' row.i : F) * ((t' - row.i).factorial : F)) := by
                rw [hchoose_t]
          _ = (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) * ((t' - row.i).factorial : F) := by ring
      calc (t'.factorial : F) *
              ((mvIntBinom (y s) row.nu : F) * (row.i.factorial : F)⁻¹ *
                ∑ H ∈ Finset.range U,
                  (row.j : F) ^ H / (H.factorial : F) *
                    ((H.choose (t' - row.i) : F) * g (y s) ^ (H - (t' - row.i))))
          = ((t'.factorial : F) * ((mvIntBinom (y s) row.nu : F) * (row.i.factorial : F)⁻¹)) *
              ∑ H ∈ Finset.range U,
                (row.j : F) ^ H / (H.factorial : F) *
                  ((H.choose (t' - row.i) : F) * g (y s) ^ (H - (t' - row.i))) := by rw [← mul_assoc]
        _ = (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) *
              ∑ H ∈ Finset.range U,
                ((t' - row.i).factorial : F) *
                  ((row.j : F) ^ H / (H.factorial : F) *
                    ((H.choose (t' - row.i) : F) * g (y s) ^ (H - (t' - row.i)))) := by
              rw [hpre_eq, mul_assoc, Finset.mul_sum]
        _ = (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) *
              ∑ H ∈ Finset.range U,
                if t' - row.i ≤ H then
                  (row.j : F) ^ H * g (y s) ^ (H - (t' - row.i)) /
                    (((H - (t' - row.i)).factorial : ℕ) : F)
                else 0 := by
            congr 1
            refine Finset.sum_congr rfl fun H _ => ?_
            split_ifs with hH
            · have hfac_H_ne : (H.factorial : F) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hfac_d_ne : (((H - (t' - row.i)).factorial : ℕ) : F) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hnat := Nat.choose_mul_factorial_mul_factorial hH
              have hcast : (H.choose (t' - row.i) : F) * ((t' - row.i).factorial : F) *
                  (((H - (t' - row.i)).factorial : ℕ) : F) = (H.factorial : F) := by
                exact_mod_cast hnat
              have hfrac : ((t' - row.i).factorial : F) * (H.choose (t' - row.i) : F) / (H.factorial : F) =
                  (((H - (t' - row.i)).factorial : ℕ) : F)⁻¹ := by
                rw [div_eq_iff hfac_H_ne, ← hcast]
                calc ((t' - row.i).factorial : F) * (H.choose (t' - row.i) : F)
                    = (((H - (t' - row.i)).factorial : ℕ) : F)⁻¹ *
                        ((H.choose (t' - row.i) : F) * ((t' - row.i).factorial : F)) *
                        (((H - (t' - row.i)).factorial : ℕ) : F) := by
                          rw [mul_comm (((H - (t' - row.i)).factorial : ℕ) : F)⁻¹, mul_assoc,
                            inv_mul_cancel₀ hfac_d_ne, mul_one, mul_comm]
                  _ = _ := by ring
              calc ((t' - row.i).factorial : F) *
                      ((row.j : F) ^ H / (H.factorial : F) *
                        ((H.choose (t' - row.i) : F) * g (y s) ^ (H - (t' - row.i))))
                  = ((row.j : F) ^ H * g (y s) ^ (H - (t' - row.i))) *
                      (((t' - row.i).factorial : F) * (H.choose (t' - row.i) : F) / (H.factorial : F)) := by
                        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
                _ = ((row.j : F) ^ H * g (y s) ^ (H - (t' - row.i))) *
                      (((H - (t' - row.i)).factorial : ℕ) : F)⁻¹ := by rw [hfrac]
                _ = (row.j : F) ^ H * g (y s) ^ (H - (t' - row.i)) /
                      (((H - (t' - row.i)).factorial : ℕ) : F) := by rw [div_eq_mul_inv]
            · simp [Nat.choose_eq_zero_of_lt (not_le.mp hH)]
  -- Conclude A_tilde = P * Q
  refine Matrix.ext fun row col => ?_
  simp only [A_tilde, Matrix.of_apply, Matrix.mul_apply, P, Q]
  calc (lcmUpto b₀ : F) ^ row.i *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : F) * truncRaw row (cols col).1 t'
      = (lcmUpto b₀ : F) ^ row.i *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : F) *
              ∑ idx : κ, P_raw row idx * Q_raw idx (cols col).1 t' := by
        simp_rw [hfactor_raw]
    _ = ∑ idx : κ, ((lcmUpto b₀ : F) ^ row.i * P_raw row idx) *
          ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
            ((chimPoly b₀ (cols col).2.1).coeff t' : F) * Q_raw idx (cols col).1 t' := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => ?_
        refine Finset.sum_congr rfl fun t' _ => ?_
        ring

private lemma padic_det_order_lower
    {E : Type*} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (hv_under : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {d₀ a k K J T U b₀ : ℕ} (hd₀ : 1 ≤ d₀) (ha : 1 ≤ a)
    (he_pos : 1 ≤ ramificationIdxOver v) (he_le : ramificationIdxOver v ≤ d₀)
    (hk2 : 2 ≤ k) (hK1 : 1 ≤ K) (hJ1 : 1 ≤ J) (hU1 : 1 ≤ U) (hb₀1 : 1 ≤ b₀)
    (hd0T_le_U8 : (d₀ : ℝ) * (T : ℝ) ≤ (U : ℝ) / 8)
    (hT_le_U8 : (T : ℝ) ≤ (U : ℝ) / 8)
    (hU_ge_half : ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ) / 2 ≤ (U : ℝ))
    (hU_le : (U : ℝ) ≤ ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ))
    (hJ_big : 16 * (k : ℝ) ≤ (J : ℝ))
    {ColS : Type*}
    (y : ColS → Fin (k - 1) → ℤ)
    (ψ_val : ColS → E) (ψ_b : E) (ψ_w : Fin (k - 1) → E)
    (hdecomp : ∀ s : ColS, ∃ m_s : ℤ,
      ψ_val s = ψ_b ^ m_s * ∏ idx : Fin (k - 1), (ψ_w idx) ^ (y s idx))
    (hψw_nbhd : ∀ idx : Fin (k - 1),
      ψ_w idx = 1 ∨
        max (a : ℝ) (2 * (ramificationIdxOver v : ℝ) / ((p : ℝ) - 1)) ≤
          (padicOrd v (ψ_w idx - 1) : ℝ))
    (hψs_nbhd : ∀ s : ColS,
      ψ_val s = 1 ∨
        max (a : ℝ) (2 * (ramificationIdxOver v : ℝ) / ((p : ℝ) - 1)) ≤
          (padicOrd v (ψ_val s - 1) : ℝ))
    (hord_ψb_ge : ((a * U : ℕ) : ℤ) ≤ padicOrd v (ψ_b - 1))
    (cols : RowIdx k K J → ColS × Fin (T + 1))
    (hΔ_ne : (Matrix.of fun (row col : RowIdx k K J) =>
      transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
        row.nu row.i row.j (cols col).2.1).det ≠ 0) :
    ((a : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) * (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) ≤
      (padicOrd v (Matrix.of fun (row col : RowIdx k K J) =>
        transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
          row.nu row.i row.j (cols col).2.1).det : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal : ℝ) / (Fintype.card (RowIdx k K J) : ℝ) := by
  classical
  let F := v.adicCompletion E
  let emb : E →+* F := algebraMap E F
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  set P_val : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hP_pos : 0 < P_val := lt_of_lt_of_le (Real.log_pos one_lt_two) (log_two_le_log_absNorm v)
  set A : ℝ := (a : ℝ) * P_val
  have hA_pos : 0 < A := mul_pos ha_pos hP_pos
  set η : ℝ := (1 : ℝ) / (40 * (k : ℝ))
  let R_ord : ℝ := max (a : ℝ) (2 * (ramificationIdxOver v : ℝ) / ((p : ℝ) - 1))
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith only [this]
  have hR_margin : (a : ℝ) / 2 ≤ R_ord - (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1) := by
    change (a : ℝ) / 2 ≤ max (a : ℝ) (2 * (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)) -
      (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)
    have h2e : 2 * (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1) =
        2 * ((v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)) := mul_div_assoc _ _ _
    by_cases hcmp : (a : ℝ) ≤ 2 * (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)
    · rw [max_eq_right hcmp]; linarith only [hcmp, h2e]
    · push Not at hcmp; rw [max_eq_left (le_of_lt hcmp)]; linarith only [hcmp, h2e]
  have hR_disk : ∀ x : F, OrderGe v x R_ord → InExpDisk v p x := by
    intro x hx
    rw [inExpDisk_iff]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have h1 : R_ord ≤ (compOrder v x : ℝ) := hx.le_compOrder hx0
      have h2 : 2 * (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1) ≤ (compOrder v x : ℝ) :=
        le_trans (le_max_right _ _) h1
      have he1 : (1 : ℝ) ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) := by exact_mod_cast he_pos
      have h3 : (v.asIdeal.ramificationIdx ℤ : ℝ) < ((p : ℝ) - 1) * (compOrder v x : ℝ) := by
        rw [div_le_iff₀ hp1_pos] at h2
        linarith only [h2, he1]
      exact_mod_cast h3
  let g_coeff : Fin (k - 1) → F := fun idx => padicLogOneAdd v (emb (ψ_w idx) - 1)
  have hψw_ord : ∀ idx : Fin (k - 1), OrderGe v (emb (ψ_w idx) - 1) R_ord := by
    intro idx
    rcases hψw_nbhd idx with h1 | hord
    · rw [h1, map_one, sub_self]; exact orderGe_zero v R_ord
    · rw [orderGe_iff]
      intro hne
      have heq : emb (ψ_w idx) - 1 = emb (ψ_w idx - 1) := by rw [map_sub, map_one]
      rw [heq, compOrder_algebraMap, localOrder_eq_padicOrd]
      exact hord
  have hg_coeff_ord : ∀ idx : Fin (k - 1), OrderGe v (g_coeff idx) R_ord := by
    intro idx
    rw [orderGe_iff]
    intro hne
    have hdisk := hR_disk _ (hψw_ord idx)
    have hy0 : emb (ψ_w idx) - 1 ≠ 0 := by
      intro h0; apply hne; simp [g_coeff, h0]
    rw [(padicLogOneAdd_compOrder v hp hv_under hdisk hy0).2]
    exact (hψw_ord idx).le_compOrder hy0
  let g : (Fin (k - 1) → ℤ) → F := fun yv => ∑ idx : Fin (k - 1), (yv idx : F) * g_coeff idx
  have hg_ord : ∀ yv : Fin (k - 1) → ℤ, OrderGe v (g yv) R_ord := by
    intro yv
    refine OrderGe.sum Finset.univ _ R_ord fun idx _ => ?_
    have h := (orderGe_intCast v (yv idx)).mul (hg_coeff_ord idx)
    rwa [zero_add] at h
  have hexp_g : ∀ s : ColS,
      padicExp v (g (y s)) = ∏ idx : Fin (k - 1), (emb (ψ_w idx)) ^ (y s idx) := by
    intro s
    have hprod_exp : ∀ (S_set : Finset (Fin (k - 1))),
        padicExp v (∑ idx ∈ S_set, (y s idx : F) * g_coeff idx) =
          ∏ idx ∈ S_set, (emb (ψ_w idx)) ^ (y s idx) := by
      intro S_set
      induction S_set using Finset.induction_on with
      | empty => simp
      | @insert idx S_rest hni ih =>
        rw [Finset.sum_insert hni, Finset.prod_insert hni]
        have hd1 : InExpDisk v p ((y s idx : F) * g_coeff idx) :=
          (hR_disk _ (hg_coeff_ord idx)).mul_intCast hp (y s idx)
        have hd2 : InExpDisk v p (∑ j ∈ S_rest, (y s j : F) * g_coeff j) := by
          refine hR_disk _ (OrderGe.sum S_rest _ R_ord fun j _ => ?_)
          have h := (orderGe_intCast v (y s j)).mul (hg_coeff_ord j)
          rwa [zero_add] at h
        rw [padicExp_add v hp hv_under hd1 hd2, ih,
          padicExp_zsmul v hp hv_under (hR_disk _ (hg_coeff_ord idx)) (y s idx)]
        congr 1
        have hinv := padicExp_padicLogOneAdd v hp hv_under (hR_disk _ (hψw_ord idx))
        have h1 : 1 + (emb (ψ_w idx) - 1) = emb (ψ_w idx) := by ring
        rw [h1] at hinv
        rw [hinv]
    exact hprod_exp Finset.univ
  let truncRaw : RowIdx k K J → ColS → ℕ → F := fun row s t' =>
    if t' < row.i then 0
    else (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) *
      ∑ H ∈ Finset.range U,
        if t' - row.i ≤ H then
          (row.j : F) ^ H * (g (y s)) ^ (H - (t' - row.i)) /
            (((H - (t' - row.i)).factorial : ℕ) : F)
        else 0
  have hψb_sub_ord : OrderGe v (emb ψ_b - 1) ((a : ℝ) * (U : ℝ)) := by
    rw [orderGe_iff]
    intro hne
    have heq : emb ψ_b - 1 = emb (ψ_b - 1) := by rw [map_sub, map_one]
    rw [heq, compOrder_algebraMap, localOrder_eq_padicOrd]
    have : ((a * U : ℕ) : ℝ) ≤ (padicOrd v (ψ_b - 1) : ℝ) := by exact_mod_cast hord_ψb_ge
    simpa [Nat.cast_mul] using this
  have hdiff_raw : ∀ (row : RowIdx k K J) (s : ColS) (t' : ℕ),
      t' ≤ T →
      OrderGe v
        (emb (interpEntry (y s) (ψ_val s) row.nu row.i row.j t') - truncRaw row s t')
        ((a : ℝ) * ((U : ℝ) - (T : ℝ)) / 2) := by
    intro row s t' ht'T
    unfold interpEntry
    dsimp only [truncRaw]
    split_ifs with hlt
    · simp
    · push Not at hlt
      obtain ⟨m_s, hm_s⟩ := hdecomp s
      have hψs_eq : emb (ψ_val s) = (emb ψ_b) ^ m_s * padicExp v (g (y s)) := by
        rw [hexp_g s, hm_s, emb.map_mul, map_zpow₀, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun idx _ => map_zpow₀ emb _ _
      have hψs_pow : (emb (ψ_val s)) ^ row.j =
          (emb ψ_b) ^ ((row.j : ℤ) * m_s) * padicExp v ((row.j : F) * g (y s)) := by
        rw [hψs_eq, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm m_s]
        congr 1
        rw [← zpow_natCast, ← padicExp_zsmul v hp hv_under (hR_disk _ (hg_ord (y s))) (row.j : ℤ),
          Int.cast_natCast]
      set q := t' - row.i
      have hq_le_T : q ≤ T := le_trans (Nat.sub_le t' row.i) ht'T
      have htrunc_eq :
          (∑ H ∈ Finset.range U,
            if q ≤ H then (row.j : F) ^ H * g (y s) ^ (H - q) / (((H - q).factorial : ℕ) : F)
            else 0) =
          (row.j : F) ^ q *
            ∑ N ∈ Finset.range (U - q), ((row.j : F) * g (y s)) ^ N / (N.factorial : F) := by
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
      have hemb_interp : emb ((mvIntBinom (y s) row.nu : E) * (Nat.choose t' row.i : E) *
          (row.j : E) ^ q * (ψ_val s) ^ row.j) =
          (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) *
            (row.j : F) ^ q * (emb (ψ_val s)) ^ row.j := by
        rw [emb.map_mul, emb.map_mul, emb.map_mul, emb.map_pow, emb.map_pow,
          map_intCast emb, map_natCast emb, map_natCast emb]
      rw [hemb_interp, hψs_pow, htrunc_eq]
      set pre : F := (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) * (row.j : F) ^ q
      have hpre_ord : OrderGe v pre 0 := by
        have h1 := orderGe_intCast v (mvIntBinom (y s) row.nu)
        have h2 := orderGe_natCast v (Nat.choose t' row.i)
        have h3 := (orderGe_natCast v row.j).pow q
        have h12 := h1.mul h2
        rw [zero_add] at h12
        have h123 := h12.mul h3
        rw [zero_add, mul_zero] at h123
        exact h123
      have hsplit :
          pre * ((emb ψ_b) ^ ((row.j : ℤ) * m_s) * padicExp v ((row.j : F) * g (y s))) -
          (mvIntBinom (y s) row.nu : F) * (Nat.choose t' row.i : F) *
            ((row.j : F) ^ q * ∑ N ∈ Finset.range (U - q),
              ((row.j : F) * g (y s)) ^ N / (N.factorial : F)) =
          pre * (((emb ψ_b) ^ ((row.j : ℤ) * m_s) - 1) * padicExp v ((row.j : F) * g (y s)) +
            (padicExp v ((row.j : F) * g (y s)) -
              ∑ N ∈ Finset.range (U - q),
                ((row.j : F) * g (y s)) ^ N / (N.factorial : F))) := by
        simp only [pre]; ring
      rw [hsplit]
      have hjg_ord : OrderGe v ((row.j : F) * g (y s)) R_ord := by
        have h := (orderGe_natCast v row.j).mul (hg_ord (y s))
        rwa [zero_add] at h
      have hT_le_U : (T : ℝ) ≤ (U : ℝ) := by
        have hU0 : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U
        linarith only [hT_le_U8, hU0]
      have hdiff_core := orderGe_exp_trunc_diff v hp hv_under ha hU1 hq_le_T hT_le_U
        hR_margin hR_disk hψb_sub_ord hjg_ord ((row.j : ℤ) * m_s)
      have hcomb := hpre_ord.mul hdiff_core
      rwa [zero_add] at hcomb
  let M_tilde : Matrix (RowIdx k K J) (RowIdx k K J) F :=
    Matrix.of fun row col =>
      emb (transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
        row.nu row.i row.j (cols col).2.1)
  let A_tilde : Matrix (RowIdx k K J) (RowIdx k K J) F :=
    Matrix.of fun row col =>
      (lcmUpto b₀ : F) ^ row.i *
        ∑ t' ∈ Finset.range ((cols col).2.1 + 1),
          ((chimPoly b₀ (cols col).2.1).coeff t' : F) * truncRaw row (cols col).1 t'
  have hdiff_tilde : ∀ row col : RowIdx k K J,
      OrderGe v (M_tilde row col - A_tilde row col) ((a : ℝ) * (U : ℝ) / 4) := by
    intro row col
    set t := (cols col).2.1
    have htT : t ≤ T := Nat.lt_succ_iff.mp (cols col).2.2
    have hM_eq : M_tilde row col =
        (lcmUpto b₀ : F) ^ row.i *
          ∑ t' ∈ Finset.range (t + 1),
            ((chimPoly b₀ t).coeff t' : F) *
              emb (interpEntry (y (cols col).1) (ψ_val (cols col).1) row.nu row.i row.j t') := by
      simp only [M_tilde, Matrix.of_apply, transformedEntry_eq_sum]
      rw [emb.map_mul, emb.map_pow, map_natCast emb, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [emb.map_mul, map_ratCast]
    have hsub_eq : M_tilde row col - A_tilde row col =
        (lcmUpto b₀ : F) ^ row.i *
          ∑ t' ∈ Finset.range (t + 1),
            ((chimPoly b₀ t).coeff t' : F) *
              (emb (interpEntry (y (cols col).1) (ψ_val (cols col).1) row.nu row.i row.j t') -
                truncRaw row (cols col).1 t') := by
      rw [hM_eq]
      simp only [A_tilde, Matrix.of_apply]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t' _ => by ring
    rw [hsub_eq]
    have hR0 : OrderGe v ((lcmUpto b₀ : F) ^ row.i) 0 := by
      have h := (orderGe_natCast v (lcmUpto b₀)).pow row.i
      rwa [mul_zero] at h
    have hsum_ord : OrderGe v
        (∑ t' ∈ Finset.range (t + 1),
          ((chimPoly b₀ t).coeff t' : F) *
            (emb (interpEntry (y (cols col).1) (ψ_val (cols col).1) row.nu row.i row.j t') -
              truncRaw row (cols col).1 t'))
        ((a : ℝ) * (U : ℝ) / 4) := by
      refine OrderGe.sum _ _ _ fun t' ht' => ?_
      have ht'_le_T : t' ≤ T := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')) htT
      obtain ⟨z_int, hz_int⟩ := chimPoly_mul_factorial_int hb₀1 t t'
      have : CharZero F := charZero_of_injective_algebraMap emb.injective
      have hfac_ne : (t.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have hcoeff_eq : ((chimPoly b₀ t).coeff t' : F) = (z_int : F) / (t.factorial : F) := by
        have hzF : (t.factorial : F) * ((chimPoly b₀ t).coeff t' : F) = (z_int : F) := by
          have := congr_arg (Rat.cast (K := F)) hz_int
          simpa using this
        exact eq_div_of_mul_eq hfac_ne (by rw [mul_comm]; exact hzF)
      have hfac_ord : (compOrder v (t.factorial : F) : ℝ) ≤ (d₀ : ℝ) * (T : ℝ) := by
        have h1 := compOrder_factorial_le v hp hv_under t
        have h2 : (v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1) ≤ (d₀ : ℝ) := by
          have h3 : (v.asIdeal.ramificationIdx ℤ : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast he_le
          have h4 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            linarith only [hp2]
          rw [div_le_iff₀ hp1_pos]; nlinarith only [h3, h4]
        have htR : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
        calc (compOrder v (t.factorial : F) : ℝ)
            ≤ (v.asIdeal.ramificationIdx ℤ : ℝ) * (t : ℝ) / ((p : ℝ) - 1) := h1
          _ = ((v.asIdeal.ramificationIdx ℤ : ℝ) / ((p : ℝ) - 1)) * (t : ℝ) := by ring
          _ ≤ (d₀ : ℝ) * (T : ℝ) := mul_le_mul h2 htR (by positivity) (by positivity)
      have hcoeff_ord : OrderGe v ((chimPoly b₀ t).coeff t' : F) (-((d₀ : ℝ) * (T : ℝ))) := by
        rw [hcoeff_eq]
        have := orderGe_div (orderGe_intCast v z_int) hfac_ne hfac_ord
        simpa using this
      have hterm_ord := hcoeff_ord.mul (hdiff_raw row (cols col).1 t' ht'_le_T)
      refine hterm_ord.mono ?_
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith only [ha1, hd0T_le_U8, hT_le_U8]
    have hcomb := hR0.mul hsum_ord
    rwa [zero_add] at hcomb
  have hM_tilde_0 : ∀ row col : RowIdx k K J, OrderGe v (M_tilde row col) 0 := by
    intro row col
    simp only [M_tilde, Matrix.of_apply, transformedEntry]
    obtain ⟨n_int, hn_int⟩ := lem_col_transform_int hb₀1 row.i row.j (cols col).2.1
    rw [hn_int]
    have hcast_n : ((n_int : ℚ) : E) = (n_int : E) := by norm_cast
    rw [hcast_n, emb.map_mul, emb.map_mul, emb.map_pow, map_intCast emb, map_natCast emb]
    have hψ_ord0 : OrderGe v (emb (ψ_val (cols col).1)) 0 := by
      have h1 : emb (ψ_val (cols col).1) = (emb (ψ_val (cols col).1) - 1) + 1 := by ring
      rw [h1]
      have hsub0 : OrderGe v (emb (ψ_val (cols col).1) - 1) 0 := by
        rcases hψs_nbhd (cols col).1 with h1 | hord
        · rw [h1, map_one, sub_self]; exact orderGe_zero v 0
        · rw [orderGe_iff]
          intro hne
          have heq : emb (ψ_val (cols col).1) - 1 = emb (ψ_val (cols col).1 - 1) := by
            rw [map_sub, map_one]
          rw [heq, compOrder_algebraMap, localOrder_eq_padicOrd]
          exact le_trans (le_of_lt ha_pos) (le_trans (le_max_left _ _) hord)
      exact hsub0.add (orderGe_one v)
    have h1 := orderGe_intCast v (mvIntBinom (y (cols col).1) row.nu)
    have h2 := hψ_ord0.pow row.j
    rw [mul_zero] at h2
    have h12 := h1.mul h2
    rw [zero_add] at h12
    have h123 := h12.mul (orderGe_natCast v n_int)
    rwa [zero_add] at h123
  have hA_tilde_0 : ∀ row col : RowIdx k K J, OrderGe v (A_tilde row col) 0 := by
    intro row col
    have heq : A_tilde row col = M_tilde row col - (M_tilde row col - A_tilde row col) := by ring
    rw [heq]
    exact (hM_tilde_0 row col).sub ((hdiff_tilde row col).mono (by positivity))
  obtain ⟨κ, _, hcard_κ, P_mat, Q_mat, hA_eq_PQ⟩ :=
    trunc_transformed_factorization v hk2 y g_coeff cols
  have hM_card : Fintype.card (RowIdx k K J) = J * Nat.choose (K + k) k :=
    card_rowIdx k K J hk1
  have hκ_lt_half : 2 * Fintype.card κ < Fintype.card (RowIdx k K J) := by
    rw [hcard_κ, hM_card]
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
        have h2kη : (2 : ℝ) * (k : ℝ) * η = 1 / 20 := by
          simp only [η]; field_simp [ne_of_gt hk_pos]; ring
        calc (2 : ℝ) * (k : ℝ) * (U : ℝ)
            ≤ (2 : ℝ) * (k : ℝ) * (η * (K : ℝ) * (J : ℝ)) :=
              mul_le_mul_of_nonneg_left hU_le (by positivity)
          _ = ((2 : ℝ) * (k : ℝ) * η) * ((K : ℝ) * (J : ℝ)) := by ring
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
  have hM_eq_sum : M_tilde = P_mat * Q_mat + (M_tilde - A_tilde) := by
    rw [← hA_eq_PQ]; abel
  have hdet_ord := orderGe_det_add_of_factor v P_mat Q_mat (M_tilde - A_tilde)
    (by positivity)
    (by rw [← hA_eq_PQ]; exact hA_tilde_0)
    hdiff_tilde
  rw [← hM_eq_sum] at hdet_ord
  set Δ : E := (Matrix.of fun (row col : RowIdx k K J) =>
    transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
      row.nu row.i row.j (cols col).2.1).det
  have hdet_M_tilde : M_tilde.det = emb Δ := by
    let A_E : Matrix (RowIdx k K J) (RowIdx k K J) E :=
      Matrix.of fun row col =>
        transformedEntry b₀ (y (cols col).1) (ψ_val (cols col).1)
          row.nu row.i row.j (cols col).2.1
    have h1 : M_tilde = emb.mapMatrix A_E := Matrix.ext fun row col => rfl
    rw [h1, ← RingHom.map_det]
  rw [hdet_M_tilde] at hdet_ord
  have hembΔ_ne : emb Δ ≠ 0 := (map_ne_zero_iff emb emb.injective).mpr hΔ_ne
  have hord_Δ_ge : (((Fintype.card (RowIdx k K J) - Fintype.card κ : ℕ) : ℝ)) *
      ((a : ℝ) * (U : ℝ) / 4) ≤ (padicOrd v Δ : ℝ) := by
    have h1 := hdet_ord.le_compOrder hembΔ_ne
    rwa [compOrder_algebraMap, localOrder_eq_padicOrd] at h1
  set M_card : ℕ := Fintype.card (RowIdx k K J)
  have hM_pos : (0 : ℝ) < (M_card : ℝ) := by
    have : 1 ≤ M_card := by
      rw [hM_card]; exact Nat.mul_pos hJ1 (Nat.choose_pos (by omega))
    exact_mod_cast (by omega : 0 < M_card)
  have hM_sub_ge : (M_card : ℝ) / 2 ≤ ((M_card - Fintype.card κ : ℕ) : ℝ) := by
    have hle : Fintype.card κ ≤ M_card := by omega
    rw [Nat.cast_sub hle]
    have hlt : (2 * Fintype.card κ : ℝ) < (M_card : ℝ) := by exact_mod_cast hκ_lt_half
    linarith only [hlt]
  rw [le_div_iff₀ hM_pos]
  have h1 : (M_card : ℝ) / 2 * ((a : ℝ) * (U : ℝ) / 4) ≤ (padicOrd v Δ : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hM_sub_ge (by positivity)) hord_Δ_ge
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hP_pos)
  have h3 : (M_card : ℝ) / 2 * ((a : ℝ) * (U : ℝ) / 4) * P_val =
      (A * (U : ℝ) / 8) * (M_card : ℝ) := by simp only [A]; ring
  have h4 : A * (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) ≤ A * (U : ℝ) / 8 := by
    have hU' := mul_le_mul_of_nonneg_left hU_ge_half (le_of_lt hA_pos)
    have heq : A * (η * (K : ℝ) * (J : ℝ) / 2) / 8 = A * (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) := by
      simp only [η]; ring
    linarith only [hU', heq]
  have h4M := mul_le_mul_of_nonneg_right h4 (le_of_lt hM_pos)
  linarith only [h2, h3, h4M]

private lemma padic_coeff_absorb
    {k r : ℕ} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    {D₀ F₀ Z₀ K_red C_base C₀ : ℝ}
    (hD₀1 : 1 ≤ D₀) (hF₀1 : 1 ≤ F₀) (hZ₀100 : 100 ≤ Z₀)
    (hK_red1 : 1 ≤ K_red)
    (h16Z : 16 * Z₀ ≤ C_base)
    (hC0_ge : C_base * K_red * max D₀ F₀ * 8 ≤ C₀) :
    16 * Z₀ * (k : ℝ) ^ 3 * (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * K_red *
        (D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k) ≤
      (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
  have hk3_le_8k : (k : ℝ) ^ 3 ≤ 8 ^ k := by
    have hnat : k ^ 3 ≤ 8 ^ k := by
      clear * - hk2
      induction k, hk2 using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        calc (n + 1) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 8 * n ^ 3 := by ring
          _ ≤ 8 * 8 ^ n := Nat.mul_le_mul_left 8 ih
          _ = 8 ^ (n + 1) := by rw [pow_succ, mul_comm]
    exact_mod_cast hnat
  have hFk_le : (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k ≤ (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    refine mul_le_mul (le_max_right D₀ F₀)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkr) (by norm_num))
      (by positivity) (by positivity)
  have hD_le : (D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k) ≤
      (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (r - k)
    exact mul_le_mul_of_nonneg_right (le_max_left D₀ F₀) (by positivity)
  have h16Z_le : 16 * Z₀ * K_red ≤ C_base * K_red :=
    mul_le_mul_of_nonneg_right h16Z (by linarith only [hK_red1])
  have h1_le_CK : 1 ≤ C_base * K_red :=
    one_le_mul_of_one_le_of_one_le (by linarith only [h16Z, hZ₀100]) hK_red1
  have hpow_comb : (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ k *
      (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k) =
      (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
    rw [← pow_add, Nat.add_sub_cancel' hkr]
  have h8_le : (8 : ℝ) ^ k ≤ (8 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hkr
  have hCK_le : C_base * K_red ≤ (C_base * K_red) ^ r := le_self_pow₀ h1_le_CK (by omega)
  calc 16 * Z₀ * (k : ℝ) ^ 3 * (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * K_red *
          (D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k)
      = (16 * Z₀ * K_red) * (k : ℝ) ^ 3 *
          ((F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * (D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k)) := by ring
    _ ≤ (C_base * K_red) * 8 ^ k *
          ((max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ k *
            (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k)) := by
        gcongr
    _ = (C_base * K_red) * 8 ^ k * (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
        rw [hpow_comb]
    _ ≤ (C_base * K_red) ^ r * 8 ^ r * (max D₀ F₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
        gcongr
    _ = ((C_base * K_red * max D₀ F₀ * 8) * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
        rw [← mul_pow, ← mul_pow]
        congr 1; ring
    _ ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        exact mul_le_mul_of_nonneg_right hC0_ge (by positivity)

private lemma padic_finish_ge_two
    {k r K J U : ℕ} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    {D₀ F₀ Z₀ K_red C_base C₀ A v_cov V_cov B_len L' ordP : ℝ}
    (hD₀1 : 1 ≤ D₀) (hF₀1 : 1 ≤ F₀) (hZ₀100 : 100 ≤ Z₀)
    (hK_red1 : 1 ≤ K_red) (h16Z : 16 * Z₀ ≤ C_base)
    (hC0_ge : C_base * K_red * max D₀ F₀ * 8 ≤ C₀)
    (hA_pos : 0 < A) (hv_cov_pos : 0 < v_cov) (hV_pos : 0 < V_cov)
    (hL'_ge1 : 1 ≤ L')
    (hFk_v_ge : (k : ℝ) ≤ (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * v_cov)
    (hK_eq : K = Nat.ceil ((F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * v_cov))
    (hJ_eq : J = Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A)))
    (hU_le : (U : ℝ) ≤ ((1 : ℝ) / (40 * (k : ℝ))) * (K : ℝ) * (J : ℝ))
    (hord_lt : ordP ≤ A * (U : ℝ))
    (hcost : v_cov * (A + L') ≤ K_red * (D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k) * V_cov *
      (A + (1 + logPlus (B_len / V_cov)))) :
    ordP ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V_cov *
      (A + (1 + logPlus (B_len / V_cov))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk4_ge16 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
    nlinarith only [hk2sq]
  set F_k : ℝ := (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k
  set η : ℝ := (1 : ℝ) / (40 * (k : ℝ))
  have hK_le : (K : ℝ) ≤ 2 * (F_k * v_cov) := by
    rw [hK_eq]
    have h1 : (Nat.ceil (F_k * v_cov) : ℝ) < F_k * v_cov + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ F_k * v_cov := by linarith only [hFk_v_ge, hk2R]
    linarith only [h1, h2]
  have hJ_le : (J : ℝ) ≤ 2 * (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A)) := by
    rw [hJ_eq]
    have h1 : (Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A)) : ℝ) <
        Z₀ * (k : ℝ) ^ 4 * (1 + L' / A) + 1 :=
      Nat.ceil_lt_add_one (by have := div_nonneg (by linarith only [hL'_ge1]) (le_of_lt hA_pos); positivity)
    have h2 : (1 : ℝ) ≤ Z₀ * (k : ℝ) ^ 4 * (1 + L' / A) := by
      have hdiv : 0 ≤ L' / A := div_nonneg (by linarith only [hL'_ge1]) (le_of_lt hA_pos)
      have h100 : (100 : ℝ) ≤ Z₀ * (k : ℝ) ^ 4 := by nlinarith only [hZ₀100, hk4_ge16]
      nlinarith only [hdiv, h100]
    linarith only [h1, h2]
  have hordP_le : ordP ≤ 16 * Z₀ * (k : ℝ) ^ 3 * F_k * (v_cov * (A + L')) := by
    have h2 : A * (U : ℝ) ≤ A * (η * (K : ℝ) * (J : ℝ)) :=
      mul_le_mul_of_nonneg_left hU_le (le_of_lt hA_pos)
    have h3 : η * (K : ℝ) * (J : ℝ) ≤
        η * (2 * (F_k * v_cov)) * (2 * (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A))) := by
      gcongr
    have h4 : A * (η * (2 * (F_k * v_cov)) * (2 * (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A)))) =
        (1 / 10 : ℝ) * Z₀ * (k : ℝ) ^ 3 * F_k * (v_cov * (A + L')) := by
      have hA_mul : A * (1 + L' / A) = A + L' := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hA_pos)]
      have hηk : η * (k : ℝ) ^ 4 = (1 / 40 : ℝ) * (k : ℝ) ^ 3 := by
        dsimp only [η]
        rw [one_div, mul_inv, show (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) ^ 3 by ring,
          ← mul_assoc, mul_assoc (40 : ℝ)⁻¹, inv_mul_cancel₀ (ne_of_gt hk_pos), mul_one]
        ring
      calc A * (η * (2 * (F_k * v_cov)) * (2 * (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A))))
          = 4 * Z₀ * F_k * v_cov * (η * (k : ℝ) ^ 4) * (A * (1 + L' / A)) := by ring
        _ = 4 * Z₀ * F_k * v_cov * ((1 / 40 : ℝ) * (k : ℝ) ^ 3) * (A + L') := by rw [hηk, hA_mul]
        _ = (1 / 10 : ℝ) * Z₀ * (k : ℝ) ^ 3 * F_k * (v_cov * (A + L')) := by ring
    have h3A := mul_le_mul_of_nonneg_left h3 (le_of_lt hA_pos)
    have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 3 * F_k * (v_cov * (A + L')) := by
      have : 0 ≤ A + L' := by linarith only [hA_pos, hL'_ge1]
      positivity
    linarith only [hord_lt, h2, h3A, h4, hnn]
  have hcoeff_absorb := padic_coeff_absorb hk2 hkr hD₀1 hF₀1 hZ₀100 hK_red1 h16Z hC0_ge
  have hRHS_nn : 0 ≤ V_cov * (A + (1 + logPlus (B_len / V_cov))) := by
    have hlp := logPlus_nonneg (B_len / V_cov)
    positivity
  calc ordP
      ≤ 16 * Z₀ * (k : ℝ) ^ 3 * F_k * (v_cov * (A + L')) := hordP_le
    _ ≤ 16 * Z₀ * (k : ℝ) ^ 3 * F_k *
          (K_red * (D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k) * V_cov *
            (A + (1 + logPlus (B_len / V_cov)))) :=
        mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (16 * Z₀ * (k : ℝ) ^ 3 * F_k * K_red * (D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - k)) *
          (V_cov * (A + (1 + logPlus (B_len / V_cov)))) := by ring
    _ ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
          (V_cov * (A + (1 + logPlus (B_len / V_cov)))) :=
        mul_le_mul_of_nonneg_right hcoeff_absorb hRHS_nn
    _ = _ := by ring

end Helpers

/-- **Theorem 1.1 (`thm:padic-lattice`):** General `p`-adic exponent-lattice bound. -/
theorem thm_padic_lattice_proof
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
  classical
  -- Step 1: Fix rank-independent constants (η₀, δ₀, Q₀, D₀, F₀, Z₀, C₀) in noncircular order.
  let C' : ℝ := ((2 * d₀ + 1 : ℕ) ^ (2 * d₀) : ℝ) * C
  have hC' : 0 < C' := by positivity
  obtain ⟨C₆, hC₆, hglob_fin⟩ := lem_global_height_product_finite d₀ hd₀ C' hC'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let δ₀ : ℝ := min (1 / (640 * (d₀ : ℝ))) (min (1 / 100) ((Real.log 2 / (61440 * C₆ + 1)) ^ 2))
  have hδ₀0 : 0 < δ₀ := by
    have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
    have h1 : 0 < 1 / (640 * (d₀ : ℝ)) := by positivity
    have h2 : 0 < (Real.log 2 / (61440 * C₆ + 1)) ^ 2 := by positivity
    exact lt_min h1 (lt_min (by norm_num) h2)
  have hδ₀1 : δ₀ ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
  have hδ₀_d0 : δ₀ ≤ 1 / (640 * (d₀ : ℝ)) := min_le_left _ _
  have hδ₀_small : δ₀ ≤ (Real.log 2 / (61440 * C₆ + 1)) ^ 2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let Q₀ : ℝ := max 1 (5120 * C₆ + 1)
  have hQ₀ : 1 ≤ Q₀ := le_max_left _ _
  obtain ⟨D₀Star, F₀Star, Z₀Star, hD₀Star, hF₀Star, hZ₀Star, hfull_rank⟩ :=
    prop_full_rank hc hδ₀0 hδ₀1 hQ₀
  let D₀ : ℝ := max D₀Star 1
  let F₀ : ℝ := max F₀Star (max 1 (1 / c))
  let Z₀ : ℝ := max Z₀Star (max 100 (max (4 / δ₀) ((15360 * C₆ / Real.log 2 + 1) ^ 2)))
  have hD₀_ge : D₀Star ≤ D₀ := le_max_left _ _
  have hF₀_ge : F₀Star ≤ F₀ := le_max_left _ _
  have hZ₀_ge : Z₀Star ≤ Z₀ := le_max_left _ _
  have hD₀1 : 1 ≤ D₀ := le_max_right _ _
  have hF₀1 : 1 ≤ F₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ₀100 : 100 ≤ Z₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ₀_δ : 4 / δ₀ ≤ Z₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hZ₀_C6 : (15360 * C₆ / Real.log 2 + 1) ^ 2 ≤ Z₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let K_red : ℝ := 1 + (Real.exp 1 * Real.log 2)⁻¹
  have hK_red_pos : 0 < K_red := by positivity
  -- Constant C₀ absorbing both k = 1 and k ≥ 2 cases
  let C_base : ℝ := max (d₀ * (C + 1 / c + 1)) (16 * Z₀)
  let C₀ : ℝ := max 1 (C_base * K_red * max D₀ F₀ * 8)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀, hC₀, ?_⟩
  -- Introduce all problem parameters
  intro E _ _ hfin v a ha r hr Λ _ _ hmin_Λ χ hχ_ht hχ_cong b hb_prim hb_nru
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  set P_val : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hP_ge : Real.log 2 ≤ P_val := log_two_le_log_absNorm v
  have hP_pos : 0 < P_val := lt_of_lt_of_le hlog2_pos hP_ge
  set A : ℝ := (a : ℝ) * P_val
  have hA_ge : Real.log 2 ≤ A := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    nlinarith
  have hA_pos : 0 < A := lt_of_lt_of_le hlog2_pos hA_ge
  -- Rational prime p below v and m₀-power character ψ
  obtain ⟨p, hp, hv_under⟩ := exists_prime_under v
  have he_pos : 1 ≤ ramificationIdxOver v := ramificationIdxOver_pos v
  have he_le : ramificationIdxOver v ≤ d₀ := by
    rw [← hfin]; exact ramificationIdxOver_le_finrank v
  let m₀ : ℕ := if 2 * d₀ + 1 < p then 1 else p ^ (2 * d₀)
  have hm₀_pos : 1 ≤ m₀ := by
    dsimp only [m₀]
    split_ifs
    · exact le_rfl
    · exact Nat.one_le_pow _ _ hp.pos
  have hm₀_le : (m₀ : ℝ) ≤ ((2 * d₀ + 1 : ℕ) ^ (2 * d₀) : ℝ) := by
    dsimp only [m₀]
    split_ifs with hlt
    · exact_mod_cast Nat.one_le_pow (2 * d₀) (2 * d₀ + 1) (by omega)
    · push Not at hlt
      exact_mod_cast Nat.pow_le_pow_left hlt (2 * d₀)
  let ψ : Multiplicative Λ →* Eˣ :=
    { toFun := fun x => (χ x) ^ m₀
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, mul_pow] }
  have hψ_ht : ∀ s : Λ, weilHeight (ψ (Multiplicative.ofAdd s) : E) ≤
      C' * A * ‖(s : EuclideanSpace ℝ (Fin r))‖ := by
    intro s
    have heq : (ψ (Multiplicative.ofAdd s) : E) = (χ (Multiplicative.ofAdd s) : E) ^ m₀ := by
      simp [ψ]
    rw [heq, weilHeight_pow]
    calc (m₀ : ℝ) * weilHeight (χ (Multiplicative.ofAdd s) : E)
        ≤ ((2 * d₀ + 1 : ℕ) ^ (2 * d₀) : ℝ) * (C * A * ‖(s : EuclideanSpace ℝ (Fin r))‖) :=
          mul_le_mul hm₀_le (hχ_ht s) (weilHeight_nonneg _) (by positivity)
      _ = C' * A * ‖(s : EuclideanSpace ℝ (Fin r))‖ := by simp only [C']; ring
  have hψ_nru : NotRootOfUnity (ψ (Multiplicative.ofAdd b) : E) := by
    intro n hn h1
    have hpow : (χ (Multiplicative.ofAdd b) : E) ^ (m₀ * n) = 1 := by
      rw [pow_mul]
      simpa [ψ] using h1
    exact hb_nru (m₀ * n) (Nat.mul_pos hm₀_pos hn) hpow
  have hψ_log_nbhd : ∀ s : Λ,
      (ψ (Multiplicative.ofAdd s) : E) = 1 ∨
        max (a : ℝ) (2 * (ramificationIdxOver v : ℝ) / ((p : ℝ) - 1)) ≤
          (padicOrd v ((ψ (Multiplicative.ofAdd s) : E) - 1) : ℝ) := by
    intro s
    have hcong := hχ_cong s
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have heq : (ψ (Multiplicative.ofAdd s) : E) = (χ (Multiplicative.ofAdd s) : E) ^ m₀ := by
      simp [ψ]
    rw [heq]
    dsimp only [m₀]
    split_ifs with hlt
    · rw [pow_one]
      rcases (isLocalCongOne_iff v a _).mp hcong with h1 | hord
      · exact Or.inl h1
      · right
        apply max_le
        · exact_mod_cast hord
        · rw [div_le_iff₀ hp1_pos]
          have h1 : (2 * ramificationIdxOver v : ℝ) ≤ (2 * d₀ : ℝ) := by exact_mod_cast (by omega)
          have h2 : (2 * d₀ + 1 : ℝ) ≤ (p : ℝ) - 1 := by
            have : (2 * d₀ + 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 * d₀ + 2 ≤ p)
            linarith
          have h3 : (1 : ℝ) ≤ (padicOrd v ((χ (Multiplicative.ofAdd s) : E) - 1) : ℝ) := by
            have h3z : (1 : ℤ) ≤ padicOrd v ((χ (Multiplicative.ofAdd s) : E) - 1) :=
              le_trans (by exact_mod_cast ha) hord
            exact_mod_cast h3z
          nlinarith
    · rcases pow_prime_pow_order v hp hv_under ha hcong (2 * d₀) with h1 | hord
      · exact Or.inl h1
      · right
        have hordR : (a : ℝ) + (2 * d₀ : ℝ) ≤
            (padicOrd v ((χ (Multiplicative.ofAdd s) : E) ^ p ^ (2 * d₀) - 1) : ℝ) := by
          exact_mod_cast hord
        apply max_le
        · linarith
        · rw [div_le_iff₀ hp1_pos]
          have h1 : (2 * ramificationIdxOver v : ℝ) ≤ (2 * d₀ : ℝ) := by exact_mod_cast (by omega)
          have h2 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            linarith
          nlinarith
  -- Step 2: Apply codimension-dependent section reduction (Lemma 2.2)
  set D : ℝ := D₀ * (r : ℝ) ^ ((5 : ℝ) / 2)
  have hD1 : 1 ≤ D := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpow1 : (1 : ℝ) ≤ (r : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hr1 (by norm_num)
    nlinarith
  obtain ⟨k, hk1, hkr, ι, Λ_fin, _, _, b_fin, hsat, hιb, hb_fin_prim, hmin_fin,
    hmin_sub, hcov_ratio, hcost⟩ :=
    lem_reduction hr Λ hc hmin_Λ b hb_prim hD1 hA_ge
  set v_cov : ℝ := ZLattice.covolume Λ_fin volume
  have hv_cov_pos : 0 < v_cov := by
    have h1 := lem_balls_covol_ge hk1 Λ_fin hc hmin_fin
    have hpos : 0 < (c / Real.sqrt (k : ℝ)) ^ k := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    exact lt_of_lt_of_le hpos h1
  set B_len : ℝ := ‖(b : EuclideanSpace ℝ (Fin r))‖
  have hB_fin_eq : ‖(b_fin : EuclideanSpace ℝ (Fin k))‖ = B_len := by
    rw [← ι.norm_map, hιb]
  set L' : ℝ := 1 + logPlus (‖(b_fin : EuclideanSpace ℝ (Fin k))‖ / v_cov)
  have hL'_ge1 : 1 ≤ L' := by linarith [logPlus_nonneg (‖(b_fin : EuclideanSpace ℝ (Fin k))‖ / v_cov)]
  -- Restrict χ and ψ to Λ_fin via ι
  let ιAdd : Λ_fin →+ Λ :=
    { toFun := fun s => ⟨ι s.1, hsat.1 s.1 s.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hιAdd_b : ιAdd b_fin = b := Subtype.ext hιb
  let ψ_fin : Multiplicative Λ_fin →* Eˣ :=
    ψ.comp ιAdd.toMultiplicative
  have hψ_fin_b : ψ_fin (Multiplicative.ofAdd b_fin) = ψ (Multiplicative.ofAdd b) := by
    simp [ψ_fin, AddMonoidHom.coe_toMultiplicative, hιAdd_b]
  have hψ_fin_nru : NotRootOfUnity (ψ_fin (Multiplicative.ofAdd b_fin) : E) := by
    rw [hψ_fin_b]; exact hψ_nru
  have hz_ne1 : (χ (Multiplicative.ofAdd b) : E) ≠ 1 := by
    simpa using hb_nru 1 Nat.one_pos
  -- Step 3: Split into k = 1 vs k ≥ 2
  by_cases hk_eq1 : k = 1
  · -- Case k = 1: b_fin generates Λ_fin, so v_cov = B_len ≥ c, Liouville bound applies directly.
    have hv_eq_B : v_cov = B_len := by
      rw [← hB_fin_eq]
      exact covolume_eq_norm_of_rank_one_primitive hk_eq1 Λ_fin b_fin hb_fin_prim
    have hv_ge_c : c ≤ v_cov := by
      rw [hv_eq_B]
      exact hmin_Λ b hb_prim.1
    have hliou := padicOrd_sub_one_mul_log_le v hz_ne1
    rw [hfin] at hliou
    have hht_b := hχ_ht b
    have hbound1 : (padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) : ℝ) * P_val ≤
        (d₀ : ℝ) * (C * A * v_cov + Real.log 2) := by
      have hht_b' : weilHeight (χ (Multiplicative.ofAdd b) : E) ≤ C * A * v_cov := by
        simpa [A, P_val, hv_eq_B] using hht_b
      exact le_trans hliou (by gcongr)
    have hbound2 : (d₀ : ℝ) * (C * A * v_cov + Real.log 2) ≤
        C_base * v_cov * (A + L') := by
      have hC_ge : (d₀ : ℝ) * (C + 1 / c + 1) ≤ C_base := le_max_left _ _
      have h1_le_vc : 1 ≤ (1 / c) * v_cov := by
        rw [one_div_mul_eq_div, one_le_div hc]; exact hv_ge_c
      have hd0_nn : 0 ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
      have hA_nn : 0 ≤ A := le_of_lt hA_pos
      have hv_nn : 0 ≤ v_cov := le_of_lt hv_cov_pos
      have hL'_nn : 0 ≤ L' := by linarith only [hL'_ge1]
      have hlog2_le : Real.log 2 ≤ (1 / c) * v_cov * A := by
        calc Real.log 2 ≤ 1 * A := by linarith only [hA_ge]
          _ ≤ ((1 / c) * v_cov) * A := mul_le_mul_of_nonneg_right h1_le_vc hA_nn
      have hstep1 : C * A * v_cov + Real.log 2 ≤ (C + 1 / c + 1) * v_cov * (A + L') := by
        have hnn : 0 ≤ C * v_cov * L' + (1 / c) * v_cov * L' + v_cov * (A + L') := by positivity
        linarith only [hlog2_le, hnn]
      calc (d₀ : ℝ) * (C * A * v_cov + Real.log 2)
          ≤ (d₀ : ℝ) * ((C + 1 / c + 1) * v_cov * (A + L')) :=
            mul_le_mul_of_nonneg_left hstep1 hd0_nn
        _ = ((d₀ : ℝ) * (C + 1 / c + 1)) * (v_cov * (A + L')) := by ring
        _ ≤ C_base * (v_cov * (A + L')) :=
            mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ = C_base * v_cov * (A + L') := by ring
    have hcost' : v_cov * (A + L') ≤ K_red * D ^ (r - 1) * ZLattice.covolume Λ volume *
        (A + (1 + logPlus (B_len / ZLattice.covolume Λ volume))) := by
      simpa [hk_eq1, K_red, v_cov, L', hB_fin_eq, B_len] using hcost
    have hC0_ge : C_base * K_red * D ^ (r - 1) ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hr52 : (1 : ℝ) ≤ (r : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hr1 (by norm_num)
      have h1_CB : 1 ≤ C_base := by
        have : (16 : ℝ) * Z₀ ≤ C_base := le_max_right _ _
        linarith only [this, hZ₀100]
      have h1_Kr : 1 ≤ K_red := by
        have hnn : 0 ≤ (Real.exp 1 * Real.log 2)⁻¹ := by positivity
        linarith only [hnn]
      have h1_DF : 1 ≤ max D₀ F₀ := le_trans hD₀1 (le_max_left _ _)
      have h4 : C_base * K_red * max D₀ F₀ * 8 ≤ C₀ := le_max_right _ _
      have hD_le : D ≤ C₀ * (r : ℝ) ^ ((5 : ℝ) / 2) := by
        have hD0_le : D₀ ≤ C₀ := by
          have h3 : D₀ ≤ max D₀ F₀ := le_max_left _ _
          have hCBKr : 1 ≤ C_base * K_red := one_le_mul_of_one_le_of_one_le h1_CB h1_Kr
          have hDF8 : max D₀ F₀ ≤ C_base * K_red * max D₀ F₀ * 8 := by
            calc max D₀ F₀ = 1 * max D₀ F₀ * 1 := by ring
              _ ≤ (C_base * K_red) * max D₀ F₀ * 8 := by gcongr; norm_num
          linarith only [h3, hDF8, h4]
        exact mul_le_mul_of_nonneg_right hD0_le (by positivity)
      have hCK_le : C_base * K_red ≤ C₀ * (r : ℝ) ^ ((5 : ℝ) / 2) := by
        have hCK_le_C0 : C_base * K_red ≤ C₀ := by
          have : C_base * K_red ≤ C_base * K_red * max D₀ F₀ * 8 := by
            calc C_base * K_red = C_base * K_red * 1 * 1 := by ring
              _ ≤ C_base * K_red * max D₀ F₀ * 8 := by gcongr; norm_num
          linarith only [this, h4]
        calc C_base * K_red = C_base * K_red * 1 := by ring
          _ ≤ C₀ * (r : ℝ) ^ ((5 : ℝ) / 2) :=
              mul_le_mul hCK_le_C0 hr52 zero_le_one (le_of_lt hC₀)
      calc C_base * K_red * D ^ (r - 1)
          ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (r - 1) :=
            mul_le_mul hCK_le (pow_le_pow_left₀ (by linarith only [hD1]) hD_le _) (by positivity) (by positivity)
        _ = (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ (1 + (r - 1)) := by rw [pow_add, pow_one]
        _ = (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r := by rw [Nat.add_sub_cancel' hr]
    calc (padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) : ℝ) * P_val
        ≤ C_base * (v_cov * (A + L')) := by linarith
      _ ≤ C_base * (K_red * D ^ (r - 1) * ZLattice.covolume Λ volume *
            (A + (1 + logPlus (B_len / ZLattice.covolume Λ volume)))) :=
          mul_le_mul_of_nonneg_left hcost' (by
            have : (16 : ℝ) * Z₀ ≤ C_base := le_max_right _ _; linarith)
      _ = (C_base * K_red * D ^ (r - 1)) * (ZLattice.covolume Λ volume *
            (A + (1 + logPlus (B_len / ZLattice.covolume Λ volume)))) := by ring
      _ ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (ZLattice.covolume Λ volume *
            (A + (1 + logPlus (B_len / ZLattice.covolume Λ volume)))) := by
          refine mul_le_mul_of_nonneg_right hC0_ge ?_
          have hV_pos : 0 < ZLattice.covolume Λ volume := by
            have h1 := lem_balls_covol_ge hr Λ hc hmin_Λ
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
            exact lt_of_lt_of_le (by positivity) h1
          have hlp := logPlus_nonneg (B_len / ZLattice.covolume Λ volume)
          positivity
      _ = _ := by ring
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
  -- Lift standard basis vectors of ℤ^(k - 1) to w : Fin (k - 1) → Λ_fin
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
  -- Parameters
  set F_k : ℝ := (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k
  set K : ℕ := Nat.ceil (F_k * v_cov)
  set Q : ℝ := Q₀ * (k : ℝ) ^ 2
  set S : ℝ := (K : ℝ) / Q
  set J : ℕ := Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A))
  set δ : ℝ := δ₀ / (k : ℝ) ^ 2
  set T : ℕ := Nat.floor (δ * (K : ℝ) * (J : ℝ))
  set η : ℝ := (1 : ℝ) / (40 * (k : ℝ))
  set U : ℕ := Nat.floor (η * (K : ℝ) * (J : ℝ))
  set b₀ : ℕ := Nat.floor (δ * (J : ℝ))
  -- Parameter lower bounds
  have hFk_v_ge : (k : ℝ) ≤ F_k * v_cov := by
    have hcov_lb := lem_balls_covol_ge hk1 Λ_fin hc hmin_fin
    have hF0_c : 1 ≤ F₀ * c := by
      have : 1 / c ≤ F₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      rwa [div_le_iff₀ hc] at this
    have hbase : (k : ℝ) ≤ F₀ * (k : ℝ) ^ ((5 : ℝ) / 2) * (c / Real.sqrt (k : ℝ)) := by
      have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hpow_eq : (k : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (k : ℝ) = (k : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hk_pos]
        norm_num
      have hrearr : F₀ * (k : ℝ) ^ ((5 : ℝ) / 2) * (c / Real.sqrt (k : ℝ)) =
          (F₀ * c) * ((k : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (k : ℝ)) := by ring
      rw [hrearr, hpow_eq]
      nlinarith only [hF0_c, hk2R]
    calc (k : ℝ) ≤ (k : ℝ) ^ k := le_self_pow₀ (by linarith only [hk2R]) (by omega)
      _ ≤ (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2) * (c / Real.sqrt (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = F_k * (c / Real.sqrt (k : ℝ)) ^ k := by rw [mul_pow]
      _ ≤ F_k * v_cov := mul_le_mul_of_nonneg_left hcov_lb (by positivity)
  have hK_ge_k : k ≤ K := by
    have h1 : (k : ℝ) ≤ (K : ℝ) := le_trans hFk_v_ge (Nat.le_ceil _)
    exact_mod_cast h1
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hJ_ge_expr : Z₀ * (k : ℝ) ^ 4 * (1 + L' / A) ≤ (J : ℝ) := Nat.le_ceil _
  have hJ_ge_Z0k4 : Z₀ * (k : ℝ) ^ 4 ≤ (J : ℝ) := by
    have h1 : 1 ≤ 1 + L' / A := by
      have hdiv : 0 ≤ L' / A := div_nonneg (by linarith only [hL'_ge1]) (le_of_lt hA_pos)
      linarith only [hdiv]
    have hnn : 0 ≤ Z₀ * (k : ℝ) ^ 4 := by positivity
    nlinarith only [h1, hnn, hJ_ge_expr]
  have hJ1 : 1 ≤ J := by
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hk2R])
    have : (1 : ℝ) ≤ (J : ℝ) := by nlinarith only [hJ_ge_Z0k4, hZ₀100, hk4]
    exact_mod_cast this
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hδ₀1, hk2R]
  have hδJ_ge2 : 2 ≤ δ * (J : ℝ) := by
    have h1 : δ * (Z₀ * (k : ℝ) ^ 4) = δ₀ * Z₀ * (k : ℝ) ^ 2 := by
      simp only [δ]; field_simp [ne_of_gt hk_pos]
    have h2 : 4 ≤ δ₀ * Z₀ := by rwa [div_le_iff₀ hδ₀0, mul_comm] at hZ₀_δ
    have h3 : δ * (Z₀ * (k : ℝ) ^ 4) ≤ δ * (J : ℝ) :=
      mul_le_mul_of_nonneg_left hJ_ge_Z0k4 (le_of_lt hδ0)
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
    nlinarith only [h1, h2, h3, hk2sq]
  have hb₀1 : 1 ≤ b₀ := by
    have : 2 ≤ b₀ := Nat.le_floor (by exact_mod_cast hδJ_ge2)
    omega
  have hk4_ge16 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
    nlinarith only [hk2sq]
  have hηKJ_ge4 : 4 ≤ η * (K : ℝ) * (J : ℝ) := by
    have h1 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_k
    have h2 : 100 * (k : ℝ) ^ 4 ≤ (J : ℝ) := by
      have hk4_nn : 0 ≤ (k : ℝ) ^ 4 := by positivity
      nlinarith only [hJ_ge_Z0k4, hZ₀100, hk4_nn]
    have h3 : η * (k : ℝ) * (100 * (k : ℝ) ^ 4) = (5 / 2 : ℝ) * (k : ℝ) ^ 4 := by
      simp only [η]; field_simp [ne_of_gt hk_pos]; ring
    have h4 : η * (k : ℝ) * (100 * (k : ℝ) ^ 4) ≤ η * (K : ℝ) * (J : ℝ) := by
      gcongr
    linarith only [h3, h4, hk4_ge16]
  have hU_ge_half : η * (K : ℝ) * (J : ℝ) / 2 ≤ (U : ℝ) := by
    have h1 : η * (K : ℝ) * (J : ℝ) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
    linarith only [h1, hηKJ_ge4]
  have hU_le : (U : ℝ) ≤ η * (K : ℝ) * (J : ℝ) := Nat.floor_le (by positivity)
  have hU1 : 1 ≤ U := by
    have : (2 : ℝ) ≤ (U : ℝ) := by linarith only [hU_ge_half, hηKJ_ge4]
    exact_mod_cast (by linarith only [this] : (1 : ℝ) ≤ (U : ℝ))
  have hT_le : (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ) := Nat.floor_le (by positivity)
  have hd0T_le_U8 : (d₀ : ℝ) * (T : ℝ) ≤ (U : ℝ) / 8 := by
    have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
    have h1 : (d₀ : ℝ) * δ₀ ≤ 1 / 640 := by
      have hmul := mul_le_mul_of_nonneg_left hδ₀_d0 (le_of_lt hd0_pos)
      have hsimp : (d₀ : ℝ) * (1 / (640 * (d₀ : ℝ))) = 1 / 640 := by field_simp [ne_of_gt hd0_pos]
      linarith only [hmul, hsimp]
    have h2 : (d₀ : ℝ) * δ ≤ η / 16 := by
      simp only [δ, η]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
      have h3 : (d₀ : ℝ) * δ₀ * ((k : ℝ) ^ 2)⁻¹ ≤ (1 / 640) * ((k : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 : (1 / 640) * ((k : ℝ) ^ 2)⁻¹ ≤ (1 / (40 * (k : ℝ))) / 16 := by
        rw [div_div]
        have h640 : 640 * (k : ℝ) ≤ 640 * (k : ℝ) ^ 2 := by nlinarith only [hk2R]
        have hpos1 : 0 < 640 * (k : ℝ) := by positivity
        have hinv := one_div_le_one_div_of_le hpos1 h640
        have heq1 : (1 / 640) * ((k : ℝ) ^ 2)⁻¹ = 1 / (640 * (k : ℝ) ^ 2) := by ring
        have heq2 : (1 : ℝ) / (40 * (k : ℝ) * 16) = 1 / (640 * (k : ℝ)) := by ring
        linarith only [hinv, heq1, heq2]
      linarith only [h3, h4]
    calc (d₀ : ℝ) * (T : ℝ)
        ≤ (d₀ : ℝ) * (δ * (K : ℝ) * (J : ℝ)) :=
          mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = ((d₀ : ℝ) * δ) * ((K : ℝ) * (J : ℝ)) := by ring
      _ ≤ (η / 16) * ((K : ℝ) * (J : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (η * (K : ℝ) * (J : ℝ) / 2) / 8 := by ring
      _ ≤ (U : ℝ) / 8 := by linarith only [hU_ge_half]
  have hT_le_U8 : (T : ℝ) ≤ (U : ℝ) / 8 := by
    have hd01 : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith only [hd01, hT_nn, hd0T_le_U8]
  -- Step 4: Full row rank (Proposition 3.2) + nonzero M × M minor of ℳ̃
  have hfull_raw := hfull_rank hD₀_ge hF₀_ge hZ₀_ge hk2 hkr Λ_fin hmin_fin b_fin hb_fin_prim
    hmin_sub y hy_ker ψ_fin hψ_fin_nru hA_ge
  let _ : Fintype (sumsetKPlusOne Λ_fin S) := (sumsetKPlusOne_finite Λ_fin S).fintype
  have hfull_fin : ∀ c_vec : RowIdx k K J → E,
      (∀ (s : sumsetKPlusOne Λ_fin S) (t : Fin (T + 1)),
        ∑ row : RowIdx k K J,
          c_vec row * interpEntry (y s.1) (ψ_fin (Multiplicative.ofAdd s.1) : E)
            row.nu row.i row.j t.1 = 0) → c_vec = 0 := by
    intro c_vec hc_vec
    refine hfull_raw c_vec fun s hs t => ?_
    exact hc_vec ⟨s, hs⟩ t
  obtain ⟨cols, hΔ_ne⟩ := exists_nonzero_minor_transformed hb₀1
    (fun s : sumsetKPlusOne Λ_fin S => y s.1)
    (fun s : sumsetKPlusOne Λ_fin S => (ψ_fin (Multiplicative.ofAdd s.1) : E))
    hfull_fin
  set Δ : E := (Matrix.of fun (row col : RowIdx k K J) =>
    transformedEntry b₀ (y (cols col).1.1) (ψ_fin (Multiplicative.ofAdd (cols col).1.1) : E)
      row.nu row.i row.j (cols col).2.1).det
  -- Step 5: Contradiction proof that padicOrd v (z - 1) < a * U
  have hord_lt : (padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) : ℝ) < (a : ℝ) * (U : ℝ) := by
    by_contra hge
    push Not at hge
    have hord_z_ge : ((a * U : ℕ) : ℤ) ≤ padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) := by
      have h1 : (((a * U : ℕ) : ℤ) : ℝ) ≤ (padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) : ℝ) := by
        push_cast; exact hge
      exact_mod_cast h1
    have hord_ψb_ge : ((a * U : ℕ) : ℤ) ≤ padicOrd v ((ψ_fin (Multiplicative.ofAdd b_fin) : E) - 1) := by
      rw [hψ_fin_b]
      have hz_m0_ne1 : (χ (Multiplicative.ofAdd b) : E) ^ m₀ ≠ 1 := by
        simpa [ψ] using hψ_nru 1 Nat.one_pos
      have hu1 : 1 ≤ padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) := by
        have : 1 ≤ a * U := Nat.mul_pos ha hU1
        omega
      have hstep := padicOrd_pow_ge v hm₀_pos hu1 hz_ne1 hz_m0_ne1
      have heq : (ψ (Multiplicative.ofAdd b) : E) = (χ (Multiplicative.ofAdd b) : E) ^ m₀ := by
        simp [ψ]
      rw [heq]
      omega
    have hJ_big : 16 * (k : ℝ) ≤ (J : ℝ) := by
      have hk4_nn : 0 ≤ (k : ℝ) ^ 4 := by positivity
      have h100 : 100 * (k : ℝ) ^ 4 ≤ (J : ℝ) := by nlinarith only [hJ_ge_Z0k4, hZ₀100, hk4_nn]
      have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 :=
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith only [hk2R]) (by norm_num)
      nlinarith only [h100, hk_le_k4, hk_pos]
    have hdecomp_val : ∀ s : sumsetKPlusOne Λ_fin S, ∃ m_s : ℤ,
        (ψ_fin (Multiplicative.ofAdd s.1) : E) =
          (ψ_fin (Multiplicative.ofAdd b_fin) : E) ^ m_s *
            ∏ idx : Fin (k - 1), (ψ_fin (Multiplicative.ofAdd (w_lift idx)) : E) ^ (y s.1 idx) := by
      intro s
      obtain ⟨m_s, hm_s⟩ := hdecomp_s s.1
      refine ⟨m_s, ?_⟩
      have h1 : ψ_fin (Multiplicative.ofAdd s.1) =
          (ψ_fin (Multiplicative.ofAdd b_fin)) ^ m_s *
            ∏ idx : Fin (k - 1), (ψ_fin (Multiplicative.ofAdd (w_lift idx))) ^ (y s.1 idx) := by
        conv_lhs => rw [hm_s]
        rw [ofAdd_add, map_mul, ofAdd_zsmul, map_zpow, ofAdd_sum, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun idx _ => ?_
        rw [ofAdd_zsmul, map_zpow]
      have h2 := congr_arg (Units.coeHom E) h1
      simp only [Units.coeHom_apply, map_mul, map_zpow, map_prod] at h2
      exact h2
    have hM_card : Fintype.card (RowIdx k K J) = J * Nat.choose (K + k) k :=
      card_rowIdx k K J hk1
    set M_card : ℕ := Fintype.card (RowIdx k K J)
    have hlower : A * (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) ≤
        (padicOrd v Δ : ℝ) * P_val / (M_card : ℝ) :=
      padic_det_order_lower v hp hv_under hd₀ ha he_pos he_le hk2 hK1 hJ1 hU1 hb₀1
        hd0T_le_U8 hT_le_U8 hU_ge_half hU_le hJ_big
        (fun s : sumsetKPlusOne Λ_fin S => y s.1)
        (fun s : sumsetKPlusOne Λ_fin S => (ψ_fin (Multiplicative.ofAdd s.1) : E))
        (ψ_fin (Multiplicative.ofAdd b_fin) : E)
        (fun idx : Fin (k - 1) => (ψ_fin (Multiplicative.ofAdd (w_lift idx)) : E))
        hdecomp_val
        (fun idx => hψ_log_nbhd (ιAdd (w_lift idx)))
        (fun s => hψ_log_nbhd (ιAdd s.1))
        hord_ψb_ge cols hΔ_ne
    -- Step 6: Global upper bound (Lemma 4.2(iii)) and contradiction
    have hS_nn : 0 ≤ S := by positivity
    have hSK : S ≤ (K : ℝ) := by
      rw [div_le_iff₀ (by positivity : 0 < Q)]
      have hQ1 : 1 ≤ Q := by
        simp only [Q]
        have hk2sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2R]
        nlinarith only [hQ₀, hk2sq]
      nlinarith only [hQ1, hK_pos]
    have hsumset_norm : ∀ s : sumsetKPlusOne Λ_fin S,
        ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ ≤ ((k + 1 : ℝ) * S) := by
      intro ⟨s, f, hf_norm, hs_eq⟩
      change ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ ((k + 1 : ℝ) * S)
      rw [hs_eq]
      have hval : ((∑ i : Fin (k + 1), f i : Λ_fin) : EuclideanSpace ℝ (Fin k)) =
          ∑ i : Fin (k + 1), (f i : EuclideanSpace ℝ (Fin k)) := by
        simp
      rw [hval]
      calc ‖∑ i : Fin (k + 1), (f i : EuclideanSpace ℝ (Fin k))‖
          ≤ ∑ i : Fin (k + 1), ‖(f i : EuclideanSpace ℝ (Fin k))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (k + 1), S := Finset.sum_le_sum fun i _ => hf_norm i
        _ = ((k + 1 : ℝ) * S) := by simp
    have hys_b : ∀ (s : sumsetKPlusOne Λ_fin S) (idx : Fin (k - 1)),
        |(y s.1 idx : ℝ)| ≤
          (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B_len / v_cov) * ((k + 1 : ℝ) * S) := by
      intro s idx
      have h1 := hy_bound s.1 idx
      rw [hB_fin_eq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hsumset_norm s) (by positivity))
    have hψh_b : ∀ s : sumsetKPlusOne Λ_fin S,
        weilHeight (ψ_fin (Multiplicative.ofAdd s.1) : E) ≤ C' * A * ((k + 1 : ℝ) * S) := by
      intro s
      have h1 := hψ_ht (ιAdd s.1)
      have hnorm : ‖((ιAdd s.1 : Λ) : EuclideanSpace ℝ (Fin r))‖ =
          ‖(s.1 : EuclideanSpace ℝ (Fin k))‖ := ι.norm_map s.1.1
      rw [hnorm] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hsumset_norm s) (by positivity))
    have hupper := hglob_fin E hfin v hk2 hK1 hJ1 hδ0 hδ1 hδJ_ge2 hT_le hA_ge hv_cov_pos
      (norm_nonneg _) hS_nn hSK
      (fun s : sumsetKPlusOne Λ_fin S => y s.1)
      (fun s : sumsetKPlusOne Λ_fin S => (ψ_fin (Multiplicative.ofAdd s.1) : E))
      hys_b hψh_b cols hΔ_ne
    have hupper' : (padicOrd v Δ : ℝ) * P_val / (M_card : ℝ) ≤
        C₆ * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
          Real.log (M_card : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
          δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
      dsimp only [L', P_val, M_card, Δ]
      rw [hB_fin_eq]
      exact hupper
    have hrhs_lt : C₆ * ((K : ℝ) * (L' + (k : ℝ) * Real.log (2 * (k : ℝ))) +
          Real.log (M_card : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
          δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) <
        A * (K : ℝ) * (J : ℝ) / (640 * (k : ℝ)) :=
      padic_global_rhs_lt hk2 hK_ge_k hJ1 hM_card hC₆ hA_ge hL'_ge1
        hδ₀0 hδ₀1 hδ₀_small (le_max_right 1 (5120 * C₆ + 1)) hZ₀100 hZ₀_C6 hJ_ge_expr rfl rfl
    linarith only [hlower, hupper', hrhs_lt]
  -- Step 7: Conclude from padicOrd v (z - 1) < a * U ≤ η * a * K * J
  have hordP_le_AU : (padicOrd v ((χ (Multiplicative.ofAdd b) : E) - 1) : ℝ) * P_val ≤ A * (U : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hord_lt) (le_of_lt hP_pos)
    have heq : (a : ℝ) * (U : ℝ) * P_val = A * (U : ℝ) := by simp only [A]; ring
    linarith only [hmul, heq]
  have hV_pos : 0 < ZLattice.covolume Λ volume := by
    have h1 := lem_balls_covol_ge hr Λ hc hmin_Λ
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    exact lt_of_lt_of_le (by positivity) h1
  have hK_red1 : 1 ≤ K_red := by
    have hnn : 0 ≤ (Real.exp 1 * Real.log 2)⁻¹ := by positivity
    linarith only [hnn]
  exact padic_finish_ge_two hk2 hkr hD₀1 hF₀1 hZ₀100 hK_red1
    (le_max_right _ _) (le_max_right _ _)
    hA_pos hv_cov_pos hV_pos hL'_ge1 hFk_v_ge rfl rfl hU_le hordP_le_AU hcost

end BugeaudPadicLogs
