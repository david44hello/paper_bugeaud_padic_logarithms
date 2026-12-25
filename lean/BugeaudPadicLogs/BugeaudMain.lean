-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.Defs
public import BugeaudPadicLogs.HeightTools
public import BugeaudPadicLogs.PadicMain

/-!
# Proof of Theorem 1.2 (Unconditional Resolution of Bugeaud's Problem 1.5, Section 5.2)

Deduces both the main bound (1.4) and refined bound (1.5) of Theorem 1.2 from Theorem 1.1
(`PadicMain`) by intersecting the weighted exponent lattice `ℤ^n` with the valuation kernel
`ker φ` and the residue-field reduction kernel `ker (mod 𝔭)`.
-/

@[expose] public section

open scoped BigOperators NumberField Pointwise
open MeasureTheory

namespace BugeaudPadicLogs

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_of_subset_one_le_real {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real _ _ fun i hi => hf i (Finset.sdiff_subset hi)
  have h2 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi))
  nlinarith

private lemma natAbs_cast_eq_abs_real (k : ℤ) : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg (by exact_mod_cast hk)]
    have h : (k.natAbs : ℤ) = k := by omega
    rw [← Int.cast_natCast k.natAbs, h]
  · rw [abs_of_neg (by exact_mod_cast hk)]
    have h : (k.natAbs : ℤ) = -k := by omega
    rw [← Int.cast_natCast k.natAbs, h, Int.cast_neg]

/-- Monotonicity of `x ↦ x * (1 + log⁺(B / x))` on `(0, ∞)` for `B ≥ 0`. -/
private lemma mul_one_add_logPlus_div_mono {B x y : ℝ}
    (hB : 0 ≤ B) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    x * (1 + logPlus (B / x)) ≤ y * (1 + logPlus (B / y)) := by
  by_cases hBx : B ≤ x
  · have hBx1 : B / x ≤ 1 := (div_le_one hx).mpr hBx
    have hBy1 : B / y ≤ 1 := (div_le_one hy).mpr (hBx.trans hxy)
    have hlp_x : logPlus (B / x) = 0 := by
      rcases eq_or_lt_of_le hB with rfl | hBpos
      · simp [logPlus]
      · exact logPlus_eq_zero_of_le_one (div_pos hBpos hx) hBx1
    have hlp_y : logPlus (B / y) = 0 := by
      rcases eq_or_lt_of_le hB with rfl | hBpos
      · simp [logPlus]
      · exact logPlus_eq_zero_of_le_one (div_pos hBpos hy) hBy1
    rw [hlp_x, hlp_y]
    linarith
  · push_neg at hBx
    have hBpos : 0 < B := hx.trans hBx
    have h1_lt_Bx : 1 < B / x := (one_lt_div hx).mpr hBx
    have hlog_Bx_nonneg : 0 ≤ Real.log (B / x) := Real.log_nonneg (le_of_lt h1_lt_Bx)
    have hlp_x : logPlus (B / x) = Real.log (B / x) := max_eq_right hlog_Bx_nonneg
    rw [hlp_x]
    by_cases hBy : B ≤ y
    · have hBy1 : B / y ≤ 1 := (div_le_one hy).mpr hBy
      have hlp_y : logPlus (B / y) = 0 := logPlus_eq_zero_of_le_one (div_pos hBpos hy) hBy1
      rw [hlp_y, add_zero, mul_one]
      have hlog_le : Real.log (B / x) ≤ B / x - 1 := Real.log_le_sub_one_of_pos (div_pos hBpos hx)
      have hx_mul : x * (1 + Real.log (B / x)) ≤ x * (B / x) := by
        nlinarith
      have hcancel : x * (B / x) = B := mul_div_cancel₀ B (ne_of_gt hx)
      linarith
    · push_neg at hBy
      have h1_lt_By : 1 < B / y := (one_lt_div hy).mpr hBy
      have hlog_By_nonneg : 0 ≤ Real.log (B / y) := Real.log_nonneg (le_of_lt h1_lt_By)
      have hlp_y : logPlus (B / y) = Real.log (B / y) := max_eq_right hlog_By_nonneg
      rw [hlp_y]
      have hdiv_eq : B / x = (B / y) * (y / x) := by
        field_simp
      have hlog_split : Real.log (B / x) = Real.log (B / y) + Real.log (y / x) := by
        rw [hdiv_eq, Real.log_mul (ne_of_gt (div_pos hBpos hy)) (ne_of_gt (div_pos hy hx))]
      have hlog_yx : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
      have hterm1 : x * Real.log (y / x) ≤ y - x := by
        have hmul := mul_le_mul_of_nonneg_left hlog_yx (le_of_lt hx)
        have hcancel : x * (y / x - 1) = y - x := by
          field_simp
        linarith
      have hterm2 : x * Real.log (B / y) ≤ y * Real.log (B / y) :=
        mul_le_mul_of_nonneg_right hxy hlog_By_nonneg
      rw [hlog_split]
      linarith

/-- Elementary Cauchy–Schwarz inequality on `Fin n`: `∑ a_i ≤ √n * √(∑ a_i^2)`. -/
private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {n : ℕ} (a : Fin n → ℝ) :
    ∑ i : Fin n, a i ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (a i) ^ 2) := by
  have hsq : (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (a i) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
        (n : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j : Fin n, a j) + ∑ j : Fin n, (a j) ^ 2 := by
      intro i
      simp_rw [sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 1
      congr 1
      rw [Finset.mul_sum]
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
        2 * ((n : ℝ) * ∑ i : Fin n, (a i) ^ 2 - (∑ i : Fin n, a i) ^ 2) := by
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    linarith
  have hsr : ∑ i : Fin n, a i ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, (a i) ^ 2) := by
    calc ∑ i : Fin n, a i ≤ |∑ i : Fin n, a i| := le_abs_self _
      _ = Real.sqrt ((∑ i : Fin n, a i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, (a i) ^ 2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at hsr
  exact hsr

/-- Exponent bound `(r^(5/2))^r * (√n)^n ≤ n^(3n)` for `1 ≤ r ≤ n`. -/
private lemma rpow_five_halves_mul_sqrt_le {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ((r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (Real.sqrt (n : ℝ)) ^ n ≤ (n : ℝ) ^ (3 * n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hr hrn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have h1 : (r : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg r) hrn' (by norm_num)
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) :=
    Real.one_le_rpow hn1 (by norm_num)
  have h3 : ((r : ℝ) ^ ((5 : ℝ) / 2)) ^ r ≤ ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ n :=
    calc ((r : ℝ) ^ ((5 : ℝ) / 2)) ^ r
        ≤ ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ r :=
          pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg r) _) h1 r
      _ ≤ ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ n := pow_le_pow_right₀ h2 hrn
  have h4 : ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ n * (Real.sqrt (n : ℝ)) ^ n = (n : ℝ) ^ (3 * n) := by
    rw [Real.sqrt_eq_rpow, ← mul_pow, ← Real.rpow_add hn0]
    have h3eq : (5 : ℝ) / 2 + (1 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3eq, Real.rpow_natCast, ← pow_mul]
  calc ((r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (Real.sqrt (n : ℝ)) ^ n
      ≤ ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ n * (Real.sqrt (n : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.sqrt_nonneg _) n)
    _ = (n : ℝ) ^ (3 * n) := h4

/-- Coordinates in an orthonormal basis equal inner products with basis vectors. -/
private lemma orthonormalBasis_toBasis_repr_eq_inner {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis ι ℝ V) (x : V) (i : ι) :
    e.toBasis.repr x i = @inner ℝ _ _ (e i) x := by
  have hsum : ∑ j : ι, (e.toBasis.repr x j) • e j = x := by
    simpa [OrthonormalBasis.coe_toBasis] using e.toBasis.sum_repr x
  rw [← hsum, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
  simp

/-- Euclidean norm of a linear combination of an orthonormal basis. -/
private lemma norm_sum_smul_orthonormalBasis {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis ι ℝ V) (c : ι → ℝ) :
    ‖∑ i : ι, c i • e i‖ = Real.sqrt (∑ i : ι, (c i) ^ 2) := by
  have hsq : ‖∑ i : ι, c i • e i‖ ^ 2 = ∑ i : ι, (c i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Integer scalar multiplication agrees with cast real scalar multiplication in an `ℝ`-module. -/
private lemma int_smul_eq_real_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℤ) (v : V) : k • v = (k : ℝ) • v := by
  have h : (k • (1 : ℝ)) • v = k • ((1 : ℝ) • v) := smul_assoc k (1 : ℝ) v
  rw [one_smul, zsmul_eq_mul, mul_one] at h
  exact h.symm

/-- Covolume of a lattice spanned by an `ℝ`-basis `b` in `EuclideanSpace ℝ (Fin n)` equals
`|det (⟪e i, b j⟫)|` for any orthonormal basis `e`. -/
private lemma covolume_eq_abs_det_orthonormal {n k : ℕ}
    (e : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin n)))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin n)))
    (hb : Submodule.span ℤ (Set.range b) = Λ) :
    ZLattice.covolume Λ volume =
      |(Matrix.of fun i j : Fin k => @inner ℝ _ _ (e i) (b j)).det| := by
  have hfd : IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain b) volume := by
    rw [← hb]
    exact ZSpan.isAddFundamentalDomain b volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hfd]
  simp only [measureReal_def]
  let f : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.toBasis.equiv b (Equiv.refl (Fin k))
  have hf_basis : ∀ j : Fin k, f (e j) = b j := by
    intro j
    rw [← OrthonormalBasis.coe_toBasis]
    dsimp only [f]
    rw [Module.Basis.equiv_apply]
    rfl
  have hf_repr : ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin k,
      b.repr (f x) i = e.toBasis.repr x i := by
    intro x i
    have hx : x = ∑ j : Fin k, (e.toBasis.repr x j) • e j := by
      simpa only [OrthonormalBasis.coe_toBasis] using (e.toBasis.sum_repr x).symm
    change b.coord i (f x) = e.toBasis.repr x i
    rw [hx, map_sum, map_sum]
    simp [map_smul, hf_basis, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  have hfl : ∀ x, f.toLinearMap x = f x := fun _ => rfl
  have himg : (f.toLinearMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
      ZSpan.fundamentalDomain e.toBasis = ZSpan.fundamentalDomain b := by
    ext y
    simp only [Set.mem_image, ZSpan.mem_fundamentalDomain, hfl]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      rw [hf_repr]
      exact hx i
    · intro hy
      refine ⟨f.symm y, fun i => ?_, f.apply_symm_apply y⟩
      rw [← hf_repr, f.apply_symm_apply]
      exact hy i
  have hvol_e : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    have he_repr : ∀ j : Fin k, e.toBasis.repr (e j) = Finsupp.single j 1 := fun j => by
      rw [← OrthonormalBasis.coe_toBasis]
      exact e.toBasis.repr_self j
    have hsub : ZSpan.fundamentalDomain e.toBasis ⊆ parallelepiped ℝ e := by
      intro x hx
      rw [ZSpan.mem_fundamentalDomain] at hx
      simp only [parallelepiped, Set.mem_image]
      refine ⟨fun i => e.toBasis.repr x i, ⟨fun i => (hx i).1, fun i => le_of_lt (hx i).2⟩, ?_⟩
      simpa only [OrthonormalBasis.coe_toBasis] using e.toBasis.sum_repr x
    have hdiff_null : volume (parallelepiped ℝ e \ ZSpan.fundamentalDomain e.toBasis) = 0 := by
      have hdiff_sub : parallelepiped ℝ e \ ZSpan.fundamentalDomain e.toBasis ⊆
          ⋃ i : Fin k, {x : EuclideanSpace ℝ (Fin n) | e.toBasis.repr x i = 1} := by
        intro x ⟨hx_p, hx_not⟩
        simp only [parallelepiped, Set.mem_image] at hx_p
        obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx_p
        have hrepr_t : ∀ i : Fin k, e.toBasis.repr (∑ j : Fin k, t j • e j) i = t i := by
          intro i
          change e.toBasis.coord i (∑ j : Fin k, t j • e j) = t i
          rw [map_sum]
          simp [Module.Basis.coord_apply, he_repr, Finsupp.single_apply]
        rw [ZSpan.mem_fundamentalDomain] at hx_not
        push_neg at hx_not
        obtain ⟨i, hi⟩ := hx_not
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        simp only [Set.mem_setOf_eq, hrepr_t]
        rw [hrepr_t i] at hi
        have h0i : 0 ≤ t i := ht0 i
        have h1i : t i ≤ 1 := ht1 i
        have hnotlt : ¬ (t i < 1) := by
          intro hlt
          exact hi ⟨h0i, hlt⟩
        linarith
      refine measure_mono_null hdiff_sub (measure_iUnion_null fun i => ?_)
      have hpre : {x : EuclideanSpace ℝ (Fin n) | e.toBasis.repr x i = 1} =
          (fun x => (-e i) + x) ⁻¹' (LinearMap.ker (e.toBasis.coord i) : Set _) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
          map_add, map_neg, Module.Basis.coord_apply]
        have hei : e.toBasis.repr (e i) i = 1 := by
          rw [he_repr i, Finsupp.single_eq_same]
        rw [hei]
        constructor <;> intro h <;> linarith
      rw [hpre, measure_preimage_add]
      have hne_top : LinearMap.ker (e.toBasis.coord i) ≠ ⊤ := by
        intro htop
        have hmem : e i ∈ LinearMap.ker (e.toBasis.coord i) := by
          rw [htop]; trivial
        rw [LinearMap.mem_ker, Module.Basis.coord_apply] at hmem
        have hei : e.toBasis.repr (e i) i = 1 := by
          rw [he_repr i, Finsupp.single_eq_same]
        linarith
      exact Measure.addHaar_submodule volume _ hne_top
    have hle1 : volume (ZSpan.fundamentalDomain e.toBasis) ≤ volume (parallelepiped ℝ e) :=
      measure_mono hsub
    have hle2 : volume (parallelepiped ℝ e) ≤ volume (ZSpan.fundamentalDomain e.toBasis) := by
      have hunion : parallelepiped ℝ e ⊆
          ZSpan.fundamentalDomain e.toBasis ∪
            (parallelepiped ℝ e \ ZSpan.fundamentalDomain e.toBasis) := by
        intro x hx
        by_cases h : x ∈ ZSpan.fundamentalDomain e.toBasis
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      calc volume (parallelepiped ℝ e)
          ≤ volume (ZSpan.fundamentalDomain e.toBasis ∪
              (parallelepiped ℝ e \ ZSpan.fundamentalDomain e.toBasis)) := measure_mono hunion
        _ ≤ volume (ZSpan.fundamentalDomain e.toBasis) +
              volume (parallelepiped ℝ e \ ZSpan.fundamentalDomain e.toBasis) := measure_union_le _ _
        _ = volume (ZSpan.fundamentalDomain e.toBasis) := by rw [hdiff_null, add_zero]
    rw [le_antisymm hle1 hle2]
    exact OrthonormalBasis.volume_parallelepiped e
  rw [← himg, Measure.addHaar_image_linearMap volume f.toLinearMap, hvol_e, mul_one,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  congr 1
  rw [← LinearMap.det_toMatrix e.toBasis f.toLinearMap]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.of_apply, hfl]
  have hfj : f (e.toBasis j) = b j := by
    rw [OrthonormalBasis.coe_toBasis]
    exact hf_basis j
  rw [hfj, orthonormalBasis_toBasis_repr_eq_inner]

/-- Saturated hyperplane section `ker φ` of a rank-`n` lattice (`n ≥ 2`) along a nonzero linear
form `φ : Λ₀ →+ ℤ` represented by `v_φ`: embeds isometrically as a rank-`(n - 1)` lattice `Λ₁`
with `covol(Λ₁) ≤ ‖v_φ‖ * covol(Λ₀)`. -/
private lemma hyperplane_section_lattice {n : ℕ} (hn : 2 ≤ n)
    (Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    (b₀_int : Module.Basis (Fin n) ℤ Λ₀)
    (φ : Λ₀ →+ ℤ) (hφ : φ ≠ 0)
    (v_φ : EuclideanSpace ℝ (Fin n))
    (hv_φ : ∀ s : Λ₀, @inner ℝ _ _ v_φ (s : EuclideanSpace ℝ (Fin n)) = (φ s : ℝ)) :
    ∃ (ι : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin (n - 1))))
      (_ : DiscreteTopology Λ₁) (_ : IsZLattice ℝ Λ₁)
      (b₁ : Module.Basis (Fin (n - 1)) ℝ (EuclideanSpace ℝ (Fin (n - 1)))),
      Submodule.span ℤ (Set.range b₁) = Λ₁ ∧
      (∀ x : EuclideanSpace ℝ (Fin (n - 1)),
        x ∈ Λ₁ ↔ ∃ s : Λ₀, (s : EuclideanSpace ℝ (Fin n)) = ι x ∧ φ s = 0) ∧
      (∀ s : Λ₀, φ s = 0 →
        ∃ x : Λ₁, ι (x : EuclideanSpace ℝ (Fin (n - 1))) = (s : EuclideanSpace ℝ (Fin n))) ∧
      ZLattice.covolume Λ₁ volume ≤ ‖v_φ‖ * ZLattice.covolume Λ₀ volume := by
  classical
  have hv_ne : v_φ ≠ 0 := by
    intro hv0
    apply hφ
    ext s
    have h := hv_φ s
    rw [hv0, inner_zero_left] at h
    exact_mod_cast h.symm
  have hv_norm_pos : 0 < ‖v_φ‖ := norm_pos_iff.mpr hv_ne
  -- Choose a generator `g > 0` of `φ(Λ₀)` attained at `u₀ ∈ Λ₀`.
  have hS_ne : ∃ k : ℕ, 0 < k ∧ ∃ s : Λ₀, φ s = (k : ℤ) := by
    have hex : ∃ s : Λ₀, φ s ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hφ (AddMonoidHom.ext hall)
    obtain ⟨s, hs⟩ := hex
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · refine ⟨(-φ s).toNat, by omega, -s, ?_⟩
      rw [map_neg]
      omega
    · refine ⟨(φ s).toNat, by omega, s, ?_⟩
      omega
  let g : ℕ := Nat.find hS_ne
  have hg_spec : 0 < g ∧ ∃ u₀ : Λ₀, φ u₀ = (g : ℤ) := Nat.find_spec hS_ne
  have hg_pos : 0 < g := hg_spec.1
  obtain ⟨u₀, hu₀⟩ := hg_spec.2
  have hg_dvd : ∀ s : Λ₀, (g : ℤ) ∣ φ s := by
    have haux : ∀ k : ℕ, ∀ s : Λ₀, (φ s).natAbs = k → (g : ℤ) ∣ φ s := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro s hs
        by_cases hk0 : k = 0
        · have h0 : φ s = 0 := by omega
          rw [h0]
          exact dvd_zero _
        · by_cases hlt : k < g
          · exfalso
            rcases lt_or_gt_of_ne (by omega : φ s ≠ 0) with hneg | hpos
            · exact Nat.find_min hS_ne hlt ⟨by omega, -s, by rw [map_neg]; omega⟩
            · exact Nat.find_min hS_ne hlt ⟨by omega, s, by omega⟩
          · rcases lt_or_gt_of_ne (by omega : φ s ≠ 0) with hneg | hpos
            · have hsub : (φ (s + u₀)).natAbs < k := by rw [map_add, hu₀]; omega
              have hd : (g : ℤ) ∣ φ (s + u₀) := ih _ hsub (s + u₀) rfl
              rw [map_add, hu₀] at hd
              exact (dvd_add_left (dvd_refl (g : ℤ))).mp hd
            · have hsub : (φ (s - u₀)).natAbs < k := by rw [map_sub, hu₀]; omega
              have hd : (g : ℤ) ∣ φ (s - u₀) := ih _ hsub (s - u₀) rfl
              rw [map_sub, hu₀] at hd
              have hadd := dvd_add hd (dvd_refl (g : ℤ))
              simpa [sub_add_cancel] using hadd
    intro s
    exact haux (φ s).natAbs s rfl
  -- Orthogonal complement `W = (ℝ ∙ v_φ)ᗮ` of dimension `m = n - 1`.
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {v_φ})ᗮ
  have hmemW : ∀ w : EuclideanSpace ℝ (Fin n), w ∈ W ↔ @inner ℝ _ _ v_φ w = 0 := by
    intro w
    rw [Submodule.mem_orthogonal']
    constructor
    · intro h
      rw [real_inner_comm]
      exact h v_φ (Submodule.subset_span (Set.mem_singleton v_φ))
    · intro h y hy
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      rw [inner_smul_right, real_inner_comm, h, mul_zero]
  have hdimW : Module.finrank ℝ W = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v_φ})
    have h1 : Module.finrank ℝ (Submodule.span ℝ {v_φ}) = 1 := finrank_span_singleton hv_ne
    have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    rw [h1, hV] at hsum
    change 1 + Module.finrank ℝ W = n at hsum
    omega
  let m : ℕ := n - 1
  have hm_add : m + 1 = n := by omega
  let ob : OrthonormalBasis (Fin m) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hdimW)
  let e_m : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let eqW : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] W := e_m.equiv ob (Equiv.refl (Fin m))
  let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    W.subtypeₗᵢ.comp eqW.toLinearIsometry
  have hι_memW : ∀ x : EuclideanSpace ℝ (Fin m), ι x ∈ W := fun x => (eqW x).2
  have hι_basis : ∀ j : Fin m, ι (e_m j) = (ob j : EuclideanSpace ℝ (Fin n)) := by
    intro j
    change ((eqW (e_m j) : W) : EuclideanSpace ℝ (Fin n)) = (ob j : EuclideanSpace ℝ (Fin n))
    simp [eqW, OrthonormalBasis.equiv_apply]
  let Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
    Λ₀.comap (ι.toLinearMap.restrictScalars ℤ)
  have hΛ₁_iff : ∀ x : EuclideanSpace ℝ (Fin m),
      x ∈ Λ₁ ↔ ∃ s : Λ₀, (s : EuclideanSpace ℝ (Fin n)) = ι x ∧ φ s = 0 := by
    intro x
    constructor
    · intro hx
      have hmem : ι x ∈ Λ₀ := hx
      refine ⟨⟨ι x, hmem⟩, rfl, ?_⟩
      have h0 : (@inner ℝ _ _ v_φ (ι x) : ℝ) = 0 := (hmemW (ι x)).mp (hι_memW x)
      have hφ0 := hv_φ ⟨ι x, hmem⟩
      exact_mod_cast hφ0.symm.trans h0
    · rintro ⟨s, hs, _⟩
      change ι x ∈ Λ₀
      rw [← hs]
      exact s.2
  have hker_surj : ∀ s : Λ₀, φ s = 0 →
      ∃ x : Λ₁, ι (x : EuclideanSpace ℝ (Fin m)) = (s : EuclideanSpace ℝ (Fin n)) := by
    intro s hs
    have hsW : (s : EuclideanSpace ℝ (Fin n)) ∈ W := by
      rw [hmemW, hv_φ s, hs, Int.cast_zero]
    let x : EuclideanSpace ℝ (Fin m) := eqW.symm ⟨(s : EuclideanSpace ℝ (Fin n)), hsW⟩
    have hx_eq : ι x = (s : EuclideanSpace ℝ (Fin n)) := by
      change ((eqW (eqW.symm ⟨(s : EuclideanSpace ℝ (Fin n)), hsW⟩) : W) :
        EuclideanSpace ℝ (Fin n)) = (s : EuclideanSpace ℝ (Fin n))
      rw [eqW.apply_symm_apply]
    have hx_mem : x ∈ Λ₁ := (hΛ₁_iff x).mpr ⟨s, hx_eq.symm, hs⟩
    exact ⟨⟨x, hx_mem⟩, hx_eq⟩
  -- `DiscreteTopology Λ₁` via isometric injection into `Λ₀`.
  haveI hdisc₁ : DiscreteTopology Λ₁ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    let inc : Λ₁ → Λ₀ := fun y => ⟨ι y.1, y.2⟩
    have hcont : Continuous inc := (ι.continuous.comp continuous_subtype_val).subtype_mk _
    have hopen : IsOpen ({inc x} : Set Λ₀) := isOpen_discrete _
    have hpre : inc ⁻¹' {inc x} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, inc, Subtype.ext_iff]
      exact ι.injective.eq_iff
    rw [← hpre]
    exact hopen.preimage hcont
  -- Build an `ℝ`-basis `b₀_real` of `ℝ^n` from `b₀_int` to prove `IsZLattice ℝ Λ₁`.
  have hb₀_span_top : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤
      Submodule.span ℝ (Set.range fun i : Fin n => (b₀_int i : EuclideanSpace ℝ (Fin n))) := by
    rw [← IsZLattice.span_top (K := ℝ) (L := Λ₀)]
    refine Submodule.span_le.mpr ?_
    intro y hy
    have hrepr : y = ∑ i : Fin n, (b₀_int.repr ⟨y, hy⟩ i : ℝ) •
        (b₀_int i : EuclideanSpace ℝ (Fin n)) := by
      have h := congrArg Λ₀.subtype (b₀_int.sum_repr ⟨y, hy⟩)
      rw [map_sum] at h
      simp_rw [map_zsmul, Submodule.coe_subtype, int_smul_eq_real_smul] at h
      exact h.symm
    rw [hrepr]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard_n : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp [finrank_euclideanSpace_fin]
  let b₀_real : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfTopLeSpanOfCardEqFinrank (fun i : Fin n => (b₀_int i : EuclideanSpace ℝ (Fin n)))
      hb₀_span_top hcard_n
  have hb₀_real_apply : ∀ i : Fin n, b₀_real i = (b₀_int i : EuclideanSpace ℝ (Fin n)) := by
    intro i
    exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ hb₀_span_top hcard_n) i
  -- Prove `IsZLattice ℝ Λ₁`.
  haveI hlat₁ : IsZLattice ℝ Λ₁ := by
    refine ⟨eq_top_iff.mpr fun x _ => ?_⟩
    let r : Fin n → ℝ := fun i => b₀_real.repr (ι x) i
    let k : Fin n → ℤ := fun i => φ (b₀_int i) / (g : ℤ)
    have hk_mul : ∀ i : Fin n, k i * (g : ℤ) = φ (b₀_int i) := fun i =>
      Int.ediv_mul_cancel (hg_dvd (b₀_int i))
    have hw_ker : ∀ i : Fin n, φ (b₀_int i - k i • u₀) = 0 := by
      intro i
      rw [map_sub, map_zsmul, hu₀, smul_eq_mul, hk_mul i, sub_self]
    let y : Fin n → Λ₁ := fun i => Classical.choose (hker_surj (b₀_int i - k i • u₀) (hw_ker i))
    have hy_eq : ∀ i : Fin n, ι (y i : EuclideanSpace ℝ (Fin m)) =
        (b₀_int i : EuclideanSpace ℝ (Fin n)) - (k i : ℝ) • (u₀ : EuclideanSpace ℝ (Fin n)) := by
      intro i
      calc ι (y i : EuclideanSpace ℝ (Fin m))
          = ((b₀_int i - k i • u₀ : Λ₀) : EuclideanSpace ℝ (Fin n)) :=
            Classical.choose_spec (hker_surj (b₀_int i - k i • u₀) (hw_ker i))
        _ = (b₀_int i : EuclideanSpace ℝ (Fin n)) - (k i : ℝ) • (u₀ : EuclideanSpace ℝ (Fin n)) := by
            rw [Submodule.coe_sub, SetLike.val_smul, int_smul_eq_real_smul]
    have hdecomp : ι x = ι (∑ i : Fin n, r i • (y i : EuclideanSpace ℝ (Fin m))) +
        (∑ i : Fin n, r i * (k i : ℝ)) • (u₀ : EuclideanSpace ℝ (Fin n)) := by
      have hsum : ι x = ∑ i : Fin n, r i • (b₀_int i : EuclideanSpace ℝ (Fin n)) := by
        simpa [r, hb₀_real_apply] using (b₀_real.sum_repr (ι x)).symm
      rw [hsum, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hy_eq i, smul_sub, smul_smul, sub_add_cancel]
    have hcoeff_zero : ∑ i : Fin n, r i * (k i : ℝ) = 0 := by
      have hinner := congrArg (@inner ℝ _ _ v_φ) hdecomp
      rw [(hmemW (ι x)).mp (hι_memW x), inner_add_right,
        (hmemW _).mp (hι_memW _), zero_add, inner_smul_right, hv_φ u₀, hu₀] at hinner
      have hg_ne : ((g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hg_pos
      exact (mul_eq_zero.mp hinner.symm).resolve_right hg_ne
    rw [hcoeff_zero, zero_smul, add_zero] at hdecomp
    have hx_eq : x = ∑ i : Fin n, r i • (y i : EuclideanSpace ℝ (Fin m)) := ι.injective hdecomp
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (y i).2)
  -- Construct a `ℤ`-basis of `Λ₁` of length `m` using the splitting `Λ₀ ≃ₗ[ℤ] Λ₁ × ℤ`.
  haveI : Module.Free ℤ Λ₁ := ZLattice.module_free ℝ Λ₁
  haveI : Module.Finite ℤ Λ₁ := ZLattice.module_finite ℝ Λ₁
  have hsplit_ker : ∀ s : Λ₀, φ (s - (φ s / (g : ℤ)) • u₀) = 0 := by
    intro s
    rw [map_sub, map_zsmul, hu₀, smul_eq_mul, Int.ediv_mul_cancel (hg_dvd s), sub_self]
  let toΛ₁ : Λ₀ → Λ₁ := fun s =>
    Classical.choose (hker_surj (s - (φ s / (g : ℤ)) • u₀) (hsplit_ker s))
  have htoΛ₁ : ∀ s : Λ₀,
      ι (toΛ₁ s : EuclideanSpace ℝ (Fin m)) =
        (s : EuclideanSpace ℝ (Fin n)) -
          (φ s / (g : ℤ)) • (u₀ : EuclideanSpace ℝ (Fin n)) := by
    intro s
    exact Classical.choose_spec (hker_surj (s - (φ s / (g : ℤ)) • u₀) (hsplit_ker s))
  let e_split : Λ₀ ≃ₗ[ℤ] Λ₁ × ℤ :=
    { toFun := fun s => (toΛ₁ s, φ s / (g : ℤ))
      map_add' := fun s₁ s₂ => by
        have hq_add : φ (s₁ + s₂) / (g : ℤ) = φ s₁ / (g : ℤ) + φ s₂ / (g : ℤ) := by
          rw [map_add]
          have h1 := Int.ediv_mul_cancel (hg_dvd s₁)
          have h2 := Int.ediv_mul_cancel (hg_dvd s₂)
          have h12 := Int.ediv_mul_cancel (hg_dvd (s₁ + s₂))
          rw [map_add] at h12
          have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hg_pos
          exact mul_right_cancel₀ hg_ne (by linarith)
        refine Prod.ext (Subtype.ext (ι.injective ?_)) hq_add
        change ι (toΛ₁ (s₁ + s₂) : EuclideanSpace ℝ (Fin m)) =
          ι ((toΛ₁ s₁ : EuclideanSpace ℝ (Fin m)) + (toΛ₁ s₂ : EuclideanSpace ℝ (Fin m)))
        rw [map_add, htoΛ₁, htoΛ₁, htoΛ₁, hq_add, Submodule.coe_add, add_zsmul]
        abel
      map_smul' := fun c s => by
        have hq_smul : φ (c • s) / (g : ℤ) = c * (φ s / (g : ℤ)) := by
          have h1 := Int.ediv_mul_cancel (hg_dvd s)
          have h2 := Int.ediv_mul_cancel (hg_dvd (c • s))
          rw [map_zsmul, smul_eq_mul] at h2 ⊢
          have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hg_pos
          exact mul_right_cancel₀ hg_ne (by rw [h2, mul_assoc, h1])
        refine Prod.ext (Subtype.ext (ι.injective ?_)) (by simpa [smul_eq_mul] using hq_smul)
        change ι (toΛ₁ (c • s) : EuclideanSpace ℝ (Fin m)) =
          ι (c • (toΛ₁ s : EuclideanSpace ℝ (Fin m)))
        rw [map_zsmul, htoΛ₁, htoΛ₁, hq_smul]
        simp only [SetLike.val_smul, smul_sub, mul_zsmul]
      invFun := fun p => ⟨ι (p.1 : EuclideanSpace ℝ (Fin m)) +
          p.2 • (u₀ : EuclideanSpace ℝ (Fin n)),
        Λ₀.add_mem p.1.2 (Λ₀.smul_mem p.2 u₀.2)⟩
      left_inv := fun s => by
        ext
        simp only [htoΛ₁, sub_add_cancel]
      right_inv := fun ⟨x, q⟩ => by
        have hφ_inv : φ ⟨ι (x : EuclideanSpace ℝ (Fin m)) + q • (u₀ : EuclideanSpace ℝ (Fin n)),
            Λ₀.add_mem x.2 (Λ₀.smul_mem q u₀.2)⟩ = q * (g : ℤ) := by
          have hinner := hv_φ ⟨ι (x : EuclideanSpace ℝ (Fin m)) +
            q • (u₀ : EuclideanSpace ℝ (Fin n)), Λ₀.add_mem x.2 (Λ₀.smul_mem q u₀.2)⟩
          have hlhs : @inner ℝ _ _ v_φ (ι (x : EuclideanSpace ℝ (Fin m)) +
              q • (u₀ : EuclideanSpace ℝ (Fin n))) = ((q * (g : ℤ) : ℤ) : ℝ) := by
            rw [inner_add_right, (hmemW _).mp (hι_memW _), zero_add, int_smul_eq_real_smul,
              inner_smul_right, hv_φ u₀, hu₀]
            push_cast
            rfl
          exact_mod_cast (hinner.symm.trans hlhs)
        have hq_eq : φ ⟨ι (x : EuclideanSpace ℝ (Fin m)) + q • (u₀ : EuclideanSpace ℝ (Fin n)),
            Λ₀.add_mem x.2 (Λ₀.smul_mem q u₀.2)⟩ / (g : ℤ) = q := by
          rw [hφ_inv]
          have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hg_pos
          exact Int.mul_ediv_cancel q hg_ne
        refine Prod.ext (Subtype.ext (ι.injective ?_)) hq_eq
        rw [htoΛ₁, hq_eq]
        simp only [add_sub_cancel_right] }
  have hfinrank_Λ₀ : Module.finrank ℤ Λ₀ = n := by
    rw [Module.finrank_eq_card_basis b₀_int, Fintype.card_fin]
  have hfinrank_Λ₁ : Module.finrank ℤ Λ₁ = m := by
    have hprod : Module.finrank ℤ Λ₀ = Module.finrank ℤ Λ₁ + Module.finrank ℤ ℤ := by
      rw [e_split.finrank_eq, Module.finrank_prod]
    rw [hfinrank_Λ₀, Module.finrank_self ℤ] at hprod
    omega
  let b_choose := Module.Free.chooseBasis ℤ Λ₁
  have hcard_choose : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ₁) = m := by
    rw [← Module.finrank_eq_card_basis b_choose, hfinrank_Λ₁]
  let b₁_int : Module.Basis (Fin m) ℤ Λ₁ :=
    b_choose.reindex (Fintype.equivOfCardEq (by rw [hcard_choose, Fintype.card_fin]))
  have hb₁_span_Λ₁ : Submodule.span ℤ
      (Set.range fun j : Fin m => (b₁_int j : EuclideanSpace ℝ (Fin m))) = Λ₁ := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact (b₁_int j).2
    · intro x hx
      have hrepr : x = ∑ j : Fin m, b₁_int.repr ⟨x, hx⟩ j •
          (b₁_int j : EuclideanSpace ℝ (Fin m)) := by
        have h := congrArg Λ₁.subtype (b₁_int.sum_repr ⟨x, hx⟩)
        rw [map_sum] at h
        simp_rw [map_zsmul, Submodule.coe_subtype] at h
        exact h.symm
      rw [hrepr]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hb₁_span_top : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin m))) ≤
      Submodule.span ℝ (Set.range fun j : Fin m => (b₁_int j : EuclideanSpace ℝ (Fin m))) := by
    rw [← IsZLattice.span_top (K := ℝ) (L := Λ₁)]
    refine Submodule.span_le.mpr ?_
    intro x hx
    have hrepr : x = ∑ j : Fin m, (b₁_int.repr ⟨x, hx⟩ j : ℝ) •
        (b₁_int j : EuclideanSpace ℝ (Fin m)) := by
      have h := congrArg Λ₁.subtype (b₁_int.sum_repr ⟨x, hx⟩)
      rw [map_sum] at h
      simp_rw [map_zsmul, Submodule.coe_subtype, int_smul_eq_real_smul] at h
      exact h.symm
    rw [hrepr]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcard_m : Fintype.card (Fin m) = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simp [finrank_euclideanSpace_fin]
  let b₁ : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfTopLeSpanOfCardEqFinrank (fun j : Fin m => (b₁_int j : EuclideanSpace ℝ (Fin m)))
      hb₁_span_top hcard_m
  have hb₁_apply : ∀ j : Fin m, b₁ j = (b₁_int j : EuclideanSpace ℝ (Fin m)) := fun j =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ hb₁_span_top hcard_m) j
  have hb₁_zspan : Submodule.span ℤ (Set.range b₁) = Λ₁ := by
    have hr : Set.range b₁ = Set.range (fun j : Fin m => (b₁_int j : EuclideanSpace ℝ (Fin m))) := by
      ext y; simp [hb₁_apply]
    rw [hr, hb₁_span_Λ₁]
  -- Augmented basis `b_aug` of `Λ₀` indexed by `Fin (m + 1)`.
  let v_aug : Fin (m + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.cons (u₀ : EuclideanSpace ℝ (Fin n)) (fun j : Fin m => ι (b₁ j))
  have hv_aug_zspan : Submodule.span ℤ (Set.range v_aug) = Λ₀ := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine Fin.cases u₀.2 (fun j => ?_) i
      change ι (b₁ j) ∈ Λ₀
      rw [hb₁_apply j]
      exact (b₁_int j).2
    · intro y hy
      let s : Λ₀ := ⟨y, hy⟩
      have hsplit : y = (φ s / (g : ℤ)) • (u₀ : EuclideanSpace ℝ (Fin n)) +
          ι (toΛ₁ s : EuclideanSpace ℝ (Fin m)) := by
        rw [htoΛ₁ s]
        abel
      have hu₀_mem : (u₀ : EuclideanSpace ℝ (Fin n)) ∈ Submodule.span ℤ (Set.range v_aug) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hto_mem : ι (toΛ₁ s : EuclideanSpace ℝ (Fin m)) ∈
          Submodule.span ℤ (Set.range v_aug) := by
        have hrepr : (toΛ₁ s : EuclideanSpace ℝ (Fin m)) =
            ∑ j : Fin m, b₁_int.repr (toΛ₁ s) j • b₁ j := by
          have h := congrArg Λ₁.subtype (b₁_int.sum_repr (toΛ₁ s))
          rw [map_sum] at h
          simp_rw [map_zsmul, Submodule.coe_subtype, ← hb₁_apply] at h
          exact h.symm
        rw [hrepr, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_zsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu₀_mem) hto_mem
  have hv_aug_top : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤
      Submodule.span ℝ (Set.range v_aug) := by
    rw [← IsZLattice.span_top (K := ℝ) (L := Λ₀)]
    refine Submodule.span_le.mpr ?_
    intro y hy
    rw [← hv_aug_zspan] at hy
    refine Submodule.span_induction (fun z hz => Submodule.subset_span hz)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun a _ _ hx => by
        rw [int_smul_eq_real_smul]
        exact Submodule.smul_mem _ _ hx) hy
  have hcard_m1 : Fintype.card (Fin (m + 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp [finrank_euclideanSpace_fin, hm_add]
  let b_aug : Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfTopLeSpanOfCardEqFinrank v_aug hv_aug_top hcard_m1
  have hb_aug_apply : ∀ i : Fin (m + 1), b_aug i = v_aug i := fun i =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank v_aug hv_aug_top hcard_m1) i
  have hb_aug_zspan : Submodule.span ℤ (Set.range b_aug) = Λ₀ := by
    have hr : Set.range b_aug = Set.range v_aug := by ext y; simp [hb_aug_apply]
    rw [hr, hv_aug_zspan]
  -- Orthonormal basis `e_new` of `ℝ^n` with `e_new 0 = ‖v_φ‖⁻¹ • v_φ` and `e_new j.succ = ob j`.
  let u_hat : EuclideanSpace ℝ (Fin n) := ‖v_φ‖⁻¹ • v_φ
  have hu_hat_norm : ‖u_hat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos),
      inv_mul_cancel₀ (ne_of_gt hv_norm_pos)]
  let f_on : Fin (m + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.cons u_hat (fun j : Fin m => (ob j : EuclideanSpace ℝ (Fin n)))
  have hf_on : Orthonormal ℝ f_on := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [f_on, real_inner_self_eq_norm_sq, hu_hat_norm]
      · simp only [f_on, Fin.cons_zero, Fin.cons_succ]
        rw [if_neg (Fin.succ_ne_zero j').symm, inner_smul_left, (hmemW _).mp (ob j').2, mul_zero]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [f_on, Fin.cons_zero, Fin.cons_succ]
        rw [if_neg (Fin.succ_ne_zero i'), real_inner_comm, inner_smul_left,
          (hmemW _).mp (ob i').2, mul_zero]
      · simp only [f_on, Fin.cons_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp ob.orthonormal i' j'
  have hf_on_top : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤
      Submodule.span ℝ (Set.range f_on) := by
    let b_tmp := basisOfLinearIndependentOfCardEqFinrank hf_on.linearIndependent hcard_m1
    have hsp := b_tmp.span_eq
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp
    exact hsp.ge
  let e_new : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hf_on hf_on_top
  have he_new_apply : ∀ i : Fin (m + 1), e_new i = f_on i := fun i =>
    congrFun (OrthonormalBasis.coe_mk hf_on hf_on_top) i
  -- Compare covolumes via Laplace expansion along row 0.
  have hcov₀ := covolume_eq_abs_det_orthonormal e_new Λ₀ b_aug hb_aug_zspan
  have hcov₁ := covolume_eq_abs_det_orthonormal e_m Λ₁ b₁ hb₁_zspan
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j => @inner ℝ _ _ (e_new i) (b_aug j)
  let M₁ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => @inner ℝ _ _ (e_m i) (b₁ j)
  have hM00 : M 0 0 = (g : ℝ) / ‖v_φ‖ := by
    simp only [M, Matrix.of_apply, he_new_apply, hb_aug_apply, f_on, v_aug, Fin.cons_zero]
    rw [inner_smul_left, conj_trivial, hv_φ u₀, hu₀, Int.cast_natCast, div_eq_inv_mul]
  have hM0succ : ∀ j : Fin m, M 0 j.succ = 0 := by
    intro j
    simp only [M, Matrix.of_apply, he_new_apply, hb_aug_apply, f_on, v_aug, Fin.cons_zero,
      Fin.cons_succ]
    rw [inner_smul_left, (hmemW _).mp (hι_memW (b₁ j)), mul_zero]
  have hMsub : M.submatrix Fin.succ Fin.succ = M₁ := by
    ext i j
    simp only [Matrix.submatrix_apply, M, M₁, Matrix.of_apply, he_new_apply, hb_aug_apply,
      f_on, v_aug, Fin.cons_succ]
    rw [← hι_basis i, ι.inner_map_map]
  have hdet : M.det = ((g : ℝ) / ‖v_φ‖) * M₁.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (fun j _ => by simp [hM0succ j]), add_zero, Fin.val_zero, pow_zero,
      one_mul, hM00]
    congr 1
    rw [← hMsub]
    congr 1
  have hcov_eq : ZLattice.covolume Λ₀ volume = ((g : ℝ) / ‖v_φ‖) * ZLattice.covolume Λ₁ volume := by
    rw [hcov₀, hcov₁]
    change |M.det| = ((g : ℝ) / ‖v_φ‖) * |M₁.det|
    rw [hdet, abs_mul, abs_of_pos (div_pos (by exact_mod_cast hg_pos) hv_norm_pos)]
  have hcov_le : ZLattice.covolume Λ₁ volume ≤ ‖v_φ‖ * ZLattice.covolume Λ₀ volume := by
    have hmul : ‖v_φ‖ * ZLattice.covolume Λ₀ volume = (g : ℝ) * ZLattice.covolume Λ₁ volume := by
      rw [hcov_eq]
      field_simp [ne_of_gt hv_norm_pos]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hV1_nonneg : 0 ≤ ZLattice.covolume Λ₁ volume := by
      rw [hcov₁]; exact abs_nonneg _
    nlinarith
  exact ⟨ι, Λ₁, hdisc₁, hlat₁, b₁, hb₁_zspan, hΛ₁_iff, hker_surj, hcov_le⟩

/-- Finite-index kernel sublattice of a rank-`r` lattice under a homomorphism to a finite group. -/
private lemma finite_index_sublattice {r : ℕ}
    (Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (b₁ : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)))
    (hb₁ : Submodule.span ℤ (Set.range b₁) = Λ₁)
    {G : Type*} [Group G] [Fintype G]
    (ψ : Multiplicative Λ₁ →* G) :
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
      (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
      (∀ x, x ∈ Λ ↔ ∃ h : x ∈ Λ₁, ψ (Multiplicative.ofAdd ⟨x, h⟩) = 1) ∧
      ZLattice.covolume Λ volume ≤ (Fintype.card G : ℝ) * ZLattice.covolume Λ₁ volume := by
  classical
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin r)) :=
    { carrier := {x | ∃ h : x ∈ Λ₁, ψ (Multiplicative.ofAdd ⟨x, h⟩) = 1}
      zero_mem' := ⟨Λ₁.zero_mem, by
        change ψ (Multiplicative.ofAdd (0 : Λ₁)) = 1
        rw [ofAdd_zero, map_one]⟩
      add_mem' := fun {x y} ⟨hx, hψx⟩ ⟨hy, hψy⟩ =>
        ⟨Λ₁.add_mem hx hy, by
          change ψ (Multiplicative.ofAdd (⟨x, hx⟩ + ⟨y, hy⟩ : Λ₁)) = 1
          rw [ofAdd_add, map_mul, hψx, hψy, mul_one]⟩
      smul_mem' := fun k {x} ⟨hx, hψx⟩ =>
        ⟨Λ₁.smul_mem k hx, by
          change ψ (Multiplicative.ofAdd (k • (⟨x, hx⟩ : Λ₁))) = 1
          rw [ofAdd_zsmul, map_zpow, hψx, one_zpow]⟩ }
  have hle : Λ ≤ Λ₁ := fun _ hx => hx.1
  haveI hdisc : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    let inc : Λ → Λ₁ := fun y => ⟨y.1, hle y.2⟩
    have hcont : Continuous inc := continuous_subtype_val.subtype_mk _
    have hopen : IsOpen ({inc x} : Set Λ₁) := isOpen_discrete _
    have hpre : inc ⁻¹' {inc x} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, inc, Subtype.ext_iff]
    rw [← hpre]
    exact hopen.preimage hcont
  haveI hlat : IsZLattice ℝ Λ := by
    refine ⟨eq_top_iff.mpr ?_⟩
    rw [← IsZLattice.span_top (K := ℝ) (L := Λ₁)]
    refine Submodule.span_le.mpr fun x hx => ?_
    let m : ℕ := Fintype.card G
    have hm_pos : 0 < m := Fintype.card_pos
    have hm_mem : (m : ℤ) • x ∈ Λ := by
      refine ⟨Λ₁.smul_mem (m : ℤ) hx, ?_⟩
      change ψ (Multiplicative.ofAdd ((m : ℤ) • (⟨x, hx⟩ : Λ₁))) = 1
      rw [ofAdd_zsmul, map_zpow, zpow_natCast]
      exact pow_card_eq_one
    have hx_eq : x = ((m : ℝ)⁻¹) • ((m : ℤ) • x) := by
      rw [int_smul_eq_real_smul, Int.cast_natCast, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast Nat.pos_iff_ne_zero.mp hm_pos), one_smul]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hm_mem)
  -- Construct a fundamental domain `F'` for `Λ` as a union of translates of `ZSpan.fundamentalDomain b₁`.
  let F : Set (EuclideanSpace ℝ (Fin r)) := ZSpan.fundamentalDomain b₁
  have hF : IsAddFundamentalDomain Λ₁ F volume := by
    rw [← hb₁]
    exact ZSpan.isAddFundamentalDomain b₁ volume
  let H : Subgroup G := ψ.range
  have hH_card : Fintype.card H ≤ Fintype.card G :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  let rep : H → Λ₁ := fun h => Multiplicative.toAdd (Classical.choose h.2)
  have hrep : ∀ h : H, ψ (Multiplicative.ofAdd (rep h)) = h.1 := fun h => by
    simpa [rep] using Classical.choose_spec h.2
  let F' : Set (EuclideanSpace ℝ (Fin r)) :=
    ⋃ h : H, (fun y : EuclideanSpace ℝ (Fin r) => (rep h : EuclideanSpace ℝ (Fin r)) + y) ⁻¹' F
  have hF' : IsAddFundamentalDomain Λ F' volume := by
    refine
      { nullMeasurableSet := NullMeasurableSet.iUnion fun h =>
          hF.nullMeasurableSet.preimage
            (measurePreserving_add_left volume (rep h : EuclideanSpace ℝ (Fin r))).quasiMeasurePreserving
        ae_covers := ?_
        aedisjoint := ?_ }
    · filter_upwards [hF.ae_covers] with x ⟨g₁, hg₁⟩
      let h : H := ⟨ψ (Multiplicative.ofAdd g₁), ⟨Multiplicative.ofAdd g₁, rfl⟩⟩
      let g_sub : Λ₁ := g₁ - rep h
      have hg_mem : (g_sub : EuclideanSpace ℝ (Fin r)) ∈ Λ := by
        refine ⟨g_sub.2, ?_⟩
        change ψ (Multiplicative.ofAdd (g₁ - rep h)) = 1
        rw [ofAdd_sub, map_div, hrep h]
        exact div_self' _
      refine ⟨⟨(g_sub : EuclideanSpace ℝ (Fin r)), hg_mem⟩, Set.mem_iUnion.mpr ⟨h, ?_⟩⟩
      change (rep h : EuclideanSpace ℝ (Fin r)) +
          ((g₁ : EuclideanSpace ℝ (Fin r)) - (rep h : EuclideanSpace ℝ (Fin r)) + x) ∈ F
      have heq : (rep h : EuclideanSpace ℝ (Fin r)) +
          ((g₁ : EuclideanSpace ℝ (Fin r)) - (rep h : EuclideanSpace ℝ (Fin r)) + x) =
          (g₁ : EuclideanSpace ℝ (Fin r)) + x := by abel
      rw [heq]
      exact hg₁
    · intro g₁ g₂ hne
      change volume (((g₁ : EuclideanSpace ℝ (Fin r)) +ᵥ F') ∩
        ((g₂ : EuclideanSpace ℝ (Fin r)) +ᵥ F')) = 0
      have hsub : ((g₁ : EuclideanSpace ℝ (Fin r)) +ᵥ F') ∩
          ((g₂ : EuclideanSpace ℝ (Fin r)) +ᵥ F') ⊆
          ⋃ h₁ : H, ⋃ h₂ : H,
            (((⟨g₁.1, hle g₁.2⟩ - rep h₁ : Λ₁) : EuclideanSpace ℝ (Fin r)) +ᵥ F) ∩
            (((⟨g₂.1, hle g₂.2⟩ - rep h₂ : Λ₁) : EuclideanSpace ℝ (Fin r)) +ᵥ F) := by
        rintro y ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hz₂_eq⟩⟩
        rw [Set.mem_iUnion] at hz₁ hz₂
        obtain ⟨h₁, hh₁⟩ := hz₁
        obtain ⟨h₂, hh₂⟩ := hz₂
        refine Set.mem_iUnion.mpr ⟨h₁, Set.mem_iUnion.mpr ⟨h₂, ?_, ?_⟩⟩
        · refine ⟨(rep h₁ : EuclideanSpace ℝ (Fin r)) + z₁, hh₁, ?_⟩
          change ((g₁ : EuclideanSpace ℝ (Fin r)) - (rep h₁ : EuclideanSpace ℝ (Fin r))) +
              ((rep h₁ : EuclideanSpace ℝ (Fin r)) + z₁) =
              (g₁ : EuclideanSpace ℝ (Fin r)) + z₁
          abel
        · refine ⟨(rep h₂ : EuclideanSpace ℝ (Fin r)) + z₂, hh₂, ?_⟩
          change ((g₂ : EuclideanSpace ℝ (Fin r)) - (rep h₂ : EuclideanSpace ℝ (Fin r))) +
              ((rep h₂ : EuclideanSpace ℝ (Fin r)) + z₂) =
              (g₁ : EuclideanSpace ℝ (Fin r)) + z₁
          have hz₂_eq' : (g₂ : EuclideanSpace ℝ (Fin r)) + z₂ =
              (g₁ : EuclideanSpace ℝ (Fin r)) + z₁ := hz₂_eq
          rw [← hz₂_eq']
          abel
      refine measure_mono_null hsub (measure_iUnion_null fun h₁ => measure_iUnion_null fun h₂ => ?_)
      have hne' : (⟨g₁.1, hle g₁.2⟩ : Λ₁) - rep h₁ ≠ (⟨g₂.1, hle g₂.2⟩ : Λ₁) - rep h₂ := by
        intro heq
        have hψ_eq := congrArg (fun t : Λ₁ => ψ (Multiplicative.ofAdd t)) heq
        simp only [ofAdd_sub, map_div, g₁.2.2, g₂.2.2, hrep] at hψ_eq
        have hh_eq : h₁ = h₂ := Subtype.ext (inv_injective (by simpa using hψ_eq))
        rw [hh_eq] at heq
        have hval_eq : (⟨g₁.1, hle g₁.2⟩ : Λ₁) = ⟨g₂.1, hle g₂.2⟩ := by
          have hadd := congrArg (· + rep h₂) heq
          simpa [sub_add_cancel] using hadd
        have hcoe : g₁.1 = g₂.1 := congrArg (fun t : Λ₁ => t.1) hval_eq
        exact hne (Subtype.ext hcoe)
      exact hF.aedisjoint hne'
  have hF_lt_top : volume F < ⊤ := by
    have hF_ball : F ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) (∑ i : Fin r, ‖b₁ i‖) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [ZSpan.mem_fundamentalDomain] at hx
      rw [← b₁.sum_repr x]
      calc ‖∑ i : Fin r, b₁.repr x i • b₁ i‖
          ≤ ∑ i : Fin r, ‖b₁.repr x i • b₁ i‖ := norm_sum_le _ _
        _ = ∑ i : Fin r, |b₁.repr x i| * ‖b₁ i‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin r, 1 * ‖b₁ i‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [abs_of_nonneg (hx i).1]
            exact le_of_lt (hx i).2
        _ = ∑ i : Fin r, ‖b₁ i‖ := by simp
    exact lt_of_le_of_lt (measure_mono hF_ball) measure_closedBall_lt_top
  have hvol_le : volume F' ≤ (Fintype.card H : ENNReal) * volume F := by
    calc volume F'
        ≤ ∑' h : H, volume ((fun y : EuclideanSpace ℝ (Fin r) =>
            (rep h : EuclideanSpace ℝ (Fin r)) + y) ⁻¹' F) := measure_iUnion_le _
      _ = ∑ h : H, volume ((fun y : EuclideanSpace ℝ (Fin r) =>
            (rep h : EuclideanSpace ℝ (Fin r)) + y) ⁻¹' F) := tsum_fintype _
      _ = ∑ _ : H, volume F := Finset.sum_congr rfl fun h _ => measure_preimage_add volume _ F
      _ = (Fintype.card H : ENNReal) * volume F := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcov_le : ZLattice.covolume Λ volume ≤
      (Fintype.card G : ℝ) * ZLattice.covolume Λ₁ volume := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hF',
      ZLattice.covolume_eq_measure_fundamentalDomain Λ₁ volume hF]
    simp only [measureReal_def]
    have hmul_ne_top : (Fintype.card H : ENNReal) * volume F ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_of_lt hF_lt_top)
    calc (volume F').toReal
        ≤ ((Fintype.card H : ENNReal) * volume F).toReal :=
          ENNReal.toReal_mono hmul_ne_top hvol_le
      _ = (Fintype.card H : ℝ) * (volume F).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      _ ≤ (Fintype.card G : ℝ) * (volume F).toReal :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hH_card) ENNReal.toReal_nonneg
  exact ⟨Λ, hdisc, hlat, fun _ => Iff.rfl, hcov_le⟩

/-- Subgroup of `Eˣ` consisting of `v`-adic units (`v.valuation E u = 1`). -/
private def unitValSubgroup {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) : Subgroup Eˣ where
  carrier := {u : Eˣ | v.valuation E (u : E) = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change v.valuation E ((a : E) * (b : E)) = 1
    rw [map_mul, ha, hb, mul_one]
  inv_mem' := fun {a} ha => by
    have ha_inv : ((a⁻¹ : Eˣ) : E) = (a : E)⁻¹ :=
      mul_left_cancel₀ a.ne_zero (by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_inv_cancel₀ a.ne_zero])
    change v.valuation E ((a⁻¹ : Eˣ) : E) = 1
    rw [ha_inv, map_inv₀, ha, inv_one]

/-- Every element `x ∈ E` with `v.valuation E x ≤ 1` admits a representation `b * x = a` with
`a, b ∈ 𝓞 E` and `b ∉ v.asIdeal`. -/
private lemma exists_coprime_rep_of_valuation_le_one {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) {x : E}
    (hx : v.valuation E x ≤ 1) :
    ∃ a b : 𝓞 E, b ∉ v.asIdeal ∧ algebraMap (𝓞 E) E b * x = algebraMap (𝓞 E) E a := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) x
  have hab' : algebraMap (𝓞 E) E b * x = algebraMap (𝓞 E) E a := by
    rw [mul_comm]; exact hab
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbi : algebraMap (𝓞 E) E b ≠ 0 :=
    fun h => hb0 (IsFractionRing.injective (𝓞 E) E (by simpa using h))
  by_cases ha0 : a = 0
  · subst ha0
    rw [map_zero] at hab'
    have hx0 : x = 0 := (mul_eq_zero.mp hab').resolve_left hbi
    refine ⟨0, 1, ?_, by simp [hx0]⟩
    intro h1
    exact v.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  · let G : Ideal (𝓞 E) := Ideal.span {a} ⊔ Ideal.span {b}
    have hG_ne : G ≠ ⊥ := by
      intro hbot
      have hbm : b ∈ (⊥ : Ideal (𝓞 E)) := by
        rw [← hbot]
        exact (le_sup_right : Ideal.span {b} ≤ G) (Ideal.subset_span (Set.mem_singleton b))
      exact hb0 (Ideal.mem_bot.mp hbm)
    obtain ⟨A, hA⟩ : G ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr le_sup_left
    obtain ⟨B, hB⟩ : G ∣ Ideal.span {b} := Ideal.dvd_iff_le.mpr le_sup_right
    have hAB : A ⊔ B = ⊤ := by
      have hGmul : G * (A ⊔ B) = G * ⊤ := by
        rw [Submodule.mul_sup, ← hA, ← hB, ← Ideal.one_eq_top, mul_one]
      exact mul_left_cancel₀ hG_ne hGmul
    have hB_not_le : ¬ (B ≤ v.asIdeal) := by
      intro hBv
      have hA_not_le : ¬ (A ≤ v.asIdeal) := by
        intro hAv
        have htop : (⊤ : Ideal (𝓞 E)) ≤ v.asIdeal := by
          rw [← hAB]; exact sup_le hAv hBv
        exact v.isMaximal.ne_top (top_le_iff.mp htop)
      obtain ⟨r, hrA, hrv⟩ := SetLike.not_le_iff_exists.mp hA_not_le
      have hrc : ∃ c ∈ v.asIdeal, r * b = a * c := by
        have h1 : r * b ∈ Ideal.span {a} * B := by
          have h1' : r * b ∈ A * Ideal.span {b} :=
            Ideal.mul_mem_mul hrA (Ideal.subset_span (Set.mem_singleton b))
          rwa [hB, ← mul_assoc, mul_comm A G, ← hA] at h1'
        refine Submodule.mul_induction_on h1 ?_ ?_
        · intro s hs y hy
          rw [Ideal.mem_span_singleton] at hs
          obtain ⟨t, rfl⟩ := hs
          exact ⟨t * y, v.asIdeal.mul_mem_left t (hBv hy), by ring⟩
        · rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
          exact ⟨c₁ + c₂, v.asIdeal.add_mem hc₁ hc₂, by ring⟩
      obtain ⟨c, hcv, hrc_eq⟩ := hrc
      have hval_le : v.intValuation a ≤ v.intValuation b := by
        have h := congrArg (v.valuation E) hab'
        rw [map_mul, v.valuation_of_algebraMap, v.valuation_of_algebraMap] at h
        calc v.intValuation a = v.intValuation b * v.valuation E x := h.symm
          _ ≤ v.intValuation b * 1 := by gcongr
          _ = v.intValuation b := mul_one _
      have hr_val : v.intValuation r = 1 := by
        refine le_antisymm (v.intValuation_le_one r) (not_lt.mp ?_)
        rw [v.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact hrv
      have hc_val : v.intValuation c < 1 := by
        rw [v.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact hcv
      have ha_val_ne : v.intValuation a ≠ 0 := by
        intro h0
        have h0' : v.valuation E (algebraMap (𝓞 E) E a) = 0 := by
          rw [v.valuation_of_algebraMap, h0]
        exact ha0 (IsFractionRing.injective (𝓞 E) E (by simpa using (Valuation.zero_iff _).mp h0'))
      have heq : v.intValuation b = v.intValuation a * v.intValuation c := by
        calc v.intValuation b = 1 * v.intValuation b := (one_mul _).symm
          _ = v.intValuation r * v.intValuation b := by rw [hr_val]
          _ = v.intValuation (r * b) := (map_mul _ r b).symm
          _ = v.intValuation (a * c) := by rw [hrc_eq]
          _ = v.intValuation a * v.intValuation c := map_mul _ a c
      have h1_le : (1 : WithZero (Multiplicative ℤ)) ≤ v.intValuation c := by
        have hle : v.intValuation a ≤ v.intValuation a * v.intValuation c := by
          rw [← heq]; exact hval_le
        have hmul : (v.intValuation a)⁻¹ * v.intValuation a ≤
            (v.intValuation a)⁻¹ * (v.intValuation a * v.intValuation c) := by gcongr
        rwa [inv_mul_cancel₀ ha_val_ne, ← mul_assoc, inv_mul_cancel₀ ha_val_ne, one_mul] at hmul
      exact not_lt_of_ge h1_le hc_val
    obtain ⟨b', hb'B, hb'v⟩ := SetLike.not_le_iff_exists.mp hB_not_le
    have hb'a : b' * a ∈ Ideal.span {b} := by
      have h1 : b' * a ∈ B * Ideal.span {a} :=
        Ideal.mul_mem_mul hb'B (Ideal.subset_span (Set.mem_singleton a))
      rw [hA, ← mul_assoc, mul_comm B G, ← hB] at h1
      exact Submodule.mul_induction_on h1
        (fun s hs y _ => Ideal.mul_mem_right y _ hs)
        (fun _ _ hx hy => Ideal.add_mem _ hx hy)
    rw [Ideal.mem_span_singleton] at hb'a
    obtain ⟨a', ha'⟩ := hb'a
    refine ⟨a', b', hb'v, ?_⟩
    apply mul_left_cancel₀ hbi
    calc algebraMap (𝓞 E) E b * (algebraMap (𝓞 E) E b' * x)
        = algebraMap (𝓞 E) E b' * (algebraMap (𝓞 E) E b * x) := by ring
      _ = algebraMap (𝓞 E) E b' * algebraMap (𝓞 E) E a := by rw [hab']
      _ = algebraMap (𝓞 E) E (b' * a) := (map_mul _ _ _).symm
      _ = algebraMap (𝓞 E) E (b * a') := by rw [ha']
      _ = algebraMap (𝓞 E) E b * algebraMap (𝓞 E) E a' := map_mul _ _ _

/-- Residue-field reduction homomorphism on `v`-adic units with target of cardinality
`≤ Ideal.absNorm v.asIdeal` and kernel characterizing `IsLocalCongOne v 1`. -/
private lemma exists_residue_hom {E : Type} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ψ : unitValSubgroup v →* G),
      Fintype.card G ≤ Ideal.absNorm v.asIdeal ∧
      ∀ u : unitValSubgroup v, ψ u = 1 ↔ IsLocalCongOne v 1 ((u : Eˣ) : E) := by
  classical
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 E ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let π : 𝓞 E →+* 𝓞 E ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal
  have hcard_eq : Nat.card (𝓞 E ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI hfin : Finite (𝓞 E ⧸ v.asIdeal) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have h0 : Nat.card (𝓞 E ⧸ v.asIdeal) = 0 := Nat.card_eq_zero_of_infinite
    have hpos := absNorm_pos v
    omega
  letI : Fintype (𝓞 E ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 E ⧸ v.asIdeal)
  letI : Fintype (𝓞 E ⧸ v.asIdeal)ˣ := Fintype.ofFinite (𝓞 E ⧸ v.asIdeal)ˣ
  have hval_not_mem : ∀ c : 𝓞 E, c ∉ v.asIdeal → v.valuation E (algebraMap (𝓞 E) E c) = 1 := by
    intro c hc
    rw [v.valuation_of_algebraMap]
    refine le_antisymm (v.intValuation_le_one c) (not_lt.mp ?_)
    rw [v.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hc
  have hval_mem : ∀ c : 𝓞 E, c ∈ v.asIdeal →
      v.valuation E (algebraMap (𝓞 E) E c) ≤ WithZero.exp (-(1 : ℤ)) := by
    intro c hc
    rw [v.valuation_of_algebraMap]
    have hlt : v.intValuation c < 1 := by
      rw [v.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hc
    by_cases h0 : v.intValuation c = 0
    · rw [h0]; exact zero_le
    · rw [← WithZero.exp_log h0] at hlt ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      exact WithZero.exp_le_exp.mpr (by omega)
  have hπ_ne_zero : ∀ c : 𝓞 E, c ∉ v.asIdeal → π c ≠ 0 := by
    intro c hc h0
    exact hc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hrep_exists : ∀ u : unitValSubgroup v,
      ∃ a b : 𝓞 E, a ∉ v.asIdeal ∧ b ∉ v.asIdeal ∧
        algebraMap (𝓞 E) E b * ((u : Eˣ) : E) = algebraMap (𝓞 E) E a := by
    intro u
    obtain ⟨a, b, hbv, hab⟩ := exists_coprime_rep_of_valuation_le_one v (le_of_eq u.2)
    have hav : a ∉ v.asIdeal := by
      intro ha
      have h1 := congrArg (v.valuation E) hab
      rw [map_mul, hval_not_mem b hbv, u.2, mul_one] at h1
      have hle := hval_mem a ha
      rw [← h1] at hle
      have hlt : WithZero.exp (-(1 : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        norm_num
      exact not_lt_of_ge hle hlt
    exact ⟨a, b, hav, hbv, hab⟩
  have hwelldef : ∀ (u : unitValSubgroup v) (a₁ b₁ a₂ b₂ : 𝓞 E),
      b₁ ∉ v.asIdeal → b₂ ∉ v.asIdeal →
      algebraMap (𝓞 E) E b₁ * ((u : Eˣ) : E) = algebraMap (𝓞 E) E a₁ →
      algebraMap (𝓞 E) E b₂ * ((u : Eˣ) : E) = algebraMap (𝓞 E) E a₂ →
      π a₁ / π b₁ = π a₂ / π b₂ := by
    intro u a₁ b₁ a₂ b₂ hb₁ hb₂ h₁ h₂
    have heqE : algebraMap (𝓞 E) E (a₁ * b₂) = algebraMap (𝓞 E) E (a₂ * b₁) := by
      rw [map_mul, map_mul, ← h₁, ← h₂]
      ring
    have heqO : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective (𝓞 E) E heqE
    have hπeq : π a₁ * π b₂ = π a₂ * π b₁ := by
      rw [← map_mul, ← map_mul, heqO]
    exact (div_eq_div_iff (hπ_ne_zero b₁ hb₁) (hπ_ne_zero b₂ hb₂)).mpr hπeq
  let resFun : unitValSubgroup v → (𝓞 E ⧸ v.asIdeal)ˣ := fun u =>
    let a := Classical.choose (hrep_exists u)
    let b := Classical.choose (Classical.choose_spec (hrep_exists u))
    have hspec := Classical.choose_spec (Classical.choose_spec (hrep_exists u))
    Units.mk0 (π a / π b) (div_ne_zero (hπ_ne_zero a hspec.1) (hπ_ne_zero b hspec.2.1))
  have hresFun_eq : ∀ (u : unitValSubgroup v) (a b : 𝓞 E),
      b ∉ v.asIdeal →
      algebraMap (𝓞 E) E b * ((u : Eˣ) : E) = algebraMap (𝓞 E) E a →
      (resFun u : 𝓞 E ⧸ v.asIdeal) = π a / π b := by
    intro u a b hbv hab
    dsimp only [resFun]
    rw [Units.val_mk0]
    have hspec := Classical.choose_spec (Classical.choose_spec (hrep_exists u))
    exact hwelldef u _ _ a b hspec.2.1 hbv hspec.2.2 hab
  let ψ : unitValSubgroup v →* (𝓞 E ⧸ v.asIdeal)ˣ :=
    { toFun := resFun
      map_one' := by
        apply Units.ext
        have h1 : (1 : 𝓞 E) ∉ v.asIdeal := fun h =>
          v.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
        rw [hresFun_eq 1 1 1 h1 (by simp), map_one, div_one, Units.val_one]
      map_mul' := fun u₁ u₂ => by
        apply Units.ext
        obtain ⟨a₁, b₁, _, hb₁, h₁⟩ := hrep_exists u₁
        obtain ⟨a₂, b₂, _, hb₂, h₂⟩ := hrep_exists u₂
        have hb₁₂ : b₁ * b₂ ∉ v.asIdeal := fun h =>
          (v.isPrime.mem_or_mem h).elim hb₁ hb₂
        have h₁₂ : algebraMap (𝓞 E) E (b₁ * b₂) * (((u₁ * u₂ : unitValSubgroup v) : Eˣ) : E) =
            algebraMap (𝓞 E) E (a₁ * a₂) := by
          change algebraMap (𝓞 E) E (b₁ * b₂) * (((u₁ : Eˣ) : E) * ((u₂ : Eˣ) : E)) =
            algebraMap (𝓞 E) E (a₁ * a₂)
          rw [map_mul, map_mul, ← h₁, ← h₂]
          ring
        rw [Units.val_mul, hresFun_eq (u₁ * u₂) (a₁ * a₂) (b₁ * b₂) hb₁₂ h₁₂,
          hresFun_eq u₁ a₁ b₁ hb₁ h₁, hresFun_eq u₂ a₂ b₂ hb₂ h₂, map_mul, map_mul,
          mul_div_mul_comm] }
  refine ⟨(𝓞 E ⧸ v.asIdeal)ˣ, inferInstance, inferInstance, ψ, ?_, ?_⟩
  · calc Fintype.card (𝓞 E ⧸ v.asIdeal)ˣ
        ≤ Fintype.card (𝓞 E ⧸ v.asIdeal) :=
          Fintype.card_le_of_injective Units.val Units.val_injective
      _ = Nat.card (𝓞 E ⧸ v.asIdeal) := (Nat.card_eq_fintype_card).symm
      _ = Ideal.absNorm v.asIdeal := hcard_eq
  · intro u
    obtain ⟨a, b, _, hbv, hab⟩ := hrep_exists u
    have hsub : algebraMap (𝓞 E) E b * (((u : Eˣ) : E) - 1) = algebraMap (𝓞 E) E (a - b) := by
      rw [mul_sub, mul_one, hab, map_sub]
    have hval_sub : v.valuation E (((u : Eˣ) : E) - 1) = v.valuation E (algebraMap (𝓞 E) E (a - b)) := by
      have h := congrArg (v.valuation E) hsub
      rw [map_mul, hval_not_mem b hbv, one_mul] at h
      exact h
    constructor
    · intro hψ1
      have hdiv1 : π a / π b = 1 := by
        have h := congrArg Units.val hψ1
        rw [Units.val_one] at h
        simpa [ψ, hresFun_eq u a b hbv hab] using h
      have hπeq : π a = π b := (div_eq_one_iff_eq (hπ_ne_zero b hbv)).mp hdiv1
      have hmem : a - b ∈ v.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hπeq, sub_self]
      change v.valuation E (((u : Eˣ) : E) - 1) ≤ WithZero.exp (-(1 : ℤ))
      rw [hval_sub]
      exact hval_mem (a - b) hmem
    · intro hcong
      change v.valuation E (((u : Eˣ) : E) - 1) ≤ WithZero.exp (-(1 : ℤ)) at hcong
      rw [hval_sub, v.valuation_of_algebraMap] at hcong
      have hlt : v.intValuation (a - b) < 1 := by
        refine lt_of_le_of_lt hcong ?_
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        norm_num
      have hmem : a - b ∈ v.asIdeal := by
        rwa [v.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem] at hlt
      have hπeq : π a = π b := by
        have h0 : π (a - b) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      apply Units.ext
      change (resFun u : 𝓞 E ⧸ v.asIdeal) = 1
      rw [hresFun_eq u a b hbv hab, hπeq, div_self (hπ_ne_zero b hbv)]

/-- Pure real-analytic deduction of bounds (1.4) and (1.5) from Theorem 1.1's output. -/
private lemma bugeaud_final_bounds
    {n r d₀ : ℕ} (hn : 2 ≤ n) (hr_ge : 1 ≤ r) (hr_le : r ≤ n)
    {C₀ C₇ M₀ K₀ C₁ P Nnorm V B val ord p_pow B₀ : ℝ}
    {H : Fin n → ℝ} {b : Fin n → ℤ} {lastIdx : Fin n}
    (hC₀_pos : 0 < C₀)
    (hC₇_ge_one : 1 ≤ C₇)
    (hM₀_ge_one : 1 ≤ M₀) (hC₀_le_M₀ : C₀ ≤ M₀)
    (hK₀_eq : K₀ = (4 / Real.log 2) * C₇ + (d₀ : ℝ) / Real.log 2 + 2)
    (hC₁_pow_gt : K₀ * M₀ ^ n < C₁ ^ n)
    (hP_ge : Real.log 2 ≤ P)
    (hN_ge_one : 1 ≤ Nnorm) (hN_le_p : Nnorm ≤ p_pow)
    (hV_pos : 0 < V)
    (hV_le_Vmax : V ≤ C₇ * Nnorm * ((Real.sqrt (n : ℝ)) ^ n * (∏ i : Fin n, H i)))
    (hB_pos : 0 < B)
    (hB_eq : B = Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2))
    (hH_ge_one : ∀ i : Fin n, 1 ≤ H i)
    (hb_last : (b lastIdx).natAbs = 1)
    (hB₀_ge_three : 3 ≤ B₀)
    (hb_le_B₀ : ∀ i : Fin n, ((b i).natAbs : ℝ) ≤ B₀)
    (hval_le_ord : val ≤ ord)
    (hmain : ord * P ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * (P + (1 + logPlus (B / V)))) :
    val < C₁ ^ n * (n : ℝ) ^ (3 * n) * p_pow * (∏ i : Fin n, H i) *
        Real.log (max 3 (B₀ / H lastIdx)) ∧
    ord ≤ C₁ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * (∏ i : Fin n, H i) *
        (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
          ((∏ i : Fin n, H i) * Nnorm))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hP_pos : 0 < P := lt_of_lt_of_le hlog2_pos hP_ge
  have hC₇_pos : 0 < C₇ := lt_of_lt_of_le zero_lt_one hC₇_ge_one
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge_one
  have hN_pos : 0 < Nnorm := lt_of_lt_of_le zero_lt_one hN_ge_one
  have hp_pow_pos : 0 < p_pow := lt_of_lt_of_le hN_pos hN_le_p
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) hB₀_ge_three
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge_one
  have hsqrt_n_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn_ge_one
  let Hprod : ℝ := ∏ i : Fin n, H i
  have hH_pos : ∀ i : Fin n, 0 < H i := fun i => lt_of_lt_of_le zero_lt_one (hH_ge_one i)
  have hHprod_ge_one : 1 ≤ Hprod := one_le_prod_real Finset.univ H fun i _ => hH_ge_one i
  have hHprod_pos : 0 < Hprod := lt_of_lt_of_le zero_lt_one hHprod_ge_one
  let V_max : ℝ := C₇ * Nnorm * ((Real.sqrt (n : ℝ)) ^ n * Hprod)
  have hVmax_pos : 0 < V_max := lt_of_lt_of_le hV_pos hV_le_Vmax
  have hlog_max3_pos : 0 < Real.log (max 3 (B₀ / H lastIdx)) :=
    lt_of_lt_of_le hlog2_pos
      (Real.log_le_log (by norm_num) (le_trans (by norm_num : (2 : ℝ) ≤ 3) (le_max_left _ _)))
  have h2log2_nonneg : 0 ≤ 2 / Real.log 2 := div_nonneg (by norm_num) (le_of_lt hlog2_pos)
  have hord_bound : ord ≤
      (2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
        (V_max * (1 + logPlus (B / V_max))) := by
    have hdiv : ord ≤
        (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * ((P + (1 + logPlus (B / V))) / P) := by
      have h2 : (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V *
          ((P + (1 + logPlus (B / V))) / P) * P =
          (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * (P + (1 + logPlus (B / V))) := by
        rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hP_pos)]
      exact le_of_mul_le_mul_right (by rw [h2]; exact hmain) hP_pos
    have hP_factor : (P + (1 + logPlus (B / V))) / P ≤
        (2 / Real.log 2) * (1 + logPlus (B / V)) := by
      have hlp_ge1 : (1 : ℝ) ≤ 1 + logPlus (B / V) := le_add_of_nonneg_right (logPlus_nonneg (B / V))
      have hinv : (1 : ℝ) ≤ (Real.log 2)⁻¹ := (one_le_inv₀ hlog2_pos).mpr hlog2_le_one
      have h1 : (1 : ℝ) ≤ (Real.log 2)⁻¹ * (1 + logPlus (B / V)) :=
        one_le_mul_of_one_le_of_one_le hinv hlp_ge1
      have h2 : (1 + logPlus (B / V)) / P ≤ (Real.log 2)⁻¹ * (1 + logPlus (B / V)) := by
        rw [← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (le_trans zero_le_one hlp_ge1) hlog2_pos hP_ge
      rw [add_div, div_self (ne_of_gt hP_pos)]
      have heq : (2 / Real.log 2) * (1 + logPlus (B / V)) =
          (Real.log 2)⁻¹ * (1 + logPlus (B / V)) + (Real.log 2)⁻¹ * (1 + logPlus (B / V)) := by
        ring
      rw [heq]
      exact add_le_add h1 h2
    have hcoeff_nonneg : 0 ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r :=
      pow_nonneg (mul_nonneg (le_of_lt hC₀_pos) (Real.rpow_nonneg (Nat.cast_nonneg r) _)) r
    have hmono := mul_one_add_logPlus_div_mono (le_of_lt hB_pos) hV_pos hVmax_pos hV_le_Vmax
    calc ord
        ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V * ((P + (1 + logPlus (B / V))) / P) := hdiv
      _ ≤ (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * V *
            ((2 / Real.log 2) * (1 + logPlus (B / V))) :=
          mul_le_mul_of_nonneg_left hP_factor (mul_nonneg hcoeff_nonneg (le_of_lt hV_pos))
      _ = (2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
            (V * (1 + logPlus (B / V))) := by ring
      _ ≤ (2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
            (V_max * (1 + logPlus (B / V_max))) :=
          mul_le_mul_of_nonneg_left hmono (mul_nonneg h2log2_nonneg hcoeff_nonneg)
  have hpref : (2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
      (C₇ * (Real.sqrt (n : ℝ)) ^ n) ≤
      (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) := by
    have hC0_pow : C₀ ^ r ≤ M₀ ^ n :=
      calc C₀ ^ r ≤ M₀ ^ r := pow_le_pow_left₀ (le_of_lt hC₀_pos) hC₀_le_M₀ r
        _ ≤ M₀ ^ n := pow_le_pow_right₀ hM₀_ge_one hr_le
    have hrpow := rpow_five_halves_mul_sqrt_le hr_ge hr_le
    have hprod : (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (Real.sqrt (n : ℝ)) ^ n ≤
        M₀ ^ n * (n : ℝ) ^ (3 * n) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul hC0_pow hrpow
        (mul_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) _) r)
          (pow_nonneg (Real.sqrt_nonneg _) n))
        (pow_nonneg (le_of_lt hM₀_pos) n)
    calc (2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
          (C₇ * (Real.sqrt (n : ℝ)) ^ n)
        = (2 / Real.log 2) * C₇ *
            ((C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r * (Real.sqrt (n : ℝ)) ^ n) := by ring
      _ ≤ (2 / Real.log 2) * C₇ * (M₀ ^ n * (n : ℝ) ^ (3 * n)) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg h2log2_nonneg (le_of_lt hC₇_pos))
      _ = (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) := by ring
  have hord_common : ord ≤
      (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
        (1 + logPlus (B / V_max)) := by
    have h1 : (2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
        (V_max * (1 + logPlus (B / V_max))) =
        ((2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
          (C₇ * (Real.sqrt (n : ℝ)) ^ n)) *
        (Nnorm * Hprod * (1 + logPlus (B / V_max))) := by
      simp only [V_max]; ring
    rw [h1] at hord_bound
    have hnonneg : 0 ≤ Nnorm * Hprod * (1 + logPlus (B / V_max)) :=
      mul_nonneg (mul_nonneg (le_of_lt hN_pos) (le_of_lt hHprod_pos))
        (add_nonneg zero_le_one (logPlus_nonneg _))
    calc ord
        ≤ ((2 / Real.log 2) * (C₀ * (r : ℝ) ^ ((5 : ℝ) / 2)) ^ r *
            (C₇ * (Real.sqrt (n : ℝ)) ^ n)) *
          (Nnorm * Hprod * (1 + logPlus (B / V_max))) := hord_bound
      _ ≤ ((2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n)) *
          (Nnorm * Hprod * (1 + logPlus (B / V_max))) :=
          mul_le_mul_of_nonneg_right hpref hnonneg
      _ = (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
            (1 + logPlus (B / V_max)) := by ring
  have hfront_nonneg : 0 ≤ (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) :=
    mul_nonneg (mul_nonneg (mul_nonneg h2log2_nonneg (le_of_lt hC₇_pos))
      (pow_nonneg (le_of_lt hM₀_pos) n)) (pow_nonneg (le_of_lt hn_pos) (3 * n))
  constructor
  · let U : ℝ := Hprod * max 1 (B₀ / H lastIdx)
    have hU_pos : 0 < U := mul_pos hHprod_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hterm_U : ∀ i : Fin n, |(b i : ℝ)| * H i ≤ U := by
      intro i
      by_cases hi : i = lastIdx
      · rw [hi]
        have hbi : |(b lastIdx : ℝ)| = 1 := by
          rw [← natAbs_cast_eq_abs_real, hb_last]; norm_num
        rw [hbi, one_mul]
        have hHlast_le : H lastIdx ≤ Hprod := by
          simpa [Hprod] using prod_le_prod_of_subset_one_le_real
            (Finset.singleton_subset_iff.mpr (Finset.mem_univ lastIdx)) H fun j _ => hH_ge_one j
        calc H lastIdx ≤ Hprod := hHlast_le
          _ = Hprod * 1 := (mul_one Hprod).symm
          _ ≤ Hprod * max 1 (B₀ / H lastIdx) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hHprod_pos)
      · have hbi_le : |(b i : ℝ)| ≤ B₀ := by
          rw [← natAbs_cast_eq_abs_real]
          exact hb_le_B₀ i
        have hHpair : H i * H lastIdx ≤ Hprod := by
          have hprod_pair := prod_le_prod_of_subset_one_le_real
            (Finset.subset_univ ({i, lastIdx} : Finset (Fin n))) H fun j _ => hH_ge_one j
          rwa [Finset.prod_pair hi] at hprod_pair
        have hHi_le : H i ≤ Hprod / H lastIdx := (le_div_iff₀ (hH_pos lastIdx)).mpr hHpair
        calc |(b i : ℝ)| * H i
            ≤ B₀ * (Hprod / H lastIdx) :=
              mul_le_mul hbi_le hHi_le (le_of_lt (hH_pos i)) (le_of_lt hB₀_pos)
          _ = Hprod * (B₀ / H lastIdx) := by ring
          _ ≤ Hprod * max 1 (B₀ / H lastIdx) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hHprod_pos)
    have hB_le : B ≤ (n : ℝ) * U := by
      have hsum_le : ∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2 ≤ (n : ℝ) * U ^ 2 := by
        calc ∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2
            = ∑ i : Fin n, (|(b i : ℝ)| * H i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs]
          _ ≤ ∑ _ : Fin n, U ^ 2 :=
              Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (le_of_lt (hH_pos i))) (hterm_U i) 2
          _ = (n : ℝ) * U ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hB_eq]
      calc Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * U ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (Real.sqrt_nonneg _)
        _ = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * U) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hU_pos)]
        _ = (n : ℝ) * U := by
            rw [← mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hVmax_ge : (n : ℝ) * Hprod ≤ V_max := by
      have hsq_le : (n : ℝ) ≤ (Real.sqrt (n : ℝ)) ^ n := by
        calc (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
          _ ≤ (Real.sqrt (n : ℝ)) ^ n := pow_le_pow_right₀ hsqrt_n_ge_one hn
      have hCN : (1 : ℝ) ≤ C₇ * Nnorm := one_le_mul_of_one_le_of_one_le hC₇_ge_one hN_ge_one
      calc (n : ℝ) * Hprod = 1 * ((n : ℝ) * Hprod) := (one_mul _).symm
        _ ≤ (C₇ * Nnorm) * ((Real.sqrt (n : ℝ)) ^ n * Hprod) :=
            mul_le_mul hCN (mul_le_mul_of_nonneg_right hsq_le (le_of_lt hHprod_pos))
              (mul_nonneg (le_of_lt hn_pos) (le_of_lt hHprod_pos))
              (mul_nonneg (le_of_lt hC₇_pos) (le_of_lt hN_pos))
        _ = V_max := rfl
    have hratio_le : B / V_max ≤ max 1 (B₀ / H lastIdx) := by
      rw [div_le_iff₀ hVmax_pos]
      calc B ≤ (n : ℝ) * Hprod * max 1 (B₀ / H lastIdx) := by simpa [U, mul_assoc] using hB_le
        _ ≤ V_max * max 1 (B₀ / H lastIdx) :=
            mul_le_mul_of_nonneg_right hVmax_ge (le_trans zero_le_one (le_max_left _ _))
        _ = max 1 (B₀ / H lastIdx) * V_max := mul_comm _ _
    have hlog_step : 1 + logPlus (B / V_max) ≤ 2 * Real.log (max 3 (B₀ / H lastIdx)) :=
      le_trans (add_le_add (le_refl (1 : ℝ)) (logPlus_mono (div_pos hB_pos hVmax_pos) hratio_le))
        (one_add_logPlus_le_two_log_max_three (B₀ / H lastIdx) (div_pos hB₀_pos (hH_pos lastIdx)))
    have hcoeff_lt : (4 / Real.log 2) * C₇ * M₀ ^ n < C₁ ^ n := by
      have h1 : (4 / Real.log 2) * C₇ < K₀ := by
        have hd : 0 ≤ (d₀ : ℝ) / Real.log 2 := div_nonneg (Nat.cast_nonneg d₀) (le_of_lt hlog2_pos)
        rw [hK₀_eq]
        linarith only [hd]
      exact lt_trans (mul_lt_mul_of_pos_right h1 (pow_pos hM₀_pos n)) hC₁_pow_gt
    have hrest_pos : 0 < (n : ℝ) ^ (3 * n) * p_pow * Hprod *
        Real.log (max 3 (B₀ / H lastIdx)) :=
      mul_pos (mul_pos (mul_pos (pow_pos hn_pos (3 * n)) hp_pow_pos) hHprod_pos) hlog_max3_pos
    calc val
        ≤ ord := hval_le_ord
      _ ≤ (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
            (1 + logPlus (B / V_max)) := hord_common
      _ ≤ (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * p_pow * Hprod *
            (2 * Real.log (max 3 (B₀ / H lastIdx))) := by
          have h1 : Nnorm * Hprod * (1 + logPlus (B / V_max)) ≤
              p_pow * Hprod * (2 * Real.log (max 3 (B₀ / H lastIdx))) := by
            have ha : Nnorm * Hprod ≤ p_pow * Hprod :=
              mul_le_mul_of_nonneg_right hN_le_p (le_of_lt hHprod_pos)
            exact mul_le_mul ha hlog_step
              (add_nonneg zero_le_one (logPlus_nonneg (B / V_max)))
              (mul_nonneg (le_of_lt hp_pow_pos) (le_of_lt hHprod_pos))
          have heq1 : (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
              (1 + logPlus (B / V_max)) =
              ((2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n)) *
                (Nnorm * Hprod * (1 + logPlus (B / V_max))) := by ring
          have heq2 : (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * p_pow * Hprod *
              (2 * Real.log (max 3 (B₀ / H lastIdx))) =
              ((2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n)) *
                (p_pow * Hprod * (2 * Real.log (max 3 (B₀ / H lastIdx)))) := by ring
          rw [heq1, heq2]
          exact mul_le_mul_of_nonneg_left h1 hfront_nonneg
      _ = ((4 / Real.log 2) * C₇ * M₀ ^ n) *
            ((n : ℝ) ^ (3 * n) * p_pow * Hprod *
              Real.log (max 3 (B₀ / H lastIdx))) := by ring
      _ < C₁ ^ n * ((n : ℝ) ^ (3 * n) * p_pow * Hprod *
            Real.log (max 3 (B₀ / H lastIdx))) :=
          mul_lt_mul_of_pos_right hcoeff_lt hrest_pos
      _ = C₁ ^ n * (n : ℝ) ^ (3 * n) * p_pow * Hprod *
            Real.log (max 3 (B₀ / H lastIdx)) := by ring
  · have hratio_le : B / V_max ≤
        Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) / (Hprod * Nnorm) := by
      have hsqrt_le_pow : Real.sqrt (n : ℝ) ≤ (Real.sqrt (n : ℝ)) ^ n := by
        simpa using pow_le_pow_right₀ hsqrt_n_ge_one (by omega : 1 ≤ n)
      have hden_ge : Real.sqrt (n : ℝ) * (Hprod * Nnorm) ≤ V_max := by
        calc Real.sqrt (n : ℝ) * (Hprod * Nnorm)
            = 1 * Nnorm * (Real.sqrt (n : ℝ) * Hprod) := by ring
          _ ≤ C₇ * Nnorm * ((Real.sqrt (n : ℝ)) ^ n * Hprod) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC₇_ge_one (le_of_lt hN_pos))
                (mul_le_mul_of_nonneg_right hsqrt_le_pow (le_of_lt hHprod_pos))
                (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hHprod_pos))
                (mul_nonneg (le_of_lt hC₇_pos) (le_of_lt hN_pos))
          _ = V_max := rfl
      rw [div_le_div_iff₀ hVmax_pos (mul_pos hHprod_pos hN_pos), hB_eq]
      have hmul : Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2) *
            (Hprod * Nnorm) =
          Real.sqrt (∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2) *
            (Real.sqrt (n : ℝ) * (Hprod * Nnorm)) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hden_ge (Real.sqrt_nonneg _)
    have hlog_step : 1 + logPlus (B / V_max) ≤
        1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) / (Hprod * Nnorm)) :=
      add_le_add (le_refl (1 : ℝ)) (logPlus_mono (div_pos hB_pos hVmax_pos) hratio_le)
    have hcoeff_le : (2 / Real.log 2) * C₇ * M₀ ^ n ≤ C₁ ^ n := by
      have h1 : (2 / Real.log 2) * C₇ ≤ K₀ := by
        have hd : 0 ≤ (d₀ : ℝ) / Real.log 2 := div_nonneg (Nat.cast_nonneg d₀) (le_of_lt hlog2_pos)
        have hc : 0 ≤ (2 / Real.log 2) * C₇ := mul_nonneg h2log2_nonneg (le_of_lt hC₇_pos)
        have h4 : (4 / Real.log 2) * C₇ = 2 * ((2 / Real.log 2) * C₇) := by ring
        rw [hK₀_eq, h4]
        linarith only [hd, hc]
      exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hM₀_pos) n))
        (le_of_lt hC₁_pow_gt)
    have hrest_nonneg : 0 ≤ (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
        (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
          (Hprod * Nnorm))) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hn_pos) (3 * n)) (le_of_lt hN_pos))
          (le_of_lt hHprod_pos))
        (add_nonneg zero_le_one (logPlus_nonneg _))
    calc ord
        ≤ (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
            (1 + logPlus (B / V_max)) := hord_common
      _ ≤ (2 / Real.log 2) * C₇ * M₀ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
            (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
              (Hprod * Nnorm))) :=
          mul_le_mul_of_nonneg_left hlog_step
            (mul_nonneg (mul_nonneg hfront_nonneg (le_of_lt hN_pos)) (le_of_lt hHprod_pos))
      _ = ((2 / Real.log 2) * C₇ * M₀ ^ n) *
            ((n : ℝ) ^ (3 * n) * Nnorm * Hprod *
              (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
                (Hprod * Nnorm)))) := by ring
      _ ≤ C₁ ^ n * ((n : ℝ) ^ (3 * n) * Nnorm * Hprod *
            (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
              (Hprod * Nnorm)))) :=
          mul_le_mul_of_nonneg_right hcoeff_le hrest_nonneg
      _ = C₁ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
            (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
              (Hprod * Nnorm))) := by ring

/-- **Theorem 1.2 (`thm:bugeaud`):** Unconditional resolution of Bugeaud's Problem 1.5. -/
theorem thm_bugeaud_proof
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
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨C₀, hC₀_pos, hpadic⟩ :=
    thm_padic_lattice_proof d₀ hd₀ 1 (Real.log 2)⁻¹ (by norm_num) (inv_pos.mpr hlog2_pos)
  let C₇ : ℝ := max 1 ((d₀ : ℝ) / Real.log 2)
  have hC₇_ge_one : 1 ≤ C₇ := le_max_left _ _
  have hC₇_pos : 0 < C₇ := lt_of_lt_of_le zero_lt_one hC₇_ge_one
  let M₀ : ℝ := max 1 C₀
  have hM₀_ge_one : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge_one
  let K₀ : ℝ := (4 / Real.log 2) * C₇ + (d₀ : ℝ) / Real.log 2 + 2
  have hK₀_ge_two : 2 ≤ K₀ := by
    have h1 : 0 ≤ (4 / Real.log 2) * C₇ := by positivity
    have h2 : 0 ≤ (d₀ : ℝ) / Real.log 2 := by positivity
    linarith
  let C₁ : ℝ := 2 * K₀ * M₀
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, ?_⟩
  intro n hn p hp E _ _ hfinrank v hvp α b hb_last hz_ne
  dsimp only
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩
  let z : E := ∏ i : Fin n, (α i : E) ^ (b i)
  let H : Fin n → ℝ := fun i => weilHeightStar (α i : E)
  let Hprod : ℝ := ∏ i : Fin n, H i
  let B₀ : ℝ := (max 3 (Finset.univ.sup fun i : Fin n => (b i).natAbs) : ℕ)
  let P : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
  let Nnorm : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
  have hH_ge_one : ∀ i : Fin n, 1 ≤ H i := fun i => one_le_weilHeightStar (α i : E)
  have hH_pos : ∀ i : Fin n, 0 < H i := fun i => weilHeightStar_pos (α i : E)
  have hHprod_ge_one : 1 ≤ Hprod := one_le_prod_real Finset.univ H fun i _ => hH_ge_one i
  have hHprod_pos : 0 < Hprod := lt_of_lt_of_le zero_lt_one hHprod_ge_one
  have hP_ge : Real.log 2 ≤ P := log_two_le_log_absNorm v
  have hP_pos : 0 < P := lt_of_lt_of_le hlog2_pos hP_ge
  have hN_ge_two : (2 : ℝ) ≤ Nnorm := by dsimp only [Nnorm]; exact_mod_cast two_le_absNorm v
  have hN_ge_one : 1 ≤ Nnorm := by linarith
  have hN_pos : 0 < Nnorm := by linarith
  have hram_ge_one : (1 : ℝ) ≤ (ramificationIdxOver v : ℝ) := by
    exact_mod_cast ramificationIdxOver_pos v
  have hram_pos : (0 : ℝ) < (ramificationIdxOver v : ℝ) := by linarith
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_pow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (3 * n) := one_le_pow₀ hn_ge_one
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hp_pow_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ d₀ := one_le_pow₀ hp_ge_one
  have hB₀_ge_three : (3 : ℝ) ≤ B₀ := by dsimp only [B₀]; exact_mod_cast le_max_left 3 _
  have hB₀_pos : 0 < B₀ := by linarith
  have hlog_max3_ge : Real.log 2 ≤ Real.log (max 3 (B₀ / H lastIdx)) :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num : (2 : ℝ) ≤ 3) (le_max_left _ _))
  have hlog_max3_pos : 0 < Real.log (max 3 (B₀ / H lastIdx)) :=
    lt_of_lt_of_le hlog2_pos hlog_max3_ge
  have hC₁_pow_gt : K₀ * M₀ ^ n < C₁ ^ n := by
    have h2K_ge : (1 : ℝ) ≤ 2 * K₀ := by linarith only [hK₀_ge_two]
    have hpow : (2 * K₀) ^ 1 ≤ (2 * K₀) ^ n := pow_le_pow_right₀ h2K_ge (by omega)
    have hMpow_pos : 0 < M₀ ^ n := pow_pos hM₀_pos n
    calc K₀ * M₀ ^ n < (2 * K₀) * M₀ ^ n :=
          mul_lt_mul_of_pos_right (by linarith only [hK₀_ge_two]) hMpow_pos
      _ = (2 * K₀) ^ 1 * M₀ ^ n := by rw [pow_one]
      _ ≤ (2 * K₀) ^ n * M₀ ^ n := mul_le_mul_of_nonneg_right hpow (le_of_lt hMpow_pos)
      _ = C₁ ^ n := by rw [← mul_pow]
  have hC₁_pow_gt_K₀ : K₀ < C₁ ^ n := by
    have hMpow : 1 ≤ M₀ ^ n := one_le_pow₀ hM₀_ge_one
    exact lt_of_le_of_lt (le_mul_of_one_le_right (by linarith only [hK₀_ge_two]) hMpow) hC₁_pow_gt
  -- Case 1: `padicOrd v (z - 1) ≤ 0`.
  by_cases hord_pos : 0 < padicOrd v (z - 1)
  swap
  · push_neg at hord_pos
    have hord_le0 : (padicOrd v (z - 1) : ℝ) ≤ 0 := by exact_mod_cast hord_pos
    have hval_le0 : padicValNormalized v (z - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hord_le0 (le_of_lt hram_pos)
    have hrhs1_pos : 0 < C₁ ^ n * (n : ℝ) ^ (3 * n) * (p : ℝ) ^ d₀ * Hprod *
        Real.log (max 3 (B₀ / H lastIdx)) := by
      have : 0 < (p : ℝ) ^ d₀ := by positivity
      positivity
    have hrhs2_nonneg : 0 ≤ C₁ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
        (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
          (Hprod * Nnorm))) := by
      have hlp : 0 ≤ logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
          (Hprod * Nnorm)) := logPlus_nonneg _
      positivity
    exact ⟨lt_of_le_of_lt hval_le0 hrhs1_pos, le_trans hord_le0 hrhs2_nonneg⟩
  -- Case 2: `z` is a root of unity (`¬ NotRootOfUnity z`).
  by_cases hnot_rou : NotRootOfUnity z
  swap
  · unfold NotRootOfUnity at hnot_rou
    push_neg at hnot_rou
    obtain ⟨m_rou, hm_rou_pos, hz_pow⟩ := hnot_rou
    have hheight_z : weilHeight z = 0 := weilHeight_of_isRootOfUnity hm_rou_pos hz_pow
    have hliouv := padicOrd_sub_one_mul_log_le v hz_ne
    rw [hfinrank, hheight_z, zero_add] at hliouv
    have hord_nonneg : (0 : ℝ) ≤ (padicOrd v (z - 1) : ℝ) := by
      exact_mod_cast le_of_lt hord_pos
    have hord_le_d0 : (padicOrd v (z - 1) : ℝ) ≤ (d₀ : ℝ) := by
      have h1 : (padicOrd v (z - 1) : ℝ) * Real.log 2 ≤ (d₀ : ℝ) * Real.log 2 :=
        le_trans (mul_le_mul_of_nonneg_left hP_ge hord_nonneg) hliouv
      exact le_of_mul_le_mul_right h1 hlog2_pos
    have hval_le_d0 : padicValNormalized v (z - 1) ≤ (d₀ : ℝ) :=
      le_trans (div_le_self hord_nonneg hram_ge_one) hord_le_d0
    have hd0_lt_K0_log2 : (d₀ : ℝ) < K₀ * Real.log 2 := by
      have h1 : (d₀ : ℝ) / Real.log 2 < K₀ := by
        have : 0 ≤ (4 / Real.log 2) * C₇ := by positivity
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 hlog2_pos
      rwa [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h2
    constructor
    · have hprod_ge : (1 : ℝ) ≤ (n : ℝ) ^ (3 * n) * (p : ℝ) ^ d₀ * Hprod := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 * n) * (p : ℝ) ^ d₀ :=
          one_le_mul_of_one_le_of_one_le hn_pow_ge_one hp_pow_ge_one
        exact one_le_mul_of_one_le_of_one_le h1 hHprod_ge_one
      calc padicValNormalized v (z - 1)
          ≤ (d₀ : ℝ) := hval_le_d0
        _ < K₀ * Real.log 2 := hd0_lt_K0_log2
        _ < C₁ ^ n * Real.log 2 := mul_lt_mul_of_pos_right hC₁_pow_gt_K₀ hlog2_pos
        _ ≤ C₁ ^ n * Real.log (max 3 (B₀ / H lastIdx)) :=
            mul_le_mul_of_nonneg_left hlog_max3_ge (pow_nonneg (le_of_lt hC₁_pos) n)
        _ = C₁ ^ n * 1 * Real.log (max 3 (B₀ / H lastIdx)) := by ring
        _ ≤ C₁ ^ n * ((n : ℝ) ^ (3 * n) * (p : ℝ) ^ d₀ * Hprod) *
              Real.log (max 3 (B₀ / H lastIdx)) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hlog_max3_pos)
            exact mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg (le_of_lt hC₁_pos) n)
        _ = C₁ ^ n * (n : ℝ) ^ (3 * n) * (p : ℝ) ^ d₀ * Hprod *
              Real.log (max 3 (B₀ / H lastIdx)) := by ring
    · have hd0_le_K0 : (d₀ : ℝ) ≤ K₀ := by
        have h1 : (d₀ : ℝ) ≤ (d₀ : ℝ) / Real.log 2 :=
          (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right (Nat.cast_nonneg d₀) hlog2_le_one)
        have h2 : 0 ≤ (4 / Real.log 2) * C₇ := by positivity
        linarith
      have hfactor_ge : (1 : ℝ) ≤ (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
          (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
            (Hprod * Nnorm))) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 * n) * Nnorm :=
          one_le_mul_of_one_le_of_one_le hn_pow_ge_one hN_ge_one
        have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (3 * n) * Nnorm * Hprod :=
          one_le_mul_of_one_le_of_one_le h1 hHprod_ge_one
        have h3 : (1 : ℝ) ≤ 1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
            (Hprod * Nnorm)) := by linarith [logPlus_nonneg (Real.sqrt (∑ i : Fin n,
              ((b i : ℝ) ^ 2 * (H i) ^ 2)) / (Hprod * Nnorm))]
        exact one_le_mul_of_one_le_of_one_le h2 h3
      calc (padicOrd v (z - 1) : ℝ)
          ≤ (d₀ : ℝ) := hord_le_d0
        _ ≤ K₀ := hd0_le_K0
        _ ≤ C₁ ^ n := le_of_lt hC₁_pow_gt_K₀
        _ = C₁ ^ n * 1 := (mul_one _).symm
        _ ≤ C₁ ^ n * ((n : ℝ) ^ (3 * n) * Nnorm * Hprod *
              (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
                (Hprod * Nnorm)))) :=
            mul_le_mul_of_nonneg_left hfactor_ge (pow_nonneg (le_of_lt hC₁_pos) n)
        _ = C₁ ^ n * (n : ℝ) ^ (3 * n) * Nnorm * Hprod *
              (1 + logPlus (Real.sqrt (∑ i : Fin n, ((b i : ℝ) ^ 2 * (H i) ^ 2)) /
                (Hprod * Nnorm))) := by ring
  -- Main case: `0 < padicOrd v (z - 1)` and `NotRootOfUnity z`.
  have hord_ge_one : (1 : ℤ) ≤ padicOrd v (z - 1) := hord_pos
  have hz_cong : IsLocalCongOne v 1 z :=
    (isLocalCongOne_iff v 1 z).mpr (Or.inr (by exact_mod_cast hord_ge_one))
  have hz_val_eq_one : v.valuation E z = 1 := by
    have hlt1 : v.valuation E (z - 1) < 1 := by
      refine lt_of_le_of_lt hz_cong ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    have hle1 : v.valuation E z ≤ 1 := by
      have h := Valuation.map_add (v.valuation E) (z - 1) 1
      rw [sub_add_cancel, map_one] at h
      exact le_trans h (max_le (le_of_lt hlt1) le_rfl)
    have hge1 : 1 ≤ v.valuation E z := by
      by_contra hltz
      have hltz' : v.valuation E z < 1 := not_le.mp hltz
      have h := Valuation.map_add (v.valuation E) z (-(z - 1))
      have heq1 : z + -(z - 1) = 1 := by ring
      rw [heq1, map_one, Valuation.map_neg] at h
      exact not_lt_of_ge h (max_lt hltz' hlt1)
    exact le_antisymm hle1 hge1
  have hz_ord_zero : padicOrd v z = 0 := by
    simp [padicOrd, hz_val_eq_one]
  -- Step 1: Weighted lattice `Λ₀ ⊆ EuclideanSpace ℝ (Fin n)`.
  let e_n : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  let w : Fin n → ℝ := fun i => Real.sqrt (n : ℝ) * H i
  have hsqrt_n_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_ge_one
  have hw_ge_one : ∀ i : Fin n, 1 ≤ w i := fun i =>
    one_le_mul_of_one_le_of_one_le hsqrt_n_ge_one (hH_ge_one i)
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i => lt_of_lt_of_le zero_lt_one (hw_ge_one i)
  let b₀ : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    e_n.toBasis.unitsSMul (fun i => Units.mk0 (w i) (ne_of_gt (hw_pos i)))
  have hb₀_apply : ∀ i : Fin n, b₀ i = w i • e_n i := by
    intro i
    simp [b₀, Module.Basis.unitsSMul_apply, Units.smul_def, OrthonormalBasis.coe_toBasis]
  let Λ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℤ (Set.range b₀)
  haveI : DiscreteTopology Λ₀ := inferInstance
  haveI : IsZLattice ℝ Λ₀ := inferInstance
  let b₀_int : Module.Basis (Fin n) ℤ Λ₀ :=
    Module.Basis.span (b₀.linearIndependent.restrict_scalars' ℤ)
  have hb₀_int_val : ∀ i : Fin n, (b₀_int i : EuclideanSpace ℝ (Fin n)) = w i • e_n i := by
    intro i
    change (Module.Basis.span (b₀.linearIndependent.restrict_scalars' ℤ) i :
      EuclideanSpace ℝ (Fin n)) = w i • e_n i
    rw [Module.Basis.coe_span_apply, hb₀_apply]
  have hs_val_eq : ∀ s : Λ₀, (s : EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, ((b₀_int.repr s i : ℝ) * w i) • e_n i := by
    intro s
    have h := congrArg Λ₀.subtype (b₀_int.sum_repr s)
    rw [map_sum] at h
    simp only [map_zsmul, Submodule.coe_subtype, int_smul_eq_real_smul, hb₀_int_val,
      smul_smul] at h
    exact h.symm
  have hs_norm : ∀ s : Λ₀, ‖(s : EuclideanSpace ℝ (Fin n))‖ =
      Real.sqrt (∑ i : Fin n, ((b₀_int.repr s i : ℝ) * w i) ^ 2) := by
    intro s
    rw [hs_val_eq s, norm_sum_smul_orthonormalBasis]
  have hΛ₀_min : ∀ s : Λ₀, (s : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      (1 : ℝ) ≤ ‖(s : EuclideanSpace ℝ (Fin n))‖ := by
    intro s hs0
    have hex : ∃ i : Fin n, b₀_int.repr s i ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hs0
      rw [hs_val_eq s]
      simp [hall]
    obtain ⟨i, hi⟩ := hex
    have h1 : (1 : ℝ) ≤ |(b₀_int.repr s i : ℝ)| := by
      have : (1 : ℤ) ≤ |b₀_int.repr s i| := Int.one_le_abs hi
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ ((b₀_int.repr s i : ℝ) * w i) ^ 2 := by
      have hmul : (1 : ℝ) ≤ |(b₀_int.repr s i : ℝ)| * w i :=
        one_le_mul_of_one_le_of_one_le h1 (hw_ge_one i)
      have habs : ((b₀_int.repr s i : ℝ) * w i) ^ 2 = (|(b₀_int.repr s i : ℝ)| * w i) ^ 2 := by
        simp only [mul_pow, sq_abs]
      rw [habs]
      exact one_le_pow₀ hmul
    rw [hs_norm s, ← Real.sqrt_one]
    refine Real.sqrt_le_sqrt (le_trans h2 ?_)
    exact Finset.single_le_sum (f := fun j : Fin n => ((b₀_int.repr s j : ℝ) * w j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hcov_Λ₀ : ZLattice.covolume Λ₀ volume = (Real.sqrt (n : ℝ)) ^ n * Hprod := by
    rw [covolume_eq_abs_det_orthonormal e_n Λ₀ b₀ rfl]
    have hmat : (Matrix.of fun i j : Fin n => @inner ℝ _ _ (e_n i) (b₀ j)) =
        Matrix.diagonal w := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_apply, hb₀_apply, inner_smul_right,
        orthonormal_iff_ite.mp e_n.orthonormal]
      split_ifs with hij <;> simp [hij]
    rw [hmat, Matrix.det_diagonal, abs_of_pos (Finset.prod_pos fun i _ => hw_pos i)]
    dsimp only [Hprod]
    simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Character `χ₀ : Multiplicative Λ₀ →* Eˣ` and height bound.
  let χ₀ : Multiplicative Λ₀ →* Eˣ :=
    { toFun := fun s => ∏ i : Fin n, (α i) ^ (b₀_int.repr (Multiplicative.toAdd s) i)
      map_one' := by simp
      map_mul' := fun s₁ s₂ => by
        simp only [toAdd_mul, map_add, Finsupp.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hχ₀_val : ∀ s : Λ₀, (χ₀ (Multiplicative.ofAdd s) : E) =
      ∏ i : Fin n, (α i : E) ^ (b₀_int.repr s i) := by
    have hunit_inv : ∀ u : Eˣ, ((u⁻¹ : Eˣ) : E) = (u : E)⁻¹ := fun u =>
      mul_left_cancel₀ u.ne_zero (by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_inv_cancel₀ u.ne_zero])
    have hunit_pow : ∀ (u : Eˣ) (m : ℕ), ((u ^ m : Eˣ) : E) = (u : E) ^ m := fun u m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ, Units.val_mul, ih]
    have hunit_zpow : ∀ (u : Eˣ) (k : ℤ), ((u ^ k : Eˣ) : E) = (u : E) ^ k := fun u k => by
      cases k with
      | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, hunit_pow]
      | negSucc m => rw [zpow_negSucc, zpow_negSucc, hunit_inv, hunit_pow]
    intro s
    change (Units.coeHom E) (∏ i : Fin n, (α i) ^ (b₀_int.repr s i)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => hunit_zpow (α i) (b₀_int.repr s i)
  have hχ₀_height : ∀ s : Λ₀,
      weilHeight (χ₀ (Multiplicative.ofAdd s) : E) ≤ ‖(s : EuclideanSpace ℝ (Fin n))‖ := by
    intro s
    rw [hχ₀_val s]
    calc weilHeight (∏ i : Fin n, (α i : E) ^ (b₀_int.repr s i))
        ≤ ∑ i : Fin n, ((b₀_int.repr s i).natAbs : ℝ) * weilHeight (α i : E) :=
          weilHeight_prod_zpow_le _ _
      _ ≤ ∑ i : Fin n, |(b₀_int.repr s i : ℝ)| * H i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [natAbs_cast_eq_abs_real]
          exact mul_le_mul_of_nonneg_left (weilHeight_le_weilHeightStar _) (abs_nonneg _)
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (|(b₀_int.repr s i : ℝ)| * H i) ^ 2) :=
          sum_le_sqrt_card_mul_sqrt_sum_sq _
      _ = Real.sqrt (∑ i : Fin n, ((b₀_int.repr s i : ℝ) * w i) ^ 2) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg n), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
      _ = ‖(s : EuclideanSpace ℝ (Fin n))‖ := (hs_norm s).symm
  -- Target vector `b_vec ∈ Λ₀`.
  let b_vec : Λ₀ := ∑ i : Fin n, b i • b₀_int i
  have hb_vec_repr : ∀ i : Fin n, b₀_int.repr b_vec i = b i := by
    intro i
    change b₀_int.coord i (∑ j : Fin n, b j • b₀_int j) = b i
    rw [map_sum]
    simp [map_zsmul, smul_eq_mul, Module.Basis.coord_apply, b₀_int.repr_self, Finsupp.single_apply]
  have hb_vec_χ₀ : (χ₀ (Multiplicative.ofAdd b_vec) : E) = z := by
    rw [hχ₀_val b_vec]
    simp [hb_vec_repr, z]
  have hb_vec_norm : ‖(b_vec : EuclideanSpace ℝ (Fin n))‖ =
      Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2) := by
    rw [hs_norm b_vec, ← Real.sqrt_mul (Nat.cast_nonneg n), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb_vec_repr, w, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hb_vec_prim : IsPrimitiveVec Λ₀ b_vec := by
    refine ⟨?_, ?_⟩
    · intro h0
      have hrepr0 : b₀_int.repr b_vec lastIdx = 0 := by
        have hbz : b_vec = 0 := Subtype.ext h0
        simp [hbz]
      rw [hb_vec_repr lastIdx] at hrepr0
      have h0abs : (b lastIdx).natAbs = 0 := by rw [hrepr0]; rfl
      have h1abs : (b lastIdx).natAbs = 1 := hb_last
      omega
    · intro k u hku
      have hcoord := congrArg (b₀_int.coord lastIdx) hku
      rw [map_zsmul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.coord_apply,
        hb_vec_repr lastIdx] at hcoord
      have hmul_abs : k.natAbs * (b₀_int.repr u lastIdx).natAbs = 1 := by
        rw [← Int.natAbs_mul, hcoord, hb_last]
      have hk_abs : k.natAbs = 1 := by
        have hk0 : k.natAbs ≠ 0 := by intro h; rw [h, zero_mul] at hmul_abs; omega
        have hu0 : (b₀_int.repr u lastIdx).natAbs ≠ 0 := by intro h; rw [h, mul_zero] at hmul_abs; omega
        have hle : k.natAbs * 1 ≤ k.natAbs * (b₀_int.repr u lastIdx).natAbs :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_one] at hle
        omega
      have hk_cases : k = 1 ∨ k = -1 := by omega
      rcases hk_cases with rfl | rfl
      · exact isUnit_one
      · exact isUnit_one.neg
  -- Step 2: Valuation linear form `φ : Λ₀ →+ ℤ` and rank-`r` kernel lattice `Λ₁`.
  let φ : Λ₀ →+ ℤ :=
    { toFun := fun s => padicOrd v (χ₀ (Multiplicative.ofAdd s) : E)
      map_zero' := by
        change padicOrd v (χ₀ (Multiplicative.ofAdd (0 : Λ₀)) : E) = 0
        rw [ofAdd_zero, map_one, Units.val_one]
        simp [padicOrd]
      map_add' := fun s₁ s₂ => by
        change padicOrd v (χ₀ (Multiplicative.ofAdd (s₁ + s₂)) : E) = _
        rw [ofAdd_add, map_mul, Units.val_mul]
        exact padicOrd_mul v (Units.ne_zero _) (Units.ne_zero _) }
  have hφ_b : φ b_vec = 0 := by
    change padicOrd v (χ₀ (Multiplicative.ofAdd b_vec) : E) = 0
    rw [hb_vec_χ₀, hz_ord_zero]
  have hΛ₁_pkg :
      ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ n)
        (ι₁ : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin r)))
        (_ : DiscreteTopology Λ₁) (_ : IsZLattice ℝ Λ₁)
        (b₁ : Module.Basis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))),
        Submodule.span ℤ (Set.range b₁) = Λ₁ ∧
        (∀ x : EuclideanSpace ℝ (Fin r),
          x ∈ Λ₁ ↔ ∃ s : Λ₀, (s : EuclideanSpace ℝ (Fin n)) = ι₁ x ∧ φ s = 0) ∧
        (∃ b₁_vec : Λ₁, ι₁ (b₁_vec : EuclideanSpace ℝ (Fin r)) =
          (b_vec : EuclideanSpace ℝ (Fin n))) ∧
        ZLattice.covolume Λ₁ volume ≤ C₇ * ZLattice.covolume Λ₀ volume := by
    by_cases hφ0 : φ = 0
    · refine ⟨n, by omega, le_rfl, LinearIsometry.id, Λ₀, inferInstance, inferInstance, b₀, rfl,
        ?_, ⟨b_vec, rfl⟩, ?_⟩
      · intro x
        constructor
        · intro hx
          refine ⟨⟨x, hx⟩, rfl, ?_⟩
          rw [hφ0]; rfl
        · rintro ⟨s, hs, _⟩
          have hs' : (s : EuclideanSpace ℝ (Fin n)) = x := hs
          change x ∈ Λ₀
          rw [← hs']
          exact s.2
      · have hV₀_nonneg : 0 ≤ ZLattice.covolume Λ₀ volume := by
          rw [hcov_Λ₀]; positivity
        exact le_mul_of_one_le_left hV₀_nonneg hC₇_ge_one
    · let v_φ : EuclideanSpace ℝ (Fin n) :=
        ∑ i : Fin n, ((φ (b₀_int i) : ℝ) / w i) • e_n i
      have hv_φ : ∀ s : Λ₀, @inner ℝ _ _ v_φ (s : EuclideanSpace ℝ (Fin n)) = (φ s : ℝ) := by
        intro s
        rw [hs_val_eq s, sum_inner]
        have hstep : ∀ i : Fin n,
            @inner ℝ _ _ (((φ (b₀_int i) : ℝ) / w i) • e_n i)
              (∑ j : Fin n, ((b₀_int.repr s j : ℝ) * w j) • e_n j) =
            (b₀_int.repr s i : ℝ) * (φ (b₀_int i) : ℝ) := by
          intro i
          rw [inner_sum]
          simp_rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e_n.orthonormal]
          simp only [conj_trivial, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          calc ((φ (b₀_int i) : ℝ) / w i) * ((b₀_int.repr s i : ℝ) * w i)
              = (b₀_int.repr s i : ℝ) * (φ (b₀_int i) : ℝ) * (w i / w i) := by ring
            _ = (b₀_int.repr s i : ℝ) * (φ (b₀_int i) : ℝ) := by
                rw [div_self (ne_of_gt (hw_pos i)), mul_one]
        simp_rw [hstep]
        have hφs : φ s = ∑ i : Fin n, b₀_int.repr s i * φ (b₀_int i) := by
          have h := congrArg φ (b₀_int.sum_repr s)
          rw [map_sum] at h
          simp_rw [map_zsmul, smul_eq_mul] at h
          exact h.symm
        rw [hφs, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      have hv_φ_norm_le : ‖v_φ‖ ≤ C₇ := by
        have hsq : ‖v_φ‖ ^ 2 ≤ ((d₀ : ℝ) / P) ^ 2 := by
          rw [norm_sum_smul_orthonormalBasis, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have hterm : ∀ i : Fin n, ((φ (b₀_int i) : ℝ) / w i) ^ 2 ≤
              ((d₀ : ℝ) / P) ^ 2 / (n : ℝ) := by
            intro i
            have hχ_i : (χ₀ (Multiplicative.ofAdd (b₀_int i)) : E) = (α i : E) := by
              rw [hχ₀_val (b₀_int i), Finset.prod_eq_single i]
              · simp [b₀_int.repr_self]
              · intro j _ hji
                simp [b₀_int.repr_self, Finsupp.single_apply, Ne.symm hji]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            have hliouv_i := abs_padicOrd_mul_log_absNorm_le v (α i).ne_zero
            rw [hfinrank] at hliouv_i
            have hφ_i : φ (b₀_int i) = padicOrd v (α i : E) := by
              change padicOrd v (χ₀ (Multiplicative.ofAdd (b₀_int i)) : E) = _
              rw [hχ_i]
            have habs_le : |(φ (b₀_int i) : ℝ)| * P ≤ (d₀ : ℝ) * H i := by
              rw [hφ_i]
              exact le_trans hliouv_i (mul_le_mul_of_nonneg_left
                (weilHeight_le_weilHeightStar _) (Nat.cast_nonneg d₀))
            have hdiv_le : |(φ (b₀_int i) : ℝ)| / w i ≤ (d₀ : ℝ) / (Real.sqrt (n : ℝ) * P) := by
              rw [div_le_div_iff₀ (hw_pos i) (mul_pos (Real.sqrt_pos.mpr hn_pos) hP_pos)]
              have heq : |(φ (b₀_int i) : ℝ)| * (Real.sqrt (n : ℝ) * P) =
                  Real.sqrt (n : ℝ) * (|(φ (b₀_int i) : ℝ)| * P) := by ring
              have heq2 : (d₀ : ℝ) * w i = Real.sqrt (n : ℝ) * ((d₀ : ℝ) * H i) := by
                simp only [w]; ring
              rw [heq, heq2]
              exact mul_le_mul_of_nonneg_left habs_le (Real.sqrt_nonneg _)
            calc ((φ (b₀_int i) : ℝ) / w i) ^ 2
                = (|(φ (b₀_int i) : ℝ)| / w i) ^ 2 := by rw [div_pow, div_pow, sq_abs]
              _ ≤ ((d₀ : ℝ) / (Real.sqrt (n : ℝ) * P)) ^ 2 :=
                  pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (le_of_lt (hw_pos i))) hdiv_le 2
              _ = ((d₀ : ℝ) / P) ^ 2 / (n : ℝ) := by
                  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_pow, div_div]
                  ring
          calc ∑ i : Fin n, ((φ (b₀_int i) : ℝ) / w i) ^ 2
              ≤ ∑ _ : Fin n, ((d₀ : ℝ) / P) ^ 2 / (n : ℝ) := Finset.sum_le_sum fun i _ => hterm i
            _ = (n : ℝ) * (((d₀ : ℝ) / P) ^ 2 / (n : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = ((d₀ : ℝ) / P) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hn_pos)
        have hle_dP : ‖v_φ‖ ≤ (d₀ : ℝ) / P := by
          rw [← Real.sqrt_sq (norm_nonneg v_φ), ← Real.sqrt_sq (div_nonneg (Nat.cast_nonneg d₀) (le_of_lt hP_pos))]
          exact Real.sqrt_le_sqrt hsq
        exact le_trans hle_dP (le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg d₀) hlog2_pos hP_ge)
          (le_max_right _ _))
      obtain ⟨ι₁, Λ₁, hdisc₁, hlat₁, b₁, hb₁_zspan, hΛ₁_iff, hker_surj, hcov₁⟩ :=
        hyperplane_section_lattice hn Λ₀ b₀_int φ hφ0 v_φ hv_φ
      have hV₀_nonneg : 0 ≤ ZLattice.covolume Λ₀ volume := by
        rw [hcov_Λ₀]; positivity
      exact ⟨n - 1, by omega, Nat.sub_le n 1, ι₁, Λ₁, hdisc₁, hlat₁, b₁, hb₁_zspan,
        hΛ₁_iff, hker_surj b_vec hφ_b,
        le_trans hcov₁ (mul_le_mul_of_nonneg_right hv_φ_norm_le hV₀_nonneg)⟩
  obtain ⟨r, hr_ge, hr_le, ι₁, Λ₁, hdisc₁, hlat₁, b₁, hb₁_zspan, hΛ₁_iff, ⟨b₁_vec, hb₁_eq⟩,
    hcov_Λ₁⟩ := hΛ₁_pkg
  haveI : DiscreteTopology Λ₁ := hdisc₁
  haveI : IsZLattice ℝ Λ₁ := hlat₁
  -- Step 3: Lift `χ₀` to `unitValSubgroup v` on `Λ₁` and take residue kernel `Λ ⊆ Λ₁`.
  have hι₁_mem₀ : ∀ x : Λ₁, ι₁ (x : EuclideanSpace ℝ (Fin r)) ∈ Λ₀ := fun x => by
    obtain ⟨s, hs, _⟩ := (hΛ₁_iff x.1).mp x.2
    rw [← hs]; exact s.2
  have hι₁_φ0 : ∀ x : Λ₁, φ ⟨ι₁ (x : EuclideanSpace ℝ (Fin r)), hι₁_mem₀ x⟩ = 0 := fun x => by
    obtain ⟨s, hs, hφs⟩ := (hΛ₁_iff x.1).mp x.2
    have hseq : (⟨ι₁ (x : EuclideanSpace ℝ (Fin r)), hι₁_mem₀ x⟩ : Λ₀) = s := Subtype.ext hs.symm
    rw [hseq]; exact hφs
  let lift₁ : Multiplicative Λ₁ →* Multiplicative Λ₀ :=
    { toFun := fun x => Multiplicative.ofAdd
        ⟨ι₁ ((Multiplicative.toAdd x : Λ₁) : EuclideanSpace ℝ (Fin r)),
          hι₁_mem₀ (Multiplicative.toAdd x)⟩
      map_one' := by
        change Multiplicative.ofAdd (⟨ι₁ (0 : EuclideanSpace ℝ (Fin r)), hι₁_mem₀ 0⟩ : Λ₀) =
          Multiplicative.ofAdd (0 : Λ₀)
        congr 1
        exact Subtype.ext (map_zero ι₁)
      map_mul' := fun x y => by
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add]
        congr 1
        apply Subtype.ext
        change ι₁ ((Multiplicative.toAdd (x * y) : Λ₁) : EuclideanSpace ℝ (Fin r)) =
          ι₁ ((Multiplicative.toAdd x : Λ₁) : EuclideanSpace ℝ (Fin r)) +
          ι₁ ((Multiplicative.toAdd y : Λ₁) : EuclideanSpace ℝ (Fin r))
        rw [toAdd_mul, Submodule.coe_add, map_add] }
  let χ₁ : Multiplicative Λ₁ →* Eˣ := χ₀.comp lift₁
  have hχ₁_val_one : ∀ x : Λ₁, v.valuation E (χ₁ (Multiplicative.ofAdd x) : E) = 1 := by
    intro x
    have hord0 : padicOrd v (χ₁ (Multiplicative.ofAdd x) : E) = 0 := hι₁_φ0 x
    have hne0 : (χ₁ (Multiplicative.ofAdd x) : E) ≠ 0 := Units.ne_zero _
    have hvy_ne0 : v.valuation E (χ₁ (Multiplicative.ofAdd x) : E) ≠ 0 :=
      fun h0 => hne0 ((Valuation.zero_iff _).mp h0)
    have hlog0 : WithZero.log (v.valuation E (χ₁ (Multiplicative.ofAdd x) : E)) = 0 := by
      unfold padicOrd at hord0
      omega
    rw [← WithZero.exp_log hvy_ne0, hlog0, WithZero.exp_zero]
  let χ₁_unit : Multiplicative Λ₁ →* unitValSubgroup v :=
    { toFun := fun x => ⟨χ₁ x, hχ₁_val_one (Multiplicative.toAdd x)⟩
      map_one' := Subtype.ext (map_one χ₁)
      map_mul' := fun x y => Subtype.ext (map_mul χ₁ x y) }
  obtain ⟨G, _, _, res, hG_card, hres_iff⟩ := exists_residue_hom v
  let ψ : Multiplicative Λ₁ →* G := res.comp χ₁_unit
  obtain ⟨Λ, hdisc, hlat, hΛ_iff, hcov_Λ_le⟩ :=
    finite_index_sublattice Λ₁ b₁ hb₁_zspan ψ
  haveI : DiscreteTopology Λ := hdisc
  haveI : IsZLattice ℝ Λ := hlat
  -- Build character `χ : Multiplicative Λ →* Eˣ` and verify all hypotheses of `thm_padic_lattice_proof`.
  have hΛ_le₁ : ∀ x : Λ, (x : EuclideanSpace ℝ (Fin r)) ∈ Λ₁ := fun x => ((hΛ_iff x.1).mp x.2).1
  let incΛ : Multiplicative Λ →* Multiplicative Λ₁ :=
    { toFun := fun x => Multiplicative.ofAdd
        ⟨((Multiplicative.toAdd x : Λ) : EuclideanSpace ℝ (Fin r)),
          hΛ_le₁ (Multiplicative.toAdd x)⟩
      map_one' := rfl
      map_mul' := fun x y => by
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add]; rfl }
  let χ : Multiplicative Λ →* Eˣ := χ₁.comp incΛ
  have hΛ_min : ∀ s : Λ, (s : EuclideanSpace ℝ (Fin r)) ≠ 0 →
      (1 : ℝ) ≤ ‖(s : EuclideanSpace ℝ (Fin r))‖ := by
    intro s hs0
    let s₀ : Λ₀ := ⟨ι₁ (s : EuclideanSpace ℝ (Fin r)), hι₁_mem₀ ⟨s.1, hΛ_le₁ s⟩⟩
    have hs₀_ne : (s₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      intro h0
      exact hs0 (ι₁.injective (by simpa [s₀] using h0))
    have h := hΛ₀_min s₀ hs₀_ne
    simpa [s₀, ι₁.norm_map] using h
  have hχ_height : ∀ s : Λ,
      weilHeight (χ (Multiplicative.ofAdd s) : E) ≤
        (Real.log 2)⁻¹ * ((1 : ℕ) * P) * ‖(s : EuclideanSpace ℝ (Fin r))‖ := by
    intro s
    let s₀ : Λ₀ := ⟨ι₁ (s : EuclideanSpace ℝ (Fin r)), hι₁_mem₀ ⟨s.1, hΛ_le₁ s⟩⟩
    have h1 : weilHeight (χ (Multiplicative.ofAdd s) : E) ≤ ‖(s : EuclideanSpace ℝ (Fin r))‖ := by
      have h := hχ₀_height s₀
      change weilHeight (χ (Multiplicative.ofAdd s) : E) ≤ ‖ι₁ (s : EuclideanSpace ℝ (Fin r))‖ at h
      rwa [ι₁.norm_map] at h
    have hcoeff : (1 : ℝ) ≤ (Real.log 2)⁻¹ * ((1 : ℕ) * P) := by
      simp only [Nat.cast_one, one_mul]
      rw [← div_eq_inv_mul]
      exact (one_le_div hlog2_pos).mpr hP_ge
    calc weilHeight (χ (Multiplicative.ofAdd s) : E)
        ≤ 1 * ‖(s : EuclideanSpace ℝ (Fin r))‖ := by simpa using h1
      _ ≤ (Real.log 2)⁻¹ * ((1 : ℕ) * P) * ‖(s : EuclideanSpace ℝ (Fin r))‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  have hχ_cong : ∀ s : Λ, IsLocalCongOne v 1 (χ (Multiplicative.ofAdd s) : E) := by
    intro s
    have hψ1 : ψ (Multiplicative.ofAdd ⟨s.1, hΛ_le₁ s⟩) = 1 := ((hΛ_iff s.1).mp s.2).2
    exact (hres_iff (χ₁_unit (Multiplicative.ofAdd ⟨s.1, hΛ_le₁ s⟩))).mp hψ1
  have hb₁_χ : (χ₁ (Multiplicative.ofAdd b₁_vec) : E) = z := by
    have hseq : (⟨ι₁ (b₁_vec : EuclideanSpace ℝ (Fin r)), hι₁_mem₀ b₁_vec⟩ : Λ₀) = b_vec :=
      Subtype.ext hb₁_eq
    change (χ₀ (Multiplicative.ofAdd ⟨ι₁ (b₁_vec : EuclideanSpace ℝ (Fin r)),
      hι₁_mem₀ b₁_vec⟩) : E) = z
    rw [hseq, hb_vec_χ₀]
  have hb₁_mem_Λ : (b₁_vec : EuclideanSpace ℝ (Fin r)) ∈ Λ := by
    rw [hΛ_iff]
    refine ⟨b₁_vec.2, ?_⟩
    apply (hres_iff (χ₁_unit (Multiplicative.ofAdd b₁_vec))).mpr
    change IsLocalCongOne v 1 (χ₁ (Multiplicative.ofAdd b₁_vec) : E)
    rw [hb₁_χ]
    exact hz_cong
  let b_fin : Λ := ⟨(b₁_vec : EuclideanSpace ℝ (Fin r)), hb₁_mem_Λ⟩
  have hb_fin_χ : (χ (Multiplicative.ofAdd b_fin) : E) = z := hb₁_χ
  have hb_fin_norm : ‖(b_fin : EuclideanSpace ℝ (Fin r))‖ =
      Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2) := by
    calc ‖(b_fin : EuclideanSpace ℝ (Fin r))‖
        = ‖ι₁ (b₁_vec : EuclideanSpace ℝ (Fin r))‖ := (ι₁.norm_map _).symm
      _ = ‖(b_vec : EuclideanSpace ℝ (Fin n))‖ := by rw [hb₁_eq]
      _ = Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (b i : ℝ) ^ 2 * (H i) ^ 2) := hb_vec_norm
  have hb_fin_prim : IsPrimitiveVec Λ b_fin := by
    refine ⟨?_, ?_⟩
    · intro h0
      have h0' : (b_vec : EuclideanSpace ℝ (Fin n)) = 0 := by
        rw [← hb₁_eq]
        change ι₁ (b_fin : EuclideanSpace ℝ (Fin r)) = 0
        rw [h0, map_zero]
      exact hb_vec_prim.1 h0'
    · intro k u hku
      let u₀ : Λ₀ := ⟨ι₁ (u : EuclideanSpace ℝ (Fin r)), hι₁_mem₀ ⟨u.1, hΛ_le₁ u⟩⟩
      have hku₀ : k • u₀ = b_vec := by
        apply Subtype.ext
        have h := congrArg (fun t : Λ => ι₁ (t : EuclideanSpace ℝ (Fin r))) hku
        rw [SetLike.val_smul, map_zsmul] at h
        change k • ι₁ (u : EuclideanSpace ℝ (Fin r)) = (b_vec : EuclideanSpace ℝ (Fin n))
        exact h.trans hb₁_eq
      exact hb_vec_prim.2 k u₀ hku₀
  -- Step 4: Apply Theorem 1.1 (`thm_padic_lattice_proof`).
  have hmain := hpadic E hfinrank v 1 le_rfl r hr_ge Λ hΛ_min χ hχ_height hχ_cong b_fin
    hb_fin_prim (by simpa [hb_fin_χ] using hnot_rou)
  rw [hb_fin_χ, Nat.cast_one, one_mul] at hmain
  let V : ℝ := ZLattice.covolume Λ volume
  let B : ℝ := ‖(b_fin : EuclideanSpace ℝ (Fin r))‖
  have hV_pos : 0 < V := by
    have hlow := lem_balls_covol_ge hr_ge Λ zero_lt_one hΛ_min
    have hpos : 0 < ((1 : ℝ) / Real.sqrt (r : ℝ)) ^ r := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      positivity
    exact lt_of_lt_of_le hpos hlow
  let V_max : ℝ := C₇ * Nnorm * ((Real.sqrt (n : ℝ)) ^ n * Hprod)
  have hV_le_Vmax : V ≤ V_max := by
    have hG_le : (Fintype.card G : ℝ) ≤ Nnorm := by dsimp only [Nnorm]; exact_mod_cast hG_card
    have hcov₁_nonneg : 0 ≤ ZLattice.covolume Λ₁ volume := by
      have hmin₁ : ∀ s : Λ₁, (s : EuclideanSpace ℝ (Fin r)) ≠ 0 →
          (1 : ℝ) ≤ ‖(s : EuclideanSpace ℝ (Fin r))‖ := fun s hs0 => by
        have h := hΛ₀_min ⟨ι₁ s.1, hι₁_mem₀ s⟩ (fun h => hs0 (ι₁.injective (by simpa using h)))
        simpa [ι₁.norm_map] using h
      have := lem_balls_covol_ge hr_ge Λ₁ zero_lt_one hmin₁
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      exact le_trans (by positivity) this
    calc V ≤ (Fintype.card G : ℝ) * ZLattice.covolume Λ₁ volume := hcov_Λ_le
      _ ≤ Nnorm * ZLattice.covolume Λ₁ volume := mul_le_mul_of_nonneg_right hG_le hcov₁_nonneg
      _ ≤ Nnorm * (C₇ * ZLattice.covolume Λ₀ volume) :=
          mul_le_mul_of_nonneg_left hcov_Λ₁ (le_of_lt hN_pos)
      _ = V_max := by rw [hcov_Λ₀]; ring
  have hVmax_pos : 0 < V_max := lt_of_lt_of_le hV_pos hV_le_Vmax
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (hΛ_min b_fin hb_fin_prim.1)
  have hN_le_p : Nnorm ≤ (p : ℝ) ^ d₀ := by
    have h := absNorm_le_prime_pow_finrank v hp hvp
    rw [hfinrank] at h
    dsimp only [Nnorm]
    exact_mod_cast h
  have hb_le_B₀ : ∀ i : Fin n, ((b i).natAbs : ℝ) ≤ B₀ := by
    intro i
    have hsup : (b i).natAbs ≤ Finset.univ.sup (fun j : Fin n => (b j).natAbs) :=
      Finset.le_sup (f := fun j : Fin n => (b j).natAbs) (Finset.mem_univ i)
    dsimp only [B₀]
    exact_mod_cast le_trans hsup (le_max_right 3 _)
  have hord_nonneg : (0 : ℝ) ≤ (padicOrd v (z - 1) : ℝ) := by
    exact_mod_cast le_of_lt hord_pos
  have hval_le_ord : padicValNormalized v (z - 1) ≤ (padicOrd v (z - 1) : ℝ) :=
    div_le_self hord_nonneg hram_ge_one
  exact bugeaud_final_bounds (d₀ := d₀) hn hr_ge hr_le hC₀_pos hC₇_ge_one hM₀_ge_one
    (le_max_right 1 C₀) (rfl : K₀ = (4 / Real.log 2) * C₇ + (d₀ : ℝ) / Real.log 2 + 2)
    hC₁_pow_gt hP_ge hN_ge_one hN_le_p hV_pos hV_le_Vmax hB_pos
    hb_fin_norm hH_ge_one hb_last hB₀_ge_three hb_le_B₀ hval_le_ord hmain

end BugeaudPadicLogs
