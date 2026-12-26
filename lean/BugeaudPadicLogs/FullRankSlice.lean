-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.FullRankBezout

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Linear Slicing Reduction for Vertical and Horizontal Bézout Bounds

Reduces prime-counting bounds with local lengths in `ℂ[X, X⁻¹, u, y₁, …, y_{k-1}]` to the
zero-dimensional and bidegree Bézout inequalities over function fields from `FullRankBezout`.
-/

@[expose] public section

open scoped BigOperators

namespace BugeaudPadicLogs

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

private lemma totalDegree_finset_prod_le {σ R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  have hs' : s = Finsupp.single i 1 := by
    have hX : (MvPolynomial.X i : MvPolynomial σ R) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
    rw [hX] at hs
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  rw [hs', Finsupp.sum_single_index (by rfl)]

private lemma support_C_eq_zero {σ R : Type*} [CommSemiring R] {c : R} {u : σ →₀ ℕ}
    (hu : u ∈ (MvPolynomial.C c : MvPolynomial σ R).support) : u = 0 := by
  rw [MvPolynomial.C_apply] at hu
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)

/-- Extend `d` linearly independent vectors in `ℂ^k` (`d ≤ k`) to a linear equiv
`(Fin d ⊕ Fin (k - d) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ)`. -/
private lemma exists_linearEquiv_extending_sub {k d : ℕ} (hd : d ≤ k)
    (v : Fin d → (Fin k → ℂ)) (hv : LinearIndependent ℂ v) :
    ∃ e : (Fin d ⊕ Fin (k - d) → ℂ) ≃ₗ[ℂ] (Fin k → ℂ),
      ∀ j : Fin d, e (Pi.single (Sum.inl j) 1) = v j := by
  classical
  let U : Submodule ℂ (Fin k → ℂ) := Submodule.span ℂ (Set.range v)
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hdimU : Module.finrank ℂ U = d := by
    have := Module.finrank_eq_card_basis (Module.Basis.span hv)
    simpa [U, Fintype.card_fin] using this
  have hdim_sum : Module.finrank ℂ U + Module.finrank ℂ W = k := by
    have h := Submodule.finrank_add_eq_of_isCompl hUW
    simpa [Module.finrank_pi, Fintype.card_fin] using h
  have hdimW : Module.finrank ℂ W = k - d := by omega
  let bU : Module.Basis (Fin d) ℂ U := Module.Basis.span hv
  let bW : Module.Basis (Fin (k - d)) ℂ W :=
    (Module.finBasis ℂ W).reindex (finCongr hdimW)
  let f : (Fin d ⊕ Fin (k - d) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun x =>
        ∑ j : Fin d, x (Sum.inl j) • v j + ∑ t : Fin (k - d), x (Sum.inr t) • (bW t : Fin k → ℂ)
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul] }
  have hf_inl : ∀ j : Fin d, f (Pi.single (Sum.inl j) 1) = v j := fun j => by
    change ∑ j' : Fin d, (Pi.single (M := fun _ => ℂ) (Sum.inl j) 1) (Sum.inl j') • v j' +
      ∑ t : Fin (k - d), (Pi.single (M := fun _ => ℂ) (Sum.inl j) 1) (Sum.inr t) • (bW t : Fin k → ℂ) = v j
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, one_smul]
      have h0 : ∑ t : Fin (k - d),
          (Pi.single (M := fun _ => ℂ) (Sum.inl j) 1) (Sum.inr t) • (bW t : Fin k → ℂ) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp
      rw [h0, add_zero]
    · intro j' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    change ∑ j : Fin d, x (Sum.inl j) • v j +
      ∑ t : Fin (k - d), x (Sum.inr t) • (bW t : Fin k → ℂ) = 0 at hx
    have hU_mem : (∑ j : Fin d, x (Sum.inl j) • v j) ∈ U :=
      U.sum_mem fun j _ => U.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    have hW_mem : (∑ t : Fin (k - d), x (Sum.inr t) • (bW t : Fin k → ℂ)) ∈ W :=
      W.sum_mem fun t _ => W.smul_mem _ (bW t).2
    have hneg : ∑ j : Fin d, x (Sum.inl j) • v j =
        -(∑ t : Fin (k - d), x (Sum.inr t) • (bW t : Fin k → ℂ)) :=
      eq_neg_of_add_eq_zero_left hx
    have hU0 : ∑ j : Fin d, x (Sum.inl j) • v j = 0 := by
      have hboth : (∑ j : Fin d, x (Sum.inl j) • v j) ∈ U ⊓ W := ⟨hU_mem, hneg ▸ W.neg_mem hW_mem⟩
      rw [hUW.inf_eq_bot] at hboth
      exact (Submodule.mem_bot ℂ).mp hboth
    have hW0 : ∑ t : Fin (k - d), x (Sum.inr t) • (bW t : Fin k → ℂ) = 0 := by
      rw [hU0, zero_add] at hx; exact hx
    ext z
    rcases z with j | t
    · exact Fintype.linearIndependent_iff.mp hv (fun j => x (Sum.inl j)) hU0 j
    · have hW0' : (∑ t : Fin (k - d), x (Sum.inr t) • bW t : W) = 0 := by
        apply Subtype.ext; simpa using hW0
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent (fun t => x (Sum.inr t)) hW0' t
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, rfl⟩
    let cU := bU.repr ⟨u, hu⟩
    let cW := bW.repr ⟨w, hw⟩
    refine ⟨fun z => match z with | Sum.inl j => cU j | Sum.inr t => cW t, ?_⟩
    change ∑ j : Fin d, cU j • v j + ∑ t : Fin (k - d), cW t • (bW t : Fin k → ℂ) = u + w
    congr 1
    · have hu_val : ∑ j : Fin d, cU j • (bU j : Fin k → ℂ) = u := by
        have h := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
        rw [Submodule.coe_sum] at h; simpa [cU] using h
      rw [← hu_val]
      refine Finset.sum_congr rfl fun j _ => by rw [Module.Basis.span_apply]
    · have hw_val := congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)
      rw [Submodule.coe_sum] at hw_val; simpa [cW] using hw_val
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hsurj⟩,
    hf_inl⟩

/-- Linear change of variables on `ℂ[X_0, …, X_{k-1}]` putting `d` linearly independent linear forms
`L_0, …, L_{d-1}` as the first `d` coordinates (`Sum.inl j`), preserving total degree. -/
private lemma linear_change_vars_equiv {k d : ℕ} (hd : d ≤ k)
    (L : Fin d → (Fin k → ℂ)) (hL : LinearIndependent ℂ L) :
    ∃ (Φ : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ),
      (∀ j : Fin d,
        Φ.symm (MvPolynomial.X (Sum.inl j)) =
          ∑ i : Fin k, MvPolynomial.C (L j i) * MvPolynomial.X i) ∧
      (∀ i : Fin k, (Φ (MvPolynomial.X i)).totalDegree ≤ 1) := by
  classical
  obtain ⟨e, he⟩ := exists_linearEquiv_extending_sub hd L hL
  let B : (Fin d ⊕ Fin (k - d)) → (Fin k → ℂ) := fun z => e (Pi.single z 1)
  let Cmat : Fin k → (Fin d ⊕ Fin (k - d) → ℂ) := fun i => e.symm (Pi.single i 1)
  let fwd : MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ :=
    MvPolynomial.aeval fun i => ∑ z, MvPolynomial.C (Cmat i z) * MvPolynomial.X z
  let bwd : MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
    MvPolynomial.aeval fun z => ∑ i, MvPolynomial.C (B z i) * MvPolynomial.X i
  have hfb : fwd.comp bwd = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun z => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, MvPolynomial.aeval_X, map_sum, map_mul]
    simp only [fwd, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ z', (∑ i : Fin k, MvPolynomial.C (B z i) * (MvPolynomial.C (Cmat i z') * MvPolynomial.X z')) =
        MvPolynomial.C ((e.symm (B z)) z') * MvPolynomial.X z' := fun z' => by
      have hlin : (e.symm (B z)) z' = ∑ i : Fin k, B z i * Cmat i z' := by
        have hdecomp : B z = ∑ i : Fin k, B z i • Pi.single i 1 := by
          ext i'; simp [Pi.single_apply]
        conv_lhs => rw [hdecomp]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hlin, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
    simp_rw [hcoeff]
    have hinv : e.symm (B z) = Pi.single z 1 := e.symm_apply_apply (Pi.single z 1)
    simp_rw [hinv]
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hbf : bwd.comp fwd = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, MvPolynomial.aeval_X, map_sum, map_mul]
    simp only [bwd, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ i', (∑ z, MvPolynomial.C (Cmat i z) * (MvPolynomial.C (B z i') * MvPolynomial.X i')) =
        MvPolynomial.C ((e (Cmat i)) i') * MvPolynomial.X i' := fun i' => by
      have hlin : (e (Cmat i)) i' = ∑ z, Cmat i z * B z i' := by
        have hdecomp : Cmat i = ∑ z, Cmat i z • Pi.single z 1 := by
          ext z'; simp [Pi.single_apply]
        conv_lhs => rw [hdecomp]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun z _ => by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hlin, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by rw [map_mul, mul_assoc]
    simp_rw [hcoeff]
    have hinv : e (Cmat i) = Pi.single i 1 := e.apply_symm_apply (Pi.single i 1)
    simp_rw [hinv]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  let Φ : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ :=
    AlgEquiv.ofAlgHom fwd bwd hfb hbf
  refine ⟨Φ, fun j => ?_, fun i => ?_⟩
  · change bwd (MvPolynomial.X (Sum.inl j)) = _
    simp only [bwd, MvPolynomial.aeval_X, B, he j]
  · have hΦi : Φ (MvPolynomial.X i) = ∑ z, MvPolynomial.C (Cmat i z) * MvPolynomial.X z := by
      change fwd (MvPolynomial.X i) = _; simp [fwd]
    rw [hΦi]
    refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun z _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_X_le_one z

/-- `MvPolynomial (Fin m) (FractionRing B)` is a localization of `MvPolynomial (Fin m) B`
at `(nonZeroDivisors B).map MvPolynomial.C`. -/
private lemma isLocalization_mvPoly_fractionRing {B : Type*} [CommRing B] [IsDomain B] (m : ℕ) :
    letI : Algebra (MvPolynomial (Fin m) B) (MvPolynomial (Fin m) (FractionRing B)) :=
      (MvPolynomial.map (algebraMap B (FractionRing B))).toAlgebra
    IsLocalization ((nonZeroDivisors B).map (MvPolynomial.C (σ := Fin m)))
      (MvPolynomial (Fin m) (FractionRing B)) := by
  classical
  let ι : B →+* FractionRing B := algebraMap B (FractionRing B)
  let f : MvPolynomial (Fin m) B →+* MvPolynomial (Fin m) (FractionRing B) := MvPolynomial.map ι
  letI : Algebra (MvPolynomial (Fin m) B) (MvPolynomial (Fin m) (FractionRing B)) := f.toAlgebra
  have hf_inj : Function.Injective f := MvPolynomial.map_injective ι (IsFractionRing.injective B _)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩⟩
    change IsUnit (f (MvPolynomial.C b))
    rw [MvPolynomial.map_C]
    have hne : ι b ≠ 0 := by
      intro h0
      have hb0 : b = 0 := IsFractionRing.injective B (FractionRing B) (by simpa [ι] using h0)
      exact mem_nonZeroDivisors_iff_ne_zero.mp hb hb0
    exact (hne.isUnit).map MvPolynomial.C
  · intro p
    have hrep : ∀ s ∈ p.support, ∃ (n : B) (d : nonZeroDivisors B),
        p.coeff s * ι d.1 = ι n := fun s _ => by
      obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors B) (p.coeff s)
      exact ⟨n, d, hnd⟩
    choose nOf dOf hnd using fun s : p.support => hrep s.1 s.2
    let D : nonZeroDivisors B := ∏ s : p.support, dOf s
    let Dother (s : p.support) : B := ∏ t ∈ Finset.univ.erase s, (dOf t).1
    have hD_eq : ∀ s : p.support, D.1 = (dOf s).1 * Dother s := fun s => by
      have h1 : D.1 = ∏ t : p.support, (dOf t).1 := map_prod (nonZeroDivisors B).subtype _ _
      rw [h1]
      exact (Finset.mul_prod_erase Finset.univ (fun t : p.support => (dOf t).1) (Finset.mem_univ s)).symm
    let q : MvPolynomial (Fin m) B :=
      ∑ s : p.support, MvPolynomial.monomial s.1 (nOf s * Dother s)
    refine ⟨⟨q, ⟨MvPolynomial.C D.1, ⟨D.1, D.2, rfl⟩⟩⟩, ?_⟩
    change p * f (MvPolynomial.C D.1) = f q
    rw [MvPolynomial.map_C]
    apply MvPolynomial.ext; intro s
    rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    by_cases hs : s ∈ p.support
    · rw [Finset.sum_eq_single (⟨s, hs⟩ : p.support)]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl, hD_eq ⟨s, hs⟩, map_mul, map_mul, ← mul_assoc,
          hnd ⟨s, hs⟩]
      · intro t _ hne
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
      symm
      rw [show (0 : FractionRing B) = ι 0 from (map_zero ι).symm]
      congr 1
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg (fun (h : s = t.1) => hs (h.symm ▸ t.2))]
  · intro x y hxy
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact hf_inj hxy

/-- In a localization `S` of `R` at `M`, every ideal `Q` of `S` satisfies `(Q.comap f).map f = Q`. -/
private lemma localization_map_comap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (Q : Ideal S) :
    (Q.comap (algebraMap R S)).map (algebraMap R S) = Q := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) fun z hz => ?_
  obtain ⟨⟨r, m⟩, hzm⟩ := IsLocalization.surj M z
  have hr : r ∈ Q.comap (algebraMap R S) := by
    change algebraMap R S r ∈ Q
    rw [← hzm]; exact Q.mul_mem_right _ hz
  rcases IsLocalization.map_units S m with ⟨u, hu⟩
  have hzu : z * (u : S) ∈ (Q.comap (algebraMap R S)).map (algebraMap R S) := by
    rw [hu, hzm]; exact Ideal.mem_map_of_mem _ hr
  have hz' : z = (z * (u : S)) * ((u⁻¹ : Sˣ) : S) := by simp [mul_assoc]
  rw [hz']
  exact Ideal.mul_mem_right _ _ hzu

/-- Pulling back a minimal prime `Q` of `I_R.map (algebraMap R S)` along a localization `R → S`
preserves primality, minimality, and localized length. -/
private lemma pullback_minimal_prime_and_length {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (I_R : Ideal R) (Q : Ideal S) [Q.IsPrime]
    (hmin : Q ∈ (I_R.map (algebraMap R S)).minimalPrimes) :
    let P := Q.comap (algebraMap R S)
    P.IsPrime ∧
    Disjoint (M : Set R) (P : Set R) ∧
    P.map (algebraMap R S) = Q ∧
    P ∈ I_R.minimalPrimes ∧
    (letI : P.IsPrime := Ideal.IsPrime.comap (algebraMap R S)
     Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ I_R)) =
       Module.length (Localization.AtPrime Q)
         (LocalizedModule Q.primeCompl (S ⧸ I_R.map (algebraMap R S)))) := by
  intro P
  haveI hP_prime : P.IsPrime := Ideal.IsPrime.comap (algebraMap R S)
  have hdisj : Disjoint (M : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    intro m hm hmP
    exact (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.eq_top_of_isUnit_mem Q hmP (IsLocalization.map_units S ⟨m, hm⟩))
  have hmap_eq : P.map (algebraMap R S) = Q := localization_map_comap M Q
  have hP_min : P ∈ I_R.minimalPrimes := by
    have hIP : I_R ≤ P := Ideal.le_comap_map.trans (Ideal.comap_mono hmin.1.2)
    refine ⟨⟨hP_prime, hIP⟩, ?_⟩
    rintro P' ⟨hP'_prime, hIP'⟩ hP'P
    haveI : P'.IsPrime := hP'_prime
    have hdisj' : Disjoint (M : Set R) (P' : Set R) := hdisj.mono_right hP'P
    obtain ⟨hmap'_prime, hcm, _, _⟩ := length_eq_of_isLocalization (S := S) M I_R P' hdisj'
    have hmap'_ge : I_R.map (algebraMap R S) ≤ P'.map (algebraMap R S) := Ideal.map_mono hIP'
    have hmap'_le : P'.map (algebraMap R S) ≤ Q := hmap_eq ▸ Ideal.map_mono hP'P
    have hQ_le := hmin.2 ⟨hmap'_prime, hmap'_ge⟩ hmap'_le
    rw [← hcm]
    exact Ideal.comap_mono hQ_le
  obtain ⟨_, _, _, hlen⟩ := length_eq_of_isLocalization (S := S) M I_R P hdisj
  have hcongr : ∀ {Q₁ Q₂ : Ideal S} [Q₁.IsPrime] [Q₂.IsPrime], Q₁ = Q₂ →
      Module.length (Localization.AtPrime Q₁) (LocalizedModule Q₁.primeCompl (S ⧸ I_R.map (algebraMap R S))) =
      Module.length (Localization.AtPrime Q₂) (LocalizedModule Q₂.primeCompl (S ⧸ I_R.map (algebraMap R S))) := by
    intro Q₁ Q₂ _ _ heq; subst heq; rfl
  haveI : (P.map (algebraMap R S)).IsPrime := hmap_eq.symm ▸ inferInstance
  have hlen_Q : Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ I_R)) =
      Module.length (Localization.AtPrime Q)
        (LocalizedModule Q.primeCompl (S ⧸ I_R.map (algebraMap R S))) :=
    hlen.trans (hcongr hmap_eq)
  exact ⟨hP_prime, hdisj, hmap_eq, hP_min, hlen_Q⟩

/-- If a prime ideal `Q` of `F[X_0, …, X_{m-1}]` has every generator `mk Q (X i)` algebraic over `F`,
then `Q` is maximal and `F[X] ⧸ Q` is finite-dimensional over `F`. -/
private lemma isMaximal_and_finite_of_algebraic_gens {F : Type*} [Field F] {m : ℕ}
    (Q : Ideal (MvPolynomial (Fin m) F)) [Q.IsPrime]
    (halg : ∀ i : Fin m, IsAlgebraic F (Ideal.Quotient.mk Q (MvPolynomial.X i))) :
    Q.IsMaximal ∧ Module.Finite F (MvPolynomial (Fin m) F ⧸ Q) := by
  let A := MvPolynomial (Fin m) F ⧸ Q
  haveI : IsDomain A := Ideal.Quotient.isDomain Q
  have hint_gen : ∀ i : Fin m, IsIntegral F (Ideal.Quotient.mk Q (MvPolynomial.X i)) := fun i =>
    (halg i).isIntegral
  have hmem_all : ∀ p : MvPolynomial (Fin m) F, Ideal.Quotient.mk Q p ∈
      Algebra.adjoin F (Set.range fun i : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X i)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap F A c ∈ _
      exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq =>
      rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have htop : Algebra.adjoin F (Set.range fun i : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X i)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hmem_all p
  have hfin_sub : ∀ s : Finset (Fin m),
      Module.Finite F (Algebra.adjoin F ((fun i : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X i)) '' (s : Set (Fin m)))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, Algebra.adjoin_empty]
      let e : F ≃ₗ[F] (⊥ : Subalgebra F A) :=
        { toFun := fun c => ⟨algebraMap F A c, Subalgebra.algebraMap_mem _ c⟩
          invFun := fun x => Classical.choose (Algebra.mem_bot.mp x.2)
          left_inv := fun c => by
            have h := Classical.choose_spec (Algebra.mem_bot.mp
              (show algebraMap F A c ∈ (⊥ : Subalgebra F A) from Subalgebra.algebraMap_mem _ c))
            exact (algebraMap F A).injective h
          right_inv := fun x => Subtype.ext (Classical.choose_spec (Algebra.mem_bot.mp x.2))
          map_add' := fun c₁ c₂ => Subtype.ext (map_add _ c₁ c₂)
          map_smul' := fun c₁ c₂ => Subtype.ext (by
            change algebraMap F A (c₁ * c₂) = c₁ • algebraMap F A c₂
            rw [map_mul]; exact (Algebra.smul_def c₁ (algebraMap F A c₂)).symm) }
      exact Module.Finite.equiv e
    | @insert i s hi ih =>
      haveI : Module.Finite F
          (Algebra.adjoin F ((fun j : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X j)) '' (s : Set (Fin m)))) := ih
      let S₀ := Algebra.adjoin F ((fun j : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X j)) '' (s : Set (Fin m)))
      have hint_S₀ : IsIntegral S₀ (Ideal.Quotient.mk Q (MvPolynomial.X i)) :=
        IsIntegral.tower_top (hint_gen i)
      haveI : Module.Finite S₀ (Algebra.adjoin S₀ ({Ideal.Quotient.mk Q (MvPolynomial.X i)} : Set A)) :=
        Algebra.finite_adjoin_simple_of_isIntegral hint_S₀
      haveI : Module.Finite F (Algebra.adjoin S₀ ({Ideal.Quotient.mk Q (MvPolynomial.X i)} : Set A)) :=
        Module.Finite.trans S₀ _
      have heq_set : ((fun j : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X j)) ''
            ((insert i s : Finset (Fin m)) : Set (Fin m))) =
          ((fun j : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X j)) '' (s : Set (Fin m))) ∪
            {Ideal.Quotient.mk Q (MvPolynomial.X i)} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Set.union_comm]
      have heq : (Algebra.adjoin S₀ ({Ideal.Quotient.mk Q (MvPolynomial.X i)} : Set A)).restrictScalars F =
          Algebra.adjoin F ((fun j : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X j)) ''
            ((insert i s : Finset (Fin m)) : Set (Fin m))) := by
        rw [heq_set, Algebra.adjoin_union_eq_adjoin_adjoin]
      let eEq : (Algebra.adjoin S₀ ({Ideal.Quotient.mk Q (MvPolynomial.X i)} : Set A)) ≃ₗ[F]
          Algebra.adjoin F ((fun j : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X j)) ''
            ((insert i s : Finset (Fin m)) : Set (Fin m))) :=
        { toFun := fun x => ⟨x.1, by
            have hx : x.1 ∈ (Algebra.adjoin S₀ ({Ideal.Quotient.mk Q (MvPolynomial.X i)} : Set A)).restrictScalars F := x.2
            rwa [heq] at hx⟩
          invFun := fun x => ⟨x.1, by
            have hx : x.1 ∈ (Algebra.adjoin S₀ ({Ideal.Quotient.mk Q (MvPolynomial.X i)} : Set A)).restrictScalars F := by
              rw [heq]; exact x.2
            exact hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact Module.Finite.equiv eEq
  haveI hfin_top : Module.Finite F (⊤ : Subalgebra F A) := by
    have h1 := hfin_sub Finset.univ
    have himg : ((fun i : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X i)) '' ((Finset.univ : Finset (Fin m)) : Set (Fin m))) =
        Set.range (fun i : Fin m => Ideal.Quotient.mk Q (MvPolynomial.X i)) := by
      ext x; simp
    rw [himg, htop] at h1
    exact h1
  have hfin_A : Module.Finite F A :=
    @Module.Finite.equiv F (⊤ : Subalgebra F A) A _ _ _ _ _ hfin_top (Subalgebra.topEquiv (R := F) (A := A)).toLinearEquiv
  haveI : Module.Finite F A := hfin_A
  haveI : Algebra.IsIntegral F A := Algebra.IsIntegral.of_finite F A
  have hfield : IsField A := (Algebra.IsIntegral.isField_iff_isField (R := F) (S := A)
    (algebraMap F A).injective).mp (Field.toIsField F)
  have hmax : Q.IsMaximal := Ideal.Quotient.maximal_ideal_iff_isField_quotient Q |>.mpr hfield
  exact ⟨hmax, hfin_A⟩

/-- For any ideal `I ≤ Q` with `Q` prime, the localized quotient `(R ⧸ I)_Q` has length `≥ 1`. -/
private lemma length_ge_one_of_le_prime {R : Type*} [CommRing R] (I Q : Ideal R) [Q.IsPrime]
    (hIQ : I ≤ Q) :
    1 ≤ Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (R ⧸ I)) := by
  let M := LocalizedModule Q.primeCompl (R ⧸ I)
  have hnt : Nontrivial M := by
    refine ⟨⟨LocalizedModule.mk (1 : R ⧸ I) 1, 0, ?_⟩⟩
    intro h0
    have h0' : LocalizedModule.mk (1 : R ⧸ I) (1 : Q.primeCompl) =
        LocalizedModule.mk (0 : R ⧸ I) (1 : Q.primeCompl) := by
      simpa [LocalizedModule.zero_mk (R := R) (M := R ⧸ I) (S := Q.primeCompl)] using h0
    rw [LocalizedModule.mk_eq] at h0'
    rcases h0' with ⟨u, hu⟩
    simp only [one_smul, smul_zero] at hu
    have hu1 : Ideal.Quotient.mk I u.1 = 0 := by
      have h1 : u.1 • (1 : R ⧸ I) = 0 := hu
      rw [Algebra.smul_def, mul_one] at h1
      exact h1
    exact u.2 (hIQ (Ideal.Quotient.eq_zero_iff_mem.mp hu1))
  have hne : Module.length (Localization.AtPrime Q) M ≠ 0 := by
    intro h0
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp h0
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)

/-- From a transcendence basis `L_0, …, L_{d-1}` of `Frac(ℂ[X_0,…,X_{k-1}] ⧸ J)` over `ℂ` and
a linear change of variables `Φ` mapping `Sum.inl j` to `L_j`:
1. The map `MvPolynomial (Fin d) ℂ → ℂ[X_0,…,X_{k-1}] ⧸ J` via `Φ.symm ∘ rename Sum.inl` is injective;
2. Every `p : MvPolynomial (Fin k) ℂ` satisfies a nonzero polynomial over `MvPolynomial (Fin d) ℂ` modulo `J`. -/
private lemma base_inj_and_alg_of_transcendenceBasis {k d : ℕ}
    (J : Ideal (MvPolynomial (Fin k) ℂ)) [J.IsPrime]
    (L : Fin d → (Fin k → ℂ))
    (Φ : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ)
    (hΦ_symm : ∀ j : Fin d,
      Φ.symm (MvPolynomial.X (Sum.inl j)) = ∑ i : Fin k, MvPolynomial.C (L j i) * MvPolynomial.X i)
    (htb : IsTranscendenceBasis ℂ (fun j : Fin d => evalLinForm J (L j))) :
    let ι_base : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
      Φ.symm.toAlgHom.comp (MvPolynomial.rename Sum.inl)
    (∀ b : MvPolynomial (Fin d) ℂ, ι_base b ∈ J → b = 0) ∧
    (∀ p : MvPolynomial (Fin k) ℂ, ∃ poly : Polynomial (MvPolynomial (Fin d) ℂ),
      poly ≠ 0 ∧ Polynomial.eval₂ ι_base.toRingHom p poly ∈ J) := by
  intro ι_base
  let A := MvPolynomial (Fin k) ℂ ⧸ J
  let K := FractionRing A
  let toK : A →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ A K
  have htoK_inj : Function.Injective toK := IsFractionRing.injective A K
  let ev : MvPolynomial (Fin d) ℂ →ₐ[ℂ] K := MvPolynomial.aeval (fun j : Fin d => evalLinForm J (L j))
  have hev_eq : ev = toK.comp ((Ideal.Quotient.mkₐ ℂ J).comp ι_base) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp only [ev, MvPolynomial.aeval_X, AlgHom.comp_apply, ι_base, MvPolynomial.rename_X]
    change evalLinForm J (L j) = toK (Ideal.Quotient.mk J (Φ.symm (MvPolynomial.X (Sum.inl j))))
    rw [hΦ_symm j]; rfl
  have hev_inj : Function.Injective ev :=
    algebraicIndependent_iff_injective_aeval.mp htb.1
  have hinj : ∀ b : MvPolynomial (Fin d) ℂ, ι_base b ∈ J → b = 0 := by
    intro b hb
    apply hev_inj
    rw [hev_eq, AlgHom.comp_apply, AlgHom.comp_apply, map_zero]
    change toK (Ideal.Quotient.mk J (ι_base b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  refine ⟨hinj, fun p => ?_⟩
  let E : Subalgebra ℂ K := Algebra.adjoin ℂ (Set.range fun j : Fin d => evalLinForm J (L j))
  haveI : Algebra.IsAlgebraic E K := htb.isAlgebraic
  have halg : IsAlgebraic E (toK (Ideal.Quotient.mk J p)) := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨qE, hqE_ne, hqE_root⟩ := halg
  have hrange : ∀ c : E, ∃ b : MvPolynomial (Fin d) ℂ, ev b = c.1 := by
    have hle : E ≤ ev.range := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨MvPolynomial.X j, MvPolynomial.aeval_X _ j⟩
    intro c
    exact hle c.2
  choose liftE hliftE using hrange
  let poly : Polynomial (MvPolynomial (Fin d) ℂ) :=
    ∑ n ∈ qE.support, Polynomial.monomial n (liftE (qE.coeff n))
  have hpoly_coeff : ∀ n : ℕ, poly.coeff n = if n ∈ qE.support then liftE (qE.coeff n) else 0 := fun n => by
    dsimp only [poly]
    change Polynomial.lcoeff (MvPolynomial (Fin d) ℂ) n
      (∑ m ∈ qE.support, Polynomial.monomial m (liftE (qE.coeff m))) = _
    rw [map_sum]
    by_cases hn : n ∈ qE.support
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp [Polynomial.coeff_monomial]
      · intro m _ hmn; simp [Polynomial.coeff_monomial, hmn]
      · intro h; exact absurd hn h
    · rw [if_neg hn]
      refine Finset.sum_eq_zero fun m hm => ?_
      simp [Polynomial.coeff_monomial, show m ≠ n from fun h => hn (h ▸ hm)]
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    apply hqE_ne
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    by_cases hn : n ∈ qE.support
    · have hcn : poly.coeff n = 0 := by rw [h0]; rfl
      rw [hpoly_coeff, if_pos hn] at hcn
      have hev0 : ev (liftE (qE.coeff n)) = 0 := by rw [hcn, map_zero]
      rw [hliftE] at hev0
      exact Subtype.ext hev0
    · exact Polynomial.notMem_support_iff.mp hn
  have hroot : Polynomial.eval₂ ι_base.toRingHom p poly ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply htoK_inj
    rw [map_zero]
    have hLHS : toK (Ideal.Quotient.mk J (Polynomial.eval₂ ι_base.toRingHom p poly)) =
        Polynomial.eval₂ ev.toRingHom (toK (Ideal.Quotient.mk J p)) poly := by
      let gHom : MvPolynomial (Fin k) ℂ →+* K := toK.toRingHom.comp (Ideal.Quotient.mk J)
      change gHom (Polynomial.eval₂ ι_base.toRingHom p poly) = _
      rw [Polynomial.hom_eval₂ poly ι_base.toRingHom gHom p]
      congr 1
      refine RingHom.ext fun b => ?_
      exact (congrArg (fun f : MvPolynomial (Fin d) ℂ →ₐ[ℂ] K => f b) hev_eq).symm
    have hRHS : Polynomial.eval₂ ev.toRingHom (toK (Ideal.Quotient.mk J p)) poly =
        Polynomial.aeval (toK (Ideal.Quotient.mk J p)) qE := by
      have hdeg_lt : poly.natDegree < qE.natDegree + 1 := by
        by_cases hp0 : poly = 0
        · rw [hp0]; simp
        · have hmem : poly.natDegree ∈ qE.support := by
            by_contra hnot
            have h0 : poly.coeff poly.natDegree = 0 := by rw [hpoly_coeff, if_neg hnot]
            exact Polynomial.leadingCoeff_ne_zero.mpr hp0 h0
          exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp _ hmem)
      rw [Polynomial.eval₂_eq_sum_range' _ hdeg_lt, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : n ∈ qE.support
      · rw [hpoly_coeff, if_pos hn]
        change ev (liftE (qE.coeff n)) * _ = (qE.coeff n : K) * _
        rw [hliftE]
      · rw [hpoly_coeff, if_neg hn, Polynomial.notMem_support_iff.mp hn]
        simp
    rw [hLHS, hRHS]
    exact hqE_root
  exact ⟨poly, hpoly_ne, hroot⟩

/-- Vertical coordinate splitting `ℂ[X, u, y] ≃+* (ℂ[X, T_1, …, T_d])[Z_1, …, Z_{k-d}]`. -/
private lemma vertical_ring_equiv {k d : ℕ}
    (Φ_YU : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ)
    (hΦ_deg : ∀ i : Fin k, (Φ_YU (MvPolynomial.X i)).totalDegree ≤ 1) :
    let R := MvPolynomial (Fin (k + 1)) ℂ
    let BaseV := MvPolynomial (Fin (d + 1)) ℂ
    let a := k - d
    let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
    ∃ (Φ_V : R ≃+* MvPolynomial (Fin a) BaseV),
      (∀ (b : BaseV),
        Φ_V.symm (MvPolynomial.C b) =
          MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0 : R) fun j =>
            emb (Φ_YU.symm (MvPolynomial.X (Sum.inl j)))) b) ∧
      (∀ (b : MvPolynomial (Fin d) ℂ),
        Φ_V (emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b))) =
          MvPolynomial.C (MvPolynomial.rename Fin.succ b)) ∧
      (∀ (t : Fin a),
        Φ_V (emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))) = MvPolynomial.X t) ∧
      (∀ (K : ℕ) (g : R), (∀ s ∈ g.support, (∑ i : Fin k, s i.succ) ≤ K) →
        (Φ_V g).totalDegree ≤ K) := by
  classical
  intro R BaseV a emb
  let liftBaseV : MvPolynomial (Fin d ⊕ Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin a) BaseV :=
    MvPolynomial.aeval fun z => match z with
      | Sum.inl j => MvPolynomial.C (MvPolynomial.X j.succ)
      | Sum.inr t => MvPolynomial.X t
  let fwdV : R →ₐ[ℂ] MvPolynomial (Fin a) BaseV :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.C (MvPolynomial.X 0)) fun i =>
      liftBaseV (Φ_YU (MvPolynomial.X i)))
  let bwdBaseV : BaseV →ₐ[ℂ] R :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0 : R) fun j =>
      emb (Φ_YU.symm (MvPolynomial.X (Sum.inl j))))
  let bwdV' : MvPolynomial (Fin a) BaseV →+* R :=
    MvPolynomial.eval₂Hom bwdBaseV.toRingHom fun t => emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))
  have hC_alg : ∀ c : ℂ, algebraMap ℂ (MvPolynomial (Fin a) BaseV) c = MvPolynomial.C (MvPolynomial.C c) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ BaseV (MvPolynomial (Fin a) BaseV),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hlift_C : ∀ c : ℂ, liftBaseV (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := fun c => by
    dsimp only [liftBaseV]; rw [MvPolynomial.aeval_C, hC_alg]
  have hfwd_C : ∀ c : ℂ, fwdV (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := fun c => by
    dsimp only [fwdV]; rw [MvPolynomial.aeval_C, hC_alg]
  have hbwdBase_C : ∀ c : ℂ, bwdBaseV (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
    dsimp only [bwdBaseV]; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hfwd_X0 : fwdV (MvPolynomial.X 0) = MvPolynomial.C (MvPolynomial.X 0) := by
    dsimp only [fwdV]; rw [MvPolynomial.aeval_X]; rfl
  have hfwd_Xsucc : ∀ i : Fin k, fwdV (MvPolynomial.X i.succ) = liftBaseV (Φ_YU (MvPolynomial.X i)) := fun i => by
    dsimp only [fwdV]; rw [MvPolynomial.aeval_X]; rfl
  have hfwd_emb : ∀ p : MvPolynomial (Fin k) ℂ, fwdV (emb p) = liftBaseV (Φ_YU p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : emb (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C Fin.succ c
      have h2 : Φ_YU (MvPolynomial.C c) = MvPolynomial.C c := by
        change Φ_YU (algebraMap ℂ _ c) = algebraMap ℂ _ c; exact AlgEquiv.commutes Φ_YU c
      rw [h1, h2, hfwd_C, hlift_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      congr 1
      have h1 : emb (MvPolynomial.X i) = MvPolynomial.X i.succ := MvPolynomial.rename_X Fin.succ i
      rw [h1, hfwd_Xsucc]
  have hbwd_lift : ∀ q : MvPolynomial (Fin d ⊕ Fin a) ℂ, bwdV' (liftBaseV q) = emb (Φ_YU.symm q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have h2 : Φ_YU.symm (MvPolynomial.C c) = MvPolynomial.C c := by
        change Φ_YU.symm (algebraMap ℂ _ c) = algebraMap ℂ _ c; exact AlgEquiv.commutes Φ_YU.symm c
      rw [hlift_C, h2, MvPolynomial.rename_C]
      change MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C (MvPolynomial.C c)) = _
      rw [MvPolynomial.eval₂_C]
      exact hbwdBase_C c
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p z hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      congr 1
      rcases z with j | t
      · have h1 : liftBaseV (MvPolynomial.X (Sum.inl j)) = MvPolynomial.C (MvPolynomial.X j.succ) := by
          dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X]
        rw [h1]
        change MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C (MvPolynomial.X j.succ)) = _
        rw [MvPolynomial.eval₂_C]
        change bwdBaseV _ = _; dsimp only [bwdBaseV]; rw [MvPolynomial.aeval_X]; rfl
      · have h1 : liftBaseV (MvPolynomial.X (Sum.inr t)) = MvPolynomial.X t := by
          dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X]
        rw [h1]
        change MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.X t) = _
        rw [MvPolynomial.eval₂_X]
  have hbfV : bwdV'.comp fwdV.toRingHom = RingHom.id R := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun idx => ?_)
    · change bwdV' (fwdV (MvPolynomial.C c)) = MvPolynomial.C c
      rw [hfwd_C]
      change MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C (MvPolynomial.C c)) = _
      rw [MvPolynomial.eval₂_C]
      exact hbwdBase_C c
    · refine Fin.cases ?_ (fun i => ?_) idx
      · change bwdV' (fwdV (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [hfwd_X0]
        change MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [MvPolynomial.eval₂_C]
        change bwdBaseV _ = _; dsimp only [bwdBaseV]; rw [MvPolynomial.aeval_X]; rfl
      · change bwdV' (fwdV (MvPolynomial.X i.succ)) = MvPolynomial.X i.succ
        have h1 : (MvPolynomial.X i.succ : R) = emb (MvPolynomial.X i) := (MvPolynomial.rename_X Fin.succ i).symm
        rw [h1, hfwd_emb, hbwd_lift, AlgEquiv.symm_apply_apply]
  have hfbV : fwdV.toRingHom.comp bwdV' = RingHom.id (MvPolynomial (Fin a) BaseV) := by
    refine MvPolynomial.ringHom_ext' ?_ (fun t => ?_)
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun idx => ?_)
      · change fwdV (MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C (MvPolynomial.C c))) =
          MvPolynomial.C (MvPolynomial.C c)
        rw [MvPolynomial.eval₂_C, show bwdBaseV.toRingHom (MvPolynomial.C c) = MvPolynomial.C c from hbwdBase_C c, hfwd_C]
      · refine Fin.cases ?_ (fun j => ?_) idx
        · change fwdV (MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C (MvPolynomial.X 0))) =
            MvPolynomial.C (MvPolynomial.X 0)
          rw [MvPolynomial.eval₂_C]
          have h0 : bwdBaseV.toRingHom (MvPolynomial.X 0) = MvPolynomial.X 0 := by
            change bwdBaseV (MvPolynomial.X 0) = _; dsimp only [bwdBaseV]; rw [MvPolynomial.aeval_X]; rfl
          rw [h0, hfwd_X0]
        · change fwdV (MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C (MvPolynomial.X j.succ))) =
            MvPolynomial.C (MvPolynomial.X j.succ)
          rw [MvPolynomial.eval₂_C]
          have h1 : bwdBaseV.toRingHom (MvPolynomial.X j.succ) = emb (Φ_YU.symm (MvPolynomial.X (Sum.inl j))) := by
            change bwdBaseV (MvPolynomial.X j.succ) = _; dsimp only [bwdBaseV]; rw [MvPolynomial.aeval_X]; rfl
          rw [h1, hfwd_emb, AlgEquiv.apply_symm_apply]
          dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X]
    · change fwdV (MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.X t)) = MvPolynomial.X t
      rw [MvPolynomial.eval₂_X, hfwd_emb, AlgEquiv.apply_symm_apply]
      dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X]
  let Φ_V : R ≃+* MvPolynomial (Fin a) BaseV :=
    { toFun := fwdV
      invFun := bwdV'
      left_inv := fun x => congrArg (fun f : R →+* R => f x) hbfV
      right_inv := fun y => congrArg (fun f : _ →+* _ => f y) hfbV
      map_mul' := fwdV.map_mul
      map_add' := fwdV.map_add }
  have hlift_deg : ∀ q : MvPolynomial (Fin d ⊕ Fin a) ℂ, (liftBaseV q).totalDegree ≤ q.totalDegree := by
    intro q
    conv_lhs => rw [MvPolynomial.as_sum q, map_sum]
    refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun s hs => ?_)
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [hlift_C, MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (totalDegree_finset_prod_le _ _) ?_
    calc ∑ z ∈ s.support, (liftBaseV (MvPolynomial.X z ^ s z)).totalDegree
        ≤ ∑ z ∈ s.support, s z := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [map_pow]
          refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
          rcases z with j | t
          · have h0 : (liftBaseV (MvPolynomial.X (Sum.inl j))).totalDegree = 0 := by
              dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X, MvPolynomial.totalDegree_C]
            rw [h0, mul_zero]; exact Nat.zero_le _
          · have h1 : (liftBaseV (MvPolynomial.X (Sum.inr t))).totalDegree ≤ 1 := by
              dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X]; exact totalDegree_X_le_one t
            nlinarith
      _ ≤ q.totalDegree := Finset.le_sup (f := fun s : (Fin d ⊕ Fin a) →₀ ℕ => s.sum fun _ e => e) hs
  refine ⟨Φ_V, fun b => by
      change MvPolynomial.eval₂ bwdBaseV.toRingHom _ (MvPolynomial.C b) = bwdBaseV b
      rw [MvPolynomial.eval₂_C]; rfl,
    fun b => by
      change fwdV (emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b))) = _
      rw [hfwd_emb, AlgEquiv.apply_symm_apply]
      induction b using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.rename_C, MvPolynomial.rename_C, hlift_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
        rw [MvPolynomial.rename_X, MvPolynomial.rename_X]
        dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X],
    fun t => by
      change fwdV (emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))) = MvPolynomial.X t
      rw [hfwd_emb, AlgEquiv.apply_symm_apply]
      dsimp only [liftBaseV]; rw [MvPolynomial.aeval_X],
    fun K g hdeg => by
      change (fwdV g).totalDegree ≤ K
      rw [MvPolynomial.as_sum g, map_sum]
      refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun s hs => ?_)
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [hfwd_C, MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (totalDegree_finset_prod_le _ _) ?_
      have hsum_le : ∑ idx ∈ s.support, (fwdV (MvPolynomial.X idx ^ s idx)).totalDegree ≤
          ∑ idx : Fin (k + 1), (fwdV (MvPolynomial.X idx ^ s idx)).totalDegree :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      refine le_trans hsum_le ?_
      rw [Fin.sum_univ_succ]
      have h0 : (fwdV (MvPolynomial.X 0 ^ s 0)).totalDegree = 0 := by
        rw [map_pow, hfwd_X0, ← map_pow, MvPolynomial.totalDegree_C]
      rw [h0, zero_add]
      calc ∑ i : Fin k, (fwdV (MvPolynomial.X i.succ ^ s i.succ)).totalDegree
          ≤ ∑ i : Fin k, s i.succ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [map_pow]
            refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
            have h1 : (fwdV (MvPolynomial.X i.succ)).totalDegree ≤ 1 := by
              rw [hfwd_Xsucc]; exact le_trans (hlift_deg _) (hΦ_deg i)
            nlinarith
        _ ≤ K := hdeg s hs⟩

/-- Canonical `ℂ`-algebra map `ℂ[T_1,…,T_w, Z_1,…,Z_l] → (ℂ[T_1,…,T_w])[X, Z_1,…,Z_l]`. -/
private noncomputable def liftBaseHDef (w l : ℕ) :
    MvPolynomial (Fin w ⊕ Fin l) ℂ →ₐ[ℂ] MvPolynomial (Fin (l + 1)) (MvPolynomial (Fin w) ℂ) :=
  MvPolynomial.aeval fun z => match z with
    | Sum.inl j => MvPolynomial.C (MvPolynomial.X j)
    | Sum.inr t => MvPolynomial.X t.succ

/-- Horizontal coordinate splitting `ℂ[X, u, y] ≃+* (ℂ[T_1, …, T_w])[X, Z_1, …, Z_{k-w}]`. -/
private lemma horizontal_ring_equiv {k w : ℕ}
    (Φ_YU : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin w ⊕ Fin (k - w)) ℂ)
    (hΦ_deg : ∀ i : Fin k, (Φ_YU (MvPolynomial.X i)).totalDegree ≤ 1) :
    let R := MvPolynomial (Fin (k + 1)) ℂ
    let BaseH := MvPolynomial (Fin w) ℂ
    let l := k - w
    let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
    ∃ (Φ_H : R ≃+* MvPolynomial (Fin (l + 1)) BaseH),
      (Φ_H (MvPolynomial.X 0) = MvPolynomial.X 0) ∧
      (∀ (b : BaseH),
        Φ_H.symm (MvPolynomial.C b) = emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b))) ∧
      (∀ (b : BaseH),
        Φ_H (emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b))) = MvPolynomial.C b) ∧
      (∀ (t : Fin l),
        Φ_H (emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))) = MvPolynomial.X t.succ) ∧
      (∀ (q : MvPolynomial (Fin k) ℂ),
        Φ_H (emb q) = liftBaseHDef w l (Φ_YU q)) ∧
      (∀ (K J : ℕ) (g : R),
        (∀ s ∈ g.support, (∑ i : Fin k, s i.succ) ≤ K) →
        (∀ s ∈ g.support, s 0 ≤ J - 1) →
        ∀ u ∈ (Φ_H g).support, u 0 ≤ J - 1 ∧ (∑ t : Fin l, u t.succ) ≤ K) := by
  classical
  intro R BaseH l emb
  let liftBaseH : MvPolynomial (Fin w ⊕ Fin l) ℂ →ₐ[ℂ] MvPolynomial (Fin (l + 1)) BaseH :=
    liftBaseHDef w l
  let fwdH : R →ₐ[ℂ] MvPolynomial (Fin (l + 1)) BaseH :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0) fun i =>
      liftBaseH (Φ_YU (MvPolynomial.X i)))
  let bwdBaseH : BaseH →ₐ[ℂ] R :=
    MvPolynomial.aeval fun j => emb (Φ_YU.symm (MvPolynomial.X (Sum.inl j)))
  let bwdH' : MvPolynomial (Fin (l + 1)) BaseH →+* R :=
    MvPolynomial.eval₂Hom bwdBaseH.toRingHom
      (Fin.cases (MvPolynomial.X 0 : R) fun t => emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t))))
  have hC_alg : ∀ c : ℂ, algebraMap ℂ (MvPolynomial (Fin (l + 1)) BaseH) c = MvPolynomial.C (MvPolynomial.C c) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ BaseH (MvPolynomial (Fin (l + 1)) BaseH),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hlift_C : ∀ c : ℂ, liftBaseH (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := fun c => by
    dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_C, hC_alg]
  have hfwd_C : ∀ c : ℂ, fwdH (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := fun c => by
    dsimp only [fwdH]; rw [MvPolynomial.aeval_C, hC_alg]
  have hbwdBase_C : ∀ c : ℂ, bwdBaseH (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
    dsimp only [bwdBaseH]; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hfwd_X0 : fwdH (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    dsimp only [fwdH]; rw [MvPolynomial.aeval_X]; rfl
  have hfwd_Xsucc : ∀ i : Fin k, fwdH (MvPolynomial.X i.succ) = liftBaseH (Φ_YU (MvPolynomial.X i)) := fun i => by
    dsimp only [fwdH]; rw [MvPolynomial.aeval_X]; rfl
  have hfwd_emb : ∀ p : MvPolynomial (Fin k) ℂ, fwdH (emb p) = liftBaseH (Φ_YU p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : emb (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C Fin.succ c
      have h2 : Φ_YU (MvPolynomial.C c) = MvPolynomial.C c := by
        change Φ_YU (algebraMap ℂ _ c) = algebraMap ℂ _ c; exact AlgEquiv.commutes Φ_YU c
      rw [h1, h2, hfwd_C, hlift_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      congr 1
      have h1 : emb (MvPolynomial.X i) = MvPolynomial.X i.succ := MvPolynomial.rename_X Fin.succ i
      rw [h1, hfwd_Xsucc]
  have hbwd_lift : ∀ q : MvPolynomial (Fin w ⊕ Fin l) ℂ, bwdH' (liftBaseH q) = emb (Φ_YU.symm q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have h2 : Φ_YU.symm (MvPolynomial.C c) = MvPolynomial.C c := by
        change Φ_YU.symm (algebraMap ℂ _ c) = algebraMap ℂ _ c; exact AlgEquiv.commutes Φ_YU.symm c
      rw [hlift_C, h2, MvPolynomial.rename_C]
      change MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.C (MvPolynomial.C c)) = _
      rw [MvPolynomial.eval₂_C]
      exact hbwdBase_C c
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p z hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      congr 1
      rcases z with j | t
      · have h1 : liftBaseH (MvPolynomial.X (Sum.inl j)) = MvPolynomial.C (MvPolynomial.X j) := by
          dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X]
        rw [h1]
        change MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.C (MvPolynomial.X j)) = _
        rw [MvPolynomial.eval₂_C]
        change bwdBaseH _ = _; dsimp only [bwdBaseH]; rw [MvPolynomial.aeval_X]
      · have h1 : liftBaseH (MvPolynomial.X (Sum.inr t)) = MvPolynomial.X t.succ := by
          dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X]
        rw [h1]
        change MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.X t.succ) = _
        rw [MvPolynomial.eval₂_X]; rfl
  have hbfH : bwdH'.comp fwdH.toRingHom = RingHom.id R := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun idx => ?_)
    · change bwdH' (fwdH (MvPolynomial.C c)) = MvPolynomial.C c
      rw [hfwd_C]
      change MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.C (MvPolynomial.C c)) = _
      rw [MvPolynomial.eval₂_C]
      exact hbwdBase_C c
    · refine Fin.cases ?_ (fun i => ?_) idx
      · change bwdH' (fwdH (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [hfwd_X0]
        change MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.X 0) = MvPolynomial.X 0
        rw [MvPolynomial.eval₂_X]; rfl
      · change bwdH' (fwdH (MvPolynomial.X i.succ)) = MvPolynomial.X i.succ
        have h1 : (MvPolynomial.X i.succ : R) = emb (MvPolynomial.X i) := (MvPolynomial.rename_X Fin.succ i).symm
        rw [h1, hfwd_emb, hbwd_lift, AlgEquiv.symm_apply_apply]
  have hfbH : fwdH.toRingHom.comp bwdH' = RingHom.id (MvPolynomial (Fin (l + 1)) BaseH) := by
    refine MvPolynomial.ringHom_ext' ?_ (fun idx => ?_)
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · change fwdH (MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.C (MvPolynomial.C c))) =
          MvPolynomial.C (MvPolynomial.C c)
        rw [MvPolynomial.eval₂_C, show bwdBaseH.toRingHom (MvPolynomial.C c) = MvPolynomial.C c from hbwdBase_C c, hfwd_C]
      · change fwdH (MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.C (MvPolynomial.X j))) =
          MvPolynomial.C (MvPolynomial.X j)
        rw [MvPolynomial.eval₂_C]
        have h1 : bwdBaseH.toRingHom (MvPolynomial.X j) = emb (Φ_YU.symm (MvPolynomial.X (Sum.inl j))) := by
          change bwdBaseH (MvPolynomial.X j) = _; dsimp only [bwdBaseH]; rw [MvPolynomial.aeval_X]
        rw [h1, hfwd_emb, AlgEquiv.apply_symm_apply]
        dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X]
    · refine Fin.cases ?_ (fun t => ?_) idx
      · change fwdH (MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [MvPolynomial.eval₂_X]; exact hfwd_X0
      · change fwdH (MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.X t.succ)) = MvPolynomial.X t.succ
        rw [MvPolynomial.eval₂_X]
        change fwdH (emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))) = MvPolynomial.X t.succ
        rw [hfwd_emb, AlgEquiv.apply_symm_apply]
        dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X]
  let Φ_H : R ≃+* MvPolynomial (Fin (l + 1)) BaseH :=
    { toFun := fwdH
      invFun := bwdH'
      left_inv := fun x => congrArg (fun f : R →+* R => f x) hbfH
      right_inv := fun y => congrArg (fun f : _ →+* _ => f y) hfbH
      map_mul' := fwdH.map_mul
      map_add' := fwdH.map_add }
  have hmul_bideg : ∀ (A B : MvPolynomial (Fin (l + 1)) BaseH) (mxA mzA mxB mzB : ℕ),
      (∀ u ∈ A.support, u 0 ≤ mxA ∧ (∑ t : Fin l, u t.succ) ≤ mzA) →
      (∀ u ∈ B.support, u 0 ≤ mxB ∧ (∑ t : Fin l, u t.succ) ≤ mzB) →
      ∀ u ∈ (A * B).support, u 0 ≤ mxA + mxB ∧ (∑ t : Fin l, u t.succ) ≤ mzA + mzB := by
    intro A B mxA mzA mxB mzB hA hB u hu
    rcases Finset.mem_add.mp (MvPolynomial.support_mul A B hu) with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    obtain ⟨h10, h1s⟩ := hA u₁ hu₁
    obtain ⟨h20, h2s⟩ := hB u₂ hu₂
    refine ⟨by simp only [Finsupp.coe_add, Pi.add_apply]; omega, ?_⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    omega
  have hpow_bideg : ∀ (A : MvPolynomial (Fin (l + 1)) BaseH) (mx mz n : ℕ),
      (∀ u ∈ A.support, u 0 ≤ mx ∧ (∑ t : Fin l, u t.succ) ≤ mz) →
      ∀ u ∈ (A ^ n).support, u 0 ≤ n * mx ∧ (∑ t : Fin l, u t.succ) ≤ n * mz := by
    intro A mx mz n hA
    induction n with
    | zero =>
      intro u hu
      rw [pow_zero, ← MvPolynomial.C_1] at hu
      have hu0 := support_C_eq_zero hu
      simp [hu0]
    | succ m ih =>
      rw [pow_succ]
      intro u hu
      have h := hmul_bideg (A ^ m) A (m * mx) (m * mz) mx mz ih hA u hu
      exact ⟨by nlinarith, by nlinarith⟩
  have hlift_bideg : ∀ q : MvPolynomial (Fin w ⊕ Fin l) ℂ,
      ∀ u ∈ (liftBaseH q).support, u 0 = 0 ∧ (∑ t : Fin l, u t.succ) ≤ q.totalDegree := by
    intro q u hu
    rw [q.as_sum, map_sum] at hu
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hu) with ⟨s, hs, hu_s⟩
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod] at hu_s
    have hprod_bound : ∀ (S : Finset (Fin w ⊕ Fin l)),
        ∀ u ∈ (∏ z ∈ S, liftBaseH (MvPolynomial.X z ^ s z)).support,
          u 0 ≤ 0 ∧ (∑ t : Fin l, u t.succ) ≤ ∑ z ∈ S, s z := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro u hu
        simp only [Finset.prod_empty, Finset.sum_empty] at hu ⊢
        rw [← MvPolynomial.C_1] at hu
        have hu0 := support_C_eq_zero hu
        simp [hu0]
      | @insert z S hz ih =>
        rw [Finset.prod_insert hz, Finset.sum_insert hz]
        refine hmul_bideg _ _ 0 (s z) 0 (∑ z' ∈ S, s z') ?_ ih
        intro u hu
        rw [map_pow] at hu
        rcases z with j | t
        · have hC : liftBaseH (MvPolynomial.X (Sum.inl j)) ^ s (Sum.inl j) =
              MvPolynomial.C ((MvPolynomial.X j : BaseH) ^ s (Sum.inl j)) := by
            dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X, ← map_pow]
          rw [hC] at hu
          have hu0 := support_C_eq_zero hu
          simp [hu0]
        · have hX : liftBaseH (MvPolynomial.X (Sum.inr t)) ^ s (Sum.inr t) =
              MvPolynomial.monomial (Finsupp.single t.succ (s (Sum.inr t))) 1 := by
            dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X, MvPolynomial.X_pow_eq_monomial]
          rw [hX] at hu
          have hu_eq : u = Finsupp.single t.succ (s (Sum.inr t)) :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
          rw [hu_eq]
          refine ⟨by simp [Finsupp.single_apply], ?_⟩
          rw [Finset.sum_eq_single t]
          · simp
          · intro t' _ hne; simp [Finsupp.single_apply, (Fin.succ_injective l).ne hne.symm]
          · intro h; exact absurd (Finset.mem_univ t) h
    have hC_bound : ∀ u ∈ (liftBaseH (MvPolynomial.C (q.coeff s))).support,
        u 0 ≤ 0 ∧ (∑ t : Fin l, u t.succ) ≤ 0 := by
      intro u hu
      rw [hlift_C] at hu
      have hu0 := support_C_eq_zero hu
      simp [hu0]
    have htot := hmul_bideg _ _ 0 0 0 (∑ z ∈ s.support, s z) hC_bound (hprod_bound s.support) u hu_s
    refine ⟨Nat.le_zero.mp (by omega), le_trans (by omega : ∑ t : Fin l, u t.succ ≤ ∑ z ∈ s.support, s z) ?_⟩
    exact Finset.le_sup (f := fun s : (Fin w ⊕ Fin l) →₀ ℕ => s.sum fun _ e => e) hs
  refine ⟨Φ_H, hfwd_X0,
    fun b => by
      change MvPolynomial.eval₂ bwdBaseH.toRingHom _ (MvPolynomial.C b) = _
      rw [MvPolynomial.eval₂_C]
      induction b using MvPolynomial.induction_on with
      | C c =>
        have h1 : Φ_YU.symm (MvPolynomial.rename Sum.inl (MvPolynomial.C c)) = MvPolynomial.C c := by
          rw [MvPolynomial.rename_C]
          change Φ_YU.symm (algebraMap ℂ _ c) = algebraMap ℂ _ c
          exact AlgEquiv.commutes Φ_YU.symm c
        rw [h1, MvPolynomial.rename_C]
        exact hbwdBase_C c
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
        rw [MvPolynomial.rename_X]
        change bwdBaseH _ = _; dsimp only [bwdBaseH]; rw [MvPolynomial.aeval_X],
    fun b => by
      change fwdH (emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b))) = MvPolynomial.C b
      rw [hfwd_emb, AlgEquiv.apply_symm_apply]
      induction b using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.rename_C, hlift_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, hp]; congr 1
        rw [MvPolynomial.rename_X]; dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X],
    fun t => by
      change fwdH (emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))) = MvPolynomial.X t.succ
      rw [hfwd_emb, AlgEquiv.apply_symm_apply]
      dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X],
    fun q => hfwd_emb q,
    fun K J g hdeg_yu hdeg_x u hu => by
      change u ∈ (fwdH g).support at hu
      rw [g.as_sum, map_sum] at hu
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hu) with ⟨s, hs, hu_s⟩
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod] at hu_s
      have hprod_bound : ∀ (S : Finset (Fin (k + 1))),
          ∀ u ∈ (∏ idx ∈ S, fwdH (MvPolynomial.X idx ^ s idx)).support,
            u 0 ≤ (if (0 : Fin (k + 1)) ∈ S then s 0 else 0) ∧
            (∑ t : Fin l, u t.succ) ≤ ∑ idx ∈ S, (if idx = 0 then 0 else s idx) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro u hu
          simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte, Finset.sum_empty] at hu ⊢
          rw [← MvPolynomial.C_1] at hu
          have hu0 := support_C_eq_zero hu
          simp [hu0]
        | @insert idx S hidx ih =>
          rw [Finset.prod_insert hidx, Finset.sum_insert hidx]
          have hstep : ∀ u ∈ (fwdH (MvPolynomial.X idx ^ s idx)).support,
              u 0 ≤ (if idx = 0 then s 0 else 0) ∧
              (∑ t : Fin l, u t.succ) ≤ (if idx = 0 then 0 else s idx) := by
            intro u hu
            rw [map_pow] at hu
            revert hu
            refine Fin.cases ?_ (fun i => ?_) idx <;> intro hu
            · have hX0 : fwdH (MvPolynomial.X 0) ^ s 0 =
                  MvPolynomial.monomial (Finsupp.single 0 (s 0)) 1 := by
                rw [hfwd_X0, MvPolynomial.X_pow_eq_monomial]
              rw [hX0] at hu
              have hu_eq : u = Finsupp.single 0 (s 0) :=
                Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)
              rw [hu_eq]
              simp [Finsupp.single_apply]
            · have h1 : ∀ v ∈ (fwdH (MvPolynomial.X i.succ)).support,
                  v 0 ≤ 0 ∧ (∑ t : Fin l, v t.succ) ≤ 1 := by
                intro v hv
                rw [hfwd_Xsucc] at hv
                obtain ⟨hv0, hvs⟩ := hlift_bideg _ v hv
                exact ⟨by omega, le_trans hvs (hΦ_deg i)⟩
              have hp := hpow_bideg (fwdH (MvPolynomial.X i.succ)) 0 1 (s i.succ) h1 u hu
              simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero, mul_one] at hp ⊢
              exact hp
          intro u hu
          have hm := hmul_bideg _ _ _ _ _ _ hstep ih u hu
          refine ⟨?_, hm.2⟩
          by_cases h0 : idx = 0
          · subst h0
            simp only [Finset.mem_insert_self, ↓reduceIte, hidx] at hm ⊢
            omega
          · simp only [Finset.mem_insert, Ne.symm h0, h0, false_or, ↓reduceIte] at hm ⊢
            omega
      have hC_bound : ∀ u ∈ (fwdH (MvPolynomial.C (g.coeff s))).support,
          u 0 ≤ 0 ∧ (∑ t : Fin l, u t.succ) ≤ 0 := by
        intro u hu
        rw [hfwd_C] at hu
        have hu0 := support_C_eq_zero hu
        simp [hu0]
      have htot := hmul_bideg _ _ 0 0 _ _ hC_bound (hprod_bound s.support) u hu_s
      refine ⟨?_, ?_⟩
      · have h0 : (if (0 : Fin (k + 1)) ∈ s.support then s 0 else 0) ≤ s 0 := by split_ifs <;> omega
        exact le_trans (by omega) (le_trans h0 (hdeg_x s hs))
      · have hsum1 : (∑ idx ∈ s.support, if idx = 0 then 0 else s idx) ≤
            ∑ idx : Fin (k + 1), if idx = 0 then 0 else s idx :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [Fin.sum_univ_succ] at hsum1
        simp only [↓reduceIte, Fin.succ_ne_zero, zero_add] at hsum1
        exact le_trans (by omega) (le_trans hsum1 (hdeg_yu s hs))⟩

/-- Transport `IsLocalization` across a ring equivalence `Φ : R ≃+* MvPolynomial (Fin m) B`. -/
private lemma isLocalization_comap_equiv {R B : Type*} [CommRing R] [CommRing B] [IsDomain B]
    {m : ℕ} (Φ : R ≃+* MvPolynomial (Fin m) B) :
    letI : Algebra R (MvPolynomial (Fin m) (FractionRing B)) :=
      ((MvPolynomial.map (algebraMap B (FractionRing B))).comp Φ.toRingHom).toAlgebra
    IsLocalization (((nonZeroDivisors B).map (MvPolynomial.C (σ := Fin m))).comap Φ.toRingHom)
      (MvPolynomial (Fin m) (FractionRing B)) := by
  let mapF : MvPolynomial (Fin m) B →+* MvPolynomial (Fin m) (FractionRing B) :=
    MvPolynomial.map (algebraMap B (FractionRing B))
  letI instAlgB : Algebra (MvPolynomial (Fin m) B) (MvPolynomial (Fin m) (FractionRing B)) := mapF.toAlgebra
  letI instAlgR : Algebra R (MvPolynomial (Fin m) (FractionRing B)) := (mapF.comp Φ.toRingHom).toAlgebra
  haveI hlocB : IsLocalization ((nonZeroDivisors B).map (MvPolynomial.C (σ := Fin m)))
      (MvPolynomial (Fin m) (FractionRing B)) := isLocalization_mvPoly_fractionRing (B := B) m
  exact
    { map_units := by
        rintro ⟨r, hr⟩
        exact IsLocalization.map_units (M := (nonZeroDivisors B).map (MvPolynomial.C (σ := Fin m)))
          (MvPolynomial (Fin m) (FractionRing B)) ⟨Φ r, hr⟩
      surj := by
        intro p
        obtain ⟨⟨q, ⟨s, hs⟩⟩, hqs⟩ := IsLocalization.surj
          ((nonZeroDivisors B).map (MvPolynomial.C (σ := Fin m))) p
        refine ⟨⟨Φ.symm q, ⟨Φ.symm s, by rw [Submonoid.mem_comap]; simpa using hs⟩⟩, ?_⟩
        change p * mapF (Φ (Φ.symm s)) = mapF (Φ (Φ.symm q))
        rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
        exact hqs
      exists_of_eq := by
        intro x y hxy
        have hxy' : mapF (Φ x) = mapF (Φ y) := hxy
        obtain ⟨⟨c, hc⟩, hce⟩ := (IsLocalization.eq_iff_exists
          ((nonZeroDivisors B).map (MvPolynomial.C (σ := Fin m)))
          (MvPolynomial (Fin m) (FractionRing B))).mp hxy'
        refine ⟨⟨Φ.symm c, by rw [Submonoid.mem_comap]; simpa using hc⟩, ?_⟩
        apply Φ.injective
        simpa using hce }

/-- Vertical disjointness helper: for a vertical prime `Q` of `G` with generic linear forms `L_forms`,
`Q.comap toG` is disjoint from the nonzero polynomials in `BaseV = ℂ[X, T_1, …, T_d]`. -/
private lemma vertical_disjoint_base {k d : ℕ}
    (L_forms : Fin d → (Fin k → ℂ))
    (Φ_YU : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ)
    (hΦ_symm : ∀ j : Fin d,
      Φ_YU.symm (MvPolynomial.X (Sum.inl j)) = ∑ i : Fin k, MvPolynomial.C (L_forms j i) * MvPolynomial.X i)
    (Φ_V : MvPolynomial (Fin (k + 1)) ℂ ≃+* MvPolynomial (Fin (k - d)) (MvPolynomial (Fin (d + 1)) ℂ))
    (hbwdBaseV_eq : ∀ b : MvPolynomial (Fin (d + 1)) ℂ,
      Φ_V.symm (MvPolynomial.C b) =
        MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ) fun j =>
          MvPolynomial.rename Fin.succ (Φ_YU.symm (MvPolynomial.X (Sum.inl j)))) b)
    (Q : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
    [Q.IsPrime]
    (hvert :
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      Q = (Q.comap embG).map embG)
    (htb :
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      letI : (Q.comap embG).IsPrime := Ideal.IsPrime.comap embG
      IsTranscendenceBasis ℂ (fun j : Fin d => evalLinForm (Q.comap embG) (L_forms j))) :
    let R := MvPolynomial (Fin (k + 1)) ℂ
    let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
    let S_R : Submonoid R := ((nonZeroDivisors (MvPolynomial (Fin (d + 1)) ℂ)).map
      (MvPolynomial.C (σ := Fin (k - d)))).comap Φ_V.toRingHom
    Disjoint (S_R : Set R) ((Q.comap toG : Ideal R) : Set R) := by
  classical
  intro R toG S_R
  let X0 : R := MvPolynomial.X 0
  let G := Localization (Submonoid.powers X0)
  let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
  let embG : MvPolynomial (Fin k) ℂ →+* G := toG.comp emb.toRingHom
  let J_Q := Q.comap embG
  haveI : J_Q.IsPrime := Ideal.IsPrime.comap embG
  obtain ⟨hinj_base, _⟩ := base_inj_and_alg_of_transcendenceBasis J_Q L_forms Φ_YU hΦ_symm htb
  let bwdBaseV : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] R :=
    MvPolynomial.aeval (Fin.cases X0 fun j => emb (Φ_YU.symm (MvPolynomial.X (Sum.inl j))))
  rw [Set.disjoint_left]
  rintro r ⟨b, hb_nzd, hrb⟩ hrQ
  have hr_eq : r = bwdBaseV b := by
    rw [← hbwdBaseV_eq b, hrb]; exact (Φ_V.symm_apply_apply r).symm
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_nzd
  let bPoly : Polynomial (MvPolynomial (Fin d) ℂ) := MvPolynomial.finSuccEquiv ℂ d b
  have hbPoly_ne : bPoly ≠ 0 := fun h0 =>
    hb_ne ((MvPolynomial.finSuccEquiv ℂ d).injective (by simpa [bPoly] using h0))
  let evJQ : R →+* Polynomial (MvPolynomial (Fin k) ℂ ⧸ J_Q) :=
    { toFun := fun r => Polynomial.map (Ideal.Quotient.mk J_Q) (MvPolynomial.finSuccEquiv ℂ k r)
      map_one' := by simp
      map_mul' := fun x y => by simp [map_mul, Polynomial.map_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add, Polynomial.map_add] }
  have hevJQ_X0 : evJQ X0 = Polynomial.X := by
    change Polynomial.map (Ideal.Quotient.mk J_Q) (MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.X 0)) = _
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have hevJQ_emb : ∀ q : MvPolynomial (Fin k) ℂ, evJQ (emb q) = Polynomial.C (Ideal.Quotient.mk J_Q q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have h1 : emb (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C Fin.succ c
      rw [h1]
      change Polynomial.map (Ideal.Quotient.mk J_Q) (MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.C c)) = _
      have h2 : MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
        AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℂ k) c
      rw [h2, Polynomial.map_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, Polynomial.C_mul]
      congr 1
      have h1 : emb (MvPolynomial.X i) = MvPolynomial.X i.succ := MvPolynomial.rename_X Fin.succ i
      rw [h1]
      change Polynomial.map (Ideal.Quotient.mk J_Q) (MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.X i.succ)) = _
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  haveI : IsDomain (MvPolynomial (Fin k) ℂ ⧸ J_Q) := Ideal.Quotient.isDomain J_Q
  -- Every `z ∈ J_Q.map embG` has `z * toG (X0 ^ n) = toG t` with `evJQ t = 0`
  have hmem_van : ∀ z ∈ J_Q.map embG, ∃ (n : ℕ) (t : R), z * toG (X0 ^ n) = toG t ∧ evJQ t = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨0, emb q, by simp [embG], ?_⟩
      rw [hevJQ_emb, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
    · exact ⟨0, 0, by simp, map_zero evJQ⟩
    · rintro z₁ z₂ _ _ ⟨n₁, t₁, h₁, he₁⟩ ⟨n₂, t₂, h₂, he₂⟩
      refine ⟨n₁ + n₂, t₁ * X0 ^ n₂ + t₂ * X0 ^ n₁, ?_, by rw [map_add, map_mul, map_mul, he₁, he₂]; simp⟩
      rw [add_mul, pow_add, map_mul, map_add, map_mul, map_mul]
      calc z₁ * (toG (X0 ^ n₁) * toG (X0 ^ n₂)) + z₂ * (toG (X0 ^ n₁) * toG (X0 ^ n₂))
          = (z₁ * toG (X0 ^ n₁)) * toG (X0 ^ n₂) + (z₂ * toG (X0 ^ n₂)) * toG (X0 ^ n₁) := by ring
        _ = toG t₁ * toG (X0 ^ n₂) + toG t₂ * toG (X0 ^ n₁) := by rw [h₁, h₂]
    · rintro s z _ ⟨n₁, t₁, h₁, he₁⟩
      obtain ⟨⟨p', ⟨_, m', rfl⟩⟩, hsm⟩ := IsLocalization.surj (Submonoid.powers X0) s
      refine ⟨m' + n₁, p' * t₁, ?_, by rw [map_mul, he₁, mul_zero]⟩
      rw [pow_add, map_mul, map_mul]
      calc (s * z) * (toG (X0 ^ m') * toG (X0 ^ n₁))
          = (s * toG (X0 ^ m')) * (z * toG (X0 ^ n₁)) := by ring
        _ = toG p' * toG t₁ := by rw [hsm, h₁]
  have hr_in_map : toG r ∈ J_Q.map embG := by rw [← hvert]; exact hrQ
  obtain ⟨n, t, hrt, hevt⟩ := hmem_van (toG r) hr_in_map
  have hrt' : toG (r * X0 ^ n) = toG t := by rw [map_mul]; exact hrt
  obtain ⟨⟨_, m, rfl⟩, hmul_eq⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers X0) G).mp hrt'
  have hev_prod : evJQ (X0 ^ m * (r * X0 ^ n)) = 0 := by
    rw [hmul_eq, map_mul, hevt, mul_zero]
  rw [map_mul, map_mul, map_pow, map_pow, hevJQ_X0] at hev_prod
  have hevJQ_r0 : evJQ r = 0 := by
    have h1 := (mul_eq_zero.mp hev_prod).resolve_left (pow_ne_zero m Polynomial.X_ne_zero)
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero n Polynomial.X_ne_zero)
  let ι_base : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
    Φ_YU.symm.toAlgHom.comp (MvPolynomial.rename Sum.inl)
  have hevJQ_bwd : ∀ x : MvPolynomial (Fin (d + 1)) ℂ, evJQ (bwdBaseV x) =
      Polynomial.map ((Ideal.Quotient.mk J_Q).comp ι_base.toRingHom) (MvPolynomial.finSuccEquiv ℂ d x) := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C c =>
      have h1 : bwdBaseV (MvPolynomial.C c) = emb (MvPolynomial.C c) := by
        dsimp only [bwdBaseV]; rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
      rw [h1, hevJQ_emb]
      have h2 : MvPolynomial.finSuccEquiv ℂ d (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
        AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℂ d) c
      rw [h2, Polynomial.map_C]
      congr 1
      change Ideal.Quotient.mk J_Q (MvPolynomial.C c) =
        Ideal.Quotient.mk J_Q (Φ_YU.symm (MvPolynomial.rename Sum.inl (MvPolynomial.C c)))
      rw [MvPolynomial.rename_C]
      have hΦc : Φ_YU.symm (MvPolynomial.C c) = MvPolynomial.C c := by
        change Φ_YU.symm (algebraMap ℂ _ c) = algebraMap ℂ _ c; exact AlgEquiv.commutes Φ_YU.symm c
      rw [hΦc]
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p idx hp =>
      rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp]
      congr 1
      refine Fin.cases ?_ (fun j => ?_) idx
      · have h1 : bwdBaseV (MvPolynomial.X 0) = X0 := by dsimp only [bwdBaseV]; rw [MvPolynomial.aeval_X]; rfl
        rw [h1, hevJQ_X0, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
      · have h1 : bwdBaseV (MvPolynomial.X j.succ) = emb (ι_base (MvPolynomial.X j)) := by
          dsimp only [bwdBaseV, ι_base]; rw [MvPolynomial.aeval_X]; simp
        rw [h1, hevJQ_emb, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]; rfl
  rw [hr_eq, hevJQ_bwd] at hevJQ_r0
  apply hbPoly_ne
  apply Polynomial.ext; intro n
  rw [Polynomial.coeff_zero]
  have hcoeff0 : (Polynomial.map ((Ideal.Quotient.mk J_Q).comp ι_base.toRingHom) bPoly).coeff n = 0 := by
    rw [hevJQ_r0]; rfl
  rw [Polynomial.coeff_map] at hcoeff0
  exact hinj_base (bPoly.coeff n) (Ideal.Quotient.eq_zero_iff_mem.mp hcoeff0)

/-- Per-prime check for `slice_bezout_vertical_core`. -/
private lemma vertical_prime_pushforward {k d : ℕ}
    (L_forms : Fin d → (Fin k → ℂ))
    (Φ_YU : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d ⊕ Fin (k - d)) ℂ)
    (hΦ_symm : ∀ j : Fin d,
      Φ_YU.symm (MvPolynomial.X (Sum.inl j)) = ∑ i : Fin k, MvPolynomial.C (L_forms j i) * MvPolynomial.X i)
    (Φ_V : MvPolynomial (Fin (k + 1)) ℂ ≃+* MvPolynomial (Fin (k - d)) (MvPolynomial (Fin (d + 1)) ℂ))
    (hΦV_base : ∀ b : MvPolynomial (Fin d) ℂ,
      Φ_V (MvPolynomial.rename Fin.succ (Φ_YU.symm (MvPolynomial.rename Sum.inl b))) =
        MvPolynomial.C (MvPolynomial.rename Fin.succ b))
    (hΦV_inr : ∀ t : Fin (k - d),
      Φ_V (MvPolynomial.rename Fin.succ (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))) = MvPolynomial.X t)
    (I_R : Ideal (MvPolynomial (Fin (k + 1)) ℂ))
    (Q : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
    [Q.IsPrime]
    (hQ_min : Q ∈ (I_R.map (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _)).minimalPrimes)
    (hdisj :
      let R := MvPolynomial (Fin (k + 1)) ℂ
      let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
      let S_R : Submonoid R := ((nonZeroDivisors (MvPolynomial (Fin (d + 1)) ℂ)).map
        (MvPolynomial.C (σ := Fin (k - d)))).comap Φ_V.toRingHom
      Disjoint (S_R : Set R) ((Q.comap toG : Ideal R) : Set R))
    (htb :
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      letI : (Q.comap embG).IsPrime := Ideal.IsPrime.comap embG
      IsTranscendenceBasis ℂ (fun j : Fin d => evalLinForm (Q.comap embG) (L_forms j))) :
    let R := MvPolynomial (Fin (k + 1)) ℂ
    let BaseV := MvPolynomial (Fin (d + 1)) ℂ
    let F_V := FractionRing BaseV
    let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
    let toF : R →+* MvPolynomial (Fin (k - d)) F_V :=
      (MvPolynomial.map (algebraMap BaseV F_V)).comp Φ_V.toRingHom
    let QF := (Q.comap toG).map toF
    QF.IsMaximal ∧
    QF ∈ (I_R.map toF).minimalPrimes ∧
    Module.Finite F_V (MvPolynomial (Fin (k - d)) F_V ⧸ QF) ∧
    QF.comap toF = Q.comap toG ∧
    (Q.comap toG).map toG = Q ∧
    (∀ (_ : QF.IsPrime),
      Module.length (Localization.AtPrime QF)
        (LocalizedModule QF.primeCompl (MvPolynomial (Fin (k - d)) F_V ⧸ I_R.map toF)) =
      Module.length (Localization.AtPrime Q)
        (LocalizedModule Q.primeCompl (Localization (Submonoid.powers (MvPolynomial.X 0 : R)) ⧸ I_R.map toG))) := by
  classical
  intro R BaseV F_V toG toF QF
  let a := k - d
  let X0 : R := MvPolynomial.X 0
  let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
  let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers X0) := toG.comp emb.toRingHom
  let mapF : MvPolynomial (Fin a) BaseV →+* MvPolynomial (Fin a) F_V :=
    MvPolynomial.map (algebraMap BaseV F_V)
  letI : Algebra R (MvPolynomial (Fin a) F_V) := toF.toAlgebra
  let S_R : Submonoid R := ((nonZeroDivisors BaseV).map (MvPolynomial.C (σ := Fin a))).comap Φ_V.toRingHom
  haveI hloc_R : IsLocalization S_R (MvPolynomial (Fin a) F_V) := isLocalization_comap_equiv Φ_V
  obtain ⟨hP_prime, _, hP_mapQ, hP_min, hlen_PR⟩ :=
    pullback_minimal_prime_and_length (Submonoid.powers X0) I_R Q hQ_min
  haveI : (Q.comap toG).IsPrime := hP_prime
  obtain ⟨hQF_prime, hQF_comap, hQF_min_imp, hlen_QF⟩ :=
    length_eq_of_isLocalization (S := MvPolynomial (Fin a) F_V) S_R I_R (Q.comap toG) hdisj
  haveI : QF.IsPrime := hQF_prime
  let J_Q := Q.comap embG
  haveI : J_Q.IsPrime := Ideal.IsPrime.comap embG
  obtain ⟨_, halg_base⟩ := base_inj_and_alg_of_transcendenceBasis J_Q L_forms Φ_YU hΦ_symm htb
  have halg_gens : ∀ t : Fin a, IsAlgebraic F_V (Ideal.Quotient.mk QF (MvPolynomial.X t)) := by
    intro t
    obtain ⟨poly, hpoly_ne, hpoly_mem⟩ := halg_base (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))
    let baseToF : MvPolynomial (Fin d) ℂ →+* F_V :=
      (algebraMap BaseV F_V).comp (MvPolynomial.rename Fin.succ).toRingHom
    have hbaseToF_inj : Function.Injective baseToF :=
      (IsFractionRing.injective BaseV F_V).comp (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective d))
    let polyF : Polynomial F_V := Polynomial.map baseToF poly
    have hpolyF_ne : polyF ≠ 0 := by
      intro h0
      apply hpoly_ne
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_zero]
      have hc : polyF.coeff n = 0 := by rw [h0]; rfl
      rw [Polynomial.coeff_map] at hc
      exact hbaseToF_inj (by simpa using hc)
    refine ⟨polyF, hpolyF_ne, ?_⟩
    have hmem_QF : toF (emb (Polynomial.eval₂ (Φ_YU.symm.toAlgHom.comp (MvPolynomial.rename Sum.inl)).toRingHom
        (Φ_YU.symm (MvPolynomial.X (Sum.inr t))) poly)) ∈ QF :=
      Ideal.mem_map_of_mem toF hpoly_mem
    have heval_eq : Ideal.Quotient.mk QF
        (toF (emb (Polynomial.eval₂ (Φ_YU.symm.toAlgHom.comp (MvPolynomial.rename Sum.inl)).toRingHom
          (Φ_YU.symm (MvPolynomial.X (Sum.inr t))) poly))) =
        Polynomial.aeval (Ideal.Quotient.mk QF (MvPolynomial.X t)) polyF := by
      let gHom : MvPolynomial (Fin k) ℂ →+* (MvPolynomial (Fin a) F_V ⧸ QF) :=
        (Ideal.Quotient.mk QF).comp (toF.comp emb.toRingHom)
      change gHom (Polynomial.eval₂ _ _ poly) = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂ poly _ gHom]
      congr 1
      · refine RingHom.ext fun b => ?_
        change Ideal.Quotient.mk QF (mapF (Φ_V (emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b))))) =
          Ideal.Quotient.mk QF (MvPolynomial.C (baseToF b))
        rw [hΦV_base b]
        change Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseV F_V) (MvPolynomial.C _)) = _
        rw [MvPolynomial.map_C]; rfl
      · change Ideal.Quotient.mk QF (mapF (Φ_V (emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))))) = _
        rw [hΦV_inr t]
        change Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseV F_V) (MvPolynomial.X t)) = _
        rw [MvPolynomial.map_X]
    rw [← heval_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem_QF
  obtain ⟨hQF_max, hQF_fin⟩ := isMaximal_and_finite_of_algebraic_gens QF halg_gens
  exact ⟨hQF_max, hQF_min_imp hP_min, hQF_fin, hQF_comap, hP_mapQ, fun _ =>
    hlen_QF.symm.trans hlen_PR⟩

/-- Vertical linear-slicing Bézout bound in `ℂ[X, X⁻¹, u, y₁, …, y_{k-1}]` (variable `0` is `X`,
variables `i.succ` are `u, y₁, …, y_{k-1}`). -/
lemma slice_bezout_vertical_core {k w K L : ℕ} (hw1 : 1 ≤ w) (hwk : w ≤ k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (gens : Finset (MvPolynomial (Fin (k + 1)) ℂ))
    (hdeg : ∀ g ∈ gens, ∀ s ∈ g.support, (∑ i : Fin k, s i.succ) ≤ K)
    (I : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
    (hI : I = Ideal.span ((algebraMap (MvPolynomial (Fin (k + 1)) ℂ)
      (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))) :
      MvPolynomial (Fin (k + 1)) ℂ → _) '' (gens : Set (MvPolynomial (Fin (k + 1)) ℂ))))
    (primes : Finset (Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)))))
    (hprime : ∀ Q ∈ primes, Q.IsPrime)
    (hmin : ∀ Q ∈ primes, Q ∈ I.minimalPrimes)
    (hvert : ∀ Q ∈ primes,
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      Q = (Q.comap embG).map embG)
    (hdimYU : ∀ Q ∈ primes,
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ Q.comap embG) = (((w - 1 : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hlen : L = 1 ∨ ∀ (Q : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
      (hQ : Q ∈ primes),
      letI : Q.IsPrime := hprime Q hQ
      (L : ℕ∞) ≤ Module.length (Localization.AtPrime Q)
        (LocalizedModule Q.primeCompl (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) ⧸ I))) :
    (primes.card : ℝ) * (L : ℝ) ≤ (K : ℝ) ^ (k - w + 1) := by
  classical
  let R := MvPolynomial (Fin (k + 1)) ℂ
  let X0 : R := MvPolynomial.X 0
  let G := Localization (Submonoid.powers X0)
  let toG : R →+* G := algebraMap R G
  let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
  let embG : MvPolynomial (Fin k) ℂ →+* G := toG.comp emb.toRingHom
  let d := w - 1
  let a := k - d
  have ha_eq : a = k - w + 1 := by omega
  let primesYU : Finset (Ideal (MvPolynomial (Fin k) ℂ)) := primes.image (fun Q => Q.comap embG)
  have hprimeYU : ∀ J ∈ primesYU, J.IsPrime := by
    intro J hJ; rcases Finset.mem_image.mp hJ with ⟨Q, hQ, rfl⟩
    haveI : Q.IsPrime := hprime Q hQ; exact Ideal.IsPrime.comap embG
  have hdimYU' : ∀ J ∈ primesYU, ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ J) = ((d : ℕ∞) : WithBot ℕ∞) := by
    intro J hJ; rcases Finset.mem_image.mp hJ with ⟨Q, hQ, rfl⟩; exact hdimYU Q hQ
  obtain ⟨L_forms, hL_li, hL_tb⟩ := exists_generic_linear_forms (k := k) (d := d) (by omega)
    primesYU hprimeYU hdimYU'
  obtain ⟨Φ_YU, hΦ_symm, hΦ_deg⟩ := linear_change_vars_equiv (by omega : d ≤ k) L_forms hL_li
  obtain ⟨Φ_V, hbwdBaseV_eq, hΦV_base, hΦV_inr, hΦV_deg⟩ := vertical_ring_equiv Φ_YU hΦ_deg
  let BaseV := MvPolynomial (Fin (d + 1)) ℂ
  let F_V := FractionRing BaseV
  haveI : CharZero F_V := ⟨fun m n h =>
    Nat.cast_injective (R := ℂ) ((algebraMap ℂ F_V).injective (by simpa using h))⟩
  let mapF : MvPolynomial (Fin a) BaseV →+* MvPolynomial (Fin a) F_V :=
    MvPolynomial.map (algebraMap BaseV F_V)
  let toF : R →+* MvPolynomial (Fin a) F_V := mapF.comp Φ_V.toRingHom
  let I_R : Ideal R := Ideal.span (gens : Set R)
  have hI_map : I_R.map toG = I := by rw [hI, Ideal.map_span]
  let eGens : Fin gens.card ≃ gens := gens.equivFin.symm
  let gF : Fin gens.card → MvPolynomial (Fin a) F_V := fun idx => toF (eGens idx).1
  have hI_F : I_R.map toF = Ideal.span (Set.range gF) := by
    rw [Ideal.map_span]
    congr 1; ext x
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_range, gF]
    exact ⟨fun ⟨g, hg, hgx⟩ => ⟨eGens.symm ⟨g, hg⟩, by simpa using hgx⟩,
      fun ⟨idx, hgx⟩ => ⟨(eGens idx).1, (eGens idx).2, hgx⟩⟩
  have hgF_deg : ∀ idx : Fin gens.card, (gF idx).totalDegree ≤ K := fun idx => by
    have hle : (mapF (Φ_V (eGens idx).1)).totalDegree ≤ (Φ_V (eGens idx).1).totalDegree := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro s hs
      exact Finset.le_sup (f := fun s : Fin a →₀ ℕ => s.sum fun _ e => e)
        (MvPolynomial.support_map_subset _ _ hs)
    exact le_trans hle (hΦV_deg K (eGens idx).1 (hdeg (eGens idx).1 (eGens idx).2))
  let mapQ : Ideal G → Ideal (MvPolynomial (Fin a) F_V) := fun Q => (Q.comap toG).map toF
  have hQ_push : ∀ (Q : Ideal G) (hQ : Q ∈ primes),
      letI : Q.IsPrime := hprime Q hQ
      (mapQ Q).IsMaximal ∧
      mapQ Q ∈ (I_R.map toF).minimalPrimes ∧
      Module.Finite F_V (MvPolynomial (Fin a) F_V ⧸ mapQ Q) ∧
      (mapQ Q).comap toF = Q.comap toG ∧
      (Q.comap toG).map toG = Q ∧
      (∀ (_ : (mapQ Q).IsPrime),
        Module.length (Localization.AtPrime (mapQ Q))
          (LocalizedModule (mapQ Q).primeCompl (MvPolynomial (Fin a) F_V ⧸ I_R.map toF)) =
        Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (G ⧸ I_R.map toG))) := by
    intro Q hQ
    haveI : Q.IsPrime := hprime Q hQ
    have hdisj := vertical_disjoint_base L_forms Φ_YU hΦ_symm Φ_V hbwdBaseV_eq Q (hvert Q hQ)
      (hL_tb (Q.comap embG) (Finset.mem_image_of_mem _ hQ))
    exact vertical_prime_pushforward L_forms Φ_YU hΦ_symm Φ_V hΦV_base hΦV_inr I_R Q
      (hI_map.symm ▸ hmin Q hQ) hdisj (hL_tb (Q.comap embG) (Finset.mem_image_of_mem _ hQ))
  let primesF : Finset (Ideal (MvPolynomial (Fin a) F_V)) := primes.image mapQ
  have hcard_eq : primesF.card = primes.card :=
    Finset.card_image_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ heq => by
      have h1 := hQ_push Q₁ hQ₁
      have h2 := hQ_push Q₂ hQ₂
      have hP : Q₁.comap toG = Q₂.comap toG := by rw [← h1.2.2.2.1, heq, h2.2.2.2.1]
      rw [← h1.2.2.2.2.1, hP, h2.2.2.2.2.1]
  have hmaxF : ∀ Qf ∈ primesF, Qf.IsMaximal := by
    intro Qf hQf; rcases Finset.mem_image.mp hQf with ⟨Q, hQ, rfl⟩; exact (hQ_push Q hQ).1
  have hminF : ∀ Qf ∈ primesF, Qf ∈ (Ideal.span (Set.range gF)).minimalPrimes := by
    intro Qf hQf; rcases Finset.mem_image.mp hQf with ⟨Q, hQ, rfl⟩
    rw [← hI_F]; exact (hQ_push Q hQ).2.1
  have hfinF : ∀ Qf ∈ primesF, Module.Finite F_V (MvPolynomial (Fin a) F_V ⧸ Qf) := by
    intro Qf hQf; rcases Finset.mem_image.mp hQf with ⟨Q, hQ, rfl⟩; exact (hQ_push Q hQ).2.2.1
  have hbez := bezout_over_field_of_maximal_primes (F := F_V) (a := a) (d := K) hK gF hgF_deg
    primesF hmaxF hminF hfinF
  have hsum_ge : ((primes.card * L : ℕ) : ℕ∞) ≤
      ∑ Qf : primesF,
        letI : Qf.1.IsPrime := (hmaxF Qf.1 Qf.2).isPrime
        Module.length (Localization.AtPrime Qf.1)
          (LocalizedModule Qf.1.primeCompl (MvPolynomial (Fin a) F_V ⧸ Ideal.span (Set.range gF))) := by
    have hcard_L : ((primes.card * L : ℕ) : ℕ∞) = ∑ _Qf : primesF, (L : ℕ∞) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard_eq, nsmul_eq_mul, Nat.cast_mul]
    rw [hcard_L]
    refine Finset.sum_le_sum fun Qf _ => ?_
    rcases Finset.mem_image.mp Qf.2 with ⟨Q, hQ, hQf_eq⟩
    haveI : Q.IsPrime := hprime Q hQ
    haveI : (mapQ Q).IsPrime := (hQ_push Q hQ).1.isPrime
    have hlen_eq := (hQ_push Q hQ).2.2.2.2.2 inferInstance
    rw [hI_F, hI_map] at hlen_eq
    have hge : (L : ℕ∞) ≤ Module.length (Localization.AtPrime (mapQ Q))
        (LocalizedModule (mapQ Q).primeCompl (MvPolynomial (Fin a) F_V ⧸ Ideal.span (Set.range gF))) := by
      rw [hlen_eq]
      rcases hlen with rfl | hlen_all
      · rw [Nat.cast_one]; exact length_ge_one_of_le_prime I Q (hmin Q hQ).1.2
      · exact hlen_all Q hQ
    cases Qf with
    | mk qf hqf =>
      dsimp only at hQf_eq ⊢
      subst hQf_eq
      exact hge
  have hnat_enat : ((primes.card * L : ℕ) : ℕ∞) ≤ ((K ^ a : ℕ) : ℕ∞) :=
    le_trans hsum_ge (by simpa using hbez)
  have hnat : primes.card * L ≤ K ^ a := by exact_mod_cast hnat_enat
  rw [ha_eq] at hnat
  have hR : ((primes.card * L : ℕ) : ℝ) ≤ ((K ^ (k - w + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [Nat.cast_mul, Nat.cast_pow] using hR

/-- If `T` is an integral `F`-algebra which is a field (as an `IsField`), and `x : A` is a root
of `Polynomial.map f p₀` (which is nonzero via `∃ n, f (p₀.coeff n) ≠ 0`), then `x` is algebraic over `F`. -/
private lemma isAlgebraic_of_nonzero_poly_over_integral_subalgebra {F R₀ A : Type*}
    [Field F] [CommRing R₀] [CommRing A] [Algebra F A]
    (S : Subalgebra F A) [Algebra.IsIntegral F S] (hS_field : IsField S)
    (g : R₀ →+* A) (hg_mem : ∀ r, g r ∈ S) (x : A) (p₀ : Polynomial R₀)
    (hp_ne : ∃ n, g (p₀.coeff n) ≠ 0)
    (hp_root : Polynomial.eval₂ g x p₀ = 0) :
    IsAlgebraic F x := by
  letI : Algebra S A := S.val.toRingHom.toAlgebra
  haveI : IsScalarTower F S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Nontrivial S := ⟨hS_field.exists_pair_ne⟩
  let f : R₀ →+* S :=
    { toFun := fun r => ⟨g r, hg_mem r⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g a b)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g a b) }
  let p : Polynomial S := Polynomial.map f p₀
  have hp_ne' : p ≠ 0 := by
    rcases hp_ne with ⟨n, hn⟩
    intro h0
    apply hn
    have hc : p.coeff n = 0 := by rw [h0]; rfl
    rw [Polynomial.coeff_map] at hc
    exact congrArg Subtype.val hc
  have hp_root' : Polynomial.eval₂ (algebraMap S A) x p = 0 := by
    dsimp only [p]
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap S A).comp f = g := RingHom.ext fun _ => rfl
    rw [hcomp]
    exact hp_root
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne'
  obtain ⟨c_inv, hc_inv⟩ := hS_field.mul_inv_cancel hlc_ne
  let monicPoly : Polynomial S := Polynomial.C c_inv * p
  have hmonic : monicPoly.Monic := by
    have hcoeff_top : monicPoly.coeff p.natDegree = 1 := by
      dsimp only [monicPoly]; rw [Polynomial.coeff_C_mul, mul_comm]; exact hc_inv
    have hcoeff_gt : ∀ n, p.natDegree < n → monicPoly.coeff n = 0 := fun n hn => by
      dsimp only [monicPoly]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hn, mul_zero]
    have hdeg : monicPoly.natDegree = p.natDegree :=
      le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_top]
  have hroot_monic : Polynomial.eval₂ (algebraMap S A) x monicPoly = 0 := by
    dsimp only [monicPoly]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hp_root', mul_zero]
  have hint_S : IsIntegral S x := ⟨monicPoly, hmonic, hroot_monic⟩
  exact (isIntegral_trans (R := F) (A := S) (B := A) (x := x) hint_S).isAlgebraic

/-- Helper for horizontal case: for a non-vertical prime `Q`, the `X`-coordinate `mk (mapQ Q) (X 0)`
is algebraic over `F_H` once the `Z_t` coordinates `mk (mapQ Q) (X t.succ)` are algebraic over `F_H`. -/
private lemma horizontal_X0_algebraic {k w : ℕ}
    (Φ_YU : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin w ⊕ Fin (k - w)) ℂ)
    (Φ_H : MvPolynomial (Fin (k + 1)) ℂ ≃+* MvPolynomial (Fin (k - w + 1)) (MvPolynomial (Fin w) ℂ))
    (hΦH_X0 : Φ_H (MvPolynomial.X 0) = MvPolynomial.X 0)
    (hΦH_emb : ∀ q : MvPolynomial (Fin k) ℂ,
      Φ_H (MvPolynomial.rename Fin.succ q) = liftBaseHDef w (k - w) (Φ_YU q))
    (Q : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
    [Q.IsPrime]
    (hnvert :
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      Q ≠ (Q.comap embG).map embG)
    (hQF_comap :
      let R := MvPolynomial (Fin (k + 1)) ℂ
      let BaseH := MvPolynomial (Fin w) ℂ
      let F_H := FractionRing BaseH
      let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
      let toF : R →+* MvPolynomial (Fin (k - w + 1)) F_H :=
        (MvPolynomial.map (algebraMap BaseH F_H)).comp Φ_H.toRingHom
      ((Q.comap toG).map toF).comap toF = Q.comap toG)
    (hQF_prime :
      let R := MvPolynomial (Fin (k + 1)) ℂ
      let BaseH := MvPolynomial (Fin w) ℂ
      let F_H := FractionRing BaseH
      let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
      let toF : R →+* MvPolynomial (Fin (k - w + 1)) F_H :=
        (MvPolynomial.map (algebraMap BaseH F_H)).comp Φ_H.toRingHom
      ((Q.comap toG).map toF).IsPrime)
    (halg_succ :
      let R := MvPolynomial (Fin (k + 1)) ℂ
      let BaseH := MvPolynomial (Fin w) ℂ
      let F_H := FractionRing BaseH
      let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
      let toF : R →+* MvPolynomial (Fin (k - w + 1)) F_H :=
        (MvPolynomial.map (algebraMap BaseH F_H)).comp Φ_H.toRingHom
      ∀ t : Fin (k - w), IsAlgebraic F_H (Ideal.Quotient.mk ((Q.comap toG).map toF) (MvPolynomial.X t.succ))) :
    let R := MvPolynomial (Fin (k + 1)) ℂ
    let BaseH := MvPolynomial (Fin w) ℂ
    let F_H := FractionRing BaseH
    let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
    let toF : R →+* MvPolynomial (Fin (k - w + 1)) F_H :=
      (MvPolynomial.map (algebraMap BaseH F_H)).comp Φ_H.toRingHom
    IsAlgebraic F_H (Ideal.Quotient.mk ((Q.comap toG).map toF) (MvPolynomial.X 0)) := by
  classical
  intro R BaseH F_H toG toF
  let l := k - w
  let X0 : R := MvPolynomial.X 0
  let G := Localization (Submonoid.powers X0)
  let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
  let embG : MvPolynomial (Fin k) ℂ →+* G := toG.comp emb.toRingHom
  let J_Q := Q.comap embG
  let mapF : MvPolynomial (Fin (l + 1)) BaseH →+* MvPolynomial (Fin (l + 1)) F_H :=
    MvPolynomial.map (algebraMap BaseH F_H)
  let QF : Ideal (MvPolynomial (Fin (l + 1)) F_H) := (Q.comap toG).map toF
  haveI : QF.IsPrime := hQF_prime
  let A := MvPolynomial (Fin (l + 1)) F_H ⧸ QF
  haveI : IsDomain A := Ideal.Quotient.isDomain QF
  let S_z : Subalgebra F_H A :=
    Algebra.adjoin F_H (Set.range fun t : Fin l => Ideal.Quotient.mk QF (MvPolynomial.X t.succ))
  haveI hSz_int : Algebra.IsIntegral F_H S_z := by
    rw [Algebra.isIntegral_def]
    intro ⟨x, hx⟩
    have hmem_int : x ∈ integralClosure F_H A := by
      have hle : S_z ≤ integralClosure F_H A := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨t, rfl⟩
        exact (halg_succ t).isIntegral
      exact hle hx
    obtain ⟨p, hp_mon, hp_eval⟩ := hmem_int
    refine ⟨p, hp_mon, ?_⟩
    apply Subtype.ext
    simpa [Polynomial.eval₂_eq_sum_range] using hp_eval
  have hSz_field : IsField S_z :=
    (Algebra.IsIntegral.isField_iff_isField (R := F_H) (S := S_z)
      (algebraMap F_H S_z).injective).mp (Field.toIsField F_H)
  let liftBaseH : MvPolynomial (Fin w ⊕ Fin l) ℂ →ₐ[ℂ] MvPolynomial (Fin (l + 1)) BaseH :=
    liftBaseHDef w l
  have hemb_in_Sz : ∀ q : MvPolynomial (Fin k) ℂ,
      Ideal.Quotient.mk QF (toF (emb q)) ∈ S_z := by
    intro q
    change Ideal.Quotient.mk QF (mapF (Φ_H (emb q))) ∈ S_z
    rw [hΦH_emb q]
    suffices h : ∀ r : MvPolynomial (Fin w ⊕ Fin l) ℂ,
        Ideal.Quotient.mk QF (mapF (liftBaseH r)) ∈ S_z by
      exact h (Φ_YU q)
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have h1 : liftBaseH (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        dsimp only [liftBaseH, liftBaseHDef]
        rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ BaseH (MvPolynomial (Fin (l + 1)) BaseH),
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      rw [h1]
      change Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseH F_H) (MvPolynomial.C (MvPolynomial.C c))) ∈ S_z
      rw [MvPolynomial.map_C]
      exact Subalgebra.algebraMap_mem S_z _
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, map_add]; exact S_z.add_mem hp₁ hp₂
    | mul_X p z hp =>
      rw [map_mul, map_mul, map_mul]
      refine S_z.mul_mem hp ?_
      rcases z with j | t
      · have h1 : liftBaseH (MvPolynomial.X (Sum.inl j)) = MvPolynomial.C (MvPolynomial.X j) := by
          dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X]
        rw [h1]
        change Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseH F_H) (MvPolynomial.C (MvPolynomial.X j))) ∈ S_z
        rw [MvPolynomial.map_C]
        exact Subalgebra.algebraMap_mem S_z _
      · have h1 : liftBaseH (MvPolynomial.X (Sum.inr t)) = MvPolynomial.X t.succ := by
          dsimp only [liftBaseH, liftBaseHDef]; rw [MvPolynomial.aeval_X]
        rw [h1]
        change Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseH F_H) (MvPolynomial.X t.succ)) ∈ S_z
        rw [MvPolynomial.map_X]
        exact Algebra.subset_adjoin ⟨t, rfl⟩
  have hex_p : ∃ p : R, toG p ∈ Q ∧ toG p ∉ J_Q.map embG := by
    have hlt : J_Q.map embG < Q :=
      lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr le_rfl) hnvert.symm
    obtain ⟨z, hzQ, hz_not⟩ := SetLike.exists_of_lt hlt
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hzp⟩ := IsLocalization.surj (Submonoid.powers X0) z
    refine ⟨p, ?_, ?_⟩
    · rw [← hzp]; exact Q.mul_mem_right _ hzQ
    · intro hmem
      apply hz_not
      have hu : IsUnit (toG (X0 ^ n)) :=
        IsLocalization.map_units (M := Submonoid.powers X0) G ⟨X0 ^ n, n, rfl⟩
      rcases hu with ⟨u, hu⟩
      have hzu : z * (u : G) ∈ J_Q.map embG := by rwa [hu, hzp]
      have hz' : z = (z * (u : G)) * ((u⁻¹ : Gˣ) : G) := by simp [mul_assoc]
      rw [hz']; exact (J_Q.map embG).mul_mem_right _ hzu
  obtain ⟨p, hpQ, hp_not⟩ := hex_p
  let pPoly : Polynomial (MvPolynomial (Fin k) ℂ) := MvPolynomial.finSuccEquiv ℂ k p
  have hp_eval : ∀ r : R, Polynomial.eval₂ emb.toRingHom X0 (MvPolynomial.finSuccEquiv ℂ k r) = r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have h1 : MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
        AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℂ k) c
      rw [h1, Polynomial.eval₂_C]
      exact MvPolynomial.rename_C Fin.succ c
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, Polynomial.eval₂_add, hp₁, hp₂]
    | mul_X p₁ idx hp₁ =>
      rw [map_mul, Polynomial.eval₂_mul, hp₁]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) idx
      · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂_X]
      · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_C]
        exact MvPolynomial.rename_X Fin.succ i
  let gA : MvPolynomial (Fin k) ℂ →+* A := (Ideal.Quotient.mk QF).comp (toF.comp emb.toRingHom)
  refine isAlgebraic_of_nonzero_poly_over_integral_subalgebra S_z hSz_field gA hemb_in_Sz
    (Ideal.Quotient.mk QF (MvPolynomial.X 0)) pPoly ?_ ?_
  · by_contra hall
    push Not at hall
    apply hp_not
    have hcoeff_J : ∀ n : ℕ, pPoly.coeff n ∈ J_Q := by
      intro n
      have hmk0 : Ideal.Quotient.mk QF (toF (emb (pPoly.coeff n))) = 0 := hall n
      have hmem_QF : toF (emb (pPoly.coeff n)) ∈ QF := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      have hmem_PQ : emb (pPoly.coeff n) ∈ Q.comap toG := by rw [← hQF_comap]; exact hmem_QF
      exact hmem_PQ
    rw [← hp_eval p, Polynomial.eval₂_eq_sum_range, map_sum]
    refine (J_Q.map embG).sum_mem fun n _ => ?_
    rw [map_mul]
    exact (J_Q.map embG).mul_mem_right _ (Ideal.mem_map_of_mem embG (hcoeff_J n))
  · have heq : Polynomial.eval₂ gA (Ideal.Quotient.mk QF (MvPolynomial.X 0)) pPoly =
        Ideal.Quotient.mk QF (toF p) := by
      conv_rhs => rw [← hp_eval p]
      change Polynomial.eval₂ gA _ pPoly =
        ((Ideal.Quotient.mk QF).comp toF) (Polynomial.eval₂ emb.toRingHom X0 pPoly)
      rw [Polynomial.hom_eval₂ pPoly emb.toRingHom ((Ideal.Quotient.mk QF).comp toF) X0]
      congr 1
      change Ideal.Quotient.mk QF (MvPolynomial.X 0) = Ideal.Quotient.mk QF (mapF (Φ_H X0))
      rw [hΦH_X0]
      change Ideal.Quotient.mk QF (MvPolynomial.X 0) =
        Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseH F_H) (MvPolynomial.X 0))
      rw [MvPolynomial.map_X]
    rw [heq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem toF hpQ

/-- Per-prime check for `slice_bezout_horizontal_core`. -/
private lemma horizontal_prime_pushforward {k w : ℕ}
    (L_forms : Fin w → (Fin k → ℂ))
    (Φ_YU : MvPolynomial (Fin k) ℂ ≃ₐ[ℂ] MvPolynomial (Fin w ⊕ Fin (k - w)) ℂ)
    (hΦ_symm : ∀ j : Fin w,
      Φ_YU.symm (MvPolynomial.X (Sum.inl j)) = ∑ i : Fin k, MvPolynomial.C (L_forms j i) * MvPolynomial.X i)
    (Φ_H : MvPolynomial (Fin (k + 1)) ℂ ≃+* MvPolynomial (Fin (k - w + 1)) (MvPolynomial (Fin w) ℂ))
    (hΦH_X0 : Φ_H (MvPolynomial.X 0) = MvPolynomial.X 0)
    (hbwdBaseH_eq : ∀ b : MvPolynomial (Fin w) ℂ,
      Φ_H.symm (MvPolynomial.C b) = MvPolynomial.rename Fin.succ (Φ_YU.symm (MvPolynomial.rename Sum.inl b)))
    (hΦH_base : ∀ b : MvPolynomial (Fin w) ℂ,
      Φ_H (MvPolynomial.rename Fin.succ (Φ_YU.symm (MvPolynomial.rename Sum.inl b))) = MvPolynomial.C b)
    (hΦH_inr : ∀ t : Fin (k - w),
      Φ_H (MvPolynomial.rename Fin.succ (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))) = MvPolynomial.X t.succ)
    (hΦH_emb : ∀ q : MvPolynomial (Fin k) ℂ,
      Φ_H (MvPolynomial.rename Fin.succ q) = liftBaseHDef w (k - w) (Φ_YU q))
    (I_R : Ideal (MvPolynomial (Fin (k + 1)) ℂ))
    (Q : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
    [Q.IsPrime]
    (hQ_min : Q ∈ (I_R.map (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _)).minimalPrimes)
    (hnvert :
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      Q ≠ (Q.comap embG).map embG)
    (htb :
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      letI : (Q.comap embG).IsPrime := Ideal.IsPrime.comap embG
      IsTranscendenceBasis ℂ (fun j : Fin w => evalLinForm (Q.comap embG) (L_forms j))) :
    let R := MvPolynomial (Fin (k + 1)) ℂ
    let BaseH := MvPolynomial (Fin w) ℂ
    let F_H := FractionRing BaseH
    let toG : R →+* Localization (Submonoid.powers (MvPolynomial.X 0 : R)) := algebraMap R _
    let toF : R →+* MvPolynomial (Fin (k - w + 1)) F_H :=
      (MvPolynomial.map (algebraMap BaseH F_H)).comp Φ_H.toRingHom
    let QF := (Q.comap toG).map toF
    QF.IsMaximal ∧
    QF ∈ (I_R.map toF).minimalPrimes ∧
    Module.Finite F_H (MvPolynomial (Fin (k - w + 1)) F_H ⧸ QF) ∧
    QF.comap toF = Q.comap toG ∧
    (Q.comap toG).map toG = Q ∧
    (∀ (_ : QF.IsPrime),
      Module.length (Localization.AtPrime QF)
        (LocalizedModule QF.primeCompl (MvPolynomial (Fin (k - w + 1)) F_H ⧸ I_R.map toF)) =
      Module.length (Localization.AtPrime Q)
        (LocalizedModule Q.primeCompl (Localization (Submonoid.powers (MvPolynomial.X 0 : R)) ⧸ I_R.map toG))) := by
  classical
  intro R BaseH F_H toG toF QF
  let l := k - w
  let X0 : R := MvPolynomial.X 0
  let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
  let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers X0) := toG.comp emb.toRingHom
  let mapF : MvPolynomial (Fin (l + 1)) BaseH →+* MvPolynomial (Fin (l + 1)) F_H :=
    MvPolynomial.map (algebraMap BaseH F_H)
  letI : Algebra R (MvPolynomial (Fin (l + 1)) F_H) := toF.toAlgebra
  let S_R : Submonoid R := ((nonZeroDivisors BaseH).map (MvPolynomial.C (σ := Fin (l + 1)))).comap Φ_H.toRingHom
  haveI hloc_R : IsLocalization S_R (MvPolynomial (Fin (l + 1)) F_H) := isLocalization_comap_equiv Φ_H
  let J_Q := Q.comap embG
  haveI : J_Q.IsPrime := Ideal.IsPrime.comap embG
  obtain ⟨hinj_base, halg_base⟩ := base_inj_and_alg_of_transcendenceBasis J_Q L_forms Φ_YU hΦ_symm htb
  have hdisj : Disjoint (S_R : Set R) ((Q.comap toG : Ideal R) : Set R) := by
    rw [Set.disjoint_left]
    rintro r ⟨b, hb_nzd, hrb⟩ hrQ
    have hr_eq : r = emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b)) := by
      rw [← hbwdBaseH_eq b, hrb]; exact (Φ_H.symm_apply_apply r).symm
    rw [hr_eq] at hrQ
    exact mem_nonZeroDivisors_iff_ne_zero.mp hb_nzd (hinj_base b hrQ)
  obtain ⟨hP_prime, _, hP_mapQ, hP_min, hlen_PR⟩ :=
    pullback_minimal_prime_and_length (Submonoid.powers X0) I_R Q hQ_min
  haveI : (Q.comap toG).IsPrime := hP_prime
  obtain ⟨hQF_prime, hQF_comap, hQF_min_imp, hlen_QF⟩ :=
    length_eq_of_isLocalization (S := MvPolynomial (Fin (l + 1)) F_H) S_R I_R (Q.comap toG) hdisj
  haveI : QF.IsPrime := hQF_prime
  have halg_succ : ∀ t : Fin l, IsAlgebraic F_H (Ideal.Quotient.mk QF (MvPolynomial.X t.succ)) := by
    intro t
    obtain ⟨poly, hpoly_ne, hpoly_mem⟩ := halg_base (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))
    let polyF : Polynomial F_H := Polynomial.map (algebraMap BaseH F_H) poly
    have hpolyF_ne : polyF ≠ 0 := by
      intro h0
      apply hpoly_ne
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_zero]
      have hc : polyF.coeff n = 0 := by rw [h0]; rfl
      rw [Polynomial.coeff_map] at hc
      exact IsFractionRing.injective BaseH F_H (by simpa using hc)
    refine ⟨polyF, hpolyF_ne, ?_⟩
    have hmem_QF : toF (emb (Polynomial.eval₂ (Φ_YU.symm.toAlgHom.comp (MvPolynomial.rename Sum.inl)).toRingHom
        (Φ_YU.symm (MvPolynomial.X (Sum.inr t))) poly)) ∈ QF :=
      Ideal.mem_map_of_mem toF hpoly_mem
    have heval_eq : Ideal.Quotient.mk QF
        (toF (emb (Polynomial.eval₂ (Φ_YU.symm.toAlgHom.comp (MvPolynomial.rename Sum.inl)).toRingHom
          (Φ_YU.symm (MvPolynomial.X (Sum.inr t))) poly))) =
        Polynomial.aeval (Ideal.Quotient.mk QF (MvPolynomial.X t.succ)) polyF := by
      let gHom : MvPolynomial (Fin k) ℂ →+* (MvPolynomial (Fin (l + 1)) F_H ⧸ QF) :=
        (Ideal.Quotient.mk QF).comp (toF.comp emb.toRingHom)
      change gHom (Polynomial.eval₂ _ _ poly) = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂ poly _ gHom]
      congr 1
      · refine RingHom.ext fun b => ?_
        change Ideal.Quotient.mk QF (mapF (Φ_H (emb (Φ_YU.symm (MvPolynomial.rename Sum.inl b))))) =
          Ideal.Quotient.mk QF (MvPolynomial.C (algebraMap BaseH F_H b))
        rw [hΦH_base b]
        change Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseH F_H) (MvPolynomial.C b)) = _
        rw [MvPolynomial.map_C]
      · change Ideal.Quotient.mk QF (mapF (Φ_H (emb (Φ_YU.symm (MvPolynomial.X (Sum.inr t)))))) = _
        rw [hΦH_inr t]
        change Ideal.Quotient.mk QF (MvPolynomial.map (algebraMap BaseH F_H) (MvPolynomial.X t.succ)) = _
        rw [MvPolynomial.map_X]
    rw [← heval_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem_QF
  have halg_zero : IsAlgebraic F_H (Ideal.Quotient.mk QF (MvPolynomial.X 0)) :=
    horizontal_X0_algebraic Φ_YU Φ_H hΦH_X0 hΦH_emb Q hnvert hQF_comap hQF_prime halg_succ
  have halg_gens : ∀ idx : Fin (l + 1), IsAlgebraic F_H (Ideal.Quotient.mk QF (MvPolynomial.X idx)) :=
    Fin.cases halg_zero halg_succ
  obtain ⟨hQF_max, hQF_fin⟩ := isMaximal_and_finite_of_algebraic_gens QF halg_gens
  exact ⟨hQF_max, hQF_min_imp hP_min, hQF_fin, hQF_comap, hP_mapQ, fun _ =>
    hlen_QF.symm.trans hlen_PR⟩

/-- Horizontal linear-slicing bidegree Bézout bound in `ℂ[X, X⁻¹, u, y₁, …, y_{k-1}]`
(variable `0` is `X`, variables `i.succ` are `u, y₁, …, y_{k-1}`). -/
lemma slice_bezout_horizontal_core {k w K J L : ℕ} (hwk : w ≤ k)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hL : 1 ≤ L)
    (gens : Finset (MvPolynomial (Fin (k + 1)) ℂ))
    (hdeg_yu : ∀ g ∈ gens, ∀ s ∈ g.support, (∑ i : Fin k, s i.succ) ≤ K)
    (hdeg_x : ∀ g ∈ gens, ∀ s ∈ g.support, s 0 ≤ J - 1)
    (I : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
    (hI : I = Ideal.span ((algebraMap (MvPolynomial (Fin (k + 1)) ℂ)
      (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))) :
      MvPolynomial (Fin (k + 1)) ℂ → _) '' (gens : Set (MvPolynomial (Fin (k + 1)) ℂ))))
    (primes : Finset (Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)))))
    (hprime : ∀ Q ∈ primes, Q.IsPrime)
    (hmin : ∀ Q ∈ primes, Q ∈ I.minimalPrimes)
    (hnvert : ∀ Q ∈ primes,
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      Q ≠ (Q.comap embG).map embG)
    (hdimYU : ∀ Q ∈ primes,
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ Q.comap embG) = ((w : ℕ∞) : WithBot ℕ∞))
    (hlen : ∀ (Q : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
      (hQ : Q ∈ primes),
      letI : Q.IsPrime := hprime Q hQ
      (L : ℕ∞) ≤ Module.length (Localization.AtPrime Q)
        (LocalizedModule Q.primeCompl (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) ⧸ I))) :
    (primes.card : ℝ) * (L : ℝ) ≤ (4 : ℝ) ^ (k - w + 1) * (K : ℝ) ^ (k - w) * (J : ℝ) := by
  classical
  let R := MvPolynomial (Fin (k + 1)) ℂ
  let X0 : R := MvPolynomial.X 0
  let G := Localization (Submonoid.powers X0)
  let toG : R →+* G := algebraMap R G
  let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
  let embG : MvPolynomial (Fin k) ℂ →+* G := toG.comp emb.toRingHom
  let l := k - w
  let primesYU : Finset (Ideal (MvPolynomial (Fin k) ℂ)) := primes.image (fun Q => Q.comap embG)
  have hprimeYU : ∀ J ∈ primesYU, J.IsPrime := by
    intro J hJ; rcases Finset.mem_image.mp hJ with ⟨Q, hQ, rfl⟩
    haveI : Q.IsPrime := hprime Q hQ; exact Ideal.IsPrime.comap embG
  have hdimYU' : ∀ J ∈ primesYU, ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ J) = ((w : ℕ∞) : WithBot ℕ∞) := by
    intro J hJ; rcases Finset.mem_image.mp hJ with ⟨Q, hQ, rfl⟩; exact hdimYU Q hQ
  obtain ⟨L_forms, hL_li, hL_tb⟩ := exists_generic_linear_forms (k := k) (d := w) hwk
    primesYU hprimeYU hdimYU'
  obtain ⟨Φ_YU, hΦ_symm, hΦ_deg⟩ := linear_change_vars_equiv hwk L_forms hL_li
  obtain ⟨Φ_H, hΦH_X0, hbwdBaseH_eq, hΦH_base, hΦH_inr, hΦH_emb, hΦH_bideg⟩ :=
    horizontal_ring_equiv Φ_YU hΦ_deg
  let BaseH := MvPolynomial (Fin w) ℂ
  let F_H := FractionRing BaseH
  haveI : CharZero F_H := ⟨fun m n h =>
    Nat.cast_injective (R := ℂ) ((algebraMap ℂ F_H).injective (by simpa using h))⟩
  let mapF : MvPolynomial (Fin (l + 1)) BaseH →+* MvPolynomial (Fin (l + 1)) F_H :=
    MvPolynomial.map (algebraMap BaseH F_H)
  let toF : R →+* MvPolynomial (Fin (l + 1)) F_H := mapF.comp Φ_H.toRingHom
  let I_R : Ideal R := Ideal.span (gens : Set R)
  have hI_map : I_R.map toG = I := by rw [hI, Ideal.map_span]
  let eGens : Fin gens.card ≃ gens := gens.equivFin.symm
  let gF : Fin gens.card → MvPolynomial (Fin (l + 1)) F_H := fun idx => toF (eGens idx).1
  have hI_F : I_R.map toF = Ideal.span (Set.range gF) := by
    rw [Ideal.map_span]
    congr 1; ext x
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_range, gF]
    exact ⟨fun ⟨g, hg, hgx⟩ => ⟨eGens.symm ⟨g, hg⟩, by simpa using hgx⟩,
      fun ⟨idx, hgx⟩ => ⟨(eGens idx).1, (eGens idx).2, hgx⟩⟩
  have hgF_z : ∀ idx : Fin gens.card, ∀ s ∈ (gF idx).support, (∑ t : Fin l, s t.succ) ≤ K := fun idx s hs =>
    (hΦH_bideg K J (eGens idx).1 (hdeg_yu (eGens idx).1 (eGens idx).2) (hdeg_x (eGens idx).1 (eGens idx).2)
      s (MvPolynomial.support_map_subset _ _ hs)).2
  have hgF_x : ∀ idx : Fin gens.card, ∀ s ∈ (gF idx).support, s 0 ≤ J - 1 := fun idx s hs =>
    (hΦH_bideg K J (eGens idx).1 (hdeg_yu (eGens idx).1 (eGens idx).2) (hdeg_x (eGens idx).1 (eGens idx).2)
      s (MvPolynomial.support_map_subset _ _ hs)).1
  let mapQ : Ideal G → Ideal (MvPolynomial (Fin (l + 1)) F_H) := fun Q => (Q.comap toG).map toF
  have hQ_push : ∀ (Q : Ideal G) (hQ : Q ∈ primes),
      letI : Q.IsPrime := hprime Q hQ
      (mapQ Q).IsMaximal ∧
      mapQ Q ∈ (I_R.map toF).minimalPrimes ∧
      Module.Finite F_H (MvPolynomial (Fin (l + 1)) F_H ⧸ mapQ Q) ∧
      (mapQ Q).comap toF = Q.comap toG ∧
      (Q.comap toG).map toG = Q ∧
      (∀ (_ : (mapQ Q).IsPrime),
        Module.length (Localization.AtPrime (mapQ Q))
          (LocalizedModule (mapQ Q).primeCompl (MvPolynomial (Fin (l + 1)) F_H ⧸ I_R.map toF)) =
        Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (G ⧸ I_R.map toG))) := by
    intro Q hQ
    haveI : Q.IsPrime := hprime Q hQ
    exact horizontal_prime_pushforward L_forms Φ_YU hΦ_symm Φ_H hΦH_X0 hbwdBaseH_eq hΦH_base
      hΦH_inr hΦH_emb I_R Q (hI_map.symm ▸ hmin Q hQ) (hnvert Q hQ)
      (hL_tb (Q.comap embG) (Finset.mem_image_of_mem _ hQ))
  let primesF : Finset (Ideal (MvPolynomial (Fin (l + 1)) F_H)) := primes.image mapQ
  have hcard_eq : primesF.card = primes.card :=
    Finset.card_image_iff.mpr fun Q₁ hQ₁ Q₂ hQ₂ heq => by
      have h1 := hQ_push Q₁ hQ₁
      have h2 := hQ_push Q₂ hQ₂
      have hP : Q₁.comap toG = Q₂.comap toG := by rw [← h1.2.2.2.1, heq, h2.2.2.2.1]
      rw [← h1.2.2.2.2.1, hP, h2.2.2.2.2.1]
  have hmaxF : ∀ Qf ∈ primesF, Qf.IsMaximal := by
    intro Qf hQf; rcases Finset.mem_image.mp hQf with ⟨Q, hQ, rfl⟩; exact (hQ_push Q hQ).1
  have hminF : ∀ Qf ∈ primesF, Qf ∈ (Ideal.span (Set.range gF)).minimalPrimes := by
    intro Qf hQf; rcases Finset.mem_image.mp hQf with ⟨Q, hQ, rfl⟩
    rw [← hI_F]; exact (hQ_push Q hQ).2.1
  have hfinF : ∀ Qf ∈ primesF, Module.Finite F_H (MvPolynomial (Fin (l + 1)) F_H ⧸ Qf) := by
    intro Qf hQf; rcases Finset.mem_image.mp hQf with ⟨Q, hQ, rfl⟩; exact (hQ_push Q hQ).2.2.1
  have hbez := bidegree_bezout_over_field (F := F_H) (l := l) (K := K) (J := J) hK hJ
    gF hgF_z hgF_x primesF hmaxF hminF hfinF
  have hsum_ge : ((primes.card * L : ℕ) : ℕ∞) ≤
      ∑ Qf : primesF,
        letI : Qf.1.IsPrime := (hmaxF Qf.1 Qf.2).isPrime
        Module.length (Localization.AtPrime Qf.1)
          (LocalizedModule Qf.1.primeCompl (MvPolynomial (Fin (l + 1)) F_H ⧸ Ideal.span (Set.range gF))) := by
    have hcard_L : ((primes.card * L : ℕ) : ℕ∞) = ∑ _Qf : primesF, (L : ℕ∞) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard_eq, nsmul_eq_mul, Nat.cast_mul]
    rw [hcard_L]
    refine Finset.sum_le_sum fun Qf _ => ?_
    rcases Finset.mem_image.mp Qf.2 with ⟨Q, hQ, hQf_eq⟩
    haveI : Q.IsPrime := hprime Q hQ
    haveI : (mapQ Q).IsPrime := (hQ_push Q hQ).1.isPrime
    have hlen_eq := (hQ_push Q hQ).2.2.2.2.2 inferInstance
    rw [hI_F, hI_map] at hlen_eq
    have hge : (L : ℕ∞) ≤ Module.length (Localization.AtPrime (mapQ Q))
        (LocalizedModule (mapQ Q).primeCompl (MvPolynomial (Fin (l + 1)) F_H ⧸ Ideal.span (Set.range gF))) := by
      rw [hlen_eq]; exact hlen Q hQ
    cases Qf with
    | mk qf hqf =>
      dsimp only at hQf_eq ⊢
      subst hQf_eq
      exact hge
  have hnat_enat : ((primes.card * L : ℕ) : ℕ∞) ≤ ((4 ^ (l + 1) * K ^ l * J : ℕ) : ℕ∞) :=
    le_trans hsum_ge hbez
  have hnat : primes.card * L ≤ 4 ^ (l + 1) * K ^ l * J := by exact_mod_cast hnat_enat
  have hR : ((primes.card * L : ℕ) : ℝ) ≤ ((4 ^ (l + 1) * K ^ l * J : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [l, Nat.cast_mul, Nat.cast_pow] using hR

/-- If `ιK : K₁ →ₐ[ℂ] K₂` is a `ℂ`-algebra embedding of fields such that every element of `K₂` is
algebraic over `ιK.range`, then `Algebra.trdeg ℂ K₁ = Algebra.trdeg ℂ K₂`. -/
private lemma trdeg_eq_of_algebraic_embedding {K₁ K₂ : Type} [Field K₁] [Field K₂]
    [Algebra ℂ K₁] [Algebra ℂ K₂] (ιK : K₁ →ₐ[ℂ] K₂)
    (hK2_alg : ∀ y : K₂, IsAlgebraic ιK.range y) :
    Algebra.trdeg ℂ K₁ = Algebra.trdeg ℂ K₂ := by
  classical
  have hιK_inj : Function.Injective ιK := RingHom.injective ιK.toRingHom
  obtain ⟨s, hs_tb⟩ := exists_isTranscendenceBasis ℂ (A := K₁)
  let b : s → K₁ := Subtype.val
  have hb_tb : IsTranscendenceBasis ℂ b := hs_tb
  have hιb_ind : AlgebraicIndependent ℂ (ιK ∘ b) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have haev : MvPolynomial.aeval (ιK ∘ b) = ιK.comp (MvPolynomial.aeval b) := by
      refine MvPolynomial.algHom_ext fun i => by simp
    rw [haev]
    exact hιK_inj.comp (algebraicIndependent_iff_injective_aeval.mp hb_tb.1)
  let E₂ : Subalgebra ℂ K₂ := Algebra.adjoin ℂ (Set.range (ιK ∘ b))
  haveI hK2_alg_E2 : Algebra.IsAlgebraic E₂ K₂ := by
    let E₁ : Subalgebra ℂ K₁ := Algebra.adjoin ℂ (Set.range b)
    haveI : Algebra.IsAlgebraic E₁ K₁ := hb_tb.isAlgebraic
    have hE2_le : E₂ ≤ ιK.range := by
      rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩
    have hmap_mem : ∀ c : E₁, ιK c.1 ∈ E₂ := by
      intro c
      have hle : E₁.map ιK ≤ E₂ := by
        rw [Subalgebra.map_le, Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
      exact hle ⟨c.1, c.2, rfl⟩
    let fE : E₁ →+* E₂ :=
      { toFun := fun c => ⟨ιK c.1, hmap_mem c⟩
        map_one' := Subtype.ext (map_one ιK)
        map_mul' := fun x y => Subtype.ext (map_mul ιK x.1 y.1)
        map_zero' := Subtype.ext (map_zero ιK)
        map_add' := fun x y => Subtype.ext (map_add ιK x.1 y.1) }
    have hfE_inj : Function.Injective fE := fun x y hxy =>
      Subtype.ext (hιK_inj (congrArg Subtype.val hxy))
    letI : Algebra E₂ ιK.range :=
      { smul := fun c z => ⟨c.1 * z.1, ιK.range.mul_mem (hE2_le c.2) z.2⟩
        algebraMap :=
          { toFun := fun c => ⟨c.1, hE2_le c.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        commutes' := fun _ _ => Subtype.ext (mul_comm _ _)
        smul_def' := fun _ _ => rfl }
    haveI : IsScalarTower E₂ ιK.range K₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.IsAlgebraic E₂ ιK.range := ⟨by
      rintro ⟨_, ⟨y, rfl⟩⟩
      obtain ⟨p, hp_ne, hp_root⟩ := (Algebra.IsAlgebraic.isAlgebraic y : IsAlgebraic E₁ y)
      refine ⟨Polynomial.map fE p, ?_, ?_⟩
      · intro h0; apply hp_ne; apply Polynomial.ext; intro n
        rw [Polynomial.coeff_zero]
        have hc : (Polynomial.map fE p).coeff n = 0 := by rw [h0]; rfl
        rw [Polynomial.coeff_map] at hc; exact hfE_inj (by simpa using hc)
      · apply Subtype.ext
        change ((Polynomial.aeval (⟨ιK y, ⟨y, rfl⟩⟩ : ιK.range) (Polynomial.map fE p) : ιK.range) : K₂) = 0
        have hval : ((Polynomial.aeval (⟨ιK y, ⟨y, rfl⟩⟩ : ιK.range) (Polynomial.map fE p) : ιK.range) : K₂) =
            Polynomial.eval₂ ((algebraMap E₂ K₂).comp fE) (ιK y) p := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have h1 := Polynomial.hom_eval₂ p ((algebraMap E₂ ιK.range).comp fE) ιK.range.val.toRingHom ⟨ιK y, ⟨y, rfl⟩⟩
          exact h1
        rw [hval]
        have hcomp : (algebraMap E₂ K₂).comp fE = ιK.toRingHom.comp (algebraMap E₁ K₁) :=
          RingHom.ext fun _ => rfl
        rw [hcomp]
        have hhom := Polynomial.hom_eval₂ p (algebraMap E₁ K₁) ιK.toRingHom y
        change Polynomial.eval₂ (ιK.toRingHom.comp (algebraMap E₁ K₁)) (ιK.toRingHom y) p = 0
        rw [← hhom]
        change ιK (Polynomial.aeval y p) = 0
        rw [hp_root, map_zero]⟩
    haveI : Algebra.IsAlgebraic ιK.range K₂ := ⟨hK2_alg⟩
    exact Algebra.IsAlgebraic.trans E₂ ιK.range K₂
  have hιb_tb : IsTranscendenceBasis ℂ (ιK ∘ b) :=
    hιb_ind.isTranscendenceBasis_iff_isAlgebraic.mpr hK2_alg_E2
  rw [← hb_tb.cardinalMk_eq_trdeg, ← hιb_tb.cardinalMk_eq_trdeg]

/-- If `y` is algebraic over a subalgebra `S` of a field `K`, then `y⁻¹` is also algebraic over `S`. -/
private lemma mem_algebraicClosure_inv {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra R K]
    (S : Subalgebra R K) {y : K} (hy : y ∈ Subalgebra.algebraicClosure S K) :
    y⁻¹ ∈ Subalgebra.algebraicClosure S K := by
  by_cases hy0 : y = 0
  · rw [hy0, inv_zero]; exact (Subalgebra.algebraicClosure S K).zero_mem
  · rw [Subalgebra.mem_algebraicClosure] at hy ⊢
    obtain ⟨p, hp_ne, hp_root⟩ := hy
    let m := p.natDegree
    let rev : Polynomial S :=
      ∑ j ∈ Finset.range (m + 1), Polynomial.monomial (m - j) (p.coeff j)
    have hrev_ne : rev ≠ 0 := by
      intro h0
      have hlc : p.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      have hc0 : rev.coeff 0 = p.coeff m := by
        dsimp only [rev]
        change Polynomial.lcoeff S 0 _ = _
        rw [map_sum, Finset.sum_eq_single m]
        · simp
        · intro j hj hjm
          have hlt : j < m + 1 := Finset.mem_range.mp hj
          simp [Polynomial.coeff_monomial, show m - j ≠ 0 by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
      rw [h0, Polynomial.coeff_zero] at hc0
      exact hlc hc0.symm
    refine ⟨rev, hrev_ne, ?_⟩
    have hmul : y ^ m * Polynomial.aeval y⁻¹ rev = Polynomial.aeval y p := by
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum]
      dsimp only [rev]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < m + 1 := Finset.mem_range.mp hj
      rw [Polynomial.aeval_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have hpow : y ^ m * (y⁻¹) ^ (m - j) = y ^ j := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hy0), ← pow_add,
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp hlt)]
      calc y ^ m * ((algebraMap S K) (p.coeff j) * (y⁻¹) ^ (m - j))
          = (algebraMap S K) (p.coeff j) * (y ^ m * (y⁻¹) ^ (m - j)) := by ring
        _ = (algebraMap S K) (p.coeff j) * y ^ j := by rw [hpow]
    rw [hp_root] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hy0)

/-- For a non-vertical prime ideal `Q` of `G = ℂ[X, X⁻¹, u, y]` of Krull dimension `w`, the
contraction `J = Q.comap embG` in `ℂ[u, y]` also has Krull dimension `w`. -/
lemma ringKrullDim_YU_of_nonvertical_core {k w : ℕ}
    (Q : Ideal (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ))))
    [Q.IsPrime]
    (hdim : ringKrullDim (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) ⧸ Q) =
      ((w : ℕ∞) : WithBot ℕ∞))
    (hnvert :
      let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
        (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
      Q ≠ (Q.comap embG).map embG) :
    let embG : MvPolynomial (Fin k) ℂ →+* Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)) :=
      (algebraMap (MvPolynomial (Fin (k + 1)) ℂ) _).comp (MvPolynomial.rename Fin.succ).toRingHom
    ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ Q.comap embG) = ((w : ℕ∞) : WithBot ℕ∞) := by
  classical
  intro embG
  let R := MvPolynomial (Fin (k + 1)) ℂ
  let X0 : R := MvPolynomial.X 0
  let G := Localization (Submonoid.powers X0)
  let toG : R →ₐ[ℂ] G := IsScalarTower.toAlgHom ℂ R G
  let emb : MvPolynomial (Fin k) ℂ →ₐ[ℂ] R := MvPolynomial.rename Fin.succ
  let J := Q.comap embG
  haveI : J.IsPrime := Ideal.IsPrime.comap embG
  let A₁ := MvPolynomial (Fin k) ℂ ⧸ J
  let A₂ := G ⧸ Q
  haveI : IsDomain A₁ := Ideal.Quotient.isDomain J
  haveI : IsDomain A₂ := Ideal.Quotient.isDomain Q
  haveI : Algebra.FiniteType ℂ A₁ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType ℂ G := by
    have hu : IsUnit (toG X0) :=
      IsLocalization.map_units (M := Submonoid.powers X0) G ⟨X0, 1, pow_one _⟩
    let xinv : G := ((hu.unit⁻¹ : Gˣ) : G)
    let f : MvPolynomial (Option (Fin (k + 1))) ℂ →ₐ[ℂ] G :=
      MvPolynomial.aeval fun o => match o with
        | none => xinv
        | some i => toG (MvPolynomial.X i)
    refine Algebra.FiniteType.of_surjective f fun z => ?_
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hzp⟩ := IsLocalization.surj (Submonoid.powers X0) z
    refine ⟨MvPolynomial.rename some p * MvPolynomial.X none ^ n, ?_⟩
    have hf_ren : ∀ q : R, f (MvPolynomial.rename some q) = toG q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C]
        change f (algebraMap ℂ _ c) = toG (algebraMap ℂ _ c)
        rw [AlgHom.commutes, AlgHom.commutes]
      | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X p₁ i h₁ =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, h₁, map_mul]
        congr 1; dsimp only [f]; rw [MvPolynomial.aeval_X]
    rw [map_mul, map_pow, hf_ren p]
    have hf_none : f (MvPolynomial.X none) = xinv := by dsimp only [f]; rw [MvPolynomial.aeval_X]
    rw [hf_none]
    have hzp' : z * toG (X0 ^ n) = toG p := hzp
    rw [← hzp']
    have hmul1 : toG X0 * xinv = 1 := Units.mul_inv hu.unit
    calc z * toG (X0 ^ n) * xinv ^ n
        = z * (toG X0 * xinv) ^ n := by rw [map_pow, mul_pow, mul_assoc]
      _ = z := by rw [hmul1, one_pow, mul_one]
  haveI : Algebra.FiniteType ℂ A₂ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ Q) Ideal.Quotient.mk_surjective
  have hdim_le_k : ringKrullDim A₁ ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
    have h1 : ringKrullDim A₁ ≤ ringKrullDim (MvPolynomial (Fin k) ℂ) := by
      change Order.krullDim (PrimeSpectrum A₁) ≤ Order.krullDim (PrimeSpectrum (MvPolynomial (Fin k) ℂ))
      refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk J)) ?_
      intro P₁ P₂ hlt
      refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne (PrimeSpectrum.ext ?_)
      have h1 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective P₁.asIdeal
      have h2 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective P₂.asIdeal
      have hcom : P₁.asIdeal.comap (Ideal.Quotient.mk J) = P₂.asIdeal.comap (Ideal.Quotient.mk J) :=
        congrArg PrimeSpectrum.asIdeal heq
      rw [← h1, ← h2, hcom]
    have h2 : ringKrullDim (MvPolynomial (Fin k) ℂ) = ((k : ℕ∞) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
      rfl
    exact h2 ▸ h1
  have hdim_ex : ∃ d₀ : ℕ, ringKrullDim A₁ = ((d₀ : ℕ∞) : WithBot ℕ∞) := by
    cases hv : ringKrullDim A₁ with
    | bot =>
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim A₁ := ringKrullDim_nonneg_of_nontrivial
      rw [hv] at h0; exact absurd h0 (by simp)
    | coe e =>
      cases e with
      | top =>
        rw [hv] at hdim_le_k
        exact absurd hdim_le_k (not_le.mpr (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top k)))
      | coe d₀ => exact ⟨d₀, rfl⟩
  obtain ⟨d₀, hd₀⟩ := hdim_ex
  suffices hdw : d₀ = w by rw [hd₀, hdw]
  let K₁ := FractionRing A₁
  let K₂ := FractionRing A₂
  have htr1 : Algebra.trdeg ℂ K₁ = (d₀ : Cardinal) := trdeg_eq_ringKrullDim_of_fg_domain hd₀
  have htr2 : Algebra.trdeg ℂ K₂ = (w : Cardinal) := trdeg_eq_ringKrullDim_of_fg_domain hdim
  let embG_alg : MvPolynomial (Fin k) ℂ →ₐ[ℂ] G := toG.comp emb
  let jA : A₁ →ₐ[ℂ] A₂ :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ Q).comp embG_alg) fun r hr => by
      change Ideal.Quotient.mk Q (embG r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hjA_inj : Function.Injective jA := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk Q (embG r) = 0 at hz
    have hrQ : embG r ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show r ∈ J from hrQ)
  let ιK_ring : K₁ →+* K₂ :=
    IsLocalization.lift (M := nonZeroDivisors A₁) (g := (algebraMap A₂ K₂).comp jA.toRingHom) (by
      rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
      have hne : algebraMap A₂ K₂ (jA a) ≠ 0 := by
        intro h0
        have hja0 : jA a = 0 := IsFractionRing.injective A₂ K₂ (by simpa using h0)
        exact ha0 (hjA_inj (by simpa using hja0))
      exact hne.isUnit)
  let ιK : K₁ →ₐ[ℂ] K₂ :=
    { ιK_ring with
      commutes' := fun c => by
        change IsLocalization.lift _ (algebraMap A₁ K₁ (algebraMap ℂ A₁ c)) = algebraMap ℂ K₂ c
        rw [IsLocalization.lift_eq, RingHom.comp_apply]
        change algebraMap A₂ K₂ (jA (algebraMap ℂ A₁ c)) = algebraMap ℂ K₂ c
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  have hιK_inj : Function.Injective ιK := RingHom.injective ιK.toRingHom
  let x₂ : K₂ := algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG X0))
  have hx₂_ne : x₂ ≠ 0 := by
    intro h0
    have hq0 : Ideal.Quotient.mk Q (toG X0) = 0 := IsFractionRing.injective A₂ K₂ (by simpa [x₂] using h0)
    have hmem : toG X0 ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hq0
    have hu : IsUnit (toG X0) := IsLocalization.map_units (M := Submonoid.powers X0) G ⟨X0, 1, pow_one _⟩
    exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem Q hmem hu)
  have hx₂_alg : IsAlgebraic ιK.range x₂ := by
    have hlt : J.map embG < Q := lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr le_rfl) hnvert.symm
    obtain ⟨z, hzQ, hz_not⟩ := SetLike.exists_of_lt hlt
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hzp⟩ := IsLocalization.surj (Submonoid.powers X0) z
    have hzp' : z * toG (X0 ^ n) = toG p := hzp
    have hpQ : toG p ∈ Q := by rw [← hzp']; exact Q.mul_mem_right _ hzQ
    have hp_not : toG p ∉ J.map embG := by
      intro hmem; apply hz_not
      rcases IsLocalization.map_units (M := Submonoid.powers X0) G ⟨X0 ^ n, n, rfl⟩ with ⟨u, hu⟩
      have hzu : z * (u : G) ∈ J.map embG := by
        rw [hu]
        change z * toG (X0 ^ n) ∈ J.map embG
        rw [hzp']; exact hmem
      have hz' : z = (z * (u : G)) * ((u⁻¹ : Gˣ) : G) := by simp [mul_assoc]
      rw [hz']; exact Ideal.mul_mem_right _ _ hzu
    let pPoly : Polynomial (MvPolynomial (Fin k) ℂ) := MvPolynomial.finSuccEquiv ℂ k p
    have hp_eval : ∀ r : R, Polynomial.eval₂ emb.toRingHom X0 (MvPolynomial.finSuccEquiv ℂ k r) = r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have h1 : MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
          AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℂ k) c
        rw [h1, Polynomial.eval₂_C]; exact MvPolynomial.rename_C Fin.succ c
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, Polynomial.eval₂_add, hp₁, hp₂]
      | mul_X p₁ idx hp₁ =>
        rw [map_mul, Polynomial.eval₂_mul, hp₁]; congr 1
        refine Fin.cases ?_ (fun i => ?_) idx
        · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂_X]
        · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_C]; exact MvPolynomial.rename_X Fin.succ i
    let toRan : MvPolynomial (Fin k) ℂ →+* ιK.range :=
      { toFun := fun q => ⟨ιK (algebraMap A₁ K₁ (Ideal.Quotient.mk J q)), ⟨_, rfl⟩⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b => Subtype.ext (by simp) }
    let polyRan : Polynomial ιK.range := Polynomial.map toRan pPoly
    have hpoly_ne : polyRan ≠ 0 := by
      intro h0
      apply hp_not
      have hcoeffJ : ∀ m : ℕ, pPoly.coeff m ∈ J := by
        intro m
        have hc : polyRan.coeff m = 0 := by rw [h0]; rfl
        rw [Polynomial.coeff_map] at hc
        have hval : ιK (algebraMap A₁ K₁ (Ideal.Quotient.mk J (pPoly.coeff m))) = 0 := congrArg Subtype.val hc
        have h1 : algebraMap A₁ K₁ (Ideal.Quotient.mk J (pPoly.coeff m)) = 0 := hιK_inj (by simpa using hval)
        have h2 : Ideal.Quotient.mk J (pPoly.coeff m) = 0 := IsFractionRing.injective A₁ K₁ (by simpa using h1)
        exact Ideal.Quotient.eq_zero_iff_mem.mp h2
      rw [← hp_eval p, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Ideal.sum_mem _ fun m _ => ?_
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem embG (hcoeffJ m))
    refine ⟨polyRan, hpoly_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp_eq : (algebraMap ιK.range K₂).comp toRan =
        ((algebraMap A₂ K₂).comp (Ideal.Quotient.mk Q)).comp embG := by
      refine RingHom.ext fun q => ?_
      change ιK (algebraMap A₁ K₁ (Ideal.Quotient.mk J q)) = algebraMap A₂ K₂ (Ideal.Quotient.mk Q (embG q))
      change IsLocalization.lift _ (algebraMap A₁ K₁ (Ideal.Quotient.mk J q)) = _
      rw [IsLocalization.lift_eq]; rfl
    rw [hcomp_eq]
    have hhom := Polynomial.hom_eval₂ pPoly emb.toRingHom
      (((algebraMap A₂ K₂).comp (Ideal.Quotient.mk Q)).comp toG.toRingHom) X0
    have heval : Polynomial.eval₂ (((algebraMap A₂ K₂).comp (Ideal.Quotient.mk Q)).comp embG)
        x₂ pPoly = algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG p)) := by
      conv_rhs => rw [← hp_eval p]
      exact hhom.symm
    rw [heval, Ideal.Quotient.eq_zero_iff_mem.mpr hpQ, map_zero]
  let C_alg : Subalgebra ιK.range K₂ := Subalgebra.algebraicClosure ιK.range K₂
  have hA2_alg : ∀ a : A₂, algebraMap A₂ K₂ a ∈ C_alg := by
    intro a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hgp⟩ := IsLocalization.surj (Submonoid.powers X0) g
    have hgp' : g * toG (X0 ^ n) = toG p := hgp
    have hp_alg : ∀ q : R, algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG q)) ∈ C_alg := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c =>
        have h1 : algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG (MvPolynomial.C c))) =
            algebraMap ιK.range K₂ ⟨ιK (algebraMap ℂ K₁ c), ⟨_, rfl⟩⟩ := by
          change algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG (algebraMap ℂ R c))) = ιK (algebraMap ℂ K₁ c)
          rw [AlgHom.commutes, AlgHom.commutes]; rfl
        rw [h1]; exact C_alg.algebraMap_mem _
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add, map_add]; exact C_alg.add_mem h₁ h₂
      | mul_X p₁ idx h₁ =>
        rw [map_mul, map_mul, map_mul]
        refine C_alg.mul_mem h₁ ?_
        refine Fin.cases ?_ (fun i => ?_) idx
        · exact (Subalgebra.mem_algebraicClosure _ _).mpr hx₂_alg
        · have h1 : (MvPolynomial.X i.succ : R) = emb (MvPolynomial.X i) := (MvPolynomial.rename_X Fin.succ i).symm
          rw [h1]
          have h2 : algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG (emb (MvPolynomial.X i)))) =
              algebraMap ιK.range K₂ ⟨ιK (algebraMap A₁ K₁ (Ideal.Quotient.mk J (MvPolynomial.X i))), ⟨_, rfl⟩⟩ := by
            change algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG (emb (MvPolynomial.X i)))) =
              ιK (algebraMap A₁ K₁ (Ideal.Quotient.mk J (MvPolynomial.X i)))
            symm
            exact IsLocalization.lift_eq _ _
          rw [h2]; exact C_alg.algebraMap_mem _
    have hmul_eq : algebraMap A₂ K₂ (Ideal.Quotient.mk Q g) * x₂ ^ n =
        algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG p)) := by
      rw [← hgp', map_mul, map_mul, map_pow, map_pow, map_pow]
    have hg_eq : algebraMap A₂ K₂ (Ideal.Quotient.mk Q g) =
        algebraMap A₂ K₂ (Ideal.Quotient.mk Q (toG p)) * (x₂ ^ n)⁻¹ := by
      rw [← hmul_eq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx₂_ne), mul_one]
    rw [hg_eq]
    exact C_alg.mul_mem (hp_alg p) (mem_algebraicClosure_inv ιK.range
      (C_alg.pow_mem ((Subalgebra.mem_algebraicClosure _ _).mpr hx₂_alg) n))
  have hK2_alg : ∀ y : K₂, IsAlgebraic ιK.range y := by
    intro y
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A₂) y
    have hb_ne : algebraMap A₂ K₂ b.1 ≠ 0 := fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp b.2 (IsFractionRing.injective A₂ K₂ (h0.trans (map_zero _).symm))
    have hy_eq : y = algebraMap A₂ K₂ a * (algebraMap A₂ K₂ b.1)⁻¹ := by
      rw [← hab, mul_assoc, mul_inv_cancel₀ hb_ne, mul_one]
    rw [← Subalgebra.mem_algebraicClosure, hy_eq]
    exact C_alg.mul_mem (hA2_alg a) (mem_algebraicClosure_inv ιK.range (hA2_alg b.1))
  have htr_eq := trdeg_eq_of_algebraic_embedding ιK hK2_alg
  rw [htr1, htr2] at htr_eq
  exact_mod_cast htr_eq

end BugeaudPadicLogs
