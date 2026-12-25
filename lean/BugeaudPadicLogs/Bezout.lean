-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.External.Algebra.YuPadicGraded
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Isolated-Zero Bézout Inequality with Local Lengths (Proposition 3.1)

Formalizes Proposition 3.1 of the paper over any algebraically closed field `K` of characteristic
zero: for polynomials `g₁, ..., g_m ∈ K[X₁, ..., X_a]` of total degree `≤ d` (`d ≥ 1`) and distinct
isolated common zeros `p₁, ..., p_N ∈ K^a` (i.e., maximal ideals `𝔪_{p_ν}` minimal over
`I = (g₁, ..., g_m)`), one has
`∑_{ν=1}^N Module.length R_{𝔪_{p_ν}} (R / I)_{𝔪_{p_ν}} ≤ d^a`.
-/

@[expose] public section

open scoped BigOperators

namespace BugeaudPadicLogs

/-- Maximal ideal `𝔪_p = (X₁ - p₁, ..., X_a - p_a)` of a point `p : Fin a → K` in `MvPolynomial (Fin a) K`. -/
noncomputable def pointMaxIdeal {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    Ideal (MvPolynomial (Fin a) K) :=
  RingHom.ker (MvPolynomial.eval p)

instance pointMaxIdeal_isPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (pointMaxIdeal p).IsPrime :=
  RingHom.ker_isPrime _

lemma pointMaxIdeal_isMaximal {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (pointMaxIdeal p).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval p)
  intro c
  exact ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩

lemma pointMaxIdeal_injective {K : Type*} [Field K] {a : ℕ} :
    Function.Injective (pointMaxIdeal (K := K) (a := a)) := by
  intro p q hpq
  funext i
  have hmem : MvPolynomial.X i - MvPolynomial.C (p i) ∈ pointMaxIdeal p := by
    simp [pointMaxIdeal, RingHom.mem_ker]
  rw [hpq] at hmem
  simp only [pointMaxIdeal, RingHom.mem_ker, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero] at hmem
  exact hmem.symm

private lemma pointMaxIdeal_eq_span {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    pointMaxIdeal p = Ideal.span
      (Set.range fun i : Fin a ↦ MvPolynomial.X i - MvPolynomial.C (p i)) := by
  set J : Ideal (MvPolynomial (Fin a) K) :=
    Ideal.span (Set.range fun i : Fin a ↦ MvPolynomial.X i - MvPolynomial.C (p i))
  apply le_antisymm
  · intro u hu
    let liftC : K →+* MvPolynomial (Fin a) K ⧸ J :=
      (Ideal.Quotient.mk J).comp MvPolynomial.C
    have hcomp : liftC.comp (MvPolynomial.eval p) = Ideal.Quotient.mk J := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [liftC]
      · intro i
        have h1 : (liftC.comp (MvPolynomial.eval p)) (MvPolynomial.X i) =
            Ideal.Quotient.mk J (MvPolynomial.C (p i)) := by
          simp [liftC]
        have hgen : MvPolynomial.X i - MvPolynomial.C (p i) ∈ J :=
          Ideal.subset_span ⟨i, rfl⟩
        have hzero : Ideal.Quotient.mk J (MvPolynomial.X i - MvPolynomial.C (p i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hgen
        rw [map_sub, sub_eq_zero] at hzero
        rw [h1, hzero]
    have hmk : Ideal.Quotient.mk J u = 0 := by
      rw [← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hu, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.eval p (MvPolynomial.X i - MvPolynomial.C (p i)) = 0
    simp

/-- Chain of coordinate prime ideals `(X₁ - p₁, ..., X_k - p_k)` inside `pointMaxIdeal p`. -/
private noncomputable def coordPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) (k : ℕ) :
    Ideal (MvPolynomial (Fin a) K) :=
  RingHom.ker (MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i : Fin a ↦ if (i : ℕ) < k then MvPolynomial.C (p i) else MvPolynomial.X i))

private instance coordPrime_isPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) (k : ℕ) :
    (coordPrime p k).IsPrime :=
  RingHom.ker_isPrime _

private lemma coordPrime_mono {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) {k l : ℕ}
    (hkl : k ≤ l) : coordPrime p k ≤ coordPrime p l := by
  intro u hu
  let φl : MvPolynomial (Fin a) K →+* MvPolynomial (Fin a) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin a ↦ if (i : ℕ) < l then MvPolynomial.C (p i) else MvPolynomial.X i)
  let φk : MvPolynomial (Fin a) K →+* MvPolynomial (Fin a) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin a ↦ if (i : ℕ) < k then MvPolynomial.C (p i) else MvPolynomial.X i)
  have hcomp : φl.comp φk = φl := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φl, φk]
    · intro i
      simp only [RingHom.comp_apply, φk, MvPolynomial.eval₂Hom_X']
      split_ifs with hik
      · have hil : (i : ℕ) < l := lt_of_lt_of_le hik hkl
        simp [φl, MvPolynomial.eval₂Hom_X', hil]
      · rfl
  change φl u = 0
  have hu' : φk u = 0 := hu
  rw [← hcomp, RingHom.comp_apply, hu', map_zero]

private lemma coordPrime_strictMono {K : Type*} [Field K] {a : ℕ} (p : Fin a → K)
    (i : Fin a) : coordPrime p (i : ℕ) < coordPrime p ((i : ℕ) + 1) := by
  refine lt_of_le_of_ne (coordPrime_mono p (Nat.le_succ (i : ℕ))) ?_
  intro heq
  have hmem : MvPolynomial.X i - MvPolynomial.C (p i) ∈ coordPrime p ((i : ℕ) + 1) := by
    change MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j : Fin a ↦ if (j : ℕ) < (i : ℕ) + 1 then MvPolynomial.C (p j) else MvPolynomial.X j)
      (MvPolynomial.X i - MvPolynomial.C (p i)) = 0
    rw [map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      if_pos (Nat.lt_succ_self (i : ℕ)), sub_self]
  rw [← heq] at hmem
  change MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j : Fin a ↦ if (j : ℕ) < (i : ℕ) then MvPolynomial.C (p j) else MvPolynomial.X j)
    (MvPolynomial.X i - MvPolynomial.C (p i)) = 0 at hmem
  rw [map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    if_neg (lt_irrefl (i : ℕ))] at hmem
  have hne : MvPolynomial.X i - MvPolynomial.C (p i) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (Function.update p i (p i + 1))) h0
    simp at h1
  exact hne hmem

private lemma coordPrime_top_le_pointMaxIdeal {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    coordPrime p a ≤ pointMaxIdeal p := by
  intro u hu
  have hcomp : (MvPolynomial.eval p).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : Fin a ↦ if (i : ℕ) < a then MvPolynomial.C (p i) else MvPolynomial.X i)) =
      MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [i.isLt]
  change MvPolynomial.eval p u = 0
  have hu' : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin a ↦ if (i : ℕ) < a then MvPolynomial.C (p i) else MvPolynomial.X i) u = 0 := hu
  rw [← hcomp, RingHom.comp_apply, hu', map_zero]

private lemma prime_height_add_one_le {R : Type*} [CommRing R] {P Q : Ideal R}
    [P.IsPrime] [Q.IsPrime] (hPQ : P < Q) :
    P.height + 1 ≤ Q.height :=
  Ideal.height_add_one_le_of_lt_of_isPrime hPQ

private lemma le_height_pointMaxIdeal {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (a : ℕ∞) ≤ (pointMaxIdeal p).height := by
  have hchain : ∀ k : ℕ, k ≤ a → (k : ℕ∞) ≤ (coordPrime p k).height := by
    intro k
    induction k with
    | zero =>
      intro _
      exact bot_le
    | succ k ih =>
      intro hka
      have hk_lt : k < a := Nat.lt_of_succ_le hka
      have hstrict : coordPrime p k < coordPrime p (k + 1) :=
        coordPrime_strictMono p ⟨k, hk_lt⟩
      have hih := ih (Nat.le_of_lt hk_lt)
      calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
        _ ≤ (coordPrime p k).height + 1 := add_le_add_left hih 1
        _ ≤ (coordPrime p (k + 1)).height := prime_height_add_one_le hstrict
  exact (hchain a le_rfl).trans (Ideal.height_mono (coordPrime_top_le_pointMaxIdeal p))

/-- Subspace avoidance over a characteristic-zero field: a vector space is not covered by finitely
many proper subspaces. -/
private lemma exists_notMem_of_finset_submodules {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (S : Finset (Submodule K V)) (hS : ∀ W ∈ S, ∃ v : V, v ∉ W) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert W₀ S hW₀ ih =>
    obtain ⟨u, hu⟩ := ih (fun W hW ↦ hS W (Finset.mem_insert_of_mem hW))
    obtain ⟨w, hw⟩ := hS W₀ (Finset.mem_insert_self W₀ S)
    by_cases hu₀ : u ∉ W₀
    · refine ⟨u, fun W hW ↦ ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact hu₀
      · exact hu W hW
    · push_neg at hu₀
      let v : ℕ → V := fun n ↦ u + ((n + 1 : ℕ) : K) • w
      have hv₀ : ∀ n : ℕ, v n ∉ W₀ := by
        intro n hmem
        have hsmul : ((n + 1 : ℕ) : K) • w ∈ W₀ := (W₀.add_mem_iff_right hu₀).mp hmem
        have hne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hmem_w : (((n + 1 : ℕ) : K))⁻¹ • (((n + 1 : ℕ) : K) • w) ∈ W₀ :=
          W₀.smul_mem (((n + 1 : ℕ) : K))⁻¹ hsmul
        rw [inv_smul_smul₀ hne] at hmem_w
        exact hw hmem_w
      let badIdx : Submodule K V → Finset ℕ :=
        fun W ↦ (Finset.range (S.card + 1)).filter (fun n ↦ v n ∈ W)
      have hcard_le : ∀ W ∈ S, (badIdx W).card ≤ 1 := by
        intro W hW
        refine Finset.card_le_one.mpr ?_
        intro n₁ hn₁ n₂ hn₂
        have hm₁ : v n₁ ∈ W := (Finset.mem_filter.mp hn₁).2
        have hm₂ : v n₂ ∈ W := (Finset.mem_filter.mp hn₂).2
        by_contra hne
        have hsub : (((n₁ + 1 : ℕ) : K) - ((n₂ + 1 : ℕ) : K)) • w ∈ W := by
          have h1 : v n₁ - v n₂ ∈ W := W.sub_mem hm₁ hm₂
          have h2 : v n₁ - v n₂ = (((n₁ + 1 : ℕ) : K) - ((n₂ + 1 : ℕ) : K)) • w := by
            simp only [v, sub_smul]
            abel
          rwa [h2] at h1
        have hscalar_ne : ((n₁ + 1 : ℕ) : K) - ((n₂ + 1 : ℕ) : K) ≠ 0 := by
          rw [sub_ne_zero]
          exact fun hcast ↦ hne (Nat.succ.inj (Nat.cast_injective hcast))
        have hwW : w ∈ W := by
          have hmem_w := W.smul_mem (((n₁ + 1 : ℕ) : K) - ((n₂ + 1 : ℕ) : K))⁻¹ hsub
          rwa [inv_smul_smul₀ hscalar_ne] at hmem_w
        have huW : u ∈ W := by
          have h3 : v n₁ - ((n₁ + 1 : ℕ) : K) • w ∈ W :=
            W.sub_mem hm₁ (W.smul_mem _ hwW)
          simpa [v] using h3
        exact hu W hW huW
      have hbiUnion_card : (S.biUnion badIdx).card ≤ S.card := by
        calc (S.biUnion badIdx).card
            ≤ ∑ W ∈ S, (badIdx W).card := Finset.card_biUnion_le
          _ ≤ ∑ _W ∈ S, 1 := Finset.sum_le_sum hcard_le
          _ = S.card := by simp
      have hnot_sub : ¬ (Finset.range (S.card + 1) ⊆ S.biUnion badIdx) := by
        intro hsub
        have hlt := Finset.card_le_card hsub
        rw [Finset.card_range] at hlt
        omega
      obtain ⟨n, hn_range, hn_not⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨v n, fun W hW ↦ ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact hv₀ n
      · intro hmem
        apply hn_not
        exact Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_filter.mpr ⟨hn_range, hmem⟩⟩

/-- Monotonicity of localized quotient length under ideal inclusion `J ≤ I`:
the natural surjection `R ⧸ J →ₗ[R] R ⧸ I` localizes to an `R_P`-linear surjection. -/
private lemma length_localized_quotient_le_of_le {R : Type*} [CommRing R]
    {J I P : Ideal R} [P.IsPrime] (hJI : J ≤ I) :
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ I)) ≤
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ J)) := by
  let proj : R ⧸ J →ₗ[R] R ⧸ I :=
    { toFun := Ideal.Quotient.factor hJI
      map_add' := map_add (Ideal.Quotient.factor hJI)
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  let locProj : LocalizedModule P.primeCompl (R ⧸ J) →ₗ[Localization.AtPrime P]
      LocalizedModule P.primeCompl (R ⧸ I) :=
    { toFun := LocalizedModule.map P.primeCompl proj
      map_add' := map_add (LocalizedModule.map P.primeCompl proj)
      map_smul' := fun c z ↦ by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
        induction z using LocalizedModule.induction_on with
        | h y t =>
          rw [← Localization.mk_eq_mk']
          change LocalizedModule.map P.primeCompl proj
              ((Localization.mk a s : Localization.AtPrime P) • LocalizedModule.mk y t) =
            (Localization.mk a s : Localization.AtPrime P) •
              LocalizedModule.map P.primeCompl proj (LocalizedModule.mk y t)
          rw [LocalizedModule.mk_smul_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
            LocalizedModule.mk_smul_mk, LinearMap.map_smul] }
  have hsurj : Function.Surjective locProj := by
    intro w
    induction w using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨LocalizedModule.mk (Ideal.Quotient.mk J x) s, ?_⟩
      change LocalizedModule.map P.primeCompl proj
          (LocalizedModule.mk (Ideal.Quotient.mk J x) s) =
        LocalizedModule.mk (Ideal.Quotient.mk I x) s
      rw [LocalizedModule.map_mk]
      rfl
  exact Module.length_le_of_surjective locProj hsurj

/-- Total degree of a finite sum is bounded by `d` if every summand has total degree `≤ d`. -/
private lemma totalDegree_sum_le {K : Type*} [Field K] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.sum_insert hi₀]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    exact max_le (hf i₀ (Finset.mem_insert_self i₀ s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linear combination of `g₁, ..., g_m` with coefficients `c : Fin m → K`. -/
private noncomputable def linComb {K : Type*} [Field K] {a m : ℕ}
    (g : Fin m → MvPolynomial (Fin a) K) (c : Fin m → K) : MvPolynomial (Fin a) K :=
  ∑ j : Fin m, MvPolynomial.C (c j) * g j

private lemma linComb_mem_span {K : Type*} [Field K] {a m : ℕ}
    (g : Fin m → MvPolynomial (Fin a) K) (c : Fin m → K) :
    linComb g c ∈ Ideal.span (Set.range g) := by
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

private lemma totalDegree_linComb_le {K : Type*} [Field K] {a m d : ℕ}
    (g : Fin m → MvPolynomial (Fin a) K) (hdeg : ∀ j : Fin m, (g j).totalDegree ≤ d)
    (c : Fin m → K) :
    (linComb g c).totalDegree ≤ d := by
  refine totalDegree_sum_le Finset.univ _ d fun j _ ↦ ?_
  calc (MvPolynomial.C (c j) * g j).totalDegree
      ≤ (MvPolynomial.C (c j)).totalDegree + (g j).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + d := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (hdeg j) 0
    _ = d := zero_add d

/-- An ideal generated by the range of `f : Fin k → R` has `spanRank.toENat ≤ k`. -/
private lemma spanRank_toENat_span_range_le {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → R) :
    (Ideal.span (Set.range f)).spanRank.toENat ≤ (k : ℕ∞) := by
  classical
  rw [Submodule.spanRank_toENat_eq_iInf_finset_card]
  have hsub : Ideal.span (↑(Finset.univ.image f) : Set R) = Ideal.span (Set.range f) := by
    simp [Finset.coe_image]
  refine iInf_le_of_le ⟨Finset.univ.image f, hsub⟩ ?_
  exact Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))

private lemma height_pointMaxIdeal_le {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (pointMaxIdeal p).height ≤ (a : ℕ∞) := by
  have hp_min_self : pointMaxIdeal p ∈ (pointMaxIdeal p).minimalPrimes := by
    refine ⟨⟨pointMaxIdeal_isPrime p, le_rfl⟩, ?_⟩
    intro q hq _
    exact hq.2
  have hp_span : (pointMaxIdeal p).spanRank.toENat ≤ (a : ℕ∞) := by
    rw [pointMaxIdeal_eq_span p]
    exact spanRank_toENat_span_range_le _
  exact (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hp_min_self).trans hp_span

/-- Parameter reduction: if `pts` is a `Finset` of points whose maximal ideals are minimal primes
of `I = Ideal.span (Set.range g)` (with `g j` of total degree `≤ d`), and `pts` is nonempty, then
there exist `a` linear combinations `f : Fin a → MvPolynomial (Fin a) K` of `g` such that
`Ideal.span (Set.range f) ≤ I`, `(f i).totalDegree ≤ d`, and every `pointMaxIdeal p` (`p ∈ pts`)
is a minimal prime of `Ideal.span (Set.range f)`. -/
private lemma exists_system_of_parameters {K : Type*} [Field K] [CharZero K]
    {a m d : ℕ}
    (g : Fin m → MvPolynomial (Fin a) K)
    (hdeg : ∀ j : Fin m, (g j).totalDegree ≤ d)
    (pts : Finset (Fin a → K))
    (hmin : ∀ p ∈ pts, pointMaxIdeal p ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    ∃ f : Fin a → MvPolynomial (Fin a) K,
      Ideal.span (Set.range f) ≤ Ideal.span (Set.range g) ∧
      (∀ i : Fin a, (f i).totalDegree ≤ d) ∧
      (∀ p ∈ pts, pointMaxIdeal p ∈ (Ideal.span (Set.range f)).minimalPrimes) := by
  classical
  let linMap : (Fin m → K) →ₗ[K] MvPolynomial (Fin a) K :=
    { toFun := linComb g
      map_add' := fun c₁ c₂ ↦ by
        simp only [linComb, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [linComb, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  have hstep : ∀ k : ℕ, k ≤ a →
      ∃ f : Fin k → MvPolynomial (Fin a) K,
        Ideal.span (Set.range f) ≤ Ideal.span (Set.range g) ∧
        (∀ i : Fin k, (f i).totalDegree ≤ d) ∧
        (∀ q ∈ (Ideal.span (Set.range f)).minimalPrimes,
          (∃ p ∈ pts, q ≤ pointMaxIdeal p) → (k : ℕ∞) ≤ q.height) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_, fun i ↦ i.elim0, fun q _ _ ↦ bot_le⟩
      simp [Set.range_eq_empty]
    | succ k ih =>
      intro hka
      have hk_lt : k < a := Nat.lt_of_succ_le hka
      obtain ⟨f₀, hf₀_le, hf₀_deg, hf₀_ht⟩ := ih (Nat.le_of_lt hk_lt)
      let J₀ : Ideal (MvPolynomial (Fin a) K) := Ideal.span (Set.range f₀)
      have hfin_min : J₀.minimalPrimes.Finite := J₀.finite_minimalPrimes_of_isNoetherianRing
      let badPrimes : Finset (Ideal (MvPolynomial (Fin a) K)) :=
        hfin_min.toFinset.filter (fun q ↦ ∃ p ∈ pts, q ≤ pointMaxIdeal p)
      let pullSub : Ideal (MvPolynomial (Fin a) K) → Submodule K (Fin m → K) :=
        fun q ↦ (q.restrictScalars K).comap linMap
      have hproper : ∀ W ∈ badPrimes.image pullSub, ∃ c : Fin m → K, c ∉ W := by
        intro W hW
        obtain ⟨q, hq_bad, rfl⟩ := Finset.mem_image.mp hW
        have hq_filt : q ∈ hfin_min.toFinset ∧ ∃ p ∈ pts, q ≤ pointMaxIdeal p :=
          Finset.mem_filter.mp hq_bad
        obtain ⟨hq_min_fin, p, hp_pts, hq_le_p⟩ := hq_filt
        have hq_min : q ∈ J₀.minimalPrimes := hfin_min.mem_toFinset.mp hq_min_fin
        have hq_prime : q.IsPrime := hq_min.1.1
        have hq_ht_le : q.height ≤ (k : ℕ∞) :=
          (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes J₀ q hq_min).trans
            (spanRank_toENat_span_range_le f₀)
        have hp_ht : (a : ℕ∞) ≤ (pointMaxIdeal p).height := le_height_pointMaxIdeal p
        have hnot_I_le_q : ¬ (Ideal.span (Set.range g) ≤ q) := by
          intro hIq
          have hp_min := hmin p hp_pts
          have hp_eq_q : pointMaxIdeal p = q := le_antisymm (hp_min.2 ⟨hq_prime, hIq⟩ hq_le_p) hq_le_p
          rw [← hp_eq_q] at hq_ht_le
          have hlt : (k : ℕ∞) < (a : ℕ∞) := Nat.cast_lt.mpr hk_lt
          exact not_lt_of_ge (hp_ht.trans hq_ht_le) hlt
        have hex_j : ∃ j : Fin m, g j ∉ q := by
          by_contra hall
          push_neg at hall
          apply hnot_I_le_q
          rw [Ideal.span_le]
          rintro _ ⟨j, rfl⟩
          exact hall j
        obtain ⟨j₀, hj₀⟩ := hex_j
        refine ⟨Pi.single j₀ 1, ?_⟩
        intro hmem
        change linComb g (Pi.single j₀ 1) ∈ q at hmem
        have hlc : linComb g (Pi.single j₀ 1) = g j₀ := by
          simp [linComb, Pi.single_apply]
        rw [hlc] at hmem
        exact hj₀ hmem
      obtain ⟨c, hc⟩ := exists_notMem_of_finset_submodules (badPrimes.image pullSub) hproper
      let f : Fin (k + 1) → MvPolynomial (Fin a) K := Fin.snoc f₀ (linComb g c)
      have hrange_eq : Set.range f = insert (linComb g c) (Set.range f₀) := by
        ext x
        simp only [f, Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · right; exact ⟨j, by simp [Fin.snoc_castSucc]⟩
          · left; simp [Fin.snoc_last]
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last k, by simp [Fin.snoc_last]⟩
          · exact ⟨j.castSucc, by simp [Fin.snoc_castSucc]⟩
      refine ⟨f, ?_, ?_, ?_⟩
      · rw [Ideal.span_le, hrange_eq, Set.insert_subset_iff]
        exact ⟨linComb_mem_span g c, Ideal.span_le.mp hf₀_le⟩
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa [f, Fin.snoc_castSucc] using hf₀_deg j
        · simpa [f, Fin.snoc_last] using totalDegree_linComb_le g hdeg c
      · intro q hq_min ⟨p, hp_pts, hq_le_p⟩
        have hq_prime : q.IsPrime := hq_min.1.1
        have hJ₀_le_q : J₀ ≤ q := by
          refine (Ideal.span_mono ?_).trans hq_min.1.2
          rw [hrange_eq]
          exact Set.subset_insert _ _
        obtain ⟨q₀, hq₀_min, hq₀_le_q⟩ := Ideal.exists_minimalPrimes_le hJ₀_le_q
        have hq₀_prime : q₀.IsPrime := hq₀_min.1.1
        have hq₀_bad : q₀ ∈ badPrimes :=
          Finset.mem_filter.mpr ⟨hfin_min.mem_toFinset.mpr hq₀_min, p, hp_pts, hq₀_le_q.trans hq_le_p⟩
        have hc_not_q₀ : linComb g c ∉ q₀ :=
          hc (pullSub q₀) (Finset.mem_image_of_mem pullSub hq₀_bad)
        have hc_mem_q : linComb g c ∈ q := by
          apply hq_min.1.2
          apply Ideal.subset_span
          rw [hrange_eq]
          exact Set.mem_insert _ _
        have hq₀_lt_q : q₀ < q := lt_of_le_of_ne hq₀_le_q fun heq ↦ hc_not_q₀ (heq ▸ hc_mem_q)
        have hht₀ : (k : ℕ∞) ≤ q₀.height := hf₀_ht q₀ hq₀_min ⟨p, hp_pts, hq₀_le_q.trans hq_le_p⟩
        calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
          _ ≤ q₀.height + 1 := add_le_add_left hht₀ 1
          _ ≤ q.height := prime_height_add_one_le hq₀_lt_q
  obtain ⟨f, hf_le, hf_deg, hf_ht⟩ := hstep a le_rfl
  refine ⟨f, hf_le, hf_deg, fun p hp ↦ ?_⟩
  have hJf_le_p : Ideal.span (Set.range f) ≤ pointMaxIdeal p :=
    hf_le.trans (hmin p hp).1.2
  obtain ⟨q, hq_min, hq_le_p⟩ := Ideal.exists_minimalPrimes_le hJf_le_p
  have hq_prime : q.IsPrime := hq_min.1.1
  have hq_ht_ge : (a : ℕ∞) ≤ q.height := hf_ht q hq_min ⟨p, hp, hq_le_p⟩
  have hq_eq_p : q = pointMaxIdeal p := by
    by_contra hne
    have hlt : q < pointMaxIdeal p := lt_of_le_of_ne hq_le_p hne
    have hp_ht_ge : (a : ℕ∞) + 1 ≤ (pointMaxIdeal p).height :=
      (add_le_add_left hq_ht_ge 1).trans (prime_height_add_one_le hlt)
    have hp_ht_le : (pointMaxIdeal p).height ≤ (a : ℕ∞) := height_pointMaxIdeal_le p
    have hbad : (a : ℕ∞) + 1 ≤ (a : ℕ∞) := hp_ht_ge.trans hp_ht_le
    norm_cast at hbad
    omega
  rwa [← hq_eq_p]

/-- Single-element colon ideal `(J : r) = {a | a * r ∈ J}`. -/
private def colonElem {A : Type*} [CommRing A] (J : Ideal A) (r : A) : Ideal A where
  carrier := {a : A | a * r ∈ J}
  add_mem' ha hb := by
    change (_ + _) * r ∈ J
    rw [add_mul]
    exact J.add_mem ha hb
  zero_mem' := by
    change (0 : A) * r ∈ J
    rw [zero_mul]
    exact J.zero_mem
  smul_mem' c x hx := by
    change (c • x) * r ∈ J
    rw [smul_eq_mul, mul_assoc]
    exact J.mul_mem_left c hx

private lemma mem_colonElem {A : Type*} [CommRing A] {J : Ideal A} {r a : A} :
    a ∈ colonElem J r ↔ a * r ∈ J := Iff.rfl

private lemma le_colonElem {A : Type*} [CommRing A] (J : Ideal A) (r : A) :
    J ≤ colonElem J r :=
  fun _ ha ↦ J.mul_mem_right r ha

private lemma ideal_wf_gt {A : Type*} [CommRing A] [IsNoetherianRing A] :
    WellFounded ((· > ·) : Ideal A → Ideal A → Prop) :=
  isNoetherian_iff.mp (inferInstance : IsNoetherian A A)

/-- In a Noetherian ring, every colon ideal `(J : z)` with `z ∉ J` is contained in a prime
associated colon ideal `P = (J : w)` with `w ∉ J`. -/
private lemma exists_prime_colonElem_ge {A : Type*} [CommRing A] [IsNoetherianRing A]
    (J : Ideal A) {z : A} (hz : z ∉ J) :
    ∃ (P : Ideal A) (w : A), w ∉ J ∧ P.IsPrime ∧ colonElem J z ≤ P ∧ P = colonElem J w := by
  let S : Set (Ideal A) :=
    {Q | ∃ w : A, w ∉ J ∧ Q = colonElem J w ∧ colonElem J z ≤ Q}
  have hSne : S.Nonempty := ⟨colonElem J z, z, hz, rfl, le_rfl⟩
  obtain ⟨P, hPS, hPmax⟩ := ideal_wf_gt.has_min S hSne
  rcases hPS with ⟨w, hw, hPw, hle⟩
  have hP_ne_top : P ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ P := htop ▸ Submodule.mem_top
    rw [hPw, mem_colonElem, one_mul] at h1
    exact hw h1
  have hP_prime : P.IsPrime := by
    refine ⟨hP_ne_top, fun {a b} hab ↦ ?_⟩
    by_cases hb : b ∈ P
    · exact Or.inr hb
    · left
      have hbw : b * w ∉ J := by
        intro hmem
        exact hb (by rw [hPw, mem_colonElem]; exact hmem)
      let Q : Ideal A := colonElem J (b * w)
      have hPQ : P ≤ Q := by
        intro c hc
        rw [hPw, mem_colonElem] at hc
        change c * (b * w) ∈ J
        rw [← mul_assoc, mul_comm c b, mul_assoc]
        exact J.mul_mem_left b hc
      have hQS : Q ∈ S := ⟨b * w, hbw, rfl, hle.trans hPQ⟩
      have hPeqQ : P = Q := by
        rcases lt_or_eq_of_le hPQ with hlt | heq
        · exact (hPmax Q hQS hlt).elim
        · exact heq
      rw [hPeqQ]
      change a * (b * w) ∈ J
      rw [← mul_assoc]
      rw [hPw, mem_colonElem] at hab
      exact hab
  exact ⟨P, w, hw, hP_prime, hle, hPw⟩

/-- A finite prime-colon filtration `J = J₀ ≤ J₁ ≤ ... ≤ J_r = ⊤` with `J_{i+1} = J_i ⊔ (x_i)`
and `q_i = (J_i : x_i)` prime. -/
private inductive IdealPrimeChain {A : Type*} [CommRing A] : Ideal A → List (Ideal A) → Prop
  | top : IdealPrimeChain ⊤ []
  | step {J : Ideal A} {x : A} {q : Ideal A} {qs : List (Ideal A)}
      (hq_prime : q.IsPrime) (hq_eq : q = colonElem J x)
      (hrest : IdealPrimeChain (J ⊔ Ideal.span {x}) qs) :
      IdealPrimeChain J (q :: qs)

private lemma exists_idealPrimeChain {A : Type*} [CommRing A] [IsNoetherianRing A]
    (J : Ideal A) : ∃ qs : List (Ideal A), IdealPrimeChain J qs := by
  refine ideal_wf_gt.induction (C := fun J ↦ ∃ qs : List (Ideal A), IdealPrimeChain J qs) J ?_
  intro J ih
  by_cases hJ : J = ⊤
  · subst hJ
    exact ⟨[], .top⟩
  · have h1 : (1 : A) ∉ J := by
      intro h1
      apply hJ
      rw [eq_top_iff]
      intro a _
      simpa using J.mul_mem_left a h1
    obtain ⟨q, x, hx, hq_prime, _, hq_eq⟩ := exists_prime_colonElem_ge J h1
    have hlt : J < J ⊔ Ideal.span {x} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hx_in : x ∈ J ⊔ Ideal.span {x} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
      rw [← heq] at hx_in
      exact hx hx_in
    obtain ⟨qs, hrest⟩ := ih (J ⊔ Ideal.span {x}) hlt
    exact ⟨q :: qs, .step hq_prime hq_eq hrest⟩

private lemma IdealPrimeChain.mem_of_isPrime_colonElem {A : Type*} [CommRing A]
    {J : Ideal A} {qs : List (Ideal A)} (hchain : IdealPrimeChain J qs)
    {P : Ideal A} (hP_prime : P.IsPrime) {r : A} (hr : r ∉ J) (hP_eq : P = colonElem J r) :
    P ∈ qs := by
  induction hchain generalizing r with
  | top => exact (hr Submodule.mem_top).elim
  | @step J x q qs hq_prime hq_eq hrest ih =>
    have hcase : (∃ a : A, a ∉ P ∧ a * r ∈ J ⊔ Ideal.span {x}) → P = q := by
      rintro ⟨a, haP, har'⟩
      obtain ⟨j, hj, y, hy, hsum⟩ := Submodule.mem_sup.mp har'
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hy
      have hxb_not : x * b ∉ J := by
        intro hxb
        apply haP
        rw [hP_eq, mem_colonElem, ← hsum]
        exact J.add_mem hj hxb
      have hb_not_q : b ∉ q := by
        intro hbq
        rw [hq_eq, mem_colonElem] at hbq
        rw [mul_comm] at hbq
        exact hxb_not hbq
      apply le_antisymm
      · intro c hcP
        rw [hP_eq, mem_colonElem] at hcP
        have hcar : c * (a * r) ∈ J := by
          rw [← mul_assoc, mul_comm c a, mul_assoc]
          exact J.mul_mem_left a hcP
        have hcbx : (c * b) * x ∈ J := by
          have h1 : c * (a * r) - c * j ∈ J := J.sub_mem hcar (J.mul_mem_left c hj)
          have h2 : (c * b) * x = c * (a * r) - c * j := by
            rw [← hsum, mul_add, add_sub_cancel_left, mul_assoc, mul_comm b x]
          rwa [h2]
        have hcb_q : c * b ∈ q := by
          rw [hq_eq, mem_colonElem]
          exact hcbx
        rcases hq_prime.mem_or_mem hcb_q with hc | hb
        · exact hc
        · exact (hb_not_q hb).elim
      · intro c hcq
        rw [hq_eq, mem_colonElem] at hcq
        have hca : (c * a) * r ∈ J := by
          have h1 : (c * a) * r = c * j + b * (c * x) := by
            rw [mul_assoc, ← hsum, mul_add, mul_comm x b, mul_left_comm]
          rw [h1]
          exact J.add_mem (J.mul_mem_left c hj) (J.mul_mem_left b hcq)
        have hca_P : c * a ∈ P := by
          rw [hP_eq, mem_colonElem]
          exact hca
        rcases hP_prime.mem_or_mem hca_P with hc | ha
        · exact hc
        · exact (haP ha).elim
    by_cases hr' : r ∈ J ⊔ Ideal.span {x}
    · have h1P : (1 : A) ∉ P := by
        intro h1
        apply hP_prime.ne_top
        rw [eq_top_iff]
        intro a _
        simpa using P.mul_mem_left a h1
      have hPeq : P = q := hcase ⟨1, h1P, by simpa using hr'⟩
      simp [hPeq]
    · by_cases hEq : colonElem J r = colonElem (J ⊔ Ideal.span {x}) r
      · exact List.mem_cons.mpr (Or.inr (ih hr' (hP_eq.trans hEq)))
      · have hnot_le : ¬ colonElem (J ⊔ Ideal.span {x}) r ≤ colonElem J r := by
          intro hle
          apply hEq
          exact le_antisymm (fun a (ha : a * r ∈ J) ↦ Ideal.mem_sup_left ha) hle
        have hex : ∃ a : A, a ∈ colonElem (J ⊔ Ideal.span {x}) r ∧ a ∉ colonElem J r := by
          by_contra hall
          push_neg at hall
          exact hnot_le hall
        obtain ⟨a, ha1, ha2⟩ := hex
        have hPeq : P = q := hcase ⟨a, by rwa [hP_eq], ha1⟩
        simp [hPeq]

/-- `x` is a non-zerodivisor modulo the ideal `J`. -/
private def IsRegOn {A : Type*} [CommRing A] (J : Ideal A) (x : A) : Prop :=
  ∀ r : A, x * r ∈ J → r ∈ J

private lemma isRegOn_pow {A : Type*} [CommRing A] {J : Ideal A} {x : A}
    (hx : IsRegOn J x) (m : ℕ) : IsRegOn J (x ^ m) := by
  induction m with
  | zero =>
    intro r hr
    simpa using hr
  | succ m ih =>
    intro r hr
    rw [pow_succ', mul_assoc] at hr
    exact ih r (hx (x ^ m * r) hr)

private lemma isRegOn_swap {A : Type*} [CommRing A] {J : Ideal A} {a b : A}
    (ha : IsRegOn J a) (hba : IsRegOn (J ⊔ Ideal.span {a}) b) :
    IsRegOn (J ⊔ Ideal.span {b}) a := by
  intro r har
  obtain ⟨j, hj, y, hy, hsum⟩ := Submodule.mem_sup.mp har
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hbs : b * s ∈ J ⊔ Ideal.span {a} := by
    have h1 : b * s = -j + a * r := by
      rw [← hsum, neg_add_cancel_left]
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (J.neg_mem hj))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
  have hs : s ∈ J ⊔ Ideal.span {a} := hba s hbs
  obtain ⟨j', hj', y', hy', hsum'⟩ := Submodule.mem_sup.mp hs
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hy'
  have har_bt : a * (r - b * t) ∈ J := by
    have h1 : a * (r - b * t) = j + b * j' := by
      have h2 : j + b * (j' + a * t) = a * r := by rwa [hsum']
      rw [mul_add] at h2
      rw [mul_sub, ← h2, mul_left_comm a b t]
      abel
    rw [h1]
    exact J.add_mem hj (J.mul_mem_left b hj')
  have hr_bt : r - b * t ∈ J := ha _ har_bt
  have hr_eq : r = (r - b * t) + b * t := (sub_add_cancel r (b * t)).symm
  rw [hr_eq]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hr_bt)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨t, rfl⟩))

private lemma exists_regular_on_finset {K A : Type*} [Field K] [CharZero K]
    [CommRing A] [Algebra K A] [IsNoetherianRing A]
    (I : Ideal A) (S : Finset (Ideal A))
    (hS : ∀ J ∈ S, ∃ a ∈ I, IsRegOn J a) :
    ∃ z ∈ I, ∀ J ∈ S, IsRegOn J z := by
  classical
  have hchain : ∀ J : Ideal A, ∃ qs : List (Ideal A), IdealPrimeChain J qs :=
    fun J ↦ exists_idealPrimeChain J
  let assOf : Ideal A → Finset (Ideal A) := fun J ↦
    (Classical.choose (hchain J)).toFinset.filter
      (fun P ↦ P.IsPrime ∧ ∃ r : A, r ∉ J ∧ P = colonElem J r)
  let bad : Finset (Ideal A) := S.biUnion assOf
  let pull : Ideal A → Submodule K (I.restrictScalars K) :=
    fun P ↦ (P.restrictScalars K).comap (I.restrictScalars K).subtype
  have hproper : ∀ W ∈ bad.image pull, ∃ v : I.restrictScalars K, v ∉ W := by
    intro W hW
    obtain ⟨P, hPbad, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨J, hJS, hPass⟩ := Finset.mem_biUnion.mp hPbad
    obtain ⟨_, _, r, hr, hP_eq⟩ := Finset.mem_filter.mp hPass
    obtain ⟨a, haI, ha_reg⟩ := hS J hJS
    refine ⟨⟨a, haI⟩, ?_⟩
    intro hmem
    have haP : a ∈ P := hmem
    rw [hP_eq, mem_colonElem] at haP
    exact hr (ha_reg r haP)
  obtain ⟨⟨z, hzI⟩, hz_not⟩ := exists_notMem_of_finset_submodules (bad.image pull) hproper
  refine ⟨z, hzI, fun J hJS r hzr ↦ ?_⟩
  by_contra hr_not
  obtain ⟨P, w, hw, hP_prime, hle, hP_eq⟩ := exists_prime_colonElem_ge J hr_not
  have hP_in_list : P ∈ Classical.choose (hchain J) :=
    (Classical.choose_spec (hchain J)).mem_of_isPrime_colonElem hP_prime hw hP_eq
  have hP_ass : P ∈ assOf J :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP_in_list, hP_prime, w, hw, hP_eq⟩
  have hP_bad : P ∈ bad := Finset.mem_biUnion.mpr ⟨J, hJS, hP_ass⟩
  have hzP : z ∈ P := hle hzr
  exact hz_not (pull P) (Finset.mem_image_of_mem pull hP_bad) hzP

private def idealOfList {A : Type*} [CommRing A] : List A → Ideal A
  | [] => ⊥
  | x :: xs => Ideal.span {x} ⊔ idealOfList xs

private lemma idealOfList_append {A : Type*} [CommRing A] (xs ys : List A) :
    idealOfList (xs ++ ys) = idealOfList xs ⊔ idealOfList ys := by
  induction xs with
  | nil => simp [idealOfList]
  | cons x xs ih => simp [idealOfList, ih, sup_assoc]

private lemma idealOfList_singleton {A : Type*} [CommRing A] (x : A) :
    idealOfList [x] = Ideal.span {x} := by
  simp [idealOfList]

private lemma idealOfList_le {A : Type*} [CommRing A] {I : Ideal A} {xs : List A}
    (h : ∀ x ∈ xs, x ∈ I) : idealOfList xs ≤ I := by
  induction xs with
  | nil => exact bot_le
  | cons x xs ih =>
    exact sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (h x (by simp))))
      (ih fun y hy ↦ h y (by simp [hy]))

/-- A list `xs` is a regular sequence on `A ⧸ J`. -/
private def IsIdealRegSeq {A : Type*} [CommRing A] : Ideal A → List A → Prop
  | _, [] => True
  | J, x :: xs => IsRegOn J x ∧ IsIdealRegSeq (J ⊔ Ideal.span {x}) xs

private lemma isIdealRegSeq_append {A : Type*} [CommRing A] (J : Ideal A) (xs ys : List A) :
    IsIdealRegSeq J (xs ++ ys) ↔ IsIdealRegSeq J xs ∧ IsIdealRegSeq (J ⊔ idealOfList xs) ys := by
  induction xs generalizing J with
  | nil => simp [IsIdealRegSeq, idealOfList]
  | cons x xs ih =>
    simp only [List.cons_append, IsIdealRegSeq, idealOfList, ih, ← sup_assoc, and_assoc]

private lemma exists_reg_of_isIdealRegSeq_take {A : Type*} [CommRing A]
    {I J : Ideal A} {xs : List A} (hreg : IsIdealRegSeq J xs) (hmem : ∀ x ∈ xs, x ∈ I)
    {i : ℕ} (hi : i < xs.length) :
    ∃ a ∈ I, IsRegOn (J ⊔ idealOfList (xs.take i)) a := by
  induction xs generalizing J i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      exact ⟨x, hmem x (by simp), by simpa [idealOfList] using hreg.1⟩
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨a, haI, ha_reg⟩ := ih hreg.2 (fun y hy ↦ hmem y (by simp [hy])) hi'
      refine ⟨a, haI, ?_⟩
      simpa [List.take_succ_cons, idealOfList, sup_assoc] using ha_reg

private lemma isIdealRegSeq_swap_to_front {A : Type*} [CommRing A]
    (J : Ideal A) (xs : List A) (z : A)
    (hxs : IsIdealRegSeq J xs)
    (hz : ∀ i ≤ xs.length, IsRegOn (J ⊔ idealOfList (xs.take i)) z) :
    IsIdealRegSeq J (z :: xs) := by
  induction xs generalizing J with
  | nil =>
    exact ⟨by simpa [idealOfList] using hz 0 le_rfl, trivial⟩
  | cons x xs ih =>
    have hz0 : IsRegOn J z := by
      simpa [idealOfList] using hz 0 (Nat.zero_le _)
    have hz1 : IsRegOn (J ⊔ Ideal.span {x}) z := by
      simpa [idealOfList] using hz 1 (by simp)
    have hx_mod_z : IsRegOn (J ⊔ Ideal.span {z}) x :=
      isRegOn_swap hxs.1 hz1
    have hih : IsIdealRegSeq (J ⊔ Ideal.span {x}) (z :: xs) := by
      refine ih (J ⊔ Ideal.span {x}) hxs.2 fun i hi ↦ ?_
      have hstep := hz (i + 1) (by simpa using Nat.succ_le_succ hi)
      simpa [List.take_succ_cons, idealOfList, sup_assoc] using hstep
    have hsup :
        (J ⊔ Ideal.span {x}) ⊔ Ideal.span {z} = (J ⊔ Ideal.span {z}) ⊔ Ideal.span {x} := by
      rw [sup_assoc, sup_comm (Ideal.span {x}) (Ideal.span {z}), ← sup_assoc]
    refine ⟨hz0, hx_mod_z, ?_⟩
    simpa [hsup] using hih.2

private def IsMaxIdealRegSeqIn {A : Type*} [CommRing A] (I J : Ideal A) (xs : List A) : Prop :=
  IsIdealRegSeq J xs ∧ (∀ x ∈ xs, x ∈ I) ∧ ¬ ∃ w ∈ I, IsRegOn (J ⊔ idealOfList xs) w

private lemma kaplansky_one {K A : Type*} [Field K] [CharZero K]
    [CommRing A] [Algebra K A] [IsNoetherianRing A]
    {I J : Ideal A} {x y₁ y₂ : A}
    (hx_reg : IsRegOn J x)
    (hmax : ¬ ∃ w ∈ I, IsRegOn (J ⊔ Ideal.span {x}) w)
    (hy₁ : y₁ ∈ I) (hy₂ : y₂ ∈ I)
    (hy_reg : IsIdealRegSeq J [y₁, y₂]) : False := by
  have hex_ass : ∃ (P : Ideal A) (m : A),
      m ∉ J ⊔ Ideal.span {x} ∧ P.IsPrime ∧ P = colonElem (J ⊔ Ideal.span {x}) m ∧ I ≤ P := by
    by_contra hall
    push_neg at hall
    have hreg_exists : ∃ w ∈ I, IsRegOn (J ⊔ Ideal.span {x}) w := by
      obtain ⟨qs, hchain⟩ := exists_idealPrimeChain (J ⊔ Ideal.span {x})
      classical
      let bad : Finset (Ideal A) :=
        qs.toFinset.filter
          (fun P ↦ P.IsPrime ∧ ∃ m : A, m ∉ J ⊔ Ideal.span {x} ∧
            P = colonElem (J ⊔ Ideal.span {x}) m)
      let pull : Ideal A → Submodule K (I.restrictScalars K) :=
        fun P ↦ (P.restrictScalars K).comap (I.restrictScalars K).subtype
      have hproper : ∀ W ∈ bad.image pull, ∃ v : I.restrictScalars K, v ∉ W := by
        intro W hW
        obtain ⟨P, hPbad, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨_, hP_prime, m, hm, hP_eq⟩ := Finset.mem_filter.mp hPbad
        have hnot_le : ¬ I ≤ P := hall P m hm hP_prime hP_eq
        have hex_a : ∃ a ∈ I, a ∉ P := by
          by_contra h
          push_neg at h
          exact hnot_le h
        obtain ⟨a, haI, haP⟩ := hex_a
        exact ⟨⟨a, haI⟩, haP⟩
      obtain ⟨⟨w, hwI⟩, hw_not⟩ := exists_notMem_of_finset_submodules (bad.image pull) hproper
      refine ⟨w, hwI, fun r hwr ↦ ?_⟩
      by_contra hr_not
      obtain ⟨P, m, hm, hP_prime, hle, hP_eq⟩ :=
        exists_prime_colonElem_ge (J ⊔ Ideal.span {x}) hr_not
      have hP_in : P ∈ qs := hchain.mem_of_isPrime_colonElem hP_prime hm hP_eq
      have hP_bad : P ∈ bad :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP_in, hP_prime, m, hm, hP_eq⟩
      exact hw_not (pull P) (Finset.mem_image_of_mem pull hP_bad) (hle hwr)
    exact hmax hreg_exists
  obtain ⟨P, m, hm_not, _, hP_eq, hIP⟩ := hex_ass
  have hy₁m : y₁ * m ∈ J ⊔ Ideal.span {x} := by
    have := hIP hy₁
    rwa [hP_eq, mem_colonElem] at this
  have hy₂m : y₂ * m ∈ J ⊔ Ideal.span {x} := by
    have := hIP hy₂
    rwa [hP_eq, mem_colonElem] at this
  obtain ⟨j₁, hj₁, u₁, hu₁, hsum₁⟩ := Submodule.mem_sup.mp hy₁m
  obtain ⟨m₁, rfl⟩ := Ideal.mem_span_singleton.mp hu₁
  obtain ⟨j₂, hj₂, u₂, hu₂, hsum₂⟩ := Submodule.mem_sup.mp hy₂m
  obtain ⟨m₂, rfl⟩ := Ideal.mem_span_singleton.mp hu₂
  have hdiff_in_J : x * (y₁ * m₂ - y₂ * m₁) ∈ J := by
    have h1 : x * (y₁ * m₂ - y₂ * m₁) = y₂ * j₁ - y₁ * j₂ := by
      have e1 : y₂ * (j₁ + x * m₁) = y₂ * (y₁ * m) := congrArg (y₂ * ·) hsum₁
      have e2 : y₁ * (j₂ + x * m₂) = y₁ * (y₂ * m) := congrArg (y₁ * ·) hsum₂
      have e3 : y₁ * (j₂ + x * m₂) = y₂ * (j₁ + x * m₁) := by
        rw [e2, e1, ← mul_assoc, ← mul_assoc, mul_comm y₁ y₂]
      have e4 : y₁ * (x * m₂) - y₂ * (x * m₁) = y₂ * j₁ - y₁ * j₂ := by
        rw [mul_add, mul_add] at e3
        calc y₁ * (x * m₂) - y₂ * (x * m₁)
            = (y₁ * j₂ + y₁ * (x * m₂)) - y₁ * j₂ - y₂ * (x * m₁) := by abel
          _ = (y₂ * j₁ + y₂ * (x * m₁)) - y₁ * j₂ - y₂ * (x * m₁) := by rw [e3]
          _ = y₂ * j₁ - y₁ * j₂ := by abel
      rw [mul_sub, ← e4, mul_left_comm x y₁ m₂, mul_left_comm x y₂ m₁]
    rw [h1]
    exact J.sub_mem (J.mul_mem_left y₂ hj₁) (J.mul_mem_left y₁ hj₂)
  have hdiff : y₁ * m₂ - y₂ * m₁ ∈ J := hx_reg _ hdiff_in_J
  have hy₂m₁ : y₂ * m₁ ∈ J ⊔ Ideal.span {y₁} := by
    have h1 : y₂ * m₁ = -(y₁ * m₂ - y₂ * m₁) + y₁ * m₂ := by abel
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (J.neg_mem hdiff))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨m₂, rfl⟩))
  have hm₁ : m₁ ∈ J ⊔ Ideal.span {y₁} := hy_reg.2.1 m₁ hy₂m₁
  obtain ⟨j₃, hj₃, u₃, hu₃, hsum₃⟩ := Submodule.mem_sup.mp hm₁
  obtain ⟨m', rfl⟩ := Ideal.mem_span_singleton.mp hu₃
  have hy₁_m : y₁ * (m - x * m') ∈ J := by
    have h1 : y₁ * (m - x * m') = j₁ + x * j₃ := by
      rw [mul_sub, ← hsum₁, ← hsum₃, mul_add, mul_left_comm y₁ x m']
      abel
    rw [h1]
    exact J.add_mem hj₁ (J.mul_mem_left x hj₃)
  have hm_xm' : m - x * m' ∈ J := hy_reg.1 _ hy₁_m
  have hm_in : m ∈ J ⊔ Ideal.span {x} := by
    have h1 : m = (m - x * m') + x * m' := (sub_add_cancel m (x * m')).symm
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hm_xm')
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨m', rfl⟩))
  exact hm_not hm_in

private lemma list_eq_append_singleton {α : Type*} :
    ∀ {l : List α}, l ≠ [] → ∃ l' a, l = l' ++ [a]
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: l, _ => by
    obtain ⟨l', c, h⟩ := list_eq_append_singleton (l := b :: l) (List.cons_ne_nil _ _)
    exact ⟨a :: l', c, by simp [h]⟩

/-- Kaplansky's Theorem (invariance of maximal regular sequence length in an ideal `I`). -/
private lemma kaplansky_length_eq {K A : Type*} [Field K] [CharZero K]
    [CommRing A] [Algebra K A] [IsNoetherianRing A]
    (I : Ideal A) :
    ∀ (n : ℕ) (J : Ideal A) (xs ys : List A),
      xs.length = n →
      IsMaxIdealRegSeqIn I J xs →
      IsMaxIdealRegSeqIn I J ys →
      xs.length = ys.length := by
  intro n
  induction n with
  | zero =>
    intro J xs ys hlen hxs hys
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys' =>
        exact (hxs.2.2 ⟨y, hys.2.1 y (by simp), by simpa [idealOfList] using hys.1.1⟩).elim
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro J xs ys hlen hxs hys
    have hxs_ne : xs ≠ [] := by intro h; simp [h] at hlen
    have hys_ne : ys ≠ [] := by
      intro h
      subst h
      cases xs with
      | nil => exact hxs_ne rfl
      | cons x₀ xs₀ =>
        exact hys.2.2 ⟨x₀, hxs.2.1 x₀ (by simp), by simpa [idealOfList] using hxs.1.1⟩
    obtain ⟨xs', xlast, rfl⟩ := list_eq_append_singleton hxs_ne
    obtain ⟨ys', ylast, rfl⟩ := list_eq_append_singleton hys_ne
    have hlen' : xs'.length = n := by simpa using hlen
    classical
    let Sx : Finset (Ideal A) :=
      (Finset.range (xs' ++ [xlast]).length).image
        (fun i ↦ J ⊔ idealOfList ((xs' ++ [xlast]).take i))
    let Sy : Finset (Ideal A) :=
      (Finset.range (ys' ++ [ylast]).length).image
        (fun j ↦ J ⊔ idealOfList ((ys' ++ [ylast]).take j))
    have hS : ∀ L ∈ Sx ∪ Sy, ∃ a ∈ I, IsRegOn L a := by
      intro L hL
      rcases Finset.mem_union.mp hL with hLx | hLy
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hLx
        exact exists_reg_of_isIdealRegSeq_take hxs.1 hxs.2.1 (Finset.mem_range.mp hi)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hLy
        exact exists_reg_of_isIdealRegSeq_take hys.1 hys.2.1 (Finset.mem_range.mp hj)
    obtain ⟨z, hzI, hz_reg⟩ := exists_regular_on_finset (K := K) I (Sx ∪ Sy) hS
    have htransfer : ∀ (ls : List A) (last : A),
        IsMaxIdealRegSeqIn I J (ls ++ [last]) →
        (∀ i < (ls ++ [last]).length, IsRegOn (J ⊔ idealOfList ((ls ++ [last]).take i)) z) →
        IsMaxIdealRegSeqIn I (J ⊔ Ideal.span {z}) ls := by
      intro ls last hmax hz_ls
      have hreg_split := (isIdealRegSeq_append J ls [last]).mp hmax.1
      have hz_pref : ∀ i ≤ ls.length, IsRegOn (J ⊔ idealOfList (ls.take i)) z := by
        intro i hi
        have hlt : i < (ls ++ [last]).length := by simp; omega
        have htake : (ls ++ [last]).take i = ls.take i := List.take_append_of_le_length hi
        simpa [htake] using hz_ls i hlt
      have hz_front : IsIdealRegSeq J (z :: ls) :=
        isIdealRegSeq_swap_to_front J ls z hreg_split.1 hz_pref
      have hz_end : IsRegOn (J ⊔ idealOfList ls) z := by
        simpa using hz_pref ls.length le_rfl
      have hmax_z : ¬ ∃ w ∈ I, IsRegOn ((J ⊔ idealOfList ls) ⊔ Ideal.span {z}) w := by
        rintro ⟨w, hwI, hw_reg⟩
        have hmax_last : ¬ ∃ u ∈ I, IsRegOn ((J ⊔ idealOfList ls) ⊔ Ideal.span {last}) u := by
          rintro ⟨u, huI, hu_reg⟩
          apply hmax.2.2
          refine ⟨u, huI, ?_⟩
          simpa [idealOfList_append, idealOfList, sup_assoc] using hu_reg
        exact kaplansky_one (K := K) hreg_split.2.1 hmax_last hzI hwI ⟨hz_end, hw_reg, trivial⟩
      refine ⟨hz_front.2, fun a ha ↦ hmax.2.1 a (by simp [ha]), ?_⟩
      rintro ⟨w, hwI, hw_reg⟩
      apply hmax_z
      refine ⟨w, hwI, ?_⟩
      have hid : (J ⊔ Ideal.span {z}) ⊔ idealOfList ls = (J ⊔ idealOfList ls) ⊔ Ideal.span {z} := by
        rw [sup_assoc, sup_comm (Ideal.span {z}) (idealOfList ls), ← sup_assoc]
      rwa [← hid]
    have hxs'_max : IsMaxIdealRegSeqIn I (J ⊔ Ideal.span {z}) xs' :=
      htransfer xs' xlast hxs fun i hi ↦
        hz_reg _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
    have hys'_max : IsMaxIdealRegSeqIn I (J ⊔ Ideal.span {z}) ys' :=
      htransfer ys' ylast hys fun j hj ↦
        hz_reg _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
    have hlen_eq : xs'.length = ys'.length :=
      ih (J ⊔ Ideal.span {z}) xs' ys' hlen' hxs'_max hys'_max
    simp [hlen_eq]

private lemma exists_extend_to_maxIdealRegSeq {A : Type*} [CommRing A] [IsNoetherianRing A]
    {𝔪 : Ideal A} (h𝔪 : 𝔪 ≠ ⊤) {I : Ideal A} (hI : I ≤ 𝔪) :
    ∀ (J : Ideal A), J ≤ 𝔪 → ∃ ws : List A, IsMaxIdealRegSeqIn I J ws := by
  intro J
  refine ideal_wf_gt.induction
    (C := fun J ↦ J ≤ 𝔪 → ∃ ws : List A, IsMaxIdealRegSeqIn I J ws) J ?_
  intro J ih hJ
  by_cases hex : ∃ w ∈ I, IsRegOn J w
  · obtain ⟨w, hwI, hw_reg⟩ := hex
    have hw_not_J : w ∉ J := by
      intro hwJ
      have h1J : (1 : A) ∈ J := hw_reg 1 (by simpa using hwJ)
      apply h𝔪
      rw [eq_top_iff]
      intro a _
      simpa using 𝔪.mul_mem_left a (hJ h1J)
    have hlt : J < J ⊔ Ideal.span {w} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hw_in : w ∈ J ⊔ Ideal.span {w} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self w)
      rw [← heq] at hw_in
      exact hw_not_J hw_in
    have hJ' : J ⊔ Ideal.span {w} ≤ 𝔪 :=
      sup_le hJ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hI hwI)))
    obtain ⟨ws, hws⟩ := ih (J ⊔ Ideal.span {w}) hlt hJ'
    refine ⟨w :: ws, ⟨hw_reg, hws.1⟩, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hwI
      · exact hws.2.1 a ha'
    · rintro ⟨u, huI, hu_reg⟩
      apply hws.2.2
      refine ⟨u, huI, ?_⟩
      simpa [idealOfList, sup_assoc] using hu_reg
  · exact ⟨[], trivial, fun _ h ↦ by simp at h, by simpa [idealOfList] using hex⟩

/-- Krull's intersection theorem along a single element of the maximal ideal of a Noetherian local
ring. -/
private lemma krull_intersection_ideal {A : Type*} [CommRing A] [IsNoetherianRing A]
    {𝔪 : Ideal A} [𝔪.IsPrime] (hlocal : ∀ Q : Ideal A, Q.IsPrime → Q ≤ 𝔪)
    (J : Ideal A) {y : A} (hy : y ∈ 𝔪) {z : A}
    (hz : ∀ m : ℕ, z ∈ J ⊔ Ideal.span {y ^ m}) : z ∈ J := by
  have hex_inv : ∀ a : A, ∃ v : A, v * (1 - y * a) = 1 := by
    intro a
    by_contra hno
    push_neg at hno
    have hnot_top : Ideal.span {1 - y * a} ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ Ideal.span {1 - y * a} := htop ▸ Submodule.mem_top
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h1
      exact hno v (by rw [mul_comm]; exact hv.symm)
    obtain ⟨Q, hQmax, hleQ⟩ := Ideal.exists_le_maximal (Ideal.span {1 - y * a}) hnot_top
    have hQle : Q ≤ 𝔪 := hlocal Q hQmax.isPrime
    have hmem1 : 1 - y * a ∈ 𝔪 := hQle (hleQ (Ideal.mem_span_singleton_self _))
    have hmem2 : y * a ∈ 𝔪 := 𝔪.mul_mem_right a hy
    have h1m : (1 : A) ∈ 𝔪 := by
      have h := 𝔪.add_mem hmem1 hmem2
      simpa using h
    apply (inferInstance : 𝔪.IsPrime).ne_top
    rw [eq_top_iff]
    intro r _
    simpa using 𝔪.mul_mem_left r h1m
  let S_col : Set (Ideal A) := Set.range fun m : ℕ ↦ colonElem J (y ^ m)
  obtain ⟨K_max, ⟨M, hM⟩, hKmax⟩ := ideal_wf_gt.has_min S_col ⟨colonElem J (y ^ 0), 0, rfl⟩
  have hstab : ∀ x : A, x * y ^ (M + 1) ∈ J → x * y ^ M ∈ J := by
    intro x hx
    have hle : colonElem J (y ^ M) ≤ colonElem J (y ^ (M + 1)) := by
      intro a (ha : a * y ^ M ∈ J)
      change a * y ^ (M + 1) ∈ J
      rw [pow_succ, ← mul_assoc]
      exact J.mul_mem_right y ha
    have heq : colonElem J (y ^ M) = colonElem J (y ^ (M + 1)) := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (hKmax (colonElem J (y ^ (M + 1))) ⟨M + 1, rfl⟩ (hM ▸ hlt)).elim
      · exact heq
    have hx' : x ∈ colonElem J (y ^ (M + 1)) := hx
    rw [← heq] at hx'
    exact hx'
  let N : Ideal A :=
    { carrier := {x : A | ∀ m : ℕ, x ∈ J ⊔ Ideal.span {y ^ m}}
      add_mem' := fun ha hb m ↦ (J ⊔ Ideal.span {y ^ m}).add_mem (ha m) (hb m)
      zero_mem' := fun m ↦ (J ⊔ Ideal.span {y ^ m}).zero_mem
      smul_mem' := fun c x hx m ↦ (J ⊔ Ideal.span {y ^ m}).smul_mem c (hx m) }
  have hN_step : ∀ x ∈ N, ∃ u ∈ N, x - y * u ∈ J := by
    intro x hx
    obtain ⟨j₀, hj₀, w₀, hw₀, hsum₀⟩ := Submodule.mem_sup.mp (hx (M + 1))
    obtain ⟨c₀, rfl⟩ := Ideal.mem_span_singleton.mp hw₀
    refine ⟨y ^ M * c₀, fun k ↦ ?_, ?_⟩
    · obtain ⟨j_k, hj_k, w_k, hw_k, hsum_k⟩ := Submodule.mem_sup.mp (hx (M + 1 + k))
      obtain ⟨c_k, rfl⟩ := Ideal.mem_span_singleton.mp hw_k
      have hdiff1 : (c₀ - y ^ k * c_k) * y ^ (M + 1) ∈ J := by
        have heq : (c₀ - y ^ k * c_k) * y ^ (M + 1) = j_k - j₀ := by
          have h1 : y ^ (M + 1) * c₀ - y ^ (M + 1 + k) * c_k = j_k - j₀ := by
            calc y ^ (M + 1) * c₀ - y ^ (M + 1 + k) * c_k
                = (j₀ + y ^ (M + 1) * c₀) - j₀ - (j_k + y ^ (M + 1 + k) * c_k) + j_k := by abel
              _ = x - j₀ - x + j_k := by rw [hsum₀, hsum_k]
              _ = j_k - j₀ := by abel
          rw [sub_mul, mul_comm c₀ (y ^ (M + 1)), ← h1, pow_add y (M + 1) k,
            mul_assoc (y ^ (M + 1)) (y ^ k) c_k, mul_comm (y ^ (M + 1)) (y ^ k * c_k)]
        rw [heq]
        exact J.sub_mem hj_k hj₀
      have hdiff2 : (c₀ - y ^ k * c_k) * y ^ M ∈ J := hstab _ hdiff1
      have hrew : y ^ M * c₀ = (c₀ - y ^ k * c_k) * y ^ M + y ^ k * (y ^ M * c_k) := by
        rw [sub_mul, mul_comm c₀ (y ^ M), mul_assoc (y ^ k) c_k (y ^ M),
          mul_comm c_k (y ^ M), sub_add_cancel]
      rw [hrew]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff2)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨y ^ M * c_k, rfl⟩))
    · have heq : x - y * (y ^ M * c₀) = j₀ := by
        rw [← hsum₀, ← mul_assoc, ← pow_succ', add_sub_cancel_right]
      rw [heq]
      exact hj₀
  have hspan_insert : ∀ (x₀ : A) (s : Set A),
      Ideal.span (insert x₀ s) = Ideal.span {x₀} ⊔ Ideal.span s := by
    intro x₀ s
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro u (rfl | hu)
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      · exact Ideal.mem_sup_right (Ideal.subset_span hu)
    · exact sup_le (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (Ideal.span_mono (Set.subset_insert _ _))
  have hnak : ∀ S : Finset A,
      (∀ x ∈ S, ∃ u ∈ Ideal.span (S : Set A), x - y * u ∈ J) →
      Ideal.span (S : Set A) ≤ J := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert x₀ S hx₀ ih =>
      intro hgen
      obtain ⟨u₀, hu₀_mem, hu₀_J⟩ := hgen x₀ (Finset.mem_insert_self x₀ S)
      rw [Finset.coe_insert, hspan_insert] at hu₀_mem
      obtain ⟨t₀, ht₀, w₀, hw₀, hsum₀⟩ := Submodule.mem_sup.mp hu₀_mem
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp ht₀
      obtain ⟨v, hv⟩ := hex_inv a
      have hx₀_mod : x₀ - y * (v * w₀) ∈ J := by
        have h1 : (1 - y * a) * x₀ - y * w₀ = x₀ - y * (x₀ * a + w₀) := by
          rw [sub_mul, one_mul, mul_add, mul_assoc y a x₀, mul_comm a x₀]
          abel
        have h2 : (1 - y * a) * x₀ - y * w₀ ∈ J := by
          rw [h1, hsum₀]
          exact hu₀_J
        have h3 : x₀ - y * (v * w₀) = v * ((1 - y * a) * x₀ - y * w₀) := by
          calc x₀ - y * (v * w₀)
              = 1 * x₀ - y * (v * w₀) := by rw [one_mul]
            _ = (v * (1 - y * a)) * x₀ - y * (v * w₀) := by rw [hv]
            _ = v * ((1 - y * a) * x₀) - v * (y * w₀) := by rw [mul_assoc, mul_left_comm y v w₀]
            _ = v * ((1 - y * a) * x₀ - y * w₀) := (mul_sub v _ _).symm
        rw [h3]
        exact J.mul_mem_left v h2
      have hS_le : Ideal.span (S : Set A) ≤ J := by
        apply ih
        intro x hxS
        obtain ⟨u, hu_mem, hu_J⟩ := hgen x (Finset.mem_insert_of_mem hxS)
        rw [Finset.coe_insert, hspan_insert] at hu_mem
        obtain ⟨t, ht, w, hw, hsum⟩ := Submodule.mem_sup.mp hu_mem
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ht
        refine ⟨(y * b) * (v * w₀) + w,
          Ideal.add_mem _ (Ideal.mul_mem_left _ (y * b) (Ideal.mul_mem_left _ v hw₀)) hw, ?_⟩
        have heq : x - y * ((y * b) * (v * w₀) + w) =
            (x - y * (x₀ * b + w)) + (y * b) * (x₀ - y * (v * w₀)) := by
          have t1 : y * (x₀ * b) = (y * b) * x₀ := by rw [mul_comm x₀ b, ← mul_assoc]
          have t2 : y * ((y * b) * (v * w₀)) = (y * b) * (y * (v * w₀)) :=
            mul_left_comm y (y * b) (v * w₀)
          rw [mul_add, mul_add, mul_sub, t1, t2]
          abel
        rw [heq, hsum]
        exact J.add_mem hu_J (J.mul_mem_left (y * b) hx₀_mod)
      rw [Finset.coe_insert, hspan_insert]
      refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) hS_le
      have hrew : x₀ = (x₀ - y * (v * w₀)) + y * (v * w₀) := (sub_add_cancel x₀ _).symm
      rw [hrew]
      exact J.add_mem hx₀_mod (J.mul_mem_left y (J.mul_mem_left v (hS_le hw₀)))
  obtain ⟨S, hS⟩ := (inferInstance : IsNoetherian A A).noetherian N
  have hS_eq : Ideal.span (S : Set A) = N := hS
  have hN_le_J : N ≤ J := by
    rw [← hS_eq]
    apply hnak S
    intro x hxS
    have hxN : x ∈ N := hS_eq ▸ Ideal.subset_span hxS
    obtain ⟨u, huN, huJ⟩ := hN_step x hxN
    exact ⟨u, hS_eq.symm ▸ huN, huJ⟩
  exact hN_le_J hz

/-- Matsumura Theorem 17.2: if `P` is an associated prime of `J` and `ys` is a `J`-regular
sequence inside `𝔪`, then `P.height + ys.length ≤ 𝔪.height`. -/
private lemma matsumura_17_2 {A : Type*} [CommRing A] [IsNoetherianRing A]
    {𝔪 : Ideal A} [𝔪.IsPrime] (hlocal : ∀ Q : Ideal A, Q.IsPrime → Q ≤ 𝔪) :
    ∀ (ys : List A) (J P : Ideal A) (z : A),
      IsIdealRegSeq J ys →
      (∀ y ∈ ys, y ∈ 𝔪) →
      P.IsPrime →
      z ∉ J →
      P = colonElem J z →
      P.height + (ys.length : ℕ∞) ≤ 𝔪.height := by
  intro ys
  induction ys with
  | nil =>
    intro J P z _ _ hP_prime _ _
    simpa using Ideal.height_mono (hlocal P hP_prime)
  | cons y ys ih =>
    intro J P z hreg hmem hP_prime hz hP_eq
    classical
    have hy_mem : y ∈ 𝔪 := hmem y (by simp)
    have hex : ∃ n : ℕ, z ∉ J ⊔ Ideal.span {y ^ n} := by
      by_contra hall
      push_neg at hall
      exact hz (krull_intersection_ideal hlocal J hy_mem hall)
    let n : ℕ := Nat.find hex
    have hn_spec : z ∉ J ⊔ Ideal.span {y ^ n} := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro h0
      apply hn_spec
      rw [h0, pow_zero]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨z, by simp⟩)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hz_in : z ∈ J ⊔ Ideal.span {y ^ m} := by
      have hlt : m < n := by omega
      have hnot := Nat.find_min hex hlt
      push_neg at hnot
      exact hnot
    have hz_out : z ∉ J ⊔ Ideal.span {y ^ (m + 1)} := by
      simpa [hm] using hn_spec
    obtain ⟨j, hj, u, hu, hsum⟩ := Submodule.mem_sup.mp hz_in
    obtain ⟨z', rfl⟩ := Ideal.mem_span_singleton.mp hu
    have hz'_not : z' ∉ J ⊔ Ideal.span {y} := by
      intro hz'
      obtain ⟨j', hj', v, hv, hsum'⟩ := Submodule.mem_sup.mp hz'
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
      apply hz_out
      have h1 : z = (j + y ^ m * j') + y ^ (m + 1) * w := by
        rw [← hsum, ← hsum', mul_add, pow_succ, mul_assoc, ← add_assoc]
      rw [h1]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (J.add_mem hj (J.mul_mem_left _ hj')))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩))
    have hP_le : P ≤ colonElem (J ⊔ Ideal.span {y}) z' := by
      intro a haP
      rw [hP_eq, mem_colonElem] at haP
      have hym : y ^ m * (a * z') ∈ J := by
        have h1 : y ^ m * (a * z') = a * z - a * j := by
          rw [← hsum, mul_add, add_sub_cancel_left, mul_left_comm]
        rw [h1]
        exact J.sub_mem haP (J.mul_mem_left a hj)
      have haz' : a * z' ∈ J := isRegOn_pow hreg.1 m (a * z') hym
      exact Ideal.mem_sup_left haz'
    have hy_in_col : y ∈ colonElem (J ⊔ Ideal.span {y}) z' :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨z', rfl⟩)
    obtain ⟨P₁, w, hw_not, hP₁_prime, hle₁, hP₁_eq⟩ :=
      exists_prime_colonElem_ge (J ⊔ Ideal.span {y}) hz'_not
    have hP_le_P₁ : P ≤ P₁ := hP_le.trans hle₁
    have hy_not_P : y ∉ P := by
      intro hyP
      rw [hP_eq, mem_colonElem] at hyP
      exact hz (hreg.1 z hyP)
    have hP_lt_P₁ : P < P₁ :=
      lt_of_le_of_ne hP_le_P₁ (fun heq ↦ hy_not_P (heq ▸ hle₁ hy_in_col))
    haveI : P.IsPrime := hP_prime
    haveI : P₁.IsPrime := hP₁_prime
    have hih : P₁.height + (ys.length : ℕ∞) ≤ 𝔪.height :=
      ih (J ⊔ Ideal.span {y}) P₁ w hreg.2 (fun a ha ↦ hmem a (by simp [ha]))
        hP₁_prime hw_not hP₁_eq
    have hstep : P.height + 1 ≤ P₁.height := prime_height_add_one_le hP_lt_P₁
    calc P.height + ((y :: ys).length : ℕ∞)
        = (P.height + 1) + (ys.length : ℕ∞) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [add_comm (ys.length : ℕ∞) 1, ← add_assoc]
      _ ≤ P₁.height + (ys.length : ℕ∞) := add_le_add hstep le_rfl
      _ ≤ 𝔪.height := hih

private def prefixList {A : Type*} (h : ℕ → A) : ℕ → List A
  | 0 => []
  | k + 1 => prefixList h k ++ [h k]

private lemma prefixList_length {A : Type*} (h : ℕ → A) (k : ℕ) :
    (prefixList h k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixList, ih]

private lemma mem_prefixList {A : Type*} {h : ℕ → A} {k : ℕ} {x : A} :
    x ∈ prefixList h k ↔ ∃ i < k, h i = x := by
  induction k with
  | zero => simp [prefixList]
  | succ k ih =>
    simp only [prefixList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr rfl

/-- Regularity of a system of parameters in a Noetherian local `K`-algebra (`CharZero K`)
whose maximal ideal has height `≤ a` and contains a regular sequence of length `a` in `I`. -/
private lemma isIdealRegSeq_of_height_eq {K A : Type*} [Field K] [CharZero K]
    [CommRing A] [Algebra K A] [IsNoetherianRing A]
    {𝔪 I : Ideal A} [𝔪.IsPrime] (hlocal : ∀ Q : Ideal A, Q.IsPrime → Q ≤ 𝔪)
    (hI : I ≤ 𝔪) {a : ℕ} (hht : 𝔪.height ≤ (a : ℕ∞))
    {reg : List A} (hreg_len : reg.length = a)
    (hreg : IsIdealRegSeq ⊥ reg) (hreg_mem : ∀ x ∈ reg, x ∈ I)
    (h : ℕ → A) (hh_mem : ∀ i < a, h i ∈ I)
    (hh_ht : ∀ k < a, ∀ P : Ideal A, P.IsPrime →
      idealOfList (prefixList h (k + 1)) ≤ P → ((k + 1 : ℕ) : ℕ∞) ≤ P.height) :
    IsIdealRegSeq ⊥ (prefixList h a) := by
  have h𝔪_ne : 𝔪 ≠ ⊤ := (inferInstance : 𝔪.IsPrime).ne_top
  have hreg_le_𝔪 : idealOfList reg ≤ 𝔪 := (idealOfList_le hreg_mem).trans hI
  obtain ⟨ws₀, hws₀⟩ := exists_extend_to_maxIdealRegSeq h𝔪_ne hI (idealOfList reg) hreg_le_𝔪
  have hreg_max : IsMaxIdealRegSeqIn I ⊥ (reg ++ ws₀) := by
    refine ⟨(isIdealRegSeq_append ⊥ reg ws₀).mpr ⟨hreg, by simpa using hws₀.1⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hreg_mem x hx1
      · exact hws₀.2.1 x hx2
    · simpa [idealOfList_append] using hws₀.2.2
  have hstep : ∀ k ≤ a, IsIdealRegSeq ⊥ (prefixList h k) := by
    intro k
    induction k with
    | zero =>
      intro _
      trivial
    | succ k ih =>
      intro hka
      have hk_lt : k < a := Nat.lt_of_succ_le hka
      have hprev : IsIdealRegSeq ⊥ (prefixList h k) := ih (Nat.le_of_lt hk_lt)
      rw [prefixList, isIdealRegSeq_append]
      refine ⟨hprev, ?_, trivial⟩
      intro r hr
      by_contra hr_not
      rw [bot_sup_eq] at hr hr_not
      obtain ⟨P, w, hw_not, hP_prime, hle, hP_eq⟩ :=
        exists_prime_colonElem_ge (idealOfList (prefixList h k)) hr_not
      have hP_ge : idealOfList (prefixList h (k + 1)) ≤ P := by
        rw [prefixList, idealOfList_append, idealOfList_singleton]
        exact sup_le ((le_colonElem _ r).trans hle) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hle hr)))
      have hP_ht : ((k + 1 : ℕ) : ℕ∞) ≤ P.height := hh_ht k hk_lt P hP_prime hP_ge
      have hJk_le : idealOfList (prefixList h k) ≤ 𝔪 := by
        refine (idealOfList_le fun x hx ↦ ?_).trans hI
        obtain ⟨i, hi, rfl⟩ := mem_prefixList.mp hx
        exact hh_mem i (lt_trans hi hk_lt)
      obtain ⟨ws, hws⟩ :=
        exists_extend_to_maxIdealRegSeq h𝔪_ne hI (idealOfList (prefixList h k)) hJk_le
      have hpref_max : IsMaxIdealRegSeqIn I ⊥ (prefixList h k ++ ws) := by
        refine ⟨(isIdealRegSeq_append ⊥ (prefixList h k) ws).mpr ⟨hprev, by simpa using hws.1⟩,
          ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · obtain ⟨i, hi, rfl⟩ := mem_prefixList.mp hx1
            exact hh_mem i (lt_trans hi hk_lt)
          · exact hws.2.1 x hx2
        · simpa [idealOfList_append] using hws.2.2
      have hlen_eq : (prefixList h k ++ ws).length = (reg ++ ws₀).length :=
        kaplansky_length_eq (K := K) I _ ⊥ (prefixList h k ++ ws) (reg ++ ws₀) rfl hpref_max hreg_max
      have hws_len : a ≤ k + ws.length := by
        simp only [List.length_append, prefixList_length, hreg_len] at hlen_eq
        omega
      have hmat : P.height + (ws.length : ℕ∞) ≤ 𝔪.height :=
        matsumura_17_2 hlocal ws (idealOfList (prefixList h k)) P w
          hws.1 (fun x hx ↦ hI (hws.2.1 x hx)) hP_prime hw_not hP_eq
      have hbad : ((a + 1 : ℕ) : ℕ∞) ≤ (a : ℕ∞) := by
        calc ((a + 1 : ℕ) : ℕ∞)
            ≤ ((k + 1 + ws.length : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
          _ = ((k + 1 : ℕ) : ℕ∞) + (ws.length : ℕ∞) := by norm_cast
          _ ≤ P.height + (ws.length : ℕ∞) := add_le_add hP_ht le_rfl
          _ ≤ 𝔪.height := hmat
          _ ≤ (a : ℕ∞) := hht
      have hbad' : a + 1 ≤ a := Nat.cast_le.mp hbad
      omega
  exact hstep a le_rfl

section RouteC

private lemma enat_add_left_cancel {a x y : ℕ∞} (ha : a ≠ ⊤) (h : a + x = a + y) : x = y := by
  cases a with
  | top => exact (ha rfl).elim
  | coe m =>
    cases x with
    | top =>
      cases y with
      | top => rfl
      | coe n =>
        simp only [add_top] at h
        norm_cast at h
    | coe n₁ =>
      cases y with
      | top =>
        simp only [add_top] at h
        norm_cast at h
      | coe n₂ =>
        norm_cast at h
        have : n₁ = n₂ := Nat.add_left_cancel h
        rw [this]

private lemma enat_coe_toNat {x : ℕ∞} (hx : x ≠ ⊤) : (x.toNat : ℕ∞) = x := by
  cases x with
  | top => exact (hx rfl).elim
  | coe n => rfl

private lemma mem_idealOfList_of_mem {A : Type*} [CommRing A] {xs : List A} {x : A}
    (hx : x ∈ xs) : x ∈ idealOfList xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_right (ih hy)

private def extendFin {A : Type*} [Zero A] {k : ℕ} (f : Fin k → A) (i : ℕ) : A :=
  if h : i < k then f ⟨i, h⟩ else 0

private lemma idealOfList_prefixList_extendFin {A : Type*} [CommRing A] {k : ℕ}
    (f : Fin k → A) :
    idealOfList (prefixList (extendFin f) k) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · refine idealOfList_le fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_prefixList.mp hx
    simp only [extendFin, dif_pos hi]
    exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine mem_idealOfList_of_mem (mem_prefixList.mpr ⟨i.val, i.isLt, ?_⟩)
    simp [extendFin, i.isLt]

private lemma idealOfList_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (xs : List A) :
    idealOfList (xs.map φ) = (idealOfList xs).map φ := by
  induction xs with
  | nil => simp [idealOfList]
  | cons x xs ih =>
    simp only [List.map_cons, idealOfList, ih, Ideal.map_sup, Ideal.map_span, Set.image_singleton]

private lemma prefixList_map {A B : Type*} (φ : A → B) (h : ℕ → A) (k : ℕ) :
    (prefixList h k).map φ = prefixList (φ ∘ h) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixList, ih]

/-! ### Localization basics at a prime ideal -/

private lemma mk'_eq_mk'_one_mul {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a : R) (s : P.primeCompl) :
    IsLocalization.mk' (Localization.AtPrime P) a s =
      IsLocalization.mk' (Localization.AtPrime P) 1 s *
        algebraMap R (Localization.AtPrime P) a := by
  apply (IsLocalization.map_units (Localization.AtPrime P) s).mul_right_cancel
  calc IsLocalization.mk' (Localization.AtPrime P) a s *
          algebraMap R (Localization.AtPrime P) s
      = algebraMap R (Localization.AtPrime P) a := IsLocalization.mk'_spec _ a s
    _ = algebraMap R (Localization.AtPrime P) 1 * algebraMap R (Localization.AtPrime P) a := by
        rw [map_one, one_mul]
    _ = (IsLocalization.mk' (Localization.AtPrime P) 1 s *
          algebraMap R (Localization.AtPrime P) s) *
          algebraMap R (Localization.AtPrime P) a := by
        rw [IsLocalization.mk'_spec]
    _ = (IsLocalization.mk' (Localization.AtPrime P) 1 s *
          algebraMap R (Localization.AtPrime P) a) *
          algebraMap R (Localization.AtPrime P) s := by
        rw [mul_right_comm]

private lemma mk'_add_mk' {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a₁ a₂ : R) (s₁ s₂ : P.primeCompl) :
    IsLocalization.mk' (Localization.AtPrime P) a₁ s₁ +
        IsLocalization.mk' (Localization.AtPrime P) a₂ s₂ =
      IsLocalization.mk' (Localization.AtPrime P) ((s₂ : R) * a₁ + (s₁ : R) * a₂) (s₁ * s₂) := by
  apply (IsLocalization.map_units (Localization.AtPrime P) (s₁ * s₂)).mul_right_cancel
  rw [IsLocalization.mk'_spec, add_mul, Submonoid.coe_mul, map_mul, map_add, map_mul, map_mul]
  have h1 : IsLocalization.mk' (Localization.AtPrime P) a₁ s₁ *
      (algebraMap R (Localization.AtPrime P) s₁ * algebraMap R (Localization.AtPrime P) s₂) =
      algebraMap R (Localization.AtPrime P) s₂ * algebraMap R (Localization.AtPrime P) a₁ := by
    rw [← mul_assoc, IsLocalization.mk'_spec, mul_comm]
  have h2 : IsLocalization.mk' (Localization.AtPrime P) a₂ s₂ *
      (algebraMap R (Localization.AtPrime P) s₁ * algebraMap R (Localization.AtPrime P) s₂) =
      algebraMap R (Localization.AtPrime P) s₁ * algebraMap R (Localization.AtPrime P) a₂ := by
    rw [mul_comm (algebraMap R _ s₁) (algebraMap R _ s₂), ← mul_assoc,
      IsLocalization.mk'_spec, mul_comm]
  rw [h1, h2]

private lemma mk'_mul_mk' {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (a₁ a₂ : R) (s₁ s₂ : P.primeCompl) :
    IsLocalization.mk' (Localization.AtPrime P) a₁ s₁ *
        IsLocalization.mk' (Localization.AtPrime P) a₂ s₂ =
      IsLocalization.mk' (Localization.AtPrime P) (a₁ * a₂) (s₁ * s₂) := by
  apply (IsLocalization.map_units (Localization.AtPrime P) (s₁ * s₂)).mul_right_cancel
  rw [IsLocalization.mk'_spec, Submonoid.coe_mul, map_mul, map_mul]
  calc IsLocalization.mk' (Localization.AtPrime P) a₁ s₁ *
          IsLocalization.mk' (Localization.AtPrime P) a₂ s₂ *
          (algebraMap R (Localization.AtPrime P) s₁ * algebraMap R (Localization.AtPrime P) s₂)
      = (IsLocalization.mk' (Localization.AtPrime P) a₁ s₁ *
          algebraMap R (Localization.AtPrime P) s₁) *
        (IsLocalization.mk' (Localization.AtPrime P) a₂ s₂ *
          algebraMap R (Localization.AtPrime P) s₂) := by
        rw [mul_assoc, mul_left_comm (IsLocalization.mk' _ a₂ s₂), ← mul_assoc]
    _ = algebraMap R (Localization.AtPrime P) a₁ * algebraMap R (Localization.AtPrime P) a₂ := by
        rw [IsLocalization.mk'_spec, IsLocalization.mk'_spec]

private lemma mem_map_localization_iff {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (I : Ideal R) (z : Localization.AtPrime P) :
    z ∈ I.map (algebraMap R (Localization.AtPrime P)) ↔
      ∃ a ∈ I, ∃ s : P.primeCompl, z = IsLocalization.mk' (Localization.AtPrime P) a s := by
  constructor
  · intro hz
    let K : Ideal (Localization.AtPrime P) :=
      { carrier := {w | ∃ a ∈ I, ∃ s : P.primeCompl,
          w = IsLocalization.mk' (Localization.AtPrime P) a s}
        zero_mem' := ⟨0, I.zero_mem, 1, by rw [IsLocalization.mk'_one, map_zero]⟩
        add_mem' := by
          rintro _ _ ⟨a₁, ha₁, s₁, rfl⟩ ⟨a₂, ha₂, s₂, rfl⟩
          exact ⟨(s₂ : R) * a₁ + (s₁ : R) * a₂,
            I.add_mem (I.mul_mem_left _ ha₁) (I.mul_mem_left _ ha₂), s₁ * s₂,
            mk'_add_mk' P a₁ a₂ s₁ s₂⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, s, rfl⟩
          obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
          exact ⟨r * a, I.mul_mem_left r ha, t * s, by
            change IsLocalization.mk' (Localization.AtPrime P) r t *
              IsLocalization.mk' (Localization.AtPrime P) a s = _
            exact mk'_mul_mk' P r a t s⟩ }
    have hle : I.map (algebraMap R (Localization.AtPrime P)) ≤ K :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ⟨a, ha, 1, (IsLocalization.mk'_one _ a).symm⟩
    exact hle hz
  · rintro ⟨a, ha, s, rfl⟩
    rw [mk'_eq_mk'_one_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha)

private lemma comap_map_localization {R : Type*} [CommRing R] {P Q : Ideal R}
    [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) :
    (P.map (algebraMap R (Localization.AtPrime Q))).comap
        (algebraMap R (Localization.AtPrime Q)) = P := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, s, heq⟩ := (mem_map_localization_iff Q P _).mp hx
    have hmul : algebraMap R (Localization.AtPrime Q) (x * (s : R)) =
        algebraMap R (Localization.AtPrime Q) a := by
      rw [map_mul, heq, IsLocalization.mk'_spec]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp hmul
    have hmem : ((c : R) * (s : R)) * x ∈ P := by
      have h1 : ((c : R) * (s : R)) * x = (c : R) * a := by
        rw [mul_assoc, mul_comm (s : R) x, hc]
      rw [h1]
      exact P.mul_mem_left (c : R) ha
    have hnot : (c : R) * (s : R) ∉ P := fun hcs ↦ (c * s).property (hPQ hcs)
    exact (‹P.IsPrime›.mem_or_mem hmem).resolve_left hnot
  · exact Ideal.le_comap_map

private lemma mk'_eq_mk'_iff_algebraMap_mul {R : Type*} [CommRing R] (Q : Ideal R) [Q.IsPrime]
    {a b : R} {s t : Q.primeCompl}
    (heq : IsLocalization.mk' (Localization.AtPrime Q) a s =
      IsLocalization.mk' (Localization.AtPrime Q) b t) :
    algebraMap R (Localization.AtPrime Q) ((t : R) * a) =
      algebraMap R (Localization.AtPrime Q) ((s : R) * b) := by
  have h1 := congrArg (· * (algebraMap R (Localization.AtPrime Q) (s : R) *
      algebraMap R (Localization.AtPrime Q) (t : R))) heq
  have lhs : IsLocalization.mk' (Localization.AtPrime Q) a s *
      (algebraMap R (Localization.AtPrime Q) (s : R) *
        algebraMap R (Localization.AtPrime Q) (t : R)) =
      algebraMap R (Localization.AtPrime Q) ((t : R) * a) := by
    rw [← mul_assoc, IsLocalization.mk'_spec, mul_comm, ← map_mul]
  have rhs : IsLocalization.mk' (Localization.AtPrime Q) b t *
      (algebraMap R (Localization.AtPrime Q) (s : R) *
        algebraMap R (Localization.AtPrime Q) (t : R)) =
      algebraMap R (Localization.AtPrime Q) ((s : R) * b) := by
    rw [mul_comm (algebraMap R _ (s : R)) (algebraMap R _ (t : R)), ← mul_assoc,
      IsLocalization.mk'_spec, mul_comm, ← map_mul]
  rwa [lhs, rhs] at h1

private lemma isPrime_map_localization {R : Type*} [CommRing R] {P Q : Ideal R}
    [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) :
    (P.map (algebraMap R (Localization.AtPrime Q))).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : R) ∈ Ideal.comap (algebraMap R (Localization.AtPrime Q))
        (P.map (algebraMap R (Localization.AtPrime Q))) := by
      change algebraMap R (Localization.AtPrime Q) 1 ∈
        P.map (algebraMap R (Localization.AtPrime Q))
      rw [htop]
      exact Submodule.mem_top
    rw [comap_map_localization hPQ] at h1
    exact ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  · intro z₁ z₂ hz
    obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z₁
    obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z₂
    rw [mk'_mul_mk'] at hz
    obtain ⟨b, hb, t, heq⟩ := (mem_map_localization_iff Q P _).mp hz
    have hmul := mk'_eq_mk'_iff_algebraMap_mul Q heq
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp hmul
    have hmem : ((c : R) * (t : R)) * (a₁ * a₂) ∈ P := by
      rw [mul_assoc, hc]
      exact P.mul_mem_left _ (P.mul_mem_left _ hb)
    have hnot : (c : R) * (t : R) ∉ P := fun hct ↦ (c * t).property (hPQ hct)
    have ha : a₁ * a₂ ∈ P := (‹P.IsPrime›.mem_or_mem hmem).resolve_left hnot
    rcases ‹P.IsPrime›.mem_or_mem ha with ha₁ | ha₂
    · exact Or.inl ((mem_map_localization_iff Q P _).mpr ⟨a₁, ha₁, s₁, rfl⟩)
    · exact Or.inr ((mem_map_localization_iff Q P _).mpr ⟨a₂, ha₂, s₂, rfl⟩)

private lemma map_comap_localization {R : Type*} [CommRing R] (Q : Ideal R) [Q.IsPrime]
    (J : Ideal (Localization.AtPrime Q)) :
    (J.comap (algebraMap R (Localization.AtPrime Q))).map
        (algebraMap R (Localization.AtPrime Q)) = J := by
  apply le_antisymm Ideal.map_comap_le
  intro z hz
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
  have ha : a ∈ J.comap (algebraMap R (Localization.AtPrime Q)) := by
    change algebraMap R (Localization.AtPrime Q) a ∈ J
    rw [← IsLocalization.mk'_spec (Localization.AtPrime Q) a s]
    exact J.mul_mem_right _ hz
  exact (mem_map_localization_iff Q _ _).mpr ⟨a, ha, s, rfl⟩

private lemma isNoetherianRing_localization_atPrime {R : Type*} [CommRing R] [IsNoetherianRing R]
    (Q : Ideal R) [Q.IsPrime] :
    IsNoetherianRing (Localization.AtPrime Q) := by
  classical
  refine ⟨fun J ↦ ?_⟩
  obtain ⟨S, hS⟩ := (inferInstance : IsNoetherian R R).noetherian
    (Ideal.comap (algebraMap R (Localization.AtPrime Q)) J)
  refine ⟨S.image (algebraMap R (Localization.AtPrime Q)), ?_⟩
  rw [Finset.coe_image]
  change Ideal.span (algebraMap R (Localization.AtPrime Q) '' (S : Set R)) = J
  rw [← Ideal.map_span]
  exact (congrArg (Ideal.map (algebraMap R (Localization.AtPrime Q))) hS).trans
    (map_comap_localization Q J)

private lemma prime_le_maximal_localization {R : Type*} [CommRing R] (Q : Ideal R) [Q.IsPrime]
    (P' : Ideal (Localization.AtPrime Q)) [P'.IsPrime] :
    P' ≤ Q.map (algebraMap R (Localization.AtPrime Q)) := by
  rw [← map_comap_localization Q P']
  refine Ideal.map_mono fun x hx ↦ ?_
  by_contra hxQ
  have hu : IsUnit (algebraMap R (Localization.AtPrime Q) x) :=
    IsLocalization.map_units (Localization.AtPrime Q) (⟨x, hxQ⟩ : Q.primeCompl)
  exact ‹P'.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P' hx hu)

private lemma isRegOn_map_localization {R : Type*} [CommRing R] (Q : Ideal R) [Q.IsPrime]
    {J : Ideal R} {x : R} (hx : IsRegOn J x) :
    IsRegOn (J.map (algebraMap R (Localization.AtPrime Q)))
      (algebraMap R (Localization.AtPrime Q) x) := by
  intro z hz
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
  have hmul : algebraMap R (Localization.AtPrime Q) x *
      IsLocalization.mk' (Localization.AtPrime Q) r s =
      IsLocalization.mk' (Localization.AtPrime Q) (x * r) s := by
    rw [← IsLocalization.mk'_one (M := Q.primeCompl) (Localization.AtPrime Q) x,
      mk'_mul_mk', one_mul]
  rw [hmul] at hz
  obtain ⟨a, ha, t, heq⟩ := (mem_map_localization_iff Q J _).mp hz
  have hmul2 := mk'_eq_mk'_iff_algebraMap_mul Q heq
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp hmul2
  have hmem : x * ((c : R) * (t : R) * r) ∈ J := by
    have h1 : x * ((c : R) * (t : R) * r) = (c : R) * ((s : R) * a) := by
      rw [← hc]
      rw [mul_assoc, mul_left_comm x (c : R), mul_left_comm x (t : R)]
    rw [h1]
    exact J.mul_mem_left _ (J.mul_mem_left _ ha)
  have hreg : (c : R) * (t : R) * r ∈ J := hx _ hmem
  refine (mem_map_localization_iff Q J _).mpr ⟨(c : R) * (t : R) * r, hreg, c * t * s, ?_⟩
  apply (IsLocalization.map_units (Localization.AtPrime Q) (c * t * s)).mul_right_cancel
  rw [IsLocalization.mk'_spec]
  calc IsLocalization.mk' (Localization.AtPrime Q) r s *
          algebraMap R (Localization.AtPrime Q) ((c * t * s : Q.primeCompl) : R)
      = IsLocalization.mk' (Localization.AtPrime Q) r s *
          (algebraMap R (Localization.AtPrime Q) ((c * t : Q.primeCompl) : R) *
            algebraMap R (Localization.AtPrime Q) s) := by
        simp only [Submonoid.coe_mul, map_mul]
    _ = algebraMap R (Localization.AtPrime Q) ((c * t : Q.primeCompl) : R) *
          (IsLocalization.mk' (Localization.AtPrime Q) r s *
            algebraMap R (Localization.AtPrime Q) s) := by
        rw [mul_left_comm]
    _ = algebraMap R (Localization.AtPrime Q) ((c : R) * (t : R) * r) := by
        rw [IsLocalization.mk'_spec, Submonoid.coe_mul, map_mul, map_mul, map_mul]

private lemma isIdealRegSeq_map_localization {R : Type*} [CommRing R] (Q : Ideal R) [Q.IsPrime]
    {J : Ideal R} {xs : List R} (hreg : IsIdealRegSeq J xs) :
    IsIdealRegSeq (J.map (algebraMap R (Localization.AtPrime Q)))
      (xs.map (algebraMap R (Localization.AtPrime Q))) := by
  induction xs generalizing J with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨isRegOn_map_localization Q hreg.1, ?_⟩
    have hsup : J.map (algebraMap R (Localization.AtPrime Q)) ⊔
        Ideal.span {algebraMap R (Localization.AtPrime Q) x} =
        (J ⊔ Ideal.span {x}).map (algebraMap R (Localization.AtPrime Q)) := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    rw [hsup]
    exact ih hreg.2

/-- Canonical `R_P`-linear equivalence `R_P ⧸ (I · R_P) ≃ₗ[R_P] (R ⧸ I)_P`. -/
private noncomputable def localizedQuotEquiv {R : Type*} [CommRing R] (I P : Ideal R) [P.IsPrime] :
    (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) ≃ₗ[Localization.AtPrime P]
      LocalizedModule P.primeCompl (R ⧸ I) := by
  let mk_loc : Localization.AtPrime P →ₗ[Localization.AtPrime P]
      LocalizedModule P.primeCompl (R ⧸ I) :=
    { toFun := fun z ↦ z • LocalizedModule.mk (1 : R ⧸ I) 1
      map_add' := fun z₁ z₂ ↦ add_smul z₁ z₂ _
      map_smul' := fun c z ↦ by
        change (c * z) • LocalizedModule.mk (1 : R ⧸ I) 1 =
          c • z • LocalizedModule.mk (1 : R ⧸ I) 1
        exact mul_smul c z _ }
  have hsurj : Function.Surjective mk_loc := by
    intro w
    induction w using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨Localization.mk a s, ?_⟩
      change (Localization.mk a s : Localization.AtPrime P) •
          LocalizedModule.mk (1 : R ⧸ I) 1 = LocalizedModule.mk (Ideal.Quotient.mk I a) s
      rw [LocalizedModule.mk_smul_mk]
      simp [Algebra.smul_def]
  have hker : LinearMap.ker mk_loc = I.map (algebraMap R (Localization.AtPrime P)) := by
    ext z
    rw [LinearMap.mem_ker]
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    change (IsLocalization.mk' (Localization.AtPrime P) a s) •
        LocalizedModule.mk (1 : R ⧸ I) (1 : P.primeCompl) = 0 ↔
      IsLocalization.mk' (Localization.AtPrime P) a s ∈ I.map (algebraMap R (Localization.AtPrime P))
    rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
    simp only [Algebra.smul_def, mul_one]
    rw [show (0 : LocalizedModule P.primeCompl (R ⧸ I)) = LocalizedModule.mk 0 1 from
      (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq, Localization.mk_eq_mk']
    constructor
    · rintro ⟨u, hu⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def] at hu
      change Ideal.Quotient.mk I (u : R) * Ideal.Quotient.mk I a = 0 at hu
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
      refine (mem_map_localization_iff P I _).mpr ⟨(u : R) * a, hu, u * s, ?_⟩
      apply (IsLocalization.map_units (Localization.AtPrime P) (u * s)).mul_right_cancel
      rw [IsLocalization.mk'_spec, Submonoid.coe_mul, map_mul, map_mul, mul_left_comm,
        IsLocalization.mk'_spec]
    · intro hz
      obtain ⟨b, hb, t, heq⟩ := (mem_map_localization_iff P I _).mp hz
      have hmul := mk'_eq_mk'_iff_algebraMap_mul P heq
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hmul
      refine ⟨c * t, ?_⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def]
      change Ideal.Quotient.mk I ((c * t : P.primeCompl) : R) * Ideal.Quotient.mk I a = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submonoid.coe_mul, mul_assoc, hc]
      exact I.mul_mem_left _ (I.mul_mem_left _ hb)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective mk_loc hsurj)

private lemma length_localized_quotient_prime' {R : Type*} [CommRing R] (p q : Ideal R) [p.IsPrime] :
    (q = p → Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ q)) = 1) ∧
    (¬ q ≤ p → Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ q)) = 0) := by
  constructor
  · rintro rfl
    have hmax_eq : q.map (algebraMap R (Localization.AtPrime q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
      ext z
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime q) q a s,
        mem_map_localization_iff]
      constructor
      · rintro ⟨b, hb, t, heq⟩
        have hmul := mk'_eq_mk'_iff_algebraMap_mul q heq
        obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl (Localization.AtPrime q)).mp hmul
        have hmem : ((c : R) * (t : R)) * a ∈ q := by
          rw [mul_assoc, hc]
          exact q.mul_mem_left _ (q.mul_mem_left _ hb)
        exact (‹q.IsPrime›.mem_or_mem hmem).resolve_left (c * t).property
      · intro ha
        exact ⟨a, ha, s, rfl⟩
    let e := (localizedQuotEquiv q q).symm.trans (Submodule.quotEquivOfEq _ _ hmax_eq)
    rw [e.length_eq]
    have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).IsMaximal :=
      IsLocalRing.maximalIdeal.isMaximal _
    have hsimple : IsSimpleModule (Localization.AtPrime q)
        (Localization.AtPrime q ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime q)) := by
      rw [isSimpleModule_iff_quot_maximal]
      exact ⟨IsLocalRing.maximalIdeal _, hmax, ⟨LinearEquiv.refl _ _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  · intro hnot
    have hsub : Subsingleton (LocalizedModule p.primeCompl (R ⧸ q)) := by
      rw [subsingleton_iff]
      intro w₁ w₂
      obtain ⟨s, hsq, hsnot⟩ := not_le_iff_exists_mem_notMem.mp hnot
      have h0 : ∀ w : LocalizedModule p.primeCompl (R ⧸ q), w = 0 := fun w ↦ by
        induction w using LocalizedModule.induction_on with
        | h y t =>
          rw [show (0 : LocalizedModule p.primeCompl (R ⧸ q)) = LocalizedModule.mk 0 1 from
            (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
          refine ⟨⟨s, hsnot⟩, ?_⟩
          simp only [one_smul, smul_zero]
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk q (s * a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact q.mul_mem_right a hsq
      rw [h0 w₁, h0 w₂]
    exact Module.length_eq_zero

private noncomputable def localizedMapLinear {R M₁ M₂ : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] (φ : M₁ →ₗ[R] M₂) :
    LocalizedModule P.primeCompl M₁ →ₗ[Localization.AtPrime P] LocalizedModule P.primeCompl M₂ where
  toFun := LocalizedModule.map P.primeCompl φ
  map_add' := map_add _
  map_smul' c z := by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
    induction z using LocalizedModule.induction_on with
    | h y t =>
      rw [← Localization.mk_eq_mk']
      change LocalizedModule.map P.primeCompl φ
          ((Localization.mk a s : Localization.AtPrime P) • LocalizedModule.mk y t) =
        (Localization.mk a s : Localization.AtPrime P) •
          LocalizedModule.map P.primeCompl φ (LocalizedModule.mk y t)
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
        LocalizedModule.mk_smul_mk, LinearMap.map_smul]

/-- Exact sequence `0 → (R ⧸ (J : x))_P → (R ⧸ J)_P → (R ⧸ (J ⊔ (x)))_P → 0` of `R_P`-modules. -/
private lemma localized_colon_exact {R : Type*} [CommRing R] (P J : Ideal R) [P.IsPrime] (x : R) :
    ∃ (f : LocalizedModule P.primeCompl (R ⧸ colonElem J x) →ₗ[Localization.AtPrime P]
            LocalizedModule P.primeCompl (R ⧸ J))
      (g : LocalizedModule P.primeCompl (R ⧸ J) →ₗ[Localization.AtPrime P]
            LocalizedModule P.primeCompl (R ⧸ (J ⊔ Ideal.span {x}))),
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  let q : Ideal R := colonElem J x
  let J' : Ideal R := J ⊔ Ideal.span {x}
  let mulBase : R →ₗ[R] R ⧸ J :=
    { toFun := fun a ↦ Ideal.Quotient.mk J (a * x)
      map_add' := fun a b ↦ by rw [add_mul, map_add]
      map_smul' := fun r a ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc]
        rfl }
  have hker_le : q ≤ LinearMap.ker mulBase := by
    intro a ha
    change Ideal.Quotient.mk J (a * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let fBase : R ⧸ q →ₗ[R] R ⧸ J := Submodule.liftQ q mulBase hker_le
  let gBase : R ⧸ J →ₗ[R] R ⧸ J' :=
    { toFun := Ideal.Quotient.factor (le_sup_left : J ≤ J')
      map_add' := map_add _
      map_smul' := fun r y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl }
  let f := localizedMapLinear P fBase
  let g := localizedMapLinear P gBase
  refine ⟨f, g, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      change LocalizedModule.map P.primeCompl fBase
          (LocalizedModule.mk (Ideal.Quotient.mk q a) s) = 0 at hz
      rw [LocalizedModule.map_mk,
        show (0 : LocalizedModule P.primeCompl (R ⧸ J)) = LocalizedModule.mk 0 1 from
          (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq] at hz
      obtain ⟨u, hu⟩ := hz
      simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def] at hu
      have hua : (u : R) * (a * x) ∈ J := by
        change Ideal.Quotient.mk J (u : R) * Ideal.Quotient.mk J (a * x) = 0 at hu
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
        exact hu
      have huq : (u : R) * a ∈ q := by
        rw [mem_colonElem, mul_assoc]
        exact hua
      rw [show (0 : LocalizedModule P.primeCompl (R ⧸ q)) = LocalizedModule.mk 0 1 from
        (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
      refine ⟨u, ?_⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def]
      change Ideal.Quotient.mk q (u : R) * Ideal.Quotient.mk q a = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact huq
  · intro w
    induction w using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨LocalizedModule.mk (Ideal.Quotient.mk J a) s, ?_⟩
      change LocalizedModule.map P.primeCompl gBase
          (LocalizedModule.mk (Ideal.Quotient.mk J a) s) = _
      rw [LocalizedModule.map_mk]
      rfl
  · rw [LinearMap.exact_iff]
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    induction w using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      constructor
      · intro hw
        change LocalizedModule.map P.primeCompl gBase
            (LocalizedModule.mk (Ideal.Quotient.mk J a) s) = 0 at hw
        rw [LocalizedModule.map_mk,
          show (0 : LocalizedModule P.primeCompl (R ⧸ J')) = LocalizedModule.mk 0 1 from
            (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq] at hw
        obtain ⟨u, hu⟩ := hw
        simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def] at hu
        have hua : (u : R) * a ∈ J' := by
          change Ideal.Quotient.mk J' (u : R) * Ideal.Quotient.mk J' a = 0 at hu
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
          exact hu
        obtain ⟨j, hj, v, hv, hsum⟩ := Submodule.mem_sup.mp hua
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
        refine ⟨LocalizedModule.mk (Ideal.Quotient.mk q b) (u * s), ?_⟩
        change LocalizedModule.map P.primeCompl fBase
            (LocalizedModule.mk (Ideal.Quotient.mk q b) (u * s)) =
          LocalizedModule.mk (Ideal.Quotient.mk J a) s
        rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, Algebra.smul_def, Submonoid.coe_mul]
        change Ideal.Quotient.mk J (s : R) * Ideal.Quotient.mk J (b * x) =
          Ideal.Quotient.mk J ((u : R) * (s : R)) * Ideal.Quotient.mk J a
        rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
        have hdiff : (s : R) * (b * x) - (u : R) * (s : R) * a = -((s : R) * j) := by
          have h1 : (u : R) * (s : R) * a = (s : R) * ((u : R) * a) := by
            rw [mul_assoc, mul_left_comm]
          rw [h1, ← hsum, mul_add, mul_comm x b]
          abel
        rw [hdiff]
        exact J.neg_mem (J.mul_mem_left _ hj)
      · rintro ⟨z, hz⟩
        rw [← hz]
        induction z using LocalizedModule.induction_on with
        | h y' t =>
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y'
          change LocalizedModule.map P.primeCompl gBase
              (LocalizedModule.map P.primeCompl fBase
                (LocalizedModule.mk (Ideal.Quotient.mk q b) t)) = 0
          rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
          have hzero : gBase (fBase (Ideal.Quotient.mk q b)) = 0 := by
            change Ideal.Quotient.mk J' (b * x) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b, mul_comm b x⟩)
          rw [hzero, LocalizedModule.zero_mk]

private lemma length_localized_colon_step' {R : Type*} [CommRing R] (P J : Ideal R) [P.IsPrime]
    (x : R) :
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ J)) =
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ colonElem J x)) +
      Module.length (Localization.AtPrime P)
        (LocalizedModule P.primeCompl (R ⧸ (J ⊔ Ideal.span {x}))) := by
  obtain ⟨f, g, hf, hg, hex⟩ := localized_colon_exact P J x
  exact Module.length_eq_add_of_exact f g hf hg hex

private lemma length_localized_of_idealPrimeChain {R : Type*} [CommRing R]
    {J : Ideal R} {qs : List (Ideal R)} (hchain : IdealPrimeChain J qs)
    (P : Ideal R) [P.IsPrime] (hP_min : P ∈ J.minimalPrimes) :
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ J)) =
      ((qs.filter (fun q ↦ decide (q = P))).length : ℕ∞) := by
  classical
  have haux : ∀ (I : Ideal R) (ls : List (Ideal R)),
      IdealPrimeChain I ls → J ≤ I →
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ I)) =
        ((ls.filter (fun q ↦ decide (q = P))).length : ℕ∞) := by
    intro I ls hch
    induction hch with
    | top =>
      intro _
      have hsub : Subsingleton (LocalizedModule P.primeCompl (R ⧸ (⊤ : Ideal R))) := by
        rw [subsingleton_iff]
        intro w₁ w₂
        have h0 : ∀ w : LocalizedModule P.primeCompl (R ⧸ (⊤ : Ideal R)), w = 0 := fun w ↦ by
          induction w using LocalizedModule.induction_on with
          | h y s =>
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            have : Ideal.Quotient.mk (⊤ : Ideal R) a = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
            rw [this, LocalizedModule.zero_mk]
        rw [h0 w₁, h0 w₂]
      simp [Module.length_eq_zero]
    | @step I x q ls hq_prime hq_eq hrest ih =>
      intro hJI
      have hstep := length_localized_colon_step' P I x
      rw [← hq_eq] at hstep
      rw [hstep, ih (hJI.trans le_sup_left)]
      have hJq : J ≤ q := hJI.trans (hq_eq ▸ le_colonElem I x)
      by_cases hqP : q = P
      · subst hqP
        rw [(length_localized_quotient_prime' q q).1 rfl]
        simp [List.filter_cons, add_comm]
      · have hnotle : ¬ q ≤ P := fun hle ↦ hqP (le_antisymm hle (hP_min.2 ⟨hq_prime, hJq⟩ hle))
        rw [(length_localized_quotient_prime' P q).2 hnotle, zero_add]
        simp [List.filter_cons, hqP]
  exact haux J qs hchain le_rfl

/-! ### Snake lemma for multiplication by an element and Herbrand-quotient multiplicativity -/

private def mulElemMap {A : Type*} [CommRing A] (E : Type*) [AddCommGroup E] [Module A E]
    (x : A) : E →ₗ[A] E where
  toFun e := x • e
  map_add' e₁ e₂ := smul_add x e₁ e₂
  map_smul' a e := by
    simp only [RingHom.id_apply]
    rw [smul_comm]

private lemma length_eq_ker_add_range {A E₁ E₂ : Type*} [CommRing A]
    [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₂] [Module A E₂]
    (h : E₁ →ₗ[A] E₂) :
    Module.length A E₁ =
      Module.length A (LinearMap.ker h) + Module.length A (LinearMap.range h) := by
  have hsurj : Function.Surjective h.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  refine Module.length_eq_add_of_exact (LinearMap.ker h).subtype h.rangeRestrict
    (Submodule.subtype_injective _) hsurj ?_
  rw [LinearMap.exact_iff]
  ext x
  simp [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]

private lemma length_snake_mul {A N M Q : Type*} [CommRing A]
    [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M] [AddCommGroup Q] [Module A Q]
    (f : N →ₗ[A] M) (g : M →ₗ[A] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) (x : A) :
    Module.length A (LinearMap.ker (mulElemMap N x)) +
      Module.length A (LinearMap.ker (mulElemMap Q x)) +
      Module.length A (M ⧸ LinearMap.range (mulElemMap M x)) =
    Module.length A (LinearMap.ker (mulElemMap M x)) +
      Module.length A (N ⧸ LinearMap.range (mulElemMap N x)) +
      Module.length A (Q ⧸ LinearMap.range (mulElemMap Q x)) := by
  have hex_eq : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hex).symm
  have hgf : ∀ n : N, g (f n) = 0 := fun n ↦ by
    have : f n ∈ LinearMap.ker g := hex_eq ▸ ⟨n, rfl⟩
    exact this
  let f₁ : LinearMap.ker (mulElemMap N x) →ₗ[A] LinearMap.ker (mulElemMap M x) :=
    { toFun := fun n ↦ ⟨f n.1, by
        change x • f n.1 = 0
        rw [← f.map_smul, show x • n.1 = 0 from n.2, map_zero]⟩
      map_add' := fun a b ↦ Subtype.ext (map_add f a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul f c a.1) }
  let g₁ : LinearMap.ker (mulElemMap M x) →ₗ[A] LinearMap.ker (mulElemMap Q x) :=
    { toFun := fun m ↦ ⟨g m.1, by
        change x • g m.1 = 0
        rw [← g.map_smul, show x • m.1 = 0 from m.2, map_zero]⟩
      map_add' := fun a b ↦ Subtype.ext (map_add g a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul g c a.1) }
  have hf₁_inj : Function.Injective f₁ := fun a b h ↦
    Subtype.ext (hf (congrArg Subtype.val h))
  have hker_g₁ : LinearMap.ker g₁ = LinearMap.range f₁ := by
    ext ⟨m, hm⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    constructor
    · intro hgm
      have hm_ran : m ∈ LinearMap.range f := hex_eq.symm ▸ hgm
      obtain ⟨n, hn⟩ := hm_ran
      have hxn : x • n = 0 := hf (by rw [f.map_smul, hn, map_zero]; exact hm)
      exact ⟨⟨n, hxn⟩, hn⟩
    · rintro ⟨⟨n, _⟩, rfl⟩
      exact hgf n
  let f₂ : (N ⧸ LinearMap.range (mulElemMap N x)) →ₗ[A]
      (M ⧸ LinearMap.range (mulElemMap M x)) :=
    Submodule.mapQ _ _ f (by
      rintro _ ⟨n, rfl⟩
      exact ⟨f n, by change x • f n = f (x • n); rw [f.map_smul]⟩)
  let g₂ : (M ⧸ LinearMap.range (mulElemMap M x)) →ₗ[A]
      (Q ⧸ LinearMap.range (mulElemMap Q x)) :=
    Submodule.mapQ _ _ g (by
      rintro _ ⟨m, rfl⟩
      exact ⟨g m, by change x • g m = g (x • m); rw [g.map_smul]⟩)
  have hg₂_surj : Function.Surjective g₂ := by
    intro y
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨m, rfl⟩ := hg q
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  have hker_g₂ : LinearMap.ker g₂ = LinearMap.range f₂ := by
    ext y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hgm
      change Submodule.Quotient.mk (g m) = 0 at hgm
      rw [Submodule.Quotient.mk_eq_zero] at hgm
      obtain ⟨q, hq⟩ := hgm
      obtain ⟨m', rfl⟩ := hg q
      change x • g m' = g m at hq
      have hmem : m - x • m' ∈ LinearMap.ker g := by
        change g (m - x • m') = 0
        rw [map_sub, g.map_smul, hq, sub_self]
      rw [← hex_eq] at hmem
      obtain ⟨n, hn⟩ := hmem
      refine ⟨Submodule.Quotient.mk n, ?_⟩
      change Submodule.Quotient.mk (f n) = Submodule.Quotient.mk m
      rw [Submodule.Quotient.eq, hn]
      have hrew : m - x • m' - m = -(x • m') := by abel
      rw [hrew]
      exact ⟨-m', by change x • (-m') = -(x • m'); rw [smul_neg]⟩
    · rintro ⟨z, hz⟩
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← hz]
      change Submodule.Quotient.mk (g (f n)) = 0
      rw [hgf n, Submodule.Quotient.mk_zero]
  have hlift : ∀ q : LinearMap.ker (mulElemMap Q x),
      ∃ m : M, g m = q.1 ∧ ∃ n : N, f n = x • m := by
    intro q
    obtain ⟨m, hm⟩ := hg q.1
    have hxm : x • m ∈ LinearMap.range f := by
      rw [hex_eq]
      change g (x • m) = 0
      rw [g.map_smul, hm]
      exact q.2
    obtain ⟨n, hn⟩ := hxm
    exact ⟨m, hm, n, hn⟩
  have hδ_indep : ∀ {q : Q} {m₁ m₂ : M} {n₁ n₂ : N},
      g m₁ = q → g m₂ = q → f n₁ = x • m₁ → f n₂ = x • m₂ →
      (Submodule.Quotient.mk n₁ : N ⧸ LinearMap.range (mulElemMap N x)) =
        Submodule.Quotient.mk n₂ := by
    intro q m₁ m₂ n₁ n₂ hm₁ hm₂ hn₁ hn₂
    have hdiff : m₁ - m₂ ∈ LinearMap.range f := by
      rw [hex_eq]
      change g (m₁ - m₂) = 0
      rw [map_sub, hm₁, hm₂, sub_self]
    obtain ⟨n₀, hn₀⟩ := hdiff
    have hfn : f (n₁ - n₂) = f (x • n₀) := by
      rw [map_sub, f.map_smul, hn₁, hn₂, hn₀, smul_sub]
    have hsub : n₁ - n₂ = x • n₀ := hf hfn
    rw [Submodule.Quotient.eq]
    exact ⟨n₀, hsub.symm⟩
  let δ : LinearMap.ker (mulElemMap Q x) →ₗ[A] (N ⧸ LinearMap.range (mulElemMap N x)) :=
    { toFun := fun q ↦
        Submodule.Quotient.mk (Classical.choose (Classical.choose_spec (hlift q)).2)
      map_add' := fun q₁ q₂ ↦ by
        let m₁ := Classical.choose (hlift q₁)
        let hm₁ := (Classical.choose_spec (hlift q₁)).1
        let n₁ := Classical.choose (Classical.choose_spec (hlift q₁)).2
        let hn₁ := Classical.choose_spec (Classical.choose_spec (hlift q₁)).2
        let m₂ := Classical.choose (hlift q₂)
        let hm₂ := (Classical.choose_spec (hlift q₂)).1
        let n₂ := Classical.choose (Classical.choose_spec (hlift q₂)).2
        let hn₂ := Classical.choose_spec (Classical.choose_spec (hlift q₂)).2
        let m₃ := Classical.choose (hlift (q₁ + q₂))
        let hm₃ := (Classical.choose_spec (hlift (q₁ + q₂))).1
        let n₃ := Classical.choose (Classical.choose_spec (hlift (q₁ + q₂))).2
        let hn₃ := Classical.choose_spec (Classical.choose_spec (hlift (q₁ + q₂))).2
        change Submodule.Quotient.mk n₃ = Submodule.Quotient.mk (n₁ + n₂)
        have hadd_m : g (m₁ + m₂) = (q₁ + q₂).1 := by
          rw [map_add, hm₁, hm₂]; rfl
        have hadd_n : f (n₁ + n₂) = x • (m₁ + m₂) := by
          rw [map_add, hn₁, hn₂, smul_add]
        exact hδ_indep hm₃ hadd_m hn₃ hadd_n
      map_smul' := fun a q ↦ by
        let m := Classical.choose (hlift q)
        let hm := (Classical.choose_spec (hlift q)).1
        let n := Classical.choose (Classical.choose_spec (hlift q)).2
        let hn := Classical.choose_spec (Classical.choose_spec (hlift q)).2
        let m' := Classical.choose (hlift (a • q))
        let hm' := (Classical.choose_spec (hlift (a • q))).1
        let n' := Classical.choose (Classical.choose_spec (hlift (a • q))).2
        let hn' := Classical.choose_spec (Classical.choose_spec (hlift (a • q))).2
        change Submodule.Quotient.mk n' = Submodule.Quotient.mk (a • n)
        have hsmul_m : g (a • m) = (a • q).1 := by
          rw [g.map_smul, hm]; rfl
        have hsmul_n : f (a • n) = x • (a • m) := by
          rw [f.map_smul, hn, smul_comm]
        exact hδ_indep hm' hsmul_m hn' hsmul_n }
  have hker_δ : LinearMap.ker δ = LinearMap.range g₁ := by
    ext q
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hq
      let m := Classical.choose (hlift q)
      let hm := (Classical.choose_spec (hlift q)).1
      let n := Classical.choose (Classical.choose_spec (hlift q)).2
      let hn := Classical.choose_spec (Classical.choose_spec (hlift q)).2
      change Submodule.Quotient.mk n = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨n₀, hn₀⟩ := hq
      have hxm0 : x • (m - f n₀) = 0 := by
        rw [smul_sub, ← hn, ← f.map_smul, show x • n₀ = n from hn₀, sub_self]
      refine ⟨⟨m - f n₀, hxm0⟩, Subtype.ext ?_⟩
      change g (m - f n₀) = q.1
      rw [map_sub, hm, hgf n₀, sub_zero]
    · rintro ⟨⟨m, hm⟩, rfl⟩
      let m' := Classical.choose (hlift (g₁ ⟨m, hm⟩))
      let hm' := (Classical.choose_spec (hlift (g₁ ⟨m, hm⟩))).1
      let n' := Classical.choose (Classical.choose_spec (hlift (g₁ ⟨m, hm⟩))).2
      let hn' := Classical.choose_spec (Classical.choose_spec (hlift (g₁ ⟨m, hm⟩))).2
      change Submodule.Quotient.mk n' = 0
      rw [← Submodule.Quotient.mk_zero]
      have hzero_m : g m = (g₁ ⟨m, hm⟩).1 := rfl
      have hzero_n : f 0 = x • m := by
        rw [map_zero]
        exact (show x • m = 0 from hm).symm
      exact hδ_indep hm' hzero_m hn' hzero_n
  have hrange_δ : LinearMap.range δ = LinearMap.ker f₂ := by
    ext y
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨q, hq⟩
      rw [← hq]
      let m := Classical.choose (hlift q)
      let n' := Classical.choose (Classical.choose_spec (hlift q)).2
      let hn' := Classical.choose_spec (Classical.choose_spec (hlift q)).2
      change Submodule.Quotient.mk (f n') = 0
      rw [Submodule.Quotient.mk_eq_zero, hn']
      exact ⟨m, rfl⟩
    · intro hfn
      change Submodule.Quotient.mk (f n) = 0 at hfn
      rw [Submodule.Quotient.mk_eq_zero] at hfn
      obtain ⟨m, hm⟩ := hfn
      have hxq : x • g m = 0 := by
        rw [← g.map_smul, show x • m = f n from hm, hgf n]
      refine ⟨⟨g m, hxq⟩, ?_⟩
      let m' := Classical.choose (hlift ⟨g m, hxq⟩)
      let hm' := (Classical.choose_spec (hlift ⟨g m, hxq⟩)).1
      let n' := Classical.choose (Classical.choose_spec (hlift ⟨g m, hxq⟩)).2
      let hn' := Classical.choose_spec (Classical.choose_spec (hlift ⟨g m, hxq⟩)).2
      change Submodule.Quotient.mk n' = Submodule.Quotient.mk n
      have hm_eq : g m = (⟨g m, hxq⟩ : LinearMap.ker (mulElemMap Q x)).1 := rfl
      have hn_eq : f n = x • m := hm.symm
      exact hδ_indep hm' hm_eq hn' hn_eq
  have h1 : Module.length A (LinearMap.ker (mulElemMap M x)) =
      Module.length A (LinearMap.ker (mulElemMap N x)) + Module.length A (LinearMap.range g₁) := by
    rw [length_eq_ker_add_range g₁,
      ((LinearEquiv.ofInjective f₁ hf₁_inj).trans (LinearEquiv.ofEq _ _ hker_g₁.symm)).length_eq]
  have h2 : Module.length A (LinearMap.ker (mulElemMap Q x)) =
      Module.length A (LinearMap.range g₁) + Module.length A (LinearMap.ker f₂) := by
    rw [length_eq_ker_add_range δ, (LinearEquiv.ofEq _ _ hker_δ).length_eq,
      (LinearEquiv.ofEq _ _ hrange_δ).length_eq]
  have h3 : Module.length A (N ⧸ LinearMap.range (mulElemMap N x)) =
      Module.length A (LinearMap.ker f₂) + Module.length A (LinearMap.range f₂) :=
    length_eq_ker_add_range f₂
  have h4 : Module.length A (M ⧸ LinearMap.range (mulElemMap M x)) =
      Module.length A (LinearMap.range f₂) +
      Module.length A (Q ⧸ LinearMap.range (mulElemMap Q x)) := by
    rw [length_eq_ker_add_range g₂, (LinearEquiv.ofEq _ _ hker_g₂).length_eq,
      (LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.mpr hg₂_surj)).length_eq, Module.length_top]
  calc Module.length A (LinearMap.ker (mulElemMap N x)) +
          Module.length A (LinearMap.ker (mulElemMap Q x)) +
          Module.length A (M ⧸ LinearMap.range (mulElemMap M x))
      = Module.length A (LinearMap.ker (mulElemMap N x)) +
          (Module.length A (LinearMap.range g₁) + Module.length A (LinearMap.ker f₂)) +
          (Module.length A (LinearMap.range f₂) +
            Module.length A (Q ⧸ LinearMap.range (mulElemMap Q x))) := by
        rw [h2, h4]
    _ = (Module.length A (LinearMap.ker (mulElemMap N x)) +
          Module.length A (LinearMap.range g₁)) +
        (Module.length A (LinearMap.ker f₂) + Module.length A (LinearMap.range f₂)) +
        Module.length A (Q ⧸ LinearMap.range (mulElemMap Q x)) := by
        ac_rfl
    _ = Module.length A (LinearMap.ker (mulElemMap M x)) +
          Module.length A (N ⧸ LinearMap.range (mulElemMap N x)) +
          Module.length A (Q ⧸ LinearMap.range (mulElemMap Q x)) := by
        rw [← h1, ← h3]

private noncomputable def cokMulLocalizedQuotEquiv {R : Type*} [CommRing R]
    (P J : Ideal R) [P.IsPrime] (x : R) :
    (LocalizedModule P.primeCompl (R ⧸ J) ⧸
      LinearMap.range (mulElemMap (LocalizedModule P.primeCompl (R ⧸ J))
        (algebraMap R (Localization.AtPrime P) x))) ≃ₗ[Localization.AtPrime P]
      LocalizedModule P.primeCompl (R ⧸ (J ⊔ Ideal.span {x})) := by
  let proj : R ⧸ J →ₗ[R] R ⧸ (J ⊔ Ideal.span {x}) :=
    { toFun := Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ Ideal.span {x})
      map_add' := map_add _
      map_smul' := fun r y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl }
  let locProj : LocalizedModule P.primeCompl (R ⧸ J) →ₗ[Localization.AtPrime P]
      LocalizedModule P.primeCompl (R ⧸ (J ⊔ Ideal.span {x})) :=
    { toFun := LocalizedModule.map P.primeCompl proj
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
        induction z using LocalizedModule.induction_on with
        | h y t =>
          rw [← Localization.mk_eq_mk']
          change LocalizedModule.map P.primeCompl proj
              ((Localization.mk a s : Localization.AtPrime P) • LocalizedModule.mk y t) =
            (Localization.mk a s : Localization.AtPrime P) •
              LocalizedModule.map P.primeCompl proj (LocalizedModule.mk y t)
          rw [LocalizedModule.mk_smul_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
            LocalizedModule.mk_smul_mk, LinearMap.map_smul] }
  have hsurj : Function.Surjective locProj := by
    intro w
    induction w using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨LocalizedModule.mk (Ideal.Quotient.mk J a) s, ?_⟩
      change LocalizedModule.map P.primeCompl proj
          (LocalizedModule.mk (Ideal.Quotient.mk J a) s) = _
      rw [LocalizedModule.map_mk]
      rfl
  have hker : LinearMap.ker locProj =
      LinearMap.range (mulElemMap (LocalizedModule P.primeCompl (R ⧸ J))
        (algebraMap R (Localization.AtPrime P) x)) := by
    ext w
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    induction w using LocalizedModule.induction_on with
    | h y s =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      constructor
      · intro hw
        change LocalizedModule.map P.primeCompl proj
            (LocalizedModule.mk (Ideal.Quotient.mk J a) s) = 0 at hw
        rw [LocalizedModule.map_mk,
          show (0 : LocalizedModule P.primeCompl (R ⧸ (J ⊔ Ideal.span {x}))) =
            LocalizedModule.mk 0 1 from (LocalizedModule.zero_mk 1).symm,
          LocalizedModule.mk_eq] at hw
        obtain ⟨u, hu⟩ := hw
        simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def] at hu
        have hua : (u : R) * a ∈ J ⊔ Ideal.span {x} := by
          change Ideal.Quotient.mk (J ⊔ Ideal.span {x}) (u : R) *
            Ideal.Quotient.mk (J ⊔ Ideal.span {x}) a = 0 at hu
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
          exact hu
        obtain ⟨j, hj, v, hv, hsum⟩ := Submodule.mem_sup.mp hua
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
        refine ⟨LocalizedModule.mk (Ideal.Quotient.mk J b) (u * s), ?_⟩
        change (algebraMap R (Localization.AtPrime P) x) •
            LocalizedModule.mk (Ideal.Quotient.mk J b) (u * s) =
          LocalizedModule.mk (Ideal.Quotient.mk J a) s
        rw [← IsLocalization.mk'_one (M := P.primeCompl) (Localization.AtPrime P) x,
          ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, Algebra.smul_def, Submonoid.coe_mul]
        change Ideal.Quotient.mk J (s : R) *
            (Ideal.Quotient.mk J x * Ideal.Quotient.mk J b) =
          Ideal.Quotient.mk J ((u : R) * (s : R)) * Ideal.Quotient.mk J a
        rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq]
        have hdiff : (s : R) * (x * b) - (u : R) * (s : R) * a = -((s : R) * j) := by
          have h1 : (u : R) * (s : R) * a = (s : R) * ((u : R) * a) := by
            rw [mul_assoc, mul_left_comm]
          rw [h1, ← hsum, mul_add]
          abel
        rw [hdiff]
        exact J.neg_mem (J.mul_mem_left _ hj)
      · rintro ⟨z, hz⟩
        rw [← hz]
        induction z using LocalizedModule.induction_on with
        | h y' t =>
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y'
          change locProj ((algebraMap R (Localization.AtPrime P) x) •
              LocalizedModule.mk (Ideal.Quotient.mk J b) t) = 0
          rw [← IsLocalization.mk'_one (M := P.primeCompl) (Localization.AtPrime P) x,
            ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_mul]
          change LocalizedModule.map P.primeCompl proj
              (LocalizedModule.mk (x • Ideal.Quotient.mk J b) t) = 0
          rw [LocalizedModule.map_mk]
          have hzero : proj (x • Ideal.Quotient.mk J b) = 0 := by
            change Ideal.Quotient.mk (J ⊔ Ideal.span {x}) (x * b) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)
          rw [hzero, LocalizedModule.zero_mk]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective locProj hsurj)

open Classical in
private lemma herbrand_along_idealPrimeChain {R : Type*} [CommRing R]
    (P' : Ideal R) [P'.IsPrime] {x : R} (hxP' : x ∈ P') :
    ∀ {J : Ideal R} {qs : List (Ideal R)},
      IdealPrimeChain J qs →
      Module.length (Localization.AtPrime P')
        (LocalizedModule P'.primeCompl (R ⧸ (J ⊔ Ideal.span {x}))) ≠ ⊤ →
      (∀ q ∈ qs, ¬ q ≤ P' ∨ q = P' ∨ x ∉ q) →
      Module.length (Localization.AtPrime P')
        (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ J))
          (algebraMap R (Localization.AtPrime P') x))) ≠ ⊤ ∧
      Module.length (Localization.AtPrime P')
        (LocalizedModule P'.primeCompl (R ⧸ (J ⊔ Ideal.span {x}))) =
        Module.length (Localization.AtPrime P')
          (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ J))
            (algebraMap R (Localization.AtPrime P') x))) +
        (qs.map fun q ↦
          if q ≤ P' ∧ q ≠ P' then
            Module.length (Localization.AtPrime P')
              (LocalizedModule P'.primeCompl (R ⧸ (q ⊔ Ideal.span {x})))
          else 0).sum := by
  intro J qs hchain
  induction hchain with
  | top =>
    intro _ _
    have hsub : Subsingleton (LocalizedModule P'.primeCompl (R ⧸ (⊤ : Ideal R))) := by
      rw [subsingleton_iff]
      intro w₁ w₂
      have h0 : ∀ w : LocalizedModule P'.primeCompl (R ⧸ (⊤ : Ideal R)), w = 0 := fun w ↦ by
        induction w using LocalizedModule.induction_on with
        | h y s =>
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          have : Ideal.Quotient.mk (⊤ : Ideal R) a = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
          rw [this, LocalizedModule.zero_mk]
      rw [h0 w₁, h0 w₂]
    have hsub2 : Subsingleton (LocalizedModule P'.primeCompl (R ⧸ ((⊤ : Ideal R) ⊔ Ideal.span {x}))) := by
      rw [top_sup_eq]
      exact hsub
    have hsub3 : Subsingleton (LinearMap.ker (mulElemMap
        (LocalizedModule P'.primeCompl (R ⧸ (⊤ : Ideal R)))
        (algebraMap R (Localization.AtPrime P') x))) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    simp [Module.length_eq_zero]
  | @step J y q qs hq_prime hq_eq hrest ih =>
    intro hfin hcases
    let A := Localization.AtPrime P'
    let x' : A := algebraMap R A x
    have hfin' : Module.length A
        (LocalizedModule P'.primeCompl (R ⧸ ((J ⊔ Ideal.span {y}) ⊔ Ideal.span {x}))) ≠ ⊤ := by
      have hle : Module.length A
          (LocalizedModule P'.primeCompl (R ⧸ ((J ⊔ Ideal.span {y}) ⊔ Ideal.span {x}))) ≤
          Module.length A (LocalizedModule P'.primeCompl (R ⧸ (J ⊔ Ideal.span {x}))) :=
        length_localized_quotient_le_of_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      exact ne_top_of_le_ne_top hfin hle
    obtain ⟨hk'_fin, hc'_eq⟩ := ih hfin' (fun r hr ↦ hcases r (by simp [hr]))
    obtain ⟨f, g, hf, hg, hex⟩ := localized_colon_exact P' J y
    have hsnake := length_snake_mul f g hf hg hex x'
    rw [← hq_eq] at hsnake
    dsimp only [A, x'] at hsnake
    rw [(cokMulLocalizedQuotEquiv P' J x).length_eq,
      (cokMulLocalizedQuotEquiv P' q x).length_eq,
      (cokMulLocalizedQuotEquiv P' (J ⊔ Ideal.span {y}) x).length_eq] at hsnake
    set kq := Module.length A (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ q)) x'))
    set kJ := Module.length A (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ J)) x'))
    set kJ' := Module.length A
      (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ (J ⊔ Ideal.span {y}))) x'))
    set cq := Module.length A (LocalizedModule P'.primeCompl (R ⧸ (q ⊔ Ideal.span {x})))
    set cJ := Module.length A (LocalizedModule P'.primeCompl (R ⧸ (J ⊔ Ideal.span {x})))
    set cJ' := Module.length A
      (LocalizedModule P'.primeCompl (R ⧸ ((J ⊔ Ideal.span {y}) ⊔ Ideal.span {x})))
    set Srest := (qs.map fun r ↦
      if r ≤ P' ∧ r ≠ P' then
        Module.length A (LocalizedModule P'.primeCompl (R ⧸ (r ⊔ Ideal.span {x})))
      else 0).sum
    change kq + kJ' + cJ = kJ + cq + cJ' at hsnake
    change cJ' = kJ' + Srest at hc'_eq
    have hEq : cJ = kJ +
        ((if q ≤ P' ∧ q ≠ P' then cq else 0) + Srest) := by
      rcases hcases q (by simp) with hnot | hqP' | hxnot
      · have hsubq : Subsingleton (LocalizedModule P'.primeCompl (R ⧸ q)) := by
          rw [subsingleton_iff]
          intro w₁ w₂
          obtain ⟨s, hsq, hsnot⟩ := not_le_iff_exists_mem_notMem.mp hnot
          have h0 : ∀ w : LocalizedModule P'.primeCompl (R ⧸ q), w = 0 := fun w ↦ by
            induction w using LocalizedModule.induction_on with
            | h z t =>
              rw [show (0 : LocalizedModule P'.primeCompl (R ⧸ q)) = LocalizedModule.mk 0 1 from
                (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
              refine ⟨⟨s, hsnot⟩, ?_⟩
              simp only [one_smul, smul_zero]
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Ideal.Quotient.mk q (s * a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact q.mul_mem_right a hsq
          rw [h0 w₁, h0 w₂]
        have hkq : kq = 0 := by
          have : Subsingleton (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ q)) x')) :=
            ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
          exact Module.length_eq_zero
        have hcq : cq = 0 :=
          (length_localized_quotient_prime' P' (q ⊔ Ideal.span {x})).2 (fun h ↦ hnot (le_sup_left.trans h))
        rw [hkq, hcq, hc'_eq, zero_add, add_zero] at hsnake
        have hsnake' : kJ' + cJ = kJ' + (kJ + Srest) := by
          calc kJ' + cJ = kJ + (kJ' + Srest) := hsnake
            _ = kJ' + (kJ + Srest) := by ac_rfl
        have hres := enat_add_left_cancel hk'_fin hsnake'
        simpa [hnot] using hres
      · have hqP_len : Module.length A (LocalizedModule P'.primeCompl (R ⧸ P')) = 1 :=
          (length_localized_quotient_prime' P' P').1 rfl
        have hmul0 : mulElemMap (LocalizedModule P'.primeCompl (R ⧸ P')) x' = 0 := by
          ext w
          induction w using LocalizedModule.induction_on with
          | h z s =>
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            change (algebraMap R (Localization.AtPrime P') x) •
              LocalizedModule.mk (Ideal.Quotient.mk P' a) s = 0
            rw [← IsLocalization.mk'_one (M := P'.primeCompl) (Localization.AtPrime P') x,
              ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_mul]
            have h0 : x • Ideal.Quotient.mk P' a = 0 := by
              change Ideal.Quotient.mk P' (x * a) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact P'.mul_mem_right a hxP'
            rw [h0, LocalizedModule.zero_mk]
        have hkq : kq = 1 := by
          change Module.length A (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ q)) x')) = 1
          rw [hqP']
          have hker_top :
              LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ P')) x') = ⊤ := by
            rw [hmul0, LinearMap.ker_zero]
          rw [hker_top, Module.length_top]
          exact hqP_len
        have hcq : cq = 1 := by
          have hsup : P' ⊔ Ideal.span {x} = P' :=
            sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxP'))
          change Module.length A (LocalizedModule P'.primeCompl (R ⧸ (q ⊔ Ideal.span {x}))) = 1
          rw [hqP', hsup]
          exact hqP_len
        rw [hkq, hcq, hc'_eq] at hsnake
        have h1fin : (1 : ℕ∞) + kJ' ≠ ⊤ := by
          have h1 : ((1 + kJ'.toNat : ℕ) : ℕ∞) = (1 : ℕ∞) + kJ' := by
            rw [Nat.cast_add, Nat.cast_one, enat_coe_toNat hk'_fin]
          rw [← h1]
          simp
        have hsnake' : (1 + kJ') + cJ = (1 + kJ') + (kJ + Srest) := by
          calc (1 + kJ') + cJ = kJ + 1 + (kJ' + Srest) := hsnake
            _ = (1 + kJ') + (kJ + Srest) := by ac_rfl
        have hres := enat_add_left_cancel h1fin hsnake'
        simpa [hqP'] using hres
      · have hkq : kq = 0 := by
          have hker_bot : LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ q)) x') = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro w hw
            induction w using LocalizedModule.induction_on with
            | h z s =>
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change (algebraMap R (Localization.AtPrime P') x) •
                LocalizedModule.mk (Ideal.Quotient.mk q a) s = 0 at hw
              rw [← IsLocalization.mk'_one (M := P'.primeCompl) (Localization.AtPrime P') x,
                ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_mul,
                show (0 : LocalizedModule P'.primeCompl (R ⧸ q)) = LocalizedModule.mk 0 1 from
                  (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq] at hw
              obtain ⟨u, hu⟩ := hw
              simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def] at hu
              have hmem : (u : R) * (x * a) ∈ q := by
                change Ideal.Quotient.mk q (u : R) * (Ideal.Quotient.mk q x * Ideal.Quotient.mk q a) = 0 at hu
                rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
                exact hu
              have hxa : x * ((u : R) * a) ∈ q := by rwa [mul_left_comm] at hmem
              have hua : (u : R) * a ∈ q := (hq_prime.mem_or_mem hxa).resolve_left hxnot
              rw [show (0 : LocalizedModule P'.primeCompl (R ⧸ q)) = LocalizedModule.mk 0 1 from
                (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
              refine ⟨u, ?_⟩
              simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def]
              change Ideal.Quotient.mk q (u : R) * Ideal.Quotient.mk q a = 0
              rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
              exact hua
          change Module.length A (LinearMap.ker (mulElemMap _ x')) = 0
          haveI : Subsingleton (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (R ⧸ q)) x')) :=
            ⟨fun a b ↦ Subtype.ext (by
              have ha : a.1 = 0 := by rw [← Submodule.mem_bot (R := A), ← hker_bot]; exact a.2
              have hb : b.1 = 0 := by rw [← Submodule.mem_bot (R := A), ← hker_bot]; exact b.2
              rw [ha, hb])⟩
          exact Module.length_eq_zero
        by_cases hle : q ≤ P'
        · have hne : q ≠ P' := fun heq ↦ hxnot (heq ▸ hxP')
          rw [hkq, hc'_eq, zero_add] at hsnake
          have hsnake' : kJ' + cJ = kJ' + (kJ + (cq + Srest)) := by
            calc kJ' + cJ = kJ + cq + (kJ' + Srest) := hsnake
              _ = kJ' + (kJ + (cq + Srest)) := by ac_rfl
          have hres := enat_add_left_cancel hk'_fin hsnake'
          simpa [hle, hne] using hres
        · have hcq : cq = 0 :=
            (length_localized_quotient_prime' P' (q ⊔ Ideal.span {x})).2 (fun h ↦ hle (le_sup_left.trans h))
          rw [hkq, hcq, hc'_eq, zero_add, add_zero] at hsnake
          have hsnake' : kJ' + cJ = kJ' + (kJ + Srest) := by
            calc kJ' + cJ = kJ + (kJ' + Srest) := hsnake
              _ = kJ' + (kJ + Srest) := by ac_rfl
          have hres := enat_add_left_cancel hk'_fin hsnake'
          simpa [hle] using hres
    refine ⟨?_, ?_⟩
    · intro htop
      rw [htop, top_add] at hEq
      exact hfin hEq
    · simp only [List.map_cons, List.sum_cons]
      exact hEq

/-! ### Homogenization, `alphaMap`, `pointHomogPrime`, and local length comparison -/

private lemma coeff_mul_X_pow_add {R : Type*} [Semiring R] (p : Polynomial R) (k n : ℕ) :
    (p * Polynomial.X ^ n).coeff (k + n) = p.coeff k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Polynomial.coeff_mul_X, ih]

private lemma sum_le_totalDegree {K : Type*} [Field K] {a : ℕ}
    {f : MvPolynomial (Fin a) K} {e : Fin a →₀ ℕ} (he : e ∈ f.support) :
    ∑ i : Fin a, e i ≤ f.totalDegree := by
  have h1 : e.sum (fun _ k ↦ k) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : Fin a →₀ ℕ ↦ s.sum fun _ k ↦ k) he
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1

private lemma mvPolynomial_eq_sum_prod {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) :
    f = ∑ e ∈ f.support, MvPolynomial.C (f.coeff e) *
      ∏ i : Fin n, MvPolynomial.X i ^ (e i) := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private noncomputable def homog {K : Type*} [Field K] {a : ℕ} (d : ℕ)
    (f : MvPolynomial (Fin a) K) : MvPolynomial (Fin (a + 1)) K :=
  ∑ e ∈ f.support,
    MvPolynomial.C (f.coeff e) *
      MvPolynomial.X 0 ^ (d - ∑ i : Fin a, e i) *
      ∏ i : Fin a, MvPolynomial.X i.succ ^ (e i)

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma C_mem_homogeneousSubmodule {K : Type*} [Field K] {n : ℕ} (c : K) :
    MvPolynomial.C c ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 0 := by
  have h1 : (1 : MvPolynomial (Fin n) K) ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 0 :=
    SetLike.GradedOne.one_mem
  simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using
    (MvPolynomial.homogeneousSubmodule (Fin n) K 0).smul_mem c h1

private lemma X_mem_homogeneousSubmodule {K : Type*} [Field K] {n : ℕ} (i : Fin n) :
    MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 1 :=
  MvPolynomial.isHomogeneous_X K i

private lemma mul_mem_homogeneousSubmodule {K : Type*} [Field K] {n m₁ m₂ : ℕ}
    {u v : MvPolynomial (Fin n) K}
    (hu : u ∈ MvPolynomial.homogeneousSubmodule (Fin n) K m₁)
    (hv : v ∈ MvPolynomial.homogeneousSubmodule (Fin n) K m₂) :
    u * v ∈ MvPolynomial.homogeneousSubmodule (Fin n) K (m₁ + m₂) :=
  SetLike.GradedMul.mul_mem hu hv

private lemma pow_mem_homogeneousSubmodule {K : Type*} [Field K] {n : ℕ}
    {u : MvPolynomial (Fin n) K} (hu : u ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 1) (k : ℕ) :
    u ^ k ∈ MvPolynomial.homogeneousSubmodule (Fin n) K k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact SetLike.GradedOne.one_mem
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_homogeneousSubmodule ih hu

private lemma prod_mem_homogeneousSubmodule {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (u : ι → MvPolynomial (Fin n) K) (deg : ι → ℕ)
    (hu : ∀ i ∈ s, u i ∈ MvPolynomial.homogeneousSubmodule (Fin n) K (deg i)) :
    ∏ i ∈ s, u i ∈ MvPolynomial.homogeneousSubmodule (Fin n) K (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact SetLike.GradedOne.one_mem
  | insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀]
    exact mul_mem_homogeneousSubmodule (hu i₀ (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma homog_mem_homogeneousSubmodule {K : Type*} [Field K] {a d : ℕ}
    {f : MvPolynomial (Fin a) K} (hf : f.totalDegree ≤ d) :
    homog d f ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K d := by
  refine Submodule.sum_mem _ fun e he ↦ ?_
  have hle : ∑ i : Fin a, e i ≤ d := (sum_le_totalDegree he).trans hf
  have h1 : MvPolynomial.C (f.coeff e) *
      MvPolynomial.X 0 ^ (d - ∑ i : Fin a, e i) ∈
      MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K (0 + (d - ∑ i : Fin a, e i)) :=
    mul_mem_homogeneousSubmodule (C_mem_homogeneousSubmodule _)
      (pow_mem_homogeneousSubmodule (X_mem_homogeneousSubmodule 0) _)
  have h2 : ∏ i : Fin a, MvPolynomial.X i.succ ^ (e i) ∈
      MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K (∑ i : Fin a, e i) :=
    prod_mem_homogeneousSubmodule Finset.univ _ (fun i ↦ e i) fun i _ ↦
      pow_mem_homogeneousSubmodule (X_mem_homogeneousSubmodule i.succ) (e i)
  have h3 := mul_mem_homogeneousSubmodule h1 h2
  rwa [zero_add, Nat.sub_add_cancel hle] at h3

private lemma coe_decompose_of_mem_same' {K : Type*} [Field K] {n : ℕ}
    {i : ℕ} {x : MvPolynomial (Fin n) K}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin n) K i) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) x i :
      MvPolynomial (Fin n) K) = x := by
  rw [DirectSum.decompose_of_mem (MvPolynomial.homogeneousSubmodule (Fin n) K) hx,
    DirectSum.of_eq_same]

private lemma coe_decompose_of_mem_ne' {K : Type*} [Field K] {n : ℕ}
    {i j : ℕ} {x : MvPolynomial (Fin n) K}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin n) K i) (hij : i ≠ j) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) x j :
      MvPolynomial (Fin n) K) = 0 := by
  simp [DirectSum.decompose_of_mem (MvPolynomial.homogeneousSubmodule (Fin n) K) hx,
    DirectSum.of_apply, hij, hij.symm]

private lemma sum_eq_of_mem_support_of_mem_homogeneousSubmodule {K : Type*} [Field K] {n m : ℕ}
    {h : MvPolynomial (Fin n) K}
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin n) K m)
    {e : Fin n →₀ ℕ} (he : e ∈ h.support) :
    ∑ i : Fin n, e i = m := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin n) K
  by_contra hne
  set k := ∑ i : Fin n, e i
  have hk0 : (DirectSum.decompose 𝒜 h k : MvPolynomial (Fin n) K) = 0 :=
    coe_decompose_of_mem_ne' hh (Ne.symm hne)
  have hdecomp : (DirectSum.decompose 𝒜 h k : MvPolynomial (Fin n) K) =
      ∑ e' ∈ h.support,
        if ∑ i : Fin n, e' i = k then
          MvPolynomial.C (h.coeff e') * ∏ i : Fin n, MvPolynomial.X i ^ (e' i)
        else 0 := by
    conv_lhs => rw [mvPolynomial_eq_sum_prod h]
    rw [DirectSum.coe_decompose_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    have hmem' : MvPolynomial.C (h.coeff e') *
        ∏ i : Fin n, MvPolynomial.X i ^ (e' i) ∈ 𝒜 (∑ i : Fin n, e' i) := by
      have h1 := mul_mem_homogeneousSubmodule (C_mem_homogeneousSubmodule (h.coeff e'))
        (prod_mem_homogeneousSubmodule Finset.univ _ (fun i ↦ e' i) fun i _ ↦
          pow_mem_homogeneousSubmodule (X_mem_homogeneousSubmodule i) (e' i))
      rwa [zero_add] at h1
    by_cases hke' : ∑ i : Fin n, e' i = k
    · rw [if_pos hke', ← hke']
      exact coe_decompose_of_mem_same' hmem'
    · rw [if_neg hke']
      exact coe_decompose_of_mem_ne' hmem' hke'
  rw [hdecomp] at hk0
  have hc0 := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff e) hk0
  rw [MvPolynomial.coeff_sum] at hc0
  have hzero_e : (0 : MvPolynomial (Fin n) K).coeff e = 0 := by simp
  rw [hzero_e] at hc0
  have hterm : ∀ e' ∈ h.support, e' ≠ e →
      (if ∑ i : Fin n, e' i = k then
        MvPolynomial.C (h.coeff e') * ∏ i : Fin n, MvPolynomial.X i ^ (e' i)
      else 0).coeff e = 0 := by
    intro e' _ hne'
    split_ifs
    · have hmon : MvPolynomial.C (h.coeff e') *
          ∏ i : Fin n, MvPolynomial.X i ^ (e' i) =
          MvPolynomial.monomial e' (h.coeff e') := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [hmon, MvPolynomial.coeff_monomial, if_neg hne'.symm]
    · simp
  rw [Finset.sum_eq_single e hterm (fun h' ↦ (h' he).elim), if_pos rfl] at hc0
  have hmon : MvPolynomial.C (h.coeff e) *
      ∏ i : Fin n, MvPolynomial.X i ^ (e i) =
      MvPolynomial.monomial e (h.coeff e) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl] at hc0
  exact MvPolynomial.mem_support_iff.mp he hc0

private lemma finite_homogeneousSubmodule {K : Type*} [Field K] (n m : ℕ) :
    Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K m) := by
  classical
  let S : Finset (MvPolynomial (Fin n) K) :=
    (Finset.univ : Finset (Fin n → Fin (m + 1))).image fun g ↦
      ∏ i : Fin n, MvPolynomial.X i ^ (g i : ℕ)
  let T : Submodule K (MvPolynomial (Fin n) K) := Submodule.span K (S : Set _)
  have hle : MvPolynomial.homogeneousSubmodule (Fin n) K m ≤ T := by
    intro h hh
    rw [mvPolynomial_eq_sum_prod h]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    have hdeg : ∑ i : Fin n, e i = m :=
      sum_eq_of_mem_support_of_mem_homogeneousSubmodule hh he
    have hlt : ∀ i : Fin n, e i < m + 1 := fun i ↦ by
      have hle_i : e i ≤ ∑ j : Fin n, e j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    let g : Fin n → Fin (m + 1) := fun i ↦ ⟨e i, hlt i⟩
    have hmemS : (∏ i : Fin n, MvPolynomial.X i ^ (e i)) ∈ S :=
      Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
    have hsmul : MvPolynomial.C (h.coeff e) *
        ∏ i : Fin n, MvPolynomial.X i ^ (e i) =
        (h.coeff e) • ∏ i : Fin n, MvPolynomial.X i ^ (e i) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmemS)
  haveI : Module.Finite K T :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Finset.finite_toSet S))
  have hfg : ((MvPolynomial.homogeneousSubmodule (Fin n) K m).comap T.subtype).FG :=
    (inferInstance : IsNoetherian K T).noetherian _
  have hmap_eq : ((MvPolynomial.homogeneousSubmodule (Fin n) K m).comap T.subtype).map T.subtype =
      MvPolynomial.homogeneousSubmodule (Fin n) K m := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨y, _, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, hle hx, hx, rfl⟩
  exact Module.Finite.iff_fg.mpr (by rw [← hmap_eq]; exact hfg.map T.subtype)

private noncomputable def dehomog {K : Type*} [Field K] {a : ℕ} :
    MvPolynomial (Fin (a + 1)) K →+* MvPolynomial (Fin a) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 1 MvPolynomial.X)

private lemma dehomog_homog {K : Type*} [Field K] {a : ℕ} (d : ℕ)
    (f : MvPolynomial (Fin a) K) : dehomog (homog d f) = f := by
  unfold homog
  rw [map_sum]
  conv_rhs => rw [mvPolynomial_eq_sum_prod f]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [dehomog, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Fin.cases_zero, Fin.cases_succ, one_pow, mul_one]

private noncomputable def alphaMap {K : Type*} [Field K] {a : ℕ} :
    MvPolynomial (Fin (a + 1)) K →+* Polynomial (MvPolynomial (Fin a) K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.cases Polynomial.X (fun i ↦ Polynomial.C (MvPolynomial.X i) * Polynomial.X))

private lemma alphaMap_homog {K : Type*} [Field K] {a d : ℕ}
    {f : MvPolynomial (Fin a) K} (hf : f.totalDegree ≤ d) :
    alphaMap (homog d f) = Polynomial.C f * Polynomial.X ^ d := by
  unfold homog
  rw [map_sum]
  conv_rhs => rw [mvPolynomial_eq_sum_prod f, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : ∑ i : Fin a, e i ≤ d := (sum_le_totalDegree he).trans hf
  simp only [alphaMap, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.comp_apply, Fin.cases_zero, Fin.cases_succ, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc, mul_left_comm (Polynomial.X ^ _), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

private lemma alphaMap_of_mem_homogeneousSubmodule {K : Type*} [Field K] {a m : ℕ}
    {H : MvPolynomial (Fin (a + 1)) K}
    (hH : H ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K m) :
    alphaMap H = Polynomial.C (dehomog H) * Polynomial.X ^ m := by
  conv_lhs => rw [mvPolynomial_eq_sum_prod H]
  conv_rhs => rw [mvPolynomial_eq_sum_prod H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ j : Fin (a + 1), e j = m :=
    sum_eq_of_mem_support_of_mem_homogeneousSubmodule hH he
  rw [Fin.sum_univ_succ] at hdeg
  simp only [alphaMap, dehomog, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', RingHom.comp_apply, Fin.prod_univ_succ, Fin.cases_zero,
    Fin.cases_succ, one_pow, one_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [mul_left_comm (Polynomial.X ^ (e 0)), ← mul_assoc, ← pow_add, hdeg]

private lemma alphaMap_injective {K : Type*} [Field K] {a : ℕ} :
    Function.Injective (alphaMap (K := K) (a := a)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro H hH
  have hcomp : ∀ m : ℕ, (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H m :
      MvPolynomial (Fin (a + 1)) K) = 0 := by
    intro m
    set Hm := (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H m :
      MvPolynomial (Fin (a + 1)) K)
    have hHm_mem : Hm ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K m :=
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H m).property
    have hsumH : H = ∑ k ∈ insert m
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H).support,
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H k :
          MvPolynomial (Fin (a + 1)) K) :=
      (DirectSum.sum_decompose_of_support_subset _ H (Finset.subset_insert _ _)).symm
    have hcoeff0 : (alphaMap H).coeff m = 0 := by rw [hH, Polynomial.coeff_zero]
    rw [hsumH, map_sum, ← Polynomial.lcoeff_apply, map_sum] at hcoeff0
    simp only [Polynomial.lcoeff_apply] at hcoeff0
    have hterm : ∀ k ∈ insert m
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H).support,
        k ≠ m →
        (alphaMap (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H k :
          MvPolynomial (Fin (a + 1)) K)).coeff m = 0 := by
      intro k _ hkm
      rw [alphaMap_of_mem_homogeneousSubmodule (DirectSum.decompose _ H k).property]
      simp [Polynomial.coeff_C_mul_X_pow, hkm, hkm.symm]
    rw [Finset.sum_eq_single m hterm (fun hm ↦ (hm (Finset.mem_insert_self _ _)).elim)] at hcoeff0
    rw [alphaMap_of_mem_homogeneousSubmodule hHm_mem] at hcoeff0
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hcoeff0
    change dehomog Hm = 0 at hcoeff0
    by_contra hne
    have hsup_ne : Hm.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      rw [mvPolynomial_eq_sum_prod Hm, hempty, Finset.sum_empty]
    obtain ⟨e₀, he₀⟩ := hsup_ne
    let e₀' : Fin a →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin a ↦ e₀ i.succ)
    have hcoeff_eq : (dehomog Hm).coeff e₀' = Hm.coeff e₀ := by
      conv_lhs => rw [mvPolynomial_eq_sum_prod Hm, map_sum]
      rw [MvPolynomial.coeff_sum]
      have hterm2 : ∀ e ∈ Hm.support, e ≠ e₀ →
          (dehomog (MvPolynomial.C (Hm.coeff e) *
            ∏ j : Fin (a + 1), MvPolynomial.X j ^ (e j))).coeff e₀' = 0 := by
        intro e he hne_e
        simp only [dehomog, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
          one_pow, one_mul]
        let e' : Fin a →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin a ↦ e i.succ)
        have hmon : MvPolynomial.C (Hm.coeff e) *
            ∏ i : Fin a, MvPolynomial.X i ^ (e i.succ) =
            MvPolynomial.monomial e' (Hm.coeff e) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          rfl
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro heq'
        apply hne_e
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · have hd1 := sum_eq_of_mem_support_of_mem_homogeneousSubmodule hHm_mem he
          have hd2 := sum_eq_of_mem_support_of_mem_homogeneousSubmodule hHm_mem he₀
          rw [Fin.sum_univ_succ] at hd1 hd2
          have hsucc : ∀ i : Fin a, e i.succ = e₀ i.succ := fun i ↦ by
            have := congrArg (fun g : Fin a →₀ ℕ ↦ g i) heq'
            simpa [e', e₀'] using this.symm
          have hsum_eq : ∑ i : Fin a, e i.succ = ∑ i : Fin a, e₀ i.succ :=
            Finset.sum_congr rfl fun i _ ↦ hsucc i
          omega
        · have := congrArg (fun g : Fin a →₀ ℕ ↦ g i) heq'
          simpa [e', e₀'] using this.symm
      rw [Finset.sum_eq_single e₀ hterm2 (fun h ↦ (h he₀).elim)]
      simp only [dehomog, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
        one_pow, one_mul]
      have hmon0 : MvPolynomial.C (Hm.coeff e₀) *
          ∏ i : Fin a, MvPolynomial.X i ^ (e₀ i.succ) =
          MvPolynomial.monomial e₀' (Hm.coeff e₀) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        rfl
      rw [hmon0, MvPolynomial.coeff_monomial, if_pos rfl]
    rw [hcoeff0, MvPolynomial.coeff_zero] at hcoeff_eq
    exact MvPolynomial.mem_support_iff.mp he₀ hcoeff_eq.symm
  rw [← DirectSum.sum_decompose_of_support_subset
    (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) H Finset.Subset.rfl]
  exact Finset.sum_eq_zero fun m _ ↦ hcomp m

private lemma totalDegree_dehomog_le {K : Type*} [Field K] {a d : ℕ}
    {H : MvPolynomial (Fin (a + 1)) K}
    (hH : H ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K d) :
    (dehomog H).totalDegree ≤ d := by
  rw [mvPolynomial_eq_sum_prod H, map_sum]
  refine totalDegree_sum_le H.support _ d fun e he ↦ ?_
  have hd := sum_eq_of_mem_support_of_mem_homogeneousSubmodule hH he
  rw [Fin.sum_univ_succ] at hd
  simp only [dehomog, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
    one_pow, one_mul]
  let e' : Fin a →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin a ↦ e i.succ)
  have hmon : MvPolynomial.C (H.coeff e) *
      ∏ i : Fin a, MvPolynomial.X i ^ (e i.succ) =
      MvPolynomial.monomial e' (H.coeff e) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  rw [hmon]
  refine (MvPolynomial.totalDegree_monomial_le e' _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  change ∑ i : Fin a, e' i ≤ d
  have : ∑ i : Fin a, e' i = ∑ i : Fin a, e i.succ := rfl
  omega

private lemma homog_dehomog_eq {K : Type*} [Field K] {a d : ℕ}
    {H : MvPolynomial (Fin (a + 1)) K}
    (hH : H ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K d) :
    homog d (dehomog H) = H := by
  apply alphaMap_injective
  rw [alphaMap_homog (totalDegree_dehomog_le hH), alphaMap_of_mem_homogeneousSubmodule hH]

private lemma homog_eq_X0_pow_mul {K : Type*} [Field K] {a : ℕ}
    {f : MvPolynomial (Fin a) K} {d₁ d₂ : ℕ} (h1 : f.totalDegree ≤ d₁) (h12 : d₁ ≤ d₂) :
    homog d₂ f = MvPolynomial.X 0 ^ (d₂ - d₁) * homog d₁ f := by
  apply alphaMap_injective
  rw [alphaMap_homog (h1.trans h12), map_mul, map_pow, alphaMap_homog h1]
  simp only [alphaMap, MvPolynomial.eval₂Hom_X', Fin.cases_zero]
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h12]

private lemma homog_add {K : Type*} [Field K] {a d : ℕ}
    {u v : MvPolynomial (Fin a) K} (hu : u.totalDegree ≤ d) (hv : v.totalDegree ≤ d) :
    homog d (u + v) = homog d u + homog d v := by
  apply alphaMap_injective
  rw [map_add, alphaMap_homog hu, alphaMap_homog hv,
    alphaMap_homog ((MvPolynomial.totalDegree_add u v).trans (max_le hu hv)), map_add, add_mul]

private lemma homog_mul {K : Type*} [Field K] {a d₁ d₂ : ℕ}
    {u v : MvPolynomial (Fin a) K} (hu : u.totalDegree ≤ d₁) (hv : v.totalDegree ≤ d₂) :
    homog (d₁ + d₂) (u * v) = homog d₁ u * homog d₂ v := by
  apply alphaMap_injective
  rw [map_mul, alphaMap_homog hu, alphaMap_homog hv,
    alphaMap_homog ((MvPolynomial.totalDegree_mul u v).trans (Nat.add_le_add hu hv)),
    map_mul, pow_add]
  ac_rfl

/-- Evaluation along the affine line `Z_0 ↦ T, X_{i+1} ↦ p_i * T`. -/
private noncomputable def evalLine {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    MvPolynomial (Fin (a + 1)) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C
    (Fin.cases Polynomial.X (fun i ↦ Polynomial.C (p i) * Polynomial.X))

private noncomputable def pointHomogPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    Ideal (MvPolynomial (Fin (a + 1)) K) :=
  RingHom.ker (evalLine p)

private instance pointHomogPrime_isPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (pointHomogPrime p).IsPrime :=
  RingHom.ker_isPrime _

private lemma map_eval_comp_alphaMap {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (Polynomial.mapRingHom (MvPolynomial.eval p)).comp alphaMap = evalLine p := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [alphaMap, evalLine]
  · intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [alphaMap, evalLine]
    · simp [alphaMap, evalLine]

private lemma X0_notMem_pointHomogPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    MvPolynomial.X 0 ∉ pointHomogPrime p := by
  change evalLine p (MvPolynomial.X 0) ≠ 0
  simp [evalLine, Polynomial.X_ne_zero]

private lemma pointHomogPrime_injective {K : Type*} [Field K] {a : ℕ} :
    Function.Injective (pointHomogPrime (K := K) (a := a)) := by
  intro p q hpq
  funext i
  have hmem : MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0 ∈
      pointHomogPrime p := by
    change evalLine p (MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0) = 0
    simp only [evalLine, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Fin.cases_succ, Fin.cases_zero, sub_self]
  rw [hpq] at hmem
  change evalLine q (MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0) = 0 at hmem
  simp only [evalLine, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    Fin.cases_succ, Fin.cases_zero] at hmem
  have hc := congrArg (fun g : Polynomial K ↦ g.coeff 1) hmem
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_zero, sub_eq_zero] at hc
  exact hc.symm

private lemma pointHomogPrime_eq_span {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    pointHomogPrime p = Ideal.span
      (Set.range fun i : Fin a ↦ MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0) := by
  set J : Ideal (MvPolynomial (Fin (a + 1)) K) :=
    Ideal.span
      (Set.range fun i : Fin a ↦ MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0)
  apply le_antisymm
  · intro u hu
    let liftPoly : Polynomial K →+* MvPolynomial (Fin (a + 1)) K ⧸ J :=
      Polynomial.eval₂RingHom ((Ideal.Quotient.mk J).comp MvPolynomial.C)
        (Ideal.Quotient.mk J (MvPolynomial.X 0))
    have hcomp : liftPoly.comp (evalLine p) = Ideal.Quotient.mk J := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [liftPoly, evalLine]
      · intro j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [liftPoly, evalLine]
        · simp only [RingHom.comp_apply, evalLine, MvPolynomial.eval₂Hom_X', Fin.cases_succ,
            liftPoly, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
          have hgen : MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0 ∈ J :=
            Ideal.subset_span ⟨i, rfl⟩
          have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hgen
          rw [map_sub, map_mul, sub_eq_zero] at hzero
          exact hzero.symm
    have hmk : Ideal.Quotient.mk J u = 0 := by
      rw [← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hu, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change evalLine p (MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0) = 0
    simp only [evalLine, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Fin.cases_succ, Fin.cases_zero, sub_self]

private lemma height_pointHomogPrime_le {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (pointHomogPrime p).height ≤ (a : ℕ∞) := by
  have hp_min_self : pointHomogPrime p ∈ (pointHomogPrime p).minimalPrimes :=
    ⟨⟨pointHomogPrime_isPrime p, le_rfl⟩, fun _ hq _ ↦ hq.2⟩
  have hp_span : (pointHomogPrime p).spanRank.toENat ≤ (a : ℕ∞) := by
    rw [pointHomogPrime_eq_span p]
    exact spanRank_toENat_span_range_le _
  exact (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hp_min_self).trans hp_span

private noncomputable def coordHomogMap {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) (k : ℕ) :
    MvPolynomial (Fin (a + 1)) K →+* MvPolynomial (Fin (a + 1)) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (MvPolynomial.X 0)
      (fun i : Fin a ↦ if (i : ℕ) < k then MvPolynomial.C (p i) * MvPolynomial.X 0
        else MvPolynomial.X i.succ))

private noncomputable def coordHomogPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) (k : ℕ) :
    Ideal (MvPolynomial (Fin (a + 1)) K) :=
  RingHom.ker (coordHomogMap p k)

private instance coordHomogPrime_isPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) (k : ℕ) :
    (coordHomogPrime p k).IsPrime :=
  RingHom.ker_isPrime _

private lemma coordHomogPrime_eq_idealOfList {K : Type*} [Field K] {a : ℕ} (p : Fin a → K)
    (k : ℕ) (hk : k ≤ a) :
    coordHomogPrime p k =
      idealOfList (prefixList
        (extendFin (fun i : Fin a ↦
          MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0)) k) := by
  set L : ℕ → MvPolynomial (Fin (a + 1)) K :=
    extendFin (fun i : Fin a ↦ MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0)
  set J := idealOfList (prefixList L k)
  apply le_antisymm
  · intro u hu
    have hcomp : (Ideal.Quotient.mk J).comp (coordHomogMap p k) = Ideal.Quotient.mk J := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [coordHomogMap]
      · intro j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [coordHomogMap]
        · simp only [RingHom.comp_apply, coordHomogMap, MvPolynomial.eval₂Hom_X', Fin.cases_succ]
          split_ifs with hik
          · have hgen : MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0 ∈ J := by
              refine mem_idealOfList_of_mem (mem_prefixList.mpr ⟨i.val, hik, ?_⟩)
              simp [L, extendFin, i.isLt]
            have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hgen
            rw [map_sub, sub_eq_zero] at hzero
            exact hzero.symm
          · rfl
    have hmk : Ideal.Quotient.mk J u = 0 := by
      rw [← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hu, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · refine idealOfList_le fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_prefixList.mp hx
    have hia : i < a := lt_of_lt_of_le hi hk
    simp only [L, extendFin, dif_pos hia]
    rw [coordHomogPrime, RingHom.mem_ker]
    simp only [coordHomogMap, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Fin.cases_succ, Fin.cases_zero, hi, ↓reduceIte, sub_self]

private lemma linearGen_notMem_coordHomogPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K)
    (i : Fin a) :
    MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0 ∉ coordHomogPrime p (i : ℕ) := by
  intro hmem
  change MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.cases (MvPolynomial.X 0)
      (fun j : Fin a ↦ if (j : ℕ) < (i : ℕ) then MvPolynomial.C (p j) * MvPolynomial.X 0
        else MvPolynomial.X j.succ))
    (MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0) = 0 at hmem
  simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    Fin.cases_succ, Fin.cases_zero, lt_irrefl, ↓reduceIte] at hmem
  have h1 := congrArg (MvPolynomial.eval (Fin.cases (1 : K) (Function.update p i (p i + 1)))) hmem
  simp at h1

private lemma isIdealRegSeq_pointHomogPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    IsIdealRegSeq ⊥
      (prefixList
        (extendFin (fun i : Fin a ↦
          MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0)) a) := by
  set L : ℕ → MvPolynomial (Fin (a + 1)) K :=
    extendFin (fun i : Fin a ↦ MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0)
  have hstep : ∀ k ≤ a, IsIdealRegSeq ⊥ (prefixList L k) := by
    intro k
    induction k with
    | zero => intro _; trivial
    | succ k ih =>
      intro hka
      have hk_lt : k < a := Nat.lt_of_succ_le hka
      rw [prefixList, isIdealRegSeq_append]
      refine ⟨ih (Nat.le_of_lt hk_lt), ?_, trivial⟩
      rw [bot_sup_eq, ← coordHomogPrime_eq_idealOfList p k (Nat.le_of_lt hk_lt)]
      intro r hr
      have hLk : L k = MvPolynomial.X (⟨k, hk_lt⟩ : Fin a).succ -
          MvPolynomial.C (p ⟨k, hk_lt⟩) * MvPolynomial.X 0 := by
        simp [L, extendFin, hk_lt]
      rw [hLk] at hr
      exact ((coordHomogPrime_isPrime p k).mem_or_mem hr).resolve_left
        (linearGen_notMem_coordHomogPrime p ⟨k, hk_lt⟩)
  exact hstep a le_rfl

private lemma le_height_pointHomogPrime {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    (a : ℕ∞) ≤ (pointHomogPrime p).height := by
  have hchain : ∀ k ≤ a, (k : ℕ∞) ≤ (coordHomogPrime p k).height := by
    intro k
    induction k with
    | zero => intro _; exact bot_le
    | succ k ih =>
      intro hka
      have hk_lt : k < a := Nat.lt_of_succ_le hka
      have hle : coordHomogPrime p k ≤ coordHomogPrime p (k + 1) := by
        rw [coordHomogPrime_eq_idealOfList p k (Nat.le_of_lt hk_lt),
          coordHomogPrime_eq_idealOfList p (k + 1) hka, prefixList, idealOfList_append]
        exact le_sup_left
      have hlt : coordHomogPrime p k < coordHomogPrime p (k + 1) := by
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem : MvPolynomial.X (⟨k, hk_lt⟩ : Fin a).succ -
            MvPolynomial.C (p ⟨k, hk_lt⟩) * MvPolynomial.X 0 ∈ coordHomogPrime p (k + 1) := by
          rw [coordHomogPrime_eq_idealOfList p (k + 1) hka]
          refine mem_idealOfList_of_mem (mem_prefixList.mpr ⟨k, Nat.lt_succ_self k, ?_⟩)
          simp [extendFin, hk_lt]
        rw [← heq] at hmem
        exact linearGen_notMem_coordHomogPrime p ⟨k, hk_lt⟩ hmem
      calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
        _ ≤ (coordHomogPrime p k).height + 1 := add_le_add_left (ih (Nat.le_of_lt hk_lt)) 1
        _ ≤ (coordHomogPrime p (k + 1)).height := prime_height_add_one_le hlt
  have htop : coordHomogPrime p a = pointHomogPrime p := by
    rw [coordHomogPrime_eq_idealOfList p a le_rfl, idealOfList_prefixList_extendFin,
      pointHomogPrime_eq_span p]
  rw [← htop]
  exact hchain a le_rfl

private lemma pointHomogPrime_mem_minimalPrimes_homog {K : Type*} [Field K] {a m d : ℕ}
    (g : Fin m → MvPolynomial (Fin a) K)
    (hdeg : ∀ j : Fin m, (g j).totalDegree ≤ d)
    (p : Fin a → K)
    (hmin : pointMaxIdeal p ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    pointHomogPrime p ∈ (Ideal.span (Set.range fun j ↦ homog d (g j))).minimalPrimes := by
  have hle_Q : Ideal.span (Set.range fun j ↦ homog d (g j)) ≤ pointHomogPrime p := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change evalLine p (homog d (g j)) = 0
    rw [← map_eval_comp_alphaMap, RingHom.comp_apply, alphaMap_homog (hdeg j)]
    have hgj : MvPolynomial.eval p (g j) = 0 := hmin.1.2 (Ideal.subset_span ⟨j, rfl⟩)
    simp [hgj]
  refine ⟨⟨pointHomogPrime_isPrime p, hle_Q⟩, ?_⟩
  intro P ⟨hP_prime, hG_le_P⟩ hPQ
  have hX0_notP : MvPolynomial.X 0 ∉ P := fun h ↦ X0_notMem_pointHomogPrime p (hPQ h)
  have hcancel : ∀ {k : ℕ} {H : MvPolynomial (Fin (a + 1)) K},
      MvPolynomial.X 0 ^ k * H ∈ P → H ∈ P := by
    intro k H hmem
    induction k with
    | zero => simpa using hmem
    | succ k ih =>
      rw [pow_succ', mul_assoc] at hmem
      exact ih ((hP_prime.mem_or_mem hmem).resolve_left hX0_notP)
  let q : Ideal (MvPolynomial (Fin a) K) :=
    { carrier := {u | homog u.totalDegree u ∈ P}
      zero_mem' := by
        change homog 0 (0 : MvPolynomial (Fin a) K) ∈ P
        simp [homog]
      add_mem' := by
        intro u v hu hv
        set D := max u.totalDegree v.totalDegree
        have huD : homog D u ∈ P := by
          rw [homog_eq_X0_pow_mul le_rfl (le_max_left _ _)]
          exact P.mul_mem_left _ hu
        have hvD : homog D v ∈ P := by
          rw [homog_eq_X0_pow_mul le_rfl (le_max_right _ _)]
          exact P.mul_mem_left _ hv
        have huvD : homog D (u + v) ∈ P := by
          rw [homog_add (le_max_left _ _) (le_max_right _ _)]
          exact P.add_mem huD hvD
        rw [homog_eq_X0_pow_mul le_rfl ((MvPolynomial.totalDegree_add u v).trans le_rfl)] at huvD
        exact hcancel huvD
      smul_mem' := by
        intro r u hu
        have hru : homog (r.totalDegree + u.totalDegree) (r * u) ∈ P := by
          rw [homog_mul le_rfl le_rfl]
          exact P.mul_mem_left _ hu
        rw [homog_eq_X0_pow_mul le_rfl (MvPolynomial.totalDegree_mul r u)] at hru
        exact hcancel hru }
  have hq_prime : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin a) K) ∈ q := htop ▸ Submodule.mem_top
      change homog (1 : MvPolynomial (Fin a) K).totalDegree 1 ∈ P at h1
      have h1' : homog 0 (1 : MvPolynomial (Fin a) K) = 1 := by
        apply alphaMap_injective
        rw [alphaMap_homog (by simp), map_one, pow_zero, mul_one, map_one]
      have hdeg1 : (1 : MvPolynomial (Fin a) K).totalDegree = 0 := by simp
      rw [hdeg1, h1'] at h1
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    · intro u v huv
      have hmul : homog u.totalDegree u * homog v.totalDegree v ∈ P := by
        rw [← homog_mul le_rfl le_rfl,
          homog_eq_X0_pow_mul le_rfl (MvPolynomial.totalDegree_mul u v)]
        exact P.mul_mem_left _ huv
      exact hP_prime.mem_or_mem hmul
  have hIg_le_q : Ideal.span (Set.range g) ≤ q := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have hGj : homog d (g j) ∈ P := hG_le_P (Ideal.subset_span ⟨j, rfl⟩)
    rw [homog_eq_X0_pow_mul le_rfl (hdeg j)] at hGj
    exact hcancel hGj
  have hq_le_m : q ≤ pointMaxIdeal p := by
    intro u hu
    have huQ : homog u.totalDegree u ∈ pointHomogPrime p := hPQ hu
    change evalLine p (homog u.totalDegree u) = 0 at huQ
    rw [← map_eval_comp_alphaMap, RingHom.comp_apply, alphaMap_homog le_rfl, map_mul,
      Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X] at huQ
    have hc := congrArg (fun g : Polynomial K ↦ g.coeff u.totalDegree) huQ
    have hev : MvPolynomial.eval p u = 0 := by simpa [Polynomial.coeff_C_mul_X_pow] using hc
    exact RingHom.mem_ker.mpr hev
  have hm_le_q : pointMaxIdeal p ≤ q := hmin.2 ⟨hq_prime, hIg_le_q⟩ hq_le_m
  rw [pointHomogPrime_eq_span p, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hi_mem : MvPolynomial.X i - MvPolynomial.C (p i) ∈ q :=
    hm_le_q (by simp [pointMaxIdeal, RingHom.mem_ker])
  have hdeg_lin : (MvPolynomial.X i - MvPolynomial.C (p i)).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← map_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X i).le
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  have hlin_homog : homog 1 (MvPolynomial.X i - MvPolynomial.C (p i)) =
      MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0 := by
    apply alphaMap_injective
    rw [alphaMap_homog hdeg_lin]
    simp only [alphaMap, map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, Fin.cases_succ, Fin.cases_zero, pow_one, sub_mul]
  dsimp only
  rw [← hlin_homog, homog_eq_X0_pow_mul le_rfl hdeg_lin]
  exact P.mul_mem_left _ hi_mem

/-- Ring homomorphism `R_{𝔪_p} →+* S_{Q_p}` sending `X_i ↦ X_{i+1} / Z_0`. -/
private noncomputable def psiBase {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    MvPolynomial (Fin a) K →+* Localization.AtPrime (pointHomogPrime p) :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial (Fin (a + 1)) K) (Localization.AtPrime (pointHomogPrime p))).comp
      MvPolynomial.C)
    (fun i : Fin a ↦
      IsLocalization.mk' (Localization.AtPrime (pointHomogPrime p))
        (MvPolynomial.X i.succ)
        (⟨MvPolynomial.X 0, X0_notMem_pointHomogPrime p⟩ : (pointHomogPrime p).primeCompl))

private lemma X0_pow_mul_psiBase {K : Type*} [Field K] {a : ℕ} (p : Fin a → K)
    {d : ℕ} {u : MvPolynomial (Fin a) K} (hu : u.totalDegree ≤ d) :
    algebraMap (MvPolynomial (Fin (a + 1)) K) (Localization.AtPrime (pointHomogPrime p))
        (MvPolynomial.X 0 ^ d) * psiBase p u =
      algebraMap (MvPolynomial (Fin (a + 1)) K) (Localization.AtPrime (pointHomogPrime p))
        (homog d u) := by
  let ι := algebraMap (MvPolynomial (Fin (a + 1)) K) (Localization.AtPrime (pointHomogPrime p))
  conv_lhs => rw [mvPolynomial_eq_sum_prod u]
  unfold homog
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : ∑ i : Fin a, e i ≤ d := (sum_le_totalDegree he).trans hu
  simp only [psiBase, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.comp_apply]
  have hpow : ι (MvPolynomial.X 0) ^ d =
      ι (MvPolynomial.X 0) ^ (d - ∑ i : Fin a, e i) *
        ∏ i : Fin a, ι (MvPolynomial.X 0) ^ (e i) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hle]
  let sX0 : (pointHomogPrime p).primeCompl := ⟨MvPolynomial.X 0, X0_notMem_pointHomogPrime p⟩
  have hprod : (∏ i : Fin a, ι (MvPolynomial.X 0) ^ (e i)) *
      (∏ i : Fin a, IsLocalization.mk' (Localization.AtPrime (pointHomogPrime p))
        (MvPolynomial.X i.succ) sX0 ^ (e i)) =
      ∏ i : Fin a, ι (MvPolynomial.X i.succ) ^ (e i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_pow, mul_comm, IsLocalization.mk'_spec]
  calc ι (MvPolynomial.X 0) ^ d *
          (ι (MvPolynomial.C (u.coeff e)) *
            ∏ i : Fin a, IsLocalization.mk' (Localization.AtPrime (pointHomogPrime p))
              (MvPolynomial.X i.succ) sX0 ^ (e i))
      = ι (MvPolynomial.C (u.coeff e)) *
          ι (MvPolynomial.X 0) ^ (d - ∑ i : Fin a, e i) *
          ((∏ i : Fin a, ι (MvPolynomial.X 0) ^ (e i)) *
            ∏ i : Fin a, IsLocalization.mk' (Localization.AtPrime (pointHomogPrime p))
              (MvPolynomial.X i.succ) sX0 ^ (e i)) := by
        rw [hpow]
        ac_rfl
    _ = ι (MvPolynomial.C (u.coeff e)) *
          ι (MvPolynomial.X 0) ^ (d - ∑ i : Fin a, e i) *
          ∏ i : Fin a, ι (MvPolynomial.X i.succ) ^ (e i) := by
        rw [hprod]

private lemma isUnit_psiBase_of_notMem {K : Type*} [Field K] {a : ℕ} (p : Fin a → K)
    (s : (pointMaxIdeal p).primeCompl) :
    IsUnit (psiBase p (s : MvPolynomial (Fin a) K)) := by
  have hnotQ : homog (s : MvPolynomial (Fin a) K).totalDegree s ∉ pointHomogPrime p := by
    intro hmem
    change evalLine p (homog (s : MvPolynomial (Fin a) K).totalDegree s) = 0 at hmem
    rw [← map_eval_comp_alphaMap, RingHom.comp_apply, alphaMap_homog le_rfl, map_mul,
      Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X] at hmem
    have hc := congrArg (fun g : Polynomial K ↦ g.coeff (s : MvPolynomial (Fin a) K).totalDegree) hmem
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_zero] at hc
    exact s.property hc
  have hu_hom : IsUnit
      (algebraMap (MvPolynomial (Fin (a + 1)) K) (Localization.AtPrime (pointHomogPrime p))
        (homog (s : MvPolynomial (Fin a) K).totalDegree s)) :=
    IsLocalization.map_units (Localization.AtPrime (pointHomogPrime p))
      (⟨_, hnotQ⟩ : (pointHomogPrime p).primeCompl)
  rw [← X0_pow_mul_psiBase p le_rfl] at hu_hom
  exact isUnit_of_mul_isUnit_right hu_hom

private noncomputable def psiMap {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    Localization.AtPrime (pointMaxIdeal p) →+* Localization.AtPrime (pointHomogPrime p) :=
  IsLocalization.lift (isUnit_psiBase_of_notMem p)

private lemma alphaMap_X0 {K : Type*} [Field K] {a : ℕ} :
    alphaMap (K := K) (a := a) (MvPolynomial.X 0) = Polynomial.X := by
  simp [alphaMap]

private lemma comap_map_psiMap {K : Type*} [Field K] {a : ℕ} (p : Fin a → K)
    (L : Ideal (Localization.AtPrime (pointMaxIdeal p))) :
    (L.map (psiMap p)).comap (psiMap p) = L := by
  let R := MvPolynomial (Fin a) K
  let S := MvPolynomial (Fin (a + 1)) K
  let A := Localization.AtPrime (pointMaxIdeal p)
  let B := Localization.AtPrime (pointHomogPrime p)
  let gamma : S →+* Polynomial A :=
    (Polynomial.mapRingHom (algebraMap R A)).comp alphaMap
  have hpoly_ideal : ∀ {P₁ P₂ : Polynomial A},
      (∀ n, P₁.coeff n ∈ L) → (∀ n, P₂.coeff n ∈ L) → ∀ n, (P₁ + P₂).coeff n ∈ L := by
    intro P₁ P₂ h1 h2 n
    rw [Polynomial.coeff_add]
    exact L.add_mem (h1 n) (h2 n)
  have hpoly_mul : ∀ {P₁ P₂ : Polynomial A},
      (∀ n, P₂.coeff n ∈ L) → ∀ n, (P₁ * P₂).coeff n ∈ L := by
    intro P₁ P₂ h2 n
    rw [Polynomial.coeff_mul]
    exact L.sum_mem fun x _ ↦ L.mul_mem_left _ (h2 x.2)
  have hclear : ∀ u ∈ L.map (psiMap p),
      ∃ (w H : S), w ∉ pointHomogPrime p ∧
        algebraMap S B w * u = algebraMap S B H ∧
        ∀ n : ℕ, (gamma H).coeff n ∈ L := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a₀, ha₀, rfl⟩
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (pointMaxIdeal p).primeCompl a₀
      have hrL : algebraMap R A r ∈ L := by
        rw [← IsLocalization.mk'_spec A r s]
        exact L.mul_mem_right _ ha₀
      let dr := r.totalDegree
      let ds := (s : R).totalDegree
      have hs_notQ : homog ds (s : R) ∉ pointHomogPrime p := by
        intro hmem
        change evalLine p (homog ds (s : R)) = 0 at hmem
        rw [← map_eval_comp_alphaMap, RingHom.comp_apply, alphaMap_homog le_rfl, map_mul,
          Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X] at hmem
        have hc := congrArg (fun g : Polynomial K ↦ g.coeff ds) hmem
        have hev : MvPolynomial.eval p (s : R) = 0 := by
          simpa [Polynomial.coeff_C_mul_X_pow, ds] using hc
        exact s.property (RingHom.mem_ker.mpr hev)
      have hX0_pow_notQ : ∀ k : ℕ, MvPolynomial.X 0 ^ k ∉ pointHomogPrime p := fun k ↦ by
        induction k with
        | zero =>
          rw [pow_zero]
          intro h1
          exact (pointHomogPrime_isPrime p).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        | succ k ih =>
          rw [pow_succ]
          intro h
          rcases (pointHomogPrime_isPrime p).mem_or_mem h with h1 | h2
          · exact ih h1
          · exact X0_notMem_pointHomogPrime p h2
      refine ⟨MvPolynomial.X 0 ^ dr * homog ds (s : R), MvPolynomial.X 0 ^ ds * homog dr r, ?_, ?_, ?_⟩
      · intro hmul
        rcases (pointHomogPrime_isPrime p).mem_or_mem hmul with h1 | h2
        · exact hX0_pow_notQ dr h1
        · exact hs_notQ h2
      · have hpsi_mk : psiMap p (IsLocalization.mk' A r s) * psiBase p (s : R) = psiBase p r := by
          have h1 := congrArg (psiMap p) (IsLocalization.mk'_spec A r s)
          rw [map_mul] at h1
          have hps : psiMap p (algebraMap R A (s : R)) = psiBase p (s : R) := IsLocalization.lift_eq _ _
          have hpr : psiMap p (algebraMap R A r) = psiBase p r := IsLocalization.lift_eq _ _
          rw [hps, hpr] at h1
          exact h1
        calc algebraMap S B (MvPolynomial.X 0 ^ dr * homog ds (s : R)) *
                psiMap p (IsLocalization.mk' A r s)
            = algebraMap S B (MvPolynomial.X 0 ^ dr) *
                (algebraMap S B (MvPolynomial.X 0 ^ ds) * psiBase p (s : R)) *
                psiMap p (IsLocalization.mk' A r s) := by
              rw [map_mul, X0_pow_mul_psiBase p le_rfl]
          _ = algebraMap S B (MvPolynomial.X 0 ^ ds) *
                (algebraMap S B (MvPolynomial.X 0 ^ dr) *
                  (psiMap p (IsLocalization.mk' A r s) * psiBase p (s : R))) := by
              ac_rfl
          _ = algebraMap S B (MvPolynomial.X 0 ^ ds * homog dr r) := by
              rw [hpsi_mk, X0_pow_mul_psiBase p le_rfl, map_mul]
      · intro n
        have hgam_X0 : gamma (MvPolynomial.X 0 : S) = Polynomial.X := by
          dsimp only [gamma]
          rw [RingHom.comp_apply, alphaMap_X0, Polynomial.coe_mapRingHom, Polynomial.map_X]
        have hgam : gamma (MvPolynomial.X 0 ^ ds * homog dr r) =
            Polynomial.C (algebraMap R A r) * Polynomial.X ^ (ds + dr) := by
          rw [map_mul, map_pow, hgam_X0]
          dsimp only [gamma]
          rw [RingHom.comp_apply, alphaMap_homog (le_rfl : r.totalDegree ≤ dr),
            Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, mul_left_comm, ← pow_add]
        rw [hgam, Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact hrL
        · exact L.zero_mem
    · refine ⟨1, 0, ?_, by simp, fun n ↦ by simp [L.zero_mem]⟩
      intro h1
      exact (pointHomogPrime_isPrime p).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    · rintro u₁ u₂ _ _ ⟨w₁, H₁, hw₁, heq₁, hL₁⟩ ⟨w₂, H₂, hw₂, heq₂, hL₂⟩
      refine ⟨w₁ * w₂, w₂ * H₁ + w₁ * H₂, ?_, ?_, ?_⟩
      · intro hmul
        rcases (pointHomogPrime_isPrime p).mem_or_mem hmul with h1 | h2
        · exact hw₁ h1
        · exact hw₂ h2
      · rw [map_mul, mul_add, map_add, map_mul, map_mul]
        calc algebraMap S B w₁ * algebraMap S B w₂ * u₁ +
                algebraMap S B w₁ * algebraMap S B w₂ * u₂
            = algebraMap S B w₂ * (algebraMap S B w₁ * u₁) +
                algebraMap S B w₁ * (algebraMap S B w₂ * u₂) := by ring
          _ = algebraMap S B w₂ * algebraMap S B H₁ + algebraMap S B w₁ * algebraMap S B H₂ := by
              rw [heq₁, heq₂]
      · intro n
        rw [map_add, map_mul, map_mul]
        exact hpoly_ideal (hpoly_mul hL₁) (hpoly_mul hL₂) n
    · rintro b u _ ⟨w, H, hw, heq, hL⟩
      obtain ⟨⟨h, t⟩, rfl⟩ := IsLocalization.mk'_surjective (pointHomogPrime p).primeCompl b
      refine ⟨(t : S) * w, h * H, ?_, ?_, ?_⟩
      · intro hmul
        rcases (pointHomogPrime_isPrime p).mem_or_mem hmul with h1 | h2
        · exact t.property h1
        · exact hw h2
      · change algebraMap S B ((t : S) * w) * (IsLocalization.mk' B h t * u) =
          algebraMap S B (h * H)
        rw [map_mul, map_mul]
        calc algebraMap S B t * algebraMap S B w * (IsLocalization.mk' B h t * u)
            = (IsLocalization.mk' B h t * algebraMap S B t) * (algebraMap S B w * u) := by
              ac_rfl
          _ = algebraMap S B h * algebraMap S B H := by
              rw [IsLocalization.mk'_spec, heq]
      · intro n
        rw [map_mul]
        exact hpoly_mul hL n
  apply le_antisymm _ Ideal.le_comap_map
  intro z hz
  obtain ⟨⟨r₀, s₀⟩, rfl⟩ := IsLocalization.mk'_surjective (pointMaxIdeal p).primeCompl z
  have hr₀_mem : psiMap p (algebraMap R A r₀) ∈ L.map (psiMap p) := by
    rw [← IsLocalization.mk'_spec A r₀ s₀, map_mul]
    exact (L.map (psiMap p)).mul_mem_right _ hz
  obtain ⟨w, H, hw, heq, hL⟩ := hclear _ hr₀_mem
  let d₀ := r₀.totalDegree
  have hB_eq : algebraMap S B (w * homog d₀ r₀) = algebraMap S B (MvPolynomial.X 0 ^ d₀ * H) := by
    rw [map_mul, map_mul, ← X0_pow_mul_psiBase p le_rfl]
    have hpsi_r₀ : psiMap p (algebraMap R A r₀) = psiBase p r₀ := IsLocalization.lift_eq _ r₀
    rw [hpsi_r₀] at heq
    calc algebraMap S B w * (algebraMap S B (MvPolynomial.X 0 ^ d₀) * psiBase p r₀)
        = algebraMap S B (MvPolynomial.X 0 ^ d₀) * (algebraMap S B w * psiBase p r₀) := by
          rw [mul_left_comm]
      _ = algebraMap S B (MvPolynomial.X 0 ^ d₀) * algebraMap S B H := by rw [heq]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (pointHomogPrime p).primeCompl B).mp hB_eq
  have hc_ne : (c : S) ≠ 0 := by
    intro h0
    exact c.property (h0 ▸ (pointHomogPrime p).zero_mem)
  have hS_eq : w * homog d₀ r₀ = MvPolynomial.X 0 ^ d₀ * H := mul_left_cancel₀ hc_ne hc
  have hgam_eq := congrArg gamma hS_eq
  have hgam_X0 : gamma (MvPolynomial.X 0) = Polynomial.X := by
    dsimp only [gamma]
    rw [RingHom.comp_apply, alphaMap_X0, Polynomial.coe_mapRingHom, Polynomial.map_X]
  have hgam_hom : gamma (homog d₀ r₀) = Polynomial.C (algebraMap R A r₀) * Polynomial.X ^ d₀ := by
    dsimp only [gamma]
    rw [RingHom.comp_apply, alphaMap_homog (le_rfl : r₀.totalDegree ≤ d₀),
      Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
  rw [map_mul, map_mul, map_pow, hgam_X0, hgam_hom] at hgam_eq
  have hw_eval_ne : evalLine p w ≠ 0 := hw
  have hex_n : ∃ n : ℕ, (evalLine p w).coeff n ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hw_eval_ne
    ext n
    simp [hall n]
  obtain ⟨n, hn⟩ := hex_n
  have hn' : (alphaMap w).coeff n ∉ pointMaxIdeal p := by
    intro hmem
    apply hn
    rw [← map_eval_comp_alphaMap, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map]
    exact hmem
  have hunit : IsUnit ((gamma w).coeff n) := by
    have hcoeff : (gamma w).coeff n = algebraMap R A ((alphaMap w).coeff n) := by
      simp [gamma, Polynomial.coeff_map]
    rw [hcoeff]
    exact IsLocalization.map_units A (⟨_, hn'⟩ : (pointMaxIdeal p).primeCompl)
  have hcoeff_eq := congrArg (fun q : Polynomial A ↦ q.coeff (n + d₀)) hgam_eq
  rw [← mul_assoc, coeff_mul_X_pow_add, mul_comm (Polynomial.X ^ d₀), coeff_mul_X_pow_add,
    Polynomial.coeff_mul_C] at hcoeff_eq
  have hr₀_in_L : algebraMap R A r₀ ∈ L := by
    obtain ⟨u, hu⟩ := hunit
    have h1 : (u⁻¹ : Aˣ) * ((gamma w).coeff n * algebraMap R A r₀) ∈ L := by
      rw [hcoeff_eq]
      exact L.mul_mem_left _ (hL n)
    rw [← hu, ← mul_assoc] at h1
    simpa using h1
  dsimp only
  rw [mk'_eq_mk'_one_mul]
  exact L.mul_mem_left _ hr₀_in_L

private lemma length_le_of_comap_map_eq {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A]
    {𝔪 : Ideal A} [𝔪.IsMaximal] (hlocal : ∀ Q : Ideal A, Q.IsPrime → Q ≤ 𝔪)
    (ψ : A →+* B) (hcm : ∀ L : Ideal A, (L.map ψ).comap ψ = L)
    (I_A : Ideal A) (hfin : Module.length B (B ⧸ I_A.map ψ) ≠ ⊤) :
    Module.length A (A ⧸ I_A) ≤ Module.length B (B ⧸ I_A.map ψ) := by
  have hex_inv : ∀ y ∈ 𝔪, ∀ a : A, ∃ v : A, v * (1 - y * a) = 1 := by
    intro y hy a
    by_contra hno
    push_neg at hno
    have hnot_top : Ideal.span {1 - y * a} ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ Ideal.span {1 - y * a} := htop ▸ Submodule.mem_top
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h1
      exact hno v (by rw [mul_comm]; exact hv.symm)
    obtain ⟨Q, hQmax, hleQ⟩ := Ideal.exists_le_maximal (Ideal.span {1 - y * a}) hnot_top
    have hQle : Q ≤ 𝔪 := hlocal Q hQmax.isPrime
    have h1m : (1 : A) ∈ 𝔪 := by
      have h := 𝔪.add_mem (hQle (hleQ (Ideal.mem_span_singleton_self _))) (𝔪.mul_mem_right a hy)
      simpa using h
    exact ‹𝔪.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1m isUnit_one)
  have hstrict_len : ∀ {L₁ L₂ : Ideal A}, L₁ < L₂ → Module.length B (B ⧸ L₁.map ψ) ≠ ⊤ →
      Module.length B (B ⧸ L₂.map ψ) + 1 ≤ Module.length B (B ⧸ L₁.map ψ) := by
    intro L₁ L₂ hlt _
    have hmap_le : L₁.map ψ ≤ L₂.map ψ := Ideal.map_mono hlt.le
    have hmap_ne : L₁.map ψ ≠ L₂.map ψ := fun heq ↦
      hlt.ne (by rw [← hcm L₁, heq, hcm L₂])
    let proj : B ⧸ L₁.map ψ →ₗ[B] B ⧸ L₂.map ψ :=
      { toFun := Ideal.Quotient.factor hmap_le
        map_add' := map_add _
        map_smul' := fun r x ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          rfl }
    have hsurj : Function.Surjective proj := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ b, rfl⟩
    haveI : Nontrivial (LinearMap.ker proj) := by
      have hnot_le : ¬ L₂.map ψ ≤ L₁.map ψ := fun hle ↦ hmap_ne (le_antisymm hmap_le hle)
      obtain ⟨b, hb₂, hb₁⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
      refine ⟨⟨⟨Ideal.Quotient.mk (L₁.map ψ) b, ?_⟩, 0, ?_⟩⟩
      · change Ideal.Quotient.mk (L₂.map ψ) b = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hb₂
      · intro h0
        have hmk : Ideal.Quotient.mk (L₁.map ψ) b = 0 := congrArg Subtype.val h0
        exact hb₁ (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    have hpos : (1 : ℕ∞) ≤ Module.length B (LinearMap.ker proj) := by
      have hp : 0 < Module.length B (LinearMap.ker proj) := Module.length_pos
      cases h : Module.length B (LinearMap.ker proj) with
      | top => exact le_top
      | coe n =>
        rw [h] at hp
        exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hp)
    have hex := Module.length_eq_add_of_exact (LinearMap.ker proj).subtype proj
      (Submodule.subtype_injective _) hsurj
      (LinearMap.exact_iff.mpr (Submodule.range_subtype (LinearMap.ker proj)).symm)
    rw [hex, add_comm (Module.length B (LinearMap.ker proj))]
    exact add_le_add le_rfl hpos
  have hstrong : ∀ n : ℕ, ∀ L : Ideal A,
      Module.length B (B ⧸ L.map ψ) ≤ (n : ℕ∞) →
      Module.length A (A ⧸ L) ≤ Module.length B (B ⧸ L.map ψ) := by
    intro n
    induction n with
    | zero =>
      intro L hle
      have h0 : Module.length B (B ⧸ L.map ψ) = 0 := le_antisymm hle bot_le
      by_cases hL : L = ⊤
      · subst hL
        have hsub : Subsingleton (A ⧸ (⊤ : Ideal A)) :=
          ⟨fun x y ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [Ideal.Quotient.eq]; exact Submodule.mem_top⟩
        rw [Module.length_eq_zero]
        exact bot_le
      · have hlt : L < ⊤ := lt_top_iff_ne_top.mpr hL
        have h1 := hstrict_len hlt (by rw [h0]; simp)
        rw [h0] at h1
        have hbad : (1 : ℕ∞) ≤ 0 := le_trans (by simp) h1
        norm_cast at hbad
    | succ n ih =>
      intro L hle
      by_cases hL : L = ⊤
      · subst hL
        have hsub : Subsingleton (A ⧸ (⊤ : Ideal A)) :=
          ⟨fun x y ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [Ideal.Quotient.eq]; exact Submodule.mem_top⟩
        rw [Module.length_eq_zero]
        exact bot_le
      · have h1not : (1 : A) ∉ L := fun h1 ↦ hL (Ideal.eq_top_of_isUnit_mem L h1 isUnit_one)
        obtain ⟨q, x, hx, hq_prime, _, hq_eq⟩ := exists_prime_colonElem_ge L h1not
        have hq_eq_m : q = 𝔪 := by
          by_contra hne
          have hq_lt : q < 𝔪 := lt_of_le_of_ne (hlocal q hq_prime) hne
          obtain ⟨y, hy_m, hy_q⟩ := not_le_iff_exists_mem_notMem.mp (not_le_of_gt hq_lt)
          have hchain_lt : ∀ k : ℕ, q ⊔ Ideal.span {y ^ (k + 1)} < q ⊔ Ideal.span {y ^ k} := by
            intro k
            refine lt_of_le_of_ne
              (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
                (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨y, pow_succ y k⟩))))) ?_
            intro heq
            have hyk : y ^ k ∈ q ⊔ Ideal.span {y ^ (k + 1)} := by
              rw [heq]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
            obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hyk
            obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hw
            obtain ⟨v, hv⟩ := hex_inv y hy_m a
            have hmul : y ^ k * (1 - y * a) ∈ q := by
              have h1 : y ^ k * (1 - y * a) = u := by
                rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hsum, add_sub_cancel_right]
              rw [h1]
              exact hu
            have hyk_q : y ^ k ∈ q := by
              have h1 : v * (y ^ k * (1 - y * a)) = y ^ k := by
                calc v * (y ^ k * (1 - y * a)) = y ^ k * (v * (1 - y * a)) := by ring
                  _ = y ^ k := by rw [hv, mul_one]
              rw [← h1]
              exact q.mul_mem_left v hmul
            exact hy_q (hq_prime.mem_of_pow_mem k hyk_q)
          have hlen_ge : ∀ k : ℕ,
              (k : ℕ∞) ≤ Module.length B (B ⧸ (q ⊔ Ideal.span {y ^ k}).map ψ) := by
            intro k
            induction k with
            | zero => exact bot_le
            | succ k ihk =>
              have hfin_k : Module.length B (B ⧸ (q ⊔ Ideal.span {y ^ (k + 1)}).map ψ) ≠ ⊤ := by
                have hLq : L ≤ q ⊔ Ideal.span {y ^ (k + 1)} :=
                  (hq_eq ▸ le_colonElem L x).trans le_sup_left
                have hproj_le : Module.length B (B ⧸ (q ⊔ Ideal.span {y ^ (k + 1)}).map ψ) ≤
                    Module.length B (B ⧸ L.map ψ) := by
                  let proj' : B ⧸ L.map ψ →ₗ[B] B ⧸ (q ⊔ Ideal.span {y ^ (k + 1)}).map ψ :=
                    { toFun := Ideal.Quotient.factor (Ideal.map_mono hLq)
                      map_add' := map_add _
                      map_smul' := fun r z ↦ by
                        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
                        rfl }
                  exact Module.length_le_of_surjective proj' fun w ↦ by
                    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
                    exact ⟨Ideal.Quotient.mk _ b, rfl⟩
                exact ne_top_of_le_ne_top (ne_top_of_le_ne_top (by simp) hle) hproj_le
              calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
                _ ≤ Module.length B (B ⧸ (q ⊔ Ideal.span {y ^ k}).map ψ) + 1 :=
                    add_le_add ihk le_rfl
                _ ≤ Module.length B (B ⧸ (q ⊔ Ideal.span {y ^ (k + 1)}).map ψ) :=
                    hstrict_len (hchain_lt k) hfin_k
          have hLq : L ≤ q ⊔ Ideal.span {y ^ (n + 2)} :=
            (hq_eq ▸ le_colonElem L x).trans le_sup_left
          have hproj_le : Module.length B (B ⧸ (q ⊔ Ideal.span {y ^ (n + 2)}).map ψ) ≤
              Module.length B (B ⧸ L.map ψ) := by
            let proj' : B ⧸ L.map ψ →ₗ[B] B ⧸ (q ⊔ Ideal.span {y ^ (n + 2)}).map ψ :=
              { toFun := Ideal.Quotient.factor (Ideal.map_mono hLq)
                map_add' := map_add _
                map_smul' := fun r z ↦ by
                  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
                  rfl }
            exact Module.length_le_of_surjective proj' fun w ↦ by
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
              exact ⟨Ideal.Quotient.mk _ b, rfl⟩
          have hbad : ((n + 2 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) :=
            (hlen_ge (n + 2)).trans (hproj_le.trans hle)
          norm_cast at hbad
          omega
        let L' := L ⊔ Ideal.span {x}
        have hlt : L < L' := lt_of_le_of_ne le_sup_left fun heq ↦
          hx (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
        have hB_fin : Module.length B (B ⧸ L.map ψ) ≠ ⊤ :=
          ne_top_of_le_ne_top (by simp) hle
        have hstep := hstrict_len hlt hB_fin
        have hL'_le : Module.length B (B ⧸ L'.map ψ) ≤ (n : ℕ∞) := by
          have h1 : Module.length B (B ⧸ L'.map ψ) + 1 ≤ ((n : ℕ∞) + 1) := by
            calc Module.length B (B ⧸ L'.map ψ) + 1
                ≤ Module.length B (B ⧸ L.map ψ) := hstep
              _ ≤ ((n + 1 : ℕ) : ℕ∞) := hle
              _ = (n : ℕ∞) + 1 := by norm_cast
          cases h : Module.length B (B ⧸ L'.map ψ) with
          | top =>
            rw [h, top_add] at h1
            have : (⊤ : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by simpa using h1
            exact (not_lt_of_ge this (by simp)).elim
          | coe m =>
            rw [h] at h1
            norm_cast at h1 ⊢
            omega
        have hih := ih L' hL'_le
        have hsimple : Module.length A (A ⧸ q) = 1 := by
          rw [hq_eq_m, Module.length_eq_one_iff, isSimpleModule_iff_quot_maximal]
          exact ⟨𝔪, ‹𝔪.IsMaximal›, ⟨LinearEquiv.refl _ _⟩⟩
        let mulX : A →ₗ[A] A ⧸ L :=
          { toFun := fun a ↦ Ideal.Quotient.mk L (a * x)
            map_add' := fun a b ↦ by rw [add_mul, map_add]
            map_smul' := fun r a ↦ by simp only [smul_eq_mul, RingHom.id_apply, mul_assoc]; rfl }
        have hker_le : q ≤ LinearMap.ker mulX := by
          intro a ha
          change Ideal.Quotient.mk L (a * x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          rwa [hq_eq] at ha
        let f : A ⧸ q →ₗ[A] A ⧸ L := Submodule.liftQ q mulX hker_le
        let g : A ⧸ L →ₗ[A] A ⧸ L' :=
          { toFun := Ideal.Quotient.factor (le_sup_left : L ≤ L')
            map_add' := map_add _
            map_smul' := fun r y ↦ by
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              rfl }
        have hf_inj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro y hy
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk L (a * x) = 0 at hy
          rw [Ideal.Quotient.eq_zero_iff_mem] at hy
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hq_eq ▸ hy)
        have hg_surj : Function.Surjective g := fun y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact ⟨Ideal.Quotient.mk L a, rfl⟩
        have hex : Function.Exact f g := by
          rw [LinearMap.exact_iff]
          ext y
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [LinearMap.mem_ker, LinearMap.mem_range]
          constructor
          · intro ha
            change Ideal.Quotient.mk L' a = 0 at ha
            rw [Ideal.Quotient.eq_zero_iff_mem] at ha
            obtain ⟨j, hj, v, hv, hsum⟩ := Submodule.mem_sup.mp ha
            obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
            refine ⟨Ideal.Quotient.mk q b, ?_⟩
            change Ideal.Quotient.mk L (b * x) = Ideal.Quotient.mk L a
            rw [Ideal.Quotient.eq]
            have hdiff : b * x - a = -j := by
              rw [← hsum, mul_comm x b]
              abel
            rw [hdiff]
            exact L.neg_mem hj
          · rintro ⟨z, hz⟩
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
            rw [← hz]
            change Ideal.Quotient.mk L' (b * x) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b, mul_comm b x⟩)
        have hlen_eq := Module.length_eq_add_of_exact f g hf_inj hg_surj hex
        rw [hlen_eq, hsimple, add_comm]
        exact (add_le_add hih le_rfl).trans hstep
  exact hstrong (Module.length B (B ⧸ I_A.map ψ)).toNat I_A (by rw [enat_coe_toNat hfin])

/-! ### Graded degree-`d` cutting, homogeneous minimal primes, and `dim_K S_M = (M + a).choose a` -/

private lemma coe_decompose_zero' {K : Type*} [Field K] {n : ℕ} (i : ℕ) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) (0 : MvPolynomial (Fin n) K) i :
      MvPolynomial (Fin n) K) = 0 := by
  have h := DirectSum.coe_decompose_sum (MvPolynomial.homogeneousSubmodule (Fin n) K)
    (∅ : Finset Bool) (fun _ ↦ (0 : MvPolynomial (Fin n) K)) i
  simpa using h

private lemma coe_decompose_add' {K : Type*} [Field K] {n : ℕ}
    (a b : MvPolynomial (Fin n) K) (i : ℕ) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) (a + b) i :
      MvPolynomial (Fin n) K) =
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) a i :
        MvPolynomial (Fin n) K) +
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) b i :
        MvPolynomial (Fin n) K) := by
  have h := DirectSum.coe_decompose_sum (MvPolynomial.homogeneousSubmodule (Fin n) K)
    (Finset.univ : Finset Bool) (fun t ↦ if t then a else b) i
  simpa [Fintype.sum_bool] using h

private lemma coe_decompose_mul_right_mem' {K : Type*} [Field K] {n d : ℕ}
    {x : MvPolynomial (Fin n) K}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d)
    (c : MvPolynomial (Fin n) K) (m : ℕ) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) (c * x) (m + d) :
      MvPolynomial (Fin n) K) =
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) c m :
        MvPolynomial (Fin n) K) * x := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin n) K
  let s := insert m (DirectSum.decompose 𝒜 c).support
  have hc : c = ∑ k ∈ s, (DirectSum.decompose 𝒜 c k : MvPolynomial (Fin n) K) :=
    (DirectSum.sum_decompose_of_support_subset 𝒜 c (Finset.subset_insert _ _)).symm
  conv_lhs => rw [hc, Finset.sum_mul]
  rw [DirectSum.coe_decompose_sum]
  rw [Finset.sum_eq_single m]
  · exact coe_decompose_of_mem_same'
      (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 c m).property hx)
  · intro k _ hkm
    exact coe_decompose_of_mem_ne'
      (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 c k).property hx) (by omega)
  · intro hm
    exact (hm (Finset.mem_insert_self _ _)).elim

private lemma coe_decompose_mul_right_mem_lt' {K : Type*} [Field K] {n d : ℕ}
    {x : MvPolynomial (Fin n) K}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d)
    (c : MvPolynomial (Fin n) K) {i : ℕ} (hi : i < d) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) (c * x) i :
      MvPolynomial (Fin n) K) = 0 := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin n) K
  have hc : c = ∑ k ∈ (DirectSum.decompose 𝒜 c).support,
      (DirectSum.decompose 𝒜 c k : MvPolynomial (Fin n) K) :=
    (DirectSum.sum_decompose_of_support_subset 𝒜 c Finset.Subset.rfl).symm
  conv_lhs => rw [hc, Finset.sum_mul]
  rw [DirectSum.coe_decompose_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  exact coe_decompose_of_mem_ne'
    (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 c k).property hx) (by omega)

private lemma isHomogeneous_bot' {K : Type*} [Field K] {n : ℕ} :
    (⊥ : Ideal (MvPolynomial (Fin n) K)).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
  intro i r hr
  rw [Ideal.mem_bot] at hr
  subst hr
  rw [coe_decompose_zero']
  exact Ideal.zero_mem _

private lemma isHomogeneous_sup' {K : Type*} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K)) :
    (I ⊔ J).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
  intro i r hr
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hr
  rw [coe_decompose_add']
  exact Ideal.add_mem _ (Ideal.mem_sup_left ((hI.mem_iff.mp ha) i))
    (Ideal.mem_sup_right ((hJ.mem_iff.mp hb) i))

private lemma isHomogeneous_span_singleton' {K : Type*} [Field K] {n d : ℕ}
    {x : MvPolynomial (Fin n) K}
    (hx : x ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d) :
    (Ideal.span {x}).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
  intro i r hr
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [mul_comm]
  by_cases hi : i < d
  · rw [coe_decompose_mul_right_mem_lt' hx c hi]
    exact Ideal.zero_mem _
  · push_neg at hi
    have hrew : i = (i - d) + d := (Nat.sub_add_cancel hi).symm
    rw [hrew, coe_decompose_mul_right_mem' hx c (i - d)]
    exact Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩

private lemma isHomogeneous_idealOfList' {K : Type*} [Field K] {n : ℕ}
    {xs : List (MvPolynomial (Fin n) K)}
    (hxs : ∀ x ∈ xs, ∃ d : ℕ, x ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d) :
    (idealOfList xs).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
  induction xs with
  | nil => exact isHomogeneous_bot'
  | cons x xs ih =>
    obtain ⟨d, hd⟩ := hxs x (by simp)
    exact isHomogeneous_sup' (isHomogeneous_span_singleton' hd)
      (ih fun y hy ↦ hxs y (by simp [hy]))

private lemma isHomogeneous_of_mem_minimalPrimes {K : Type*} [Field K] {n : ℕ}
    {I P : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (hP : P ∈ I.minimalPrimes) :
    P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin n) K
  have hP_prime : P.IsPrime := hP.1.1
  let Pstar : Ideal (MvPolynomial (Fin n) K) :=
    { carrier := {r | ∀ m : ℕ, (DirectSum.decompose 𝒜 r m : MvPolynomial (Fin n) K) ∈ P}
      zero_mem' := fun m ↦ by rw [coe_decompose_zero']; exact P.zero_mem
      add_mem' := fun ha hb m ↦ by rw [coe_decompose_add']; exact P.add_mem (ha m) (hb m)
      smul_mem' := fun c a ha m ↦ by
        change ∀ m, _ at ha
        have hc : c = ∑ k ∈ (DirectSum.decompose 𝒜 c).support,
            (DirectSum.decompose 𝒜 c k : MvPolynomial (Fin n) K) :=
          (DirectSum.sum_decompose_of_support_subset 𝒜 c Finset.Subset.rfl).symm
        have ha' : a = ∑ l ∈ (DirectSum.decompose 𝒜 a).support,
            (DirectSum.decompose 𝒜 a l : MvPolynomial (Fin n) K) :=
          (DirectSum.sum_decompose_of_support_subset 𝒜 a Finset.Subset.rfl).symm
        have hca : c * a =
            (∑ k ∈ (DirectSum.decompose 𝒜 c).support,
              (DirectSum.decompose 𝒜 c k : MvPolynomial (Fin n) K)) *
            (∑ l ∈ (DirectSum.decompose 𝒜 a).support,
              (DirectSum.decompose 𝒜 a l : MvPolynomial (Fin n) K)) := by
          rw [← hc, ← ha']
        change (DirectSum.decompose 𝒜 (c * a) m : MvPolynomial (Fin n) K) ∈ P
        rw [hca, Finset.sum_mul, DirectSum.coe_decompose_sum]
        refine P.sum_mem fun k _ ↦ ?_
        rw [Finset.mul_sum, DirectSum.coe_decompose_sum]
        refine P.sum_mem fun l _ ↦ ?_
        by_cases hkl : k + l = m
        · subst hkl
          rw [coe_decompose_of_mem_same'
            (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 c k).property
              (DirectSum.decompose 𝒜 a l).property)]
          exact P.mul_mem_left _ (ha l)
        · rw [coe_decompose_of_mem_ne'
            (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 c k).property
              (DirectSum.decompose 𝒜 a l).property) hkl]
          exact P.zero_mem }
  have hPstar_le : Pstar ≤ P := fun r hr ↦ by
    rw [← DirectSum.sum_decompose_of_support_subset 𝒜 r Finset.Subset.rfl]
    exact P.sum_mem fun m _ ↦ hr m
  have hI_le : I ≤ Pstar := fun r hr m ↦ hP.1.2 ((hI.mem_iff.mp hr) m)
  have hPstar_prime : Pstar.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      exact hP_prime.ne_top (top_unique (htop ▸ hPstar_le))
    · intro a b hab
      by_contra hneither
      push_neg at hneither
      obtain ⟨ha, hb⟩ := hneither
      have hex_a : ∃ m : ℕ, (DirectSum.decompose 𝒜 a m : MvPolynomial (Fin n) K) ∉ P := by
        by_contra hall; push_neg at hall; exact ha hall
      have hex_b : ∃ m : ℕ, (DirectSum.decompose 𝒜 b m : MvPolynomial (Fin n) K) ∉ P := by
        by_contra hall; push_neg at hall; exact hb hall
      let i := Nat.find hex_a
      let j := Nat.find hex_b
      have hi : (DirectSum.decompose 𝒜 a i : MvPolynomial (Fin n) K) ∉ P := Nat.find_spec hex_a
      have hj : (DirectSum.decompose 𝒜 b j : MvPolynomial (Fin n) K) ∉ P := Nat.find_spec hex_b
      have hi_min : ∀ r < i, (DirectSum.decompose 𝒜 a r : MvPolynomial (Fin n) K) ∈ P := fun r hr ↦ by
        have := Nat.find_min hex_a hr; push_neg at this; exact this
      have hj_min : ∀ s < j, (DirectSum.decompose 𝒜 b s : MvPolynomial (Fin n) K) ∈ P := fun s hs ↦ by
        have := Nat.find_min hex_b hs; push_neg at this; exact this
      have hab_ij : (DirectSum.decompose 𝒜 (a * b) (i + j) : MvPolynomial (Fin n) K) ∈ P :=
        hab (i + j)
      let sa := insert i (DirectSum.decompose 𝒜 a).support
      let sb := insert j (DirectSum.decompose 𝒜 b).support
      have ha_sum : a = ∑ r ∈ sa, (DirectSum.decompose 𝒜 a r : MvPolynomial (Fin n) K) :=
        (DirectSum.sum_decompose_of_support_subset 𝒜 a (Finset.subset_insert _ _)).symm
      have hb_sum : b = ∑ s ∈ sb, (DirectSum.decompose 𝒜 b s : MvPolynomial (Fin n) K) :=
        (DirectSum.sum_decompose_of_support_subset 𝒜 b (Finset.subset_insert _ _)).symm
      have hdecomp : (DirectSum.decompose 𝒜 (a * b) (i + j) : MvPolynomial (Fin n) K) =
          (DirectSum.decompose 𝒜 a i : MvPolynomial (Fin n) K) *
            (DirectSum.decompose 𝒜 b j : MvPolynomial (Fin n) K) +
          ∑ r ∈ sa, ∑ s ∈ sb,
            if r = i ∧ s = j then 0
            else (DirectSum.decompose 𝒜
              ((DirectSum.decompose 𝒜 a r : MvPolynomial (Fin n) K) *
                (DirectSum.decompose 𝒜 b s : MvPolynomial (Fin n) K)) (i + j) :
              MvPolynomial (Fin n) K) := by
        conv_lhs => rw [ha_sum, hb_sum, Finset.sum_mul]
        rw [DirectSum.coe_decompose_sum]
        have hsplit : ∀ r ∈ sa,
            (DirectSum.decompose 𝒜
              ((DirectSum.decompose 𝒜 a r : MvPolynomial (Fin n) K) *
                ∑ s ∈ sb, (DirectSum.decompose 𝒜 b s : MvPolynomial (Fin n) K)) (i + j) :
              MvPolynomial (Fin n) K) =
            (if r = i then
              (DirectSum.decompose 𝒜 a i : MvPolynomial (Fin n) K) *
                (DirectSum.decompose 𝒜 b j : MvPolynomial (Fin n) K)
             else 0) +
            ∑ s ∈ sb,
              if r = i ∧ s = j then 0
              else (DirectSum.decompose 𝒜
                ((DirectSum.decompose 𝒜 a r : MvPolynomial (Fin n) K) *
                  (DirectSum.decompose 𝒜 b s : MvPolynomial (Fin n) K)) (i + j) :
                MvPolynomial (Fin n) K) := by
          intro r _
          rw [Finset.mul_sum, DirectSum.coe_decompose_sum]
          by_cases hri : r = i
          · subst hri
            rw [if_pos rfl]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self j _)]
            conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self j _)]
            simp only [eq_self_iff_true, and_self, ↓reduceIte, zero_add]
            congr 1
            · exact coe_decompose_of_mem_same'
                (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 a i).property
                  (DirectSum.decompose 𝒜 b j).property)
            · refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hne : s ≠ j := (Finset.mem_erase.mp hs).1
              simp [hne]
          · simp only [hri, false_and, ↓reduceIte, zero_add]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq' sa i, if_pos (Finset.mem_insert_self i _)]
      have hrest_in_P : ∑ r ∈ sa, ∑ s ∈ sb,
          (if r = i ∧ s = j then (0 : MvPolynomial (Fin n) K)
           else (DirectSum.decompose 𝒜
             ((DirectSum.decompose 𝒜 a r : MvPolynomial (Fin n) K) *
               (DirectSum.decompose 𝒜 b s : MvPolynomial (Fin n) K)) (i + j) :
             MvPolynomial (Fin n) K)) ∈ P := by
        refine P.sum_mem fun r _ ↦ P.sum_mem fun s _ ↦ ?_
        split_ifs with hpair
        · exact P.zero_mem
        · by_cases hsum : r + s = i + j
          · rw [← hsum, coe_decompose_of_mem_same'
              (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 a r).property
                (DirectSum.decompose 𝒜 b s).property)]
            by_cases hri : r < i
            · exact P.mul_mem_right _ (hi_min r hri)
            · have hsj : s < j := by omega
              exact P.mul_mem_left _ (hj_min s hsj)
          · rw [coe_decompose_of_mem_ne'
              (mul_mem_homogeneousSubmodule (DirectSum.decompose 𝒜 a r).property
                (DirectSum.decompose 𝒜 b s).property) hsum]
            exact P.zero_mem
      have hprod_in_P : (DirectSum.decompose 𝒜 a i : MvPolynomial (Fin n) K) *
          (DirectSum.decompose 𝒜 b j : MvPolynomial (Fin n) K) ∈ P := by
        rw [hdecomp] at hab_ij
        have hsub := P.sub_mem hab_ij hrest_in_P
        simpa using hsub
      rcases hP_prime.mem_or_mem hprod_in_P with hai | hbj
      · exact hi hai
      · exact hj hbj
  have hP_eq : P = Pstar := le_antisymm (hP.2 ⟨hPstar_prime, hI_le⟩ hPstar_le) hPstar_le
  rw [hP_eq]
  intro i r hr m
  by_cases hmi : i = m
  · subst hmi
    rw [coe_decompose_of_mem_same' (DirectSum.decompose 𝒜 r i).property]
    exact hr i
  · rw [coe_decompose_of_mem_ne' (DirectSum.decompose 𝒜 r i).property hmi]
    exact P.zero_mem

private lemma finrank_quotientPiece_pointHomogPrime {K : Type*} [Field K] {a : ℕ}
    (p : Fin a → K) (m : ℕ) :
    Module.finrank K
      (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K)
        (pointHomogPrime p) m) = 1 := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K
  let Q := pointHomogPrime p
  let v₀ : TauCeti.GradedAlgebra.quotientPiece 𝒜 Q m :=
    ⟨Ideal.Quotient.mk Q (MvPolynomial.X 0 ^ m),
      TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Q
        (pow_mem_homogeneousSubmodule (X_mem_homogeneousSubmodule 0) m)⟩
  let φ : K →ₗ[K] TauCeti.GradedAlgebra.quotientPiece 𝒜 Q m :=
    { toFun := fun c ↦ c • v₀
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ v₀
      map_smul' := fun r c ↦ by simp [mul_smul] }
  have hsmul_mk : ∀ (c : K) (x : MvPolynomial (Fin (a + 1)) K),
      c • Ideal.Quotient.mk Q x = Ideal.Quotient.mk Q (MvPolynomial.C c * x) := fun c x ↦ by
    change (Ideal.Quotient.mkₐ K Q) (c • x) = _
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rfl
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hval : c • Ideal.Quotient.mk Q (MvPolynomial.X 0 ^ m) = 0 := congrArg Subtype.val hc
    have hmem : MvPolynomial.C c * MvPolynomial.X 0 ^ m ∈ Q := by
      rw [hsmul_mk] at hval
      exact Ideal.Quotient.eq_zero_iff_mem.mp hval
    change evalLine p (MvPolynomial.C c * MvPolynomial.X 0 ^ m) = 0 at hmem
    simp only [evalLine, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Fin.cases_zero] at hmem
    have hcoeff := congrArg (fun g : Polynomial K ↦ g.coeff m) hmem
    simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨h, hh, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Q).mp hy
    let c : K := MvPolynomial.eval p (dehomog h)
    refine ⟨c, Subtype.ext ?_⟩
    change c • Ideal.Quotient.mk Q (MvPolynomial.X 0 ^ m) = Ideal.Quotient.mk Q h
    have heval_h : evalLine p h = Polynomial.C c * Polynomial.X ^ m := by
      rw [← map_eval_comp_alphaMap, RingHom.comp_apply, alphaMap_of_mem_homogeneousSubmodule hh,
        Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
    have heq_line : evalLine p (MvPolynomial.C c * MvPolynomial.X 0 ^ m - h) = 0 := by
      rw [map_sub, heval_h]
      simp [evalLine]
    have hdiff : Ideal.Quotient.mk Q (MvPolynomial.C c * MvPolynomial.X 0 ^ m) =
        Ideal.Quotient.mk Q h := by
      rw [Ideal.Quotient.eq]
      exact heq_line
    rw [hsmul_mk]
    exact hdiff
  rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]

private lemma finrank_quotientPiece_add_span_singleton_deg {K : Type*} [Field K] {n d : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) K))
    {F : MvPolynomial (Fin n) K}
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin n) K d)
    (hreg : ∀ x : MvPolynomial (Fin n) K, F * x ∈ I → x ∈ I) (m : ℕ) :
    Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) K)
          (I ⊔ Ideal.span {F}) (m + d)) +
      Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) K) I m) =
      Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) K) I (m + d)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin n) K
  haveI : ∀ k, Module.Finite K (𝒜 k) := fun k ↦ finite_homogeneousSubmodule n k
  let projRing : MvPolynomial (Fin n) K ⧸ I →ₐ[K]
      MvPolynomial (Fin n) K ⧸ (I ⊔ Ideal.span {F}) :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ K (I ⊔ Ideal.span {F})) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left ha)
  let proj : TauCeti.GradedAlgebra.quotientPiece 𝒜 I (m + d) →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {F}) (m + d) :=
    { toFun := fun x ↦ ⟨projRing x.1, by
        obtain ⟨a, ha, hqa⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.2
        refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 _).mpr ⟨a, ha, ?_⟩
        rw [← hqa]; rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add projRing x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul projRing c x.1) }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨y, hy⟩
    obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 _).mp hy
    exact ⟨⟨Ideal.Quotient.mk I a, TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I ha⟩,
      Subtype.ext rfl⟩
  let mulF : TauCeti.GradedAlgebra.quotientPiece 𝒜 I m →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 I (m + d) :=
    { toFun := fun x ↦ ⟨Ideal.Quotient.mk I F * x.1, by
        obtain ⟨a, ha, hqa⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.2
        refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mpr ⟨F * a, ?_, ?_⟩
        · have := mul_mem_homogeneousSubmodule hF ha
          rwa [add_comm] at this
        · rw [← hqa, map_mul]⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (by
        change Ideal.Quotient.mk I F * (c • x.1) = c • (Ideal.Quotient.mk I F * x.1)
        exact mul_smul_comm c (Ideal.Quotient.mk I F) x.1) }
  have hmulF_inj : Function.Injective mulF := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, hy⟩ hzero
    obtain ⟨a, _, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hy
    have h1 : Ideal.Quotient.mk I (F * a) = 0 := by
      have := congrArg Subtype.val hzero
      simpa [mulF, map_mul] using this
    have haI : a ∈ I := hreg a (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr haI)
  have hker_eq : LinearMap.ker proj = LinearMap.range mulF := by
    ext ⟨y, hy⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hy
    constructor
    · intro hker
      have hx_mem : x ∈ I ⊔ Ideal.span {F} := by
        have h1 : Ideal.Quotient.mk (I ⊔ Ideal.span {F}) x = 0 := congrArg Subtype.val hker
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1
      obtain ⟨u, hu, v, hv, hsum⟩ := Submodule.mem_sup.mp hx_mem
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hv
      have hdecomp := congrArg (fun g : MvPolynomial (Fin n) K ↦
        (DirectSum.decompose 𝒜 g (m + d) : MvPolynomial (Fin n) K)) hsum
      rw [coe_decompose_add', coe_decompose_of_mem_same' hx, mul_comm F r,
        coe_decompose_mul_right_mem' hF r m] at hdecomp
      let rm := (DirectSum.decompose 𝒜 r m : MvPolynomial (Fin n) K)
      have hrm_mem : rm ∈ 𝒜 m := (DirectSum.decompose 𝒜 r m).property
      refine ⟨⟨Ideal.Quotient.mk I rm, TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hrm_mem⟩,
        Subtype.ext ?_⟩
      change Ideal.Quotient.mk I F * Ideal.Quotient.mk I rm = Ideal.Quotient.mk I x
      rw [← map_mul, Ideal.Quotient.eq]
      have hdiff : F * rm - x = -(DirectSum.decompose 𝒜 u (m + d) : MvPolynomial (Fin n) K) := by
        rw [← hdecomp, mul_comm F rm]
        abel
      rw [hdiff]
      exact I.neg_mem ((hI.mem_iff.mp hu) (m + d))
    · rintro ⟨⟨z, hz⟩, hzeq⟩
      obtain ⟨a, _, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hz
      have h1 : Ideal.Quotient.mk I (F * a) = Ideal.Quotient.mk I x := by
        have := congrArg Subtype.val hzeq
        simpa [mulF, map_mul] using this
      apply Subtype.ext
      change Ideal.Quotient.mk (I ⊔ Ideal.span {F}) x = 0
      have hdiff : F * a - x ∈ I := Ideal.Quotient.eq.mp h1
      have hx_in : x ∈ I ⊔ Ideal.span {F} := by
        have hrew : x = -(F * a - x) + F * a := by abel
        rw [hrew]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (I.neg_mem hdiff))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx_in
  have hrn := LinearMap.finrank_range_add_finrank_ker proj
  have hran : Module.finrank K (LinearMap.range proj) =
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {F}) (m + d)) := by
    rw [(LinearEquiv.ofTop (LinearMap.range proj) (LinearMap.range_eq_top.mpr hproj_surj)).finrank_eq]
  have hker_dim : Module.finrank K (LinearMap.ker proj) =
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m) := by
    rw [((LinearEquiv.ofInjective mulF hmulF_inj).trans
      (LinearEquiv.ofEq _ _ hker_eq.symm)).finrank_eq]
  rw [hran, hker_dim] at hrn
  exact hrn

private lemma sum_le_mul_of_deg_step {d : ℕ} (hd : 1 ≤ d) {h h' : ℕ → ℕ}
    (hmono : Monotone h) (hle : ∀ m, h' m ≤ h m)
    (hrec : ∀ m, h' (m + d) + h m = h (m + d)) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), h' m ≤ d * h M := by
  have htel : ∀ N : ℕ,
      ∑ m ∈ Finset.range (N + 1), h' m + ∑ m ∈ Finset.range (N + 1 - d), h m ≤
        ∑ m ∈ Finset.range (N + 1), h m := by
    intro N
    induction N with
    | zero =>
      have h0 : 0 + 1 - d = 0 := by omega
      rw [h0]
      simpa using hle 0
    | succ N ih =>
      by_cases hNd : N + 1 < d
      · have h1 : N + 1 - d = 0 := by omega
        have h2 : N + 1 + 1 - d = 0 := by omega
        rw [h1] at ih
        rw [h2, Finset.sum_range_succ (f := h'), Finset.sum_range_succ (f := h)]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero] at ih ⊢
        exact Nat.add_le_add ih (hle (N + 1))
      · push_neg at hNd
        set k := N + 1 - d
        have hk_eq : k + d = N + 1 := Nat.sub_add_cancel hNd
        have hk_succ : N + 1 + 1 - d = k + 1 := by omega
        rw [hk_succ, Finset.sum_range_succ (f := h'), Finset.sum_range_succ (f := h),
          Finset.sum_range_succ (f := h)]
        have hstep := hrec k
        rw [hk_eq] at hstep
        omega
  have hM := htel M
  set k := M + 1 - d
  have hk_le : k ≤ M + 1 := Nat.sub_le _ _
  have hsplit : ∑ m ∈ Finset.range (M + 1), h m =
      ∑ m ∈ Finset.range k, h m + ∑ m ∈ Finset.Ico k (M + 1), h m := by
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k (M + 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have := Finset.mem_range.mp hm1
      have := (Finset.mem_Ico.mp hm2).1
      omega
    have hunion : Finset.range k ∪ Finset.Ico k (M + 1) = Finset.range (M + 1) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  rw [hsplit] at hM
  have hico : ∑ m ∈ Finset.range (M + 1), h' m ≤ ∑ m ∈ Finset.Ico k (M + 1), h m := by omega
  have hbound : ∑ m ∈ Finset.Ico k (M + 1), h m ≤ (Finset.Ico k (M + 1)).card * h M := by
    calc ∑ m ∈ Finset.Ico k (M + 1), h m
        ≤ ∑ _m ∈ Finset.Ico k (M + 1), h M :=
          Finset.sum_le_sum fun m hm ↦ hmono (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2)
      _ = (Finset.Ico k (M + 1)).card * h M := by simp
  have hcard : (Finset.Ico k (M + 1)).card ≤ d := by
    rw [Nat.card_Ico]
    omega
  exact hico.trans (hbound.trans (Nat.mul_le_mul_right _ hcard))

private lemma finrank_mvPolynomial_homogeneousSubmodule {K : Type*} [Field K] :
    ∀ (n m : ℕ),
      Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K m) = (m + n).choose n := by
  intro n
  induction n with
  | zero =>
    intro m
    have hbot : pointHomogPrime (K := K) (Fin.elim0 : Fin 0 → K) = ⊥ := by
      rw [pointHomogPrime_eq_span]
      simp [Set.range_eq_empty]
    have h1 := finrank_quotientPiece_pointHomogPrime (K := K) (Fin.elim0 : Fin 0 → K) m
    rw [hbot, TauCeti.GradedAlgebra.finrank_quotientPiece_bot] at h1
    simpa using h1
  | succ n ih =>
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 2)) K
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
    haveI : ∀ k, Module.Finite K (𝒜 k) := fun k ↦ finite_homogeneousSubmodule (n + 2) k
    let xLast : MvPolynomial (Fin (n + 2)) K := MvPolynomial.X (Fin.last (n + 1))
    have hcut_dim : ∀ m : ℕ,
        Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {xLast}) m) =
          (m + n).choose n := by
      intro m
      let dropLast : MvPolynomial (Fin (n + 2)) K →+* MvPolynomial (Fin (n + 1)) K :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (n + 1)) K) MvPolynomial.X 0)
      let incl : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin (n + 2)) K :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin (n + 1) ↦ MvPolynomial.X i.castSucc)
      have hdrop_incl : ∀ u : MvPolynomial (Fin (n + 1)) K, dropLast (incl u) = u := by
        intro u
        have hcomp : dropLast.comp incl = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [dropLast, incl]
          · intro i; simp [dropLast, incl, Fin.snoc_castSucc]
        exact congrArg (fun f ↦ f u) hcomp
      have hincl_mem : ∀ {u : MvPolynomial (Fin (n + 1)) K}, u ∈ ℬ m → incl u ∈ 𝒜 m := by
        intro u hu
        rw [mvPolynomial_eq_sum_prod u, map_sum]
        refine Submodule.sum_mem _ fun e he ↦ ?_
        have hdeg := sum_eq_of_mem_support_of_mem_homogeneousSubmodule hu he
        simp only [incl, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X']
        have h1 := mul_mem_homogeneousSubmodule (C_mem_homogeneousSubmodule (u.coeff e))
          (prod_mem_homogeneousSubmodule Finset.univ _ (fun i ↦ e i) fun i _ ↦
            pow_mem_homogeneousSubmodule (X_mem_homogeneousSubmodule i.castSucc) (e i))
        rwa [zero_add, hdeg] at h1
      have hdrop_mem : ∀ {v : MvPolynomial (Fin (n + 2)) K}, v ∈ 𝒜 m → dropLast v ∈ ℬ m := by
        intro v hv
        rw [mvPolynomial_eq_sum_prod v, map_sum]
        refine Submodule.sum_mem _ fun e he ↦ ?_
        have hdeg := sum_eq_of_mem_support_of_mem_homogeneousSubmodule hv he
        rw [Fin.sum_univ_castSucc] at hdeg
        rw [Fin.prod_univ_castSucc]
        simp only [dropLast, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', Fin.snoc_castSucc, Fin.snoc_last]
        by_cases hlast : e (Fin.last (n + 1)) = 0
        · rw [hlast, pow_zero, mul_one]
          rw [hlast, add_zero] at hdeg
          have h1 := mul_mem_homogeneousSubmodule (C_mem_homogeneousSubmodule (v.coeff e))
            (prod_mem_homogeneousSubmodule Finset.univ _ (fun i ↦ e i.castSucc) fun i _ ↦
              pow_mem_homogeneousSubmodule (X_mem_homogeneousSubmodule i) (e i.castSucc))
          rwa [zero_add, hdeg] at h1
        · rw [zero_pow hlast, mul_zero, mul_zero]
          exact Submodule.zero_mem _
      have hker_drop : RingHom.ker dropLast = Ideal.span {xLast} := by
        apply le_antisymm
        · intro u hu
          have hcomp : ((Ideal.Quotient.mk (Ideal.span {xLast})).comp incl).comp
              dropLast = Ideal.Quotient.mk (Ideal.span {xLast}) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [dropLast, incl]
            · intro j
              rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
              · simp [dropLast, incl, Fin.snoc_castSucc]
              · simp only [RingHom.comp_apply, dropLast, MvPolynomial.eval₂Hom_X', Fin.snoc_last,
                  map_zero]
                exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
          have hmk : Ideal.Quotient.mk (Ideal.span {xLast}) u = 0 := by
            rw [← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hu, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          change dropLast xLast = 0
          simp [dropLast, xLast, Fin.snoc_last]
      let eQuot : ℬ m →ₗ[K] TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {xLast}) m :=
        { toFun := fun u ↦ ⟨Ideal.Quotient.mk (Ideal.span {xLast}) (incl u.1),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 _ (hincl_mem u.2)⟩
          map_add' := fun u v ↦ Subtype.ext (by simp [map_add])
          map_smul' := fun c u ↦ Subtype.ext (by
            change Ideal.Quotient.mk _ (incl (c • u.1)) = c • Ideal.Quotient.mk _ (incl u.1)
            have hsmul : incl (c • u.1) = c • incl u.1 := by
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
              simp [incl, Algebra.smul_def, MvPolynomial.algebraMap_eq]
            rw [hsmul]
            exact map_smul (Ideal.Quotient.mkₐ K _) c (incl u.1)) }
      have he_inj : Function.Injective eQuot := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨u, hu⟩ hzero
        have hmem : incl u ∈ Ideal.span {xLast} :=
          Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hzero)
        rw [← hker_drop] at hmem
        have : dropLast (incl u) = 0 := hmem
        rw [hdrop_incl] at this
        exact Subtype.ext this
      have he_surj : Function.Surjective eQuot := by
        rintro ⟨y, hy⟩
        obtain ⟨v, hv, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 _).mp hy
        refine ⟨⟨dropLast v, hdrop_mem hv⟩, Subtype.ext ?_⟩
        change Ideal.Quotient.mk (Ideal.span {xLast}) (incl (dropLast v)) =
          Ideal.Quotient.mk (Ideal.span {xLast}) v
        rw [Ideal.Quotient.eq, ← hker_drop]
        change dropLast (incl (dropLast v) - v) = 0
        rw [map_sub, hdrop_incl, sub_self]
      rw [← (LinearEquiv.ofBijective eQuot ⟨he_inj, he_surj⟩).finrank_eq, ih m]
    have hxLast_reg : ∀ x : MvPolynomial (Fin (n + 2)) K, xLast * x ∈ (⊥ : Ideal _) → x ∈ (⊥ : Ideal _) := by
      intro x hx
      rw [Ideal.mem_bot] at hx ⊢
      have hne : xLast ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval (fun _ : Fin (n + 2) ↦ (1 : K))) h0
        simp [xLast] at this
      exact (mul_eq_zero.mp hx).resolve_left hne
    intro m
    induction m with
    | zero =>
      let φ : K →ₗ[K] 𝒜 0 :=
        { toFun := fun c ↦ ⟨MvPolynomial.C c, C_mem_homogeneousSubmodule c⟩
          map_add' := fun c₁ c₂ ↦ Subtype.ext (map_add _ c₁ c₂)
          map_smul' := fun r c ↦ Subtype.ext (by
            simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]) }
      have hinj : Function.Injective φ := fun c₁ c₂ h ↦ by
        have := congrArg (fun x : 𝒜 0 ↦ MvPolynomial.eval (fun _ ↦ (0 : K)) x.1) h
        simpa [φ] using this
      have hsurj : Function.Surjective φ := by
        rintro ⟨v, hv⟩
        refine ⟨v.coeff 0, Subtype.ext ?_⟩
        change MvPolynomial.C (v.coeff 0) = v
        ext e
        by_cases he : e = 0
        · subst he; simp [MvPolynomial.coeff_C]
        · have he_not : e ∉ v.support := fun hmem ↦ by
            have hsum := sum_eq_of_mem_support_of_mem_homogeneousSubmodule hv hmem
            apply he
            ext i
            have hle : e i ≤ ∑ j : Fin (n + 2), e j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            have hei : e i = 0 := Nat.le_zero.mp (hle.trans_eq hsum)
            simp [hei]
          have hcv : v.coeff e = 0 := by
            simpa [MvPolynomial.mem_support_iff] using he_not
          rw [MvPolynomial.coeff_C, if_neg he, hcv]
      rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_self]
      simp
    | succ m ihm =>
      have hstep := NumberField.YuPadic.finrank_quotientPiece_add_span_singleton 𝒜
        isHomogeneous_bot' (X_mem_homogeneousSubmodule (Fin.last (n + 1))) hxLast_reg m
      rw [bot_sup_eq, TauCeti.GradedAlgebra.finrank_quotientPiece_bot,
        TauCeti.GradedAlgebra.finrank_quotientPiece_bot, hcut_dim (m + 1), ihm] at hstep
      rw [← hstep]
      have hch := Nat.choose_succ_succ (m + n + 1) n
      have heq1 : m + (n + 1) = m + n + 1 := by omega
      have heq2 : m + 1 + n = m + n + 1 := by omega
      have heq3 : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      rw [heq1, heq2, heq3, hch]

private lemma sum_filter_map_le {α : Type*} [DecidableEq α] (L : List (α × ℕ)) (s : Finset α)
    (g : α × ℕ → ℕ) :
    ∑ a ∈ s, ((L.filter (fun q ↦ decide (q.1 = a))).map g).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hsplit : ∑ a ∈ s, (((q :: L).filter (fun x ↦ decide (x.1 = a))).map g).sum =
        (∑ a ∈ s, if q.1 = a then g q else 0) +
          ∑ a ∈ s, ((L.filter (fun x ↦ decide (x.1 = a))).map g).sum := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hqa : q.1 = a
      · simp [List.filter_cons, hqa]
      · simp [List.filter_cons, hqa]
    rw [hsplit, List.map_cons, List.sum_cons]
    have hfirst : (∑ a ∈ s, if q.1 = a then g q else 0) ≤ g q := by
      rw [Finset.sum_ite_eq s q.1]
      split_ifs <;> omega
    exact Nat.add_le_add hfirst ih

/-- Homogeneous system of parameters in `S = K[Z_0, X_1, ..., X_a]` of degree `d` avoiding
minimal primes at each prefix step (both in `S` and in each `S_{Q_p}`). -/
private lemma exists_homog_system_of_parameters {K : Type*} [Field K] [CharZero K]
    {a m d : ℕ}
    (g : Fin m → MvPolynomial (Fin a) K)
    (hdeg : ∀ j : Fin m, (g j).totalDegree ≤ d)
    (pts : Finset (Fin a → K))
    (hmin : ∀ p ∈ pts, pointMaxIdeal p ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    ∃ F : Fin a → MvPolynomial (Fin (a + 1)) K,
      (∀ i : Fin a, F i ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K d) ∧
      (∀ i : Fin a, dehomog (F i) ∈ Ideal.span (Set.range g)) ∧
      Ideal.span (Set.range F) ≤ Ideal.span (Set.range fun j ↦ homog d (g j)) ∧
      (∀ k : ℕ, k ≤ a →
        ∀ P : Ideal (MvPolynomial (Fin (a + 1)) K), P.IsPrime →
          idealOfList (prefixList (extendFin F) k) ≤ P →
          (∃ p ∈ pts, P ≤ pointHomogPrime p) →
          (k : ℕ∞) ≤ P.height) ∧
      (∀ k : ℕ, k < a →
        ∀ P ∈ (idealOfList (prefixList (extendFin F) k)).minimalPrimes,
          (∃ p ∈ pts, P ≤ pointHomogPrime p) →
          extendFin F k ∉ P) ∧
      (∀ p ∈ pts, ∀ k : ℕ, k ≤ a →
        ∀ P' : Ideal (Localization.AtPrime (pointHomogPrime p)), P'.IsPrime →
          idealOfList (prefixList (algebraMap _ (Localization.AtPrime (pointHomogPrime p)) ∘
            extendFin F) k) ≤ P' →
          (k : ℕ∞) ≤ P'.height) := by
  classical
  let S := MvPolynomial (Fin (a + 1)) K
  let G : Fin m → S := fun j ↦ homog d (g j)
  have hG_hom : ∀ j : Fin m, G j ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K d :=
    fun j ↦ homog_mem_homogeneousSubmodule (hdeg j)
  have hQ_min : ∀ p ∈ pts, pointHomogPrime p ∈ (Ideal.span (Set.range G)).minimalPrimes :=
    fun p hp ↦ pointHomogPrime_mem_minimalPrimes_homog g hdeg p (hmin p hp)
  let linMap : (Fin m → K) →ₗ[K] S :=
    { toFun := linComb G
      map_add' := fun c₁ c₂ ↦ by
        simp only [linComb, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [linComb, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  have hstep : ∀ k : ℕ, k ≤ a →
      ∃ F : Fin k → S,
        (∀ i : Fin k, F i ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K d) ∧
        (∀ i : Fin k, dehomog (F i) ∈ Ideal.span (Set.range g)) ∧
        Ideal.span (Set.range F) ≤ Ideal.span (Set.range G) ∧
        (∀ l : ℕ, l ≤ k →
          ∀ P : Ideal S, P.IsPrime →
            idealOfList (prefixList (extendFin F) l) ≤ P →
            (∃ p ∈ pts, P ≤ pointHomogPrime p) →
            (l : ℕ∞) ≤ P.height) ∧
        (∀ l : ℕ, l < k →
          ∀ P ∈ (idealOfList (prefixList (extendFin F) l)).minimalPrimes,
            (∃ p ∈ pts, P ≤ pointHomogPrime p) →
            extendFin F l ∉ P) ∧
        (∀ p ∈ pts, ∀ l : ℕ, l ≤ k →
          ∀ P' : Ideal (Localization.AtPrime (pointHomogPrime p)), P'.IsPrime →
            idealOfList (prefixList (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘
              extendFin F) l) ≤ P' →
            (l : ℕ∞) ≤ P'.height) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_, ?_, fun _ hl ↦ (Nat.not_lt_zero _ hl).elim, ?_⟩
      · simp [Set.range_eq_empty]
      · intro l hl _ _ _ _
        have : l = 0 := Nat.le_zero.mp hl
        subst this; exact bot_le
      · intro _ _ l hl _ _ _
        have : l = 0 := Nat.le_zero.mp hl
        subst this; exact bot_le
    | succ k ih =>
      intro hka
      have hk_lt : k < a := Nat.lt_of_succ_le hka
      obtain ⟨F₀, hF₀_hom, hF₀_deh, hF₀_le, hF₀_ht, hF₀_av, hF₀_loc⟩ := ih (Nat.le_of_lt hk_lt)
      let J₀ : Ideal S := Ideal.span (Set.range F₀)
      have hfin_min : J₀.minimalPrimes.Finite := J₀.finite_minimalPrimes_of_isNoetherianRing
      let badPrimes : Finset (Ideal S) :=
        hfin_min.toFinset.filter (fun P ↦ ∃ p ∈ pts, P ≤ pointHomogPrime p)
      let pullSub : Ideal S → Submodule K (Fin m → K) :=
        fun P ↦ (P.restrictScalars K).comap linMap
      have hproper : ∀ W ∈ badPrimes.image pullSub, ∃ c : Fin m → K, c ∉ W := by
        intro W hW
        obtain ⟨P, hP_bad, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨hP_min_fin, p, hp_pts, hP_le_Q⟩ := Finset.mem_filter.mp hP_bad
        have hP_min : P ∈ J₀.minimalPrimes := hfin_min.mem_toFinset.mp hP_min_fin
        have hP_prime : P.IsPrime := hP_min.1.1
        have hP_ht_le : P.height ≤ (k : ℕ∞) :=
          (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes J₀ P hP_min).trans
            (spanRank_toENat_span_range_le F₀)
        have hQ_ht : (a : ℕ∞) ≤ (pointHomogPrime p).height := le_height_pointHomogPrime p
        have hnot_G_le_P : ¬ (Ideal.span (Set.range G) ≤ P) := by
          intro hGP
          have hQ_eq_P : pointHomogPrime p = P :=
            le_antisymm ((hQ_min p hp_pts).2 ⟨hP_prime, hGP⟩ hP_le_Q) hP_le_Q
          rw [← hQ_eq_P] at hP_ht_le
          have hlt : (k : ℕ∞) < (a : ℕ∞) := Nat.cast_lt.mpr hk_lt
          exact not_lt_of_ge (hQ_ht.trans hP_ht_le) hlt
        have hex_j : ∃ j : Fin m, G j ∉ P := by
          by_contra hall
          push_neg at hall
          apply hnot_G_le_P
          rw [Ideal.span_le]
          rintro _ ⟨j, rfl⟩
          exact hall j
        obtain ⟨j₀, hj₀⟩ := hex_j
        refine ⟨Pi.single j₀ 1, ?_⟩
        intro hmem
        change linComb G (Pi.single j₀ 1) ∈ P at hmem
        have hlc : linComb G (Pi.single j₀ 1) = G j₀ := by simp [linComb, Pi.single_apply]
        rw [hlc] at hmem
        exact hj₀ hmem
      obtain ⟨c, hc⟩ := exists_notMem_of_finset_submodules (badPrimes.image pullSub) hproper
      let F : Fin (k + 1) → S := Fin.snoc F₀ (linComb G c)
      have hpref_eq : ∀ l ≤ k, prefixList (extendFin F) l = prefixList (extendFin F₀) l := by
        intro l hl
        induction l with
        | zero => rfl
        | succ l ihl =>
          simp only [prefixList, ihl (Nat.le_of_lt hl)]
          congr 2
          have hl_k : l < k := hl
          have hl_k1 : l < k + 1 := Nat.lt_succ_of_lt hl_k
          simp only [extendFin, dif_pos hl_k, dif_pos hl_k1, F]
          have : (⟨l, hl_k1⟩ : Fin (k + 1)) = (⟨l, hl_k⟩ : Fin k).castSucc := rfl
          rw [this, Fin.snoc_castSucc]
      have hFk : extendFin F k = linComb G c := by
        simp only [extendFin, dif_pos (Nat.lt_succ_self k), F]
        have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [this, Fin.snoc_last]
      have hrange_eq : Set.range F = insert (linComb G c) (Set.range F₀) := by
        ext x
        simp only [F, Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · right; exact ⟨j, by simp [Fin.snoc_castSucc]⟩
          · left; simp [Fin.snoc_last]
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last k, by simp [Fin.snoc_last]⟩
          · exact ⟨j.castSucc, by simp [Fin.snoc_castSucc]⟩
      refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa [F, Fin.snoc_castSucc] using hF₀_hom j
        · simp only [F, Fin.snoc_last, linComb]
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          have := mul_mem_homogeneousSubmodule (C_mem_homogeneousSubmodule (c j)) (hG_hom j)
          rwa [zero_add] at this
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · simpa [F, Fin.snoc_castSucc] using hF₀_deh j
        · simp only [F, Fin.snoc_last, linComb, map_sum, map_mul]
          refine Ideal.sum_mem _ fun j _ ↦ ?_
          have hC : dehomog (MvPolynomial.C (c j) : S) = MvPolynomial.C (c j) := by
            simp [dehomog]
          rw [hC, show G j = homog d (g j) from rfl, dehomog_homog]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
      · rw [Ideal.span_le, hrange_eq, Set.insert_subset_iff]
        exact ⟨linComb_mem_span G c, Ideal.span_le.mp hF₀_le⟩
      · intro l hl P hP_prime hle ⟨p, hp_pts, hPQ⟩
        rcases Nat.lt_or_eq_of_le hl with hlt | rfl
        · have hl' : l ≤ k := Nat.lt_succ_iff.mp hlt
          rw [hpref_eq l hl'] at hle
          exact hF₀_ht l hl' P hP_prime hle ⟨p, hp_pts, hPQ⟩
        · have hJ₀_le_P : J₀ ≤ P := by
            dsimp only [J₀]
            rw [← idealOfList_prefixList_extendFin F₀, ← hpref_eq k le_rfl]
            exact (by rw [prefixList, idealOfList_append] at hle; exact le_sup_left.trans hle)
          obtain ⟨P₀, hP₀_min, hP₀_le_P⟩ := Ideal.exists_minimalPrimes_le hJ₀_le_P
          have hP₀_prime : P₀.IsPrime := hP₀_min.1.1
          have hP₀_bad : P₀ ∈ badPrimes :=
            Finset.mem_filter.mpr ⟨hfin_min.mem_toFinset.mpr hP₀_min, p, hp_pts, hP₀_le_P.trans hPQ⟩
          have hc_not_P₀ : linComb G c ∉ P₀ :=
            hc (pullSub P₀) (Finset.mem_image_of_mem pullSub hP₀_bad)
          have hc_mem_P : linComb G c ∈ P := by
            rw [← hFk]
            exact hle (mem_idealOfList_of_mem (mem_prefixList.mpr ⟨k, Nat.lt_succ_self k, rfl⟩))
          have hP₀_lt_P : P₀ < P := lt_of_le_of_ne hP₀_le_P fun heq ↦ hc_not_P₀ (heq ▸ hc_mem_P)
          have hht₀ : (k : ℕ∞) ≤ P₀.height :=
            hF₀_ht k le_rfl P₀ hP₀_prime (by rw [idealOfList_prefixList_extendFin]; exact hP₀_min.1.2)
              ⟨p, hp_pts, hP₀_le_P.trans hPQ⟩
          haveI : P₀.IsPrime := hP₀_prime
          haveI : P.IsPrime := hP_prime
          calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
            _ ≤ P₀.height + 1 := add_le_add_left hht₀ 1
            _ ≤ P.height := prime_height_add_one_le hP₀_lt_P
      · intro l hl P hP_min hPQ
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | hlk
        · rw [hpref_eq l (Nat.le_of_lt hlt)] at hP_min
          have hFl : extendFin F l = extendFin F₀ l := by
            simp only [extendFin, dif_pos hlt, dif_pos hl, F]
            have : (⟨l, hl⟩ : Fin (k + 1)) = (⟨l, hlt⟩ : Fin k).castSucc := rfl
            rw [this, Fin.snoc_castSucc]
          rw [hFl]
          exact hF₀_av l hlt P hP_min hPQ
        · subst l
          rw [hpref_eq k le_rfl, idealOfList_prefixList_extendFin] at hP_min
          rw [hFk]
          obtain ⟨p, hp_pts, hleQ⟩ := hPQ
          have hP_bad : P ∈ badPrimes :=
            Finset.mem_filter.mpr ⟨hfin_min.mem_toFinset.mpr hP_min, p, hp_pts, hleQ⟩
          exact hc (pullSub P) (Finset.mem_image_of_mem pullSub hP_bad)
      · intro p hp_pts l hl P' hP'_prime hle
        let ι := algebraMap S (Localization.AtPrime (pointHomogPrime p))
        rcases Nat.lt_or_eq_of_le hl with hlt | rfl
        · have hl' : l ≤ k := Nat.lt_succ_iff.mp hlt
          rw [← prefixList_map, hpref_eq l hl', prefixList_map] at hle
          exact hF₀_loc p hp_pts l hl' P' hP'_prime hle
        · haveI : P'.IsPrime := hP'_prime
          let P : Ideal S := Ideal.comap ι P'
          haveI : P.IsPrime := Ideal.comap_isPrime P' ι
          have hPQ : P ≤ pointHomogPrime p := by
            have h1 := prime_le_maximal_localization (pointHomogPrime p) P'
            have h2 : Ideal.comap ι P' ≤ Ideal.comap ι ((pointHomogPrime p).map ι) :=
              Ideal.comap_mono h1
            rwa [comap_map_localization le_rfl] at h2
          have hle_P : idealOfList (prefixList (extendFin F) (k + 1)) ≤ P := by
            rw [← prefixList_map, idealOfList_map] at hle
            exact Ideal.map_le_iff_le_comap.mp hle
          have hJ₀_le_P : J₀ ≤ P := by
            dsimp only [J₀]
            rw [← idealOfList_prefixList_extendFin F₀, ← hpref_eq k le_rfl]
            rw [prefixList, idealOfList_append] at hle_P
            exact le_sup_left.trans hle_P
          obtain ⟨P₀, hP₀_min, hP₀_le_P⟩ := Ideal.exists_minimalPrimes_le hJ₀_le_P
          haveI : P₀.IsPrime := hP₀_min.1.1
          have hP₀_bad : P₀ ∈ badPrimes :=
            Finset.mem_filter.mpr ⟨hfin_min.mem_toFinset.mpr hP₀_min, p, hp_pts, hP₀_le_P.trans hPQ⟩
          have hc_not_P₀ : linComb G c ∉ P₀ :=
            hc (pullSub P₀) (Finset.mem_image_of_mem pullSub hP₀_bad)
          have hc_mem_P : linComb G c ∈ P := by
            rw [← hFk]
            exact hle_P (mem_idealOfList_of_mem (mem_prefixList.mpr ⟨k, Nat.lt_succ_self k, rfl⟩))
          let P₀' : Ideal (Localization.AtPrime (pointHomogPrime p)) := P₀.map ι
          haveI : P₀'.IsPrime := isPrime_map_localization (hP₀_le_P.trans hPQ)
          have hP₀'_le : P₀' ≤ P' := Ideal.map_le_iff_le_comap.mpr hP₀_le_P
          have hP₀'_lt : P₀' < P' := by
            refine lt_of_le_of_ne hP₀'_le fun heq ↦ ?_
            have hcomap : P₀ = P := by
              dsimp only [P₀', ι] at heq
              rw [← comap_map_localization (hP₀_le_P.trans hPQ), heq]
            exact hc_not_P₀ (hcomap ▸ hc_mem_P)
          have hJ₀_map_le : idealOfList (prefixList (ι ∘ extendFin F₀) k) ≤ P₀' := by
            rw [← prefixList_map, idealOfList_map, idealOfList_prefixList_extendFin]
            exact Ideal.map_mono hP₀_min.1.2
          have hht₀' : (k : ℕ∞) ≤ P₀'.height :=
            hF₀_loc p hp_pts k le_rfl P₀' inferInstance hJ₀_map_le
          calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
            _ ≤ P₀'.height + 1 := add_le_add_left hht₀' 1
            _ ≤ P'.height := prime_height_add_one_le hP₀'_lt
  exact hstep a le_rfl

end RouteC

private lemma map_prime_isMaximal_localization {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    (P.map (algebraMap R (Localization.AtPrime P))).IsMaximal := by
  have hmax_eq : P.map (algebraMap R (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    ext z
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ P r s, mem_map_localization_iff]
    constructor
    · rintro ⟨b, hb, t, heq⟩
      have hmul := mk'_eq_mk'_iff_algebraMap_mul P heq
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hmul
      have hmem : ((c : R) * (t : R)) * r ∈ P := by
        rw [mul_assoc, hc]
        exact P.mul_mem_left _ (P.mul_mem_left _ hb)
      exact (‹P.IsPrime›.mem_or_mem hmem).resolve_left (c * t).property
    · intro hr
      exact ⟨r, hr, s, rfl⟩
  rw [hmax_eq]
  exact IsLocalRing.maximalIdeal.isMaximal _

private lemma length_R_le_S_of_homog {K : Type*} [Field K] {a d : ℕ}
    (f : Fin a → MvPolynomial (Fin a) K)
    (F : Fin a → MvPolynomial (Fin (a + 1)) K)
    (hF_hom : ∀ i : Fin a, F i ∈ MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K d)
    (hF_deh : ∀ i : Fin a, dehomog (F i) ∈ Ideal.span (Set.range f))
    (p : Fin a → K)
    (hfinS : Module.length (Localization.AtPrime (pointHomogPrime p))
      (LocalizedModule (pointHomogPrime p).primeCompl
        (MvPolynomial (Fin (a + 1)) K ⧸ Ideal.span (Set.range F))) ≠ ⊤) :
    Module.length (Localization.AtPrime (pointMaxIdeal p))
      (LocalizedModule (pointMaxIdeal p).primeCompl
        (MvPolynomial (Fin a) K ⧸ Ideal.span (Set.range f))) ≤
    Module.length (Localization.AtPrime (pointHomogPrime p))
      (LocalizedModule (pointHomogPrime p).primeCompl
        (MvPolynomial (Fin (a + 1)) K ⧸ Ideal.span (Set.range F))) := by
  let f' : Fin a → MvPolynomial (Fin a) K := fun i ↦ dehomog (F i)
  have hf'_le : Ideal.span (Set.range f') ≤ Ideal.span (Set.range f) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hF_deh i
  refine (length_localized_quotient_le_of_le hf'_le).trans ?_
  rw [← (localizedQuotEquiv (Ideal.span (Set.range f')) (pointMaxIdeal p)).length_eq,
    ← (localizedQuotEquiv (Ideal.span (Set.range F)) (pointHomogPrime p)).length_eq]
  have hmap_eq : ((Ideal.span (Set.range f')).map
      (algebraMap (MvPolynomial (Fin a) K) (Localization.AtPrime (pointMaxIdeal p)))).map
      (psiMap p) =
      (Ideal.span (Set.range F)).map
        (algebraMap (MvPolynomial (Fin (a + 1)) K) (Localization.AtPrime (pointHomogPrime p))) := by
    rw [Ideal.map_map, Ideal.map_span, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change psiMap p (algebraMap (MvPolynomial (Fin a) K)
          (Localization.AtPrime (pointMaxIdeal p)) (dehomog (F i))) ∈
        Ideal.span (algebraMap (MvPolynomial (Fin (a + 1)) K)
          (Localization.AtPrime (pointHomogPrime p)) '' Set.range F)
      have hpsi : psiMap p (algebraMap (MvPolynomial (Fin a) K) _ (dehomog (F i))) =
          psiBase p (dehomog (F i)) := IsLocalization.lift_eq _ _
      rw [hpsi]
      have hmul := X0_pow_mul_psiBase p (totalDegree_dehomog_le (hF_hom i))
      rw [homog_dehomog_eq (hF_hom i)] at hmul
      have hX0_u : IsUnit (algebraMap (MvPolynomial (Fin (a + 1)) K)
          (Localization.AtPrime (pointHomogPrime p)) (MvPolynomial.X 0 ^ d)) := by
        rw [map_pow]
        exact (IsLocalization.map_units (Localization.AtPrime (pointHomogPrime p))
          (⟨MvPolynomial.X 0, X0_notMem_pointHomogPrime p⟩ :
            (pointHomogPrime p).primeCompl)).pow d
      obtain ⟨u, hu⟩ := hX0_u
      have hrew : psiBase p (dehomog (F i)) =
          (↑u⁻¹ : Localization.AtPrime (pointHomogPrime p)) *
            algebraMap (MvPolynomial (Fin (a + 1)) K)
              (Localization.AtPrime (pointHomogPrime p)) (F i) := by
        rw [← hmul, ← hu, ← mul_assoc]
        simp
      rw [hrew]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨F i, ⟨i, rfl⟩, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have hmul := X0_pow_mul_psiBase p (totalDegree_dehomog_le (hF_hom i))
      rw [homog_dehomog_eq (hF_hom i)] at hmul
      rw [← hmul]
      refine Ideal.mul_mem_left _ _ ?_
      have hpsi : psiBase p (dehomog (F i)) =
          ((psiMap p).comp (algebraMap (MvPolynomial (Fin a) K)
            (Localization.AtPrime (pointMaxIdeal p)))) (f' i) := by
        rw [RingHom.comp_apply]
        exact (IsLocalization.lift_eq (isUnit_psiBase_of_notMem p) (dehomog (F i))).symm
      rw [hpsi]
      exact Ideal.subset_span ⟨f' i, ⟨i, rfl⟩, rfl⟩
  rw [← hmap_eq]
  haveI : IsNoetherianRing (Localization.AtPrime (pointMaxIdeal p)) :=
    isNoetherianRing_localization_atPrime (pointMaxIdeal p)
  haveI : ((pointMaxIdeal p).map
      (algebraMap (MvPolynomial (Fin a) K) (Localization.AtPrime (pointMaxIdeal p)))).IsMaximal :=
    map_prime_isMaximal_localization (pointMaxIdeal p)
  have hfin_B : Module.length (Localization.AtPrime (pointHomogPrime p))
      (Localization.AtPrime (pointHomogPrime p) ⧸
        ((Ideal.span (Set.range f')).map
          (algebraMap (MvPolynomial (Fin a) K) (Localization.AtPrime (pointMaxIdeal p)))).map
          (psiMap p)) ≠ ⊤ := by
    rw [hmap_eq, (localizedQuotEquiv (Ideal.span (Set.range F)) (pointHomogPrime p)).length_eq]
    exact hfinS
  exact length_le_of_comap_map_eq
    (fun Q hQ ↦ @prime_le_maximal_localization (MvPolynomial (Fin a) K) _ (pointMaxIdeal p) _ Q hQ)
    (psiMap p) (comap_map_psiMap p) _ hfin_B

private lemma list_sum_if_eq_sum_filter_length {α : Type*} [DecidableEq α]
    (s : Finset α) (cond : α → Prop) [DecidablePred cond] (val : α → ℕ∞)
    (ls : List α) (hls : ∀ q ∈ ls, cond q ↔ q ∈ s) :
    (ls.map fun q ↦ if cond q then val q else 0).sum =
      ∑ P ∈ s, ((ls.filter (fun q ↦ decide (q = P))).length : ℕ∞) * val P := by
  induction ls with
  | nil => simp
  | cons q ls ih =>
    rw [List.map_cons, List.sum_cons, ih (fun r hr ↦ hls r (by simp [hr]))]
    have hstep :
        ∑ P ∈ s, (((q :: ls).filter (fun r ↦ decide (r = P))).length : ℕ∞) * val P =
        (∑ P ∈ s, if q = P then val P else 0) +
        ∑ P ∈ s, ((ls.filter (fun r ↦ decide (r = P))).length : ℕ∞) * val P := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      by_cases hqP : q = P
      · subst hqP
        simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        exact add_comm _ _
      · simp [List.filter_cons, hqP]
    rw [hstep]
    congr 1
    rw [Finset.sum_ite_eq s q]
    by_cases hcond : cond q
    · have hqs : q ∈ s := (hls q (by simp)).mp hcond
      simp [hcond, hqs]
    · have hqs : q ∉ s := fun h ↦ hcond ((hls q (by simp)).mpr h)
      simp [hcond, hqs]

/-- System-of-parameters Bézout inequality (`m = a` polynomials). -/
private lemma prop_bezout_square {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {a d : ℕ} (hd : 1 ≤ d)
    (f : Fin a → MvPolynomial (Fin a) K)
    (hf_deg : ∀ i : Fin a, (f i).totalDegree ≤ d)
    (pts : Finset (Fin a → K))
    (hf_min : ∀ p ∈ pts, pointMaxIdeal p ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    (∑ p ∈ pts,
      Module.length (Localization.AtPrime (pointMaxIdeal p))
        (LocalizedModule (pointMaxIdeal p).primeCompl
          (MvPolynomial (Fin a) K ⧸ Ideal.span (Set.range f)))) ≤ (d ^ a : ℕ∞) := by
  classical
  by_cases hpts : pts = ∅
  · subst hpts; simp
  by_cases ha0 : a = 0
  · subst ha0
    have hIbot : Ideal.span (Set.range f) = ⊥ := by simp [Set.range_eq_empty]
    have hterm : ∀ p ∈ pts,
        Module.length (Localization.AtPrime (pointMaxIdeal p))
          (LocalizedModule (pointMaxIdeal p).primeCompl
            (MvPolynomial (Fin 0) K ⧸ Ideal.span (Set.range f))) = 1 := by
      intro p _
      have hpbot : pointMaxIdeal p = ⊥ := by
        rw [pointMaxIdeal_eq_span]; simp [Set.range_eq_empty]
      rw [hIbot, ← hpbot]
      exact (length_localized_quotient_prime' (pointMaxIdeal p) (pointMaxIdeal p)).1 rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, pow_zero]
    have hcard : pts.card ≤ 1 := Finset.card_le_one.mpr fun p _ q _ ↦ funext fun i ↦ i.elim0
    exact_mod_cast hcard
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  have hpts_ne : pts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hpts
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) :=
    MvPolynomial.gradedAlgebra
  let R := MvPolynomial (Fin a) K
  let S := MvPolynomial (Fin (a + 1)) K
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K
  haveI : ∀ m, Module.Finite K (𝒜 m) := fun m ↦ finite_homogeneousSubmodule (a + 1) m
  obtain ⟨F, hF_hom, hF_deh, hF_leG, hF_ht, hF_av, hF_loc⟩ :=
    exists_homog_system_of_parameters f hf_deg pts hf_min
  let J : ℕ → Ideal S := fun k ↦ idealOfList (prefixList (extendFin F) k)
  have hJ_hom : ∀ k ≤ a, (J k).IsHomogeneous 𝒜 := fun k hk ↦ by
    refine isHomogeneous_idealOfList' fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_prefixList.mp hx
    have hia : i < a := lt_of_lt_of_le hi hk
    exact ⟨d, by simpa [extendFin, hia] using hF_hom ⟨i, hia⟩⟩
  have hJa_eq : J a = Ideal.span (Set.range F) := idealOfList_prefixList_extendFin F
  -- Step 1: Compare localized length in R at 𝔪_p with localized length in S at Q_p
  have hQ_min_Ja : ∀ p ∈ pts, pointHomogPrime p ∈ (J a).minimalPrimes := by
    intro p hp
    have hQ_minG := pointHomogPrime_mem_minimalPrimes_homog f hf_deg p (hf_min p hp)
    have hJa_le_Q : J a ≤ pointHomogPrime p := (hJa_eq ▸ hF_leG).trans hQ_minG.1.2
    obtain ⟨P, hP_min, hP_le_Q⟩ := Ideal.exists_minimalPrimes_le hJa_le_Q
    haveI : P.IsPrime := hP_min.1.1
    have hP_ht : (a : ℕ∞) ≤ P.height := hF_ht a le_rfl P inferInstance hP_min.1.2 ⟨p, hp, hP_le_Q⟩
    have hP_eq_Q : P = pointHomogPrime p := by
      by_contra hne
      have hlt : P < pointHomogPrime p := lt_of_le_of_ne hP_le_Q hne
      have hbad : (a : ℕ∞) + 1 ≤ (a : ℕ∞) :=
        ((add_le_add_left hP_ht 1).trans (prime_height_add_one_le hlt)).trans
          (height_pointHomogPrime_le p)
      norm_cast at hbad
      omega
    rwa [← hP_eq_Q]
  -- Finiteness of localized lengths at minimal primes of homogeneous ideals via YuPadicGraded
  have hlen_fin : ∀ {I : Ideal S}, I.IsHomogeneous 𝒜 →
      ∀ (P : Ideal S) [P.IsPrime], P ∈ I.minimalPrimes →
        Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (S ⧸ I)) ≠ ⊤ := by
    intro I hI P _ hP_min
    obtain ⟨L, _, _, hL_len⟩ := NumberField.YuPadic.exists_homogeneous_prime_filtration 𝒜 hI
    exact ne_top_of_le_ne_top (by simp) (hL_len P hP_min)
  have hlen_R_le_S : ∀ p ∈ pts,
      Module.length (Localization.AtPrime (pointMaxIdeal p))
        (LocalizedModule (pointMaxIdeal p).primeCompl (R ⧸ Ideal.span (Set.range f))) ≤
      Module.length (Localization.AtPrime (pointHomogPrime p))
        (LocalizedModule (pointHomogPrime p).primeCompl (S ⧸ J a)) := by
    intro p hp
    rw [hJa_eq]
    exact length_R_le_S_of_homog f F hF_hom hF_deh p
      (hJa_eq ▸ hlen_fin (hJ_hom a le_rfl) (pointHomogPrime p) (hQ_min_Ja p hp))
  -- Step 2: Regularity of F_0, ..., F_{a-1} in S_{Q_p} via isIdealRegSeq_of_height_eq
  have hF_reg_loc : ∀ p ∈ pts,
      IsIdealRegSeq ⊥
        (prefixList (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘ extendFin F) a) := by
    intro p hp
    let Q := pointHomogPrime p
    let A := Localization.AtPrime Q
    let ι := algebraMap S A
    haveI : IsNoetherianRing A := isNoetherianRing_localization_atPrime Q
    let 𝔪_A : Ideal A := Q.map ι
    haveI : 𝔪_A.IsPrime := isPrime_map_localization le_rfl
    have hlocal : ∀ P' : Ideal A, P'.IsPrime → P' ≤ 𝔪_A :=
      fun P' hP' ↦ @prime_le_maximal_localization S _ Q _ P' hP'
    have hht : 𝔪_A.height ≤ (a : ℕ∞) := by
      have hmin_self : 𝔪_A ∈ 𝔪_A.minimalPrimes := ⟨⟨inferInstance, le_rfl⟩, fun _ hq _ ↦ hq.2⟩
      have hspan : 𝔪_A.spanRank.toENat ≤ (a : ℕ∞) := by
        change (Q.map ι).spanRank.toENat ≤ (a : ℕ∞)
        dsimp only [Q]
        rw [pointHomogPrime_eq_span p, Ideal.map_span, ← Set.range_comp]
        exact spanRank_toENat_span_range_le _
      exact (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hmin_self).trans hspan
    let L : ℕ → S := extendFin (fun i : Fin a ↦
      MvPolynomial.X i.succ - MvPolynomial.C (p i) * MvPolynomial.X 0)
    let reg : List A := (prefixList L a).map ι
    have hreg_len : reg.length = a := by simp [reg, prefixList_length]
    have hreg : IsIdealRegSeq ⊥ reg := by
      have := isIdealRegSeq_map_localization Q (isIdealRegSeq_pointHomogPrime p)
      simpa [reg] using this
    have hreg_mem : ∀ x ∈ reg, x ∈ 𝔪_A := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_prefixList.mp hy
      apply Ideal.mem_map_of_mem
      dsimp only [Q]
      rw [pointHomogPrime_eq_span p]
      simp only [L, extendFin, dif_pos hi]
      exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hJa_le_Q : J a ≤ Q := (hQ_min_Ja p hp).1.2
    have hF_mem : ∀ i < a, (ι ∘ extendFin F) i ∈ 𝔪_A := by
      intro i hi
      apply Ideal.mem_map_of_mem
      exact hJa_le_Q (mem_idealOfList_of_mem (mem_prefixList.mpr ⟨i, hi, rfl⟩))
    have hF_ht' : ∀ k < a, ∀ P' : Ideal A, P'.IsPrime →
        idealOfList (prefixList (ι ∘ extendFin F) (k + 1)) ≤ P' →
        ((k + 1 : ℕ) : ℕ∞) ≤ P'.height :=
      fun k hk P' hP' hle ↦ hF_loc p hp (k + 1) (Nat.succ_le_of_lt hk) P' hP' hle
    exact isIdealRegSeq_of_height_eq (K := K) hlocal le_rfl hht hreg_len hreg hreg_mem
      (ι ∘ extendFin F) hF_mem hF_ht'
  -- Step 3: Minimal primes ℳ k of J k contained in some Q_p, and Herbrand-quotient multiplicativity
  let ℳ : ℕ → Finset (Ideal S) := fun k ↦
    ((J k).finite_minimalPrimes_of_isNoetherianRing.toFinset).filter
      (fun P ↦ ∃ p ∈ pts, P ≤ pointHomogPrime p)
  have hℳ_mem : ∀ {k : ℕ} {P : Ideal S},
      P ∈ ℳ k ↔ P ∈ (J k).minimalPrimes ∧ ∃ p ∈ pts, P ≤ pointHomogPrime p := by
    intro k P
    simp only [ℳ, Finset.mem_filter, Set.Finite.mem_toFinset]
  let lenJ : ℕ → Ideal S → ℕ := fun k P ↦
    if hP : P.IsPrime then
      haveI : P.IsPrime := hP
      (Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (S ⧸ J k))).toNat
    else 0
  have hlenJ_eq : ∀ {k : ℕ} (hk : k ≤ a) {P : Ideal S} [P.IsPrime] (hP : P ∈ ℳ k),
      ((lenJ k P : ℕ) : ℕ∞) =
        Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (S ⧸ J k)) := by
    intro k hk P _ hP
    have hP_min := (hℳ_mem.mp hP).1
    simp only [lenJ, dif_pos (inferInstance : P.IsPrime)]
    exact enat_coe_toNat (hlen_fin (hJ_hom k hk) P hP_min)
  let lenStep : ℕ → Ideal S → Ideal S → ℕ := fun k P P' ↦
    if hP' : P'.IsPrime then
      haveI : P'.IsPrime := hP'
      (Module.length (Localization.AtPrime P')
        (LocalizedModule P'.primeCompl (S ⧸ (P ⊔ Ideal.span {extendFin F k})))).toNat
    else 0
  have hP'_min_step : ∀ {k : ℕ} (hk : k < a) {P P' : Ideal S},
      P ∈ ℳ k → P' ∈ ℳ (k + 1) → P ≤ P' →
      P' ∈ (P ⊔ Ideal.span {extendFin F k}).minimalPrimes := by
    intro k hk P P' hP hP' hPP'
    have hP_min := (hℳ_mem.mp hP).1
    have hP'_min := (hℳ_mem.mp hP').1
    have hFk_in_P' : extendFin F k ∈ P' :=
      hP'_min.1.2 (mem_idealOfList_of_mem (mem_prefixList.mpr ⟨k, Nat.lt_succ_self k, rfl⟩))
    have hle : P ⊔ Ideal.span {extendFin F k} ≤ P' :=
      sup_le hPP' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hFk_in_P'))
    refine ⟨⟨hP'_min.1.1, hle⟩, fun Q ⟨hQ_prime, hQ_ge⟩ hQP' ↦ ?_⟩
    have hJk1_le_Q : J (k + 1) ≤ Q := by
      change idealOfList (prefixList (extendFin F) (k + 1)) ≤ Q
      rw [prefixList, idealOfList_append, idealOfList_singleton]
      exact sup_le (hP_min.1.2.trans (le_sup_left.trans hQ_ge)) (le_sup_right.trans hQ_ge)
    exact hP'_min.2 ⟨hQ_prime, hJk1_le_Q⟩ hQP'
  have hlenStep_eq : ∀ {k : ℕ} (hk : k < a) {P P' : Ideal S} [P'.IsPrime]
      (hP : P ∈ ℳ k) (hP' : P' ∈ ℳ (k + 1)) (hPP' : P ≤ P'),
      ((lenStep k P P' : ℕ) : ℕ∞) =
        Module.length (Localization.AtPrime P')
          (LocalizedModule P'.primeCompl (S ⧸ (P ⊔ Ideal.span {extendFin F k}))) := by
    intro k hk P P' _ hP hP' hPP'
    have hP_min := (hℳ_mem.mp hP).1
    have hP_hom : P.IsHomogeneous 𝒜 := isHomogeneous_of_mem_minimalPrimes (hJ_hom k (Nat.le_of_lt hk)) hP_min
    have hFk_hom : extendFin F k ∈ 𝒜 d := by
      dsimp only [𝒜]
      simp only [extendFin, dif_pos hk]
      exact hF_hom ⟨k, hk⟩
    have hsup_hom : (P ⊔ Ideal.span {extendFin F k}).IsHomogeneous 𝒜 :=
      isHomogeneous_sup' hP_hom (isHomogeneous_span_singleton' hFk_hom)
    simp only [lenStep, dif_pos (inferInstance : P'.IsPrime)]
    exact enat_coe_toNat (hlen_fin hsup_hom P' (hP'_min_step hk hP hP' hPP'))
  -- Herbrand-quotient multiplicity identity at step k → k + 1
  have hmult : ∀ k : ℕ, k < a → ∀ P' ∈ ℳ (k + 1),
      lenJ (k + 1) P' =
        ∑ P ∈ (ℳ k).filter (· ≤ P'), lenJ k P * lenStep k P P' := by
    intro k hk P' hP'
    have hP'_min := (hℳ_mem.mp hP').1
    obtain ⟨p, hp_pts, hP'_le_Q⟩ := (hℳ_mem.mp hP').2
    haveI : P'.IsPrime := hP'_min.1.1
    obtain ⟨qs, hchain⟩ := exists_idealPrimeChain (J k)
    have hqs_ge : ∀ q ∈ qs, q.IsPrime ∧ J k ≤ q := by
      have haux : ∀ {I : Ideal S} {ls : List (Ideal S)}, IdealPrimeChain I ls →
          ∀ q ∈ ls, q.IsPrime ∧ I ≤ q := by
        intro I ls hch
        induction hch with
        | top => intro _ h; simp at h
        | @step I y q ls hq_prime hq_eq hrest ih =>
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact ⟨hq_prime, hq_eq ▸ le_colonElem I y⟩
          · obtain ⟨h1, h2⟩ := ih r hr'
            exact ⟨h1, le_sup_left.trans h2⟩
      exact haux hchain
    have hP'_ht_le : P'.height ≤ ((k + 1 : ℕ) : ℕ∞) := by
      have hspan : (J (k + 1)).spanRank.toENat ≤ ((k + 1 : ℕ) : ℕ∞) := by
        have hEq : J (k + 1) = Ideal.span (Set.range (fun i : Fin (k + 1) ↦ extendFin F i.val)) := by
          have hpref : ∀ l ≤ k + 1,
              prefixList (extendFin (fun i : Fin (k + 1) ↦ extendFin F i.val)) l =
                prefixList (extendFin F) l := by
            intro l hl
            induction l with
            | zero => rfl
            | succ l ihl =>
              have hl' : l < k + 1 := Nat.lt_of_succ_le hl
              rw [prefixList, prefixList, ihl (Nat.le_of_lt hl')]
              simp [extendFin, hl']
          change idealOfList (prefixList (extendFin F) (k + 1)) = _
          rw [← hpref (k + 1) le_rfl]
          exact idealOfList_prefixList_extendFin _
        rw [hEq]
        exact spanRank_toENat_span_range_le _
      exact (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hP'_min).trans hspan
    have hq_min_of_lt : ∀ q ∈ qs, q ≤ P' → q ≠ P' → q ∈ ℳ k := by
      intro q hq hqP' hqne
      obtain ⟨hq_prime, hJk_le_q⟩ := hqs_ge q hq
      obtain ⟨P₀, hP₀_min, hP₀_le_q⟩ := Ideal.exists_minimalPrimes_le hJk_le_q
      haveI : P₀.IsPrime := hP₀_min.1.1
      haveI : q.IsPrime := hq_prime
      have hP₀_ht : (k : ℕ∞) ≤ P₀.height :=
        hF_ht k (Nat.le_of_lt hk) P₀ inferInstance hP₀_min.1.2 ⟨p, hp_pts, hP₀_le_q.trans (hqP'.trans hP'_le_Q)⟩
      have hq_eq_P₀ : q = P₀ := by
        by_contra hne0
        have hlt1 : P₀ < q := lt_of_le_of_ne hP₀_le_q (Ne.symm hne0)
        have hlt2 : q < P' := lt_of_le_of_ne hqP' hqne
        have hbad : ((k + 2 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
          calc ((k + 2 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 + 1 := by norm_cast
            _ ≤ P₀.height + 1 + 1 := add_le_add (add_le_add hP₀_ht le_rfl) le_rfl
            _ ≤ q.height + 1 := add_le_add (prime_height_add_one_le hlt1) le_rfl
            _ ≤ P'.height := prime_height_add_one_le hlt2
            _ ≤ ((k + 1 : ℕ) : ℕ∞) := hP'_ht_le
        norm_cast at hbad
        omega
      rw [hq_eq_P₀]
      exact hℳ_mem.mpr ⟨hP₀_min, p, hp_pts, hP₀_le_q.trans (hqP'.trans hP'_le_Q)⟩
    have hFk_in_P' : extendFin F k ∈ P' :=
      hP'_min.1.2 (mem_idealOfList_of_mem (mem_prefixList.mpr ⟨k, Nat.lt_succ_self k, rfl⟩))
    have hJk1_eq : J (k + 1) = J k ⊔ Ideal.span {extendFin F k} := by
      change idealOfList (prefixList (extendFin F) (k + 1)) = _
      rw [prefixList, idealOfList_append, idealOfList_singleton]
    have hfin_k1 : Module.length (Localization.AtPrime P')
        (LocalizedModule P'.primeCompl (S ⧸ (J k ⊔ Ideal.span {extendFin F k}))) ≠ ⊤ := by
      rw [← hJk1_eq]
      exact hlen_fin (hJ_hom (k + 1) (Nat.succ_le_of_lt hk)) P' hP'_min
    have hcases : ∀ q ∈ qs, ¬ q ≤ P' ∨ q = P' ∨ extendFin F k ∉ q := by
      intro q hq
      by_cases hle : q ≤ P'
      · by_cases heq : q = P'
        · exact Or.inr (Or.inl heq)
        · right; right
          have hqM := hq_min_of_lt q hq hle heq
          exact hF_av k hk q (hℳ_mem.mp hqM).1 (hℳ_mem.mp hqM).2
      · exact Or.inl hle
    have hherb := (herbrand_along_idealPrimeChain P' hFk_in_P' hchain hfin_k1 hcases).2
    -- Prove F_k is a non-zerodivisor on (S / J_k)_{P'} using regularity in S_{Q_p}
    have hker0 : LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (S ⧸ J k))
        (algebraMap S (Localization.AtPrime P') (extendFin F k))) = ⊥ := by
      have hreg_Q : IsRegOn ((J k).map (algebraMap S (Localization.AtPrime (pointHomogPrime p))))
          (algebraMap S (Localization.AtPrime (pointHomogPrime p)) (extendFin F k)) := by
        have hfull := hF_reg_loc p hp_pts
        have hsplit : prefixList (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘ extendFin F) a =
            prefixList (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘ extendFin F) (k + 1) ++
            (List.range (a - (k + 1))).map (fun j ↦
              (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘ extendFin F) (k + 1 + j)) := by
          have hgen : ∀ n : ℕ, ∀ m ≤ n,
              prefixList (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘ extendFin F) n =
                prefixList (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘ extendFin F) m ++
                (List.range (n - m)).map (fun j ↦
                  (algebraMap S (Localization.AtPrime (pointHomogPrime p)) ∘ extendFin F) (m + j)) := by
            intro n
            induction n with
            | zero =>
              intro m hm
              have : m = 0 := Nat.le_zero.mp hm
              subst this; simp [prefixList]
            | succ n ihn =>
              intro m hm
              rcases Nat.lt_or_eq_of_le hm with hlt | rfl
              · have hm' : m ≤ n := Nat.lt_succ_iff.mp hlt
                have hsub : n + 1 - m = (n - m) + 1 := by omega
                rw [prefixList, ihn m hm', hsub, List.range_succ, List.map_append, List.map_singleton,
                  List.append_assoc]
                have heq : m + (n - m) = n := Nat.add_sub_cancel' hm'
                rw [heq]
              · simp
          exact hgen a (k + 1) (Nat.succ_le_of_lt hk)
        rw [hsplit, isIdealRegSeq_append] at hfull
        have hpref := hfull.1
        rw [prefixList, isIdealRegSeq_append] at hpref
        have hreg1 := hpref.2.1
        rw [bot_sup_eq, ← prefixList_map, idealOfList_map] at hreg1
        exact hreg1
      rw [Submodule.eq_bot_iff]
      intro w hw
      induction w using LocalizedModule.induction_on with
      | h y s =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        change (algebraMap S (Localization.AtPrime P') (extendFin F k)) •
            LocalizedModule.mk (Ideal.Quotient.mk (J k) r) s = 0 at hw
        rw [← IsLocalization.mk'_one (M := P'.primeCompl) (Localization.AtPrime P') (extendFin F k),
          ← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk, one_mul,
          show (0 : LocalizedModule P'.primeCompl (S ⧸ J k)) = LocalizedModule.mk 0 1 from
            (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq] at hw
        obtain ⟨u, hu⟩ := hw
        simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def] at hu
        have hmem : extendFin F k * ((u : S) * r) ∈ J k := by
          change Ideal.Quotient.mk (J k) (u : S) *
            (Ideal.Quotient.mk (J k) (extendFin F k) * Ideal.Quotient.mk (J k) r) = 0 at hu
          rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
          rwa [mul_left_comm] at hu
        have hur_loc : algebraMap S (Localization.AtPrime (pointHomogPrime p)) ((u : S) * r) ∈
            (J k).map (algebraMap S (Localization.AtPrime (pointHomogPrime p))) := by
          apply hreg_Q
          rw [← map_mul]
          exact Ideal.mem_map_of_mem _ hmem
        obtain ⟨b, hb, t, heq⟩ := (mem_map_localization_iff (pointHomogPrime p) (J k) _).mp hur_loc
        have hmul : algebraMap S (Localization.AtPrime (pointHomogPrime p)) ((t : S) * ((u : S) * r)) =
            algebraMap S (Localization.AtPrime (pointHomogPrime p)) b := by
          rw [map_mul, heq, mul_comm, IsLocalization.mk'_spec]
        obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (pointHomogPrime p).primeCompl
          (Localization.AtPrime (pointHomogPrime p))).mp hmul
        have hfinal : ((c : S) * (t : S) * (u : S)) * r ∈ J k := by
          have h1 : ((c : S) * (t : S) * (u : S)) * r = (c : S) * b := by
            rw [mul_assoc, mul_assoc, hc]
          rw [h1]
          exact (J k).mul_mem_left _ hb
        have hctu : (c : S) * (t : S) * (u : S) ∉ P' := by
          have hc' : (c : S) ∉ P' := fun h ↦ c.property (hP'_le_Q h)
          have ht' : (t : S) ∉ P' := fun h ↦ t.property (hP'_le_Q h)
          intro hmul'
          rcases ‹P'.IsPrime›.mem_or_mem hmul' with hct | hu'
          · rcases ‹P'.IsPrime›.mem_or_mem hct with hc1 | ht1
            · exact hc' hc1
            · exact ht' ht1
          · exact u.property hu'
        rw [show (0 : LocalizedModule P'.primeCompl (S ⧸ J k)) = LocalizedModule.mk 0 1 from
          (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
        refine ⟨⟨(c : S) * (t : S) * (u : S), hctu⟩, ?_⟩
        simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk (J k) ((c : S) * (t : S) * (u : S)) * Ideal.Quotient.mk (J k) r = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact hfinal
    have hker_len0 : Module.length (Localization.AtPrime P')
        (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (S ⧸ J k))
          (algebraMap S (Localization.AtPrime P') (extendFin F k)))) = 0 := by
      haveI : Subsingleton (LinearMap.ker (mulElemMap (LocalizedModule P'.primeCompl (S ⧸ J k))
          (algebraMap S (Localization.AtPrime P') (extendFin F k)))) :=
        ⟨fun a b ↦ Subtype.ext (by
          have ha : a.1 = 0 := by
            rw [← Submodule.mem_bot (R := Localization.AtPrime P'), ← hker0]; exact a.2
          have hb : b.1 = 0 := by
            rw [← Submodule.mem_bot (R := Localization.AtPrime P'), ← hker0]; exact b.2
          rw [ha, hb])⟩
      exact Module.length_eq_zero
    rw [hker_len0, zero_add, ← hJk1_eq] at hherb
    -- Group list sum over P ∈ (ℳ k).filter (· ≤ P')
    have hgroup_eq := list_sum_if_eq_sum_filter_length ((ℳ k).filter (· ≤ P'))
      (fun q ↦ q ≤ P' ∧ q ≠ P')
      (fun q ↦ Module.length (Localization.AtPrime P')
        (LocalizedModule P'.primeCompl (S ⧸ (q ⊔ Ideal.span {extendFin F k}))))
      qs (fun q hq ↦ by
        constructor
        · rintro ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨hq_min_of_lt q hq h1 h2, h1⟩
        · intro hmem
          obtain ⟨hqM, hqle⟩ := Finset.mem_filter.mp hmem
          refine ⟨hqle, fun heq ↦ ?_⟩
          subst heq
          exact hF_av k hk q (hℳ_mem.mp hqM).1 (hℳ_mem.mp hqM).2 hFk_in_P')
    rw [hgroup_eq] at hherb
    have hcast : ((lenJ (k + 1) P' : ℕ) : ℕ∞) =
        ((∑ P ∈ (ℳ k).filter (· ≤ P'), lenJ k P * lenStep k P P' : ℕ) : ℕ∞) := by
      rw [hlenJ_eq (Nat.succ_le_of_lt hk) hP', hherb, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P hP_filt ↦ ?_
      obtain ⟨hPM, hPP'⟩ := Finset.mem_filter.mp hP_filt
      haveI : P.IsPrime := (hℳ_mem.mp hPM).1.1.1
      rw [Nat.cast_mul, hlenJ_eq (Nat.le_of_lt hk) hPM, hlenStep_eq hk hPM hP' hPP',
        length_localized_of_idealPrimeChain hchain P (hℳ_mem.mp hPM).1]
    exact WithTop.coe_injective hcast
  -- Step 4: Telescoping graded dimensions A_k(m) via YuPadicGraded
  let hDim : Ideal S → ℕ → ℕ := fun I m ↦
    Module.finrank K (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m)
  let Afun : ℕ → ℕ → ℕ := fun k m ↦ ∑ P ∈ ℳ k, lenJ k P * hDim P m
  have hstep_shift : ∀ k : ℕ, k < a →
      ∃ D : ℕ, ∀ r : ℕ, D ≤ r →
        Afun (k + 1) (r - D) ≤ ∑ P ∈ ℳ k, lenJ k P * hDim (P ⊔ Ideal.span {extendFin F k}) r := by
    intro k hk
    have hex_L : ∀ P : Ideal S, P ∈ ℳ k →
        ∃ L : List (Ideal S × ℕ),
          (∀ q ∈ L, q.1.IsPrime ∧ q.1.IsHomogeneous 𝒜 ∧ P ⊔ Ideal.span {extendFin F k} ≤ q.1) ∧
          (∀ m : ℕ, hDim (P ⊔ Ideal.span {extendFin F k}) m =
            (L.map fun q ↦ if q.2 ≤ m then hDim q.1 (m - q.2) else 0).sum) ∧
          (∀ (P' : Ideal S) [P'.IsPrime], P' ∈ (P ⊔ Ideal.span {extendFin F k}).minimalPrimes →
            Module.length (Localization.AtPrime P')
              (LocalizedModule P'.primeCompl (S ⧸ (P ⊔ Ideal.span {extendFin F k}))) ≤
              ((L.filter fun q ↦ decide (q.1 = P')).length : ℕ∞)) := by
      intro P hP
      have hP_hom : P.IsHomogeneous 𝒜 :=
        isHomogeneous_of_mem_minimalPrimes (hJ_hom k (Nat.le_of_lt hk)) (hℳ_mem.mp hP).1
      have hFk_hom : extendFin F k ∈ 𝒜 d := by
        dsimp only [𝒜]
        simp only [extendFin, dif_pos hk]
        exact hF_hom ⟨k, hk⟩
      obtain ⟨L, hL1, hL2, hL3⟩ := NumberField.YuPadic.exists_homogeneous_prime_filtration 𝒜
        (isHomogeneous_sup' hP_hom (isHomogeneous_span_singleton' hFk_hom))
      exact ⟨L, hL1, hL2, fun P' _ hP'_min ↦
        (hL3 P' hP'_min).trans_eq (by congr 2)⟩
    let L_of : Ideal S → List (Ideal S × ℕ) := fun P ↦
      if h : P ∈ ℳ k then Classical.choose (hex_L P h) else []
    let D : ℕ := (ℳ k).sup fun P ↦ ((L_of P).map Prod.snd).foldr max 0
    have hle_D : ∀ P ∈ ℳ k, ∀ q ∈ L_of P, q.2 ≤ D := by
      intro P hP q hq
      have h1 : q.2 ≤ ((L_of P).map Prod.snd).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
          intro l x hx
          induction l with
          | nil => simp at hx
          | cons y ys ihl =>
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_max_left _ _
            · exact (ihl hx').trans (le_max_right _ _)
        exact haux _ q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      exact h1.trans (Finset.le_sup (f := fun P ↦ ((L_of P).map Prod.snd).foldr max 0) hP)
    refine ⟨D, fun r hr ↦ ?_⟩
    have hswap : Afun (k + 1) (r - D) =
        ∑ P ∈ ℳ k, lenJ k P *
          ∑ P' ∈ (ℳ (k + 1)).filter (P ≤ ·), lenStep k P P' * hDim P' (r - D) := by
      calc Afun (k + 1) (r - D)
          = ∑ P' ∈ ℳ (k + 1),
              (∑ P ∈ (ℳ k).filter (· ≤ P'), lenJ k P * lenStep k P P') * hDim P' (r - D) := by
            refine Finset.sum_congr rfl fun P' hP' ↦ by rw [hmult k hk P' hP']
        _ = ∑ P' ∈ ℳ (k + 1), ∑ P ∈ ℳ k,
              if P ≤ P' then lenJ k P * (lenStep k P P' * hDim P' (r - D)) else 0 := by
            refine Finset.sum_congr rfl fun P' _ ↦ ?_
            rw [Finset.sum_filter (s := ℳ k) (p := (· ≤ P')), Finset.sum_mul]
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            split_ifs <;> simp [mul_assoc]
        _ = ∑ P ∈ ℳ k, ∑ P' ∈ ℳ (k + 1),
              if P ≤ P' then lenJ k P * (lenStep k P P' * hDim P' (r - D)) else 0 :=
            Finset.sum_comm
        _ = ∑ P ∈ ℳ k, lenJ k P *
              ∑ P' ∈ (ℳ (k + 1)).filter (P ≤ ·), lenStep k P P' * hDim P' (r - D) := by
            refine Finset.sum_congr rfl fun P _ ↦ ?_
            rw [Finset.sum_filter (s := ℳ (k + 1)) (p := (P ≤ ·)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun P' _ ↦ ?_
            split_ifs <;> simp
    rw [hswap]
    refine Finset.sum_le_sum fun P hP ↦ Nat.mul_le_mul_left _ ?_
    have hspec := Classical.choose_spec (hex_L P hP)
    have hL_eq : L_of P = Classical.choose (hex_L P hP) := dif_pos hP
    rw [hspec.2.1 r, ← hL_eq]
    have hterm_le : ∀ P' ∈ (ℳ (k + 1)).filter (P ≤ ·),
        lenStep k P P' * hDim P' (r - D) ≤
          (((L_of P).filter (fun q ↦ decide (q.1 = P'))).map
            fun q ↦ if q.2 ≤ r then hDim q.1 (r - q.2) else 0).sum := by
      intro P' hP'_filt
      obtain ⟨hP'M, hPP'⟩ := Finset.mem_filter.mp hP'_filt
      haveI : P'.IsPrime := (hℳ_mem.mp hP'M).1.1.1
      obtain ⟨p', _, hP'_le_Q'⟩ := (hℳ_mem.mp hP'M).2
      have hX0_not : MvPolynomial.X 0 ∉ P' := fun h ↦ X0_notMem_pointHomogPrime p' (hP'_le_Q' h)
      have hmono_P' : Monotone (hDim P') :=
        NumberField.YuPadic.finrank_quotientPiece_mono_of_nonZeroDivisor 𝒜
          (X_mem_homogeneousSubmodule 0)
          (fun x hx ↦ (‹P'.IsPrime›.mem_or_mem hx).resolve_left hX0_not)
      have hlen_le_cnt : lenStep k P P' ≤ ((L_of P).filter (fun q ↦ decide (q.1 = P'))).length := by
        have h1 := hspec.2.2 P' (hP'_min_step hk hP hP'M hPP')
        rw [← hlenStep_eq hk hP hP'M hPP', ← hL_eq] at h1
        exact Nat.cast_le.mp h1
      have hlist_ge : ∀ (ls : List (Ideal S × ℕ)),
          (∀ q ∈ ls, q.1 = P' ∧ q.2 ≤ D) →
          ls.length * hDim P' (r - D) ≤
            (ls.map fun q ↦ if q.2 ≤ r then hDim q.1 (r - q.2) else 0).sum := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons q ls ihls =>
          intro hls
          obtain ⟨hq1, hq2⟩ := hls q (by simp)
          have hqr : q.2 ≤ r := hq2.trans hr
          have hsub_le : r - D ≤ r - q.2 := Nat.sub_le_sub_left hq2 r
          simp only [List.length_cons, Nat.add_mul, one_mul, List.map_cons, List.sum_cons,
            if_pos hqr, hq1]
          rw [add_comm]
          exact Nat.add_le_add (hmono_P' hsub_le) (ihls fun x hx ↦ hls x (by simp [hx]))
      refine (Nat.mul_le_mul_right _ hlen_le_cnt).trans ?_
      refine hlist_ge _ fun q hq ↦ ?_
      obtain ⟨hq_in, hq_eq⟩ := List.mem_filter.mp hq
      exact ⟨of_decide_eq_true hq_eq, hle_D P hP q hq_in⟩
    exact (Finset.sum_le_sum hterm_le).trans
      (sum_filter_map_le (L_of P) ((ℳ (k + 1)).filter (P ≤ ·)) _)
  -- Collect per-step shift D k and cumulative shift S_shift k
  let Dstep : ℕ → ℕ := fun k ↦ if h : k < a then Classical.choose (hstep_shift k h) else 0
  let Sshift : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, Dstep j
  have hSshift_zero : Sshift 0 = 0 := by simp [Sshift]
  have hSshift_succ : ∀ k, Sshift (k + 1) = Sshift k + Dstep k := fun k ↦
    Finset.sum_range_succ Dstep k
  let seq : Fin (a + 1) → ℕ → ℕ := fun k m ↦
    d ^ (a - k.val) * (if Sshift k.val ≤ m then Afun k.val (m - Sshift k.val) else 0)
  have htel_seq : ∀ j : Fin a, ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1), seq j.succ m ≤ seq j.castSucc M := by
    intro j M
    have hj : j.val < a := j.isLt
    by_cases hM : M < Sshift (j.val + 1)
    · have h0 : ∑ m ∈ Finset.range (M + 1), seq j.succ m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_lt : m < Sshift (j.val + 1) := by
          have := Finset.mem_range.mp hm
          omega
        simp [seq, not_le_of_gt hm_lt]
      rw [h0]
      exact Nat.zero_le _
    · push_neg at hM
      have hDj_eq : Dstep j.val = Classical.choose (hstep_shift j.val hj) := dif_pos hj
      have hDj_spec := Classical.choose_spec (hstep_shift j.val hj)
      rw [← hDj_eq] at hDj_spec
      have hSj_le_M : Sshift j.val ≤ M := by
        rw [hSshift_succ] at hM; omega
      set M' := M - Sshift j.val
      have hD_le_M' : Dstep j.val ≤ M' := by
        rw [hSshift_succ] at hM; omega
      have hsum_eq : ∑ m ∈ Finset.range (M + 1), seq j.succ m =
          d ^ (a - (j.val + 1)) * ∑ r ∈ Finset.Icc (Dstep j.val) M', Afun (j.val + 1) (r - Dstep j.val) := by
        have h1 : ∑ m ∈ Finset.range (M + 1), seq j.succ m =
            d ^ (a - (j.val + 1)) *
              ∑ m ∈ Finset.Icc (Sshift (j.val + 1)) M, Afun (j.val + 1) (m - Sshift (j.val + 1)) := by
          rw [Finset.mul_sum]
          have hsub : Finset.Icc (Sshift (j.val + 1)) M ⊆ Finset.range (M + 1) := by
            intro m hm
            rw [Finset.mem_range]
            have := (Finset.mem_Icc.mp hm).2
            omega
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hge := (Finset.mem_Icc.mp hm).1
            simp [seq, hge]
          · intro m hm1 hm2
            rw [Finset.mem_range] at hm1
            rw [Finset.mem_Icc] at hm2
            have hlt : ¬ Sshift (j.val + 1) ≤ m := by omega
            simp [seq, hlt]
        rw [h1]
        congr 1
        refine Finset.sum_bij (fun m _ ↦ m - Sshift j.val) ?_ ?_ ?_ ?_
        · intro m hm
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
          rw [hSshift_succ] at h1
          rw [Finset.mem_Icc]
          omega
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := (Finset.mem_Icc.mp hm₁).1
          have h2 := (Finset.mem_Icc.mp hm₂).1
          rw [hSshift_succ] at h1 h2
          omega
        · intro r hr
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
          refine ⟨r + Sshift j.val, Finset.mem_Icc.mpr ⟨by rw [hSshift_succ]; omega, by omega⟩, by omega⟩
        · intro m hm
          have h1 := (Finset.mem_Icc.mp hm).1
          rw [hSshift_succ] at h1 ⊢
          congr 1
          omega
      have hcut_sum : ∑ r ∈ Finset.Icc (Dstep j.val) M', Afun (j.val + 1) (r - Dstep j.val) ≤
          d * Afun j.val M' := by
        calc ∑ r ∈ Finset.Icc (Dstep j.val) M', Afun (j.val + 1) (r - Dstep j.val)
            ≤ ∑ r ∈ Finset.Icc (Dstep j.val) M',
                ∑ P ∈ ℳ j.val, lenJ j.val P * hDim (P ⊔ Ideal.span {extendFin F j.val}) r :=
              Finset.sum_le_sum fun r hr ↦ hDj_spec r (Finset.mem_Icc.mp hr).1
          _ = ∑ P ∈ ℳ j.val, lenJ j.val P *
                ∑ r ∈ Finset.Icc (Dstep j.val) M', hDim (P ⊔ Ideal.span {extendFin F j.val}) r := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun P _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ P ∈ ℳ j.val, lenJ j.val P * (d * hDim P M') := by
              refine Finset.sum_le_sum fun P hP ↦ Nat.mul_le_mul_left _ ?_
              have hsub_rng : Finset.Icc (Dstep j.val) M' ⊆ Finset.range (M' + 1) := by
                intro r hr; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hr).2; omega
              have hle_rng : ∑ r ∈ Finset.Icc (Dstep j.val) M',
                  hDim (P ⊔ Ideal.span {extendFin F j.val}) r ≤
                  ∑ r ∈ Finset.range (M' + 1), hDim (P ⊔ Ideal.span {extendFin F j.val}) r :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_rng (fun _ _ _ ↦ Nat.zero_le _)
              refine hle_rng.trans ?_
              have hP_min := (hℳ_mem.mp hP).1
              haveI : P.IsPrime := hP_min.1.1
              obtain ⟨p, _, hPQ⟩ := (hℳ_mem.mp hP).2
              have hX0_not : MvPolynomial.X 0 ∉ P := fun h ↦ X0_notMem_pointHomogPrime p (hPQ h)
              have hmono_P : Monotone (hDim P) :=
                NumberField.YuPadic.finrank_quotientPiece_mono_of_nonZeroDivisor 𝒜
                  (X_mem_homogeneousSubmodule 0)
                  (fun x hx ↦ (‹P.IsPrime›.mem_or_mem hx).resolve_left hX0_not)
              have hP_hom : P.IsHomogeneous 𝒜 :=
                isHomogeneous_of_mem_minimalPrimes (hJ_hom j.val (Nat.le_of_lt hj)) hP_min
              have hFj_hom : extendFin F j.val ∈ 𝒜 d := by
                dsimp only [𝒜]
                simp only [extendFin, dif_pos hj]
                exact hF_hom j
              have hFj_not : extendFin F j.val ∉ P := hF_av j.val hj P hP_min (hℳ_mem.mp hP).2
              exact sum_le_mul_of_deg_step hd hmono_P
                (fun m ↦ NumberField.YuPadic.finrank_quotientPiece_anti 𝒜 le_sup_left m)
                (fun m ↦ finrank_quotientPiece_add_span_singleton_deg hP_hom hFj_hom
                  (fun x hx ↦ (‹P.IsPrime›.mem_or_mem hx).resolve_left hFj_not) m)
                M'
          _ = d * Afun j.val M' := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun P _ ↦ by rw [mul_left_comm]
      have hpow_eq : d ^ (a - (j.val + 1)) * d = d ^ (a - j.val) := by
        have hsub : a - j.val = (a - (j.val + 1)) + 1 := by omega
        rw [hsub, pow_succ]
      rw [hsum_eq]
      calc d ^ (a - (j.val + 1)) * ∑ r ∈ Finset.Icc (Dstep j.val) M', Afun (j.val + 1) (r - Dstep j.val)
          ≤ d ^ (a - (j.val + 1)) * (d * Afun j.val M') := Nat.mul_le_mul_left _ hcut_sum
        _ = d ^ (a - j.val) * Afun j.val M' := by rw [← mul_assoc, hpow_eq]
        _ = seq j.castSucc M := by simp [seq, hSj_le_M, M']
  have hiter := NumberField.YuPadic.sum_choose_le_of_iterated_sum ha seq htel_seq
  -- Step 5: Evaluate RHS at k = 0 and LHS at k = a, then extract C ≤ d ^ a
  have hℳ0 : ℳ 0 = {⊥} := by
    ext P
    rw [hℳ_mem, Finset.mem_singleton]
    have hJ0 : J 0 = ⊥ := rfl
    constructor
    · rintro ⟨hP_min, _⟩
      rw [hJ0] at hP_min
      have hbot_prime : (⊥ : Ideal S).IsPrime := Ideal.isPrime_bot
      exact le_antisymm (hP_min.2 ⟨hbot_prime, le_rfl⟩ bot_le) bot_le
    · rintro rfl
      obtain ⟨p₀, hp₀⟩ := hpts_ne
      refine ⟨?_, p₀, hp₀, bot_le⟩
      rw [hJ0]
      exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  have hseq0 : ∀ M : ℕ, seq 0 M = d ^ a * (M + a).choose a := by
    intro M
    have hlen0 : lenJ 0 ⊥ = 1 := by
      haveI : (⊥ : Ideal S).IsPrime := Ideal.isPrime_bot
      have h1 : ((lenJ 0 ⊥ : ℕ) : ℕ∞) = 1 := by
        rw [hlenJ_eq (Nat.zero_le a) (by rw [hℳ0]; simp)]
        exact (length_localized_quotient_prime' (⊥ : Ideal S) (⊥ : Ideal S)).1 rfl
      exact WithTop.coe_injective h1
    simp only [seq, Fin.val_zero, Nat.sub_zero, hSshift_zero, Nat.zero_le, ↓reduceIte,
      Afun, hℳ0, Finset.sum_singleton, hlen0, one_mul, hDim, 𝒜]
    have hm0 : M - Sshift 0 = M := by rw [hSshift_zero, Nat.sub_zero]
    have hbot_dim : Module.finrank K
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) (⊥ : Ideal S) (M - Sshift 0)) =
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K M) := by
      calc Module.finrank K
            (TauCeti.GradedAlgebra.quotientPiece
              (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) (⊥ : Ideal S) (M - Sshift 0))
          = Module.finrank K
              (TauCeti.GradedAlgebra.quotientPiece
                (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) (⊥ : Ideal S) M) :=
            congrArg (fun n ↦ Module.finrank K
              (TauCeti.GradedAlgebra.quotientPiece
                (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) (⊥ : Ideal S) n)) hm0
        _ = Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K M) :=
            TauCeti.GradedAlgebra.finrank_quotientPiece_bot
              (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) K) M
    congr 1
    exact hbot_dim.trans (finrank_mvPolynomial_homogeneousSubmodule a M)
  let C : ℕ := ∑ p ∈ pts, lenJ a (pointHomogPrime p)
  have hseq_last : ∀ m : ℕ, Sshift a ≤ m → C ≤ seq (Fin.last a) m := by
    intro m hm
    simp only [seq, Fin.val_last, Nat.sub_self, pow_zero, one_mul, if_pos hm, Afun]
    have himg_sub : pts.image pointHomogPrime ⊆ ℳ a := by
      intro P hP
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
      exact hℳ_mem.mpr ⟨hQ_min_Ja p hp, p, hp, le_rfl⟩
    calc C = ∑ p ∈ pts, lenJ a (pointHomogPrime p) * hDim (pointHomogPrime p) (m - Sshift a) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [hDim, 𝒜]
          rw [finrank_quotientPiece_pointHomogPrime p (m - Sshift a), mul_one]
      _ = ∑ P ∈ pts.image pointHomogPrime, lenJ a P * hDim P (m - Sshift a) :=
          (Finset.sum_image (f := fun P ↦ lenJ a P * hDim P (m - Sshift a))
            fun p _ q _ h ↦ pointHomogPrime_injective h).symm
      _ ≤ ∑ P ∈ ℳ a, lenJ a P * hDim P (m - Sshift a) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ Nat.zero_le _)
  have hC_le : C ≤ d ^ a := by
    have hsum_real : ∀ M : ℕ,
        ∑ m ∈ Finset.range (M + 1),
          (((M - m + a - 1).choose (a - 1) : ℕ) : ℝ) * (seq (Fin.last a) m : ℝ) ≤
        (((d : ℝ) ^ a) * (((M + a).choose a : ℕ) : ℝ)) := by
      intro M
      have hM : ((∑ m ∈ Finset.range (M + 1),
          (M - m + a - 1).choose (a - 1) * seq (Fin.last a) m : ℕ) : ℝ) ≤
          ((d ^ a * (M + a).choose a : ℕ) : ℝ) := by
        exact_mod_cast (hiter M).trans_eq (hseq0 M)
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hM
    have hu : Filter.Tendsto
        (fun M : ℕ ↦ (((d : ℝ) ^ a) * (((M + a).choose a : ℕ) : ℝ)) / (M : ℝ) ^ (a + 0))
        Filter.atTop (nhds (((d : ℝ) ^ a) * (1 / (a.factorial : ℝ)))) := by
      simpa [add_zero, mul_div_assoc] using
        (NumberField.YuPadic.tendsto_choose_add_div_pow a).const_mul ((d : ℝ) ^ a)
    have hlow : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (C : ℝ) ≤ (seq (Fin.last a) m : ℝ) :=
      ⟨Sshift a, fun m hm ↦ Nat.cast_le.mpr (hseq_last m hm)⟩
    have hv : Filter.Tendsto (fun m : ℕ ↦ (C : ℝ) / (m : ℝ) ^ 0) Filter.atTop (nhds (C : ℝ)) := by
      simp only [pow_zero, div_one]
      exact tendsto_const_nhds
    have hlead := NumberField.YuPadic.leading_coeff_le_of_sum_choose_le (c := a) (d := 0)
      (D_max := Sshift a) ha hsum_real hu hlow hv
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero, mul_one_div] at hlead
    have hfac_pos : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
    have hC_real : (C : ℝ) ≤ ((d ^ a : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact (div_le_div_iff_of_pos_right hfac_pos).mp hlead
    exact Nat.cast_le.mp hC_real
  calc ∑ p ∈ pts,
          Module.length (Localization.AtPrime (pointMaxIdeal p))
            (LocalizedModule (pointMaxIdeal p).primeCompl
              (MvPolynomial (Fin a) K ⧸ Ideal.span (Set.range f)))
      ≤ ∑ p ∈ pts,
          Module.length (Localization.AtPrime (pointHomogPrime p))
            (LocalizedModule (pointHomogPrime p).primeCompl (S ⧸ J a)) :=
        Finset.sum_le_sum hlen_R_le_S
    _ = ((C : ℕ) : ℕ∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact (hlenJ_eq le_rfl (hℳ_mem.mpr ⟨hQ_min_Ja p hp, p, hp, le_rfl⟩)).symm
    _ ≤ (d ^ a : ℕ∞) := by exact_mod_cast hC_le

/-- **Proposition 3.1 (Isolated-zero Bézout inequality with local lengths).**
For any algebraically closed field `K` of characteristic zero, `a ≥ 1`, `d ≥ 1`, polynomials
`g : Fin m → MvPolynomial (Fin a) K` of total degree `≤ d`, and a `Finset` of points
`pts : Finset (Fin a → K)` whose maximal ideals are minimal primes of `I = Ideal.span (Set.range g)`,
the sum of localized lengths `Module.length (Localization.AtPrime (pointMaxIdeal p)) ...` is at
most `d ^ a`. -/
theorem prop_bezout {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {a m d : ℕ} (hd : 1 ≤ d)
    (g : Fin m → MvPolynomial (Fin a) K)
    (hdeg : ∀ j : Fin m, (g j).totalDegree ≤ d)
    (pts : Finset (Fin a → K))
    (hmin : ∀ p ∈ pts, pointMaxIdeal p ∈ (Ideal.span (Set.range g)).minimalPrimes) :
    (∑ p ∈ pts,
      Module.length (Localization.AtPrime (pointMaxIdeal p))
        (LocalizedModule (pointMaxIdeal p).primeCompl
          (MvPolynomial (Fin a) K ⧸ Ideal.span (Set.range g)))) ≤ (d ^ a : ℕ∞) := by
  obtain ⟨f, hf_le, hf_deg, hf_min⟩ := exists_system_of_parameters g hdeg pts hmin
  refine (Finset.sum_le_sum fun p hp ↦ length_localized_quotient_le_of_le hf_le).trans ?_
  exact prop_bezout_square hd f hf_deg pts hf_min

end BugeaudPadicLogs
