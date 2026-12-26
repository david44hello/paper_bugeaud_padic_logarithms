-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.Bezout
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz

/-!
# Generic Linear Slicing and Bidegree Bézout Helpers

Commutative-algebra and Bézout-bound helpers used by `FullRank.lean`:
- Krull dimension and transcendence degree for finitely generated domains,
- simultaneous generic linear forms,
- invariance of `Module.length` under localization and semilinear equivalence,
- Artinian local decomposition over algebraically closed fields,
- base change and weighted/bidegree Bézout bounds over arbitrary characteristic-zero fields.
-/

@[expose] public section

open scoped BigOperators

namespace BugeaudPadicLogs

private def ringEquivOfHomInv {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hfg : f.comp g = RingHom.id S) (hgf : g.comp f = RingHom.id R) :
    R ≃+* S where
  toFun := f
  invFun := g
  left_inv x := congrArg (fun h : R →+* R => h x) hgf
  right_inv y := congrArg (fun h : S →+* S => h y) hfg
  map_mul' := f.map_mul
  map_add' := f.map_add

private def idealQuotientEquivOfEq {R : Type*} [CommRing R] {I J : Ideal R} (h : I = J) :
    (R ⧸ I) ≃+* (R ⧸ J) := by
  subst h; exact RingEquiv.refl _

private def algHomOfRingHom {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →+* B)
    (hc : ∀ c : R, f (algebraMap R A c) = algebraMap R B c) : A →ₐ[R] B :=
  { f with commutes' := hc }

lemma ringKrullDim_eq_of_isIntegral_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm ?_ ?_
  · change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
    refine iSup_le fun s => ?_
    have hstrict : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
      intro p₁ p₂ hlt
      haveI : p₁.asIdeal.IsPrime := p₁.isPrime
      exact Ideal.IsIntegral.under_lt_under hlt
    let s' : LTSeries (PrimeSpectrum R) :=
      ⟨s.length, fun i => PrimeSpectrum.comap (algebraMap R S) (s i), fun i => hstrict (s.step i)⟩
    exact Order.LTSeries.length_le_krullDim s'
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    refine iSup_le fun s => ?_
    haveI : (RelSeries.head s).asIdeal.IsPrime := (RelSeries.head s).isPrime
    have hbot_le : (⊥ : Ideal S).under R ≤ (RelSeries.head s).asIdeal := by
      intro x hx
      change algebraMap R S x ∈ (⊥ : Ideal S) at hx
      rw [Ideal.mem_bot] at hx
      have hx0 : x = 0 := hinj (by simpa using hx)
      rw [hx0]
      exact (RelSeries.head s).asIdeal.zero_mem
    obtain ⟨Q, _, hQ_prime, hQ_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (RelSeries.head s).asIdeal ⊥ hbot_le
    haveI : Q.IsPrime := hQ_prime
    haveI : Q.LiesOver (RelSeries.head s).asIdeal := ⟨hQ_under.symm⟩
    haveI : Algebra.HasGoingUp R S :=
      ⟨fun {q} _ {P} _ hlt => by
        obtain ⟨Q', hPQ', hQ'_prime, hQ'_under⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral q P hlt.le
        exact ⟨Q', hPQ', hQ'_prime, ⟨hQ'_under.symm⟩⟩⟩
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp s Q
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L

/-- Over any subalgebra `S₀` of a field `K`, the inverse of a nonzero algebraic element is algebraic. -/
private lemma isAlgebraic_inv_of_isAlgebraic {K : Type*} [Field K] [Algebra ℂ K] (S₀ : Subalgebra ℂ K)
    {z : K} (hz : z ≠ 0) (halg : IsAlgebraic S₀ z) : IsAlgebraic S₀ z⁻¹ := by
  rcases halg with ⟨p, hp0, hpz⟩
  have haux : ∀ n : ℕ, ∀ f : Polynomial S₀, f.natDegree ≤ n → f ≠ 0 →
      Polynomial.aeval z f = 0 → IsAlgebraic S₀ z⁻¹ := by
    intro n
    induction n with
    | zero =>
      intro f hdeg hf0 hfz
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hf0 hfz
      rw [Polynomial.aeval_C] at hfz
      have hc0 : f.coeff 0 = 0 := Subtype.ext hfz
      rw [hc0, map_zero] at hf0
      exact absurd rfl hf0
    | succ n ih =>
      intro f hdeg hf0 hfz
      by_cases hc0 : f.coeff 0 = 0
      · let f' : Polynomial S₀ := f.divX
        have hf_eq : f = f' * Polynomial.X := by
          have h := Polynomial.X_mul_divX_add f
          rw [hc0, map_zero, add_zero, mul_comm] at h
          exact h.symm
        have hf'0 : f' ≠ 0 := fun h => hf0 (by rw [hf_eq, h, zero_mul])
        have hf'z : Polynomial.aeval z f' = 0 := by
          rw [hf_eq, map_mul, Polynomial.aeval_X] at hfz
          exact (mul_eq_zero.mp hfz).resolve_right hz
        have hf'deg : f'.natDegree ≤ n := by
          have h1 : f.natDegree = f'.natDegree + 1 := by
            rw [hf_eq, Polynomial.natDegree_mul_X hf'0]
          omega
        exact ih f' hf'deg hf'0 hf'z
      · let m := f.natDegree
        let rev : Polynomial S₀ := ∑ j ∈ Finset.range (m + 1), Polynomial.monomial (m - j) (f.coeff j)
        have hrev_ne : rev ≠ 0 := by
          intro hr0
          have hm := congrArg (fun q : Polynomial S₀ => q.coeff m) hr0
          have hcs : rev.coeff m =
              ∑ j ∈ Finset.range (m + 1), (Polynomial.monomial (m - j) (f.coeff j)).coeff m :=
            map_sum (Polynomial.lcoeff S₀ m) _ (Finset.range (m + 1))
          rw [hcs, Polynomial.coeff_zero] at hm
          rw [Finset.sum_eq_single 0] at hm
          · simp [Polynomial.coeff_monomial] at hm; exact hc0 hm
          · intro j hj hj0
            have hj_lt : j < m + 1 := Finset.mem_range.mp hj
            simp [Polynomial.coeff_monomial, show m - j ≠ m by omega]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
        refine ⟨rev, hrev_ne, ?_⟩
        have hmul_z : z ^ m * Polynomial.aeval z⁻¹ rev = Polynomial.aeval z f := by
          dsimp only [rev]
          rw [map_sum, Finset.mul_sum]
          conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [Polynomial.aeval_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
          change z ^ m * ((f.coeff j : K) * (z⁻¹) ^ (m - j)) = (f.coeff j : K) * z ^ j
          have hzpow : z ^ m * (z⁻¹) ^ (m - j) = z ^ j := by
            rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hz), ← pow_add,
              Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
          calc z ^ m * ((f.coeff j : K) * (z⁻¹) ^ (m - j))
              = (f.coeff j : K) * (z ^ m * (z⁻¹) ^ (m - j)) := by ring
            _ = (f.coeff j : K) * z ^ j := by rw [hzpow]
        rw [hfz] at hmul_z
        exact (mul_eq_zero.mp hmul_z).resolve_left (pow_ne_zero m hz)
  exact haux p.natDegree p le_rfl hp0 hpz

/-- For a finitely generated `ℂ`-domain `A`, its Krull dimension equals `trdeg ℂ (FractionRing A)`. -/
lemma trdeg_eq_ringKrullDim_of_fg_domain {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] {d : ℕ}
    (hdim : ringKrullDim A = ((d : ℕ∞) : WithBot ℕ∞)) :
    Algebra.trdeg ℂ (FractionRing A) = (d : Cardinal) := by
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg ℂ A
  have hs_eq : s = d := by
    letI : Algebra (MvPolynomial (Fin s) ℂ) A := g.toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) A :=
      Algebra.isIntegral_def.mpr hg_int
    have hdim_eq : ringKrullDim A = ringKrullDim (MvPolynomial (Fin s) ℂ) :=
      ringKrullDim_eq_of_isIntegral_injective hg_inj
    rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim_eq
    exact (by exact_mod_cast hdim_eq : d = s).symm
  subst hs_eq
  let toF : A →ₐ[ℂ] FractionRing A := IsScalarTower.toAlgHom ℂ A (FractionRing A)
  have htoF_inj : Function.Injective toF := IsFractionRing.injective A (FractionRing A)
  let x : Fin s → FractionRing A := fun i => toF (g (MvPolynomial.X i))
  have hx_ind : AlgebraicIndependent ℂ x := by
    rw [algebraicIndependent_iff_injective_aeval]
    have haeval : MvPolynomial.aeval x = toF.comp g := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [x]
    rw [haeval]
    exact htoF_inj.comp hg_inj
  let S₀ : Subalgebra ℂ (FractionRing A) := Algebra.adjoin ℂ (Set.range x)
  have htoF_alg : ∀ a : A, IsAlgebraic S₀ (toF a) := by
    intro a
    obtain ⟨p, hp_monic, hp_eval⟩ := hg_int a
    have hmem_range : ∀ c : MvPolynomial (Fin s) ℂ, toF (g c) ∈ S₀ := fun c => by
      induction c using MvPolynomial.induction_on with
      | C α =>
        have : toF (g (MvPolynomial.C α)) = algebraMap ℂ (FractionRing A) α := by
          change toF (g (algebraMap ℂ (MvPolynomial (Fin s) ℂ) α)) = _
          rw [AlgHom.commutes g α, AlgHom.commutes toF α]
        rw [this]
        exact S₀.algebraMap_mem α
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact S₀.add_mem h₁ h₂
      | mul_X p₁ i h₁ =>
        rw [map_mul, map_mul]
        exact S₀.mul_mem h₁ (Algebra.subset_adjoin ⟨i, rfl⟩)
    let q : Polynomial S₀ :=
      ∑ j ∈ p.support, Polynomial.monomial j ⟨toF (g (p.coeff j)), hmem_range (p.coeff j)⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hdeg := congrArg (fun f : Polynomial S₀ => f.coeff p.natDegree) hq0
      have hcs : q.coeff p.natDegree =
          ∑ j ∈ p.support, (Polynomial.monomial j (⟨toF (g (p.coeff j)), hmem_range (p.coeff j)⟩ : S₀)).coeff p.natDegree :=
        map_sum (Polynomial.lcoeff S₀ p.natDegree) _ p.support
      rw [hcs, Polynomial.coeff_zero] at hdeg
      have hmem_supp : p.natDegree ∈ p.support :=
        Polynomial.mem_support_iff.mpr (by
          rw [← Polynomial.leadingCoeff, hp_monic.leadingCoeff]
          exact one_ne_zero)
      rw [Finset.sum_eq_single p.natDegree] at hdeg
      · rw [Polynomial.coeff_monomial_same] at hdeg
        have hval := congrArg Subtype.val hdeg
        change toF (g p.leadingCoeff) = 0 at hval
        rw [hp_monic.leadingCoeff, map_one, map_one] at hval
        exact one_ne_zero hval
      · intro j _ hne
        simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd hmem_supp hnot
    refine ⟨q, hq_ne, ?_⟩
    have hsum_q : Polynomial.aeval (toF a) q = toF (Polynomial.eval₂ g.toRingHom a p) := by
      dsimp only [q]
      rw [map_sum, Polynomial.eval₂_eq_sum_range, map_sum]
      have hsupp_sub : p.support ⊆ Finset.range (p.natDegree + 1) :=
        fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
      rw [← Finset.sum_subset hsupp_sub (fun j _ hj => by
        have hc0 : p.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
        simp [hc0])]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.aeval_monomial, map_mul, map_pow]
      rfl
    rw [hsum_q, hp_eval, map_zero]
  haveI : Algebra.IsAlgebraic S₀ (FractionRing A) := by
    rw [Algebra.isAlgebraic_def]
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have ha : toF a ∈ Subalgebra.algebraicClosure S₀ (FractionRing A) := by
      rw [Subalgebra.mem_algebraicClosure]; exact htoF_alg a
    have hb_ne : toF b ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hb (htoF_inj (by simpa using h0))
    have hbinv : (toF b)⁻¹ ∈ Subalgebra.algebraicClosure S₀ (FractionRing A) := by
      rw [Subalgebra.mem_algebraicClosure]; exact isAlgebraic_inv_of_isAlgebraic S₀ hb_ne (htoF_alg b)
    have hmul := (Subalgebra.algebraicClosure S₀ (FractionRing A)).mul_mem ha hbinv
    rw [Subalgebra.mem_algebraicClosure] at hmul
    simpa [div_eq_mul_inv, toF] using hmul
  have htb : IsTranscendenceBasis ℂ x :=
    hx_ind.isTranscendenceBasis_iff_isAlgebraic.mpr inferInstance
  have hcard := htb.cardinalMk_eq_trdeg
  rw [← hcard, Cardinal.mk_fintype, Fintype.card_fin]

/-- A vector space over `ℂ` cannot be covered by finitely many proper `ℂ`-subspaces. -/
private lemma exists_not_mem_biUnion_proper_subspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (Submodule ℂ V)) (hprop : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun W hW => by simp at hW⟩
  | @insert W₀ S hW₀ ih =>
    obtain ⟨v, hv⟩ := ih (fun W hW => hprop W (Finset.mem_insert_of_mem hW))
    by_cases hv0 : v ∉ W₀
    · exact ⟨v, fun W hW => by
        rcases Finset.mem_insert.mp hW with rfl | hWS
        · exact hv0
        · exact hv W hWS⟩
    · push Not at hv0
      have hne : W₀ ≠ ⊤ := hprop W₀ (Finset.mem_insert_self _ _)
      have hex_w : ∃ w : V, w ∉ W₀ := by
        by_contra hall
        push Not at hall
        exact hne (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨w, hw0⟩ := hex_w
      have hatmost : ∀ W ∈ S, Set.Subsingleton { c : ℂ | v + c • w ∈ W } := by
        intro W hWS c₁ hc₁ c₂ hc₂
        by_contra hne_c
        have hsub : (c₁ - c₂) • w ∈ W := by
          have := W.sub_mem hc₁ hc₂
          simpa [sub_smul] using this
        have hwW : w ∈ W := by
          have := W.smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_c), one_smul] at this
        have hvW : v ∈ W := by
          have := W.sub_mem hc₁ (W.smul_mem c₁ hwW)
          simpa using this
        exact hv W hWS hvW
      have hbad_fin : ({(0 : ℂ)} ∪ ⋃ W ∈ S, { c : ℂ | v + c • w ∈ W }).Finite :=
        (Set.finite_singleton 0).union (S.finite_toSet.biUnion fun W hW => (hatmost W hW).finite)
      haveI : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
      obtain ⟨c, _, hc_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      have hc0 : c ≠ 0 := fun h => hc_not (Or.inl h)
      refine ⟨v + c • w, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hWS
      · intro hmem
        have hcw : c • w ∈ W := by
          have := W.sub_mem hmem hv0; simpa using this
        have hwW : w ∈ W := by
          have := W.smul_mem c⁻¹ hcw
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        exact hw0 hwW
      · intro hmem
        exact hc_not (Or.inr (Set.mem_biUnion hWS hmem))

/-- Linear evaluation map `(Fin k → ℂ) →ₗ[ℂ] Frac(ℂ[X₁,…,X_k] ⧸ P)`. -/
noncomputable def evalLinForm {k : ℕ} (P : Ideal (MvPolynomial (Fin k) ℂ)) [P.IsPrime] :
    (Fin k → ℂ) →ₗ[ℂ] FractionRing (MvPolynomial (Fin k) ℂ ⧸ P) where
  toFun v := algebraMap (MvPolynomial (Fin k) ℂ ⧸ P) (FractionRing (MvPolynomial (Fin k) ℂ ⧸ P))
    (Ideal.Quotient.mk P (∑ i : Fin k, MvPolynomial.C (v i) * MvPolynomial.X i))
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
      ← Finset.mul_sum, map_sum]
    rw [Algebra.smul_def]
    rfl

private lemma badSub_ne_top {k d m : ℕ} (hmd : m < d)
    (P : Ideal (MvPolynomial (Fin k) ℂ)) [P.IsPrime]
    (hdim : ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ P) = ((d : ℕ∞) : WithBot ℕ∞))
    (L : Fin m → (Fin k → ℂ)) :
    let K_P := FractionRing (MvPolynomial (Fin k) ℂ ⧸ P)
    let E_P : Subalgebra ℂ K_P := Algebra.adjoin ℂ (Set.range fun j : Fin m => evalLinForm P (L j))
    ((Subalgebra.algebraicClosure E_P K_P).toSubmodule.restrictScalars ℂ).comap (evalLinForm P) ≠ ⊤ := by
  intro K_P E_P htop
  let toK : (MvPolynomial (Fin k) ℂ ⧸ P) →+* K_P := algebraMap _ _
  have hX_alg : ∀ i : Fin k, toK (Ideal.Quotient.mk P (MvPolynomial.X i)) ∈
      Subalgebra.algebraicClosure E_P K_P := by
    intro i
    have hmem_top : Pi.single i (1 : ℂ) ∈
        ((Subalgebra.algebraicClosure E_P K_P).toSubmodule.restrictScalars ℂ).comap (evalLinForm P) :=
      htop.symm ▸ Submodule.mem_top
    have hmem : evalLinForm P (Pi.single i 1) ∈ Subalgebra.algebraicClosure E_P K_P :=
      Submodule.mem_comap.mp hmem_top
    have heval_single : evalLinForm P (Pi.single i 1) =
        toK (Ideal.Quotient.mk P (MvPolynomial.X i)) := by
      have hsum : (∑ r : Fin k, MvPolynomial.C ((Pi.single i (1 : ℂ)) r) * MvPolynomial.X r) =
          MvPolynomial.X i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hne; simp [Pi.single_apply, hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      change toK (Ideal.Quotient.mk P _) = _
      rw [hsum]
    rwa [← heval_single]
  have hquot_alg : ∀ q : MvPolynomial (Fin k) ℂ ⧸ P,
      toK q ∈ Subalgebra.algebraicClosure E_P K_P := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : toK (Ideal.Quotient.mk P (MvPolynomial.C c)) = algebraMap E_P K_P (algebraMap ℂ E_P c) := rfl
      rw [hc]
      exact (Subalgebra.algebraicClosure E_P K_P).algebraMap_mem _
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact (Subalgebra.algebraicClosure E_P K_P).add_mem h₁ h₂
    | mul_X p₁ i h₁ =>
      rw [map_mul, map_mul]
      exact (Subalgebra.algebraicClosure E_P K_P).mul_mem h₁ (hX_alg i)
  haveI : Algebra.IsAlgebraic E_P K_P := by
    rw [Algebra.isAlgebraic_def]
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℂ ⧸ P) z
    have ha := hquot_alg a
    have hb_alg : IsAlgebraic E_P (toK b) := by
      have := hquot_alg b; rwa [Subalgebra.mem_algebraicClosure] at this
    have hb_ne : toK b ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hb (IsFractionRing.injective (MvPolynomial (Fin k) ℂ ⧸ P) K_P (by simpa [toK] using h0))
    have hbinv : (toK b)⁻¹ ∈ Subalgebra.algebraicClosure E_P K_P := by
      rw [Subalgebra.mem_algebraicClosure]; exact isAlgebraic_inv_of_isAlgebraic E_P hb_ne hb_alg
    have hmul := (Subalgebra.algebraicClosure E_P K_P).mul_mem ha hbinv
    rw [Subalgebra.mem_algebraicClosure] at hmul
    simpa [div_eq_mul_inv, toK] using hmul
  have htr_le : Algebra.trdeg ℂ K_P ≤ (m : Cardinal) := by
    have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := ℂ) (A := K_P)
      (s := Set.range fun j : Fin m => evalLinForm P (L j))
    calc Algebra.trdeg ℂ K_P
        ≤ Cardinal.mk (Set.range fun j : Fin m => evalLinForm P (L j)) := h1
      _ ≤ Cardinal.mk (Fin m) := Cardinal.mk_range_le
      _ = (m : Cardinal) := by simp
  have htr_eq : Algebra.trdeg ℂ K_P = (d : Cardinal) :=
    trdeg_eq_ringKrullDim_of_fg_domain hdim
  rw [htr_eq] at htr_le
  have hdm : d ≤ m := by exact_mod_cast htr_le
  omega

private lemma algebraicIndependent_snoc_of_not_isAlgebraic {K : Type*} [Field K] [Algebra ℂ K]
    {m : ℕ} {x : Fin m → K} {y : K} (hx : AlgebraicIndependent ℂ x)
    (hy : ¬ IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) y) :
    AlgebraicIndependent ℂ (Fin.snoc (α := fun _ => K) x y) := by
  let x' : Fin (m + 1) → K := Fin.snoc (α := fun _ => K) x y
  let E : Subalgebra ℂ K := Algebra.adjoin ℂ (Set.range x)
  rw [algebraicIndependent_iff_injective_aeval]
  intro p₁ p₂ hp
  suffices hker : ∀ p : MvPolynomial (Fin (m + 1)) ℂ, MvPolynomial.aeval x' p = 0 → p = 0 by
    exact sub_eq_zero.mp (hker (p₁ - p₂) (by rw [map_sub, hp, sub_self]))
  intro p hp0
  let eFin : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun i => Fin.lastCases 0 Fin.succ i
      invFun := fun i => Fin.cases (Fin.last m) Fin.castSucc i
      left_inv := fun i => by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  let q : Polynomial (MvPolynomial (Fin m) ℂ) :=
    MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.rename eFin p)
  let φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] E :=
    MvPolynomial.aeval fun j => ⟨x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let qE : Polynomial E := q.map φ.toRingHom
  have hqE_eval : Polynomial.aeval y qE = MvPolynomial.aeval x' p := by
    have hcomp :
        ((Polynomial.aeval y).restrictScalars ℂ).comp
          ((Polynomial.mapAlgHom φ).comp
            ((MvPolynomial.finSuccEquiv ℂ m).toAlgHom.comp
              (MvPolynomial.rename eFin : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ))) =
        MvPolynomial.aeval x' := by
      refine MvPolynomial.algHom_ext fun i => ?_
      dsimp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom]
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [eFin, x', MvPolynomial.finSuccEquiv_X_zero]
      · simp [eFin, x', MvPolynomial.finSuccEquiv_X_succ, φ]
    exact congrArg (fun f : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] K => f p) hcomp
  rw [hp0] at hqE_eval
  have hqE0 : qE = 0 := by
    by_contra hne
    exact hy ⟨qE, hne, hqE_eval⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply (algebraicIndependent_iff_injective_aeval.mp hx)
    have hval : ∀ c : MvPolynomial (Fin m) ℂ, (φ c : K) = MvPolynomial.aeval x c := fun c => by
      induction c using MvPolynomial.induction_on with
      | C α => simp [φ]
      | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X p₁ i h₁ => simp [φ, h₁]
    rw [← hval a, ← hval b, hab]
  have hq0 : q = 0 := by
    refine Polynomial.ext fun n => ?_
    apply hφ_inj
    have hn := congrArg (fun f : Polynomial E => f.coeff n) hqE0
    simpa [qE, Polynomial.coeff_map] using hn
  have hren0 : MvPolynomial.rename eFin p = 0 :=
    (MvPolynomial.finSuccEquiv ℂ m).injective (by simpa [q] using hq0)
  exact MvPolynomial.rename_injective eFin eFin.injective (by simpa using hren0)

/-- Simultaneous generic linear forms: given finitely many prime ideals `P ∈ Q` of `ℂ[X_1, …, X_k]`
all of Krull dimension `d ≤ k`, there exist `d` linearly independent linear forms `L_1, …, L_d`
whose images form a transcendence basis of `Frac(ℂ[X] ⧸ P)` over `ℂ` for EVERY `P ∈ Q`. -/
lemma exists_generic_linear_forms {k d : ℕ} (hd : d ≤ k)
    (Q : Finset (Ideal (MvPolynomial (Fin k) ℂ)))
    (hprime : ∀ P ∈ Q, P.IsPrime)
    (hdim : ∀ P ∈ Q, ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ P) = ((d : ℕ∞) : WithBot ℕ∞)) :
    ∃ L : Fin d → (Fin k → ℂ),
      LinearIndependent ℂ L ∧
      ∀ (P : Ideal (MvPolynomial (Fin k) ℂ)) (hP : P ∈ Q),
        letI : P.IsPrime := hprime P hP
        IsTranscendenceBasis ℂ (fun j : Fin d => evalLinForm P (L j)) := by
  classical
  have hstep : ∀ m ≤ d, ∃ L : Fin m → (Fin k → ℂ),
      LinearIndependent ℂ L ∧
      ∀ (P : Ideal (MvPolynomial (Fin k) ℂ)) (hP : P ∈ Q),
        letI : P.IsPrime := hprime P hP
        AlgebraicIndependent ℂ (fun j : Fin m => evalLinForm P (L j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, linearIndependent_empty_type, fun P hP => ?_⟩
      letI : P.IsPrime := hprime P hP
      exact algebraicIndependent_empty_type
    | succ m ih =>
      intro hm
      obtain ⟨L, hL_li, hL_ind⟩ := ih (by omega)
      let W_span : Submodule ℂ (Fin k → ℂ) := Submodule.span ℂ (Set.range L)
      have hW_span_ne : W_span ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank ℂ W_span = k := by
          rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
        have h2 : Module.finrank ℂ W_span = m := by
          have := Module.finrank_eq_card_basis (Module.Basis.span hL_li)
          simpa [W_span, Fintype.card_fin] using this
        omega
      let badSub : Ideal (MvPolynomial (Fin k) ℂ) → Submodule ℂ (Fin k → ℂ) := fun P =>
        if hP : P ∈ Q then
          letI : P.IsPrime := hprime P hP
          let K_P := FractionRing (MvPolynomial (Fin k) ℂ ⧸ P)
          let E_P : Subalgebra ℂ K_P := Algebra.adjoin ℂ (Set.range fun j : Fin m => evalLinForm P (L j))
          ((Subalgebra.algebraicClosure E_P K_P).toSubmodule.restrictScalars ℂ).comap (evalLinForm P)
        else ⊥
      let badFinset : Finset (Submodule ℂ (Fin k → ℂ)) := insert W_span (Q.image badSub)
      have hbad_prop : ∀ W ∈ badFinset, W ≠ ⊤ := by
        intro W hW
        rcases Finset.mem_insert.mp hW with rfl | himg
        · exact hW_span_ne
        · rcases Finset.mem_image.mp himg with ⟨P, hP, rfl⟩
          dsimp only [badSub]; rw [dif_pos hP]
          letI : P.IsPrime := hprime P hP
          exact badSub_ne_top (by omega) P (hdim P hP) L
      obtain ⟨v, hv_not⟩ := exists_not_mem_biUnion_proper_subspaces badFinset hbad_prop
      have hv_not_span : v ∉ W_span := hv_not W_span (Finset.mem_insert_self _ _)
      let L' : Fin (m + 1) → (Fin k → ℂ) := Fin.snoc L v
      have hL'_li : LinearIndependent ℂ L' := by
        rw [Fintype.linearIndependent_iff] at hL_li ⊢
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [L', Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hclast : c (Fin.last m) = 0 := by
          by_contra hne
          have hv_mem : v ∈ W_span := by
            have h1 : c (Fin.last m) • v = -(∑ i : Fin m, c i.castSucc • L i) :=
              eq_neg_of_add_eq_zero_right hc
            have h2 : v = -(c (Fin.last m))⁻¹ • ∑ i : Fin m, c i.castSucc • L i := by
              calc v = (c (Fin.last m))⁻¹ • (c (Fin.last m) • v) := by
                    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                _ = (c (Fin.last m))⁻¹ • -(∑ i : Fin m, c i.castSucc • L i) := by rw [h1]
                _ = -(c (Fin.last m))⁻¹ • ∑ i : Fin m, c i.castSucc • L i := by rw [smul_neg, neg_smul]
            rw [h2]
            exact W_span.smul_mem _ (W_span.sum_mem fun i _ => W_span.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
          exact hv_not_span hv_mem
        rw [hclast, zero_smul, add_zero] at hc
        intro j
        refine Fin.lastCases hclast (fun i => hL_li (fun i => c i.castSucc) hc i) j
      refine ⟨L', hL'_li, fun P hP => ?_⟩
      letI : P.IsPrime := hprime P hP
      have hv_not_P : v ∉ badSub P :=
        hv_not (badSub P) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem badSub hP))
      dsimp only [badSub] at hv_not_P
      rw [dif_pos hP] at hv_not_P
      have hnot_alg : ¬ IsAlgebraic (Algebra.adjoin ℂ (Set.range fun j : Fin m => evalLinForm P (L j)))
          (evalLinForm P v) := by
        intro halg
        apply hv_not_P
        rw [Submodule.mem_comap]
        change evalLinForm P v ∈ Subalgebra.algebraicClosure _ _
        rw [Subalgebra.mem_algebraicClosure]
        exact halg
      have hsnoc_eq : (fun j : Fin (m + 1) => evalLinForm P (L' j)) =
          Fin.snoc (α := fun _ => FractionRing (MvPolynomial (Fin k) ℂ ⧸ P))
            (fun j : Fin m => evalLinForm P (L j)) (evalLinForm P v) := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [L']
      rw [hsnoc_eq]
      exact algebraicIndependent_snoc_of_not_isAlgebraic (hL_ind P hP) hnot_alg
  obtain ⟨L, hL_li, hL_ind⟩ := hstep d le_rfl
  refine ⟨L, hL_li, fun P hP => ?_⟩
  letI : P.IsPrime := hprime P hP
  have htr : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin k) ℂ ⧸ P)) = (d : Cardinal) :=
    trdeg_eq_ringKrullDim_of_fg_domain (hdim P hP)
  refine AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite (hL_ind P hP) ?_
  rw [htr, Cardinal.mk_fintype, Fintype.card_fin]

/-- Semilinear equivalence along a ring equivalence preserves `Module.length`. -/
lemma length_eq_of_semilinearEquiv {R₁ R₂ M₁ M₂ : Type*}
    [CommRing R₁] [CommRing R₂] [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (eM : M₁ ≃+ M₂) (hsmul : ∀ r x, eM (r • x) = eR r • eM x) :
    Module.length R₁ M₁ = Module.length R₂ M₂ := by
  have hsmul_symm : ∀ r y, eM.symm (r • y) = eR.symm r • eM.symm y := fun r y => by
    apply eM.injective
    rw [eM.apply_symm_apply, hsmul, eR.apply_symm_apply, eM.apply_symm_apply]
  let iso : Submodule R₁ M₁ ≃o Submodule R₂ M₂ :=
    { toFun := fun N =>
        { carrier := eM '' (N : Set M₁)
          add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, N.add_mem hx hy, map_add eM x y⟩
          zero_mem' := ⟨0, N.zero_mem, map_zero eM⟩
          smul_mem' := by
            rintro r _ ⟨x, hx, rfl⟩
            exact ⟨eR.symm r • x, N.smul_mem _ hx, by rw [hsmul, eR.apply_symm_apply]⟩ }
      invFun := fun N =>
        { carrier := eM.symm '' (N : Set M₂)
          add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, N.add_mem hx hy, map_add eM.symm x y⟩
          zero_mem' := ⟨0, N.zero_mem, map_zero eM.symm⟩
          smul_mem' := by
            rintro r _ ⟨x, hx, rfl⟩
            exact ⟨eR r • x, N.smul_mem _ hx, by rw [hsmul_symm, eR.symm_apply_apply]⟩ }
      left_inv := fun N => by
        ext x; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨eM x, ⟨x, hx, rfl⟩, eM.symm_apply_apply x⟩
      right_inv := fun N => by
        ext y; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
        · intro hy; exact ⟨eM.symm y, ⟨y, hy, rfl⟩, eM.apply_symm_apply y⟩
      map_rel_iff' := fun {N₁ N₂} => by
        constructor
        · intro h x hx
          have hx' : eM x ∈ eM '' (N₂ : Set M₁) := h ⟨x, hx, rfl⟩
          rcases hx' with ⟨y, hy, hxy⟩
          rwa [eM.injective hxy] at hy
        · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩ }
  rw [← WithBot.coe_inj, Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso iso

/-- Ring structure identification: `LocalizedModule M (R ⧸ I)` has the same `Localization M`-module
length as `Localization (M.map (Ideal.Quotient.mk I))` (viewed as a `Localization M`-algebra). -/
lemma length_localizedModule_quotient_eq_localization {R : Type*} [CommRing R]
    (I : Ideal R) (M : Submonoid R) :
    let B := Localization (M.map (Ideal.Quotient.mk I))
    let alg : Localization M →+* B :=
      IsLocalization.lift (M := M) (g := (algebraMap (R ⧸ I) B).comp (Ideal.Quotient.mk I)) (fun m =>
        IsLocalization.map_units (M := M.map (Ideal.Quotient.mk I)) B
          ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩)
    letI : Algebra (Localization M) B := alg.toAlgebra
    Module.length (Localization M) (LocalizedModule M (R ⧸ I)) = Module.length (Localization M) B := by
  intro B alg
  letI : Algebra (Localization M) B := alg.toAlgebra
  have halg_eq : ∀ r : R, alg (algebraMap R (Localization M) r) =
      algebraMap (R ⧸ I) B (Ideal.Quotient.mk I r) := fun r => IsLocalization.lift_eq _ r
  let mkU (m : M) : Bˣ :=
    (IsLocalization.map_units (M := M.map (Ideal.Quotient.mk I)) B
      ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩).unit
  have hmkU_val : ∀ m : M, (mkU m : B) = algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m.1) := fun m =>
    (IsLocalization.map_units (M := M.map (Ideal.Quotient.mk I)) B
      ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩).unit_spec
  let fwdFun : LocalizedModule M (R ⧸ I) → B := fun a =>
    a.liftOn (fun xm => ((mkU xm.2)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B xm.1) (by
      rintro ⟨x₁, m₁⟩ ⟨x₂, m₂⟩ h
      rcases h with ⟨u, hu⟩
      have hmul : (algebraMap (R ⧸ I) B (Ideal.Quotient.mk I u.1)) *
          (algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₂.1) * algebraMap (R ⧸ I) B x₁) =
          (algebraMap (R ⧸ I) B (Ideal.Quotient.mk I u.1)) *
          (algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₁.1) * algebraMap (R ⧸ I) B x₂) := by
        simp only [← map_mul]
        exact congrArg (algebraMap (R ⧸ I) B) hu
      have h12 : algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₂.1) * algebraMap (R ⧸ I) B x₁ =
          algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₁.1) * algebraMap (R ⧸ I) B x₂ :=
        (mkU u).isUnit.mul_left_cancel (by rwa [hmkU_val u])
      have : (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₁)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₁) =
          (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₂)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₂) := by
        calc (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₁)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₁)
            = (mkU m₂ : B) * (((mkU m₁ : B) * ((mkU m₁)⁻¹ : Bˣ)) * algebraMap (R ⧸ I) B x₁) := by ring
          _ = (mkU m₂ : B) * algebraMap (R ⧸ I) B x₁ := by simp
          _ = (mkU m₁ : B) * algebraMap (R ⧸ I) B x₂ := by rw [hmkU_val m₂, hmkU_val m₁]; exact h12
          _ = (mkU m₁ : B) * (((mkU m₂ : B) * ((mkU m₂)⁻¹ : Bˣ)) * algebraMap (R ⧸ I) B x₂) := by simp
          _ = (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₂)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₂) := by ring
      exact ((mkU m₁).isUnit.mul (mkU m₂).isUnit).mul_left_cancel this)
  have hfwd_mk : ∀ (x : R ⧸ I) (m : M), fwdFun (LocalizedModule.mk x m) =
      ((mkU m)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x := fun x m => LocalizedModule.liftOn_mk _ _ m
  let fwd : LocalizedModule M (R ⧸ I) →ₗ[Localization M] B :=
    { toFun := fwdFun
      map_add' := fun a b => by
        induction a using LocalizedModule.induction_on with
        | h x₁ m₁ =>
          induction b using LocalizedModule.induction_on with
          | h x₂ m₂ =>
            rw [LocalizedModule.mk_add_mk, hfwd_mk, hfwd_mk, hfwd_mk]
            have hu12 : (mkU (m₁ * m₂) : B) = (mkU m₁ : B) * (mkU m₂ : B) := by
              rw [hmkU_val, hmkU_val, hmkU_val, Submonoid.coe_mul, map_mul, map_mul]
            apply (mkU (m₁ * m₂)).isUnit.mul_left_cancel
            rw [← mul_assoc, Units.mul_inv, one_mul, map_add, mul_add]
            change algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₂.1 * x₁) +
                algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₁.1 * x₂) = _
            rw [map_mul, map_mul, hu12, ← hmkU_val m₂, ← hmkU_val m₁]
            have e1 : (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₁)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₁) =
                (mkU m₂ : B) * algebraMap (R ⧸ I) B x₁ := by
              calc (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₁)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₁)
                  = (mkU m₂ : B) * (((mkU m₁ : B) * ((mkU m₁)⁻¹ : Bˣ)) * algebraMap (R ⧸ I) B x₁) := by ring
                _ = (mkU m₂ : B) * algebraMap (R ⧸ I) B x₁ := by simp
            have e2 : (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₂)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₂) =
                (mkU m₁ : B) * algebraMap (R ⧸ I) B x₂ := by
              calc (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₂)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₂)
                  = (mkU m₁ : B) * (((mkU m₂ : B) * ((mkU m₂)⁻¹ : Bˣ)) * algebraMap (R ⧸ I) B x₂) := by ring
                _ = (mkU m₁ : B) * algebraMap (R ⧸ I) B x₂ := by simp
            rw [e1, e2]
      map_smul' := fun s a => by
        induction s using Localization.induction_on with
        | H rm =>
          rcases rm with ⟨r, m₁⟩
          induction a using LocalizedModule.induction_on with
          | h x m₂ =>
            have hsmul : Localization.mk r m₁ • LocalizedModule.mk x m₂ =
                LocalizedModule.mk (r • x) (m₁ * m₂) := LocalizedModule.mk_smul_mk r x m₁ m₂
            rw [hsmul, hfwd_mk, RingHom.id_apply, hfwd_mk]
            change _ = alg (Localization.mk r m₁) * _
            have hu12 : (mkU (m₁ * m₂) : B) = (mkU m₁ : B) * (mkU m₂ : B) := by
              rw [hmkU_val, hmkU_val, hmkU_val, Submonoid.coe_mul, map_mul, map_mul]
            have halg_mk : alg (Localization.mk r m₁) * (mkU m₁ : B) =
                algebraMap (R ⧸ I) B (Ideal.Quotient.mk I r) := by
              rw [hmkU_val m₁, ← halg_eq m₁.1, ← map_mul]
              have hmk : Localization.mk r m₁ * algebraMap R (Localization M) m₁.1 =
                  algebraMap R (Localization M) r := by
                rw [mul_comm, Localization.mk_eq_mk']
                exact IsLocalization.mk'_spec' (Localization M) r m₁
              rw [hmk, halg_eq]
            apply (mkU (m₁ * m₂)).isUnit.mul_left_cancel
            rw [← mul_assoc, Units.mul_inv, one_mul, hu12]
            change algebraMap (R ⧸ I) B (Ideal.Quotient.mk I r * x) = _
            rw [map_mul]
            calc algebraMap (R ⧸ I) B (Ideal.Quotient.mk I r) * algebraMap (R ⧸ I) B x
                = (alg (Localization.mk r m₁) * (mkU m₁ : B)) *
                    (((mkU m₂ : B) * ((mkU m₂)⁻¹ : Bˣ)) * algebraMap (R ⧸ I) B x) := by rw [halg_mk]; simp
              _ = (mkU m₁ : B) * (mkU m₂ : B) * (alg (Localization.mk r m₁) * (((mkU m₂)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x)) := by ring }
  have hbij : Function.Bijective fwd := by
    constructor
    · intro a b hab
      induction a using LocalizedModule.induction_on with
      | h x₁ m₁ =>
        induction b using LocalizedModule.induction_on with
        | h x₂ m₂ =>
          change fwdFun (LocalizedModule.mk x₁ m₁) = fwdFun (LocalizedModule.mk x₂ m₂) at hab
          rw [hfwd_mk, hfwd_mk] at hab
          have heqB : algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₂.1 * x₁) =
              algebraMap (R ⧸ I) B (Ideal.Quotient.mk I m₁.1 * x₂) := by
            rw [map_mul, map_mul, ← hmkU_val m₁, ← hmkU_val m₂]
            have hmul := congrArg (fun z => (mkU m₁ : B) * (mkU m₂ : B) * z) hab
            have e1 : (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₁)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₁) =
                (mkU m₂ : B) * algebraMap (R ⧸ I) B x₁ := by
              calc (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₁)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₁)
                  = (mkU m₂ : B) * (((mkU m₁ : B) * ((mkU m₁)⁻¹ : Bˣ)) * algebraMap (R ⧸ I) B x₁) := by ring
                _ = (mkU m₂ : B) * algebraMap (R ⧸ I) B x₁ := by simp
            have e2 : (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₂)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₂) =
                (mkU m₁ : B) * algebraMap (R ⧸ I) B x₂ := by
              calc (mkU m₁ : B) * (mkU m₂ : B) * (((mkU m₂)⁻¹ : Bˣ) * algebraMap (R ⧸ I) B x₂)
                  = (mkU m₁ : B) * (((mkU m₂ : B) * ((mkU m₂)⁻¹ : Bˣ)) * algebraMap (R ⧸ I) B x₂) := by ring
                _ = (mkU m₁ : B) * algebraMap (R ⧸ I) B x₂ := by simp
            rwa [e1, e2] at hmul
          obtain ⟨⟨_, ⟨u, hu, rfl⟩⟩, hu_eq⟩ :=
            (IsLocalization.eq_iff_exists (M.map (Ideal.Quotient.mk I)) B).mp heqB
          rw [LocalizedModule.mk_eq]
          exact ⟨⟨u, hu⟩, hu_eq⟩
    · intro b
      obtain ⟨⟨x, ⟨_, ⟨m, hm, rfl⟩⟩⟩, hbm⟩ := IsLocalization.surj (M.map (Ideal.Quotient.mk I)) b
      refine ⟨LocalizedModule.mk x ⟨m, hm⟩, ?_⟩
      change fwdFun (LocalizedModule.mk x ⟨m, hm⟩) = b
      rw [hfwd_mk]
      apply (mkU ⟨m, hm⟩).isUnit.mul_left_cancel
      rw [← mul_assoc, Units.mul_inv, one_mul, hmkU_val, mul_comm]
      exact hbm.symm
  exact (LinearEquiv.ofBijective fwd hbij).length_eq

/-- Localizing `R` at a submonoid `M` disjoint from a prime `Q ≥ I` preserves minimality of `Q`
over `I` and the localized module length at `Q`. -/
lemma length_eq_of_isLocalization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (I Q : Ideal R) [Q.IsPrime]
    (hdisj : Disjoint (M : Set R) (Q : Set R)) :
    let I_S : Ideal S := I.map (algebraMap R S)
    let Q_S : Ideal S := Q.map (algebraMap R S)
    Q_S.IsPrime ∧
    Q_S.comap (algebraMap R S) = Q ∧
    (Q ∈ I.minimalPrimes → Q_S ∈ I_S.minimalPrimes) ∧
    (letI : Q_S.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S Q inferInstance hdisj
     Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (R ⧸ I)) =
       Module.length (Localization.AtPrime Q_S) (LocalizedModule Q_S.primeCompl (S ⧸ I_S))) := by
  intro I_S Q_S
  have hQS_prime : Q_S.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M S Q inferInstance hdisj
  have hcomap_Q : Q_S.comap (algebraMap R S) = Q := by
    refine le_antisymm ?_ Ideal.le_comap_map
    intro x hx
    change algebraMap R S x ∈ Q_S at hx
    have hex : ∀ z ∈ Q_S, ∃ (m : M) (b : R), b ∈ Q ∧ z * algebraMap R S m.1 = algebraMap R S b := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨b, hb, rfl⟩; exact ⟨⟨1, M.one_mem⟩, b, hb, by simp⟩
      · exact ⟨⟨1, M.one_mem⟩, 0, Q.zero_mem, by simp⟩
      · rintro z₁ z₂ _ _ ⟨m₁, b₁, hb₁, h₁⟩ ⟨m₂, b₂, hb₂, h₂⟩
        refine ⟨m₁ * m₂, b₁ * m₂.1 + b₂ * m₁.1,
          Q.add_mem (Q.mul_mem_right _ hb₁) (Q.mul_mem_right _ hb₂), ?_⟩
        simp only [Submonoid.coe_mul, map_mul, map_add, add_mul]
        calc z₁ * (algebraMap R S m₁.1 * algebraMap R S m₂.1) +
              z₂ * (algebraMap R S m₁.1 * algebraMap R S m₂.1)
            = (z₁ * algebraMap R S m₁.1) * algebraMap R S m₂.1 +
              (z₂ * algebraMap R S m₂.1) * algebraMap R S m₁.1 := by ring
          _ = algebraMap R S b₁ * algebraMap R S m₂.1 +
              algebraMap R S b₂ * algebraMap R S m₁.1 := by rw [h₁, h₂]
      · rintro s z _ ⟨m₁, b₁, hb₁, h₁⟩
        obtain ⟨⟨r', m'⟩, hsm⟩ := IsLocalization.surj M s
        refine ⟨m' * m₁, r' * b₁, Q.mul_mem_left _ hb₁, ?_⟩
        change (s * z) * algebraMap R S (m'.1 * m₁.1) = algebraMap R S (r' * b₁)
        rw [map_mul, map_mul]
        calc s * z * (algebraMap R S m'.1 * algebraMap R S m₁.1)
            = (s * algebraMap R S m'.1) * (z * algebraMap R S m₁.1) := by ring
          _ = algebraMap R S r' * algebraMap R S b₁ := by rw [hsm, h₁]
    obtain ⟨m, b, hb, hbm⟩ := hex _ hx
    have hbm' : algebraMap R S (x * m.1) = algebraMap R S b := by rw [map_mul]; exact hbm
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M S).mp hbm'
    have hmemQ : u.1 * (x * m.1) ∈ Q := by rw [hu]; exact Q.mul_mem_left _ hb
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmemQ with huQ | hxmQ
    · exact absurd huQ (Set.disjoint_left.mp hdisj u.2)
    · rcases Ideal.IsPrime.mem_or_mem inferInstance hxmQ with hxQ | hmQ
      · exact hxQ
      · exact absurd hmQ (Set.disjoint_left.mp hdisj m.2)
  have hmin_imp : Q ∈ I.minimalPrimes → Q_S ∈ I_S.minimalPrimes := by
    intro hQ_min
    refine ⟨⟨hQS_prime, Ideal.map_mono hQ_min.1.2⟩, ?_⟩
    rintro P' ⟨hP'_prime, hP'_ge⟩ hP'_le
    have hP'_comap_prime : (P'.comap (algebraMap R S)).IsPrime := Ideal.IsPrime.comap _
    have hP'_comap_ge : I ≤ P'.comap (algebraMap R S) :=
      le_trans Ideal.le_comap_map (Ideal.comap_mono hP'_ge)
    have hP'_comap_le : P'.comap (algebraMap R S) ≤ Q := by
      rw [← hcomap_Q]; exact Ideal.comap_mono hP'_le
    have hQ_le_comap : Q ≤ P'.comap (algebraMap R S) :=
      hQ_min.2 ⟨hP'_comap_prime, hP'_comap_ge⟩ hP'_comap_le
    rw [← Ideal.map_le_iff_le_comap] at hQ_le_comap
    exact hQ_le_comap
  refine ⟨hQS_prime, hcomap_Q, hmin_imp, ?_⟩
  letI : Q_S.IsPrime := hQS_prime
  -- Build ring equiv `eR : Localization.AtPrime Q ≃+* Localization.AtPrime Q_S`
  have hM_le_Qc : ∀ m : M, m.1 ∈ Q.primeCompl := fun m => Set.disjoint_left.mp hdisj m.2
  let toAtQ_S : S →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := M) (g := algebraMap R (Localization.AtPrime Q)) fun m =>
      IsLocalization.map_units (Localization.AtPrime Q) ⟨m.1, hM_le_Qc m⟩
  have htoAtQ_S : ∀ r : R, toAtQ_S (algebraMap R S r) = algebraMap R (Localization.AtPrime Q) r :=
    fun r => IsLocalization.lift_eq _ r
  let eR_fwd : Localization.AtPrime Q →+* Localization.AtPrime Q_S :=
    IsLocalization.lift (M := Q.primeCompl)
      (g := (algebraMap S (Localization.AtPrime Q_S)).comp (algebraMap R S)) fun r => by
        change IsUnit (algebraMap S (Localization.AtPrime Q_S) (algebraMap R S r.1))
        refine IsLocalization.map_units (M := Q_S.primeCompl) (Localization.AtPrime Q_S)
          ⟨algebraMap R S r.1, ?_⟩
        intro hmem
        have hrQ : r.1 ∈ Q_S.comap (algebraMap R S) := hmem
        rw [hcomap_Q] at hrQ
        exact r.2 hrQ
  let eR_bwd : Localization.AtPrime Q_S →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := Q_S.primeCompl) (g := toAtQ_S) fun s => by
      obtain ⟨⟨r, m⟩, hsm⟩ := IsLocalization.surj M s.1
      have hr : r ∈ Q.primeCompl := by
        intro hrQ
        have hsmQ : s.1 * algebraMap R S m.1 ∈ Q_S := by
          rw [hsm]; exact Ideal.mem_map_of_mem _ hrQ
        rcases hQS_prime.mem_or_mem hsmQ with hsQ | hmQ
        · exact s.2 hsQ
        · exact hM_le_Qc m (by rw [← hcomap_Q]; exact hmQ)
      have hmul_unit : IsUnit (toAtQ_S s.1 * toAtQ_S (algebraMap R S m.1)) := by
        rw [← map_mul, hsm, htoAtQ_S]
        exact IsLocalization.map_units (M := Q.primeCompl) (Localization.AtPrime Q) ⟨r, hr⟩
      exact isUnit_of_mul_isUnit_left hmul_unit
  let eR : Localization.AtPrime Q ≃+* Localization.AtPrime Q_S :=
    ringEquivOfHomInv eR_fwd eR_bwd
      (by
        refine IsLocalization.ringHom_ext Q_S.primeCompl ?_
        refine IsLocalization.ringHom_ext M ?_
        refine RingHom.ext fun r => ?_
        change eR_fwd (eR_bwd (algebraMap S (Localization.AtPrime Q_S) (algebraMap R S r))) = _
        rw [IsLocalization.lift_eq, htoAtQ_S, IsLocalization.lift_eq]
        rfl)
      (by
        refine IsLocalization.ringHom_ext Q.primeCompl ?_
        refine RingHom.ext fun r => ?_
        change eR_bwd (eR_fwd (algebraMap R (Localization.AtPrime Q) r)) =
          algebraMap R (Localization.AtPrime Q) r
        rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, htoAtQ_S])
  rw [length_localizedModule_quotient_eq_localization I Q.primeCompl,
    length_localizedModule_quotient_eq_localization I_S Q_S.primeCompl]
  let B₁ := Localization (Q.primeCompl.map (Ideal.Quotient.mk I))
  let B₂ := Localization (Q_S.primeCompl.map (Ideal.Quotient.mk I_S))
  let alg₁ : Localization.AtPrime Q →+* B₁ :=
    IsLocalization.lift (M := Q.primeCompl) (g := (algebraMap (R ⧸ I) B₁).comp (Ideal.Quotient.mk I)) fun m =>
      IsLocalization.map_units (M := Q.primeCompl.map (Ideal.Quotient.mk I)) B₁
        ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩
  let alg₂ : Localization.AtPrime Q_S →+* B₂ :=
    IsLocalization.lift (M := Q_S.primeCompl) (g := (algebraMap (S ⧸ I_S) B₂).comp (Ideal.Quotient.mk I_S)) fun m =>
      IsLocalization.map_units (M := Q_S.primeCompl.map (Ideal.Quotient.mk I_S)) B₂
        ⟨Ideal.Quotient.mk I_S m.1, ⟨m.1, m.2, rfl⟩⟩
  letI : Algebra (Localization.AtPrime Q) B₁ := alg₁.toAlgebra
  letI : Algebra (Localization.AtPrime Q_S) B₂ := alg₂.toAlgebra
  let fR_B2 : R →+* B₂ := ((algebraMap (S ⧸ I_S) B₂).comp (Ideal.Quotient.mk I_S)).comp (algebraMap R S)
  let fQ_B2 : (R ⧸ I) →+* B₂ :=
    Ideal.Quotient.lift I fR_B2 (fun r hr => by
      change algebraMap (S ⧸ I_S) B₂ (Ideal.Quotient.mk I_S (algebraMap R S r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr), map_zero])
  let eB_fwd : B₁ →+* B₂ :=
    IsLocalization.lift (M := Q.primeCompl.map (Ideal.Quotient.mk I)) (g := fQ_B2) (by
      rintro ⟨_, ⟨r, hr, rfl⟩⟩
      change IsUnit (algebraMap (S ⧸ I_S) B₂ (Ideal.Quotient.mk I_S (algebraMap R S r)))
      refine IsLocalization.map_units (M := Q_S.primeCompl.map (Ideal.Quotient.mk I_S)) B₂
        ⟨Ideal.Quotient.mk I_S (algebraMap R S r), ⟨algebraMap R S r, ?_, rfl⟩⟩
      intro hmem; exact hr (by rw [← hcomap_Q]; exact hmem))
  let fS_B1 : S →+* B₁ :=
    IsLocalization.lift (M := M) (g := (algebraMap (R ⧸ I) B₁).comp (Ideal.Quotient.mk I)) fun m =>
      IsLocalization.map_units (M := Q.primeCompl.map (Ideal.Quotient.mk I)) B₁
        ⟨Ideal.Quotient.mk I m.1, ⟨m.1, hM_le_Qc m, rfl⟩⟩
  let fQ_B1 : (S ⧸ I_S) →+* B₁ :=
    Ideal.Quotient.lift I_S fS_B1 (fun s hs => by
      have hle : I_S ≤ RingHom.ker fS_B1 := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        change fS_B1 (algebraMap R S r) = 0
        rw [IsLocalization.lift_eq]
        change algebraMap (R ⧸ I) B₁ (Ideal.Quotient.mk I r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      exact hle hs)
  let eB_bwd : B₂ →+* B₁ :=
    IsLocalization.lift (M := Q_S.primeCompl.map (Ideal.Quotient.mk I_S)) (g := fQ_B1) (by
      rintro ⟨_, ⟨s, hs, rfl⟩⟩
      obtain ⟨⟨r, m⟩, hsm⟩ := IsLocalization.surj M s
      have hr : r ∈ Q.primeCompl := by
        intro hrQ
        have hsmQ : s * algebraMap R S m.1 ∈ Q_S := by rw [hsm]; exact Ideal.mem_map_of_mem _ hrQ
        rcases hQS_prime.mem_or_mem hsmQ with hsQ | hmQ
        · exact hs hsQ
        · exact hM_le_Qc m (by rw [← hcomap_Q]; exact hmQ)
      change IsUnit (fS_B1 s)
      have hmul : IsUnit (fS_B1 s * fS_B1 (algebraMap R S m.1)) := by
        rw [← map_mul, hsm, IsLocalization.lift_eq]
        exact IsLocalization.map_units (M := Q.primeCompl.map (Ideal.Quotient.mk I)) B₁
          ⟨Ideal.Quotient.mk I r, ⟨r, hr, rfl⟩⟩
      exact isUnit_of_mul_isUnit_left hmul)
  let eB : B₁ ≃+* B₂ :=
    ringEquivOfHomInv eB_fwd eB_bwd
      (by
        refine IsLocalization.ringHom_ext (Q_S.primeCompl.map (Ideal.Quotient.mk I_S)) ?_
        refine Ideal.Quotient.ringHom_ext ?_
        refine IsLocalization.ringHom_ext M ?_
        refine RingHom.ext fun r => ?_
        change eB_fwd (eB_bwd (algebraMap (S ⧸ I_S) B₂ (Ideal.Quotient.mk I_S (algebraMap R S r)))) = _
        rw [IsLocalization.lift_eq]
        change eB_fwd (fS_B1 (algebraMap R S r)) = _
        rw [IsLocalization.lift_eq]
        change eB_fwd (algebraMap (R ⧸ I) B₁ (Ideal.Quotient.mk I r)) = _
        rw [IsLocalization.lift_eq]; rfl)
      (by
        refine IsLocalization.ringHom_ext (Q.primeCompl.map (Ideal.Quotient.mk I)) ?_
        refine Ideal.Quotient.ringHom_ext ?_
        refine RingHom.ext fun r => ?_
        change eB_bwd (eB_fwd (algebraMap (R ⧸ I) B₁ (Ideal.Quotient.mk I r))) = _
        rw [IsLocalization.lift_eq]
        change eB_bwd (algebraMap (S ⧸ I_S) B₂ (Ideal.Quotient.mk I_S (algebraMap R S r))) = _
        rw [IsLocalization.lift_eq]
        change fS_B1 (algebraMap R S r) = _
        rw [IsLocalization.lift_eq]; rfl)
  have hcompat : eB.toRingHom.comp alg₁ = alg₂.comp eR.toRingHom := by
    refine IsLocalization.ringHom_ext Q.primeCompl ?_
    refine RingHom.ext fun r => ?_
    change eB_fwd (alg₁ (algebraMap R (Localization.AtPrime Q) r)) =
      alg₂ (eR_fwd (algebraMap R (Localization.AtPrime Q) r))
    have h1 : alg₁ (algebraMap R (Localization.AtPrime Q) r) =
        algebraMap (R ⧸ I) B₁ (Ideal.Quotient.mk I r) := IsLocalization.lift_eq _ r
    have h2 : eR_fwd (algebraMap R (Localization.AtPrime Q) r) =
        algebraMap S (Localization.AtPrime Q_S) (algebraMap R S r) := IsLocalization.lift_eq _ r
    rw [h1, h2]
    have h3 : eB_fwd (algebraMap (R ⧸ I) B₁ (Ideal.Quotient.mk I r)) =
        algebraMap (S ⧸ I_S) B₂ (Ideal.Quotient.mk I_S (algebraMap R S r)) := IsLocalization.lift_eq _ _
    have h4 : alg₂ (algebraMap S (Localization.AtPrime Q_S) (algebraMap R S r)) =
        algebraMap (S ⧸ I_S) B₂ (Ideal.Quotient.mk I_S (algebraMap R S r)) := IsLocalization.lift_eq _ _
    rw [h3, h4]
  exact length_eq_of_semilinearEquiv eR eB.toAddEquiv fun r x => by
    change eB (alg₁ r * x) = alg₂ (eR r) * eB x
    rw [map_mul]
    congr 1
    exact congrArg (fun f : Localization.AtPrime Q →+* B₂ => f r) hcompat

/-- Over a field `K`, for any finite-dimensional `K`-module `M` over
`R_p = Localization.AtPrime (pointMaxIdeal p)`, its `R_p`-length equals its `K`-dimension. -/
private lemma length_eq_finrank_of_local_algClosed.{u, v} {K : Type u} [Field K] {a : ℕ}
    (p : Fin a → K) (M : Type v) [AddCommGroup M]
    [Module (Localization.AtPrime (pointMaxIdeal p)) M] [Module K M]
    [IsScalarTower K (Localization.AtPrime (pointMaxIdeal p)) M] [Module.Finite K M] :
    Module.length (Localization.AtPrime (pointMaxIdeal p)) M = (Module.finrank K M : ℕ∞) := by
  classical
  let R_p := Localization.AtPrime (pointMaxIdeal p)
  let ev_Rp : R_p →ₐ[K] K :=
    algHomOfRingHom
      (IsLocalization.lift (M := (pointMaxIdeal p).primeCompl) (g := MvPolynomial.eval p) fun m => by
        have hne : MvPolynomial.eval p m.1 ≠ 0 := m.2
        exact hne.isUnit)
      (fun c => by
        change IsLocalization.lift _ (algebraMap (MvPolynomial (Fin a) K) R_p (MvPolynomial.C c)) = c
        rw [IsLocalization.lift_eq, MvPolynomial.eval_C])
  have hker_ev : RingHom.ker ev_Rp.toRingHom = IsLocalRing.maximalIdeal R_p := by
    have hsurj : Function.Surjective ev_Rp.toRingHom := fun c =>
      ⟨algebraMap K R_p c, AlgHom.commutes ev_Rp c⟩
    have hmax : (RingHom.ker ev_Rp.toRingHom).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ hsurj
    exact IsLocalRing.eq_maximalIdeal hmax
  suffices haux : ∀ n : ℕ, ∀ (N : Type v) [AddCommGroup N] [Module R_p N] [Module K N]
      [IsScalarTower K R_p N] [Module.Finite K N],
      Module.finrank K N = n → Module.length R_p N = (n : ℕ∞) by
    exact haux (Module.finrank K M) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N _ _ _ _ _ hfin_eq
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsub : Subsingleton N := Module.finrank_zero_iff.mp hfin_eq
      rw [Module.length_eq_zero, Nat.cast_zero]
    · have hnt : Nontrivial N := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        have h0 : Module.finrank K N = 0 := Module.finrank_zero_of_subsingleton
        omega
      -- Pick a nonzero `R_p`-submodule of minimal positive `K`-finrank
      let S_dims : Set ℕ := { d | ∃ L : Submodule R_p N, L ≠ ⊥ ∧ Module.finrank K L = d }
      have htop_dim : Module.finrank K (⊤ : Submodule R_p N) = n := by
        rw [← hfin_eq]
        exact ((Submodule.topEquiv (R := R_p) (M := N)).restrictScalars K).finrank_eq
      have hS_ne : S_dims.Nonempty := ⟨n, ⊤, top_ne_bot, htop_dim⟩
      let d₀ := Nat.find hS_ne
      obtain ⟨L₀, hL₀_ne, hL₀_dim⟩ := Nat.find_spec hS_ne
      have hL₀_nt : Nontrivial L₀ := by
        obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₀_ne
        exact ⟨⟨0, L₀.zero_mem⟩, ⟨v, hvL⟩, fun h => hv0 (congrArg Subtype.val h).symm⟩
      have hL₀_simple : IsSimpleModule R_p L₀ := by
        haveI : Nontrivial (Submodule R_p L₀) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
        haveI : IsSimpleOrder (Submodule R_p L₀) := ⟨fun A => by
          by_cases hA : A = ⊥
          · exact Or.inl hA
          · refine Or.inr ?_
            by_contra hA_ne_top
            let A' : Submodule R_p N := A.map L₀.subtype
            have hA'_lt : A' < L₀ := by
              refine lt_of_le_of_ne (Submodule.map_subtype_le L₀ A) fun heq => hA_ne_top ?_
              rw [eq_top_iff]
              intro x _
              have hx : (x : N) ∈ A' := by rw [heq]; exact x.2
              rcases hx with ⟨y, hyA, hyx⟩
              have : y = x := Subtype.ext hyx
              rwa [← this]
            have hA'_ne : A' ≠ ⊥ := fun hbot => hA (by
              rw [Submodule.eq_bot_iff]
              intro x hx
              have : (x : N) ∈ (⊥ : Submodule R_p N) := hbot ▸ ⟨x, hx, rfl⟩
              exact Subtype.ext ((Submodule.mem_bot R_p).mp this))
            have hlt_dim : Module.finrank K A' < Module.finrank K L₀ :=
              Submodule.finrank_lt_finrank_of_lt (show A'.restrictScalars K < L₀.restrictScalars K from hA'_lt)
            have hge_dim : d₀ ≤ Module.finrank K A' := Nat.find_min' hS_ne ⟨A', hA'_ne, rfl⟩
            omega⟩
        exact ⟨⟩
      have hL₀_dim1 : Module.finrank K L₀ = 1 := by
        obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₀_ne
        let f : R_p →ₗ[R_p] L₀ := LinearMap.toSpanSingleton R_p L₀ ⟨v, hvL⟩
        have hrange_ne : LinearMap.range f ≠ ⊥ := by
          intro hbot
          have hmem : (⟨v, hvL⟩ : L₀) ∈ LinearMap.range f := ⟨1, by simp [f]⟩
          rw [hbot] at hmem
          exact hv0 (congrArg Subtype.val ((Submodule.mem_bot R_p).mp hmem))
        have hsurj : Function.Surjective f := by
          rw [← LinearMap.range_eq_top]
          exact (hL₀_simple.eq_bot_or_eq_top (LinearMap.range f)).resolve_left hrange_ne
        let kerI : Ideal R_p := LinearMap.ker f
        have hker_max : kerI.IsMaximal := by
          rw [Ideal.isMaximal_iff]
          refine ⟨fun h1 => hv0 ?_, fun J x hIJ hxI hxJ => ?_⟩
          · have : f 1 = 0 := h1
            have : (⟨v, hvL⟩ : L₀) = 0 := by simpa [f] using this
            exact congrArg Subtype.val this
          · have hmap_ne : Submodule.map f J ≠ ⊥ := by
              intro hbot
              have hfx : f x ∈ Submodule.map f J := ⟨x, hxJ, rfl⟩
              rw [hbot] at hfx
              exact hxI ((Submodule.mem_bot R_p).mp hfx)
            have hmap_top : Submodule.map f J = ⊤ :=
              (hL₀_simple.eq_bot_or_eq_top (Submodule.map f J)).resolve_left hmap_ne
            have hv_in : (⟨v, hvL⟩ : L₀) ∈ Submodule.map f J := hmap_top.symm ▸ Submodule.mem_top
            rcases hv_in with ⟨a, haJ, haf⟩
            have hsub_ker : 1 - a ∈ kerI := by
              change f (1 - a) = 0
              rw [map_sub, haf]
              simp [f]
            have h1_mem : (1 : R_p) ∈ J := by
              have := J.add_mem (hIJ hsub_ker) haJ
              simpa using this
            exact h1_mem
        have hker_eq : kerI = RingHom.ker ev_Rp.toRingHom := by
          rw [hker_ev]; exact IsLocalRing.eq_maximalIdeal hker_max
        let eK_to : K →ₗ[K] L₀ := LinearMap.toSpanSingleton K L₀ ⟨v, hvL⟩
        have heK_inj : Function.Injective eK_to := by
          intro c₁ c₂ h
          have hsub : (c₁ - c₂) • (⟨v, hvL⟩ : L₀) = 0 := by
            have h0 : eK_to (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
            exact h0
          by_contra hne
          have hne' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
          have hvz : (⟨v, hvL⟩ : L₀) = 0 := by
            calc (⟨v, hvL⟩ : L₀) = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • ⟨v, hvL⟩) := by
                  rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
              _ = 0 := by rw [hsub, smul_zero]
          exact hv0 (congrArg Subtype.val hvz)
        have heK_surj : Function.Surjective eK_to := by
          intro y
          obtain ⟨r, rfl⟩ := hsurj y
          refine ⟨ev_Rp r, ?_⟩
          have hmem : r - algebraMap K R_p (ev_Rp r) ∈ kerI := by
            rw [hker_eq, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.commutes]
            simp
          have h0 : f (r - algebraMap K R_p (ev_Rp r)) = 0 := hmem
          rw [map_sub, sub_eq_zero] at h0
          rw [h0]
          change ev_Rp r • (⟨v, hvL⟩ : L₀) = (algebraMap K R_p (ev_Rp r)) • (⟨v, hvL⟩ : L₀)
          exact (algebraMap_smul R_p (ev_Rp r) (⟨v, hvL⟩ : L₀)).symm
        let eKL₀ : K ≃ₗ[K] L₀ := LinearEquiv.ofBijective eK_to ⟨heK_inj, heK_surj⟩
        have hdim_eq : Module.finrank K L₀ = Module.finrank K K := eKL₀.symm.finrank_eq
        simpa using hdim_eq
      -- Short exact sequence `0 → L₀ → N → N ⧸ L₀ → 0`
      have hlen_add : Module.length R_p N = Module.length R_p L₀ + Module.length R_p (N ⧸ L₀) :=
        Module.length_eq_add_of_exact L₀.subtype L₀.mkQ L₀.injective_subtype
          L₀.mkQ_surjective (LinearMap.exact_subtype_mkQ L₀)
      have hlen_L₀ : Module.length R_p L₀ = 1 := Module.length_eq_one R_p L₀
      have hfin_quot : Module.finrank K (N ⧸ L₀) = n - 1 := by
        haveI : IsNoetherian K N := isNoetherian_of_isNoetherianRing_of_finite K N
        haveI : Module.Finite K L₀ :=
          Module.Finite.of_injective (L₀.subtype.restrictScalars K) L₀.injective_subtype
        haveI : Module.Finite K (N ⧸ L₀) :=
          Module.Finite.of_surjective (L₀.mkQ.restrictScalars K) L₀.mkQ_surjective
        have hlenK := Module.length_eq_add_of_exact
          (R := K) (N := L₀) (M := N) (P := N ⧸ L₀)
          (L₀.subtype.restrictScalars K) (L₀.mkQ.restrictScalars K)
          (show Function.Injective (L₀.subtype.restrictScalars K) from L₀.injective_subtype)
          (show Function.Surjective (L₀.mkQ.restrictScalars K) from L₀.mkQ_surjective)
          (show Function.Exact (L₀.subtype.restrictScalars K) (L₀.mkQ.restrictScalars K) from
            LinearMap.exact_subtype_mkQ L₀)
        rw [Module.length_eq_finrank K N, Module.length_eq_finrank K L₀,
          Module.length_eq_finrank K (N ⧸ L₀), hfin_eq, hL₀_dim1] at hlenK
        have hnat : n = 1 + Module.finrank K (N ⧸ L₀) := by exact_mod_cast hlenK
        omega
      have hlen_quot : Module.length R_p (N ⧸ L₀) = ((n - 1 : ℕ) : ℕ∞) :=
        ih (n - 1) (by omega) (N ⧸ L₀) hfin_quot
      rw [hlen_add, hlen_L₀, hlen_quot]
      norm_cast
      omega

/-- Pairwise coprime ideals have `∏ = ⨅`. -/
private lemma ideal_prod_eq_finset_inf {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → Ideal R) (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsCoprime (f a) (f b)) :
    ∏ i ∈ s, f i = s.inf f := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.inf_insert, ih (fun x hx y hy hxy =>
      hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]
    have hcop_a : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [ih (fun x hx y hy hxy =>
      hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)] at hcop_a
    refine le_antisymm Ideal.mul_le_inf ?_
    obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop_a
    intro x ⟨hx1, hx2⟩
    have h1 : x = u * x + x * v := by
      calc x = 1 * x := (one_mul x).symm
        _ = (u + v) * x := by rw [huv]
        _ = u * x + x * v := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hu hx2) (Ideal.mul_mem_mul hx1 hv)

/-- Single local factor of a finite-dimensional `K`-algebra localization of `K[X_1,…,X_a] ⧸ I`
over an algebraically closed field `K`. -/
private lemma artinian_local_factor_equiv_point {K : Type*} [Field K] [IsAlgClosed K]
    {a N' : ℕ} (hN'1 : 1 ≤ N') (I : Ideal (MvPolynomial (Fin a) K))
    (M : Submonoid (MvPolynomial (Fin a) K))
    [Module.Finite K (Localization (M.map (Ideal.Quotient.mk I)))]
    [Ring.KrullDimLE 0 (Localization (M.map (Ideal.Quotient.mk I)))]
    (𝔫 : Ideal (Localization (M.map (Ideal.Quotient.mk I)))) [𝔫.IsMaximal]
    (e_𝔫 : Localization (M.map (Ideal.Quotient.mk I)))
    (he_not_mem : e_𝔫 ∉ 𝔫) (he_ann : ∀ x ∈ 𝔫 ^ N', e_𝔫 * x = 0) :
    let S := MvPolynomial (Fin a) K
    let B := Localization (M.map (Ideal.Quotient.mk I))
    let toB : S →ₐ[K] B := (IsScalarTower.toAlgHom K (S ⧸ I) B).comp (Ideal.Quotient.mkₐ K I)
    ∃ p : Fin a → K,
      𝔫.comap toB.toRingHom = pointMaxIdeal p ∧
      pointMaxIdeal p ∈ I.minimalPrimes ∧
      Disjoint (M : Set S) (pointMaxIdeal p : Set S) ∧
      Module.length (Localization.AtPrime (pointMaxIdeal p))
        (LocalizedModule (pointMaxIdeal p).primeCompl (S ⧸ I)) =
        (Module.finrank K (B ⧸ 𝔫 ^ N') : ℕ∞) := by
  intro S B toB
  haveI : Field (B ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  haveI : Module.Finite K (B ⧸ 𝔫) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K 𝔫).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral K (B ⧸ 𝔫) := Algebra.IsIntegral.of_finite K (B ⧸ 𝔫)
  let eK : K ≃ₐ[K] (B ⧸ 𝔫) :=
    AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ 𝔫)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let π : S →ₐ[K] K := eK.symm.toAlgHom.comp ((Ideal.Quotient.mkₐ K 𝔫).comp toB)
  let p : Fin a → K := fun i => π (MvPolynomial.X i)
  have hπ_eq : π = MvPolynomial.aeval p := by
    refine MvPolynomial.algHom_ext fun i => ?_; simp [p]
  have hcomap_eq : 𝔫.comap toB.toRingHom = pointMaxIdeal p := by
    ext f
    change toB f ∈ 𝔫 ↔ MvPolynomial.eval p f = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : π f = MvPolynomial.eval p f := by rw [hπ_eq]; rfl
    rw [← h1]
    change Ideal.Quotient.mk 𝔫 (toB f) = 0 ↔ eK.symm (Ideal.Quotient.mk 𝔫 (toB f)) = 0
    exact ⟨fun h => by rw [h, map_zero], fun h => eK.symm.injective (by simpa using h)⟩
  have hdisj_p : Disjoint (M : Set S) (pointMaxIdeal p : Set S) := by
    rw [Set.disjoint_left]
    intro m hm hmp
    have hmp' : toB m ∈ 𝔫 := by rwa [← hcomap_eq] at hmp
    have hu : IsUnit (toB m) :=
      IsLocalization.map_units (M := M.map (Ideal.Quotient.mk I)) B ⟨Ideal.Quotient.mk I m, ⟨m, hm, rfl⟩⟩
    exact (Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem 𝔫 hmp' hu)
  have hp_min : pointMaxIdeal p ∈ I.minimalPrimes := by
    have hI_le : I ≤ pointMaxIdeal p := by
      rw [← hcomap_eq]
      intro x hx
      change toB x ∈ 𝔫
      have h0 : toB x = 0 := by
        change algebraMap (S ⧸ I) B (Ideal.Quotient.mk I x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      rw [h0]; exact 𝔫.zero_mem
    refine ⟨⟨inferInstance, hI_le⟩, ?_⟩
    rintro q ⟨hq_prime, hq_ge⟩ hq_le
    have hq_disj : Disjoint (M : Set S) (q : Set S) := hdisj_p.mono_right hq_le
    let q_quot : Ideal (S ⧸ I) := q.map (Ideal.Quotient.mk I)
    have hq_quot_prime : q_quot.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hq_quot_disj : Disjoint (M.map (Ideal.Quotient.mk I) : Set (S ⧸ I)) (q_quot : Set (S ⧸ I)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨m, hm, rfl⟩ hmem
      have hcm := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
      have hker : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := Ideal.mk_ker
      rw [hker, sup_eq_left.mpr hq_ge] at hcm
      have hm' : m ∈ q := by rw [← hcm]; exact hmem
      exact Set.disjoint_left.mp hq_disj hm hm'
    let qB : Ideal B := q_quot.map (algebraMap (S ⧸ I) B)
    have hqB_prime : qB.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (M.map (Ideal.Quotient.mk I)) B q_quot
        hq_quot_prime hq_quot_disj
    have hqB_le : qB ≤ 𝔫 := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro x hx
      exact (hcomap_eq.symm ▸ hq_le hx)
    have hqB_max : qB.IsMaximal := Ideal.IsPrime.isMaximal' hqB_prime
    have hqB_eq : qB = 𝔫 := hqB_max.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hqB_le
    rw [← hcomap_eq, ← hqB_eq]
    intro x hx
    have hx' : toB x ∈ qB := hx
    change algebraMap (S ⧸ I) B (Ideal.Quotient.mk I x) ∈ q_quot.map (algebraMap (S ⧸ I) B) at hx'
    have hex : ∀ z ∈ q_quot.map (algebraMap (S ⧸ I) B),
        ∃ (m : M.map (Ideal.Quotient.mk I)) (b : S ⧸ I), b ∈ q_quot ∧
          z * algebraMap (S ⧸ I) B m.1 = algebraMap (S ⧸ I) B b := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨b, hb, rfl⟩; exact ⟨⟨1, Submonoid.one_mem _⟩, b, hb, by simp⟩
      · exact ⟨⟨1, Submonoid.one_mem _⟩, 0, q_quot.zero_mem, by simp⟩
      · rintro z₁ z₂ _ _ ⟨m₁, b₁, hb₁, h₁⟩ ⟨m₂, b₂, hb₂, h₂⟩
        refine ⟨m₁ * m₂, b₁ * m₂.1 + b₂ * m₁.1,
          q_quot.add_mem (q_quot.mul_mem_right _ hb₁) (q_quot.mul_mem_right _ hb₂), ?_⟩
        simp only [Submonoid.coe_mul, map_mul, map_add, add_mul]
        calc z₁ * (algebraMap _ B m₁.1 * algebraMap _ B m₂.1) + z₂ * (algebraMap _ B m₁.1 * algebraMap _ B m₂.1)
            = (z₁ * algebraMap _ B m₁.1) * algebraMap _ B m₂.1 + (z₂ * algebraMap _ B m₂.1) * algebraMap _ B m₁.1 := by ring
          _ = algebraMap _ B b₁ * algebraMap _ B m₂.1 + algebraMap _ B b₂ * algebraMap _ B m₁.1 := by rw [h₁, h₂]
      · rintro s z _ ⟨m₁, b₁, hb₁, h₁⟩
        obtain ⟨⟨r', m'⟩, hsm⟩ := IsLocalization.surj (M.map (Ideal.Quotient.mk I)) s
        refine ⟨m' * m₁, r' * b₁, q_quot.mul_mem_left _ hb₁, ?_⟩
        change (s * z) * algebraMap _ B (m'.1 * m₁.1) = algebraMap _ B (r' * b₁)
        rw [map_mul, map_mul]
        calc s * z * (algebraMap _ B m'.1 * algebraMap _ B m₁.1)
            = (s * algebraMap _ B m'.1) * (z * algebraMap _ B m₁.1) := by ring
          _ = algebraMap _ B r' * algebraMap _ B b₁ := by rw [hsm, h₁]
    obtain ⟨m, b, hb, hbm⟩ := hex _ hx'
    have hbm' : algebraMap (S ⧸ I) B (Ideal.Quotient.mk I x * m.1) = algebraMap (S ⧸ I) B b := by
      rw [map_mul]; exact hbm
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists (M.map (Ideal.Quotient.mk I)) B).mp hbm'
    have hmem : u.1 * (Ideal.Quotient.mk I x * m.1) ∈ q_quot := by rw [hu]; exact q_quot.mul_mem_left _ hb
    rcases hq_quot_prime.mem_or_mem hmem with huq | hxm
    · exact absurd huq (Set.disjoint_left.mp hq_quot_disj u.2)
    · rcases hq_quot_prime.mem_or_mem hxm with hxq | hmq
      · have hcm := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
        have hker : Ideal.comap (Ideal.Quotient.mk I) ⊥ = I := Ideal.mk_ker
        rw [hker, sup_eq_left.mpr hq_ge] at hcm
        rw [← hcm]; exact hxq
      · exact absurd hmq (Set.disjoint_left.mp hq_quot_disj m.2)
  -- `B ⧸ 𝔫^N' ≃+* Localization.AtPrime 𝔫`
  let toLocN : (B ⧸ 𝔫 ^ N') →+* Localization.AtPrime 𝔫 :=
    Ideal.Quotient.lift (𝔫 ^ N') (algebraMap B (Localization.AtPrime 𝔫)) (fun x hx => by
      have h0 : algebraMap B (Localization.AtPrime 𝔫) e_𝔫 *
          algebraMap B (Localization.AtPrime 𝔫) x = 0 := by
        rw [← map_mul, he_ann x hx, map_zero]
      exact (IsLocalization.map_units (M := 𝔫.primeCompl) (Localization.AtPrime 𝔫) ⟨e_𝔫, he_not_mem⟩).mul_left_cancel
        (by simpa using h0))
  let fromLocN : Localization.AtPrime 𝔫 →+* (B ⧸ 𝔫 ^ N') :=
    IsLocalization.lift (M := 𝔫.primeCompl) (g := Ideal.Quotient.mk (𝔫 ^ N')) (fun s => by
      have hlt : 𝔫 < Ideal.span {s.1} ⊔ 𝔫 :=
        lt_of_le_of_ne le_sup_right fun heq => by
          have hs_in : s.1 ∈ Ideal.span {s.1} ⊔ 𝔫 := Ideal.mem_sup_left (Ideal.subset_span rfl)
          rw [← heq] at hs_in
          exact s.2 hs_in
      have hsup_top : Ideal.span {s.1} ⊔ 𝔫 = ⊤ := by
        by_contra hne
        exact hlt.ne (Ideal.IsMaximal.eq_of_le inferInstance hne le_sup_right)
      have hcop_s : IsCoprime (Ideal.span {s.1}) 𝔫 := Ideal.isCoprime_iff_sup_eq.mpr hsup_top
      have hcop_pow : IsCoprime (Ideal.span {s.1}) (𝔫 ^ N') := hcop_s.pow_right
      obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop_pow
      rcases Ideal.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [isUnit_iff_exists_inv]
      refine ⟨Ideal.Quotient.mk (𝔫 ^ N') c, ?_⟩
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (𝔫 ^ N')), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      have heq : s.1 * c - 1 = -v := by linear_combination huv
      rw [heq]; exact (𝔫 ^ N').neg_mem hv)
  let eq_N : (B ⧸ 𝔫 ^ N') ≃+* Localization.AtPrime 𝔫 :=
    ringEquivOfHomInv toLocN fromLocN
      (by
        refine IsLocalization.ringHom_ext 𝔫.primeCompl ?_
        refine RingHom.ext fun x => ?_
        change toLocN (fromLocN (algebraMap B (Localization.AtPrime 𝔫) x)) = _
        rw [IsLocalization.lift_eq]; rfl)
      (by
        refine Ideal.Quotient.ringHom_ext ?_
        refine RingHom.ext fun x => ?_
        change fromLocN (toLocN (Ideal.Quotient.mk (𝔫 ^ N') x)) = Ideal.Quotient.mk (𝔫 ^ N') x
        change fromLocN (algebraMap B (Localization.AtPrime 𝔫) x) = Ideal.Quotient.mk (𝔫 ^ N') x
        rw [IsLocalization.lift_eq])
  -- `Localization.AtPrime 𝔫 ≃+* Localization ((pointMaxIdeal p).primeCompl.map (mk I))`
  let B_p := Localization ((pointMaxIdeal p).primeCompl.map (Ideal.Quotient.mk I))
  let fB_Bp : B →+* B_p :=
    IsLocalization.lift (M := M.map (Ideal.Quotient.mk I)) (g := algebraMap (S ⧸ I) B_p) (by
      rintro ⟨_, ⟨m, hm, rfl⟩⟩
      exact IsLocalization.map_units (M := (pointMaxIdeal p).primeCompl.map (Ideal.Quotient.mk I)) B_p
        ⟨Ideal.Quotient.mk I m, ⟨m, Set.disjoint_left.mp hdisj_p hm, rfl⟩⟩)
  let eqN_Bp_fwd : Localization.AtPrime 𝔫 →+* B_p :=
    IsLocalization.lift (M := 𝔫.primeCompl) (g := fB_Bp) (fun s => by
      obtain ⟨⟨x, ⟨_, ⟨m, hm, rfl⟩⟩⟩, hsm⟩ := IsLocalization.surj (M.map (Ideal.Quotient.mk I)) s.1
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : r ∈ (pointMaxIdeal p).primeCompl := by
        intro hrp
        rw [← hcomap_eq] at hrp
        have hsmN : s.1 * toB m ∈ 𝔫 := by
          change s.1 * algebraMap (S ⧸ I) B (Ideal.Quotient.mk I m) ∈ 𝔫
          rw [hsm]; exact hrp
        rcases (Ideal.IsMaximal.isPrime inferInstance).mem_or_mem hsmN with hsN | hmN
        · exact s.2 hsN
        · exact Set.disjoint_left.mp hdisj_p hm (hcomap_eq ▸ hmN)
      have hmul : IsUnit (fB_Bp s.1 * fB_Bp (algebraMap (S ⧸ I) B (Ideal.Quotient.mk I m))) := by
        rw [← map_mul, hsm, IsLocalization.lift_eq]
        exact IsLocalization.map_units (M := (pointMaxIdeal p).primeCompl.map (Ideal.Quotient.mk I)) B_p
          ⟨Ideal.Quotient.mk I r, ⟨r, hr, rfl⟩⟩
      exact isUnit_of_mul_isUnit_left hmul)
  let eqN_Bp_bwd : B_p →+* Localization.AtPrime 𝔫 :=
    IsLocalization.lift (M := (pointMaxIdeal p).primeCompl.map (Ideal.Quotient.mk I))
      (g := (algebraMap B (Localization.AtPrime 𝔫)).comp (algebraMap (S ⧸ I) B)) (by
        rintro ⟨_, ⟨r, hr, rfl⟩⟩
        change IsUnit (algebraMap B (Localization.AtPrime 𝔫) (toB r))
        exact IsLocalization.map_units (M := 𝔫.primeCompl) (Localization.AtPrime 𝔫)
          ⟨toB r, fun h => hr (hcomap_eq ▸ h)⟩)
  let eq_Bp : Localization.AtPrime 𝔫 ≃+* B_p :=
    ringEquivOfHomInv eqN_Bp_fwd eqN_Bp_bwd
      (by
        refine IsLocalization.ringHom_ext ((pointMaxIdeal p).primeCompl.map (Ideal.Quotient.mk I)) ?_
        refine Ideal.Quotient.ringHom_ext ?_
        refine RingHom.ext fun r => ?_
        change eqN_Bp_fwd (eqN_Bp_bwd (algebraMap (S ⧸ I) B_p (Ideal.Quotient.mk I r))) =
          algebraMap (S ⧸ I) B_p (Ideal.Quotient.mk I r)
        rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, IsLocalization.lift_eq])
      (by
        refine IsLocalization.ringHom_ext 𝔫.primeCompl ?_
        refine IsLocalization.ringHom_ext (M.map (Ideal.Quotient.mk I)) ?_
        refine Ideal.Quotient.ringHom_ext ?_
        refine RingHom.ext fun r => ?_
        change eqN_Bp_bwd (eqN_Bp_fwd (algebraMap B (Localization.AtPrime 𝔫) (algebraMap (S ⧸ I) B (Ideal.Quotient.mk I r)))) = _
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq, IsLocalization.lift_eq]; rfl)
  let eq_total : (B ⧸ 𝔫 ^ N') ≃+* B_p := eq_N.trans eq_Bp
  let eq_total_K : (B ⧸ 𝔫 ^ N') ≃ₗ[K] B_p :=
    { toFun := eq_total
      invFun := eq_total.symm
      left_inv := eq_total.left_inv
      right_inv := eq_total.right_inv
      map_add' := eq_total.map_add
      map_smul' := fun c x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hsm : c • Ideal.Quotient.mk (𝔫 ^ N') y =
            Ideal.Quotient.mk (𝔫 ^ N') (algebraMap K B c) * Ideal.Quotient.mk (𝔫 ^ N') y :=
          Algebra.smul_def c (Ideal.Quotient.mk (𝔫 ^ N') y)
        rw [hsm, map_mul, RingHom.id_apply, Algebra.smul_def]
        congr 1
        have h1 : eq_total (Ideal.Quotient.mk (𝔫 ^ N') (algebraMap K B c)) =
            eqN_Bp_fwd (algebraMap B (Localization.AtPrime 𝔫) (algebraMap K B c)) := rfl
        rw [h1, IsLocalization.lift_eq]
        change fB_Bp (algebraMap (S ⧸ I) B (Ideal.Quotient.mk I (MvPolynomial.C c))) = _
        rw [IsLocalization.lift_eq]; rfl }
  haveI : Module.Finite K (B ⧸ 𝔫 ^ N') := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K (𝔫 ^ N')).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Module.Finite K B_p := Module.Finite.equiv eq_total_K
  let alg_p : Localization.AtPrime (pointMaxIdeal p) →+* B_p :=
    IsLocalization.lift (M := (pointMaxIdeal p).primeCompl)
      (g := (algebraMap (S ⧸ I) B_p).comp (Ideal.Quotient.mk I)) fun m =>
        IsLocalization.map_units (M := (pointMaxIdeal p).primeCompl.map (Ideal.Quotient.mk I)) B_p
          ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩
  letI : Algebra (Localization.AtPrime (pointMaxIdeal p)) B_p := alg_p.toAlgebra
  haveI : IsScalarTower K (Localization.AtPrime (pointMaxIdeal p)) B_p :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap (S ⧸ I) B_p (Ideal.Quotient.mk I (MvPolynomial.C c)) =
        alg_p (algebraMap S (Localization.AtPrime (pointMaxIdeal p)) (MvPolynomial.C c))
      rw [IsLocalization.lift_eq]; rfl
  have hlen_eq_Bp : Module.length (Localization.AtPrime (pointMaxIdeal p))
      (LocalizedModule (pointMaxIdeal p).primeCompl (S ⧸ I)) =
      (Module.finrank K (B ⧸ 𝔫 ^ N') : ℕ∞) := by
    rw [length_localizedModule_quotient_eq_localization I (pointMaxIdeal p).primeCompl,
      length_eq_finrank_of_local_algClosed p B_p, eq_total_K.finrank_eq]
  exact ⟨p, hcomap_eq, hp_min, hdisj_p, hlen_eq_Bp⟩

/-- Artinian local decomposition over an algebraically closed field `K`:
if `B = Localization (M.map (mk I))` is finite-dimensional over `K`, then its `K`-finrank equals
the sum of local lengths at the finitely many isolated zeros `p` of `I` avoiding `M`. -/
private lemma artinian_algClosed_finrank_eq_sum_length {K : Type*} [Field K] [IsAlgClosed K]
    {a : ℕ} (I : Ideal (MvPolynomial (Fin a) K)) (M : Submonoid (MvPolynomial (Fin a) K))
    [Module.Finite K (Localization (M.map (Ideal.Quotient.mk I)))] :
    ∃ pts : Finset (Fin a → K),
      (∀ p ∈ pts, pointMaxIdeal p ∈ I.minimalPrimes ∧
        Disjoint (M : Set (MvPolynomial (Fin a) K)) (pointMaxIdeal p : Set (MvPolynomial (Fin a) K))) ∧
      (Module.finrank K (Localization (M.map (Ideal.Quotient.mk I))) : ℕ∞) =
        ∑ p ∈ pts,
          Module.length (Localization.AtPrime (pointMaxIdeal p))
            (LocalizedModule (pointMaxIdeal p).primeCompl (MvPolynomial (Fin a) K ⧸ I)) := by
  classical
  let S := MvPolynomial (Fin a) K
  let B := Localization (M.map (Ideal.Quotient.mk I))
  let toB : S →ₐ[K] B := (IsScalarTower.toAlgHom K (S ⧸ I) B).comp (Ideal.Quotient.mkₐ K I)
  haveI : IsNoetherian K B := isNoetherian_of_isNoetherianRing_of_finite K B
  haveI : IsArtinian K B := isArtinian_of_fg_of_artinian'
  haveI : IsNoetherianRing B := isNoetherian_of_tower K (inferInstance : IsNoetherian K B)
  haveI : IsArtinianRing B := isArtinian_of_tower K (inferInstance : IsArtinian K B)
  haveI : Ring.KrullDimLE 0 B := (isArtinianRing_iff_krullDimLE_zero (R := B)).mp inferInstance
  have hfin_min : (minimalPrimes B).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing B (⊥ : Ideal B)
  have hmax_eq : { 𝔫 : Ideal B | 𝔫.IsMaximal } = minimalPrimes B :=
    (Ring.KrullDimLE.minimalPrimes_eq_setOfPred_isMaximal B).symm
  have hfin_max : { 𝔫 : Ideal B | 𝔫.IsMaximal }.Finite := hmax_eq ▸ hfin_min
  let maxFinset : Finset (Ideal B) := hfin_max.toFinset
  have hmem_max : ∀ 𝔫 : Ideal B, 𝔫 ∈ maxFinset ↔ 𝔫.IsMaximal := fun 𝔫 => by
    simp [maxFinset, Set.Finite.mem_toFinset]
  obtain ⟨N, hN_nil⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
  let N' := N + 1
  have hN'1 : 1 ≤ N' := Nat.succ_pos N
  have hN'_nil : (Ideal.jacobson (⊥ : Ideal B)) ^ N' = ⊥ := by
    rw [pow_succ, hN_nil, zero_mul, Ideal.zero_eq_bot]
  have hcop : Pairwise (Function.onFun IsCoprime (fun 𝔫 : maxFinset => 𝔫.1 ^ N')) := by
    intro 𝔫₁ 𝔫₂ hne
    have hm1 : 𝔫₁.1.IsMaximal := (hmem_max 𝔫₁.1).mp 𝔫₁.2
    have hm2 : 𝔫₂.1.IsMaximal := (hmem_max 𝔫₂.1).mp 𝔫₂.2
    have hne1 : 𝔫₁.1 ≠ 𝔫₂.1 := fun h => hne (Subtype.ext h)
    exact (Ideal.isCoprime_iff_sup_eq.mpr (hm1.coprime_of_ne hm2 hne1)).pow
  have hinf_bot : (⨅ 𝔫 : maxFinset, 𝔫.1 ^ N') = ⊥ := by
    have hprod_eq : (⨅ 𝔫 : maxFinset, 𝔫.1 ^ N') = ∏ 𝔫 : maxFinset, 𝔫.1 ^ N' := by
      rw [← Finset.inf_univ_eq_iInf]
      exact (ideal_prod_eq_finset_inf Finset.univ (fun 𝔫 : maxFinset => 𝔫.1 ^ N')
        (fun a _ b _ hab => hcop hab)).symm
    have hpow : (∏ 𝔫 : maxFinset, 𝔫.1) ^ N' = ∏ 𝔫 : maxFinset, 𝔫.1 ^ N' :=
      (Finset.prod_pow (s := Finset.univ) (n := N') (f := fun 𝔫 : maxFinset => 𝔫.1)).symm
    have hjac : Ideal.jacobson (⊥ : Ideal B) = ⨅ 𝔫 : maxFinset, 𝔫.1 := by
      rw [Ideal.jacobson]
      refine le_antisymm ?_ ?_
      · refine le_iInf fun 𝔫 => sInf_le ⟨bot_le, (hmem_max 𝔫.1).mp 𝔫.2⟩
      · refine le_sInf fun J ⟨_, hJmax⟩ =>
          iInf_le (fun 𝔫 : maxFinset => 𝔫.1) ⟨J, (hmem_max J).mpr hJmax⟩
    have hle_jac : (∏ 𝔫 : maxFinset, 𝔫.1) ≤ Ideal.jacobson (⊥ : Ideal B) := by
      rw [hjac]
      refine le_iInf fun 𝔫 => ?_
      exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ 𝔫))
    refine le_antisymm ?_ bot_le
    calc (⨅ 𝔫 : maxFinset, 𝔫.1 ^ N')
        = ∏ 𝔫 : maxFinset, 𝔫.1 ^ N' := hprod_eq
      _ = (∏ 𝔫 : maxFinset, 𝔫.1) ^ N' := hpow.symm
      _ ≤ (Ideal.jacobson (⊥ : Ideal B)) ^ N' := Ideal.pow_right_mono hle_jac N'
      _ = ⊥ := hN'_nil
  let crt_ring : B ≃+* ∀ 𝔫 : maxFinset, B ⧸ 𝔫.1 ^ N' :=
    ((RingEquiv.quotientBot B).symm.trans (idealQuotientEquivOfEq hinf_bot.symm)).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun 𝔫 : maxFinset => 𝔫.1 ^ N') hcop)
  have hcrt_apply : ∀ (x : B) (𝔫 : maxFinset), crt_ring x 𝔫 = Ideal.Quotient.mk (𝔫.1 ^ N') x :=
    fun x 𝔫 => by
      dsimp only [crt_ring]
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply]
      have heq_mk : ∀ (J₁ J₂ : Ideal B) (h : J₁ = J₂) (y : B),
          idealQuotientEquivOfEq h (Ideal.Quotient.mk J₁ y) = Ideal.Quotient.mk J₂ y := by
        rintro J₁ _ rfl y; rfl
      have h0 : (RingEquiv.quotientBot B).symm x = Ideal.Quotient.mk (⊥ : Ideal B) x := rfl
      rw [h0, heq_mk _ _ hinf_bot.symm x, Ideal.quotientInfRingEquivPiQuotient_mk_apply]
  let crt_lin : B ≃ₗ[K] ∀ 𝔫 : maxFinset, B ⧸ 𝔫.1 ^ N' :=
    { toFun := crt_ring
      invFun := crt_ring.symm
      left_inv := crt_ring.left_inv
      right_inv := crt_ring.right_inv
      map_add' := crt_ring.map_add
      map_smul' := fun c x => by
        ext 𝔫
        rw [hcrt_apply, Pi.smul_apply, hcrt_apply, RingHom.id_apply]
        have h1 : c • x = algebraMap K B c * x := Algebra.smul_def c x
        rw [h1, map_mul]
        exact (Algebra.smul_def c (Ideal.Quotient.mk (𝔫.1 ^ N') x)).symm }
  have hex_pt : ∀ 𝔫 : maxFinset, ∃ p : Fin a → K,
      𝔫.1.comap toB.toRingHom = pointMaxIdeal p ∧
      pointMaxIdeal p ∈ I.minimalPrimes ∧
      Disjoint (M : Set S) (pointMaxIdeal p : Set S) ∧
      Module.length (Localization.AtPrime (pointMaxIdeal p))
        (LocalizedModule (pointMaxIdeal p).primeCompl (S ⧸ I)) =
        (Module.finrank K (B ⧸ 𝔫.1 ^ N') : ℕ∞) := by
    intro 𝔫
    haveI : 𝔫.1.IsMaximal := (hmem_max 𝔫.1).mp 𝔫.2
    let e_𝔫 : B := crt_ring.symm (Pi.single 𝔫 (1 : B ⧸ 𝔫.1 ^ N'))
    have he_mod : ∀ 𝔪 : maxFinset, Ideal.Quotient.mk (𝔪.1 ^ N') e_𝔫 =
        if 𝔪 = 𝔫 then 1 else 0 := fun 𝔪 => by
      have happ := congrFun (crt_ring.apply_symm_apply (Pi.single 𝔫 (1 : B ⧸ 𝔫.1 ^ N'))) 𝔪
      change crt_ring e_𝔫 𝔪 = (Pi.single 𝔫 (1 : B ⧸ 𝔫.1 ^ N') : ∀ 𝔨 : maxFinset, B ⧸ 𝔨.1 ^ N') 𝔪 at happ
      rw [hcrt_apply] at happ
      by_cases hmn : 𝔪 = 𝔫
      · subst hmn; simpa using happ
      · simpa [hmn] using happ
    have he_not_mem : e_𝔫 ∉ 𝔫.1 := by
      intro hmem
      have h1 : Ideal.Quotient.mk (𝔫.1 ^ N') e_𝔫 = 1 := by simpa using he_mod 𝔫
      have h1' : e_𝔫 - 1 ∈ 𝔫.1 ^ N' := Ideal.Quotient.eq.mp (by simpa using h1)
      have hpow_le : 𝔫.1 ^ N' ≤ 𝔫.1 := Ideal.pow_le_self (by omega)
      have h1_mem : (1 : B) ∈ 𝔫.1 := by
        have := 𝔫.1.sub_mem hmem (hpow_le h1'); simpa using this
      exact (Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have he_ann : ∀ x ∈ 𝔫.1 ^ N', e_𝔫 * x = 0 := by
      intro x hx
      apply crt_ring.injective
      ext 𝔪
      rw [map_zero, hcrt_apply, Pi.zero_apply, map_mul, he_mod 𝔪]
      by_cases hmn : 𝔪 = 𝔫
      · subst hmn; rw [if_pos rfl, one_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      · rw [if_neg hmn, zero_mul]
    exact artinian_local_factor_equiv_point hN'1 I M 𝔫.1 e_𝔫 he_not_mem he_ann
  choose pOf hp_comap hp_min hp_disj hp_len using hex_pt
  have hp_inj : Function.Injective pOf := by
    intro 𝔫₁ 𝔫₂ heq
    apply Subtype.ext
    have hcm : 𝔫₁.1.comap toB.toRingHom = 𝔫₂.1.comap toB.toRingHom := by
      rw [hp_comap 𝔫₁, hp_comap 𝔫₂, heq]
    -- Since `toB : S → B` is quotient followed by localization, distinct primes of `B` pull back to distinct primes of `S`!
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨⟨q, m⟩, hxm⟩ := IsLocalization.surj (M.map (Ideal.Quotient.mk I)) x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hr : r ∈ 𝔫₁.1.comap toB.toRingHom := by
        change toB r ∈ 𝔫₁.1
        change algebraMap (S ⧸ I) B (Ideal.Quotient.mk I r) ∈ 𝔫₁.1
        rw [← hxm]
        exact 𝔫₁.1.mul_mem_right _ hx
      rw [hcm] at hr
      change algebraMap (S ⧸ I) B (Ideal.Quotient.mk I r) ∈ 𝔫₂.1 at hr
      rw [← hxm] at hr
      have hu := IsLocalization.map_units B m
      rcases hu with ⟨u, hu⟩
      have hxu : x * (u : B) ∈ 𝔫₂.1 := by rwa [hu]
      have hx' : x = (x * (u : B)) * ((u⁻¹ : Bˣ) : B) := by simp [mul_assoc]
      rw [hx']
      exact 𝔫₂.1.mul_mem_right _ hxu
    · intro x hx
      obtain ⟨⟨q, m⟩, hxm⟩ := IsLocalization.surj (M.map (Ideal.Quotient.mk I)) x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hr : r ∈ 𝔫₂.1.comap toB.toRingHom := by
        change algebraMap (S ⧸ I) B (Ideal.Quotient.mk I r) ∈ 𝔫₂.1
        rw [← hxm]
        exact 𝔫₂.1.mul_mem_right _ hx
      rw [← hcm] at hr
      change algebraMap (S ⧸ I) B (Ideal.Quotient.mk I r) ∈ 𝔫₁.1 at hr
      rw [← hxm] at hr
      have hu := IsLocalization.map_units B m
      rcases hu with ⟨u, hu⟩
      have hxu : x * (u : B) ∈ 𝔫₁.1 := by rwa [hu]
      have hx' : x = (x * (u : B)) * ((u⁻¹ : Bˣ) : B) := by simp [mul_assoc]
      rw [hx']
      exact 𝔫₁.1.mul_mem_right _ hxu
  let pts : Finset (Fin a → K) := Finset.univ.image pOf
  refine ⟨pts, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨𝔫, _, rfl⟩
    exact ⟨hp_min 𝔫, hp_disj 𝔫⟩
  · have hfin_each : ∀ 𝔫 : maxFinset, Module.Finite K (B ⧸ 𝔫.1 ^ N') := fun 𝔫 =>
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (𝔫.1 ^ N')).toLinearMap Ideal.Quotient.mk_surjective
    have hfin_crt : Module.finrank K B = ∑ 𝔫 : maxFinset, Module.finrank K (B ⧸ 𝔫.1 ^ N') := by
      rw [crt_lin.finrank_eq, Module.finrank_pi_fintype K]
    rw [hfin_crt, Nat.cast_sum]
    rw [Finset.sum_image (fun a _ b _ hab => hp_inj hab)]
    refine Finset.sum_congr rfl fun 𝔫 _ => (hp_len 𝔫).symm

/-- If `A` is a Noetherian `F`-algebra and `A ⧸ 𝔪` is finite over `F`, then `A ⧸ 𝔪 ^ n` is
finite over `F` for every `n : ℕ`. -/
private lemma quotient_pow_finite_of_residue_finite {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] [IsNoetherianRing A] (𝔪 : Ideal A) [Module.Finite F (A ⧸ 𝔪)] (n : ℕ) :
    Module.Finite F (A ⧸ 𝔪 ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    haveI : Subsingleton (A ⧸ (⊤ : Ideal A)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.Finite.of_finite
  | succ k ih =>
    have hle : 𝔪 ^ (k + 1) ≤ 𝔪 ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let π : (A ⧸ 𝔪 ^ (k + 1)) →ₗ[F] (A ⧸ 𝔪 ^ k) :=
      { toFun := Ideal.Quotient.factor hle
        map_add' := map_add _
        map_smul' := fun c x => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          have h1 : c • Ideal.Quotient.mk (𝔪 ^ (k + 1)) y =
              Ideal.Quotient.mk (𝔪 ^ (k + 1)) (algebraMap F A c * y) := by
            rw [Algebra.smul_def, map_mul]; rfl
          have h2 : c • Ideal.Quotient.mk (𝔪 ^ k) y =
              Ideal.Quotient.mk (𝔪 ^ k) (algebraMap F A c * y) := by
            rw [Algebra.smul_def, map_mul]; rfl
          rw [RingHom.id_apply, h1, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, h2] }
    have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective hle
    obtain ⟨S_gen, hS_gen⟩ := IsNoetherian.noetherian (𝔪 ^ k)
    let mulGen (g : S_gen) : (A ⧸ 𝔪) →ₗ[F] (A ⧸ 𝔪 ^ (k + 1)) :=
      Submodule.liftQ (𝔪.restrictScalars F)
        { toFun := fun a => Ideal.Quotient.mk (𝔪 ^ (k + 1)) (a * g.1)
          map_add' := fun a b => by rw [add_mul, map_add]
          map_smul' := fun c a => by
            rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_assoc, map_mul]; rfl }
        (fun a ha => by
          change Ideal.Quotient.mk (𝔪 ^ (k + 1)) (a * g.1) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ']
          have hg_mem : g.1 ∈ 𝔪 ^ k := by rw [← hS_gen]; exact Ideal.subset_span g.2
          exact Ideal.mul_mem_mul ha hg_mem)
    let sumMap : (S_gen → (A ⧸ 𝔪)) →ₗ[F] LinearMap.ker π :=
      { toFun := fun f =>
          ⟨∑ g : S_gen, mulGen g (f g), by
            change π (∑ g : S_gen, mulGen g (f g)) = 0
            rw [map_sum]
            refine Finset.sum_eq_zero fun g _ => ?_
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f g)
            rw [← ha]
            change Ideal.Quotient.mk (𝔪 ^ k) (a * g.1) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            have hg_mem : g.1 ∈ 𝔪 ^ k := by rw [← hS_gen]; exact Ideal.subset_span g.2
            exact (𝔪 ^ k).mul_mem_left a hg_mem⟩
        map_add' := fun f₁ f₂ => Subtype.ext (by simp [map_add, Finset.sum_add_distrib])
        map_smul' := fun c f => Subtype.ext (by simp [map_smul, Finset.smul_sum]) }
    have hsum_surj : Function.Surjective sumMap := by
      rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy_mem : y ∈ 𝔪 ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hz
      rw [← hS_gen, Finsupp.mem_span_iff_linearCombination] at hy_mem
      rcases hy_mem with ⟨c, hc⟩
      refine ⟨fun g => Ideal.Quotient.mk 𝔪 (c g), Subtype.ext ?_⟩
      change (∑ g : S_gen, Ideal.Quotient.mk (𝔪 ^ (k + 1)) (c g * g.1)) =
        Ideal.Quotient.mk (𝔪 ^ (k + 1)) y
      rw [← map_sum]
      congr 1
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc
    haveI : Module.Finite F (LinearMap.ker π) := Module.Finite.of_surjective sumMap hsum_surj
    haveI : Module.Finite F ((A ⧸ 𝔪 ^ (k + 1)) ⧸ LinearMap.ker π) :=
      Module.Finite.equiv (π.quotKerEquivOfSurjective hπ_surj).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker π)

/-- Over a field `F`, if `Q` is a maximal ideal of `F[X₁,…,X_a]` minimal over `I` with
`F[X] ⧸ Q` finite over `F`, then `A_Q = (F[X] ⧸ I)_Q` is finite-dimensional over `F` and
its local length over `F[X]_Q` is at most `finrank F A_Q`. -/
private lemma finite_localization_of_minimal_maximal {F : Type*} [Field F] {a : ℕ}
    (I Q : Ideal (MvPolynomial (Fin a) F)) [Q.IsMaximal]
    (hmin : Q ∈ I.minimalPrimes) [Module.Finite F (MvPolynomial (Fin a) F ⧸ Q)] :
    let A_Q := Localization (Q.primeCompl.map (Ideal.Quotient.mk I))
    Module.Finite F A_Q ∧
    Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (MvPolynomial (Fin a) F ⧸ I)) ≤
      (Module.finrank F A_Q : ℕ∞) := by
  intro A_Q
  let R := MvPolynomial (Fin a) F
  let M : Submonoid (R ⧸ I) := Q.primeCompl.map (Ideal.Quotient.mk I)
  let toAQ : R →ₐ[F] A_Q := (IsScalarTower.toAlgHom F (R ⧸ I) A_Q).comp (Ideal.Quotient.mkₐ F I)
  haveI : IsNoetherianRing A_Q := IsLocalization.isNoetherianRing M A_Q inferInstance
  let 𝔪_Q : Ideal A_Q := Q.map toAQ.toRingHom
  have hQ_comap : ∀ (P : Ideal A_Q), P.IsPrime → P.comap toAQ.toRingHom = Q := by
    intro P hP
    have hP_prime : (P.comap toAQ.toRingHom).IsPrime := Ideal.IsPrime.comap _
    have hI_le : I ≤ P.comap toAQ.toRingHom := by
      intro r hr
      change toAQ r ∈ P
      have h0 : toAQ r = 0 := by
        change algebraMap (R ⧸ I) A_Q (Ideal.Quotient.mk I r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      rw [h0]; exact P.zero_mem
    have hle_Q : P.comap toAQ.toRingHom ≤ Q := by
      intro r hr
      by_contra hrQ
      have hu : IsUnit (toAQ r) :=
        IsLocalization.map_units (M := M) A_Q ⟨Ideal.Quotient.mk I r, ⟨r, hrQ, rfl⟩⟩
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hr hu)
    exact le_antisymm hle_Q (hmin.2 ⟨hP_prime, hI_le⟩ hle_Q)
  have hunique_prime : ∀ P₁ P₂ : Ideal A_Q, P₁.IsPrime → P₂.IsPrime → P₁ = P₂ := by
    intro P₁ P₂ h₁ h₂
    have hcm : P₁.comap toAQ.toRingHom = P₂.comap toAQ.toRingHom := by
      rw [hQ_comap P₁ h₁, hQ_comap P₂ h₂]
    have hle : ∀ (A B : Ideal A_Q), A.comap toAQ.toRingHom = B.comap toAQ.toRingHom → A ≤ B := by
      intro A B hAB x hx
      obtain ⟨⟨q, m⟩, hxm⟩ := IsLocalization.surj M x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hr : r ∈ A.comap toAQ.toRingHom := by
        change algebraMap (R ⧸ I) A_Q (Ideal.Quotient.mk I r) ∈ A
        rw [← hxm]; exact A.mul_mem_right _ hx
      rw [hAB] at hr
      change algebraMap (R ⧸ I) A_Q (Ideal.Quotient.mk I r) ∈ B at hr
      rw [← hxm] at hr
      rcases IsLocalization.map_units (M := M) A_Q m with ⟨u, hu⟩
      have hxu : x * (u : A_Q) ∈ B := by rwa [hu]
      have hx' : x = (x * (u : A_Q)) * ((u⁻¹ : A_Qˣ) : A_Q) := by simp [mul_assoc]
      rw [hx']; exact B.mul_mem_right _ hxu
    exact le_antisymm (hle P₁ P₂ hcm) (hle P₂ P₁ hcm.symm)
  haveI : Ring.KrullDimLE 0 A_Q := by
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    exact Ideal.isMaximal_iff.mpr ⟨fun h1 => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one),
      fun J x hPJ hxP hxJ => by
        by_contra h1
        obtain ⟨m, hm_max, hJm⟩ := Ideal.exists_le_maximal J (fun htop => h1 (htop ▸ Submodule.mem_top))
        have heq : P = m := hunique_prime P m hP hm_max.isPrime
        exact hxP (heq.symm ▸ hJm hxJ)⟩
  haveI : IsArtinianRing A_Q := (isArtinianRing_iff_krullDimLE_zero (R := A_Q)).mpr inferInstance
  have hfin_AQ : Module.Finite F A_Q := by
    by_cases hnt : Nontrivial A_Q
    · obtain ⟨m, hm_max⟩ := Ideal.exists_maximal A_Q
      have hm_eq : m = 𝔪_Q := by
        refine le_antisymm ?_ ?_
        · intro x hx
          obtain ⟨⟨q, u⟩, hxu⟩ := IsLocalization.surj M x
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hrQ : r ∈ Q := by
            rw [← hQ_comap m hm_max.isPrime]
            change algebraMap (R ⧸ I) A_Q (Ideal.Quotient.mk I r) ∈ m
            rw [← hxu]; exact m.mul_mem_right _ hx
          rcases IsLocalization.map_units (M := M) A_Q u with ⟨v, hv⟩
          have hxv : x * (v : A_Q) ∈ 𝔪_Q := by
            rw [hv, hxu]; exact Ideal.mem_map_of_mem _ hrQ
          have hx' : x = (x * (v : A_Q)) * ((v⁻¹ : A_Qˣ) : A_Q) := by simp [mul_assoc]
          rw [hx']; exact 𝔪_Q.mul_mem_right _ hxv
        · rw [Ideal.map_le_iff_le_comap, hQ_comap m hm_max.isPrime]
      haveI : 𝔪_Q.IsMaximal := hm_eq ▸ hm_max
      have hjac : Ideal.jacobson (⊥ : Ideal A_Q) = 𝔪_Q := by
        rw [Ideal.jacobson]
        refine le_antisymm (sInf_le ⟨bot_le, inferInstance⟩) ?_
        refine le_sInf fun J ⟨_, hJ⟩ => le_of_eq (hunique_prime 𝔪_Q J inferInstance hJ.isPrime)
      obtain ⟨n, hn_nil⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A_Q)
      rw [hjac, Ideal.zero_eq_bot] at hn_nil
      letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
      let toRQ_AQ : A_Q →ₐ[F] (R ⧸ Q) :=
        algHomOfRingHom
          (IsLocalization.lift (M := M) (g := Ideal.Quotient.factor hmin.1.2) (by
            rintro ⟨_, ⟨r, hr, rfl⟩⟩
            have hne : Ideal.Quotient.mk Q r ≠ 0 := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.mp h)
            exact isUnit_iff_ne_zero.mpr hne))
          (fun c => by
            change IsLocalization.lift _ (algebraMap (R ⧸ I) A_Q (Ideal.Quotient.mk I (MvPolynomial.C c))) = _
            rw [IsLocalization.lift_eq]; rfl)
      have hker_toRQ : RingHom.ker toRQ_AQ.toRingHom = 𝔪_Q := by
        have hsurj : Function.Surjective toRQ_AQ.toRingHom := fun x => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact ⟨toAQ r, IsLocalization.lift_eq _ _⟩
        have hmax := RingHom.ker_isMaximal_of_surjective toRQ_AQ.toRingHom hsurj
        exact hunique_prime _ 𝔪_Q hmax.isPrime inferInstance
      let eRes : (A_Q ⧸ 𝔪_Q) ≃ₗ[F] (R ⧸ Q) :=
        (Submodule.quotEquivOfEq _ _ (show (𝔪_Q.restrictScalars F) = LinearMap.ker toRQ_AQ.toLinearMap by
          ext x; exact (SetLike.ext_iff.mp hker_toRQ x).symm)).trans
          (toRQ_AQ.toLinearMap.quotKerEquivOfSurjective fun x => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact ⟨toAQ r, IsLocalization.lift_eq _ _⟩)
      haveI : Module.Finite F (A_Q ⧸ 𝔪_Q) := Module.Finite.equiv eRes.symm
      haveI : Module.Finite F (A_Q ⧸ 𝔪_Q ^ n) := quotient_pow_finite_of_residue_finite 𝔪_Q n
      have heq_bot : A_Q ≃ₗ[F] (A_Q ⧸ 𝔪_Q ^ n) :=
        { toFun := Ideal.Quotient.mk (𝔪_Q ^ n)
          invFun := (RingEquiv.quotientBot A_Q).comp (idealQuotientEquivOfEq hn_nil)
          left_inv := fun x => by
            change (RingEquiv.quotientBot A_Q) (idealQuotientEquivOfEq hn_nil (Ideal.Quotient.mk (𝔪_Q ^ n) x)) = x
            have h1 : ∀ (J₁ J₂ : Ideal A_Q) (h : J₁ = J₂) (y : A_Q),
                idealQuotientEquivOfEq h (Ideal.Quotient.mk J₁ y) = Ideal.Quotient.mk J₂ y := by
              rintro J₁ _ rfl y; rfl
            rw [h1 _ _ hn_nil x]; rfl
          right_inv := fun z => by
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Ideal.Quotient.mk (𝔪_Q ^ n) ((RingEquiv.quotientBot A_Q)
              (idealQuotientEquivOfEq hn_nil (Ideal.Quotient.mk (𝔪_Q ^ n) x))) = _
            have h1 : ∀ (J₁ J₂ : Ideal A_Q) (h : J₁ = J₂) (y : A_Q),
                idealQuotientEquivOfEq h (Ideal.Quotient.mk J₁ y) = Ideal.Quotient.mk J₂ y := by
              rintro J₁ _ rfl y; rfl
            rw [h1 _ _ hn_nil x]; rfl
          map_add' := map_add _
          map_smul' := fun c x => map_smul (Ideal.Quotient.mkₐ F (𝔪_Q ^ n)) c x }
      exact Module.Finite.equiv heq_bot.symm
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Module.Finite.of_finite
  refine ⟨hfin_AQ, ?_⟩
  rw [length_localizedModule_quotient_eq_localization I Q.primeCompl]
  let alg : Localization.AtPrime Q →+* A_Q :=
    IsLocalization.lift (M := Q.primeCompl) (g := (algebraMap (R ⧸ I) A_Q).comp (Ideal.Quotient.mk I)) fun m =>
      IsLocalization.map_units (M := M) A_Q ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩
  letI : Algebra (Localization.AtPrime Q) A_Q := alg.toAlgebra
  haveI : IsScalarTower F (Localization.AtPrime Q) A_Q :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap (R ⧸ I) A_Q (Ideal.Quotient.mk I (MvPolynomial.C c)) =
        alg (algebraMap R (Localization.AtPrime Q) (MvPolynomial.C c))
      rw [IsLocalization.lift_eq]; rfl
  calc Module.length (Localization.AtPrime Q) A_Q
      ≤ Module.length F A_Q := by
        have h := Submodule.length_le_length_restrictScalars F (⊤ : Submodule (Localization.AtPrime Q) A_Q)
        have h1 : Module.length (Localization.AtPrime Q) (⊤ : Submodule (Localization.AtPrime Q) A_Q) =
            Module.length (Localization.AtPrime Q) A_Q := Submodule.topEquiv.length_eq
        have h2 : Module.length F ((⊤ : Submodule (Localization.AtPrime Q) A_Q).restrictScalars F) =
            Module.length F A_Q := (Submodule.topEquiv (R := Localization.AtPrime Q) (M := A_Q)).restrictScalars F |>.length_eq
        rwa [h1, h2] at h
    _ = (Module.finrank F A_Q : ℕ∞) := Module.length_eq_finrank F A_Q

/-- Base change of a localized polynomial quotient `F[X] ⧸ I` from `F` to `K = AlgebraicClosure F`:
`K ⊗[F] A ≃ₗ[K] B`, preserving finiteness and `finrank`. -/
private lemma baseChange_algClosed_finrank_eq {F : Type*} [Field F] {a : ℕ}
    (I : Ideal (MvPolynomial (Fin a) F)) (M : Submonoid (MvPolynomial (Fin a) F))
    [Module.Finite F (Localization (M.map (Ideal.Quotient.mk I)))] :
    let K := AlgebraicClosure F
    let ι : MvPolynomial (Fin a) F →+* MvPolynomial (Fin a) K := MvPolynomial.map (algebraMap F K)
    let A := Localization (M.map (Ideal.Quotient.mk I))
    let B := Localization ((M.map ι).map (Ideal.Quotient.mk (I.map ι)))
    Module.Finite K B ∧ Module.finrank K B = Module.finrank F A := by
  intro K ι A B
  let R := MvPolynomial (Fin a) F
  let S := MvPolynomial (Fin a) K
  let M_I : Submonoid (R ⧸ I) := M.map (Ideal.Quotient.mk I)
  let M_S : Submonoid (S ⧸ I.map ι) := (M.map ι).map (Ideal.Quotient.mk (I.map ι))
  -- Build `fA : A →ₐ[F] B`
  let fR_B : R →+* B := ((algebraMap (S ⧸ I.map ι) B).comp (Ideal.Quotient.mk (I.map ι))).comp ι
  let fQ_B : (R ⧸ I) →+* B :=
    Ideal.Quotient.lift I fR_B (fun r hr => by
      change algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (ι r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr), map_zero])
  let fA : A →ₐ[F] B :=
    algHomOfRingHom
      (IsLocalization.lift (M := M_I) (g := fQ_B) (by
        rintro ⟨_, ⟨r, hr, rfl⟩⟩
        exact IsLocalization.map_units (M := M_S) B ⟨Ideal.Quotient.mk (I.map ι) (ι r), ⟨ι r, ⟨r, hr, rfl⟩, rfl⟩⟩))
      (fun c => by
        change IsLocalization.lift _ (algebraMap (R ⧸ I) A (Ideal.Quotient.mk I (MvPolynomial.C c))) = _
        rw [IsLocalization.lift_eq]
        change algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (ι (MvPolynomial.C c))) = _
        rw [MvPolynomial.map_C]; rfl)
  let fwd : TensorProduct F K A →ₐ[K] B :=
    Algebra.TensorProduct.lift (Algebra.ofId K B) fA (fun _ _ => Commute.all _ _)
  -- Build `bwd : B →ₐ[K] TensorProduct F K A`
  let toT_A : A →ₐ[F] TensorProduct F K A := Algebra.TensorProduct.includeRight
  let toT_R : R →ₐ[F] TensorProduct F K A :=
    toT_A.comp ((IsScalarTower.toAlgHom F (R ⧸ I) A).comp (Ideal.Quotient.mkₐ F I))
  let bwdS : S →ₐ[K] TensorProduct F K A :=
    MvPolynomial.aeval fun i => toT_R (MvPolynomial.X i)
  have hbwdS_ι : ∀ r : R, bwdS (ι r) = toT_R r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C]
      change bwdS (MvPolynomial.C (algebraMap F K c)) = toT_R (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C]
      change (algebraMap F K c) ⊗ₜ[F] (1 : A) = (1 : K) ⊗ₜ[F] (algebraMap F A c)
      rw [show algebraMap F K c = c • (1 : K) by rw [Algebra.smul_def, mul_one],
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
  let bwdQ : (S ⧸ I.map ι) →+* TensorProduct F K A :=
    Ideal.Quotient.lift (I.map ι) bwdS.toRingHom (fun s hs => by
      have hle : I.map ι ≤ RingHom.ker bwdS.toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        change bwdS (ι r) = 0
        rw [hbwdS_ι]
        change (1 : K) ⊗ₜ[F] (algebraMap (R ⧸ I) A (Ideal.Quotient.mk I r)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, TensorProduct.tmul_zero]
      exact hle hs)
  let bwd : B →ₐ[K] TensorProduct F K A :=
    algHomOfRingHom
      (IsLocalization.lift (M := M_S) (g := bwdQ) (by
        rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩⟩
        change IsUnit (bwdS (ι r))
        rw [hbwdS_ι]
        exact (IsLocalization.map_units (M := M_I) A ⟨Ideal.Quotient.mk I r, ⟨r, hr, rfl⟩⟩).map toT_A.toRingHom))
      (fun c => by
        change IsLocalization.lift _ (algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (MvPolynomial.C c))) = _
        rw [IsLocalization.lift_eq]
        exact MvPolynomial.aeval_C _ c)
  have hfb : fwd.comp bwd = AlgHom.id K B := by
    suffices hring : (fwd.comp bwd).toRingHom = (AlgHom.id K B).toRingHom by
      exact AlgHom.ext fun x => congrArg (fun f : B →+* B => f x) hring
    refine IsLocalization.ringHom_ext M_S ?_
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      change fwd (bwd (algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (MvPolynomial.C c)))) = _
      have hb : bwd (algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (MvPolynomial.C c))) =
          algebraMap K (TensorProduct F K A) c := AlgHom.commutes bwd c
      rw [hb, AlgHom.commutes fwd c]; rfl
    · intro i
      change fwd (bwd (algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (MvPolynomial.X i)))) = _
      have hb : bwd (algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (MvPolynomial.X i))) =
          (1 : K) ⊗ₜ[F] algebraMap (R ⧸ I) A (Ideal.Quotient.mk I (MvPolynomial.X i)) := by
        change IsLocalization.lift _ (algebraMap (S ⧸ I.map ι) B _) = _
        rw [IsLocalization.lift_eq]
        exact MvPolynomial.aeval_X _ i
      rw [hb]
      dsimp only [fwd]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change IsLocalization.lift _ (algebraMap (R ⧸ I) A (Ideal.Quotient.mk I (MvPolynomial.X i))) = _
      rw [IsLocalization.lift_eq]
      change algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (ι (MvPolynomial.X i))) = _
      rw [MvPolynomial.map_X]; rfl
  have hbf : bwd.comp fwd = AlgHom.id K (TensorProduct F K A) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun c => ?_) ?_
    · change bwd (fwd (algebraMap K (TensorProduct F K A) c)) = algebraMap K (TensorProduct F K A) c
      rw [AlgHom.commutes, AlgHom.commutes]
    suffices hring : ((bwd.comp fwd).restrictScalars F |>.comp Algebra.TensorProduct.includeRight).toRingHom =
        (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := A)).toRingHom by
      exact AlgHom.ext fun a => congrArg (fun f : A →+* TensorProduct F K A => f a) hring
    refine IsLocalization.ringHom_ext M_I ?_
    refine Ideal.Quotient.ringHom_ext ?_
    refine RingHom.ext fun r => ?_
    change bwd (fwd ((1 : K) ⊗ₜ[F] algebraMap (R ⧸ I) A (Ideal.Quotient.mk I r))) = toT_R r
    have h1 : fwd ((1 : K) ⊗ₜ[F] algebraMap (R ⧸ I) A (Ideal.Quotient.mk I r)) =
        algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (ι r)) := by
      dsimp only [fwd]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact IsLocalization.lift_eq _ _
    rw [h1]
    change IsLocalization.lift _ (algebraMap (S ⧸ I.map ι) B (Ideal.Quotient.mk (I.map ι) (ι r))) = _
    rw [IsLocalization.lift_eq]
    exact hbwdS_ι r
  let eqv : TensorProduct F K A ≃ₗ[K] B := (AlgEquiv.ofAlgHom fwd bwd hfb hbf).toLinearEquiv
  let basF : Module.Basis (Fin (Module.finrank F A)) F A := Module.finBasis F A
  let basK : Module.Basis (Fin (Module.finrank F A)) K (TensorProduct F K A) :=
    basF.baseChange K
  haveI : Module.Finite K (TensorProduct F K A) := Module.Finite.of_basis basK
  have hfin_B : Module.Finite K B := Module.Finite.equiv eqv
  have hrank : Module.finrank K B = Module.finrank F A := by
    rw [← eqv.finrank_eq, Module.finrank_eq_card_basis basK, Fintype.card_fin]
  exact ⟨hfin_B, hrank⟩

/-- Base change to `K = AlgebraicClosure F`: sum of local lengths at maximal minimal primes `Q`
over `F` is bounded by the sum of local lengths at a finite set of isolated zeros `p` over `K`. -/
private lemma baseChange_algClosed_length_le_sum {F : Type*} [Field F] {a : ℕ}
    (I : Ideal (MvPolynomial (Fin a) F))
    (primes : Finset (Ideal (MvPolynomial (Fin a) F)))
    (hmax : ∀ Q ∈ primes, Q.IsMaximal)
    (hmin : ∀ Q ∈ primes, Q ∈ I.minimalPrimes)
    (hfin : ∀ Q ∈ primes, Module.Finite F (MvPolynomial (Fin a) F ⧸ Q)) :
    let K := AlgebraicClosure F
    let ι : MvPolynomial (Fin a) F →+* MvPolynomial (Fin a) K := MvPolynomial.map (algebraMap F K)
    ∃ pts : Finset (Fin a → K),
      (∀ p ∈ pts, pointMaxIdeal p ∈ (I.map ι).minimalPrimes) ∧
      (∑ Q : primes,
        letI : Q.1.IsPrime := (hmax Q.1 Q.2).isPrime
        Module.length (Localization.AtPrime Q.1) (LocalizedModule Q.1.primeCompl (MvPolynomial (Fin a) F ⧸ I))) ≤
      ∑ p ∈ pts,
        Module.length (Localization.AtPrime (pointMaxIdeal p))
          (LocalizedModule (pointMaxIdeal p).primeCompl (MvPolynomial (Fin a) K ⧸ I.map ι)) := by
  classical
  intro K ι
  have hex_each : ∀ Q : primes, ∃ ptsQ : Finset (Fin a → K),
      (∀ p ∈ ptsQ, pointMaxIdeal p ∈ (I.map ι).minimalPrimes ∧ (pointMaxIdeal p).comap ι = Q.1) ∧
      (letI : Q.1.IsPrime := (hmax Q.1 Q.2).isPrime
       Module.length (Localization.AtPrime Q.1) (LocalizedModule Q.1.primeCompl (MvPolynomial (Fin a) F ⧸ I)) ≤
         ∑ p ∈ ptsQ, Module.length (Localization.AtPrime (pointMaxIdeal p))
           (LocalizedModule (pointMaxIdeal p).primeCompl (MvPolynomial (Fin a) K ⧸ I.map ι))) := by
    intro Q
    haveI : Q.1.IsMaximal := hmax Q.1 Q.2
    haveI : Module.Finite F (MvPolynomial (Fin a) F ⧸ Q.1) := hfin Q.1 Q.2
    obtain ⟨hfin_A, hlen_A⟩ := finite_localization_of_minimal_maximal I Q.1 (hmin Q.1 Q.2)
    haveI : Module.Finite F (Localization (Q.1.primeCompl.map (Ideal.Quotient.mk I))) := hfin_A
    obtain ⟨hfin_B, hrank_B⟩ := baseChange_algClosed_finrank_eq I Q.1.primeCompl
    haveI : Module.Finite K (Localization ((Q.1.primeCompl.map ι).map (Ideal.Quotient.mk (I.map ι)))) := hfin_B
    obtain ⟨ptsQ, hptsQ_prop, hptsQ_sum⟩ :=
      artinian_algClosed_finrank_eq_sum_length (I.map ι) (Q.1.primeCompl.map ι)
    refine ⟨ptsQ, fun p hp => ⟨(hptsQ_prop p hp).1, ?_⟩, ?_⟩
    · have hdisj := (hptsQ_prop p hp).2
      have hle_Q : (pointMaxIdeal p).comap ι ≤ Q.1 := by
        intro r hr
        by_contra hrQ
        exact Set.disjoint_left.mp hdisj ⟨r, hrQ, rfl⟩ hr
      have hI_le : I ≤ (pointMaxIdeal p).comap ι :=
        le_trans Ideal.le_comap_map (Ideal.comap_mono (hptsQ_prop p hp).1.1.2)
      exact le_antisymm hle_Q ((hmin Q.1 Q.2).2 ⟨Ideal.IsPrime.comap _, hI_le⟩ hle_Q)
    · rw [← hptsQ_sum, hrank_B]
      exact hlen_A
  choose ptsOf hptsOf_prop hptsOf_le using hex_each
  let pts : Finset (Fin a → K) := Finset.univ.biUnion ptsOf
  refine ⟨pts, fun p hp => ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hp with ⟨Q, _, hpQ⟩
    exact (hptsOf_prop Q p hpQ).1
  · have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset primes) : Set primes) ptsOf := by
      intro Q₁ _ Q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (hptsOf_prop Q₁ p hp₁).2
      have h2 := (hptsOf_prop Q₂ p hp₂).2
      exact hne (Subtype.ext (h1.symm.trans h2))
    rw [Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum fun Q _ => hptsOf_le Q

/-- Bézout inequality over any characteristic-zero field `F` at maximal minimal primes with
finite residue fields. -/
lemma bezout_over_field_of_maximal_primes {F : Type*} [Field F] [CharZero F]
    {a m d : ℕ} (hd : 1 ≤ d)
    (g : Fin m → MvPolynomial (Fin a) F)
    (hdeg : ∀ j : Fin m, (g j).totalDegree ≤ d)
    (primes : Finset (Ideal (MvPolynomial (Fin a) F)))
    (hmax : ∀ Q ∈ primes, Q.IsMaximal)
    (hmin : ∀ Q ∈ primes, Q ∈ (Ideal.span (Set.range g)).minimalPrimes)
    (hfin : ∀ Q ∈ primes, Module.Finite F (MvPolynomial (Fin a) F ⧸ Q)) :
    (∑ Q : primes,
      letI : Q.1.IsPrime := (hmax Q.1 Q.2).isPrime
      Module.length (Localization.AtPrime Q.1)
        (LocalizedModule Q.1.primeCompl (MvPolynomial (Fin a) F ⧸ Ideal.span (Set.range g)))) ≤
      (d ^ a : ℕ∞) := by
  let K := AlgebraicClosure F
  let ι : MvPolynomial (Fin a) F →+* MvPolynomial (Fin a) K := MvPolynomial.map (algebraMap F K)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨pts, hpts_min, hsum_le⟩ :=
    baseChange_algClosed_length_le_sum (Ideal.span (Set.range g)) primes hmax hmin hfin
  have hmap_span : (Ideal.span (Set.range g)).map ι = Ideal.span (Set.range (ι ∘ g)) := by
    rw [Ideal.map_span, ← Set.range_comp]
  have hdegK : ∀ j : Fin m, ((ι ∘ g) j).totalDegree ≤ d := fun j => by
    have hle : (MvPolynomial.map (algebraMap F K) (g j)).totalDegree ≤ (g j).totalDegree := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro s hs
      exact Finset.le_sup (f := fun s : Fin a →₀ ℕ => s.sum fun _ e => e)
        (MvPolynomial.support_map_subset _ _ hs)
    exact le_trans hle (hdeg j)
  have hpts_min' : ∀ p ∈ pts, pointMaxIdeal p ∈ (Ideal.span (Set.range (ι ∘ g))).minimalPrimes := by
    intro p hp; rw [← hmap_span]; exact hpts_min p hp
  have hbez := prop_bezout hd (ι ∘ g) hdegK pts hpts_min'
  calc _ ≤ _ := hsum_le
    _ = ∑ p ∈ pts, Module.length (Localization.AtPrime (pointMaxIdeal p))
          (LocalizedModule (pointMaxIdeal p).primeCompl
            (MvPolynomial (Fin a) K ⧸ Ideal.span (Set.range (ι ∘ g)))) := by
        rw [hmap_span]
    _ ≤ (d ^ a : ℕ∞) := hbez

/-- Euclidean decomposition of `K[X_0,…,X_{a-1}]` as a free module of rank `∏ i, q i` over
itself via the monomial power map `φ : X_i ↦ X_i ^ (q i)`. -/
private lemma mvPolynomial_pow_decomp {K : Type*} [Field K] {a : ℕ}
    (q : Fin a → ℕ) (hq : ∀ i, 1 ≤ q i) :
    let S := MvPolynomial (Fin a) K
    let φ : S →ₐ[K] S := MvPolynomial.aeval (fun i => (MvPolynomial.X i : S) ^ (q i))
    let RIdx := ∀ i : Fin a, Fin (q i)
    ∃ e : S ≃ₗ[K] (RIdx → S),
      (∀ f : RIdx → S,
        e.symm f = ∑ r : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (f r)) ∧
      (∀ (a₀ p : S) (r : RIdx), e (φ a₀ * p) r = a₀ * e p r) := by
  classical
  intro S φ RIdx
  let quotExp : (Fin a →₀ ℕ) → (Fin a →₀ ℕ) := fun s =>
    Finsupp.equivFunOnFinite.symm (fun i => s i / q i)
  let remExp : (Fin a →₀ ℕ) → RIdx := fun s i =>
    ⟨s i % q i, Nat.mod_lt (s i) (hq i)⟩
  let combineExp : (Fin a →₀ ℕ) → RIdx → (Fin a →₀ ℕ) := fun d r =>
    Finsupp.equivFunOnFinite.symm (fun i => q i * d i + (r i).1)
  have hcomb_qr : ∀ s : Fin a →₀ ℕ, combineExp (quotExp s) (remExp s) = s := by
    intro s; ext i
    change q i * (s i / q i) + s i % q i = s i
    exact Nat.div_add_mod (s i) (q i)
  have hquot_comb : ∀ (d : Fin a →₀ ℕ) (r : RIdx), quotExp (combineExp d r) = d := by
    intro d r; ext i
    change (q i * d i + (r i).1) / q i = d i
    rw [Nat.mul_add_div (hq i), Nat.div_eq_of_lt (r i).2, add_zero]
  have hrem_comb : ∀ (d : Fin a →₀ ℕ) (r : RIdx), remExp (combineExp d r) = r := by
    intro d r; ext i
    change (q i * d i + (r i).1) % q i = (r i).1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r i).2]
  have hφ_mon : ∀ (d : Fin a →₀ ℕ) (c : K),
      φ (MvPolynomial.monomial d c) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => q i * d i)) c := by
    intro d c
    rw [MvPolynomial.monomial_eq, map_mul]
    dsimp only [φ]
    rw [MvPolynomial.aeval_C, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, MvPolynomial.aeval_X, ← pow_mul]
    rfl
  have hmul_mon : ∀ (r : RIdx) (d : Fin a →₀ ℕ) (c : K),
      (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (MvPolynomial.monomial d c) =
        MvPolynomial.monomial (combineExp d r) c := by
    intro r d c
    rw [hφ_mon, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
    rw [← mul_assoc, mul_comm (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) (MvPolynomial.C c),
      mul_assoc]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (MvPolynomial.X i : S) ^ (r i).1 * (MvPolynomial.X i : S) ^ (q i * d i) =
      (MvPolynomial.X i : S) ^ (q i * d i + (r i).1)
    rw [← pow_add, add_comm]
  have hcoeff_fwd : ∀ (p : S) (r : RIdx) (d : Fin a →₀ ℕ),
      (∑ s ∈ p.support, if remExp s = r then MvPolynomial.monomial (quotExp s) (p.coeff s) else 0).coeff d =
        p.coeff (combineExp d r) := by
    intro p r d
    rw [MvPolynomial.coeff_sum]
    by_cases hmem : combineExp d r ∈ p.support
    · rw [Finset.sum_eq_single (combineExp d r)]
      · rw [hrem_comb, if_pos rfl, hquot_comb, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro s _ hne
        split_ifs with h1
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro hq; apply hne; rw [← hcomb_qr s, hq, h1]
        · simp
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun s hs => ?_
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro hq; apply hmem; rw [hq, ← h1, hcomb_qr]; exact hs
      · simp
  let fwd : S →ₗ[K] (RIdx → S) :=
    { toFun := fun p r => ∑ s ∈ p.support,
        if remExp s = r then MvPolynomial.monomial (quotExp s) (p.coeff s) else 0
      map_add' := fun p₁ p₂ => by
        funext r; apply MvPolynomial.ext; intro d
        change (∑ s ∈ (p₁ + p₂).support,
            if remExp s = r then MvPolynomial.monomial (quotExp s) ((p₁ + p₂).coeff s) else 0).coeff d =
          ((∑ s ∈ p₁.support, if remExp s = r then MvPolynomial.monomial (quotExp s) (p₁.coeff s) else 0) +
           (∑ s ∈ p₂.support, if remExp s = r then MvPolynomial.monomial (quotExp s) (p₂.coeff s) else 0)).coeff d
        rw [hcoeff_fwd, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hcoeff_fwd, hcoeff_fwd]
      map_smul' := fun k p => by
        funext r; apply MvPolynomial.ext; intro d
        change (∑ s ∈ (k • p).support,
            if remExp s = r then MvPolynomial.monomial (quotExp s) ((k • p).coeff s) else 0).coeff d =
          (k • ∑ s ∈ p.support, if remExp s = r then MvPolynomial.monomial (quotExp s) (p.coeff s) else 0).coeff d
        rw [hcoeff_fwd, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, hcoeff_fwd] }
  have hfwd_mon : ∀ (s : Fin a →₀ ℕ) (c : K) (r : RIdx),
      fwd (MvPolynomial.monomial s c) r =
        if remExp s = r then MvPolynomial.monomial (quotExp s) c else 0 := fun s c r => by
    apply MvPolynomial.ext; intro d
    change (∑ t ∈ (MvPolynomial.monomial s c).support,
      if remExp t = r then MvPolynomial.monomial (quotExp t) ((MvPolynomial.monomial s c).coeff t) else 0).coeff d = _
    rw [hcoeff_fwd, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h3
    · rw [MvPolynomial.coeff_monomial, if_pos]; rw [← h1, hquot_comb]
    · exfalso; apply h2; rw [← h1, hrem_comb]
    · rw [MvPolynomial.coeff_monomial, if_neg]; intro hq; apply h1; rw [← hcomb_qr s, ← hq, h3]
    · simp
  let bwd : (RIdx → S) →ₗ[K] S :=
    { toFun := fun f => ∑ r : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (f r)
      map_add' := fun f g => by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum] }
  have hbwd_mul : ∀ (a₀ : S) (f : RIdx → S), bwd (fun r => a₀ * f r) = φ a₀ * bwd f := by
    intro a₀ f
    change ∑ r : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (a₀ * f r) =
      φ a₀ * ∑ r : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (f r)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul]; ring
  have hleft : Function.LeftInverse bwd fwd := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial s c =>
      change ∑ r : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) *
        φ (fwd (MvPolynomial.monomial s c) r) = MvPolynomial.monomial s c
      simp only [hfwd_mon]
      rw [Finset.sum_eq_single (remExp s)]
      · rw [if_pos rfl, hmul_mon, hcomb_qr]
      · intro r _ hr; rw [if_neg hr.symm, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂]
  have hright : Function.RightInverse bwd fwd := by
    intro f
    funext r₀
    have hsingle : ∀ (r : RIdx) (p : S),
        fwd ((∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ p) r₀ =
          if r = r₀ then p else 0 := by
      intro r p
      induction p using MvPolynomial.induction_on' with
      | monomial d c =>
        rw [hmul_mon, hfwd_mon, hrem_comb, hquot_comb]
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, mul_add, map_add, Pi.add_apply, hp₁, hp₂]
        split_ifs <;> simp
    change fwd (∑ r : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (f r)) r₀ = f r₀
    rw [map_sum, Finset.sum_apply]
    simp only [hsingle]
    simp
  let e : S ≃ₗ[K] (RIdx → S) := LinearEquiv.ofLinear fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)
  refine ⟨e, fun f => rfl, fun a₀ p r => ?_⟩
  have h1 : bwd (fun r' => a₀ * e p r') = bwd (e (φ a₀ * p)) := by
    rw [hbwd_mul]
    change φ a₀ * bwd (fwd p) = bwd (fwd (φ a₀ * p))
    rw [hleft p, hleft (φ a₀ * p)]
  exact (congrFun (e.symm.injective h1) r).symm

/-- Pushing forward a localized quotient of `K[X_0,…,X_{a-1}]` along `φ : X_i ↦ X_i ^ (q i)`
produces a free module of rank `∏ i, q i` over the source localization. -/
private lemma monomial_pow_free_rank {K : Type*} [Field K] {a : ℕ}
    (q : Fin a → ℕ) (hq : ∀ i, 1 ≤ q i)
    (I : Ideal (MvPolynomial (Fin a) K)) (M : Submonoid (MvPolynomial (Fin a) K))
    [Module.Finite K (Localization (M.map (Ideal.Quotient.mk I)))] :
    let S := MvPolynomial (Fin a) K
    let φ : S →ₐ[K] S := MvPolynomial.aeval (fun i => (MvPolynomial.X i : S) ^ (q i))
    let A := Localization (M.map (Ideal.Quotient.mk I))
    let B := Localization ((M.map φ.toRingHom).map (Ideal.Quotient.mk (I.map φ.toRingHom)))
    Module.Finite K B ∧ Module.finrank K B = (∏ i : Fin a, q i) * Module.finrank K A := by
  classical
  intro S φ A B
  let RIdx := ∀ i : Fin a, Fin (q i)
  let M_I : Submonoid (S ⧸ I) := M.map (Ideal.Quotient.mk I)
  let M_B : Submonoid (S ⧸ I.map φ.toRingHom) := (M.map φ.toRingHom).map (Ideal.Quotient.mk (I.map φ.toRingHom))
  let toA : S →ₐ[K] A := (IsScalarTower.toAlgHom K (S ⧸ I) A).comp (Ideal.Quotient.mkₐ K I)
  let toB : S →ₐ[K] B := (IsScalarTower.toAlgHom K (S ⧸ I.map φ.toRingHom) B).comp (Ideal.Quotient.mkₐ K (I.map φ.toRingHom))
  obtain ⟨e, he_symm, he_mul⟩ := mvPolynomial_pow_decomp (K := K) q hq
  -- Induced `K`-algebra map `fA_B : A →ₐ[K] B` from `φ`
  let fQ_B : (S ⧸ I) →+* B :=
    Ideal.Quotient.lift I (toB.toRingHom.comp φ.toRingHom) (fun r hr => by
      change algebraMap (S ⧸ I.map φ.toRingHom) B (Ideal.Quotient.mk (I.map φ.toRingHom) (φ.toRingHom r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ.toRingHom hr), map_zero])
  let fA_B : A →ₐ[K] B :=
    algHomOfRingHom
      (IsLocalization.lift (M := M_I) (g := fQ_B) (by
        rintro ⟨_, ⟨r, hr, rfl⟩⟩
        exact IsLocalization.map_units (M := M_B) B
          ⟨Ideal.Quotient.mk (I.map φ.toRingHom) (φ r), ⟨φ r, ⟨r, hr, rfl⟩, rfl⟩⟩))
      (fun c => by
        change IsLocalization.lift _ (algebraMap (S ⧸ I) A (Ideal.Quotient.mk I (MvPolynomial.C c))) = _
        rw [IsLocalization.lift_eq]
        change toB (φ (algebraMap K S c)) = algebraMap K B c
        rw [AlgHom.commutes, AlgHom.commutes])
  have hfA_B_toA : ∀ s : S, fA_B (toA s) = toB (φ s) := fun s => IsLocalization.lift_eq _ _
  -- Show `e` sends `I.map φ` into `{ f | ∀ r, f r ∈ I }`
  have he_mem_I : ∀ s ∈ I.map φ.toRingHom, ∀ r : RIdx, e s r ∈ I := by
    intro s hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨a₀, ha₀, rfl⟩ r
      have h1 : e (φ a₀ * 1) r = a₀ * e 1 r := he_mul a₀ 1 r
      rw [mul_one] at h1
      change e (φ a₀) r ∈ I
      rw [h1]; exact I.mul_mem_right _ ha₀
    · intro r; simp
    · intro x y _ _ hx hy r; rw [map_add, Pi.add_apply]; exact I.add_mem (hx r) (hy r)
    · intro b x _ hx r
      have hx_eq : x = ∑ r' : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r' i).1) * φ (e x r') := by
        rw [← he_symm]; exact (e.symm_apply_apply x).symm
      have hbx : b * x = ∑ r' : RIdx, φ (e x r') * (b * ∏ i : Fin a, (MvPolynomial.X i : S) ^ (r' i).1) := by
        conv_lhs => rw [hx_eq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => by ring
      change e (b * x) r ∈ I
      rw [hbx, map_sum, Finset.sum_apply]
      refine I.sum_mem fun r' _ => ?_
      rw [he_mul]; exact I.mul_mem_right _ (hx r')
  -- Descend `toA ∘ e` to `fwdQ : (S ⧸ I.map φ) →ₗ[K] (RIdx → A)`
  let fwdQ : (S ⧸ I.map φ.toRingHom) →ₗ[K] (RIdx → A) :=
    Submodule.liftQ ((I.map φ.toRingHom).restrictScalars K)
      { toFun := fun s r => toA (e s r)
        map_add' := fun x y => by ext r; simp
        map_smul' := fun c x => by ext r; simp }
      (fun s hs => by
        ext r
        change algebraMap (S ⧸ I) A (Ideal.Quotient.mk I (e s r)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (he_mem_I s hs r), map_zero])
  have hfwdQ_mk : ∀ (s : S) (r : RIdx), fwdQ (Ideal.Quotient.mk (I.map φ.toRingHom) s) r = toA (e s r) :=
    fun _ _ => rfl
  have hfwdQ_mul : ∀ (a₀ : S) (q : S ⧸ I.map φ.toRingHom) (r : RIdx),
      fwdQ (Ideal.Quotient.mk (I.map φ.toRingHom) (φ a₀) * q) r = toA a₀ * fwdQ q r := by
    intro a₀ q r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, hfwdQ_mk, hfwdQ_mk, he_mul, map_mul]
  -- Define `bwdLoc : (RIdx → A) →ₗ[K] B`
  let bwdLoc : (RIdx → A) →ₗ[K] B :=
    { toFun := fun f => ∑ r : RIdx, (∏ i : Fin a, toB (MvPolynomial.X i) ^ (r i).1) * fA_B (f r)
      map_add' := fun f g => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp only [RingHom.id_apply, Pi.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum] }
  -- Helper: unit inverse of `toA m` for `m ∈ M`
  let invA (m : M) : A :=
    (((IsLocalization.map_units (M := M_I) A ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩).unit⁻¹ : Aˣ) : A)
  have hinvA_mul : ∀ m : M, invA m * toA m.1 = 1 := fun m => by
    have hu := IsLocalization.map_units (M := M_I) A ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩
    have h1 : ((hu.unit⁻¹ : Aˣ) : A) * ((hu.unit : Aˣ) : A) = 1 := Units.inv_mul hu.unit
    simpa [invA, toA] using h1
  have htoA_inv : ∀ m : M, toA m.1 * invA m = 1 := fun m => by
    have hu := IsLocalization.map_units (M := M_I) A ⟨Ideal.Quotient.mk I m.1, ⟨m.1, m.2, rfl⟩⟩
    have h1 : ((hu.unit : Aˣ) : A) * ((hu.unit⁻¹ : Aˣ) : A) = 1 := Units.mul_inv hu.unit
    simpa [invA, toA] using h1
  have hsurjB : ∀ x : B, ∃ (q : S ⧸ I.map φ.toRingHom) (m : M),
      x * toB (φ m.1) = algebraMap (S ⧸ I.map φ.toRingHom) B q := by
    intro x
    obtain ⟨⟨q, ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩⟩⟩, hxq⟩ := IsLocalization.surj M_B x
    exact ⟨q, ⟨m, hm⟩, hxq⟩
  have hwd : ∀ (x : B) (q₁ q₂ : S ⧸ I.map φ.toRingHom) (m₁ m₂ : M),
      x * toB (φ m₁.1) = algebraMap (S ⧸ I.map φ.toRingHom) B q₁ →
      x * toB (φ m₂.1) = algebraMap (S ⧸ I.map φ.toRingHom) B q₂ →
      ∀ r : RIdx, invA m₁ * fwdQ q₁ r = invA m₂ * fwdQ q₂ r := by
    intro x q₁ q₂ m₁ m₂ h₁ h₂ r
    have heqB : algebraMap (S ⧸ I.map φ.toRingHom) B (q₁ * Ideal.Quotient.mk (I.map φ.toRingHom) (φ m₂.1)) =
        algebraMap (S ⧸ I.map φ.toRingHom) B (q₂ * Ideal.Quotient.mk (I.map φ.toRingHom) (φ m₁.1)) := by
      rw [map_mul, map_mul]
      change algebraMap (S ⧸ I.map φ.toRingHom) B q₁ * toB (φ m₂.1) =
        algebraMap (S ⧸ I.map φ.toRingHom) B q₂ * toB (φ m₁.1)
      rw [← h₁, ← h₂]; ring
    obtain ⟨⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩⟩, hcomm⟩ := (IsLocalization.eq_iff_exists M_B B).mp heqB
    have hcomm' : Ideal.Quotient.mk (I.map φ.toRingHom) (φ u) *
          (Ideal.Quotient.mk (I.map φ.toRingHom) (φ m₂.1) * q₁) =
        Ideal.Quotient.mk (I.map φ.toRingHom) (φ u) *
          (Ideal.Quotient.mk (I.map φ.toRingHom) (φ m₁.1) * q₂) := by
      change Ideal.Quotient.mk (I.map φ.toRingHom) (φ.toRingHom u) * _ =
        Ideal.Quotient.mk (I.map φ.toRingHom) (φ.toRingHom u) * _
      simpa only [mul_comm q₁, mul_comm q₂] using hcomm
    have hf := congrFun (congrArg fwdQ hcomm') r
    rw [hfwdQ_mul, hfwdQ_mul, hfwdQ_mul, hfwdQ_mul] at hf
    calc invA m₁ * fwdQ q₁ r
        = invA ⟨u, hu⟩ * invA m₁ * invA m₂ * (toA u * (toA m₂.1 * fwdQ q₁ r)) := by
          calc invA m₁ * fwdQ q₁ r
              = (invA ⟨u, hu⟩ * toA u) * (invA m₂ * toA m₂.1) * (invA m₁ * fwdQ q₁ r) := by
                rw [hinvA_mul ⟨u, hu⟩, hinvA_mul m₂, one_mul, one_mul]
            _ = invA ⟨u, hu⟩ * invA m₁ * invA m₂ * (toA u * (toA m₂.1 * fwdQ q₁ r)) := by ring
      _ = invA ⟨u, hu⟩ * invA m₁ * invA m₂ * (toA u * (toA m₁.1 * fwdQ q₂ r)) := by rw [hf]
      _ = invA m₂ * fwdQ q₂ r := by
          calc invA ⟨u, hu⟩ * invA m₁ * invA m₂ * (toA u * (toA m₁.1 * fwdQ q₂ r))
              = (invA ⟨u, hu⟩ * toA u) * (invA m₁ * toA m₁.1) * (invA m₂ * fwdQ q₂ r) := by ring
            _ = invA m₂ * fwdQ q₂ r := by rw [hinvA_mul ⟨u, hu⟩, hinvA_mul m₁, one_mul, one_mul]
  let fwdFun (x : B) : RIdx → A :=
    let h := hsurjB x
    fun r => invA (Classical.choose (Classical.choose_spec h)) * fwdQ (Classical.choose h) r
  have hfwdFun_eq : ∀ (x : B) (q : S ⧸ I.map φ.toRingHom) (m : M),
      x * toB (φ m.1) = algebraMap (S ⧸ I.map φ.toRingHom) B q →
      ∀ r : RIdx, fwdFun x r = invA m * fwdQ q r := by
    intro x q m hxm r
    exact hwd x _ q _ m (Classical.choose_spec (Classical.choose_spec (hsurjB x))) hxm r
  -- `bwdLoc` is left and right inverse to `fwdFun` (and hence `fwdFun` is `K`-linear!)
  have hbwd_fwd : ∀ x : B, bwdLoc (fwdFun x) = x := by
    intro x
    obtain ⟨q, m, hxm⟩ := hsurjB x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmul_b : bwdLoc (fwdFun x) * toB (φ m.1) = x * toB (φ m.1) := by
      rw [hxm]
      change (∑ r : RIdx, (∏ i : Fin a, toB (MvPolynomial.X i) ^ (r i).1) * fA_B (fwdFun x r)) *
        toB (φ m.1) = toB s
      rw [Finset.sum_mul]
      have hterm : ∀ r : RIdx,
          ((∏ i : Fin a, toB (MvPolynomial.X i) ^ (r i).1) * fA_B (fwdFun x r)) * toB (φ m.1) =
            toB ((∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (e s r)) := by
        intro r
        rw [hfwdFun_eq x _ m hxm r, hfwdQ_mk, mul_assoc, ← hfA_B_toA m.1, ← map_mul]
        have h1 : invA m * toA (e s r) * toA m.1 = toA (e s r) := by
          calc invA m * toA (e s r) * toA m.1 = (invA m * toA m.1) * toA (e s r) := by ring
            _ = toA (e s r) := by rw [hinvA_mul m, one_mul]
        rw [h1, hfA_B_toA, map_mul, map_prod]
        simp only [map_pow]
      simp_rw [hterm, ← map_sum]
      congr 1
      rw [← he_symm, e.symm_apply_apply]
    have hu : IsUnit (toB (φ m.1)) :=
      IsLocalization.map_units (M := M_B) B
        ⟨Ideal.Quotient.mk (I.map φ.toRingHom) (φ m.1), ⟨φ m.1, ⟨m.1, m.2, rfl⟩, rfl⟩⟩
    exact hu.mul_right_cancel hmul_b
  have hfwd_bwd : ∀ f : RIdx → A, fwdFun (bwdLoc f) = f := by
    intro f
    have hrep : ∀ r : RIdx, ∃ (a_r : S) (m_r : M), f r * toA m_r.1 = toA a_r := fun r => by
      obtain ⟨⟨q_r, ⟨_, ⟨m_r, hm_r, rfl⟩⟩⟩, hq_r⟩ := IsLocalization.surj M_I (f r)
      obtain ⟨a_r, rfl⟩ := Ideal.Quotient.mk_surjective q_r
      exact ⟨a_r, ⟨m_r, hm_r⟩, hq_r⟩
    choose aOf mOf hfm using hrep
    let mAll : M := ∏ r : RIdx, mOf r
    let mOther (r : RIdx) : S := ∏ r' ∈ Finset.univ.erase r, (mOf r').1
    have hmAll_eq : ∀ r : RIdx, mAll.1 = (mOf r).1 * mOther r := fun r => by
      have h1 : mAll.1 = ∏ r' : RIdx, (mOf r').1 := map_prod M.subtype _ _
      rw [h1]
      exact (Finset.mul_prod_erase Finset.univ (fun r' => (mOf r').1) (Finset.mem_univ r)).symm
    let numS : S := ∑ r : RIdx, (∏ i : Fin a, (MvPolynomial.X i : S) ^ (r i).1) * φ (aOf r * mOther r)
    have hmul_eq : bwdLoc f * toB (φ mAll.1) = algebraMap (S ⧸ I.map φ.toRingHom) B
        (Ideal.Quotient.mk (I.map φ.toRingHom) numS) := by
      change (∑ r : RIdx, (∏ i : Fin a, toB (MvPolynomial.X i) ^ (r i).1) * fA_B (f r)) *
        toB (φ mAll.1) = toB numS
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← hfA_B_toA mAll.1, ← map_mul fA_B, hmAll_eq r, map_mul toA, ← mul_assoc, hfm r,
        ← map_mul toA, hfA_B_toA, map_mul toB, map_prod toB]
      simp only [map_pow]
    ext r
    rw [hfwdFun_eq (bwdLoc f) _ mAll hmul_eq r, hfwdQ_mk]
    have he_num : e numS r = aOf r * mOther r := by
      have h1 : numS = e.symm (fun r' => aOf r' * mOther r') := (he_symm _).symm
      rw [h1, e.apply_symm_apply]
    rw [he_num, map_mul]
    have hmul_fr : f r * toA mAll.1 = toA (aOf r) * toA (mOther r) := by
      rw [hmAll_eq r, map_mul, ← mul_assoc, hfm r]
    calc invA mAll * (toA (aOf r) * toA (mOther r))
        = invA mAll * (f r * toA mAll.1) := by rw [hmul_fr]
      _ = (invA mAll * toA mAll.1) * f r := by ring
      _ = f r := by rw [hinvA_mul mAll, one_mul]
  let eLoc : (RIdx → A) ≃ₗ[K] B :=
    { toFun := bwdLoc
      invFun := fwdFun
      left_inv := hfwd_bwd
      right_inv := hbwd_fwd
      map_add' := bwdLoc.map_add
      map_smul' := bwdLoc.map_smul }
  have hfin_B : Module.Finite K B := Module.Finite.equiv eLoc
  have hrank : Module.finrank K B = (∏ i : Fin a, q i) * Module.finrank K A := by
    rw [← eLoc.finrank_eq, Module.finrank_pi_fintype K, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_pi]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Fintype.card_fin (q i)
  exact ⟨hfin_B, hrank⟩


private lemma finite_quot_pointMaxIdeal {K : Type*} [Field K] {a : ℕ} (p : Fin a → K) :
    Module.Finite K (MvPolynomial (Fin a) K ⧸ pointMaxIdeal p) := by
  let f : K →ₗ[K] (MvPolynomial (Fin a) K ⧸ pointMaxIdeal p) :=
    (Ideal.Quotient.mkₐ K (pointMaxIdeal p)).toLinearMap.comp (Algebra.ofId K (MvPolynomial (Fin a) K)).toLinearMap
  refine Module.Finite.of_surjective f fun z => ?_
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨MvPolynomial.eval p g, ?_⟩
  change Ideal.Quotient.mk (pointMaxIdeal p) (MvPolynomial.C (MvPolynomial.eval p g)) =
    Ideal.Quotient.mk (pointMaxIdeal p) g
  rw [Ideal.Quotient.eq]
  change MvPolynomial.eval p (MvPolynomial.C (MvPolynomial.eval p g) - g) = 0
  simp

private lemma bidegree_bezout_weighted {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [CharZero Kbar]
    {l m : ℕ} (gK : Fin m → MvPolynomial (Fin (l + 1)) Kbar)
    (pts : Finset (Fin (l + 1) → Kbar))
    (hpts_min' : ∀ p ∈ pts, pointMaxIdeal p ∈ (Ideal.span (Set.range gK)).minimalPrimes)
    (q : Fin (l + 1) → ℕ) (hq : ∀ i, 1 ≤ q i) (D : ℕ) (hD : 1 ≤ D)
    (hqdeg : ∀ r : Fin m, ∀ s ∈ (gK r).support, (∑ i : Fin (l + 1), q i * s i) ≤ D) :
    ((∏ i : Fin (l + 1), q i : ℕ) : ℕ∞) *
      (∑ p ∈ pts, Module.length (Localization.AtPrime (pointMaxIdeal p))
        (LocalizedModule (pointMaxIdeal p).primeCompl
          (MvPolynomial (Fin (l + 1)) Kbar ⧸ Ideal.span (Set.range gK)))) ≤
      ((D ^ (l + 1) : ℕ) : ℕ∞) := by
  classical
  let S := MvPolynomial (Fin (l + 1)) Kbar
  let I_K : Ideal S := Ideal.span (Set.range gK)
  let φ : S →ₐ[Kbar] S := MvPolynomial.aeval (fun i => (MvPolynomial.X i : S) ^ (q i))
  have hmap_IK : I_K.map φ.toRingHom = Ideal.span (Set.range (fun r => φ (gK r))) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hdeg_φ : ∀ r : Fin m, (φ (gK r)).totalDegree ≤ D := by
    intro r
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro t ht
    have hlin : φ (gK r) = ∑ s ∈ (gK r).support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => q i * s i)) ((gK r).coeff s) := by
      conv_lhs => rw [MvPolynomial.as_sum (gK r)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul]
      dsimp only [φ]
      rw [MvPolynomial.aeval_C, MvPolynomial.monomial_eq]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, MvPolynomial.aeval_X, ← pow_mul]
      rfl
    rw [hlin] at ht
    have ht_mem := MvPolynomial.support_sum ht
    rcases Finset.mem_biUnion.mp ht_mem with ⟨s, hs, ht_s⟩
    have ht_eq : t = Finsupp.equivFunOnFinite.symm (fun i => q i * s i) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht_s)
    rw [ht_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hqdeg r s hs
  have hex_y : ∀ p : pts, ∃ ptsP : Finset (Fin (l + 1) → Kbar),
      (∀ y ∈ ptsP, pointMaxIdeal y ∈ (I_K.map φ.toRingHom).minimalPrimes ∧
        (fun i => (y i) ^ (q i)) = p.1) ∧
      ((∏ i : Fin (l + 1), q i : ℕ) : ℕ∞) *
        Module.length (Localization.AtPrime (pointMaxIdeal p.1))
          (LocalizedModule (pointMaxIdeal p.1).primeCompl (S ⧸ I_K)) =
        ∑ y ∈ ptsP, Module.length (Localization.AtPrime (pointMaxIdeal y))
          (LocalizedModule (pointMaxIdeal y).primeCompl (S ⧸ I_K.map φ.toRingHom)) := by
    intro p
    haveI : (pointMaxIdeal p.1).IsMaximal := pointMaxIdeal_isMaximal p.1
    haveI : Module.Finite Kbar (S ⧸ pointMaxIdeal p.1) := finite_quot_pointMaxIdeal p.1
    obtain ⟨hfin_A, _⟩ := finite_localization_of_minimal_maximal I_K (pointMaxIdeal p.1) (hpts_min' p.1 p.2)
    haveI : Module.Finite Kbar (Localization ((pointMaxIdeal p.1).primeCompl.map (Ideal.Quotient.mk I_K))) := hfin_A
    let A_p := Localization ((pointMaxIdeal p.1).primeCompl.map (Ideal.Quotient.mk I_K))
    let alg_p : Localization.AtPrime (pointMaxIdeal p.1) →+* A_p :=
      IsLocalization.lift (M := (pointMaxIdeal p.1).primeCompl)
        (g := (algebraMap (S ⧸ I_K) A_p).comp (Ideal.Quotient.mk I_K)) fun m =>
          IsLocalization.map_units (M := (pointMaxIdeal p.1).primeCompl.map (Ideal.Quotient.mk I_K)) A_p
            ⟨Ideal.Quotient.mk I_K m.1, ⟨m.1, m.2, rfl⟩⟩
    letI : Algebra (Localization.AtPrime (pointMaxIdeal p.1)) A_p := alg_p.toAlgebra
    haveI : IsScalarTower Kbar (Localization.AtPrime (pointMaxIdeal p.1)) A_p :=
      IsScalarTower.of_algebraMap_eq fun c => by
        change algebraMap (S ⧸ I_K) A_p (Ideal.Quotient.mk I_K (MvPolynomial.C c)) =
          alg_p (algebraMap S (Localization.AtPrime (pointMaxIdeal p.1)) (MvPolynomial.C c))
        rw [IsLocalization.lift_eq]; rfl
    have hlen_A : Module.length (Localization.AtPrime (pointMaxIdeal p.1))
        (LocalizedModule (pointMaxIdeal p.1).primeCompl (S ⧸ I_K)) = (Module.finrank Kbar A_p : ℕ∞) := by
      rw [length_localizedModule_quotient_eq_localization I_K (pointMaxIdeal p.1).primeCompl,
        length_eq_finrank_of_local_algClosed p.1 A_p]
    obtain ⟨hfin_B, hrank_B⟩ := monomial_pow_free_rank q hq I_K (pointMaxIdeal p.1).primeCompl
    haveI : Module.Finite Kbar (Localization (((pointMaxIdeal p.1).primeCompl.map φ.toRingHom).map
        (Ideal.Quotient.mk (I_K.map φ.toRingHom)))) := hfin_B
    obtain ⟨ptsP, hptsP_prop, hptsP_sum⟩ :=
      artinian_algClosed_finrank_eq_sum_length (I_K.map φ.toRingHom)
        ((pointMaxIdeal p.1).primeCompl.map φ.toRingHom)
    refine ⟨ptsP, fun y hy => ⟨(hptsP_prop y hy).1, ?_⟩, ?_⟩
    · ext i
      have hdisj := (hptsP_prop y hy).2
      by_contra hne
      have hmem_compl : MvPolynomial.X i - MvPolynomial.C ((y i) ^ (q i)) ∈ (pointMaxIdeal p.1).primeCompl := by
        change MvPolynomial.eval p.1 (MvPolynomial.X i - MvPolynomial.C ((y i) ^ (q i))) ≠ 0
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_ne_zero]
        exact Ne.symm hne
      have hmem_y : φ (MvPolynomial.X i - MvPolynomial.C ((y i) ^ (q i))) ∈ pointMaxIdeal y := by
        change MvPolynomial.eval y (φ (MvPolynomial.X i - MvPolynomial.C ((y i) ^ (q i)))) = 0
        dsimp only [φ, S]
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_sub, map_pow, MvPolynomial.eval_X,
          MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, sub_self]
      exact Set.disjoint_left.mp hdisj ⟨_, hmem_compl, rfl⟩ hmem_y
    · rw [hlen_A, ← Nat.cast_mul, ← hrank_B, hptsP_sum]
  choose ptsOf hptsOf_prop hptsOf_eq using hex_y
  let allPts : Finset (Fin (l + 1) → Kbar) := Finset.univ.biUnion ptsOf
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset pts) : Set pts) ptsOf := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne (Subtype.ext ((hptsOf_prop p₁ y hy₁).2.symm.trans (hptsOf_prop p₂ y hy₂).2))
  have hmin_all : ∀ y ∈ allPts, pointMaxIdeal y ∈ (Ideal.span (Set.range (fun r => φ (gK r)))).minimalPrimes := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨p, _, hyp⟩
    rw [← hmap_IK]; exact (hptsOf_prop p y hyp).1
  have hbez := prop_bezout hD (fun r => φ (gK r)) hdeg_φ allPts hmin_all
  rw [Finset.mul_sum, ← Finset.sum_attach pts]
  calc ∑ p ∈ pts.attach, ((∏ i : Fin (l + 1), q i : ℕ) : ℕ∞) *
          Module.length (Localization.AtPrime (pointMaxIdeal p.1))
            (LocalizedModule (pointMaxIdeal p.1).primeCompl (S ⧸ I_K))
      = ∑ p : pts, ∑ y ∈ ptsOf p,
          Module.length (Localization.AtPrime (pointMaxIdeal y))
            (LocalizedModule (pointMaxIdeal y).primeCompl (S ⧸ I_K.map φ.toRingHom)) := by
        refine Finset.sum_congr rfl fun p _ => hptsOf_eq p
    _ = ∑ y ∈ allPts, Module.length (Localization.AtPrime (pointMaxIdeal y))
          (LocalizedModule (pointMaxIdeal y).primeCompl (S ⧸ Ideal.span (Set.range (fun r => φ (gK r))))) := by
        rw [Finset.sum_biUnion hdisj, hmap_IK]
    _ ≤ ((D ^ (l + 1) : ℕ) : ℕ∞) := hbez

/-- Bidegree Bézout bound over any characteristic-zero field `F`: if generators in
`F[X₀, X₁, …, X_l]` have `X₀`-degree `≤ J - 1` and `(X₁,…,X_l)`-total-degree `≤ K`, then
the sum of local lengths at maximal minimal primes with finite residue fields is at most
`4 ^ (l + 1) * K ^ l * J`. -/
lemma bidegree_bezout_over_field {F : Type*} [Field F] [CharZero F]
    {l m K J : ℕ} (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (g : Fin m → MvPolynomial (Fin (l + 1)) F)
    (hdeg_z : ∀ r : Fin m, ∀ s ∈ (g r).support, (∑ i : Fin l, s i.succ) ≤ K)
    (hdeg_x : ∀ r : Fin m, ∀ s ∈ (g r).support, s 0 ≤ J - 1)
    (primes : Finset (Ideal (MvPolynomial (Fin (l + 1)) F)))
    (hmax : ∀ Q ∈ primes, Q.IsMaximal)
    (hmin : ∀ Q ∈ primes, Q ∈ (Ideal.span (Set.range g)).minimalPrimes)
    (hfin : ∀ Q ∈ primes, Module.Finite F (MvPolynomial (Fin (l + 1)) F ⧸ Q)) :
    (∑ Q : primes,
      letI : Q.1.IsPrime := (hmax Q.1 Q.2).isPrime
      Module.length (Localization.AtPrime Q.1)
        (LocalizedModule Q.1.primeCompl (MvPolynomial (Fin (l + 1)) F ⧸ Ideal.span (Set.range g)))) ≤
      (((4 ^ (l + 1) * K ^ l * J : ℕ) : ℕ∞)) := by
  classical
  let Kbar := AlgebraicClosure F
  let ι : MvPolynomial (Fin (l + 1)) F →+* MvPolynomial (Fin (l + 1)) Kbar :=
    MvPolynomial.map (algebraMap F Kbar)
  haveI : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap F Kbar).injective
  obtain ⟨pts, hpts_min, hsum_le⟩ :=
    baseChange_algClosed_length_le_sum (Ideal.span (Set.range g)) primes hmax hmin hfin
  let gK : Fin m → MvPolynomial (Fin (l + 1)) Kbar := ι ∘ g
  have hmap_span : (Ideal.span (Set.range g)).map ι = Ideal.span (Set.range gK) := by
    rw [Ideal.map_span, ← Set.range_comp]
  let I_K : Ideal (MvPolynomial (Fin (l + 1)) Kbar) := Ideal.span (Set.range gK)
  have hpts_min' : ∀ p ∈ pts, pointMaxIdeal p ∈ I_K.minimalPrimes := fun p hp => by
    dsimp only [I_K]; rw [← hmap_span]; exact hpts_min p hp
  have hdeg_zK : ∀ r : Fin m, ∀ s ∈ (gK r).support, (∑ i : Fin l, s i.succ) ≤ K := fun r s hs =>
    hdeg_z r s (MvPolynomial.support_map_subset _ _ hs)
  have hdeg_xK : ∀ r : Fin m, ∀ s ∈ (gK r).support, s 0 ≤ J - 1 := fun r s hs =>
    hdeg_x r s (MvPolynomial.support_map_subset _ _ hs)
  have hweighted := bidegree_bezout_weighted gK pts hpts_min'
  -- Now split on `J ≤ K` vs `K < J` and cancel the positive multiplier in `ℕ∞`!
  let totalLen : ℕ∞ := ∑ p ∈ pts,
    Module.length (Localization.AtPrime (pointMaxIdeal p))
      (LocalizedModule (pointMaxIdeal p).primeCompl (MvPolynomial (Fin (l + 1)) Kbar ⧸ I_K))
  have htotal_le : totalLen ≤ (((4 ^ (l + 1) * K ^ l * J : ℕ) : ℕ∞)) := by
    by_cases hJK : J ≤ K
    · let q : Fin (l + 1) → ℕ := Fin.cons (K / J) (fun _ => 1)
      have hq1 : ∀ i, 1 ≤ q i := by
        intro i; refine Fin.cases ?_ ?_ i
        · exact Nat.div_pos hJK hJ
        · intro _; exact le_rfl
      have hqprod : ∏ i : Fin (l + 1), q i = K / J := by
        rw [Fin.prod_univ_succ]; simp [q]
      have hqdeg : ∀ r : Fin m, ∀ s ∈ (gK r).support, (∑ i : Fin (l + 1), q i * s i) ≤ 2 * K := by
        intro r s hs
        rw [Fin.sum_univ_succ]
        simp only [q, Fin.cons_zero, Fin.cons_succ, one_mul]
        have h1 : (K / J) * s 0 ≤ K := le_trans (Nat.mul_le_mul_left _ (le_trans (hdeg_xK r s hs) (Nat.sub_le J 1)))
          (Nat.div_mul_le_self K J)
        have h2 : (∑ i : Fin l, s i.succ) ≤ K := hdeg_zK r s hs
        omega
      have hw := hweighted q hq1 (2 * K) (by omega) hqdeg
      rw [hqprod] at hw
      have hK_le : K ≤ 2 * (K / J) * J := by
        have hdiv := Nat.lt_div_mul_add (a := K) (b := J) hJ
        have hq_pos : 1 ≤ K / J := Nat.div_pos hJK hJ
        nlinarith
      have hmul_le : ((K : ℕ) : ℕ∞) * totalLen ≤ (((K * (4 ^ (l + 1) * K ^ l * J) : ℕ) : ℕ∞)) := by
        calc ((K : ℕ) : ℕ∞) * totalLen
            ≤ (((2 * J : ℕ) : ℕ∞) * ((K / J : ℕ) : ℕ∞)) * totalLen := by
              gcongr
              rw [← Nat.cast_mul]; exact_mod_cast (show K ≤ 2 * J * (K / J) by linarith)
          _ = ((2 * J : ℕ) : ℕ∞) * (((K / J : ℕ) : ℕ∞) * totalLen) := mul_assoc _ _ _
          _ ≤ ((2 * J : ℕ) : ℕ∞) * (((2 * K) ^ (l + 1) : ℕ) : ℕ∞) := by gcongr
          _ ≤ (((K * (4 ^ (l + 1) * K ^ l * J) : ℕ) : ℕ∞)) := by
              rw [← Nat.cast_mul]
              have hpow2 : 2 * 2 ^ (l + 1) ≤ 4 ^ (l + 1) := by
                have h4 : 4 ^ (l + 1) = 2 ^ (2 * (l + 1)) := by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
                rw [h4, ← pow_succ']
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
              have hnat : 2 * J * (2 * K) ^ (l + 1) ≤ K * (4 ^ (l + 1) * K ^ l * J) := by
                rw [mul_pow, show K ^ (l + 1) = K * K ^ l from pow_succ' K l]
                calc 2 * J * (2 ^ (l + 1) * (K * K ^ l))
                    = (2 * 2 ^ (l + 1)) * (K * K ^ l * J) := by ring
                  _ ≤ 4 ^ (l + 1) * (K * K ^ l * J) := Nat.mul_le_mul_right _ hpow2
                  _ = K * (4 ^ (l + 1) * K ^ l * J) := by ring
              exact_mod_cast hnat
      cases htot : totalLen with
      | top =>
        rw [htot, ENat.mul_top (by exact_mod_cast (show K ≠ 0 by omega))] at hmul_le
        exact absurd hmul_le (not_le.mpr (WithTop.coe_lt_top _))
      | coe n =>
        rw [htot, ← Nat.cast_mul] at hmul_le
        have hnat : K * n ≤ K * (4 ^ (l + 1) * K ^ l * J) := by exact_mod_cast hmul_le
        exact_mod_cast Nat.le_of_mul_le_mul_left hnat hK
    · have hKJ : K ≤ J := by omega
      let q : Fin (l + 1) → ℕ := Fin.cons 1 (fun _ => J / K)
      have hq1 : ∀ i, 1 ≤ q i := by
        intro i; refine Fin.cases ?_ ?_ i
        · exact le_rfl
        · intro _; exact Nat.div_pos hKJ hK
      have hqprod : ∏ i : Fin (l + 1), q i = (J / K) ^ l := by
        rw [Fin.prod_univ_succ]; simp [q]
      have hqdeg : ∀ r : Fin m, ∀ s ∈ (gK r).support, (∑ i : Fin (l + 1), q i * s i) ≤ 2 * J := by
        intro r s hs
        rw [Fin.sum_univ_succ]
        simp only [q, Fin.cons_zero, Fin.cons_succ, one_mul, ← Finset.mul_sum]
        have h1 : s 0 ≤ J := le_trans (hdeg_xK r s hs) (Nat.sub_le J 1)
        have h2 : (J / K) * (∑ i : Fin l, s i.succ) ≤ J :=
          le_trans (Nat.mul_le_mul_left _ (hdeg_zK r s hs)) (Nat.div_mul_le_self J K)
        omega
      have hw := hweighted q hq1 (2 * J) (by omega) hqdeg
      rw [hqprod] at hw
      have hJ_le : J ≤ 2 * K * (J / K) := by
        have hdiv := Nat.lt_div_mul_add (a := J) (b := K) hK
        have hq_pos : 1 ≤ J / K := Nat.div_pos hKJ hK
        nlinarith
      have hJl_le : J ^ l ≤ (2 * K) ^ l * (J / K) ^ l := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hJ_le l
      have hmul_le : ((J ^ l : ℕ) : ℕ∞) * totalLen ≤ (((J ^ l * (4 ^ (l + 1) * K ^ l * J) : ℕ) : ℕ∞)) := by
        calc ((J ^ l : ℕ) : ℕ∞) * totalLen
            ≤ ((((2 * K) ^ l : ℕ) : ℕ∞) * (((J / K) ^ l : ℕ) : ℕ∞)) * totalLen := by
              gcongr
              rw [← Nat.cast_mul]; exact_mod_cast hJl_le
          _ = (((2 * K) ^ l : ℕ) : ℕ∞) * ((((J / K) ^ l : ℕ) : ℕ∞) * totalLen) := mul_assoc _ _ _
          _ ≤ (((2 * K) ^ l : ℕ) : ℕ∞) * (((2 * J) ^ (l + 1) : ℕ) : ℕ∞) := by gcongr
          _ ≤ (((J ^ l * (4 ^ (l + 1) * K ^ l * J) : ℕ) : ℕ∞)) := by
              rw [← Nat.cast_mul]
              have hpow2 : 2 ^ l * 2 ^ (l + 1) ≤ 4 ^ (l + 1) := by
                have h4 : 4 ^ (l + 1) = 2 ^ (2 * (l + 1)) := by
                  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
                rw [h4, ← pow_add]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
              have hnat : (2 * K) ^ l * (2 * J) ^ (l + 1) ≤ J ^ l * (4 ^ (l + 1) * K ^ l * J) := by
                rw [mul_pow, mul_pow, pow_succ]
                calc 2 ^ l * K ^ l * (2 ^ (l + 1) * (J ^ l * J))
                    = (2 ^ l * 2 ^ (l + 1)) * (J ^ l * K ^ l * J) := by ring
                  _ ≤ 4 ^ (l + 1) * (J ^ l * K ^ l * J) := Nat.mul_le_mul_right _ hpow2
                  _ = J ^ l * (4 ^ (l + 1) * K ^ l * J) := by ring
              exact_mod_cast hnat
      cases htot : totalLen with
      | top =>
        rw [htot, ENat.mul_top (by exact_mod_cast (Nat.pos_of_ne_zero (pow_ne_zero l (by omega))).ne')] at hmul_le
        exact absurd hmul_le (not_le.mpr (WithTop.coe_lt_top _))
      | coe n =>
        rw [htot, ← Nat.cast_mul] at hmul_le
        have hnat : J ^ l * n ≤ J ^ l * (4 ^ (l + 1) * K ^ l * J) := by exact_mod_cast hmul_le
        exact_mod_cast Nat.le_of_mul_le_mul_left hnat (pow_pos hJ l)
  calc _ ≤ _ := hsum_le
    _ = totalLen := by rw [hmap_span]
    _ ≤ (((4 ^ (l + 1) * K ^ l * J : ℕ) : ℕ∞)) := htotal_le


end BugeaudPadicLogs
