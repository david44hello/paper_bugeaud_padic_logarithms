-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.Bezout
public import BugeaudPadicLogs.Defs
public import BugeaudPadicLogs.External.Algebra.YuPadicTaylor
public import BugeaudPadicLogs.GlobalHeight
public import BugeaudPadicLogs.Lattice
import BugeaudPadicLogs.FullRankBezout
import BugeaudPadicLogs.FullRankSlice

import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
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
# Full Row Rank of the Derivative Interpolation Matrix (Section 3, Proposition 3.2)

Formalizes Proposition 3.2: given `c₀ > 0`, `δ₀ ∈ (0, 1]`, and `Q₀ ≥ 1`, there exist
constants `D₀, F₀, Z₀ > 0` (independent of `k, R, v, A, L'`) such that the derivative interpolation
matrix `ℳ` has full row rank `M = J * C(K + k, k)` over `E`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace BugeaudPadicLogs

/-- `(k + 1)`-fold sumset of `{s ∈ Λ | ‖s‖ ≤ S}` inside `Λ`. -/
def sumsetKPlusOne {k : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) (S : ℝ) : Set Λ :=
  { s : Λ | ∃ f : Fin (k + 1) → Λ,
    (∀ i, ‖(f i : EuclideanSpace ℝ (Fin k))‖ ≤ S) ∧ s = ∑ i, f i }

lemma sumsetKPlusOne_finite {k : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] (S : ℝ) :
    (sumsetKPlusOne Λ S).Finite := by
  have hfinE : {v : EuclideanSpace ℝ (Fin k) | v ∈ Λ ∧ ‖v‖ ≤ S}.Finite :=
    Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le Λ S
  have hfinS : ({s : Λ | ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S}).Finite := by
    refine (hfinE.preimage (f := (Subtype.val : Λ → EuclideanSpace ℝ (Fin k)))
      (fun a _ b _ hab => Subtype.ext hab)).subset ?_
    intro s hs
    exact ⟨s.2, hs⟩
  haveI : Finite {s : Λ | ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S} := hfinS.to_subtype
  refine (Set.finite_range
    (fun f : Fin (k + 1) → {s : Λ | ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S} =>
      ∑ i, (f i).1)).subset ?_
  rintro s ⟨f, hf, rfl⟩
  exact ⟨fun i => ⟨f i, hf i⟩, rfl⟩

section AlgebraicHelpers

/-- Divisibility `ν! ∣ ∏_{j < ν} (y - j)` in `ℤ`, proved by Pascal's identity. -/
private lemma factorial_dvd_prod_int_aux (ν : ℕ) :
    ∀ y : ℤ, (ν.factorial : ℤ) ∣ ∏ j ∈ Finset.range ν, (y - (j : ℤ)) := by
  induction ν with
  | zero => intro y; simp
  | succ ν ih =>
    have hstep : ∀ y : ℤ,
        (∏ j ∈ Finset.range (ν + 1), (y + 1 - (j : ℤ))) -
          (∏ j ∈ Finset.range (ν + 1), (y - (j : ℤ))) =
        ((ν + 1 : ℕ) : ℤ) * ∏ j ∈ Finset.range ν, (y - (j : ℤ)) := by
      intro y
      rw [Finset.prod_range_succ' (fun j => y + 1 - (j : ℤ)) ν,
        Finset.prod_range_succ (fun j => y - (j : ℤ)) ν]
      have hprod : ∏ j ∈ Finset.range ν, (y + 1 - ((j + 1 : ℕ) : ℤ)) =
          ∏ j ∈ Finset.range ν, (y - (j : ℤ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hprod]
      push_cast
      ring
    have hzero : ((ν + 1).factorial : ℤ) ∣
        ∏ j ∈ Finset.range (ν + 1), ((0 : ℤ) - (j : ℤ)) := by
      rw [Finset.prod_range_succ' (fun j => (0 : ℤ) - (j : ℤ)) ν]
      simp
    have hdiff : ∀ y : ℤ, ((ν + 1).factorial : ℤ) ∣
        (∏ j ∈ Finset.range (ν + 1), (y + 1 - (j : ℤ))) -
          (∏ j ∈ Finset.range (ν + 1), (y - (j : ℤ))) := by
      intro y
      rw [hstep y, Nat.factorial_succ, Nat.cast_mul]
      exact mul_dvd_mul_left _ (ih y)
    intro y
    refine Int.induction_on y hzero (fun n hn => ?_) (fun n hn => ?_)
    · have hd := hdiff (n : ℤ)
      simpa [sub_add_cancel] using dvd_add hd hn
    · have hd := hdiff (-(n : ℤ) - 1)
      have hsub : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by ring
      rw [hsub] at hd
      simpa [sub_sub_cancel] using dvd_sub hn hd

/-- Complex cast of `intBinom y ν`. -/
private lemma intBinom_cast_complex (y : ℤ) (ν : ℕ) :
    (intBinom y ν : ℂ) =
      ((ν.factorial : ℂ)⁻¹) * ∏ j ∈ Finset.range ν, ((y : ℂ) - (j : ℂ)) := by
  unfold intBinom
  rcases factorial_dvd_prod_int_aux ν y with ⟨q, hq⟩
  have hfacZ : (ν.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ν
  have hfacC : (ν.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ν
  rw [hq, Int.mul_ediv_cancel_left q hfacZ]
  have hqC : (∏ j ∈ Finset.range ν, ((y : ℂ) - (j : ℂ))) = (ν.factorial : ℂ) * (q : ℂ) := by
    exact_mod_cast hq
  rw [hqC, ← mul_assoc, inv_mul_cancel₀ hfacC, one_mul]

/-- Linear factors `X - a` and `X - b` are coprime over a field when `a ≠ b`. -/
private lemma isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.C a) := by ring
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

/-- Generalized eigenspace separation inside a `T`-invariant submodule `W`:
if `∑_{j ∈ S} v_j ∈ W` with `(T - λ_j)^D v_j = 0` and distinct `λ_j`, then every `v_j ∈ W`. -/
private lemma mem_of_locally_annihilated {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (T : Module.End K V) (hTW : ∀ v ∈ W, T v ∈ W)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → V) (lam : ι → K) (D : ℕ)
    (hlam : Set.InjOn lam S)
    (hann : ∀ j ∈ S, ((T - lam j • (1 : Module.End K V)) ^ D) (v j) = 0)
    (hsum : (∑ j ∈ S, v j) ∈ W) :
    ∀ j ∈ S, v j ∈ W := by
  have hmul_apply : ∀ (f g : Module.End K V) (x : V), (f * g) x = f (g x) := fun _ _ _ => rfl
  have hone_apply : ∀ (x : V), (1 : Module.End K V) x = x := fun _ => rfl
  have haeval_mem : ∀ (p : Polynomial K) (w : V), w ∈ W → Polynomial.aeval T p w ∈ W := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro w hw
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem (hp w hw) (hq w hw)
    | monomial n a =>
      intro w hw
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, hmul_apply,
        LinearMap.smul_apply, hone_apply]
      have hpow : ∀ m : ℕ, (T ^ m) w ∈ W := by
        intro m
        induction m with
        | zero => rw [pow_zero, hone_apply]; exact hw
        | succ m hm =>
          rw [pow_succ', hmul_apply]
          exact hTW _ hm
      exact W.smul_mem a (hpow n)
  have haeval_sub_pow : ∀ (c : K) (n : ℕ),
      Polynomial.aeval T ((Polynomial.X - Polynomial.C c) ^ n) =
        (T - c • (1 : Module.End K V)) ^ n := by
    intro c n
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  intro j₀ hj₀
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C (lam j₀)) ^ D)
      (∏ j ∈ S.erase j₀, (Polynomial.X - Polynomial.C (lam j)) ^ D) := by
    refine IsCoprime.prod_right fun j hj => ?_
    have hj_mem := Finset.mem_erase.mp hj
    have hne : lam j₀ ≠ lam j := fun heq => hj_mem.1 (hlam hj_mem.2 hj₀ heq.symm)
    exact (isCoprime_X_sub_C_of_ne hne).pow
  rcases hcop with ⟨U, Q, hUQ⟩
  let P_other : Polynomial K := ∏ j ∈ S.erase j₀, (Polynomial.X - Polynomial.C (lam j)) ^ D
  have hmem : Polynomial.aeval T (Q * P_other) (∑ j ∈ S, v j) ∈ W :=
    haeval_mem (Q * P_other) _ hsum
  have heq : Polynomial.aeval T (Q * P_other) (∑ j ∈ S, v j) = v j₀ := by
    rw [map_sum, Finset.sum_eq_single j₀]
    · have h1 : Polynomial.aeval T
          (U * (Polynomial.X - Polynomial.C (lam j₀)) ^ D + Q * P_other) (v j₀) = v j₀ := by
        rw [hUQ, map_one, hone_apply]
      rw [map_add, LinearMap.add_apply, map_mul, hmul_apply, haeval_sub_pow,
        hann j₀ hj₀, map_zero, zero_add] at h1
      exact h1
    · intro j hj hjj₀
      have hj_er : j ∈ S.erase j₀ := Finset.mem_erase.mpr ⟨hjj₀, hj⟩
      rcases Finset.dvd_prod_of_mem
        (fun j => (Polynomial.X - Polynomial.C (lam j)) ^ D) hj_er with ⟨R, hR⟩
      have hQR : Q * P_other = (Q * R) * (Polynomial.X - Polynomial.C (lam j)) ^ D := by
        dsimp only [P_other]
        rw [hR]
        ring
      rw [hQR, map_mul, hmul_apply, haeval_sub_pow, hann j hj, map_zero]
    · intro hnot; exact absurd hj₀ hnot
  rwa [heq] at hmem

/-- Variable index for `X` in `Fin (k + 1)`. -/
private def xIdx (k : ℕ) : Fin (k + 1) := 0

/-- Variable index for `u` in `Fin (k + 1)` (`k ≥ 2`). -/
private def uIdx {k : ℕ} (hk : 2 ≤ k) : Fin (k + 1) := ⟨1, by omega⟩

/-- Variable index for `y_r` (`r : Fin (k - 1)`) in `Fin (k + 1)` (`k ≥ 2`). -/
private def yIdx {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) : Fin (k + 1) := ⟨r.1 + 2, by omega⟩

/-- Falling binomial polynomial `C(X_idx, ν)` in `MvPolynomial (Fin (k + 1)) ℂ`. -/
private noncomputable def binomMvPoly {k : ℕ} (idx : Fin (k + 1)) (ν : ℕ) :
    MvPolynomial (Fin (k + 1)) ℂ :=
  MvPolynomial.C ((ν.factorial : ℂ)⁻¹) *
    ∏ m ∈ Finset.range ν, (MvPolynomial.X idx - MvPolynomial.C (m : ℂ))

/-- Basis polynomial `C(y, ν) * (u^i / i!) * X^j` in `MvPolynomial (Fin (k + 1)) ℂ`. -/
private noncomputable def basisPoly {k K J : ℕ} (hk : 2 ≤ k) (row : RowIdx k K J) :
    MvPolynomial (Fin (k + 1)) ℂ :=
  (∏ r : Fin (k - 1), binomMvPoly (yIdx hk r) (row.nu r)) *
    (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) * MvPolynomial.X (uIdx hk) ^ row.i) *
    MvPolynomial.X (xIdx k) ^ row.j

private lemma mvCoeff_sum {σ R ι : Type*} [CommSemiring R] [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : σ →₀ ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.coeff_add, ih]

private lemma prod_sub_range_eq_factorial (n : ℕ) :
    (∏ t ∈ Finset.range n, ((n : ℂ) - (t : ℂ))) = (n.factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ' (fun t => (((n + 1 : ℕ) : ℂ) - (t : ℂ))) n]
    have hprod : ∏ t ∈ Finset.range n, (((n + 1 : ℕ) : ℂ) - ((t + 1 : ℕ) : ℂ)) =
        ∏ t ∈ Finset.range n, ((n : ℂ) - (t : ℂ)) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [hprod, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Linear independence of `basisPoly hk`: if `c ≠ 0`, then `∑ row, c row * basisPoly row ≠ 0`. -/
private lemma linComb_basisPoly_ne_zero {k K J : ℕ} (hk : 2 ≤ k)
    (c : RowIdx k K J → ℂ) (hc : c ≠ 0) :
    (∑ row : RowIdx k K J, MvPolynomial.C (c row) * basisPoly hk row) ≠ 0 := by
  classical
  have hne : (Finset.univ.filter fun row : RowIdx k K J => c row ≠ 0).Nonempty := by
    by_contra hempty
    apply hc
    ext row
    by_contra hrow
    exact hempty ⟨row, Finset.mem_filter.mpr ⟨Finset.mem_univ row, hrow⟩⟩
  obtain ⟨row₀, hrow₀_mem, hrow₀_min⟩ :=
    Finset.exists_min_image _ (fun row : RowIdx k K J => ∑ r : Fin (k - 1), row.nu r) hne
  have hc₀ : c row₀ ≠ 0 := (Finset.mem_filter.mp hrow₀_mem).2
  let specMap : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ := fun idx =>
    if h0 : idx.1 = 0 then MvPolynomial.X (xIdx k)
    else if h1 : idx.1 = 1 then MvPolynomial.X (uIdx hk)
    else MvPolynomial.C ((row₀.nu ⟨idx.1 - 2, by omega⟩ : ℕ) : ℂ)
  let Φ : MvPolynomial (Fin (k + 1)) ℂ →+* MvPolynomial (Fin (k + 1)) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C specMap
  have hΦ_x : Φ (MvPolynomial.X (xIdx k)) = MvPolynomial.X (xIdx k) := by
    simp [Φ, specMap, xIdx]
  have hΦ_u : Φ (MvPolynomial.X (uIdx hk)) = MvPolynomial.X (uIdx hk) := by
    simp [Φ, specMap, uIdx]
  have hΦ_y : ∀ r : Fin (k - 1),
      Φ (MvPolynomial.X (yIdx hk r)) = MvPolynomial.C ((row₀.nu r : ℕ) : ℂ) := by
    intro r
    have h0 : (yIdx hk r).1 ≠ 0 := by dsimp [yIdx]; omega
    have h1 : (yIdx hk r).1 ≠ 1 := by dsimp [yIdx]; omega
    have hsub : (⟨(yIdx hk r).1 - 2, by dsimp [yIdx]; omega⟩ : Fin (k - 1)) = r := by
      ext; dsimp [yIdx]; omega
    have hx_eval : Φ (MvPolynomial.X (yIdx hk r)) = specMap (yIdx hk r) := by simp [Φ]
    rw [hx_eval]
    dsimp only [specMap]
    rw [dif_neg h0, dif_neg h1, hsub]
  have hΦ_binom : ∀ (r : Fin (k - 1)) (m : ℕ),
      Φ (binomMvPoly (yIdx hk r) m) =
        MvPolynomial.C (((m.factorial : ℂ)⁻¹) *
          ∏ t ∈ Finset.range m, ((row₀.nu r : ℂ) - (t : ℂ))) := by
    intro r m
    unfold binomMvPoly
    simp only [map_mul, map_prod, map_sub, hΦ_y]
    have hC : ∀ a : ℂ, Φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => MvPolynomial.eval₂Hom_C _ _ a
    simp only [hC]
  intro hzero
  have hΦ0 : Φ (∑ row : RowIdx k K J, MvPolynomial.C (c row) * basisPoly hk row) = 0 := by
    rw [hzero, map_zero]
  let d₀ : Fin (k + 1) →₀ ℕ :=
    Finsupp.single (uIdx hk) row₀.i + Finsupp.single (xIdx k) row₀.j
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (k + 1)) ℂ => p.coeff d₀) hΦ0
  simp only [MvPolynomial.coeff_zero, Pi.zero_apply, map_sum, mvCoeff_sum] at hcoeff
  rw [Finset.sum_eq_single row₀] at hcoeff
  · have hprod1 : (∏ r : Fin (k - 1), Φ (binomMvPoly (yIdx hk r) (row₀.nu r))) = 1 := by
      refine Finset.prod_eq_one fun r _ => ?_
      rw [hΦ_binom, prod_sub_range_eq_factorial,
        inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (row₀.nu r)), map_one]
    have hC : ∀ a : ℂ, Φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => MvPolynomial.eval₂Hom_C _ _ a
    have hΦ_row₀ : Φ (MvPolynomial.C (c row₀) * basisPoly hk row₀) =
        MvPolynomial.C (c row₀) *
          (MvPolynomial.C ((row₀.i.factorial : ℂ)⁻¹) *
            (MvPolynomial.X (uIdx hk) ^ row₀.i * MvPolynomial.X (xIdx k) ^ row₀.j)) := by
      unfold basisPoly
      simp only [map_mul, map_prod, map_pow, hC, hΦ_u, hΦ_x]
      rw [hprod1, one_mul, mul_assoc]
    rw [hΦ_row₀, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one] at hcoeff
    exact mul_ne_zero hc₀ (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero row₀.i)) hcoeff
  · intro row _ hne_row
    by_cases hcr : c row = 0
    · simp [hcr]
    · by_cases hnu : row.nu = row₀.nu
      · have hprod1 : (∏ r : Fin (k - 1), Φ (binomMvPoly (yIdx hk r) (row.nu r))) = 1 := by
          refine Finset.prod_eq_one fun r _ => ?_
          rw [hnu, hΦ_binom, prod_sub_range_eq_factorial,
            inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (row₀.nu r)), map_one]
        have hC : ∀ a : ℂ, Φ (MvPolynomial.C a) = MvPolynomial.C a :=
          fun a => MvPolynomial.eval₂Hom_C _ _ a
        have hΦ_row : Φ (MvPolynomial.C (c row) * basisPoly hk row) =
            MvPolynomial.C (c row) *
              (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) *
                (MvPolynomial.X (uIdx hk) ^ row.i * MvPolynomial.X (xIdx k) ^ row.j)) := by
          unfold basisPoly
          simp only [map_mul, map_prod, map_pow, hC, hΦ_u, hΦ_x]
          rw [hprod1, one_mul, mul_assoc]
        rw [hΦ_row, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
        have hd_ne : d₀ ≠ Finsupp.single (uIdx hk) row.i + Finsupp.single (xIdx k) row.j := by
          intro heq
          have hxu : uIdx hk ≠ xIdx k := by
            intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
          have hi : row₀.i = row.i := by
            have := congrArg (fun f : Fin (k + 1) →₀ ℕ => f (uIdx hk)) heq
            simpa [d₀, Finsupp.single_apply, hxu, hxu.symm] using this
          have hj : row₀.j = row.j := by
            have := congrArg (fun f : Fin (k + 1) →₀ ℕ => f (xIdx k)) heq
            simpa [d₀, Finsupp.single_apply, hxu, hxu.symm] using this
          apply hne_row
          refine Subtype.ext (Prod.ext (funext fun r => Fin.ext (congrFun hnu r))
            (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm)))
        rw [if_neg hd_ne, mul_zero, mul_zero]
      · have hex : ∃ r : Fin (k - 1), row₀.nu r < row.nu r := by
          by_contra hall
          push_neg at hall
          have hsum_le : ∑ r : Fin (k - 1), row₀.nu r ≤ ∑ r : Fin (k - 1), row.nu r :=
            hrow₀_min row (Finset.mem_filter.mpr ⟨Finset.mem_univ row, hcr⟩)
          apply hnu
          funext r
          by_contra hneq
          have hlt : row.nu r < row₀.nu r := lt_of_le_of_ne (hall r) hneq
          have hsum_lt : ∑ r' : Fin (k - 1), row.nu r' < ∑ r' : Fin (k - 1), row₀.nu r' :=
            Finset.sum_lt_sum (fun r' _ => hall r') ⟨r, Finset.mem_univ r, hlt⟩
          omega
        obtain ⟨r, hr⟩ := hex
        have hzero_r : Φ (binomMvPoly (yIdx hk r) (row.nu r)) = 0 := by
          rw [hΦ_binom]
          have hprod0 : ∏ t ∈ Finset.range (row.nu r), ((row₀.nu r : ℂ) - (t : ℂ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr hr) (sub_self _)
          rw [hprod0, mul_zero, map_zero]
        have hprod0 : (∏ r' : Fin (k - 1), Φ (binomMvPoly (yIdx hk r') (row.nu r'))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) hzero_r
        have hΦ_row : Φ (MvPolynomial.C (c row) * basisPoly hk row) = 0 := by
          unfold basisPoly
          simp only [map_mul, map_prod, hprod0, zero_mul, mul_zero]
        simp [hΦ_row]
  · intro hnot; exact absurd (Finset.mem_univ row₀) hnot

/-- Ambient polynomial ring `ℂ[y₁, …, y_{k-1}, u, X]`. -/
private abbrev P_ring (k : ℕ) := MvPolynomial (Fin (k + 1)) ℂ

/-- The `X` indeterminate in `P_ring k`. -/
private noncomputable def X_var (k : ℕ) : P_ring k := MvPolynomial.X (xIdx k)

/-- Ambient Laurent polynomial ring `ℂ[y₁, …, y_{k-1}, u, X, X⁻¹]`. -/
private abbrev G_ring (k : ℕ) := Localization (Submonoid.powers (X_var k))

/-- Canonical `ℂ`-algebra embedding `P_ring k →ₐ[ℂ] G_ring k`. -/
private noncomputable def toG (k : ℕ) : P_ring k →ₐ[ℂ] G_ring k :=
  IsScalarTower.toAlgHom ℂ (P_ring k) (G_ring k)

/-- Dual numbers `A[ε]/(ε²)` used to lift derivations cleanly to localizations via `IsLocalization.lift`. -/
private structure DualRing (A : Type*) where
  val : A
  der : A

@[ext]
private lemma DualRing.ext {A : Type*} {x y : DualRing A}
    (h1 : x.val = y.val) (h2 : x.der = y.der) : x = y := by
  cases x; cases y; congr

private instance {A : Type*} [Zero A] : Zero (DualRing A) := ⟨⟨0, 0⟩⟩
private instance {A : Type*} [Zero A] [One A] : One (DualRing A) := ⟨⟨1, 0⟩⟩
private instance {A : Type*} [Add A] : Add (DualRing A) := ⟨fun x y => ⟨x.val + y.val, x.der + y.der⟩⟩
private instance {A : Type*} [Neg A] : Neg (DualRing A) := ⟨fun x => ⟨-x.val, -x.der⟩⟩
private instance {A : Type*} [Sub A] : Sub (DualRing A) := ⟨fun x y => ⟨x.val - y.val, x.der - y.der⟩⟩
private instance {A : Type*} [Add A] [Mul A] : Mul (DualRing A) :=
  ⟨fun x y => ⟨x.val * y.val, x.val * y.der + x.der * y.val⟩⟩

@[simp] private lemma DualRing.zero_val {A : Type*} [Zero A] : (0 : DualRing A).val = 0 := rfl
@[simp] private lemma DualRing.zero_der {A : Type*} [Zero A] : (0 : DualRing A).der = 0 := rfl
@[simp] private lemma DualRing.one_val {A : Type*} [Zero A] [One A] : (1 : DualRing A).val = 1 := rfl
@[simp] private lemma DualRing.one_der {A : Type*} [Zero A] [One A] : (1 : DualRing A).der = 0 := rfl
@[simp] private lemma DualRing.add_val {A : Type*} [Add A] (x y : DualRing A) :
    (x + y).val = x.val + y.val := rfl
@[simp] private lemma DualRing.add_der {A : Type*} [Add A] (x y : DualRing A) :
    (x + y).der = x.der + y.der := rfl
@[simp] private lemma DualRing.neg_val {A : Type*} [Neg A] (x : DualRing A) :
    (-x).val = -x.val := rfl
@[simp] private lemma DualRing.neg_der {A : Type*} [Neg A] (x : DualRing A) :
    (-x).der = -x.der := rfl
@[simp] private lemma DualRing.sub_val {A : Type*} [Sub A] (x y : DualRing A) :
    (x - y).val = x.val - y.val := rfl
@[simp] private lemma DualRing.sub_der {A : Type*} [Sub A] (x y : DualRing A) :
    (x - y).der = x.der - y.der := rfl
@[simp] private lemma DualRing.mul_val {A : Type*} [Add A] [Mul A] (x y : DualRing A) :
    (x * y).val = x.val * y.val := rfl
@[simp] private lemma DualRing.mul_der {A : Type*} [Add A] [Mul A] (x y : DualRing A) :
    (x * y).der = x.val * y.der + x.der * y.val := rfl

private instance {A : Type*} [CommRing A] : CommRing (DualRing A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

private lemma DualRing.isUnit_of_val {A : Type*} [CommRing A] {x : DualRing A}
    (hx : IsUnit x.val) : IsUnit x := by
  rcases hx with ⟨u, hu⟩
  refine isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : Aˣ), -((u⁻¹ : Aˣ) * (u⁻¹ : Aˣ) * x.der)⟩, ?_⟩
  ext
  · simp [← hu]
  · simp only [DualRing.mul_der, DualRing.one_der, ← hu]
    have hmul : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := by exact_mod_cast Units.mul_inv u
    calc (u : A) * -(((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) * x.der) + x.der * ((u⁻¹ : Aˣ) : A)
        = -(((u : A) * ((u⁻¹ : Aˣ) : A)) * ((u⁻¹ : Aˣ) : A) * x.der) + x.der * ((u⁻¹ : Aˣ) : A) := by ring
      _ = 0 := by rw [hmul]; ring

private def DualRing.mapRingHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    DualRing A →+* DualRing B where
  toFun x := ⟨f x.val, f x.der⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private def DualRing.fstRingHom (A : Type*) [CommRing A] : DualRing A →+* A where
  toFun x := x.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Partial derivative `∂_u` on `P_ring k`. -/
private noncomputable def pderivU_fun {k : ℕ} (hk : 2 ≤ k) (p : P_ring k) : P_ring k :=
  ∑ d ∈ p.support, MvPolynomial.monomial (d - Finsupp.single (uIdx hk) 1)
    ((d (uIdx hk) : ℂ) * p.coeff d)

private lemma pderivU_fun_eq_sum_of_subset {k : ℕ} (hk : 2 ≤ k) (p : P_ring k)
    (s : Finset (Fin (k + 1) →₀ ℕ)) (hs : p.support ⊆ s) :
    pderivU_fun hk p = ∑ d ∈ s, MvPolynomial.monomial (d - Finsupp.single (uIdx hk) 1)
      ((d (uIdx hk) : ℂ) * p.coeff d) := by
  refine Finset.sum_subset hs fun d _ hd => ?_
  have h0 : p.coeff d = 0 := by by_contra hne; exact hd (MvPolynomial.mem_support_iff.mpr hne)
  rw [h0, mul_zero, map_zero]

private lemma pderivU_fun_monomial {k : ℕ} (hk : 2 ≤ k) (d : Fin (k + 1) →₀ ℕ) (a : ℂ) :
    pderivU_fun hk (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (d - Finsupp.single (uIdx hk) 1) ((d (uIdx hk) : ℂ) * a) := by
  have hsub : (MvPolynomial.monomial d a : P_ring k).support ⊆ {d} := by
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
    rw [Finset.mem_singleton]
    by_contra hne
    exact he (if_neg hne)
  rw [pderivU_fun_eq_sum_of_subset hk _ _ hsub, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

private lemma pderivU_fun_add {k : ℕ} (hk : 2 ≤ k) (p q : P_ring k) :
    pderivU_fun hk (p + q) = pderivU_fun hk p + pderivU_fun hk q := by
  have hsub : (p + q).support ⊆ p.support ∪ q.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hd
    rw [Finset.mem_union, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    by_contra h; push_neg at h
    exact hd (by rw [h.1, h.2, add_zero])
  rw [pderivU_fun_eq_sum_of_subset hk (p + q) _ hsub,
    pderivU_fun_eq_sum_of_subset hk p _ Finset.subset_union_left,
    pderivU_fun_eq_sum_of_subset hk q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add, mul_add, map_add]

private lemma smul_mvMonomial {σ : Type*} (c : ℂ) (d : σ →₀ ℕ) (a : ℂ) :
    c • (MvPolynomial.monomial d a : MvPolynomial σ ℂ) = MvPolynomial.monomial d (c * a) := by
  classical
  rw [MvPolynomial.smul_eq_C_mul]
  ext e
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma pderivU_fun_smul {k : ℕ} (hk : 2 ≤ k) (c : ℂ) (p : P_ring k) :
    pderivU_fun hk (c • p) = c • pderivU_fun hk p := by
  have hsub : (c • p).support ⊆ p.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] at hd
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
  rw [pderivU_fun_eq_sum_of_subset hk (c • p) _ hsub]
  unfold pderivU_fun
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, smul_mvMonomial]
  congr 1
  ring

private noncomputable def pderivU_lin {k : ℕ} (hk : 2 ≤ k) : P_ring k →ₗ[ℂ] P_ring k where
  toFun := pderivU_fun hk
  map_add' := pderivU_fun_add hk
  map_smul' := pderivU_fun_smul hk

private noncomputable def pderivU {k : ℕ} (hk : 2 ≤ k) :
    Derivation ℂ (P_ring k) (P_ring k) where
  toLinearMap := pderivU_lin hk
  map_one_eq_zero' := by
    change pderivU_fun hk 1 = 0
    have h1 : (1 : P_ring k) = MvPolynomial.monomial 0 1 := by
      ext d; simp [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, eq_comm]
    rw [h1, pderivU_fun_monomial]
    simp
  leibniz' p q := by
    change pderivU_lin hk (p * q) = p * pderivU_lin hk q + q * pderivU_lin hk p
    have hmon : ∀ (d e : Fin (k + 1) →₀ ℕ) (a b : ℂ),
        pderivU_lin hk (MvPolynomial.monomial d a * MvPolynomial.monomial e b) =
          MvPolynomial.monomial d a * pderivU_lin hk (MvPolynomial.monomial e b) +
          MvPolynomial.monomial e b * pderivU_lin hk (MvPolynomial.monomial d a) := by
      intro d e a b
      change pderivU_fun hk (MvPolynomial.monomial d a * MvPolynomial.monomial e b) =
        MvPolynomial.monomial d a * pderivU_fun hk (MvPolynomial.monomial e b) +
        MvPolynomial.monomial e b * pderivU_fun hk (MvPolynomial.monomial d a)
      rw [MvPolynomial.monomial_mul, pderivU_fun_monomial, pderivU_fun_monomial,
        pderivU_fun_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      have hcoe : (((d + e) (uIdx hk) : ℕ) : ℂ) * (a * b) =
          a * ((e (uIdx hk) : ℂ) * b) + b * ((d (uIdx hk) : ℂ) * a) := by
        simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]; ring
      rw [hcoe, map_add]
      congr 1
      · by_cases he : e (uIdx hk) = 0
        · simp [he]
        · refine congrArg (fun s => MvPolynomial.monomial s _) ?_
          ext i
          simp only [Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · omega
      · by_cases hd : d (uIdx hk) = 0
        · simp [hd]
        · refine congrArg (fun s => MvPolynomial.monomial s _) ?_
          ext i
          simp only [Finsupp.tsub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · omega
    conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
    conv_rhs =>
      rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, hmon, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm

/-- Euler operator `X * ∂_X` on `P_ring k`. -/
private noncomputable def eulerX_fun {k : ℕ} (p : P_ring k) : P_ring k :=
  ∑ d ∈ p.support, MvPolynomial.monomial d ((d (xIdx k) : ℂ) * p.coeff d)

private lemma eulerX_fun_eq_sum_of_subset {k : ℕ} (p : P_ring k)
    (s : Finset (Fin (k + 1) →₀ ℕ)) (hs : p.support ⊆ s) :
    eulerX_fun p = ∑ d ∈ s, MvPolynomial.monomial d ((d (xIdx k) : ℂ) * p.coeff d) := by
  refine Finset.sum_subset hs fun d _ hd => ?_
  have h0 : p.coeff d = 0 := by by_contra hne; exact hd (MvPolynomial.mem_support_iff.mpr hne)
  rw [h0, mul_zero, map_zero]

private lemma eulerX_fun_monomial {k : ℕ} (d : Fin (k + 1) →₀ ℕ) (a : ℂ) :
    eulerX_fun (MvPolynomial.monomial d a) =
      MvPolynomial.monomial d ((d (xIdx k) : ℂ) * a) := by
  have hsub : (MvPolynomial.monomial d a : P_ring k).support ⊆ {d} := by
    intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at he
    rw [Finset.mem_singleton]
    by_contra hne
    exact he (if_neg hne)
  rw [eulerX_fun_eq_sum_of_subset _ _ hsub, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

private lemma eulerX_fun_add {k : ℕ} (p q : P_ring k) :
    eulerX_fun (p + q) = eulerX_fun p + eulerX_fun q := by
  have hsub : (p + q).support ⊆ p.support ∪ q.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hd
    rw [Finset.mem_union, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    by_contra h; push_neg at h
    exact hd (by rw [h.1, h.2, add_zero])
  rw [eulerX_fun_eq_sum_of_subset (p + q) _ hsub,
    eulerX_fun_eq_sum_of_subset p _ Finset.subset_union_left,
    eulerX_fun_eq_sum_of_subset q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add, mul_add, map_add]

private lemma eulerX_fun_smul {k : ℕ} (c : ℂ) (p : P_ring k) :
    eulerX_fun (c • p) = c • eulerX_fun p := by
  have hsub : (c • p).support ⊆ p.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] at hd
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd)
  rw [eulerX_fun_eq_sum_of_subset (c • p) _ hsub]
  unfold eulerX_fun
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, smul_mvMonomial]
  congr 1
  ring

private noncomputable def eulerX_lin (k : ℕ) : P_ring k →ₗ[ℂ] P_ring k where
  toFun := eulerX_fun
  map_add' := eulerX_fun_add
  map_smul' := eulerX_fun_smul

private noncomputable def eulerX (k : ℕ) : Derivation ℂ (P_ring k) (P_ring k) where
  toLinearMap := eulerX_lin k
  map_one_eq_zero' := by
    change eulerX_fun (1 : P_ring k) = 0
    have h1 : (1 : P_ring k) = MvPolynomial.monomial 0 1 := by
      ext d; simp [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, eq_comm]
    rw [h1, eulerX_fun_monomial]
    simp
  leibniz' p q := by
    change eulerX_lin k (p * q) = p * eulerX_lin k q + q * eulerX_lin k p
    have hmon : ∀ (d e : Fin (k + 1) →₀ ℕ) (a b : ℂ),
        eulerX_lin k (MvPolynomial.monomial d a * MvPolynomial.monomial e b) =
          MvPolynomial.monomial d a * eulerX_lin k (MvPolynomial.monomial e b) +
          MvPolynomial.monomial e b * eulerX_lin k (MvPolynomial.monomial d a) := by
      intro d e a b
      change eulerX_fun (MvPolynomial.monomial d a * MvPolynomial.monomial e b) =
        MvPolynomial.monomial d a * eulerX_fun (MvPolynomial.monomial e b) +
        MvPolynomial.monomial e b * eulerX_fun (MvPolynomial.monomial d a)
      rw [MvPolynomial.monomial_mul, eulerX_fun_monomial, eulerX_fun_monomial,
        eulerX_fun_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        add_comm e d, ← map_add]
      congr 1
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add]
      ring
    conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
    conv_rhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, hmon, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm

/-- The `ℂ`-derivation `∂ = ∂_u + X ∂_X` on `P_ring k`. -/
private noncomputable def D_P {k : ℕ} (hk : 2 ≤ k) : Derivation ℂ (P_ring k) (P_ring k) :=
  pderivU hk + eulerX k

private lemma pderivU_monomial {k : ℕ} (hk : 2 ≤ k) (d : Fin (k + 1) →₀ ℕ) (a : ℂ) :
    pderivU hk (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (d - Finsupp.single (uIdx hk) 1) ((d (uIdx hk) : ℂ) * a) :=
  pderivU_fun_monomial hk d a

private lemma eulerX_monomial {k : ℕ} (d : Fin (k + 1) →₀ ℕ) (a : ℂ) :
    eulerX k (MvPolynomial.monomial d a) = MvPolynomial.monomial d ((d (xIdx k) : ℂ) * a) :=
  eulerX_fun_monomial d a

private lemma D_P_C {k : ℕ} (hk : 2 ≤ k) (a : ℂ) : D_P hk (MvPolynomial.C a) = 0 := by
  have hC : (MvPolynomial.C a : P_ring k) = MvPolynomial.monomial 0 a := by
    ext d; simp [MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, eq_comm]
  change pderivU hk (MvPolynomial.C a) + eulerX k (MvPolynomial.C a) = 0
  rw [hC, pderivU_monomial, eulerX_monomial]
  simp

private lemma D_P_X_x {k : ℕ} (hk : 2 ≤ k) :
    D_P hk (MvPolynomial.X (xIdx k)) = MvPolynomial.X (xIdx k) := by
  have hX : (MvPolynomial.X (xIdx k) : P_ring k) = MvPolynomial.monomial (Finsupp.single (xIdx k) 1) 1 := by
    rw [← pow_one (MvPolynomial.X (xIdx k)), MvPolynomial.X_pow_eq_monomial]
  have hxu : uIdx hk ≠ xIdx k := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
  change pderivU hk (MvPolynomial.X (xIdx k)) + eulerX k (MvPolynomial.X (xIdx k)) = MvPolynomial.X (xIdx k)
  rw [hX, pderivU_monomial, eulerX_monomial]
  simp [Finsupp.single_apply, hxu, hxu.symm]

private lemma D_P_X_u {k : ℕ} (hk : 2 ≤ k) :
    D_P hk (MvPolynomial.X (uIdx hk)) = 1 := by
  have hX : (MvPolynomial.X (uIdx hk) : P_ring k) = MvPolynomial.monomial (Finsupp.single (uIdx hk) 1) 1 := by
    rw [← pow_one (MvPolynomial.X (uIdx hk)), MvPolynomial.X_pow_eq_monomial]
  have hxu : uIdx hk ≠ xIdx k := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
  have h1 : (1 : P_ring k) = MvPolynomial.monomial 0 1 := by
    ext d; simp [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, eq_comm]
  change pderivU hk (MvPolynomial.X (uIdx hk)) + eulerX k (MvPolynomial.X (uIdx hk)) = 1
  rw [hX, pderivU_monomial, eulerX_monomial, h1]
  simp [Finsupp.single_apply, hxu, hxu.symm]

private lemma D_P_X_y {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) :
    D_P hk (MvPolynomial.X (yIdx hk r)) = 0 := by
  have hX : (MvPolynomial.X (yIdx hk r) : P_ring k) = MvPolynomial.monomial (Finsupp.single (yIdx hk r) 1) 1 := by
    rw [← pow_one (MvPolynomial.X (yIdx hk r)), MvPolynomial.X_pow_eq_monomial]
  have hyx : xIdx k ≠ yIdx hk r := by intro h; have := congrArg Fin.val h; simp [xIdx, yIdx] at this
  have hyu : uIdx hk ≠ yIdx hk r := by intro h; have := congrArg Fin.val h; simp [uIdx, yIdx] at this
  change pderivU hk (MvPolynomial.X (yIdx hk r)) + eulerX k (MvPolynomial.X (yIdx hk r)) = 0
  rw [hX, pderivU_monomial, eulerX_monomial]
  simp [Finsupp.single_apply, hyx, hyx.symm, hyu, hyu.symm]

/-- Dual-number lift of `D_P` to `G_ring k`. -/
private noncomputable def D_G_dualHom {k : ℕ} (hk : 2 ≤ k) :
    G_ring k →+* DualRing (G_ring k) :=
  let g : P_ring k →+* DualRing (G_ring k) :=
    { toFun := fun p => ⟨toG k p, toG k (D_P hk p)⟩
      map_one' := by ext <;> simp
      map_mul' := fun p q => by
        ext
        · simp
        · simp [Derivation.leibniz, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := fun p q => by ext <;> simp }
  IsLocalization.lift (M := Submonoid.powers (X_var k)) (g := g) (by
    rintro ⟨s, hs⟩
    rcases hs with ⟨n, rfl⟩
    rw [map_pow]
    have hu : IsUnit (toG k (X_var k)) :=
      IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers (X_var k)⟩
    exact (DualRing.isUnit_of_val hu).pow n)

private lemma D_G_dualHom_toG {k : ℕ} (hk : 2 ≤ k) (p : P_ring k) :
    D_G_dualHom hk (toG k p) = ⟨toG k p, toG k (D_P hk p)⟩ := by
  change D_G_dualHom hk (algebraMap (P_ring k) (G_ring k) p) = _
  unfold D_G_dualHom
  exact IsLocalization.lift_eq (M := Submonoid.powers (X_var k)) _ p

private lemma D_G_dualHom_val {k : ℕ} (hk : 2 ≤ k) (g : G_ring k) :
    (D_G_dualHom hk g).val = g := by
  have hcomp : (DualRing.fstRingHom (G_ring k)).comp (D_G_dualHom hk) = RingHom.id (G_ring k) := by
    refine IsLocalization.ringHom_ext (M := Submonoid.powers (X_var k)) (RingHom.ext fun p => ?_)
    change (D_G_dualHom hk (toG k p)).val = toG k p
    rw [D_G_dualHom_toG]
  exact congrArg (fun f : G_ring k →+* G_ring k => f g) hcomp

/-- Extension of `∂ = ∂_u + X ∂_X` to a `ℂ`-derivation on `G_ring k`. -/
private noncomputable def D_G {k : ℕ} (hk : 2 ≤ k) :
    Derivation ℂ (G_ring k) (G_ring k) where
  toFun g := (D_G_dualHom hk g).der
  map_add' g₁ g₂ := by rw [map_add]; rfl
  map_smul' c g := by
    rw [Algebra.smul_def, map_mul]
    change (D_G_dualHom hk (algebraMap ℂ (G_ring k) c)).val * (D_G_dualHom hk g).der +
      (D_G_dualHom hk (algebraMap ℂ (G_ring k) c)).der * (D_G_dualHom hk g).val =
      c • (D_G_dualHom hk g).der
    rw [D_G_dualHom_val, D_G_dualHom_val]
    have hc : algebraMap ℂ (G_ring k) c = toG k (MvPolynomial.C c) :=
      IsScalarTower.algebraMap_apply ℂ (P_ring k) (G_ring k) c
    have hder0 : (D_G_dualHom hk (toG k (MvPolynomial.C c))).der = 0 := by
      rw [D_G_dualHom_toG, D_P_C, map_zero]
    rw [hc, hder0, zero_mul, add_zero, ← hc, Algebra.smul_def]
  map_one_eq_zero' := by
    change (D_G_dualHom hk 1).der = 0
    rw [map_one]
    rfl
  leibniz' g₁ g₂ := by
    change (D_G_dualHom hk (g₁ * g₂)).der =
      g₁ • (D_G_dualHom hk g₂).der + g₂ • (D_G_dualHom hk g₁).der
    rw [map_mul]
    change (D_G_dualHom hk g₁).val * (D_G_dualHom hk g₂).der +
      (D_G_dualHom hk g₁).der * (D_G_dualHom hk g₂).val =
      g₁ • (D_G_dualHom hk g₂).der + g₂ • (D_G_dualHom hk g₁).der
    rw [D_G_dualHom_val, D_G_dualHom_val, smul_eq_mul, smul_eq_mul, mul_comm _ g₂]

private lemma D_G_toG {k : ℕ} (hk : 2 ≤ k) (p : P_ring k) :
    D_G hk (toG k p) = toG k (D_P hk p) :=
  congrArg DualRing.der (D_G_dualHom_toG hk p)

private lemma powDeriv_D_G_toG {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (p : P_ring k) :
    NumberField.YuPadic.powDeriv (D_G hk) n (toG k p) =
      toG k (NumberField.YuPadic.powDeriv (D_P hk) n p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ, NumberField.YuPadic.powDeriv_succ, ih, D_G_toG]

/-- Group translation variables `(y, u, X) ↦ (y + v, u, μ X)` on `P_ring k`. -/
private noncomputable def τP_vars {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    Fin (k + 1) → P_ring k := fun idx =>
  if h0 : idx.1 = 0 then MvPolynomial.C (μ : ℂ) * MvPolynomial.X (xIdx k)
  else if h1 : idx.1 = 1 then MvPolynomial.X (uIdx hk)
  else MvPolynomial.X idx + MvPolynomial.C (v ⟨idx.1 - 2, by omega⟩)

private noncomputable def τP_hom {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    P_ring k →ₐ[ℂ] P_ring k :=
  MvPolynomial.aeval (τP_vars hk v μ)

private lemma τP_hom_x {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    τP_hom hk v μ (MvPolynomial.X (xIdx k)) = MvPolynomial.C (μ : ℂ) * MvPolynomial.X (xIdx k) := by
  simp [τP_hom, τP_vars, xIdx]

private lemma τP_hom_u {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    τP_hom hk v μ (MvPolynomial.X (uIdx hk)) = MvPolynomial.X (uIdx hk) := by
  simp [τP_hom, τP_vars, uIdx]

private lemma τP_hom_y {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) (r : Fin (k - 1)) :
    τP_hom hk v μ (MvPolynomial.X (yIdx hk r)) = MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r) := by
  have h0 : (yIdx hk r).1 ≠ 0 := by dsimp [yIdx]; omega
  have h1 : (yIdx hk r).1 ≠ 1 := by dsimp [yIdx]; omega
  have hsub : (⟨(yIdx hk r).1 - 2, by dsimp [yIdx]; omega⟩ : Fin (k - 1)) = r := by
    ext; dsimp [yIdx]; omega
  have hx_eval : τP_hom hk v μ (MvPolynomial.X (yIdx hk r)) = τP_vars hk v μ (yIdx hk r) := by
    simp [τP_hom]
  rw [hx_eval]
  dsimp only [τP_vars]
  rw [dif_neg h0, dif_neg h1, hsub]

private lemma τP_hom_comp {k : ℕ} (hk : 2 ≤ k) (v₁ v₂ : Fin (k - 1) → ℂ) (μ₁ μ₂ : ℂˣ) :
    (τP_hom hk v₁ μ₁).comp (τP_hom hk v₂ μ₂) = τP_hom hk (v₁ + v₂) (μ₁ * μ₂) := by
  have hC : ∀ a : ℂ, τP_hom hk v₁ μ₁ (MvPolynomial.C a) = MvPolynomial.C a :=
    fun a => AlgHom.commutes (τP_hom hk v₁ μ₁) a
  refine MvPolynomial.algHom_ext fun idx => ?_
  by_cases h0 : idx.1 = 0
  · have hidx : idx = xIdx k := Fin.ext h0
    subst hidx
    simp only [AlgHom.comp_apply, τP_hom_x, map_mul, hC]
    rw [Units.val_mul, map_mul]
    ring
  · by_cases h1 : idx.1 = 1
    · have hidx : idx = uIdx hk := Fin.ext h1
      subst hidx
      simp [τP_hom_u]
    · have hidx : idx = yIdx hk ⟨idx.1 - 2, by omega⟩ := by ext; dsimp [yIdx]; omega
      rw [hidx]
      simp only [AlgHom.comp_apply, τP_hom_y, map_add, hC]
      rw [Pi.add_apply, map_add, add_assoc]

private lemma τP_hom_zero_one {k : ℕ} (hk : 2 ≤ k) :
    τP_hom hk 0 1 = AlgHom.id ℂ (P_ring k) := by
  refine MvPolynomial.algHom_ext fun idx => ?_
  by_cases h0 : idx.1 = 0
  · have hidx : idx = xIdx k := Fin.ext h0
    subst hidx; simp [τP_hom_x]
  · by_cases h1 : idx.1 = 1
    · have hidx : idx = uIdx hk := Fin.ext h1
      subst hidx; simp [τP_hom_u]
    · have hidx : idx = yIdx hk ⟨idx.1 - 2, by omega⟩ := by ext; simp [yIdx]; omega
      rw [hidx]; simp [τP_hom_y]

/-- Group translation `ℂ`-algebra automorphism on `P_ring k`. -/
private noncomputable def τP {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    P_ring k ≃ₐ[ℂ] P_ring k :=
  AlgEquiv.ofAlgHom (τP_hom hk v μ) (τP_hom hk (-v) μ⁻¹)
    (by rw [τP_hom_comp, add_neg_cancel, mul_inv_cancel, τP_hom_zero_one])
    (by rw [τP_hom_comp, neg_add_cancel, inv_mul_cancel, τP_hom_zero_one])

private lemma D_P_τP {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) (p : P_ring k) :
    D_P hk (τP hk v μ p) = τP hk v μ (D_P hk p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : τP hk v μ (MvPolynomial.C a) = MvPolynomial.C a := AlgEquiv.commutes _ a
    rw [hC, D_P_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p idx hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp]
    suffices hvar : D_P hk (τP hk v μ (MvPolynomial.X idx)) = τP hk v μ (D_P hk (MvPolynomial.X idx)) by
      rw [hvar]
    change D_P hk (τP_hom hk v μ (MvPolynomial.X idx)) = τP_hom hk v μ (D_P hk (MvPolynomial.X idx))
    by_cases h0 : idx.1 = 0
    · have hidx : idx = xIdx k := Fin.ext h0
      subst hidx
      rw [τP_hom_x, D_P_X_x, Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_P_C, D_P_X_x,
        mul_zero, add_zero, τP_hom_x]
    · by_cases h1 : idx.1 = 1
      · have hidx : idx = uIdx hk := Fin.ext h1
        subst hidx
        rw [τP_hom_u, D_P_X_u, map_one]
      · have hidx : idx = yIdx hk ⟨idx.1 - 2, by omega⟩ := by ext; simp [yIdx]; omega
        rw [hidx, τP_hom_y, D_P_X_y, map_add, D_P_X_y, D_P_C, add_zero, map_zero]

/-- Group translation `ℂ`-algebra homomorphism on `G_ring k`. -/
private noncomputable def τG_ringHom {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    G_ring k →+* G_ring k :=
  let g : P_ring k →+* G_ring k := (toG k : P_ring k →+* G_ring k).comp (τP hk v μ : P_ring k →+* P_ring k)
  IsLocalization.lift (M := Submonoid.powers (X_var k)) (g := g) (by
    rintro ⟨s, hs⟩
    rcases hs with ⟨n, rfl⟩
    rw [map_pow]
    have hgx : g (X_var k) = toG k (MvPolynomial.C (μ : ℂ)) * toG k (X_var k) := by
      change toG k (τP_hom hk v μ (MvPolynomial.X (xIdx k))) = _
      rw [τP_hom_x, map_mul]
      rfl
    rw [hgx]
    have hu1 : IsUnit (toG k (MvPolynomial.C (μ : ℂ))) :=
      (IsUnit.map (MvPolynomial.C : ℂ →+* P_ring k) μ.isUnit).map (toG k : P_ring k →+* G_ring k)
    have hu2 : IsUnit (toG k (X_var k)) :=
      IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers (X_var k)⟩
    exact (hu1.mul hu2).pow n)

private lemma τG_ringHom_toG {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) (p : P_ring k) :
    τG_ringHom hk v μ (toG k p) = toG k (τP hk v μ p) := by
  change τG_ringHom hk v μ (algebraMap (P_ring k) (G_ring k) p) = _
  unfold τG_ringHom
  exact IsLocalization.lift_eq (M := Submonoid.powers (X_var k)) _ p

private lemma τG_ringHom_comp {k : ℕ} (hk : 2 ≤ k) (v₁ v₂ : Fin (k - 1) → ℂ) (μ₁ μ₂ : ℂˣ) :
    (τG_ringHom hk v₁ μ₁).comp (τG_ringHom hk v₂ μ₂) = τG_ringHom hk (v₁ + v₂) (μ₁ * μ₂) := by
  refine IsLocalization.ringHom_ext (M := Submonoid.powers (X_var k)) (RingHom.ext fun p => ?_)
  change τG_ringHom hk v₁ μ₁ (τG_ringHom hk v₂ μ₂ (toG k p)) =
    τG_ringHom hk (v₁ + v₂) (μ₁ * μ₂) (toG k p)
  rw [τG_ringHom_toG, τG_ringHom_toG, τG_ringHom_toG]
  congr 1
  exact congrArg (fun f : P_ring k →ₐ[ℂ] P_ring k => f p) (τP_hom_comp hk v₁ v₂ μ₁ μ₂)

private lemma τG_ringHom_zero_one {k : ℕ} (hk : 2 ≤ k) :
    τG_ringHom hk 0 1 = RingHom.id (G_ring k) := by
  refine IsLocalization.ringHom_ext (M := Submonoid.powers (X_var k)) (RingHom.ext fun p => ?_)
  change τG_ringHom hk 0 1 (toG k p) = toG k p
  rw [τG_ringHom_toG]
  congr 1
  exact congrArg (fun f : P_ring k →ₐ[ℂ] P_ring k => f p) (τP_hom_zero_one hk)

/-- Group translation `ℂ`-algebra automorphism on `G_ring k`. -/
private noncomputable def τG {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    G_ring k ≃ₐ[ℂ] G_ring k where
  toFun := τG_ringHom hk v μ
  invFun := τG_ringHom hk (-v) μ⁻¹
  left_inv g := by
    have h := congrArg (fun f : G_ring k →+* G_ring k => f g) (τG_ringHom_comp hk (-v) v μ⁻¹ μ)
    rw [neg_add_cancel, inv_mul_cancel, τG_ringHom_zero_one] at h
    exact h
  right_inv g := by
    have h := congrArg (fun f : G_ring k →+* G_ring k => f g) (τG_ringHom_comp hk v (-v) μ μ⁻¹)
    rw [add_neg_cancel, mul_inv_cancel, τG_ringHom_zero_one] at h
    exact h
  map_mul' := map_mul (τG_ringHom hk v μ)
  map_add' := map_add (τG_ringHom hk v μ)
  map_smul' c g := by
    change τG_ringHom hk v μ (c • g) = c • τG_ringHom hk v μ g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    have hc : algebraMap ℂ (G_ring k) c = toG k (MvPolynomial.C c) :=
      IsScalarTower.algebraMap_apply ℂ (P_ring k) (G_ring k) c
    have hC : τP hk v μ (MvPolynomial.C c) = MvPolynomial.C c := AlgEquiv.commutes _ c
    rw [hc, τG_ringHom_toG, hC]

private lemma τG_toG {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) (p : P_ring k) :
    τG hk v μ (toG k p) = toG k (τP hk v μ p) :=
  τG_ringHom_toG hk v μ p

private lemma D_G_τG {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) (g : G_ring k) :
    D_G hk (τG hk v μ g) = τG hk v μ (D_G hk g) := by
  have hcomp :
      (D_G_dualHom hk).comp (τG hk v μ : G_ring k →+* G_ring k) =
      (DualRing.mapRingHom (τG hk v μ : G_ring k →+* G_ring k)).comp (D_G_dualHom hk) := by
    refine IsLocalization.ringHom_ext (M := Submonoid.powers (X_var k)) (RingHom.ext fun p => ?_)
    ext
    · change (D_G_dualHom hk (τG hk v μ (toG k p))).val = τG hk v μ (D_G_dualHom hk (toG k p)).val
      rw [τG_toG, D_G_dualHom_toG, D_G_dualHom_toG, τG_toG]
    · change (D_G_dualHom hk (τG hk v μ (toG k p))).der = τG hk v μ (D_G_dualHom hk (toG k p)).der
      rw [τG_toG, D_G_dualHom_toG, D_G_dualHom_toG, τG_toG, D_P_τP]
  exact congrArg (fun f : G_ring k →+* DualRing (G_ring k) => (f g).der) hcomp

/-- Evaluation homomorphism `(y, u, X) ↦ (v, 0, μ)` on `P_ring k`. -/
private noncomputable def evalPt {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂ) :
    P_ring k →+* ℂ :=
  MvPolynomial.eval fun idx =>
    if h0 : idx.1 = 0 then μ
    else if h1 : idx.1 = 1 then 0
    else v ⟨idx.1 - 2, by omega⟩

private lemma evalPt_x {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂ) :
    evalPt hk v μ (MvPolynomial.X (xIdx k)) = μ := by
  simp [evalPt, xIdx]

private lemma evalPt_u {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂ) :
    evalPt hk v μ (MvPolynomial.X (uIdx hk)) = 0 := by
  simp [evalPt, uIdx]

private lemma evalPt_y {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂ) (r : Fin (k - 1)) :
    evalPt hk v μ (MvPolynomial.X (yIdx hk r)) = v r := by
  have h0 : (yIdx hk r).1 ≠ 0 := by dsimp [yIdx]; omega
  have h1 : (yIdx hk r).1 ≠ 1 := by dsimp [yIdx]; omega
  have hsub : (⟨(yIdx hk r).1 - 2, by dsimp [yIdx]; omega⟩ : Fin (k - 1)) = r := by
    ext; dsimp [yIdx]; omega
  dsimp only [evalPt]
  rw [MvPolynomial.eval_X, dif_neg h0, dif_neg h1, hsub]

private lemma powDeriv_pderivU_monomial {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (d : Fin (k + 1) →₀ ℕ) (a : ℂ) :
    NumberField.YuPadic.powDeriv (pderivU hk) n (MvPolynomial.monomial d a) =
      if n ≤ d (uIdx hk) then
        MvPolynomial.monomial (d - Finsupp.single (uIdx hk) n)
          ((Nat.descFactorial (d (uIdx hk)) n : ℂ) * a)
      else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ, ih]
    by_cases h1 : n ≤ d (uIdx hk)
    · by_cases h2 : n + 1 ≤ d (uIdx hk)
      · rw [if_pos h1, if_pos h2, pderivU_monomial]
        have hsub1 : (d - Finsupp.single (uIdx hk) n) (uIdx hk) = d (uIdx hk) - n := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply]
        have hsub2 : d - Finsupp.single (uIdx hk) n - Finsupp.single (uIdx hk) 1 =
            d - Finsupp.single (uIdx hk) (n + 1) := by
          ext i
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs <;> omega
        rw [hsub1, hsub2, Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]
      · rw [if_pos h1, if_neg h2, pderivU_monomial]
        have hsub1 : (d - Finsupp.single (uIdx hk) n) (uIdx hk) = 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [hsub1, Nat.cast_zero, zero_mul, map_zero]
    · have h2 : ¬ n + 1 ≤ d (uIdx hk) := by omega
      rw [if_neg h1, if_neg h2, map_zero]

private lemma powDeriv_D_P_of_x_zero {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (d : Fin (k + 1) →₀ ℕ)
    (hd : d (xIdx k) = 0) (a : ℂ) :
    NumberField.YuPadic.powDeriv (D_P hk) n (MvPolynomial.monomial d a) =
      NumberField.YuPadic.powDeriv (pderivU hk) n (MvPolynomial.monomial d a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ, NumberField.YuPadic.powDeriv_succ, ih,
      powDeriv_pderivU_monomial]
    by_cases h : n ≤ d (uIdx hk)
    · rw [if_pos h]
      change pderivU hk _ + eulerX k _ = pderivU hk _
      rw [eulerX_monomial]
      have hx : (d - Finsupp.single (uIdx hk) n) (xIdx k) = 0 := by
        have hxu : uIdx hk ≠ xIdx k := by intro hh; have := congrArg Fin.val hh; simp [uIdx, xIdx] at this
        simp [Finsupp.tsub_apply, Finsupp.single_apply, hxu, hd]
      rw [hx, Nat.cast_zero, zero_mul, map_zero, add_zero]
    · rw [if_neg h, map_zero, map_zero]

private lemma powDeriv_D_P_X_pow {k : ℕ} (hk : 2 ≤ k) (j n : ℕ) :
    NumberField.YuPadic.powDeriv (D_P hk) n (MvPolynomial.X (xIdx k) ^ j) =
      MvPolynomial.C ((j : ℂ) ^ n) * MvPolynomial.X (xIdx k) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      D_P_C, mul_zero, add_zero]
    have hDXj : D_P hk (MvPolynomial.X (xIdx k) ^ j) =
        MvPolynomial.C (j : ℂ) * MvPolynomial.X (xIdx k) ^ j := by
      have hxu : uIdx hk ≠ xIdx k := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
      change pderivU hk _ + eulerX k _ = _
      rw [MvPolynomial.X_pow_eq_monomial, pderivU_monomial, eulerX_monomial,
        Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_same]
      simp only [Nat.cast_zero, zero_mul, map_zero, zero_add, mul_one]
      ext d
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    rw [hDXj, pow_succ, map_mul]
    ring

private lemma powDeriv_D_P_mul_of_D_eq_zero {k : ℕ} (hk : 2 ≤ k) {p : P_ring k}
    (hp : D_P hk p = 0) (q : P_ring k) (n : ℕ) :
    NumberField.YuPadic.powDeriv (D_P hk) n (p * q) =
      p * NumberField.YuPadic.powDeriv (D_P hk) n q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ, NumberField.YuPadic.powDeriv_succ, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, mul_zero, add_zero]

private lemma D_P_binomMvPoly_y {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (ν : ℕ) :
    D_P hk (binomMvPoly (yIdx hk r) ν) = 0 := by
  unfold binomMvPoly
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_P_C, mul_zero, add_zero]
  suffices hprod : ∀ s : Finset ℕ,
      D_P hk (∏ m ∈ s, (MvPolynomial.X (yIdx hk r) - MvPolynomial.C (m : ℂ))) = 0 by
    rw [hprod, mul_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, mul_zero,
      zero_add, map_sub, D_P_X_y, D_P_C, sub_self, mul_zero]

/-- Evaluation of `∂^t f` at `(y(s), 0, ψ(s))` recovers the interpolation matrix linear combination. -/
private lemma evalPt_powDeriv_f {E : Type*} [Field E] (σ : E →+* ℂ)
    {k K J : ℕ} (hk : 2 ≤ k) (c : RowIdx k K J → E)
    (ys : Fin (k - 1) → ℤ) (ψs : E) (t : ℕ) :
    evalPt hk (fun r => (ys r : ℂ)) (σ ψs)
      (NumberField.YuPadic.powDeriv (D_P hk) t
        (∑ row : RowIdx k K J, MvPolynomial.C (σ (c row)) * basisPoly hk row)) =
    σ (∑ row : RowIdx k K J, c row * interpEntry ys ψs row.nu row.i row.j t) := by
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun row _ => ?_
  have hY0 : D_P hk (∏ r : Fin (k - 1), binomMvPoly (yIdx hk r) (row.nu r)) = 0 := by
    suffices ∀ s : Finset (Fin (k - 1)),
        D_P hk (∏ r ∈ s, binomMvPoly (yIdx hk r) (row.nu r)) = 0 from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
        D_P_binomMvPoly_y, mul_zero, mul_zero, add_zero]
  have hCY0 : D_P hk (MvPolynomial.C (σ (c row)) *
      ∏ r : Fin (k - 1), binomMvPoly (yIdx hk r) (row.nu r)) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, D_P_C, hY0, mul_zero, mul_zero, add_zero]
  have hbas : MvPolynomial.C (σ (c row)) * basisPoly hk row =
      (MvPolynomial.C (σ (c row)) * ∏ r : Fin (k - 1), binomMvPoly (yIdx hk r) (row.nu r)) *
        ((MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) * MvPolynomial.X (uIdx hk) ^ row.i) *
          MvPolynomial.X (xIdx k) ^ row.j) := by
    unfold basisPoly; ring
  rw [hbas, powDeriv_D_P_mul_of_D_eq_zero hk hCY0, NumberField.YuPadic.powDeriv_mul,
    map_mul, map_mul, map_sum]
  have hevalY : evalPt hk (fun r => (ys r : ℂ)) (σ ψs)
      (∏ r : Fin (k - 1), binomMvPoly (yIdx hk r) (row.nu r)) =
      ((mvIntBinom ys row.nu : ℤ) : ℂ) := by
    unfold mvIntBinom
    rw [Int.cast_prod, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    unfold binomMvPoly
    rw [intBinom_cast_complex, map_mul, map_prod]
    simp only [evalPt, MvPolynomial.eval_C]
    congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [map_sub, MvPolynomial.eval_C]
    change evalPt hk (fun r => (ys r : ℂ)) (σ ψs) (MvPolynomial.X (yIdx hk r)) - (m : ℂ) = _
    rw [evalPt_y]
  have hevalU : ∀ m : ℕ, evalPt hk (fun r => (ys r : ℂ)) (σ ψs)
      (NumberField.YuPadic.powDeriv (D_P hk) m
        (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) * MvPolynomial.X (uIdx hk) ^ row.i)) =
      if m = row.i then 1 else 0 := by
    intro m
    rw [powDeriv_D_P_mul_of_D_eq_zero hk (D_P_C hk _)]
    have hxu : xIdx k ≠ uIdx hk := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
    have hx0 : (Finsupp.single (uIdx hk) row.i) (xIdx k) = 0 := by
      simp [Finsupp.single_apply, hxu.symm]
    rw [MvPolynomial.X_pow_eq_monomial, powDeriv_D_P_of_x_zero hk m _ hx0,
      powDeriv_pderivU_monomial]
    by_cases hm : m = row.i
    · rw [hm]
      have hle : row.i ≤ (Finsupp.single (uIdx hk) row.i) (uIdx hk) := by simp
      rw [if_pos hle, if_pos rfl]
      have hsub0 : Finsupp.single (uIdx hk) row.i - Finsupp.single (uIdx hk) row.i = 0 := tsub_self _
      have hval : (Finsupp.single (uIdx hk) row.i) (uIdx hk) = row.i := Finsupp.single_eq_same
      rw [hsub0, hval, Nat.descFactorial_self, mul_one, map_mul]
      have hmon0 : (MvPolynomial.monomial 0 (row.i.factorial : ℂ) : P_ring k) =
          MvPolynomial.C (row.i.factorial : ℂ) := by
        ext d; simp [MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, eq_comm]
      rw [hmon0]
      simp only [evalPt, MvPolynomial.eval_C]
      exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero row.i)
    · rw [if_neg hm]
      by_cases hle : m ≤ (Finsupp.single (uIdx hk) row.i) (uIdx hk)
      · rw [if_pos hle, map_mul]
        have hlt : m < row.i := by
          simp only [Finsupp.single_eq_same] at hle
          omega
        have heval_mon : evalPt hk (fun r => (ys r : ℂ)) (σ ψs)
            (MvPolynomial.monomial (Finsupp.single (uIdx hk) row.i - Finsupp.single (uIdx hk) m)
              (((Finsupp.single (uIdx hk) row.i) (uIdx hk)).descFactorial m * 1)) = 0 := by
          have hsub : Finsupp.single (uIdx hk) row.i - Finsupp.single (uIdx hk) m =
              Finsupp.single (uIdx hk) (row.i - m) := by
            ext idx
            simp only [Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs <;> omega
          rw [hsub]
          have hmon_eq : (MvPolynomial.monomial (Finsupp.single (uIdx hk) (row.i - m))
              (((Finsupp.single (uIdx hk) row.i) (uIdx hk)).descFactorial m * 1) : P_ring k) =
              MvPolynomial.C (((Finsupp.single (uIdx hk) row.i) (uIdx hk)).descFactorial m : ℂ) *
                MvPolynomial.X (uIdx hk) ^ (row.i - m) := by
            rw [MvPolynomial.X_pow_eq_monomial, mul_one]
            ext d
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            split_ifs <;> simp
          rw [hmon_eq, map_mul, map_pow, evalPt_u, zero_pow (by omega), mul_zero]
        rw [heval_mon, mul_zero]
      · rw [if_neg hle, mul_zero, map_zero]
  have hsum_eval :
      ∑ m ∈ Finset.range (t + 1),
        evalPt hk (fun r => (ys r : ℂ)) (σ ψs)
          ((t.choose m : P_ring k) *
            NumberField.YuPadic.powDeriv (D_P hk) m
              (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) * MvPolynomial.X (uIdx hk) ^ row.i) *
            NumberField.YuPadic.powDeriv (D_P hk) (t - m) (MvPolynomial.X (xIdx k) ^ row.j)) =
      if t < row.i then 0
      else (t.choose row.i : ℂ) * (row.j : ℂ) ^ (t - row.i) * (σ ψs) ^ row.j := by
    have hterm : ∀ m ∈ Finset.range (t + 1),
        evalPt hk (fun r => (ys r : ℂ)) (σ ψs)
          ((t.choose m : P_ring k) *
            NumberField.YuPadic.powDeriv (D_P hk) m
              (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) * MvPolynomial.X (uIdx hk) ^ row.i) *
            NumberField.YuPadic.powDeriv (D_P hk) (t - m) (MvPolynomial.X (xIdx k) ^ row.j)) =
        if m = row.i then (t.choose m : ℂ) * (row.j : ℂ) ^ (t - m) * (σ ψs) ^ row.j else 0 := by
      intro m _
      rw [map_mul, map_mul, map_natCast, hevalU m, powDeriv_D_P_X_pow, map_mul]
      have hX_eval : evalPt hk (fun r => (ys r : ℂ)) (σ ψs) (MvPolynomial.X (xIdx k) ^ row.j) =
          (σ ψs) ^ row.j := by rw [map_pow, evalPt_x]
      have hC : evalPt hk (fun r => (ys r : ℂ)) (σ ψs) (MvPolynomial.C ((row.j : ℂ) ^ (t - m))) =
          (row.j : ℂ) ^ (t - m) := by simp [evalPt]
      rw [hX_eval, hC]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    by_cases hti : t < row.i
    · rw [if_pos hti]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      exact if_neg (by omega)
    · rw [if_neg hti, Finset.sum_eq_single row.i]
      · rw [if_pos rfl]
      · intro m _ hne; exact if_neg hne
      · intro hnot
        exfalso
        apply hnot
        exact Finset.mem_range.mpr (by omega)
  rw [hsum_eval, hevalY]
  have hC_eval : evalPt hk (fun r => (ys r : ℂ)) (σ ψs) (MvPolynomial.C (σ (c row))) = σ (c row) := by
    simp [evalPt]
  rw [hC_eval]
  unfold interpEntry
  by_cases hti : t < row.i
  · rw [if_pos hti, if_pos hti, mul_zero, mul_zero, map_zero]
  · rw [if_neg hti, if_neg hti]
    simp only [map_mul, map_intCast, map_natCast, map_pow]
    ring

/-- Canonical `ℂ`-algebra embedding `ℂ[y₁, …, y_{k-1}] →ₐ[ℂ] P_ring k`. -/
private noncomputable def embY {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] P_ring k :=
  MvPolynomial.aeval fun r => MvPolynomial.X (yIdx hk r)

/-- Canonical `ℂ`-algebra embedding `ℂ[y₁, …, y_{k-1}] →ₐ[ℂ] G_ring k`. -/
private noncomputable def embY_G {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] G_ring k :=
  (toG k).comp (embY hk)

/-- Canonical `ℂ`-algebra embedding `ℂ[u, y₁, …, y_{k-1}] →ₐ[ℂ] P_ring k`. -/
private noncomputable def embYU {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial (Fin k) ℂ →ₐ[ℂ] P_ring k :=
  MvPolynomial.aeval fun i =>
    if h0 : i.1 = 0 then MvPolynomial.X (uIdx hk)
    else MvPolynomial.X (yIdx hk ⟨i.1 - 1, by omega⟩)

/-- Canonical `ℂ`-algebra embedding `ℂ[u, y₁, …, y_{k-1}] →ₐ[ℂ] G_ring k`. -/
private noncomputable def embYU_G {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial (Fin k) ℂ →ₐ[ℂ] G_ring k :=
  (toG k).comp (embYU hk)

private lemma exists_embY_eq {k : ℕ} (hk : 2 ≤ k) {q : P_ring k}
    (hq : ∀ d ∈ q.support, d (xIdx k) = 0 ∧ d (uIdx hk) = 0) :
    ∃ q' : MvPolynomial (Fin (k - 1)) ℂ, embY hk q' = q := by
  classical
  have hmon : ∀ (d : Fin (k + 1) →₀ ℕ) (a : ℂ),
      d (xIdx k) = 0 → d (uIdx hk) = 0 →
      ∃ p' : MvPolynomial (Fin (k - 1)) ℂ, embY hk p' = MvPolynomial.monomial d a := by
    intro d a hdx hdu
    refine ⟨MvPolynomial.C a * ∏ r : Fin (k - 1), MvPolynomial.X r ^ d (yIdx hk r), ?_⟩
    have hC : embY hk (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes (embY hk) a
    have hX : ∀ r : Fin (k - 1), embY hk (MvPolynomial.X r) = MvPolynomial.X (yIdx hk r) :=
      fun r => MvPolynomial.aeval_X _ r
    simp only [map_mul, hC, map_prod, map_pow, hX]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    congr 1
    have hfilt : (∏ i : Fin (k + 1), (MvPolynomial.X i : P_ring k) ^ d i) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => 2 ≤ i.1),
          (MvPolynomial.X i : P_ring k) ^ d i := by
      symm
      refine Finset.prod_filter_of_ne fun i _ hne => ?_
      by_contra hlt
      have hi : i = xIdx k ∨ i = uIdx hk := by
        rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hi with rfl | rfl
      · exact hne (by rw [hdx, pow_zero])
      · exact hne (by rw [hdu, pow_zero])
    rw [hfilt]
    refine Finset.prod_bij (fun (r : Fin (k - 1)) _ => yIdx hk r) ?_ ?_ ?_ ?_
    · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, yIdx]; omega
    · intro r₁ _ r₂ _ heq
      ext; have := congrArg Fin.val heq; dsimp [yIdx] at this; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, by ext; dsimp [yIdx]; omega⟩
    · intro r _; rfl
  choose f hf using fun d : q.support => hmon d.1 (q.coeff d.1) (hq d.1 d.2).1 (hq d.1 d.2).2
  refine ⟨∑ d ∈ q.support.attach, f d, ?_⟩
  rw [map_sum]
  calc ∑ d ∈ q.support.attach, embY hk (f d)
      = ∑ d ∈ q.support.attach, MvPolynomial.monomial d.1 (q.coeff d.1) :=
        Finset.sum_congr rfl fun d _ => hf d
    _ = ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d) :=
        Finset.sum_attach q.support (fun d => MvPolynomial.monomial d (q.coeff d))
    _ = q := (MvPolynomial.as_sum q).symm

private lemma exists_embYU_eq {k : ℕ} (hk : 2 ≤ k) {q : P_ring k}
    (hq : ∀ d ∈ q.support, d (xIdx k) = 0) :
    ∃ q' : MvPolynomial (Fin k) ℂ, embYU hk q' = q := by
  classical
  have hmon : ∀ (d : Fin (k + 1) →₀ ℕ) (a : ℂ),
      d (xIdx k) = 0 →
      ∃ p' : MvPolynomial (Fin k) ℂ, embYU hk p' = MvPolynomial.monomial d a := by
    intro d a hdx
    refine ⟨MvPolynomial.C a *
      ∏ i : Fin k, MvPolynomial.X i ^ d (⟨i.1 + 1, by omega⟩ : Fin (k + 1)), ?_⟩
    have hC : embYU hk (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes (embYU hk) a
    rw [map_mul, hC, map_prod]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    congr 1
    have hfilt : (∏ i : Fin (k + 1), (MvPolynomial.X i : P_ring k) ^ d i) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => 1 ≤ i.1),
          (MvPolynomial.X i : P_ring k) ^ d i := by
      symm
      refine Finset.prod_filter_of_ne fun i _ hne => ?_
      by_contra hlt
      have hi : i = xIdx k := Fin.ext (show i.1 = 0 by omega)
      subst hi
      exact hne (by rw [hdx, pow_zero])
    rw [hfilt]
    refine Finset.prod_bij (fun (i : Fin k) _ => (⟨i.1 + 1, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ _ i₂ _ heq
      ext; have := congrArg Fin.val heq; dsimp at this; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    · intro i _
      rw [map_pow]
      congr 1
      unfold embYU
      rw [MvPolynomial.aeval_X]
      by_cases h0 : i.1 = 0
      · rw [dif_pos h0]; congr 1; ext; dsimp [uIdx]; omega
      · rw [dif_neg h0]; congr 1; ext; dsimp [yIdx]; omega
  choose f hf using fun d : q.support => hmon d.1 (q.coeff d.1) (hq d.1 d.2)
  refine ⟨∑ d ∈ q.support.attach, f d, ?_⟩
  rw [map_sum]
  calc ∑ d ∈ q.support.attach, embYU hk (f d)
      = ∑ d ∈ q.support.attach, MvPolynomial.monomial d.1 (q.coeff d.1) :=
        Finset.sum_congr rfl fun d _ => hf d
    _ = ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d) :=
        Finset.sum_attach q.support (fun d => MvPolynomial.monomial d (q.coeff d))
    _ = q := (MvPolynomial.as_sum q).symm

/-- `X^j`-homogeneous slice of a polynomial `p : P_ring k`. -/
private noncomputable def sliceX {k : ℕ} (p : P_ring k) (j : ℕ) : P_ring k :=
  ∑ d ∈ p.support.filter (fun d => d (xIdx k) = j), MvPolynomial.monomial d (p.coeff d)

/-- `X^j`-slice with `X^j` divided out. -/
private noncomputable def sliceX0 {k : ℕ} (p : P_ring k) (j : ℕ) : P_ring k :=
  ∑ d ∈ p.support.filter (fun d => d (xIdx k) = j),
    MvPolynomial.monomial (d - Finsupp.single (xIdx k) j) (p.coeff d)

private lemma sum_sliceX {k : ℕ} (p : P_ring k) :
    ∑ j ∈ p.support.image (fun d => d (xIdx k)), sliceX p j = p := by
  classical
  unfold sliceX
  rw [Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem _ hd)]
  exact (MvPolynomial.as_sum p).symm

private lemma sliceX_eq_sliceX0_mul {k : ℕ} (p : P_ring k) (j : ℕ) :
    sliceX p j = sliceX0 p j * X_var k ^ j := by
  unfold sliceX sliceX0 X_var
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdj : d (xIdx k) = j := (Finset.mem_filter.mp hd).2
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
  refine congrArg (fun s => MvPolynomial.monomial s (p.coeff d)) ?_
  ext i
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with hi
  · subst hi; omega
  · omega

private lemma sliceX_support {k : ℕ} (p : P_ring k) (j : ℕ) {d : Fin (k + 1) →₀ ℕ}
    (hd : d ∈ (sliceX p j).support) : d ∈ p.support ∧ d (xIdx k) = j := by
  classical
  rw [MvPolynomial.mem_support_iff] at hd
  unfold sliceX at hd
  rw [mvCoeff_sum] at hd
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.coeff_monomial] at hne
  have hde : d = e := by by_contra h; exact hne (if_neg h)
  subst hde
  exact Finset.mem_filter.mp he

private lemma sliceX0_support {k : ℕ} (p : P_ring k) (j : ℕ) {d : Fin (k + 1) →₀ ℕ}
    (hd : d ∈ (sliceX0 p j).support) :
    d (xIdx k) = 0 ∧ ∃ e ∈ p.support, e (xIdx k) = j ∧ d = e - Finsupp.single (xIdx k) j := by
  classical
  rw [MvPolynomial.mem_support_iff] at hd
  unfold sliceX0 at hd
  rw [mvCoeff_sum] at hd
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.coeff_monomial] at hne
  have hde : d = e - Finsupp.single (xIdx k) j := by by_contra h; exact hne (if_neg h)
  have he' := Finset.mem_filter.mp he
  refine ⟨?_, e, he'.1, he'.2, hde⟩
  rw [hde, Finsupp.tsub_apply, Finsupp.single_eq_same, he'.2, tsub_self]

/-- **Claim 1 (Purely algebraic):** any `D_G`-invariant ideal `P` of `G_ring k` is generated by
`P ∩ ℂ[y₁, …, y_{k-1}]`. -/
private lemma claim1_deriv_invariant_ideal {k : ℕ} (hk : 2 ≤ k) (P : Ideal (G_ring k))
    (hinv : ∀ g ∈ P, D_G hk g ∈ P) :
    P = (P.comap (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k)).map
          (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k) := by
  classical
  let I : Ideal (G_ring k) :=
    (P.comap (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k)).map
      (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k)
  refine le_antisymm ?_ Ideal.map_comap_le
  -- First prove for polynomials `q` with `d (xIdx k) = 0` and `d (uIdx hk) ≤ M` by induction on `M`.
  have hq_mem : ∀ (M : ℕ) (q : P_ring k),
      (∀ d ∈ q.support, d (xIdx k) = 0 ∧ d (uIdx hk) ≤ M) →
      toG k q ∈ P → toG k q ∈ I := by
    intro M
    induction M with
    | zero =>
      intro q hq hqP
      obtain ⟨q', hq'⟩ := exists_embY_eq hk (fun d hd => ⟨(hq d hd).1, Nat.le_zero.mp (hq d hd).2⟩)
      have hmem : q' ∈ P.comap (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k) := by
        change toG k (embY hk q') ∈ P
        rwa [hq']
      rw [← hq']
      exact Ideal.mem_map_of_mem _ hmem
    | succ M ih =>
      intro q hq hqP
      let topSet := q.support.filter (fun d => d (uIdx hk) = M + 1)
      let c_top : P_ring k :=
        ∑ d ∈ topSet, MvPolynomial.monomial (d - Finsupp.single (uIdx hk) (M + 1)) (q.coeff d)
      have hpow_q : NumberField.YuPadic.powDeriv (D_P hk) (M + 1) q =
          ((M + 1).factorial : ℂ) • c_top := by
        conv_lhs => rw [MvPolynomial.as_sum q]
        rw [map_sum]
        have hterm : ∀ d ∈ q.support,
            NumberField.YuPadic.powDeriv (D_P hk) (M + 1) (MvPolynomial.monomial d (q.coeff d)) =
              if d (uIdx hk) = M + 1 then
                ((M + 1).factorial : ℂ) •
                  MvPolynomial.monomial (d - Finsupp.single (uIdx hk) (M + 1)) (q.coeff d)
              else 0 := by
          intro d hd
          rw [powDeriv_D_P_of_x_zero hk (M + 1) d (hq d hd).1, powDeriv_pderivU_monomial]
          have hle : d (uIdx hk) ≤ M + 1 := (hq d hd).2
          by_cases heq : d (uIdx hk) = M + 1
          · rw [if_pos (by omega), if_pos heq, heq, Nat.descFactorial_self, smul_mvMonomial]
          · rw [if_neg (by omega), if_neg heq]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        dsimp only [c_top, topSet]
        rw [Finset.smul_sum]
      have hpow_G_mem : ∀ (n : ℕ) (g : G_ring k), g ∈ P →
          NumberField.YuPadic.powDeriv (D_G hk) n g ∈ P := by
        intro n
        induction n with
        | zero => intro g hg; simpa using hg
        | succ n ihn =>
          intro g hg
          rw [NumberField.YuPadic.powDeriv_succ]
          exact hinv _ (ihn g hg)
      have hctop_P : toG k c_top ∈ P := by
        have h1 : toG k (NumberField.YuPadic.powDeriv (D_P hk) (M + 1) q) ∈ P := by
          rw [← powDeriv_D_G_toG]
          exact hpow_G_mem (M + 1) (toG k q) hqP
        rw [hpow_q, map_smul, Algebra.smul_def] at h1
        have hinv_mem := P.mul_mem_left (algebraMap ℂ (G_ring k) (((M + 1).factorial : ℂ)⁻¹)) h1
        rw [← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (M + 1)), map_one, one_mul] at hinv_mem
        exact hinv_mem
      have hctop_supp : ∀ d ∈ c_top.support, d (xIdx k) = 0 ∧ d (uIdx hk) = 0 := by
        intro d hd
        rw [MvPolynomial.mem_support_iff] at hd
        dsimp only [c_top] at hd
        rw [mvCoeff_sum] at hd
        obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        rw [MvPolynomial.coeff_monomial] at hne
        have hde : d = e - Finsupp.single (uIdx hk) (M + 1) := by by_contra h; exact hne (if_neg h)
        have he' := Finset.mem_filter.mp he
        have hxu : uIdx hk ≠ xIdx k := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
        rw [hde]
        constructor
        · simp [Finsupp.tsub_apply, Finsupp.single_apply, hxu, (hq e he'.1).1]
        · simp [Finsupp.tsub_apply, Finsupp.single_apply, he'.2]
      obtain ⟨c_top', hc_top'⟩ := exists_embY_eq hk hctop_supp
      have hctop_I : toG k c_top ∈ I := by
        have hmem : c_top' ∈ P.comap (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k) := by
          change toG k (embY hk c_top') ∈ P
          rwa [hc_top']
        rw [← hc_top']
        exact Ideal.mem_map_of_mem _ hmem
      let q_rem : P_ring k :=
        ∑ d ∈ q.support.filter (fun d => ¬ d (uIdx hk) = M + 1), MvPolynomial.monomial d (q.coeff d)
      have hq_split : q = c_top * MvPolynomial.X (uIdx hk) ^ (M + 1) + q_rem := by
        have htop_mul : c_top * MvPolynomial.X (uIdx hk) ^ (M + 1) =
            ∑ d ∈ topSet, MvPolynomial.monomial d (q.coeff d) := by
          dsimp only [c_top]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdu : d (uIdx hk) = M + 1 := (Finset.mem_filter.mp hd).2
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
          refine congrArg (fun s => MvPolynomial.monomial s _) ?_
          ext i
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hi
          · subst hi; omega
          · omega
        rw [htop_mul]
        dsimp only [topSet, q_rem]
        rw [Finset.sum_filter_add_sum_filter_not]
        exact MvPolynomial.as_sum q
      have hqrem_P : toG k q_rem ∈ P := by
        have hsub : toG k q_rem = toG k q - toG k c_top * toG k (MvPolynomial.X (uIdx hk) ^ (M + 1)) := by
          rw [hq_split, map_add, map_mul]; ring
        rw [hsub]
        exact P.sub_mem hqP (P.mul_mem_right _ hctop_P)
      have hqrem_supp : ∀ d ∈ q_rem.support, d (xIdx k) = 0 ∧ d (uIdx hk) ≤ M := by
        intro d hd
        rw [MvPolynomial.mem_support_iff] at hd
        dsimp only [q_rem] at hd
        rw [mvCoeff_sum] at hd
        obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        rw [MvPolynomial.coeff_monomial] at hne
        have hde : d = e := by by_contra h; exact hne (if_neg h)
        subst hde
        have he' := Finset.mem_filter.mp he
        exact ⟨(hq d he'.1).1, by have := (hq d he'.1).2; omega⟩
      have hqrem_I : toG k q_rem ∈ I := ih q_rem hqrem_supp hqrem_P
      rw [hq_split, map_add, map_mul]
      exact I.add_mem (I.mul_mem_right _ hctop_I) hqrem_I
  -- Now prove `toG k p ∈ I` for every `p : P_ring k` with `toG k p ∈ P`.
  have hp_mem : ∀ p : P_ring k, toG k p ∈ P → toG k p ∈ I := by
    intro p hpP
    let W : Submodule ℂ (P_ring k) := (P.restrictScalars ℂ).comap (toG k).toLinearMap
    let T : Module.End ℂ (P_ring k) := (D_P hk).toLinearMap
    have hTW : ∀ q ∈ W, T q ∈ W := by
      intro q hq
      change toG k (D_P hk q) ∈ P
      rw [← D_G_toG]
      exact hinv _ hq
    let S_X := p.support.image (fun d => d (xIdx k))
    let D_u := p.support.sup (fun d => d (uIdx hk)) + 1
    have hann : ∀ j ∈ S_X, ((T - (j : ℂ) • (1 : Module.End ℂ (P_ring k))) ^ D_u) (sliceX p j) = 0 := by
      intro j _
      have hstep : ∀ (n : ℕ) (q : P_ring k), (∀ d ∈ q.support, d (xIdx k) = j) →
          ((T - (j : ℂ) • (1 : Module.End ℂ (P_ring k))) ^ n) q =
            NumberField.YuPadic.powDeriv (pderivU hk) n q := by
        intro n
        induction n with
        | zero => intro q _; rfl
        | succ n ihn =>
          intro q hqj
          rw [pow_succ', NumberField.YuPadic.powDeriv_succ]
          change (T - (j : ℂ) • (1 : Module.End ℂ (P_ring k)))
            (((T - (j : ℂ) • (1 : Module.End ℂ (P_ring k))) ^ n) q) = _
          rw [ihn q hqj]
          set r := NumberField.YuPadic.powDeriv (pderivU hk) n q
          have hrj : ∀ d ∈ r.support, d (xIdx k) = j := by
            have hpres : ∀ (m : ℕ) (q' : P_ring k), (∀ d ∈ q'.support, d (xIdx k) = j) →
                ∀ d ∈ (NumberField.YuPadic.powDeriv (pderivU hk) m q').support, d (xIdx k) = j := by
              intro m
              induction m with
              | zero => intro q' hq'; exact hq'
              | succ m ihm =>
                intro q' hq' d hd
                rw [NumberField.YuPadic.powDeriv_succ] at hd
                set q'' := NumberField.YuPadic.powDeriv (pderivU hk) m q'
                have hq'' := ihm q' hq'
                rw [MvPolynomial.mem_support_iff] at hd
                change (pderivU_fun hk q'').coeff d ≠ 0 at hd
                unfold pderivU_fun at hd
                rw [mvCoeff_sum] at hd
                obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
                rw [MvPolynomial.coeff_monomial] at hne
                have hde : d = e - Finsupp.single (uIdx hk) 1 := by by_contra h; exact hne (if_neg h)
                have hxu : uIdx hk ≠ xIdx k := by
                  intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
                rw [hde, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hxu.symm, tsub_zero]
                exact hq'' e he
            exact hpres n q hqj
          change pderivU hk r + eulerX k r - (j : ℂ) • r = pderivU hk r
          have heuler : eulerX k r = (j : ℂ) • r := by
            conv_lhs => rw [MvPolynomial.as_sum r]
            conv_rhs => rw [MvPolynomial.as_sum r]
            rw [map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [eulerX_monomial, hrj d hd, smul_mvMonomial]
          rw [heuler, add_sub_cancel_right]
      rw [hstep D_u (sliceX p j) (fun d hd => (sliceX_support p j hd).2)]
      conv_lhs => rw [MvPolynomial.as_sum (sliceX p j)]
      rw [map_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [powDeriv_pderivU_monomial]
      have hle : d (uIdx hk) ≤ p.support.sup (fun e => e (uIdx hk)) :=
        Finset.le_sup (f := fun e : Fin (k + 1) →₀ ℕ => e (uIdx hk)) (sliceX_support p j hd).1
      exact if_neg (by dsimp only [D_u]; omega)
    have hslices_W : ∀ j ∈ S_X, sliceX p j ∈ W :=
      mem_of_locally_annihilated W T hTW S_X (sliceX p) (fun j => (j : ℂ)) D_u
        (fun a _ b _ h => Nat.cast_injective h) hann (by rw [sum_sliceX]; exact hpP)
    rw [← sum_sliceX p, map_sum]
    refine I.sum_mem fun j hj => ?_
    have hxj : toG k (sliceX p j) ∈ P := hslices_W j hj
    rw [sliceX_eq_sliceX0_mul, map_mul] at hxj ⊢
    have hu : IsUnit (toG k (X_var k ^ j)) := by
      rw [map_pow]
      exact (IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers (X_var k)⟩).pow j
    rcases hu with ⟨u, hu⟩
    have h0P : toG k (sliceX0 p j) ∈ P := by
      have hmul := P.mul_mem_right (↑u⁻¹ : G_ring k) hxj
      have huinv : (u : G_ring k) * (↑u⁻¹ : G_ring k) = 1 := by exact_mod_cast Units.mul_inv u
      rw [← hu, mul_assoc, huinv, mul_one] at hmul
      exact hmul
    have h0I : toG k (sliceX0 p j) ∈ I :=
      hq_mem ((sliceX0 p j).support.sup fun d => d (uIdx hk)) (sliceX0 p j)
        (fun d hd => ⟨(sliceX0_support p j hd).1,
          Finset.le_sup (f := fun e : Fin (k + 1) →₀ ℕ => e (uIdx hk)) hd⟩) h0P
    exact I.mul_mem_right _ h0I
  intro g hgP
  obtain ⟨⟨p, s, hs⟩, hgs⟩ := IsLocalization.surj (M := Submonoid.powers (X_var k)) g
  rcases hs with ⟨n, rfl⟩
  have hpg : g * toG k (X_var k ^ n) = toG k p := hgs
  have hpP : toG k p ∈ P := by
    rw [← hpg]
    exact P.mul_mem_right _ hgP
  have hpI : toG k p ∈ I := hp_mem p hpP
  have hu : IsUnit (toG k (X_var k ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers (X_var k)⟩).pow n
  rcases hu with ⟨u, hu⟩
  have hmul := I.mul_mem_right (↑u⁻¹ : G_ring k) hpI
  have huinv : (u : G_ring k) * (↑u⁻¹ : G_ring k) = 1 := by exact_mod_cast Units.mul_inv u
  rw [← hpg, ← hu, mul_assoc, huinv, mul_one] at hmul
  exact hmul

/-- Total `y`-degree of an exponent vector `d`. -/
private def yDeg {k : ℕ} (hk : 2 ≤ k) (d : Fin (k + 1) →₀ ℕ) : ℕ :=
  ∑ r : Fin (k - 1), d (yIdx hk r)

/-- Predicate that `p` is independent of `X` and has total `y`-degree `≤ m`. -/
private def yDegBound {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (p : P_ring k) : Prop :=
  ∀ d ∈ p.support, d (xIdx k) = 0 ∧ yDeg hk d ≤ m

private lemma yDegBound_zero {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : yDegBound hk m 0 := by
  intro d hd; simp at hd

private lemma yDegBound_mono {k : ℕ} (hk : 2 ≤ k) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {p : P_ring k}
    (hp : yDegBound hk m₁ p) : yDegBound hk m₂ p :=
  fun d hd => ⟨(hp d hd).1, (hp d hd).2.trans h⟩

private lemma yDegBound_add {k : ℕ} (hk : 2 ≤ k) {m : ℕ} {p q : P_ring k}
    (hp : yDegBound hk m p) (hq : yDegBound hk m q) : yDegBound hk m (p + q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hd
  by_cases h1 : p.coeff d ≠ 0
  · exact hp d (MvPolynomial.mem_support_iff.mpr h1)
  · push_neg at h1
    rw [h1, zero_add] at hd
    exact hq d (MvPolynomial.mem_support_iff.mpr hd)

private lemma yDegBound_sub {k : ℕ} (hk : 2 ≤ k) {m : ℕ} {p q : P_ring k}
    (hp : yDegBound hk m p) (hq : yDegBound hk m q) : yDegBound hk m (p - q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hd
  by_cases h1 : p.coeff d ≠ 0
  · exact hp d (MvPolynomial.mem_support_iff.mpr h1)
  · push_neg at h1
    rw [h1, zero_sub, neg_ne_zero] at hd
    exact hq d (MvPolynomial.mem_support_iff.mpr hd)

private lemma yDegBound_mul {k : ℕ} (hk : 2 ≤ k) {m₁ m₂ : ℕ} {p q : P_ring k}
    (hp : yDegBound hk m₁ p) (hq : yDegBound hk m₂ q) : yDegBound hk (m₁ + m₂) (p * q) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hab
  have h1 := hp ab.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h2 := hq ab.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← hab]
  constructor
  · simp [Finsupp.coe_add, Pi.add_apply, h1.1, h2.1]
  · unfold yDeg
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    exact Nat.add_le_add h1.2 h2.2

private lemma yDegBound_C {k : ℕ} (hk : 2 ≤ k) (a : ℂ) : yDegBound hk 0 (MvPolynomial.C a) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  have hd0 : d = 0 := by by_contra h; simp [h, Ne.symm h] at hd
  subst hd0
  simp [yDeg]

private lemma yDegBound_X_u_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    yDegBound hk 0 (MvPolynomial.X (uIdx hk) ^ n) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (uIdx hk) n := by by_contra h; exact hd (if_neg h)
  subst hde
  have hxu : uIdx hk ≠ xIdx k := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
  constructor
  · simp [Finsupp.single_apply, hxu]
  · unfold yDeg
    have h0 : ∑ r : Fin (k - 1), (Finsupp.single (uIdx hk) n) (yIdx hk r) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hyu : yIdx hk r ≠ uIdx hk := by
        intro h; have := congrArg Fin.val h; simp [uIdx, yIdx] at this
      simp [Finsupp.single_apply, hyu]
    exact h0.le

private lemma yDegBound_X_y {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) :
    yDegBound hk 1 (MvPolynomial.X (yIdx hk r)) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, ← pow_one (MvPolynomial.X (yIdx hk r)),
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (yIdx hk r) 1 := by by_contra h; exact hd (if_neg h)
  subst hde
  have hyx : yIdx hk r ≠ xIdx k := by intro h; have := congrArg Fin.val h; simp [xIdx, yIdx] at this
  constructor
  · simp [Finsupp.single_apply, hyx]
  · unfold yDeg
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hne
      have hne' : yIdx hk r ≠ yIdx hk r' := fun h => hne (Fin.ext (by
        have := congrArg Fin.val h; simp [yIdx] at this; omega))
      simp [Finsupp.single_apply, hne']
    · intro hnot; exact absurd (Finset.mem_univ r) hnot

private lemma yDegBound_pow_y {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (m : ℕ) :
    yDegBound hk m (MvPolynomial.X (yIdx hk r) ^ m) := by
  induction m with
  | zero => simpa using yDegBound_C hk 1
  | succ m ih =>
    rw [pow_succ]
    exact yDegBound_mul hk ih (yDegBound_X_y hk r)

private lemma yDegBound_pow_y_add_C {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (c : ℂ) (m : ℕ) :
    yDegBound hk m ((MvPolynomial.X (yIdx hk r) + MvPolynomial.C c) ^ m) := by
  induction m with
  | zero => simpa using yDegBound_C hk 1
  | succ m ih =>
    rw [pow_succ]
    exact yDegBound_mul hk ih
      (yDegBound_add hk (yDegBound_X_y hk r) (yDegBound_mono hk (by omega) (yDegBound_C hk c)))

private lemma yDegBound_pow_y_add_C_sub {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (c : ℂ) :
    ∀ m : ℕ, 1 ≤ m →
      yDegBound hk (m - 1) ((MvPolynomial.X (yIdx hk r) + MvPolynomial.C c) ^ m -
        MvPolynomial.X (yIdx hk r) ^ m) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    have hsplit : (MvPolynomial.X (yIdx hk r) + MvPolynomial.C c) ^ (m + 1) -
        MvPolynomial.X (yIdx hk r) ^ (m + 1) =
        ((MvPolynomial.X (yIdx hk r) + MvPolynomial.C c) ^ m - MvPolynomial.X (yIdx hk r) ^ m) *
          (MvPolynomial.X (yIdx hk r) + MvPolynomial.C c) +
        MvPolynomial.X (yIdx hk r) ^ m * MvPolynomial.C c := by ring
    rw [hsplit, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using yDegBound_C hk c
    · have h1 := yDegBound_mul hk (ih hm)
        (yDegBound_add hk (yDegBound_X_y hk r) (yDegBound_mono hk (by omega) (yDegBound_C hk c)))
      have h2 := yDegBound_mul hk (yDegBound_pow_y hk r m) (yDegBound_C hk c)
      rw [Nat.sub_add_cancel hm] at h1
      rw [add_zero] at h2
      exact yDegBound_add hk h1 h2

private lemma yDegBound_prod_y_sub {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ)
    (d : Fin (k + 1) →₀ ℕ) (s : Finset (Fin (k - 1))) :
    yDegBound hk (∑ r ∈ s, d (yIdx hk r))
      (∏ r ∈ s, (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r)) ∧
    yDegBound hk (∑ r ∈ s, d (yIdx hk r))
      (∏ r ∈ s, MvPolynomial.X (yIdx hk r) ^ d (yIdx hk r)) ∧
    ((∑ r ∈ s, d (yIdx hk r)) = 0 →
      (∏ r ∈ s, (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r)) -
        (∏ r ∈ s, MvPolynomial.X (yIdx hk r) ^ d (yIdx hk r)) = 0) ∧
    (1 ≤ ∑ r ∈ s, d (yIdx hk r) →
      yDegBound hk ((∑ r ∈ s, d (yIdx hk r)) - 1)
        ((∏ r ∈ s, (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r)) -
          (∏ r ∈ s, MvPolynomial.X (yIdx hk r) ^ d (yIdx hk r)))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using yDegBound_C hk 1
    · simpa using yDegBound_C hk 1
    · intro _; simp
    · intro h; simp at h
  | insert a s ha ih =>
    rcases ih with ⟨hP, hQ, h0, h1⟩
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨yDegBound_mul hk (yDegBound_pow_y_add_C hk a (v a) _) hP,
      yDegBound_mul hk (yDegBound_pow_y hk a _) hQ, ?_, ?_⟩
    · intro hsum0
      have ha0 : d (yIdx hk a) = 0 := by omega
      have hs0 : ∑ r ∈ s, d (yIdx hk r) = 0 := by omega
      rw [ha0, pow_zero, pow_zero, one_mul, one_mul]
      exact h0 hs0
    · intro hsum1
      set p_a := (MvPolynomial.X (yIdx hk a) + MvPolynomial.C (v a)) ^ d (yIdx hk a)
      set q_a := (MvPolynomial.X (yIdx hk a) : P_ring k) ^ d (yIdx hk a)
      set P_s := ∏ r ∈ s, (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r)
      set Q_s := ∏ r ∈ s, (MvPolynomial.X (yIdx hk r) : P_ring k) ^ d (yIdx hk r)
      have hsplit : p_a * P_s - q_a * Q_s = (p_a - q_a) * P_s + q_a * (P_s - Q_s) := by ring
      rw [hsplit]
      refine yDegBound_add hk ?_ ?_
      · rcases Nat.eq_zero_or_pos (d (yIdx hk a)) with ha0 | ha_pos
        · have : p_a - q_a = 0 := by simp [p_a, q_a, ha0]
          rw [this, zero_mul]
          exact yDegBound_zero hk _
        · have hm := yDegBound_mul hk (yDegBound_pow_y_add_C_sub hk a (v a) _ ha_pos) hP
          exact yDegBound_mono hk (by omega) hm
      · rcases Nat.eq_zero_or_pos (∑ r ∈ s, d (yIdx hk r)) with hs0 | hs_pos
        · rw [h0 hs0, mul_zero]
          exact yDegBound_zero hk _
        · have hm := yDegBound_mul hk (yDegBound_pow_y hk a (d (yIdx hk a))) (h1 hs_pos)
          exact yDegBound_mono hk (by omega) hm

private lemma τP_one_sub_yDegBound {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (q : P_ring k) :
    (yDegBound hk 0 q → τP hk v 1 q - q = 0) ∧
    (∀ m : ℕ, yDegBound hk (m + 1) q → yDegBound hk m (τP hk v 1 q - q)) := by
  have hmon : ∀ (d : Fin (k + 1) →₀ ℕ) (a : ℂ), d (xIdx k) = 0 →
      MvPolynomial.monomial d a =
        MvPolynomial.C a * MvPolynomial.X (uIdx hk) ^ d (uIdx hk) *
          ∏ r : Fin (k - 1), MvPolynomial.X (yIdx hk r) ^ d (yIdx hk r) := by
    intro d a hdx
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      mul_assoc]
    congr 1
    have hsplit : (∏ i : Fin (k + 1), (MvPolynomial.X i : P_ring k) ^ d i) =
        (MvPolynomial.X (uIdx hk) : P_ring k) ^ d (uIdx hk) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => 2 ≤ i.1),
            (MvPolynomial.X i : P_ring k) ^ d i := by
      have h1 : (∏ i : Fin (k + 1), (MvPolynomial.X i : P_ring k) ^ d i) =
          (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => 2 ≤ i.1),
            (MvPolynomial.X i : P_ring k) ^ d i) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => ¬ 2 ≤ i.1),
            (MvPolynomial.X i : P_ring k) ^ d i) :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
      rw [h1, mul_comm]
      congr 1
      have hset : Finset.univ.filter (fun i : Fin (k + 1) => ¬ 2 ≤ i.1) = {xIdx k, uIdx hk} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hi
          rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1'
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1')
        · rintro (rfl | rfl) <;> simp [xIdx, uIdx]
      have hxu : xIdx k ≠ uIdx hk := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
      rw [hset, Finset.prod_pair hxu, hdx, pow_zero, one_mul]
    rw [hsplit]
    congr 1
    symm
    refine Finset.prod_bij (fun (r : Fin (k - 1)) _ => yIdx hk r) ?_ ?_ ?_ ?_
    · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, yIdx]; omega
    · intro r₁ _ r₂ _ heq; ext; have := congrArg Fin.val heq; dsimp [yIdx] at this; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, by ext; dsimp [yIdx]; omega⟩
    · intro r _; rfl
  have hτ_mon : ∀ (d : Fin (k + 1) →₀ ℕ) (a : ℂ), d (xIdx k) = 0 →
      τP hk v 1 (MvPolynomial.monomial d a) - MvPolynomial.monomial d a =
        MvPolynomial.C a * MvPolynomial.X (uIdx hk) ^ d (uIdx hk) *
          ((∏ r : Fin (k - 1), (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r)) -
            ∏ r : Fin (k - 1), MvPolynomial.X (yIdx hk r) ^ d (yIdx hk r)) := by
    intro d a hdx
    conv_lhs => rw [hmon d a hdx]
    have hmap : τP hk v 1 (MvPolynomial.C a * MvPolynomial.X (uIdx hk) ^ d (uIdx hk) *
        ∏ r : Fin (k - 1), MvPolynomial.X (yIdx hk r) ^ d (yIdx hk r)) =
        MvPolynomial.C a * MvPolynomial.X (uIdx hk) ^ d (uIdx hk) *
          ∏ r : Fin (k - 1), (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r) := by
      have hC : τP hk v 1 (MvPolynomial.C a) = MvPolynomial.C a := AlgEquiv.commutes _ a
      simp only [map_mul, map_pow, map_prod, hC]
      change MvPolynomial.C a * (τP_hom hk v 1 (MvPolynomial.X (uIdx hk))) ^ d (uIdx hk) *
        ∏ r : Fin (k - 1), (τP_hom hk v 1 (MvPolynomial.X (yIdx hk r))) ^ d (yIdx hk r) = _
      simp only [τP_hom_u, τP_hom_y]
    rw [hmap]
    ring
  constructor
  · intro hq
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [hτ_mon d (q.coeff d) (hq d hd).1, (yDegBound_prod_y_sub hk v d Finset.univ).2.2.1 (Nat.le_zero.mp (hq d hd).2), mul_zero]
  · intro m hq
    conv_rhs => rw [MvPolynomial.as_sum q]
    rw [map_sum, ← Finset.sum_sub_distrib]
    suffices ∀ s : Finset (Fin (k + 1) →₀ ℕ), (∀ d ∈ s, d (xIdx k) = 0 ∧ yDeg hk d ≤ m + 1) →
        yDegBound hk m (∑ d ∈ s, (τP hk v 1 (MvPolynomial.monomial d (q.coeff d)) -
          MvPolynomial.monomial d (q.coeff d))) from this q.support hq
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simpa using yDegBound_zero hk m
    | insert d s hds ih =>
      rw [Finset.sum_insert hds]
      refine yDegBound_add hk ?_ (ih fun e he => hs e (Finset.mem_insert_of_mem he))
      have hd := hs d (Finset.mem_insert_self d s)
      rw [hτ_mon d (q.coeff d) hd.1]
      rcases Nat.eq_zero_or_pos (yDeg hk d) with hy0 | hy_pos
      · rw [(yDegBound_prod_y_sub hk v d Finset.univ).2.2.1 hy0, mul_zero]
        exact yDegBound_zero hk m
      · have hcu : yDegBound hk 0 (MvPolynomial.C (q.coeff d) * MvPolynomial.X (uIdx hk) ^ d (uIdx hk)) :=
          yDegBound_mul hk (yDegBound_C hk _) (yDegBound_X_u_pow hk _)
        have hsub := (yDegBound_prod_y_sub hk v d Finset.univ).2.2.2 hy_pos
        have hmul := yDegBound_mul hk hcu hsub
        rw [zero_add] at hmul
        exact yDegBound_mono hk (by have := hd.2; unfold yDeg at this; omega) hmul

private lemma τP_eq_τP_one_of_x_zero {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    {q : P_ring k} (hq : ∀ d ∈ q.support, d (xIdx k) = 0) :
    τP hk v μ q = τP hk v 1 q := by
  obtain ⟨q', rfl⟩ := exists_embYU_eq hk hq
  clear hq
  induction q' using MvPolynomial.induction_on with
  | C a =>
    have hC : embYU hk (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes (embYU hk) a
    rw [hC]
    have h1 : τP hk v μ (MvPolynomial.C a) = MvPolynomial.C a := AlgEquiv.commutes _ a
    have h2 : τP hk v 1 (MvPolynomial.C a) = MvPolynomial.C a := AlgEquiv.commutes _ a
    rw [h1, h2]
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | mul_X p₁ idx hp₁ =>
    simp only [map_mul, hp₁]
    congr 1
    change τP_hom hk v μ (embYU hk (MvPolynomial.X idx)) =
      τP_hom hk v 1 (embYU hk (MvPolynomial.X idx))
    unfold embYU
    rw [MvPolynomial.aeval_X]
    by_cases h0 : idx.1 = 0
    · rw [dif_pos h0, τP_hom_u, τP_hom_u]
    · rw [dif_neg h0, τP_hom_y, τP_hom_y]

/-- **Claim 3a (Purely algebraic):** if a group translation `τG hk v μ` with `μ` NOT a root of
unity preserves an ideal `P` of `G_ring k`, then `P` is vertical (generated by `P ∩ ℂ[u, y]`). -/
private lemma claim3a_nonroot_forces_vertical {k : ℕ} (hk : 2 ≤ k) (P : Ideal (G_ring k))
    (v : Fin (k - 1) → ℂ) (μ : ℂˣ) (hμ : NotRootOfUnity (μ : ℂ))
    (hinv : ∀ g ∈ P, τG hk v μ g ∈ P) :
    P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
          (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) := by
  classical
  let I : Ideal (G_ring k) :=
    (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)
  refine le_antisymm ?_ Ideal.map_comap_le
  let T1 : Module.End ℂ (P_ring k) := (τP hk v 1).toLinearMap - (1 : Module.End ℂ (P_ring k))
  have hT1_nilp : ∀ (n : ℕ) (q : P_ring k), yDegBound hk n q → (T1 ^ (n + 1)) q = 0 := by
    intro n
    induction n with
    | zero =>
      intro q hq
      rw [pow_one]
      exact (τP_one_sub_yDegBound hk v q).1 hq
    | succ n ih =>
      intro q hq
      rw [pow_succ]
      change (T1 ^ (n + 1)) (T1 q) = 0
      exact ih (T1 q) ((τP_one_sub_yDegBound hk v q).2 n hq)
  have hT1_x0 : ∀ (n : ℕ) (q : P_ring k), (∀ d ∈ q.support, d (xIdx k) = 0) →
      ∀ d ∈ ((T1 ^ n) q).support, d (xIdx k) = 0 := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [pow_succ']
      change ∀ d ∈ (T1 ((T1 ^ n) q)).support, d (xIdx k) = 0
      set q' := (T1 ^ n) q
      have hq' := ih q hq
      have hbd : yDegBound hk (q'.support.sup (yDeg hk) + 1) q' :=
        fun d hd => ⟨hq' d hd, Nat.le_succ_of_le (Finset.le_sup (f := yDeg hk) hd)⟩
      exact fun d hd => ((τP_one_sub_yDegBound hk v q').2 _ hbd d hd).1
  have hpow_mul : ∀ (j n : ℕ) (q : P_ring k), (∀ d ∈ q.support, d (xIdx k) = 0) →
      (((τP hk v μ).toLinearMap - ((μ : ℂ) ^ j) • (1 : Module.End ℂ (P_ring k))) ^ n)
        (q * X_var k ^ j) =
      ((μ : ℂ) ^ j) ^ n • (((T1 ^ n) q) * X_var k ^ j) := by
    intro j n
    induction n with
    | zero => intro q _; simp
    | succ n ih =>
      intro q hq
      rw [pow_succ', pow_succ']
      change ((τP hk v μ).toLinearMap - ((μ : ℂ) ^ j) • (1 : Module.End ℂ (P_ring k)))
        ((((τP hk v μ).toLinearMap - ((μ : ℂ) ^ j) • (1 : Module.End ℂ (P_ring k))) ^ n)
          (q * X_var k ^ j)) = _
      rw [ih q hq, map_smul]
      set q' := (T1 ^ n) q
      have hq'x := hT1_x0 n q hq
      have hstep :
          ((τP hk v μ).toLinearMap - ((μ : ℂ) ^ j) • (1 : Module.End ℂ (P_ring k)))
            (q' * X_var k ^ j) = ((μ : ℂ) ^ j) • (T1 q' * X_var k ^ j) := by
        change τP hk v μ (q' * X_var k ^ j) - ((μ : ℂ) ^ j) • (q' * X_var k ^ j) =
          ((μ : ℂ) ^ j) • ((τP hk v 1 q' - q') * X_var k ^ j)
        rw [map_mul, map_pow, τP_eq_τP_one_of_x_zero hk v μ hq'x]
        have hXμ : τP hk v μ (X_var k) = MvPolynomial.C (μ : ℂ) * X_var k := τP_hom_x hk v μ
        rw [hXμ, mul_pow, ← map_pow, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
        ring
      rw [hstep, smul_smul, pow_succ', mul_comm ((μ : ℂ) ^ j)]
      rfl
  have hlam_inj : Function.Injective (fun j : ℕ => (μ : ℂ) ^ j) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (μ : ℂ) ^ a * (μ : ℂ) ^ (b - a) = (μ : ℂ) ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hab.symm]
      exact hμ (b - a) (by omega) (mul_left_cancel₀ (pow_ne_zero a μ.ne_zero) h1)
    · have h1 : (μ : ℂ) ^ b * (μ : ℂ) ^ (a - b) = (μ : ℂ) ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hab]
      exact hμ (a - b) (by omega) (mul_left_cancel₀ (pow_ne_zero b μ.ne_zero) h1)
  have hp_mem : ∀ p : P_ring k, toG k p ∈ P → toG k p ∈ I := by
    intro p hpP
    let W : Submodule ℂ (P_ring k) := (P.restrictScalars ℂ).comap (toG k).toLinearMap
    let T : Module.End ℂ (P_ring k) := (τP hk v μ).toLinearMap
    have hTW : ∀ q ∈ W, T q ∈ W := by
      intro q hq
      change toG k (τP hk v μ q) ∈ P
      rw [← τG_toG]
      exact hinv _ hq
    let S_X := p.support.image (fun d => d (xIdx k))
    let D_y := p.support.sup (yDeg hk) + 1
    have hann : ∀ j ∈ S_X,
        ((T - ((μ : ℂ) ^ j) • (1 : Module.End ℂ (P_ring k))) ^ D_y) (sliceX p j) = 0 := by
      intro j _
      rw [sliceX_eq_sliceX0_mul, hpow_mul j D_y (sliceX0 p j) (fun d hd => (sliceX0_support p j hd).1)]
      have hbd : yDegBound hk (p.support.sup (yDeg hk)) (sliceX0 p j) := by
        intro d hd
        obtain ⟨hdx, e, he, _, rfl⟩ := sliceX0_support p j hd
        refine ⟨hdx, ?_⟩
        have hy_eq : yDeg hk (e - Finsupp.single (xIdx k) j) = yDeg hk e := by
          unfold yDeg
          refine Finset.sum_congr rfl fun r _ => ?_
          have hxy : xIdx k ≠ yIdx hk r := by
            intro h; have := congrArg Fin.val h; simp [xIdx, yIdx] at this
          simp [Finsupp.tsub_apply, Finsupp.single_apply, hxy]
        rw [hy_eq]
        exact Finset.le_sup (f := yDeg hk) he
      rw [hT1_nilp _ (sliceX0 p j) hbd, zero_mul, smul_zero]
    have hslices_W : ∀ j ∈ S_X, sliceX p j ∈ W :=
      mem_of_locally_annihilated W T hTW S_X (sliceX p) (fun j => (μ : ℂ) ^ j) D_y
        (fun a _ b _ h => hlam_inj h) hann (by rw [sum_sliceX]; exact hpP)
    rw [← sum_sliceX p, map_sum]
    refine I.sum_mem fun j hj => ?_
    have hxj : toG k (sliceX p j) ∈ P := hslices_W j hj
    rw [sliceX_eq_sliceX0_mul, map_mul] at hxj ⊢
    have hu : IsUnit (toG k (X_var k ^ j)) := by
      rw [map_pow]
      exact (IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers (X_var k)⟩).pow j
    rcases hu with ⟨u, hu⟩
    have h0P : toG k (sliceX0 p j) ∈ P := by
      have hmul := P.mul_mem_right (↑u⁻¹ : G_ring k) hxj
      have huinv : (u : G_ring k) * (↑u⁻¹ : G_ring k) = 1 := by exact_mod_cast Units.mul_inv u
      rw [← hu, mul_assoc, huinv, mul_one] at hmul
      exact hmul
    obtain ⟨q', hq'⟩ := exists_embYU_eq hk (fun d hd => (sliceX0_support p j hd).1)
    have h0I : toG k (sliceX0 p j) ∈ I := by
      have hmem : q' ∈ P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) := by
        change toG k (embYU hk q') ∈ P
        rwa [hq']
      rw [← hq']
      exact Ideal.mem_map_of_mem _ hmem
    exact I.mul_mem_right _ h0I
  intro g hgP
  obtain ⟨⟨p, s, hs⟩, hgs⟩ := IsLocalization.surj (M := Submonoid.powers (X_var k)) g
  rcases hs with ⟨n, rfl⟩
  have hpg : g * toG k (X_var k ^ n) = toG k p := hgs
  have hpP : toG k p ∈ P := by
    rw [← hpg]
    exact P.mul_mem_right _ hgP
  have hpI : toG k p ∈ I := hp_mem p hpP
  have hu : IsUnit (toG k (X_var k ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers (X_var k)⟩).pow n
  rcases hu with ⟨u, hu⟩
  have hmul := I.mul_mem_right (↑u⁻¹ : G_ring k) hpI
  have huinv : (u : G_ring k) * (↑u⁻¹ : G_ring k) = 1 := by exact_mod_cast Units.mul_inv u
  rw [← hpg, ← hu, mul_assoc, huinv, mul_one] at hmul
  exact hmul

end AlgebraicHelpers

section ParameterArithmetic

private lemma rpow_five_halves (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0)]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]
    congr 1
    norm_num

private lemma case_a_contra_zero {c₀ δ₀ F₀ : ℝ} (hc₀ : 0 < c₀) (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hF₀ : 64 / (c₀ * δ₀) + 1 ≤ F₀)
    {k K J m N : ℕ} (hk : 2 ≤ k) (hJ : 1 ≤ J) (hN : 1 ≤ N)
    (hK_ge : (F₀ * c₀ * (k : ℝ) ^ 2) ^ k ≤ (K : ℝ))
    (hm_gt : (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ) < ((m + 1 : ℕ) : ℝ))
    (hupper : (N : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ 4 * (J : ℝ)) :
    False := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ) < 4 * (J : ℝ) := by
    calc (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ)
        < ((m + 1 : ℕ) : ℝ) := hm_gt
      _ ≤ (N : ℝ) * ((m + 1 : ℕ) : ℝ) := le_mul_of_one_le_left hm_pos.le hN_ge1
      _ ≤ 4 * (J : ℝ) := hupper
  have hK_lt : (K : ℝ) < 4 * ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) / δ₀ := by
    have h2 : (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) < 4 := by
      nlinarith
    have hden_pos : 0 < (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by positivity
    rw [lt_div_iff₀ hδ₀0]
    have h3 : δ₀ * (K : ℝ) < 4 * ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by
      have := (div_mul_eq_mul_div δ₀ ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) (K : ℝ))
      rw [this, div_lt_iff₀ hden_pos] at h2
      linarith
    linarith
  have hk_le_two_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  have h4k3 : 4 * ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) ≤ (64 : ℝ) ^ k := by
    have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have h8_le : (8 : ℝ) ≤ (8 : ℝ) ^ k := by
      calc (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one 8).symm
        _ ≤ (8 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hk3 : (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ k := by
      calc (k : ℝ) ^ 3 ≤ ((2 : ℝ) ^ k) ^ 3 := pow_le_pow_left₀ hk_pos.le hk_le_two_pow 3
        _ = (2 : ℝ) ^ (k * 3) := (pow_mul 2 k 3).symm
        _ = (2 : ℝ) ^ (3 * k) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ 3) ^ k := pow_mul 2 3 k
        _ = (8 : ℝ) ^ k := by norm_num
    calc 4 * ((k : ℝ) ^ 2 * ((k : ℝ) + 1))
        ≤ 4 * ((k : ℝ) ^ 2 * (2 * (k : ℝ))) := by nlinarith
      _ = 8 * (k : ℝ) ^ 3 := by ring
      _ ≤ (8 : ℝ) ^ k * (8 : ℝ) ^ k := by
        exact mul_le_mul h8_le hk3 (by positivity) (by positivity)
      _ = (64 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hinv_le : (1 : ℝ) / δ₀ ≤ (1 / δ₀) ^ k := by
    have h1d : (1 : ℝ) ≤ 1 / δ₀ := (one_le_div hδ₀0).mpr hδ₀1
    calc (1 : ℝ) / δ₀ = (1 / δ₀) ^ 1 := (pow_one _).symm
      _ ≤ (1 / δ₀) ^ k := pow_le_pow_right₀ h1d (by omega)
  have hrhs_le : 4 * ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) / δ₀ ≤ (64 / δ₀) ^ k := by
    calc 4 * ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) / δ₀
        = 4 * ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) * (1 / δ₀) := by ring
      _ ≤ (64 : ℝ) ^ k * (1 / δ₀) ^ k :=
        mul_le_mul h4k3 hinv_le (by positivity) (by positivity)
      _ = (64 / δ₀) ^ k := by rw [← mul_pow]; congr 1; ring
  have hbase_lt : 64 / δ₀ < F₀ * c₀ * (k : ℝ) ^ 2 := by
    have hFc : 64 / δ₀ + c₀ ≤ F₀ * c₀ := by
      have := mul_le_mul_of_nonneg_right hF₀ hc₀.le
      have hsimp : (64 / (c₀ * δ₀) + 1) * c₀ = 64 / δ₀ + c₀ := by field_simp <;> ring
      linarith
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hFc_pos : 0 < F₀ * c₀ := by linarith [div_pos (by norm_num : (0 : ℝ) < 64) hδ₀0]
    nlinarith
  have hpow_lt : (64 / δ₀) ^ k < (F₀ * c₀ * (k : ℝ) ^ 2) ^ k :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  linarith

private lemma case_a_contra_pos {δ₀ Q₀ C₅ F₀ v S : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hQ₀ : 1 ≤ Q₀) (hC₅ : 1 ≤ C₅) (hv : 0 < v)
    (hF₀ : 128 * C₅ * Q₀ / δ₀ + 1 ≤ F₀)
    {k l K J m N : ℕ} (hk : 2 ≤ k) (hl : l ≤ k) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hS : S = (K : ℝ) / (Q₀ * (k : ℝ) ^ 2))
    (hK_ge : (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * v ≤ (K : ℝ))
    (hm_gt : (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ) < ((m + 1 : ℕ) : ℝ))
    (hN_ge : S ^ l / ((C₅ * Real.sqrt (k : ℝ)) ^ k * v) ≤ (N : ℝ))
    (hupper : (N : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (l + 1) * (K : ℝ) ^ l * (J : ℝ)) :
    False := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hS_pos : 0 < S := by rw [hS]; positivity
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hprod_lt :
      (S ^ l / ((C₅ * Real.sqrt (k : ℝ)) ^ k * v)) *
        ((δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ)) <
      (4 : ℝ) ^ (l + 1) * (K : ℝ) ^ l * (J : ℝ) := by
    calc (S ^ l / ((C₅ * Real.sqrt (k : ℝ)) ^ k * v)) *
          ((δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ))
        ≤ (N : ℝ) * ((δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ)) :=
          mul_le_mul_of_nonneg_right hN_ge (by positivity)
      _ < (N : ℝ) * ((m + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hm_gt hN_pos
      _ ≤ (4 : ℝ) ^ (l + 1) * (K : ℝ) ^ l * (J : ℝ) := hupper
  have hK_div_v_lt :
      (K : ℝ) / v <
        (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) *
          (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k := by
    rw [hS, div_pow] at hprod_lt
    have hden1 : 0 < (Q₀ * (k : ℝ) ^ 2) ^ l := by positivity
    have hden2 : 0 < (C₅ * Real.sqrt (k : ℝ)) ^ k * v := by positivity
    have hden3 : 0 < (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by positivity
    have hK_l_J : 0 < (K : ℝ) ^ l * (J : ℝ) := by positivity
    have hrew : ((K : ℝ) ^ l / (Q₀ * (k : ℝ) ^ 2) ^ l / ((C₅ * Real.sqrt (k : ℝ)) ^ k * v)) *
        ((δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ)) =
        ((K : ℝ) / v) * (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) *
          (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k)) *
        ((K : ℝ) ^ l * (J : ℝ)) := by
      field_simp <;> ring
    rw [hrew] at hprod_lt
    have hcancel : ((K : ℝ) / v) * (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) *
        (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k)) < (4 : ℝ) ^ (l + 1) := by
      have : ((K : ℝ) / v) * (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) *
          (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k)) *
          ((K : ℝ) ^ l * (J : ℝ)) < (4 : ℝ) ^ (l + 1) * ((K : ℝ) ^ l * (J : ℝ)) := by
        linarith
      exact lt_of_mul_lt_mul_right this hK_l_J.le
    have hpos_big : 0 < (k : ℝ) ^ 2 * ((k : ℝ) + 1) *
        (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos_big] at hcancel
    have hfin : (K : ℝ) / v * δ₀ < (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) *
        (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k) := by
      linarith
    have hfin2 : (K : ℝ) / v < (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) *
        (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k) / δ₀ :=
      (lt_div_iff₀ hδ₀0).mpr hfin
    calc (K : ℝ) / v
        < (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) *
            (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k) / δ₀ := hfin2
      _ = (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) *
            (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k := by ring
  have hk_le_two_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  have h4_le : (4 : ℝ) ^ (l + 1) ≤ (8 : ℝ) ^ k := by
    have h4a : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h4b : (4 : ℝ) ^ l ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hl
    calc (4 : ℝ) ^ (l + 1) = 4 * (4 : ℝ) ^ l := by rw [pow_succ']
      _ ≤ (2 : ℝ) ^ k * (4 : ℝ) ^ k := mul_le_mul h4a h4b (by positivity) (by positivity)
      _ = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hk3_le : (k : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ (16 : ℝ) ^ k := by
    have hk1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hk3 : (k : ℝ) ^ 3 ≤ (8 : ℝ) ^ k := by
      calc (k : ℝ) ^ 3 ≤ ((2 : ℝ) ^ k) ^ 3 := pow_le_pow_left₀ hk_pos.le hk_le_two_pow 3
        _ = (2 : ℝ) ^ (k * 3) := (pow_mul 2 k 3).symm
        _ = (2 : ℝ) ^ (3 * k) := by rw [mul_comm]
        _ = ((2 : ℝ) ^ 3) ^ k := pow_mul 2 3 k
        _ = (8 : ℝ) ^ k := by norm_num
    calc (k : ℝ) ^ 2 * ((k : ℝ) + 1)
        ≤ (k : ℝ) ^ 2 * (2 * (k : ℝ)) := by nlinarith
      _ = 2 * (k : ℝ) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ k * (8 : ℝ) ^ k := mul_le_mul h2_le hk3 (by positivity) (by positivity)
      _ = (16 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hinv_le : (1 : ℝ) / δ₀ ≤ (1 / δ₀) ^ k := by
    have h1d : (1 : ℝ) ≤ 1 / δ₀ := (one_le_div hδ₀0).mpr hδ₀1
    calc (1 : ℝ) / δ₀ = (1 / δ₀) ^ 1 := (pow_one _).symm
      _ ≤ (1 / δ₀) ^ k := pow_le_pow_right₀ h1d (by omega)
  have hQk_le : (Q₀ * (k : ℝ) ^ 2) ^ l ≤ (Q₀ * (k : ℝ) ^ 2) ^ k := by
    have hQk1 : 1 ≤ Q₀ * (k : ℝ) ^ 2 := by nlinarith
    exact pow_le_pow_right₀ hQk1 hl
  have hFk_eq : (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k =
      F₀ ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
    rw [rpow_five_halves (k : ℝ) hk_pos.le, mul_pow, mul_pow, ← mul_assoc]
  have hrhs_lt :
      (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) *
        (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k <
      (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k := by
    have hstep1 :
        (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) *
          (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k ≤
        (128 * C₅ * Q₀ / δ₀) ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
      have hmid : (k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀ ≤ (16 : ℝ) ^ k * (1 / δ₀) ^ k := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul hk3_le hinv_le (by positivity) (by positivity)
      have hcomb : (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) *
          (Q₀ * (k : ℝ) ^ 2) ^ l ≤
          (8 : ℝ) ^ k * ((16 : ℝ) ^ k * (1 / δ₀) ^ k) * (Q₀ * (k : ℝ) ^ 2) ^ k := by
        have h12 : (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) ≤
            (8 : ℝ) ^ k * ((16 : ℝ) ^ k * (1 / δ₀) ^ k) :=
          mul_le_mul h4_le hmid (by positivity) (by positivity)
        exact mul_le_mul h12 hQk_le (by positivity) (by positivity)
      calc (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) *
            (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k
          ≤ ((8 : ℝ) ^ k * ((16 : ℝ) ^ k * (1 / δ₀) ^ k) * (Q₀ * (k : ℝ) ^ 2) ^ k) *
              (C₅ * Real.sqrt (k : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = (128 * C₅ * Q₀ / δ₀) ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
          rw [mul_pow, mul_pow]
          have hpow128 : (128 * C₅ * Q₀ / δ₀) ^ k =
              (8 : ℝ) ^ k * (16 : ℝ) ^ k * (1 / δ₀) ^ k * Q₀ ^ k * C₅ ^ k := by
            rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
            congr 1
            ring
          rw [hpow128]
          ring
    rw [hFk_eq]
    have hbase : 128 * C₅ * Q₀ / δ₀ < F₀ := by linarith
    have hpow_lt : (128 * C₅ * Q₀ / δ₀) ^ k < F₀ ^ k :=
      pow_lt_pow_left₀ hbase (by positivity) (by omega)
    have hpos_tail : 0 < ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by positivity
    calc (4 : ℝ) ^ (l + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) / δ₀) *
          (Q₀ * (k : ℝ) ^ 2) ^ l * (C₅ * Real.sqrt (k : ℝ)) ^ k
        ≤ (128 * C₅ * Q₀ / δ₀) ^ k * (((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k) := by
          linarith
      _ < F₀ ^ k * (((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k) :=
          mul_lt_mul_of_pos_right hpow_lt hpos_tail
      _ = F₀ ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by ring
  have hK_div_v_ge : (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k ≤ (K : ℝ) / v :=
    (le_div_iff₀ hv).mpr hK_ge
  linarith

private lemma case_bc_lower_bound {C₂ C₃ Q₀ D₀ F₀ D v S : ℝ}
    (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hQ₀ : 1 ≤ Q₀) (hv : 0 < v)
    (hD₀ : 2 * C₂ * Q₀ + 1 ≤ D₀) (hF₀ : 2 * Q₀ * C₃ + 1 ≤ F₀)
    {k R i K N : ℕ} (hk : 2 ≤ k) (hkR : k ≤ R) (hi : 1 ≤ i) (hik : i < k) (hK : 1 ≤ K)
    (hD : D = D₀ * (R : ℝ) ^ ((5 : ℝ) / 2))
    (hS : S = (K : ℝ) / (Q₀ * (k : ℝ) ^ 2))
    (hK_ge : (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * v ≤ (K : ℝ))
    (hdisj : (D * S / (C₂ * Real.sqrt (k : ℝ))) ^ (k - i) ≤ (N : ℝ) ∨
      S ^ (k - i + 1) / ((C₃ * Real.sqrt (k : ℝ)) ^ k * v) ≤ (N : ℝ)) :
    (K : ℝ) ^ (k - i) < (N : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rcases hdisj with hdense | hsparse
  · have hRk : (k : ℝ) ^ ((5 : ℝ) / 2) ≤ (R : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkR) (by norm_num)
    have hD₀_nonneg : 0 ≤ D₀ := by nlinarith
    have hD_ge : D₀ * ((k : ℝ) ^ 2 * Real.sqrt (k : ℝ)) ≤ D := by
      rw [hD, ← rpow_five_halves (k : ℝ) hk_pos.le]
      exact mul_le_mul_of_nonneg_left hRk hD₀_nonneg
    have hbase : (K : ℝ) < D * S / (C₂ * Real.sqrt (k : ℝ)) := by
      have h1 : (D₀ / (C₂ * Q₀)) * (K : ℝ) ≤ D * S / (C₂ * Real.sqrt (k : ℝ)) := by
        have hnum : D₀ * ((k : ℝ) ^ 2 * Real.sqrt (k : ℝ)) * S ≤ D * S :=
          mul_le_mul_of_nonneg_right hD_ge (by rw [hS]; positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ C₂ * Real.sqrt (k : ℝ))
        have hsimp : D₀ * ((k : ℝ) ^ 2 * Real.sqrt (k : ℝ)) * S /
            (C₂ * Real.sqrt (k : ℝ)) = (D₀ / (C₂ * Q₀)) * (K : ℝ) := by
          rw [hS]
          have hsq : Real.sqrt (k : ℝ) ≠ 0 := by positivity
          field_simp <;> ring
        linarith
      have hratio : 1 < D₀ / (C₂ * Q₀) := (one_lt_div (by positivity)).mpr (by nlinarith)
      nlinarith
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hbase hK_pos.le (by omega)) hdense
  · have hQk_le : (Q₀ * (k : ℝ) ^ 2) ^ (k - i + 1) ≤ (Q₀ * (k : ℝ) ^ 2) ^ k := by
      have h1 : 1 ≤ Q₀ * (k : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      exact pow_le_pow_right₀ h1 (by omega)
    have hFk_eq : (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k =
        F₀ ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
      rw [rpow_five_halves (k : ℝ) hk_pos.le, mul_pow, mul_pow, ← mul_assoc]
    have hden_lt : (Q₀ * (k : ℝ) ^ 2) ^ (k - i + 1) * (C₃ * Real.sqrt (k : ℝ)) ^ k * v <
        (K : ℝ) := by
      have h1 : (Q₀ * (k : ℝ) ^ 2) ^ (k - i + 1) * (C₃ * Real.sqrt (k : ℝ)) ^ k ≤
          (Q₀ * C₃) ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
        calc (Q₀ * (k : ℝ) ^ 2) ^ (k - i + 1) * (C₃ * Real.sqrt (k : ℝ)) ^ k
            ≤ (Q₀ * (k : ℝ) ^ 2) ^ k * (C₃ * Real.sqrt (k : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right hQk_le (by positivity)
          _ = (Q₀ * C₃) ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
              rw [mul_pow, mul_pow, mul_pow]; ring
      have hbase : Q₀ * C₃ < F₀ := by nlinarith
      have hpow_lt : (Q₀ * C₃) ^ k < F₀ ^ k :=
        pow_lt_pow_left₀ hbase (by positivity) (by omega)
      have htail : 0 < ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by positivity
      have h2 : (Q₀ * (k : ℝ) ^ 2) ^ (k - i + 1) * (C₃ * Real.sqrt (k : ℝ)) ^ k <
          (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k := by
        rw [hFk_eq]
        calc (Q₀ * (k : ℝ) ^ 2) ^ (k - i + 1) * (C₃ * Real.sqrt (k : ℝ)) ^ k
            ≤ (Q₀ * C₃) ^ k * (((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k) := by linarith
          _ < F₀ ^ k * (((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k) :=
              mul_lt_mul_of_pos_right hpow_lt htail
          _ = F₀ ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by ring
      calc (Q₀ * (k : ℝ) ^ 2) ^ (k - i + 1) * (C₃ * Real.sqrt (k : ℝ)) ^ k * v
          < (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * v := mul_lt_mul_of_pos_right h2 hv
        _ ≤ (K : ℝ) := hK_ge
    have hstep : (K : ℝ) ^ (k - i) < S ^ (k - i + 1) / ((C₃ * Real.sqrt (k : ℝ)) ^ k * v) := by
      rw [hS, div_pow, pow_succ, div_div, lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hden_lt (pow_pos hK_pos (k - i))
      linarith
    exact lt_of_lt_of_le hstep hsparse

end ParameterArithmetic

section MainDichotomy

/-- **Case (a) volume-packing lower bound:**
If `Σ = {s ∈ Λ | ‖s‖ ≤ S}` is partitioned into `N` classes whose pairwise differences lie in a
real subspace `V ⊆ ℝ^k` of dimension `≤ k - l` (`1 ≤ l ≤ k`), then
`N ≥ S^l / ((max 1 (7 / c₀) * √k)^k * covol(Λ))`. -/
private lemma ball_packing_lower_bound {k l N : ℕ} (hk : 2 ≤ k) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {c₀ S : ℝ} (hc₀ : 0 < c₀) (hS_c₀ : c₀ ≤ S) (hS_k2 : (k : ℝ) ^ 2 ≤ S)
    (hmin : ∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖)
    (hcover : (k : ℝ) * ZLattice.successiveMinimum Λ k / 2 ≤ S / (2 * (k : ℝ)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (hV : Module.finrank ℝ V ≤ k - l)
    (cls : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} → Fin N)
    (hcls : ∀ a b, cls a = cls b → a.1 - b.1 ∈ V) :
    S ^ l / ((max 1 (7 / c₀) * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume) ≤ (N : ℝ) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hS_pos : 0 < S := lt_of_lt_of_le hc₀ hS_c₀
  have hS_ge1 : 1 ≤ S := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hv_pos : 0 < ZLattice.covolume Λ volume :=
    lt_of_lt_of_le (by positivity) (lem_balls_covol_ge hk1 Λ hc₀ hmin)
  have hball := lem_balls_card_ge hk1 Λ hS_pos hcover
  set ballSet : Set (EuclideanSpace ℝ (Fin k)) := {s | s ∈ Λ ∧ ‖s‖ ≤ S}
  have hfin : ballSet.Finite := hball.1
  have hcard_ge : unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume) ≤ (ballSet.ncard : ℝ) :=
    hball.2
  haveI : Fintype {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} := hfin.fintype
  have hncard : ballSet.ncard = Fintype.card {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  let C₅ : ℝ := max 1 (7 / c₀)
  have hC₅_ge1 : 1 ≤ C₅ := le_max_left _ _
  have hC₅_ge7 : 7 / c₀ ≤ C₅ := le_max_right _ _
  have hC₅S_ge1 : 1 ≤ C₅ * S := by nlinarith
  have hfiber_le : ∀ j : Fin N,
      ((Finset.univ.filter fun a => cls a = j).card : ℝ) ≤ (C₅ * S) ^ (k - l) := by
    intro j
    set F := Finset.univ.filter fun a => cls a = j
    by_cases hF : F.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hF
      have ha₀_eq : cls a₀ = j := (Finset.mem_filter.mp ha₀).2
      set d : ℕ := Module.finrank ℝ V
      have hd_le : d ≤ k - l := hV
      rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
      · have hcard1 : F.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          have habV : a.1 - b.1 ∈ V := hcls a b
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          by_contra hne
          have hdiff : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
          haveI : Nontrivial V := ⟨⟨⟨a.1 - b.1, habV⟩, 0, fun h => hdiff (congrArg Subtype.val h)⟩⟩
          have hpos : 0 < Module.finrank ℝ V := Module.finrank_pos
          omega
        have hcard1R : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        exact hcard1R.trans (one_le_pow₀ hC₅S_ge1)
      · let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ V).repr
        let x : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} →
            EuclideanSpace ℝ (Fin d) := fun a =>
          if h : a.1 - a₀.1 ∈ V then e ⟨a.1 - a₀.1, h⟩ else 0
        have hx_mem : ∀ a ∈ F, a.1 - a₀.1 ∈ V := fun a ha =>
          hcls a a₀ ((Finset.mem_filter.mp ha).2.trans ha₀_eq.symm)
        have hx_eq : ∀ a (ha : a ∈ F), x a = e ⟨a.1 - a₀.1, hx_mem a ha⟩ := fun a ha => by
          dsimp only [x]; rw [dif_pos (hx_mem a ha)]
        have hdist : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → c₀ ≤ dist (x a) (x b) := by
          intro a ha b hb hab
          rw [hx_eq a ha, hx_eq b hb, dist_eq_norm, ← map_sub, e.norm_map]
          change c₀ ≤ ‖(a.1 - a₀.1) - (b.1 - a₀.1)‖
          have hsub_eq : (a.1 - a₀.1) - (b.1 - a₀.1) = a.1 - b.1 := by abel
          rw [hsub_eq]
          have hmemΛ : a.1 - b.1 ∈ Λ := Λ.sub_mem a.2.1 b.2.1
          have hne0 : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (fun h => hab (Subtype.ext h))
          exact hmin ⟨a.1 - b.1, hmemΛ⟩ hne0
        have hnorm : ∀ a ∈ F, ‖x a‖ ≤ 2 * S := by
          intro a ha
          rw [hx_eq a ha, e.norm_map]
          change ‖a.1 - a₀.1‖ ≤ 2 * S
          calc ‖a.1 - a₀.1‖ ≤ ‖a.1‖ + ‖a₀.1‖ := norm_sub_le _ _
            _ ≤ S + S := add_le_add a.2.2 a₀.2.2
            _ = 2 * S := by ring
        have hdisj : (F : Set _).PairwiseDisjoint (fun a => Metric.closedBall (x a) (c₀ / 3)) := by
          intro a ha b hb hab
          rw [Function.onFun, Set.disjoint_left]
          intro z hza hzb
          have h1 : dist z (x a) ≤ c₀ / 3 := Metric.mem_closedBall.mp hza
          have h2 : dist z (x b) ≤ c₀ / 3 := Metric.mem_closedBall.mp hzb
          have h3 : c₀ ≤ dist (x a) (x b) := hdist a ha b hb hab
          have h4 : dist (x a) (x b) ≤ dist (x a) z + dist z (x b) := dist_triangle _ _ _
          rw [dist_comm (x a) z] at h4
          linarith
        have hsub : (⋃ a ∈ F, Metric.closedBall (x a) (c₀ / 3)) ⊆
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((7 / 3) * S) := by
          intro z hz
          simp only [Set.mem_iUnion] at hz
          obtain ⟨a, ha, hza⟩ := hz
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖z - x a‖ ≤ c₀ / 3 := by
            rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hza
          have h2 : ‖x a‖ ≤ 2 * S := hnorm a ha
          have h3 : ‖z‖ ≤ ‖z - x a‖ + ‖x a‖ := by
            have := norm_add_le (z - x a) (x a)
            simpa [sub_add_cancel] using this
          linarith
        have hvol_le : ∑ a ∈ F, volume (Metric.closedBall (x a) (c₀ / 3)) ≤
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((7 / 3) * S)) := by
          rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)]
          exact MeasureTheory.measure_mono hsub
        have hvol_small : ∀ a, volume (Metric.closedBall (x a) (c₀ / 3)) =
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (c₀ / 3)) := fun a => by
          rw [Measure.addHaar_closedBall_center]
        simp only [hvol_small, Finset.sum_const, nsmul_eq_mul] at hvol_le
        have hreal := ENNReal.toReal_mono measure_closedBall_lt_top.ne hvol_le
        rw [Measure.addHaar_closedBall (μ := volume) (hr := by positivity),
          Measure.addHaar_closedBall (μ := volume) (hr := by positivity)] at hreal
        simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity : 0 ≤ c₀ / 3),
          ENNReal.toReal_ofReal (by positivity : 0 ≤ (c₀ / 3) ^ d),
          ENNReal.toReal_ofReal (by positivity : 0 ≤ (7 / 3) * S),
          ENNReal.toReal_ofReal (by positivity : 0 ≤ ((7 / 3) * S) ^ d)] at hreal
        have huv_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
          ENNReal.toReal_pos
            (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
            measure_ball_lt_top.ne
        have hreal' : (F.card : ℝ) * (c₀ / 3) ^ d ≤ ((7 / 3) * S) ^ d := by
          rw [← mul_assoc] at hreal
          exact le_of_mul_le_mul_right hreal huv_pos
        have hF_le_d : (F.card : ℝ) ≤ (7 * S / c₀) ^ d := by
          have hsimp : (7 / 3) * S / (c₀ / 3) = 7 * S / c₀ := by field_simp <;> ring
          rw [← hsimp, div_pow]
          exact (le_div_iff₀ (by positivity)).mpr hreal'
        have h7_le : 7 * S / c₀ ≤ C₅ * S := by
          have : 7 * S / c₀ = (7 / c₀) * S := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hC₅_ge7 hS_pos.le
        calc (F.card : ℝ) ≤ (7 * S / c₀) ^ d := hF_le_d
          _ ≤ (C₅ * S) ^ d := pow_le_pow_left₀ (by positivity) h7_le d
          _ ≤ (C₅ * S) ^ (k - l) := pow_le_pow_right₀ hC₅S_ge1 hd_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      rw [hF, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard_sum : Fintype.card {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} =
      ∑ j : Fin N, (Finset.univ.filter fun a => cls a = j).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1
      ext a
      simp
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact hne (ha₁.symm.trans ha₂)
  have hcard_le : (ballSet.ncard : ℝ) ≤ (N : ℝ) * (C₅ * S) ^ (k - l) := by
    rw [hncard, hcard_sum, Nat.cast_sum]
    calc ∑ j : Fin N, ((Finset.univ.filter fun a => cls a = j).card : ℝ)
        ≤ ∑ _j : Fin N, (C₅ * S) ^ (k - l) := Finset.sum_le_sum fun j _ => hfiber_le j
      _ = (N : ℝ) * (C₅ * S) ^ (k - l) := by simp
  have hvol_k : (2 / Real.sqrt (k : ℝ)) ^ k ≤ unitBallVol k := lem_balls_vol_ge hk1
  have htwo_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
  have huv_half : 1 / (Real.sqrt (k : ℝ)) ^ k ≤ unitBallVol k / 2 := by
    have h1 : (2 / Real.sqrt (k : ℝ)) ^ k / 2 = (2 : ℝ) ^ (k - 1) / (Real.sqrt (k : ℝ)) ^ k := by
      rw [div_pow, div_div, mul_comm ((Real.sqrt (k : ℝ)) ^ k) 2, ← div_div]
      congr 1
      have hkm : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hkm, pow_succ]
      ring
    calc 1 / (Real.sqrt (k : ℝ)) ^ k
        ≤ (2 : ℝ) ^ (k - 1) / (Real.sqrt (k : ℝ)) ^ k :=
          div_le_div_of_nonneg_right htwo_ge (by positivity)
      _ = (2 / Real.sqrt (k : ℝ)) ^ k / 2 := h1.symm
      _ ≤ unitBallVol k / 2 := div_le_div_of_nonneg_right hvol_k (by norm_num)
  have hC₅_pow : C₅ ^ (k - l) ≤ C₅ ^ k := pow_le_pow_right₀ hC₅_ge1 (Nat.sub_le k l)
  have hS_split : S ^ k = S ^ l * S ^ (k - l) := by
    rw [← pow_add, Nat.add_sub_of_le hlk]
  have hlow : S ^ l * (C₅ * S) ^ (k - l) / ((C₅ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume) ≤
      (ballSet.ncard : ℝ) := by
    have hstep1 : S ^ l * (C₅ * S) ^ (k - l) / ((C₅ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume) ≤
        (1 / (Real.sqrt (k : ℝ)) ^ k) * S ^ k / ZLattice.covolume Λ volume := by
      rw [mul_pow, mul_pow, hS_split]
      have hnum : S ^ l * (C₅ ^ (k - l) * S ^ (k - l)) ≤ S ^ l * (C₅ ^ k * S ^ (k - l)) := by
        have : C₅ ^ (k - l) * S ^ (k - l) ≤ C₅ ^ k * S ^ (k - l) :=
          mul_le_mul_of_nonneg_right hC₅_pow (by positivity)
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum
        (by positivity : 0 ≤ C₅ ^ k * (Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume)
      have hsimp : S ^ l * (C₅ ^ k * S ^ (k - l)) /
          (C₅ ^ k * (Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume) =
          (1 / (Real.sqrt (k : ℝ)) ^ k) * (S ^ l * S ^ (k - l)) / ZLattice.covolume Λ volume := by
        have hC5ne : C₅ ^ k ≠ 0 := by positivity
        field_simp <;> ring
      linarith
    have hstep2 : (1 / (Real.sqrt (k : ℝ)) ^ k) * S ^ k / ZLattice.covolume Λ volume ≤
        unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume) := by
      have hmul := mul_le_mul_of_nonneg_right huv_half (by positivity : 0 ≤ S ^ k)
      have hdiv := div_le_div_of_nonneg_right hmul hv_pos.le
      have hrew : unitBallVol k / 2 * S ^ k / ZLattice.covolume Λ volume =
          unitBallVol k * S ^ k / (2 * ZLattice.covolume Λ volume) := by ring
      linarith
    exact le_trans (le_trans hstep1 hstep2) hcard_ge
  have hcombined : S ^ l * (C₅ * S) ^ (k - l) / ((C₅ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume) ≤
      (N : ℝ) * (C₅ * S) ^ (k - l) := le_trans hlow hcard_le
  have hrew : S ^ l * (C₅ * S) ^ (k - l) / ((C₅ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume) =
      (S ^ l / ((C₅ * Real.sqrt (k : ℝ)) ^ k * ZLattice.covolume Λ volume)) * (C₅ * S) ^ (k - l) := by
    ring
  rw [hrew] at hcombined
  exact le_of_mul_le_mul_right hcombined (by positivity)

private lemma τG_apply_comp {k : ℕ} (hk : 2 ≤ k) (v₁ v₂ : Fin (k - 1) → ℂ) (μ₁ μ₂ : ℂˣ)
    (g : G_ring k) :
    τG hk v₁ μ₁ (τG hk v₂ μ₂ g) = τG hk (v₁ + v₂) (μ₁ * μ₂) g :=
  congrArg (fun f : G_ring k →+* G_ring k => f g) (τG_ringHom_comp hk v₁ v₂ μ₁ μ₂)

private lemma τG_zero_one_apply {k : ℕ} (hk : 2 ≤ k) (g : G_ring k) :
    τG hk 0 1 g = g :=
  congrArg (fun f : G_ring k →+* G_ring k => f g) (τG_ringHom_zero_one hk)

private lemma τP_zero_one_apply {k : ℕ} (hk : 2 ≤ k) (p : P_ring k) :
    τP hk 0 1 p = p :=
  congrArg (fun f : P_ring k →ₐ[ℂ] P_ring k => f p) (τP_hom_zero_one hk)

private lemma powDeriv_D_G_τG {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    (n : ℕ) (g : G_ring k) :
    NumberField.YuPadic.powDeriv (D_G hk) n (τG hk v μ g) =
      τG hk v μ (NumberField.YuPadic.powDeriv (D_G hk) n g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ, NumberField.YuPadic.powDeriv_succ, ih, D_G_τG]

/-- Evaluation at the origin `(y, u, X) = (0, 0, 1)` on `G_ring k`. -/
private noncomputable def eval0 {k : ℕ} (hk : 2 ≤ k) : G_ring k →+* ℂ :=
  IsLocalization.lift (M := Submonoid.powers (X_var k)) (g := evalPt hk 0 1) (by
    rintro ⟨s, n, rfl⟩
    rw [map_pow]
    have h1 : evalPt hk 0 1 (X_var k) = 1 := evalPt_x hk 0 1
    rw [h1, one_pow]
    exact isUnit_one)

private lemma eval0_toG {k : ℕ} (hk : 2 ≤ k) (p : P_ring k) :
    eval0 hk (toG k p) = evalPt hk 0 1 p := by
  change eval0 hk (algebraMap (P_ring k) (G_ring k) p) = _
  unfold eval0
  exact IsLocalization.lift_eq (M := Submonoid.powers (X_var k)) _ p

private lemma eval0_τG_toG {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ) (p : P_ring k) :
    eval0 hk (τG hk v μ (toG k p)) = evalPt hk v (μ : ℂ) p := by
  rw [τG_toG, eval0_toG]
  have hcomp : (evalPt hk 0 1).comp (τP hk v μ : P_ring k →+* P_ring k) = evalPt hk v (μ : ℂ) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun idx => ?_)
    · change evalPt hk 0 1 (τP hk v μ (MvPolynomial.C a)) = evalPt hk v (μ : ℂ) (MvPolynomial.C a)
      have hC : τP hk v μ (MvPolynomial.C a) = MvPolynomial.C a := AlgEquiv.commutes _ a
      rw [hC]
      simp [evalPt]
    · change evalPt hk 0 1 (τP_hom hk v μ (MvPolynomial.X idx)) =
        evalPt hk v (μ : ℂ) (MvPolynomial.X idx)
      by_cases h0 : idx.1 = 0
      · have hidx : idx = xIdx k := Fin.ext h0
        subst hidx
        rw [τP_hom_x, map_mul, evalPt_x, evalPt_x]
        simp [evalPt]
      · by_cases h1 : idx.1 = 1
        · have hidx : idx = uIdx hk := Fin.ext h1
          subst hidx
          rw [τP_hom_u, evalPt_u, evalPt_u]
        · have hidx : idx = yIdx hk ⟨idx.1 - 2, by omega⟩ := by ext; simp [yIdx]; omega
          rw [hidx, τP_hom_y, map_add, evalPt_y, evalPt_y]
          simp [evalPt]
  exact congrArg (fun f : P_ring k →+* ℂ => f p) hcomp

/-- Total `(u, y)`-degree of an exponent vector `d`. -/
private def yuDeg {k : ℕ} (hk : 2 ≤ k) (d : Fin (k + 1) →₀ ℕ) : ℕ :=
  d (uIdx hk) + yDeg hk d

/-- Predicate that `p : P_ring k` has total `(u, y)`-degree `≤ m`. -/
private def yuDegBound {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (p : P_ring k) : Prop :=
  ∀ d ∈ p.support, yuDeg hk d ≤ m

/-- Predicate that `p : P_ring k` has `X`-degree `≤ m`. -/
private def xDegBound (k m : ℕ) (p : P_ring k) : Prop :=
  ∀ d ∈ p.support, d (xIdx k) ≤ m

private lemma yuDegBound_zero {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : yuDegBound hk m 0 := by
  intro d hd; simp at hd

private lemma yuDegBound_mono {k : ℕ} (hk : 2 ≤ k) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {p : P_ring k}
    (hp : yuDegBound hk m₁ p) : yuDegBound hk m₂ p :=
  fun d hd => (hp d hd).trans h

private lemma yuDegBound_add {k : ℕ} (hk : 2 ≤ k) {m : ℕ} {p q : P_ring k}
    (hp : yuDegBound hk m p) (hq : yuDegBound hk m q) : yuDegBound hk m (p + q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hd
  by_cases h1 : p.coeff d ≠ 0
  · exact hp d (MvPolynomial.mem_support_iff.mpr h1)
  · push_neg at h1
    rw [h1, zero_add] at hd
    exact hq d (MvPolynomial.mem_support_iff.mpr hd)

private lemma yuDegBound_sub {k : ℕ} (hk : 2 ≤ k) {m : ℕ} {p q : P_ring k}
    (hp : yuDegBound hk m p) (hq : yuDegBound hk m q) : yuDegBound hk m (p - q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hd
  by_cases h1 : p.coeff d ≠ 0
  · exact hp d (MvPolynomial.mem_support_iff.mpr h1)
  · push_neg at h1
    rw [h1, zero_sub, neg_ne_zero] at hd
    exact hq d (MvPolynomial.mem_support_iff.mpr hd)

private lemma yuDegBound_sum {ι : Type*} {k : ℕ} (hk : 2 ≤ k) (s : Finset ι) (m : ℕ)
    (f : ι → P_ring k) (hf : ∀ i ∈ s, yuDegBound hk m (f i)) :
    yuDegBound hk m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using yuDegBound_zero hk m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact yuDegBound_add hk (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma yuDegBound_mul {k : ℕ} (hk : 2 ≤ k) {m₁ m₂ : ℕ} {p q : P_ring k}
    (hp : yuDegBound hk m₁ p) (hq : yuDegBound hk m₂ q) : yuDegBound hk (m₁ + m₂) (p * q) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hab
  have h1 := hp ab.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h2 := hq ab.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← hab]
  unfold yuDeg yDeg at h1 h2 ⊢
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  omega

private lemma yuDegBound_C {k : ℕ} (hk : 2 ≤ k) (a : ℂ) : yuDegBound hk 0 (MvPolynomial.C a) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  have hd0 : d = 0 := by by_contra h; simp [h, Ne.symm h] at hd
  subst hd0
  simp [yuDeg, yDeg]

private lemma yuDegBound_prod {ι : Type*} {k : ℕ} (hk : 2 ≤ k) (s : Finset ι) (m : ι → ℕ)
    (f : ι → P_ring k) (hf : ∀ i ∈ s, yuDegBound hk (m i) (f i)) :
    yuDegBound hk (∑ i ∈ s, m i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using yuDegBound_C hk 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact yuDegBound_mul hk (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma yuDegBound_X_x_pow {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    yuDegBound hk 0 (MvPolynomial.X (xIdx k) ^ j) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (xIdx k) j := by by_contra h; exact hd (if_neg h)
  subst hde
  have hxu : xIdx k ≠ uIdx hk := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
  unfold yuDeg yDeg
  have hu : (Finsupp.single (xIdx k) j) (uIdx hk) = 0 := by simp [Finsupp.single_apply, hxu]
  have hy : ∑ r : Fin (k - 1), (Finsupp.single (xIdx k) j) (yIdx hk r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    have hxy : xIdx k ≠ yIdx hk r := by
      intro h; have := congrArg Fin.val h; simp [xIdx, yIdx] at this
    simp [Finsupp.single_apply, hxy]
  omega

private lemma yuDegBound_X_u_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    yuDegBound hk n (MvPolynomial.X (uIdx hk) ^ n) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (uIdx hk) n := by by_contra h; exact hd (if_neg h)
  subst hde
  unfold yuDeg yDeg
  have hy : ∑ r : Fin (k - 1), (Finsupp.single (uIdx hk) n) (yIdx hk r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    have huy : uIdx hk ≠ yIdx hk r := by
      intro h; have := congrArg Fin.val h; simp [uIdx, yIdx] at this
    simp [Finsupp.single_apply, huy]
  rw [Finsupp.single_eq_same, hy, add_zero]

private lemma yuDegBound_X_y {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) :
    yuDegBound hk 1 (MvPolynomial.X (yIdx hk r)) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, ← pow_one (MvPolynomial.X (yIdx hk r)),
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (yIdx hk r) 1 := by by_contra h; exact hd (if_neg h)
  subst hde
  have hyu : yIdx hk r ≠ uIdx hk := by
    intro h; have := congrArg Fin.val h; simp [uIdx, yIdx] at this
  unfold yuDeg yDeg
  have h0 : (Finsupp.single (yIdx hk r) 1) (uIdx hk) = 0 := by
    simp [Finsupp.single_apply, hyu]
  rw [h0, zero_add, Finset.sum_eq_single r]
  · simp
  · intro r' _ hne
    have hne' : yIdx hk r ≠ yIdx hk r' := fun h => hne (Fin.ext (by
      have := congrArg Fin.val h; simp [yIdx] at this; omega))
    simp [Finsupp.single_apply, hne']
  · intro hnot; exact absurd (Finset.mem_univ r) hnot

private lemma yuDegBound_pow_y_add_C {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (c : ℂ) (m : ℕ) :
    yuDegBound hk m ((MvPolynomial.X (yIdx hk r) + MvPolynomial.C c) ^ m) := by
  induction m with
  | zero => simpa using yuDegBound_C hk 1
  | succ m ih =>
    rw [pow_succ]
    exact yuDegBound_mul hk ih
      (yuDegBound_add hk (yuDegBound_X_y hk r) (yuDegBound_mono hk (by omega) (yuDegBound_C hk c)))

private lemma yuDegBound_binomMvPoly {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (ν : ℕ) :
    yuDegBound hk ν (binomMvPoly (yIdx hk r) ν) := by
  unfold binomMvPoly
  have hprod : yuDegBound hk ν
      (∏ m ∈ Finset.range ν, (MvPolynomial.X (yIdx hk r) - MvPolynomial.C (m : ℂ))) := by
    have h := yuDegBound_prod hk (Finset.range ν) (fun _ => 1)
      (fun m => MvPolynomial.X (yIdx hk r) - MvPolynomial.C (m : ℂ))
      (fun m _ => yuDegBound_sub hk (yuDegBound_X_y hk r)
        (yuDegBound_mono hk (by omega) (yuDegBound_C hk _)))
    simpa using h
  have hmul := yuDegBound_mul hk (yuDegBound_C hk ((ν.factorial : ℂ)⁻¹)) hprod
  simpa using hmul

private lemma yuDegBound_basisPoly {k K J : ℕ} (hk : 2 ≤ k) (row : RowIdx k K J) :
    yuDegBound hk K (basisPoly hk row) := by
  unfold basisPoly
  have hY : yuDegBound hk (∑ r : Fin (k - 1), row.nu r)
      (∏ r : Fin (k - 1), binomMvPoly (yIdx hk r) (row.nu r)) :=
    yuDegBound_prod hk Finset.univ row.nu _ (fun r _ => yuDegBound_binomMvPoly hk r (row.nu r))
  have hU : yuDegBound hk row.i
      (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) * MvPolynomial.X (uIdx hk) ^ row.i) := by
    simpa using yuDegBound_mul hk (yuDegBound_C hk _) (yuDegBound_X_u_pow hk row.i)
  have h1 := yuDegBound_mul hk (yuDegBound_mul hk hY hU) (yuDegBound_X_x_pow hk row.j)
  exact yuDegBound_mono hk (by have h := row.2; dsimp [RowIdx.nu, RowIdx.i] at h ⊢; omega) h1

private lemma xDegBound_zero (k m : ℕ) : xDegBound k m 0 := by
  intro d hd; simp at hd

private lemma xDegBound_mono {k m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {p : P_ring k}
    (hp : xDegBound k m₁ p) : xDegBound k m₂ p :=
  fun d hd => (hp d hd).trans h

private lemma xDegBound_add {k m : ℕ} {p q : P_ring k}
    (hp : xDegBound k m p) (hq : xDegBound k m q) : xDegBound k m (p + q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hd
  by_cases h1 : p.coeff d ≠ 0
  · exact hp d (MvPolynomial.mem_support_iff.mpr h1)
  · push_neg at h1
    rw [h1, zero_add] at hd
    exact hq d (MvPolynomial.mem_support_iff.mpr hd)

private lemma xDegBound_sub {k m : ℕ} {p q : P_ring k}
    (hp : xDegBound k m p) (hq : xDegBound k m q) : xDegBound k m (p - q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hd
  by_cases h1 : p.coeff d ≠ 0
  · exact hp d (MvPolynomial.mem_support_iff.mpr h1)
  · push_neg at h1
    rw [h1, zero_sub, neg_ne_zero] at hd
    exact hq d (MvPolynomial.mem_support_iff.mpr hd)

private lemma xDegBound_sum {ι : Type*} (k : ℕ) (s : Finset ι) (m : ℕ)
    (f : ι → P_ring k) (hf : ∀ i ∈ s, xDegBound k m (f i)) :
    xDegBound k m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using xDegBound_zero k m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact xDegBound_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma xDegBound_mul {k m₁ m₂ : ℕ} {p q : P_ring k}
    (hp : xDegBound k m₁ p) (hq : xDegBound k m₂ q) : xDegBound k (m₁ + m₂) (p * q) := by
  classical
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hab
  have h1 := hp ab.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h2 := hq ab.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← hab]
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

private lemma xDegBound_C (k : ℕ) (a : ℂ) : xDegBound k 0 (MvPolynomial.C a) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  have hd0 : d = 0 := by by_contra h; simp [h, Ne.symm h] at hd
  subst hd0
  simp

private lemma xDegBound_prod {ι : Type*} (k : ℕ) (s : Finset ι) (m : ι → ℕ)
    (f : ι → P_ring k) (hf : ∀ i ∈ s, xDegBound k (m i) (f i)) :
    xDegBound k (∑ i ∈ s, m i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using xDegBound_C k 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact xDegBound_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma xDegBound_X_x_pow (k j : ℕ) :
    xDegBound k j (MvPolynomial.X (xIdx k) ^ j) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (xIdx k) j := by by_contra h; exact hd (if_neg h)
  subst hde
  simp

private lemma xDegBound_X_u_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    xDegBound k 0 (MvPolynomial.X (uIdx hk) ^ n) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (uIdx hk) n := by by_contra h; exact hd (if_neg h)
  subst hde
  have hux : uIdx hk ≠ xIdx k := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
  simp [Finsupp.single_apply, hux]

private lemma xDegBound_X_y {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) :
    xDegBound k 0 (MvPolynomial.X (yIdx hk r)) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, ← pow_one (MvPolynomial.X (yIdx hk r)),
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  have hde : d = Finsupp.single (yIdx hk r) 1 := by by_contra h; exact hd (if_neg h)
  subst hde
  have hyx : yIdx hk r ≠ xIdx k := by
    intro h; have := congrArg Fin.val h; simp [xIdx, yIdx] at this
  simp [Finsupp.single_apply, hyx]

private lemma xDegBound_pow_y_add_C {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (c : ℂ) (m : ℕ) :
    xDegBound k 0 ((MvPolynomial.X (yIdx hk r) + MvPolynomial.C c) ^ m) := by
  induction m with
  | zero => simpa using xDegBound_C k 1
  | succ m ih =>
    rw [pow_succ]
    simpa using xDegBound_mul ih (xDegBound_add (xDegBound_X_y hk r) (xDegBound_C k c))

private lemma xDegBound_binomMvPoly {k : ℕ} (hk : 2 ≤ k) (r : Fin (k - 1)) (ν : ℕ) :
    xDegBound k 0 (binomMvPoly (yIdx hk r) ν) := by
  unfold binomMvPoly
  have hprod : xDegBound k 0
      (∏ m ∈ Finset.range ν, (MvPolynomial.X (yIdx hk r) - MvPolynomial.C (m : ℂ))) := by
    have h := xDegBound_prod k (Finset.range ν) (fun _ => 0)
      (fun m => MvPolynomial.X (yIdx hk r) - MvPolynomial.C (m : ℂ))
      (fun m _ => xDegBound_sub (xDegBound_X_y hk r) (xDegBound_C k _))
    simpa using h
  simpa using xDegBound_mul (xDegBound_C k ((ν.factorial : ℂ)⁻¹)) hprod

private lemma xDegBound_basisPoly {k K J : ℕ} (hk : 2 ≤ k) (row : RowIdx k K J) :
    xDegBound k (J - 1) (basisPoly hk row) := by
  unfold basisPoly
  have hY : xDegBound k 0 (∏ r : Fin (k - 1), binomMvPoly (yIdx hk r) (row.nu r)) := by
    simpa using xDegBound_prod k Finset.univ (fun _ => 0) _
      (fun r _ => xDegBound_binomMvPoly hk r (row.nu r))
  have hU : xDegBound k 0
      (MvPolynomial.C ((row.i.factorial : ℂ)⁻¹) * MvPolynomial.X (uIdx hk) ^ row.i) := by
    simpa using xDegBound_mul (xDegBound_C k _) (xDegBound_X_u_pow hk row.i)
  have h1 := xDegBound_mul (xDegBound_mul hY hU) (xDegBound_X_x_pow k row.j)
  exact xDegBound_mono (by have hj := row.1.2.2.isLt; dsimp [RowIdx.j]; omega) h1

private lemma yuDegBound_D_P {k m : ℕ} (hk : 2 ≤ k) {p : P_ring k} (hp : yuDegBound hk m p) :
    yuDegBound hk m (D_P hk p) := by
  change yuDegBound hk m (pderivU_fun hk p + eulerX_fun p)
  refine yuDegBound_add hk ?_ ?_
  · intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    unfold pderivU_fun at hd
    rw [mvCoeff_sum] at hd
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [MvPolynomial.coeff_monomial] at hne
    have hde : d = e - Finsupp.single (uIdx hk) 1 := by by_contra h; exact hne (if_neg h)
    have he' := hp e he
    rw [hde]
    unfold yuDeg yDeg at he' ⊢
    have hy : ∑ r : Fin (k - 1),
        (e - Finsupp.single (uIdx hk) 1 : Fin (k + 1) →₀ ℕ) (yIdx hk r) =
        ∑ r : Fin (k - 1), e (yIdx hk r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have huy : uIdx hk ≠ yIdx hk r := by
        intro h; have := congrArg Fin.val h; simp [uIdx, yIdx] at this
      simp [Finsupp.tsub_apply, Finsupp.single_apply, huy]
    rw [hy]
    have hu : (e - Finsupp.single (uIdx hk) 1 : Fin (k + 1) →₀ ℕ) (uIdx hk) ≤ e (uIdx hk) := by
      simp [Finsupp.tsub_apply]
    omega
  · intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    unfold eulerX_fun at hd
    rw [mvCoeff_sum] at hd
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [MvPolynomial.coeff_monomial] at hne
    have hde : d = e := by by_contra h; exact hne (if_neg h)
    subst hde
    exact hp d he

private lemma yuDegBound_powDeriv_D_P {k m : ℕ} (hk : 2 ≤ k) (n : ℕ) {p : P_ring k}
    (hp : yuDegBound hk m p) :
    yuDegBound hk m (NumberField.YuPadic.powDeriv (D_P hk) n p) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ]
    exact yuDegBound_D_P hk ih

private lemma xDegBound_D_P {k m : ℕ} (hk : 2 ≤ k) {p : P_ring k} (hp : xDegBound k m p) :
    xDegBound k m (D_P hk p) := by
  change xDegBound k m (pderivU_fun hk p + eulerX_fun p)
  refine xDegBound_add ?_ ?_
  · intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    unfold pderivU_fun at hd
    rw [mvCoeff_sum] at hd
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [MvPolynomial.coeff_monomial] at hne
    have hde : d = e - Finsupp.single (uIdx hk) 1 := by by_contra h; exact hne (if_neg h)
    have hux : uIdx hk ≠ xIdx k := by
      intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
    rw [hde, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hux.symm, tsub_zero]
    exact hp e he
  · intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    unfold eulerX_fun at hd
    rw [mvCoeff_sum] at hd
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [MvPolynomial.coeff_monomial] at hne
    have hde : d = e := by by_contra h; exact hne (if_neg h)
    subst hde
    exact hp d he

private lemma xDegBound_powDeriv_D_P {k m : ℕ} (hk : 2 ≤ k) (n : ℕ) {p : P_ring k}
    (hp : xDegBound k m p) :
    xDegBound k m (NumberField.YuPadic.powDeriv (D_P hk) n p) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [NumberField.YuPadic.powDeriv_succ]
    exact xDegBound_D_P hk ih

private lemma monomial_decomp_all {k : ℕ} (hk : 2 ≤ k) (d : Fin (k + 1) →₀ ℕ) (a : ℂ) :
    (MvPolynomial.monomial d a : P_ring k) =
      MvPolynomial.C a * MvPolynomial.X (xIdx k) ^ d (xIdx k) *
        MvPolynomial.X (uIdx hk) ^ d (uIdx hk) *
        ∏ r : Fin (k - 1), MvPolynomial.X (yIdx hk r) ^ d (yIdx hk r) := by
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    mul_assoc, mul_assoc]
  congr 1
  have h1 : (∏ i : Fin (k + 1), (MvPolynomial.X i : P_ring k) ^ d i) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => 2 ≤ i.1),
        (MvPolynomial.X i : P_ring k) ^ d i) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => ¬ 2 ≤ i.1),
        (MvPolynomial.X i : P_ring k) ^ d i) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [h1, mul_comm]
  have hset : Finset.univ.filter (fun i : Fin (k + 1) => ¬ 2 ≤ i.1) = {xIdx k, uIdx hk} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hi
      rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1'
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1')
    · rintro (rfl | rfl) <;> simp [xIdx, uIdx]
  have hxu : xIdx k ≠ uIdx hk := by intro h; have := congrArg Fin.val h; simp [uIdx, xIdx] at this
  rw [hset, Finset.prod_pair hxu, mul_assoc]
  congr 1
  congr 1
  symm
  refine Finset.prod_bij (fun (r : Fin (k - 1)) _ => yIdx hk r) ?_ ?_ ?_ ?_
  · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, yIdx]; omega
  · intro r₁ _ r₂ _ heq; ext; have := congrArg Fin.val heq; dsimp [yIdx] at this; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, by ext; dsimp [yIdx]; omega⟩
  · intro r _; rfl

private lemma τP_monomial_decomp {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    (d : Fin (k + 1) →₀ ℕ) (a : ℂ) :
    τP hk v μ (MvPolynomial.monomial d a) =
      MvPolynomial.C (a * (μ : ℂ) ^ d (xIdx k)) * MvPolynomial.X (xIdx k) ^ d (xIdx k) *
        MvPolynomial.X (uIdx hk) ^ d (uIdx hk) *
        ∏ r : Fin (k - 1), (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r) := by
  conv_lhs => rw [monomial_decomp_all hk d a]
  have hC : τP hk v μ (MvPolynomial.C a) = MvPolynomial.C a := AlgEquiv.commutes _ a
  simp only [map_mul, map_pow, map_prod, hC]
  change MvPolynomial.C a * (τP_hom hk v μ (MvPolynomial.X (xIdx k))) ^ d (xIdx k) *
    (τP_hom hk v μ (MvPolynomial.X (uIdx hk))) ^ d (uIdx hk) *
    ∏ r : Fin (k - 1), (τP_hom hk v μ (MvPolynomial.X (yIdx hk r))) ^ d (yIdx hk r) = _
  simp only [τP_hom_x, τP_hom_u, τP_hom_y, mul_pow, ← map_pow, map_mul]
  ring

private lemma yuDegBound_τP {k m : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    {p : P_ring k} (hp : yuDegBound hk m p) :
    yuDegBound hk m (τP hk v μ p) := by
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine yuDegBound_sum hk p.support m _ fun d hd => ?_
  rw [τP_monomial_decomp]
  have h1 := yuDegBound_mul hk (yuDegBound_C hk (p.coeff d * (μ : ℂ) ^ d (xIdx k)))
    (yuDegBound_X_x_pow hk (d (xIdx k)))
  have h2 := yuDegBound_mul hk h1 (yuDegBound_X_u_pow hk (d (uIdx hk)))
  have h3 := yuDegBound_prod hk Finset.univ (fun r => d (yIdx hk r)) _
    (fun r _ => yuDegBound_pow_y_add_C hk r (v r) (d (yIdx hk r)))
  have h4 := yuDegBound_mul hk h2 h3
  exact yuDegBound_mono hk (by have := hp d hd; unfold yuDeg yDeg at this; omega) h4

private lemma xDegBound_τP {k m : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    {p : P_ring k} (hp : xDegBound k m p) :
    xDegBound k m (τP hk v μ p) := by
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine xDegBound_sum k p.support m _ fun d hd => ?_
  rw [τP_monomial_decomp]
  have h1 := xDegBound_mul (xDegBound_C k (p.coeff d * (μ : ℂ) ^ d (xIdx k)))
    (xDegBound_X_x_pow k (d (xIdx k)))
  have h2 := xDegBound_mul h1 (xDegBound_X_u_pow hk (d (uIdx hk)))
  have h3 : xDegBound k 0
      (∏ r : Fin (k - 1), (MvPolynomial.X (yIdx hk r) + MvPolynomial.C (v r)) ^ d (yIdx hk r)) := by
    simpa using xDegBound_prod k Finset.univ (fun _ => 0) _
      (fun r _ => xDegBound_pow_y_add_C hk r (v r) (d (yIdx hk r)))
  have h4 := xDegBound_mul h2 h3
  exact xDegBound_mono (by have := hp d hd; omega) h4

/-- `r`-fold sumset of `{s ∈ Λ | ‖s‖ ≤ S}` inside `Λ`. -/
private def sumsetR {k : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) (S : ℝ) (r : ℕ) : Set Λ :=
  { s : Λ | ∃ f : Fin r → Λ,
    (∀ i, ‖(f i : EuclideanSpace ℝ (Fin k))‖ ≤ S) ∧ s = ∑ i, f i }

private lemma sumsetR_finite {k : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] (S : ℝ) (r : ℕ) :
    (sumsetR Λ S r).Finite := by
  have hfinE : {v : EuclideanSpace ℝ (Fin k) | v ∈ Λ ∧ ‖v‖ ≤ S}.Finite :=
    Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le Λ S
  have hfinS : ({s : Λ | ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S}).Finite := by
    refine (hfinE.preimage (f := (Subtype.val : Λ → EuclideanSpace ℝ (Fin k)))
      (fun a _ b _ hab => Subtype.ext hab)).subset ?_
    intro s hs
    exact ⟨s.2, hs⟩
  haveI : Finite {s : Λ | ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S} := hfinS.to_subtype
  refine (Set.finite_range
    (fun f : Fin r → {s : Λ | ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S} =>
      ∑ i, (f i).1)).subset ?_
  rintro s ⟨f, hf, rfl⟩
  exact ⟨fun i => ⟨f i, hf i⟩, rfl⟩

private lemma zero_mem_sumsetR {k : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    {S : ℝ} (hS : 0 ≤ S) (r : ℕ) : (0 : Λ) ∈ sumsetR Λ S r :=
  ⟨fun _ => 0, fun _ => by simp [hS], by simp⟩

private lemma sumsetR_succ_subset {k : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    {S : ℝ} (hS : 0 ≤ S) (r : ℕ) :
    sumsetR Λ S r ⊆ sumsetR Λ S (r + 1) := by
  rintro s ⟨f, hf, rfl⟩
  refine ⟨Fin.snoc (α := fun _ => Λ) f 0, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; simp [hS]
    · rw [Fin.snoc_castSucc]; exact hf j
  · rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
    refine Finset.sum_congr rfl fun j _ => by rw [Fin.snoc_castSucc]

private lemma sumsetR_mono {k : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    {S : ℝ} (hS : 0 ≤ S) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    sumsetR Λ S r₁ ⊆ sumsetR Λ S r₂ := by
  induction r₂ with
  | zero =>
    have hr : r₁ = 0 := by omega
    subst hr; exact Set.Subset.rfl
  | succ r₂ ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (by omega)).trans (sumsetR_succ_subset Λ hS r₂)

private lemma add_mem_sumsetR_succ {k : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    {S : ℝ} {r : ℕ} {s₀ s : Λ} (hs₀ : s₀ ∈ sumsetR Λ S r)
    (hs : ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S) :
    s₀ + s ∈ sumsetR Λ S (r + 1) := by
  rcases hs₀ with ⟨f, hf, rfl⟩
  refine ⟨Fin.snoc (α := fun _ => Λ) f s, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact hs
    · rw [Fin.snoc_castSucc]; exact hf j
  · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [Fin.snoc_castSucc]

/-- Inclusion `ℂ[y₁, …, y_{k-1}] →ₐ[ℂ] ℂ[u, y₁, …, y_{k-1}]`. -/
private noncomputable def embY_to_YU {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
  MvPolynomial.aeval fun r => MvPolynomial.X (⟨r.1 + 1, by omega⟩ : Fin k)

private lemma embYU_G_comp_embY_to_YU {k : ℕ} (hk : 2 ≤ k) :
    (embYU_G hk).comp (embY_to_YU hk) = embY_G hk := by
  refine MvPolynomial.algHom_ext fun r => ?_
  change toG k (embYU hk (embY_to_YU hk (MvPolynomial.X r))) = toG k (embY hk (MvPolynomial.X r))
  congr 1
  unfold embY_to_YU embYU embY
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have hne : (⟨r.1 + 1, by omega⟩ : Fin k).1 ≠ 0 := by dsimp; omega
  rw [dif_neg hne]
  congr 2

/-- Any `D_G`-invariant ideal is vertical (generated by `P ∩ ℂ[u, y]`). -/
private lemma claim1_implies_vertical {k : ℕ} (hk : 2 ≤ k) (P : Ideal (G_ring k))
    (hinv : ∀ g ∈ P, D_G hk g ∈ P) :
    P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
          (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) := by
  refine le_antisymm ?_ Ideal.map_comap_le
  conv_lhs => rw [claim1_deriv_invariant_ideal hk P hinv]
  have hcomp : (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k) =
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k).comp
        (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ) :=
    RingHom.ext fun p =>
      (congrArg (fun f : MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] G_ring k => f p)
        (embYU_G_comp_embY_to_YU hk)).symm
  rw [hcomp, ← Ideal.comap_comap, ← Ideal.map_map]
  exact Ideal.map_mono Ideal.map_comap_le

/-- Translation `(u, y) ↦ (u, y + v)` on `ℂ[u, y₁, …, y_{k-1}]`. -/
private noncomputable def τYU_hom {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) :
    MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
  MvPolynomial.aeval fun i =>
    if h0 : i.1 = 0 then MvPolynomial.X i
    else MvPolynomial.X i + MvPolynomial.C (v ⟨i.1 - 1, by omega⟩)

private lemma τYU_hom_comp {k : ℕ} (hk : 2 ≤ k) (v₁ v₂ : Fin (k - 1) → ℂ) :
    (τYU_hom hk v₁).comp (τYU_hom hk v₂) = τYU_hom hk (v₁ + v₂) := by
  have hC : ∀ a : ℂ, τYU_hom hk v₁ (MvPolynomial.C a) = MvPolynomial.C a :=
    fun a => AlgHom.commutes (τYU_hom hk v₁) a
  refine MvPolynomial.algHom_ext fun i => ?_
  change τYU_hom hk v₁ (τYU_hom hk v₂ (MvPolynomial.X i)) = τYU_hom hk (v₁ + v₂) (MvPolynomial.X i)
  unfold τYU_hom
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  by_cases h0 : i.1 = 0
  · rw [dif_pos h0, dif_pos h0, MvPolynomial.aeval_X, dif_pos h0]
  · rw [dif_neg h0, dif_neg h0, map_add, MvPolynomial.aeval_X, dif_neg h0]
    have hC' : MvPolynomial.aeval (fun i : Fin k =>
        if h0 : i.1 = 0 then MvPolynomial.X i
        else MvPolynomial.X i + MvPolynomial.C (v₁ ⟨i.1 - 1, by omega⟩))
        (MvPolynomial.C (v₂ ⟨i.1 - 1, by omega⟩)) = MvPolynomial.C (v₂ ⟨i.1 - 1, by omega⟩) :=
      AlgHom.commutes _ _
    rw [hC', Pi.add_apply, map_add, add_assoc]

private lemma τYU_hom_zero {k : ℕ} (hk : 2 ≤ k) :
    τYU_hom hk 0 = AlgHom.id ℂ (MvPolynomial (Fin k) ℂ) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  change τYU_hom hk 0 (MvPolynomial.X i) = MvPolynomial.X i
  unfold τYU_hom
  rw [MvPolynomial.aeval_X]
  by_cases h0 : i.1 = 0
  · rw [dif_pos h0]
  · rw [dif_neg h0]; simp

private lemma embYU_τYU {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    (q : MvPolynomial (Fin k) ℂ) :
    τP hk v μ (embYU hk q) = embYU hk (τYU_hom hk v q) := by
  have hcomp : (τP hk v μ).toAlgHom.comp (embYU hk) = (embYU hk).comp (τYU_hom hk v) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change τP_hom hk v μ (embYU hk (MvPolynomial.X i)) = embYU hk (τYU_hom hk v (MvPolynomial.X i))
    unfold embYU τYU_hom
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    by_cases h0 : i.1 = 0
    · rw [dif_pos h0, dif_pos h0, τP_hom_u, MvPolynomial.aeval_X, dif_pos h0]
    · rw [dif_neg h0, dif_neg h0, τP_hom_y, map_add, MvPolynomial.aeval_X, dif_neg h0]
      have hC : MvPolynomial.aeval (fun j : Fin k =>
          if h0 : j.1 = 0 then MvPolynomial.X (uIdx hk)
          else MvPolynomial.X (yIdx hk ⟨j.1 - 1, by omega⟩))
          (MvPolynomial.C (v ⟨i.1 - 1, by omega⟩)) = MvPolynomial.C (v ⟨i.1 - 1, by omega⟩) :=
        AlgHom.commutes _ _
      rw [hC]
  exact congrArg (fun f : MvPolynomial (Fin k) ℂ →ₐ[ℂ] P_ring k => f q) hcomp

private lemma embYU_G_τYU {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    (q : MvPolynomial (Fin k) ℂ) :
    τG hk v μ (embYU_G hk q) = embYU_G hk (τYU_hom hk v q) := by
  change τG hk v μ (toG k (embYU hk q)) = toG k (embYU hk (τYU_hom hk v q))
  rw [τG_toG, embYU_τYU]

private lemma τG_preserves_vertical_imp {k : ℕ} (hk : 2 ≤ k) (P : Ideal (G_ring k))
    (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    (hP : P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
                (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) :
    let Q := P.comap (τG hk v μ : G_ring k →+* G_ring k)
    Q = (Q.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
          (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) := by
  intro Q
  refine le_antisymm ?_ Ideal.map_comap_le
  intro g hg
  have hgP : τG hk v μ g ∈ (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) := by
    rw [← hP]; exact hg
  have hback : τG hk (-v) μ⁻¹ (τG hk v μ g) = g := by
    rw [τG_apply_comp, neg_add_cancel, inv_mul_cancel, τG_zero_one_apply]
  have hg1 : g ∈ ((P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
      (τG hk (-v) μ⁻¹ : G_ring k →+* G_ring k) := by
    rw [← hback]
    exact Ideal.mem_map_of_mem _ hgP
  rw [Ideal.map_map] at hg1
  have hcomp :
      (τG hk (-v) μ⁻¹ : G_ring k →+* G_ring k).comp
        (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) =
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k).comp
        (τYU_hom hk (-v) : MvPolynomial (Fin k) ℂ →+* MvPolynomial (Fin k) ℂ) :=
    RingHom.ext fun q => embYU_G_τYU hk (-v) μ⁻¹ q
  rw [hcomp, ← Ideal.map_map] at hg1
  refine Ideal.map_mono ?_ hg1
  rw [Ideal.map_le_iff_le_comap]
  intro q hq
  change τG hk v μ (embYU_G hk (τYU_hom hk (-v) q)) ∈ P
  rw [embYU_G_τYU]
  have hid : τYU_hom hk v (τYU_hom hk (-v) q) = q := by
    have h := congrArg (fun f : MvPolynomial (Fin k) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ => f q)
      (τYU_hom_comp hk v (-v))
    rw [add_neg_cancel, τYU_hom_zero] at h
    exact h
  rw [hid]
  exact hq

private lemma τG_preserves_vertical {k : ℕ} (hk : 2 ≤ k) (P : Ideal (G_ring k))
    (v : Fin (k - 1) → ℂ) (μ : ℂˣ) :
    let Q := P.comap (τG hk v μ : G_ring k →+* G_ring k)
    (Q = (Q.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
           (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) ↔
    (P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
           (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) := by
  intro Q
  constructor
  · intro hQ
    have h := τG_preserves_vertical_imp hk Q (-v) μ⁻¹ hQ
    have hQback : Q.comap (τG hk (-v) μ⁻¹ : G_ring k →+* G_ring k) = P := by
      ext g
      change τG hk v μ (τG hk (-v) μ⁻¹ g) ∈ P ↔ g ∈ P
      rw [τG_apply_comp, add_neg_cancel, mul_inv_cancel, τG_zero_one_apply]
    rwa [hQback] at h
  · exact τG_preserves_vertical_imp hk P v μ

private lemma τG_preserves_not_derivInv {k : ℕ} (hk : 2 ≤ k) (P : Ideal (G_ring k))
    (v : Fin (k - 1) → ℂ) (μ : ℂˣ)
    (hnot : ¬ ∀ g ∈ P, D_G hk g ∈ P) :
    ¬ ∀ g ∈ P.comap (τG hk v μ : G_ring k →+* G_ring k),
        D_G hk g ∈ P.comap (τG hk v μ : G_ring k →+* G_ring k) := by
  intro hall
  apply hnot
  intro g hg
  have hmem : τG hk (-v) μ⁻¹ g ∈ P.comap (τG hk v μ : G_ring k →+* G_ring k) := by
    change τG hk v μ (τG hk (-v) μ⁻¹ g) ∈ P
    rw [τG_apply_comp, add_neg_cancel, mul_inv_cancel, τG_zero_one_apply]
    exact hg
  have hD := hall _ hmem
  change τG hk v μ (D_G hk (τG hk (-v) μ⁻¹ g)) ∈ P at hD
  rw [← D_G_τG, τG_apply_comp, add_neg_cancel, mul_inv_cancel, τG_zero_one_apply] at hD
  exact hD

/-- Local length lower bound `≥ m + 1` at a non-tangent prime via `YuPadicTaylor`. -/
private lemma length_ge_m_succ_of_not_derivInv {k m : ℕ} (hk : 2 ≤ k)
    (I P : Ideal (G_ring k)) [P.IsPrime]
    (hvan : ∀ x ∈ I, ∀ q ≤ m, NumberField.YuPadic.powDeriv (D_G hk) q x ∈ P)
    (hnot : ¬ ∀ g ∈ P, D_G hk g ∈ P) :
    ((m + 1 : ℕ) : ℕ∞) ≤
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (G_ring k ⧸ I)) := by
  push_neg at hnot
  obtain ⟨a₀, ha₀P, ha₀D⟩ := hnot
  let D : Fin 1 → Derivation ℂ (G_ring k) (G_ring k) := fun _ => D_G hk
  have hvan' : ∀ x ∈ I, ∀ α : Fin 1 → ℕ, (∑ i, α i) ≤ m →
      NumberField.YuPadic.iterDeriv D α x ∈ P := by
    intro x hx α hα
    rw [Fin.sum_univ_one] at hα
    rw [NumberField.YuPadic.iterDeriv_succ]
    have h0 : (fun i : Fin 0 => α i.castSucc) = 0 := funext fun i => i.elim0
    rw [h0, NumberField.YuPadic.iterDeriv_zero]
    exact hvan x hx (α (Fin.last 0)) hα
  have hdet :
      Matrix.det (fun j i : Fin 1 => Ideal.Quotient.mk P (D i ((fun _ => a₀) j))) ≠ 0 := by
    change Matrix.det (Matrix.of fun j i : Fin 1 => Ideal.Quotient.mk P (D i ((fun _ => a₀) j))) ≠ 0
    rw [Matrix.det_fin_one]
    intro hzero
    exact ha₀D (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hlen := NumberField.YuPadic.length_localizedModule_ge_choose P I D hvan' (fun _ => a₀)
    (fun _ => ha₀P) hdet
  simpa [Nat.choose_one_right] using hlen

private lemma exists_complex_embedding (E : Type) [Field E] [NumberField E] :
    Nonempty (E →+* ℂ) :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := E) (M := ℂ)).toRingHom⟩

private lemma G_ring_isDomain (k : ℕ) : IsDomain (G_ring k) := by
  have hle : Submonoid.powers (X_var k) ≤ nonZeroDivisors (P_ring k) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (MvPolynomial.X_ne_zero (xIdx k)))
  exact IsLocalization.isDomain_localization hle

private lemma toG_injective (k : ℕ) : Function.Injective (toG k) := by
  have hle : Submonoid.powers (X_var k) ≤ nonZeroDivisors (P_ring k) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (MvPolynomial.X_ne_zero (xIdx k)))
  exact IsLocalization.injective (G_ring k) hle

private lemma ringKrullDim_P_ring (k : ℕ) :
    ringKrullDim (P_ring k) = (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  dsimp only [P_ring]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_cast

private lemma ringKrullDim_le_of_isLocalization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
  refine iSup_le fun s => ?_
  have hstrict : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
    intro p₁ p₂ hlt
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
    ext1
    have heq' : Ideal.comap (algebraMap R S) p₁.asIdeal = Ideal.comap (algebraMap R S) p₂.asIdeal :=
      congrArg PrimeSpectrum.asIdeal heq
    refine le_antisymm hlt.le fun x hx => ?_
    obtain ⟨⟨r, m⟩, hxm⟩ := IsLocalization.surj M x
    have hr : r ∈ Ideal.comap (algebraMap R S) p₂.asIdeal := by
      change algebraMap R S r ∈ p₂.asIdeal
      rw [← hxm]
      exact p₂.asIdeal.mul_mem_right _ hx
    rw [← heq'] at hr
    change algebraMap R S r ∈ p₁.asIdeal at hr
    rw [← hxm] at hr
    rcases IsLocalization.map_units S m with ⟨u, hu⟩
    have hx' : x * (u : S) ∈ p₁.asIdeal := by rwa [hu]
    have hxu : x = (x * (u : S)) * ((u⁻¹ : Sˣ) : S) := by simp [mul_assoc]
    rw [hxu]
    exact p₁.asIdeal.mul_mem_right _ hx'
  let s' : LTSeries (PrimeSpectrum R) :=
    ⟨s.length, fun i => PrimeSpectrum.comap (algebraMap R S) (s i),
      fun i => hstrict (s.step i)⟩
  exact Order.LTSeries.length_le_krullDim s'

private lemma ringKrullDim_G_ring_le (k : ℕ) :
    ringKrullDim (G_ring k) ≤ (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  rw [← ringKrullDim_P_ring k]
  exact ringKrullDim_le_of_isLocalization (Submonoid.powers (X_var k))

private lemma exists_ltSeries_of_ringKrullDim_eq_nat {R : Type*} [CommRing R] {w : ℕ}
    (h : ringKrullDim R = ((w : ℕ∞) : WithBot ℕ∞)) :
    ∃ s : LTSeries (PrimeSpectrum R), s.length = w := by
  by_contra hnone
  push_neg at hnone
  rcases w with _ | w'
  · have hnt : Nontrivial R :=
      zero_le_ringKrullDim_iff_nontrivial.mp (by rw [h]; exact le_refl _)
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    let s : LTSeries (PrimeSpectrum R) := ⟨0, fun _ => ⟨m, hm.isPrime⟩, fun i => i.elim0⟩
    exact hnone s rfl
  · have hle : ringKrullDim R ≤ ((w' : ℕ∞) : WithBot ℕ∞) := by
      change Order.krullDim (PrimeSpectrum R) ≤ _
      refine iSup_le fun s => ?_
      have hsle : (s.length : WithBot ℕ∞) ≤ (((w' + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        rw [← h]; exact Order.LTSeries.length_le_krullDim s
      have hsleN : s.length ≤ w' + 1 := by exact_mod_cast hsle
      have hsltN : s.length ≤ w' := by
        have hne := hnone s
        omega
      exact_mod_cast hsltN
    rw [h] at hle
    have hnat : w' + 1 ≤ w' := by exact_mod_cast hle
    omega

private lemma ringKrullDim_quotient_le_of_ne_zero_mem {k : ℕ} {I : Ideal (G_ring k)}
    {g : G_ring k} (hg0 : g ≠ 0) (hgI : g ∈ I) :
    ringKrullDim (G_ring k ⧸ I) ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
  haveI : IsDomain (G_ring k) := G_ring_isDomain k
  change Order.krullDim (PrimeSpectrum (G_ring k ⧸ I)) ≤ _
  refine iSup_le fun s => ?_
  have hstrict : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    intro p₁ p₂ hlt
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
    ext1
    have heq' : Ideal.comap (Ideal.Quotient.mk I) p₁.asIdeal =
        Ideal.comap (Ideal.Quotient.mk I) p₂.asIdeal := congrArg PrimeSpectrum.asIdeal heq
    have h1 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p₁.asIdeal
    have h2 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective p₂.asIdeal
    rw [← h1, ← h2, heq']
  let q : Fin (s.length + 2) → PrimeSpectrum (G_ring k) := fun i =>
    if h0 : i.1 = 0 then ⟨⊥, Ideal.isPrime_bot⟩
    else PrimeSpectrum.comap (Ideal.Quotient.mk I) (s ⟨i.1 - 1, by omega⟩)
  have hq_step : ∀ i : Fin (s.length + 1), q i.castSucc < q i.succ := by
    intro i
    by_cases hi : i.1 = 0
    · dsimp only [q]
      simp only [Fin.val_castSucc, Fin.val_succ, hi, dite_eq_left, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, dite_eq_right]
      change (⊥ : Ideal (G_ring k)) < (s ⟨0, by omega⟩).asIdeal.comap (Ideal.Quotient.mk I)
      refine lt_of_le_of_ne bot_le fun heq => hg0 ?_
      have hmem : g ∈ (s ⟨0, by omega⟩).asIdeal.comap (Ideal.Quotient.mk I) := by
        change Ideal.Quotient.mk I g ∈ (s ⟨0, by omega⟩).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hgI]
        exact (s ⟨0, by omega⟩).asIdeal.zero_mem
      rw [← heq] at hmem
      exact Ideal.mem_bot.mp hmem
    · dsimp only [q]
      have h1 : (i.castSucc : Fin (s.length + 2)).1 ≠ 0 := by simpa using hi
      have h2 : (i.succ : Fin (s.length + 2)).1 ≠ 0 := by simp
      rw [dif_neg h1, dif_neg h2]
      have hlt_idx : (⟨(i.castSucc : Fin (s.length + 2)).1 - 1, by
            have := i.isLt; simp only [Fin.val_castSucc]; omega⟩ : Fin (s.length + 1)) <
          ⟨(i.succ : Fin (s.length + 2)).1 - 1, by
            have := i.isLt; simp only [Fin.val_succ]; omega⟩ := by
        change (i.castSucc : Fin (s.length + 2)).1 - 1 < (i.succ : Fin (s.length + 2)).1 - 1
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      exact hstrict (s.strictMono hlt_idx)
  let s' : LTSeries (PrimeSpectrum (G_ring k)) := ⟨s.length + 1, q, hq_step⟩
  have hle1 : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    le_trans (Order.LTSeries.length_le_krullDim s') (ringKrullDim_G_ring_le k)
  have hnat : s.length + 1 ≤ k + 1 := by exact_mod_cast hle1
  have hnat' : s.length ≤ k := by omega
  exact_mod_cast hnat'

private lemma krull_pigeonhole_G_ring {k : ℕ} (hk : 2 ≤ k)
    (𝔞 : ℕ → Ideal (G_ring k))
    (hmono : ∀ r₁ r₂, r₁ ≤ r₂ → 𝔞 r₁ ≤ 𝔞 r₂)
    (hf : ∃ f : P_ring k, f ≠ 0 ∧ toG k f ∈ 𝔞 0)
    (hne_top : 𝔞 (k + 1) ≠ ⊤) :
    ∃ (r w : ℕ), r ≤ k ∧ w ≤ k ∧
      ∃ P : Ideal (G_ring k), P.IsPrime ∧ P ∈ (𝔞 (r + 1)).minimalPrimes ∧
        ringKrullDim (G_ring k ⧸ P) = ((w : ℕ∞) : WithBot ℕ∞) ∧
        ∀ (v : Fin (k - 1) → ℂ) (μ : ℂˣ),
          𝔞 r ≤ P.comap (τG hk v μ : G_ring k →+* G_ring k) →
          P.comap (τG hk v μ : G_ring k →+* G_ring k) ∈ (𝔞 r).minimalPrimes ∧
          ringKrullDim (G_ring k ⧸ P.comap (τG hk v μ : G_ring k →+* G_ring k)) =
            ((w : ℕ∞) : WithBot ℕ∞) := by
  classical
  rcases hf with ⟨f, hf0, hf_mem⟩
  have hgf0 : toG k f ≠ 0 := fun h => hf0 (toG_injective k (by simpa using h))
  have hex_dim : ∀ r ≤ k + 1, ∃ d : ℕ, d ≤ k ∧
      ringKrullDim (G_ring k ⧸ 𝔞 r) = ((d : ℕ∞) : WithBot ℕ∞) := by
    intro r hr
    have hne : 𝔞 r ≠ ⊤ := fun htop => hne_top (top_unique (htop ▸ hmono r (k + 1) hr))
    haveI : Nontrivial (G_ring k ⧸ 𝔞 r) := Ideal.Quotient.nontrivial_iff.mpr hne
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (G_ring k ⧸ 𝔞 r) :=
      ringKrullDim_nonneg_of_nontrivial
    have hle : ringKrullDim (G_ring k ⧸ 𝔞 r) ≤ ((k : ℕ∞) : WithBot ℕ∞) :=
      ringKrullDim_quotient_le_of_ne_zero_mem hgf0 (hmono 0 r (Nat.zero_le r) hf_mem)
    cases hval : ringKrullDim (G_ring k ⧸ 𝔞 r) with
    | bot => rw [hval] at h0; exact absurd h0 (by simp)
    | coe e =>
      cases e with
      | top =>
        rw [hval] at hle
        have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((k : ℕ∞) : WithBot ℕ∞) := hle
        exact absurd (WithBot.coe_le_coe.mp htop) (by simp)
      | coe d =>
        rw [hval] at hle
        have hle' : ((d : ℕ∞) : WithBot ℕ∞) ≤ ((k : ℕ∞) : WithBot ℕ∞) := hle
        exact ⟨d, by exact_mod_cast hle', rfl⟩
  let dimOf (r : ℕ) : ℕ := if hr : r ≤ k + 1 then (hex_dim r hr).choose else 0
  have hdimOf_le : ∀ r ≤ k + 1, dimOf r ≤ k := fun r hr => by
    dsimp only [dimOf]; rw [dif_pos hr]; exact (hex_dim r hr).choose_spec.1
  have hdimOf_eq : ∀ r ≤ k + 1,
      ringKrullDim (G_ring k ⧸ 𝔞 r) = ((dimOf r : ℕ∞) : WithBot ℕ∞) := fun r hr => by
    dsimp only [dimOf]; rw [dif_pos hr]; exact (hex_dim r hr).choose_spec.2
  have hdim_anti : ∀ r ≤ k, dimOf (r + 1) ≤ dimOf r := by
    intro r hr
    have hsurj : Function.Surjective (Ideal.Quotient.factor (hmono r (r + 1) (Nat.le_succ r))) :=
      Ideal.Quotient.factor_surjective _
    have hle := ringKrullDim_le_of_surjective _ hsurj
    rw [hdimOf_eq r (by omega), hdimOf_eq (r + 1) (by omega)] at hle
    exact_mod_cast hle
  have hex_r : ∃ r ≤ k, dimOf (r + 1) = dimOf r := by
    by_contra hnone
    push_neg at hnone
    have hstep : ∀ r ≤ k + 1, dimOf r + r ≤ dimOf 0 := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hlt : dimOf (r + 1) < dimOf r :=
          lt_of_le_of_ne (hdim_anti r (by omega)) (hnone r (by omega))
        have hih := ih (by omega)
        omega
    have hfinal := hstep (k + 1) (le_refl _)
    have h0le := hdimOf_le 0 (Nat.zero_le _)
    omega
  obtain ⟨r, hrk, hdim_eq⟩ := hex_r
  let w : ℕ := dimOf r
  have hwk : w ≤ k := hdimOf_le r (by omega)
  have hdim_r : ringKrullDim (G_ring k ⧸ 𝔞 r) = ((w : ℕ∞) : WithBot ℕ∞) := hdimOf_eq r (by omega)
  have hdim_r1 : ringKrullDim (G_ring k ⧸ 𝔞 (r + 1)) = ((w : ℕ∞) : WithBot ℕ∞) := by
    rw [hdimOf_eq (r + 1) (by omega), hdim_eq]
  obtain ⟨s, hs_len⟩ := exists_ltSeries_of_ringKrullDim_eq_nat hdim_r1
  let Q0 : Ideal (G_ring k) := (s 0).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1)))
  haveI : Q0.IsPrime := Ideal.IsPrime.comap _
  have hQ0_ge : 𝔞 (r + 1) ≤ Q0 := by
    intro x hx
    change Ideal.Quotient.mk (𝔞 (r + 1)) x ∈ (s 0).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (s 0).asIdeal.zero_mem
  have hQ0_dim_ge : ((w : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (G_ring k ⧸ Q0) := by
    have hq_map : ∀ i : Fin (s.length + 1),
        Q0 ≤ (s i).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1))) := fun i =>
      Ideal.comap_mono (s.monotone (Fin.zero_le i))
    let chain : Fin (s.length + 1) → PrimeSpectrum (G_ring k ⧸ Q0) := fun i =>
      ⟨((s i).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1)))).map (Ideal.Quotient.mk Q0),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hq_map i)⟩
    have hchain_step : ∀ i : Fin s.length, chain i.castSucc < chain i.succ := by
      intro i
      change ((s i.castSucc).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1)))).map
          (Ideal.Quotient.mk Q0) <
        ((s i.succ).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1)))).map
          (Ideal.Quotient.mk Q0)
      have hlt_s : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
      refine lt_of_le_of_ne (Ideal.map_mono (Ideal.comap_mono hlt_s.le)) fun heq => hlt_s.ne ?_
      have hcomap :
          ((s i.castSucc).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1)))) =
          ((s i.succ).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1)))) := by
        have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk Q0)
          Ideal.Quotient.mk_surjective
          ((s i.castSucc).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1))))
        have h2 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk Q0)
          Ideal.Quotient.mk_surjective
          ((s i.succ).asIdeal.comap (Ideal.Quotient.mk (𝔞 (r + 1))))
        have hker : Ideal.comap (Ideal.Quotient.mk Q0) ⊥ = Q0 := Ideal.mk_ker
        rw [hker, sup_eq_left.mpr (hq_map i.castSucc)] at h1
        rw [hker, sup_eq_left.mpr (hq_map i.succ)] at h2
        rw [← h1, ← h2, heq]
      have h1 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk (𝔞 (r + 1)))
        Ideal.Quotient.mk_surjective (s i.castSucc).asIdeal
      have h2 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk (𝔞 (r + 1)))
        Ideal.Quotient.mk_surjective (s i.succ).asIdeal
      rw [← h1, ← h2, hcomap]
    let sQ : LTSeries (PrimeSpectrum (G_ring k ⧸ Q0)) := ⟨s.length, chain, hchain_step⟩
    change ((w : ℕ∞) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (G_ring k ⧸ Q0))
    have hle := Order.LTSeries.length_le_krullDim sQ
    simpa [sQ, hs_len] using hle
  obtain ⟨P, hP_min, hP_le_Q0⟩ := Ideal.exists_minimalPrimes_le hQ0_ge
  have hP_prime : P.IsPrime := hP_min.1.1
  have hP_dim : ringKrullDim (G_ring k ⧸ P) = ((w : ℕ∞) : WithBot ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [← hdim_r1]
      exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hP_min.1.2)
    · exact le_trans hQ0_dim_ge
        (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hP_le_Q0))
  refine ⟨r, w, hrk, hwk, P, hP_prime, hP_min, hP_dim, ?_⟩
  intro v μ hle_r
  let Q := P.comap (τG hk v μ : G_ring k →+* G_ring k)
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
  have hmap_eq : P = Q.map ((τG hk v μ).toRingEquiv : G_ring k →+* G_ring k) :=
    (Ideal.map_comap_of_surjective _ (τG hk v μ).surjective P).symm
  have hequiv : (G_ring k ⧸ Q) ≃+* (G_ring k ⧸ P) :=
    Ideal.quotientEquiv Q P (τG hk v μ).toRingEquiv hmap_eq
  have hQ_dim : ringKrullDim (G_ring k ⧸ Q) = ((w : ℕ∞) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv hequiv, hP_dim]
  refine ⟨⟨⟨hQ_prime, hle_r⟩, ?_⟩, hQ_dim⟩
  rintro Q' ⟨hQ'_prime, hQ'_ge⟩ hQ'_le
  by_contra hne
  have hlt : Q' < Q := lt_of_le_of_ne hQ'_le (fun h => hne (by rw [h]))
  obtain ⟨t, ht_len⟩ := exists_ltSeries_of_ringKrullDim_eq_nat hQ_dim
  have hstrict_r : ∀ (A B : Ideal (G_ring k)), 𝔞 r ≤ A → 𝔞 r ≤ B → A < B →
      A.map (Ideal.Quotient.mk (𝔞 r)) < B.map (Ideal.Quotient.mk (𝔞 r)) := by
    intro A B hA hB hAB
    refine lt_of_le_of_ne (Ideal.map_mono hAB.le) fun heq => hAB.ne ?_
    have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (𝔞 r))
      Ideal.Quotient.mk_surjective A
    have h2 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk (𝔞 r))
      Ideal.Quotient.mk_surjective B
    have hker : Ideal.comap (Ideal.Quotient.mk (𝔞 r)) ⊥ = 𝔞 r := Ideal.mk_ker
    rw [hker, sup_eq_left.mpr hA] at h1
    rw [hker, sup_eq_left.mpr hB] at h2
    rw [← h1, ← h2, heq]
  let lifted : Fin (t.length + 2) → Ideal (G_ring k) := fun i =>
    if h0 : i.1 = 0 then Q'
    else (t ⟨i.1 - 1, by omega⟩).asIdeal.comap (Ideal.Quotient.mk Q)
  have hlifted_prime : ∀ i, (lifted i).IsPrime := fun i => by
    dsimp only [lifted]
    split_ifs
    · exact hQ'_prime
    · exact Ideal.IsPrime.comap _
  have hlifted_ge : ∀ i, 𝔞 r ≤ lifted i := fun i => by
    dsimp only [lifted]
    split_ifs
    · exact hQ'_ge
    · refine le_trans hle_r fun x hx => ?_
      change Ideal.Quotient.mk Q x ∈ (t ⟨i.1 - 1, by omega⟩).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact (t ⟨i.1 - 1, by omega⟩).asIdeal.zero_mem
  have hlifted_step : ∀ i : Fin (t.length + 1), lifted i.castSucc < lifted i.succ := by
    intro i
    by_cases hi : i.1 = 0
    · dsimp only [lifted]
      have h1 : (i.castSucc : Fin (t.length + 2)).1 = 0 := by simpa using hi
      have h2 : (i.succ : Fin (t.length + 2)).1 ≠ 0 := by simp
      rw [dif_pos h1, dif_neg h2]
      refine lt_of_lt_of_le hlt fun x hx => ?_
      change Ideal.Quotient.mk Q x ∈ (t ⟨(i.succ : Fin (t.length + 2)).1 - 1, by omega⟩).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact (t ⟨(i.succ : Fin (t.length + 2)).1 - 1, by omega⟩).asIdeal.zero_mem
    · dsimp only [lifted]
      have h1 : (i.castSucc : Fin (t.length + 2)).1 ≠ 0 := by simpa using hi
      have h2 : (i.succ : Fin (t.length + 2)).1 ≠ 0 := by simp
      rw [dif_neg h1, dif_neg h2]
      have hlt_idx : (⟨(i.castSucc : Fin (t.length + 2)).1 - 1, by
            have := i.isLt; simp only [Fin.val_castSucc]; omega⟩ : Fin (t.length + 1)) <
          ⟨(i.succ : Fin (t.length + 2)).1 - 1, by
            have := i.isLt; simp only [Fin.val_succ]; omega⟩ := by
        change (i.castSucc : Fin (t.length + 2)).1 - 1 < (i.succ : Fin (t.length + 2)).1 - 1
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      have hlt_t : (t ⟨(i.castSucc : Fin (t.length + 2)).1 - 1, by omega⟩).asIdeal <
          (t ⟨(i.succ : Fin (t.length + 2)).1 - 1, by omega⟩).asIdeal :=
        t.strictMono hlt_idx
      refine lt_of_le_of_ne (Ideal.comap_mono hlt_t.le) fun heq => hlt_t.ne ?_
      have h1 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk Q)
        Ideal.Quotient.mk_surjective (t ⟨(i.castSucc : Fin (t.length + 2)).1 - 1, by omega⟩).asIdeal
      have h2 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk Q)
        Ideal.Quotient.mk_surjective (t ⟨(i.succ : Fin (t.length + 2)).1 - 1, by omega⟩).asIdeal
      rw [← h1, ← h2, heq]
  let s_r : LTSeries (PrimeSpectrum (G_ring k ⧸ 𝔞 r)) :=
    ⟨t.length + 1,
      fun i => ⟨(lifted i).map (Ideal.Quotient.mk (𝔞 r)),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hlifted_ge i)⟩,
      fun i => hstrict_r _ _ (hlifted_ge i.castSucc) (hlifted_ge i.succ) (hlifted_step i)⟩
  have hle_dim : ((t.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((w : ℕ∞) : WithBot ℕ∞) := by
    rw [← hdim_r]
    exact Order.LTSeries.length_le_krullDim s_r
  have hnat : t.length + 1 ≤ w := by exact_mod_cast hle_dim
  omega

private lemma ringKrullDim_laurent_le (A : Type*) [CommRing A] [IsNoetherianRing A] :
    ringKrullDim (Localization.Away (Polynomial.X : Polynomial A)) ≤ ringKrullDim A + 1 := by
  calc ringKrullDim (Localization.Away (Polynomial.X : Polynomial A))
      ≤ ringKrullDim (Polynomial A) :=
        ringKrullDim_le_of_isLocalization (Submonoid.powers Polynomial.X)
    _ = ringKrullDim A + 1 := Polynomial.ringKrullDim_of_isNoetherianRing

private lemma ringKrullDim_laurent_ge_of_ltSeries {A : Type*} [CommRing A] [IsDomain A]
    (s : LTSeries (PrimeSpectrum A)) :
    (((s.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
      ringKrullDim (Localization.Away (Polynomial.X : Polynomial A)) := by
  let S := Localization.Away (Polynomial.X : Polynomial A)
  let M : Submonoid (Polynomial A) := Submonoid.powers Polynomial.X
  let fC : Fin (s.length + 1) → Ideal (Polynomial A) := fun i =>
    RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (s i).asIdeal))
  let fTop : Ideal (Polynomial A) :=
    RingHom.ker ((Ideal.Quotient.mk (s (Fin.last s.length)).asIdeal).comp
      (Polynomial.evalRingHom 1))
  let P : Fin (s.length + 2) → Ideal (Polynomial A) := fun i =>
    if h : i.1 < s.length + 1 then fC ⟨i.1, h⟩ else fTop
  have hP_prime : ∀ i, (P i).IsPrime := fun i => by
    dsimp only [P]
    split_ifs with h
    · haveI : (s ⟨i.1, h⟩).asIdeal.IsPrime := (s ⟨i.1, h⟩).isPrime
      exact RingHom.ker_isPrime _
    · haveI : (s (Fin.last s.length)).asIdeal.IsPrime := (s (Fin.last s.length)).isPrime
      exact RingHom.ker_isPrime _
  have hP_disj : ∀ i, Disjoint (M : Set (Polynomial A)) (P i : Set (Polynomial A)) := fun i => by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    dsimp only [P] at hmem
    split_ifs at hmem with h
    · haveI : (s ⟨i.1, h⟩).asIdeal.IsPrime := (s ⟨i.1, h⟩).isPrime
      change Polynomial.map (Ideal.Quotient.mk (s ⟨i.1, h⟩).asIdeal) (Polynomial.X ^ n) = 0 at hmem
      rw [Polynomial.map_pow, Polynomial.map_X] at hmem
      have hne : (Polynomial.X : Polynomial (A ⧸ (s ⟨i.1, h⟩).asIdeal)) ^ n ≠ 0 :=
        pow_ne_zero n Polynomial.X_ne_zero
      exact hne hmem
    · haveI : (s (Fin.last s.length)).asIdeal.IsPrime := (s (Fin.last s.length)).isPrime
      change Ideal.Quotient.mk (s (Fin.last s.length)).asIdeal
        (Polynomial.eval 1 (Polynomial.X ^ n)) = 0 at hmem
      simp [Polynomial.eval_pow, Polynomial.eval_X] at hmem
  have hmem_fC : ∀ (j : Fin (s.length + 1)) (p : Polynomial A),
      p ∈ fC j ↔ ∀ n, p.coeff n ∈ (s j).asIdeal := fun j p => by
    change Polynomial.map (Ideal.Quotient.mk (s j).asIdeal) p = 0 ↔ _
    rw [Polynomial.ext_iff]
    simp [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  have hP_step : ∀ i : Fin (s.length + 1), P i.castSucc < P i.succ := by
    intro i
    by_cases hlast : i.1 < s.length
    · dsimp only [P]
      have h1 : (i.castSucc : Fin (s.length + 2)).1 < s.length + 1 := by simp; omega
      have h2 : (i.succ : Fin (s.length + 2)).1 < s.length + 1 := by simp; omega
      rw [dif_pos h1, dif_pos h2]
      have hlt_idx : (⟨(i.castSucc : Fin (s.length + 2)).1, h1⟩ : Fin (s.length + 1)) <
          ⟨(i.succ : Fin (s.length + 2)).1, h2⟩ := by
        change (i.castSucc : Fin (s.length + 2)).1 < (i.succ : Fin (s.length + 2)).1
        simp
      have hlt_s : (s ⟨(i.castSucc : Fin (s.length + 2)).1, h1⟩).asIdeal <
          (s ⟨(i.succ : Fin (s.length + 2)).1, h2⟩).asIdeal := s.strictMono hlt_idx
      refine lt_of_le_of_ne (fun p hp => ?_) fun heq => hlt_s.ne ?_
      · rw [hmem_fC] at hp ⊢
        exact fun n => hlt_s.le (hp n)
      · refine le_antisymm hlt_s.le fun a ha => ?_
        have hCa : Polynomial.C a ∈ fC ⟨(i.succ : Fin (s.length + 2)).1, h2⟩ := by
          rw [hmem_fC]
          intro n
          rcases n with _ | n
          · simpa using ha
          · simp
        rw [← heq, hmem_fC] at hCa
        simpa using hCa 0
    · have hi_eq : i.1 = s.length := by omega
      dsimp only [P]
      have h1 : (i.castSucc : Fin (s.length + 2)).1 < s.length + 1 := by simp; omega
      have h2 : ¬ (i.succ : Fin (s.length + 2)).1 < s.length + 1 := by simp; omega
      rw [dif_pos h1, dif_neg h2]
      have hidx_eq : (⟨(i.castSucc : Fin (s.length + 2)).1, h1⟩ : Fin (s.length + 1)) =
          Fin.last s.length := by ext; simp [hi_eq]
      rw [hidx_eq]
      refine lt_of_le_of_ne (fun p hp => ?_) fun heq => ?_
      · rw [hmem_fC] at hp
        change Ideal.Quotient.mk (s (Fin.last s.length)).asIdeal (Polynomial.eval 1 p) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Polynomial.eval_eq_sum_range]
        refine (s (Fin.last s.length)).asIdeal.sum_mem fun n _ => ?_
        simpa using hp n
      · have hX1 : Polynomial.X - 1 ∈ fTop := by
          change Ideal.Quotient.mk (s (Fin.last s.length)).asIdeal
            (Polynomial.eval 1 (Polynomial.X - 1)) = 0
          simp
        rw [← heq, hmem_fC] at hX1
        have h1mem : (1 : A) ∈ (s (Fin.last s.length)).asIdeal := by
          have h1 := hX1 1
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_one,
            if_neg (by norm_num : (1 : ℕ) ≠ 0), sub_zero] at h1
          exact h1
        exact (s (Fin.last s.length)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  let Q : Fin (s.length + 2) → PrimeSpectrum S := fun i =>
    ⟨(P i).map (algebraMap (Polynomial A) S),
      IsLocalization.isPrime_of_isPrime_disjoint M S (P i) (hP_prime i) (hP_disj i)⟩
  have hcomap_map : ∀ i, ((P i).map (algebraMap (Polynomial A) S)).comap (algebraMap (Polynomial A) S) = P i := by
    intro i
    refine le_antisymm ?_ Ideal.le_comap_map
    intro x hx
    change algebraMap (Polynomial A) S x ∈ (P i).map (algebraMap (Polynomial A) S) at hx
    have hex : ∀ z ∈ (P i).map (algebraMap (Polynomial A) S),
        ∃ (m : M) (b : Polynomial A), b ∈ P i ∧ z * algebraMap (Polynomial A) S m.1 = algebraMap (Polynomial A) S b := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨b, hb, rfl⟩
        exact ⟨⟨1, M.one_mem⟩, b, hb, by simp⟩
      · exact ⟨⟨1, M.one_mem⟩, 0, (P i).zero_mem, by simp⟩
      · rintro z₁ z₂ _ _ ⟨m₁, b₁, hb₁, h₁⟩ ⟨m₂, b₂, hb₂, h₂⟩
        refine ⟨m₁ * m₂, b₁ * m₂.1 + b₂ * m₁.1,
          (P i).add_mem ((P i).mul_mem_right _ hb₁) ((P i).mul_mem_right _ hb₂), ?_⟩
        simp only [Submonoid.coe_mul, map_mul, map_add, add_mul]
        calc z₁ * (algebraMap (Polynomial A) S m₁.1 * algebraMap (Polynomial A) S m₂.1) +
              z₂ * (algebraMap (Polynomial A) S m₁.1 * algebraMap (Polynomial A) S m₂.1)
            = (z₁ * algebraMap (Polynomial A) S m₁.1) * algebraMap (Polynomial A) S m₂.1 +
              (z₂ * algebraMap (Polynomial A) S m₂.1) * algebraMap (Polynomial A) S m₁.1 := by ring
          _ = algebraMap (Polynomial A) S b₁ * algebraMap (Polynomial A) S m₂.1 +
              algebraMap (Polynomial A) S b₂ * algebraMap (Polynomial A) S m₁.1 := by rw [h₁, h₂]
      · rintro s z _ ⟨m₁, b₁, hb₁, h₁⟩
        obtain ⟨⟨r', m'⟩, hsm⟩ := IsLocalization.surj M s
        refine ⟨m' * m₁, r' * b₁, (P i).mul_mem_left _ hb₁, ?_⟩
        change (s * z) * algebraMap (Polynomial A) S (m'.1 * m₁.1) = algebraMap (Polynomial A) S (r' * b₁)
        rw [map_mul, map_mul]
        calc s * z * (algebraMap (Polynomial A) S m'.1 * algebraMap (Polynomial A) S m₁.1)
            = (s * algebraMap (Polynomial A) S m'.1) * (z * algebraMap (Polynomial A) S m₁.1) := by ring
          _ = algebraMap (Polynomial A) S r' * algebraMap (Polynomial A) S b₁ := by rw [hsm, h₁]
    obtain ⟨m, b, hb, hbm⟩ := hex _ hx
    have hinj : Function.Injective (algebraMap (Polynomial A) S) :=
      IsLocalization.injective (M := M) S (fun z hz => by
        change ∃ n : ℕ, Polynomial.X ^ n = z at hz
        rcases hz with ⟨n, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero))
    have hmul : x * m.1 = b := hinj (by rw [map_mul]; exact hbm)
    have hmx : m.1 * x ∈ P i := by rw [mul_comm, hmul]; exact hb
    rcases (hP_prime i).mem_or_mem hmx with hmP | hxP
    · exact absurd hmP (Set.disjoint_left.mp (hP_disj i) m.2)
    · exact hxP
  have hQ_step : ∀ i : Fin (s.length + 1), Q i.castSucc < Q i.succ := fun i => by
    change (P i.castSucc).map (algebraMap (Polynomial A) S) <
      (P i.succ).map (algebraMap (Polynomial A) S)
    refine lt_of_le_of_ne (Ideal.map_mono (hP_step i).le) fun heq => (hP_step i).ne ?_
    rw [← hcomap_map i.castSucc, ← hcomap_map i.succ, heq]
  let sS : LTSeries (PrimeSpectrum S) := ⟨s.length + 1, Q, hQ_step⟩
  change (((s.length + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum S)
  exact Order.LTSeries.length_le_krullDim sS

private lemma ringKrullDim_of_laurent_eq_nat {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {w : ℕ}
    (h : ringKrullDim (Localization.Away (Polynomial.X : Polynomial A)) = ((w : ℕ∞) : WithBot ℕ∞)) :
    1 ≤ w ∧ ringKrullDim A = (((w - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have hw1 : 1 ≤ w := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    let s0 : LTSeries (PrimeSpectrum A) := ⟨0, fun _ => ⟨m, hm.isPrime⟩, fun i => i.elim0⟩
    have h1 := ringKrullDim_laurent_ge_of_ltSeries s0
    rw [h] at h1
    exact_mod_cast h1
  refine ⟨hw1, le_antisymm ?_ ?_⟩
  · change Order.krullDim (PrimeSpectrum A) ≤ _
    refine iSup_le fun s => ?_
    have hle := ringKrullDim_laurent_ge_of_ltSeries s
    rw [h] at hle
    have hnat : s.length + 1 ≤ w := by exact_mod_cast hle
    have hnat' : s.length ≤ w - 1 := by omega
    exact_mod_cast hnat'
  · have hle := ringKrullDim_laurent_le A
    rw [h] at hle
    cases hval : ringKrullDim A with
    | bot =>
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim A := ringKrullDim_nonneg_of_nontrivial
      rw [hval] at h0; exact absurd h0 (by simp)
    | coe e =>
      cases e with
      | top => simp
      | coe d =>
        rw [hval] at hle
        have hle' : ((w : ℕ∞) : WithBot ℕ∞) ≤ (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
          simpa using hle
        have hnat : w ≤ d + 1 := by exact_mod_cast hle'
        have hnat' : w - 1 ≤ d := by omega
        exact_mod_cast hnat'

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

private noncomputable def toAway {R : Type*} [CommRing R] (x : R) : R →+* Localization.Away x :=
  algebraMap R (Localization.Away x)

private lemma ringKrullDim_quotient_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (e : R ≃+* S) :
    ringKrullDim (R ⧸ I) = ringKrullDim (S ⧸ I.map e.toRingHom) :=
  ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I (I.map e.toRingHom) e rfl)

/-- Quotient of `G_ring k` by a vertical ideal `J.map embYU_G` is isomorphic to
`(ℂ[u, y] ⧸ J)[X, X⁻¹]`. -/
private noncomputable def G_ring_quot_map_embYU_equiv {k : ℕ} (hk : 2 ≤ k)
    (J : Ideal (MvPolynomial (Fin k) ℂ)) :
    (G_ring k ⧸ J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) ≃+*
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)) := by
  let fwdP : P_ring k →+* Polynomial (MvPolynomial (Fin k) ℂ ⧸ J) :=
    (Polynomial.mapRingHom (Ideal.Quotient.mk J)).comp (MvPolynomial.finSuccEquiv ℂ k).toRingHom
  have hfwdP_X : fwdP (X_var k) = Polynomial.X := by
    change Polynomial.map (Ideal.Quotient.mk J) (MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.X 0)) = _
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have hfwdP_embYU : ∀ q : MvPolynomial (Fin k) ℂ,
      fwdP (embYU hk q) = Polynomial.C (Ideal.Quotient.mk J q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have hemb : embYU hk (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes _ a
      change Polynomial.map (Ideal.Quotient.mk J) (MvPolynomial.finSuccEquiv ℂ k (embYU hk (MvPolynomial.C a))) = _
      rw [hemb]
      have hC : MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) :=
        AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℂ k) a
      rw [hC, Polynomial.map_C]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, Polynomial.C_mul]
      congr 1
      change Polynomial.map (Ideal.Quotient.mk J)
        (MvPolynomial.finSuccEquiv ℂ k (embYU hk (MvPolynomial.X i))) = _
      unfold embYU
      rw [MvPolynomial.aeval_X]
      by_cases h0 : i.1 = 0
      · rw [dif_pos h0]
        have hi : uIdx hk = i.succ := by ext; simp [uIdx, h0]
        rw [hi, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
      · rw [dif_neg h0]
        have hi : yIdx hk ⟨i.1 - 1, by omega⟩ = i.succ := by ext; simp [yIdx]; omega
        rw [hi, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  let toL : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J) →+*
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)) :=
    toAway (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J))
  let fwdG : G_ring k →+* Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)) :=
    IsLocalization.lift (M := Submonoid.powers (X_var k)) (g := toL.comp fwdP) (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [map_pow, RingHom.comp_apply, hfwdP_X]
      exact (IsLocalization.map_units
        (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)))
        ⟨Polynomial.X, Submonoid.mem_powers _⟩).pow n)
  have hfwdG_toG : ∀ p : P_ring k, fwdG (toG k p) = toL (fwdP p) :=
    fun p => IsLocalization.lift_eq _ p
  let fwd : (G_ring k ⧸ J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) →+*
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)) :=
    Ideal.Quotient.lift (J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) fwdG (by
      intro g hg
      change g ∈ RingHom.ker fwdG
      have hle : J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) ≤ RingHom.ker fwdG := by
        rw [Ideal.map_le_iff_le_comap]
        intro q hq
        change fwdG (toG k (embYU hk q)) = 0
        rw [hfwdG_toG, hfwdP_embYU, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero, map_zero]
      exact hle hg)
  let mkQ : G_ring k →+* G_ring k ⧸ J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) :=
    Ideal.Quotient.mk _
  let bwdA : (MvPolynomial (Fin k) ℂ ⧸ J) →+*
      G_ring k ⧸ J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) :=
    Ideal.Quotient.lift J (mkQ.comp (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) (fun q hq => by
      change mkQ (embYU_G hk q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hq)
  let bwdPoly : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J) →+*
      G_ring k ⧸ J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) :=
    Polynomial.eval₂RingHom bwdA (mkQ (toG k (X_var k)))
  let bwd : Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)) →+*
      G_ring k ⧸ J.map (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) :=
    IsLocalization.lift (M := Submonoid.powers (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)))
      (g := bwdPoly) (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [map_pow]
      have hX : bwdPoly Polynomial.X = mkQ (toG k (X_var k)) := Polynomial.eval₂_X _ _
      rw [hX]
      have hu : IsUnit (toG k (X_var k)) :=
        IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers _⟩
      exact (hu.map mkQ).pow n)
  have hbwd_alg : ∀ p : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J), bwd (toL p) = bwdPoly p :=
    fun p => IsLocalization.lift_eq _ p
  refine ringEquivOfHomInv fwd bwd ?_ ?_
  · refine IsLocalization.ringHom_ext
      (Submonoid.powers (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J))) ?_
    refine Polynomial.ringHom_ext' ?_ ?_
    · refine Ideal.Quotient.ringHom_ext ?_
      refine RingHom.ext fun q => ?_
      change fwd (bwd (toL (Polynomial.C (Ideal.Quotient.mk J q)))) =
        toL (Polynomial.C (Ideal.Quotient.mk J q))
      rw [hbwd_alg]
      dsimp only [bwdPoly]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change fwdG (toG k (embYU hk q)) = _
      rw [hfwdG_toG, hfwdP_embYU]
    · change fwd (bwd (toL Polynomial.X)) = toL Polynomial.X
      rw [hbwd_alg]
      dsimp only [bwdPoly]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change fwdG (toG k (X_var k)) = _
      rw [hfwdG_toG, hfwdP_X]
  · refine Ideal.Quotient.ringHom_ext ?_
    refine IsLocalization.ringHom_ext (Submonoid.powers (X_var k)) ?_
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      change bwd (fwd (mkQ (toG k (MvPolynomial.C a)))) = mkQ (toG k (MvPolynomial.C a))
      change bwd (fwdG (toG k (MvPolynomial.C a))) = _
      rw [hfwdG_toG]
      have heq : fwdP (MvPolynomial.C a) = Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.C a)) := by
        simpa [AlgHom.commutes] using hfwdP_embYU (MvPolynomial.C a)
      rw [heq, hbwd_alg]
      dsimp only [bwdPoly]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change mkQ (toG k (embYU hk (MvPolynomial.C a))) = _
      unfold embYU
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      change bwd (fwd (mkQ (toG k (MvPolynomial.X i)))) = mkQ (toG k (MvPolynomial.X i))
      change bwd (fwdG (toG k (MvPolynomial.X i))) = _
      rw [hfwdG_toG]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have hx : MvPolynomial.X (0 : Fin (k + 1)) = X_var k := rfl
        rw [hx, hfwdP_X, hbwd_alg]
        change bwdPoly Polynomial.X = mkQ (toG k (X_var k))
        exact Polynomial.eval₂_X _ _
      · have hemb : embYU hk (MvPolynomial.X j) = MvPolynomial.X j.succ := by
          unfold embYU
          rw [MvPolynomial.aeval_X]
          by_cases h0 : j.1 = 0
          · rw [dif_pos h0]; congr 1; ext; simp [uIdx, h0]
          · rw [dif_neg h0]; congr 1; ext; simp [yIdx]; omega
        rw [← hemb, hfwdP_embYU, hbwd_alg]
        dsimp only [bwdPoly]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl

private lemma G_ring_quot_map_embYU_equiv_apply_embYU {k : ℕ} (hk : 2 ≤ k)
    (J : Ideal (MvPolynomial (Fin k) ℂ)) (q : MvPolynomial (Fin k) ℂ) :
    G_ring_quot_map_embYU_equiv hk J (Ideal.Quotient.mk _ (embYU_G hk q)) =
      toAway (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J))
        (Polynomial.C (Ideal.Quotient.mk J q)) := by
  apply (G_ring_quot_map_embYU_equiv hk J).symm.injective
  rw [(G_ring_quot_map_embYU_equiv hk J).symm_apply_apply]
  symm
  dsimp only [G_ring_quot_map_embYU_equiv, ringEquivOfHomInv, toAway]
  change IsLocalization.lift _
      (algebraMap (Polynomial (MvPolynomial (Fin k) ℂ ⧸ J))
        (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J)))
        (Polynomial.C (Ideal.Quotient.mk J q))) = _
  rw [IsLocalization.lift_eq]
  change Polynomial.eval₂ _ _ (Polynomial.C (Ideal.Quotient.mk J q)) = _
  rw [Polynomial.eval₂_C]
  rfl

/-- Quotient of `ℂ[u, y]` by `J.map embY_to_YU` is isomorphic to `(ℂ[y] ⧸ J)[u]`. -/
private noncomputable def YU_quot_map_embY_equiv {k : ℕ} (hk : 2 ≤ k)
    (J : Ideal (MvPolynomial (Fin (k - 1)) ℂ)) :
    (MvPolynomial (Fin k) ℂ ⧸ J.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)) ≃+*
      Polynomial (MvPolynomial (Fin (k - 1)) ℂ ⧸ J) := by
  let fwdS : MvPolynomial (Fin k) ℂ →+* Polynomial (MvPolynomial (Fin (k - 1)) ℂ ⧸ J) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp ((Ideal.Quotient.mk J).comp MvPolynomial.C)) fun i =>
      if h0 : i.1 = 0 then Polynomial.X
      else Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X ⟨i.1 - 1, by omega⟩))
  have hfwdS_emb : ∀ q : MvPolynomial (Fin (k - 1)) ℂ,
      fwdS (embY_to_YU hk q) = Polynomial.C (Ideal.Quotient.mk J q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have hC : embY_to_YU hk (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes _ a
      rw [hC]
      exact MvPolynomial.eval₂_C _ _ a
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p r hp =>
      rw [map_mul, map_mul, hp, map_mul, Polynomial.C_mul]
      congr 1
      unfold embY_to_YU
      rw [MvPolynomial.aeval_X]
      dsimp only [fwdS]
      rw [MvPolynomial.eval₂Hom_X']
      have hne : (⟨r.1 + 1, by omega⟩ : Fin k).1 ≠ 0 := by dsimp; omega
      rw [dif_neg hne]
      congr 3
  let fwd : (MvPolynomial (Fin k) ℂ ⧸
      J.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)) →+*
      Polynomial (MvPolynomial (Fin (k - 1)) ℂ ⧸ J) :=
    Ideal.Quotient.lift _ fwdS (fun p hp => by
      change p ∈ RingHom.ker fwdS
      have hle : J.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ) ≤
          RingHom.ker fwdS := by
        rw [Ideal.map_le_iff_le_comap]
        intro q hq
        change fwdS (embY_to_YU hk q) = 0
        rw [hfwdS_emb, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
      exact hle hp)
  let mkQ := Ideal.Quotient.mk (J.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ))
  let bwdA : (MvPolynomial (Fin (k - 1)) ℂ ⧸ J) →+* MvPolynomial (Fin k) ℂ ⧸
      J.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ) :=
    Ideal.Quotient.lift J (mkQ.comp (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ))
      (fun q hq => by
        change mkQ (embY_to_YU hk q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hq)
  let bwd : Polynomial (MvPolynomial (Fin (k - 1)) ℂ ⧸ J) →+* MvPolynomial (Fin k) ℂ ⧸
      J.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ) :=
    Polynomial.eval₂RingHom bwdA (mkQ (MvPolynomial.X ⟨0, by omega⟩))
  refine RingEquiv.mk ⟨fwd, bwd, ?_, ?_⟩ fwd.map_mul fwd.map_add
  · have hbf : bwd.comp fwd = RingHom.id _ := by
      refine Ideal.Quotient.ringHom_ext ?_
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro a
        change bwd (fwdS (MvPolynomial.C a)) = mkQ (MvPolynomial.C a)
        have hC : fwdS (MvPolynomial.C a) = Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.C a)) :=
          MvPolynomial.eval₂Hom_C _ _ a
        rw [hC]
        dsimp only [bwd]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change mkQ (embY_to_YU hk (MvPolynomial.C a)) = _
        unfold embY_to_YU
        rw [MvPolynomial.aeval_C]
        rfl
      · intro i
        change bwd (fwdS (MvPolynomial.X i)) = mkQ (MvPolynomial.X i)
        by_cases h0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi]
          have hX : fwdS (MvPolynomial.X ⟨0, by omega⟩) = Polynomial.X := by
            dsimp only [fwdS]; rw [MvPolynomial.eval₂Hom_X', dif_pos rfl]
          rw [hX]
          exact Polynomial.eval₂_X _ _
        · have hX : fwdS (MvPolynomial.X i) =
              Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X ⟨i.1 - 1, by omega⟩)) := by
            dsimp only [fwdS]; rw [MvPolynomial.eval₂Hom_X', dif_neg h0]
          rw [hX]
          dsimp only [bwd]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change mkQ (embY_to_YU hk (MvPolynomial.X ⟨i.1 - 1, by omega⟩)) = _
          congr 1
          unfold embY_to_YU
          rw [MvPolynomial.aeval_X]
          congr 1; ext; dsimp; omega
    exact fun x => congrArg (fun f : _ →+* _ => f x) hbf
  · have hfb : fwd.comp bwd = RingHom.id _ := by
      refine Polynomial.ringHom_ext' ?_ ?_
      · refine Ideal.Quotient.ringHom_ext ?_
        refine RingHom.ext fun q => ?_
        change fwd (bwd (Polynomial.C (Ideal.Quotient.mk J q))) = Polynomial.C (Ideal.Quotient.mk J q)
        dsimp only [bwd]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change fwdS (embY_to_YU hk q) = _
        exact hfwdS_emb q
      · change fwd (bwd Polynomial.X) = Polynomial.X
        have hX : bwd Polynomial.X = mkQ (MvPolynomial.X ⟨0, by omega⟩) := Polynomial.eval₂_X _ _
        rw [hX]
        change fwdS (MvPolynomial.X ⟨0, by omega⟩) = Polynomial.X
        dsimp only [fwdS]; rw [MvPolynomial.eval₂Hom_X', dif_pos rfl]
    exact fun y => congrArg (fun f : _ →+* _ => f y) hfb

/-- Finite-difference lemma for `Polynomial A` over any `ℂ`-algebra `A`:
any ideal invariant under `X ↦ X + 1` is extended from `A`. -/
private lemma ideal_shift_invariant_eq_map {A : Type*} [CommRing A] [Algebra ℂ A]
    (J : Ideal (Polynomial A))
    (hshift : ∀ p ∈ J, p.comp (Polynomial.X + 1) ∈ J) :
    J = (J.comap Polynomial.C).map Polynomial.C := by
  nontriviality A
  refine le_antisymm ?_ Ideal.map_comap_le
  have haux : ∀ n : ℕ, ∀ p : Polynomial A, p.natDegree ≤ n → p ∈ J →
      p ∈ (J.comap Polynomial.C).map Polynomial.C := by
    intro n
    induction n with
    | zero =>
      intro p hdeg hp
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hp ⊢
      exact Ideal.mem_map_of_mem Polynomial.C hp
    | succ n ih =>
      intro p hdeg hp
      rcases lt_or_eq_of_le hdeg with hlt | heq
      · exact ih p (Nat.lt_succ_iff.mp hlt) hp
      · let Δp : Polynomial A := p.comp (Polynomial.X + 1) - p
        have hΔ_mem : Δp ∈ J := J.sub_mem (hshift p hp) hp
        have hX1_comp : ∀ m : ℕ,
            ((Polynomial.X : Polynomial A) ^ m).comp (Polynomial.X + 1) =
              (Polynomial.X + 1) ^ m := by
          intro m; simp [Polynomial.pow_comp]
        have hcoeff_X1_self : ∀ k : ℕ, ((Polynomial.X + 1 : Polynomial A) ^ k).coeff k = 1 := by
          intro k
          have hX1C : (Polynomial.X + 1 : Polynomial A) = Polynomial.X + Polynomial.C 1 := by simp
          rw [hX1C]
          have hm1 : (Polynomial.X + Polynomial.C (1 : A)).Monic := Polynomial.monic_X_add_C 1
          have hmp := hm1.pow k
          have hnd : ((Polynomial.X + Polynomial.C (1 : A)) ^ k).natDegree = k := by
            rw [hm1.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          have hlc : ((Polynomial.X + Polynomial.C (1 : A)) ^ k).coeff
              ((Polynomial.X + Polynomial.C (1 : A)) ^ k).natDegree = 1 := hmp.leadingCoeff
          rwa [hnd] at hlc
        have hdeg_X1_pow : ∀ k : ℕ, ((Polynomial.X + 1 : Polynomial A) ^ k).natDegree ≤ k := by
          intro k
          have hX1C : (Polynomial.X + 1 : Polynomial A) = Polynomial.X + Polynomial.C 1 := by simp
          rw [hX1C]
          calc ((Polynomial.X + Polynomial.C (1 : A)) ^ k).natDegree
              ≤ k * (Polynomial.X + Polynomial.C (1 : A)).natDegree := Polynomial.natDegree_pow_le
            _ = k := by rw [Polynomial.natDegree_X_add_C, mul_one]
        have hcoeff_finset_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial A) (m : ℕ),
            (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := fun s f m =>
          map_sum (Polynomial.lcoeff A m) f s
        have hcoeff_Δ : ∀ m : ℕ, m ≥ n + 1 → Δp.coeff m = 0 := by
          intro m hm
          dsimp only [Δp]
          rw [Polynomial.coeff_sub]
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, heq]
          rw [Polynomial.sum_comp]
          simp only [Polynomial.mul_comp, Polynomial.C_comp, hX1_comp]
          rw [hcoeff_finset_sum (Finset.range (n + 1 + 1)) _ m,
            hcoeff_finset_sum (Finset.range (n + 1 + 1)) _ m,
            Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)]
          have h1 : ∀ j ∈ Finset.range (n + 1),
              (Polynomial.C (p.coeff j) * (Polynomial.X + 1) ^ j).coeff m = 0 := by
            intro j hj
            rw [Finset.mem_range] at hj
            rw [Polynomial.coeff_C_mul]
            have hlt : ((Polynomial.X + 1 : Polynomial A) ^ j).natDegree < m :=
              lt_of_le_of_lt (hdeg_X1_pow j) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
          have h2 : ∀ j ∈ Finset.range (n + 1),
              (Polynomial.C (p.coeff j) * Polynomial.X ^ j).coeff m = 0 := by
            intro j hj
            rw [Finset.mem_range] at hj
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2, zero_add, zero_add]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases hmeq : m = n + 1
          · subst hmeq
            rw [if_pos rfl, hcoeff_X1_self, mul_one, sub_self]
          · rw [if_neg hmeq]
            have hlt : ((Polynomial.X + 1 : Polynomial A) ^ (n + 1)).natDegree < m :=
              lt_of_le_of_lt (hdeg_X1_pow (n + 1)) (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
        have hΔ_deg : Δp.natDegree ≤ n := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          exact hcoeff_Δ m (by omega)
        have hΔ_in_map : Δp ∈ (J.comap Polynomial.C).map Polynomial.C := ih Δp hΔ_deg hΔ_mem
        have hcoeff_mem : ∀ q ∈ (J.comap Polynomial.C).map Polynomial.C, ∀ m : ℕ,
            q.coeff m ∈ J.comap Polynomial.C := by
          intro q hq
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
          · rintro _ ⟨a, ha, rfl⟩ m
            rcases m with _ | m
            · simpa using ha
            · simp
          · intro m; simp
          · intro x y _ _ hx hy m; rw [Polynomial.coeff_add]; exact (J.comap Polynomial.C).add_mem (hx m) (hy m)
          · intro r x _ hx m
            change (r * x).coeff m ∈ J.comap Polynomial.C
            rw [Polynomial.coeff_mul]
            refine (J.comap Polynomial.C).sum_mem fun ab _ => ?_
            exact (J.comap Polynomial.C).mul_mem_left _ (hx ab.2)
        have hΔ_n : Δp.coeff n ∈ J.comap Polynomial.C := hcoeff_mem Δp hΔ_in_map n
        have hΔ_n_eq : Δp.coeff n = ((n + 1 : ℕ) : A) * p.coeff (n + 1) := by
          dsimp only [Δp]
          rw [Polynomial.coeff_sub]
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, heq]
          rw [Polynomial.sum_comp]
          simp only [Polynomial.mul_comp, Polynomial.C_comp, hX1_comp]
          rw [hcoeff_finset_sum (Finset.range (n + 1 + 1)) _ n,
            hcoeff_finset_sum (Finset.range (n + 1 + 1)) _ n,
            Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)]
          have hlow : ∑ x ∈ Finset.range (n + 1),
              (Polynomial.C (p.coeff x) * (Polynomial.X + 1) ^ x).coeff n =
              p.coeff n := by
            rw [Finset.sum_range_succ]
            have h1 : ∀ j ∈ Finset.range n,
                (Polynomial.C (p.coeff j) * (Polynomial.X + 1) ^ j).coeff n = 0 := by
              intro j hj
              rw [Finset.mem_range] at hj
              rw [Polynomial.coeff_C_mul]
              have hlt : ((Polynomial.X + 1 : Polynomial A) ^ j).natDegree < n :=
                lt_of_le_of_lt (hdeg_X1_pow j) (by omega)
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
            rw [Finset.sum_eq_zero h1, zero_add, Polynomial.coeff_C_mul, hcoeff_X1_self, mul_one]
          have hlow2 : ∑ x ∈ Finset.range (n + 1),
              (Polynomial.C (p.coeff x) * Polynomial.X ^ x).coeff n = p.coeff n := by
            rw [Finset.sum_range_succ]
            have h1 : ∀ j ∈ Finset.range n,
                (Polynomial.C (p.coeff j) * Polynomial.X ^ j).coeff n = 0 := by
              intro j hj
              rw [Finset.mem_range] at hj
              rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
            rw [Finset.sum_eq_zero h1, zero_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          rw [hlow, hlow2, Polynomial.coeff_C_mul_X_pow, if_neg (by omega), add_zero]
          rw [Polynomial.coeff_C_mul]
          have hbin : ((Polynomial.X + 1 : Polynomial A) ^ (n + 1)).coeff n = ((n + 1 : ℕ) : A) := by
            rw [add_pow, hcoeff_finset_sum (Finset.range (n + 1 + 1)) _ n, Finset.sum_eq_single n]
            · simp only [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow,
                ↓reduceIte, one_mul, Nat.choose_succ_self_right]
            · intro b _ hb
              simp only [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow,
                hb.symm, ↓reduceIte, zero_mul]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rw [hbin]
          ring
        rw [hΔ_n_eq] at hΔ_n
        have hlead : p.coeff (n + 1) ∈ J.comap Polynomial.C := by
          have hinv : algebraMap ℂ A (((n + 1 : ℕ) : ℂ)⁻¹) * (((n + 1 : ℕ) : A) * p.coeff (n + 1)) =
              p.coeff (n + 1) := by
            rw [← mul_assoc]
            have hcast : (((n + 1 : ℕ) : A)) = algebraMap ℂ A ((n + 1 : ℕ) : ℂ) := by simp
            rw [hcast, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]
          rw [← hinv]
          exact (J.comap Polynomial.C).mul_mem_left _ hΔ_n
        let p_rem : Polynomial A := p - Polynomial.C (p.coeff (n + 1)) * Polynomial.X ^ (n + 1)
        have hp_rem_mem : p_rem ∈ J :=
          J.sub_mem hp (J.mul_mem_right _ hlead)
        have hp_rem_deg : p_rem.natDegree ≤ n := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          dsimp only [p_rem]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
          by_cases hmeq : m = n + 1
          · subst hmeq; simp
          · rw [if_neg hmeq, sub_zero]
            have hlt : p.natDegree < m := by omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        have hp_rem_map : p_rem ∈ (J.comap Polynomial.C).map Polynomial.C :=
          ih p_rem hp_rem_deg hp_rem_mem
        have hsplit : p = p_rem + Polynomial.C (p.coeff (n + 1)) * Polynomial.X ^ (n + 1) := by
          dsimp only [p_rem]; ring
        rw [hsplit]
        exact ((J.comap Polynomial.C).map Polynomial.C).add_mem hp_rem_map
          (((J.comap Polynomial.C).map Polynomial.C).mul_mem_right _
            (Ideal.mem_map_of_mem Polynomial.C hlead))
  intro p hp
  exact haux p.natDegree p le_rfl hp

/-- Iterated finite-difference lemma for `MvPolynomial (Fin d) A` over any `ℂ`-algebra `A`. -/
private lemma ideal_mv_shift_invariant_eq_map {A : Type*} [CommRing A] [Algebra ℂ A] (d : ℕ) :
    ∀ (J : Ideal (MvPolynomial (Fin d) A)),
      (∀ i : Fin d, ∀ p ∈ J,
        MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) A) i
          (MvPolynomial.X i + 1)) p ∈ J) →
      J = (J.comap MvPolynomial.C).map MvPolynomial.C := by
  induction d with
  | zero =>
    intro J _
    refine le_antisymm ?_ Ideal.map_comap_le
    intro p hp
    have hpeq : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.eq_C_of_isEmpty p
    rw [hpeq] at hp ⊢
    exact Ideal.mem_map_of_mem MvPolynomial.C hp
  | succ d ih =>
    intro J hshift
    let e := MvPolynomial.finSuccEquiv A d
    let J' : Ideal (Polynomial (MvPolynomial (Fin d) A)) := J.map e.toRingHom
    have hshift0 : ∀ q ∈ J', q.comp (Polynomial.X + 1) ∈ J' := by
      intro q hq
      have hp : e.symm q ∈ J := by
        have hmem := Ideal.mem_map_of_mem e.symm.toRingHom hq
        rw [Ideal.map_map] at hmem
        have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => e.symm_apply_apply x
        rw [hcomp, Ideal.map_id] at hmem
        exact hmem
      have hsh := hshift 0 (e.symm q) hp
      have heq : q.comp (Polynomial.X + 1) =
          e (MvPolynomial.aeval (Function.update MvPolynomial.X (0 : Fin (d + 1))
            (MvPolynomial.X 0 + 1)) (e.symm q)) := by
        let f1 : MvPolynomial (Fin (d + 1)) A →ₐ[A] Polynomial (MvPolynomial (Fin d) A) :=
          (Polynomial.aeval (Polynomial.X + 1 : Polynomial (MvPolynomial (Fin d) A))).restrictScalars A
            |>.comp e.toAlgHom
        let f2 : MvPolynomial (Fin (d + 1)) A →ₐ[A] Polynomial (MvPolynomial (Fin d) A) :=
          e.toAlgHom.comp (MvPolynomial.aeval
            (Function.update MvPolynomial.X (0 : Fin (d + 1)) (MvPolynomial.X 0 + 1)))
        have hf12 : f1 = f2 := by
          refine MvPolynomial.algHom_ext fun i => ?_
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · dsimp only [f1, f2, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
              AlgEquiv.coe_toAlgHom]
            rw [MvPolynomial.aeval_X, Function.update_self, map_add, map_one,
              MvPolynomial.finSuccEquiv_X_zero, Polynomial.aeval_X]
          · dsimp only [f1, f2, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
              AlgEquiv.coe_toAlgHom]
            rw [MvPolynomial.aeval_X, Function.update_of_ne (Fin.succ_ne_zero j),
              MvPolynomial.finSuccEquiv_X_succ, Polynomial.aeval_C]
            rfl
        have hval := congrArg (fun f => f (e.symm q)) hf12
        dsimp only [f1, f2, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          AlgEquiv.coe_toAlgHom] at hval
        rw [e.apply_symm_apply] at hval
        have haeval : Polynomial.aeval (Polynomial.X + 1 : Polynomial (MvPolynomial (Fin d) A)) q =
            q.comp (Polynomial.X + 1) := by
          rw [Polynomial.aeval_def, Polynomial.comp]
          rfl
        rw [← haeval, hval]
      rw [heq]
      exact Ideal.mem_map_of_mem e.toRingHom hsh
    have hJ'_eq := ideal_shift_invariant_eq_map J' hshift0
    let J0 : Ideal (MvPolynomial (Fin d) A) := J'.comap Polynomial.C
    have hshift_tail : ∀ j : Fin d, ∀ p ∈ J0,
        MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) A) j
          (MvPolynomial.X j + 1)) p ∈ J0 := by
      intro j p hp
      change Polynomial.C (MvPolynomial.aeval _ p) ∈ J'
      have hCp : Polynomial.C p ∈ J' := hp
      have he_mem : e.symm (Polynomial.C p) ∈ J := by
        have hmem := Ideal.mem_map_of_mem e.symm.toRingHom hCp
        rw [Ideal.map_map] at hmem
        have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => e.symm_apply_apply x
        rw [hcomp, Ideal.map_id] at hmem
        exact hmem
      have hsh := hshift j.succ (e.symm (Polynomial.C p)) he_mem
      have heq : Polynomial.C (MvPolynomial.aeval (Function.update MvPolynomial.X j
          (MvPolynomial.X j + 1)) p) =
          e (MvPolynomial.aeval (Function.update MvPolynomial.X j.succ
            (MvPolynomial.X j.succ + 1)) (e.symm (Polynomial.C p))) := by
        let emb : MvPolynomial (Fin d) A →ₐ[A] MvPolynomial (Fin (d + 1)) A :=
          MvPolynomial.aeval fun i : Fin d => MvPolynomial.X i.succ
        have hemb_eq : ∀ q : MvPolynomial (Fin d) A, emb q = e.symm (Polynomial.C q) := by
          intro q
          apply e.injective
          rw [e.apply_symm_apply]
          induction q using MvPolynomial.induction_on with
          | C a =>
            have h1 : emb (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes emb a
            rw [h1]
            exact AlgEquiv.commutes e a
          | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | mul_X p₁ i h₁ =>
            rw [map_mul, map_mul, h₁, map_mul]
            congr 1
            dsimp only [emb, e]; rw [MvPolynomial.aeval_X, MvPolynomial.finSuccEquiv_X_succ]
        rw [← hemb_eq p]
        let g1 : MvPolynomial (Fin d) A →+* Polynomial (MvPolynomial (Fin d) A) :=
          Polynomial.C.comp (MvPolynomial.aeval (Function.update MvPolynomial.X j (MvPolynomial.X j + 1))).toRingHom
        let g2 : MvPolynomial (Fin d) A →+* Polynomial (MvPolynomial (Fin d) A) :=
          e.toRingHom.comp ((MvPolynomial.aeval
            (Function.update MvPolynomial.X j.succ (MvPolynomial.X j.succ + 1))).toRingHom.comp emb.toRingHom)
        have hg12 : g1 = g2 := by
          refine MvPolynomial.ringHom_ext ?_ ?_
          · intro a
            change Polynomial.C (MvPolynomial.aeval _ (MvPolynomial.C a)) =
              e (MvPolynomial.aeval _ (emb (MvPolynomial.C a)))
            have hembC : emb (MvPolynomial.C a) = MvPolynomial.C a := AlgHom.commutes emb a
            rw [hembC, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
            exact (AlgEquiv.commutes e a).symm
          · intro i
            change Polynomial.C (MvPolynomial.aeval _ (MvPolynomial.X i)) =
              e (MvPolynomial.aeval _ (emb (MvPolynomial.X i)))
            have hembX : emb (MvPolynomial.X i) = MvPolynomial.X i.succ := MvPolynomial.aeval_X _ i
            rw [hembX, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            by_cases hij : i = j
            · subst hij
              rw [Function.update_self, Function.update_self, map_add, map_one, map_add, map_one]
              dsimp only [e]
              rw [MvPolynomial.finSuccEquiv_X_succ]
            · rw [Function.update_of_ne hij, Function.update_of_ne (Fin.succ_injective _ |>.ne hij)]
              dsimp only [e]
              rw [MvPolynomial.finSuccEquiv_X_succ]
        exact congrArg (fun f : MvPolynomial (Fin d) A →+* Polynomial (MvPolynomial (Fin d) A) => f p) hg12
      rw [heq]
      exact Ideal.mem_map_of_mem e.toRingHom hsh
    have hJ0_eq := ih J0 hshift_tail
    have hJ'_from_A : J' = (J0.comap MvPolynomial.C).map (Polynomial.C.comp MvPolynomial.C) := by
      rw [← Ideal.map_map, ← hJ0_eq, ← hJ'_eq]
    refine le_antisymm ?_ Ideal.map_comap_le
    intro p hp
    have hep : e p ∈ J' := Ideal.mem_map_of_mem e.toRingHom hp
    rw [hJ'_from_A] at hep
    have hback := Ideal.mem_map_of_mem e.symm.toRingHom hep
    have hback_p : e.symm.toRingHom (e p) = p := e.symm_apply_apply p
    rw [hback_p, Ideal.map_map] at hback
    have hcomp : e.symm.toRingHom.comp (Polynomial.C.comp MvPolynomial.C) =
        (MvPolynomial.C : A →+* MvPolynomial (Fin (d + 1)) A) := by
      refine RingHom.ext fun a => ?_
      apply e.injective
      have h1 : e (e.symm.toRingHom (Polynomial.C (MvPolynomial.C a))) = Polynomial.C (MvPolynomial.C a) :=
        e.apply_symm_apply _
      rw [RingHom.comp_apply, RingHom.comp_apply, h1]
      change Polynomial.C (MvPolynomial.C a) = e (MvPolynomial.C a)
      exact (AlgEquiv.commutes e a).symm
    rw [hcomp] at hback
    refine Ideal.map_mono ?_ hback
    intro a ha
    have haJ' : Polynomial.C (MvPolynomial.C a) ∈ J' := ha
    have hCa : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := AlgEquiv.commutes e a
    have hm := Ideal.mem_map_of_mem e.symm.toRingHom haJ'
    rw [Ideal.map_map] at hm
    have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => e.symm_apply_apply x
    have hback_Ca : e.symm.toRingHom (e (MvPolynomial.C a)) = MvPolynomial.C a :=
      e.symm_apply_apply (MvPolynomial.C a)
    rw [hc, Ideal.map_id, ← hCa, hback_Ca] at hm
    exact hm

/-- Quotient of `MvPolynomial (Fin d) A` by `I.map C` is isomorphic to `MvPolynomial (Fin d) (A ⧸ I)`. -/
private noncomputable def mvPolynomial_quot_map_C_equiv {A : Type*} [CommRing A] (d : ℕ)
    (I : Ideal A) :
    (MvPolynomial (Fin d) A ⧸ I.map (MvPolynomial.C : A →+* MvPolynomial (Fin d) A)) ≃+*
      MvPolynomial (Fin d) (A ⧸ I) := by
  let IC : Ideal (MvPolynomial (Fin d) A) := I.map (MvPolynomial.C : A →+* MvPolynomial (Fin d) A)
  let fwdM : MvPolynomial (Fin d) A →+* MvPolynomial (Fin d) (A ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hker : ∀ p ∈ IC, fwdM p = 0 := by
    intro p hp
    have hle : IC ≤ RingHom.ker fwdM := by
      dsimp only [IC]
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.C a) = 0
      rw [MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    exact hle hp
  let fwd : (MvPolynomial (Fin d) A ⧸ IC) →+* MvPolynomial (Fin d) (A ⧸ I) :=
    Ideal.Quotient.lift IC fwdM hker
  let mkQ : MvPolynomial (Fin d) A →+* MvPolynomial (Fin d) A ⧸ IC := Ideal.Quotient.mk IC
  let bwdA : A ⧸ I →+* MvPolynomial (Fin d) A ⧸ IC :=
    Ideal.Quotient.lift I (mkQ.comp (MvPolynomial.C : A →+* MvPolynomial (Fin d) A)) (fun a ha => by
      change mkQ (MvPolynomial.C a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha)
  let bwd : MvPolynomial (Fin d) (A ⧸ I) →+* MvPolynomial (Fin d) A ⧸ IC :=
    MvPolynomial.eval₂Hom bwdA (fun i => mkQ (MvPolynomial.X i))
  refine ringEquivOfHomInv fwd bwd ?_ ?_
  · refine MvPolynomial.ringHom_ext ?_ ?_
    · intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change fwd (bwd (MvPolynomial.C (Ideal.Quotient.mk I a))) = MvPolynomial.C (Ideal.Quotient.mk I a)
      have h1 : bwd (MvPolynomial.C (Ideal.Quotient.mk I a)) = mkQ (MvPolynomial.C a) := by
        dsimp only [bwd]; rw [MvPolynomial.eval₂Hom_C]; rfl
      rw [h1]
      exact MvPolynomial.map_C _ _
    · intro i
      change fwd (bwd (MvPolynomial.X i)) = MvPolynomial.X i
      have h1 : bwd (MvPolynomial.X i) = mkQ (MvPolynomial.X i) := MvPolynomial.eval₂Hom_X' _ _ _
      rw [h1]
      exact MvPolynomial.map_X _ _
  · refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      change bwd (MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.C a)) = mkQ (MvPolynomial.C a)
      rw [MvPolynomial.map_C]
      dsimp only [bwd]; rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i
      change bwd (MvPolynomial.map (Ideal.Quotient.mk I) (MvPolynomial.X i)) = mkQ (MvPolynomial.X i)
      rw [MvPolynomial.map_X]
      exact MvPolynomial.eval₂Hom_X' _ _ _

/-- Any proper shift-invariant ideal in `MvPolynomial (Fin d) A` has quotient Krull dimension ≥ `d`. -/
private lemma ringKrullDim_ge_of_mv_shift_invariant {A : Type*} [CommRing A] [Algebra ℂ A]
    {d : ℕ} (J : Ideal (MvPolynomial (Fin d) A)) (hJ_ne : J ≠ ⊤)
    (hshift : ∀ i : Fin d, ∀ p ∈ J,
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) A) i
        (MvPolynomial.X i + 1)) p ∈ J) :
    ((d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin d) A ⧸ J) := by
  have hJ_eq := ideal_mv_shift_invariant_eq_map d J hshift
  let I : Ideal A := J.comap MvPolynomial.C
  have hI_ne : I ≠ ⊤ := fun htop => hJ_ne (by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    change MvPolynomial.C (1 : A) ∈ J at htop
    simpa using htop)
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  have heq : (MvPolynomial (Fin d) A ⧸ J) ≃+* MvPolynomial (Fin d) (A ⧸ I) :=
    (idealQuotientEquivOfEq hJ_eq).trans (mvPolynomial_quot_map_C_equiv d I)
  rw [ringKrullDim_eq_of_ringEquiv heq]
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I) := ringKrullDim_nonneg_of_nontrivial
  have hle := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := A ⧸ I) (Fin d)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  calc ((d : ℕ∞) : WithBot ℕ∞) = 0 + ((d : ℕ∞) : WithBot ℕ∞) := by simp
    _ ≤ ringKrullDim (A ⧸ I) + ((d : ℕ∞) : WithBot ℕ∞) := by gcongr
    _ ≤ ringKrullDim (MvPolynomial (Fin d) (A ⧸ I)) := by simpa using hle

/-- Extend `d` linearly independent vectors in `ℂ^m` to a linear equiv `(Fin d ⊕ Fin r → ℂ) ≃ₗ ℂ^m`. -/
private lemma exists_linearEquiv_extending {m d : ℕ} (v : Fin d → (Fin m → ℂ))
    (hv : LinearIndependent ℂ v) :
    ∃ (r : ℕ) (e : (Fin d ⊕ Fin r → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)),
      ∀ j : Fin d, e (Pi.single (Sum.inl j) 1) = v j := by
  classical
  let U : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range v)
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let r : ℕ := Module.finrank ℂ W
  let bW : Module.Basis (Fin r) ℂ W := Module.finBasis ℂ W
  let bU : Module.Basis (Fin d) ℂ U :=
    Module.Basis.span hv
  let f : (Fin d ⊕ Fin r → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun x => ∑ j : Fin d, x (Sum.inl j) • v j + ∑ t : Fin r, x (Sum.inr t) • (bW t : Fin m → ℂ)
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul] }
  have hf_inl : ∀ j : Fin d, f (Pi.single (Sum.inl j) 1) = v j := fun j => by
    change ∑ j' : Fin d, (Pi.single (M := fun _ => ℂ) (Sum.inl j) 1) (Sum.inl j') • v j' +
      ∑ t : Fin r, (Pi.single (M := fun _ => ℂ) (Sum.inl j) 1) (Sum.inr t) • (bW t : Fin m → ℂ) = v j
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, one_smul]
      have h0 : ∑ t : Fin r, (Pi.single (M := fun _ => ℂ) (Sum.inl j) 1) (Sum.inr t) • (bW t : Fin m → ℂ) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [Pi.single_apply]
      rw [h0, add_zero]
    · intro j' _ hne; simp [Pi.single_apply, hne]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    change ∑ j : Fin d, x (Sum.inl j) • v j + ∑ t : Fin r, x (Sum.inr t) • (bW t : Fin m → ℂ) = 0 at hx
    have hU_mem : (∑ j : Fin d, x (Sum.inl j) • v j) ∈ U :=
      U.sum_mem fun j _ => U.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    have hW_mem : (∑ t : Fin r, x (Sum.inr t) • (bW t : Fin m → ℂ)) ∈ W :=
      W.sum_mem fun t _ => W.smul_mem _ (bW t).2
    have hneg : ∑ j : Fin d, x (Sum.inl j) • v j = -(∑ t : Fin r, x (Sum.inr t) • (bW t : Fin m → ℂ)) :=
      eq_neg_of_add_eq_zero_left hx
    have hU0 : ∑ j : Fin d, x (Sum.inl j) • v j = 0 := by
      have hboth : (∑ j : Fin d, x (Sum.inl j) • v j) ∈ U ⊓ W :=
        ⟨hU_mem, hneg ▸ W.neg_mem hW_mem⟩
      rw [hUW.inf_eq_bot] at hboth
      exact (Submodule.mem_bot ℂ).mp hboth
    have hW0 : ∑ t : Fin r, x (Sum.inr t) • (bW t : Fin m → ℂ) = 0 := by
      rw [hU0, zero_add] at hx; exact hx
    ext z
    rcases z with j | t
    · exact Fintype.linearIndependent_iff.mp hv (fun j => x (Sum.inl j)) hU0 j
    · have hW0' : (∑ t : Fin r, x (Sum.inr t) • bW t : W) = 0 := by
        apply Subtype.ext
        simpa using hW0
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent (fun t => x (Sum.inr t)) hW0' t
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, rfl⟩
    let cU := bU.repr ⟨u, hu⟩
    let cW := bW.repr ⟨w, hw⟩
    refine ⟨fun z => match z with | Sum.inl j => cU j | Sum.inr t => cW t, ?_⟩
    change ∑ j : Fin d, cU j • v j + ∑ t : Fin r, cW t • (bW t : Fin m → ℂ) = u + w
    congr 1
    · have hu_val : ∑ j : Fin d, cU j • (bU j : Fin m → ℂ) = u := by
        have h := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩)
        rw [Submodule.coe_sum] at h
        simpa [cU] using h
      rw [← hu_val]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Module.Basis.span_apply]
    · have hw_eq := bW.sum_repr ⟨w, hw⟩
      have hw_val := congrArg Subtype.val hw_eq
      rw [Submodule.coe_sum] at hw_val
      simpa [cW] using hw_val
  exact ⟨r, LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hsurj⟩,
    hf_inl⟩

/-- Stabilizer `ℂ`-dimension bound for an ideal in `ℂ[y₁, …, y_{k-1}]`. -/
private lemma stab_dim_le_of_Y {k d : ℕ} (hk : 2 ≤ k)
    (J : Ideal (MvPolynomial (Fin (k - 1)) ℂ)) (hJ_ne : J ≠ ⊤)
    (v : Fin d → (Fin (k - 1) → ℂ)) (hv : LinearIndependent ℂ v)
    (hinv : ∀ j : Fin d,
      J.comap ((MvPolynomial.aeval (R := ℂ) (fun r => MvPolynomial.X r + MvPolynomial.C (v j r))).toRingHom) = J) :
    ((d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (k - 1)) ℂ ⧸ J) := by
  obtain ⟨r, e, he⟩ := exists_linearEquiv_extending v hv
  let fwd : MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ) :=
    MvPolynomial.aeval fun idx =>
      ∑ j : Fin d, MvPolynomial.C (MvPolynomial.C (e (Pi.single (Sum.inl j) 1) idx)) *
        MvPolynomial.X j +
      MvPolynomial.C (∑ t : Fin r, MvPolynomial.C (e (Pi.single (Sum.inr t) 1) idx) *
        MvPolynomial.X t)
  let bwdA : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin (k - 1)) ℂ :=
    MvPolynomial.aeval fun t =>
      ∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) (Sum.inr t)) *
        MvPolynomial.X idx
  let bwd : MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ) →ₐ[ℂ] MvPolynomial (Fin (k - 1)) ℂ :=
    algHomOfRingHom
      (MvPolynomial.eval₂Hom bwdA.toRingHom fun j =>
        ∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) (Sum.inl j)) *
          MvPolynomial.X idx)
      (fun c => by
        change MvPolynomial.eval₂ bwdA.toRingHom _ (MvPolynomial.C (MvPolynomial.C c)) = MvPolynomial.C c
        rw [MvPolynomial.eval₂_C]
        exact AlgHom.commutes bwdA c)
  have hcomp_bf : bwd.comp fwd = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun idx => ?_
    change bwd (fwd (MvPolynomial.X idx)) = MvPolynomial.X idx
    dsimp only [fwd]
    rw [MvPolynomial.aeval_X, map_add]
    have hcoeff : ∀ i : Fin (k - 1),
        (∑ j : Fin d, e (Pi.single (Sum.inl j) 1) idx * e.symm (Pi.single i 1) (Sum.inl j) +
         ∑ t : Fin r, e (Pi.single (Sum.inr t) 1) idx * e.symm (Pi.single i 1) (Sum.inr t)) =
        (Pi.single (M := fun _ => ℂ) i 1) idx := by
      intro i
      have hdecomp : e.symm (Pi.single i 1) =
          ∑ j : Fin d, e.symm (Pi.single i 1) (Sum.inl j) • Pi.single (Sum.inl j) 1 +
          ∑ t : Fin r, e.symm (Pi.single i 1) (Sum.inr t) • Pi.single (Sum.inr t) 1 := by
        ext z; rcases z with j | t <;> simp [Pi.single_apply]
      have happ := congrArg (fun x => e x idx) hdecomp
      rw [e.apply_symm_apply, map_add, map_sum, map_sum] at happ
      simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at happ
      rw [happ]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hrearr :
        (∑ x : Fin d,
          MvPolynomial.C (e (Pi.single (Sum.inl x) 1) idx) *
            ∑ idx' : Fin (k - 1),
              MvPolynomial.C (e.symm (Pi.single idx' 1) (Sum.inl x)) * MvPolynomial.X idx') +
        ∑ x : Fin r,
          MvPolynomial.C (e (Pi.single (Sum.inr x) 1) idx) *
            ∑ idx' : Fin (k - 1),
              MvPolynomial.C (e.symm (Pi.single idx' 1) (Sum.inr x)) * MvPolynomial.X idx' =
        ∑ i : Fin (k - 1),
          MvPolynomial.C
            (∑ j : Fin d, e (Pi.single (Sum.inl j) 1) idx * e.symm (Pi.single i 1) (Sum.inl j) +
             ∑ t : Fin r, e (Pi.single (Sum.inr t) 1) idx * e.symm (Pi.single i 1) (Sum.inr t)) *
          MvPolynomial.X i := by
      simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin r)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_sum, map_sum, add_mul, Finset.sum_mul, Finset.sum_mul]
    have hstep :
        bwd (∑ x : Fin d, MvPolynomial.C (MvPolynomial.C (e (Pi.single (Sum.inl x) 1) idx)) * MvPolynomial.X x) =
        ∑ x : Fin d, MvPolynomial.C (e (Pi.single (Sum.inl x) 1) idx) *
          ∑ idx' : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx' 1) (Sum.inl x)) * MvPolynomial.X idx' := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul]
      congr 1
      · change MvPolynomial.eval₂ bwdA.toRingHom _ (MvPolynomial.C (MvPolynomial.C _)) = _
        rw [MvPolynomial.eval₂_C]; exact AlgHom.commutes bwdA _
      · exact MvPolynomial.eval₂_X _ _ _
    have hstep2 :
        bwd (MvPolynomial.C (∑ x : Fin r, MvPolynomial.C (e (Pi.single (Sum.inr x) 1) idx) * MvPolynomial.X x)) =
        ∑ x : Fin r, MvPolynomial.C (e (Pi.single (Sum.inr x) 1) idx) *
          ∑ idx' : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx' 1) (Sum.inr x)) * MvPolynomial.X idx' := by
      change MvPolynomial.eval₂ bwdA.toRingHom _ (MvPolynomial.C _) = _
      rw [MvPolynomial.eval₂_C]
      change bwdA (∑ x : Fin r, MvPolynomial.C (e (Pi.single (Sum.inr x) 1) idx) * MvPolynomial.X x) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      rfl
    rw [hstep, hstep2, hrearr]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro i _ hne; simp [Pi.single_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  have hcomp_fb : fwd.comp bwd = AlgHom.id ℂ _ := by
    have hpair : ∀ z : Fin d ⊕ Fin r,
        fwd (∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) z) * MvPolynomial.X idx) =
        match z with
        | Sum.inl j => MvPolynomial.X j
        | Sum.inr t => MvPolynomial.C (MvPolynomial.X t) := by
      intro z
      rw [map_sum]
      simp_rw [map_mul]
      dsimp only [fwd]
      simp_rw [MvPolynomial.aeval_C, MvPolynomial.aeval_X, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
      have hA_C : ∀ c : ℂ, (algebraMap ℂ (MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ))) c =
          MvPolynomial.C (MvPolynomial.C c) := fun _ => rfl
      have hterm1 : (∑ idx : Fin (k - 1), ∑ j : Fin d,
          algebraMap ℂ (MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ)) (e.symm (Pi.single idx 1) z) *
            MvPolynomial.C (MvPolynomial.C (e (Pi.single (Sum.inl j) 1) idx)) * MvPolynomial.X j) =
          ∑ j : Fin d, MvPolynomial.C (MvPolynomial.C
            (∑ idx : Fin (k - 1), e.symm (Pi.single idx 1) z * e (Pi.single (Sum.inl j) 1) idx)) *
            MvPolynomial.X j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hA_C, ← map_mul, map_sum, Finset.sum_mul]
      have hterm2 : (∑ idx : Fin (k - 1),
          algebraMap ℂ (MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ)) (e.symm (Pi.single idx 1) z) *
            MvPolynomial.C (∑ t : Fin r, MvPolynomial.C (e (Pi.single (Sum.inr t) 1) idx) * MvPolynomial.X t)) =
          MvPolynomial.C (∑ t : Fin r, MvPolynomial.C
            (∑ idx : Fin (k - 1), e.symm (Pi.single idx 1) z * e (Pi.single (Sum.inr t) 1) idx) *
            MvPolynomial.X t) := by
        simp_rw [hA_C, ← map_mul, ← map_sum, Finset.mul_sum, ← mul_assoc, ← map_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp_rw [map_sum, Finset.sum_mul]
      have horth : ∀ w : Fin d ⊕ Fin r,
          ∑ idx : Fin (k - 1), e.symm (Pi.single idx 1) z * e (Pi.single w 1) idx =
            if w = z then 1 else 0 := by
        intro w
        have hdecomp : e (Pi.single w 1) =
            ∑ idx : Fin (k - 1), e (Pi.single w 1) idx • Pi.single idx 1 := by
          ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have happ := congrArg (fun x => e.symm x z) hdecomp
        rw [e.symm_apply_apply, map_sum] at happ
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at happ
        have hpi : (if w = z then (1 : ℂ) else 0) = (Pi.single w (1 : ℂ) : Fin d ⊕ Fin r → ℂ) z := by
          simp [Pi.single_apply, eq_comm]
        rw [hpi, eq_comm]
        simpa [mul_comm] using happ
      rw [hterm1, hterm2]
      simp_rw [horth]
      rcases z with j₀ | t₀
      · have h1 : (∑ j : Fin d, MvPolynomial.C (MvPolynomial.C (σ := Fin r)
            (if (Sum.inl j : Fin d ⊕ Fin r) = Sum.inl j₀ then (1 : ℂ) else 0)) * MvPolynomial.X j) =
            MvPolynomial.X j₀ := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        have h2 : (∑ t : Fin r, MvPolynomial.C (if (Sum.inr t : Fin d ⊕ Fin r) = Sum.inl j₀ then (1 : ℂ) else 0) * MvPolynomial.X t) = 0 := by
          simp only [reduceCtorEq, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
        rw [h1, h2, map_zero, add_zero]
      · have h1 : (∑ j : Fin d, MvPolynomial.C (MvPolynomial.C (σ := Fin r)
            (if (Sum.inl j : Fin d ⊕ Fin r) = Sum.inr t₀ then (1 : ℂ) else 0)) * MvPolynomial.X j) = 0 := by
          simp only [reduceCtorEq, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
        have h2 : (∑ t : Fin r, MvPolynomial.C (if (Sum.inr t : Fin d ⊕ Fin r) = Sum.inr t₀ then (1 : ℂ) else 0) * MvPolynomial.X t) =
            MvPolynomial.X t₀ := by
          rw [Finset.sum_eq_single t₀]
          · simp
          · intro t _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
        rw [h1, h2, zero_add]
    have hfb_A : ∀ a : MvPolynomial (Fin r) ℂ, fwd (bwdA a) = MvPolynomial.C a := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C c =>
        have hc1 : bwdA (MvPolynomial.C c) = MvPolynomial.C c := AlgHom.commutes bwdA c
        rw [hc1]; exact AlgHom.commutes fwd c
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p t hp =>
        rw [map_mul, map_mul, hp, map_mul]
        congr 1
        dsimp only [bwdA]
        rw [MvPolynomial.aeval_X]
        exact hpair (Sum.inr t)
    refine AlgHom.ext fun q => ?_
    induction q using MvPolynomial.induction_on with
    | C a =>
      change fwd (bwd (MvPolynomial.C a)) = MvPolynomial.C a
      have hbC : bwd (MvPolynomial.C a) = bwdA a := MvPolynomial.eval₂_C _ _ _
      rw [hbC]; exact hfb_A a
    | add p q hp hq => simp only [AlgHom.comp_apply, map_add, hp, hq]
    | mul_X p j hp =>
      change fwd (bwd (p * MvPolynomial.X j)) = p * MvPolynomial.X j
      rw [map_mul, map_mul, show fwd (bwd p) = p from hp]
      congr 1
      have hbX : bwd (MvPolynomial.X j) =
          ∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) (Sum.inl j)) *
            MvPolynomial.X idx := MvPolynomial.eval₂_X _ _ _
      rw [hbX]
      exact hpair (Sum.inl j)
  let eqv : MvPolynomial (Fin (k - 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ) :=
    AlgEquiv.ofAlgHom fwd bwd hcomp_fb hcomp_bf
  let J' : Ideal (MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ)) := J.map eqv.toRingHom
  have hJ'_ne : J' ≠ ⊤ := fun htop => hJ_ne (by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    have h1 := Ideal.mem_map_of_mem eqv.symm.toRingHom htop
    rw [Ideal.map_map] at h1
    have hc : eqv.symm.toRingHom.comp eqv.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => eqv.symm_apply_apply x
    rw [hc, Ideal.map_id, map_one] at h1
    exact h1)
  have hshift : ∀ j : Fin d, ∀ p ∈ J',
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ)) j
        (MvPolynomial.X j + 1)) p ∈ J' := by
    intro j p hp
    have hq : eqv.symm p ∈ J := by
      have hm := Ideal.mem_map_of_mem eqv.symm.toRingHom hp
      rw [Ideal.map_map] at hm
      have hc : eqv.symm.toRingHom.comp eqv.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => eqv.symm_apply_apply x
      rw [hc, Ideal.map_id] at hm
      exact hm
    have hτ : MvPolynomial.aeval (R := ℂ) (fun r => MvPolynomial.X r + MvPolynomial.C (v j r)) (eqv.symm p) ∈ J := by
      have hinvj := hinv j
      have : eqv.symm p ∈ J.comap ((MvPolynomial.aeval (R := ℂ) (fun r => MvPolynomial.X r + MvPolynomial.C (v j r))).toRingHom) := by
        rwa [hinvj]
      exact this
    have heq : MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ)) j
        (MvPolynomial.X j + 1)) p =
        eqv (MvPolynomial.aeval (R := ℂ) (fun r => MvPolynomial.X r + MvPolynomial.C (v j r)) (eqv.symm p)) := by
      have hcomm :
          ((MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (MvPolynomial (Fin r) ℂ)) j
            (MvPolynomial.X j + 1))).restrictScalars ℂ).comp eqv.toAlgHom =
          eqv.toAlgHom.comp (MvPolynomial.aeval (R := ℂ) (fun r => MvPolynomial.X r + MvPolynomial.C (v j r))) := by
        refine MvPolynomial.algHom_ext fun idx => ?_
        change MvPolynomial.aeval _ (fwd (MvPolynomial.X idx)) =
          fwd (MvPolynomial.aeval (R := ℂ) _ (MvPolynomial.X idx))
        conv_rhs => rw [MvPolynomial.aeval_X, map_add]
        have hC_fwd : fwd (MvPolynomial.C (v j idx)) = MvPolynomial.C (MvPolynomial.C (σ := Fin r) (v j idx)) :=
          AlgHom.commutes fwd (v j idx)
        rw [hC_fwd]
        dsimp only [fwd]
        rw [MvPolynomial.aeval_X, map_add, map_sum, MvPolynomial.aeval_C]
        have hsum_eq :
            ∑ i : Fin d, MvPolynomial.aeval (Function.update MvPolynomial.X j (MvPolynomial.X j + 1))
              (MvPolynomial.C (MvPolynomial.C (σ := Fin r) (e (Pi.single (Sum.inl i) 1) idx)) * MvPolynomial.X i) =
            (∑ i : Fin d, MvPolynomial.C (MvPolynomial.C (σ := Fin r) (e (Pi.single (Sum.inl i) 1) idx)) * MvPolynomial.X i) +
              MvPolynomial.C (MvPolynomial.C (σ := Fin r) (v j idx)) := by
          have hterm : ∀ i : Fin d,
              MvPolynomial.aeval (Function.update MvPolynomial.X j (MvPolynomial.X j + 1))
                (MvPolynomial.C (MvPolynomial.C (σ := Fin r) (e (Pi.single (Sum.inl i) 1) idx)) * MvPolynomial.X i) =
              MvPolynomial.C (MvPolynomial.C (σ := Fin r) (e (Pi.single (Sum.inl i) 1) idx)) * MvPolynomial.X i +
                if i = j then MvPolynomial.C (MvPolynomial.C (σ := Fin r) (v j idx)) else 0 := by
            intro i
            rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
            change MvPolynomial.C (MvPolynomial.C (σ := Fin r) (e (Pi.single (Sum.inl i) 1) idx)) *
              Function.update MvPolynomial.X j (MvPolynomial.X j + 1) i = _
            by_cases hij : i = j
            · subst hij
              rw [Function.update_self, mul_add, mul_one, if_pos rfl, he i]
            · rw [Function.update_of_ne hij, if_neg hij, add_zero]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp
        rw [hsum_eq]
        abel
      have hv := congrArg (fun f => f (eqv.symm p)) hcomm
      simpa using hv
    rw [heq]
    exact Ideal.mem_map_of_mem eqv.toRingHom hτ
  have hdim_ge := ringKrullDim_ge_of_mv_shift_invariant J' hJ'_ne hshift
  rw [ringKrullDim_quotient_map_equiv J eqv.toRingEquiv]
  exact hdim_ge

/-- Stabilizer `ℂ`-dimension bound for an ideal in `ℂ[u, y₁, …, y_{k-1}]`. -/
private lemma stab_dim_le_of_YU {k d : ℕ} (hk : 2 ≤ k)
    (J : Ideal (MvPolynomial (Fin k) ℂ)) (hJ_ne : J ≠ ⊤)
    (v : Fin d → (Fin (k - 1) → ℂ)) (hv : LinearIndependent ℂ v)
    (hinv : ∀ j : Fin d,
      J.comap (τYU_hom hk (v j) : MvPolynomial (Fin k) ℂ →+* MvPolynomial (Fin k) ℂ) = J) :
    ((d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ J) := by
  -- Use `stab_dim_le_of_Y` on `k + 1`? Even simpler: lift `v` to `v' : Fin d → Fin k → ℂ` with 0 in coord 0!
  let v' : Fin d → (Fin k → ℂ) := fun j i =>
    if h0 : i.1 = 0 then 0 else v j ⟨i.1 - 1, by omega⟩
  have hv' : LinearIndependent ℂ v' := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro c hc j
    have h0 : ∑ i : Fin d, c i • v i = 0 := by
      ext r
      have hcr := congrFun hc ⟨r.1 + 1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v',
        show (⟨r.1 + 1, by omega⟩ : Fin k).1 ≠ 0 by dsimp; omega, dite_eq_right] at hcr
      have hidx : (⟨(⟨r.1 + 1, by omega⟩ : Fin k).1 - 1, by omega⟩ : Fin (k - 1)) = r := by
        ext; dsimp
      simpa [hidx] using hcr
    exact hv c h0 j
  have hτ_eq : ∀ j : Fin d,
      (MvPolynomial.aeval (R := ℂ) (fun i : Fin k => MvPolynomial.X i + MvPolynomial.C (v' j i))) =
        τYU_hom hk (v j) := fun j => by
    refine MvPolynomial.algHom_ext fun i => ?_
    unfold τYU_hom
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    dsimp only [v']
    by_cases h0 : i.1 = 0
    · rw [dif_pos h0, dif_pos h0, map_zero, add_zero]
    · rw [dif_neg h0, dif_neg h0]
  have hinv' : ∀ j : Fin d,
      J.comap ((MvPolynomial.aeval (R := ℂ) (fun i : Fin k => MvPolynomial.X i + MvPolynomial.C (v' j i))).toRingHom) = J :=
    fun j => by rw [hτ_eq j]; exact hinv j
  have hk1 : 2 ≤ k + 1 := by omega
  have heq_fin : k + 1 - 1 = k := by omega
  -- Transport via `stab_dim_le_of_Y` on `k + 1` (since `Fin (k + 1 - 1) = Fin k`!)
  simpa [heq_fin] using stab_dim_le_of_Y (k := k + 1) hk1 J hJ_ne v' hv' hinv'

/-- Stabilizer `ℂ`-dimension bound for an ideal in `G_ring k` invariant under `τG(v_j, 1)`. -/
private lemma stab_dim_le_of_G {k d : ℕ} (hk : 2 ≤ k)
    (P : Ideal (G_ring k)) (hP_ne : P ≠ ⊤)
    (v : Fin d → (Fin (k - 1) → ℂ)) (hv : LinearIndependent ℂ v)
    (hinv : ∀ j : Fin d,
      P.comap (τG hk (v j) 1 : G_ring k →+* G_ring k) = P) :
    ((d : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (G_ring k ⧸ P) := by
  obtain ⟨r, e, he⟩ := exists_linearEquiv_extending v hv
  -- Base ring is `G_ring (r + 1)` (`ℂ[X, u, w_0, ..., w_{r-1}, X⁻¹]`, which has `r + 2` vars)!
  let algC_A : ℂ →ₐ[ℂ] G_ring (r + 1) := Algebra.ofId ℂ (G_ring (r + 1))
  let toA_X : G_ring (r + 1) := toG (r + 1) (X_var (r + 1))
  let toA_u : G_ring (r + 1) := toG (r + 1) (MvPolynomial.X ⟨1, by omega⟩)
  let toA_w : Fin r → G_ring (r + 1) := fun t => toG (r + 1) (MvPolynomial.X ⟨t.1 + 2, by omega⟩)
  have htoA_X_unit : IsUnit toA_X :=
    IsLocalization.map_units (G_ring (r + 1)) ⟨X_var (r + 1), Submonoid.mem_powers _⟩
  let fwdP : P_ring k →ₐ[ℂ] MvPolynomial (Fin d) (G_ring (r + 1)) :=
    MvPolynomial.aeval fun i =>
      if h0 : i.1 = 0 then MvPolynomial.C toA_X
      else if h1 : i.1 = 1 then MvPolynomial.C toA_u
      else
        let idx : Fin (k - 1) := ⟨i.1 - 2, by omega⟩
        ∑ j : Fin d, MvPolynomial.C (algC_A (e (Pi.single (Sum.inl j) 1) idx)) * MvPolynomial.X j +
        MvPolynomial.C (∑ t : Fin r, algC_A (e (Pi.single (Sum.inr t) 1) idx) * toA_w t)
  let fwd : G_ring k →ₐ[ℂ] MvPolynomial (Fin d) (G_ring (r + 1)) :=
    algHomOfRingHom (IsLocalization.lift (M := Submonoid.powers (X_var k)) (g := fwdP.toRingHom) (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [map_pow]
      have hx : fwdP (X_var k) = MvPolynomial.C toA_X := by
        dsimp only [fwdP, X_var, xIdx]; rw [MvPolynomial.aeval_X]; simp
      change IsUnit ((fwdP (X_var k)) ^ n)
      rw [hx]
      exact (htoA_X_unit.map MvPolynomial.C).pow n)) (fun c => by
        change IsLocalization.lift _ (algebraMap (P_ring k) (G_ring k) (MvPolynomial.C c)) = _
        rw [IsLocalization.lift_eq]
        exact MvPolynomial.aeval_C _ c)
  have hfwd_toG : ∀ p : P_ring k, fwd (toG k p) = fwdP p := fun p => IsLocalization.lift_eq _ p
  let bwdA_P : P_ring (r + 1) →ₐ[ℂ] G_ring k :=
    MvPolynomial.aeval fun i =>
      if h0 : i.1 = 0 then toG k (X_var k)
      else if h1 : i.1 = 1 then toG k (MvPolynomial.X (uIdx hk))
      else
        let t : Fin r := ⟨i.1 - 2, by omega⟩
        toG k (∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) (Sum.inr t)) *
          MvPolynomial.X (yIdx hk idx))
  let bwdA : G_ring (r + 1) →ₐ[ℂ] G_ring k :=
    algHomOfRingHom (IsLocalization.lift (M := Submonoid.powers (X_var (r + 1))) (g := bwdA_P.toRingHom) (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [map_pow]
      have hx : bwdA_P (X_var (r + 1)) = toG k (X_var k) := by
        dsimp only [bwdA_P, X_var, xIdx]; rw [MvPolynomial.aeval_X]; simp
      change IsUnit ((bwdA_P (X_var (r + 1))) ^ n)
      rw [hx]
      exact (IsLocalization.map_units (G_ring k) ⟨X_var k, Submonoid.mem_powers _⟩).pow n)) (fun c => by
        change IsLocalization.lift _ (algebraMap (P_ring (r + 1)) (G_ring (r + 1)) (MvPolynomial.C c)) = _
        rw [IsLocalization.lift_eq]
        exact MvPolynomial.aeval_C _ c)
  have hbwdA_toG : ∀ p : P_ring (r + 1), bwdA (toG (r + 1) p) = bwdA_P p :=
    fun p => IsLocalization.lift_eq _ p
  let bwd : MvPolynomial (Fin d) (G_ring (r + 1)) →ₐ[ℂ] G_ring k :=
    algHomOfRingHom (MvPolynomial.eval₂Hom bwdA.toRingHom fun j =>
      toG k (∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) (Sum.inl j)) *
        MvPolynomial.X (yIdx hk idx)))
      (fun c => by
        change MvPolynomial.eval₂ bwdA.toRingHom _ (MvPolynomial.C (algC_A c)) = _
        rw [MvPolynomial.eval₂_C]
        exact AlgHom.commutes bwdA c)
  have hcomp_bf : bwd.comp fwd = AlgHom.id ℂ _ := by
    suffices hring : (bwd.comp fwd).toRingHom = (AlgHom.id ℂ (G_ring k)).toRingHom by
      exact AlgHom.ext fun x => congrArg (fun f : G_ring k →+* G_ring k => f x) hring
    refine IsLocalization.ringHom_ext (Submonoid.powers (X_var k)) ?_
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro c
      change bwd (fwd (toG k (MvPolynomial.C c))) = toG k (MvPolynomial.C c)
      rw [hfwd_toG]
      have hC1 : fwdP (MvPolynomial.C c) = algebraMap ℂ (MvPolynomial (Fin d) (G_ring (r + 1))) c :=
        MvPolynomial.aeval_C _ c
      rw [hC1, AlgHom.commutes bwd c]
      exact (AlgHom.commutes (toG k) c).symm
    · intro i
      change bwd (fwd (toG k (MvPolynomial.X i))) = toG k (MvPolynomial.X i)
      rw [hfwd_toG]
      dsimp only [fwdP]
      rw [MvPolynomial.aeval_X]
      by_cases h0 : i.1 = 0
      · rw [dif_pos h0]
        change bwd (MvPolynomial.C toA_X) = toG k (MvPolynomial.X i)
        have hC : bwd (MvPolynomial.C toA_X) = bwdA toA_X := MvPolynomial.eval₂_C _ _ _
        rw [hC, hbwdA_toG]
        dsimp only [bwdA_P, X_var, xIdx]; rw [MvPolynomial.aeval_X]; simp
        congr 2; exact Fin.ext h0.symm
      · rw [dif_neg h0]
        by_cases h1 : i.1 = 1
        · rw [dif_pos h1]
          change bwd (MvPolynomial.C toA_u) = toG k (MvPolynomial.X i)
          have hC : bwd (MvPolynomial.C toA_u) = bwdA toA_u := MvPolynomial.eval₂_C _ _ _
          rw [hC, hbwdA_toG]
          dsimp only [bwdA_P, toA_u]
          rw [MvPolynomial.aeval_X, dif_neg (by simp only [Fin.val_mk]; omega), dif_pos rfl]
          have hi : uIdx hk = i := Fin.ext (by dsimp [uIdx]; omega)
          rw [hi]
        · rw [dif_neg h1]
          set idx : Fin (k - 1) := ⟨i.1 - 2, by omega⟩
          have hi : i = yIdx hk idx := Fin.ext (by simp [yIdx, idx]; omega)
          rw [hi, map_add]
          have h1s : bwd (∑ j : Fin d, MvPolynomial.C (algC_A (e (Pi.single (Sum.inl j) 1) idx)) * MvPolynomial.X j) =
              toG k (∑ j : Fin d, MvPolynomial.C (e (Pi.single (Sum.inl j) 1) idx) *
                ∑ i' : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single i' 1) (Sum.inl j)) *
                  MvPolynomial.X (yIdx hk i')) := by
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, map_mul]
            congr 1
            · change MvPolynomial.eval₂ bwdA.toRingHom _ (MvPolynomial.C (algC_A _)) = _
              rw [MvPolynomial.eval₂_C]
              exact (AlgHom.commutes bwdA _).trans (AlgHom.commutes (toG k) _).symm
            · exact MvPolynomial.eval₂_X _ _ _
          have h2s : bwd (MvPolynomial.C (∑ t : Fin r, algC_A (e (Pi.single (Sum.inr t) 1) idx) * toA_w t)) =
              toG k (∑ t : Fin r, MvPolynomial.C (e (Pi.single (Sum.inr t) 1) idx) *
                ∑ i' : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single i' 1) (Sum.inr t)) *
                  MvPolynomial.X (yIdx hk i')) := by
            have hC : bwd (MvPolynomial.C (∑ t : Fin r, algC_A (e (Pi.single (Sum.inr t) 1) idx) * toA_w t)) =
                bwdA (∑ t : Fin r, algC_A (e (Pi.single (Sum.inr t) 1) idx) * toA_w t) :=
              MvPolynomial.eval₂_C _ _ _
            rw [hC, map_sum, map_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_mul, map_mul]
            congr 1
            · exact (AlgHom.commutes bwdA _).trans (AlgHom.commutes (toG k) _).symm
            · rw [hbwdA_toG]
              dsimp only [bwdA_P, toA_w]
              rw [MvPolynomial.aeval_X]
              have h0t : (⟨t.1 + 2, by omega⟩ : Fin (r + 1 + 1)).1 ≠ 0 := by dsimp; omega
              have h1t : (⟨t.1 + 2, by omega⟩ : Fin (r + 1 + 1)).1 ≠ 1 := by dsimp; omega
              rw [dif_neg h0t, dif_neg h1t]
              have ht_eq : (⟨(⟨t.1 + 2, by omega⟩ : Fin (r + 1 + 1)).1 - 2, by omega⟩ : Fin r) = t := by
                ext; simp only [Fin.val_mk]; omega
              rw [ht_eq]
          rw [h1s, h2s, ← map_add]
          congr 1
          have hcoeff : ∀ i' : Fin (k - 1),
              (∑ j : Fin d, e (Pi.single (Sum.inl j) 1) idx * e.symm (Pi.single i' 1) (Sum.inl j) +
               ∑ t : Fin r, e (Pi.single (Sum.inr t) 1) idx * e.symm (Pi.single i' 1) (Sum.inr t)) =
              (Pi.single (M := fun _ => ℂ) i' 1) idx := by
            intro i'
            have hdecomp : e.symm (Pi.single i' 1) =
                ∑ j : Fin d, e.symm (Pi.single i' 1) (Sum.inl j) • Pi.single (Sum.inl j) 1 +
                ∑ t : Fin r, e.symm (Pi.single i' 1) (Sum.inr t) • Pi.single (Sum.inr t) 1 := by
              ext z; rcases z with j | t <;> simp [Pi.single_apply]
            have happ := congrArg (fun x => e x idx) hdecomp
            rw [e.apply_symm_apply, map_add, map_sum, map_sum] at happ
            simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at happ
            rw [happ]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
          have hrearr :
              (∑ j : Fin d, MvPolynomial.C (e (Pi.single (Sum.inl j) 1) idx) *
                ∑ i' : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single i' 1) (Sum.inl j)) *
                  MvPolynomial.X (yIdx hk i')) +
              (∑ t : Fin r, MvPolynomial.C (e (Pi.single (Sum.inr t) 1) idx) *
                ∑ i' : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single i' 1) (Sum.inr t)) *
                  MvPolynomial.X (yIdx hk i')) =
              ∑ i' : Fin (k - 1), MvPolynomial.C
                (∑ j : Fin d, e (Pi.single (Sum.inl j) 1) idx * e.symm (Pi.single i' 1) (Sum.inl j) +
                 ∑ t : Fin r, e (Pi.single (Sum.inr t) 1) idx * e.symm (Pi.single i' 1) (Sum.inr t)) *
                MvPolynomial.X (yIdx hk i') := by
            simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
            rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin r)), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [map_add, map_sum, map_sum, add_mul, Finset.sum_mul, Finset.sum_mul]
          rw [hrearr]
          simp_rw [hcoeff]
          rw [Finset.sum_eq_single idx]
          · simp
          · intro i' _ hne; simp [Pi.single_apply, hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  have hcomp_fb : fwd.comp bwd = AlgHom.id ℂ _ := by
    have hpair : ∀ z : Fin d ⊕ Fin r,
        fwd (toG k (∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) z) *
          MvPolynomial.X (yIdx hk idx))) =
        match z with
        | Sum.inl j => MvPolynomial.X j
        | Sum.inr t => MvPolynomial.C (toA_w t) := by
      intro z
      rw [hfwd_toG, map_sum]
      simp_rw [map_mul]
      have hfwd_C : ∀ c : ℂ, fwdP (MvPolynomial.C c) =
          algebraMap ℂ (MvPolynomial (Fin d) (G_ring (r + 1))) c := fun c => MvPolynomial.aeval_C _ c
      simp_rw [hfwd_C]
      have hfwd_y : ∀ idx : Fin (k - 1),
          fwdP (MvPolynomial.X (yIdx hk idx)) =
          ∑ j : Fin d, MvPolynomial.C (algC_A (e (Pi.single (Sum.inl j) 1) idx)) * MvPolynomial.X j +
          MvPolynomial.C (∑ t : Fin r, algC_A (e (Pi.single (Sum.inr t) 1) idx) * toA_w t) := fun idx => by
        dsimp only [fwdP]
        rw [MvPolynomial.aeval_X, dif_neg (by simp [yIdx]), dif_neg (by simp [yIdx])]
        have heq_idx : (⟨(yIdx hk idx).1 - 2, by omega⟩ : Fin (k - 1)) = idx := by
          ext; simp [yIdx]
        rw [heq_idx]
      simp_rw [hfwd_y, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
      have hA_C : ∀ c : ℂ, (algebraMap ℂ (MvPolynomial (Fin d) (G_ring (r + 1)))) c =
          MvPolynomial.C (algC_A c) := fun _ => rfl
      have hterm1 : (∑ idx : Fin (k - 1), ∑ j : Fin d,
          algebraMap ℂ (MvPolynomial (Fin d) (G_ring (r + 1))) (e.symm (Pi.single idx 1) z) *
            MvPolynomial.C (algC_A (e (Pi.single (Sum.inl j) 1) idx)) * MvPolynomial.X j) =
          ∑ j : Fin d, MvPolynomial.C (algC_A
            (∑ idx : Fin (k - 1), e.symm (Pi.single idx 1) z * e (Pi.single (Sum.inl j) 1) idx)) *
            MvPolynomial.X j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hA_C, ← map_mul, map_sum, Finset.sum_mul]
      have hterm2 : (∑ idx : Fin (k - 1),
          algebraMap ℂ (MvPolynomial (Fin d) (G_ring (r + 1))) (e.symm (Pi.single idx 1) z) *
            MvPolynomial.C (∑ t : Fin r, algC_A (e (Pi.single (Sum.inr t) 1) idx) * toA_w t)) =
          MvPolynomial.C (∑ t : Fin r, algC_A
            (∑ idx : Fin (k - 1), e.symm (Pi.single idx 1) z * e (Pi.single (Sum.inr t) 1) idx) *
            toA_w t) := by
        simp_rw [hA_C, ← map_mul, ← map_sum, Finset.mul_sum, ← mul_assoc, ← map_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp_rw [map_sum, Finset.sum_mul]
      have horth : ∀ w : Fin d ⊕ Fin r,
          ∑ idx : Fin (k - 1), e.symm (Pi.single idx 1) z * e (Pi.single w 1) idx =
            if w = z then 1 else 0 := by
        intro w
        have hdecomp : e (Pi.single w 1) =
            ∑ idx : Fin (k - 1), e (Pi.single w 1) idx • Pi.single idx 1 := by
          ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have happ := congrArg (fun x => e.symm x z) hdecomp
        rw [e.symm_apply_apply, map_sum] at happ
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at happ
        have hpi : (if w = z then (1 : ℂ) else 0) = (Pi.single w (1 : ℂ) : Fin d ⊕ Fin r → ℂ) z := by
          simp [Pi.single_apply, eq_comm]
        rw [hpi, eq_comm]
        simpa [mul_comm] using happ
      rw [hterm1, hterm2]
      simp_rw [horth]
      rcases z with j₀ | t₀
      · have h1 : (∑ j : Fin d, MvPolynomial.C (algC_A
            (if (Sum.inl j : Fin d ⊕ Fin r) = Sum.inl j₀ then (1 : ℂ) else 0)) * MvPolynomial.X j) =
            MvPolynomial.X j₀ := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        have h2 : (∑ t : Fin r, algC_A
            (if (Sum.inr t : Fin d ⊕ Fin r) = Sum.inl j₀ then (1 : ℂ) else 0) * toA_w t) = 0 := by
          simp only [reduceCtorEq, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
        rw [h1, h2, map_zero, add_zero]
      · have h1 : (∑ j : Fin d, MvPolynomial.C (algC_A
            (if (Sum.inl j : Fin d ⊕ Fin r) = Sum.inr t₀ then (1 : ℂ) else 0)) * MvPolynomial.X j) = 0 := by
          simp only [reduceCtorEq, ↓reduceIte, map_zero, zero_mul, Finset.sum_const_zero]
        have h2 : (∑ t : Fin r, algC_A
            (if (Sum.inr t : Fin d ⊕ Fin r) = Sum.inr t₀ then (1 : ℂ) else 0) * toA_w t) =
            toA_w t₀ := by
          rw [Finset.sum_eq_single t₀]
          · simp
          · intro t _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
        rw [h1, h2, zero_add]
    have hfb_A : ∀ a : G_ring (r + 1), fwd (bwdA a) = MvPolynomial.C a := by
      have hring : (fwd.toRingHom.comp bwdA.toRingHom) = MvPolynomial.C := by
        refine IsLocalization.ringHom_ext (Submonoid.powers (X_var (r + 1))) ?_
        refine MvPolynomial.ringHom_ext ?_ ?_
        · intro c
          change fwd (bwdA (toG (r + 1) (MvPolynomial.C c))) = MvPolynomial.C (toG (r + 1) (MvPolynomial.C c))
          rw [hbwdA_toG]
          have hC1 : bwdA_P (MvPolynomial.C c) = algebraMap ℂ (G_ring k) c := MvPolynomial.aeval_C _ c
          rw [hC1, AlgHom.commutes fwd c]
          rfl
        · intro i
          change fwd (bwdA (toG (r + 1) (MvPolynomial.X i))) = MvPolynomial.C (toG (r + 1) (MvPolynomial.X i))
          rw [hbwdA_toG]
          dsimp only [bwdA_P]
          rw [MvPolynomial.aeval_X]
          by_cases h0 : i.1 = 0
          · rw [dif_pos h0, hfwd_toG]
            dsimp only [fwdP, X_var, xIdx]; rw [MvPolynomial.aeval_X]; simp only [Fin.val_zero, ↓reduceDIte]
            have hi : i = xIdx (r + 1) := Fin.ext h0
            rw [hi]; rfl
          · rw [dif_neg h0]
            by_cases h1 : i.1 = 1
            · rw [dif_pos h1, hfwd_toG]
              dsimp only [fwdP]; rw [MvPolynomial.aeval_X, dif_neg (by simp [uIdx]), dif_pos (by simp [uIdx])]
              have hi : i = ⟨1, by omega⟩ := Fin.ext h1
              rw [hi]
            · rw [dif_neg h1]
              have hi_lt : i.1 < r + 2 := i.isLt
              have hpr := hpair (Sum.inr ⟨i.1 - 2, by omega⟩)
              have hi : (⟨(⟨i.1 - 2, by omega⟩ : Fin r).1 + 2, by omega⟩ : Fin (r + 1 + 1)) = i :=
                Fin.ext (by dsimp; omega)
              dsimp only [toA_w] at hpr
              rwa [hi] at hpr
      intro a
      exact congrArg (fun f : G_ring (r + 1) →+* MvPolynomial (Fin d) (G_ring (r + 1)) => f a) hring
    refine AlgHom.ext fun q => ?_
    induction q using MvPolynomial.induction_on with
    | C a =>
      change fwd (bwd (MvPolynomial.C a)) = MvPolynomial.C a
      have hbC : bwd (MvPolynomial.C a) = bwdA a := MvPolynomial.eval₂_C _ _ _
      rw [hbC]; exact hfb_A a
    | add p q hp hq => simp only [AlgHom.comp_apply, map_add, hp, hq]
    | mul_X p j hp =>
      change fwd (bwd (p * MvPolynomial.X j)) = p * MvPolynomial.X j
      rw [map_mul, map_mul, show fwd (bwd p) = p from hp]
      congr 1
      have hbX : bwd (MvPolynomial.X j) =
          toG k (∑ idx : Fin (k - 1), MvPolynomial.C (e.symm (Pi.single idx 1) (Sum.inl j)) *
            MvPolynomial.X (yIdx hk idx)) := MvPolynomial.eval₂_X _ _ _
      rw [hbX]
      exact hpair (Sum.inl j)
  let eqv : G_ring k ≃ₐ[ℂ] MvPolynomial (Fin d) (G_ring (r + 1)) :=
    AlgEquiv.ofAlgHom fwd bwd hcomp_fb hcomp_bf
  let P' : Ideal (MvPolynomial (Fin d) (G_ring (r + 1))) := P.map eqv.toRingHom
  have hP'_ne : P' ≠ ⊤ := fun htop => hP_ne (by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    have h1 := Ideal.mem_map_of_mem eqv.symm.toRingHom htop
    rw [Ideal.map_map] at h1
    have hc : eqv.symm.toRingHom.comp eqv.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => eqv.symm_apply_apply x
    rw [hc, Ideal.map_id, map_one] at h1
    exact h1)
  have hshift : ∀ j : Fin d, ∀ p ∈ P',
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (G_ring (r + 1))) j
        (MvPolynomial.X j + 1)) p ∈ P' := by
    intro j p hp
    have hq : eqv.symm p ∈ P := by
      have hm := Ideal.mem_map_of_mem eqv.symm.toRingHom hp
      rw [Ideal.map_map] at hm
      have hc : eqv.symm.toRingHom.comp eqv.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => eqv.symm_apply_apply x
      rw [hc, Ideal.map_id] at hm
      exact hm
    have hτ : τG hk (v j) 1 (eqv.symm p) ∈ P := by
      have hinvj := hinv j
      have : eqv.symm p ∈ P.comap (τG hk (v j) 1 : G_ring k →+* G_ring k) := by rwa [hinvj]
      exact this
    have heq : MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (G_ring (r + 1))) j
        (MvPolynomial.X j + 1)) p = eqv (τG hk (v j) 1 (eqv.symm p)) := by
      have hcomm :
          ((MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (G_ring (r + 1))) j
            (MvPolynomial.X j + 1))).restrictScalars ℂ).comp eqv.toAlgHom =
          eqv.toAlgHom.comp (τG hk (v j) 1).toAlgHom := by
        suffices hring :
            (((MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin d → MvPolynomial (Fin d) (G_ring (r + 1))) j
              (MvPolynomial.X j + 1))).restrictScalars ℂ).comp eqv.toAlgHom).toRingHom =
            (eqv.toAlgHom.comp (τG hk (v j) 1).toAlgHom).toRingHom by
          exact AlgHom.ext fun x => congrArg (fun f : G_ring k →+* _ => f x) hring
        refine IsLocalization.ringHom_ext (Submonoid.powers (X_var k)) ?_
        refine MvPolynomial.ringHom_ext ?_ ?_
        · intro c
          change MvPolynomial.aeval _ (fwd (toG k (MvPolynomial.C c))) =
            fwd (τG hk (v j) 1 (toG k (MvPolynomial.C c)))
          have hτC : τP hk (v j) 1 (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.aeval_C _ c
          rw [τG_toG, hτC, hfwd_toG]
          have hC1 : fwdP (MvPolynomial.C c) = MvPolynomial.C (algC_A c) := MvPolynomial.aeval_C _ c
          rw [hC1, MvPolynomial.aeval_C]; rfl
        · intro i
          change MvPolynomial.aeval _ (fwd (toG k (MvPolynomial.X i))) =
            fwd (τG hk (v j) 1 (toG k (MvPolynomial.X i)))
          rw [τG_toG, hfwd_toG, hfwd_toG]
          by_cases h0 : i.1 = 0
          · have hi : i = xIdx k := Fin.ext h0
            rw [hi]
            change MvPolynomial.aeval _ (fwdP (X_var k)) = fwdP (τP_hom hk (v j) 1 (MvPolynomial.X (xIdx k)))
            rw [τP_hom_x]
            dsimp only [fwdP, X_var, xIdx]
            simp only [Units.val_one, map_mul, MvPolynomial.aeval_C, map_one, one_mul,
              MvPolynomial.aeval_X, Fin.val_zero, ↓reduceDIte]
            rfl
          · by_cases h1 : i.1 = 1
            · have hi : i = uIdx hk := Fin.ext (by simp [uIdx, h1])
              rw [hi]
              change MvPolynomial.aeval _ (fwdP (MvPolynomial.X (uIdx hk))) =
                fwdP (τP_hom hk (v j) 1 (MvPolynomial.X (uIdx hk)))
              rw [τP_hom_u]
              dsimp only [fwdP]
              rw [MvPolynomial.aeval_X, dif_neg (by simp [uIdx]), dif_pos (by simp [uIdx]),
                MvPolynomial.aeval_C]; rfl
            · set idx : Fin (k - 1) := ⟨i.1 - 2, by omega⟩
              have hi : i = yIdx hk idx := Fin.ext (by simp [yIdx, idx]; omega)
              rw [hi]
              change MvPolynomial.aeval _ (fwdP (MvPolynomial.X (yIdx hk idx))) =
                fwdP (τP_hom hk (v j) 1 (MvPolynomial.X (yIdx hk idx)))
              rw [τP_hom_y, map_add]
              have hC_fwd : fwdP (MvPolynomial.C (v j idx)) = MvPolynomial.C (algC_A (v j idx)) :=
                MvPolynomial.aeval_C _ _
              rw [hC_fwd]
              dsimp only [fwdP]
              rw [MvPolynomial.aeval_X, dif_neg (by simp [yIdx]), dif_neg (by simp [yIdx])]
              have heq_idx : (⟨(yIdx hk idx).1 - 2, by omega⟩ : Fin (k - 1)) = idx := by
                ext; simp [yIdx]
              rw [heq_idx, map_add, map_sum, MvPolynomial.aeval_C]
              have hsum_eq :
                  ∑ l : Fin d, MvPolynomial.aeval (Function.update MvPolynomial.X j (MvPolynomial.X j + 1))
                    (MvPolynomial.C (algC_A (e (Pi.single (Sum.inl l) 1) idx)) * MvPolynomial.X l) =
                  (∑ l : Fin d, MvPolynomial.C (algC_A (e (Pi.single (Sum.inl l) 1) idx)) * MvPolynomial.X l) +
                    MvPolynomial.C (algC_A (v j idx)) := by
                have hterm : ∀ l : Fin d,
                    MvPolynomial.aeval (Function.update MvPolynomial.X j (MvPolynomial.X j + 1))
                      (MvPolynomial.C (algC_A (e (Pi.single (Sum.inl l) 1) idx)) * MvPolynomial.X l) =
                    MvPolynomial.C (algC_A (e (Pi.single (Sum.inl l) 1) idx)) * MvPolynomial.X l +
                      if l = j then MvPolynomial.C (algC_A (v j idx)) else 0 := by
                  intro l
                  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
                  change MvPolynomial.C _ * Function.update MvPolynomial.X j (MvPolynomial.X j + 1) l = _
                  by_cases hlj : l = j
                  · subst hlj; rw [Function.update_self, mul_add, mul_one, if_pos rfl, he l]
                  · rw [Function.update_of_ne hlj, if_neg hlj, add_zero]
                simp_rw [hterm, Finset.sum_add_distrib]
                simp
              rw [hsum_eq]
              change _ + MvPolynomial.C (algC_A (v j idx)) + MvPolynomial.C _ = _
              ring
      have hv := congrArg (fun f => f (eqv.symm p)) hcomm
      simpa using hv
    rw [heq]
    exact Ideal.mem_map_of_mem eqv.toRingHom hτ
  have hdim_ge := ringKrullDim_ge_of_mv_shift_invariant P' hP'_ne hshift
  rw [ringKrullDim_quotient_map_equiv P eqv.toRingEquiv]
  exact hdim_ge

/-- Real-linearly independent integer vectors are `ℂ`-linearly independent. -/
private lemma linearIndependent_complex_of_real_int {m d : ℕ} (v : Fin d → (Fin m → ℤ))
    (hR : LinearIndependent ℝ (fun j => (fun r => (v j r : ℝ)))) :
    LinearIndependent ℂ (fun j => (fun r => (v j r : ℂ))) := by
  rw [Fintype.linearIndependent_iff] at hR ⊢
  intro c hc j
  have hre : ∑ i : Fin d, (c i).re • (fun r => (v i r : ℝ)) = 0 := by
    ext r
    have hcr := congrFun hc r
    have := congrArg Complex.re hcr
    simpa [Complex.re_sum, Complex.mul_re] using this
  have him : ∑ i : Fin d, (c i).im • (fun r => (v i r : ℝ)) = 0 := by
    ext r
    have hcr := congrFun hc r
    have := congrArg Complex.im hcr
    simpa [Complex.im_sum, Complex.mul_im] using this
  exact Complex.ext (hR _ hre j) (hR _ him j)

/-- Extend `y : Λ →+ (Fin (k - 1) → ℤ)` to an `ℝ`-linear map with kernel `ℝ ∙ b`. -/
private lemma exists_yReal_with_ker {k : ℕ} (hk : 2 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b)
    (y : Λ →+ (Fin (k - 1) → ℤ))
    (hy : ∀ s : Λ, y s = 0 ↔ ∃ m : ℤ, s = m • b) :
    ∃ yR : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin (k - 1) → ℝ),
      (∀ s : Λ, yR (s : EuclideanSpace ℝ (Fin k)) = fun r => (y s r : ℝ)) ∧
      Module.finrank ℝ (LinearMap.ker yR) = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin k), yR x = 0 ↔ x ∈ Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))} := by
  classical
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let bZ_raw := Module.Free.chooseBasis ℤ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = k := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
  let bZ : Module.Basis (Fin k) ℤ Λ :=
    bZ_raw.reindex (Fintype.equivFinOfCardEq hcard)
  let bR : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    bZ.ofZLatticeBasis ℝ Λ
  let yR : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin (k - 1) → ℝ) :=
    bR.constr ℝ fun j => fun r => (y (bZ j) r : ℝ)
  have hyR_on : ∀ s : Λ, yR (s : EuclideanSpace ℝ (Fin k)) = fun r => (y s r : ℝ) := by
    intro s
    have hs : s = ∑ j : Fin k, bZ.repr s j • bZ j := (bZ.sum_repr s).symm
    have hsR : (s : EuclideanSpace ℝ (Fin k)) = ∑ j : Fin k, (bZ.repr s j : ℝ) • bR j := by
      conv_lhs => rw [hs]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, Module.Basis.ofZLatticeBasis_apply]
    rw [hsR, map_sum]
    ext r
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, yR,
      Module.Basis.constr_basis]
    conv_rhs => rw [hs]
    rw [map_sum, Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
    push_cast; rfl
  -- Define `yQ : (Fin k → ℚ) →ₗ[ℚ] (Fin (k - 1) → ℚ)` with the same integer matrix
  let yQ : (Fin k → ℚ) →ₗ[ℚ] (Fin (k - 1) → ℚ) :=
    (Pi.basisFun ℚ (Fin k)).constr ℚ fun j => fun r => (y (bZ j) r : ℚ)
  have hyQ_apply : ∀ v : Fin k → ℚ, ∀ r : Fin (k - 1),
      yQ v r = ∑ j : Fin k, v j * (y (bZ j) r : ℚ) := by
    intro v r
    have hv : v = ∑ j : Fin k, v j • Pi.basisFun ℚ (Fin k) j :=
      ((Pi.basisFun ℚ (Fin k)).sum_repr v).symm
    conv_lhs => rw [hv]
    simp [yQ, Finset.sum_apply, Module.Basis.constr_basis]
  have hkerQ_le1 : Module.finrank ℚ (LinearMap.ker yQ) ≤ 1 := by
    let bCoord : Fin k → ℚ := fun j => (bZ.repr b j : ℚ)
    have hle : LinearMap.ker yQ ≤ Submodule.span ℚ {bCoord} := by
      intro v hv
      change yQ v = 0 at hv
      let D : ℕ := ∏ j : Fin k, (v j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (v j).pos
      have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have hex_int : ∀ j : Fin k, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * v j := fun j => by
        have hdvd : (v j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(v j).num * (q : ℤ), ?_⟩
        rw [hq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        have hden : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).pos.ne'
        have hnum : ((v j).num : ℚ) = v j * ((v j).den : ℚ) :=
          ((div_eq_iff hden).mp (Rat.num_div_den (v j)))
        rw [hnum]; ring
      choose z hz using hex_int
      let s : Λ := ∑ j : Fin k, z j • bZ j
      have hys : y s = 0 := by
        ext r
        have hsumQ : (y s r : ℚ) = 0 := by
          have h1 : (y s r : ℚ) = ∑ j : Fin k, (z j : ℚ) * (y (bZ j) r : ℚ) := by
            dsimp only [s]
            simp [map_sum, map_zsmul, Finset.sum_apply, zsmul_eq_mul]
          rw [h1]
          simp_rw [hz, mul_assoc, ← Finset.mul_sum, ← hyQ_apply v r, hv, Pi.zero_apply, mul_zero]
        exact_mod_cast hsumQ
      obtain ⟨m, hm⟩ := (hy s).mp hys
      have hrepr : ∀ j : Fin k, z j = m * bZ.repr b j := fun j => by
        have h1 : bZ.repr s j = z j := by
          dsimp only [s]; simp [map_sum, map_zsmul, Finsupp.single_apply]
        have h2 : bZ.repr s j = m * bZ.repr b j := by rw [hm, map_zsmul]; rfl
        rw [← h1, h2]
      have hv_eq : v = ((m : ℚ) / (D : ℚ)) • bCoord := by
        ext j
        have h1 : (D : ℚ) * v j = (m : ℚ) * bCoord j := by
          rw [← hz j, hrepr j, Int.cast_mul]
        have h2 : v j = ((m : ℚ) / (D : ℚ)) * bCoord j := by
          field_simp [hD_ne]; linarith
        simpa [Pi.smul_apply, smul_eq_mul] using h2
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc Module.finrank ℚ (LinearMap.ker yQ)
        ≤ Module.finrank ℚ (Submodule.span ℚ {bCoord}) := Submodule.finrank_mono hle
      _ ≤ 1 := by
          by_cases hb0 : bCoord = 0
          · rw [hb0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
          · rw [finrank_span_singleton hb0]
  have hrangeQ : k - 1 ≤ Module.finrank ℚ (LinearMap.range yQ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker yQ
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hrangeR : k - 1 ≤ Module.finrank ℝ (LinearMap.range yR) := by
    have hrangeQ_eq : Module.finrank ℚ (LinearMap.range yQ) = k - 1 := by
      have hle : Module.finrank ℚ (LinearMap.range yQ) ≤ k - 1 := by
        calc Module.finrank ℚ (LinearMap.range yQ)
            ≤ Module.finrank ℚ (Fin (k - 1) → ℚ) := Submodule.finrank_le _
          _ = k - 1 := by rw [Module.finrank_pi, Fintype.card_fin]
      omega
    have hsurjQ : Function.Surjective yQ := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by rw [hrangeQ_eq, Module.finrank_pi, Fintype.card_fin])
    -- For each `r : Fin (k - 1)`, pick `u_r` with `yQ u_r = Pi.single r 1`
    choose uQ huQ using fun r : Fin (k - 1) => hsurjQ (Pi.single r 1)
    let uR : Fin (k - 1) → EuclideanSpace ℝ (Fin k) := fun r =>
      ∑ j : Fin k, (uQ r j : ℝ) • bR j
    have hyR_uR : ∀ r : Fin (k - 1), yR (uR r) = Pi.single r 1 := fun r => by
      ext r'
      dsimp only [uR]
      rw [map_sum, Finset.sum_apply]
      have hQ : ∑ j : Fin k, uQ r j * (y (bZ j) r' : ℚ) = (Pi.single (M := fun _ => ℚ) r 1) r' := by
        rw [← hyQ_apply, huQ r]
      have hR_eq : (∑ j : Fin k, (uQ r j : ℝ) * (y (bZ j) r' : ℝ)) =
          ((Pi.single (M := fun _ => ℚ) r 1) r' : ℝ) := by
        exact_mod_cast hQ
      have hsingle : ((Pi.single (M := fun _ => ℚ) r 1) r' : ℝ) =
          (Pi.single (M := fun _ => ℝ) r 1) r' := by
        by_cases hrr : r' = r
        · subst hrr; simp
        · simp [Pi.single_apply, hrr]
      rw [← hsingle, ← hR_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [yR, Module.Basis.constr_basis]
    have hsurjR : LinearMap.range yR = ⊤ := by
      rw [eq_top_iff]
      intro w _
      refine ⟨∑ r : Fin (k - 1), w r • uR r, ?_⟩
      rw [map_sum]
      ext r'
      simp [hyR_uR, Pi.single_apply]
    rw [hsurjR, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hkerR_le1 : Module.finrank ℝ (LinearMap.ker yR) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker yR
    rw [finrank_euclideanSpace_fin] at hrn
    omega
  have hb_ker : (b : EuclideanSpace ℝ (Fin k)) ∈ LinearMap.ker yR := by
    change yR (b : EuclideanSpace ℝ (Fin k)) = 0
    rw [hyR_on b]
    have hyb : y b = 0 := (hy b).mpr ⟨1, by simp⟩
    ext r; simp [hyb]
  have hspan_le : Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))} ≤ LinearMap.ker yR :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb_ker)
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))}) = 1 :=
    finrank_span_singleton hb.1
  have hkerR_eq : LinearMap.ker yR = Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))} := by
    have hdim_eq : Module.finrank ℝ (Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))}) =
        Module.finrank ℝ (LinearMap.ker yR) := by
      have hge : 1 ≤ Module.finrank ℝ (LinearMap.ker yR) := by
        calc 1 = Module.finrank ℝ (Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))}) := hspan_dim.symm
          _ ≤ Module.finrank ℝ (LinearMap.ker yR) := Submodule.finrank_mono hspan_le
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hspan_le hdim_eq).symm
  refine ⟨yR, hyR_on, by rw [hkerR_eq, hspan_dim], fun x => ?_⟩
  rw [← LinearMap.mem_ker, hkerR_eq]

/-- Build a saturated sublattice `Λ'` of `Λ` on any `ℝ`-subspace `W` spanned by elements of `Λ`
and containing `b`. -/
private lemma exists_saturated_sublattice_of_span_subset {k : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (hbW : (b : EuclideanSpace ℝ (Fin k)) ∈ W)
    (hW_span : W ≤ Submodule.span ℝ ((W : Set (EuclideanSpace ℝ (Fin k))) ∩ (Λ : Set (EuclideanSpace ℝ (Fin k))))) :
    let i := Module.finrank ℝ W
    ∃ (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
      (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
      IsSaturatedSublattice Λ b ι' Λ' ∧
      ∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ∈ W → ∃ w' ∈ Λ', (s : EuclideanSpace ℝ (Fin k)) = ι' w' := by
  intro i
  let eW : OrthonormalBasis (Fin i) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivFinOfCardEq (by simp [i]))
  let ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    W.subtypeₗᵢ.comp eW.repr.symm.toLinearIsometry
  have hrange : Set.range ι' = (W : Set (EuclideanSpace ℝ (Fin k))) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact (eW.repr.symm v).2
    · intro hx
      exact ⟨eW.repr ⟨x, hx⟩, by simp [ι']⟩
  let Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)) := ZLattice.comap ℝ Λ ι'.toLinearMap
  have hdisc' : DiscreteTopology Λ' :=
    ZLattice.comap_discreteTopology ℝ Λ ι'.continuous ι'.injective
  have hspan_top : Submodule.span ℝ (Λ' : Set (EuclideanSpace ℝ (Fin i))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hvW : ι' v ∈ W := (eW.repr.symm v).2
    have hv_span := hW_span hvW
    have hmap : Submodule.span ℝ ((W : Set (EuclideanSpace ℝ (Fin k))) ∩ (Λ : Set (EuclideanSpace ℝ (Fin k)))) ≤
        Submodule.map ι'.toLinearMap (Submodule.span ℝ (Λ' : Set (EuclideanSpace ℝ (Fin i)))) := by
      rw [Submodule.span_le]
      rintro x ⟨hxW, hxΛ⟩
      have hxR : x ∈ Set.range ι' := by rwa [hrange]
      rcases hxR with ⟨u, rfl⟩
      exact ⟨u, Submodule.subset_span hxΛ, rfl⟩
    rcases hmap hv_span with ⟨u, hu, huv⟩
    have heq : u = v := ι'.injective huv
    rwa [← heq]
  have hlat' : IsZLattice ℝ Λ' := ⟨hspan_top⟩
  refine ⟨ι', Λ', hdisc', hlat', ?_, ?_⟩
  · refine ⟨fun x hx => hx, fun x hx => hx, ?_⟩
    have hbR : (b : EuclideanSpace ℝ (Fin k)) ∈ Set.range ι' := by rwa [hrange]
    rcases hbR with ⟨b', hb'⟩
    exact ⟨b', by change ι' b' ∈ Λ; rw [hb']; exact b.2, hb'⟩
  · intro s hsW
    have hsR : (s : EuclideanSpace ℝ (Fin k)) ∈ Set.range ι' := by rwa [hrange]
    rcases hsR with ⟨w', hw'⟩
    exact ⟨w', by change ι' w' ∈ Λ; rw [hw']; exact s.2, hw'.symm⟩

private lemma stabilizer_sublattice_of_y_dim {k d m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b)
    (y : Λ →+ (Fin (k - 1) → ℤ))
    (yR : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin (k - 1) → ℝ))
    (hyR_on : ∀ s : Λ, yR (s : EuclideanSpace ℝ (Fin k)) = fun r => (y s r : ℝ))
    (hkerR_dim : Module.finrank ℝ (LinearMap.ker yR) = 1)
    (hkerR_iff : ∀ x : EuclideanSpace ℝ (Fin k), yR x = 0 ↔ x ∈ Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))})
    (Stab : Set Λ)
    (hd : Module.finrank ℝ (Submodule.span ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)) = d)
    (hdm : d + 1 ≤ m) :
    ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ m)
      (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
      (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
      IsSaturatedSublattice Λ b ι' Λ' ∧
      ∀ s ∈ Stab, ∃ w' ∈ Λ', (s : EuclideanSpace ℝ (Fin k)) = ι' w' := by
  let U_R : Submodule ℝ (Fin (k - 1) → ℝ) :=
    Submodule.span ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    Submodule.span ℝ (({(b : EuclideanSpace ℝ (Fin k))}) ∪
      ((Subtype.val : Λ → EuclideanSpace ℝ (Fin k)) '' Stab))
  have hbW : (b : EuclideanSpace ℝ (Fin k)) ∈ W := Submodule.subset_span (Or.inl rfl)
  have hStabW : ∀ s ∈ Stab, (s : EuclideanSpace ℝ (Fin k)) ∈ W := fun s hs =>
    Submodule.subset_span (Or.inr ⟨s, hs, rfl⟩)
  have hW_span : W ≤ Submodule.span ℝ ((W : Set (EuclideanSpace ℝ (Fin k))) ∩ (Λ : Set (EuclideanSpace ℝ (Fin k)))) := by
    rw [Submodule.span_le]
    rintro x (rfl | ⟨s, hs, rfl⟩)
    · exact Submodule.subset_span ⟨hbW, b.2⟩
    · exact Submodule.subset_span ⟨hStabW s hs, s.2⟩
  have hi_pos : 1 ≤ Module.finrank ℝ W := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))}) = 1 :=
      finrank_span_singleton hb.1
    exact h1 ▸ Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbW))
  have hi_le : Module.finrank ℝ W ≤ m := by
    let yW : W →ₗ[ℝ] (Fin (k - 1) → ℝ) := yR.comp W.subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker yW
    have hker_le : Module.finrank ℝ (LinearMap.ker yW) ≤ 1 := by
      let fker : LinearMap.ker yW →ₗ[ℝ] LinearMap.ker yR :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hle := LinearMap.finrank_le_finrank_of_injective (f := fker)
        (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) hab)))
      omega
    have hrange_le : LinearMap.range yW ≤ U_R := by
      rintro _ ⟨⟨x, hxW⟩, rfl⟩
      change yR x ∈ U_R
      have hW_le : W ≤ U_R.comap yR := by
        rw [Submodule.span_le]
        rintro z (rfl | ⟨s, hs, rfl⟩)
        · change yR (b : EuclideanSpace ℝ (Fin k)) ∈ U_R
          rw [(hkerR_iff _).mpr (Submodule.subset_span rfl)]
          exact U_R.zero_mem
        · change yR (s : EuclideanSpace ℝ (Fin k)) ∈ U_R
          rw [hyR_on s]
          exact Submodule.subset_span ⟨s, hs, rfl⟩
      exact hW_le hxW
    have hrange_dim : Module.finrank ℝ (LinearMap.range yW) ≤ d := by
      rw [← hd]; exact Submodule.finrank_mono hrange_le
    omega
  obtain ⟨ι', Λ', hdisc', hlat', hsat, hcov⟩ :=
    exists_saturated_sublattice_of_span_subset Λ b W hbW hW_span
  exact ⟨Module.finrank ℝ W, hi_pos, hi_le, ι', Λ', hdisc', hlat', hsat,
    fun s hs => hcov s (hStabW s hs)⟩

private lemma stabilizer_dim_case_a {k w d : ℕ} (hk : 2 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ)
    (y : Λ →+ (Fin (k - 1) → ℤ))
    (yR : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin (k - 1) → ℝ))
    (hyR_on : ∀ s : Λ, yR (s : EuclideanSpace ℝ (Fin k)) = fun r => (y s r : ℝ))
    (hkerR_iff : ∀ x : EuclideanSpace ℝ (Fin k), yR x = 0 ↔ x ∈ Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))})
    (ψ_C : Multiplicative Λ →* ℂˣ)
    (hψ_C : NotRootOfUnity (ψ_C (Multiplicative.ofAdd b) : ℂ))
    (P : Ideal (G_ring k)) [P.IsPrime]
    (hdim : ringKrullDim (G_ring k ⧸ P) = ((w : ℕ∞) : WithBot ℕ∞))
    (Stab : Set Λ)
    (hStab_def : ∀ s : Λ, s ∈ Stab ↔ P.comap (τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) :
      G_ring k →+* G_ring k) = P)
    (hStab_zero : (0 : Λ) ∈ Stab)
    (hStab_add : ∀ {s₁ s₂ : Λ}, s₁ ∈ Stab → s₂ ∈ Stab → s₁ + s₂ ∈ Stab)
    (hStab_nsmul : ∀ (n : ℕ) {s : Λ}, s ∈ Stab → n • s ∈ Stab)
    (hStab_zsmul : ∀ (m : ℤ) {s : Λ}, s ∈ Stab → m • s ∈ Stab)
    (hd : Module.finrank ℝ (Submodule.span ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)) = d)
    (s_bas : Fin d → Λ) (hs_bas_stab : ∀ j, s_bas j ∈ Stab)
    (hs_bas_liC : LinearIndependent ℂ (fun j => fun r => (y (s_bas j) r : ℂ)))
    (hnVert : P ≠ (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin k)),
      Module.finrank ℝ V ≤ w ∧
      ∀ s ∈ Stab, (s : EuclideanSpace ℝ (Fin k)) ∈ V := by
  classical
  let U_R : Submodule ℝ (Fin (k - 1) → ℝ) :=
    Submodule.span ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)
  have hroot : ∀ s ∈ Stab, ∃ n : ℕ, 0 < n ∧ (ψ_C (Multiplicative.ofAdd s) : ℂ) ^ n = 1 := by
    intro s hs
    by_contra hnr
    push Not at hnr
    have hinv : ∀ g ∈ P, τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) g ∈ P := by
      intro g hg
      have hcomap := (hStab_def s).mp hs
      change g ∈ P.comap (τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) :
        G_ring k →+* G_ring k)
      rwa [hcomap]
    exact hnVert (claim3a_nonroot_forces_vertical hk P (fun r => (y s r : ℂ))
      (ψ_C (Multiplicative.ofAdd s)) hnr hinv)
  choose n_bas hn_pos hn_pow using fun j : Fin d => hroot (s_bas j) (hs_bas_stab j)
  let v_scaled : Fin d → (Fin (k - 1) → ℂ) := fun j =>
    fun r => (y (n_bas j • s_bas j) r : ℂ)
  have hv_scaled_eq : ∀ j : Fin d, v_scaled j = (n_bas j : ℂ) • (fun r => (y (s_bas j) r : ℂ)) := by
    intro j; ext r; simp [v_scaled, map_nsmul]
  have hv_scaled_liC : LinearIndependent ℂ v_scaled := by
    rw [Fintype.linearIndependent_iff] at hs_bas_liC ⊢
    intro c hc j
    have h0 : ∑ i : Fin d, (c i * (n_bas i : ℂ)) • (fun r => (y (s_bas i) r : ℂ)) = 0 := by
      simpa [hv_scaled_eq, mul_smul] using hc
    have hcj := hs_bas_liC _ h0 j
    exact (mul_eq_zero.mp hcj).resolve_right (Nat.cast_ne_zero.mpr (hn_pos j).ne')
  have hinv_G : ∀ j : Fin d, P.comap (τG hk (v_scaled j) 1 : G_ring k →+* G_ring k) = P := by
    intro j
    have hmem := (hStab_def (n_bas j • s_bas j)).mp (hStab_nsmul (n_bas j) (hs_bas_stab j))
    have hψ1 : ψ_C (Multiplicative.ofAdd (n_bas j • s_bas j)) = 1 := by
      ext
      have hmul : ψ_C (Multiplicative.ofAdd (n_bas j • s_bas j)) =
          (ψ_C (Multiplicative.ofAdd (s_bas j))) ^ (n_bas j) := by
        change ψ_C ((Multiplicative.ofAdd (s_bas j)) ^ (n_bas j)) = _
        exact map_pow ψ_C _ _
      rw [hmul, Units.val_pow_eq_pow_val, hn_pow j, Units.val_one]
    rw [hψ1] at hmem
    exact hmem
  have hd_le_w : d ≤ w := by
    have hle := stab_dim_le_of_G hk P (Ideal.IsPrime.ne_top inferInstance) v_scaled hv_scaled_liC hinv_G
    rw [hdim] at hle
    exact_mod_cast hle
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    Submodule.span ℝ ((Subtype.val : Λ → EuclideanSpace ℝ (Fin k)) '' Stab)
  refine ⟨V, ?_, fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩⟩
  have hV_le_d : Module.finrank ℝ V ≤ d := by
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
      exists_linearIndependent ℝ ((Subtype.val : Λ → EuclideanSpace ℝ (Fin k)) '' Stab)
    haveI : Finite t := ht_li.finite
    have hfin : t.Finite := Set.toFinite t
    let t_fin : Finset (EuclideanSpace ℝ (Fin k)) := hfin.toFinset
    have ht_eq : (t_fin : Set (EuclideanSpace ℝ (Fin k))) = t := Set.Finite.coe_toFinset hfin
    have hcard_V : Module.finrank ℝ V = t_fin.card := by
      haveI : Fintype t := hfin.fintype
      have hbr := Module.Basis.span ht_li
      have hfd := Module.finrank_eq_card_basis hbr
      rw [Subtype.range_coe, ht_span] at hfd
      change Module.finrank ℝ V = Fintype.card t at hfd
      have hcard_t : Fintype.card t = t_fin.card := by
        simpa [t_fin] using (Fintype.card_ofFinset t_fin (fun x => Set.Finite.mem_toFinset hfin)).symm
      omega
    let m := t_fin.card
    let e_t : Fin m ≃ t_fin := t_fin.equivFin.symm
    have hmem : ∀ j : Fin m, (e_t j).1 ∈ (Subtype.val : Λ → EuclideanSpace ℝ (Fin k)) '' Stab := fun j =>
      ht_sub (by rw [← ht_eq]; exact (e_t j).2)
    choose g hg_stab hg_eq using hmem
    have hg_liR : LinearIndependent ℝ (fun j : Fin m => (g j : EuclideanSpace ℝ (Fin k))) := by
      have hcomp : (fun j : Fin m => (g j : EuclideanSpace ℝ (Fin k))) =
          (fun x : t => (x : EuclideanSpace ℝ (Fin k))) ∘
            (fun j => ⟨(e_t j).1, by rw [← ht_eq]; exact (e_t j).2⟩) :=
        funext fun j => hg_eq j
      rw [hcomp]
      refine ht_li.comp _ fun j₁ j₂ hjj => e_t.injective (Subtype.ext (congrArg (fun x : t => x.1) hjj))
    have hli_yR : LinearIndependent ℝ (fun j : Fin m => (fun r => (y (g j) r : ℝ))) := by
      by_contra hdep
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨c, hc_sum, j₀, hcj₀⟩ := hdep
      let x : EuclideanSpace ℝ (Fin k) := ∑ j : Fin m, c j • (g j : EuclideanSpace ℝ (Fin k))
      have hx_ne : x ≠ 0 := fun hx0 =>
        hcj₀ (Fintype.linearIndependent_iff.mp hg_liR c hx0 j₀)
      have hyRx : yR x = 0 := by
        dsimp only [x]
        rw [map_sum]
        simp_rw [map_smul, hyR_on]
        exact hc_sum
      have hx_span_b := (hkerR_iff x).mp hyRx
      rcases Submodule.mem_span_singleton.mp hx_span_b with ⟨α, hα⟩
      have hα_ne : α ≠ 0 := fun h0 => hx_ne (by rw [← hα, h0, zero_smul])
      have hb_in : (b : EuclideanSpace ℝ (Fin k)) ∈ Submodule.span ℝ (Set.range fun j : Fin m => (g j : EuclideanSpace ℝ (Fin k))) := by
        have hx_in : x ∈ Submodule.span ℝ (Set.range fun j : Fin m => (g j : EuclideanSpace ℝ (Fin k))) :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hb_eq : (b : EuclideanSpace ℝ (Fin k)) = α⁻¹ • x := by
          rw [← hα, inv_smul_smul₀ hα_ne]
        rw [hb_eq]
        exact Submodule.smul_mem _ _ hx_in
      haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
      haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
      have hcard_b : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = k := by
        rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ, finrank_euclideanSpace_fin]
      let bZ : Module.Basis (Fin k) ℤ Λ :=
        (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivFinOfCardEq hcard_b)
      let bR : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := bZ.ofZLatticeBasis ℝ Λ
      let T_Q : (Fin m → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
        (Pi.basisFun ℚ (Fin m)).constr ℚ fun j => fun i => (bZ.repr (g j) i : ℚ)
      let b_Q : Fin k → ℚ := fun i => (bZ.repr b i : ℚ)
      have hb_Q_mem : b_Q ∈ LinearMap.range T_Q := by
        by_contra hnot
        obtain ⟨φ, hφ_b, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
        let wvec : Fin k → ℚ := fun i => φ (Pi.single i 1)
        have hφ_apply : ∀ v : Fin k → ℚ, φ v = ∑ i : Fin k, v i * wvec i := fun v => by
          have hv : v = ∑ i : Fin k, v i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
          conv_lhs => rw [hv]
          simp [map_sum, map_smul, wvec]
        have hw_g : ∀ j : Fin m, ∑ i : Fin k, (bZ.repr (g j) i : ℝ) * (wvec i : ℝ) = 0 := fun j => by
          have hQ0 : ∑ i : Fin k, (bZ.repr (g j) i : ℚ) * wvec i = 0 := by
            rw [← hφ_apply]
            have hmem : (fun i => (bZ.repr (g j) i : ℚ)) ∈ LinearMap.range T_Q :=
              ⟨Pi.basisFun ℚ (Fin m) j, Module.Basis.constr_basis _ _ _ _⟩
            exact LinearMap.mem_ker.mp (hφ_ker hmem)
          exact_mod_cast hQ0
        have hw_b : ∑ i : Fin k, (bZ.repr b i : ℝ) * (wvec i : ℝ) ≠ 0 := by
          intro hR0
          have hQ0 : ∑ i : Fin k, (bZ.repr b i : ℚ) * wvec i = 0 := by exact_mod_cast hR0
          rw [← hφ_apply] at hQ0
          exact hφ_b hQ0
        let ψ_R : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ := bR.constr ℝ fun i => (wvec i : ℝ)
        have hψ_on : ∀ s : Λ, ψ_R (s : EuclideanSpace ℝ (Fin k)) =
            ∑ i : Fin k, (bZ.repr s i : ℝ) * (wvec i : ℝ) := fun s => by
          have hs : (s : EuclideanSpace ℝ (Fin k)) = ∑ i : Fin k, (bZ.repr s i : ℝ) • bR i := by
            conv_lhs => rw [← bZ.sum_repr s]
            rw [Submodule.coe_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, Module.Basis.ofZLatticeBasis_apply]
          rw [hs, map_sum]
          simp [ψ_R, Module.Basis.constr_basis]
        have hle_ker : Submodule.span ℝ (Set.range fun j : Fin m => (g j : EuclideanSpace ℝ (Fin k))) ≤
            LinearMap.ker ψ_R := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          change ψ_R (g j : EuclideanSpace ℝ (Fin k)) = 0
          rw [hψ_on (g j)]; exact hw_g j
        have hb_zero : ψ_R (b : EuclideanSpace ℝ (Fin k)) = 0 := LinearMap.mem_ker.mp (hle_ker hb_in)
        rw [hψ_on b] at hb_zero
        exact hw_b hb_zero
      rcases hb_Q_mem with ⟨q, hq⟩
      let D : ℕ := ∏ j : Fin m, (q j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (q j).pos
      have hex_int : ∀ j : Fin m, ∃ a : ℤ, (a : ℚ) = (D : ℚ) * q j := fun j => by
        have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        rcases hdvd with ⟨u, hu⟩
        refine ⟨(q j).num * (u : ℤ), ?_⟩
        rw [hu, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        have hden : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).pos.ne'
        have hnum : ((q j).num : ℚ) = q j * ((q j).den : ℚ) :=
          ((div_eq_iff hden).mp (Rat.num_div_den (q j)))
        rw [hnum]; ring
      choose a ha using hex_int
      have hDb : D • b = ∑ j : Fin m, a j • g j := by
        apply bZ.repr.injective
        ext i
        have h1 : bZ.repr (D • b) i = (D : ℤ) * bZ.repr b i := by simp
        have h2 : bZ.repr (∑ j : Fin m, a j • g j) i = ∑ j : Fin m, a j * bZ.repr (g j) i := by
          simp [map_sum, map_zsmul]
        rw [h1, h2]
        have hQ_eq : ((D : ℤ) * bZ.repr b i : ℚ) = ∑ j : Fin m, (a j : ℚ) * (bZ.repr (g j) i : ℚ) := by
          have hqi := congrFun hq i
          have hT : T_Q q i = ∑ j : Fin m, q j * (bZ.repr (g j) i : ℚ) := by
            have hq' : q = ∑ j : Fin m, q j • Pi.basisFun ℚ (Fin m) j :=
              ((Pi.basisFun ℚ (Fin m)).sum_repr q).symm
            conv_lhs => rw [hq']
            simp [T_Q, Finset.sum_apply, Module.Basis.constr_basis]
          rw [hT] at hqi
          simp_rw [ha, mul_assoc, ← Finset.mul_sum, hqi]
          simp [b_Q]
        exact_mod_cast hQ_eq
      have hDb_stab : D • b ∈ Stab := by
        rw [hDb]
        have hfin_sum : ∀ (S : Finset (Fin m)), (∑ j ∈ S, a j • g j) ∈ Stab := fun S => by
          induction S using Finset.induction_on with
          | empty => simpa using hStab_zero
          | insert j S hj ih =>
            rw [Finset.sum_insert hj]
            exact hStab_add (hStab_zsmul (a j) (hg_stab j)) ih
        exact hfin_sum Finset.univ
      obtain ⟨n, hn_pos, hn_pow⟩ := hroot (D • b) hDb_stab
      have hpow_b : (ψ_C (Multiplicative.ofAdd b) : ℂ) ^ (D * n) = 1 := by
        rw [pow_mul]
        have hDmul : (ψ_C (Multiplicative.ofAdd (D • b)) : ℂ) =
            (ψ_C (Multiplicative.ofAdd b) : ℂ) ^ D := by
          change (ψ_C ((Multiplicative.ofAdd b) ^ D) : ℂ) = _
          rw [map_pow, Units.val_pow_eq_pow_val]
        rw [← hDmul, hn_pow]
      exact hψ_C (D * n) (Nat.mul_pos hD_pos hn_pos) hpow_b
    have hmem_U : ∀ j : Fin m, (fun r => (y (g j) r : ℝ)) ∈ U_R := fun j =>
      Submodule.subset_span ⟨g j, hg_stab j, rfl⟩
    let vU : Fin m → U_R := fun j => ⟨fun r => (y (g j) r : ℝ), hmem_U j⟩
    have hvU_li : LinearIndependent ℝ vU := by
      rw [Fintype.linearIndependent_iff] at hli_yR ⊢
      intro c hc j
      have hc' : ∑ i : Fin m, c i • (fun r => (y (g i) r : ℝ)) = 0 := by
        simpa [vU] using congrArg Subtype.val hc
      exact hli_yR c hc' j
    have hm_le : m ≤ d := by
      have hle := hvU_li.fintype_card_le_finrank
      rw [Fintype.card_fin] at hle
      simpa [U_R, hd] using hle
    omega
  omega

private lemma stabilizer_dim_case_b {k w d : ℕ} (hk : 2 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b)
    (y : Λ →+ (Fin (k - 1) → ℤ))
    (yR : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin (k - 1) → ℝ))
    (hyR_on : ∀ s : Λ, yR (s : EuclideanSpace ℝ (Fin k)) = fun r => (y s r : ℝ))
    (hkerR_dim : Module.finrank ℝ (LinearMap.ker yR) = 1)
    (hkerR_iff : ∀ x : EuclideanSpace ℝ (Fin k), yR x = 0 ↔ x ∈ Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))})
    (ψ_C : Multiplicative Λ →* ℂˣ)
    (P : Ideal (G_ring k)) [P.IsPrime]
    (hdim : ringKrullDim (G_ring k ⧸ P) = ((w : ℕ∞) : WithBot ℕ∞))
    (Stab : Set Λ)
    (hStab_def : ∀ s : Λ, s ∈ Stab ↔ P.comap (τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) :
      G_ring k →+* G_ring k) = P)
    (hd : Module.finrank ℝ (Submodule.span ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)) = d)
    (s_bas : Fin d → Λ) (hs_bas_stab : ∀ j, s_bas j ∈ Stab)
    (hs_bas_liC : LinearIndependent ℂ (fun j => fun r => (y (s_bas j) r : ℂ)))
    (hVert : P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k))
    (hDeriv : ∀ g ∈ P, D_G hk g ∈ P) :
    2 ≤ w ∧
    ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ w - 1)
      (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
      (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
      IsSaturatedSublattice Λ b ι' Λ' ∧
      ∀ s ∈ Stab, ∃ w' ∈ Λ', (s : EuclideanSpace ℝ (Fin k)) = ι' w' := by
  have hP_Y := claim1_deriv_invariant_ideal hk P hDeriv
  let P_Y : Ideal (MvPolynomial (Fin (k - 1)) ℂ) :=
    P.comap (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k)
  haveI : P_Y.IsPrime := Ideal.IsPrime.comap _
  let P_YU : Ideal (MvPolynomial (Fin k) ℂ) :=
    P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)
  haveI : P_YU.IsPrime := Ideal.IsPrime.comap _
  have hP_YU_eq : P_YU = P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ) := by
    refine le_antisymm ?_ ?_
    · intro q hq
      have hqG : embYU_G hk q ∈ P := hq
      let heqv := G_ring_quot_map_embYU_equiv hk
        (P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ))
      have hmap_eq : (P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)).map
          (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) = P := by
        rw [Ideal.map_map]
        have hcomp : (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k).comp
            (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ) =
            (embY_G hk : MvPolynomial (Fin (k - 1)) ℂ →+* G_ring k) :=
          RingHom.ext fun p => congrArg (fun f : MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] G_ring k => f p)
            (embYU_G_comp_embY_to_YU hk)
        rw [hcomp, ← hP_Y]
      have hzero : Ideal.Quotient.mk ((P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)).map
          (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) (embYU_G hk q) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_eq]; exact hqG
      have heqv_q := congrArg heqv hzero
      rw [map_zero] at heqv_q
      have h_img : heqv (Ideal.Quotient.mk _ (embYU_G hk q)) =
          toAway (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸
              P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)))
            (Polynomial.C (Ideal.Quotient.mk _ q)) :=
        G_ring_quot_map_embYU_equiv_apply_embYU hk
          (P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)) q
      rw [h_img] at heqv_q
      haveI : IsDomain (MvPolynomial (Fin k) ℂ ⧸
          P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)) :=
        (YU_quot_map_embY_equiv hk P_Y).toMulEquiv.isDomain _
      have hinj : Function.Injective (toAway (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸
          P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)))) :=
        IsLocalization.injective
          (M := Submonoid.powers (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸
            P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ))))
          _ (fun z hz => by
          change ∃ n : ℕ, Polynomial.X ^ n = z at hz
          rcases hz with ⟨n, rfl⟩
          exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero))
      have hC0 : Polynomial.C (Ideal.Quotient.mk
          (P_Y.map (embY_to_YU hk : MvPolynomial (Fin (k - 1)) ℂ →+* MvPolynomial (Fin k) ℂ)) q) = 0 :=
        hinj (by simpa using heqv_q)
      exact Ideal.Quotient.eq_zero_iff_mem.mp (Polynomial.C_eq_zero.mp hC0)
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change embYU_G hk (embY_to_YU hk p) ∈ P
      have hcomp : embYU_G hk (embY_to_YU hk p) = embY_G hk p :=
        congrArg (fun f : MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] G_ring k => f p)
          (embYU_G_comp_embY_to_YU hk)
      rw [hcomp]; exact hp
  let heqv_G : (G_ring k ⧸ P) ≃+*
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ P_YU)) :=
    (idealQuotientEquivOfEq hVert).trans (G_ring_quot_map_embYU_equiv hk P_YU)
  have hdim_laurent : ringKrullDim (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ P_YU))) =
      ((w : ℕ∞) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv heqv_G, hdim]
  obtain ⟨hw1, hdim_YU⟩ := ringKrullDim_of_laurent_eq_nat hdim_laurent
  let heqv_YU : (MvPolynomial (Fin k) ℂ ⧸ P_YU) ≃+*
      Polynomial (MvPolynomial (Fin (k - 1)) ℂ ⧸ P_Y) :=
    (idealQuotientEquivOfEq hP_YU_eq).trans (YU_quot_map_embY_equiv hk P_Y)
  have hdim_poly : ringKrullDim (Polynomial (MvPolynomial (Fin (k - 1)) ℂ ⧸ P_Y)) =
      (((w - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv heqv_YU, hdim_YU]
  rw [Polynomial.ringKrullDim_of_isNoetherianRing] at hdim_poly
  have hw2 : 2 ≤ w := by
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (k - 1)) ℂ ⧸ P_Y) :=
      ringKrullDim_nonneg_of_nontrivial
    have h1 : (1 : WithBot ℕ∞) ≤ (((w - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
      rw [← hdim_poly]; exact le_add_of_nonneg_left h0
    have h1' : 1 ≤ w - 1 := by exact_mod_cast h1
    omega
  have hdim_Y : ringKrullDim (MvPolynomial (Fin (k - 1)) ℂ ⧸ P_Y) =
      (((w - 2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    cases hval : ringKrullDim (MvPolynomial (Fin (k - 1)) ℂ ⧸ P_Y) with
    | bot =>
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (k - 1)) ℂ ⧸ P_Y) :=
        ringKrullDim_nonneg_of_nontrivial
      rw [hval] at h0; exact absurd h0 (by simp)
    | coe e =>
      cases e with
      | top =>
        rw [hval] at hdim_poly
        have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) = (((w - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
          simpa using hdim_poly
        exact absurd (WithBot.coe_inj.mp htop) (WithTop.top_ne_coe)
      | coe n =>
        rw [hval] at hdim_poly
        have hnat : n + 1 = w - 1 := by
          have : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = (((w - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
            simpa using hdim_poly
          exact_mod_cast this
        have hn : n = w - 2 := by omega
        subst hn; rfl
  have hinv_Y : ∀ j : Fin d,
      P_Y.comap ((MvPolynomial.aeval (R := ℂ) (fun r => MvPolynomial.X r + MvPolynomial.C (y (s_bas j) r : ℂ))).toRingHom) = P_Y := by
    intro j
    ext p
    change embY_G hk (MvPolynomial.aeval (R := ℂ) _ p) ∈ P ↔ embY_G hk p ∈ P
    have hcomm : embY_G hk (MvPolynomial.aeval (R := ℂ) (fun r => MvPolynomial.X r + MvPolynomial.C (y (s_bas j) r : ℂ)) p) =
        τG hk (fun r => (y (s_bas j) r : ℂ)) (ψ_C (Multiplicative.ofAdd (s_bas j))) (embY_G hk p) := by
      have hcomp : (embY_G hk).comp (MvPolynomial.aeval (R := ℂ)
          (fun r => MvPolynomial.X r + MvPolynomial.C (y (s_bas j) r : ℂ))) =
          (τG hk (fun r => (y (s_bas j) r : ℂ)) (ψ_C (Multiplicative.ofAdd (s_bas j)))).toAlgHom.comp (embY_G hk) := by
        refine MvPolynomial.algHom_ext fun r => ?_
        dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
        rw [MvPolynomial.aeval_X]
        change toG k (embY hk (MvPolynomial.X r + MvPolynomial.C (y (s_bas j) r : ℂ))) =
          τG hk _ _ (toG k (embY hk (MvPolynomial.X r)))
        rw [τG_toG, map_add]
        have hC_emb : embY hk (MvPolynomial.C (y (s_bas j) r : ℂ)) =
            MvPolynomial.C (y (s_bas j) r : ℂ) := MvPolynomial.aeval_C _ _
        rw [hC_emb]
        congr 1
        unfold embY
        rw [MvPolynomial.aeval_X]
        have hτ := τP_hom_y hk (fun r => (y (s_bas j) r : ℂ)) (ψ_C (Multiplicative.ofAdd (s_bas j))) r
        exact hτ.symm
      exact congrArg (fun f : MvPolynomial (Fin (k - 1)) ℂ →ₐ[ℂ] G_ring k => f p) hcomp
    rw [hcomm]
    have hsj := (hStab_def (s_bas j)).mp (hs_bas_stab j)
    change embY_G hk p ∈ P.comap (τG hk (fun r => (y (s_bas j) r : ℂ))
      (ψ_C (Multiplicative.ofAdd (s_bas j))) : G_ring k →+* G_ring k) ↔ embY_G hk p ∈ P
    rw [hsj]
  have hd_le : d ≤ w - 2 := by
    have hle := stab_dim_le_of_Y hk P_Y (Ideal.IsPrime.ne_top inferInstance)
      (fun j r => (y (s_bas j) r : ℂ)) hs_bas_liC hinv_Y
    rw [hdim_Y] at hle
    exact_mod_cast hle
  exact ⟨hw2, stabilizer_sublattice_of_y_dim Λ b hb y yR hyR_on hkerR_dim hkerR_iff Stab hd (by omega)⟩

private lemma stabilizer_dim_case_c {k w d : ℕ} (hk : 2 ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b)
    (y : Λ →+ (Fin (k - 1) → ℤ))
    (yR : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin (k - 1) → ℝ))
    (hyR_on : ∀ s : Λ, yR (s : EuclideanSpace ℝ (Fin k)) = fun r => (y s r : ℝ))
    (hkerR_dim : Module.finrank ℝ (LinearMap.ker yR) = 1)
    (hkerR_iff : ∀ x : EuclideanSpace ℝ (Fin k), yR x = 0 ↔ x ∈ Submodule.span ℝ {(b : EuclideanSpace ℝ (Fin k))})
    (ψ_C : Multiplicative Λ →* ℂˣ)
    (P : Ideal (G_ring k)) [P.IsPrime]
    (hdim : ringKrullDim (G_ring k ⧸ P) = ((w : ℕ∞) : WithBot ℕ∞))
    (Stab : Set Λ)
    (hStab_def : ∀ s : Λ, s ∈ Stab ↔ P.comap (τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) :
      G_ring k →+* G_ring k) = P)
    (hd : Module.finrank ℝ (Submodule.span ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)) = d)
    (s_bas : Fin d → Λ) (hs_bas_stab : ∀ j, s_bas j ∈ Stab)
    (hs_bas_liC : LinearIndependent ℂ (fun j => fun r => (y (s_bas j) r : ℂ)))
    (hVert : P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
      (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) :
    1 ≤ w ∧
    (w = k ∨
      ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ w)
        (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
        (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
        (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
        IsSaturatedSublattice Λ b ι' Λ' ∧
        ∀ s ∈ Stab, ∃ w' ∈ Λ', (s : EuclideanSpace ℝ (Fin k)) = ι' w') := by
  let P_YU : Ideal (MvPolynomial (Fin k) ℂ) :=
    P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)
  haveI : P_YU.IsPrime := Ideal.IsPrime.comap _
  let heqv_G : (G_ring k ⧸ P) ≃+*
      Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ P_YU)) :=
    (idealQuotientEquivOfEq hVert).trans (G_ring_quot_map_embYU_equiv hk P_YU)
  have hdim_laurent : ringKrullDim (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ P_YU))) =
      ((w : ℕ∞) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv heqv_G, hdim]
  obtain ⟨hw1, hdim_YU⟩ := ringKrullDim_of_laurent_eq_nat hdim_laurent
  refine ⟨hw1, ?_⟩
  by_cases hwk : w = k
  · exact Or.inl hwk
  · refine Or.inr ?_
    have hinv_YU : ∀ j : Fin d,
        P_YU.comap (τYU_hom hk (fun r => (y (s_bas j) r : ℂ)) :
          MvPolynomial (Fin k) ℂ →+* MvPolynomial (Fin k) ℂ) = P_YU := by
      intro j
      ext q
      change embYU_G hk (τYU_hom hk (fun r => (y (s_bas j) r : ℂ)) q) ∈ P ↔ embYU_G hk q ∈ P
      rw [← embYU_G_τYU hk (fun r => (y (s_bas j) r : ℂ)) (ψ_C (Multiplicative.ofAdd (s_bas j))) q]
      have hsj := (hStab_def (s_bas j)).mp (hs_bas_stab j)
      change embYU_G hk q ∈ P.comap (τG hk (fun r => (y (s_bas j) r : ℂ))
        (ψ_C (Multiplicative.ofAdd (s_bas j))) : G_ring k →+* G_ring k) ↔ embYU_G hk q ∈ P
      rw [hsj]
    have hd_le : d ≤ w - 1 := by
      have hle := stab_dim_le_of_YU hk P_YU (Ideal.IsPrime.ne_top inferInstance)
        (fun j r => (y (s_bas j) r : ℂ)) hs_bas_liC hinv_YU
      rw [hdim_YU] at hle
      exact_mod_cast hle
    exact stabilizer_sublattice_of_y_dim Λ b hb y yR hyR_on hkerR_dim hkerR_iff Stab hd (by omega)

private lemma stabilizer_dim_bounds {k w : ℕ} (hk : 2 ≤ k) (hw : w ≤ k)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b)
    (y : Λ →+ (Fin (k - 1) → ℤ))
    (hy : ∀ s : Λ, y s = 0 ↔ ∃ m : ℤ, s = m • b)
    (ψ_C : Multiplicative Λ →* ℂˣ)
    (hψ_C : NotRootOfUnity (ψ_C (Multiplicative.ofAdd b) : ℂ))
    (P : Ideal (G_ring k)) [P.IsPrime]
    (hdim : ringKrullDim (G_ring k ⧸ P) = ((w : ℕ∞) : WithBot ℕ∞)) :
    let Stab : Set Λ :=
      { s : Λ | P.comap (τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) :
          G_ring k →+* G_ring k) = P }
    let isVert : Prop :=
      P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
            (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)
    let isDerivInv : Prop := ∀ g ∈ P, D_G hk g ∈ P
    (¬ isVert →
      ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin k)),
        Module.finrank ℝ V ≤ w ∧
        ∀ s ∈ Stab, (s : EuclideanSpace ℝ (Fin k)) ∈ V) ∧
    (isVert ∧ isDerivInv →
      2 ≤ w ∧
      ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ w - 1)
        (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
        (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
        (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
        IsSaturatedSublattice Λ b ι' Λ' ∧
        ∀ s ∈ Stab, ∃ w' ∈ Λ', (s : EuclideanSpace ℝ (Fin k)) = ι' w') ∧
    (isVert ∧ ¬ isDerivInv →
      1 ≤ w ∧
      (w = k ∨
        ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ w)
          (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
          (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
          (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
          IsSaturatedSublattice Λ b ι' Λ' ∧
          ∀ s ∈ Stab, ∃ w' ∈ Λ', (s : EuclideanSpace ℝ (Fin k)) = ι' w')) := by
  classical
  intro Stab isVert isDerivInv
  have hStab_def : ∀ s : Λ, s ∈ Stab ↔ P.comap (τG hk (fun r => (y s r : ℂ))
      (ψ_C (Multiplicative.ofAdd s)) : G_ring k →+* G_ring k) = P := fun _ => Iff.rfl
  have hStab_zero : (0 : Λ) ∈ Stab := by
    rw [hStab_def]
    have hy0 : (fun r => (y 0 r : ℂ)) = 0 := by ext r; simp
    have hψ0 : ψ_C (Multiplicative.ofAdd (0 : Λ)) = 1 := map_one ψ_C
    rw [hy0, hψ0]
    ext g; change τG hk 0 1 g ∈ P ↔ g ∈ P; rw [τG_zero_one_apply]
  have hStab_add : ∀ {s₁ s₂ : Λ}, s₁ ∈ Stab → s₂ ∈ Stab → s₁ + s₂ ∈ Stab := by
    intro s₁ s₂ h₁ h₂
    rw [hStab_def] at h₁ h₂ ⊢
    have hya : (fun r => (y (s₁ + s₂) r : ℂ)) = (fun r => (y s₁ r : ℂ)) + (fun r => (y s₂ r : ℂ)) := by
      ext r; simp
    have hψa : ψ_C (Multiplicative.ofAdd (s₁ + s₂)) =
        ψ_C (Multiplicative.ofAdd s₁) * ψ_C (Multiplicative.ofAdd s₂) := map_mul ψ_C _ _
    rw [hya, hψa]
    ext g
    change τG hk _ _ g ∈ P ↔ g ∈ P
    rw [← τG_apply_comp]
    have h1' : ∀ x, τG hk (fun r => (y s₁ r : ℂ)) (ψ_C (Multiplicative.ofAdd s₁)) x ∈ P ↔ x ∈ P :=
      fun x => by
        change x ∈ P.comap (τG hk (fun r => (y s₁ r : ℂ)) (ψ_C (Multiplicative.ofAdd s₁)) :
          G_ring k →+* G_ring k) ↔ x ∈ P
        rw [h₁]
    have h2' : ∀ x, τG hk (fun r => (y s₂ r : ℂ)) (ψ_C (Multiplicative.ofAdd s₂)) x ∈ P ↔ x ∈ P :=
      fun x => by
        change x ∈ P.comap (τG hk (fun r => (y s₂ r : ℂ)) (ψ_C (Multiplicative.ofAdd s₂)) :
          G_ring k →+* G_ring k) ↔ x ∈ P
        rw [h₂]
    rw [h1', h2']
  have hStab_neg : ∀ {s : Λ}, s ∈ Stab → -s ∈ Stab := by
    intro s hs
    rw [hStab_def] at hs ⊢
    have hyn : (fun r => (y (-s) r : ℂ)) = -(fun r => (y s r : ℂ)) := by ext r; simp
    have hψn : ψ_C (Multiplicative.ofAdd (-s)) = (ψ_C (Multiplicative.ofAdd s))⁻¹ :=
      map_inv ψ_C (Multiplicative.ofAdd s)
    rw [hyn, hψn]
    ext g
    change τG hk _ _ g ∈ P ↔ g ∈ P
    have h1 : ∀ x, τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) x ∈ P ↔ x ∈ P :=
      fun x => by
        change x ∈ P.comap (τG hk (fun r => (y s r : ℂ)) (ψ_C (Multiplicative.ofAdd s)) :
          G_ring k →+* G_ring k) ↔ x ∈ P
        rw [hs]
    rw [← h1 (τG hk _ _ g), τG_apply_comp, add_neg_cancel, mul_inv_cancel, τG_zero_one_apply]
  have hStab_nsmul : ∀ (n : ℕ) {s : Λ}, s ∈ Stab → n • s ∈ Stab := by
    intro n s hs
    induction n with
    | zero => simpa using hStab_zero
    | succ n ih => rw [succ_nsmul]; exact hStab_add ih hs
  have hStab_zsmul : ∀ (m : ℤ) {s : Λ}, s ∈ Stab → m • s ∈ Stab := by
    intro m s hs
    rcases m with n | n
    · simpa using hStab_nsmul n hs
    · rw [negSucc_zsmul]; exact hStab_neg (hStab_nsmul (n + 1) hs)
  obtain ⟨yR, hyR_on, hkerR_dim, hkerR_iff⟩ := exists_yReal_with_ker hk Λ b hb y hy
  let U_R : Submodule ℝ (Fin (k - 1) → ℝ) :=
    Submodule.span ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)
  let d : ℕ := Module.finrank ℝ U_R
  have hex_basis : ∃ s_bas : Fin d → Λ, (∀ j, s_bas j ∈ Stab) ∧
      LinearIndependent ℝ (fun j => fun r => (y (s_bas j) r : ℝ)) := by
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
      exists_linearIndependent ℝ ((fun s : Λ => fun r => (y s r : ℝ)) '' Stab)
    haveI : Finite t := ht_li.finite
    have hfin : t.Finite := Set.toFinite t
    let t_fin : Finset (Fin (k - 1) → ℝ) := hfin.toFinset
    have ht_eq : (t_fin : Set (Fin (k - 1) → ℝ)) = t := Set.Finite.coe_toFinset hfin
    have hcard : t_fin.card = d := by
      haveI : Fintype t := hfin.fintype
      have hbr := Module.Basis.span ht_li
      have hfd := Module.finrank_eq_card_basis hbr
      rw [Subtype.range_coe, ht_span] at hfd
      change d = Fintype.card t at hfd
      have hcard_t : Fintype.card t = t_fin.card := by
        simpa [t_fin] using (Fintype.card_ofFinset t_fin (fun x => Set.Finite.mem_toFinset hfin)).symm
      omega
    let e_t : Fin d ≃ t_fin := (Equiv.cast (congrArg Fin hcard.symm)).trans t_fin.equivFin.symm
    have hmem : ∀ j : Fin d, (e_t j).1 ∈ (fun s : Λ => fun r => (y s r : ℝ)) '' Stab := fun j =>
      ht_sub (by rw [← ht_eq]; exact (e_t j).2)
    choose s_bas hs_stab hs_eq using hmem
    refine ⟨s_bas, hs_stab, ?_⟩
    have hcomp : (fun j : Fin d => fun r => (y (s_bas j) r : ℝ)) =
        (fun x : t => (x : Fin (k - 1) → ℝ)) ∘ (fun j => ⟨(e_t j).1, by rw [← ht_eq]; exact (e_t j).2⟩) := by
      ext j r; exact congrFun (hs_eq j) r
    rw [hcomp]
    refine ht_li.comp _ fun j₁ j₂ hjj => e_t.injective (Subtype.ext (congrArg (fun x : t => x.1) hjj))
  obtain ⟨s_bas, hs_bas_stab, hs_bas_liR⟩ := hex_basis
  have hs_bas_liC : LinearIndependent ℂ (fun j => fun r => (y (s_bas j) r : ℂ)) :=
    linearIndependent_complex_of_real_int (fun j => y (s_bas j)) hs_bas_liR
  exact ⟨fun hnVert => stabilizer_dim_case_a hk Λ b y yR hyR_on hkerR_iff ψ_C hψ_C P hdim Stab
      hStab_def hStab_zero hStab_add hStab_nsmul hStab_zsmul rfl s_bas hs_bas_stab hs_bas_liC hnVert,
    fun ⟨hVert, hDeriv⟩ => stabilizer_dim_case_b hk Λ b hb y yR hyR_on hkerR_dim hkerR_iff ψ_C P hdim
      Stab hStab_def rfl s_bas hs_bas_stab hs_bas_liC hVert hDeriv,
    fun ⟨hVert, _⟩ => stabilizer_dim_case_c hk Λ b hb y yR hyR_on hkerR_dim hkerR_iff ψ_C P hdim
      Stab hStab_def rfl s_bas hs_bas_stab hs_bas_liC hVert⟩

private lemma embYU_eq_rename_succ {k : ℕ} (hk : 2 ≤ k) :
    embYU hk = MvPolynomial.rename Fin.succ := by
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [embYU, MvPolynomial.aeval_X, MvPolynomial.rename_X]
  split_ifs with h0
  · congr 1; apply Fin.ext; simp [uIdx, h0]
  · congr 1; apply Fin.ext; simp [yIdx]; omega

private lemma yuDeg_eq_sum_succ {k : ℕ} (hk : 2 ≤ k) (d : Fin (k + 1) →₀ ℕ) :
    yuDeg hk d = ∑ i : Fin k, d i.succ := by
  unfold yuDeg yDeg
  let e : Fin k ≃ Option (Fin (k - 1)) :=
    { toFun := fun i => if h : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
      invFun := fun o => match o with
        | none => ⟨0, by omega⟩
        | some r => ⟨r.1 + 1, by omega⟩
      left_inv := fun i => by
        dsimp only; split_ifs with h
        · exact Fin.ext h.symm
        · exact Fin.ext (by dsimp only; omega)
      right_inv := fun o => by
        cases o with
        | none => simp
        | some r =>
          have hne : r.1 + 1 ≠ 0 := Nat.succ_ne_zero r.1
          simp [hne] }
  have hsum : (∑ i : Fin k, d i.succ) =
      ∑ o : Option (Fin (k - 1)), d (e.symm o).succ :=
    Fintype.sum_equiv e _ _ fun i => by rw [e.symm_apply_apply]
  rw [hsum, Fintype.sum_option]
  rfl

private lemma claim2_bezout_vertical {k w K L : ℕ} (hk : 2 ≤ k) (hw1 : 1 ≤ w) (hwk : w ≤ k)
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (gens : Finset (P_ring k))
    (hdeg : ∀ g ∈ gens, yuDegBound hk K g)
    (I : Ideal (G_ring k))
    (hI : I = Ideal.span ((toG k : P_ring k → G_ring k) '' (gens : Set (P_ring k))))
    (primes : Finset (Ideal (G_ring k)))
    (hprime : ∀ Q ∈ primes, Q.IsPrime)
    (hmin : ∀ Q ∈ primes, Q ∈ I.minimalPrimes)
    (hdim : ∀ Q ∈ primes, ringKrullDim (G_ring k ⧸ Q) = ((w : ℕ∞) : WithBot ℕ∞))
    (hvert : ∀ Q ∈ primes,
      Q = (Q.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
            (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k))
    (hlen : L = 1 ∨ ∀ (Q : Ideal (G_ring k)) (hQ : Q ∈ primes),
      letI : Q.IsPrime := hprime Q hQ
      (L : ℕ∞) ≤ Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (G_ring k ⧸ I))) :
    (primes.card : ℝ) * (L : ℝ) ≤ (K : ℝ) ^ (k - w + 1) := by
  have hemb_eq : (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) =
      (algebraMap (MvPolynomial (Fin (k + 1)) ℂ)
        (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)))).comp
        (MvPolynomial.rename Fin.succ).toRingHom :=
    RingHom.ext fun p => by
      change toG k (embYU hk p) = toG k (MvPolynomial.rename Fin.succ p)
      rw [embYU_eq_rename_succ hk]
  have hdimYU : ∀ Q ∈ primes,
      ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ Q.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) =
        (((w - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    intro Q hQ
    haveI : Q.IsPrime := hprime Q hQ
    let J_Q := Q.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)
    haveI : J_Q.IsPrime := Ideal.IsPrime.comap _
    haveI : IsDomain (MvPolynomial (Fin k) ℂ ⧸ J_Q) := Ideal.Quotient.isDomain J_Q
    have hdim_laur : ringKrullDim (Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J_Q))) =
        ((w : ℕ∞) : WithBot ℕ∞) := by
      have heqv : (G_ring k ⧸ Q) ≃+*
          Localization.Away (Polynomial.X : Polynomial (MvPolynomial (Fin k) ℂ ⧸ J_Q)) :=
        (idealQuotientEquivOfEq (hvert Q hQ)).trans (G_ring_quot_map_embYU_equiv hk J_Q)
      rw [← ringKrullDim_eq_of_ringEquiv heqv, hdim Q hQ]
    exact (ringKrullDim_of_laurent_eq_nat hdim_laur).2
  refine slice_bezout_vertical_core hw1 hwk hK hL gens
    (fun g hg s hs => by rw [← yuDeg_eq_sum_succ hk s]; exact hdeg g hg s hs)
    I hI primes hprime hmin
    (fun Q hQ => by dsimp only; rw [← hemb_eq]; exact hvert Q hQ)
    (fun Q hQ => by dsimp only; rw [← hemb_eq]; exact hdimYU Q hQ)
    hlen

private lemma claim2_bezout_horizontal {k w K J L : ℕ} (hk : 2 ≤ k) (hwk : w ≤ k)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hL : 1 ≤ L)
    (gens : Finset (P_ring k))
    (hdeg_yu : ∀ g ∈ gens, yuDegBound hk K g)
    (hdeg_x : ∀ g ∈ gens, xDegBound k (J - 1) g)
    (I : Ideal (G_ring k))
    (hI : I = Ideal.span ((toG k : P_ring k → G_ring k) '' (gens : Set (P_ring k))))
    (primes : Finset (Ideal (G_ring k)))
    (hprime : ∀ Q ∈ primes, Q.IsPrime)
    (hmin : ∀ Q ∈ primes, Q ∈ I.minimalPrimes)
    (hdim : ∀ Q ∈ primes, ringKrullDim (G_ring k ⧸ Q) = ((w : ℕ∞) : WithBot ℕ∞))
    (hnvert : ∀ Q ∈ primes,
      Q ≠ (Q.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
            (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k))
    (hlen : ∀ (Q : Ideal (G_ring k)) (hQ : Q ∈ primes),
      letI : Q.IsPrime := hprime Q hQ
      (L : ℕ∞) ≤ Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (G_ring k ⧸ I))) :
    (primes.card : ℝ) * (L : ℝ) ≤ (4 : ℝ) ^ (k - w + 1) * (K : ℝ) ^ (k - w) * (J : ℝ) := by
  have hemb_eq : (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k) =
      (algebraMap (MvPolynomial (Fin (k + 1)) ℂ)
        (Localization (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) ℂ)))).comp
        (MvPolynomial.rename Fin.succ).toRingHom :=
    RingHom.ext fun p => by
      change toG k (embYU hk p) = toG k (MvPolynomial.rename Fin.succ p)
      rw [embYU_eq_rename_succ hk]
  have hdimYU : ∀ Q ∈ primes,
      ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ Q.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)) =
        ((w : ℕ∞) : WithBot ℕ∞) := by
    intro Q hQ
    have h1 := @ringKrullDim_YU_of_nonvertical_core k w Q (hprime Q hQ) (hdim Q hQ)
      (by dsimp only; rw [← hemb_eq]; exact hnvert Q hQ)
    dsimp only at h1
    rwa [← hemb_eq] at h1
  refine slice_bezout_horizontal_core hwk hK hJ hL gens
    (fun g hg s hs => by rw [← yuDeg_eq_sum_succ hk s]; exact hdeg_yu g hg s hs)
    (fun g hg s hs => hdeg_x g hg s hs)
    I hI primes hprime hmin
    (fun Q hQ => by dsimp only; rw [← hemb_eq]; exact hnvert Q hQ)
    (fun Q hQ => by dsimp only; rw [← hemb_eq]; exact hdimYU Q hQ)
    hlen

/-- **Purely algebraic zero-estimate dichotomy (Claims 1, 2, and 3):**
Given a nonzero coefficient vector `c : RowIdx k K J → E` whose derivative interpolation matrix
vanishes on `sumsetKPlusOne Λ S × Fin (T + 1)`, with `m = T / (k + 1)`, at least one of the three
cases holds:
- Case (a) (`h = 0, e₀ = 1`): `N * (m + 1) ≤ 4^(l+1) K^l J` with differences in a subspace of
  dimension `≤ k - l`;
- Case (b) (`h = 1, e₀ = 0`): `N ≤ K^l` (`1 ≤ l ≤ k`) with differences in a proper saturated
  sublattice `Λ' ∋ b` of rank `i ≤ k - l`;
- Case (c) (`h = 1, e₀ = 1`): `N * (m + 1) ≤ K^l` (`1 ≤ l ≤ k`) with either `l = 1` or
  differences in a proper saturated sublattice `Λ' ∋ b` of rank `i ≤ k - (l - 1)`. -/
private lemma algebraic_zero_estimate {E : Type} [Field E] [NumberField E]
    {k K J T : ℕ} (hk : 2 ≤ k) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Λ) (hb : IsPrimitiveVec Λ b)
    (y : Λ →+ (Fin (k - 1) → ℤ))
    (hy : ∀ s : Λ, y s = 0 ↔ ∃ m : ℤ, s = m • b)
    (ψ : Multiplicative Λ →* Eˣ)
    (hψ : NotRootOfUnity (ψ (Multiplicative.ofAdd b) : E))
    {S : ℝ} (hS : 0 < S)
    (c : RowIdx k K J → E) (hc : c ≠ 0)
    (hvan : ∀ s ∈ sumsetKPlusOne Λ S, ∀ t : Fin (T + 1),
      ∑ row : RowIdx k K J,
        c row * interpEntry (y s) (ψ (Multiplicative.ofAdd s) : E)
          row.nu row.i row.j t.1 = 0) :
    let m : ℕ := T / (k + 1)
    (∃ l : ℕ, l ≤ k ∧ ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (l + 1) * (K : ℝ) ^ l * (J : ℝ) ∧
      ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
        (cls : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} → Fin N),
        Module.finrank ℝ V ≤ k - l ∧
        ∀ a b, cls a = cls b → a.1 - b.1 ∈ V) ∨
    (∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ ∃ N : ℕ,
      (N : ℝ) ≤ (K : ℝ) ^ l ∧
      ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ k - l)
        (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
        (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
        (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
        IsSaturatedSublattice Λ b ι' Λ' ∧
        ∃ cls : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} → Fin N,
          ∀ a b, cls a = cls b → ∃ w ∈ Λ', a.1 - b.1 = ι' w) ∨
    (∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ ∃ N : ℕ, 1 ≤ N ∧
      (N : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ l ∧
      (l = 1 ∨
        ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ k - (l - 1))
          (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
          (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
          (_ : DiscreteTopology Λ') (_ : IsZLattice ℝ Λ'),
          IsSaturatedSublattice Λ b ι' Λ' ∧
          ∃ cls : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} → Fin N,
            ∀ a b, cls a = cls b → ∃ w ∈ Λ', a.1 - b.1 = ι' w)) := by
  classical
  intro m
  obtain ⟨σ⟩ := exists_complex_embedding E
  let fP : P_ring k :=
    ∑ row : RowIdx k K J, MvPolynomial.C (σ (c row)) * basisPoly hk row
  have hσc_ne : (fun row : RowIdx k K J => σ (c row)) ≠ 0 := by
    intro h0
    apply hc
    ext row
    have hrow := congrFun h0 row
    exact σ.injective (by simpa using hrow)
  have hfP_ne : fP ≠ 0 := linComb_basisPoly_ne_zero hk (fun row => σ (c row)) hσc_ne
  have hfP_yu : yuDegBound hk K fP := by
    refine yuDegBound_sum hk Finset.univ K _ fun row _ => ?_
    simpa using yuDegBound_mul hk (yuDegBound_C hk (σ (c row))) (yuDegBound_basisPoly hk row)
  have hfP_x : xDegBound k (J - 1) fP := by
    refine xDegBound_sum k Finset.univ (J - 1) _ fun row _ => ?_
    simpa using xDegBound_mul (xDegBound_C k (σ (c row))) (xDegBound_basisPoly hk row)
  let γ_y : Λ → Fin (k - 1) → ℂ := fun s r => (y s r : ℂ)
  let ψ_C : Multiplicative Λ →* ℂˣ := (Units.map σ.toMonoidHom).comp ψ
  let γ_ψ : Λ → ℂˣ := fun s => ψ_C (Multiplicative.ofAdd s)
  have hγ_y_zero : γ_y 0 = 0 := by ext r; simp [γ_y]
  have hγ_y_add : ∀ s₁ s₂ : Λ, γ_y (s₁ + s₂) = γ_y s₁ + γ_y s₂ := by
    intro s₁ s₂; ext r; simp [γ_y]
  have hγ_y_sub : ∀ s₁ s₂ : Λ, γ_y (s₁ - s₂) = γ_y s₁ + -γ_y s₂ := by
    intro s₁ s₂; ext r; simp [γ_y, sub_eq_add_neg]
  have hγ_ψ_zero : γ_ψ 0 = 1 := by
    change ψ_C 1 = 1; exact map_one ψ_C
  have hγ_ψ_add : ∀ s₁ s₂ : Λ, γ_ψ (s₁ + s₂) = γ_ψ s₁ * γ_ψ s₂ := by
    intro s₁ s₂
    change ψ_C (Multiplicative.ofAdd s₁ * Multiplicative.ofAdd s₂) = _
    exact map_mul ψ_C _ _
  have hγ_ψ_sub : ∀ s₁ s₂ : Λ, γ_ψ (s₁ - s₂) = γ_ψ s₁ * (γ_ψ s₂)⁻¹ := by
    intro s₁ s₂
    refine eq_mul_inv_iff_mul_eq.mpr ?_
    rw [← hγ_ψ_add, sub_add_cancel]
  have hψ_C : NotRootOfUnity (ψ_C (Multiplicative.ofAdd b) : ℂ) := by
    intro n hn heq
    apply hψ n hn
    apply σ.injective
    rw [map_pow, map_one]
    exact heq
  let genFinset (r : ℕ) : Finset (P_ring k) :=
    ((sumsetR_finite Λ S r).toFinset ×ˢ Finset.range (r * m + 1)).image
      fun p => τP hk (γ_y p.1) (γ_ψ p.1) (NumberField.YuPadic.powDeriv (D_P hk) p.2 fP)
  let 𝔞 (r : ℕ) : Ideal (G_ring k) :=
    Ideal.span ((toG k : P_ring k → G_ring k) '' (genFinset r : Set (P_ring k)))
  have hgen_yu : ∀ r, ∀ g ∈ genFinset r, yuDegBound hk K g := by
    intro r g hg
    rcases Finset.mem_image.mp hg with ⟨p, _, rfl⟩
    exact yuDegBound_τP hk (γ_y p.1) (γ_ψ p.1) (yuDegBound_powDeriv_D_P hk p.2 hfP_yu)
  have hgen_x : ∀ r, ∀ g ∈ genFinset r, xDegBound k (J - 1) g := by
    intro r g hg
    rcases Finset.mem_image.mp hg with ⟨p, _, rfl⟩
    exact xDegBound_τP hk (γ_y p.1) (γ_ψ p.1) (xDegBound_powDeriv_D_P hk p.2 hfP_x)
  have h𝔞_mono : ∀ r₁ r₂, r₁ ≤ r₂ → 𝔞 r₁ ≤ 𝔞 r₂ := by
    intro r₁ r₂ hr
    refine Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr ?_))
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    refine Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Set.Finite.mem_toFinset] at hp1 ⊢
      exact sumsetR_mono Λ hS.le hr hp1
    · rw [Finset.mem_range] at hp2 ⊢
      have hmul : r₁ * m ≤ r₂ * m := Nat.mul_le_mul_right m hr
      omega
  have hfP_mem0 : toG k fP ∈ 𝔞 0 := by
    refine Ideal.subset_span ⟨fP, ?_, rfl⟩
    change fP ∈ genFinset 0
    refine Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨?_, by simp⟩, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact zero_mem_sumsetR Λ hS.le 0
    · simp [hγ_y_zero, hγ_ψ_zero, τP_zero_one_apply]
  have h𝔞_ne_top : 𝔞 (k + 1) ≠ ⊤ := by
    have hle : 𝔞 (k + 1) ≤ RingHom.ker (eval0 hk) := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      change eval0 hk (toG k g) = 0
      change g ∈ genFinset (k + 1) at hg
      rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Set.Finite.mem_toFinset] at hp1
      rw [Finset.mem_range] at hp2
      have hkm : (k + 1) * m ≤ T := Nat.mul_div_le T (k + 1)
      have hp2_lt : p.2 < T + 1 := by omega
      rw [← τG_toG, eval0_τG_toG]
      have hψ_val : (γ_ψ p.1 : ℂ) = σ (ψ (Multiplicative.ofAdd p.1) : E) := rfl
      rw [hψ_val, evalPt_powDeriv_f σ hk c (y p.1) (ψ (Multiplicative.ofAdd p.1) : E) p.2]
      have hv0 := hvan p.1 hp1 ⟨p.2, hp2_lt⟩
      rw [hv0, map_zero]
    intro htop
    have h1 : (1 : G_ring k) ∈ RingHom.ker (eval0 hk) := hle (htop ▸ Submodule.mem_top)
    change eval0 hk 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨r, w, hrk, hwk, P, hP_prime, hP_min, hP_dim, hP_trans⟩ :=
    krull_pigeonhole_G_ring hk 𝔞 h𝔞_mono ⟨fP, hfP_ne, hfP_mem0⟩ h𝔞_ne_top
  haveI : P.IsPrime := hP_prime
  have hP_le : 𝔞 (r + 1) ≤ P := hP_min.1.2
  have hpowDeriv_mem : ∀ (s : Λ), ‖(s : EuclideanSpace ℝ (Fin k))‖ ≤ S →
      ∀ x ∈ 𝔞 r, ∀ q ≤ m,
        NumberField.YuPadic.powDeriv (D_G hk) q x ∈
          P.comap (τG hk (γ_y s) (γ_ψ s) : G_ring k →+* G_ring k) := by
    intro s hs
    let Ps := P.comap (τG hk (γ_y s) (γ_ψ s) : G_ring k →+* G_ring k)
    let Jm : Ideal (G_ring k) :=
      { carrier := { x | ∀ q ≤ m, NumberField.YuPadic.powDeriv (D_G hk) q x ∈ Ps }
        zero_mem' := fun q _ => by rw [map_zero]; exact Ps.zero_mem
        add_mem' := fun hx hy q hq => by rw [map_add]; exact Ps.add_mem (hx q hq) (hy q hq)
        smul_mem' := fun a x hx q hq => by
          change NumberField.YuPadic.powDeriv (D_G hk) q (a * x) ∈ Ps
          rw [NumberField.YuPadic.powDeriv_mul]
          refine Ps.sum_mem fun j hj => ?_
          have hj_le : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact Ps.mul_mem_left _ (hx (q - j) (by omega)) }
    suffices hle : 𝔞 r ≤ Jm from fun x hx q hq => hle hx q hq
    rw [Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩ q hq
    change g ∈ genFinset r at hg
    rcases Finset.mem_image.mp hg with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Set.Finite.mem_toFinset] at hp1
    rw [Finset.mem_range] at hp2
    change τG hk (γ_y s) (γ_ψ s)
      (NumberField.YuPadic.powDeriv (D_G hk) q
        (toG k (τP hk (γ_y p.1) (γ_ψ p.1) (NumberField.YuPadic.powDeriv (D_P hk) p.2 fP)))) ∈ P
    rw [← τG_toG, powDeriv_D_G_τG, ← powDeriv_D_G_toG, ← NumberField.YuPadic.powDeriv_add,
      τG_apply_comp, ← hγ_y_add, ← hγ_ψ_add, add_comm s p.1, powDeriv_D_G_toG, τG_toG]
    refine hP_le (Ideal.subset_span ⟨_, ?_, rfl⟩)
    change τP hk (γ_y (p.1 + s)) (γ_ψ (p.1 + s))
        (NumberField.YuPadic.powDeriv (D_P hk) (q + p.2) fP) ∈ genFinset (r + 1)
    refine Finset.mem_image.mpr ⟨(p.1 + s, q + p.2), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      exact add_mem_sumsetR_succ Λ hp1 hs
    · rw [Finset.mem_range]
      have : (r + 1) * m = r * m + m := by ring
      omega
  have hfin_ball : ({s : EuclideanSpace ℝ (Fin k) | s ∈ Λ ∧ ‖s‖ ≤ S}).Finite :=
    Cslib.ForMathlib.ZLattice.finite_mem_and_norm_le Λ S
  haveI : Fintype {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} := hfin_ball.fintype
  let translatePrime : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} → Ideal (G_ring k) :=
    fun a => P.comap (τG hk (γ_y ⟨a.1, a.2.1⟩) (γ_ψ ⟨a.1, a.2.1⟩) : G_ring k →+* G_ring k)
  let primes : Finset (Ideal (G_ring k)) := Finset.univ.image translatePrime
  let N : ℕ := primes.card
  let a₀ : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} :=
    ⟨0, Λ.zero_mem, by simp [hS.le]⟩
  have hN1 : 1 ≤ N :=
    Finset.card_pos.mpr ⟨translatePrime a₀, Finset.mem_image_of_mem _ (Finset.mem_univ a₀)⟩
  let cls : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S} → Fin N := fun a =>
    primes.equivFin ⟨translatePrime a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hcls_stab : ∀ a₁ a₂ : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S},
      cls a₁ = cls a₂ →
      P.comap (τG hk (γ_y ⟨a₁.1 - a₂.1, Λ.sub_mem a₁.2.1 a₂.2.1⟩)
        (γ_ψ ⟨a₁.1 - a₂.1, Λ.sub_mem a₁.2.1 a₂.2.1⟩) : G_ring k →+* G_ring k) = P := by
    intro a₁ a₂ heq
    have htp : translatePrime a₁ = translatePrime a₂ :=
      congrArg Subtype.val ((primes.equivFin).injective heq)
    let s₁ : Λ := ⟨a₁.1, a₁.2.1⟩
    let s₂ : Λ := ⟨a₂.1, a₂.2.1⟩
    have hsub : (⟨a₁.1 - a₂.1, Λ.sub_mem a₁.2.1 a₂.2.1⟩ : Λ) = s₁ - s₂ := rfl
    rw [hsub]
    ext g
    change τG hk (γ_y (s₁ - s₂)) (γ_ψ (s₁ - s₂)) g ∈ P ↔ g ∈ P
    let x := τG hk (-γ_y s₂) (γ_ψ s₂)⁻¹ g
    have hx_iff : x ∈ translatePrime a₁ ↔ x ∈ translatePrime a₂ := by rw [htp]
    have hx1 : τG hk (γ_y s₁) (γ_ψ s₁) x = τG hk (γ_y (s₁ - s₂)) (γ_ψ (s₁ - s₂)) g := by
      dsimp only [x]
      rw [τG_apply_comp, ← hγ_y_sub, ← hγ_ψ_sub]
    have hx2 : τG hk (γ_y s₂) (γ_ψ s₂) x = g := by
      dsimp only [x]
      rw [τG_apply_comp, add_neg_cancel, mul_inv_cancel, τG_zero_one_apply]
    change τG hk (γ_y s₁) (γ_ψ s₁) x ∈ P ↔ τG hk (γ_y s₂) (γ_ψ s₂) x ∈ P at hx_iff
    rwa [hx1, hx2] at hx_iff
  have hprimes_prime : ∀ Q ∈ primes, Q.IsPrime := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
    exact Ideal.IsPrime.comap _
  have hprimes_le : ∀ a : {s : EuclideanSpace ℝ (Fin k) // s ∈ Λ ∧ ‖s‖ ≤ S},
      𝔞 r ≤ translatePrime a := by
    intro a x hx
    exact hpowDeriv_mem ⟨a.1, a.2.1⟩ a.2.2 x hx 0 (Nat.zero_le m)
  have hprimes_min : ∀ Q ∈ primes, Q ∈ (𝔞 r).minimalPrimes := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
    exact (hP_trans (γ_y ⟨a.1, a.2.1⟩) (γ_ψ ⟨a.1, a.2.1⟩) (hprimes_le a)).1
  have hprimes_dim : ∀ Q ∈ primes, ringKrullDim (G_ring k ⧸ Q) = ((w : ℕ∞) : WithBot ℕ∞) := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
    exact (hP_trans (γ_y ⟨a.1, a.2.1⟩) (γ_ψ ⟨a.1, a.2.1⟩) (hprimes_le a)).2
  have hstab := stabilizer_dim_bounds hk hwk Λ b hb y hy ψ_C hψ_C P hP_dim
  by_cases hVert :
      P = (P.comap (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)).map
            (embYU_G hk : MvPolynomial (Fin k) ℂ →+* G_ring k)
  · by_cases hDeriv : ∀ g ∈ P, D_G hk g ∈ P
    · -- Case (b): h = 1, e₀ = 0
      obtain ⟨hw2, i, hi1, hile, ι', Λ', hdisc', hlat', hsat, hsub_stab⟩ :=
        hstab.2.1 ⟨hVert, hDeriv⟩
      have hbez := claim2_bezout_vertical hk (by omega) hwk hK (le_refl 1) (genFinset r)
        (hgen_yu r) (𝔞 r) rfl primes hprimes_prime hprimes_min hprimes_dim
        (fun Q hQ => by
          rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
          exact (τG_preserves_vertical hk P _ _).mpr hVert)
        (Or.inl rfl)
      simp only [Nat.cast_one, mul_one] at hbez
      refine Or.inr (Or.inl ⟨k - w + 1, by omega, by omega, N, hbez, i, hi1, by omega,
        ι', Λ', hdisc', hlat', hsat, cls, fun a₁ a₂ h => hsub_stab _ (hcls_stab a₁ a₂ h)⟩)
    · -- Case (c): h = 1, e₀ = 1
      obtain ⟨hw1, hw_cases⟩ := hstab.2.2 ⟨hVert, hDeriv⟩
      have hlen : ∀ (Q : Ideal (G_ring k)) (hQ : Q ∈ primes),
          letI : Q.IsPrime := hprimes_prime Q hQ
          ((m + 1 : ℕ) : ℕ∞) ≤
            Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (G_ring k ⧸ 𝔞 r)) := by
        intro Q hQ
        rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
        letI : (translatePrime a).IsPrime := Ideal.IsPrime.comap _
        exact length_ge_m_succ_of_not_derivInv hk (𝔞 r) (translatePrime a)
          (hpowDeriv_mem ⟨a.1, a.2.1⟩ a.2.2)
          (τG_preserves_not_derivInv hk P _ _ hDeriv)
      have hbez := claim2_bezout_vertical hk hw1 hwk hK (Nat.succ_pos m) (genFinset r)
        (hgen_yu r) (𝔞 r) rfl primes hprimes_prime hprimes_min hprimes_dim
        (fun Q hQ => by
          rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
          exact (τG_preserves_vertical hk P _ _).mpr hVert)
        (Or.inr hlen)
      refine Or.inr (Or.inr ⟨k - w + 1, by omega, by omega, N, hN1, hbez, ?_⟩)
      rcases hw_cases with rfl | ⟨i, hi1, hile, ι', Λ', hdisc', hlat', hsat, hsub_stab⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨i, hi1, by omega, ι', Λ', hdisc', hlat', hsat, cls,
          fun a₁ a₂ h => hsub_stab _ (hcls_stab a₁ a₂ h)⟩
  · -- Case (a): h = 0, e₀ = 1
    have hDeriv : ¬ ∀ g ∈ P, D_G hk g ∈ P := fun hinv => hVert (claim1_implies_vertical hk P hinv)
    obtain ⟨V, hV_dim, hV_stab⟩ := hstab.1 hVert
    have hlen : ∀ (Q : Ideal (G_ring k)) (hQ : Q ∈ primes),
        letI : Q.IsPrime := hprimes_prime Q hQ
        ((m + 1 : ℕ) : ℕ∞) ≤
          Module.length (Localization.AtPrime Q) (LocalizedModule Q.primeCompl (G_ring k ⧸ 𝔞 r)) := by
      intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
      letI : (translatePrime a).IsPrime := Ideal.IsPrime.comap _
      exact length_ge_m_succ_of_not_derivInv hk (𝔞 r) (translatePrime a)
        (hpowDeriv_mem ⟨a.1, a.2.1⟩ a.2.2)
        (τG_preserves_not_derivInv hk P _ _ hDeriv)
    have hbez := claim2_bezout_horizontal hk hwk hK hJ (Nat.succ_pos m) (genFinset r)
      (hgen_yu r) (hgen_x r) (𝔞 r) rfl primes hprimes_prime hprimes_min hprimes_dim
      (fun Q hQ => by
        rcases Finset.mem_image.mp hQ with ⟨a, _, rfl⟩
        exact mt (τG_preserves_vertical hk P _ _).mp hVert)
      hlen
    refine Or.inl ⟨k - w, Nat.sub_le k w, N, hN1, hbez, V, cls, by omega,
      fun a₁ a₂ h => hV_stab _ (hcls_stab a₁ a₂ h)⟩

end MainDichotomy

private lemma prop_full_rank_params {c₀ δ₀ Q₀ D₀ F₀ Z₀ A : ℝ}
    (hc₀ : 0 < c₀) (hδ₀0 : 0 < δ₀) (hQ₀ : 1 ≤ Q₀)
    (hD₀_1 : 1 ≤ D₀) (hZ₀_1 : 1 ≤ Z₀) (hZ₀_δ : 2 / δ₀ + 1 ≤ Z₀)
    (hF₀_Qc : Q₀ / c₀ + 1 ≤ F₀) (hF₀_Q : Q₀ + 1 ≤ F₀) (hA : Real.log 2 ≤ A)
    {k R : ℕ} (hk : 2 ≤ k) (hkR : k ≤ R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hmin : ∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖)
    (b : Λ) :
    let D : ℝ := D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)
    let v : ℝ := ZLattice.covolume Λ volume
    let L' : ℝ := 1 + logPlus (‖(b : EuclideanSpace ℝ (Fin k))‖ / v)
    let F_k : ℝ := (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k
    let K : ℕ := Nat.ceil (F_k * v)
    let S : ℝ := (K : ℝ) / (Q₀ * (k : ℝ) ^ 2)
    let J : ℕ := Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A))
    let T : ℕ := Nat.floor ((δ₀ / (k : ℝ) ^ 2) * (K : ℝ) * (J : ℝ))
    0 < v ∧
    1 ≤ K ∧
    1 ≤ J ∧
    (F₀ * c₀ * (k : ℝ) ^ 2) ^ k ≤ (K : ℝ) ∧
    (k : ℝ) ^ 2 ≤ S ∧
    c₀ ≤ S ∧
    0 < S ∧
    (k : ℝ) * ZLattice.successiveMinimum Λ k / 2 ≤ S / (2 * (k : ℝ)) ∧
    1 ≤ D ∧
    (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ) < ((T / (k + 1) + 1 : ℕ) : ℝ) ∧
    (K : ℝ) < ((T / (k + 1) + 1 : ℕ) : ℝ) := by
  intro D v L' F_k K S J T
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hF₀_pos : 0 < F₀ := by linarith only [hQ₀, hF₀_Q]
  have hv_ge : (c₀ / Real.sqrt (k : ℝ)) ^ k ≤ v :=
    lem_balls_covol_ge (by omega) Λ hc₀ hmin
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hK_ge_Fkv : F_k * v ≤ (K : ℝ) := Nat.le_ceil _
  have hFkv_ge : (F₀ * c₀ * (k : ℝ) ^ 2) ^ k ≤ F_k * v := by
    have hsq_ne : Real.sqrt (k : ℝ) ≠ 0 := by positivity
    calc (F₀ * c₀ * (k : ℝ) ^ 2) ^ k
        = (F₀ * ((k : ℝ) ^ 2 * Real.sqrt (k : ℝ)) * (c₀ / Real.sqrt (k : ℝ))) ^ k := by
          congr 1; field_simp <;> ring
      _ = (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k * (c₀ / Real.sqrt (k : ℝ)) ^ k := by
          rw [mul_pow, rpow_five_halves (k : ℝ) hk_pos.le]
      _ ≤ F_k * v := mul_le_mul_of_nonneg_left hv_ge (by positivity)
  have hK_ge_pow : (F₀ * c₀ * (k : ℝ) ^ 2) ^ k ≤ (K : ℝ) := le_trans hFkv_ge hK_ge_Fkv
  have hFc_ge_Q : Q₀ ≤ F₀ * c₀ := by
    have hmul := mul_le_mul_of_nonneg_right hF₀_Qc hc₀.le
    have hsimp : (Q₀ / c₀ + 1) * c₀ = Q₀ + c₀ := by field_simp <;> ring
    linarith only [hmul, hsimp, hc₀]
  have hFc_ge_1 : 1 ≤ F₀ * c₀ := le_trans hQ₀ hFc_ge_Q
  have hK_pos_real : (1 : ℝ) ≤ (K : ℝ) := by
    have hbase : (1 : ℝ) ≤ F₀ * c₀ * (k : ℝ) ^ 2 := by nlinarith only [hFc_ge_1, hk_ge2]
    exact le_trans (one_le_pow₀ hbase) hK_ge_pow
  have hK_pos : 1 ≤ K := by exact_mod_cast hK_pos_real
  have hS_ge_k2 : (k : ℝ) ^ 2 ≤ S := by
    have hpow_ge : (F₀ * c₀) * ((k : ℝ) ^ 2) ^ 2 ≤ (F₀ * c₀ * (k : ℝ) ^ 2) ^ k := by
      rw [mul_pow]
      have h1 : F₀ * c₀ ≤ (F₀ * c₀) ^ k := by
        calc F₀ * c₀ = (F₀ * c₀) ^ 1 := (pow_one _).symm
          _ ≤ (F₀ * c₀) ^ k := pow_le_pow_right₀ hFc_ge_1 (by omega)
      have h2 : ((k : ℝ) ^ 2) ^ 2 ≤ ((k : ℝ) ^ 2) ^ k :=
        pow_le_pow_right₀ (by nlinarith only [hk_ge2]) hk
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hnum : Q₀ * (k : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (K : ℝ) := by
      calc Q₀ * (k : ℝ) ^ 2 * (k : ℝ) ^ 2
          = Q₀ * ((k : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (F₀ * c₀) * ((k : ℝ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hFc_ge_Q (by positivity)
        _ ≤ (F₀ * c₀ * (k : ℝ) ^ 2) ^ k := hpow_ge
        _ ≤ (K : ℝ) := hK_ge_pow
    refine (le_div_iff₀ (by positivity)).mpr ?_
    calc (k : ℝ) ^ 2 * (Q₀ * (k : ℝ) ^ 2) = Q₀ * (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
      _ ≤ (K : ℝ) := hnum
  have hS_ge_c₀ : c₀ ≤ S := by
    have h1 : (F₀ * c₀) * (k : ℝ) ^ 2 ≤ (F₀ * c₀ * (k : ℝ) ^ 2) ^ k := by
      calc F₀ * c₀ * (k : ℝ) ^ 2 = (F₀ * c₀ * (k : ℝ) ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (F₀ * c₀ * (k : ℝ) ^ 2) ^ k :=
          pow_le_pow_right₀ (by nlinarith only [hFc_ge_1, hk_ge2]) (by omega)
    have hnum : c₀ * (Q₀ * (k : ℝ) ^ 2) ≤ (K : ℝ) := by
      have hQc : Q₀ * c₀ ≤ F₀ * c₀ :=
        mul_le_mul_of_nonneg_right (by linarith only [hF₀_Q]) hc₀.le
      calc c₀ * (Q₀ * (k : ℝ) ^ 2) = (Q₀ * c₀) * (k : ℝ) ^ 2 := by ring
        _ ≤ (F₀ * c₀) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hQc (by positivity)
        _ ≤ (K : ℝ) := le_trans h1 hK_ge_pow
    exact (le_div_iff₀ (by positivity)).mpr hnum
  have hS_pos : 0 < S := lt_of_lt_of_le hc₀ hS_ge_c₀
  have hcover : (k : ℝ) * ZLattice.successiveMinimum Λ k / 2 ≤ S / (2 * (k : ℝ)) := by
    have hmin_last := lem_balls_min_last_le (by omega) Λ hc₀ hmin
    have hstep : Q₀ * (k : ℝ) ^ 4 * (c₀ * (c₀⁻¹ * Real.sqrt (k : ℝ)) ^ k) ≤ F_k := by
      have hFk_eq : F_k = F₀ ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
        dsimp only [F_k]
        rw [rpow_five_halves (k : ℝ) hk_pos.le, mul_pow, mul_pow, ← mul_assoc]
      rw [hFk_eq, mul_pow]
      have hk4 : (k : ℝ) ^ 4 ≤ ((k : ℝ) ^ 2) ^ k := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by linarith only [hk_ge2]) (by omega)
      have hQc_le : Q₀ * c₀ * (c₀⁻¹) ^ k ≤ F₀ ^ k := by
        have hkm : k = (k - 1) + 1 := by omega
        have hsimp : c₀ * (c₀⁻¹) ^ k = (c₀⁻¹) ^ (k - 1) := by
          conv_lhs => rw [hkm, pow_succ']
          rw [← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul]
        rw [mul_assoc, hsimp]
        have hQ_pow : Q₀ ≤ Q₀ ^ k := by
          calc Q₀ = Q₀ ^ 1 := (pow_one _).symm
            _ ≤ Q₀ ^ k := pow_le_pow_right₀ hQ₀ (by omega)
        have hc_pow : (c₀⁻¹) ^ (k - 1) ≤ (max 1 c₀⁻¹) ^ k := by
          calc (c₀⁻¹) ^ (k - 1)
              ≤ (max 1 c₀⁻¹) ^ (k - 1) :=
                pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
            _ ≤ (max 1 c₀⁻¹) ^ k := pow_le_pow_right₀ (le_max_left _ _) (by omega)
        have hQmax : Q₀ * max 1 c₀⁻¹ ≤ F₀ := by
          rcases le_total 1 c₀⁻¹ with h | h
          · rw [max_eq_right h, ← div_eq_mul_inv]; linarith only [hF₀_Qc]
          · rw [max_eq_left h, mul_one]; linarith only [hF₀_Q]
        calc Q₀ * (c₀⁻¹) ^ (k - 1)
            ≤ Q₀ ^ k * (max 1 c₀⁻¹) ^ k :=
              mul_le_mul hQ_pow hc_pow (by positivity) (by positivity)
          _ = (Q₀ * max 1 c₀⁻¹) ^ k := (mul_pow _ _ _).symm
          _ ≤ F₀ ^ k := pow_le_pow_left₀ (by positivity) hQmax k
      calc Q₀ * (k : ℝ) ^ 4 * (c₀ * ((c₀⁻¹) ^ k * (Real.sqrt (k : ℝ)) ^ k))
          = (Q₀ * c₀ * (c₀⁻¹) ^ k) * (k : ℝ) ^ 4 * (Real.sqrt (k : ℝ)) ^ k := by ring
        _ ≤ F₀ ^ k * ((k : ℝ) ^ 2) ^ k * (Real.sqrt (k : ℝ)) ^ k := by
            have h12 := mul_le_mul hQc_le hk4 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h12 (by positivity)
    have hK_bd : Q₀ * (k : ℝ) ^ 4 * ZLattice.successiveMinimum Λ k ≤ (K : ℝ) := by
      calc Q₀ * (k : ℝ) ^ 4 * ZLattice.successiveMinimum Λ k
          ≤ Q₀ * (k : ℝ) ^ 4 * (c₀ * (c₀⁻¹ * Real.sqrt (k : ℝ)) ^ k * v) :=
            mul_le_mul_of_nonneg_left hmin_last (by positivity)
        _ = Q₀ * (k : ℝ) ^ 4 * (c₀ * (c₀⁻¹ * Real.sqrt (k : ℝ)) ^ k) * v := by ring
        _ ≤ F_k * v := mul_le_mul_of_nonneg_right hstep hv_pos.le
        _ ≤ (K : ℝ) := hK_ge_Fkv
    have hS_def : S / (2 * (k : ℝ)) = (K : ℝ) / (2 * Q₀ * (k : ℝ) ^ 3) := by
      dsimp only [S]
      field_simp <;> ring
    rw [hS_def, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul_eq : (k : ℝ) * ZLattice.successiveMinimum Λ k * (2 * Q₀ * (k : ℝ) ^ 3) =
        2 * (Q₀ * (k : ℝ) ^ 4 * ZLattice.successiveMinimum Λ k) := by ring
    rw [hmul_eq]
    linarith only [hK_bd]
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.log_pos (by norm_num)) hA
  have hL'_ge1 : 1 ≤ L' := by
    dsimp only [L']
    linarith only [logPlus_nonneg (‖(b : EuclideanSpace ℝ (Fin k))‖ / v)]
  have hJ_ge : Z₀ * (k : ℝ) ^ 4 ≤ (J : ℝ) := by
    have h1 : 1 ≤ 1 + L' / A := by
      have hdiv : 0 ≤ L' / A := div_nonneg (by linarith only [hL'_ge1]) hA_pos.le
      linarith only [hdiv]
    have h2 : Z₀ * (k : ℝ) ^ 4 ≤ Z₀ * (k : ℝ) ^ 4 * (1 + L' / A) :=
      le_mul_of_one_le_right (by positivity) h1
    exact le_trans h2 (Nat.le_ceil _)
  have hJ_pos : 1 ≤ J := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by
      have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hk_ge2])
      have hZk : (1 : ℝ) ≤ Z₀ * (k : ℝ) ^ 4 := by nlinarith only [hZ₀_1, hk4]
      linarith only [hZk, hJ_ge]
    exact_mod_cast hJ1
  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
    have hRpow : (1 : ℝ) ≤ (R : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hR1 (by norm_num)
    nlinarith only [hD₀_1, hRpow]
  let m : ℕ := T / (k + 1)
  have hm_gt : (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    have hT_gt : (δ₀ / (k : ℝ) ^ 2) * (K : ℝ) * (J : ℝ) < (T : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hT_le : T + 1 ≤ (m + 1) * (k + 1) := by
      have hdm := Nat.div_add_mod T (k + 1)
      have hmod := Nat.mod_lt T (Nat.succ_pos k)
      dsimp only [m]
      nlinarith only [hdm, hmod]
    have hT_leR : (T : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hT_le
    have h1 : (δ₀ / (k : ℝ) ^ 2) * (K : ℝ) * (J : ℝ) < ((m + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) :=
      lt_of_lt_of_le hT_gt hT_leR
    rw [← div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at h1
    calc (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ)
        = (δ₀ / (k : ℝ) ^ 2 / ((k : ℝ) + 1)) * (K : ℝ) * (J : ℝ) := by rw [div_div]
      _ = (δ₀ / (k : ℝ) ^ 2) * (K : ℝ) * (J : ℝ) / ((k : ℝ) + 1) := by ring
      _ < ((m + 1 : ℕ) : ℝ) := h1
  have hK_lt_m1 : (K : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    have hδZ : 2 < δ₀ * Z₀ := by
      have hmul := mul_le_mul_of_nonneg_left hZ₀_δ hδ₀0.le
      have hsimp : δ₀ * (2 / δ₀ + 1) = 2 + δ₀ := by field_simp <;> ring
      linarith only [hmul, hsimp, hδ₀0]
    have hk_ratio : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge2]
    have hcoeff_gt1 : 1 < (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (J : ℝ) := by
      rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
      have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
      calc (k : ℝ) ^ 2 * ((k : ℝ) + 1)
          ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hk_ratio (by positivity)
        _ = (k : ℝ) ^ 4 := by ring
        _ < (δ₀ * Z₀) * (k : ℝ) ^ 4 := lt_mul_of_one_lt_left hk4_pos (by linarith only [hδZ])
        _ = δ₀ * (Z₀ * (k : ℝ) ^ 4) := by ring
        _ ≤ δ₀ * (J : ℝ) := mul_le_mul_of_nonneg_left hJ_ge hδ₀0.le
    have hmul : (K : ℝ) < (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ) := by
      have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hlt := mul_lt_mul_of_pos_right hcoeff_gt1 hK_posR
      have hring : (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (J : ℝ) * (K : ℝ) =
          (δ₀ / ((k : ℝ) ^ 2 * ((k : ℝ) + 1))) * (K : ℝ) * (J : ℝ) := by ring
      linarith only [hlt, hring]
    exact lt_trans hmul hm_gt
  exact ⟨hv_pos, hK_pos, hJ_pos, hK_ge_pow, hS_ge_k2, hS_ge_c₀, hS_pos, hcover, hD_ge1, hm_gt,
    hK_lt_m1⟩

/-- **Proposition 3.2 (Full row rank of the derivative interpolation matrix `ℳ`).**
For any `c₀ > 0`, `δ₀ ∈ (0, 1]`, `Q₀ ≥ 1`, there exist `D₀ ≥ 1`, `F₀ ≥ 1`, `Z₀ ≥ 1` depending only
on `(c₀, δ₀, Q₀)` such that for every number field `E`, every `2 ≤ k ≤ R`, every full discrete
lattice `Λ ⊆ ℝ^k` with `λ₁(Λ) ≥ c₀`, primitive `b ∈ Λ` with `covol(Λ') > (D₀ R^(5/2))^(k-i) v`
for all proper saturated `Λ' ∋ b` of rank `i < k`, quotient coordinates `y : Λ →+ ℤ^(k-1)` with
`ker y = ℤ b`, character `ψ : Λ → Eˣ` with `ψ(b)` not a root of unity, and parameters
`A ≥ log 2`, `K = ⌈(F₀ k^(5/2))^k v⌉`, `S = K / (Q₀ k^2)`, `J = ⌈Z₀ k^4 (1 + L'/A)⌉`,
`T = ⌊(δ₀ / k^2) K J⌋`, the matrix `ℳ` on `Σ^(k+1) × {0, ..., T}` has full row rank over `E`. -/
theorem prop_full_rank {c₀ δ₀ Q₀ : ℝ} (hc₀ : 0 < c₀) (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hQ₀ : 1 ≤ Q₀) :
    ∃ D₀Star F₀Star Z₀Star : ℝ, 1 ≤ D₀Star ∧ 1 ≤ F₀Star ∧ 1 ≤ Z₀Star ∧
    ∀ {D₀ F₀ Z₀ : ℝ}, D₀Star ≤ D₀ → F₀Star ≤ F₀ → Z₀Star ≤ Z₀ →
    ∀ {E : Type} [Field E] [NumberField E]
      {k R : ℕ} (hk : 2 ≤ k) (hkR : k ≤ R)
      (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      (∀ s : Λ, (s : EuclideanSpace ℝ (Fin k)) ≠ 0 → c₀ ≤ ‖(s : EuclideanSpace ℝ (Fin k))‖) →
      ∀ (b : Λ), IsPrimitiveVec Λ b →
      let D : ℝ := D₀ * (R : ℝ) ^ ((5 : ℝ) / 2)
      let v : ℝ := ZLattice.covolume Λ volume
      (∀ (i : ℕ), 1 ≤ i → i < k →
        ∀ (ι' : EuclideanSpace ℝ (Fin i) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
          (Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin i)))
          [DiscreteTopology Λ'] [IsZLattice ℝ Λ'],
          IsSaturatedSublattice Λ b ι' Λ' →
          D ^ (k - i) * v < ZLattice.covolume Λ' volume) →
      ∀ (y : Λ →+ (Fin (k - 1) → ℤ)),
        (∀ s : Λ, y s = 0 ↔ ∃ m : ℤ, s = m • b) →
      ∀ (ψ : Multiplicative Λ →* Eˣ),
        NotRootOfUnity (ψ (Multiplicative.ofAdd b) : E) →
      ∀ {A : ℝ}, Real.log 2 ≤ A →
      let L' : ℝ := 1 + logPlus (‖(b : EuclideanSpace ℝ (Fin k))‖ / v)
      let F_k : ℝ := (F₀ * (k : ℝ) ^ ((5 : ℝ) / 2)) ^ k
      let K : ℕ := Nat.ceil (F_k * v)
      let S : ℝ := (K : ℝ) / (Q₀ * (k : ℝ) ^ 2)
      let J : ℕ := Nat.ceil (Z₀ * (k : ℝ) ^ 4 * (1 + L' / A))
      let T : ℕ := Nat.floor ((δ₀ / (k : ℝ) ^ 2) * (K : ℝ) * (J : ℝ))
      ∀ (c : RowIdx k K J → E),
        (∀ s ∈ sumsetKPlusOne Λ S, ∀ t : Fin (T + 1),
          ∑ row : RowIdx k K J,
            c row * interpEntry (y s) (ψ (Multiplicative.ofAdd s) : E)
              row.nu row.i row.j t.1 = 0) →
        c = 0 := by
  obtain ⟨C₂, C₃, hC₂, hC₃, hcoset⟩ := lem_coset hc₀
  let C₅ : ℝ := max 1 (7 / c₀)
  have hC₅_ge1 : 1 ≤ C₅ := le_max_left _ _
  let D₀Star : ℝ := max 1 (2 * C₂ * Q₀ + 1)
  let F₀Star : ℝ := max 1 (max (2 * Q₀ * C₃ + 1) (max (128 * C₅ * Q₀ / δ₀ + 1)
    (max (64 / (c₀ * δ₀) + 1) (max (Q₀ / c₀ + 1) (Q₀ + 1)))))
  let Z₀Star : ℝ := max 1 (2 / δ₀ + 1)
  refine ⟨D₀Star, F₀Star, Z₀Star, le_max_left _ _, le_max_left _ _, le_max_left _ _, ?_⟩
  intro D₀ F₀ Z₀ hD₀_ge hF₀_ge hZ₀_ge E _ _ k R hk hkR Λ _ _ hmin b hb D v hmin_sub
    y hy ψ hψ A hA L' F_k K S J T c hvan
  have hD₀_1 : 1 ≤ D₀ := le_trans (le_max_left _ _) hD₀_ge
  have hD₀_C₂ : 2 * C₂ * Q₀ + 1 ≤ D₀ := le_trans (le_max_right _ _) hD₀_ge
  have hZ₀_1 : 1 ≤ Z₀ := le_trans (le_max_left _ _) hZ₀_ge
  have hZ₀_δ : 2 / δ₀ + 1 ≤ Z₀ := le_trans (le_max_right _ _) hZ₀_ge
  have hF₀_C₃ : 2 * Q₀ * C₃ + 1 ≤ F₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hF₀_ge
  have hF₀_a : 128 * C₅ * Q₀ / δ₀ + 1 ≤ F₀ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hF₀_ge
  have hF₀_a0 : 64 / (c₀ * δ₀) + 1 ≤ F₀ :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hF₀_ge
  have hF₀_Qc : Q₀ / c₀ + 1 ≤ F₀ :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hF₀_ge
  have hF₀_Q : Q₀ + 1 ≤ F₀ :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hF₀_ge
  obtain ⟨hv_pos, hK_pos, hJ_pos, hK_ge_pow, hS_ge_k2, hS_ge_c₀, hS_pos, hcover, hD_ge1, hm_gt,
      hK_lt_m1⟩ :=
    prop_full_rank_params hc₀ hδ₀0 hQ₀ hD₀_1 hZ₀_1 hZ₀_δ hF₀_Qc hF₀_Q hA hk hkR Λ hmin b
  have hK_ge_Fkv : F_k * v ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  let m : ℕ := T / (k + 1)
  by_contra hc
  have hdich := algebraic_zero_estimate hk hK_pos hJ_pos Λ b hb y hy ψ hψ hS_pos c hc hvan
  rcases hdich with hA_case | hB_case | hC_case
  · rcases hA_case with ⟨l, hlk, N, hN1, hupper, V, cls, hV, hcls⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp only [zero_add, pow_one, pow_zero, mul_one] at hupper
      exact case_a_contra_zero hc₀ hδ₀0 hδ₀1 hF₀_a0 hk hJ_pos hN1 hK_ge_pow hm_gt hupper
    · have hN_ge := ball_packing_lower_bound hk hl_pos hlk Λ hc₀ hS_ge_c₀ hS_ge_k2 hmin hcover
        V hV cls hcls
      exact case_a_contra_pos hδ₀0 hδ₀1 hQ₀ hC₅_ge1 hv_pos hF₀_a hk hlk hK_pos hJ_pos
        rfl hK_ge_Fkv hm_gt hN_ge hupper
  · rcases hB_case with ⟨l, hl1, hlk, N, hupper, i, hi1, hile, ι', Λ', hdisc', hlat', hsat, cls, hcls⟩
    haveI := hdisc'
    haveI := hlat'
    have hik : i < k := by omega
    have hcov := hmin_sub i hi1 hik ι' Λ' hsat
    have hdisj := hcoset hk hi1 hik Λ hmin hD_ge1 hS_ge_k2 hcover ι' Λ' hsat.1 hsat.2.1 hcov cls hcls
    have hN_gt := case_bc_lower_bound hC₂ hC₃ hQ₀ hv_pos hD₀_C₂ hF₀_C₃ hk hkR hi1 hik hK_pos
      rfl rfl hK_ge_Fkv hdisj
    have hKl_le : (K : ℝ) ^ l ≤ (K : ℝ) ^ (k - i) :=
      pow_le_pow_right₀ hK_pos_real (by omega)
    linarith only [hupper, hN_gt, hKl_le]
  · rcases hC_case with ⟨l, hl1, hlk, N, hN1, hupper, hl_sub⟩
    rcases hl_sub with rfl | ⟨i, hi1, hile, ι', Λ', hdisc', hlat', hsat, cls, hcls⟩
    · rw [pow_one] at hupper
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hmul := le_mul_of_one_le_left hm_pos.le hN_ge1
      linarith only [hupper, hmul, hK_lt_m1]
    · haveI := hdisc'
      haveI := hlat'
      by_cases hl2 : l = 1
      · subst hl2
        rw [pow_one] at hupper
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hmul := le_mul_of_one_le_left hm_pos.le hN_ge1
        linarith only [hupper, hmul, hK_lt_m1]
      · have hik : i < k := by omega
        have hcov := hmin_sub i hi1 hik ι' Λ' hsat
        have hdisj := hcoset hk hi1 hik Λ hmin hD_ge1 hS_ge_k2 hcover ι' Λ' hsat.1 hsat.2.1 hcov
          cls hcls
        have hN_gt := case_bc_lower_bound hC₂ hC₃ hQ₀ hv_pos hD₀_C₂ hF₀_C₃ hk hkR hi1 hik hK_pos
          rfl rfl hK_ge_Fkv hdisj
        have hKl1_le : (K : ℝ) ^ (l - 1) ≤ (K : ℝ) ^ (k - i) :=
          pow_le_pow_right₀ hK_pos_real (by omega)
        have hKl1_lt_N : (K : ℝ) ^ (l - 1) < (N : ℝ) := lt_of_le_of_lt hKl1_le hN_gt
        have hK_l_eq : (K : ℝ) ^ l = (K : ℝ) ^ (l - 1) * (K : ℝ) := by
          conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
        have hprod_lt : (K : ℝ) ^ l < (N : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          rw [hK_l_eq]
          exact mul_lt_mul'' hKl1_lt_N hK_lt_m1 (by positivity) (by positivity)
        linarith only [hupper, hprod_lt]

end BugeaudPadicLogs
