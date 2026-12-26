-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs.ColTransform
public import BugeaudPadicLogs.Defs
public import BugeaudPadicLogs.Hadamard
public import BugeaudPadicLogs.HeightTools
public import BugeaudPadicLogs.Lattice
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Derivative Interpolation Matrix and Global Height Bounds (Section 4, Lemma 4.2)

Defines the higher-rank Gouillon–Chim derivative interpolation matrix (`ℳ`)
and its triangularly transformed, row-scaled version (`ℳ̃`), proves that
they have the same rank over `E`, and proves Lemma 4.2 (binomial size bound, finite-place column
bound, and global product-formula upper bound).
-/

@[expose] public section

open scoped BigOperators NumberField Matrix

namespace BugeaudPadicLogs

/-- Integer binomial coefficient `C(y, ν)` evaluated at `y : ℤ` and `ν : ℕ`, equal to
`y * (y - 1) * ... * (y - ν + 1) / ν!` in `ℤ`. -/
def intBinom (y : ℤ) (ν : ℕ) : ℤ :=
  (∏ j ∈ Finset.range ν, (y - (j : ℤ))) / (ν.factorial : ℤ)

/-- Multivariate integer binomial product `∏_{r : Fin (k-1)} C(y r, ν r)`. -/
def mvIntBinom {m : ℕ} (y : Fin m → ℤ) (ν : Fin m → ℕ) : ℤ :=
  ∏ r : Fin m, intBinom (y r) (ν r)

/-- Row index set `{ (ν, i, j) | (∑ r, ν r) + i ≤ K, j < J }` with automatic `Fintype` and `DecidableEq`. -/
abbrev RowIdx (k K J : ℕ) :=
  { p : (Fin (k - 1) → Fin (K + 1)) × Fin (K + 1) × Fin J //
    (∑ r, (p.1 r).1) + p.2.1.1 ≤ K }

/-- Extract the `ν : Fin (k - 1) → ℕ` tuple of a `RowIdx`. -/
def RowIdx.nu {k K J : ℕ} (row : RowIdx k K J) : Fin (k - 1) → ℕ :=
  fun r => (row.1.1 r).1

/-- Extract `i : ℕ` from a `RowIdx`. -/
def RowIdx.i {k K J : ℕ} (row : RowIdx k K J) : ℕ :=
  row.1.2.1.1

/-- Extract `j : ℕ` from a `RowIdx`. -/
def RowIdx.j {k K J : ℕ} (row : RowIdx k K J) : ℕ :=
  row.1.2.2.1

/-- Entry of the raw derivative interpolation matrix `ℳ` in row `(ν, i, j)` and column `(s, t)`:
`C(y(s), ν) * C(t, i) * j^(t - i) * ψ(s)^j` (0 when `t < i`, `0^0 = 1`). -/
noncomputable def interpEntry {E : Type*} [Field E] {k : ℕ}
    (y : Fin (k - 1) → ℤ) (ψs : E) (ν : Fin (k - 1) → ℕ) (i j t : ℕ) : E :=
  if t < i then 0
  else (mvIntBinom y ν : E) * (Nat.choose t i : E) * (j : E) ^ (t - i) * ψs ^ j

/-- Entry of the triangularly transformed and row-scaled matrix `ℳ̃`:
`C(y(s), ν) * ψ(s)^j * R₀^i * [x^i] F_t(j + x)`. -/
noncomputable def transformedEntry {E : Type*} [Field E] [CharZero E] {k : ℕ}
    (b₀ : ℕ) (y : Fin (k - 1) → ℤ) (ψs : E) (ν : Fin (k - 1) → ℕ) (i j t : ℕ) : E :=
  (mvIntBinom y ν : E) * ψs ^ j *
    (((lcmUpto b₀ : ℚ) ^ i * (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℚ) : E)

private lemma interpEntry_eq_uncond {E : Type*} [Field E] {k : ℕ}
    (y : Fin (k - 1) → ℤ) (ψs : E) (ν : Fin (k - 1) → ℕ) (i j t : ℕ) :
    interpEntry y ψs ν i j t =
      (mvIntBinom y ν : E) * (Nat.choose t i : E) * (j : E) ^ (t - i) * ψs ^ j := by
  unfold interpEntry
  split_ifs with h
  · simp [Nat.choose_eq_zero_of_lt h]
  · rfl

/-- The transformed entry is the triangular column combination of `interpEntry` scaled by `R₀^i`. -/
lemma transformedEntry_eq_sum {E : Type*} [Field E] [CharZero E] {k : ℕ}
    (b₀ : ℕ) (y : Fin (k - 1) → ℤ) (ψs : E) (ν : Fin (k - 1) → ℕ) (i j t : ℕ) :
    transformedEntry b₀ y ψs ν i j t =
      (lcmUpto b₀ : E) ^ i *
        ∑ t' ∈ Finset.range (t + 1),
          ((chimPoly b₀ t).coeff t' : E) * interpEntry y ψs ν i j t' := by
  unfold transformedEntry
  have hsum_q := sum_chimCoeff_choose_mul_pow b₀ t i j
  have hsum_e :
      (((Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℚ) : E) =
        ∑ t' ∈ Finset.range (t + 1),
          (((chimPoly b₀ t).coeff t' : ℚ) : E) * (Nat.choose t' i : E) * (j : E) ^ (t' - i) := by
    rw [← hsum_q]
    push_cast
    rfl
  rw [show (((lcmUpto b₀ : ℚ) ^ i * (Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℚ) : E) =
      (lcmUpto b₀ : E) ^ i * (((Polynomial.taylor (j : ℚ) (chimPoly b₀ t)).coeff i : ℚ) : E) by
    push_cast; rfl]
  rw [hsum_e]
  simp_rw [interpEntry_eq_uncond]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  ring

private lemma sum_range_choose_add (k K : ℕ) :
    ∑ m ∈ Finset.range (K + 1), Nat.choose (m + k) k = Nat.choose (K + k + 1) (k + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, show K + 1 + k = K + k + 1 by omega, add_comm,
      ← Nat.choose_succ_succ]

private lemma card_fin_sum_le (k : ℕ) :
    ∀ K : ℕ, Fintype.card { f : Fin k → Fin (K + 1) // ∑ r, (f r).1 ≤ K } =
      Nat.choose (K + k) k := by
  induction k with
  | zero =>
    intro K
    have : Unique { f : Fin 0 → Fin (K + 1) // ∑ r, (f r).1 ≤ K } :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun ⟨f, _⟩ => by ext i; exact i.elim0 }
    simp
  | succ k ih =>
    intro K
    let e : { f : Fin (k + 1) → Fin (K + 1) // ∑ r, (f r).1 ≤ K } ≃
        Σ m : Fin (K + 1), { g : Fin k → Fin (K - m.1 + 1) // ∑ r, (g r).1 ≤ K - m.1 } :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨f 0, ⟨fun r => ⟨(f r.succ).1, by
              have hsum : (f 0).1 + ∑ j : Fin k, (f j.succ).1 ≤ K := by
                simpa [Fin.sum_univ_succ] using hf
              have hle : (f r.succ).1 ≤ ∑ j : Fin k, (f j.succ).1 :=
                Finset.single_le_sum (f := fun j : Fin k => (f j.succ).1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
              omega⟩,
            by
              have hsum : (f 0).1 + ∑ j : Fin k, (f j.succ).1 ≤ K := by
                simpa [Fin.sum_univ_succ] using hf
              dsimp only
              omega⟩⟩
        invFun := fun ⟨m, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons m (fun r => ⟨(g r).1, by
              have hm : m.1 ≤ K := Nat.lt_succ_iff.mp m.2
              have hgr : (g r).1 ≤ K - m.1 := Nat.lt_succ_iff.mp (g r).2
              omega⟩), by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hm : m.1 ≤ K := Nat.lt_succ_iff.mp m.2
            omega⟩
        left_inv := fun ⟨f, hf⟩ => by
          refine Subtype.ext (funext fun i => ?_)
          refine Fin.cases ?_ ?_ i
          · exact Fin.ext (by simp [Fin.cons_zero])
          · intro j
            exact Fin.ext (by simp [Fin.cons_succ])
        right_inv := fun ⟨m, ⟨g, hg⟩⟩ => by
          refine Sigma.ext (Fin.ext (by simp [Fin.cons_zero])) (heq_of_eq ?_)
          refine Subtype.ext (funext fun r => ?_)
          exact Fin.ext (by simp [Fin.cons_succ]) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [ih]
    rw [Fin.sum_univ_eq_sum_range (fun m => Nat.choose (K - m + k) k)]
    have hrev :
        ∑ m ∈ Finset.range (K + 1), Nat.choose (K - m + k) k =
          ∑ n ∈ Finset.range (K + 1), Nat.choose (n + k) k := by
      simpa [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun n => Nat.choose (n + k) k) (K + 1)
    rw [hrev, sum_range_choose_add]
    have hadd : K + k + 1 = K + (k + 1) := by omega
    rw [hadd]

/-- Exact row count `M = J * C(K + k, k)`. -/
lemma card_rowIdx (k K J : ℕ) (hk : 1 ≤ k) :
    Fintype.card (RowIdx k K J) = J * Nat.choose (K + k) k := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  let e : RowIdx k K J ≃
      Fin J × { f : Fin (k - 1 + 1) → Fin (K + 1) // ∑ r, (f r).1 ≤ K } :=
    { toFun := fun ⟨⟨ν, i, j⟩, h⟩ =>
        ⟨j, ⟨fun r => if hr : r.1 < k - 1 then ν ⟨r.1, hr⟩ else i, by
          rw [Fin.sum_univ_castSucc]
          have h1 : ∀ r : Fin (k - 1),
              ((if hr : (r.castSucc : Fin (k - 1 + 1)).1 < k - 1 then
                ν ⟨(r.castSucc : Fin (k - 1 + 1)).1, hr⟩ else i) : Fin (K + 1)).1 = (ν r).1 := by
            intro r
            simp [Fin.val_castSucc, r.2]
          have h2 : ((if hr : (Fin.last (k - 1)).1 < k - 1 then
              ν ⟨(Fin.last (k - 1)).1, hr⟩ else i) : Fin (K + 1)).1 = i.1 := by
            simp
          simp_rw [h1, h2]
          exact h⟩⟩
      invFun := fun ⟨j, ⟨f, hf⟩⟩ =>
        ⟨⟨fun r => f r.castSucc, f (Fin.last (k - 1)), j⟩, by
          simpa [Fin.sum_univ_castSucc] using hf⟩
      left_inv := fun ⟨⟨ν, i, j⟩, _⟩ => by
        refine Subtype.ext (Prod.ext (funext fun r => ?_) (Prod.ext ?_ rfl))
        · simp [Fin.val_castSucc, r.2]
        · simp
      right_inv := fun ⟨j, ⟨f, _⟩⟩ => by
        refine Prod.ext rfl (Subtype.ext (funext fun r => ?_))
        by_cases hr : r.1 < k - 1
        · simp only [hr, dite_true]
          congr 1
        · simp only [hr, dite_false]
          have hrlast : Fin.last (k - 1) = r := by
            apply Fin.ext
            have hrlt : r.1 < k - 1 + 1 := r.2
            simp only [Fin.val_last]
            omega
          rw [hrlast] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_fin_sum_le, hk1]

/-- If the raw interpolation matrix `ℳ` on columns `Scol × {0, ..., T}` has full row rank
(every nonzero linear combination of rows is nonzero at some column `(s, t)`), then the
transformed matrix `ℳ̃` has a nonzero `M × M` submatrix (`det ≠ 0`). -/
theorem exists_nonzero_minor_transformed {E : Type*} [Field E] [CharZero E]
    {k K J T b₀ : ℕ} (hb₀ : 1 ≤ b₀)
    {ColS : Type*} [Fintype ColS]
    (y : ColS → Fin (k - 1) → ℤ) (ψ : ColS → E)
    (hfull : ∀ (c : RowIdx k K J → E),
      (∀ (s : ColS) (t : Fin (T + 1)),
        ∑ row : RowIdx k K J, c row * interpEntry (y s) (ψ s) row.nu row.i row.j t.1 = 0) →
      c = 0) :
    ∃ cols : RowIdx k K J → ColS × Fin (T + 1),
      (Matrix.of fun (row col : RowIdx k K J) =>
        transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
          row.nu row.i row.j (cols col).2.1).det ≠ 0 := by
  classical
  let M_tr : Matrix (RowIdx k K J) (ColS × Fin (T + 1)) E :=
    Matrix.of fun row col =>
      transformedEntry b₀ (y col.1) (ψ col.1) row.nu row.i row.j col.2.1
  -- Step 1: M_tr also has full row rank by triangularity of chimPoly and R₀ ≠ 0.
  have hfull_tr : ∀ (c : RowIdx k K J → E),
      (∀ col : ColS × Fin (T + 1), ∑ row : RowIdx k K J, c row * M_tr row col = 0) →
      c = 0 := by
    intro c hc
    let c' : RowIdx k K J → E := fun row => c row * (lcmUpto b₀ : E) ^ row.i
    have hc'_raw : ∀ (s : ColS) (t : Fin (T + 1)),
        ∑ row : RowIdx k K J, c' row * interpEntry (y s) (ψ s) row.nu row.i row.j t.1 = 0 := by
      intro s t
      induction ht_val : t.1 using Nat.strong_induction_on generalizing t with
      | _ m ih =>
        have hcol := hc (s, t)
        have htr : ∑ row : RowIdx k K J, c row * M_tr row (s, t) =
            ∑ t' ∈ Finset.range (m + 1),
              ((chimPoly b₀ m).coeff t' : E) *
                ∑ row : RowIdx k K J,
                  c' row * interpEntry (y s) (ψ s) row.nu row.i row.j t' := by
          simp only [M_tr, Matrix.of_apply, transformedEntry_eq_sum, ht_val]
          trans (∑ row : RowIdx k K J, ∑ t' ∈ Finset.range (m + 1),
              ((chimPoly b₀ m).coeff t' : E) *
                (c' row * interpEntry (y s) (ψ s) row.nu row.i row.j t'))
          · refine Finset.sum_congr rfl fun row _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ => ?_
            simp only [c']
            ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t' _ => ?_
            rw [Finset.mul_sum]
        rw [htr, Finset.sum_range_succ] at hcol
        have hprev : ∑ t' ∈ Finset.range m,
            ((chimPoly b₀ m).coeff t' : E) *
              ∑ row : RowIdx k K J,
                c' row * interpEntry (y s) (ψ s) row.nu row.i row.j t' = 0 := by
          refine Finset.sum_eq_zero fun t' ht' => ?_
          have ht'_lt : t' < m := Finset.mem_range.mp ht'
          have ht'_bound : t' < T + 1 := lt_trans ht'_lt (ht_val ▸ t.2)
          have h0 := ih t' ht'_lt ⟨t', ht'_bound⟩ rfl
          simp [h0]
        rw [hprev, zero_add] at hcol
        have hlead_pos : 0 < (chimPoly b₀ m).coeff m := chimPoly_leadingCoeff_pos hb₀ m
        have hlead_ne : ((chimPoly b₀ m).coeff m : E) ≠ 0 := by
          exact_mod_cast ne_of_gt hlead_pos
        have hres := (mul_eq_zero.mp hcol).resolve_left hlead_ne
        simpa [ht_val] using hres
    have hc'_zero : c' = 0 := hfull c' hc'_raw
    funext row
    have hrow : c row * (lcmUpto b₀ : E) ^ row.i = 0 := congr_fun hc'_zero row
    have hlcm_ne : (lcmUpto b₀ : E) ^ row.i ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt (lcmUpto_pos b₀)))
    exact (mul_eq_zero.mp hrow).resolve_right hlcm_ne
  -- Step 2: The columns of M_tr span (RowIdx k K J → E).
  have hspan : Submodule.span E (Set.range (fun col : ColS × Fin (T + 1) =>
      fun row : RowIdx k K J => M_tr row col)) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span E (Set.range (fun col : ColS × Fin (T + 1) =>
        fun row : RowIdx k K J => M_tr row col)) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let c : RowIdx k K J → E := fun row => φ (Pi.single row 1)
    have hc : ∀ col : ColS × Fin (T + 1), ∑ row : RowIdx k K J, c row * M_tr row col = 0 := by
      intro col
      have hmem : (fun row => M_tr row col) ∈ LinearMap.ker φ :=
        hφ_ker (Submodule.subset_span ⟨col, rfl⟩)
      rw [LinearMap.mem_ker] at hmem
      have hdecomp : (fun row => M_tr row col) =
          ∑ row : RowIdx k K J, M_tr row col • Pi.single row (1 : E) := by
        ext row
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hmem
      simpa [c, smul_eq_mul, mul_comm] using hmem
    have hc0 : c = 0 := hfull_tr c hc
    apply hφ_ne
    refine LinearMap.ext fun v => ?_
    have hv : v = ∑ row : RowIdx k K J, v row • Pi.single row (1 : E) := by
      ext row
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun row _ => ?_
    have hrow : φ (Pi.single row 1) = 0 := congr_fun hc0 row
    rw [hrow, mul_zero]
  -- Step 3: Extract a basis of (RowIdx k K J → E) from the columns of M_tr.
  let vcol : ColS × Fin (T + 1) → (RowIdx k K J → E) := fun col row => M_tr row col
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent E (Set.range vcol)
  have hI_top : Submodule.span E I = ⊤ := by
    rw [hI_span, hspan]
  let B := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have hI_fin : I.Finite := (Set.finite_range vcol).subset hI_sub
  let : Fintype I := hI_fin.fintype
  have hcard : Fintype.card I = Fintype.card (RowIdx k K J) := by
    have h1 : Module.finrank E (RowIdx k K J → E) = Fintype.card I :=
      Module.finrank_eq_card_basis B
    have h2 : Module.finrank E (RowIdx k K J → E) = Fintype.card (RowIdx k K J) :=
      Module.finrank_pi E
    exact h1.symm.trans h2
  let e : RowIdx k K J ≃ I := (Fintype.equivOfCardEq hcard).symm
  let cols : RowIdx k K J → ColS × Fin (T + 1) :=
    fun col => Classical.choose (hI_sub (e col).2)
  have hcols : ∀ col : RowIdx k K J, vcol (cols col) = (e col).1 :=
    fun col => Classical.choose_spec (hI_sub (e col).2)
  refine ⟨cols, ?_⟩
  let A : Matrix (RowIdx k K J) (RowIdx k K J) E :=
    Matrix.of fun row col =>
      transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
        row.nu row.i row.j (cols col).2.1
  intro hdet0
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hlin_comb : ∑ col : RowIdx k K J, v col • (e col).1 = 0 := by
    ext row
    have hrow : (A.mulVec v) row = 0 := congr_fun hv_zero row
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at hrow
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have heq : ∀ col, v col * (e col).1 row =
        transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
          row.nu row.i row.j (cols col).2.1 * v col := fun col => by
      have hc := congr_fun (hcols col) row
      simp only [vcol, M_tr, Matrix.of_apply] at hc
      rw [← hc, mul_comm]
    simp_rw [heq]
    exact hrow
  have hli_comp : LinearIndependent E (fun col : RowIdx k K J => (e col).1) :=
    hI_li.comp e e.injective
  have hv_all : ∀ col, v col = 0 := fun col =>
    (Fintype.linearIndependent_iff.mp hli_comp) v hlin_comb col
  exact hv_ne (funext hv_all)

private lemma factorial_dvd_prod_int (y : ℤ) (ν : ℕ) :
    (ν.factorial : ℤ) ∣ ∏ j ∈ Finset.range ν, (y - (j : ℤ)) := by
  by_cases hy : 0 ≤ y
  · lift y to ℕ using hy
    by_cases hlt : y < ν
    · have h0 : (∏ j ∈ Finset.range ν, ((y : ℤ) - (j : ℤ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by ring)
      rw [h0]
      exact dvd_zero _
    · push Not at hlt
      have hprod : (∏ j ∈ Finset.range ν, ((y : ℤ) - (j : ℤ))) = (Nat.descFactorial y ν : ℤ) := by
        clear hlt
        induction ν with
        | zero => simp
        | succ ν ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
          by_cases hle : ν ≤ y
          · push_cast [Nat.cast_sub hle]
            ring
          · push Not at hle
            have h0 : Nat.descFactorial y ν = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hle
            simp [h0]
      rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      exact dvd_mul_right _ _
  · push Not at hy
    obtain ⟨m, hm⟩ : ∃ m : ℕ, y = -(m : ℤ) := ⟨(-y).toNat, by omega⟩
    rw [hm]
    have hprod :
        ∏ j ∈ Finset.range ν, (-(m : ℤ) - (j : ℤ)) =
          (-1 : ℤ) ^ ν * (Nat.ascFactorial m ν : ℤ) := by
      induction ν with
      | zero => simp
      | succ ν ih =>
        rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, pow_succ]
        push_cast
        ring
    rw [hprod]
    refine dvd_mul_of_dvd_right ?_ _
    have hasc : Nat.ascFactorial m ν = Nat.descFactorial (m + ν - 1) ν := by
      cases ν with
      | zero => simp
      | succ ν =>
        have h : m + (ν + 1) - 1 = m + ν := by omega
        rw [h]
        have hprod1 : Nat.ascFactorial m (ν + 1) = ∏ j ∈ Finset.range (ν + 1), (m + j) := by
          clear h
          induction (ν + 1) with
          | zero => simp
          | succ r ih => rw [Nat.ascFactorial_succ, Finset.prod_range_succ, ih]; ring
        rw [hprod1, Nat.descFactorial_eq_prod_range]
        refine Finset.prod_nbij' (fun j => ν - j) (fun j => ν - j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j hj; rw [Finset.mem_range] at hj; omega
        · intro j hj; rw [Finset.mem_range] at hj; omega
        · intro j hj; rw [Finset.mem_range] at hj; omega
    rw [hasc, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    exact dvd_mul_right _ _

private lemma intBinom_cast_real (y : ℤ) (ν : ℕ) :
    (intBinom y ν : ℝ) = (∏ j ∈ Finset.range ν, ((y : ℝ) - (j : ℝ))) / (ν.factorial : ℝ) := by
  unfold intBinom
  obtain ⟨k, hk⟩ := factorial_dvd_prod_int y ν
  have hfac_ne : (ν.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)
  have hdiv : (∏ j ∈ Finset.range ν, (y - (j : ℤ))) / (ν.factorial : ℤ) = k := by
    rw [hk, Int.mul_ediv_cancel_left _ hfac_ne]
  rw [hdiv]
  have hk_real : (∏ j ∈ Finset.range ν, ((y : ℝ) - (j : ℝ))) = (ν.factorial : ℝ) * (k : ℝ) := by
    have := congr_arg (Int.cast (R := ℝ)) hk
    simpa [Int.cast_prod] using this
  rw [hk_real, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν))]

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

private lemma abs_intBinom_le (y : ℤ) (ν : ℕ) :
    |(intBinom y ν : ℝ)| ≤ (|(y : ℝ)| + (ν : ℝ)) ^ ν / (ν.factorial : ℝ) := by
  rw [intBinom_cast_real, abs_div]
  rw [abs_of_pos (show (0 : ℝ) < (ν.factorial : ℝ) from Nat.cast_pos.mpr (Nat.factorial_pos ν))]
  gcongr
  rw [Finset.abs_prod]
  calc ∏ j ∈ Finset.range ν, |(y : ℝ) - (j : ℝ)|
      ≤ ∏ _j ∈ Finset.range ν, (|(y : ℝ)| + (ν : ℝ)) := by
        refine prod_le_prod_real _ _ _ (fun _ _ => abs_nonneg _) fun j hj => ?_
        have hjlt : (j : ℝ) ≤ (ν : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj))
        calc |(y : ℝ) - (j : ℝ)|
            ≤ |(y : ℝ)| + |(j : ℝ)| := abs_sub _ _
          _ = |(y : ℝ)| + (j : ℝ) := by
              rw [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j)]
          _ ≤ |(y : ℝ)| + (ν : ℝ) := by linarith
    _ = (|(y : ℝ)| + (ν : ℝ)) ^ ν := by simp

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  exact le_trans
    (Finset.single_le_sum (f := fun m => x ^ m / (m.factorial : ℝ)) (fun m _ => by positivity) hmem)
    hsum

/-- **Lemma 4.2(i):** Absolute binomial bound `|C(y(s), ν)| ≤ exp(C_bin * K * (L' + k log(2k)))`. -/
theorem lem_global_height_binom :
    ∃ C_bin : ℝ, 0 < C_bin ∧
    ∀ {k K : ℕ} (hk : 2 ≤ k) (hK : 1 ≤ K)
      {B₀ v S : ℝ} (hv : 0 < v) (hB₀ : 0 ≤ B₀) (hS : 0 ≤ S) (hSK : S ≤ (K : ℝ))
      (ys : Fin (k - 1) → ℤ)
      (hys : ∀ r : Fin (k - 1),
        |(ys r : ℝ)| ≤ (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v) * ((k + 1 : ℝ) * S))
      (ν : Fin (k - 1) → ℕ) (hν : ∑ r, ν r ≤ K),
      |(mvIntBinom ys ν : ℝ)| ≤
        Real.exp (C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ)))) := by
  refine ⟨5, by norm_num, ?_⟩
  intro k K hk hK B₀ v S hv hB₀ hS hSK ys hys ν hν
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let M₀ : ℝ := (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v) * (k + 1 : ℝ) + 1
  have hM₀_ge1 : 1 ≤ M₀ := by
    have : 0 ≤ (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v) * (k + 1 : ℝ) := by positivity
    linarith
  have hM₀_pos : 0 < M₀ := by linarith
  -- Bound each factor |intBinom (ys r) (ν r)| ≤ M₀^(ν r) * (K^(ν r) / (ν r)!)
  have hfactor : ∀ r : Fin (k - 1),
      |(intBinom (ys r) (ν r) : ℝ)| ≤
        M₀ ^ (ν r) * ((K : ℝ) ^ (ν r) / ((ν r).factorial : ℝ)) := by
    intro r
    have hνr_le : (ν r : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hν
    have hy_le : |(ys r : ℝ)| + (ν r : ℝ) ≤ M₀ * (K : ℝ) := by
      have h1 := hys r
      have h2 : (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v) * ((k + 1 : ℝ) * S) ≤
          (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v) * ((k + 1 : ℝ) * (K : ℝ)) := by
        gcongr
      linarith
    calc |(intBinom (ys r) (ν r) : ℝ)|
        ≤ (|(ys r : ℝ)| + (ν r : ℝ)) ^ (ν r) / ((ν r).factorial : ℝ) := abs_intBinom_le _ _
      _ ≤ (M₀ * (K : ℝ)) ^ (ν r) / ((ν r).factorial : ℝ) := by gcongr
      _ = M₀ ^ (ν r) * ((K : ℝ) ^ (ν r) / ((ν r).factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
  -- Product over r : Fin (k - 1)
  have hprod_le : |(mvIntBinom ys ν : ℝ)| ≤ M₀ ^ K * Real.exp ((k : ℝ) * (K : ℝ)) := by
    unfold mvIntBinom
    rw [Int.cast_prod, Finset.abs_prod]
    calc ∏ r : Fin (k - 1), |(intBinom (ys r) (ν r) : ℝ)|
        ≤ ∏ r : Fin (k - 1), (M₀ ^ (ν r) * ((K : ℝ) ^ (ν r) / ((ν r).factorial : ℝ))) := by
          gcongr with r _
          exact hfactor r
      _ = (∏ r : Fin (k - 1), M₀ ^ (ν r)) *
            (∏ r : Fin (k - 1), (K : ℝ) ^ (ν r) / ((ν r).factorial : ℝ)) :=
          Finset.prod_mul_distrib
      _ ≤ M₀ ^ K * (∏ _r : Fin (k - 1), Real.exp (K : ℝ)) := by
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
          · rw [Finset.prod_pow_eq_pow_sum]
            exact pow_le_pow_right₀ hM₀_ge1 hν
          · exact prod_le_prod_real Finset.univ
              (fun r : Fin (k - 1) => (K : ℝ) ^ (ν r) / ((ν r).factorial : ℝ))
              (fun _ : Fin (k - 1) => Real.exp (K : ℝ))
              (fun _ _ => by positivity)
              (fun r _ => pow_div_factorial_le_exp (le_of_lt hK_pos) (ν r))
      _ = M₀ ^ K * Real.exp (((k - 1 : ℕ) : ℝ) * (K : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
      _ ≤ M₀ ^ K * Real.exp ((k : ℝ) * (K : ℝ)) := by
          gcongr
          exact Nat.sub_le k 1
  -- Bound log M₀ ≤ logPlus (B₀ / v) + 3 * k * log (2 * k)
  have h2k_gt1 : (1 : ℝ) < 2 * (k : ℝ) := by linarith
  have hlog2k_ge1 : (1 : ℝ) ≤ Real.log (2 * (k : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    have he4 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he4
      _ ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by norm_num) h4
  have hM₀_upper : M₀ ≤ max 1 (B₀ / v) * (2 * (k : ℝ)) ^ (3 * k) := by
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ 2 * (k : ℝ) := by
      have h1 : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        rw [Real.sqrt_le_left (le_of_lt hk_pos)]
        nlinarith
      linarith
    have hpow_le : (Real.sqrt (k : ℝ)) ^ (k - 1) ≤ (2 * (k : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _
    have hk1_le : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    have hk_le : (k : ℝ) ≤ 2 * (k : ℝ) := by linarith
    have hcoeff : (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (k + 1 : ℝ) ≤
        (2 * (k : ℝ)) ^ (k + 1) := by
      have hexp : k - 1 + 1 + 1 = k + 1 := by omega
      calc (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (k + 1 : ℝ)
          ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) ^ (k - 1) * (2 * (k : ℝ)) := by gcongr
        _ = (2 * (k : ℝ)) ^ (k - 1 + 1 + 1) := by ring
        _ = (2 * (k : ℝ)) ^ (k + 1) := by rw [hexp]
    have hbv : B₀ / v ≤ max 1 (B₀ / v) := le_max_right _ _
    have h1max : (1 : ℝ) ≤ max 1 (B₀ / v) := le_max_left _ _
    have h2kp : (2 * (k : ℝ)) ^ (k + 1) + 1 ≤ (2 * (k : ℝ)) ^ (3 * k) := by
      have h1le : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ (k + 1) := one_le_pow₀ (le_of_lt h2k_gt1)
      have h2le : (2 : ℝ) * (2 * (k : ℝ)) ^ (k + 1) ≤ (2 * (k : ℝ)) ^ (k + 2) := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hpow_mono : (2 * (k : ℝ)) ^ (k + 2) ≤ (2 * (k : ℝ)) ^ (3 * k) :=
        pow_le_pow_right₀ (le_of_lt h2k_gt1) (by omega)
      linarith
    have hmul_c : (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (k + 1 : ℝ) * (B₀ / v) ≤
        (2 * (k : ℝ)) ^ (k + 1) * max 1 (B₀ / v) :=
      mul_le_mul hcoeff hbv (by positivity) (by positivity)
    calc M₀ = (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (k + 1 : ℝ) * (B₀ / v) + 1 := by
          simp only [M₀]; ring
      _ ≤ (2 * (k : ℝ)) ^ (k + 1) * max 1 (B₀ / v) + 1 * max 1 (B₀ / v) := by
          linarith
      _ = max 1 (B₀ / v) * ((2 * (k : ℝ)) ^ (k + 1) + 1) := by ring
      _ ≤ max 1 (B₀ / v) * (2 * (k : ℝ)) ^ (3 * k) := by
          exact mul_le_mul_of_nonneg_left h2kp (by linarith)
  have hlogM₀ : Real.log M₀ ≤ logPlus (B₀ / v) + 3 * (k : ℝ) * Real.log (2 * (k : ℝ)) := by
    have hmax_pos : 0 < max 1 (B₀ / v) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog_max : Real.log (max 1 (B₀ / v)) = logPlus (B₀ / v) := by
      unfold logPlus
      by_cases h : B₀ / v ≤ 1
      · rw [max_eq_left h, Real.log_one]
        by_cases h0 : B₀ / v = 0
        · simp [h0]
        · have hpos : 0 < B₀ / v := lt_of_le_of_ne (by positivity) (Ne.symm h0)
          rw [max_eq_left (Real.log_nonpos (le_of_lt hpos) h)]
      · push Not at h
        rw [max_eq_right (le_of_lt h), max_eq_right (Real.log_nonneg (le_of_lt h))]
    calc Real.log M₀
        ≤ Real.log (max 1 (B₀ / v) * (2 * (k : ℝ)) ^ (3 * k)) :=
          Real.log_le_log hM₀_pos hM₀_upper
      _ = Real.log (max 1 (B₀ / v)) + Real.log ((2 * (k : ℝ)) ^ (3 * k)) :=
          Real.log_mul (ne_of_gt hmax_pos)
            (ne_of_gt (pow_pos (show (0 : ℝ) < 2 * (k : ℝ) by positivity) (3 * k)))
      _ = logPlus (B₀ / v) + ((3 * k : ℕ) : ℝ) * Real.log (2 * (k : ℝ)) := by
          rw [hlog_max, Real.log_pow]
      _ = logPlus (B₀ / v) + 3 * (k : ℝ) * Real.log (2 * (k : ℝ)) := by push_cast; ring
  have hM₀_pow_eq : M₀ ^ K = Real.exp ((K : ℝ) * Real.log M₀) := by
    rw [Real.exp_natCast_mul, Real.exp_log hM₀_pos]
  calc |(mvIntBinom ys ν : ℝ)|
      ≤ M₀ ^ K * Real.exp ((k : ℝ) * (K : ℝ)) := hprod_le
    _ = Real.exp ((K : ℝ) * Real.log M₀ + (k : ℝ) * (K : ℝ)) := by
        rw [hM₀_pow_eq, Real.exp_add]
    _ ≤ Real.exp (5 * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ)))) := by
        gcongr
        have hlp : 0 ≤ logPlus (B₀ / v) := logPlus_nonneg _
        have hklog : (k : ℝ) ≤ (k : ℝ) * Real.log (2 * (k : ℝ)) := by nlinarith
        have h1 : (K : ℝ) * Real.log M₀ ≤
            (K : ℝ) * (logPlus (B₀ / v) + 3 * (k : ℝ) * Real.log (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hlogM₀ (le_of_lt hK_pos)
        nlinarith

/-- **Lemma 4.2(ii):** Finite-place column bound on `ℳ̃`:
for every finite place `w` of `E`, `w (ℳ̃_{(ν,i,j),(s,t)}) ≤ (max 1 (w (ψ s)))^J`. -/
theorem lem_global_height_finite_place {E : Type*} [Field E] [NumberField E]
    (w : NumberField.FinitePlace E) {k b₀ J : ℕ} (hb₀ : 1 ≤ b₀)
    (ys : Fin (k - 1) → ℤ) (ψs : E) (ν : Fin (k - 1) → ℕ) (i j t : ℕ) (hj : j < J) :
    w (transformedEntry b₀ ys ψs ν i j t) ≤ (max 1 (w ψs)) ^ J := by
  unfold transformedEntry
  obtain ⟨n, hn⟩ := lem_col_transform_int hb₀ i j t
  rw [hn]
  have hcast : ((n : ℚ) : E) = (n : E) := by norm_cast
  rw [hcast]
  rw [map_mul, map_mul, map_pow]
  have hna : IsNonarchimedean (fun x : E => w x) := fun x y => w.add_le x y
  have h1 : w (mvIntBinom ys ν : E) ≤ 1 :=
    hna.apply_intCast_le_one (map_zero_le w 1) (map_one w) (fun a => map_neg_eq_map w a)
  have h2 : w (n : E) ≤ 1 := by
    have : ((n : ℤ) : E) = (n : E) := by norm_cast
    rw [← this]
    exact hna.apply_intCast_le_one (map_zero_le w 1) (map_one w) (fun a => map_neg_eq_map w a)
  have h3 : (w ψs) ^ j ≤ (max 1 (w ψs)) ^ J := by
    calc (w ψs) ^ j
        ≤ (max 1 (w ψs)) ^ j := pow_le_pow_left₀ (apply_nonneg w ψs) (le_max_right _ _) j
      _ ≤ (max 1 (w ψs)) ^ J := pow_le_pow_right₀ (le_max_left _ _) (le_of_lt hj)
  have hnn1 : 0 ≤ w (mvIntBinom ys ν : E) := apply_nonneg w _
  have hnn2 : 0 ≤ (w ψs) ^ j := pow_nonneg (apply_nonneg w _) _
  have hnn3 : 0 ≤ w (n : E) := apply_nonneg w _
  calc w (mvIntBinom ys ν : E) * (w ψs) ^ j * w (n : E)
      ≤ 1 * (max 1 (w ψs)) ^ J * 1 := by gcongr
    _ = (max 1 (w ψs)) ^ J := by ring

private lemma hasFiniteSupport_posLog_finitePlace {E : Type*} [Field E] [NumberField E] (x : E) :
    (Function.support (fun w : NumberField.FinitePlace E => Real.posLog (w x))).Finite := by
  by_cases hx : x = 0
  · subst hx
    have : (fun w : NumberField.FinitePlace E => Real.posLog (w 0)) = 0 := by
      ext w
      simp [Real.posLog]
    rw [this]
    simp
  · have hmul := NumberField.FinitePlace.hasFiniteMulSupport hx
    refine hmul.subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1
    apply hw
    rw [h1, Real.posLog_one]

private lemma global_height_place_bounds
    {E : Type} [Field E] [NumberField E]
    {k K J T : ℕ} (hk : 2 ≤ k) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    {δ A B₀ v S C' C_bin : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδJ : 2 ≤ δ * (J : ℝ))
    (hT : (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ))
    (hv : 0 < v) (hB₀ : 0 ≤ B₀) (hS : 0 ≤ S) (hSK : S ≤ (K : ℝ)) (hC_bin : 0 < C_bin)
    {ColS : Type*}
    (y : ColS → Fin (k - 1) → ℤ) (ψ : ColS → E)
    (hbinom : ∀ (s : ColS) (ν : Fin (k - 1) → ℕ), ∑ r, ν r ≤ K →
      |(mvIntBinom (y s) ν : ℝ)| ≤
        Real.exp (C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ)))))
    (cols : RowIdx k K J → ColS × Fin (T + 1))
    (hΔ : (Matrix.of fun (row col : RowIdx k K J) =>
      transformedEntry (Nat.floor (δ * (J : ℝ))) (y (cols col).1) (ψ (cols col).1)
        row.nu row.i row.j (cols col).2.1).det ≠ 0) :
    let b₀ : ℕ := Nat.floor (δ * (J : ℝ))
    let M : ℕ := Fintype.card (RowIdx k K J)
    let Δ : E := (Matrix.of fun (row col : RowIdx k K J) =>
      transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
        row.nu row.i row.j (cols col).2.1).det
    let B_log : ℝ :=
      C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
      8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)
    1 ≤ M ∧
    (∀ w : NumberField.InfinitePlace E,
      Real.log (w Δ) ≤ ((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log +
        (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) ∧
    (∀ w : NumberField.FinitePlace E,
      Real.log (w Δ) ≤ (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) := by
  intro b₀ M Δ B_log
  have hb₀ : 1 ≤ b₀ := by
    have h2 : (2 : ℕ) ≤ b₀ := Nat.le_floor (by exact_mod_cast hδJ)
    omega
  have hM : 1 ≤ M := by
    have hcard := card_rowIdx k K J (by omega)
    have hchoose : 1 ≤ Nat.choose (K + k) k := Nat.choose_pos (by omega)
    show 1 ≤ Fintype.card (RowIdx k K J)
    rw [hcard]
    exact Nat.mul_pos hJ hchoose
  have hlog_ed_nonneg : 0 ≤ Real.log (Real.exp 1 / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ0]
    have : (1 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)
    nlinarith
  have hBlog_nonneg : 0 ≤ B_log := by
    have hlp : 0 ≤ logPlus (B₀ / v) := logPlus_nonneg _
    have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  refine ⟨hM, ?_, ?_⟩
  · -- Infinite place bound via Hadamard
    intro w
    let e : Fin M ≃ RowIdx k K J := (Fintype.equivFin (RowIdx k K J)).symm
    let A : Matrix (Fin M) (Fin M) ℂ :=
      Matrix.of fun r c =>
        w.embedding (transformedEntry b₀ (y (cols (e c)).1) (ψ (cols (e c)).1)
          (e r).nu (e r).i (e r).j (cols (e c)).2.1)
    have hdetA : A.det = w.embedding Δ := by
      let A_E : Matrix (RowIdx k K J) (RowIdx k K J) E :=
        Matrix.of fun row col =>
          transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
            row.nu row.i row.j (cols col).2.1
      have h1 : A = w.embedding.mapMatrix (A_E.submatrix e e) := by
        ext r c
        rfl
      rw [h1, ← RingHom.map_det, Matrix.det_submatrix_equiv_self]
    have hdetA_ne : A.det ≠ 0 := by
      rw [hdetA]
      exact map_ne_zero_iff w.embedding w.embedding.injective |>.mpr hΔ
    have hwΔ : w Δ = ‖A.det‖ := by
      rw [hdetA, NumberField.InfinitePlace.norm_embedding_eq]
    let colB : Fin M → ℝ := fun c => Real.exp B_log * (max 1 (w (ψ (cols (e c)).1))) ^ J
    have hcolB_ge1 : ∀ c, 1 ≤ colB c := fun c => by
      have h1 : 1 ≤ Real.exp B_log := Real.one_le_exp hBlog_nonneg
      have h2 : 1 ≤ (max 1 (w (ψ (cols (e c)).1))) ^ J := one_le_pow₀ (le_max_left _ _)
      nlinarith
    have hcol : ∀ r c, ‖A r c‖ ≤ colB c := fun r c => by
      simp only [A, Matrix.of_apply, transformedEntry, map_mul, map_pow, norm_mul, norm_pow]
      have hν_le : ∑ idx, (e r).nu idx ≤ K := by
        have hsum := (e r).2
        dsimp only [RowIdx.nu]
        omega
      have hi_le : (e r).i ≤ K := by
        have hsum := (e r).2
        dsimp only [RowIdx.i]
        omega
      have hj_lt : (e r).j < J := (e r).1.2.2.2
      have ht_le : ((cols (e c)).2.1 : ℝ) ≤ δ * (K : ℝ) * (J : ℝ) := by
        have htT : ((cols (e c)).2.1 : ℝ) ≤ (T : ℝ) :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (cols (e c)).2.2)
        linarith
      have h1 : ‖w.embedding (mvIntBinom (y (cols (e c)).1) (e r).nu : E)‖ ≤
          Real.exp (C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ)))) := by
        rw [map_intCast, Complex.norm_intCast]
        exact hbinom (cols (e c)).1 (e r).nu hν_le
      have h2 : ‖w.embedding (ψ (cols (e c)).1)‖ ^ (e r).j ≤ (max 1 (w (ψ (cols (e c)).1))) ^ J := by
        have heq : ‖w.embedding (ψ (cols (e c)).1)‖ = w (ψ (cols (e c)).1) :=
          NumberField.InfinitePlace.norm_embedding_eq w _
        rw [heq]
        calc (w (ψ (cols (e c)).1)) ^ (e r).j
            ≤ (max 1 (w (ψ (cols (e c)).1))) ^ (e r).j :=
              pow_le_pow_left₀ (apply_nonneg w _) (le_max_right _ _) _
          _ ≤ (max 1 (w (ψ (cols (e c)).1))) ^ J :=
              pow_le_pow_right₀ (le_max_left _ _) (le_of_lt hj_lt)
      have h3 : ‖w.embedding (((lcmUpto b₀ : ℚ) ^ (e r).i *
          (Polynomial.taylor ((e r).j : ℚ) (chimPoly b₀ (cols (e c)).2.1)).coeff (e r).i : ℚ) : E)‖ ≤
          Real.exp (8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
        obtain ⟨n, hn⟩ := lem_col_transform_int hb₀ (e r).i (e r).j (cols (e c)).2.1
        have hq_nn : 0 ≤ ((lcmUpto b₀ : ℝ) ^ (e r).i *
            ((Polynomial.taylor ((e r).j : ℚ) (chimPoly b₀ (cols (e c)).2.1)).coeff (e r).i : ℝ)) := by
          have : ((lcmUpto b₀ : ℝ) ^ (e r).i *
              ((Polynomial.taylor ((e r).j : ℚ) (chimPoly b₀ (cols (e c)).2.1)).coeff (e r).i : ℝ)) =
              (n : ℝ) := by
            exact_mod_cast hn
          rw [this]
          exact Nat.cast_nonneg n
        have hnorm_eq : ‖w.embedding (((lcmUpto b₀ : ℚ) ^ (e r).i *
            (Polynomial.taylor ((e r).j : ℚ) (chimPoly b₀ (cols (e c)).2.1)).coeff (e r).i : ℚ) : E)‖ =
            ((lcmUpto b₀ : ℝ) ^ (e r).i *
              ((Polynomial.taylor ((e r).j : ℚ) (chimPoly b₀ (cols (e c)).2.1)).coeff (e r).i : ℝ)) := by
          rw [hn]
          have hc1 : ((n : ℚ) : E) = (n : E) := by norm_cast
          rw [hc1, map_natCast, Complex.norm_natCast]
          exact_mod_cast hn.symm
        rw [hnorm_eq]
        exact lem_col_transform_size hK hJ hδ0 hδ1 hδJ hi_le hj_lt ht_le
      calc ‖w.embedding (mvIntBinom (y (cols (e c)).1) (e r).nu : E)‖ *
              ‖w.embedding (ψ (cols (e c)).1)‖ ^ (e r).j *
              ‖w.embedding (((lcmUpto b₀ : ℚ) ^ (e r).i *
                (Polynomial.taylor ((e r).j : ℚ) (chimPoly b₀ (cols (e c)).2.1)).coeff (e r).i : ℚ) : E)‖
          ≤ Real.exp (C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ)))) *
              (max 1 (w (ψ (cols (e c)).1))) ^ J *
              Real.exp (8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
            gcongr
        _ = Real.exp B_log * (max 1 (w (ψ (cols (e c)).1))) ^ J := by
            simp only [B_log, Real.exp_add]
            ring
    have hhad := log_norm_det_le_hadamard hM A hdetA_ne colB hcolB_ge1 hcol
    rw [hwΔ]
    have hsum_colB : ∑ c : Fin M, Real.log (colB c) =
        (M : ℝ) * B_log + (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
      have hterm : ∀ c : Fin M, Real.log (colB c) =
          B_log + (J : ℝ) * Real.posLog (w (ψ (cols (e c)).1)) := fun c => by
        simp only [colB]
        have hpos1 : 0 < Real.exp B_log := Real.exp_pos _
        have hpos2 : 0 < (max 1 (w (ψ (cols (e c)).1))) ^ J :=
          pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
        rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2), Real.log_exp, Real.log_pow,
          ← Real.posLog_eq_log_max_one (apply_nonneg w _)]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      congr 2
      exact Equiv.sum_comp e (fun col => Real.posLog (w (ψ (cols col).1)))
    linarith
  · -- Finite place bound via ultrametric determinant inequality
    intro w
    let e : Fin M ≃ RowIdx k K J := (Fintype.equivFin (RowIdx k K J)).symm
    let A_E : Matrix (RowIdx k K J) (RowIdx k K J) E :=
      Matrix.of fun row col =>
        transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
          row.nu row.i row.j (cols col).2.1
    let A : Matrix (Fin M) (Fin M) E := A_E.submatrix e e
    have hdetA : A.det = Δ := Matrix.det_submatrix_equiv_self e A_E
    let B : Fin M → ℝ := fun c => (max 1 (w (ψ (cols (e c)).1))) ^ J
    have hult : w Δ ≤ ∏ c : Fin M, B c := by
      rw [← hdetA]
      refine finitePlace_det_le w A B (fun c => by positivity) fun r c => ?_
      exact lem_global_height_finite_place w hb₀ _ _ _ _ _ _ (e r).1.2.2.2
    have hwΔ_pos : 0 < w Δ := w.val.pos_iff.mpr hΔ
    have hB_pos : ∀ c : Fin M, 0 < B c := fun c =>
      pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    calc Real.log (w Δ)
        ≤ Real.log (∏ c : Fin M, B c) := Real.log_le_log hwΔ_pos hult
      _ = ∑ c : Fin M, Real.log (B c) :=
          Real.log_prod (fun c _ => ne_of_gt (hB_pos c))
      _ = (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
          have hterm : ∀ c : Fin M, Real.log (B c) =
              (J : ℝ) * Real.posLog (w (ψ (cols (e c)).1)) := fun c => by
            simp only [B, Real.log_pow, ← Real.posLog_eq_log_max_one (apply_nonneg w _)]
          simp_rw [hterm, ← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp e (fun col => Real.posLog (w (ψ (cols col).1)))

private lemma sum_posLog_le_height
    {E : Type} [Field E] [NumberField E]
    (d₀ : ℕ) (hd₀ : Module.finrank ℚ E = d₀)
    {k K J T : ℕ} {C' A S : ℝ}
    {ColS : Type*} (ψ : ColS → E)
    (hψh : ∀ s, weilHeight (ψ s) ≤ C' * A * ((k + 1 : ℝ) * S))
    (cols : RowIdx k K J → ColS × Fin (T + 1)) :
    (∑ w : NumberField.InfinitePlace E,
        (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) +
      (∑ᶠ w : NumberField.FinitePlace E,
        ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) ≤
      (Fintype.card (RowIdx k K J) : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S)) := by
  have hfin_comm :
      (∑ᶠ w : NumberField.FinitePlace E,
        ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) =
      ∑ col : RowIdx k K J, ∑ᶠ w : NumberField.FinitePlace E, Real.posLog (w (ψ (cols col).1)) := by
    have hgen : ∀ s : Finset (RowIdx k K J),
        (∑ᶠ w : NumberField.FinitePlace E, ∑ col ∈ s, Real.posLog (w (ψ (cols col).1))) =
        ∑ col ∈ s, ∑ᶠ w : NumberField.FinitePlace E, Real.posLog (w (ψ (cols col).1)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hsupp1 : (Function.support fun w : NumberField.FinitePlace E =>
            Real.posLog (w (ψ (cols a).1))).Finite :=
          hasFiniteSupport_posLog_finitePlace (ψ (cols a).1)
        have hsupp2 : (Function.support fun w : NumberField.FinitePlace E =>
            ∑ col ∈ s, Real.posLog (w (ψ (cols col).1))).Finite := by
          refine (Set.finite_iUnion fun col : s =>
            hasFiniteSupport_posLog_finitePlace (ψ (cols col.1).1)).subset ?_
          intro w hw
          simp only [Function.mem_support, ne_eq] at hw
          by_contra hnot
          simp only [Set.mem_iUnion, Function.mem_support, ne_eq, not_exists, not_not] at hnot
          exact hw (Finset.sum_eq_zero fun col hcol => hnot ⟨col, hcol⟩)
        simp_rw [Finset.sum_insert ha]
        rw [finsum_add_distrib hsupp1 hsupp2, ih]
    exact hgen Finset.univ
  have hinf_comm :
      (∑ w : NumberField.InfinitePlace E,
        (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) =
      ∑ col : RowIdx k K J,
        ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.posLog (w (ψ (cols col).1)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hinf_comm, hfin_comm, ← Finset.sum_add_distrib]
  calc ∑ col : RowIdx k K J,
          ((∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.posLog (w (ψ (cols col).1))) +
            ∑ᶠ w : NumberField.FinitePlace E, Real.posLog (w (ψ (cols col).1)))
      = ∑ col : RowIdx k K J, Height.logHeight₁ (ψ (cols col).1) := by
        refine Finset.sum_congr rfl fun col _ => (NumberField.logHeight₁_eq (ψ (cols col).1)).symm
    _ = ∑ col : RowIdx k K J, (d₀ : ℝ) * weilHeight (ψ (cols col).1) := by
        refine Finset.sum_congr rfl fun col _ => ?_
        unfold weilHeight
        rw [hd₀]
        have hd0_ne : (d₀ : ℝ) ≠ 0 := by
          rw [← hd₀]
          exact Nat.cast_ne_zero.mpr (ne_of_gt Module.finrank_pos)
        field_simp [hd0_ne]
    _ ≤ ∑ _col : RowIdx k K J, (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S)) := by
        refine Finset.sum_le_sum fun col _ =>
          mul_le_mul_of_nonneg_left (hψh (cols col).1) (Nat.cast_nonneg d₀)
    _ = (Fintype.card (RowIdx k K J) : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Lemma 4.2(iii), finite place version:**
Product-formula upper bound for `ord_𝔭(Δ) * log(N𝔭) / M`. -/
theorem lem_global_height_product_finite
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (C' : ℝ) (hC' : 0 < C') :
    ∃ C₆ : ℝ, 0 < C₆ ∧
    ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E = d₀ →
      ∀ (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
        {k K J T : ℕ} (hk : 2 ≤ k) (hK : 1 ≤ K) (hJ : 1 ≤ J)
        {δ A B₀ v S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδJ : 2 ≤ δ * (J : ℝ))
        (hT : (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ))
        (hA : Real.log 2 ≤ A) (hv : 0 < v) (hB₀ : 0 ≤ B₀) (hS : 0 ≤ S) (hSK : S ≤ (K : ℝ))
        {ColS : Type*}
        (y : ColS → Fin (k - 1) → ℤ) (ψ : ColS → E)
        (hys : ∀ s r, |(y s r : ℝ)| ≤
          (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v) * ((k + 1 : ℝ) * S))
        (hψh : ∀ s, weilHeight (ψ s) ≤ C' * A * ((k + 1 : ℝ) * S))
        (cols : RowIdx k K J → ColS × Fin (T + 1)),
        let b₀ : ℕ := Nat.floor (δ * (J : ℝ))
        let Δ : E := (Matrix.of fun (row col : RowIdx k K J) =>
          transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
            row.nu row.i row.j (cols col).2.1).det
        Δ ≠ 0 →
        (padicOrd v₀ Δ : ℝ) * Real.log (Ideal.absNorm v₀.asIdeal : ℝ) /
            (Fintype.card (RowIdx k K J) : ℝ) ≤
          C₆ * ((K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
            Real.log (Fintype.card (RowIdx k K J) : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
            δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
  obtain ⟨C_bin, hC_bin, hbinom_thm⟩ := lem_global_height_binom
  let C₆ : ℝ := (d₀ : ℝ) * (C_bin + 8 + 2 * C' + 1)
  have hC₆ : 0 < C₆ := by
    have : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
    positivity
  refine ⟨C₆, hC₆, ?_⟩
  intro E _ _ hfin v₀ k K J T hk hK hJ δ A B₀ v S hδ0 hδ1 hδJ hT hA hv hB₀ hS hSK
    ColS y ψ hys hψh cols b₀ Δ hΔ
  classical
  let M : ℕ := Fintype.card (RowIdx k K J)
  have hbounds := global_height_place_bounds hk hK hJ hδ0 hδ1 hδJ hT hv hB₀ hS hSK hC_bin
    (C' := C') (A := A) y ψ
    (fun s ν hν => hbinom_thm hk hK hv hB₀ hS hSK (y s) (hys s) ν hν) cols hΔ
  obtain ⟨hM, hinf_b, hfin_b⟩ := hbounds
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpf := product_formula_finite v₀ hΔ
  -- Finite places sum bound
  have hfin_supp_lhs :
      (Function.support (fun w : NumberField.FinitePlace E =>
        if w = NumberField.FinitePlace.mk v₀ then (0 : ℝ) else Real.log (w Δ))).Finite := by
    have hmul := NumberField.FinitePlace.hasFiniteMulSupport hΔ
    refine hmul.subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1
    apply hw
    split_ifs <;> simp [h1]
  have hfin_supp_rhs :
      (Function.support (fun w : NumberField.FinitePlace E =>
        (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)))).Finite := by
    have h1 : (Function.support (fun w : NumberField.FinitePlace E =>
        ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)))).Finite := by
      refine (Set.finite_iUnion fun col : RowIdx k K J =>
        hasFiniteSupport_posLog_finitePlace (ψ (cols col).1)).subset ?_
      intro w hw
      simp only [Function.mem_support, ne_eq] at hw
      by_contra hnot
      simp only [Set.mem_iUnion, Function.mem_support, ne_eq, not_exists, not_not] at hnot
      exact hw (Finset.sum_eq_zero fun col _ => hnot col)
    refine h1.subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hw
    exact hw.2
  have hfin_sum_le :
      (∑ᶠ w : NumberField.FinitePlace E,
        if w = NumberField.FinitePlace.mk v₀ then (0 : ℝ) else Real.log (w Δ)) ≤
      (J : ℝ) * ∑ᶠ w : NumberField.FinitePlace E,
        ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
    rw [mul_finsum]
    refine finsum_le_finsum hfin_supp_lhs hfin_supp_rhs fun w => ?_
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg J) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
    · exact hfin_b w
  -- Infinite places sum bound
  let B_log : ℝ :=
    C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
    8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)
  have hsum_mult : (∑ w : NumberField.InfinitePlace E, (w.mult : ℝ)) = (d₀ : ℝ) := by
    have h := NumberField.InfinitePlace.sum_mult_eq (K := E)
    rw [hfin] at h
    exact_mod_cast h
  have hinf_sum_le :
      (∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log (w Δ)) ≤
      (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
      (J : ℝ) * ∑ w : NumberField.InfinitePlace E,
        (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
    calc ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log (w Δ)
        ≤ ∑ w : NumberField.InfinitePlace E,
            (w.mult : ℝ) * ((((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
              (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) := by
          refine Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hinf_b w) (Nat.cast_nonneg _)
      _ = (∑ w : NumberField.InfinitePlace E, (w.mult : ℝ)) *
              (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
            (J : ℝ) * ∑ w : NumberField.InfinitePlace E,
              (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun w _ => by ring
      _ = (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
            (J : ℝ) * ∑ w : NumberField.InfinitePlace E,
              (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
          rw [hsum_mult]
  have hpos_sum :
      (∑ w : NumberField.InfinitePlace E,
          (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) +
        (∑ᶠ w : NumberField.FinitePlace E,
          ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) ≤
        (M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S)) :=
    sum_posLog_le_height d₀ hfin ψ hψh cols
  have htotal : (padicOrd v₀ Δ : ℝ) * Real.log (Ideal.absNorm v₀.asIdeal : ℝ) ≤
      (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
        (J : ℝ) * ((M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S))) := by
    have hcomb :
        (J : ℝ) * ((∑ w : NumberField.InfinitePlace E,
            (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) +
          (∑ᶠ w : NumberField.FinitePlace E,
            ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)))) ≤
        (J : ℝ) * ((M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S))) :=
      mul_le_mul_of_nonneg_left hpos_sum (Nat.cast_nonneg J)
    linarith
  change (padicOrd v₀ Δ : ℝ) * Real.log (Ideal.absNorm v₀.asIdeal : ℝ) / (M : ℝ) ≤
    C₆ * ((K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
      Real.log (M : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
      δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ))
  rw [div_le_iff₀ hM_pos]
  have hk1_le : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.log_pos one_lt_two) hA
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hterm1_nn : 0 ≤ (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) := by
    have hlp := logPlus_nonneg (B₀ / v)
    have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  have hterm3_nn : 0 ≤ A * (k : ℝ) * (J : ℝ) * S := by positivity
  have hterm4_nn : 0 ≤ δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) := by
    have hlog_ed : 0 ≤ Real.log (Real.exp 1 / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ0]
      have : (1 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)
      nlinarith
    positivity
  have hpsi_le : (J : ℝ) * ((M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S))) ≤
      (M : ℝ) * ((d₀ : ℝ) * (2 * C') * (A * (k : ℝ) * (J : ℝ) * S)) := by
    have h1 : C' * A * ((k + 1 : ℝ) * S) ≤ C' * A * (2 * (k : ℝ) * S) := by gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (J : ℝ) * ((M : ℝ) * (d₀ : ℝ)) by positivity)
    linarith
  have hd0_nn : 0 ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
  have hCbin_nn : 0 ≤ C_bin := le_of_lt hC_bin
  have hC'_nn : 0 ≤ C' := le_of_lt hC'
  have hstep :
      (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
        (M : ℝ) * ((d₀ : ℝ) * (2 * C') * (A * (k : ℝ) * (J : ℝ) * S)) ≤
      C₆ * ((K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
        Real.log (M : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
        δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) * (M : ℝ) := by
    simp only [C₆, B_log]
    nlinarith [mul_nonneg hM_pos.le (mul_nonneg hd0_nn hterm1_nn),
      mul_nonneg hM_pos.le (mul_nonneg hd0_nn hlogM_nn),
      mul_nonneg hM_pos.le (mul_nonneg hd0_nn hterm3_nn),
      mul_nonneg hM_pos.le (mul_nonneg hd0_nn hterm4_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hCbin_nn) hlogM_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hCbin_nn) hterm3_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hCbin_nn) hterm4_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hC'_nn) hterm1_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hC'_nn) hlogM_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hC'_nn) hterm4_nn)]
  linarith

/-- **Lemma 4.2(iii), Archimedean place version:**
Product-formula upper bound for `-d_{v_σ} * log|σ Δ| / M`. -/
theorem lem_global_height_product_infinite
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (C' : ℝ) (hC' : 0 < C') :
    ∃ C₆ : ℝ, 0 < C₆ ∧
    ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E = d₀ →
      ∀ (σ : E →+* ℂ)
        {k K J T : ℕ} (hk : 2 ≤ k) (hK : 1 ≤ K) (hJ : 1 ≤ J)
        {δ A B₀ v S : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδJ : 2 ≤ δ * (J : ℝ))
        (hT : (T : ℝ) ≤ δ * (K : ℝ) * (J : ℝ))
        (hA : Real.log 2 ≤ A) (hv : 0 < v) (hB₀ : 0 ≤ B₀) (hS : 0 ≤ S) (hSK : S ≤ (K : ℝ))
        {ColS : Type*}
        (y : ColS → Fin (k - 1) → ℤ) (ψ : ColS → E)
        (hys : ∀ s r, |(y s r : ℝ)| ≤
          (k : ℝ) * (Real.sqrt (k : ℝ)) ^ (k - 1) * (B₀ / v) * ((k + 1 : ℝ) * S))
        (hψh : ∀ s, weilHeight (ψ s) ≤ C' * A * ((k + 1 : ℝ) * S))
        (cols : RowIdx k K J → ColS × Fin (T + 1)),
        let b₀ : ℕ := Nat.floor (δ * (J : ℝ))
        let Δ : E := (Matrix.of fun (row col : RowIdx k K J) =>
          transformedEntry b₀ (y (cols col).1) (ψ (cols col).1)
            row.nu row.i row.j (cols col).2.1).det
        Δ ≠ 0 →
        -((NumberField.InfinitePlace.mk σ).mult : ℝ) * Real.log ‖σ Δ‖ /
            (Fintype.card (RowIdx k K J) : ℝ) ≤
          C₆ * ((K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
            Real.log (Fintype.card (RowIdx k K J) : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
            δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) := by
  obtain ⟨C_bin, hC_bin, hbinom_thm⟩ := lem_global_height_binom
  let C₆ : ℝ := (d₀ : ℝ) * (C_bin + 8 + 2 * C' + 1)
  have hC₆ : 0 < C₆ := by
    have : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
    positivity
  refine ⟨C₆, hC₆, ?_⟩
  intro E _ _ hfin σ k K J T hk hK hJ δ A B₀ v S hδ0 hδ1 hδJ hT hA hv hB₀ hS hSK
    ColS y ψ hys hψh cols b₀ Δ hΔ
  classical
  let M : ℕ := Fintype.card (RowIdx k K J)
  have hbounds := global_height_place_bounds hk hK hJ hδ0 hδ1 hδJ hT hv hB₀ hS hSK hC_bin
    (C' := C') (A := A) y ψ
    (fun s ν hν => hbinom_thm hk hK hv hB₀ hS hSK (y s) (hys s) ν hν) cols hΔ
  obtain ⟨hM, hinf_b, hfin_b⟩ := hbounds
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpf := product_formula_infinite σ hΔ
  have hfin_supp_lhs :
      (Function.support (fun w : NumberField.FinitePlace E => Real.log (w Δ))).Finite := by
    have hmul := NumberField.FinitePlace.hasFiniteMulSupport hΔ
    refine hmul.subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1
    exact hw (by simp [h1])
  have hfin_supp_rhs :
      (Function.support (fun w : NumberField.FinitePlace E =>
        (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)))).Finite := by
    have h1 : (Function.support (fun w : NumberField.FinitePlace E =>
        ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)))).Finite := by
      refine (Set.finite_iUnion fun col : RowIdx k K J =>
        hasFiniteSupport_posLog_finitePlace (ψ (cols col).1)).subset ?_
      intro w hw
      simp only [Function.mem_support, ne_eq] at hw
      by_contra hnot
      simp only [Set.mem_iUnion, Function.mem_support, ne_eq, not_exists, not_not] at hnot
      exact hw (Finset.sum_eq_zero fun col _ => hnot col)
    refine h1.subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hw
    exact hw.2
  have hfin_sum_le :
      (∑ᶠ w : NumberField.FinitePlace E, Real.log (w Δ)) ≤
      (J : ℝ) * ∑ᶠ w : NumberField.FinitePlace E,
        ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
    rw [mul_finsum]
    exact finsum_le_finsum hfin_supp_lhs hfin_supp_rhs hfin_b
  let B_log : ℝ :=
    C_bin * (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
    8 * δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hlog_ed_nn : 0 ≤ Real.log (Real.exp 1 / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ0]
    have : (1 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)
    nlinarith
  have hBlog_nn : 0 ≤ B_log := by
    have hlp := logPlus_nonneg (B₀ / v)
    have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  have hsum_mult : (∑ w : NumberField.InfinitePlace E, (w.mult : ℝ)) = (d₀ : ℝ) := by
    have h := NumberField.InfinitePlace.sum_mult_eq (K := E)
    rw [hfin] at h
    exact_mod_cast h
  have hinf_sum_le :
      (∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk σ), (w.mult : ℝ) * Real.log (w Δ)) ≤
      (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
      (J : ℝ) * ∑ w : NumberField.InfinitePlace E,
        (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
    calc ∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk σ), (w.mult : ℝ) * Real.log (w Δ)
        ≤ ∑ w ∈ Finset.univ.erase (NumberField.InfinitePlace.mk σ),
            (w.mult : ℝ) * ((((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
              (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) := by
          refine Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hinf_b w) (Nat.cast_nonneg _)
      _ ≤ ∑ w : NumberField.InfinitePlace E,
            (w.mult : ℝ) * ((((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
              (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun w => ?_
          have h1 : 0 ≤ ((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log := by positivity
          have h2 : 0 ≤ (J : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) :=
            mul_nonneg (Nat.cast_nonneg J) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      _ = (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
            (J : ℝ) * ∑ w : NumberField.InfinitePlace E,
              (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum, hsum_mult]
          congr 1
          refine Finset.sum_congr rfl fun w _ => by ring
  have hpos_sum :
      (∑ w : NumberField.InfinitePlace E,
          (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) +
        (∑ᶠ w : NumberField.FinitePlace E,
          ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) ≤
        (M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S)) :=
    sum_posLog_le_height d₀ hfin ψ hψh cols
  have htotal : -((NumberField.InfinitePlace.mk σ).mult : ℝ) * Real.log ‖σ Δ‖ ≤
      (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
        (J : ℝ) * ((M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S))) := by
    have hcomb :
        (J : ℝ) * ((∑ w : NumberField.InfinitePlace E,
            (w.mult : ℝ) * ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1))) +
          (∑ᶠ w : NumberField.FinitePlace E,
            ∑ col : RowIdx k K J, Real.posLog (w (ψ (cols col).1)))) ≤
        (J : ℝ) * ((M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S))) :=
      mul_le_mul_of_nonneg_left hpos_sum (Nat.cast_nonneg J)
    linarith
  change -((NumberField.InfinitePlace.mk σ).mult : ℝ) * Real.log ‖σ Δ‖ / (M : ℝ) ≤
    C₆ * ((K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
      Real.log (M : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
      δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ))
  rw [div_le_iff₀ hM_pos]
  have hk1_le : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.log_pos one_lt_two) hA
  have hterm1_nn : 0 ≤ (K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) := by
    have hlp := logPlus_nonneg (B₀ / v)
    have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  have hterm3_nn : 0 ≤ A * (k : ℝ) * (J : ℝ) * S := by positivity
  have hterm4_nn : 0 ≤ δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ) := by positivity
  have hpsi_le : (J : ℝ) * ((M : ℝ) * (d₀ : ℝ) * (C' * A * ((k + 1 : ℝ) * S))) ≤
      (M : ℝ) * ((d₀ : ℝ) * (2 * C') * (A * (k : ℝ) * (J : ℝ) * S)) := by
    have h1 : C' * A * ((k + 1 : ℝ) * S) ≤ C' * A * (2 * (k : ℝ) * S) := by gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (J : ℝ) * ((M : ℝ) * (d₀ : ℝ)) by positivity)
    linarith
  have hd0_nn : 0 ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
  have hCbin_nn : 0 ≤ C_bin := le_of_lt hC_bin
  have hC'_nn : 0 ≤ C' := le_of_lt hC'
  have hstep :
      (d₀ : ℝ) * (((M : ℝ) / 2) * Real.log (M : ℝ) + (M : ℝ) * B_log) +
        (M : ℝ) * ((d₀ : ℝ) * (2 * C') * (A * (k : ℝ) * (J : ℝ) * S)) ≤
      C₆ * ((K : ℝ) * ((1 + logPlus (B₀ / v)) + (k : ℝ) * Real.log (2 * (k : ℝ))) +
        Real.log (M : ℝ) + A * (k : ℝ) * (J : ℝ) * S +
        δ * Real.log (Real.exp 1 / δ) * (K : ℝ) * (J : ℝ)) * (M : ℝ) := by
    simp only [C₆, B_log]
    nlinarith [mul_nonneg hM_pos.le (mul_nonneg hd0_nn hterm1_nn),
      mul_nonneg hM_pos.le (mul_nonneg hd0_nn hlogM_nn),
      mul_nonneg hM_pos.le (mul_nonneg hd0_nn hterm3_nn),
      mul_nonneg hM_pos.le (mul_nonneg hd0_nn hterm4_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hCbin_nn) hlogM_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hCbin_nn) hterm3_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hCbin_nn) hterm4_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hC'_nn) hterm1_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hC'_nn) hlogM_nn),
      mul_nonneg hM_pos.le (mul_nonneg (mul_nonneg hd0_nn hC'_nn) hterm4_nn)]
  linarith

end BugeaudPadicLogs
