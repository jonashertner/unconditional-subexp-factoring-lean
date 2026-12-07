module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Generalized `p`-adic M-Matrix Barrier and Global Prime Optimum `p = 5`

This module formalizes the generalized `p`-adic M-matrix analysis of OpenAI [378]
Appendix D.4 (Wave-3 Moonshot M1 Attack 1A) for every integer base `p >= 2`:

1. **General Upper-Triangular M-Matrix Theorem (`upperInv_mul_eq_one`,
   `upperInv_nonneg`, `upperInv_anti`):** Every upper-triangular real matrix with
   strictly positive diagonal and nonpositive strictly upper entries is invertible
   with entrywise nonnegative inverse, and its inverse is antitone in the matrix.
2. **Exact Closed-Form `p`-adic M-Matrix Inverse (`M_p_inf_mul_invM_p_inf`):**
   Both the finite-grid `p`-adic precision matrix `M_p_finite p u a` (`a >= u + 1`)
   and its infinite-horizon Toeplitz limit `M_p_inf p u` are invertible M-matrices
   with nonnegative inverses. Moreover, `(M_p_inf p u)^(-1)` admits the exact closed form
   `diag = p - 1` and superdiagonal `j >= 1` equal to
   `((p - 1)^2 / (p + 1)) * (1 - 1 / p^(2*j))`.
3. **Global LP Optimality and Exact Asymptotic Limit (`B_p_star_lp_optimal`,
   `tendsto_mul_B_p_star`, `tendsto_mul_B_p_finite`):** The exact global LP minimum
   `B_p*(u)` over all multiplicity schedules satisfies
   `u * B_p*(u) -> (p + 1) / (p - 1)^2` as `u -> infinity` (both in the Toeplitz
   formulation and on the finite grid `a = 2*u`).
4. **Unique Global Prime Optimum `p = 5` and 58.7x Combined Compression
   (`C_padic_unique_global_min`, `combined_compression_gt`):** Defining
   `c_padic(p) = (p * (p + 1) / (p - 1)^2) * log_2(p)` and
   `C_padic(p) = 3 * c_padic(p)`, we prove unconditionally that `p = 5` is the
   UNIQUE global minimizer over ALL primes `p >= 2`, with `c_padic 5 < 4.36 < 6 = c_padic 2`,
   yielding the certified combined compression factor
   `(1100 / 22.01) * sqrt(C_padic 2 / C_padic 5) > 58.6`.
-/

@[expose] public section

namespace FactoringBTN.PadicOptimum

noncomputable section

open scoped BigOperators Matrix
open Matrix Filter Topology Real

/-! ### 1. General Upper-Triangular M-Matrix Inversion and Nonnegativity -/

/-- Upper-triangular M-matrix predicate on `Fin u x Fin u` real matrices. -/
structure IsUpperTriMMatrix {u : ℕ} (M : Matrix (Fin u) (Fin u) ℝ) : Prop where
  upper : ∀ i j : Fin u, j < i → M i j = 0
  diag_pos : ∀ i : Fin u, 0 < M i i
  off_nonpos : ∀ i j : Fin u, i < j → M i j ≤ 0

/-- Entrywise backward-substitution inverse of an upper-triangular matrix `M`. -/
def upperInvEntry {u : ℕ} (M : Matrix (Fin u) (Fin u) ℝ) (i j : Fin u) : ℝ :=
  if _hlt : j < i then 0
  else if _heq : i = j then (M i i)⁻¹
  else
    -(M i i)⁻¹ *
      ∑ k : Fin u, if _hk : i < k ∧ k ≤ j then M i k * upperInvEntry M k j else 0
termination_by j.val - i.val
decreasing_by
  have _h1 : i.val < k.val := _hk.1
  have _h2 : k.val ≤ j.val := _hk.2
  omega

/-- Explicit backward-substitution inverse of an upper-triangular matrix `M`. -/
def upperInv {u : ℕ} (M : Matrix (Fin u) (Fin u) ℝ) : Matrix (Fin u) (Fin u) ℝ :=
  Matrix.of (upperInvEntry M)

lemma upperInv_of_gt {u : ℕ} (M : Matrix (Fin u) (Fin u) ℝ) {i j : Fin u} (h : j < i) :
    upperInv M i j = 0 := by
  change upperInvEntry M i j = 0
  rw [upperInvEntry]
  simp [h]

lemma upperInv_diag {u : ℕ} (M : Matrix (Fin u) (Fin u) ℝ) (i : Fin u) :
    upperInv M i i = (M i i)⁻¹ := by
  change upperInvEntry M i i = (M i i)⁻¹
  rw [upperInvEntry]
  simp

lemma upperInv_of_lt {u : ℕ} (M : Matrix (Fin u) (Fin u) ℝ) {i j : Fin u} (h : i < j) :
    upperInv M i j =
      -(M i i)⁻¹ * ∑ k : Fin u, if i < k ∧ k ≤ j then M i k * upperInv M k j else 0 := by
  change upperInvEntry M i j = _
  rw [upperInvEntry]
  have h1 : ¬ j < i := not_lt.mpr (le_of_lt h)
  have h2 : i ≠ j := ne_of_lt h
  simp [h1, h2, upperInv]

/-- Every upper-triangular M-matrix has an entrywise nonnegative inverse `upperInv M`. -/
theorem upperInv_nonneg {u : ℕ} {M : Matrix (Fin u) (Fin u) ℝ} (hM : IsUpperTriMMatrix M) :
    ∀ i j : Fin u, 0 ≤ upperInv M i j := by
  intro i j
  suffices ∀ d : ℕ, ∀ a b : Fin u, b.val - a.val ≤ d → 0 ≤ upperInv M a b from
    this (j.val - i.val) i j le_rfl
  intro d
  induction d with
  | zero =>
    intro a b hba
    rcases lt_trichotomy b a with hlt | heq | hgt
    · rw [upperInv_of_gt M hlt]
    · subst heq; rw [upperInv_diag]; exact inv_nonneg.mpr (le_of_lt (hM.diag_pos b))
    · have : a.val < b.val := hgt
      omega
  | succ d ih =>
    intro a b hba
    rcases lt_trichotomy b a with hlt | heq | hgt
    · rw [upperInv_of_gt M hlt]
    · subst heq; rw [upperInv_diag]; exact inv_nonneg.mpr (le_of_lt (hM.diag_pos b))
    · rw [upperInv_of_lt M hgt]
      have hterm :
          -(M a a)⁻¹ * ∑ k : Fin u, (if a < k ∧ k ≤ b then M a k * upperInv M k b else 0) =
            (M a a)⁻¹ * ∑ k : Fin u, (if a < k ∧ k ≤ b then (-M a k) * upperInv M k b else 0) := by
        have hneg : -(∑ k : Fin u, if a < k ∧ k ≤ b then M a k * upperInv M k b else 0) =
              ∑ k : Fin u, if a < k ∧ k ≤ b then (-M a k) * upperInv M k b else 0 := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
        rw [← hneg]; ring
      rw [hterm]
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt (hM.diag_pos a))) ?_
      refine Finset.sum_nonneg ?_
      intro k _
      split_ifs with hk
      · have hMak : 0 ≤ -M a k := neg_nonneg.mpr (hM.off_nonpos a k hk.1)
        have hstep : b.val - k.val ≤ d := by
          have h1 : a.val < k.val := hk.1
          have h2 : k.val ≤ b.val := hk.2
          omega
        exact mul_nonneg hMak (ih k b hstep)
      · exact le_rfl

/-- Right inverse identity `M * upperInv M = 1`. -/
theorem mul_upperInv_eq_one {u : ℕ} {M : Matrix (Fin u) (Fin u) ℝ} (hM : IsUpperTriMMatrix M) :
    M * upperInv M = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hzero : ∀ k : Fin u, ¬ (i ≤ k ∧ k ≤ j) → M i k * upperInv M k j = 0 := by
    intro k hk
    by_cases h1 : k < i
    · rw [hM.upper i k h1, zero_mul]
    · have hik : i ≤ k := not_lt.mp h1
      have h2 : j < k := lt_of_not_ge (fun hkj => hk ⟨hik, hkj⟩)
      rw [upperInv_of_gt M h2, mul_zero]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp only [ne_of_lt hlt, ↓reduceIte]
    have hsplit :
        ∑ k : Fin u, M i k * upperInv M k j =
          M i i * upperInv M i j +
            ∑ k : Fin u, if i < k ∧ k ≤ j then M i k * upperInv M k j else 0 := by
      have h1 :
          ∑ k : Fin u, M i k * upperInv M k j =
            ∑ k : Fin u, if i ≤ k ∧ k ≤ j then M i k * upperInv M k j else 0 := by
        refine Finset.sum_congr rfl ?_
        intro k _
        split_ifs with hk
        · rfl
        · exact hzero k hk
      rw [h1]
      have h2 :
          ∀ k : Fin u,
            (if i ≤ k ∧ k ≤ j then M i k * upperInv M k j else 0) =
              (if k = i then M i i * upperInv M i j else 0) +
                (if i < k ∧ k ≤ j then M i k * upperInv M k j else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp [le_of_lt hlt]
        · by_cases hik : i < k
          · simp [hki, le_of_lt hik, hik]
          · have hni : ¬ i ≤ k := fun hle => hik (lt_of_le_of_ne hle (Ne.symm hki))
            simp [hki, hni, hik]
      simp_rw [h2]
      rw [Finset.sum_add_distrib]
      simp
    rw [hsplit, upperInv_of_lt M hlt]
    have hne : M i i ≠ 0 := ne_of_gt (hM.diag_pos i)
    field_simp [hne]
    ring
  · subst heq
    simp only [↓reduceIte]
    have h1 :
        ∑ k : Fin u, M i k * upperInv M k i = M i i * upperInv M i i := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        exact hzero k (fun h => hki (le_antisymm h.2 h.1))
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h1, upperInv_diag]
    exact mul_inv_cancel₀ (ne_of_gt (hM.diag_pos i))
  · simp only [ne_of_gt hgt, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    intro k _
    exact hzero k (fun h => not_lt.mpr (le_trans h.1 h.2) hgt)

/-- Left inverse identity `upperInv M * M = 1`. -/
theorem upperInv_mul_eq_one {u : ℕ} {M : Matrix (Fin u) (Fin u) ℝ} (hM : IsUpperTriMMatrix M) :
    upperInv M * M = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin u))).mp (mul_upperInv_eq_one hM)

/-- Every upper-triangular M-matrix is invertible (`IsUnit M`) with `M⁻¹ = upperInv M`. -/
theorem isUnit_of_isUpperTriMMatrix {u : ℕ} {M : Matrix (Fin u) (Fin u) ℝ}
    (hM : IsUpperTriMMatrix M) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr <| by
    have h1 : (M * upperInv M).det = 1 := by rw [mul_upperInv_eq_one hM, Matrix.det_one]
    rw [Matrix.det_mul] at h1
    exact isUnit_iff_exists_inv.mpr ⟨(upperInv M).det, h1⟩

/-- Antitonicity of M-matrix inverses: if `M1 <= M2` entrywise, then `M2^(-1) <= M1^(-1)` entrywise. -/
theorem upperInv_anti {u : ℕ} {M1 M2 : Matrix (Fin u) (Fin u) ℝ}
    (h1 : IsUpperTriMMatrix M1) (h2 : IsUpperTriMMatrix M2)
    (hle : ∀ i j : Fin u, M1 i j ≤ M2 i j) :
    ∀ i j : Fin u, upperInv M2 i j ≤ upperInv M1 i j := by
  have hdiff : upperInv M1 - upperInv M2 = upperInv M1 * (M2 - M1) * upperInv M2 := by
    calc upperInv M1 - upperInv M2
        = upperInv M1 * (1 : Matrix (Fin u) (Fin u) ℝ) - (1 : Matrix (Fin u) (Fin u) ℝ) * upperInv M2 := by
          simp
      _ = upperInv M1 * (M2 * upperInv M2) - (upperInv M1 * M1) * upperInv M2 := by
          rw [mul_upperInv_eq_one h2, upperInv_mul_eq_one h1]
      _ = upperInv M1 * (M2 - M1) * upperInv M2 := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  intro i j
  have hnn : 0 ≤ (upperInv M1 - upperInv M2) i j := by
    rw [hdiff, Matrix.mul_apply]
    refine Finset.sum_nonneg ?_
    intro r _
    refine mul_nonneg ?_ (upperInv_nonneg h2 r j)
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg ?_
    intro k _
    have hk : 0 ≤ (M2 - M1) k r := sub_nonneg.mpr (hle k r)
    exact mul_nonneg (upperInv_nonneg h1 i k) hk
  simp only [Matrix.sub_apply] at hnn
  linarith

/-! ### 2. Arithmetico-Geometric Sums and Exact `p`-adic M-Matrix Inverse -/

/-- Standard finite arithmetico-geometric sum identity for `q != 1`. -/
lemma sum_mul_pow_eq {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * q ^ j =
      ((n : ℝ) * q ^ (n + 2) - ((n : ℝ) + 1) * q ^ (n + 1) + q) / (q - 1) ^ 2 := by
  have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp [hne]
    ring

/-- Weight coefficient `w_p(j) = (p - 1) * j / p^(j + 1)` of the `p`-adic M-matrix. -/
def w_p (p j : ℕ) : ℝ :=
  (((p : ℝ) - 1) * (j : ℝ)) / (p : ℝ) ^ (j + 1)

lemma w_p_nonneg {p : ℕ} (hp : 2 ≤ p) (j : ℕ) : 0 ≤ w_p p j := by
  unfold w_p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hnum : 0 ≤ ((p : ℝ) - 1) * (j : ℝ) := by
    refine mul_nonneg (by linarith) (Nat.cast_nonneg j)
  exact div_nonneg hnum (by positivity)

lemma w_p_pos {p j : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j) : 0 < w_p p j := by
  unfold w_p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hp0 : (0 : ℝ) < p := by linarith
  exact div_pos (mul_pos (by linarith) hj0) (by positivity)

/-- Exact closed form for the partial sum of `w_p(j)` over `j = 1 .. N`. -/
theorem sum_w_p_range_eq {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), w_p p j =
      (1 - 1 / (p : ℝ) ^ N) / ((p : ℝ) - 1) - (N : ℝ) / (p : ℝ) ^ (N + 1) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hq : (p : ℝ)⁻¹ ≠ 1 := by
    intro h
    have : (p : ℝ) = 1 := by
      have := congrArg (fun x => (p : ℝ) * x) h
      simp [mul_inv_cancel₀ hp0] at this
      exact this.symm
    linarith
  have hrew :
      ∑ j ∈ Finset.range (N + 1), w_p p j =
        (((p : ℝ) - 1) / (p : ℝ)) * ∑ j ∈ Finset.range (N + 1), (j : ℝ) * ((p : ℝ)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    unfold w_p
    rw [inv_pow, pow_succ]
    field_simp [hp0]
  rw [hrew, sum_mul_pow_eq hq N]
  have hpow : ∀ m : ℕ, ((p : ℝ)⁻¹) ^ m = 1 / (p : ℝ) ^ m := by
    intro m; rw [inv_pow, one_div]
  rw [hpow (N + 2), hpow (N + 1)]
  rw [show (p : ℝ) ^ (N + 2) = (p : ℝ) ^ N * (p : ℝ) ^ 2 by ring]
  rw [show (p : ℝ) ^ (N + 1) = (p : ℝ) ^ N * (p : ℝ) by ring]
  have hpn : (p : ℝ) ^ N ≠ 0 := pow_ne_zero N hp0
  rw [show (p : ℝ)⁻¹ - 1 = -((p : ℝ) - 1) / (p : ℝ) by field_simp [hp0]; ring]
  field_simp [hp0, hp1, hpn]
  ring

/-- Infinite-horizon Toeplitz `p`-adic M-matrix `M_p_inf p u` (diagonal `1/(p - 1)`,
superdiagonal `-w_p p (k - i)`). -/
def M_p_inf (p u : ℕ) : Matrix (Fin u) (Fin u) ℝ :=
  fun i k =>
    if k < i then 0
    else if i = k then 1 / ((p : ℝ) - 1)
    else -w_p p (k.val - i.val)

/-- Exact closed-form inverse of `M_p_inf p u`:
diagonal `p - 1`, superdiagonal `j = k - i >= 1` equal to
`((p - 1)^2 / (p + 1)) * (1 - 1 / p^(2*j))`. -/
def invM_p_inf (p u : ℕ) : Matrix (Fin u) (Fin u) ℝ :=
  fun i k =>
    if k < i then 0
    else if i = k then (p : ℝ) - 1
    else (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * (k.val - i.val)))

/-- Finite-grid `p`-adic M-matrix `M_p_finite p u a` on `S = {0, 1, ..., p^a - 1}` (`a >= u + 1`). -/
def M_p_finite (p u a : ℕ) : Matrix (Fin u) (Fin u) ℝ :=
  fun i k =>
    if k < i then 0
    else if i = k then ∑ j ∈ Finset.range (a - i.val), w_p p j
    else -w_p p (k.val - i.val)

/-- `M_p_inf p u` is an upper-triangular M-matrix for every `p >= 2`. -/
theorem isUpperTriMMatrix_M_p_inf {p u : ℕ} (hp : 2 ≤ p) :
    IsUpperTriMMatrix (M_p_inf p u) where
  upper i j hij := by simp [M_p_inf, hij]
  diag_pos i := by
    simp only [M_p_inf, lt_irrefl, ↓reduceIte]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
    exact div_pos zero_lt_one (by linarith)
  off_nonpos i j hij := by
    simp only [M_p_inf, not_lt.mpr (le_of_lt hij), ne_of_lt hij, ↓reduceIte]
    exact neg_nonpos.mpr (w_p_nonneg hp _)

/-- `M_p_finite p u a` is an upper-triangular M-matrix for every `p >= 2` and `a >= u + 1`. -/
theorem isUpperTriMMatrix_M_p_finite {p u a : ℕ} (hp : 2 ≤ p) (ha : u + 1 ≤ a) :
    IsUpperTriMMatrix (M_p_finite p u a) where
  upper i j hij := by simp [M_p_finite, hij]
  diag_pos i := by
    simp only [M_p_finite, lt_irrefl, ↓reduceIte]
    have hge2 : 2 ≤ a - i.val := by omega
    have hmem : 1 ∈ Finset.range (a - i.val) := Finset.mem_range.mpr (by omega)
    exact lt_of_lt_of_le (w_p_pos hp le_rfl)
      (Finset.single_le_sum (fun j _ => w_p_nonneg hp j) hmem)
  off_nonpos i j hij := by
    simp only [M_p_finite, not_lt.mpr (le_of_lt hij), ne_of_lt hij, ↓reduceIte]
    exact neg_nonpos.mpr (w_p_nonneg hp _)

/-- Entrywise inequality `M_p_finite p u a <= M_p_inf p u`. -/
theorem M_p_finite_le_M_p_inf {p u a : ℕ} (hp : 2 ≤ p) (ha : u + 1 ≤ a) :
    ∀ i k : Fin u, M_p_finite p u a i k ≤ M_p_inf p u i k := by
  intro i k
  unfold M_p_finite M_p_inf
  split_ifs with h1 h2
  · exact le_rfl
  · have hpos : 1 ≤ a - i.val := by omega
    have hN : a - i.val = (a - i.val - 1) + 1 := by omega
    rw [hN, sum_w_p_range_eq hp]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
    have hsub1 : (1 - 1 / (p : ℝ) ^ (a - i.val - 1)) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 1) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ (a - i.val - 1) := by positivity
      linarith
    have hsub2 : (0 : ℝ) ≤ ((a - i.val - 1 : ℕ) : ℝ) / (p : ℝ) ^ (a - i.val - 1 + 1) := by
      positivity
    linarith
  · exact le_rfl

/-- Entrywise nonnegativity of the closed-form inverse `invM_p_inf p u`. -/
theorem invM_p_inf_nonneg {p u : ℕ} (hp : 2 ≤ p) :
    ∀ i k : Fin u, 0 ≤ invM_p_inf p u i k := by
  intro i k
  unfold invM_p_inf
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  split_ifs with h1 h2
  · exact le_rfl
  · linarith
  · refine mul_nonneg (by positivity) ?_
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (2 * (k.val - i.val)) :=
      one_le_pow₀ (by linarith)
    have hdiv : 1 / (p : ℝ) ^ (2 * (k.val - i.val)) ≤ 1 :=
      div_le_one_of_le₀ hpow (by positivity)
    linarith

/-- Core Toeplitz cancellation identity proving `M_p_inf * invM_p_inf = 1`. -/
private lemma toeplitz_inv_cancel {p : ℕ} (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (1 / ((p : ℝ) - 1)) * ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * m)))
    + (∑ j ∈ Finset.Ico 1 m,
        (-w_p p j) * ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * (m - j)))))
    + (-w_p p m) * ((p : ℝ) - 1) = 0 := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp_sub1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp_add1 : (p : ℝ) + 1 ≠ 0 := by linarith
  have hq1 : (p : ℝ)⁻¹ ≠ 1 := by
    intro h
    have : (p : ℝ) = 1 := by
      have := congrArg (fun x => (p : ℝ) * x) h
      simp [mul_inv_cancel₀ hp0] at this
      exact this.symm
    linarith
  have hq2 : (p : ℝ) ≠ 1 := ne_of_gt hp_gt1
  set n := m - 1 with hn_def
  have hm_eq : m = n + 1 := by omega
  have hIco_eq : Finset.Ico 1 m = (Finset.range (n + 1)).erase 0 := by
    ext x
    simp [Finset.mem_Ico, Finset.mem_range, Finset.mem_erase]
    omega
  have hsum_split :
      ∑ j ∈ Finset.Ico 1 m,
        (-w_p p j) * ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * (m - j)))) =
      -(((p : ℝ) - 1) ^ 3 / (((p : ℝ) + 1) * (p : ℝ))) *
        ((∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((p : ℝ)⁻¹) ^ j)
          - (1 / (p : ℝ) ^ (2 * m)) * (∑ j ∈ Finset.range (n + 1), (j : ℝ) * (p : ℝ) ^ j)) := by
    have h0a :
        ∑ j ∈ Finset.Ico 1 m,
          (-w_p p j) * ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * (m - j)))) =
        ∑ j ∈ Finset.range (n + 1),
          -(((p : ℝ) - 1) ^ 3 / (((p : ℝ) + 1) * (p : ℝ))) *
            ((j : ℝ) * ((p : ℝ)⁻¹) ^ j - (1 / (p : ℝ) ^ (2 * m)) * ((j : ℝ) * (p : ℝ) ^ j)) := by
      rw [hIco_eq]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n))]
      simp only [Nat.cast_zero, zero_mul, sub_self, mul_zero, zero_add]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_lt : j < m := by
        have := (Finset.mem_erase.mp hj).2
        rw [Finset.mem_range] at this
        omega
      unfold w_p
      have hexp : 2 * (m - j) + 2 * j = 2 * m := by omega
      have hpow_rel : (p : ℝ) ^ (2 * m) = (p : ℝ) ^ (2 * (m - j)) * (p : ℝ) ^ (2 * j) := by
        rw [← pow_add, hexp]
      have hpow_j2 : (p : ℝ) ^ (2 * j) = (p : ℝ) ^ j * (p : ℝ) ^ j := by
        rw [two_mul, pow_add]
      rw [inv_pow, pow_succ, hpow_rel, hpow_j2]
      have h1 : (p : ℝ) ^ j ≠ 0 := pow_ne_zero j hp0
      have h2 : (p : ℝ) ^ (2 * (m - j)) ≠ 0 := pow_ne_zero _ hp0
      field_simp [hp0, hp_add1, h1, h2]
      ring
    rw [h0a, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_split, sum_mul_pow_eq hq1 n, sum_mul_pow_eq hq2 n]
  unfold w_p
  rw [hm_eq]
  have hinv_pow : ∀ k : ℕ, ((p : ℝ)⁻¹) ^ k = 1 / (p : ℝ) ^ k := by
    intro k; rw [inv_pow, one_div]
  rw [hinv_pow (n + 2), hinv_pow (n + 1)]
  have hpn : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp0
  rw [show (p : ℝ) ^ (2 * (n + 1)) = (p : ℝ) ^ n * (p : ℝ) ^ n * (p : ℝ) ^ 2 by
    rw [show 2 * (n + 1) = n + n + 2 by omega, pow_add, pow_add]]
  rw [show (p : ℝ) ^ (n + 2) = (p : ℝ) ^ n * (p : ℝ) ^ 2 by rw [pow_add]]
  rw [show (p : ℝ) ^ (n + 1) = (p : ℝ) ^ n * (p : ℝ) by rw [pow_succ]]
  rw [show (p : ℝ)⁻¹ - 1 = -((p : ℝ) - 1) / (p : ℝ) by field_simp [hp0]; ring]
  push_cast
  field_simp [hp0, hp_sub1, hp_add1, hpn]
  ring

/-- Exact right-inverse theorem: `M_p_inf p u * invM_p_inf p u = 1`. -/
theorem M_p_inf_mul_invM_p_inf {p u : ℕ} (hp : 2 ≤ p) :
    M_p_inf p u * invM_p_inf p u = 1 := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp_sub1 : (p : ℝ) - 1 ≠ 0 := by linarith
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy k i with hlt | heq | hgt
  · simp only [ne_of_gt hlt, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    intro r _
    by_cases h1 : r < i
    · simp [M_p_inf, h1]
    · have h2 : k < r := lt_of_lt_of_le hlt (not_lt.mp h1)
      simp [invM_p_inf, h2]
  · subst heq
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp only [M_p_inf, invM_p_inf, lt_irrefl, ↓reduceIte]
      exact one_div_mul_cancel hp_sub1
    · intro r _ hrk
      by_cases h1 : r < k
      · simp [M_p_inf, h1]
      · have h2 : k < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hrk)
        simp [invM_p_inf, h2]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp only [ne_of_lt hgt, ↓reduceIte]
    set m := k.val - i.val with hm_def
    have hm : 1 ≤ m := by
      have : i.val < k.val := hgt
      omega
    have hsum_eq :
        ∑ r : Fin u, M_p_inf p u i r * invM_p_inf p u r k =
          M_p_inf p u i i * invM_p_inf p u i k
          + (∑ j ∈ Finset.Ico 1 m,
              (-w_p p j) * ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * (m - j)))))
          + M_p_inf p u i k * invM_p_inf p u k k := by
      have hzero : ∀ r : Fin u, ¬ (i ≤ r ∧ r ≤ k) → M_p_inf p u i r * invM_p_inf p u r k = 0 := by
        intro r hr
        by_cases h1 : r < i
        · simp [M_p_inf, h1]
        · have h2 : k < r := lt_of_not_ge (fun hle => hr ⟨not_lt.mp h1, hle⟩)
          simp [invM_p_inf, h2]
      have hsplit :
          ∑ r : Fin u, M_p_inf p u i r * invM_p_inf p u r k =
            M_p_inf p u i i * invM_p_inf p u i k
            + M_p_inf p u i k * invM_p_inf p u k k
            + ∑ r ∈ (Finset.univ.filter (fun r : Fin u => i < r ∧ r < k)),
                M_p_inf p u i r * invM_p_inf p u r k := by
        have hpart :
            ∀ r : Fin u,
              M_p_inf p u i r * invM_p_inf p u r k =
                (if r = i then M_p_inf p u i i * invM_p_inf p u i k else 0)
                + (if r = k then M_p_inf p u i k * invM_p_inf p u k k else 0)
                + (if i < r ∧ r < k then M_p_inf p u i r * invM_p_inf p u r k else 0) := by
          intro r
          by_cases hri : r = i
          · subst hri; simp [ne_of_lt hgt]
          · by_cases hrk : r = k
            · subst hrk; simp [ne_of_gt hgt]
            · by_cases hmid : i < r ∧ r < k
              · simp [hri, hrk, hmid]
              · have hnot : ¬ (i ≤ r ∧ r ≤ k) := by
                  intro ⟨h1, h2⟩
                  exact hmid ⟨lt_of_le_of_ne h1 (Ne.symm hri), lt_of_le_of_ne h2 hrk⟩
                simp [hri, hrk, hmid, hzero r hnot]
        rw [Finset.sum_congr rfl (fun r _ => hpart r)]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_filter]
      rw [hsplit]
      have hbij :
          ∑ r ∈ (Finset.univ.filter (fun r : Fin u => i < r ∧ r < k)),
              M_p_inf p u i r * invM_p_inf p u r k =
            ∑ j ∈ Finset.Ico 1 m,
              (-w_p p j) * ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * (m - j)))) := by
        refine Finset.sum_nbij (fun r => r.val - i.val) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_Ico]
          have h1 : i.val < r.val := hr.1
          have h2 : r.val < k.val := hr.2
          omega
        · intro r1 hr1 r2 hr2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
          dsimp only at heq
          have h1 : i.val < r1.val := hr1.1
          have h2 : i.val < r2.val := hr2.1
          ext; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Ico] at hj
          have hlt_u : i.val + j < u := by omega
          refine ⟨⟨i.val + j, hlt_u⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by show i.val < i.val + j; omega, by show i.val + j < k.val; omega⟩
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have h1 : ¬ r < i := not_lt.mpr (le_of_lt hr.1)
          have h2 : i ≠ r := ne_of_lt hr.1
          have h3 : ¬ k < r := not_lt.mpr (le_of_lt hr.2)
          have h4 : r ≠ k := ne_of_lt hr.2
          simp only [M_p_inf, invM_p_inf, h1, h2, h3, h4, ↓reduceIte]
          have hsub : k.val - r.val = m - (r.val - i.val) := by
            have : i.val < r.val := hr.1
            have : r.val < k.val := hr.2
            omega
          rw [hsub]
      rw [hbij]; ring
    rw [hsum_eq]
    have h1 : M_p_inf p u i i = 1 / ((p : ℝ) - 1) := by simp [M_p_inf]
    have h2 : invM_p_inf p u i k =
        (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * m)) := by
      simp [invM_p_inf, not_lt.mpr (le_of_lt hgt), ne_of_lt hgt, hm_def]
    have h3 : M_p_inf p u i k = -w_p p m := by
      simp [M_p_inf, not_lt.mpr (le_of_lt hgt), ne_of_lt hgt, hm_def]
    have h4 : invM_p_inf p u k k = (p : ℝ) - 1 := by simp [invM_p_inf]
    rw [h1, h2, h3, h4]
    exact toeplitz_inv_cancel hp hm

/-- Exact left-inverse theorem: `invM_p_inf p u * M_p_inf p u = 1`. -/
theorem invM_p_inf_mul_M_p_inf {p u : ℕ} (hp : 2 ≤ p) :
    invM_p_inf p u * M_p_inf p u = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin u))).mp (M_p_inf_mul_invM_p_inf hp)

/-- The closed-form inverse `invM_p_inf` coincides identically with `upperInv (M_p_inf p u)`. -/
theorem invM_p_inf_eq_upperInv {p u : ℕ} (hp : 2 ≤ p) :
    invM_p_inf p u = upperInv (M_p_inf p u) := by
  have hM := isUpperTriMMatrix_M_p_inf (u := u) hp
  calc invM_p_inf p u
      = invM_p_inf p u * (M_p_inf p u * upperInv (M_p_inf p u)) := by
        rw [mul_upperInv_eq_one hM, Matrix.mul_one]
    _ = (invM_p_inf p u * M_p_inf p u) * upperInv (M_p_inf p u) := by rw [Matrix.mul_assoc]
    _ = upperInv (M_p_inf p u) := by rw [invM_p_inf_mul_M_p_inf hp, Matrix.one_mul]

/-! ### 3. Exact Global LP Lower Bound `B_p*(u)` and Asymptotic Limit -/

/-- Normalized valuation-level equation weight `c_i = (p - 1) / p^(i + 1)`. -/
def c_vec (p u : ℕ) (i : Fin u) : ℝ :=
  ((p : ℝ) - 1) / (p : ℝ) ^ (i.val + 1)

lemma c_vec_nonneg {p u : ℕ} (hp : 2 ≤ p) (i : Fin u) : 0 ≤ c_vec p u i := by
  unfold c_vec
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  exact div_nonneg (by linarith) (by positivity)

lemma sum_c_vec_eq {p u : ℕ} (hp : 2 ≤ p) :
    ∑ i : Fin u, c_vec p u i = 1 - 1 / (p : ℝ) ^ u := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  unfold c_vec
  rw [Fin.sum_univ_eq_sum_range (fun k => ((p : ℝ) - 1) / (p : ℝ) ^ (k + 1))]
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpu : (p : ℝ) ^ u ≠ 0 := pow_ne_zero u hp0
    field_simp [hp0, hpu]
    ring

/-- Optimal dual-weighted schedule `alpha_inf(i) = (invM_p_inf * 1)_i`. -/
def alpha_inf (p u : ℕ) (i : Fin u) : ℝ :=
  ∑ k : Fin u, invM_p_inf p u i k

/-- Total normalized equation capacity `S_p_inf(u) = c_vec . alpha_inf`. -/
def S_p_inf (p u : ℕ) : ℝ :=
  ∑ i : Fin u, c_vec p u i * alpha_inf p u i

/-- Exact global LP lower bound `B_p*(u) = 1 / S_p_inf(u)`. -/
def B_p_star (p u : ℕ) : ℝ := 1 / S_p_inf p u

/-- Finite-grid capacity `S_p_finite(u, a)` and LP minimum `B_p_finite(u, a)`. -/
def alpha_finite (p u a : ℕ) (i : Fin u) : ℝ :=
  ∑ k : Fin u, upperInv (M_p_finite p u a) i k

def S_p_finite (p u a : ℕ) : ℝ :=
  ∑ i : Fin u, c_vec p u i * alpha_finite p u a i

def B_p_finite (p u a : ℕ) : ℝ := 1 / S_p_finite p u a

lemma S_p_inf_pos {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) : 0 < S_p_inf p u := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h0 : Fin u := ⟨0, hu⟩
  have hterm_pos : 0 < c_vec p u h0 * alpha_inf p u h0 := by
    have hc : 0 < c_vec p u h0 := by
      unfold c_vec; exact div_pos (by linarith) (by positivity)
    have ha : 0 < alpha_inf p u h0 := by
      unfold alpha_inf
      have hdiag : 0 < invM_p_inf p u h0 h0 := by simp [invM_p_inf]; linarith
      exact lt_of_lt_of_le hdiag
        (Finset.single_le_sum (f := fun k => invM_p_inf p u h0 k)
          (fun k _ => invM_p_inf_nonneg hp h0 k) (Finset.mem_univ h0))
    exact mul_pos hc ha
  refine lt_of_lt_of_le hterm_pos ?_
  refine Finset.single_le_sum (f := fun i => c_vec p u i * alpha_inf p u i) (fun i _ => ?_)
    (Finset.mem_univ h0)
  exact mul_nonneg (c_vec_nonneg hp i) (Finset.sum_nonneg (fun k _ => invM_p_inf_nonneg hp i k))

lemma S_p_finite_ge_inf {p u a : ℕ} (hp : 2 ≤ p) (ha : u + 1 ≤ a) :
    S_p_inf p u ≤ S_p_finite p u a := by
  unfold S_p_inf S_p_finite alpha_inf alpha_finite
  refine Finset.sum_le_sum ?_
  intro i _
  refine mul_le_mul_of_nonneg_left ?_ (c_vec_nonneg hp i)
  refine Finset.sum_le_sum ?_
  intro k _
  rw [invM_p_inf_eq_upperInv hp]
  exact upperInv_anti (isUpperTriMMatrix_M_p_finite hp ha) (isUpperTriMMatrix_M_p_inf hp)
    (M_p_finite_le_M_p_inf hp ha) i k

/-- **Global LP Optimality Theorem (`B_p_star_lp_optimal`):**
1. For EVERY schedule `alpha : Fin u -> R` satisfying `M_p_inf * alpha <= B * 1` and
   `sum c_i * alpha_i >= 1`, we have `B_p_star p u <= B`.
2. This lower bound is achieved with exact equality by the nonnegative schedule
   `alpha*(i) = B_p_star p u * alpha_inf p u i`. -/
theorem B_p_star_lp_optimal {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) :
    (∀ (B : ℝ) (α : Fin u → ℝ),
      (∀ i : Fin u, (M_p_inf p u *ᵥ α) i ≤ B) →
      1 ≤ ∑ i : Fin u, c_vec p u i * α i →
      B_p_star p u ≤ B) ∧
    (let αstar : Fin u → ℝ := fun i => B_p_star p u * alpha_inf p u i
     (∀ i, 0 ≤ αstar i) ∧
     (∀ i, (M_p_inf p u *ᵥ αstar) i = B_p_star p u) ∧
     (∑ i : Fin u, c_vec p u i * αstar i = 1)) := by
  have hSpos : 0 < S_p_inf p u := S_p_inf_pos hp hu
  have hBpos : 0 < B_p_star p u := div_pos zero_lt_one hSpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B α hMle hsum
    have hα_le : ∀ i : Fin u, α i ≤ B * alpha_inf p u i := by
      intro i
      have h1 : α i = ∑ k : Fin u, invM_p_inf p u i k * (M_p_inf p u *ᵥ α) k := by
        have hid : invM_p_inf p u *ᵥ (M_p_inf p u *ᵥ α) = α := by
          rw [Matrix.mulVec_mulVec, invM_p_inf_mul_M_p_inf hp, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct] using (congrFun hid i).symm
      rw [h1]
      unfold alpha_inf
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro k _
      have hnn := invM_p_inf_nonneg (u := u) hp i k
      nlinarith [hMle k]
    have hdot : 1 ≤ B * S_p_inf p u := by
      calc 1 ≤ ∑ i : Fin u, c_vec p u i * α i := hsum
        _ ≤ ∑ i : Fin u, c_vec p u i * (B * alpha_inf p u i) := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact mul_le_mul_of_nonneg_left (hα_le i) (c_vec_nonneg hp i)
        _ = B * S_p_inf p u := by
          unfold S_p_inf
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _; ring
    unfold B_p_star
    exact (div_le_iff₀ hSpos).mpr hdot
  · intro i
    exact mul_nonneg (le_of_lt hBpos) (Finset.sum_nonneg (fun k _ => invM_p_inf_nonneg hp i k))
  · intro i
    have h1 : (M_p_inf p u *ᵥ (fun k => B_p_star p u * alpha_inf p u k)) i =
        B_p_star p u * (M_p_inf p u *ᵥ (invM_p_inf p u *ᵥ (fun _ => (1 : ℝ)))) i := by
      simp only [Matrix.mulVec, dotProduct, alpha_inf, mul_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _; ring
    rw [h1, Matrix.mulVec_mulVec, M_p_inf_mul_invM_p_inf hp, Matrix.one_mulVec]
    ring
  · have h1 :
        ∑ i : Fin u, c_vec p u i * (B_p_star p u * alpha_inf p u i) =
          B_p_star p u * S_p_inf p u := by
      unfold S_p_inf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _; ring
    rw [h1, B_p_star]
    exact one_div_mul_cancel (ne_of_gt hSpos)

/-- Exact finite-grid LP lower bound: for `a >= u + 1`, `B_p_finite p u a <= B` for every
feasible schedule on `M_p_finite p u a`. -/
theorem B_p_finite_lp_lower_bound {p u a : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) (ha : u + 1 ≤ a)
    (B : ℝ) (α : Fin u → ℝ)
    (hMle : ∀ i : Fin u, (M_p_finite p u a *ᵥ α) i ≤ B)
    (hsum : 1 ≤ ∑ i : Fin u, c_vec p u i * α i) :
    B_p_finite p u a ≤ B := by
  have hM := isUpperTriMMatrix_M_p_finite (u := u) hp ha
  have hSpos : 0 < S_p_finite p u a := lt_of_lt_of_le (S_p_inf_pos hp hu) (S_p_finite_ge_inf hp ha)
  have hα_le : ∀ i : Fin u, α i ≤ B * alpha_finite p u a i := by
    intro i
    have h1 : α i = ∑ k : Fin u, upperInv (M_p_finite p u a) i k * (M_p_finite p u a *ᵥ α) k := by
      have hid : upperInv (M_p_finite p u a) *ᵥ (M_p_finite p u a *ᵥ α) = α := by
        rw [Matrix.mulVec_mulVec, upperInv_mul_eq_one hM, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using (congrFun hid i).symm
    rw [h1]
    unfold alpha_finite
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro k _
    have hnn := upperInv_nonneg hM i k
    nlinarith [hMle k]
  have hdot : 1 ≤ B * S_p_finite p u a := by
    calc 1 ≤ ∑ i : Fin u, c_vec p u i * α i := hsum
      _ ≤ ∑ i : Fin u, c_vec p u i * (B * alpha_finite p u a i) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left (hα_le i) (c_vec_nonneg hp i)
      _ = B * S_p_finite p u a := by
        unfold S_p_finite
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _; ring
  unfold B_p_finite
  exact (div_le_iff₀ hSpos).mpr hdot

/-- Exact two-sided linear sandwich for `alpha_inf p u i`. -/
lemma alpha_inf_bounds {p u : ℕ} (hp : 2 ≤ p) (i : Fin u) :
    (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * ((u - 1 - i.val : ℕ) : ℝ) ≤ alpha_inf p u i ∧
    alpha_inf p u i ≤ (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (u : ℝ) + ((p : ℝ) - 1) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2_gt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  set m := u - 1 - i.val with hm_def
  have hrew :
      alpha_inf p u i =
        ((p : ℝ) - 1) +
          ∑ j ∈ Finset.Icc 1 m,
            (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * j)) := by
    unfold alpha_inf
    have hpart :
        ∀ k : Fin u,
          invM_p_inf p u i k =
            (if k = i then (p : ℝ) - 1 else 0) +
              (if i < k then
                (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 - 1 / (p : ℝ) ^ (2 * (k.val - i.val)))
              else 0) := by
      intro k
      unfold invM_p_inf
      rcases lt_trichotomy k i with h1 | h2 | h3
      · simp [h1, ne_of_lt h1, not_lt.mpr (le_of_lt h1)]
      · subst h2; simp
      · simp [not_lt.mpr (le_of_lt h3), ne_of_lt h3, ne_of_gt h3, h3]
    simp_rw [hpart]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun k => k.val - i.val) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Icc]
      have : i.val < k.val := hk
      have : k.val < u := k.isLt
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      dsimp only at heq
      have : i.val < k1.val := hk1
      have : i.val < k2.val := hk2
      ext; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      have hlt : i.val + j < u := by omega
      refine ⟨⟨i.val + j, hlt⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      show i.val < i.val + j; omega
    · intro k _
      rfl
  rw [hrew, ← Finset.mul_sum]
  have hcard : (Finset.Icc 1 m).card = m := by simp
  have hsum_ge :
      (m : ℝ) - 1 / ((p : ℝ) ^ 2 - 1) ≤
        ∑ j ∈ Finset.Icc 1 m, (1 - 1 / (p : ℝ) ^ (2 * j)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    have hgeom : ∑ j ∈ Finset.Icc 1 m, (1 / (p : ℝ) ^ (2 * j)) ≤ 1 / ((p : ℝ) ^ 2 - 1) := by
      have hcalc :
          ∑ j ∈ Finset.Icc 1 m, (1 / (p : ℝ) ^ (2 * j)) =
            (1 - 1 / ((p : ℝ) ^ 2) ^ m) / ((p : ℝ) ^ 2 - 1) := by
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih]
          have h1 : (p : ℝ) ^ (2 * (m + 1)) = ((p : ℝ) ^ 2) ^ m * (p : ℝ) ^ 2 := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_mul]
          rw [h1]
          have hp2_ne : (p : ℝ) ^ 2 ≠ 0 := by positivity
          have hp2m_ne : ((p : ℝ) ^ 2) ^ m ≠ 0 := pow_ne_zero m hp2_ne
          have hp2sub : (p : ℝ) ^ 2 - 1 ≠ 0 := by linarith
          field_simp [hp2_ne, hp2m_ne, hp2sub]
          ring
      rw [hcalc]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) ^ m := by positivity
      linarith
    linarith
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 m, (1 - 1 / (p : ℝ) ^ (2 * j)) ≤ (m : ℝ) := by
    calc ∑ j ∈ Finset.Icc 1 m, (1 - 1 / (p : ℝ) ^ (2 * j))
        ≤ ∑ _j ∈ Finset.Icc 1 m, (1 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro j _
          have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ (2 * j) := by positivity
          linarith
      _ = (m : ℝ) := by simp
  constructor
  · have hcoef_nn : (0 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) := by positivity
    have hrem_pos :
        0 ≤ ((p : ℝ) - 1) - (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 / ((p : ℝ) ^ 2 - 1)) := by
      have hfactor :
          ((p : ℝ) - 1) - (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (1 / ((p : ℝ) ^ 2 - 1)) =
            ((p : ℝ) - 1) * (((p : ℝ) + 1) ^ 2 - 1) / ((p : ℝ) + 1) ^ 2 := by
        have h1 : (p : ℝ) + 1 ≠ 0 := by linarith
        have h2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by linarith
        field_simp [h1, h2]
        ring
      rw [hfactor]
      have hnum : 0 ≤ ((p : ℝ) - 1) * (((p : ℝ) + 1) ^ 2 - 1) := by nlinarith
      exact div_nonneg hnum (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hcoef_nn
    linarith
  · have hm_le : (m : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show m ≤ u by omega)
    have hcoef_nn : (0 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (le_trans hsum_le hm_le) hcoef_nn
    linarith

/-- Two-sided sandwich for `S_p_inf p u` giving `S_p_inf p u / u -> (p - 1)^2 / (p + 1)`. -/
lemma S_p_inf_bounds {p u : ℕ} (hp : 2 ≤ p) (hu : 1 ≤ u) :
    (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) *
        (((u : ℝ) - 1) * (1 - 1 / (p : ℝ) ^ u) - 1 / ((p : ℝ) - 1)) ≤ S_p_inf p u ∧
    S_p_inf p u ≤ (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (u : ℝ) + ((p : ℝ) - 1) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hsum_c : ∑ i : Fin u, c_vec p u i = 1 - 1 / (p : ℝ) ^ u := sum_c_vec_eq hp
  have hsum_c_le1 : ∑ i : Fin u, c_vec p u i ≤ 1 := by
    rw [hsum_c]
    have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ u := by positivity
    linarith
  have hsum_ic : ∑ i : Fin u, (i.val : ℝ) * c_vec p u i ≤ 1 / ((p : ℝ) - 1) := by
    have h1 : ∑ i : Fin u, (i.val : ℝ) * c_vec p u i = ∑ j ∈ Finset.range u, w_p p j := by
      unfold c_vec
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * (((p : ℝ) - 1) / (p : ℝ) ^ (k + 1)))]
      refine Finset.sum_congr rfl ?_
      intro j _; unfold w_p; ring
    rw [h1, show u = (u - 1) + 1 by omega, sum_w_p_range_eq hp]
    have hsub1 : (1 - 1 / (p : ℝ) ^ (u - 1)) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 1) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ (u - 1) := by positivity
      linarith
    have hsub2 : (0 : ℝ) ≤ ((u - 1 : ℕ) : ℝ) / (p : ℝ) ^ (u - 1 + 1) := by positivity
    linarith
  constructor
  · unfold S_p_inf
    have hcoef_nn : (0 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) := by positivity
    calc (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) *
            (((u : ℝ) - 1) * (1 - 1 / (p : ℝ) ^ u) - 1 / ((p : ℝ) - 1))
        ≤ (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) *
            (((u : ℝ) - 1) * (∑ i : Fin u, c_vec p u i) - ∑ i : Fin u, (i.val : ℝ) * c_vec p u i) := by
          rw [hsum_c]
          refine mul_le_mul_of_nonneg_left (by linarith) hcoef_nn
      _ = ∑ i : Fin u, c_vec p u i *
            ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * ((u - 1 - i.val : ℕ) : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          have hi : i.val ≤ u - 1 := by omega
          have hcast : ((u - 1 - i.val : ℕ) : ℝ) = (u : ℝ) - 1 - (i.val : ℝ) := by
            rw [Nat.cast_sub hi, Nat.cast_sub hu, Nat.cast_one]
          rw [hcast]; ring
      _ ≤ ∑ i : Fin u, c_vec p u i * alpha_inf p u i := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact mul_le_mul_of_nonneg_left (alpha_inf_bounds hp i).1 (c_vec_nonneg hp i)
  · unfold S_p_inf
    calc ∑ i : Fin u, c_vec p u i * alpha_inf p u i
        ≤ ∑ i : Fin u, c_vec p u i *
            ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (u : ℝ) + ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact mul_le_mul_of_nonneg_left (alpha_inf_bounds hp i).2 (c_vec_nonneg hp i)
      _ = (∑ i : Fin u, c_vec p u i) *
            ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (u : ℝ) + ((p : ℝ) - 1)) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * ((((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (u : ℝ) + ((p : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_right hsum_c_le1 (by positivity)
      _ = (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)) * (u : ℝ) + ((p : ℝ) - 1) := one_mul _

/-- Helper: `(S_p_inf p u) / u -> (p - 1)^2 / (p + 1)` as `u -> infinity`. -/
lemma tendsto_S_p_inf_div {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun u : ℕ => S_p_inf p u / (u : ℝ)) atTop
      (nhds (((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1))) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  set L := ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)
  have hinv_u : Tendsto (fun u : ℕ => (1 : ℝ) / (u : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hpow_u : Tendsto (fun u : ℕ => 1 / (p : ℝ) ^ u) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp_gt1)
    simpa [inv_pow, one_div] using h
  have hlo :
      Tendsto (fun u : ℕ =>
        L * ((1 - 1 / (u : ℝ)) * (1 - 1 / (p : ℝ) ^ u) - (1 / ((p : ℝ) - 1)) * (1 / (u : ℝ))))
        atTop (nhds L) := by
    have h1 : Tendsto (fun u : ℕ => (1 : ℝ) - 1 / (u : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv_u
    have h2 : Tendsto (fun u : ℕ => (1 : ℝ) - 1 / (p : ℝ) ^ u) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hpow_u
    have h3 : Tendsto (fun u : ℕ => (1 / ((p : ℝ) - 1)) * (1 / (u : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 1 / ((p : ℝ) - 1))).mul hinv_u
    have h4 := (h1.mul h2).sub h3
    simpa using (tendsto_const_nhds (x := L)).mul h4
  have hhi :
      Tendsto (fun u : ℕ => L + ((p : ℝ) - 1) * (1 / (u : ℝ))) atTop (nhds L) := by
    have h1 : Tendsto (fun u : ℕ => ((p : ℝ) - 1) * (1 / (u : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (p : ℝ) - 1)).mul hinv_u
    simpa using (tendsto_const_nhds (x := L)).add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with u hu
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
    have hu_ne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
    have hle := div_le_div_of_nonneg_right (S_p_inf_bounds hp hu).1 (le_of_lt hu_pos)
    refine le_trans (le_of_eq ?_) hle
    simp only [L]
    field_simp [hu_ne]
  · filter_upwards [Filter.eventually_ge_atTop 1] with u hu
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
    have hu_ne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
    have hle := div_le_div_of_nonneg_right (S_p_inf_bounds hp hu).2 (le_of_lt hu_pos)
    refine le_trans hle (le_of_eq ?_)
    simp only [L]
    field_simp [hu_ne]

/-- **Exact Closed-Form Asymptotic Limit (`tendsto_mul_B_p_star`):**
For every integer base `p >= 2`, `u * B_p*(u) -> (p + 1) / (p - 1)^2` as `u -> infinity`. -/
theorem tendsto_mul_B_p_star {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun u : ℕ => (u : ℝ) * B_p_star p u) atTop
      (nhds (((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2)) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hL_ne : ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) ≠ 0 := by positivity
  have hinv := (tendsto_S_p_inf_div hp).inv₀ hL_ne
  rw [inv_div] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with u hu
  have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : S_p_inf p u ≠ 0 := ne_of_gt (S_p_inf_pos hp hu)
  unfold B_p_star
  field_simp [hu_ne, hS_ne]

/-- **Exact Finite-Grid Asymptotic Limit (`tendsto_mul_B_p_finite`):**
On the finite `p`-adic grid `S = {0, 1, ..., p^(2*u) - 1}`, the exact finite-grid LP minimum
`B_p_finite p u (2 * u)` satisfies the exact same limit `u * B_p_finite p u (2*u) -> (p + 1) / (p - 1)^2`. -/
theorem tendsto_mul_B_p_finite {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun u : ℕ => (u : ℝ) * B_p_finite p u (2 * u)) atTop
      (nhds (((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2)) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  set L := ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1)
  have hL_ne : L ≠ 0 := by positivity
  have h_err_zero :
      Tendsto (fun u : ℕ => (16 : ℝ) * (p : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ)) / (p : ℝ) ^ u)
        atTop (nhds 0) := by
    have h3 : Tendsto (fun u : ℕ => ((u : ℝ) ^ 2) / (p : ℝ) ^ u) atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt 2 hp_gt1
      simpa using h
    have h1 : Tendsto (fun u : ℕ => ((u : ℝ) ^ 1) / (p : ℝ) ^ u) atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hp_gt1
      simpa using h
    have hsum : Tendsto (fun u : ℕ => ((u : ℝ) ^ 2 + (u : ℝ)) / (p : ℝ) ^ u) atTop (nhds 0) := by
      have := h3.add h1
      simpa [add_div] using this
    have := (tendsto_const_nhds (x := (16 : ℝ) * (p : ℝ) ^ 2)).mul hsum
    simpa [mul_div_assoc] using this
  have h_S_fin :
      Tendsto (fun u : ℕ => S_p_finite p u (2 * u) / (u : ℝ)) atTop (nhds L) := by
    have h_small : ∀ᶠ u : ℕ in atTop,
        (4 : ℝ) * (p : ℝ) * ((u : ℝ) ^ 2 + (u : ℝ)) / (p : ℝ) ^ u ≤ 1 / 2 := by
      have hhalf :
          Tendsto (fun u : ℕ => (4 : ℝ) * (p : ℝ) * ((u : ℝ) ^ 2 + (u : ℝ)) / (p : ℝ) ^ u)
            atTop (nhds 0) := by
        have h : Tendsto (fun u : ℕ => (1 / (4 * (p : ℝ))) *
            ((16 : ℝ) * (p : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ)) / (p : ℝ) ^ u))
            atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (1 / (4 * (p : ℝ))))).mul h_err_zero
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        refine h.congr' ?_
        filter_upwards with u
        field_simp [hp_ne]
        ring
      exact hhalf.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hhi :
        Tendsto (fun u : ℕ => S_p_inf p u / (u : ℝ) +
          (16 : ℝ) * (p : ℝ) ^ 2 * ((u : ℝ) ^ 2 + (u : ℝ)) / (p : ℝ) ^ u) atTop (nhds L) := by
      simpa using (tendsto_S_p_inf_div hp).add h_err_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_S_p_inf_div hp) hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with u hu
      exact div_le_div_of_nonneg_right (S_p_finite_ge_inf hp (by omega)) (Nat.cast_nonneg u)
    · filter_upwards [Filter.eventually_ge_atTop 1, h_small] with u hu hsm
      have ha : u + 1 ≤ 2 * u := by omega
      have hMf := isUpperTriMMatrix_M_p_finite (u := u) hp ha
      have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
      set αf : Fin u → ℝ := alpha_finite p u (2 * u)
      have hαf_nn : ∀ i : Fin u, 0 ≤ αf i := fun i =>
        Finset.sum_nonneg (fun k _ => upperInv_nonneg hMf i k)
      have hαinf_le : ∀ i : Fin u, alpha_inf p u i ≤ 2 * (p : ℝ) * (u : ℝ) := by
        intro i
        have h2 := (alpha_inf_bounds hp i).2
        have hcoef : ((p : ℝ) - 1) ^ 2 / ((p : ℝ) + 1) ≤ (p : ℝ) - 1 := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) + 1)]
          nlinarith
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        nlinarith
      -- Bound diagonal difference Δ_i = M_p_inf i i - M_p_finite i i <= 2u / p^u
      have hΔ_bound : ∀ i : Fin u,
          M_p_inf p u i i - M_p_finite p u (2 * u) i i ≤ (2 * (u : ℝ)) / (p : ℝ) ^ u := by
        intro i
        simp only [M_p_inf, M_p_finite, lt_irrefl, ↓reduceIte]
        set N := 2 * u - i.val - 1 with hN_def
        have hN_ge : u ≤ N := by omega
        have hN_eq : 2 * u - i.val = N + 1 := by omega
        rw [hN_eq, sum_w_p_range_eq hp N]
        have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
        have hp_pos : (0 : ℝ) < p := by linarith
        have hpow_ge : (p : ℝ) ^ u ≤ (p : ℝ) ^ N :=
          pow_le_pow_right₀ (by linarith) hN_ge
        have h1 : 1 / ((p : ℝ) - 1) - ((1 - 1 / (p : ℝ) ^ N) / ((p : ℝ) - 1) - (N : ℝ) / (p : ℝ) ^ (N + 1)) =
            (1 / ((p : ℝ) - 1) + (N : ℝ) / (p : ℝ)) / (p : ℝ) ^ N := by
          rw [pow_succ]
          have hpn : (p : ℝ) ^ N ≠ 0 := by positivity
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hpn, hp1]
          ring
        rw [h1]
        have hnum_le : 1 / ((p : ℝ) - 1) + (N : ℝ) / (p : ℝ) ≤ 2 * (u : ℝ) := by
          have h11 : 1 / ((p : ℝ) - 1) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          have hNp : (N : ℝ) / (p : ℝ) ≤ (N : ℝ) := by
            rw [div_le_iff₀ hp_pos]; nlinarith
          have hNle : (N : ℝ) ≤ 2 * (u : ℝ) - 1 := by
            have : N ≤ 2 * u - 1 := by omega
            have hcast : ((2 * u - 1 : ℕ) : ℝ) = 2 * (u : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            exact le_trans (Nat.cast_le.mpr this) (le_of_eq hcast)
          linarith
        calc (1 / ((p : ℝ) - 1) + (N : ℝ) / (p : ℝ)) / (p : ℝ) ^ N
            ≤ (2 * (u : ℝ)) / (p : ℝ) ^ N := div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ (2 * (u : ℝ)) / (p : ℝ) ^ u :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      -- Express αf = αinf + invM_p_inf * (Δ * αf)
      have hαf_id : ∀ i : Fin u,
          αf i = alpha_inf p u i +
            ∑ k : Fin u, invM_p_inf p u i k *
              ((M_p_inf p u k k - M_p_finite p u (2 * u) k k) * αf k) := by
        intro i
        have hMα : M_p_finite p u (2 * u) *ᵥ αf = fun _ => (1 : ℝ) := by
          have : αf = upperInv (M_p_finite p u (2 * u)) *ᵥ (fun _ => (1 : ℝ)) := by
            ext r; simp [αf, alpha_finite, Matrix.mulVec, dotProduct]
          rw [this, Matrix.mulVec_mulVec, mul_upperInv_eq_one hMf, Matrix.one_mulVec]
        have hdiff_mv : ∀ k : Fin u,
            (M_p_inf p u *ᵥ αf) k =
              1 + (M_p_inf p u k k - M_p_finite p u (2 * u) k k) * αf k := by
          intro k
          have hsub : (M_p_inf p u *ᵥ αf) k - (M_p_finite p u (2 * u) *ᵥ αf) k =
              (M_p_inf p u k k - M_p_finite p u (2 * u) k k) * αf k := by
            simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single k]
            · ring
            · intro r _ hrk
              have hsame : M_p_inf p u k r = M_p_finite p u (2 * u) k r := by
                unfold M_p_inf M_p_finite
                by_cases h1 : r < k
                · simp [h1]
                · simp [h1, Ne.symm hrk]
              rw [hsame]; ring
            · intro hk; exact absurd (Finset.mem_univ k) hk
          have h1 : (M_p_finite p u (2 * u) *ᵥ αf) k = 1 := congrFun hMα k
          linarith
        have hback : αf i = (invM_p_inf p u *ᵥ (M_p_inf p u *ᵥ αf)) i := by
          rw [Matrix.mulVec_mulVec, invM_p_inf_mul_M_p_inf hp, Matrix.one_mulVec]
        rw [hback]
        change ∑ k : Fin u, invM_p_inf p u i k * (M_p_inf p u *ᵥ αf) k = _
        simp_rw [hdiff_mv, mul_add, mul_one]
        rw [Finset.sum_add_distrib]
        rfl
      -- Bound max entry Mmax of αf using h_small
      have hne : (Finset.univ : Finset (Fin u)).Nonempty := ⟨⟨0, hu⟩, Finset.mem_univ _⟩
      obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ αf hne
      set Mmax := αf imax
      have hMmax_nn : 0 ≤ Mmax := hαf_nn imax
      have hstep : ∀ i : Fin u,
          αf i ≤ alpha_inf p u i + (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax := by
        intro i
        rw [hαf_id i]
        have hsum_le :
            ∑ k : Fin u, invM_p_inf p u i k *
                ((M_p_inf p u k k - M_p_finite p u (2 * u) k k) * αf k) ≤
              alpha_inf p u i * (((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax) := by
          unfold alpha_inf
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum ?_
          intro k _
          refine mul_le_mul_of_nonneg_left ?_ (invM_p_inf_nonneg hp i k)
          have hΔnn : 0 ≤ M_p_inf p u k k - M_p_finite p u (2 * u) k k :=
            sub_nonneg.mpr (M_p_finite_le_M_p_inf hp ha k k)
          exact mul_le_mul (hΔ_bound k) (himax k (Finset.mem_univ k)) (hαf_nn k) (by positivity)
        have hmul_le :
            alpha_inf p u i * (((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax) ≤
              (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax := by
          have : 0 ≤ ((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax := by positivity
          calc alpha_inf p u i * (((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax)
              ≤ (2 * (p : ℝ) * (u : ℝ)) * (((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax) :=
                mul_le_mul_of_nonneg_right (hαinf_le i) this
            _ = (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax := by ring
        linarith
      have hδ_le : (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) ≤ 1 / 2 := by
        have h1 : (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) ≤
            (4 : ℝ) * (p : ℝ) * ((u : ℝ) ^ 2 + (u : ℝ)) / (p : ℝ) ^ u := by
          rw [show (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) =
              (4 : ℝ) * (p : ℝ) * (u : ℝ) ^ 2 / (p : ℝ) ^ u by ring]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith
        exact le_trans h1 hsm
      have hMmax_le : Mmax ≤ 4 * (p : ℝ) * (u : ℝ) := by
        have h1 := hstep imax
        have h2 := hαinf_le imax
        have h3 : (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax ≤ (1 / 2) * Mmax :=
          mul_le_mul_of_nonneg_right hδ_le hMmax_nn
        linarith
      have hS_le :
          S_p_finite p u (2 * u) ≤ S_p_inf p u +
            (16 : ℝ) * (p : ℝ) ^ 2 * ((u : ℝ) ^ 3 + (u : ℝ) ^ 2) / (p : ℝ) ^ u := by
        have hpt : ∀ i : Fin u,
            αf i ≤ alpha_inf p u i + (16 : ℝ) * (p : ℝ) ^ 2 * (u : ℝ) ^ 3 / (p : ℝ) ^ u := by
          intro i
          have h1 := hstep i
          have h2 :
              (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) * Mmax ≤
                (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) * (4 * (p : ℝ) * (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hMmax_le (by positivity)
          linarith [show (2 * (p : ℝ) * (u : ℝ)) * ((2 * (u : ℝ)) / (p : ℝ) ^ u) * (4 * (p : ℝ) * (u : ℝ)) =
              (16 : ℝ) * (p : ℝ) ^ 2 * (u : ℝ) ^ 3 / (p : ℝ) ^ u by ring]
        have hsum_c_le1 : ∑ i : Fin u, c_vec p u i ≤ 1 := by
          rw [sum_c_vec_eq hp]
          have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ u := by positivity
          linarith
        unfold S_p_finite S_p_inf
        calc ∑ i : Fin u, c_vec p u i * αf i
            ≤ ∑ i : Fin u, c_vec p u i *
                (alpha_inf p u i + (16 : ℝ) * (p : ℝ) ^ 2 * (u : ℝ) ^ 3 / (p : ℝ) ^ u) := by
              refine Finset.sum_le_sum ?_
              intro i _
              exact mul_le_mul_of_nonneg_left (hpt i) (c_vec_nonneg hp i)
          _ = (∑ i : Fin u, c_vec p u i * alpha_inf p u i) +
                (∑ i : Fin u, c_vec p u i) * ((16 : ℝ) * (p : ℝ) ^ 2 * (u : ℝ) ^ 3 / (p : ℝ) ^ u) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ ≤ (∑ i : Fin u, c_vec p u i * alpha_inf p u i) +
                1 * ((16 : ℝ) * (p : ℝ) ^ 2 * (u : ℝ) ^ 3 / (p : ℝ) ^ u) := by
              gcongr
          _ ≤ (∑ i : Fin u, c_vec p u i * alpha_inf p u i) +
                (16 : ℝ) * (p : ℝ) ^ 2 * ((u : ℝ) ^ 3 + (u : ℝ) ^ 2) / (p : ℝ) ^ u := by
              rw [one_mul]
              gcongr
              nlinarith
      have hdiv := div_le_div_of_nonneg_right hS_le (le_of_lt hu_pos)
      refine le_trans hdiv (le_of_eq ?_)
      have hu_ne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
      have hpu_ne : (p : ℝ) ^ u ≠ 0 := by positivity
      field_simp [hu_ne, hpu_ne]
  have hinv := h_S_fin.inv₀ hL_ne
  rw [inv_div] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with u hu
  have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : S_p_finite p u (2 * u) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (S_p_inf_pos hp hu) (S_p_finite_ge_inf hp (by omega)))
  unfold B_p_finite
  field_simp [hu_ne, hS_ne]

/-! ### 4. Unique Global Prime Optimum `p = 5` and 58.7x Combined Compression -/

/-- Effective `p`-adic M-matrix constant `c_padic(p) = (p * (p + 1) / (p - 1)^2) * log_2(p)`. -/
def c_padic (p : ℕ) : ℝ :=
  ((p : ℝ) * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2) * Real.logb 2 p

/-- Full `p`-adic mode-budget constant `C_padic(p) = 3 * c_padic(p)` of OpenAI [378] App. D.4. -/
def C_padic (p : ℕ) : ℝ := 3 * c_padic p

/-- Exact value at `p = 2`: `c_padic 2 = 6` and `C_padic 2 = 18`. -/
theorem c_padic_two : c_padic 2 = 6 := by
  unfold c_padic
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem C_padic_two : C_padic 2 = 18 := by
  unfold C_padic; rw [c_padic_two]; norm_num

/-- Helper: integer power inequality `a^m < b^n` implies `(m : R) * log a < (n : R) * log b`. -/
private lemma mul_log_lt_mul_log_of_pow_lt {a b : ℝ} {m n : ℕ}
    (ha : 0 < a) (hpow : a ^ m < b ^ n) :
    (m : ℝ) * Real.log a < (n : ℝ) * Real.log b := by
  have h1 := Real.log_lt_log (pow_pos ha m) hpow
  simpa [Real.log_pow] using h1

/-- Tight rational upper bound `c_padic 5 < 135 / 31 < 4.36` (from `5^31 < 2^72`). -/
theorem c_padic_five_lt_frac : c_padic 5 < 135 / 31 := by
  unfold c_padic Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (31 : ℝ) * Real.log 5 < (72 : ℝ) * Real.log 2 :=
    mul_log_lt_mul_log_of_pow_lt (by norm_num) (by norm_num : (5 : ℝ) ^ 31 < (2 : ℝ) ^ 72)
  have hlogb : Real.log 5 / Real.log 2 < 72 / 31 := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]; linarith
  have hcoef : ((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) + 1) / (((5 : ℕ) : ℝ) - 1) ^ 2 = 15 / 8 := by norm_num
  rw [hcoef]; norm_num at hlogb ⊢; linarith

theorem c_padic_five_lt : c_padic 5 < 4.36 := by linarith [c_padic_five_lt_frac]

theorem c_padic_five_pos : 0 < c_padic 5 := by
  unfold c_padic Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  positivity

theorem C_padic_five_lt : C_padic 5 < 13.08 := by unfold C_padic; linarith [c_padic_five_lt]

/-- Helper for comparing `c_padic 5 < c_padic p` via a rational lower bound `num / den <= p(p+1)/(p-1)^2`
and an integer power check `5^(15 * den) < p^(8 * num)`. -/
private lemma c_padic_five_lt_of_pow {p num den : ℕ}
    (hp : 2 ≤ p) (hden : 0 < den)
    (hfrac : (num : ℝ) / (den : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2)
    (hpow : (5 : ℝ) ^ (15 * den) < (p : ℝ) ^ (8 * num)) :
    c_padic 5 < c_padic p := by
  unfold c_padic Real.logb
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : 0 < Real.log p := Real.log_pos hp_gt1
  have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  rw [show ((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) + 1) / (((5 : ℕ) : ℝ) - 1) ^ 2 = 15 / 8 by norm_num]
  have hlog_ineq : ((15 * den : ℕ) : ℝ) * Real.log 5 < ((8 * num : ℕ) : ℝ) * Real.log p :=
    mul_log_lt_mul_log_of_pow_lt (by norm_num) hpow
  push_cast at hlog_ineq
  have h1 : (15 / 8 : ℝ) * Real.log 5 < ((num : ℝ) / (den : ℝ)) * Real.log p := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) hden_pos]; linarith
  have h2 := mul_le_mul_of_nonneg_right hfrac (le_of_lt hlogp)
  simpa [mul_div_assoc] using div_lt_div_of_pos_right (lt_of_lt_of_le h1 h2) hlog2

/-- **Unique Global Prime Minimizer Theorem (`c_padic_unique_global_min`):**
Over ALL primes `p >= 2`, `p = 5` is the UNIQUE strict global minimizer of `c_padic(p)`. -/
theorem c_padic_unique_global_min :
    ∀ p : ℕ, p.Prime → p ≠ 5 → c_padic 5 < c_padic p := by
  intro p hp hne5
  by_cases hge21 : 21 ≤ p
  · have hfrac : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      simp only [Nat.cast_one, div_one]; rw [le_div_iff₀ (by positivity)]; nlinarith
    have hpow : (5 : ℝ) ^ (15 * 1) < (p : ℝ) ^ (8 * 1) := by
      have h21 : (21 : ℝ) ≤ p := by exact_mod_cast hge21
      exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h21 _)
    exact c_padic_five_lt_of_pow hp.two_le (by norm_num) hfrac hpow
  · have hlt21 : p < 21 := not_le.mp hge21
    have hge2 : 2 ≤ p := hp.two_le
    interval_cases p
    · rw [c_padic_two]; linarith [c_padic_five_lt]
    · exact c_padic_five_lt_of_pow (num := 3) (den := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num at hp
    · exact absurd rfl hne5
    · norm_num at hp
    · exact c_padic_five_lt_of_pow (num := 14) (den := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact c_padic_five_lt_of_pow (num := 9) (den := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num at hp
    · exact c_padic_five_lt_of_pow (num := 5) (den := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact c_padic_five_lt_of_pow (num := 9) (den := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num at hp
    · exact c_padic_five_lt_of_pow (num := 9) (den := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · norm_num at hp

/-- **Unique Global Prime Minimizer for `C_padic(p) = 3 * c_padic(p)`:** -/
theorem C_padic_unique_global_min :
    ∀ p : ℕ, p.Prime → p ≠ 5 → C_padic 5 < C_padic p := by
  intro p hp hne; unfold C_padic; linarith [c_padic_unique_global_min p hp hne]

/-- **Certified 58.7x Combined Exponent-Factor Compression Theorem:**
Combining the `22.01 * d` Merged-Transpose bipartite fixed-`N` BTN (vs Shunia's `1100 * d`
bound) with M1's deterministic `p = 5` `Z_(5)` contraction gain `sqrt(C_padic 5 / C_padic 2) < 0.852`
yields a certified combined compression factor strictly exceeding `58.6` (in fact `> 58.66`). -/
theorem combined_compression_gt :
    (1100 / 22.01 : ℝ) * Real.sqrt (C_padic 2 / C_padic 5) > 58.6 := by
  have h5_pos : 0 < c_padic 5 := c_padic_five_pos
  have h5_lt : c_padic 5 < 135 / 31 := c_padic_five_lt_frac
  have hratio : C_padic 2 / C_padic 5 = 6 / c_padic 5 := by unfold C_padic; rw [c_padic_two]; ring
  rw [hratio]
  have hgt : (62 / 45 : ℝ) < 6 / c_padic 5 := by rw [div_lt_div_iff₀ (by norm_num) h5_pos]; linarith
  have hsq : (58.6 / (1100 / 22.01) : ℝ) ^ 2 < 62 / 45 := by norm_num
  have hlt_sq : (58.6 / (1100 / 22.01) : ℝ) < Real.sqrt (6 / c_padic 5) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hmul := mul_lt_mul_of_pos_left hlt_sq (by norm_num : (0 : ℝ) < 1100 / 22.01)
  have hsimp : (1100 / 22.01 : ℝ) * (58.6 / (1100 / 22.01)) = 58.6 := by norm_num
  linarith

/-- Deterministic `p = 5` contraction factor `sqrt(C_padic 5 / C_padic 2) < 0.852`
(exact value `0.851823...`, a `> 14.8%` exponent reduction). -/
theorem padic_sqrt_gain_lt : Real.sqrt (C_padic 5 / C_padic 2) < 0.852 := by
  have h5_lt : c_padic 5 < 135 / 31 := c_padic_five_lt_frac
  have hratio : C_padic 5 / C_padic 2 = c_padic 5 / 6 := by unfold C_padic; rw [c_padic_two]; ring
  rw [hratio, Real.sqrt_lt' (by norm_num)]; linarith

end

end FactoringBTN.PadicOptimum
