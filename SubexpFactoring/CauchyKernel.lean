module

public import SubexpFactoring.UnramifiedRing
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cauchy-Kernel Deformation, Valuation Constancy, Lemma D.4, and Unit-Only Lagrange Interpolation

This module formalizes OpenAI [378] Appendix D.4.3 (Cauchy kernel `C(T)` and `W_{xy}(T)`,
Lemma D.4 integrality and `p`-adic content) on the symmetric `eta = 2` grid
`S = {-p^a, ..., p^a - 1}` for EVERY prime `p` (specializing at `p = 2` to OpenAI's exact
`S = {-2^a, ..., 2^a - 1}`), together with unit-only Lagrange interpolation over any
commutative ring (instantiated on `O / (p^P)` via `UnramData.residueLifts`):

1. **Symmetric Grid `S = {-p^a, ..., p^a - 1}` and Exact Level Counts (`card_gridS_dvd_sub`,
   `card_gridS_val_eq`):** For every prime `p` and every `t in S`, `v_p(t - q) <= a` for all
   `q in S \ {t}`, with exact level counts `2*(p - 1)*p^(a - 1 - k)` for `0 <= k < a` and `1`
   for `k = a`, completely independent of `t`.
2. **Constant Derivative Valuation (`intVal_CInt_deriv_eq_sum`, `intVal_CInt_deriv_const`):**
   `v_p(C'(t)) = v_p(C'(0)) = sum_{k=1}^a (2*p^(a - k) - 1)` identically for all `t in S`.
3. **Cauchy Kernel `W_d(T)` and Lemma D.4 (`WPoly_eval_zero`, `WPoly_eval_grid`,
   `WShiftedZLoc_map_eq`, `WShiftedZLoc_offdiag_dvd`):** `W(0) = I`, `W_{xy}(t) = 0` for
   `y - x != t`, `W_{xy}(t + p^(a+1)*z) in Z_(p)[z]` (hence `O[z]`), and when `y - x != t`,
   `p^(a + 1 - v_p(t - (y - x))) | W_{xy}(t + p^(a+1)*z)` in `Z_(p)[z]`.
4. **Unit-Only Lagrange Interpolation over Non-Domains (`eq_lagrangeInterpUnit_of_natDegree_lt`,
   `unramQuot_lagrange_recovery`):** Exact recovery of any polynomial of degree `< |s|` over
   ANY commutative ring `R` (in particular `O / (p^P)`) from evaluations at nodes with
   pairwise unit differences.
-/

@[expose] public section

namespace SubexpFactoring.CauchyKernel

open scoped BigOperators
open Polynomial SubexpFactoring.UnramifiedRing

/-! ### 1. Integer `p`-Adic Valuation via `Nat.factorization` and Grid `S = {-p^a, ..., p^a - 1}` -/

/-- Exact `p`-adic valuation of an integer `n` (`0` at `n = 0`), defined via `Nat.factorization`. -/
def intVal (p : ℕ) (n : ℤ) : ℕ := n.natAbs.factorization p

lemma intVal_neg (p : ℕ) (n : ℤ) : intVal p (-n) = intVal p n := by
  simp [intVal]

lemma intVal_mul {p : ℕ} {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    intVal p (m * n) = intVal p m + intVal p n := by
  unfold intVal
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hm) (Int.natAbs_ne_zero.mpr hn),
    Finsupp.coe_add, Pi.add_apply]

lemma intVal_prod {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    intVal p (∏ i ∈ s, f i) = ∑ i ∈ s, intVal p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [intVal]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intVal_mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma pow_intVal_dvd_int (p : ℕ) (n : ℤ) : ((p : ℤ) ^ intVal p n) ∣ n := by
  have hnat : p ^ intVal p n ∣ n.natAbs := Nat.ordProj_dvd n.natAbs p
  have hint : ((p ^ intVal p n : ℕ) : ℤ) ∣ (n.natAbs : ℤ) := Int.ofNat_dvd.mpr hnat
  exact (Int.dvd_natAbs.mp (by simpa using hint))

lemma pow_dvd_int_iff_le_intVal {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) (k : ℕ) :
    (((p : ℤ) ^ k) ∣ n) ↔ k ≤ intVal p n := by
  have h1 : (((p : ℤ) ^ k) ∣ n) ↔ p ^ k ∣ n.natAbs := by
    rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.ofNat_dvd]
  rw [h1, intVal]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)

lemma intVal_eq_card_dvd {p a : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) (hle : intVal p n ≤ a) :
    intVal p n = ((Finset.Icc 1 a).filter (fun k => ((p : ℤ) ^ k) ∣ n)).card := by
  have hset : (Finset.Icc 1 a).filter (fun k => ((p : ℤ) ^ k) ∣ n) = Finset.Icc 1 (intVal p n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, pow_dvd_int_iff_le_intVal hp hn]
    omega
  rw [hset]
  simp

/-- The symmetric `eta = 2` grid `S = {-p^a, -p^a + 1, ..., p^a - 1}` of size `2 * p^a`. -/
def gridS (p a : ℕ) : Finset ℤ :=
  Finset.Ico (-(p ^ a : ℤ)) (p ^ a : ℤ)

lemma mem_gridS_iff {p a : ℕ} {t : ℤ} :
    t ∈ gridS p a ↔ -(p ^ a : ℤ) ≤ t ∧ t < (p ^ a : ℤ) :=
  Finset.mem_Ico

lemma card_gridS (p a : ℕ) : (gridS p a).card = 2 * p ^ a := by
  unfold gridS
  rw [Int.card_Ico, show (p : ℤ) ^ a - -(p : ℤ) ^ a = ((2 * p ^ a : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

lemma zero_mem_gridS {p : ℕ} (hp : p.Prime) (a : ℕ) : (0 : ℤ) ∈ gridS p a := by
  rw [mem_gridS_iff]
  have hpos : (0 : ℤ) < (p ^ a : ℤ) := by exact_mod_cast pow_pos hp.pos a
  omega

lemma sub_mem_gridS {p a x y : ℕ} (hx : x < p ^ a) (hy : y < p ^ a) :
    (y : ℤ) - (x : ℤ) ∈ gridS p a := by
  rw [mem_gridS_iff]
  have hx' : (x : ℤ) < (p ^ a : ℤ) := by exact_mod_cast hx
  have hy' : (y : ℤ) < (p ^ a : ℤ) := by exact_mod_cast hy
  omega

/-- Every block `Ico b (b + m)` of `m >= 1` consecutive integers contains a unique integer `q`
such that `m | (t - q)`. -/
private lemma card_filter_dvd_sub_block {m : ℕ} (hm : 0 < m) (b t : ℤ) :
    ((Finset.Ico b (b + (m : ℤ))).filter (fun q => (m : ℤ) ∣ (t - q))).card = 1 := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let q0 : ℤ := b + (t - b) % (m : ℤ)
  have hq0_mem : q0 ∈ Finset.Ico b (b + (m : ℤ)) := by
    rw [Finset.mem_Ico]
    have h1 := Int.emod_nonneg (t - b) (ne_of_gt hm_pos)
    have h2 := Int.emod_lt_of_pos (t - b) hm_pos
    omega
  have hq0_dvd : (m : ℤ) ∣ (t - q0) := by
    have hmod := Int.mul_ediv_add_emod (t - b) (m : ℤ)
    refine ⟨(t - b) / (m : ℤ), ?_⟩
    simp only [q0]
    omega
  have hset : (Finset.Ico b (b + (m : ℤ))).filter (fun q => (m : ℤ) ∣ (t - q)) = {q0} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hb1, hb2⟩, ⟨k, hk⟩⟩
      obtain ⟨k0, hk0⟩ := hq0_dvd
      have hdiff : q0 - q = (m : ℤ) * (k - k0) := by linarith
      have hq0_range := Finset.mem_Ico.mp hq0_mem
      have hlt1 : q0 - q < (m : ℤ) := by omega
      have hlt2 : -(m : ℤ) < q0 - q := by omega
      have hk_eq : k - k0 = 0 := by nlinarith
      rw [hk_eq, mul_zero] at hdiff
      omega
    · rintro rfl
      exact ⟨Finset.mem_Ico.mp hq0_mem, hq0_dvd⟩
  rw [hset, Finset.card_singleton]

/-- In `r` consecutive blocks of length `m >= 1`, there are exactly `r` integers `q` with
`m | (t - q)`. -/
lemma card_filter_dvd_sub_Ico {m : ℕ} (hm : 0 < m) (c t : ℤ) (r : ℕ) :
    ((Finset.Ico c (c + ((r * m : ℕ) : ℤ))).filter (fun q => (m : ℤ) ∣ (t - q))).card = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit :
        Finset.Ico c (c + (((r + 1) * m : ℕ) : ℤ)) =
          Finset.Ico c (c + ((r * m : ℕ) : ℤ)) ∪
            Finset.Ico (c + ((r * m : ℕ) : ℤ)) (c + ((r * m : ℕ) : ℤ) + (m : ℤ)) := by
      have hmul : (((r + 1) * m : ℕ) : ℤ) = ((r * m : ℕ) : ℤ) + (m : ℤ) := by push_cast; ring
      rw [hmul]
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint
        (Finset.Ico c (c + ((r * m : ℕ) : ℤ)))
        (Finset.Ico (c + ((r * m : ℕ) : ℤ)) (c + ((r * m : ℕ) : ℤ) + (m : ℤ))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, card_filter_dvd_sub_block hm]

/-- Exact congruence count on `S = {-p^a, ..., p^a - 1}`: for `k <= a` and ANY `t : Z`,
`#{q in S : p^k | (t - q)} = 2 * p^(a - k)`. -/
theorem card_gridS_dvd_sub {p a k : ℕ} (hp : p.Prime) (hk : k ≤ a) (t : ℤ) :
    ((gridS p a).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q))).card = 2 * p ^ (a - k) := by
  have hm : 0 < p ^ k := pow_pos hp.pos k
  have hlen : (-(p ^ a : ℤ)) + (((2 * p ^ (a - k)) * p ^ k : ℕ) : ℤ) = (p ^ a : ℤ) := by
    have hpow : p ^ (a - k) * p ^ k = p ^ a := by rw [← pow_add, Nat.sub_add_cancel hk]
    have hmul : 2 * p ^ (a - k) * p ^ k = 2 * p ^ a := by rw [mul_assoc, hpow]
    rw [hmul]
    push_cast
    ring
  have hset :
      (gridS p a).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q)) =
        (Finset.Ico (-(p ^ a : ℤ)) (-(p ^ a : ℤ) + (((2 * p ^ (a - k)) * p ^ k : ℕ) : ℤ))).filter
          (fun q => (((p ^ k : ℕ) : ℤ) ∣ (t - q))) := by
    rw [hlen]
    ext q
    simp [gridS]
  rw [hset]
  exact card_filter_dvd_sub_Ico hm (-(p ^ a : ℤ)) t (2 * p ^ (a - k))

/-- Exact congruence count on `S \ {t}`: for `k <= a` and ANY `t in S`,
`#{q in S \ {t} : p^k | (t - q)} = 2 * p^(a - k) - 1`. -/
theorem card_gridS_erase_dvd_sub {p a k : ℕ} (hp : p.Prime) (hk : k ≤ a)
    {t : ℤ} (ht : t ∈ gridS p a) :
    (((gridS p a).erase t).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q))).card = 2 * p ^ (a - k) - 1 := by
  have hmem : t ∈ (gridS p a).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q)) :=
    Finset.mem_filter.mpr ⟨ht, by simp⟩
  have heq : ((gridS p a).erase t).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q)) =
      ((gridS p a).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q))).erase t := by
    ext q; simp [and_assoc]
  rw [heq, Finset.card_erase_of_mem hmem, card_gridS_dvd_sub hp hk t]

/-- Every pair of distinct points `t, q in S = {-p^a, ..., p^a - 1}` has `v_p(t - q) <= a`. -/
theorem intVal_sub_le {p a : ℕ} (hp : p.Prime) {t q : ℤ}
    (ht : t ∈ gridS p a) (hq : q ∈ gridS p a) (hne : t ≠ q) :
    intVal p (t - q) ≤ a := by
  by_contra hgt
  have hge : a + 1 ≤ intVal p (t - q) := by omega
  have hdvd : ((p : ℤ) ^ (a + 1)) ∣ (t - q) :=
    (pow_dvd_int_iff_le_intVal hp (sub_ne_zero.mpr hne) (a + 1)).mpr hge
  have hnat_dvd : p ^ (a + 1) ∣ (t - q).natAbs := by
    have := Int.dvd_natAbs.mpr hdvd
    exact Int.ofNat_dvd.mp (by simpa using this)
  have hpos : 0 < (t - q).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle_abs : p ^ (a + 1) ≤ (t - q).natAbs := Nat.le_of_dvd hpos hnat_dvd
  rw [mem_gridS_iff] at ht hq
  have hpa_cast : ((p ^ a : ℕ) : ℤ) = (p : ℤ) ^ a := by push_cast; rfl
  have hlt_abs : (t - q).natAbs < 2 * p ^ a := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have h2pa : 2 * p ^ a ≤ p ^ (a + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right (p ^ a) hp2
  omega

/-- Exact valuation-level counts in `S \ {t}` for EVERY prime `p` and EVERY `t in S`:
- `2 * (p - 1) * p^(a - 1 - k)` points at level `k < a`,
- `1` point at level `k = a`,
- `0` points at level `k > a`. -/
theorem card_gridS_erase_val_eq {p a : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ∈ gridS p a) (k : ℕ) :
    (((gridS p a).erase t).filter (fun q => intVal p (t - q) = k)).card =
      if k < a then 2 * (p - 1) * p ^ (a - 1 - k)
      else if k = a then 1
      else 0 := by
  by_cases hka : k < a
  · simp only [hka, ↓reduceIte]
    have hsub :
        (((gridS p a).erase t).filter (fun q => ((p : ℤ) ^ (k + 1)) ∣ (t - q))) ⊆
          (((gridS p a).erase t).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q))) := by
      intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ k)) hq.2⟩
    have hsdiff :
        (((gridS p a).erase t).filter (fun q => intVal p (t - q) = k)) =
          (((gridS p a).erase t).filter (fun q => ((p : ℤ) ^ k) ∣ (t - q))) \
            (((gridS p a).erase t).filter (fun q => ((p : ℤ) ^ (k + 1)) ∣ (t - q))) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hq⟩, hv⟩
        have hne' : t - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        rw [pow_dvd_int_iff_le_intVal hp hne', pow_dvd_int_iff_le_intVal hp hne']
        exact ⟨⟨⟨hne, hq⟩, by omega⟩, fun h => by omega⟩
      · rintro ⟨⟨⟨hne, hq⟩, hd1⟩, hnd2⟩
        have hne' : t - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        rw [pow_dvd_int_iff_le_intVal hp hne'] at hd1
        have hd2 : ¬ (k + 1 ≤ intVal p (t - q)) := by
          intro hle
          apply hnd2
          exact ⟨⟨hne, hq⟩, (pow_dvd_int_iff_le_intVal hp hne' (k + 1)).mpr hle⟩
        exact ⟨⟨hne, hq⟩, by omega⟩
    rw [hsdiff, Finset.card_sdiff_of_subset hsub,
      card_gridS_erase_dvd_sub hp (le_of_lt hka) ht,
      card_gridS_erase_dvd_sub hp (Nat.succ_le_of_lt hka) ht]
    have hpow : p ^ (a - k) = p * p ^ (a - 1 - k) := by
      rw [← pow_succ', show a - 1 - k + 1 = a - k by omega]
    have hsub_eq : a - (k + 1) = a - 1 - k := by omega
    rw [hpow, hsub_eq]
    have hp1 : 1 ≤ p := hp.one_le
    have hpos : 1 ≤ p ^ (a - 1 - k) := Nat.one_le_pow _ _ hp.pos
    have hmul : 2 * (p - 1) * p ^ (a - 1 - k) + 2 * p ^ (a - 1 - k) = 2 * (p * p ^ (a - 1 - k)) := by
      have : p - 1 + 1 = p := by omega
      calc 2 * (p - 1) * p ^ (a - 1 - k) + 2 * p ^ (a - 1 - k)
          = 2 * ((p - 1) + 1) * p ^ (a - 1 - k) := by ring
        _ = 2 * p * p ^ (a - 1 - k) := by rw [this]
        _ = 2 * (p * p ^ (a - 1 - k)) := by ring
    omega
  · by_cases hkeq : k = a
    · subst k
      simp only [lt_irrefl, ↓reduceIte]
      have heq :
          (((gridS p a).erase t).filter (fun q => intVal p (t - q) = a)) =
            (((gridS p a).erase t).filter (fun q => ((p : ℤ) ^ a) ∣ (t - q))) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hq⟩, hv⟩
          exact ⟨⟨hne, hq⟩, (pow_dvd_int_iff_le_intVal hp (sub_ne_zero.mpr (Ne.symm hne)) a).mpr (by omega)⟩
        · rintro ⟨⟨hne, hq⟩, hdvd⟩
          have hge := (pow_dvd_int_iff_le_intVal hp (sub_ne_zero.mpr (Ne.symm hne)) a).mp hdvd
          have hle := intVal_sub_le hp ht hq (Ne.symm hne)
          exact ⟨⟨hne, hq⟩, by omega⟩
      rw [heq, card_gridS_erase_dvd_sub hp le_rfl ht]
      simp
    · simp only [hka, hkeq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q hq
      have hne : t ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
      have hqS : q ∈ gridS p a := (Finset.mem_erase.mp hq).2
      have hle := intVal_sub_le hp ht hqS hne
      omega

/-! ### 2. Cauchy Polynomial `C(T)` and Constant Derivative Valuation `v_p(C'(t)) = v_p(C'(0))` -/

/-- Integer Cauchy polynomial `C(X) = prod_{q in S} (X - q)` on `S = {-p^a, ..., p^a - 1}`. -/
noncomputable def CInt (p a : ℕ) : ℤ[X] :=
  ∏ q ∈ gridS p a, (X - C q)

/-- Rational Cauchy polynomial `C(X) in Q[X]`. -/
noncomputable def CRat (p a : ℕ) : ℚ[X] :=
  ∏ q ∈ gridS p a, (X - C (q : ℚ))

lemma CInt_map_rat (p a : ℕ) : (CInt p a).map (Int.castRingHom ℚ) = CRat p a := by
  unfold CInt CRat
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl (fun q _ => by simp)

/-- Derivative evaluation formula: `C'(t) = prod_{q in S \ {t}} (t - q)` for every `t in S`. -/
theorem CInt_deriv_eval (p a : ℕ) {t : ℤ} (ht : t ∈ gridS p a) :
    (CInt p a).derivative.eval t = ∏ q ∈ (gridS p a).erase t, (t - q) := by
  unfold CInt
  rw [← Finset.mul_prod_erase (gridS p a) (fun q => X - C q) ht, derivative_mul,
    derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, eval_prod]
  refine Finset.prod_congr rfl (fun q _ => by simp)

lemma CInt_deriv_eval_ne_zero (p a : ℕ) {t : ℤ} (ht : t ∈ gridS p a) :
    (CInt p a).derivative.eval t ≠ 0 := by
  rw [CInt_deriv_eval p a ht]
  exact Finset.prod_ne_zero_iff.mpr (fun q hq => sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hq).1))

/-- **Exact Derivative Valuation Formula:** For EVERY prime `p`, EVERY `a : N`, and EVERY `t in S`,
`v_p(C'(t)) = sum_{k=1}^a (2 * p^(a - k) - 1)`. -/
theorem intVal_CInt_deriv_eq_sum {p a : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ∈ gridS p a) :
    intVal p ((CInt p a).derivative.eval t) = ∑ k ∈ Finset.Icc 1 a, (2 * p ^ (a - k) - 1) := by
  rw [CInt_deriv_eval p a ht]
  rw [intVal_prod _ _ (fun q hq => sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hq).1))]
  have hrew : ∀ q ∈ (gridS p a).erase t,
      intVal p (t - q) = ∑ k ∈ Finset.Icc 1 a, if ((p : ℤ) ^ k) ∣ (t - q) then 1 else 0 := by
    intro q hq
    have hne : t ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
    have hqS : q ∈ gridS p a := (Finset.mem_erase.mp hq).2
    rw [intVal_eq_card_dvd hp (sub_ne_zero.mpr hne) (intVal_sub_le hp ht hqS hne),
      Finset.card_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  rw [← Finset.card_filter, card_gridS_erase_dvd_sub hp hk.2 ht]

/-- **Valuation Constancy Theorem (`v_p(C'(t)) = v_p(C'(0))`):**
On both standard `p = 2` grids `{-2^a, ..., 2^a - 1}` and odd-prime `eta = 2` grids
`{-p^a, ..., p^a - 1}`, `v_p(C'(t)) = v_p(C'(0))` identically for ALL `t in S`. -/
theorem intVal_CInt_deriv_const {p a : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ∈ gridS p a) :
    intVal p ((CInt p a).derivative.eval t) = intVal p ((CInt p a).derivative.eval 0) := by
  rw [intVal_CInt_deriv_eq_sum hp ht, intVal_CInt_deriv_eq_sum hp (zero_mem_gridS hp a)]

/-! ### 3. Cauchy Kernel `W_d(T)` and OpenAI `[378]` Lemma D.4 -/

/-- Cauchy kernel polynomial `W_d(T) = C(T) / (C'(0) * (T - d))` in `Q[X]` (for `d = y - x in S`). -/
noncomputable def WPoly (p a : ℕ) (d : ℤ) : ℚ[X] :=
  C ((((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ)⁻¹) * ∏ q ∈ (gridS p a).erase d, (X - C (q : ℚ))

theorem WPoly_mul_linear (p a : ℕ) {d : ℤ} (hd : d ∈ gridS p a) :
    (X - C (d : ℚ)) * WPoly p a d =
      C ((((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ)⁻¹) * CRat p a := by
  unfold WPoly CRat
  calc (X - C (d : ℚ)) * (C ((((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ)⁻¹) *
          ∏ q ∈ (gridS p a).erase d, (X - C (q : ℚ)))
      = C ((((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ)⁻¹) *
          ((X - C (d : ℚ)) * ∏ q ∈ (gridS p a).erase d, (X - C (q : ℚ))) := by ring
    _ = C ((((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ)⁻¹) * ∏ q ∈ gridS p a, (X - C (q : ℚ)) := by
          rw [Finset.mul_prod_erase (gridS p a) (fun q => X - C (q : ℚ)) hd]

theorem WPoly_natDegree {p a : ℕ} (hp : p.Prime) {d : ℤ} (hd : d ∈ gridS p a) :
    (WPoly p a d).natDegree = 2 * p ^ a - 1 := by
  unfold WPoly
  have hc0 : ((((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Int.cast_ne_zero.mpr (CInt_deriv_eval_ne_zero p a (zero_mem_gridS hp a)))
  rw [natDegree_C_mul hc0, Polynomial.natDegree_prod_of_monic _ _ (fun q _ => Polynomial.monic_X_sub_C _)]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp [Finset.card_erase_of_mem hd, card_gridS]

/-- Identity at `T = 0`: `W_{xy}(0) = 1` if `x = y` (`d = 0`), and `0` if `x != y` (`d != 0`). -/
theorem WPoly_eval_zero {p a : ℕ} (hp : p.Prime) {d : ℤ} (hd : d ∈ gridS p a) :
    (WPoly p a d).eval 0 = if d = 0 then 1 else 0 := by
  unfold WPoly
  rw [eval_mul, eval_C, eval_prod]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte]
    have hprod : ∏ q ∈ (gridS p a).erase 0, (X - C (q : ℚ)).eval 0 =
        (((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ) := by
      rw [CInt_deriv_eval p a (zero_mem_gridS hp a)]
      push_cast
      refine Finset.prod_congr rfl (fun q _ => by simp)
    rw [hprod]
    exact inv_mul_cancel₀ (Int.cast_ne_zero.mpr (CInt_deriv_eval_ne_zero p a (zero_mem_gridS hp a)))
  · simp only [hd0, ↓reduceIte]
    have h0_mem : (0 : ℤ) ∈ (gridS p a).erase d :=
      Finset.mem_erase.mpr ⟨Ne.symm hd0, zero_mem_gridS hp a⟩
    have hprod0 : ∏ q ∈ (gridS p a).erase d, (X - C (q : ℚ)).eval 0 = 0 :=
      Finset.prod_eq_zero h0_mem (by simp)
    rw [hprod0, mul_zero]

/-- Locality at grid nodes `t in S`: `W_d(t) = 0` whenever `d != t`, and `C'(t)/C'(0)` if `d = t`. -/
theorem WPoly_eval_grid {p a : ℕ} {t d : ℤ} (ht : t ∈ gridS p a) :
    (WPoly p a d).eval (t : ℚ) =
      if d = t then (((CInt p a).derivative.eval t : ℤ) : ℚ) / (((CInt p a).derivative.eval (0 : ℤ) : ℤ) : ℚ)
      else 0 := by
  unfold WPoly
  rw [eval_mul, eval_C, eval_prod]
  by_cases hdt : d = t
  · subst hdt
    simp only [↓reduceIte]
    have hprod : ∏ q ∈ (gridS p a).erase d, (X - C (q : ℚ)).eval (d : ℚ) =
        (((CInt p a).derivative.eval d : ℤ) : ℚ) := by
      rw [CInt_deriv_eval p a ht]
      push_cast
      refine Finset.prod_congr rfl (fun q _ => by simp)
    rw [hprod, inv_mul_eq_div]
  · simp only [hdt, ↓reduceIte]
    have ht_mem : t ∈ (gridS p a).erase d := Finset.mem_erase.mpr ⟨Ne.symm hdt, ht⟩
    have hprod0 : ∏ q ∈ (gridS p a).erase d, (X - C (q : ℚ)).eval (t : ℚ) = 0 :=
      Finset.prod_eq_zero ht_mem (by simp)
    rw [hprod0, mul_zero]

/-- Shifted Cauchy kernel `W_d(t + p^(a+1) * z)` in `Q[z]`. -/
noncomputable def WShifted (p a : ℕ) (t d : ℤ) : ℚ[X] :=
  (WPoly p a d).comp (C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X)

/-- Helper: the `p`-free part of `C'(0)` is a unit in `Z_(p)`. -/
lemma cderiv0_unit_inv_mem_ZLoc (p a : ℕ) [hp : Fact p.Prime] :
    ((((CInt p a).derivative.eval (0 : ℤ) / (p : ℤ) ^ intVal p ((CInt p a).derivative.eval (0 : ℤ)) : ℤ) : ℚ)⁻¹) ∈ ZLoc p := by
  set c0 : ℤ := (CInt p a).derivative.eval (0 : ℤ)
  set v0 : ℕ := intVal p c0
  have hc0_ne : c0 ≠ 0 := CInt_deriv_eval_ne_zero p a (zero_mem_gridS hp.out a)
  have hdvd : ((p : ℤ) ^ v0) ∣ c0 := pow_intVal_dvd_int p c0
  set u0 : ℤ := c0 / (p : ℤ) ^ v0
  have hu0_mul : (p : ℤ) ^ v0 * u0 = c0 := Int.mul_ediv_cancel' hdvd
  have hu0_not : ¬ ((p : ℤ) ∣ u0) := by
    rintro ⟨w, hw⟩
    have hdvd1 : ((p : ℤ) ^ (v0 + 1)) ∣ c0 := by
      refine ⟨w, ?_⟩
      calc c0 = (p : ℤ) ^ v0 * u0 := hu0_mul.symm
        _ = (p : ℤ) ^ v0 * ((p : ℤ) * w) := by rw [hw]
        _ = (p : ℤ) ^ (v0 + 1) * w := by rw [pow_succ]; ring
    have hle := (pow_dvd_int_iff_le_intVal hp.out hc0_ne (v0 + 1)).mp hdvd1
    omega
  have hu0_zloc : ¬ ((p : ZLoc p) ∣ (u0 : ZLoc p)) := by
    intro h
    have h1 : ((p : ZLoc p) ^ 1 ∣ (u0 : ZLoc p)) := by simpa using h
    have h2 := (ZLoc.pow_dvd_iff p 1 (u0 : ZLoc p)).mp h1
    exact hu0_not (by simpa using h2)
  have hunit := ZLoc.isUnit_of_not_dvd p hu0_zloc
  obtain ⟨invu, hinvu⟩ := isUnit_iff_exists_inv.mp hunit
  have hinv_eq : (u0 : ℚ)⁻¹ = invu.1 := by
    have hu0_ne : (u0 : ℚ) ≠ 0 := by
      intro h0
      have : u0 = 0 := by exact_mod_cast h0
      exact hu0_not (by rw [this]; exact dvd_zero _)
    have hmul : (u0 : ℚ) * invu.1 = 1 := by
      have := congrArg Subtype.val hinvu
      simpa using this
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  change (u0 : ℚ)⁻¹ ∈ ZLoc p
  rw [hinv_eq]
  exact invu.2

/-- Explicit `Z_(p)[z]` lift of `W_d(t + p^(a+1) * z)` with every `p`-power pre-cancelled
(implementing OpenAI [378] Lemma D.4 directly in `(ZLoc p)[X]`). -/
noncomputable def WShiftedZLoc (p a : ℕ) [hp : Fact p.Prime] (t d : ℤ) : (ZLoc p)[X] :=
  let u0Inv : ZLoc p :=
    ⟨((((CInt p a).derivative.eval (0 : ℤ) / (p : ℤ) ^ intVal p ((CInt p a).derivative.eval (0 : ℤ)) : ℤ) : ℚ)⁻¹),
      cderiv0_unit_inv_mem_ZLoc p a⟩
  if d = t then
    C u0Inv *
      ∏ q ∈ (gridS p a).erase t,
        (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ZLoc p) +
          C ((p : ZLoc p) ^ (a + 1 - intVal p (t - q))) * X)
  else
    C u0Inv * C ((p : ZLoc p) ^ (a + 1 - intVal p (t - d))) * X *
      ∏ q ∈ ((gridS p a).erase d).erase t,
        (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ZLoc p) +
          C ((p : ZLoc p) ^ (a + 1 - intVal p (t - q))) * X)

/-- **OpenAI [378] Lemma D.4 (Integrality over `Z_(p)[z]`):**
For EVERY prime `p`, EVERY `a : N`, and EVERY `t, d in S = {-p^a, ..., p^a - 1}`,
`W_d(t + p^(a+1) * z)` has ALL coefficients in `Z_(p)` and equals `WShiftedZLoc p a t d`. -/
theorem WShiftedZLoc_map_eq (p a : ℕ) [hp : Fact p.Prime] {t d : ℤ}
    (ht : t ∈ gridS p a) (hd : d ∈ gridS p a) :
    (WShiftedZLoc p a t d).map (ZLoc p).subtype = WShifted p a t d := by
  set c0 := (CInt p a).derivative.eval 0
  set v0 := intVal p c0
  have hc0_ne : c0 ≠ 0 := CInt_deriv_eval_ne_zero p a (zero_mem_gridS hp.out a)
  have hv0_eq : v0 = ∑ q ∈ (gridS p a).erase t, intVal p (t - q) := by
    rw [show v0 = intVal p ((CInt p a).derivative.eval t) from (intVal_CInt_deriv_const hp.out ht).symm,
      CInt_deriv_eval p a ht,
      intVal_prod _ _ (fun q hq => sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hq).1))]
  have hc0_factor : (c0 : ℚ) = ((p : ℚ) ^ v0) * ((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ) := by
    have h1 : (p : ℤ) ^ v0 * (c0 / (p : ℤ) ^ v0) = c0 := Int.mul_ediv_cancel' (pow_intVal_dvd_int p c0)
    have h2 : (((p : ℤ) ^ v0 * (c0 / (p : ℤ) ^ v0) : ℤ) : ℚ) = (c0 : ℚ) := by exact_mod_cast h1
    rw [← h2]; push_cast; ring
  have hfac : ∀ q ∈ (gridS p a).erase t,
      (C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (q : ℚ)) =
        C ((p : ℚ) ^ intVal p (t - q)) *
          (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ℚ) +
            C ((p : ℚ) ^ (a + 1 - intVal p (t - q))) * X) := by
    intro q hq
    have hne : t ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
    have hqS : q ∈ gridS p a := (Finset.mem_erase.mp hq).2
    have hle : intVal p (t - q) ≤ a := intVal_sub_le hp.out ht hqS hne
    have hdiv : (p : ℤ) ^ intVal p (t - q) * ((t - q) / (p : ℤ) ^ intVal p (t - q)) = t - q :=
      Int.mul_ediv_cancel' (pow_intVal_dvd_int p (t - q))
    have hdiv_q : (p : ℚ) ^ intVal p (t - q) * (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ℚ) =
        (t : ℚ) - (q : ℚ) := by
      have : (((p : ℤ) ^ intVal p (t - q) * ((t - q) / (p : ℤ) ^ intVal p (t - q)) : ℤ) : ℚ) =
          ((t - q : ℤ) : ℚ) := by exact_mod_cast hdiv
      push_cast at this; exact this
    have hpow : (p : ℚ) ^ intVal p (t - q) * (p : ℚ) ^ (a + 1 - intVal p (t - q)) =
        ((p ^ (a + 1) : ℕ) : ℚ) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega), Nat.cast_pow]
    calc C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (q : ℚ)
        = C ((t : ℚ) - (q : ℚ)) + C ((p ^ (a + 1) : ℕ) : ℚ) * X := by
            rw [map_sub]; ring
      _ = C ((p : ℚ) ^ intVal p (t - q) * (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ℚ)) +
            C ((p : ℚ) ^ intVal p (t - q) * (p : ℚ) ^ (a + 1 - intVal p (t - q))) * X := by
            rw [hdiv_q, hpow]
      _ = C ((p : ℚ) ^ intVal p (t - q)) *
            (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ℚ) +
              C ((p : ℚ) ^ (a + 1 - intVal p (t - q))) * X) := by
            rw [map_mul, map_mul]; ring
  have hcomp_prod :
      WShifted p a t d =
        C ((c0 : ℚ)⁻¹) *
          ∏ q ∈ (gridS p a).erase d, (C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (q : ℚ)) := by
    unfold WShifted WPoly
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl (fun q _ => by rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp])
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hcomp_prod]
  unfold WShiftedZLoc
  by_cases hdt : d = t
  · subst hdt
    simp only [↓reduceIte]
    have hlhs :
        (C (⟨(((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹), cderiv0_unit_inv_mem_ZLoc p a⟩ : ZLoc p) *
          ∏ q ∈ (gridS p a).erase d,
            (C (((d - q) / (p : ℤ) ^ intVal p (d - q) : ℤ) : ZLoc p) +
              C ((p : ZLoc p) ^ (a + 1 - intVal p (d - q))) * X)).map (ZLoc p).subtype =
        C (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) *
          ∏ q ∈ (gridS p a).erase d,
            (C (((d - q) / (p : ℤ) ^ intVal p (d - q) : ℤ) : ℚ) +
              C ((p : ℚ) ^ (a + 1 - intVal p (d - q))) * X) := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      congr 1
      refine Finset.prod_congr rfl (fun q _ => ?_)
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X, map_intCast, map_pow, map_natCast]
    rw [hlhs]
    have hprod_eq :
        ∏ q ∈ (gridS p a).erase d, (C (d : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (q : ℚ)) =
          C ((p : ℚ) ^ v0) *
            ∏ q ∈ (gridS p a).erase d,
              (C (((d - q) / (p : ℤ) ^ intVal p (d - q) : ℤ) : ℚ) +
                C ((p : ℚ) ^ (a + 1 - intVal p (d - q))) * X) := by
      rw [Finset.prod_congr rfl (fun q hq => hfac q hq), Finset.prod_mul_distrib]
      congr 1
      rw [← map_prod, Finset.prod_pow_eq_pow_sum, ← hv0_eq]
    rw [hprod_eq, ← mul_assoc, ← map_mul, hc0_factor, mul_inv, mul_comm ((p : ℚ) ^ v0)⁻¹ _,
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero v0 hp_ne), mul_one]
  · simp only [hdt, ↓reduceIte]
    have hlhs :
        (C (⟨(((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹), cderiv0_unit_inv_mem_ZLoc p a⟩ : ZLoc p) *
          C ((p : ZLoc p) ^ (a + 1 - intVal p (t - d))) * X *
          ∏ q ∈ ((gridS p a).erase d).erase t,
            (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ZLoc p) +
              C ((p : ZLoc p) ^ (a + 1 - intVal p (t - q))) * X)).map (ZLoc p).subtype =
        C (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * C ((p : ℚ) ^ (a + 1 - intVal p (t - d))) * X *
          ∏ q ∈ ((gridS p a).erase d).erase t,
            (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ℚ) +
              C ((p : ℚ) ^ (a + 1 - intVal p (t - q))) * X) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_prod, map_pow, map_natCast]
      congr 1
      refine Finset.prod_congr rfl (fun q _ => ?_)
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X, map_intCast, map_pow, map_natCast]
    rw [hlhs]
    have ht_mem : t ∈ (gridS p a).erase d := Finset.mem_erase.mpr ⟨Ne.symm hdt, ht⟩
    have hsplit :
        ∏ q ∈ (gridS p a).erase d, (C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (q : ℚ)) =
          (C ((p ^ (a + 1) : ℕ) : ℚ) * X) *
            ∏ q ∈ ((gridS p a).erase d).erase t,
              (C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (q : ℚ)) := by
      rw [← Finset.mul_prod_erase ((gridS p a).erase d) _ ht_mem]
      congr 1
      ring
    have hsum_rem :
        (∑ q ∈ ((gridS p a).erase d).erase t, intVal p (t - q)) + intVal p (t - d) = v0 := by
      have hd_mem : d ∈ (gridS p a).erase t := Finset.mem_erase.mpr ⟨hdt, hd⟩
      have heq_set : ((gridS p a).erase d).erase t = ((gridS p a).erase t).erase d :=
        Finset.erase_right_comm
      rw [hv0_eq, heq_set, Finset.sum_erase_add _ _ hd_mem]
    have hle_td : intVal p (t - d) ≤ a := intVal_sub_le hp.out ht hd (Ne.symm hdt)
    have hprod_rem :
        ∏ q ∈ ((gridS p a).erase d).erase t,
            (C (t : ℚ) + C ((p ^ (a + 1) : ℕ) : ℚ) * X - C (q : ℚ)) =
          C ((p : ℚ) ^ (∑ q ∈ ((gridS p a).erase d).erase t, intVal p (t - q))) *
            ∏ q ∈ ((gridS p a).erase d).erase t,
              (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ℚ) +
                C ((p : ℚ) ^ (a + 1 - intVal p (t - q))) * X) := by
      have hsub_mem : ∀ q ∈ ((gridS p a).erase d).erase t, q ∈ (gridS p a).erase t := by
        intro q hq
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2⟩
      rw [Finset.prod_congr rfl (fun q hq => hfac q (hsub_mem q hq)), Finset.prod_mul_distrib]
      congr 1
      rw [← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hsplit, hprod_rem]
    set S_rem := ∑ q ∈ ((gridS p a).erase d).erase t, intVal p (t - q)
    have hcoeff_eq :
        ((c0 : ℚ)⁻¹) * ((p ^ (a + 1) : ℕ) : ℚ) * (p : ℚ) ^ S_rem =
          (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * (p : ℚ) ^ (a + 1 - intVal p (t - d)) := by
      rw [hc0_factor, mul_inv, Nat.cast_pow]
      have hpow_comb : (p : ℚ) ^ (a + 1) * (p : ℚ) ^ S_rem =
          (p : ℚ) ^ v0 * (p : ℚ) ^ (a + 1 - intVal p (t - d)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hv0_ne : (p : ℚ) ^ v0 ≠ 0 := pow_ne_zero v0 hp_ne
      calc ((p : ℚ) ^ v0)⁻¹ * (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * (p : ℚ) ^ (a + 1) * (p : ℚ) ^ S_rem
          = (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * (((p : ℚ) ^ v0)⁻¹ * ((p : ℚ) ^ (a + 1) * (p : ℚ) ^ S_rem)) := by
              ring
        _ = (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * (((p : ℚ) ^ v0)⁻¹ * ((p : ℚ) ^ v0 * (p : ℚ) ^ (a + 1 - intVal p (t - d)))) := by
              rw [hpow_comb]
        _ = (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * (p : ℚ) ^ (a + 1 - intVal p (t - d)) := by
              rw [← mul_assoc ((p : ℚ) ^ v0)⁻¹, inv_mul_cancel₀ hv0_ne, one_mul]
    set P_rem := ∏ q ∈ ((gridS p a).erase d).erase t,
      (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ℚ) +
        C ((p : ℚ) ^ (a + 1 - intVal p (t - q))) * X)
    change C (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * C ((p : ℚ) ^ (a + 1 - intVal p (t - d))) * X * P_rem =
      C ((c0 : ℚ)⁻¹) * (C ((p ^ (a + 1) : ℕ) : ℚ) * X * (C ((p : ℚ) ^ S_rem) * P_rem))
    calc C (((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * C ((p : ℚ) ^ (a + 1 - intVal p (t - d))) * X * P_rem
        = C ((((c0 / (p : ℤ) ^ v0 : ℤ) : ℚ)⁻¹) * (p : ℚ) ^ (a + 1 - intVal p (t - d))) * X * P_rem := by
            rw [map_mul]
      _ = C (((c0 : ℚ)⁻¹) * ((p ^ (a + 1) : ℕ) : ℚ) * (p : ℚ) ^ S_rem) * X * P_rem := by
            rw [hcoeff_eq]
      _ = C ((c0 : ℚ)⁻¹) * (C ((p ^ (a + 1) : ℕ) : ℚ) * X * (C ((p : ℚ) ^ S_rem) * P_rem)) := by
            rw [map_mul, map_mul]; ring

/-- **OpenAI [378] Lemma D.4 (Off-Diagonal `p`-Adic Divisibility):**
Whenever `d != t`, `p^(a + 1 - v_p(t - d))` divides `WShiftedZLoc p a t d` in `Z_(p)[z]`. -/
theorem WShiftedZLoc_offdiag_dvd (p a : ℕ) [hp : Fact p.Prime] {t d : ℤ} (hdt : d ≠ t) :
    (C (p : ZLoc p)) ^ (a + 1 - intVal p (t - d)) ∣ WShiftedZLoc p a t d := by
  unfold WShiftedZLoc
  simp only [hdt, ↓reduceIte, ← map_pow]
  refine ⟨C ⟨_, cderiv0_unit_inv_mem_ZLoc p a⟩ * X *
    ∏ q ∈ ((gridS p a).erase d).erase t,
      (C (((t - q) / (p : ℤ) ^ intVal p (t - q) : ℤ) : ZLoc p) +
        C ((p : ZLoc p) ^ (a + 1 - intVal p (t - q))) * X), ?_⟩
  ring

/-- Corollary: for `d != t` in `S`, `p` divides `WShiftedZLoc p a t d` in `Z_(p)[z]`. -/
theorem WShiftedZLoc_offdiag_p_dvd (p a : ℕ) [hp : Fact p.Prime] {t d : ℤ}
    (ht : t ∈ gridS p a) (hd : d ∈ gridS p a) (hdt : d ≠ t) :
    C (p : ZLoc p) ∣ WShiftedZLoc p a t d := by
  have hle : intVal p (t - d) ≤ a := intVal_sub_le hp.out ht hd (Ne.symm hdt)
  have h1 : 1 ≤ a + 1 - intVal p (t - d) := by omega
  exact dvd_trans (dvd_pow_self _ (by omega)) (WShiftedZLoc_offdiag_dvd p a hdt)

/-- Lift of `WShiftedZLoc` to `O[z]` (`UnramDVR[X]`). -/
noncomputable def WShiftedDVR {p : ℕ} [Fact p.Prime] (D : UnramData p) (a : ℕ) (t d : ℤ) :
    D.UnramDVR[X] :=
  (WShiftedZLoc p a t d).map (AdjoinRoot.of D.fZLoc)

/-- Reduction of `WShiftedZLoc` to `(O / p^P)[z]` (`UnramQuot P [X]`). -/
noncomputable def WShiftedQuot {p : ℕ} [Fact p.Prime] (D : UnramData p) (a P : ℕ) (t d : ℤ) :
    (D.UnramQuot P)[X] :=
  (WShiftedDVR D a t d).map (D.dvrToQuot P)

theorem WShiftedDVR_offdiag_dvd {p : ℕ} [hp : Fact p.Prime] (D : UnramData p) (a : ℕ)
    {t d : ℤ} (hdt : d ≠ t) :
    (C (p : D.UnramDVR)) ^ (a + 1 - intVal p (t - d)) ∣ WShiftedDVR D a t d := by
  obtain ⟨Q, hQ⟩ := WShiftedZLoc_offdiag_dvd p a hdt
  refine ⟨Q.map (AdjoinRoot.of D.fZLoc), ?_⟩
  unfold WShiftedDVR
  rw [hQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_natCast]

/-! ### 4. Unit-Only Lagrange Interpolation over Any Commutative Ring (including `O / (p^P)`) -/

section UnitLagrange

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Unit-only Lagrange basis polynomial `L_i(X)` for nodes `x : ι -> R` with pairwise unit
differences on `s : Finset ι`. Works over ANY commutative ring (no field or domain needed). -/
noncomputable def lagrangeBasisUnit (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) (i : ι) : R[X] :=
  if hi : i ∈ s then
    ∏ j ∈ s.erase i,
      C (if hij : j ∈ s.erase i then
          (((hunit i hi j (Finset.mem_erase.mp hij).2 (Ne.symm (Finset.mem_erase.mp hij).1)).unit⁻¹ : Rˣ) : R)
        else (0 : R)) * (X - C (x j))
  else 0

/-- Unit-only Lagrange interpolant `sum_{i in s} v_i * L_i(X)`. -/
noncomputable def lagrangeInterpUnit (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) (v : ι → R) : R[X] :=
  ∑ i ∈ s, C (v i) * lagrangeBasisUnit s x hunit i

lemma lagrangeBasisUnit_eval_self (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) {i : ι} (hi : i ∈ s) :
    (lagrangeBasisUnit s x hunit i).eval (x i) = 1 := by
  unfold lagrangeBasisUnit
  simp only [hi, ↓reduceDIte, eval_prod]
  refine Finset.prod_eq_one (fun j hj => ?_)
  rw [eval_mul, eval_C, dite_eq_left hj, eval_sub, eval_X, eval_C]
  set u := (hunit i hi j (Finset.mem_erase.mp hj).2 (Ne.symm (Finset.mem_erase.mp hj).1)).unit
  have hu : (u : R) = x i - x j :=
    (hunit i hi j (Finset.mem_erase.mp hj).2 (Ne.symm (Finset.mem_erase.mp hj).1)).unit_spec
  rw [← hu, Units.inv_mul]

lemma lagrangeBasisUnit_eval_ne (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) {i k : ι}
    (hi : i ∈ s) (hk : k ∈ s) (hik : k ≠ i) :
    (lagrangeBasisUnit s x hunit i).eval (x k) = 0 := by
  unfold lagrangeBasisUnit
  simp only [hi, ↓reduceDIte, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, hk⟩) ?_
  simp

theorem lagrangeInterpUnit_eval (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) (v : ι → R) {k : ι} (hk : k ∈ s) :
    (lagrangeInterpUnit s x hunit v).eval (x k) = v k := by
  unfold lagrangeInterpUnit
  change evalRingHom (x k) (∑ i ∈ s, C (v i) * lagrangeBasisUnit s x hunit i) = v k
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · change (C (v k) * lagrangeBasisUnit s x hunit k).eval (x k) = v k
    rw [eval_mul, eval_C, lagrangeBasisUnit_eval_self s x hunit hk, mul_one]
  · intro i hi hik
    change (C (v i) * lagrangeBasisUnit s x hunit i).eval (x k) = 0
    rw [eval_mul, eval_C, lagrangeBasisUnit_eval_ne s x hunit hi hk (Ne.symm hik), mul_zero]
  · intro hnot; exact absurd hk hnot

lemma lagrangeBasisUnit_natDegree_le (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) {i : ι} (hi : i ∈ s) :
    (lagrangeBasisUnit s x hunit i).natDegree ≤ s.card - 1 := by
  unfold lagrangeBasisUnit
  simp only [hi, ↓reduceDIte]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ s.erase i,
          (C (if hij : j ∈ s.erase i then
              (((hunit i hi j (Finset.mem_erase.mp hij).2 (Ne.symm (Finset.mem_erase.mp hij).1)).unit⁻¹ : Rˣ) : R)
            else (0 : R)) * (X - C (x j))).natDegree
      ≤ ∑ _j ∈ s.erase i, 1 := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
    _ = (s.erase i).card := by simp
    _ = s.card - 1 := Finset.card_erase_of_mem hi

theorem lagrangeInterpUnit_natDegree_le (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) (v : ι → R) :
    (lagrangeInterpUnit s x hunit v).natDegree ≤ s.card - 1 := by
  unfold lagrangeInterpUnit
  refine (Polynomial.natDegree_sum_le s _).trans ?_
  refine Finset.sup_le (fun i hi => ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (lagrangeBasisUnit_natDegree_le s x hunit hi)

/-- Over ANY commutative ring `R`, if `P : R[X]` vanishes at all nodes `x i` (`i in s`) with
pairwise unit differences, then the monic nodal polynomial `prod_{i in s} (X - x i)` divides `P`. -/
theorem prod_X_sub_C_dvd_of_eval_eq_zero (s : Finset ι) (x : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    (P : R[X]) (heval : ∀ i ∈ s, P.eval (x i) = 0) :
    (∏ i ∈ s, (X - C (x i))) ∣ P := by
  induction s using Finset.induction generalizing P with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hPa : P.eval (x a) = 0 := heval a (Finset.mem_insert_self a s)
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hPa
    have hQ_eval : ∀ i ∈ s, Q.eval (x i) = 0 := by
      intro i hi
      have hPi : P.eval (x i) = 0 := heval i (Finset.mem_insert_of_mem hi)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hPi
      have hu : IsUnit (x i - x a) :=
        hunit i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s)
          (fun heq => ha (heq ▸ hi))
      exact hu.mul_right_eq_zero.mp hPi
    have hunit_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j) :=
      fun i hi j hj hij =>
        hunit i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨T, hT⟩ := ih hunit_s Q hQ_eval
    refine ⟨T, ?_⟩
    rw [hQ, hT]
    ring

/-- **Uniqueness of Unit-Only Lagrange Interpolation over Any Commutative Ring `R`:**
If `P : R[X]` has `P.natDegree < s.card` (with `s.Nonempty`), then `P` equals its unit-only
Lagrange interpolant on `s` (works directly over `O / (p^P)`, with ZERO integral-domain hypothesis!). -/
theorem eq_lagrangeInterpUnit_of_natDegree_lt [Nontrivial R] (s : Finset ι) (hs : s.Nonempty)
    (x : ι → R) (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    (P : R[X]) (hdeg : P.natDegree < s.card) :
    P = lagrangeInterpUnit s x hunit (fun i => P.eval (x i)) := by
  let Q := P - lagrangeInterpUnit s x hunit (fun i => P.eval (x i))
  have hQ_eval : ∀ i ∈ s, Q.eval (x i) = 0 := by
    intro i hi
    simp only [Q, eval_sub, lagrangeInterpUnit_eval s x hunit _ hi, sub_self]
  obtain ⟨T, hT⟩ := prod_X_sub_C_dvd_of_eval_eq_zero s x hunit Q hQ_eval
  have hQ_zero : Q = 0 := by
    by_contra hQne
    have hTne : T ≠ 0 := by intro h0; subst h0; simp at hT; exact hQne hT
    have hmon : (∏ i ∈ s, (X - C (x i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
    have hdeg_prod : (∏ i ∈ s, (X - C (x i))).natDegree = s.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdeg_ge : s.card ≤ Q.natDegree := by
      rw [hT, hmon.natDegree_mul' hTne, hdeg_prod]
      omega
    have hdeg_lt : Q.natDegree < s.card := by
      have h1 : (lagrangeInterpUnit s x hunit (fun i => P.eval (x i))).natDegree < s.card := by
        have hle := lagrangeInterpUnit_natDegree_le s x hunit (fun i => P.eval (x i))
        have hpos : 0 < s.card := hs.card_pos
        omega
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdeg h1)
    omega
  exact sub_eq_zero.mp hQ_zero

end UnitLagrange

/-- **Unit-Only Lagrange Recovery over `O / (p^P)` (`UnramQuot`):**
Every polynomial `F : (O / (p^P))[z]` of degree `< |s|` is recovered EXACTLY from its evaluations
at any subset `s` of `D.residueLifts P`. -/
theorem unramQuot_lagrange_recovery {p : ℕ} [hp : Fact p.Prime] (D : UnramData p)
    {P : ℕ} (hP : 1 ≤ P) (s : Finset (Fin D.dExt → Fin p)) (hs : s.Nonempty)
    (F : (D.UnramQuot P)[X]) (hdeg : F.natDegree < s.card) :
    F = lagrangeInterpUnit s (D.residueLifts P)
          (fun _ _ _ _ hne => D.residueLifts_sub_isUnit hP hne)
          (fun v => F.eval (D.residueLifts P v)) := by
  have : Nontrivial (D.UnramQuot P) := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h01
    have h1 := congrArg (D.reduceModP hP) h01
    simp only [map_zero, map_one] at h1
    exact zero_ne_one h1
  exact eq_lagrangeInterpUnit_of_natDegree_lt s hs (D.residueLifts P)
    (fun _ _ _ _ hne => D.residueLifts_sub_isUnit hP hne) F hdeg

end SubexpFactoring.CauchyKernel
