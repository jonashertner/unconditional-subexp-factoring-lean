module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Algebraic Core of the 2-Stage Merged-Transpose Bailey-FFT over `Z / (2^m + 1)`

This module establishes the self-contained algebraic engine behind the
22.01d / 24.01d Merged-Transpose Bailey-FFT Boolean Tensor Network:

1. **Bijective Binary Word Encoding (`bitsToNat`, `natToBits`):** Exact bijection
   between `Fin w -> Bool` and `{n : Nat // n < 2^w}`, plus `k`-bit limb
   decomposition `limbVal`.
2. **Principal `2^mu`-th Root of Unity in Composite Fermat Rings `Z / (2^m + 1)`:**
   For `L = 2^mu`, `halfL = 2^(mu - 1)`, `halfL | m`, and `omega = 2^(m / halfL)`:
   `omega^halfL = -1`, `omega^L = 1`, explicit inverse `L_inv = (-2^(m-1))^mu`,
   and full DFT orthogonality via the binary product identity
   `sum_{t < 2^mu} x^t = prod_{j < mu} (1 + x^(2^j))` (no field hypothesis needed!).
3. **2-Stage Merged-Transpose Bailey-FFT Exactness (`mergedBailey_eq_cyclicConv`):**
   Proves that merging `Fwd2(a) + Fwd2(b) + Pointwise + Transposed Inv1 + InvTwiddle`
   inside a single layer `M_t` recovers the exact length-`L` cyclic convolution.
4. **Zero Modular Overflow and Tight Carry-Chain Exactness:**
   Proves `natConv < 2^m < 2^m + 1`, `natConv (L - 1) = 0`, tight carry bound
   `carrySeq < halfL * 2^k = 2^(k + mu - 1) < 2^(k + mu)`, `carrySeq L = 0`,
   and exact digit recovery `z_ell = limbVal k (a * b) ell`.
-/

@[expose] public section

namespace FactoringBTN.BaileyFFT

open scoped BigOperators

/-! ### 1. Binary Word Encoding and `k`-Bit Limb Decomposition -/

/-- Interpret a `w`-bit Boolean vector as a natural number in `[0, 2^w)`. -/
def bitsToNat {w : ℕ} (f : Fin w → Bool) : ℕ :=
  ∑ b : Fin w, if f b then 2 ^ b.val else 0

/-- Extract the `w`-bit little-endian binary encoding of `n`. -/
def natToBits (w n : ℕ) : Fin w → Bool :=
  fun b => n.testBit b.val

lemma bitsToNat_succ {w : ℕ} (f : Fin (w + 1) → Bool) :
    bitsToNat f = (if f 0 then 1 else 0) + 2 * bitsToNat (fun b : Fin w => f b.succ) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  split_ifs <;> ring

lemma bitsToNat_lt {w : ℕ} (f : Fin w → Bool) : bitsToNat f < 2 ^ w := by
  induction w with
  | zero => simp [bitsToNat]
  | succ w ih =>
    rw [bitsToNat_succ, pow_succ']
    have h1 := ih (fun b : Fin w => f b.succ)
    cases f 0 <;> simp <;> omega

lemma bitsToNat_natToBits {w n : ℕ} (hn : n < 2 ^ w) :
    bitsToNat (natToBits w n) = n := by
  induction w generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this; simp [bitsToNat]
  | succ w ih =>
    rw [bitsToNat_succ]
    have hdiv : n / 2 < 2 ^ w := by
      rw [pow_succ'] at hn; omega
    have hsub : (fun b : Fin w => natToBits (w + 1) n b.succ) = natToBits w (n / 2) := by
      funext b
      simp [natToBits, Nat.testBit_succ]
    rw [hsub, ih hdiv]
    have h0 : natToBits (w + 1) n 0 = decide (n % 2 = 1) := by
      simp [natToBits, Nat.testBit_zero]
    rw [h0]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega

lemma natToBits_bitsToNat {w : ℕ} (f : Fin w → Bool) :
    natToBits w (bitsToNat f) = f := by
  induction w with
  | zero =>
    funext b; exact Fin.elim0 b
  | succ w ih =>
    funext b
    refine Fin.cases ?_ ?_ b
    · rw [bitsToNat_succ]
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro i
      rw [bitsToNat_succ]
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv :
          ((if f 0 then 1 else 0) + 2 * bitsToNat (fun b : Fin w => f b.succ)) / 2 =
            bitsToNat (fun b : Fin w => f b.succ) := by
        cases f 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun b : Fin w => f b.succ)) i

lemma bitsToNat_injective {w : ℕ} : Function.Injective (@bitsToNat w) := by
  intro f g h
  have := congrArg (natToBits w) h
  simpa [natToBits_bitsToNat] using this

lemma bitsToNat_eq_iff {w n : ℕ} (hn : n < 2 ^ w) (f : Fin w → Bool) :
    bitsToNat f = n ↔ f = natToBits w n := by
  constructor
  · intro h; rw [← h, natToBits_bitsToNat]
  · intro h; rw [h, bitsToNat_natToBits hn]

/-- Extract the `ell`-th `k`-bit limb of natural number `x`. -/
def limbVal (k x ell : ℕ) : ℕ :=
  (x / 2 ^ (ell * k)) % 2 ^ k

lemma limbVal_lt (k x ell : ℕ) : limbVal k x ell < 2 ^ k :=
  Nat.mod_lt _ (Nat.two_pow_pos k)

lemma limbVal_testBit (k x ell : ℕ) {b : ℕ} (hb : b < k) :
    (limbVal k x ell).testBit b = x.testBit (ell * k + b) := by
  unfold limbVal
  rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

lemma limbVal_eq_zero_of_lt {k x ell : ℕ} (hx : x < 2 ^ (ell * k)) :
    limbVal k x ell = 0 := by
  unfold limbVal
  rw [Nat.div_eq_of_lt hx, Nat.zero_mod]

lemma sum_limbVal_eq (k n x : ℕ) (hx : x < 2 ^ (n * k)) :
    ∑ ell ∈ Finset.range n, limbVal k x ell * 2 ^ (ell * k) = x := by
  induction n generalizing x with
  | zero =>
    simp only [zero_mul, pow_zero] at hx
    have : x = 0 := by omega
    subst this; simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hdiv : x / 2 ^ k < 2 ^ (n * k) := by
      have hpow : 2 ^ ((n + 1) * k) = 2 ^ (n * k) * 2 ^ k := by
        rw [Nat.add_mul, one_mul, pow_add]
      rw [hpow] at hx
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hshift :
        ∑ ell ∈ Finset.range n, limbVal k x (ell + 1) * 2 ^ ((ell + 1) * k) =
          (∑ ell ∈ Finset.range n, limbVal k (x / 2 ^ k) ell * 2 ^ (ell * k)) * 2 ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro ell _
      have hlimb : limbVal k x (ell + 1) = limbVal k (x / 2 ^ k) ell := by
        unfold limbVal
        rw [Nat.div_div_eq_div_mul, ← pow_add, show k + ell * k = (ell + 1) * k by ring]
      rw [hlimb, show (ell + 1) * k = ell * k + k by ring, pow_add]
      ring
    rw [hshift, ih (x / 2 ^ k) hdiv]
    simp only [limbVal, zero_mul, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod x (2 ^ k)
    linarith

/-- Reconstruct a `k`-bit limb from a `d`-bit vector `bits : Fin d -> Bool`. -/
def limbFromBits (d k : ℕ) (bits : Fin d → Bool) (ell : ℕ) : ℕ :=
  ∑ b : Fin k, if h : ell * k + b.val < d then (if bits ⟨ell * k + b.val, h⟩ then 2 ^ b.val else 0) else 0

lemma limbFromBits_natToBits {d k x : ℕ} (hx : x < 2 ^ d) (ell : ℕ) :
    limbFromBits d k (natToBits d x) ell = limbVal k x ell := by
  have hlt : limbVal k x ell < 2 ^ k := limbVal_lt k x ell
  rw [← bitsToNat_natToBits hlt]
  unfold limbFromBits bitsToNat natToBits
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [limbVal_testBit k x ell b.isLt]
  by_cases h : ell * k + b.val < d
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hfalse : x.testBit (ell * k + b.val) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [hfalse]

lemma limbFromBits_lt (d k : ℕ) (bits : Fin d → Bool) (ell : ℕ) :
    limbFromBits d k bits ell < 2 ^ k := by
  let f : Fin k → Bool := fun b =>
    if h : ell * k + b.val < d then bits ⟨ell * k + b.val, h⟩ else false
  have heq : limbFromBits d k bits ell = bitsToNat f := by
    unfold limbFromBits bitsToNat f
    refine Finset.sum_congr rfl ?_
    intro b _
    by_cases h : ell * k + b.val < d <;> simp [h]
  rw [heq]
  exact bitsToNat_lt f

lemma limbFromBits_eq_of_eq {d k : ℕ} {bits1 bits2 : Fin d → Bool} {ell : ℕ}
    (h : ∀ b : Fin k, ∀ hb : ell * k + b.val < d,
      bits1 ⟨ell * k + b.val, hb⟩ = bits2 ⟨ell * k + b.val, hb⟩) :
    limbFromBits d k bits1 ell = limbFromBits d k bits2 ell := by
  unfold limbFromBits
  refine Finset.sum_congr rfl ?_
  intro b _
  by_cases hb : ell * k + b.val < d
  · simp [hb, h b hb]
  · simp [hb]

/-! ### 2. Merged-Transpose Bailey-FFT Parameter Bundle & Ring Arithmetic -/

/-- Valid parameter bundle for the 2-stage Merged-Transpose Bailey-FFT over `Z / (2^m + 1)`.
Generalizes both Akshima et al.'s `m = 4k` and our tight `m = ceil((2k+mu)/(L/2))*(L/2) ~ 2k`. -/
structure MergedBaileyParams where
  d : ℕ
  μ : ℕ
  k : ℕ
  m : ℕ
  hd : 1 ≤ d
  hμ : 2 ≤ μ
  hk : 1 ≤ k
  hLk : d ≤ 2 ^ (μ - 1) * k
  hm_ge : 2 * k + μ ≤ m
  hm_dvd : 2 ^ (μ - 1) ∣ m

namespace MergedBaileyParams

def L (P : MergedBaileyParams) : ℕ := 2 ^ P.μ
def halfL (P : MergedBaileyParams) : ℕ := 2 ^ (P.μ - 1)
def L1 (P : MergedBaileyParams) : ℕ := 2 ^ (P.μ / 2)
def L2 (P : MergedBaileyParams) : ℕ := 2 ^ ((P.μ + 1) / 2)
def mod (P : MergedBaileyParams) : ℕ := 2 ^ P.m + 1
def r (P : MergedBaileyParams) : ℕ := P.m / P.halfL
def w (P : MergedBaileyParams) : ℕ := P.m + 1
def wc (P : MergedBaileyParams) : ℕ := P.k + P.μ

instance (P : MergedBaileyParams) : NeZero P.mod := ⟨Nat.succ_ne_zero _⟩

lemma two_mul_halfL (P : MergedBaileyParams) : 2 * P.halfL = P.L := by
  unfold halfL L
  rw [← pow_succ', show P.μ - 1 + 1 = P.μ by have := P.hμ; omega]

lemma halfL_pos (P : MergedBaileyParams) : 0 < P.halfL := Nat.two_pow_pos _
lemma L_pos (P : MergedBaileyParams) : 0 < P.L := Nat.two_pow_pos _
lemma L1_pos (P : MergedBaileyParams) : 0 < P.L1 := Nat.two_pow_pos _
lemma L2_pos (P : MergedBaileyParams) : 0 < P.L2 := Nat.two_pow_pos _
lemma four_le_L (P : MergedBaileyParams) : 4 ≤ P.L := by
  unfold L
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ P.μ := Nat.pow_le_pow_right (by norm_num) P.hμ
lemma two_le_halfL (P : MergedBaileyParams) : 2 ≤ P.halfL := by
  have := P.two_mul_halfL; have := P.four_le_L; omega
lemma two_le_L1 (P : MergedBaileyParams) : 2 ≤ P.L1 := by
  unfold L1
  have h1 : 1 ≤ P.μ / 2 := by have := P.hμ; omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (P.μ / 2) := Nat.pow_le_pow_right (by norm_num) h1
lemma two_le_L2 (P : MergedBaileyParams) : 2 ≤ P.L2 := by
  unfold L2
  have h1 : 1 ≤ (P.μ + 1) / 2 := by have := P.hμ; omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ((P.μ + 1) / 2) := Nat.pow_le_pow_right (by norm_num) h1

lemma L1_le_L2 (P : MergedBaileyParams) : P.L1 ≤ P.L2 := by
  unfold L1 L2
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma L1_mul_L2 (P : MergedBaileyParams) : P.L1 * P.L2 = P.L := by
  unfold L1 L2 L
  rw [← pow_add]
  congr 1
  omega

lemma L2_mul_L1 (P : MergedBaileyParams) : P.L2 * P.L1 = P.L := by
  rw [mul_comm, P.L1_mul_L2]

lemma L2_sq_le_two_mul_L (P : MergedBaileyParams) : P.L2 ^ 2 ≤ 2 * P.L := by
  unfold L2 L
  rw [← pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma r_mul_halfL (P : MergedBaileyParams) : P.r * P.halfL = P.m :=
  Nat.div_mul_cancel P.hm_dvd

lemma m_ge_four (P : MergedBaileyParams) : 4 ≤ P.m := by
  have := P.hk; have := P.hμ; have := P.hm_ge; omega

lemma mod_le_two_pow_w (P : MergedBaileyParams) : P.mod ≤ 2 ^ P.w := by
  unfold mod w
  rw [pow_succ']
  have : 1 ≤ 2 ^ P.m := Nat.one_le_two_pow
  omega

lemma d_le_halfL_mul_k (P : MergedBaileyParams) : P.d ≤ P.halfL * P.k := P.hLk

lemma two_mul_d_le_L_mul_k (P : MergedBaileyParams) : 2 * P.d ≤ P.L * P.k := by
  have h1 : P.d ≤ P.halfL * P.k := P.hLk
  have h2 := P.two_mul_halfL
  nlinarith

/-- Principal `L`-th root of unity `omega = 2^(m / halfL)` in `ZMod (2^m + 1)`. -/
def ω (P : MergedBaileyParams) : ZMod P.mod := (2 : ZMod P.mod) ^ P.r

/-- Inverse root `omega_inv = omega^(L - 1)` in `ZMod (2^m + 1)`. -/
def ω_inv (P : MergedBaileyParams) : ZMod P.mod := P.ω ^ (P.L - 1)

/-- Explicit inverse of `L = 2^mu` in `ZMod (2^m + 1)`. -/
def L_inv (P : MergedBaileyParams) : ZMod P.mod :=
  (-((2 : ZMod P.mod) ^ (P.m - 1))) ^ P.μ

lemma two_pow_m_eq_neg_one (P : MergedBaileyParams) :
    (2 : ZMod P.mod) ^ P.m = -1 := by
  have h0 : ((2 ^ P.m + 1 : ℕ) : ZMod P.mod) = 0 := ZMod.natCast_self P.mod
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma ω_pow_halfL (P : MergedBaileyParams) : P.ω ^ P.halfL = -1 := by
  unfold ω
  rw [← pow_mul, P.r_mul_halfL]
  exact P.two_pow_m_eq_neg_one

lemma ω_pow_L (P : MergedBaileyParams) : P.ω ^ P.L = 1 := by
  rw [← P.two_mul_halfL, mul_comm, pow_mul, P.ω_pow_halfL]
  norm_num

lemma ω_mul_ω_inv (P : MergedBaileyParams) : P.ω * P.ω_inv = 1 := by
  unfold ω_inv
  rw [← pow_succ', show P.L - 1 + 1 = P.L by have := P.L_pos; omega]
  exact P.ω_pow_L

lemma ω_inv_pow_halfL (P : MergedBaileyParams) : P.ω_inv ^ P.halfL = -1 := by
  unfold ω_inv
  rw [← pow_mul, mul_comm, pow_mul, P.ω_pow_halfL]
  have hodd : Odd (P.L - 1) := by
    have h1 := P.two_mul_halfL
    have h2 := P.two_le_halfL
    exact ⟨P.halfL - 1, by omega⟩
  exact hodd.neg_one_pow

lemma ω_inv_pow_L (P : MergedBaileyParams) : P.ω_inv ^ P.L = 1 := by
  rw [← P.two_mul_halfL, mul_comm, pow_mul, P.ω_inv_pow_halfL]
  norm_num

lemma L_mul_L_inv (P : MergedBaileyParams) : (P.L : ZMod P.mod) * P.L_inv = 1 := by
  unfold L L_inv
  push_cast
  rw [← mul_pow]
  have hstep : (2 : ZMod P.mod) * -((2 : ZMod P.mod) ^ (P.m - 1)) = 1 := by
    have hm1 : P.m - 1 + 1 = P.m := by have := P.m_ge_four; omega
    calc (2 : ZMod P.mod) * -((2 : ZMod P.mod) ^ (P.m - 1))
        = -((2 : ZMod P.mod) ^ (P.m - 1 + 1)) := by rw [pow_succ']; ring
      _ = -((2 : ZMod P.mod) ^ P.m) := by rw [hm1]
      _ = -(-1) := by rw [P.two_pow_m_eq_neg_one]
      _ = 1 := by ring
  rw [hstep, one_pow]

lemma pow_mod_L_of_pow_L_eq_one (P : MergedBaileyParams) {ζ : ZMod P.mod}
    (hζ : ζ ^ P.L = 1) (n : ℕ) :
    ζ ^ (n % P.L) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n P.L]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

/-! ### 3. Composite-Ring DFT Orthogonality, Convolution, and Inversion -/

/-- Binary factorization of geometric sums of length `2^mu` in any commutative ring. -/
lemma geom_sum_pow_two_eq_prod {R : Type*} [CommRing R] (x : R) (μ : ℕ) :
    ∑ t ∈ Finset.range (2 ^ μ), x ^ t = ∏ j ∈ Finset.range μ, (1 + x ^ (2 ^ j)) := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [Finset.prod_range_succ, ← ih]
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hshift :
        ∑ t ∈ Finset.range (2 ^ μ), x ^ (2 ^ μ + t) =
          (∑ t ∈ Finset.range (2 ^ μ), x ^ t) * x ^ (2 ^ μ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro t _
      rw [pow_add, mul_comm]
    rw [hshift]
    ring

/-- Every positive natural number factors as `2^s * u` with `u` odd. -/
lemma exists_odd_mul_two_pow : ∀ {n : ℕ}, 0 < n → ∃ s u : ℕ, Odd u ∧ n = 2 ^ s * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases heven : Even n
    · obtain ⟨m, hm⟩ := heven
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      obtain ⟨s, u, hu, hmu⟩ := ih m hm_lt hm_pos
      refine ⟨s + 1, u, hu, ?_⟩
      rw [pow_succ', mul_assoc, ← hmu]
      omega
    · refine ⟨0, n, Nat.not_even_iff_odd.mp heven, by simp⟩

/-- Universal DFT orthogonality in composite Fermat rings `Z / (2^m + 1)`. -/
lemma dft_orthogonality_of_pow_halfL (P : MergedBaileyParams) {ζ : ZMod P.mod}
    (hζ : ζ ^ P.halfL = -1)
    {n : ℕ} (hn0 : 0 < n) (hnL : n < P.L) :
    ∑ t : Fin P.L, (ζ ^ n) ^ t.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => (ζ ^ n) ^ t)]
  change ∑ t ∈ Finset.range (2 ^ P.μ), (ζ ^ n) ^ t = 0
  rw [geom_sum_pow_two_eq_prod]
  obtain ⟨s, u, hu, hnu⟩ := exists_odd_mul_two_pow hn0
  have hs_lt : s < P.μ := by
    by_contra hge
    have hge' : P.μ ≤ s := not_lt.mp hge
    have h1 : 2 ^ P.μ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hge'
    have hu1 : 1 ≤ u := by obtain ⟨k, rfl⟩ := hu; omega
    have : P.L ≤ n := by
      unfold L; rw [hnu]; exact le_trans h1 (Nat.le_mul_of_pos_right _ hu1)
    omega
  set j := P.μ - 1 - s
  have hj_mem : j ∈ Finset.range P.μ := Finset.mem_range.mpr (by omega)
  refine Finset.prod_eq_zero hj_mem ?_
  have hexp : n * 2 ^ j = P.halfL * u := by
    rw [hnu]
    unfold halfL
    calc 2 ^ s * u * 2 ^ j = (2 ^ s * 2 ^ j) * u := by ring
      _ = 2 ^ (s + j) * u := by rw [← pow_add]
      _ = 2 ^ (P.μ - 1) * u := by congr 2; omega
  rw [← pow_mul, hexp, pow_mul, hζ, hu.neg_one_pow]
  ring

/-- Length-`N` discrete Fourier transform with root `ζ`. -/
def dft (N : ℕ) {R : Type*} [CommRing R] (ζ : R) (v : Fin N → R) (u : Fin N) : R :=
  ∑ j : Fin N, v j * ζ ^ (u.val * j.val)

/-- Length-`L` cyclic convolution in a commutative ring. -/
def cyclicConv (L : ℕ) {R : Type*} [CommRing R] (a b : Fin L → R) (ell : Fin L) : R :=
  ∑ p : Fin L, ∑ q : Fin L, if (p.val + q.val) % L = ell.val then a p * b q else 0

/-- Convolution theorem: `DFT(a * b) = DFT(a) * DFT(b)` in `ZMod (2^m + 1)`. -/
theorem dft_cyclicConv (P : MergedBaileyParams) (a b : Fin P.L → ZMod P.mod) (k : Fin P.L) :
    dft P.L P.ω (cyclicConv P.L a b) k = dft P.L P.ω a k * dft P.L P.ω b k := by
  unfold dft cyclicConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap :
      ∑ p : Fin P.L, ∑ ell : Fin P.L,
          ∑ q : Fin P.L, (if (p.val + q.val) % P.L = ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) =
      ∑ p : Fin P.L, ∑ q : Fin P.L,
          ∑ ell : Fin P.L, (if (p.val + q.val) % P.L = ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) := by
    refine Finset.sum_congr rfl ?_
    intro p _
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ p q : Fin P.L,
      ∑ ell : Fin P.L, (if (p.val + q.val) % P.L = ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) =
        (a p * P.ω ^ (k.val * p.val)) * (b q * P.ω ^ (k.val * q.val)) := by
    intro p q
    let ell0 : Fin P.L := ⟨(p.val + q.val) % P.L, Nat.mod_lt _ P.L_pos⟩
    rw [Finset.sum_eq_single ell0]
    · simp only [ell0, ↓reduceIte]
      have hpow : P.ω ^ (k.val * ((p.val + q.val) % P.L)) =
          P.ω ^ (k.val * p.val) * P.ω ^ (k.val * q.val) := by
        rw [← pow_add, ← mul_add, pow_mul', pow_mul',
          P.pow_mod_L_of_pow_L_eq_one P.ω_pow_L (p.val + q.val)]
      rw [hpow]; ring
    · intro ell _ hne
      have hne' : (p.val + q.val) % P.L ≠ ell.val := by
        intro heq; exact hne (Fin.ext heq.symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ ell0) hmem
  simp_rw [hinner]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← Finset.mul_sum]

/-- DFT inversion theorem in `ZMod (2^m + 1)`: `L_inv * IDFT(DFT(c)) = c`. -/
theorem idft_dft (P : MergedBaileyParams) (c : Fin P.L → ZMod P.mod) (ell : Fin P.L) :
    P.L_inv * dft P.L P.ω_inv (dft P.L P.ω c) ell = c ell := by
  unfold dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin P.L,
      ∑ k : Fin P.L, c j * P.ω ^ (k.val * j.val) * P.ω_inv ^ (ell.val * k.val) =
        if j = ell then (P.L : ZMod P.mod) * c ell else 0 := by
    intro j
    have hfactor :
        ∑ k : Fin P.L, c j * P.ω ^ (k.val * j.val) * P.ω_inv ^ (ell.val * k.val) =
          c j * ∑ k : Fin P.L, (P.ω ^ j.val * P.ω_inv ^ ell.val) ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k.val j.val, mul_assoc]
    rw [hfactor]
    by_cases hje : j = ell
    · subst hje
      simp only [↓reduceIte]
      have hone : P.ω ^ j.val * P.ω_inv ^ j.val = 1 := by
        rw [← mul_pow, P.ω_mul_ω_inv, one_pow]
      simp [hone, mul_comm]
    · simp only [hje, ↓reduceIte]
      have hsum0 : ∑ k : Fin P.L, (P.ω ^ j.val * P.ω_inv ^ ell.val) ^ k.val = 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hje) with hlt | hgt
        · have hbase : P.ω ^ j.val * P.ω_inv ^ ell.val = P.ω_inv ^ (ell.val - j.val) := by
            have heq : ell.val = j.val + (ell.val - j.val) := by omega
            conv_lhs => rw [heq, pow_add]
            rw [← mul_assoc, ← mul_pow, P.ω_mul_ω_inv, one_pow, one_mul]
          rw [hbase]
          exact P.dft_orthogonality_of_pow_halfL P.ω_inv_pow_halfL (by omega) (by omega)
        · have hbase : P.ω ^ j.val * P.ω_inv ^ ell.val = P.ω ^ (j.val - ell.val) := by
            have heq : j.val = ell.val + (j.val - ell.val) := by omega
            conv_lhs => rw [heq, pow_add]
            calc P.ω ^ ell.val * P.ω ^ (j.val - ell.val) * P.ω_inv ^ ell.val
                = (P.ω ^ ell.val * P.ω_inv ^ ell.val) * P.ω ^ (j.val - ell.val) := by ring
              _ = 1 * P.ω ^ (j.val - ell.val) := by rw [← mul_pow, P.ω_mul_ω_inv, one_pow]
              _ = P.ω ^ (j.val - ell.val) := one_mul _
          rw [hbase]
          exact P.dft_orthogonality_of_pow_halfL P.ω_pow_halfL (by omega) (by omega)
      rw [hsum0, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc P.L_inv * ((P.L : ZMod P.mod) * c ell)
      = ((P.L : ZMod P.mod) * P.L_inv) * c ell := by ring
    _ = 1 * c ell := by rw [P.L_mul_L_inv]
    _ = c ell := one_mul _

/-! ### 4. 2-Stage Merged-Transpose Bailey-FFT Exactness (`F_L^T = F_L`) -/

/-- Input index bijection `(i, j) |-> i + L2 * j` (`Fin L2 x Fin L1 -> Fin L`). -/
def idxIn (P : MergedBaileyParams) (i : Fin P.L2) (j : Fin P.L1) : Fin P.L :=
  ⟨i.val + P.L2 * j.val, by
    have h1 := i.isLt
    have h2 := j.isLt
    have hL := P.L2_mul_L1
    nlinarith⟩

/-- Output index bijection `(s, t) |-> s * L1 + t` (`Fin L2 x Fin L1 -> Fin L`). -/
def idxOut (P : MergedBaileyParams) (s : Fin P.L2) (t : Fin P.L1) : Fin P.L :=
  ⟨s.val * P.L1 + t.val, by
    have h1 := s.isLt
    have h2 := t.isLt
    have hL := P.L2_mul_L1
    nlinarith⟩

def equivIn (P : MergedBaileyParams) : Fin P.L2 × Fin P.L1 ≃ Fin P.L where
  toFun p := P.idxIn p.1 p.2
  invFun ell :=
    (⟨ell.val % P.L2, Nat.mod_lt _ P.L2_pos⟩,
     ⟨ell.val / P.L2, by
       have h1 : ell.val < P.L2 * P.L1 := P.L2_mul_L1.symm ▸ ell.isLt
       exact Nat.div_lt_of_lt_mul h1⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    ext
    · simp only [idxIn]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · simp only [idxIn]
      rw [Nat.add_mul_div_left _ _ P.L2_pos, Nat.div_eq_of_lt i.isLt, zero_add]
  right_inv ell := by
    ext
    simp only [idxIn]
    exact Nat.mod_add_div ell.val P.L2

def equivOut (P : MergedBaileyParams) : Fin P.L2 × Fin P.L1 ≃ Fin P.L where
  toFun p := P.idxOut p.1 p.2
  invFun ell :=
    (⟨ell.val / P.L1, by
       have h1 : ell.val < P.L1 * P.L2 := P.L1_mul_L2.symm ▸ ell.isLt
       exact Nat.div_lt_of_lt_mul h1⟩,
     ⟨ell.val % P.L1, Nat.mod_lt _ P.L1_pos⟩)
  left_inv p := by
    rcases p with ⟨s, t⟩
    ext
    · simp only [idxOut]
      rw [mul_comm s.val P.L1, Nat.mul_add_div P.L1_pos, Nat.div_eq_of_lt t.isLt, add_zero]
    · simp only [idxOut]
      rw [mul_comm s.val P.L1, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  right_inv ell := by
    ext
    simp only [idxOut]
    rw [mul_comm]
    exact Nat.div_add_mod ell.val P.L1

/-- Layer 1 (`Fwd1`): local `L1`-point DFT on column `i` plus forward twiddle `omega^(i*t)`. -/
def baileyFwd1 (P : MergedBaileyParams) (x : Fin P.L → ZMod P.mod)
    (i : Fin P.L2) (t : Fin P.L1) : ZMod P.mod :=
  (∑ j : Fin P.L1, x (P.idxIn i j) * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val)

/-- Stage 2 forward helper (internal to vertex `M_t`). -/
def baileyFwd2 (P : MergedBaileyParams) (col : Fin P.L2 → ZMod P.mod) (s : Fin P.L2) : ZMod P.mod :=
  ∑ i : Fin P.L2, col i * (P.ω ^ P.L1) ^ (s.val * i.val)

/-- Layer 2 (MERGED vertex `M_t`): merges `Fwd2(a)`, `Fwd2(b)`, pointwise product,
transposed `Inv1`, and inverse twiddle `omega_inv^(i*t)` into ONE vertex layer! -/
def baileyMerged (P : MergedBaileyParams) (colA colB : Fin P.L2 → ZMod P.mod)
    (t : Fin P.L1) (i : Fin P.L2) : ZMod P.mod :=
  (∑ s : Fin P.L2,
    (P.baileyFwd2 colA s * P.baileyFwd2 colB s) * (P.ω_inv ^ P.L1) ^ (i.val * s.val)) *
    P.ω_inv ^ (i.val * t.val)

/-- Layer 3 (`Inv2`): local `L1`-point inverse DFT on row `i` scaled by `L_inv`. -/
def baileyInv2 (P : MergedBaileyParams) (row : Fin P.L1 → ZMod P.mod)
    (j : Fin P.L1) : ZMod P.mod :=
  P.L_inv * ∑ t : Fin P.L1, row t * (P.ω_inv ^ P.L2) ^ (j.val * t.val)

/-- Bailey 2-stage forward factorization identity: `Fwd2 (Fwd1 x) = DFT(x)`. -/
theorem baileyFwd_eq_dft (P : MergedBaileyParams) (x : Fin P.L → ZMod P.mod)
    (s : Fin P.L2) (t : Fin P.L1) :
    P.baileyFwd2 (fun i => P.baileyFwd1 x i t) s = dft P.L P.ω x (P.idxOut s t) := by
  unfold baileyFwd2 baileyFwd1 dft
  rw [← Equiv.sum_comp P.equivIn]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i _
  dsimp only
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  change x (P.idxIn i j) * (P.ω ^ P.L2) ^ (t.val * j.val) * P.ω ^ (i.val * t.val) *
      (P.ω ^ P.L1) ^ (s.val * i.val) =
    x (P.idxIn i j) * P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * j.val))
  have hpow :
      (P.ω ^ P.L2) ^ (t.val * j.val) * P.ω ^ (i.val * t.val) * (P.ω ^ P.L1) ^ (s.val * i.val) =
        P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * j.val)) := by
    have hexp :
        (s.val * P.L1 + t.val) * (i.val + P.L2 * j.val) =
          (P.L2 * (t.val * j.val) + i.val * t.val + P.L1 * (s.val * i.val)) +
            P.L * (s.val * j.val) := by
      rw [← P.L1_mul_L2]; ring
    rw [hexp, pow_add, pow_mul P.ω P.L, P.ω_pow_L, one_pow, mul_one, pow_add, pow_add]
    simp only [← pow_mul]
  calc x (P.idxIn i j) * (P.ω ^ P.L2) ^ (t.val * j.val) * P.ω ^ (i.val * t.val) *
        (P.ω ^ P.L1) ^ (s.val * i.val)
      = x (P.idxIn i j) *
          ((P.ω ^ P.L2) ^ (t.val * j.val) * P.ω ^ (i.val * t.val) * (P.ω ^ P.L1) ^ (s.val * i.val)) := by
        ring
    _ = x (P.idxIn i j) * P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * j.val)) := by rw [hpow]

/-- Bailey 2-stage transposed inverse identity (`F_L^T = F_L`):
applying `F_{L2}(omega_inv^L1)` + `D(omega_inv)` followed by `L_inv * F_{L1}(omega_inv^L2)`
equals `L_inv * IDFT`. -/
theorem baileyInv_transpose_eq_idft (P : MergedBaileyParams) (cHat : Fin P.L → ZMod P.mod)
    (i : Fin P.L2) (j : Fin P.L1) :
    P.baileyInv2 (fun t =>
      (∑ s : Fin P.L2, cHat (P.idxOut s t) * (P.ω_inv ^ P.L1) ^ (i.val * s.val)) *
        P.ω_inv ^ (i.val * t.val)) j =
      P.L_inv * dft P.L P.ω_inv cHat (P.idxIn i j) := by
  unfold baileyInv2 dft
  congr 1
  rw [← Equiv.sum_comp P.equivOut]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl ?_
  intro t _
  dsimp only
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro s _
  change cHat (P.idxOut s t) * (P.ω_inv ^ P.L1) ^ (i.val * s.val) * P.ω_inv ^ (i.val * t.val) *
      (P.ω_inv ^ P.L2) ^ (j.val * t.val) =
    cHat (P.idxOut s t) * P.ω_inv ^ ((i.val + P.L2 * j.val) * (s.val * P.L1 + t.val))
  have hpow :
      (P.ω_inv ^ P.L1) ^ (i.val * s.val) * P.ω_inv ^ (i.val * t.val) *
          (P.ω_inv ^ P.L2) ^ (j.val * t.val) =
        P.ω_inv ^ ((i.val + P.L2 * j.val) * (s.val * P.L1 + t.val)) := by
    have hexp :
        (i.val + P.L2 * j.val) * (s.val * P.L1 + t.val) =
          (P.L1 * (i.val * s.val) + i.val * t.val + P.L2 * (j.val * t.val)) +
            P.L * (j.val * s.val) := by
      rw [← P.L1_mul_L2]; ring
    rw [hexp, pow_add, pow_mul P.ω_inv P.L, P.ω_inv_pow_L, one_pow, mul_one, pow_add, pow_add]
    simp only [← pow_mul]
  calc cHat (P.idxOut s t) * (P.ω_inv ^ P.L1) ^ (i.val * s.val) * P.ω_inv ^ (i.val * t.val) *
        (P.ω_inv ^ P.L2) ^ (j.val * t.val)
      = cHat (P.idxOut s t) *
          ((P.ω_inv ^ P.L1) ^ (i.val * s.val) * P.ω_inv ^ (i.val * t.val) *
            (P.ω_inv ^ P.L2) ^ (j.val * t.val)) := by ring
    _ = cHat (P.idxOut s t) * P.ω_inv ^ ((i.val + P.L2 * j.val) * (s.val * P.L1 + t.val)) := by
        rw [hpow]

/-- **Master Merged-Transpose Bailey-FFT Exactness Theorem:**
The 3-layer pipeline `Fwd1 -> Merged M_t -> Inv2` computes the exact length-`L` cyclic
convolution over `Z / (2^m + 1)`. -/
theorem mergedBailey_eq_cyclicConv (P : MergedBaileyParams)
    (aVec bVec : Fin P.L → ZMod P.mod) (i : Fin P.L2) (j : Fin P.L1) :
    P.baileyInv2 (fun t =>
      P.baileyMerged (fun r => P.baileyFwd1 aVec r t)
        (fun r => P.baileyFwd1 bVec r t) t i) j =
      cyclicConv P.L aVec bVec (P.idxIn i j) := by
  have hstep :
      (fun t => P.baileyMerged (fun r => P.baileyFwd1 aVec r t)
          (fun r => P.baileyFwd1 bVec r t) t i) =
      (fun t =>
        (∑ s : Fin P.L2,
          (dft P.L P.ω aVec (P.idxOut s t) * dft P.L P.ω bVec (P.idxOut s t)) *
            (P.ω_inv ^ P.L1) ^ (i.val * s.val)) *
          P.ω_inv ^ (i.val * t.val)) := by
    funext t
    unfold baileyMerged
    simp_rw [P.baileyFwd_eq_dft]
  rw [hstep]
  have hinv := P.baileyInv_transpose_eq_idft
    (fun k => dft P.L P.ω aVec k * dft P.L P.ω bVec k) i j
  rw [hinv]
  have hconv : (fun k => dft P.L P.ω aVec k * dft P.L P.ω bVec k) =
      dft P.L P.ω (cyclicConv P.L aVec bVec) := by
    funext k; exact (P.dft_cyclicConv aVec bVec k).symm
  rw [hconv, P.idft_dft]

/-! ### 5. Zero Modular Overflow and Tight Carry-Chain Exactness -/

/-- Zero-padded `L`-vector of `k`-bit limbs in `ZMod (2^m + 1)`. -/
def limbVec (P : MergedBaileyParams) (x : ℕ) : Fin P.L → ZMod P.mod :=
  fun ell => if ell.val < P.halfL then (limbVal P.k x ell.val : ZMod P.mod) else 0

/-- Exact integer polynomial convolution coefficient `C_ell` of the `k`-bit limbs of `a` and `b`. -/
def natConv (P : MergedBaileyParams) (a b ell : ℕ) : ℕ :=
  ∑ p ∈ Finset.range P.halfL, ∑ q ∈ Finset.range P.halfL,
    if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0

lemma natConv_le (P : MergedBaileyParams) (a b ell : ℕ) :
    P.natConv a b ell ≤ P.halfL * (2 ^ P.k - 1) ^ 2 := by
  unfold natConv
  calc ∑ p ∈ Finset.range P.halfL, ∑ q ∈ Finset.range P.halfL,
          (if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0)
      ≤ ∑ p ∈ Finset.range P.halfL, (2 ^ P.k - 1) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro p _
        by_cases hq : ell - p < P.halfL ∧ p ≤ ell
        · have hsingle :
              ∑ q ∈ Finset.range P.halfL,
                  (if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0) =
                limbVal P.k a p * limbVal P.k b (ell - p) := by
            rw [Finset.sum_eq_single (ell - p)]
            · simp [show p + (ell - p) = ell by omega]
            · intro q _ hne
              have : p + q ≠ ell := by omega
              simp [this]
            · intro hmem; exact absurd (Finset.mem_range.mpr hq.1) hmem
          rw [hsingle, sq]
          have ha : limbVal P.k a p ≤ 2 ^ P.k - 1 := Nat.le_sub_one_of_lt (limbVal_lt P.k a p)
          have hb : limbVal P.k b (ell - p) ≤ 2 ^ P.k - 1 :=
            Nat.le_sub_one_of_lt (limbVal_lt P.k b (ell - p))
          exact Nat.mul_le_mul ha hb
        · have hzero :
              ∑ q ∈ Finset.range P.halfL,
                  (if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro q hqm
            rw [Finset.mem_range] at hqm
            have : p + q ≠ ell := by omega
            simp [this]
          rw [hzero]
          exact Nat.zero_le _
    _ = P.halfL * (2 ^ P.k - 1) ^ 2 := by simp

lemma natConv_lt_two_pow_m (P : MergedBaileyParams) (a b ell : ℕ) :
    P.natConv a b ell < 2 ^ P.m := by
  have h1 := P.natConv_le a b ell
  have h2 : (2 ^ P.k - 1) ^ 2 < 2 ^ (2 * P.k) := by
    have hpos : 1 ≤ 2 ^ P.k := Nat.one_le_two_pow
    rw [two_mul, pow_add, sq]
    exact Nat.mul_lt_mul'' (by omega) (by omega)
  have h3 : P.halfL * (2 ^ P.k - 1) ^ 2 < P.halfL * 2 ^ (2 * P.k) :=
    Nat.mul_lt_mul_of_pos_left h2 P.halfL_pos
  have h4 : P.halfL * 2 ^ (2 * P.k) ≤ 2 ^ P.m := by
    unfold halfL
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by have := P.hm_ge; omega)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h4)

lemma natConv_lt_mod (P : MergedBaileyParams) (a b ell : ℕ) :
    P.natConv a b ell < P.mod := by
  unfold mod; have := P.natConv_lt_two_pow_m a b ell; omega

lemma natConv_last (P : MergedBaileyParams) (a b : ℕ) :
    P.natConv a b (P.L - 1) = 0 := by
  unfold natConv
  refine Finset.sum_eq_zero ?_
  intro p hp
  refine Finset.sum_eq_zero ?_
  intro q hq
  rw [Finset.mem_range] at hp hq
  have hL := P.two_mul_halfL
  have : p + q ≠ P.L - 1 := by omega
  simp [this]

/-- Exact integer equality (zero modular overflow):
`(cyclicConv P.L (limbVec a) (limbVec b) ell).val = natConv a b ell`. -/
theorem cyclicConv_limbVec_eq_natConv (P : MergedBaileyParams) (a b : ℕ) (ell : Fin P.L) :
    (cyclicConv P.L (P.limbVec a) (P.limbVec b) ell).val = P.natConv a b ell.val := by
  have hcast :
      cyclicConv P.L (P.limbVec a) (P.limbVec b) ell = (P.natConv a b ell.val : ZMod P.mod) := by
    unfold cyclicConv limbVec natConv
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun p =>
      ∑ q : Fin P.L,
        if (p + q.val) % P.L = ell.val then
          (if p < P.halfL then (limbVal P.k a p : ZMod P.mod) else 0) *
          (if q.val < P.halfL then (limbVal P.k b q.val : ZMod P.mod) else 0)
        else 0)]
    have hsplit_p :
        ∑ p ∈ Finset.range P.L,
          (∑ q : Fin P.L,
            if (p + q.val) % P.L = ell.val then
              (if p < P.halfL then (limbVal P.k a p : ZMod P.mod) else 0) *
              (if q.val < P.halfL then (limbVal P.k b q.val : ZMod P.mod) else 0)
            else 0) =
        ∑ p ∈ Finset.range P.halfL,
          (∑ q ∈ Finset.range P.halfL,
            if p + q = ell.val then
              (limbVal P.k a p : ZMod P.mod) * (limbVal P.k b q : ZMod P.mod)
            else 0) := by
      have hhalf_le : P.halfL ≤ P.L := by have := P.two_mul_halfL; omega
      rw [← Finset.sum_subset (Finset.range_mono hhalf_le)]
      · refine Finset.sum_congr rfl ?_
        intro p hp
        rw [Finset.mem_range] at hp
        rw [Fin.sum_univ_eq_sum_range (fun q =>
          if (p + q) % P.L = ell.val then
            (if p < P.halfL then (limbVal P.k a p : ZMod P.mod) else 0) *
            (if q < P.halfL then (limbVal P.k b q : ZMod P.mod) else 0)
          else 0)]
        rw [← Finset.sum_subset (Finset.range_mono hhalf_le)]
        · refine Finset.sum_congr rfl ?_
          intro q hq
          rw [Finset.mem_range] at hq
          have hltL : p + q < P.L := by have := P.two_mul_halfL; omega
          simp [hp, hq, Nat.mod_eq_of_lt hltL]
        · intro q _ hq
          rw [Finset.mem_range] at hq
          simp [hq]
      · intro p _ hp
        rw [Finset.mem_range] at hp
        refine Finset.sum_eq_zero ?_
        intro q _
        simp [hp]
    exact hsplit_p
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (P.natConv_lt_mod a b ell.val)]

/-- Weighted sum of `natConv` equals exact integer product `a * b`. -/
theorem sum_natConv_eq_mul (P : MergedBaileyParams) {a b : ℕ}
    (ha : a < 2 ^ P.d) (hb : b < 2 ^ P.d) :
    ∑ ell ∈ Finset.range P.L, P.natConv a b ell * 2 ^ (ell * P.k) = a * b := by
  have ha' : a < 2 ^ (P.halfL * P.k) :=
    lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) P.hLk)
  have hb' : b < 2 ^ (P.halfL * P.k) :=
    lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) P.hLk)
  unfold natConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap :
      ∑ p ∈ Finset.range P.halfL, ∑ ell ∈ Finset.range P.L,
          ∑ q ∈ Finset.range P.halfL,
            (if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0) * 2 ^ (ell * P.k) =
      ∑ p ∈ Finset.range P.halfL, ∑ q ∈ Finset.range P.halfL,
          ∑ ell ∈ Finset.range P.L,
            (if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0) * 2 ^ (ell * P.k) := by
    refine Finset.sum_congr rfl ?_
    intro p _
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ p ∈ Finset.range P.halfL, ∀ q ∈ Finset.range P.halfL,
      ∑ ell ∈ Finset.range P.L,
        (if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0) * 2 ^ (ell * P.k) =
      (limbVal P.k a p * 2 ^ (p * P.k)) * (limbVal P.k b q * 2 ^ (q * P.k)) := by
    intro p hp q hq
    rw [Finset.mem_range] at hp hq
    have hltL : p + q < P.L := by have := P.two_mul_halfL; omega
    rw [Finset.sum_eq_single (p + q)]
    · simp only [↓reduceIte, Nat.add_mul, pow_add]
      ring
    · intro ell _ hne
      simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hltL) hmem
  have hsum :
      ∑ p ∈ Finset.range P.halfL, ∑ q ∈ Finset.range P.halfL,
        ∑ ell ∈ Finset.range P.L,
          (if p + q = ell then limbVal P.k a p * limbVal P.k b q else 0) * 2 ^ (ell * P.k) =
      (∑ p ∈ Finset.range P.halfL, limbVal P.k a p * 2 ^ (p * P.k)) *
      (∑ q ∈ Finset.range P.halfL, limbVal P.k b q * 2 ^ (q * P.k)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro q hq
    exact hinner p hp q hq
  rw [hsum, sum_limbVal_eq P.k P.halfL a ha', sum_limbVal_eq P.k P.halfL b hb']

/-- Canonical carry sequence `kappa_0 = 0`, `kappa_{ell+1} = (C_ell + kappa_ell) / 2^k`. -/
def carrySeq (P : MergedBaileyParams) (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | ell + 1 => (P.natConv a b ell + P.carrySeq a b ell) / 2 ^ P.k

/-- Tight carry width bound: `kappa_ell < halfL * 2^k = 2^(k + mu - 1) < 2^wc`! -/
theorem carrySeq_lt_halfL_mul (P : MergedBaileyParams) (a b : ℕ) :
    ∀ ell : ℕ, P.carrySeq a b ell < P.halfL * 2 ^ P.k := by
  intro ell
  induction ell with
  | zero =>
    simp only [carrySeq]
    exact Nat.mul_pos P.halfL_pos (Nat.two_pow_pos P.k)
  | succ ell ih =>
    simp only [carrySeq]
    refine Nat.div_lt_of_lt_mul ?_
    have hc := P.natConv_le a b ell
    have h2k : 2 ≤ 2 ^ P.k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ P.k := Nat.pow_le_pow_right (by norm_num) P.hk
    have h1 : 1 ≤ 2 ^ P.k := by omega
    have h3 : (2 ^ P.k - 1) ^ 2 + 2 ^ P.k < 2 ^ P.k * 2 ^ P.k := by
      zify [h1]
      nlinarith
    have h4 : P.halfL * ((2 ^ P.k - 1) ^ 2 + 2 ^ P.k) < P.halfL * (2 ^ P.k * 2 ^ P.k) :=
      Nat.mul_lt_mul_of_pos_left h3 P.halfL_pos
    have h5 : P.halfL * ((2 ^ P.k - 1) ^ 2 + 2 ^ P.k) =
        P.halfL * (2 ^ P.k - 1) ^ 2 + P.halfL * 2 ^ P.k := by ring
    have h6 : P.halfL * (2 ^ P.k * 2 ^ P.k) = 2 ^ P.k * (P.halfL * 2 ^ P.k) := by ring
    omega

theorem carrySeq_lt_two_pow_wc (P : MergedBaileyParams) (a b ell : ℕ) :
    P.carrySeq a b ell < 2 ^ P.wc := by
  have h1 := P.carrySeq_lt_halfL_mul a b ell
  have h2 : P.halfL * 2 ^ P.k ≤ 2 ^ P.wc := by
    unfold halfL wc
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by have := P.hμ; omega)
  omega

/-- Partial carry-chain invariant: `sum_{i < n} z_i * 2^(i*k) + kappa_n * 2^(n*k) = sum_{i < n} C_i * 2^(i*k)`. -/
lemma carry_invariant (P : MergedBaileyParams) (cSeq : ℕ → ℕ) (κ : ℕ → ℕ) (z : ℕ → ℕ)
    (hκ0 : κ 0 = 0)
    (hstep : ∀ ell < P.L, cSeq ell + κ ell = z ell + κ (ell + 1) * 2 ^ P.k) :
    ∀ n ≤ P.L,
      (∑ ell ∈ Finset.range n, z ell * 2 ^ (ell * P.k)) + κ n * 2 ^ (n * P.k) =
        ∑ ell ∈ Finset.range n, cSeq ell * 2 ^ (ell * P.k) := by
  intro n
  induction n with
  | zero => intro _; simp [hκ0]
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hst := hstep n (by omega)
    have hpow : 2 ^ ((n + 1) * P.k) = 2 ^ P.k * 2 ^ (n * P.k) := by
      rw [Nat.add_mul, one_mul, pow_add, mul_comm]
    rw [hpow]
    calc (∑ ell ∈ Finset.range n, z ell * 2 ^ (ell * P.k)) + z n * 2 ^ (n * P.k) +
            κ (n + 1) * (2 ^ P.k * 2 ^ (n * P.k))
        = (∑ ell ∈ Finset.range n, z ell * 2 ^ (ell * P.k)) +
            (z n + κ (n + 1) * 2 ^ P.k) * 2 ^ (n * P.k) := by ring
      _ = (∑ ell ∈ Finset.range n, z ell * 2 ^ (ell * P.k)) +
            (cSeq n + κ n) * 2 ^ (n * P.k) := by rw [← hst]
      _ = ((∑ ell ∈ Finset.range n, z ell * 2 ^ (ell * P.k)) + κ n * 2 ^ (n * P.k)) +
            cSeq n * 2 ^ (n * P.k) := by ring
      _ = (∑ ell ∈ Finset.range n, cSeq ell * 2 ^ (ell * P.k)) + cSeq n * 2 ^ (n * P.k) := by
            rw [hprev]

/-- Exact carry-chain output theorem: `kappa_L = 0` and every output limb equals `limbVal k (a * b) ell`. -/
theorem carrySeq_exact (P : MergedBaileyParams) {a b : ℕ}
    (ha : a < 2 ^ P.d) (hb : b < 2 ^ P.d) :
    P.carrySeq a b P.L = 0 ∧
    ∀ ell < P.L, (P.natConv a b ell + P.carrySeq a b ell) % 2 ^ P.k = limbVal P.k (a * b) ell := by
  let z : ℕ → ℕ := fun ell => (P.natConv a b ell + P.carrySeq a b ell) % 2 ^ P.k
  have hinv := P.carry_invariant (P.natConv a b) (P.carrySeq a b) z rfl
    (fun ell _ => by
      dsimp only [z, carrySeq]
      have h := Nat.div_add_mod (P.natConv a b ell + P.carrySeq a b ell) (2 ^ P.k)
      linarith)
    P.L le_rfl
  rw [P.sum_natConv_eq_mul ha hb] at hinv
  have hprod_lt : a * b < 2 ^ (P.L * P.k) := by
    have h1 : a * b < 2 ^ (2 * P.d) := by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' ha hb
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) P.two_mul_d_le_L_mul_k)
  have hκL : P.carrySeq a b P.L = 0 := by
    by_contra hne
    have hge1 : 1 ≤ P.carrySeq a b P.L := Nat.pos_of_ne_zero hne
    have : 2 ^ (P.L * P.k) ≤ P.carrySeq a b P.L * 2 ^ (P.L * P.k) :=
      Nat.le_mul_of_pos_left _ hge1
    omega
  refine ⟨hκL, ?_⟩
  rw [hκL, zero_mul, add_zero] at hinv
  -- Uniqueness of base-2^k representation
  have huniq : ∀ n (f g : ℕ → ℕ),
      (∀ i < n, f i < 2 ^ P.k) → (∀ i < n, g i < 2 ^ P.k) →
      (∑ i ∈ Finset.range n, f i * 2 ^ (i * P.k)) = (∑ i ∈ Finset.range n, g i * 2 ^ (i * P.k)) →
      ∀ i < n, f i = g i := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ i hi; omega
    | succ n ih =>
      intro f g hf hg hsum
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
      have hmul_eq : ∀ h : ℕ → ℕ,
          ∑ i ∈ Finset.range n, h (i + 1) * 2 ^ ((i + 1) * P.k) =
            (∑ i ∈ Finset.range n, h (i + 1) * 2 ^ (i * P.k)) * 2 ^ P.k := by
        intro h
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [show (i + 1) * P.k = i * P.k + P.k by ring, pow_add]
        ring
      rw [hmul_eq f, hmul_eq g] at hsum
      simp only [zero_mul, pow_zero, mul_one] at hsum
      have hf0 := hf 0 (Nat.succ_pos n)
      have hg0 := hg 0 (Nat.succ_pos n)
      have h0 : f 0 = g 0 := by
        have hmod := congrArg (· % 2 ^ P.k) hsum
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hmod
        exact hmod
      have hdiv : (∑ i ∈ Finset.range n, f (i + 1) * 2 ^ (i * P.k)) =
          ∑ i ∈ Finset.range n, g (i + 1) * 2 ^ (i * P.k) := by
        have hpow_pos : 0 < 2 ^ P.k := Nat.two_pow_pos P.k
        nlinarith
      intro i hi
      cases i with
      | zero => exact h0
      | succ i =>
        exact ih (fun j => f (j + 1)) (fun j => g (j + 1))
          (fun j hj => hf (j + 1) (by omega))
          (fun j hj => hg (j + 1) (by omega))
          hdiv i (by omega)
  have hsum_limb := sum_limbVal_eq P.k P.L (a * b) hprod_lt
  exact huniq P.L z (limbVal P.k (a * b))
    (fun ell _ => Nat.mod_lt _ (Nat.two_pow_pos P.k))
    (fun ell _ => limbVal_lt P.k (a * b) ell)
    (hinv.trans hsum_limb.symm)

end MergedBaileyParams

end FactoringBTN.BaileyFFT
