module

public import FactoringBTN.BaileyFFT
public import FactoringBTN.MergedBaileyGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Pure 2-Layer `6.00 d + O(d^(2/3))` Fourier-Carry Parsimonious Factoring BTN

This module formalizes the pure 2-layer complete-bipartite Fourier-Carry factoring
Boolean Tensor Network built directly on `FactoringBTN.MergedBailey.BTN` and
`FactoringBTN.BaileyFFT`:

1. **Bit-Length Partitioning (`2^j <= a < 2^(j+1)`, `b < 2^(d - j)`):**
   Eliminates the `1 < p < N` chain completely (`j in {1, ..., d - 2}` guarantees
   `2 <= p < 2^(d - 1) <= N`), halves the transform length to `d <= L * k` with
   `La + Lb - 1 <= L` unconditionally, and achieves tight carry bound `B_carry = min(La, Lb) * 2^k`.
2. **Pure 2-Layer Complete Bipartite Topology (`FCVertex`, `FCEdge`):**
   - Color 0 (`false`): `3 * L2` vertices `{Fwd1(A, i), Fwd1(B, i), Fwd1(K, i)}` (`deg = L1 * w`).
   - Color 1 (`true`): `L1` vertices `{M_t}` (`deg = 3 * L2 * w`).
   - ZERO `Pin`, ZERO `Inv2`, ZERO `Carry`, ZERO `Subdiv`, ZERO `Chain` vertices or edges!
   - Strict 2-coloring (`fc_isProperTwoColoring`), exact edge count `3 * L * w`,
     exact max degree `3 * L2 * w`, and parallel edge multiplicity `<= w`.
3. **Spec-Honest Strictly Local Predicates & Exact Parsimony:**
   - `Fwd1(st, i)` verifies canonical `< 2^m + 1` binary encodings, applies the exact
     bijective inverse `L1`-point DFT `fcInvFwd1`, and checks all limb bounds, MSB bit `j`,
     and arbitrary multi-limb MSB prefix `(prefLen, prefVal)` strictly locally.
   - `M_t` applies `fcFwd2` and checks `aHat * bHat = NHat + (2^k - omega^r) * KHat (mod 2^m + 1)`.
   - `fourierCarryFactor_parsimonious`: exact bijection giving
     `Z(G_j) = #{p in [2^j, 2^(j+1)) : p | N /\ p / 2^(d - prefLen) = prefVal}`.
   - `fourierCarryFactor_sum_j_eq_all_divisors`: summing `Z(G_j)` over `1 <= j <= d - 2`
     gives the exact count of ALL nontrivial divisors `1 < p < N` matching prefix `(prefLen, prefVal)`.
4. **Unconditional Asymptotic Schedules:**
   - `fcOptimalParams` (`L ~ d^(1/3)`): for ALL `d >= 2^10`, `edgeCount <= 6*d + 4*d^(2/3)`,
     `edgeCount < 7*d`, `maxDeg^10 <= edgeCount^9`, `maxDeg <= ceil(edgeCount^(9/10))`;
     and for ALL `d >= 2^18`, `edgeCount < 6.1 * d` (`10 * edgeCount < 61 * d`).
   - `fcLowDegParams` (`delta_0 = 1/4` regime, `L ~ d^(1/2) / log_2 d`): for ALL `d >= 2^16`,
     `64 * edgeCount < 385 * d` (`< 6.02 * d`), `maxDeg <= 14 * d^(3/4) * sqrt(log_2 d)`,
     and parallel multiplicity `w <= 10 * sqrt(d) * log_2 d`.
-/

@[expose] public section

namespace SubexpFactoring.FourierCarryBTN

open scoped BigOperators
open FactoringBTN.BaileyFFT FactoringBTN.MergedBailey
open FactoringBTN.BaileyFFT.MergedBaileyParams
  (dft cyclicConv geom_sum_pow_two_eq_prod exists_odd_mul_two_pow)

/-! ### 1. Parameter Bundle and Composite-Ring `2^nu`-Point DFT Algebra -/

/-- Valid parameter bundle for the `j`-partitioned 2-layer Fourier-Carry factoring BTN
over the generalized Fermat ring `Z / (2^m + 1)`. -/
structure FourierCarryParams where
  d : ℕ
  j : ℕ
  μ : ℕ
  k : ℕ
  m : ℕ
  hd : 3 ≤ d
  hj1 : 1 ≤ j
  hjd : j ≤ d - 2
  hμ : 2 ≤ μ
  hk : 1 ≤ k
  hLk : d ≤ 2 ^ μ * k
  hm_bound : min (1 + j / k) ((d - j + k - 1) / k) * 2 ^ (2 * k) ≤ 2 ^ m
  hm_ge4 : 4 ≤ m
  hm_dvd : 2 ^ (μ - 1) ∣ m

namespace FourierCarryParams

def L (P : FourierCarryParams) : ℕ := 2 ^ P.μ
def halfL (P : FourierCarryParams) : ℕ := 2 ^ (P.μ - 1)
def L1 (P : FourierCarryParams) : ℕ := 2 ^ ((P.μ + 1) / 2)
def L2 (P : FourierCarryParams) : ℕ := 2 ^ (P.μ / 2)
def La (P : FourierCarryParams) : ℕ := 1 + P.j / P.k
def Lb (P : FourierCarryParams) : ℕ := (P.d - P.j + P.k - 1) / P.k
def B_carry (P : FourierCarryParams) : ℕ := min P.La P.Lb * 2 ^ P.k
def mod (P : FourierCarryParams) : ℕ := 2 ^ P.m + 1
def r (P : FourierCarryParams) : ℕ := P.m / P.halfL
def w (P : FourierCarryParams) : ℕ := P.m + 1

instance (P : FourierCarryParams) : NeZero P.mod := ⟨Nat.succ_ne_zero _⟩

lemma two_mul_halfL (P : FourierCarryParams) : 2 * P.halfL = P.L := by
  unfold halfL L
  rw [← pow_succ', show P.μ - 1 + 1 = P.μ by have := P.hμ; omega]

lemma halfL_pos (P : FourierCarryParams) : 0 < P.halfL := Nat.two_pow_pos _
lemma L_pos (P : FourierCarryParams) : 0 < P.L := Nat.two_pow_pos _
lemma L1_pos (P : FourierCarryParams) : 0 < P.L1 := Nat.two_pow_pos _
lemma L2_pos (P : FourierCarryParams) : 0 < P.L2 := Nat.two_pow_pos _
lemma La_pos (P : FourierCarryParams) : 0 < P.La := Nat.add_pos_left Nat.one_pos _

lemma Lb_pos (P : FourierCarryParams) : 0 < P.Lb := by
  unfold Lb
  have := P.hjd; have := P.hd; have := P.hk
  exact Nat.div_pos (by omega) P.hk

lemma two_le_L1 (P : FourierCarryParams) : 2 ≤ P.L1 := by
  unfold L1
  have h1 : 1 ≤ (P.μ + 1) / 2 := by have := P.hμ; omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ((P.μ + 1) / 2) := Nat.pow_le_pow_right (by norm_num) h1

lemma two_le_L2 (P : FourierCarryParams) : 2 ≤ P.L2 := by
  unfold L2
  have h1 : 1 ≤ P.μ / 2 := by have := P.hμ; omega
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (P.μ / 2) := Nat.pow_le_pow_right (by norm_num) h1

lemma L1_mul_L2 (P : FourierCarryParams) : P.L1 * P.L2 = P.L := by
  unfold L1 L2 L
  rw [← pow_add]
  congr 1; omega

lemma L2_mul_L1 (P : FourierCarryParams) : P.L2 * P.L1 = P.L := by
  rw [mul_comm, P.L1_mul_L2]

lemma L2_sq_le_L (P : FourierCarryParams) : P.L2 ^ 2 ≤ P.L := by
  unfold L2 L
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma L_le_L1_sq (P : FourierCarryParams) : P.L ≤ P.L1 ^ 2 := by
  unfold L1 L
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma L1_le_two_mul_L2 (P : FourierCarryParams) : P.L1 ≤ 2 * P.L2 := by
  unfold L1 L2
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma L2_le_L1 (P : FourierCarryParams) : P.L2 ≤ P.L1 := by
  unfold L1 L2
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma four_le_L (P : FourierCarryParams) : 4 ≤ P.L := by
  unfold L
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ P.μ := Nat.pow_le_pow_right (by norm_num) P.hμ

lemma two_le_halfL (P : FourierCarryParams) : 2 ≤ P.halfL := by
  have := P.two_mul_halfL; have := P.four_le_L; omega

lemma r_mul_halfL (P : FourierCarryParams) : P.r * P.halfL = P.m :=
  Nat.div_mul_cancel P.hm_dvd

lemma mod_le_two_pow_w (P : FourierCarryParams) : P.mod ≤ 2 ^ P.w := by
  unfold mod w
  rw [pow_succ']
  have : 1 ≤ 2 ^ P.m := Nat.one_le_two_pow
  omega

lemma j_lt_La_mul_k (P : FourierCarryParams) : P.j < P.La * P.k := by
  unfold La
  have h1 := Nat.div_add_mod P.j P.k
  have h2 := Nat.mod_lt P.j P.hk
  rw [Nat.add_mul, one_mul, mul_comm (P.j / P.k) P.k]
  omega

lemma d_sub_j_le_Lb_mul_k (P : FourierCarryParams) : P.d - P.j ≤ P.Lb * P.k := by
  unfold Lb
  have h1 := Nat.div_add_mod (P.d - P.j + P.k - 1) P.k
  have h2 := Nat.mod_lt (P.d - P.j + P.k - 1) P.hk
  rw [mul_comm] at h1
  omega

/-- **Zero-Wrap Limb Budget:** `d <= L * k` alone unconditionally implies `La + Lb - 1 <= L`
for EVERY bit-length slice `1 <= j <= d - 2`! -/
lemma La_add_Lb_sub_one_le_L (P : FourierCarryParams) : P.La + P.Lb - 1 ≤ P.L := by
  unfold La Lb L
  set q1 := P.j / P.k
  set r1 := P.j % P.k
  set q2 := (P.d - P.j) / P.k
  set r2 := (P.d - P.j) % P.k
  have h1 : P.k * q1 + r1 = P.j := Nat.div_add_mod P.j P.k
  have h2 : P.k * q2 + r2 = P.d - P.j := Nat.div_add_mod (P.d - P.j) P.k
  have hr1 : r1 < P.k := Nat.mod_lt P.j P.hk
  have hr2 : r2 < P.k := Nat.mod_lt (P.d - P.j) P.hk
  have hdj : P.j + (P.d - P.j) = P.d := by have := P.hjd; have := P.hd; omega
  have hLk : P.d ≤ 2 ^ P.μ * P.k := P.hLk
  have hLb_eq : (P.d - P.j + P.k - 1) / P.k = if r2 = 0 then q2 else q2 + 1 := by
    by_cases hr : r2 = 0
    · simp only [hr, ↓reduceIte]
      have hnum : P.d - P.j + P.k - 1 = (P.k - 1) + P.k * q2 := by omega
      rw [hnum, Nat.add_mul_div_left _ _ P.hk, Nat.div_eq_of_lt (by omega : P.k - 1 < P.k), zero_add]
    · simp only [hr, ↓reduceIte]
      have hnum : P.d - P.j + P.k - 1 = (r2 - 1) + P.k * (q2 + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [hnum, Nat.add_mul_div_left _ _ P.hk, Nat.div_eq_of_lt (by omega : r2 - 1 < P.k), zero_add]
  have hsum_d : (q1 + q2) * P.k + r1 + r2 = P.d := by
    calc (q1 + q2) * P.k + r1 + r2 = (P.k * q1 + r1) + (P.k * q2 + r2) := by ring
      _ = P.j + (P.d - P.j) := by rw [h1, h2]
      _ = P.d := hdj
  rw [hLb_eq]
  split_ifs with hr
  · have hmul : (q1 + q2) * P.k ≤ 2 ^ P.μ * P.k := by omega
    have hle : q1 + q2 ≤ 2 ^ P.μ := Nat.le_of_mul_le_mul_right hmul P.hk
    change 1 + q1 + q2 - 1 ≤ 2 ^ P.μ
    have heq : 1 + q1 + q2 - 1 = q1 + q2 := by
      rw [Nat.add_comm 1 q1, Nat.add_assoc, Nat.add_comm 1 q2, ← Nat.add_assoc, Nat.add_sub_cancel]
    rw [heq]; exact hle
  · have hmul : (q1 + q2) * P.k < 2 ^ P.μ * P.k := by omega
    have hlt : q1 + q2 < 2 ^ P.μ := Nat.lt_of_mul_lt_mul_right hmul
    change 1 + q1 + (q2 + 1) - 1 ≤ 2 ^ P.μ
    have heq : 1 + q1 + (q2 + 1) - 1 = q1 + q2 + 1 := by
      rw [Nat.add_comm 1 q1, ← Nat.add_assoc, Nat.add_sub_cancel]; ring
    rw [heq]; exact hlt

lemma La_le_L (P : FourierCarryParams) : P.La ≤ P.L := by
  have := P.La_add_Lb_sub_one_le_L; have := P.Lb_pos; omega

lemma Lb_le_L (P : FourierCarryParams) : P.Lb ≤ P.L := by
  have := P.La_add_Lb_sub_one_le_L; have := P.La_pos; omega

lemma min_La_Lb_le_halfL (P : FourierCarryParams) : min P.La P.Lb ≤ P.halfL := by
  have h1 := P.La_add_Lb_sub_one_le_L
  have h2 := P.two_mul_halfL
  have := P.La_pos; have := P.Lb_pos
  omega

lemma B_carry_pos (P : FourierCarryParams) : 0 < P.B_carry := by
  unfold B_carry
  have h1 : 0 < min P.La P.Lb := lt_min P.La_pos P.Lb_pos
  have h2 : 0 < 2 ^ P.k := Nat.two_pow_pos P.k
  exact Nat.mul_pos h1 h2

lemma B_carry_lt_mod (P : FourierCarryParams) : P.B_carry < P.mod := by
  unfold B_carry mod
  have hm := P.hm_bound
  change min P.La P.Lb * 2 ^ (2 * P.k) ≤ 2 ^ P.m at hm
  have hpow : 2 ^ P.k ≤ 2 ^ (2 * P.k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : min P.La P.Lb * 2 ^ P.k ≤ min P.La P.Lb * 2 ^ (2 * P.k) :=
    Nat.mul_le_mul_left _ hpow
  omega

lemma two_pow_k_lt_mod (P : FourierCarryParams) : 2 ^ P.k < P.mod := by
  have h1 : 1 ≤ min P.La P.Lb := Nat.le_min.mpr ⟨P.La_pos, P.Lb_pos⟩
  have h2 : 2 ^ P.k ≤ P.B_carry := by
    unfold B_carry
    exact Nat.le_mul_of_pos_left _ h1
  exact lt_of_le_of_lt h2 P.B_carry_lt_mod

/-- Principal `L`-th root of unity `omega = 2^(m / halfL)` in `ZMod (2^m + 1)`. -/
def ω (P : FourierCarryParams) : ZMod P.mod := (2 : ZMod P.mod) ^ P.r

/-- Inverse root `omega_inv = omega^(L - 1)` in `ZMod (2^m + 1)`. -/
def ω_inv (P : FourierCarryParams) : ZMod P.mod := P.ω ^ (P.L - 1)

/-- Explicit inverse of `2^nu` in `ZMod (2^m + 1)`. -/
def pow2Inv (P : FourierCarryParams) (ν : ℕ) : ZMod P.mod :=
  (-((2 : ZMod P.mod) ^ (P.m - 1))) ^ ν

def L_inv (P : FourierCarryParams) : ZMod P.mod := P.pow2Inv P.μ
def L1_inv (P : FourierCarryParams) : ZMod P.mod := P.pow2Inv ((P.μ + 1) / 2)

lemma two_pow_m_eq_neg_one (P : FourierCarryParams) : (2 : ZMod P.mod) ^ P.m = -1 := by
  have h0 : ((2 ^ P.m + 1 : ℕ) : ZMod P.mod) = 0 := ZMod.natCast_self P.mod
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma ω_pow_halfL (P : FourierCarryParams) : P.ω ^ P.halfL = -1 := by
  unfold ω
  rw [← pow_mul, P.r_mul_halfL]
  exact P.two_pow_m_eq_neg_one

lemma ω_pow_L (P : FourierCarryParams) : P.ω ^ P.L = 1 := by
  rw [← P.two_mul_halfL, mul_comm, pow_mul, P.ω_pow_halfL]
  norm_num

lemma ω_mul_ω_inv (P : FourierCarryParams) : P.ω * P.ω_inv = 1 := by
  unfold ω_inv
  rw [← pow_succ', show P.L - 1 + 1 = P.L by have := P.L_pos; omega]
  exact P.ω_pow_L

lemma ω_inv_pow_halfL (P : FourierCarryParams) : P.ω_inv ^ P.halfL = -1 := by
  unfold ω_inv
  rw [← pow_mul, mul_comm, pow_mul, P.ω_pow_halfL]
  have hodd : Odd (P.L - 1) := by
    have h1 := P.two_mul_halfL; have h2 := P.two_le_halfL
    exact ⟨P.halfL - 1, by omega⟩
  exact hodd.neg_one_pow

lemma ω_inv_pow_L (P : FourierCarryParams) : P.ω_inv ^ P.L = 1 := by
  rw [← P.two_mul_halfL, mul_comm, pow_mul, P.ω_inv_pow_halfL]
  norm_num

lemma pow_mod_L_of_pow_L_eq_one (P : FourierCarryParams) {ζ : ZMod P.mod}
    (hζ : ζ ^ P.L = 1) (n : ℕ) : ζ ^ (n % P.L) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n P.L]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

lemma pow2_mul_pow2Inv (P : FourierCarryParams) (ν : ℕ) :
    ((2 ^ ν : ℕ) : ZMod P.mod) * P.pow2Inv ν = 1 := by
  unfold pow2Inv
  push_cast
  rw [← mul_pow]
  have hstep : (2 : ZMod P.mod) * -((2 : ZMod P.mod) ^ (P.m - 1)) = 1 := by
    have hm1 : P.m - 1 + 1 = P.m := by have := P.hm_ge4; omega
    calc (2 : ZMod P.mod) * -((2 : ZMod P.mod) ^ (P.m - 1))
        = -((2 : ZMod P.mod) ^ (P.m - 1 + 1)) := by rw [pow_succ']; ring
      _ = -((2 : ZMod P.mod) ^ P.m) := by rw [hm1]
      _ = -(-1) := by rw [P.two_pow_m_eq_neg_one]
      _ = 1 := by ring
  rw [hstep, one_pow]

/-- Generic `2^nu`-point DFT orthogonality in composite Fermat ring `ZMod (2^m + 1)`. -/
lemma dft_orthogonality_pow2 (P : FourierCarryParams) {ν : ℕ} (hν : 1 ≤ ν)
    {ζ : ZMod P.mod} (hζ : ζ ^ (2 ^ (ν - 1)) = -1)
    {n : ℕ} (hn0 : 0 < n) (hnL : n < 2 ^ ν) :
    ∑ t : Fin (2 ^ ν), (ζ ^ n) ^ t.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => (ζ ^ n) ^ t), geom_sum_pow_two_eq_prod]
  obtain ⟨s, u, hu, hnu⟩ := exists_odd_mul_two_pow hn0
  have hs_lt : s < ν := by
    by_contra hge
    have hge' : ν ≤ s := not_lt.mp hge
    have h1 : 2 ^ ν ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hge'
    have hu1 : 1 ≤ u := by obtain ⟨c, rfl⟩ := hu; omega
    have : 2 ^ ν ≤ n := by rw [hnu]; exact le_trans h1 (Nat.le_mul_of_pos_right _ hu1)
    omega
  set idx := ν - 1 - s
  have hidx : idx ∈ Finset.range ν := Finset.mem_range.mpr (by omega)
  refine Finset.prod_eq_zero hidx ?_
  have hexp : n * 2 ^ idx = 2 ^ (ν - 1) * u := by
    rw [hnu]
    calc 2 ^ s * u * 2 ^ idx = (2 ^ s * 2 ^ idx) * u := by ring
      _ = 2 ^ (s + idx) * u := by rw [← pow_add]
      _ = 2 ^ (ν - 1) * u := by congr 2; omega
  rw [← pow_mul, hexp, pow_mul, hζ, hu.neg_one_pow]
  ring

/-- Generic `2^nu`-point DFT inversion in `ZMod (2^m + 1)`.
Works in BOTH forward-then-inverse and inverse-then-forward directions by swapping `(ζ, ζ_inv)`. -/
theorem idft_dft_pow2 (P : FourierCarryParams) {ν : ℕ} (hν : 1 ≤ ν)
    {ζ ζ_inv : ZMod P.mod} (hmul : ζ * ζ_inv = 1)
    (hζ : ζ ^ (2 ^ (ν - 1)) = -1) (hζi : ζ_inv ^ (2 ^ (ν - 1)) = -1)
    (v : Fin (2 ^ ν) → ZMod P.mod) (ell : Fin (2 ^ ν)) :
    P.pow2Inv ν * dft (2 ^ ν) ζ_inv (dft (2 ^ ν) ζ v) ell = v ell := by
  unfold dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin (2 ^ ν),
      ∑ k : Fin (2 ^ ν), v j * ζ ^ (k.val * j.val) * ζ_inv ^ (ell.val * k.val) =
        if j = ell then ((2 ^ ν : ℕ) : ZMod P.mod) * v ell else 0 := by
    intro j
    have hfactor :
        ∑ k : Fin (2 ^ ν), v j * ζ ^ (k.val * j.val) * ζ_inv ^ (ell.val * k.val) =
          v j * ∑ k : Fin (2 ^ ν), (ζ ^ j.val * ζ_inv ^ ell.val) ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k.val j.val, mul_assoc]
    rw [hfactor]
    by_cases hje : j = ell
    · subst hje
      simp only [↓reduceIte]
      have hone : ζ ^ j.val * ζ_inv ^ j.val = 1 := by
        rw [← mul_pow, hmul, one_pow]
      simp [hone, mul_comm]
    · simp only [hje, ↓reduceIte]
      have hsum0 : ∑ k : Fin (2 ^ ν), (ζ ^ j.val * ζ_inv ^ ell.val) ^ k.val = 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hje) with hlt | hgt
        · have hbase : ζ ^ j.val * ζ_inv ^ ell.val = ζ_inv ^ (ell.val - j.val) := by
            have heq : ell.val = j.val + (ell.val - j.val) := by omega
            conv_lhs => rw [heq, pow_add]
            rw [← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]
          rw [hbase]
          exact P.dft_orthogonality_pow2 hν hζi (by omega) (by omega)
        · have hbase : ζ ^ j.val * ζ_inv ^ ell.val = ζ ^ (j.val - ell.val) := by
            have heq : j.val = ell.val + (j.val - ell.val) := by omega
            conv_lhs => rw [heq, pow_add]
            calc ζ ^ ell.val * ζ ^ (j.val - ell.val) * ζ_inv ^ ell.val
                = (ζ ^ ell.val * ζ_inv ^ ell.val) * ζ ^ (j.val - ell.val) := by ring
              _ = 1 * ζ ^ (j.val - ell.val) := by rw [← mul_pow, hmul, one_pow]
              _ = ζ ^ (j.val - ell.val) := one_mul _
          rw [hbase]
          exact P.dft_orthogonality_pow2 hν hζ (by omega) (by omega)
      rw [hsum0, mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc P.pow2Inv ν * (((2 ^ ν : ℕ) : ZMod P.mod) * v ell)
      = (((2 ^ ν : ℕ) : ZMod P.mod) * P.pow2Inv ν) * v ell := by ring
    _ = 1 * v ell := by rw [P.pow2_mul_pow2Inv ν]
    _ = v ell := one_mul _

theorem idft_dft (P : FourierCarryParams) (c : Fin P.L → ZMod P.mod) (ell : Fin P.L) :
    P.L_inv * dft P.L P.ω_inv (dft P.L P.ω c) ell = c ell :=
  P.idft_dft_pow2 (by have := P.hμ; omega) P.ω_mul_ω_inv P.ω_pow_halfL P.ω_inv_pow_halfL c ell

theorem dft_cyclicConv (P : FourierCarryParams) (a b : Fin P.L → ZMod P.mod) (k : Fin P.L) :
    dft P.L P.ω (cyclicConv P.L a b) k = dft P.L P.ω a k * dft P.L P.ω b k := by
  unfold dft cyclicConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap :
      ∑ p : Fin P.L, ∑ ell : Fin P.L,
          ∑ q : Fin P.L, (if (p.val + q.val) % P.L = ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) =
      ∑ p : Fin P.L, ∑ q : Fin P.L,
          ∑ ell : Fin P.L, (if (p.val + q.val) % P.L = ell.val then a p * b q else 0) * P.ω ^ (k.val * ell.val) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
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
      have hne' : (p.val + q.val) % P.L ≠ ell.val := fun heq => hne (Fin.ext heq.symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ ell0) hmem
  simp_rw [hinner]
  refine Finset.sum_congr rfl (fun p _ => (Finset.mul_sum _ _ _).symm)

/-- Cyclic right-shift `(shiftRight v)(ell) = v((ell + L - 1) % L)`. -/
def shiftRight (P : FourierCarryParams) (v : Fin P.L → ZMod P.mod) (ell : Fin P.L) : ZMod P.mod :=
  v ⟨(ell.val + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩

/-- **Fourier-Carry Shift Theorem:** `DFT(shiftRight v)(r) = omega^r * DFT(v)(r)`. -/
theorem dft_shiftRight (P : FourierCarryParams) (v : Fin P.L → ZMod P.mod) (r : Fin P.L) :
    dft P.L P.ω (P.shiftRight v) r = P.ω ^ r.val * dft P.L P.ω v r := by
  unfold dft shiftRight
  let e : Fin P.L ≃ Fin P.L :=
    { toFun := fun ell => ⟨(ell.val + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩
      invFun := fun u => ⟨(u.val + 1) % P.L, Nat.mod_lt _ P.L_pos⟩
      left_inv := fun ell => by
        ext; dsimp only
        have h1 := ell.isLt; have hL := P.L_pos
        by_cases h0 : ell.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : P.L - 1 < P.L),
            show P.L - 1 + 1 = P.L by omega, Nat.mod_self]
        · have hsub : (ell.val + P.L - 1) % P.L = ell.val - 1 := by
            rw [show ell.val + P.L - 1 = (ell.val - 1) + P.L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show ell.val - 1 + 1 = ell.val by omega, Nat.mod_eq_of_lt h1]
      right_inv := fun u => by
        ext; dsimp only
        have h1 := u.isLt; have hL := P.L_pos
        by_cases hlast : u.val + 1 = P.L
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : u.val + 1 < P.L),
            show u.val + 1 + P.L - 1 = u.val + P.L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h1] }
  rw [← Equiv.sum_comp e.symm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have h1 : e (e.symm u) = u := e.apply_symm_apply u
  change v (e (e.symm u)) * P.ω ^ (r.val * ((u.val + 1) % P.L)) =
    P.ω ^ r.val * (v u * P.ω ^ (r.val * u.val))
  rw [h1]
  have hpow : P.ω ^ (r.val * ((u.val + 1) % P.L)) = P.ω ^ r.val * P.ω ^ (r.val * u.val) := by
    rw [pow_mul', P.pow_mod_L_of_pow_L_eq_one P.ω_pow_L (u.val + 1), ← pow_mul',
      mul_add, mul_one, pow_add, mul_comm]
  rw [hpow]; ring

/-! ### 2. Bijective Local `L1`-Point Stage-1 DFT & 2-Stage Bailey Factorization -/

def idxIn (P : FourierCarryParams) (i : Fin P.L2) (u : Fin P.L1) : Fin P.L :=
  ⟨i.val + P.L2 * u.val, by
    have := i.isLt; have := u.isLt; have := P.L2_mul_L1; nlinarith⟩

def idxOut (P : FourierCarryParams) (s : Fin P.L2) (t : Fin P.L1) : Fin P.L :=
  ⟨s.val * P.L1 + t.val, by
    have := s.isLt; have := t.isLt; have := P.L2_mul_L1; nlinarith⟩

def equivIn (P : FourierCarryParams) : Fin P.L2 × Fin P.L1 ≃ Fin P.L where
  toFun p := P.idxIn p.1 p.2
  invFun ell :=
    (⟨ell.val % P.L2, Nat.mod_lt _ P.L2_pos⟩,
     ⟨ell.val / P.L2, Nat.div_lt_of_lt_mul (P.L2_mul_L1.symm ▸ ell.isLt)⟩)
  left_inv p := by
    rcases p with ⟨i, u⟩
    ext
    · simp only [idxIn]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · simp only [idxIn]; rw [Nat.add_mul_div_left _ _ P.L2_pos, Nat.div_eq_of_lt i.isLt, zero_add]
  right_inv ell := by
    ext; simp only [idxIn]; exact Nat.mod_add_div ell.val P.L2

def equivOut (P : FourierCarryParams) : Fin P.L2 × Fin P.L1 ≃ Fin P.L where
  toFun p := P.idxOut p.1 p.2
  invFun ell :=
    (⟨ell.val / P.L1, Nat.div_lt_of_lt_mul (P.L1_mul_L2.symm ▸ ell.isLt)⟩,
     ⟨ell.val % P.L1, Nat.mod_lt _ P.L1_pos⟩)
  left_inv p := by
    rcases p with ⟨s, t⟩
    ext
    · simp only [idxOut]; rw [mul_comm s.val P.L1, Nat.mul_add_div P.L1_pos, Nat.div_eq_of_lt t.isLt, add_zero]
    · simp only [idxOut]; rw [mul_comm s.val P.L1, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  right_inv ell := by
    ext; simp only [idxOut]; rw [mul_comm]; exact Nat.div_add_mod ell.val P.L1

/-- Stage-1 forward `L1`-point DFT + twiddle on column `i : Fin L2`. -/
def fcFwd1 (P : FourierCarryParams) (col : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (t : Fin P.L1) : ZMod P.mod :=
  (∑ u : Fin P.L1, col u * (P.ω ^ P.L2) ^ (t.val * u.val)) * P.ω ^ (i.val * t.val)

/-- Exact inverse of `fcFwd1` computed strictly locally inside `Fwd1(st, i)`. -/
def fcInvFwd1 (P : FourierCarryParams) (row : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (u : Fin P.L1) : ZMod P.mod :=
  P.L1_inv * ∑ t : Fin P.L1, (row t * P.ω_inv ^ (i.val * t.val)) * (P.ω_inv ^ P.L2) ^ (u.val * t.val)

/-- Stage-2 forward `L2`-point DFT computed strictly locally inside `M_t`. -/
def fcFwd2 (P : FourierCarryParams) (col : Fin P.L2 → ZMod P.mod) (s : Fin P.L2) : ZMod P.mod :=
  ∑ i : Fin P.L2, col i * (P.ω ^ P.L1) ^ (s.val * i.val)

private lemma ωL2_mul_inv (P : FourierCarryParams) :
    P.ω ^ P.L2 * P.ω_inv ^ P.L2 = 1 := by
  rw [← mul_pow, P.ω_mul_ω_inv, one_pow]

private lemma ωL2_pow_halfL1 (P : FourierCarryParams) :
    (P.ω ^ P.L2) ^ (2 ^ ((P.μ + 1) / 2 - 1)) = -1 := by
  rw [← pow_mul]
  have hexp : P.L2 * 2 ^ ((P.μ + 1) / 2 - 1) = P.halfL := by
    unfold L2 halfL
    rw [← pow_add]
    congr 1; have := P.hμ; omega
  rw [hexp]; exact P.ω_pow_halfL

private lemma ωInvL2_pow_halfL1 (P : FourierCarryParams) :
    (P.ω_inv ^ P.L2) ^ (2 ^ ((P.μ + 1) / 2 - 1)) = -1 := by
  rw [← pow_mul]
  have hexp : P.L2 * 2 ^ ((P.μ + 1) / 2 - 1) = P.halfL := by
    unfold L2 halfL
    rw [← pow_add]
    congr 1; have := P.hμ; omega
  rw [hexp]; exact P.ω_inv_pow_halfL

/-- Left inverse: `fcInvFwd1 (fcFwd1 col i) i = col`. -/
theorem fcInvFwd1_fcFwd1 (P : FourierCarryParams) (col : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (u : Fin P.L1) :
    P.fcInvFwd1 (P.fcFwd1 col i) i u = col u := by
  unfold fcInvFwd1 fcFwd1 L1_inv
  have hcancel : ∀ t : Fin P.L1,
      (∑ j : Fin P.L1, col j * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val) *
          P.ω_inv ^ (i.val * t.val) =
        dft P.L1 (P.ω ^ P.L2) col t := by
    intro t
    rw [mul_assoc, ← mul_pow, P.ω_mul_ω_inv, one_pow, mul_one]
    rfl
  simp_rw [hcancel]
  exact P.idft_dft_pow2 (by have := P.hμ; omega) P.ωL2_mul_inv P.ωL2_pow_halfL1 P.ωInvL2_pow_halfL1 col u

/-- Right inverse: `fcFwd1 (fcInvFwd1 row i) i = row` (proving `fcFwd1` is a BIJECTION!). -/
theorem fcFwd1_fcInvFwd1 (P : FourierCarryParams) (row : Fin P.L1 → ZMod P.mod)
    (i : Fin P.L2) (t : Fin P.L1) :
    P.fcFwd1 (P.fcInvFwd1 row i) i t = row t := by
  unfold fcFwd1 fcInvFwd1 L1_inv
  let untwid : Fin P.L1 → ZMod P.mod := fun k => row k * P.ω_inv ^ (i.val * k.val)
  have hsum :
      ∑ u : Fin P.L1,
          (P.pow2Inv ((P.μ + 1) / 2) * dft P.L1 (P.ω_inv ^ P.L2) untwid u) *
            (P.ω ^ P.L2) ^ (t.val * u.val) =
        untwid t := by
    have hfactor :
        ∑ u : Fin P.L1,
            (P.pow2Inv ((P.μ + 1) / 2) * dft P.L1 (P.ω_inv ^ P.L2) untwid u) *
              (P.ω ^ P.L2) ^ (t.val * u.val) =
          P.pow2Inv ((P.μ + 1) / 2) * dft P.L1 (P.ω ^ P.L2) (dft P.L1 (P.ω_inv ^ P.L2) untwid) t := by
      unfold dft
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [hfactor]
    have hmul' : P.ω_inv ^ P.L2 * P.ω ^ P.L2 = 1 := by rw [mul_comm]; exact P.ωL2_mul_inv
    exact P.idft_dft_pow2 (by have := P.hμ; omega) hmul' P.ωInvL2_pow_halfL1 P.ωL2_pow_halfL1 untwid t
  change (∑ u : Fin P.L1,
      (P.pow2Inv ((P.μ + 1) / 2) * dft P.L1 (P.ω_inv ^ P.L2) untwid u) *
        (P.ω ^ P.L2) ^ (t.val * u.val)) * P.ω ^ (i.val * t.val) = row t
  rw [hsum]
  change row t * P.ω_inv ^ (i.val * t.val) * P.ω ^ (i.val * t.val) = row t
  rw [mul_assoc, ← mul_pow, mul_comm P.ω_inv P.ω, P.ω_mul_ω_inv, one_pow, mul_one]

/-- 2-stage Bailey forward identity: `fcFwd2 (fcFwd1 x) = DFT(x)`. -/
theorem fcFwd2_fcFwd1_eq_dft (P : FourierCarryParams) (x : Fin P.L → ZMod P.mod)
    (s : Fin P.L2) (t : Fin P.L1) :
    P.fcFwd2 (fun i => P.fcFwd1 (fun u => x (P.idxIn i u)) i t) s =
      dft P.L P.ω x (P.idxOut s t) := by
  unfold fcFwd2 fcFwd1 dft
  rw [← Equiv.sum_comp P.equivIn, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp only
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  change x (P.idxIn i u) * (P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) *
      (P.ω ^ P.L1) ^ (s.val * i.val) =
    x (P.idxIn i u) * P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * u.val))
  have hpow :
      (P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) * (P.ω ^ P.L1) ^ (s.val * i.val) =
        P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * u.val)) := by
    have hexp :
        (s.val * P.L1 + t.val) * (i.val + P.L2 * u.val) =
          (P.L2 * (t.val * u.val) + i.val * t.val + P.L1 * (s.val * i.val)) +
            P.L * (s.val * u.val) := by
      rw [← P.L1_mul_L2]; ring
    rw [hexp, pow_add, pow_mul P.ω P.L, P.ω_pow_L, one_pow, mul_one, pow_add, pow_add]
    simp only [← pow_mul]
  calc x (P.idxIn i u) * (P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) *
        (P.ω ^ P.L1) ^ (s.val * i.val)
      = x (P.idxIn i u) *
          ((P.ω ^ P.L2) ^ (t.val * u.val) * P.ω ^ (i.val * t.val) * (P.ω ^ P.L1) ^ (s.val * i.val)) := by
        ring
    _ = x (P.idxIn i u) * P.ω ^ ((s.val * P.L1 + t.val) * (i.val + P.L2 * u.val)) := by rw [hpow]

/-! ### 3. Zero-Wrap Linear Convolution, Exact Carry Sequence, and Fourier-Carry Equivalence -/

/-- Length-`L` limb vector of `x` in `ZMod P.mod`. -/
def limbVec (P : FourierCarryParams) (x : ℕ) : Fin P.L → ZMod P.mod :=
  fun ell => (limbVal P.k x ell.val : ZMod P.mod)

/-- Exact integer linear convolution of two limb tables `(aL, bL)` supported on `[0, La)` and `[0, Lb)`. -/
def natLinConvOf (P : FourierCarryParams) (aL bL : ℕ → ℕ) (ell : ℕ) : ℕ :=
  ∑ p ∈ Finset.range P.La, ∑ q ∈ Finset.range P.Lb, if p + q = ell then aL p * bL q else 0

/-- Exact integer linear convolution of `k`-bit limbs of `(a, b)`. -/
def natLinConv (P : FourierCarryParams) (a b : ℕ) (ell : ℕ) : ℕ :=
  P.natLinConvOf (limbVal P.k a) (limbVal P.k b) ell

/-- Tight upper bound `natLinConvOf aL bL ell <= min(La, Lb) * (2^k - 1)^2`. -/
lemma natLinConvOf_le (P : FourierCarryParams) {aL bL : ℕ → ℕ}
    (ha : ∀ p < P.La, aL p < 2 ^ P.k) (hb : ∀ q < P.Lb, bL q < 2 ^ P.k) (ell : ℕ) :
    P.natLinConvOf aL bL ell ≤ min P.La P.Lb * (2 ^ P.k - 1) ^ 2 := by
  unfold natLinConvOf
  by_cases hle : P.La ≤ P.Lb
  · rw [min_eq_left hle]
    calc ∑ p ∈ Finset.range P.La, ∑ q ∈ Finset.range P.Lb, (if p + q = ell then aL p * bL q else 0)
        ≤ ∑ _p ∈ Finset.range P.La, (2 ^ P.k - 1) ^ 2 := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rw [Finset.mem_range] at hp
          by_cases hq : p ≤ ell ∧ ell - p < P.Lb
          · rw [Finset.sum_eq_single (ell - p)]
            · simp only [show p + (ell - p) = ell by omega, ↓reduceIte]
              have h1 : aL p ≤ 2 ^ P.k - 1 := by have := ha p hp; omega
              have h2 : bL (ell - p) ≤ 2 ^ P.k - 1 := by have := hb (ell - p) hq.2; omega
              rw [sq]; exact Nat.mul_le_mul h1 h2
            · intro q _ hne; simp [show p + q ≠ ell by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr hq.2) hnot
          · have h0 : ∑ q ∈ Finset.range P.Lb, (if p + q = ell then aL p * bL q else 0) = 0 := by
              refine Finset.sum_eq_zero (fun q hqm => ?_)
              rw [Finset.mem_range] at hqm
              simp [show p + q ≠ ell by omega]
            rw [h0]; exact Nat.zero_le _
      _ = P.La * (2 ^ P.k - 1) ^ 2 := by simp
  · rw [min_eq_right (le_of_not_ge hle), Finset.sum_comm]
    calc ∑ q ∈ Finset.range P.Lb, ∑ p ∈ Finset.range P.La, (if p + q = ell then aL p * bL q else 0)
        ≤ ∑ _q ∈ Finset.range P.Lb, (2 ^ P.k - 1) ^ 2 := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          rw [Finset.mem_range] at hq
          by_cases hp : q ≤ ell ∧ ell - q < P.La
          · rw [Finset.sum_eq_single (ell - q)]
            · simp only [show ell - q + q = ell by omega, ↓reduceIte]
              have h1 : aL (ell - q) ≤ 2 ^ P.k - 1 := by have := ha (ell - q) hp.2; omega
              have h2 : bL q ≤ 2 ^ P.k - 1 := by have := hb q hq; omega
              rw [sq]; exact Nat.mul_le_mul h1 h2
            · intro p _ hne; simp [show p + q ≠ ell by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr hp.2) hnot
          · have h0 : ∑ p ∈ Finset.range P.La, (if p + q = ell then aL p * bL q else 0) = 0 := by
              refine Finset.sum_eq_zero (fun p hpm => ?_)
              rw [Finset.mem_range] at hpm
              simp [show p + q ≠ ell by omega]
            rw [h0]; exact Nat.zero_le _
      _ = P.Lb * (2 ^ P.k - 1) ^ 2 := by simp

/-- Zero cyclic wrap: `cyclicConv` of limb vectors supported on `[0, La)` and `[0, Lb)` equals
the exact integer linear convolution cast into `ZMod P.mod`. -/
lemma cyclicConv_eq_natLinConvOf (P : FourierCarryParams) (aL bL : Fin P.L → ℕ)
    (ha0 : ∀ p : Fin P.L, P.La ≤ p.val → aL p = 0)
    (hb0 : ∀ q : Fin P.L, P.Lb ≤ q.val → bL q = 0)
    (ell : Fin P.L) :
    cyclicConv P.L (fun p => (aL p : ZMod P.mod)) (fun q => (bL q : ZMod P.mod)) ell =
      (P.natLinConvOf (fun p => if hp : p < P.L then aL ⟨p, hp⟩ else 0)
        (fun q => if hq : q < P.L then bL ⟨q, hq⟩ else 0) ell.val : ZMod P.mod) := by
  unfold cyclicConv natLinConvOf
  push_cast
  have h1 :
      (∑ x : Fin P.L, ∑ y : Fin P.L,
        if (x.val + y.val) % P.L = ell.val then (aL x : ZMod P.mod) * (bL y : ZMod P.mod) else 0) =
      ∑ x ∈ Finset.range P.L, ∑ y ∈ Finset.range P.L,
        if (x + y) % P.L = ell.val then
          (if hx : x < P.L then (aL ⟨x, hx⟩ : ZMod P.mod) else 0) *
          (if hy : y < P.L then (bL ⟨y, hy⟩ : ZMod P.mod) else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun y _ => by simp)
  rw [h1, ← Finset.sum_subset (Finset.range_mono P.La_le_L)]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    have hpL : p < P.L := lt_of_lt_of_le hp P.La_le_L
    simp only [hpL, ↓reduceDIte]
    rw [← Finset.sum_subset (Finset.range_mono P.Lb_le_L)]
    · refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mem_range] at hq
      have hqL : q < P.L := lt_of_lt_of_le hq P.Lb_le_L
      have hsum_lt : p + q < P.L := by have := P.La_add_Lb_sub_one_le_L; omega
      simp only [hqL, ↓reduceDIte, Nat.mod_eq_of_lt hsum_lt]
    · intro q hqL hqnot
      rw [Finset.mem_range] at hqL hqnot
      have hqb : P.Lb ≤ q := not_lt.mp hqnot
      simp [hqL, hb0 ⟨q, hqL⟩ hqb]
  · intro p hpL hpnot
    rw [Finset.mem_range] at hpL hpnot
    have hpa : P.La ≤ p := not_lt.mp hpnot
    refine Finset.sum_eq_zero (fun q _ => by simp [hpL, ha0 ⟨p, hpL⟩ hpa])

/-- Weighted sum of `natLinConvOf` recovers the exact product of the two `2^k`-ary numbers. -/
lemma sum_natLinConvOf_eq_mul (P : FourierCarryParams) (aL bL : ℕ → ℕ) :
    ∑ ell ∈ Finset.range P.L, P.natLinConvOf aL bL ell * 2 ^ (ell * P.k) =
      (∑ p ∈ Finset.range P.La, aL p * 2 ^ (p * P.k)) *
      (∑ q ∈ Finset.range P.Lb, bL q * 2 ^ (q * P.k)) := by
  unfold natLinConvOf
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap :
      ∑ p ∈ Finset.range P.La, ∑ ell ∈ Finset.range P.L,
          ∑ q ∈ Finset.range P.Lb, (if p + q = ell then aL p * bL q else 0) * 2 ^ (ell * P.k) =
      ∑ p ∈ Finset.range P.La, ∑ q ∈ Finset.range P.Lb,
          ∑ ell ∈ Finset.range P.L, (if p + q = ell then aL p * bL q else 0) * 2 ^ (ell * P.k) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_range] at hp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have hlt : p + q < P.L := by have := P.La_add_Lb_sub_one_le_L; omega
  rw [Finset.sum_eq_single (p + q)]
  · simp only [↓reduceIte, Nat.add_mul, pow_add]; ring
  · intro ell _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot

/-- Exact carry sequence `fcCarrySeq a b n` (`fcCarrySeq 0 = 0`, `fcCarrySeq (n+1) = (c_n + carry_n) / 2^k`). -/
def fcCarrySeq (P : FourierCarryParams) (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (P.natLinConv a b n + P.fcCarrySeq a b n) / 2 ^ P.k

/-- Every carry in `fcCarrySeq` is strictly less than `B_carry = min(La, Lb) * 2^k`. -/
lemma fcCarrySeq_lt (P : FourierCarryParams) (a b n : ℕ) :
    P.fcCarrySeq a b n < P.B_carry := by
  induction n with
  | zero => exact P.B_carry_pos
  | succ n ih =>
    unfold fcCarrySeq
    have hc : P.natLinConv a b n ≤ min P.La P.Lb * (2 ^ P.k - 1) ^ 2 :=
      P.natLinConvOf_le (fun _ _ => limbVal_lt _ _ _) (fun _ _ => limbVal_lt _ _ _) n
    have h2k_pos : 0 < 2 ^ P.k := Nat.two_pow_pos P.k
    have h2k_ge2 : 2 ≤ 2 ^ P.k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ P.k := Nat.pow_le_pow_right (by norm_num) P.hk
    have hlt_mul : P.natLinConv a b n + P.fcCarrySeq a b n < P.B_carry * 2 ^ P.k := by
      unfold B_carry at ih ⊢
      have hmin_pos : 1 ≤ min P.La P.Lb := Nat.le_min.mpr ⟨P.La_pos, P.Lb_pos⟩
      have hsq : (2 ^ P.k - 1) ^ 2 + 2 ^ P.k ≤ 2 ^ P.k * 2 ^ P.k := by
        zify [show 1 ≤ 2 ^ P.k by omega]
        nlinarith
      calc P.natLinConv a b n + P.fcCarrySeq a b n
          < min P.La P.Lb * (2 ^ P.k - 1) ^ 2 + min P.La P.Lb * 2 ^ P.k := by omega
        _ = min P.La P.Lb * ((2 ^ P.k - 1) ^ 2 + 2 ^ P.k) := by ring
        _ ≤ min P.La P.Lb * (2 ^ P.k * 2 ^ P.k) := Nat.mul_le_mul_left _ hsq
        _ = min P.La P.Lb * 2 ^ P.k * 2 ^ P.k := by ring
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

/-- Prefix carry-chain invariant. -/
lemma fcCarrySeq_invariant (P : FourierCarryParams) (a b : ℕ) :
    ∀ n : ℕ,
      ∑ ell ∈ Finset.range n, P.natLinConv a b ell * 2 ^ (ell * P.k) =
        (∑ ell ∈ Finset.range n,
          ((P.natLinConv a b ell + P.fcCarrySeq a b ell) % 2 ^ P.k) * 2 ^ (ell * P.k)) +
        P.fcCarrySeq a b n * 2 ^ (n * P.k) := by
  intro n
  induction n with
  | zero => simp [fcCarrySeq]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hstep :
        P.natLinConv a b n + P.fcCarrySeq a b n =
          (P.natLinConv a b n + P.fcCarrySeq a b n) % 2 ^ P.k +
          P.fcCarrySeq a b (n + 1) * 2 ^ P.k := by
      have hdef : P.fcCarrySeq a b (n + 1) = (P.natLinConv a b n + P.fcCarrySeq a b n) / 2 ^ P.k := rfl
      rw [hdef]
      have := Nat.div_add_mod (P.natLinConv a b n + P.fcCarrySeq a b n) (2 ^ P.k)
      linarith
    have hmul :
        (P.natLinConv a b n + P.fcCarrySeq a b n) * 2 ^ (n * P.k) =
          ((P.natLinConv a b n + P.fcCarrySeq a b n) % 2 ^ P.k) * 2 ^ (n * P.k) +
          P.fcCarrySeq a b (n + 1) * 2 ^ ((n + 1) * P.k) := by
      conv_lhs => rw [hstep]
      rw [add_mul, show (n + 1) * P.k = n * P.k + P.k by ring, pow_add]; ring
    linarith

/-- Forward carry-chain exactness: if `a < 2^(j+1)`, `b < 2^(d-j)`, `a * b = N < 2^d`, then
`fcCarrySeq a b L = 0` and `natLinConv + carry_in = N_ell + 2^k * carry_out` at every `ell < L`. -/
lemma fcCarrySeq_exact_of_mul (P : FourierCarryParams) {a b N : ℕ}
    (ha : a < 2 ^ (P.j + 1)) (hb : b < 2 ^ (P.d - P.j)) (hN : N < 2 ^ P.d) (hmul : a * b = N) :
    P.fcCarrySeq a b P.L = 0 ∧
    ∀ ell < P.L,
      P.natLinConv a b ell + P.fcCarrySeq a b ell =
        limbVal P.k N ell + 2 ^ P.k * P.fcCarrySeq a b (ell + 1) := by
  have haL : a < 2 ^ (P.La * P.k) :=
    lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) P.j_lt_La_mul_k)
  have hbL : b < 2 ^ (P.Lb * P.k) :=
    lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) P.d_sub_j_le_Lb_mul_k)
  have hNL : N < 2 ^ (P.L * P.k) :=
    lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) P.hLk)
  have hsum_ab : ∑ ell ∈ Finset.range P.L, P.natLinConv a b ell * 2 ^ (ell * P.k) = N := by
    unfold natLinConv
    rw [P.sum_natLinConvOf_eq_mul, sum_limbVal_eq P.k P.La a haL, sum_limbVal_eq P.k P.Lb b hbL, hmul]
  have hinv := P.fcCarrySeq_invariant a b P.L
  rw [hsum_ab] at hinv
  have hKlast : P.fcCarrySeq a b P.L = 0 := by
    by_contra hne
    have hge : 1 ≤ P.fcCarrySeq a b P.L := Nat.pos_of_ne_zero hne
    have hbig : 2 ^ (P.L * P.k) ≤ P.fcCarrySeq a b P.L * 2 ^ (P.L * P.k) :=
      Nat.le_mul_of_pos_left _ hge
    omega
  rw [hKlast, zero_mul, add_zero] at hinv
  -- Digit uniqueness in base `2^k`: `(natLinConv + carry) % 2^k = limbVal k N ell`
  have hdigits : ∀ ell < P.L,
      (P.natLinConv a b ell + P.fcCarrySeq a b ell) % 2 ^ P.k = limbVal P.k N ell := by
    have hunique : ∀ (n : ℕ) (f g : ℕ → ℕ),
        (∀ i < n, f i < 2 ^ P.k) → (∀ i < n, g i < 2 ^ P.k) →
        ∑ i ∈ Finset.range n, f i * 2 ^ (i * P.k) = ∑ i ∈ Finset.range n, g i * 2 ^ (i * P.k) →
        ∀ i < n, f i = g i := by
      intro n
      induction n with
      | zero => intro _ _ _ _ _ i hi; omega
      | succ n ih =>
        intro f g hf hg hsum
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
        simp only [zero_mul, pow_zero, mul_one] at hsum
        have hfac : ∀ h : ℕ → ℕ,
            ∑ x ∈ Finset.range n, h (x + 1) * 2 ^ ((x + 1) * P.k) =
              (∑ x ∈ Finset.range n, h (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k := by
          intro h
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => by
            rw [show (x + 1) * P.k = x * P.k + P.k by ring, pow_add]; ring)
        rw [hfac f, hfac g] at hsum
        have hf0 := hf 0 (by omega)
        have hg0 := hg 0 (by omega)
        have h0 : f 0 = g 0 := by
          have hm1 : ((∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k + f 0) % 2 ^ P.k = f 0 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf0]
          have hm2 : ((∑ x ∈ Finset.range n, g (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k + g 0) % 2 ^ P.k = g 0 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hg0]
          rw [← hm1, hsum, hm2]
        have hrest : ∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k) =
            ∑ x ∈ Finset.range n, g (x + 1) * 2 ^ (x * P.k) := by
          have h2k : 0 < 2 ^ P.k := Nat.two_pow_pos P.k
          have hmul_eq : (∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k =
              (∑ x ∈ Finset.range n, g (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k := by omega
          exact Nat.eq_of_mul_eq_mul_right h2k hmul_eq
        have hih := ih (fun x => f (x + 1)) (fun x => g (x + 1))
          (fun x hx => hf (x + 1) (by omega)) (fun x hx => hg (x + 1) (by omega)) hrest
        intro i hi
        cases i with
        | zero => exact h0
        | succ i => exact hih i (by omega)
    exact hunique P.L
      (fun ell => (P.natLinConv a b ell + P.fcCarrySeq a b ell) % 2 ^ P.k)
      (limbVal P.k N)
      (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos P.k))
      (fun _ _ => limbVal_lt P.k N _)
      (by rw [← hinv, sum_limbVal_eq P.k P.L N hNL])
  refine ⟨hKlast, fun ell hell => ?_⟩
  rw [← hdigits ell hell]
  have hdef : P.fcCarrySeq a b (ell + 1) = (P.natLinConv a b ell + P.fcCarrySeq a b ell) / 2 ^ P.k := rfl
  rw [hdef]
  have := Nat.div_add_mod (P.natLinConv a b ell + P.fcCarrySeq a b ell) (2 ^ P.k)
  linarith

/-- **Zero-Wrap Converse Theorem (`fourierCarry_imp_exact_mul`):**
If limb vectors `aL, bL, KL : Fin L -> N` satisfy the tight local bounds AND the Fourier-Carry
equation `aHat * bHat = NHat + (2^k - omega^r) * KHat` in `ZMod (2^m + 1)` at EVERY frequency `r`,
then ZERO modular wrap occurs, `a * b = N` EXACTLY in `ℕ`, and `KL` equals `fcCarrySeq a b (ell + 1)`! -/
theorem fourierCarry_imp_exact_mul (P : FourierCarryParams) (N : ℕ) (hN : N < 2 ^ P.d)
    (aL bL KL : Fin P.L → ℕ)
    (ha0 : ∀ ell : Fin P.L, P.La ≤ ell.val → aL ell = 0)
    (ha_lt : ∀ ell : Fin P.L, aL ell < 2 ^ P.k)
    (hb0 : ∀ ell : Fin P.L, P.Lb ≤ ell.val → bL ell = 0)
    (hb_lt : ∀ ell : Fin P.L, bL ell < 2 ^ P.k)
    (hKlast : KL ⟨P.L - 1, by have := P.L_pos; omega⟩ = 0)
    (hK_lt : ∀ ell : Fin P.L, KL ell < P.B_carry)
    (hFC : ∀ r : Fin P.L,
      dft P.L P.ω (fun ell => (aL ell : ZMod P.mod)) r *
      dft P.L P.ω (fun ell => (bL ell : ZMod P.mod)) r =
        dft P.L P.ω (P.limbVec N) r +
        ((2 : ZMod P.mod) ^ P.k - P.ω ^ r.val) *
          dft P.L P.ω (fun ell => (KL ell : ZMod P.mod)) r) :
    let a := ∑ p ∈ Finset.range P.La, (if hp : p < P.L then aL ⟨p, hp⟩ else 0) * 2 ^ (p * P.k)
    let b := ∑ q ∈ Finset.range P.Lb, (if hq : q < P.L then bL ⟨q, hq⟩ else 0) * 2 ^ (q * P.k)
    a * b = N ∧
    (∀ ell : Fin P.L, aL ell = limbVal P.k a ell.val) ∧
    (∀ ell : Fin P.L, bL ell = limbVal P.k b ell.val) ∧
    (∀ ell : Fin P.L, KL ell = P.fcCarrySeq a b (ell.val + 1)) := by
  intro a b
  let aF : ℕ → ℕ := fun p => if hp : p < P.L then aL ⟨p, hp⟩ else 0
  let bF : ℕ → ℕ := fun q => if hq : q < P.L then bL ⟨q, hq⟩ else 0
  let Kprev (ell : Fin P.L) : ℕ := KL ⟨(ell.val + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩
  -- Step 1: Invert the Fourier-Carry equation via `L_inv * IDFT` to obtain modular equality at every `ell`.
  have hmod_eq : ∀ ell : Fin P.L,
      ((P.natLinConvOf aF bF ell.val + Kprev ell : ℕ) : ZMod P.mod) =
        ((limbVal P.k N ell.val + 2 ^ P.k * KL ell : ℕ) : ZMod P.mod) := by
    intro ell
    let lhsF : Fin P.L → ZMod P.mod :=
      fun e => cyclicConv P.L (fun p => (aL p : ZMod P.mod)) (fun q => (bL q : ZMod P.mod)) e +
        P.shiftRight (fun e' => (KL e' : ZMod P.mod)) e
    let rhsF : Fin P.L → ZMod P.mod :=
      fun e => P.limbVec N e + (2 : ZMod P.mod) ^ P.k * (KL e : ZMod P.mod)
    have hdft_eq : dft P.L P.ω lhsF = dft P.L P.ω rhsF := by
      funext r
      have h1 : dft P.L P.ω lhsF r =
          dft P.L P.ω (cyclicConv P.L (fun p => (aL p : ZMod P.mod)) (fun q => (bL q : ZMod P.mod))) r +
          dft P.L P.ω (P.shiftRight (fun e' => (KL e' : ZMod P.mod))) r := by
        unfold lhsF dft; simp_rw [add_mul]; exact Finset.sum_add_distrib
      have h2 : dft P.L P.ω rhsF r =
          dft P.L P.ω (P.limbVec N) r +
          (2 : ZMod P.mod) ^ P.k * dft P.L P.ω (fun e' => (KL e' : ZMod P.mod)) r := by
        unfold rhsF dft; simp_rw [add_mul, mul_assoc]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h2, P.dft_cyclicConv, P.dft_shiftRight, hFC r]
      ring
    have heval : lhsF ell = rhsF ell := by
      rw [← P.idft_dft lhsF ell, hdft_eq, P.idft_dft rhsF ell]
    have hlhs : lhsF ell = ((P.natLinConvOf aF bF ell.val + Kprev ell : ℕ) : ZMod P.mod) := by
      unfold lhsF shiftRight Kprev
      rw [P.cyclicConv_eq_natLinConvOf aL bL ha0 hb0 ell]
      push_cast; rfl
    have hrhs : rhsF ell = ((limbVal P.k N ell.val + 2 ^ P.k * KL ell : ℕ) : ZMod P.mod) := by
      unfold rhsF limbVec; push_cast; rfl
    rw [← hlhs, ← hrhs, heval]
  -- Step 2: Zero modular wrap! Both sides are strictly `< P.mod = 2^m + 1`, so equality holds in `ℕ`!
  have hnat_eq : ∀ ell : Fin P.L,
      P.natLinConvOf aF bF ell.val + Kprev ell = limbVal P.k N ell.val + 2 ^ P.k * KL ell := by
    intro ell
    have hconv_le : P.natLinConvOf aF bF ell.val ≤ min P.La P.Lb * (2 ^ P.k - 1) ^ 2 := by
      refine P.natLinConvOf_le ?_ ?_ ell.val
      · intro p hp; simp only [aF, lt_of_lt_of_le hp P.La_le_L, ↓reduceDIte]; exact ha_lt _
      · intro q hq; simp only [bF, lt_of_lt_of_le hq P.Lb_le_L, ↓reduceDIte]; exact hb_lt _
    have hKprev_lt : Kprev ell < P.B_carry := hK_lt _
    have hK_lt' : KL ell < P.B_carry := hK_lt ell
    have hN_lt : limbVal P.k N ell.val < 2 ^ P.k := limbVal_lt P.k N ell.val
    have hm := P.hm_bound
    change min P.La P.Lb * 2 ^ (2 * P.k) ≤ 2 ^ P.m at hm
    have h2k_sq : 2 ^ (2 * P.k) = 2 ^ P.k * 2 ^ P.k := by rw [two_mul, pow_add]
    have hlhs_lt : P.natLinConvOf aF bF ell.val + Kprev ell < P.mod := by
      unfold B_carry at hKprev_lt
      unfold mod
      have hsq : (2 ^ P.k - 1) ^ 2 + 2 ^ P.k ≤ 2 ^ P.k * 2 ^ P.k := by
        zify [show 1 ≤ 2 ^ P.k by omega]
        have : 2 ≤ (2 : ℤ) ^ P.k := by
          exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ P.k := Nat.pow_le_pow_right (by norm_num) P.hk)
        nlinarith
      calc P.natLinConvOf aF bF ell.val + Kprev ell
          < min P.La P.Lb * (2 ^ P.k - 1) ^ 2 + min P.La P.Lb * 2 ^ P.k := by omega
        _ = min P.La P.Lb * ((2 ^ P.k - 1) ^ 2 + 2 ^ P.k) := by ring
        _ ≤ min P.La P.Lb * (2 ^ P.k * 2 ^ P.k) := Nat.mul_le_mul_left _ hsq
        _ = min P.La P.Lb * 2 ^ (2 * P.k) := by rw [h2k_sq]
        _ ≤ 2 ^ P.m := hm
        _ < 2 ^ P.m + 1 := Nat.lt_succ_self _
    have hrhs_lt : limbVal P.k N ell.val + 2 ^ P.k * KL ell < P.mod := by
      unfold B_carry at hK_lt'
      unfold mod
      have h1 : KL ell + 1 ≤ min P.La P.Lb * 2 ^ P.k := hK_lt'
      have h2 : 2 ^ P.k * KL ell + 2 ^ P.k ≤ min P.La P.Lb * 2 ^ (2 * P.k) := by
        rw [h2k_sq]
        calc 2 ^ P.k * KL ell + 2 ^ P.k = 2 ^ P.k * (KL ell + 1) := by ring
          _ ≤ 2 ^ P.k * (min P.La P.Lb * 2 ^ P.k) := Nat.mul_le_mul_left _ h1
          _ = min P.La P.Lb * (2 ^ P.k * 2 ^ P.k) := by ring
      omega
    have hval := congrArg ZMod.val (hmod_eq ell)
    rw [ZMod.val_natCast_of_lt hlhs_lt, ZMod.val_natCast_of_lt hrhs_lt] at hval
    exact hval
  -- Step 3: Telescope weighted sum to prove `a * b = N`!
  have hab_eq : a * b = N := by
    have hKprev0 : Kprev ⟨0, P.L_pos⟩ = 0 := by
      unfold Kprev
      have hidx : (⟨(0 + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩ : Fin P.L) =
          ⟨P.L - 1, by have := P.L_pos; omega⟩ := by
        ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by have := P.L_pos; omega)]
      rw [hidx]; exact hKlast
    have hKprev_succ : ∀ n : ℕ, ∀ hn : n + 1 < P.L,
        Kprev ⟨n + 1, hn⟩ = KL ⟨n, by omega⟩ := by
      intro n hn
      unfold Kprev
      congr 1; ext; dsimp only
      rw [show n + 1 + P.L - 1 = n + P.L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsum_eq :
        ∑ ell ∈ Finset.range P.L, P.natLinConvOf aF bF ell * 2 ^ (ell * P.k) +
          ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then Kprev ⟨ell, h⟩ else 0) * 2 ^ (ell * P.k) =
        ∑ ell ∈ Finset.range P.L, limbVal P.k N ell * 2 ^ (ell * P.k) +
          ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then 2 ^ P.k * KL ⟨ell, h⟩ else 0) * 2 ^ (ell * P.k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ell hell => ?_)
      rw [Finset.mem_range] at hell
      simp only [hell, ↓reduceDIte, ← add_mul]
      rw [hnat_eq ⟨ell, hell⟩]
    have htelesc :
        ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then Kprev ⟨ell, h⟩ else 0) * 2 ^ (ell * P.k) =
        ∑ ell ∈ Finset.range P.L, (if h : ell < P.L then 2 ^ P.k * KL ⟨ell, h⟩ else 0) * 2 ^ (ell * P.k) := by
      have hrange : Finset.range P.L = Finset.range ((P.L - 1) + 1) := by
        congr 1; have := P.L_pos; omega
      conv_lhs => rw [hrange, Finset.sum_range_succ']
      conv_rhs => rw [hrange, Finset.sum_range_succ]
      simp only [P.L_pos, ↓reduceDIte, hKprev0, zero_mul, add_zero]
      have hlast_zero : (if h : P.L - 1 < P.L then 2 ^ P.k * KL ⟨P.L - 1, h⟩ else 0) * 2 ^ ((P.L - 1) * P.k) = 0 := by
        have hlt : P.L - 1 < P.L := by have := P.L_pos; omega
        simp only [hlt, ↓reduceDIte, hKlast, mul_zero, zero_mul]
      rw [hlast_zero, add_zero]
      refine Finset.sum_congr rfl (fun ell hell => ?_)
      rw [Finset.mem_range] at hell
      have h1 : ell + 1 < P.L := by omega
      have h2 : ell < P.L := by omega
      simp only [h1, h2, ↓reduceDIte, hKprev_succ ell h1, show (ell + 1) * P.k = ell * P.k + P.k by ring, pow_add]
      ring
    have hNL : N < 2 ^ (P.L * P.k) := lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) P.hLk)
    have h1 := P.sum_natLinConvOf_eq_mul aF bF
    have h2 := sum_limbVal_eq P.k P.L N hNL
    change ∑ ell ∈ Finset.range P.L, P.natLinConvOf aF bF ell * 2 ^ (ell * P.k) = a * b at h1
    omega
  -- Step 4: Recover `aL = limbVal k a` and `bL = limbVal k b` by base-`2^k` digit uniqueness.
  have hlimb_rec : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ P.k) →
      ∀ i < n, f i = limbVal P.k (∑ j ∈ Finset.range n, f j * 2 ^ (j * P.k)) i := by
    intro n
    induction n with
    | zero => intro _ _ i hi; omega
    | succ n ih =>
      intro f hf i hi
      rw [Finset.sum_range_succ']
      simp only [zero_mul, pow_zero, mul_one]
      have hfac : ∑ x ∈ Finset.range n, f (x + 1) * 2 ^ ((x + 1) * P.k) =
          (∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => by
          rw [show (x + 1) * P.k = x * P.k + P.k by ring, pow_add]; ring)
      rw [hfac]
      cases i with
      | zero =>
        unfold limbVal
        simp only [zero_mul, pow_zero, Nat.div_one]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hf 0 (by omega))]
      | succ i =>
        have hdiv : ((∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k + f 0) / 2 ^ P.k =
            ∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k) := by
          rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos P.k), Nat.div_eq_of_lt (hf 0 (by omega)), add_zero]
        have hshift : limbVal P.k ((∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) * 2 ^ P.k + f 0) (i + 1) =
            limbVal P.k (∑ x ∈ Finset.range n, f (x + 1) * 2 ^ (x * P.k)) i := by
          unfold limbVal
          rw [show (i + 1) * P.k = P.k + i * P.k by ring, pow_add, ← Nat.div_div_eq_div_mul, hdiv]
        rw [hshift]
        exact ih (fun x => f (x + 1)) (fun x hx => hf (x + 1) (by omega)) i (by omega)
  have hsum_lt : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < 2 ^ P.k) →
      ∑ j ∈ Finset.range n, f j * 2 ^ (j * P.k) < 2 ^ (n * P.k) := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro f hf
      rw [Finset.sum_range_succ, show (n + 1) * P.k = n * P.k + P.k by ring, pow_add]
      have h1 := ih f (fun i hi => hf i (by omega))
      have h2 : f n + 1 ≤ 2 ^ P.k := hf n (by omega)
      have h3 : (f n + 1) * 2 ^ (n * P.k) ≤ 2 ^ P.k * 2 ^ (n * P.k) := Nat.mul_le_mul_right _ h2
      linarith
  have ha_rec : ∀ ell : Fin P.L, aL ell = limbVal P.k a ell.val := by
    intro ell
    by_cases hlt : ell.val < P.La
    · have h1 := hlimb_rec P.La aF (fun p hp => by simp only [aF, lt_of_lt_of_le hp P.La_le_L, ↓reduceDIte]; exact ha_lt _) ell.val hlt
      simpa only [aF, ell.isLt, ↓reduceDIte] using h1
    · rw [ha0 ell (not_lt.mp hlt)]
      symm
      apply limbVal_eq_zero_of_lt
      have ha_lt_pow : a < 2 ^ (P.La * P.k) :=
        hsum_lt P.La aF (fun p hp => by simp only [aF, lt_of_lt_of_le hp P.La_le_L, ↓reduceDIte]; exact ha_lt _)
      exact lt_of_lt_of_le ha_lt_pow (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right P.k (not_lt.mp hlt)))
  have hb_rec : ∀ ell : Fin P.L, bL ell = limbVal P.k b ell.val := by
    intro ell
    by_cases hlt : ell.val < P.Lb
    · have h1 := hlimb_rec P.Lb bF (fun q hq => by simp only [bF, lt_of_lt_of_le hq P.Lb_le_L, ↓reduceDIte]; exact hb_lt _) ell.val hlt
      simpa only [bF, ell.isLt, ↓reduceDIte] using h1
    · rw [hb0 ell (not_lt.mp hlt)]
      symm
      apply limbVal_eq_zero_of_lt
      have hb_lt_pow : b < 2 ^ (P.Lb * P.k) :=
        hsum_lt P.Lb bF (fun q hq => by simp only [bF, lt_of_lt_of_le hq P.Lb_le_L, ↓reduceDIte]; exact hb_lt _)
      exact lt_of_lt_of_le hb_lt_pow (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right P.k (not_lt.mp hlt)))
  -- Step 5: Carry uniqueness by induction on `ell`.
  have hconv_eq : ∀ ell : ℕ, P.natLinConvOf aF bF ell = P.natLinConv a b ell := by
    intro ell
    unfold natLinConv natLinConvOf
    refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => ?_))
    rw [Finset.mem_range] at hp hq
    have hpL : p < P.L := lt_of_lt_of_le hp P.La_le_L
    have hqL : q < P.L := lt_of_lt_of_le hq P.Lb_le_L
    simp only [aF, bF, hpL, hqL, ↓reduceDIte, ha_rec ⟨p, hpL⟩, hb_rec ⟨q, hqL⟩]
  have hK_rec : ∀ n : ℕ, ∀ hn : n < P.L, KL ⟨n, hn⟩ = P.fcCarrySeq a b (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have heq := hnat_eq ⟨0, hn⟩
      rw [hconv_eq 0] at heq
      have hK0 : Kprev ⟨0, hn⟩ = 0 := by
        unfold Kprev
        have hidx : (⟨(0 + P.L - 1) % P.L, Nat.mod_lt _ P.L_pos⟩ : Fin P.L) =
            ⟨P.L - 1, by have := P.L_pos; omega⟩ := by
          ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by have := P.L_pos; omega)]
        rw [hidx]; exact hKlast
      rw [hK0] at heq
      have hdef : P.fcCarrySeq a b 1 = (P.natLinConv a b 0 + 0) / 2 ^ P.k := rfl
      rw [hdef]
      have hltN : limbVal P.k N 0 < 2 ^ P.k := limbVal_lt P.k N 0
      rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos P.k), Nat.div_eq_of_lt hltN, zero_add]
    | succ n ih =>
      intro hn
      have heq := hnat_eq ⟨n + 1, hn⟩
      rw [hconv_eq (n + 1)] at heq
      have hKp : Kprev ⟨n + 1, hn⟩ = KL ⟨n, by omega⟩ := by
        unfold Kprev
        congr 1; ext; dsimp only
        rw [show n + 1 + P.L - 1 = n + P.L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hKp, ih (by omega)] at heq
      have hdef : P.fcCarrySeq a b (n + 2) = (P.natLinConv a b (n + 1) + P.fcCarrySeq a b (n + 1)) / 2 ^ P.k := rfl
      rw [hdef]
      have hltN : limbVal P.k N (n + 1) < 2 ^ P.k := limbVal_lt P.k N (n + 1)
      rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos P.k), Nat.div_eq_of_lt hltN, zero_add]
  exact ⟨hab_eq, ha_rec, hb_rec, fun ell => hK_rec ell.val ell.isLt⟩

end FourierCarryParams

/-! ### 4. Pure 2-Layer Complete Bipartite Graph (`FCVertex`, `FCEdge`, `fourierCarryBTN`) -/

/-- The 3 parallel Fourier streams carried between Layer 0 (`Fwd1`) and Layer 1 (`M_t`). -/
inductive FCStream where
  | A | B | K
  deriving DecidableEq

def fcStreamEquiv : FCStream ≃ Fin 3 where
  toFun | .A => 0 | .B => 1 | .K => 2
  invFun | ⟨0, _⟩ => .A | ⟨1, _⟩ => .B | ⟨2, _⟩ => .K
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype FCStream := Fintype.ofEquiv (Fin 3) fcStreamEquiv.symm

lemma card_FCStream : Fintype.card FCStream = 3 := by
  rw [Fintype.card_congr fcStreamEquiv, Fintype.card_fin]

/-- Pure 2-layer vertex set: `3 * L2` Color-0 `Fwd1` vertices and `L1` Color-1 `Merged` vertices. -/
inductive FCVertex (P : FourierCarryParams) where
  | fwd1 (st : FCStream) (i : Fin P.L2)
  | merged (t : Fin P.L1)
  deriving DecidableEq

def fcVertexEquiv (P : FourierCarryParams) :
    FCVertex P ≃ (FCStream × Fin P.L2) ⊕ Fin P.L1 where
  toFun
    | .fwd1 st i => Sum.inl (st, i)
    | .merged t => Sum.inr t
  invFun
    | Sum.inl (st, i) => .fwd1 st i
    | Sum.inr t => .merged t
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨st, i⟩ | t <;> rfl

instance (P : FourierCarryParams) : Fintype (FCVertex P) :=
  Fintype.ofEquiv _ (fcVertexEquiv P).symm

/-- Bit-edges of the pure 2-layer Fourier-Carry BTN: `3 * L2 * L1 * w = 3 * L * w` edges! -/
structure FCEdge (P : FourierCarryParams) where
  st : FCStream
  i : Fin P.L2
  t : Fin P.L1
  b : Fin P.w
  deriving DecidableEq

def fcEdgeEquiv (P : FourierCarryParams) :
    FCEdge P ≃ FCStream × Fin P.L2 × Fin P.L1 × Fin P.w where
  toFun e := (e.st, e.i, e.t, e.b)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨st, i, t, b⟩; rfl

instance (P : FourierCarryParams) : Fintype (FCEdge P) :=
  Fintype.ofEquiv _ (fcEdgeEquiv P).symm

def fcSrc (P : FourierCarryParams) (e : FCEdge P) : FCVertex P := .fwd1 e.st e.i
def fcDst (P : FourierCarryParams) (e : FCEdge P) : FCVertex P := .merged e.t

def fcColor (P : FourierCarryParams) : FCVertex P → Bool
  | .fwd1 _ _ => false
  | .merged _ => true

lemma fc_color_ne (P : FourierCarryParams) (e : FCEdge P) :
    fcColor P (fcSrc P e) ≠ fcColor P (fcDst P e) := by
  simp [fcColor, fcSrc, fcDst]

lemma card_FCEdge (P : FourierCarryParams) :
    Fintype.card (FCEdge P) = 3 * P.L * P.w := by
  rw [Fintype.card_congr (fcEdgeEquiv P)]
  simp only [Fintype.card_prod, card_FCStream, Fintype.card_fin]
  calc 3 * (P.L2 * (P.L1 * P.w)) = 3 * (P.L2 * P.L1) * P.w := by ring
    _ = 3 * P.L * P.w := by rw [P.L2_mul_L1]

lemma card_incident_fwd1 (P : FourierCarryParams) (st : FCStream) (i : Fin P.L2) :
    (incidentSet (fcSrc P) (fcDst P) (.fwd1 st i)).card = P.L1 * P.w := by
  have heq : incidentSet (fcSrc P) (fcDst P) (.fwd1 st i) =
      (Finset.univ : Finset (Fin P.L1 × Fin P.w)).image (fun p => ⟨st, i, p.1, p.2⟩) := by
    ext e
    simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst,
      reduceCtorEq, or_false, Finset.mem_image, FCVertex.fwd1.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨(e.t, e.b), rfl⟩
    · rintro ⟨⟨t, b⟩, rfl⟩; exact ⟨rfl, rfl⟩
  rw [heq, Finset.card_image_of_injective]
  · simp [Fintype.card_prod]
  · rintro ⟨t1, b1⟩ ⟨t2, b2⟩ h; cases h; rfl

lemma card_incident_merged (P : FourierCarryParams) (t : Fin P.L1) :
    (incidentSet (fcSrc P) (fcDst P) (.merged t)).card = 3 * P.L2 * P.w := by
  have heq : incidentSet (fcSrc P) (fcDst P) (.merged t) =
      (Finset.univ : Finset (FCStream × Fin P.L2 × Fin P.w)).image (fun p => ⟨p.1, p.2.1, t, p.2.2⟩) := by
    ext e
    simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst,
      reduceCtorEq, false_or, Finset.mem_image, FCVertex.merged.injEq]
    constructor
    · intro h; subst h; exact ⟨(e.st, e.i, e.b), rfl⟩
    · rintro ⟨⟨st, i, b⟩, rfl⟩; rfl
  rw [heq, Finset.card_image_of_injective]
  · simp [Fintype.card_prod, card_FCStream]; ring
  · rintro ⟨s1, i1, b1⟩ ⟨s2, i2, b2⟩ h; cases h; rfl

/-- Exact parallel-edge multiplicity between ANY two vertices is at most `P.w`! -/
theorem fc_parallelEdgeCount_le (P : FourierCarryParams) (u v : FCVertex P) :
    (Finset.univ.filter (fun e : FCEdge P =>
      (fcSrc P e = u ∧ fcDst P e = v) ∨ (fcSrc P e = v ∧ fcDst P e = u))).card ≤ P.w := by
  cases u with
  | fwd1 st i =>
    cases v with
    | fwd1 st2 i2 =>
      have : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .fwd1 st i ∧ fcDst P e = .fwd1 st2 i2) ∨
          (fcSrc P e = .fwd1 st2 i2 ∧ fcDst P e = .fwd1 st i)) = ∅ := by
        ext e; simp [fcSrc, fcDst]
      simp [this]
    | merged t =>
      have heq : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .fwd1 st i ∧ fcDst P e = .merged t) ∨
          (fcSrc P e = .merged t ∧ fcDst P e = .fwd1 st i)) =
          (Finset.univ : Finset (Fin P.w)).image (fun b => ⟨st, i, t, b⟩) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst, reduceCtorEq,
          false_and, or_false, Finset.mem_image, FCVertex.fwd1.injEq, FCVertex.merged.injEq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨e.b, rfl⟩
        · rintro ⟨b, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro b1 b2 h; cases h; rfl
  | merged t =>
    cases v with
    | merged t2 =>
      have : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .merged t ∧ fcDst P e = .merged t2) ∨
          (fcSrc P e = .merged t2 ∧ fcDst P e = .merged t)) = ∅ := by
        ext e; simp [fcSrc, fcDst]
      simp [this]
    | fwd1 st i =>
      have heq : Finset.univ.filter (fun e : FCEdge P =>
          (fcSrc P e = .merged t ∧ fcDst P e = .fwd1 st i) ∨
          (fcSrc P e = .fwd1 st i ∧ fcDst P e = .merged t)) =
          (Finset.univ : Finset (Fin P.w)).image (fun b => ⟨st, i, t, b⟩) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fcSrc, fcDst, reduceCtorEq,
          false_and, false_or, Finset.mem_image, FCVertex.fwd1.injEq, FCVertex.merged.injEq]
        constructor
        · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨e.b, rfl⟩
        · rintro ⟨b, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro b1 b2 h; cases h; rfl

/-! ### 5. Spec-Honest Strictly Local Vertex Predicates and Parsimonious BTN -/

/-- Strictly local Color-0 predicate `Fwd1(st, i)`:
1. Enforces canonical `< P.mod` binary encodings on all `L1` incident `w`-bit wires.
2. Applies `fcInvFwd1` locally to recover the `L1` time-domain limbs `ell = i + L2 * u`.
3. Enforces exact bit-length bounds (`2^j <= a < 2^(j+1)`, `b < 2^(d - j)`,
   `0 <= K < B_carry`, `K_{L-1} = 0`) and exact multi-limb MSB prefix `(prefLen, prefVal)`. -/
def predFCFwd1 (P : FourierCarryParams) (prefLen prefVal : ℕ) (st : FCStream) (i : Fin P.L2)
    (f : incidentSet (fcSrc P) (fcDst P) (.fwd1 st i) → Bool) : Bool :=
  let word (t : Fin P.L1) : ℕ :=
    bitsToNat (fun b : Fin P.w => f ⟨⟨st, i, t, b⟩, mem_incident_src rfl⟩)
  let recLimb (u : Fin P.L1) : ℕ :=
    (P.fcInvFwd1 (fun t => (word t : ZMod P.mod)) i u).val
  decide (∀ t : Fin P.L1, word t < P.mod) &&
  match st with
  | .A =>
    (if i.val = 0 then
      decide (∀ pos : Fin P.d, P.j < pos.val → P.d - prefLen ≤ pos.val →
        prefVal.testBit (pos.val - (P.d - prefLen)) = false)
     else true) &&
    decide (∀ u : Fin P.L1,
      let ell := i.val + P.L2 * u.val
      let v := recLimb u
      if ell < P.La then
        v < 2 ^ P.k ∧
        (∀ b : Fin P.k,
          let pos := ell * P.k + b.val
          (pos = P.j → v.testBit b.val = true) ∧
          (P.j < pos → v.testBit b.val = false) ∧
          (pos ≤ P.j → P.d - prefLen ≤ pos → v.testBit b.val = prefVal.testBit (pos - (P.d - prefLen))))
      else v = 0)
  | .B =>
    decide (∀ u : Fin P.L1,
      let ell := i.val + P.L2 * u.val
      let v := recLimb u
      if ell < P.Lb then
        v < 2 ^ P.k ∧ (∀ b : Fin P.k, P.d - P.j ≤ ell * P.k + b.val → v.testBit b.val = false)
      else v = 0)
  | .K =>
    decide (∀ u : Fin P.L1,
      let ell := i.val + P.L2 * u.val
      let v := recLimb u
      if ell + 1 < P.L then v < P.B_carry else v = 0)

/-- Strictly local Color-1 predicate `M_t`: computes `fcFwd2` on streams `(A, B, K)` and
checks the exact Fourier-Carry identity `aHat * bHat = NHat + (2^k - omega^r) * KHat (mod 2^m + 1)`. -/
def predFCMerged (P : FourierCarryParams) (N : ℕ) (t : Fin P.L1)
    (f : incidentSet (fcSrc P) (fcDst P) (.merged t) → Bool) : Bool :=
  let col (st : FCStream) (i : Fin P.L2) : ZMod P.mod :=
    (bitsToNat (fun b : Fin P.w => f ⟨⟨st, i, t, b⟩, mem_incident_dst rfl⟩) : ZMod P.mod)
  decide (∀ s : Fin P.L2,
    let r := P.idxOut s t
    P.fcFwd2 (col .A) s * P.fcFwd2 (col .B) s =
      dft P.L P.ω (P.limbVec N) r +
        ((2 : ZMod P.mod) ^ P.k - P.ω ^ r.val) * P.fcFwd2 (col .K) s)

def fcVertexPred (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    ∀ v : FCVertex P, (incidentSet (fcSrc P) (fcDst P) v → Bool) → Bool
  | .fwd1 st i, f => predFCFwd1 P prefLen prefVal st i f
  | .merged t, f => predFCMerged P N t f

/-- Pure 2-layer `6.00 d` Fourier-Carry Factoring BTN for slice `j` and prefix `(prefLen, prefVal)`. -/
def fourierCarryFactorBTN (P : FourierCarryParams) (N prefLen prefVal : ℕ) : BTN where
  V := FCVertex P
  E := FCEdge P
  src := fcSrc P
  dst := fcDst P
  bipartite := fcColor P
  vertexPred := fcVertexPred P N prefLen prefVal

theorem fc_isProperTwoColoring (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    (fourierCarryFactorBTN P N prefLen prefVal).IsProperTwoColoring :=
  fc_color_ne P

theorem fc_edgeCount_eq (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    (fourierCarryFactorBTN P N prefLen prefVal).edgeCount = 3 * P.L * P.w :=
  card_FCEdge P

theorem fc_maxDeg_eq (P : FourierCarryParams) (N prefLen prefVal : ℕ) :
    (fourierCarryFactorBTN P N prefLen prefVal).maxDeg = 3 * P.L2 * P.w := by
  apply le_antisymm
  · refine Finset.sup_le (fun v _ => ?_)
    cases v with
    | fwd1 st i =>
      change (incidentSet (fcSrc P) (fcDst P) (.fwd1 st i)).card ≤ 3 * P.L2 * P.w
      rw [card_incident_fwd1]
      have h1 := P.L1_le_two_mul_L2
      nlinarith
    | merged t =>
      change (incidentSet (fcSrc P) (fcDst P) (.merged t)).card ≤ 3 * P.L2 * P.w
      rw [card_incident_merged]
  · let t0 : Fin P.L1 := ⟨0, P.L1_pos⟩
    have hmem : (FCVertex.merged t0 : FCVertex P) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.le_sup (f := (fourierCarryFactorBTN P N prefLen prefVal).deg) hmem
    change 3 * P.L2 * P.w ≤ (fourierCarryFactorBTN P N prefLen prefVal).maxDeg
    have hdeg : (fourierCarryFactorBTN P N prefLen prefVal).deg (.merged t0) = 3 * P.L2 * P.w :=
      card_incident_merged P t0
    exact le_trans (le_of_eq hdeg.symm) hle

/-! ### 6. Exact Parsimonious Bijection (`Z(G_j)` and Sum over `j`) -/

/-- Canonical bit assignment of `fourierCarryFactorBTN` uniquely determined by a divisor `p`. -/
def fcCanonicalAssign (P : FourierCarryParams) (N p : ℕ) : FCEdge P → Bool :=
  fun e =>
    let b := N / p
    let col : Fin P.L1 → ZMod P.mod :=
      match e.st with
      | .A => fun u => (limbVal P.k p (P.idxIn e.i u).val : ZMod P.mod)
      | .B => fun u => (limbVal P.k b (P.idxIn e.i u).val : ZMod P.mod)
      | .K => fun u => (P.fcCarrySeq p b ((P.idxIn e.i u).val + 1) : ZMod P.mod)
    (P.fcFwd1 col e.i e.t).val.testBit e.b.val

/-- Helper: characterizing `p / 2^(d - prefLen) = prefVal` via individual bits. -/
private lemma div_two_pow_eq_iff_testBit {d prefLen prefVal p : ℕ}
    (hpref : prefLen ≤ d) (hpv : prefVal < 2 ^ prefLen) (hp : p < 2 ^ d) :
    p / 2 ^ (d - prefLen) = prefVal ↔
      ∀ pos < d, d - prefLen ≤ pos → p.testBit pos = prefVal.testBit (pos - (d - prefLen)) := by
  constructor
  · intro h pos hpos hge
    rw [← h, Nat.testBit_div_two_pow, show pos - (d - prefLen) + (d - prefLen) = pos by omega]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow]
    by_cases hi : i < prefLen
    · have h1 := h (i + (d - prefLen)) (by omega) (by omega)
      simpa [Nat.add_sub_cancel] using h1
    · have hge_d : d ≤ i + (d - prefLen) := by omega
      have hge_p : prefLen ≤ i := not_lt.mp hi
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hge_d)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hpv (Nat.pow_le_pow_right (by norm_num) hge_p))]

/-- **Headline Theorem 1 (Exact Parsimony of the Pure 2-Layer `6.00 d` Fourier-Carry BTN):**
For EVERY `P : FourierCarryParams`, EVERY `N < 2^d`, and EVERY MSB prefix `(prefLen, prefVal)`
(`prefLen <= d`, `prefVal < 2^prefLen`), the exact partition function
`Z(fourierCarryFactorBTN P N prefLen prefVal)` equals the exact number of divisors `p` of `N`
in `[2^j, 2^(j+1))` whose top `prefLen` bits equal `prefVal`! -/
theorem fourierCarryFactor_parsimonious (P : FourierCarryParams) (N prefLen prefVal : ℕ)
    (hN_hi : N < 2 ^ P.d)
    (hpref : prefLen ≤ P.d) (hpv : prefVal < 2 ^ prefLen) :
    (fourierCarryFactorBTN P N prefLen prefVal).Z =
      ((Finset.Ico (2 ^ P.j) (2 ^ (P.j + 1))).filter
        (fun p => p ∣ N ∧ p / 2 ^ (P.d - prefLen) = prefVal)).card := by
  let G := fourierCarryFactorBTN P N prefLen prefVal
  let targetSet := (Finset.Ico (2 ^ P.j) (2 ^ (P.j + 1))).filter
    (fun p => p ∣ N ∧ p / 2 ^ (P.d - prefLen) = prefVal)
  -- Helper: from any valid assignment `x`, extract the integer `p` encoded in stream A
  let decodeA (x : FCEdge P → Bool) : ℕ :=
    ∑ ell ∈ Finset.range P.La,
      (if hell : ell < P.L then
        let i : Fin P.L2 := ⟨ell % P.L2, Nat.mod_lt _ P.L2_pos⟩
        let u : Fin P.L1 := ⟨ell / P.L2, Nat.div_lt_of_lt_mul (P.L2_mul_L1.symm ▸ hell)⟩
        (P.fcInvFwd1 (fun t =>
          (bitsToNat (fun b : Fin P.w => x ⟨.A, i, t, b⟩) : ZMod P.mod)) i u).val
       else 0) * 2 ^ (ell * P.k)
  -- Forward map: `p in targetSet |-> fcCanonicalAssign P N p` is a valid assignment!
  have hcanon_valid : ∀ p ∈ targetSet, G.validAssign (fcCanonicalAssign P N p) := by
    intro p hp
    simp only [targetSet, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hp_lo, hp_hi⟩, hdvd, hpref_eq⟩ := hp
    set b := N / p
    have hmul : p * b = N := Nat.mul_div_cancel' hdvd
    have hb_hi : b < 2 ^ (P.d - P.j) := by
      have h1 : 2 ^ P.j * b < 2 ^ P.j * 2 ^ (P.d - P.j) := by
        rw [← pow_add, show P.j + (P.d - P.j) = P.d by have := P.hjd; have := P.hd; omega]
        calc 2 ^ P.j * b ≤ p * b := Nat.mul_le_mul_right b hp_lo
          _ = N := hmul
          _ < 2 ^ P.d := hN_hi
      exact Nat.lt_of_mul_lt_mul_left h1
    have hp_lt_d : p < 2 ^ P.d :=
      lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) (by have := P.hjd; have := P.hd; omega))
    have hbits_pref := (div_two_pow_eq_iff_testBit hpref hpv hp_lt_d).mp hpref_eq
    have hcarry := P.fcCarrySeq_exact_of_mul hp_hi hb_hi hN_hi hmul
    -- Helper: reading canonical bits on wire `(st, i, t)` recovers `fcFwd1` exactly!
    have hword_eq : ∀ (st : FCStream) (i : Fin P.L2) (t : Fin P.L1),
        let col : Fin P.L1 → ZMod P.mod :=
          match st with
          | .A => fun u => (limbVal P.k p (P.idxIn i u).val : ZMod P.mod)
          | .B => fun u => (limbVal P.k b (P.idxIn i u).val : ZMod P.mod)
          | .K => fun u => (P.fcCarrySeq p b ((P.idxIn i u).val + 1) : ZMod P.mod)
        bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) =
          (P.fcFwd1 col i t).val := by
      intro st i t col
      have hbits : (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) =
          natToBits P.w (P.fcFwd1 col i t).val := by
        funext bit; cases st <;> rfl
      rw [hbits]
      exact bitsToNat_natToBits (lt_of_lt_of_le (P.fcFwd1 col i t).val_lt P.mod_le_two_pow_w)
    intro v
    cases v with
    | fwd1 st i =>
      change predFCFwd1 P prefLen prefVal st i _ = true
      unfold predFCFwd1
      let col : Fin P.L1 → ZMod P.mod :=
        match st with
        | .A => fun u => (limbVal P.k p (P.idxIn i u).val : ZMod P.mod)
        | .B => fun u => (limbVal P.k b (P.idxIn i u).val : ZMod P.mod)
        | .K => fun u => (P.fcCarrySeq p b ((P.idxIn i u).val + 1) : ZMod P.mod)
      have hw : ∀ t : Fin P.L1,
          bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) =
            (P.fcFwd1 col i t).val := fun t => hword_eq st i t
      have hrec : ∀ u : Fin P.L1,
          P.fcInvFwd1 (fun t =>
            (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) : ZMod P.mod)) i u =
            col u := by
        intro u
        have hf : (fun t => (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) : ZMod P.mod)) =
            P.fcFwd1 col i := by
          funext t; rw [hw t, ZMod.natCast_zmod_val]
        rw [hf, P.fcInvFwd1_fcFwd1]
      have hcan_lt : ∀ t : Fin P.L1,
          bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨st, i, t, bit⟩) < P.mod := by
        intro t; rw [hw t]; exact (P.fcFwd1 col i t).val_lt
      cases st with
      | A =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcan_lt, ⟨?_, ?_⟩⟩
        · split_ifs
          · simp only [decide_eq_true_eq]
            intro pos hgt hge
            have hbit := hbits_pref pos.val pos.isLt hge
            have hp0 : p.testBit pos.val = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) hgt))
            rw [← hbit, hp0]
          · rfl
        · intro u
          have hru : (P.fcInvFwd1 (fun t =>
              (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t, bit⟩) : ZMod P.mod)) i u).val =
              limbVal P.k p (i.val + P.L2 * u.val) := by
            rw [hrec u]
            exact ZMod.val_natCast_of_lt (lt_trans (limbVal_lt _ _ _) P.two_pow_k_lt_mod)
          dsimp only [BTN.restrict]
          rw [hru]
          split_ifs with hlt
          · refine ⟨limbVal_lt _ _ _, fun bit => ?_⟩
            rw [limbVal_testBit P.k p (i.val + P.L2 * u.val) bit.isLt]
            refine ⟨fun heq => ?_, fun hgt => ?_, fun hle hge => ?_⟩
            · rw [heq]
              have hdiv : p / 2 ^ P.j = 1 := by
                have h1 : 1 ≤ p / 2 ^ P.j := Nat.div_pos hp_lo (Nat.two_pow_pos P.j)
                have h2 : p / 2 ^ P.j < 2 := by
                  rw [pow_succ] at hp_hi
                  exact Nat.div_lt_of_lt_mul (by linarith)
                omega
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
            · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) hgt))
            · exact hbits_pref _ (by have := P.hjd; have := P.hd; omega) hge
          · apply limbVal_eq_zero_of_lt
            have hge : P.j + 1 ≤ (i.val + P.L2 * u.val) * P.k :=
              le_trans P.j_lt_La_mul_k (Nat.mul_le_mul_right P.k (not_lt.mp hlt))
            exact lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) hge)
      | B =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcan_lt, fun u => ?_⟩
        have hru : (P.fcInvFwd1 (fun t =>
            (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨.B, i, t, bit⟩) : ZMod P.mod)) i u).val =
            limbVal P.k b (i.val + P.L2 * u.val) := by
          rw [hrec u]
          exact ZMod.val_natCast_of_lt (lt_trans (limbVal_lt _ _ _) P.two_pow_k_lt_mod)
        dsimp only [BTN.restrict]
        rw [hru]
        split_ifs with hlt
        · refine ⟨limbVal_lt _ _ _, fun bit hge => ?_⟩
          rw [limbVal_testBit P.k b (i.val + P.L2 * u.val) bit.isLt]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hb_hi (Nat.pow_le_pow_right (by norm_num) hge))
        · apply limbVal_eq_zero_of_lt
          have hge : P.d - P.j ≤ (i.val + P.L2 * u.val) * P.k :=
            le_trans P.d_sub_j_le_Lb_mul_k (Nat.mul_le_mul_right P.k (not_lt.mp hlt))
          exact lt_of_lt_of_le hb_hi (Nat.pow_le_pow_right (by norm_num) hge)
      | K =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hcan_lt, fun u => ?_⟩
        have hru : (P.fcInvFwd1 (fun t =>
            (bitsToNat (fun bit : Fin P.w => fcCanonicalAssign P N p ⟨.K, i, t, bit⟩) : ZMod P.mod)) i u).val =
            P.fcCarrySeq p b (i.val + P.L2 * u.val + 1) := by
          rw [hrec u]
          exact ZMod.val_natCast_of_lt (lt_trans (P.fcCarrySeq_lt p b _) P.B_carry_lt_mod)
        dsimp only [BTN.restrict]
        rw [hru]
        split_ifs with hlt
        · exact P.fcCarrySeq_lt p b _
        · have heq : i.val + P.L2 * u.val + 1 = P.L := by
            have : i.val + P.L2 * u.val < P.L := (P.idxIn i u).isLt; omega
          rw [heq]; exact hcarry.1
    | merged t =>
      change predFCMerged P N t _ = true
      unfold predFCMerged
      simp only [decide_eq_true_eq]
      intro s
      dsimp only [BTN.restrict]
      let aV : Fin P.L → ZMod P.mod := P.limbVec p
      let bV : Fin P.L → ZMod P.mod := P.limbVec b
      let KV : Fin P.L → ZMod P.mod := fun ell => (P.fcCarrySeq p b (ell.val + 1) : ZMod P.mod)
      have hA : P.fcFwd2 (fun i => (bitsToNat (fun bit : Fin P.w =>
          fcCanonicalAssign P N p ⟨.A, i, t, bit⟩) : ZMod P.mod)) s = dft P.L P.ω aV (P.idxOut s t) := by
        rw [← P.fcFwd2_fcFwd1_eq_dft aV s t]
        congr 1; funext i; rw [hword_eq .A i t, ZMod.natCast_zmod_val]; rfl
      have hB : P.fcFwd2 (fun i => (bitsToNat (fun bit : Fin P.w =>
          fcCanonicalAssign P N p ⟨.B, i, t, bit⟩) : ZMod P.mod)) s = dft P.L P.ω bV (P.idxOut s t) := by
        rw [← P.fcFwd2_fcFwd1_eq_dft bV s t]
        congr 1; funext i; rw [hword_eq .B i t, ZMod.natCast_zmod_val]; rfl
      have hK : P.fcFwd2 (fun i => (bitsToNat (fun bit : Fin P.w =>
          fcCanonicalAssign P N p ⟨.K, i, t, bit⟩) : ZMod P.mod)) s = dft P.L P.ω KV (P.idxOut s t) := by
        rw [← P.fcFwd2_fcFwd1_eq_dft KV s t]
        congr 1; funext i; rw [hword_eq .K i t, ZMod.natCast_zmod_val]
      rw [hA, hB, hK, ← P.dft_cyclicConv]
      -- Show `cyclicConv aV bV + shiftRight KV = limbVec N + 2^k * KV`, then take DFT!
      have htime : ∀ ell : Fin P.L,
          cyclicConv P.L aV bV ell + P.shiftRight KV ell =
            P.limbVec N ell + (2 : ZMod P.mod) ^ P.k * KV ell := by
        intro ell
        have ha0 : ∀ e : Fin P.L, P.La ≤ e.val → limbVal P.k p e.val = 0 := fun e he =>
          limbVal_eq_zero_of_lt (lt_of_lt_of_le hp_hi
            (Nat.pow_le_pow_right (by norm_num) (le_trans P.j_lt_La_mul_k (Nat.mul_le_mul_right P.k he))))
        have hb0 : ∀ e : Fin P.L, P.Lb ≤ e.val → limbVal P.k b e.val = 0 := fun e he =>
          limbVal_eq_zero_of_lt (lt_of_lt_of_le hb_hi
            (Nat.pow_le_pow_right (by norm_num) (le_trans P.d_sub_j_le_Lb_mul_k (Nat.mul_le_mul_right P.k he))))
        have hcc := P.cyclicConv_eq_natLinConvOf (fun e => limbVal P.k p e.val) (fun e => limbVal P.k b e.val) ha0 hb0 ell
        have hconv_eq : P.natLinConvOf (fun e => if h : e < P.L then limbVal P.k p e else 0)
            (fun e => if h : e < P.L then limbVal P.k b e else 0) ell.val = P.natLinConv p b ell.val := by
          unfold FourierCarryParams.natLinConv FourierCarryParams.natLinConvOf
          refine Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => ?_))
          rw [Finset.mem_range] at hx hy
          simp only [lt_of_lt_of_le hx P.La_le_L, lt_of_lt_of_le hy P.Lb_le_L, ↓reduceDIte]
        have hshift_eq : P.shiftRight KV ell = (P.fcCarrySeq p b ell.val : ZMod P.mod) := by
          unfold FourierCarryParams.shiftRight KV
          by_cases h0 : ell.val = 0
          · have hidx : (ell.val + P.L - 1) % P.L = P.L - 1 := by
              rw [h0, zero_add, Nat.mod_eq_of_lt (by have := P.L_pos; omega)]
            change (P.fcCarrySeq p b ((ell.val + P.L - 1) % P.L + 1) : ZMod P.mod) =
              (P.fcCarrySeq p b ell.val : ZMod P.mod)
            rw [hidx, show P.L - 1 + 1 = P.L by have := P.L_pos; omega, hcarry.1, h0]
            rfl
          · have hidx : (ell.val + P.L - 1) % P.L = ell.val - 1 := by
              rw [show ell.val + P.L - 1 = (ell.val - 1) + P.L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by have := ell.isLt; omega)]
            simp only [hidx, show ell.val - 1 + 1 = ell.val by omega]
        change cyclicConv P.L (fun e => (limbVal P.k p e.val : ZMod P.mod))
            (fun e => (limbVal P.k b e.val : ZMod P.mod)) ell + P.shiftRight KV ell = _
        rw [hcc, hconv_eq, hshift_eq]
        have hnat := congrArg (Nat.cast : ℕ → ZMod P.mod) (hcarry.2 ell.val ell.isLt)
        unfold FourierCarryParams.limbVec KV
        push_cast at hnat ⊢
        exact hnat
      have hdft_time : dft P.L P.ω (fun ell => cyclicConv P.L aV bV ell + P.shiftRight KV ell) (P.idxOut s t) =
          dft P.L P.ω (fun ell => P.limbVec N ell + (2 : ZMod P.mod) ^ P.k * KV ell) (P.idxOut s t) := by
        congr 1; funext ell; exact htime ell
      have h1 : dft P.L P.ω (fun ell => cyclicConv P.L aV bV ell + P.shiftRight KV ell) (P.idxOut s t) =
          dft P.L P.ω (cyclicConv P.L aV bV) (P.idxOut s t) +
          P.ω ^ (P.idxOut s t).val * dft P.L P.ω KV (P.idxOut s t) := by
        rw [← P.dft_shiftRight]
        unfold dft; simp_rw [add_mul]; exact Finset.sum_add_distrib
      have h2 : dft P.L P.ω (fun ell => P.limbVec N ell + (2 : ZMod P.mod) ^ P.k * KV ell) (P.idxOut s t) =
          dft P.L P.ω (P.limbVec N) (P.idxOut s t) +
          (2 : ZMod P.mod) ^ P.k * dft P.L P.ω KV (P.idxOut s t) := by
        unfold dft; simp_rw [add_mul, mul_assoc]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h2] at hdft_time
      have hsub := eq_sub_of_add_eq hdft_time
      rw [hsub]; ring
  -- Converse: ANY valid assignment `x` decodes to a unique `p in targetSet` with `x = fcCanonicalAssign P N p`!
  have hvalid_unique : ∀ x : FCEdge P → Bool, G.validAssign x →
      decodeA x ∈ targetSet ∧ x = fcCanonicalAssign P N (decodeA x) := by
    intro x hx
    let word (st : FCStream) (i : Fin P.L2) (t : Fin P.L1) : ℕ :=
      bitsToNat (fun b : Fin P.w => x ⟨st, i, t, b⟩)
    let recZ (st : FCStream) (ell : Fin P.L) : ZMod P.mod :=
      let p := P.equivIn.symm ell
      P.fcInvFwd1 (fun t => (word st p.1 t : ZMod P.mod)) p.1 p.2
    let aL (ell : Fin P.L) : ℕ := (recZ .A ell).val
    let bL (ell : Fin P.L) : ℕ := (recZ .B ell).val
    let KL (ell : Fin P.L) : ℕ := (recZ .K ell).val
    -- Unpack all Color-0 (`Fwd1`) constraints
    have hword_lt : ∀ st i t, word st i t < P.mod := by
      intro st i t
      have hv := hx (.fwd1 st i)
      change predFCFwd1 P prefLen prefVal st i _ = true at hv
      unfold predFCFwd1 at hv
      have h1 := (Bool.and_eq_true _ _ |>.mp hv).1
      rw [decide_eq_true_eq] at h1
      exact h1 t
    have hrec_idx : ∀ st (i : Fin P.L2) (u : Fin P.L1),
        recZ st (P.idxIn i u) = P.fcInvFwd1 (fun t => (word st i t : ZMod P.mod)) i u := by
      intro st i u
      have hsymm : P.equivIn.symm (P.idxIn i u) = (i, u) := P.equivIn.symm_apply_apply (i, u)
      unfold recZ
      rw [hsymm]
    have hA_cond : ∀ (i : Fin P.L2) (u : Fin P.L1),
        let ell := P.idxIn i u
        if ell.val < P.La then
          aL ell < 2 ^ P.k ∧
          (∀ b : Fin P.k,
            let pos := ell.val * P.k + b.val
            (pos = P.j → (aL ell).testBit b.val = true) ∧
            (P.j < pos → (aL ell).testBit b.val = false) ∧
            (pos ≤ P.j → P.d - prefLen ≤ pos → (aL ell).testBit b.val = prefVal.testBit (pos - (P.d - prefLen))))
        else aL ell = 0 := by
      intro i u
      have hv := hx (.fwd1 .A i)
      change predFCFwd1 P prefLen prefVal .A i _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have h2 := hv.2.2 u
      dsimp only [BTN.restrict] at h2
      change if (P.idxIn i u).val < P.La then _ else _
      have heq : aL (P.idxIn i u) = (P.fcInvFwd1 (fun t => (word .A i t : ZMod P.mod)) i u).val := by
        unfold aL; rw [hrec_idx]
      rw [heq]; exact h2
    have hA_hi_pref : ∀ pos : Fin P.d, P.j < pos.val → P.d - prefLen ≤ pos.val →
        prefVal.testBit (pos.val - (P.d - prefLen)) = false := by
      have hv := hx (.fwd1 .A ⟨0, P.L2_pos⟩)
      change predFCFwd1 P prefLen prefVal .A ⟨0, P.L2_pos⟩ _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, ↓reduceIte, decide_eq_true_eq] at hv
      exact hv.2.1
    have hB_cond : ∀ (i : Fin P.L2) (u : Fin P.L1),
        let ell := P.idxIn i u
        if ell.val < P.Lb then
          bL ell < 2 ^ P.k ∧ (∀ b : Fin P.k, P.d - P.j ≤ ell.val * P.k + b.val → (bL ell).testBit b.val = false)
        else bL ell = 0 := by
      intro i u
      have hv := hx (.fwd1 .B i)
      change predFCFwd1 P prefLen prefVal .B i _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have h2 := hv.2 u
      dsimp only [BTN.restrict] at h2
      have heq : bL (P.idxIn i u) = (P.fcInvFwd1 (fun t => (word .B i t : ZMod P.mod)) i u).val := by
        unfold bL; rw [hrec_idx]
      change if (P.idxIn i u).val < P.Lb then _ else _
      rw [heq]; exact h2
    have hK_cond : ∀ (i : Fin P.L2) (u : Fin P.L1),
        let ell := P.idxIn i u
        if ell.val + 1 < P.L then KL ell < P.B_carry else KL ell = 0 := by
      intro i u
      have hv := hx (.fwd1 .K i)
      change predFCFwd1 P prefLen prefVal .K i _ = true at hv
      unfold predFCFwd1 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have h2 := hv.2 u
      dsimp only [BTN.restrict] at h2
      have heq : KL (P.idxIn i u) = (P.fcInvFwd1 (fun t => (word .K i t : ZMod P.mod)) i u).val := by
        unfold KL; rw [hrec_idx]
      change if (P.idxIn i u).val + 1 < P.L then _ else _
      rw [heq]; exact h2
    have ha0 : ∀ ell : Fin P.L, P.La ≤ ell.val → aL ell = 0 := by
      intro ell hell
      have h := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      simp only [not_lt.mpr hell, ↓reduceIte] at h
      exact h
    have ha_lt : ∀ ell : Fin P.L, aL ell < 2 ^ P.k := by
      intro ell
      have h := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      by_cases hlt : ell.val < P.La
      · simp only [hlt, ↓reduceIte] at h; exact h.1
      · simp only [hlt, ↓reduceIte] at h; rw [h]; exact Nat.two_pow_pos P.k
    have hb0 : ∀ ell : Fin P.L, P.Lb ≤ ell.val → bL ell = 0 := by
      intro ell hell
      have h := hB_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      simp only [not_lt.mpr hell, ↓reduceIte] at h
      exact h
    have hb_lt : ∀ ell : Fin P.L, bL ell < 2 ^ P.k := by
      intro ell
      have h := hB_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      by_cases hlt : ell.val < P.Lb
      · simp only [hlt, ↓reduceIte] at h; exact h.1
      · simp only [hlt, ↓reduceIte] at h; rw [h]; exact Nat.two_pow_pos P.k
    have hKlast : KL ⟨P.L - 1, by have := P.L_pos; omega⟩ = 0 := by
      let ell : Fin P.L := ⟨P.L - 1, by have := P.L_pos; omega⟩
      have h := hK_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      have hnot : ¬ (ell.val + 1 < P.L) := by dsimp only [ell]; have := P.L_pos; omega
      simp only [hnot, ↓reduceIte] at h; exact h
    have hK_lt : ∀ ell : Fin P.L, KL ell < P.B_carry := by
      intro ell
      have h := hK_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      rw [hidx] at h
      by_cases hlt : ell.val + 1 < P.L
      · simp only [hlt, ↓reduceIte] at h; exact h
      · simp only [hlt, ↓reduceIte] at h; rw [h]; exact P.B_carry_pos
    -- Unpack Color-1 (`M_t`) Fourier-Carry equations using `fcFwd1_fcInvFwd1` and `fcFwd2_fcFwd1_eq_dft`
    have hword_from_rec : ∀ st (i : Fin P.L2) (t : Fin P.L1),
        (word st i t : ZMod P.mod) = P.fcFwd1 (fun u => recZ st (P.idxIn i u)) i t := by
      intro st i t
      have hfun : (fun u => recZ st (P.idxIn i u)) = P.fcInvFwd1 (fun t' => (word st i t' : ZMod P.mod)) i := by
        funext u; exact hrec_idx st i u
      rw [hfun, P.fcFwd1_fcInvFwd1]
    have hFC : ∀ r : Fin P.L,
        dft P.L P.ω (fun ell => (aL ell : ZMod P.mod)) r *
        dft P.L P.ω (fun ell => (bL ell : ZMod P.mod)) r =
          dft P.L P.ω (P.limbVec N) r +
          ((2 : ZMod P.mod) ^ P.k - P.ω ^ r.val) *
            dft P.L P.ω (fun ell => (KL ell : ZMod P.mod)) r := by
      intro r
      let stPair := P.equivOut.symm r
      have hr_eq : P.idxOut stPair.1 stPair.2 = r := P.equivOut.apply_symm_apply r
      have hv := hx (.merged stPair.2)
      change predFCMerged P N stPair.2 _ = true at hv
      unfold predFCMerged at hv
      rw [decide_eq_true_eq] at hv
      have hs := hv stPair.1
      dsimp only [BTN.restrict] at hs
      have hcast_stream : ∀ st,
          P.fcFwd2 (fun i => (word st i stPair.2 : ZMod P.mod)) stPair.1 =
            dft P.L P.ω (fun ell => ((recZ st ell).val : ZMod P.mod)) (P.idxOut stPair.1 stPair.2) := by
        intro st
        have h1 : (fun i => (word st i stPair.2 : ZMod P.mod)) =
            (fun i => P.fcFwd1 (fun u => recZ st (P.idxIn i u)) i stPair.2) := by
          funext i; exact hword_from_rec st i stPair.2
        rw [h1, P.fcFwd2_fcFwd1_eq_dft]
        congr 1; funext ell; exact (ZMod.natCast_zmod_val _).symm
      rw [hcast_stream .A, hcast_stream .B, hcast_stream .K, hr_eq] at hs
      exact hs
    -- Apply `fourierCarry_imp_exact_mul`!
    have hmain := P.fourierCarry_imp_exact_mul N hN_hi aL bL KL ha0 ha_lt hb0 hb_lt hKlast hK_lt hFC
    dsimp only at hmain
    obtain ⟨hmul, ha_rec, hb_rec, hK_rec⟩ := hmain
    set a := ∑ p ∈ Finset.range P.La, (if hp : p < P.L then aL ⟨p, hp⟩ else 0) * 2 ^ (p * P.k)
    set b := ∑ q ∈ Finset.range P.Lb, (if hq : q < P.L then bL ⟨q, hq⟩ else 0) * 2 ^ (q * P.k)
    have hdec_eq : decodeA x = a := by
      unfold decodeA
      refine Finset.sum_congr rfl (fun ell _ => ?_)
      split_ifs with hell
      · rfl
      · rfl
    -- Prove `2^j <= a < 2^(j+1)` and prefix matches `prefVal`
    have ha_lt_pow : a < 2 ^ (P.j + 1) := by
      by_contra hge
      have hge' : 2 ^ (P.j + 1) ≤ a := not_lt.mp hge
      have ha_lt_Lak : a < 2 ^ (P.La * P.k) := by
        have hsum_lt : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ idx < n, f idx < 2 ^ P.k) →
            ∑ idx ∈ Finset.range n, f idx * 2 ^ (idx * P.k) < 2 ^ (n * P.k) := by
          intro n; induction n with
          | zero => intro _ _; simp
          | succ n ih =>
            intro f hf; rw [Finset.sum_range_succ, show (n + 1) * P.k = n * P.k + P.k by ring, pow_add]
            have h1 := ih f (fun idx hidx => hf idx (by omega))
            have h2 : f n + 1 ≤ 2 ^ P.k := hf n (by omega)
            have h3 : (f n + 1) * 2 ^ (n * P.k) ≤ 2 ^ P.k * 2 ^ (n * P.k) := Nat.mul_le_mul_right _ h2
            linarith
        exact hsum_lt P.La _ (fun idx hidx => by simp only [lt_of_lt_of_le hidx P.La_le_L, ↓reduceDIte]; exact ha_lt _)
      -- Take MSB `pos = Nat.log 2 a`: `j + 1 <= pos < La * k`, so `a.testBit pos = true`, contradicting `hA_cond`!
      set pos := Nat.log 2 a
      have hpos_ge : P.j + 1 ≤ pos := Nat.le_log_of_pow_le (by norm_num) hge'
      have hpos_lt : pos < P.La * P.k :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (by have : 0 < 2 ^ (P.j + 1) := Nat.two_pow_pos _; omega)).mpr ha_lt_Lak
      have hbit_true : a.testBit pos = true := by
        have ha_pos : 0 < a := by have : 0 < 2 ^ (P.j + 1) := Nat.two_pow_pos _; omega
        have hlo : 2 ^ pos ≤ a := Nat.pow_log_le_self 2 (by omega)
        have hhi : a < 2 ^ (pos + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
        have hdiv : a / 2 ^ pos = 1 := by
          have h1 : 1 ≤ a / 2 ^ pos := Nat.div_pos hlo (Nat.two_pow_pos pos)
          have h2 : a / 2 ^ pos < 2 := by rw [pow_succ] at hhi; exact Nat.div_lt_of_lt_mul (by linarith)
          omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
      have hell_lt : pos / P.k < P.La := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hell_L : pos / P.k < P.L := lt_of_lt_of_le hell_lt P.La_le_L
      let ell : Fin P.L := ⟨pos / P.k, hell_L⟩
      let bit : Fin P.k := ⟨pos % P.k, Nat.mod_lt pos P.hk⟩
      have hpos_eq : ell.val * P.k + bit.val = pos := by
        dsimp only [ell, bit]; rw [mul_comm]; exact Nat.div_add_mod pos P.k
      have hc := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      dsimp only at hc
      rw [hidx] at hc
      have hell_lt' : ell.val < P.La := hell_lt
      simp only [hell_lt', ↓reduceIte] at hc
      have hfalse := (hc.2 bit).2.1 (by omega)
      rw [ha_rec ell, limbVal_testBit P.k a ell.val bit.isLt, hpos_eq, hbit_true] at hfalse
      exact Bool.noConfusion hfalse
    have ha_ge_pow : 2 ^ P.j ≤ a := by
      have hell_lt : P.j / P.k < P.La := by unfold FourierCarryParams.La; omega
      have hell_L : P.j / P.k < P.L := lt_of_lt_of_le hell_lt P.La_le_L
      let ell : Fin P.L := ⟨P.j / P.k, hell_L⟩
      let bit : Fin P.k := ⟨P.j % P.k, Nat.mod_lt P.j P.hk⟩
      have hj_eq : ell.val * P.k + bit.val = P.j := by
        dsimp only [ell, bit]; rw [mul_comm]; exact Nat.div_add_mod P.j P.k
      have hc := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
      have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
      dsimp only at hc
      rw [hidx] at hc
      have hell_lt' : ell.val < P.La := hell_lt
      simp only [hell_lt', ↓reduceIte] at hc
      have htrue := (hc.2 bit).1 hj_eq
      rw [ha_rec ell, limbVal_testBit P.k a ell.val bit.isLt, hj_eq] at htrue
      by_contra hlt
      have hfalse := Nat.testBit_lt_two_pow (not_le.mp hlt)
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have ha_pref : a / 2 ^ (P.d - prefLen) = prefVal := by
      have ha_lt_d : a < 2 ^ P.d :=
        lt_of_lt_of_le ha_lt_pow (Nat.pow_le_pow_right (by norm_num) (by have := P.hjd; have := P.hd; omega))
      rw [div_two_pow_eq_iff_testBit hpref hpv ha_lt_d]
      intro pos hpos hge
      by_cases hle_j : pos ≤ P.j
      · have hell_lt : pos / P.k < P.La := by
          unfold FourierCarryParams.La
          have : pos / P.k ≤ P.j / P.k := Nat.div_le_div_right hle_j
          omega
        have hell_L : pos / P.k < P.L := lt_of_lt_of_le hell_lt P.La_le_L
        let ell : Fin P.L := ⟨pos / P.k, hell_L⟩
        let bit : Fin P.k := ⟨pos % P.k, Nat.mod_lt pos P.hk⟩
        have hpos_eq : ell.val * P.k + bit.val = pos := by
          dsimp only [ell, bit]; rw [mul_comm]; exact Nat.div_add_mod pos P.k
        have hc := hA_cond (P.equivIn.symm ell).1 (P.equivIn.symm ell).2
        have hidx : P.idxIn (P.equivIn.symm ell).1 (P.equivIn.symm ell).2 = ell := P.equivIn.apply_symm_apply ell
        dsimp only at hc
        rw [hidx] at hc
        have hell_lt' : ell.val < P.La := hell_lt
        simp only [hell_lt', ↓reduceIte] at hc
        have hbit := (hc.2 bit).2.2 (by omega) (by omega)
        rw [ha_rec ell, limbVal_testBit P.k a ell.val bit.isLt, hpos_eq] at hbit
        exact hbit
      · have hgt_j : P.j < pos := not_le.mp hle_j
        rw [hA_hi_pref ⟨pos, hpos⟩ hgt_j hge]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha_lt_pow (Nat.pow_le_pow_right (by norm_num) hgt_j))
    have ha_mem : a ∈ targetSet := by
      simp only [targetSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨ha_ge_pow, ha_lt_pow⟩, ⟨b, hmul.symm⟩, ha_pref⟩
    have hb_eq_div : b = N / a := by
      have ha_pos : 0 < a := lt_of_lt_of_le (Nat.two_pow_pos P.j) ha_ge_pow
      rw [← hmul, Nat.mul_div_cancel_left b ha_pos]
    -- Show `x = fcCanonicalAssign P N a` on every edge `e`
    have hx_eq : x = fcCanonicalAssign P N a := by
      funext e
      rcases e with ⟨st, i, t, bit⟩
      cases st with
      | A =>
        have hcol : (fun u => recZ .A (P.idxIn i u)) =
            fun u => (limbVal P.k a (P.idxIn i u).val : ZMod P.mod) := by
          funext u; rw [← ZMod.natCast_zmod_val (recZ .A _)]; exact congrArg Nat.cast (ha_rec _)
        have hw_eq : word .A i t = (P.fcFwd1 (fun u => (limbVal P.k a (P.idxIn i u).val : ZMod P.mod)) i t).val := by
          have hz := hword_from_rec .A i t
          rw [hcol] at hz
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (hword_lt .A i t)] at hval
        have hbits_eq : (fun b' : Fin P.w => x ⟨.A, i, t, b'⟩) = natToBits P.w (word .A i t) :=
          (natToBits_bitsToNat _).symm
        have hb_eval := congrFun hbits_eq bit
        rw [hw_eq] at hb_eval
        exact hb_eval
      | B =>
        have hcol : (fun u => recZ .B (P.idxIn i u)) =
            fun u => (limbVal P.k (N / a) (P.idxIn i u).val : ZMod P.mod) := by
          funext u; rw [← ZMod.natCast_zmod_val (recZ .B _), ← hb_eq_div]; exact congrArg Nat.cast (hb_rec _)
        have hw_eq : word .B i t = (P.fcFwd1 (fun u => (limbVal P.k (N / a) (P.idxIn i u).val : ZMod P.mod)) i t).val := by
          have hz := hword_from_rec .B i t
          rw [hcol] at hz
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (hword_lt .B i t)] at hval
        have hbits_eq : (fun b' : Fin P.w => x ⟨.B, i, t, b'⟩) = natToBits P.w (word .B i t) :=
          (natToBits_bitsToNat _).symm
        have hb_eval := congrFun hbits_eq bit
        rw [hw_eq] at hb_eval
        exact hb_eval
      | K =>
        have hcol : (fun u => recZ .K (P.idxIn i u)) =
            fun u => (P.fcCarrySeq a (N / a) ((P.idxIn i u).val + 1) : ZMod P.mod) := by
          funext u; rw [← ZMod.natCast_zmod_val (recZ .K _), ← hb_eq_div]; exact congrArg Nat.cast (hK_rec _)
        have hw_eq : word .K i t = (P.fcFwd1 (fun u => (P.fcCarrySeq a (N / a) ((P.idxIn i u).val + 1) : ZMod P.mod)) i t).val := by
          have hz := hword_from_rec .K i t
          rw [hcol] at hz
          have hval := congrArg ZMod.val hz
          rwa [ZMod.val_natCast_of_lt (hword_lt .K i t)] at hval
        have hbits_eq : (fun b' : Fin P.w => x ⟨.K, i, t, b'⟩) = natToBits P.w (word .K i t) :=
          (natToBits_bitsToNat _).symm
        have hb_eval := congrFun hbits_eq bit
        rw [hw_eq] at hb_eval
        exact hb_eval
    rw [hdec_eq]
    exact ⟨ha_mem, hx_eq⟩
  -- Left inverse `decodeA (fcCanonicalAssign P N p) = p` for `p in targetSet`
  have hdecode_canon : ∀ p ∈ targetSet, decodeA (fcCanonicalAssign P N p) = p := by
    intro p hp
    simp only [targetSet, Finset.mem_filter, Finset.mem_Ico] at hp
    have hp_hi := hp.1.2
    have hp_lt_Lak : p < 2 ^ (P.La * P.k) :=
      lt_of_lt_of_le hp_hi (Nat.pow_le_pow_right (by norm_num) P.j_lt_La_mul_k)
    conv_rhs => rw [← sum_limbVal_eq P.k P.La p hp_lt_Lak]
    unfold decodeA
    refine Finset.sum_congr rfl (fun ell hell => ?_)
    rw [Finset.mem_range] at hell
    have hell_L : ell < P.L := lt_of_lt_of_le hell P.La_le_L
    simp only [hell_L, ↓reduceDIte]
    congr 1
    let i : Fin P.L2 := ⟨ell % P.L2, Nat.mod_lt _ P.L2_pos⟩
    let u : Fin P.L1 := ⟨ell / P.L2, Nat.div_lt_of_lt_mul (P.L2_mul_L1.symm ▸ hell_L)⟩
    have hf : (fun t : Fin P.L1 =>
        (bitsToNat (fun b : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t, b⟩) : ZMod P.mod)) =
        P.fcFwd1 (fun u' => (limbVal P.k p (P.idxIn i u').val : ZMod P.mod)) i := by
      funext t
      have hw : bitsToNat (fun b : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t, b⟩) =
          (P.fcFwd1 (fun u' => (limbVal P.k p (P.idxIn i u').val : ZMod P.mod)) i t).val := by
        have hbits : (fun b : Fin P.w => fcCanonicalAssign P N p ⟨.A, i, t, b⟩) =
            natToBits P.w (P.fcFwd1 (fun u' => (limbVal P.k p (P.idxIn i u').val : ZMod P.mod)) i t).val := by
          funext bit; rfl
        rw [hbits]
        exact bitsToNat_natToBits (lt_of_lt_of_le (P.fcFwd1 _ i t).val_lt P.mod_le_two_pow_w)
      rw [hw, ZMod.natCast_zmod_val]
    rw [hf, P.fcInvFwd1_fcFwd1]
    have hidx : (P.idxIn i u).val = ell := Nat.mod_add_div ell P.L2
    rw [hidx]
    exact ZMod.val_natCast_of_lt (lt_trans (limbVal_lt _ _ _) P.two_pow_k_lt_mod)
  -- Conclude `G.Z = targetSet.card` via `Finset.card_bij`!
  let canon (p : ℕ) : G.E → Bool := fcCanonicalAssign P N p
  change (Finset.univ.filter (fun x : G.E → Bool => G.validAssign x)).card = targetSet.card
  symm
  refine Finset.card_bij (fun p _ => canon p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcanon_valid p hp⟩
  · intro p1 hp1 p2 hp2 heq
    have h1 := congrArg decodeA heq
    rwa [hdecode_canon p1 hp1, hdecode_canon p2 hp2] at h1
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hmem, heq⟩ := hvalid_unique x hx.2
    exact ⟨decodeA x, hmem, heq.symm⟩

/-- **Exact Sum over Bit-Length Slices `j in {1, ..., d - 2}`:**
For EVERY `d >= 3`, EVERY `N in [2^(d-1), 2^d)`, and ANY family of valid slice parameters
`Ps j`, summing `Z(G_j)` over `1 <= j <= d - 2` equals the exact count of ALL nontrivial
divisors `1 < p < N` of `N` matching prefix `(prefLen, prefVal)`! -/
theorem fourierCarryFactor_sum_j_eq_all_divisors {d N prefLen prefVal : ℕ}
    (hd : 3 ≤ d) (hN_lo : 2 ^ (d - 1) ≤ N) (hN_hi : N < 2 ^ d)
    (hpref : prefLen ≤ d) (hpv : prefVal < 2 ^ prefLen)
    (Ps : (j : ℕ) → 1 ≤ j → j ≤ d - 2 → FourierCarryParams)
    (hPd : ∀ j hj1 hjd, (Ps j hj1 hjd).d = d)
    (hPj : ∀ j hj1 hjd, (Ps j hj1 hjd).j = j) :
    (∑ j ∈ (Finset.Icc 1 (d - 2)).attach,
        (fourierCarryFactorBTN (Ps j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
          N prefLen prefVal).Z) =
      ((Finset.Ioo 1 N).filter (fun p => p ∣ N ∧ p / 2 ^ (d - prefLen) = prefVal)).card := by
  have hZ : ∀ j : {x // x ∈ Finset.Icc 1 (d - 2)},
      (fourierCarryFactorBTN (Ps j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
        N prefLen prefVal).Z =
      ((Finset.Ico (2 ^ j.1) (2 ^ (j.1 + 1))).filter
        (fun p => p ∣ N ∧ p / 2 ^ (d - prefLen) = prefVal)).card := by
    intro j
    set P := Ps j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
    have h1 := hPd j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
    have h2 := hPj j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
    have hpar := fourierCarryFactor_parsimonious P N prefLen prefVal
      (by rwa [h1]) (by rwa [h1]) hpv
    rw [h1, h2] at hpar
    exact hpar
  simp_rw [hZ]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc,
      Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]
    constructor
    · rintro ⟨j, ⟨hj1, hjd⟩, ⟨hp_lo, hp_hi⟩, hdvd, hpr⟩
      have h1 : 2 ≤ 2 ^ j :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      have h2 : 2 ^ (j + 1) ≤ 2 ^ (d - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨⟨by omega, by omega⟩, hdvd, hpr⟩
    · rintro ⟨⟨hp1, hpN⟩, hdvd, hpr⟩
      -- Since `p | N`, `1 < p < N < 2^d`, we have `N / p >= 2`, so `2 * p <= N < 2^d`, hence `p < 2^(d - 1)`.
      have hp_lt_half : p < 2 ^ (d - 1) := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hlt
          have hq1 : q = 0 ∨ q = 1 := by omega
          rcases hq1 with rfl | rfl
          · have : 0 < 2 ^ (d - 1) := Nat.two_pow_pos _; omega
          · omega
        have h2p : 2 * p < 2 * 2 ^ (d - 1) := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
          calc 2 * p ≤ p * q := by nlinarith
            _ = N := hq.symm
            _ < 2 ^ d := hN_hi
        omega
      refine ⟨Nat.log 2 p, ⟨?_, ?_⟩, ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) p⟩, hdvd, hpr⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
      · have hlt : Nat.log 2 p < d - 1 :=
          (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hp_lt_half
        omega
  · intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    have hval_ne : j1.1 ≠ j2.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : 2 ^ (j1.1 + 1) ≤ 2 ^ j2.1 := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j2.1 + 1) ≤ 2 ^ j1.1 := Nat.pow_le_pow_right (by norm_num) hgt
      omega

/-! ### 7. Unconditional Schedules: `6.00 d + 4 d^(2/3)`, `s^(9/10)`, and `delta_0 = 1/4` Regime -/

lemma le_mul_ceil_div_fc {x m : ℕ} (hm : 0 < m) : x ≤ ((x + m - 1) / m) * m := by
  have h1 := Nat.div_add_mod (x + m - 1) m
  have h2 := Nat.mod_lt (x + m - 1) hm
  rw [mul_comm] at h1; omega

private lemma le_two_pow_pred_fc : ∀ μ : ℕ, 2 ≤ μ → μ ≤ 2 ^ (μ - 1) := by
  intro μ hμ
  induction μ with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have h1 := ih hn
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      simp only [Nat.add_sub_cancel]; omega
    · have : n = 1 := by omega
      subst this; norm_num

/-- Universal builder from any `μ >= 2` with `k = ceil(d / L)` and `m = ceil((2k+μ)/halfL)*halfL`. -/
def mkFCParams (d j μ : ℕ) (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) (hμ : 2 ≤ μ) :
    FourierCarryParams :=
  let L := 2 ^ μ
  let halfL := 2 ^ (μ - 1)
  let k := (d + L - 1) / L
  let m := ((2 * k + μ + halfL - 1) / halfL) * halfL
  have hk_pos : 1 ≤ k := Nat.div_pos (by have : 1 ≤ L := Nat.one_le_two_pow; omega) (Nat.two_pow_pos μ)
  have hLk : d ≤ L * k := by
    have := le_mul_ceil_div_fc (x := d) (m := L) (Nat.two_pow_pos μ)
    rwa [mul_comm] at this
  have hm_ge : 2 * k + μ ≤ m := le_mul_ceil_div_fc (Nat.two_pow_pos _)
  { d := d
    j := j
    μ := μ
    k := k
    m := m
    hd := hd
    hj1 := hj1
    hjd := hjd
    hμ := hμ
    hk := hk_pos
    hLk := hLk
    hm_bound := by
      -- Prove `min(La, Lb) <= halfL = 2^(μ-1)`, hence `min * 2^(2k) <= 2^(2k + μ - 1) <= 2^m`.
      have hmin : min (1 + j / k) ((d - j + k - 1) / k) ≤ halfL := by
        set q1 := j / k
        set r1 := j % k
        set q2 := (d - j) / k
        set r2 := (d - j) % k
        have h1 : k * q1 + r1 = j := Nat.div_add_mod j k
        have h2 : k * q2 + r2 = d - j := Nat.div_add_mod (d - j) k
        have hr2 : r2 < k := Nat.mod_lt (d - j) hk_pos
        have hLb : (d - j + k - 1) / k = if r2 = 0 then q2 else q2 + 1 := by
          by_cases hr : r2 = 0
          · simp only [hr, ↓reduceIte]
            have hnum : d - j + k - 1 = (k - 1) + k * q2 := by omega
            rw [hnum, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt (by omega : k - 1 < k), zero_add]
          · simp only [hr, ↓reduceIte]
            have hnum : d - j + k - 1 = (r2 - 1) + k * (q2 + 1) := by
              rw [Nat.mul_add, mul_one]; omega
            rw [hnum, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt (by omega : r2 - 1 < k), zero_add]
        have hsum_d : (q1 + q2) * k + r1 + r2 = d := by
          calc (q1 + q2) * k + r1 + r2 = (k * q1 + r1) + (k * q2 + r2) := by ring
            _ = j + (d - j) := by rw [h1, h2]
            _ = d := by omega
        have hsum : (1 + q1) + (d - j + k - 1) / k - 1 ≤ L := by
          rw [hLb]
          split_ifs with hr
          · have hmul : (q1 + q2) * k ≤ L * k := by omega
            have hle : q1 + q2 ≤ L := Nat.le_of_mul_le_mul_right hmul hk_pos
            have heq : 1 + q1 + q2 - 1 = q1 + q2 := by
              rw [Nat.add_comm 1 q1, Nat.add_assoc, Nat.add_comm 1 q2, ← Nat.add_assoc, Nat.add_sub_cancel]
            rw [heq]; exact hle
          · have hmul : (q1 + q2) * k < L * k := by omega
            have hlt : q1 + q2 < L := Nat.lt_of_mul_lt_mul_right hmul
            have heq : 1 + q1 + (q2 + 1) - 1 = q1 + q2 + 1 := by
              rw [Nat.add_comm 1 q1, ← Nat.add_assoc, Nat.add_sub_cancel]; ring
            rw [heq]; exact hlt
        have h2half : 2 * halfL = L := by
          unfold halfL L
          rw [← pow_succ', show μ - 1 + 1 = μ by omega]
        omega
      calc min (1 + j / k) ((d - j + k - 1) / k) * 2 ^ (2 * k)
          ≤ 2 ^ (μ - 1) * 2 ^ (2 * k) := Nat.mul_le_mul_right _ hmin
        _ = 2 ^ (μ - 1 + 2 * k) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    hm_ge4 := by omega
    hm_dvd := dvd_mul_left _ _ }

/-- Universal edge-count upper bound for `mkFCParams` whenever `μ >= 3` (`L >= 8`):
`edgeCount <= 6 * d + 4 * L^2`. -/
lemma mkFCParams_edgeCount_le {d j μ : ℕ} (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (hμ3 : 3 ≤ μ) (N prefLen prefVal : ℕ) :
    let P := mkFCParams d j μ hd hj1 hjd (by omega)
    (fourierCarryFactorBTN P N prefLen prefVal).edgeCount ≤ 6 * d + 4 * P.L ^ 2 := by
  intro P
  rw [fc_edgeCount_eq]
  have hLk_le : P.L * P.k ≤ d + P.L := by
    have h1 : P.k * P.L ≤ d + P.L - 1 := Nat.div_mul_le_self (d + P.L - 1) P.L
    rw [mul_comm] at h1; omega
  have hw_le : P.w ≤ 2 * P.k + P.μ + P.halfL := by
    unfold FourierCarryParams.w
    have hm_le : P.m ≤ 2 * P.k + P.μ + P.halfL - 1 :=
      Nat.div_mul_le_self (2 * P.k + P.μ + P.halfL - 1) P.halfL
    have := P.halfL_pos; omega
  have h2half := P.two_mul_halfL
  have hμ_le_half : P.μ ≤ P.halfL := le_two_pow_pred_fc P.μ P.hμ
  have hL8 : 8 ≤ P.L := by
    unfold FourierCarryParams.L
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) hμ3
  have h1 : 3 * P.L * P.w ≤ 6 * (P.L * P.k) + 3 * P.L * P.μ + 3 * P.L * P.halfL := by
    calc 3 * P.L * P.w ≤ 3 * P.L * (2 * P.k + P.μ + P.halfL) := Nat.mul_le_mul_left _ hw_le
      _ = 6 * (P.L * P.k) + 3 * P.L * P.μ + 3 * P.L * P.halfL := by ring
  have h2 : 3 * P.L * P.μ + 3 * P.L * P.halfL ≤ 3 * P.L ^ 2 := by
    have hA : 3 * P.L * P.μ ≤ 3 * P.L * P.halfL := Nat.mul_le_mul_left (3 * P.L) hμ_le_half
    have hB : 3 * P.L * P.halfL + 3 * P.L * P.halfL = 3 * P.L ^ 2 := by rw [← h2half]; ring
    omega
  have h3 : 6 * P.L ≤ P.L ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right P.L (by omega)
  omega

/-- **Optimal `L ~ d^(1/3)` Schedule (`fcOptimalParams`):**
Achieves `6.00 d + 4 d^(2/3)`, `< 7 d` and `maxDeg^10 <= edgeCount^9` for ALL `d >= 2^10`,
and `< 6.1 d` for ALL `d >= 2^18`. -/
def fcOptimalParams (d j : ℕ) (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) :
    FourierCarryParams :=
  mkFCParams d j (max 2 (Nat.log 2 d / 3)) hd hj1 hjd (le_max_left 2 _)

/-- **Headline Theorem 2A (`6.00 d + 4 d^(2/3)`, `< 7 d`, and `maxDeg <= ceil(s^(9/10))` for ALL `d >= 2^10`):** -/
theorem fcOptimal_bounds {d j : ℕ} (hd : 2 ^ 10 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcOptimalParams d j (by omega) hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    G.IsProperTwoColoring ∧
    G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 ∧
    (G.edgeCount : ℝ) ≤ 6 * (d : ℝ) + 4 * (d : ℝ) ^ ((2 : ℝ) / 3) ∧
    G.edgeCount < 7 * d ∧
    G.maxDeg ^ 10 ≤ G.edgeCount ^ 9 ∧
    G.maxDeg ≤ Nat.ceil ((G.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) := by
  intro P G
  have hlog : 10 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) hd
  have hμ_eq : P.μ = Nat.log 2 d / 3 := max_eq_right (by omega)
  have hμ3 : 3 ≤ P.μ := by omega
  have hL8 : 8 ≤ P.L := by
    unfold FourierCarryParams.L
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ P.μ := Nat.pow_le_pow_right (by norm_num) hμ3
  have hL3_le : P.L ^ 3 ≤ d := by
    unfold FourierCarryParams.L; rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))
  have hd_lt : d < 8 * P.L ^ 3 := by
    unfold FourierCarryParams.L; rw [← pow_mul, show 8 = 2 ^ 3 by norm_num, ← pow_add]
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) d)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hE_le : G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 :=
    mkFCParams_edgeCount_le (by omega) hj1 hjd hμ3 N prefLen prefVal
  have hE_lt7 : G.edgeCount < 7 * d := by
    have h4L2 : 4 * P.L ^ 2 < P.L ^ 3 := by
      rw [show P.L ^ 3 = P.L * P.L ^ 2 by ring]
      have hpos : 0 < P.L ^ 2 := by positivity
      nlinarith
    omega
  have hE_real : (G.edgeCount : ℝ) ≤ 6 * (d : ℝ) + 4 * (d : ℝ) ^ ((2 : ℝ) / 3) := by
    have hL2_r : ((P.L ^ 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) / 3) := by
      have hL0 : (0 : ℝ) ≤ (P.L : ℝ) := Nat.cast_nonneg _
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      have hcub : ((P.L : ℝ) ^ 2) ^ (3 : ℝ) ≤ ((d : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul hd0, show (2 : ℝ) / 3 * 3 = 2 by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        have h1 : (P.L : ℝ) ^ 3 ≤ (d : ℝ) := by exact_mod_cast hL3_le
        have h2 : ((P.L : ℝ) ^ 3) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        calc ((P.L : ℝ) ^ 2) ^ 3 = ((P.L : ℝ) ^ 3) ^ 2 := by ring
          _ ≤ (d : ℝ) ^ 2 := h2
      have hbase := (Real.rpow_le_rpow_iff (by positivity) (Real.rpow_nonneg hd0 _) (by norm_num)).mp hcub
      simpa [Nat.cast_pow] using hbase
    have hcast : (G.edgeCount : ℝ) ≤ 6 * (d : ℝ) + 4 * ((P.L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hE_le
    linarith
  -- Degree bound via exact identity `G.edgeCount = P.L1 * G.maxDeg`!
  have hE_eq_L1D : G.edgeCount = P.L1 * G.maxDeg := by
    rw [fc_edgeCount_eq, fc_maxDeg_eq, ← P.L1_mul_L2]; ring
  have hdeg_le_L19 : G.maxDeg ≤ P.L1 ^ 9 := by
    have hE_lt : G.edgeCount < 56 * P.L ^ 3 := by omega
    have hL5 : 56 * P.L ^ 3 ≤ P.L ^ 5 := by
      have h56 : 56 ≤ P.L ^ 2 := by nlinarith
      calc 56 * P.L ^ 3 ≤ P.L ^ 2 * P.L ^ 3 := Nat.mul_le_mul_right _ h56
        _ = P.L ^ 5 := by ring
    have hL10 : P.L ^ 5 ≤ P.L1 ^ 10 := by
      calc P.L ^ 5 ≤ (P.L1 ^ 2) ^ 5 := Nat.pow_le_pow_left P.L_le_L1_sq 5
        _ = P.L1 ^ 10 := by ring
    have hmul : P.L1 * G.maxDeg ≤ P.L1 * P.L1 ^ 9 := by
      rw [← hE_eq_L1D, ← pow_succ']
      change G.edgeCount ≤ P.L1 ^ 10
      omega
    exact Nat.le_of_mul_le_mul_left hmul P.L1_pos
  have hpow10 : G.maxDeg ^ 10 ≤ G.edgeCount ^ 9 := by
    rw [hE_eq_L1D, mul_pow, pow_succ']
    exact Nat.mul_le_mul_right (G.maxDeg ^ 9) hdeg_le_L19
  have hceil910 : G.maxDeg ≤ Nat.ceil ((G.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) := by
    have hreal : (G.maxDeg : ℝ) ≤ (G.edgeCount : ℝ) ^ ((9 : ℝ) / 10) := by
      have ha0 : (0 : ℝ) ≤ G.maxDeg := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ G.edgeCount := Nat.cast_nonneg _
      have hr : ((G.maxDeg : ℝ) ^ (10 : ℕ)) ≤ (G.edgeCount : ℝ) ^ (9 : ℕ) := by exact_mod_cast hpow10
      have hr' : (G.maxDeg : ℝ) ^ (10 : ℝ) ≤ ((G.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℝ) := by
        rw [← Real.rpow_mul hb0, show (9 : ℝ) / 10 * 10 = 9 by norm_num,
          show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]; exact hr
      exact (Real.rpow_le_rpow_iff ha0 (Real.rpow_nonneg hb0 _) (by norm_num)).mp hr'
    exact_mod_cast le_trans hreal (Nat.le_ceil _)
  exact ⟨fc_isProperTwoColoring P N prefLen prefVal, hE_le, hE_real, hE_lt7, hpow10, hceil910⟩

/-- **Headline Theorem 2B (`< 6.1 * d` Bipartite Edge Count for ALL `d >= 2^18`):** -/
theorem fcOptimal_edgeCount_lt_6_1d {d j : ℕ} (hd : 2 ^ 18 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcOptimalParams d j (by omega) hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    10 * G.edgeCount < 61 * d ∧ (G.edgeCount : ℝ) < 6.1 * (d : ℝ) := by
  intro P G
  have hlog : 18 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) hd
  have hμ_eq : P.μ = Nat.log 2 d / 3 := max_eq_right (by omega)
  have hμ6 : 6 ≤ P.μ := by omega
  have hL64 : 64 ≤ P.L := by
    unfold FourierCarryParams.L
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ P.μ := Nat.pow_le_pow_right (by norm_num) hμ6
  have hL3_le : P.L ^ 3 ≤ d := by
    unfold FourierCarryParams.L; rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))
  have hE_le : G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 :=
    mkFCParams_edgeCount_le (by omega) hj1 hjd (by omega) N prefLen prefVal
  have h40 : 40 * P.L ^ 2 < P.L ^ 3 := by
    rw [show P.L ^ 3 = P.L * P.L ^ 2 by ring]
    have hpos : 0 < P.L ^ 2 := by positivity
    nlinarith
  have h10 : 10 * G.edgeCount < 61 * d := by omega
  refine ⟨h10, ?_⟩
  have hcast : (10 : ℝ) * (G.edgeCount : ℝ) < 61 * (d : ℝ) := by exact_mod_cast h10
  linarith

private lemma two_mul_add_eight_le_two_pow : ∀ s : ℕ, 5 ≤ s → 2 * s + 8 ≤ 2 ^ s := by
  intro s hs
  induction s with
  | zero => omega
  | succ n ih =>
    by_cases hn : 5 ≤ n
    · have h1 := ih hn
      rw [pow_succ']
      omega
    · have : n = 4 := by omega
      subst this; norm_num

/-- **Mission Epsilon `delta_0 = 1/4` Low-Degree Schedule (`fcLowDegParams`):**
Sets `mu = (log_2 d) / 2 - log_2(log_2 d) - 1`, giving `L ~ d^(1/2) / log_2 d`,
`edgeCount < 6.02 * d`, `maxDeg <= 14 * d^(3/4) * sqrt(log_2 d)`, and parallel multiplicity
`mu_max = w <= 10 * sqrt(d) * log_2 d` for ALL `d >= 2^16`! -/
def fcLowDegParams (d j : ℕ) (hd : 2 ^ 16 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) :
    FourierCarryParams :=
  let B := Nat.log 2 d
  let s := Nat.log 2 B
  let μ := B / 2 - s - 1
  have hμ3 : 3 ≤ μ := by
    have hB16 : 16 ≤ B := Nat.le_log_of_pow_le (by norm_num) hd
    have hs4 : 4 ≤ s := Nat.le_log_of_pow_le (by norm_num) hB16
    by_cases hs5 : 5 ≤ s
    · have hpow := two_mul_add_eight_le_two_pow s hs5
      have hle : 2 ^ s ≤ B := Nat.pow_log_le_self 2 (by omega)
      omega
    · have hs_eq : s = 4 := by omega
      omega
  mkFCParams d j μ (by omega) hj1 hjd (by omega)

/-- **Headline Theorem 3 (Mission Epsilon `delta_0 = 1/4` Regime Bounds for ALL `d >= 2^16`):**
Simultaneously proves strict 2-coloring, `< 6.02 * d` edge count (`64 * edgeCount < 385 * d`),
`maxDeg <= 14 * d^(3/4) * sqrt(log_2 d)`, and parallel-edge multiplicity
`w <= 10 * sqrt(d) * log_2 d`! -/
theorem fcLowDeg_bounds {d j : ℕ} (hd : 2 ^ 16 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcLowDegParams d j hd hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    G.IsProperTwoColoring ∧
    64 * G.edgeCount < 385 * d ∧
    G.edgeCount < 7 * d ∧
    G.maxDeg ^ 4 ≤ 14 ^ 4 * d ^ 3 * (Nat.log 2 d) ^ 2 ∧
    (G.maxDeg : ℝ) ≤ 14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Nat.log 2 d) ∧
    P.w ^ 2 ≤ 10 ^ 2 * d * (Nat.log 2 d) ^ 2 ∧
    (P.w : ℝ) ≤ 10 * Real.sqrt d * (Nat.log 2 d) := by
  intro P G
  set B := Nat.log 2 d
  set s := Nat.log 2 B
  have hB16 : 16 ≤ B := Nat.le_log_of_pow_le (by norm_num) hd
  have hs4 : 4 ≤ s := Nat.le_log_of_pow_le (by norm_num) hB16
  have hμ3 : 3 ≤ P.μ := by
    change 3 ≤ B / 2 - s - 1
    by_cases hs5 : 5 ≤ s
    · have hpow := two_mul_add_eight_le_two_pow s hs5
      have hle : 2 ^ s ≤ B := Nat.pow_log_le_self 2 (by omega)
      omega
    · have : s = 4 := by omega
      omega
  have hμ_eq : P.μ = B / 2 - s - 1 := rfl
  -- Upper bound: `L^2 * B^2 < d`
  have hL2B2_lt : P.L ^ 2 * B ^ 2 < d := by
    have hB_lt : B < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
    have hLB : P.L * B < 2 ^ (B / 2) := by
      calc P.L * B < 2 ^ P.μ * 2 ^ (s + 1) := Nat.mul_lt_mul_of_pos_left hB_lt P.L_pos
        _ = 2 ^ (P.μ + (s + 1)) := (pow_add 2 _ _).symm
        _ = 2 ^ (B / 2) := by congr 1; omega
    have hsq : P.L ^ 2 * B ^ 2 < (2 ^ (B / 2)) ^ 2 := by
      rw [← mul_pow]; exact Nat.pow_lt_pow_left hLB (by norm_num)
    have h2B : (2 ^ (B / 2)) ^ 2 ≤ d := by
      rw [← pow_mul]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))
    exact lt_of_lt_of_le hsq h2B
  -- Lower bound: `d < 16 * L^2 * B^2`
  have hd_lt_16 : d < 16 * P.L ^ 2 * B ^ 2 := by
    have h2s_le : 2 ^ s ≤ B := Nat.pow_log_le_self 2 (by omega)
    have hd_lt : d < 2 ^ (B + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
    have hexp : B + 1 ≤ 4 + 2 * P.μ + 2 * s := by omega
    calc d < 2 ^ (B + 1) := hd_lt
      _ ≤ 2 ^ (4 + 2 * P.μ + 2 * s) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 16 * (2 ^ P.μ) ^ 2 * (2 ^ s) ^ 2 := by
          rw [pow_add, pow_add, show 2 ^ 4 = 16 by norm_num, pow_mul', pow_mul']
      _ ≤ 16 * P.L ^ 2 * B ^ 2 :=
          Nat.mul_le_mul_left (16 * P.L ^ 2) (Nat.pow_le_pow_left h2s_le 2)
  have hE_le : G.edgeCount ≤ 6 * d + 4 * P.L ^ 2 :=
    mkFCParams_edgeCount_le (by omega) hj1 hjd hμ3 N prefLen prefVal
  have h256 : 256 * P.L ^ 2 < d := by
    have hBsq : 256 ≤ B ^ 2 := by nlinarith
    calc 256 * P.L ^ 2 = P.L ^ 2 * 256 := by ring
      _ ≤ P.L ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ hBsq
      _ < d := hL2B2_lt
  have hE64 : 64 * G.edgeCount < 385 * d := by omega
  have hE7 : G.edgeCount < 7 * d := by omega
  -- Max degree bound: `maxDeg^4 <= 14^4 * d^3 * B^2`
  have hE_eq_L1D : G.edgeCount = P.L1 * G.maxDeg := by
    rw [fc_edgeCount_eq, fc_maxDeg_eq, ← P.L1_mul_L2]; ring
  have hdeg4 : G.maxDeg ^ 4 ≤ 14 ^ 4 * d ^ 3 * B ^ 2 := by
    have h1 : P.L * G.maxDeg ^ 2 ≤ 49 * d ^ 2 := by
      calc P.L * G.maxDeg ^ 2 ≤ P.L1 ^ 2 * G.maxDeg ^ 2 := Nat.mul_le_mul_right _ P.L_le_L1_sq
        _ = (P.L1 * G.maxDeg) ^ 2 := by ring
        _ = G.edgeCount ^ 2 := by rw [hE_eq_L1D]
        _ ≤ (7 * d) ^ 2 := Nat.pow_le_pow_left (le_of_lt hE7) 2
        _ = 49 * d ^ 2 := by ring
    have h2 : P.L ^ 2 * G.maxDeg ^ 4 ≤ 49 ^ 2 * d ^ 4 := by
      calc P.L ^ 2 * G.maxDeg ^ 4 = (P.L * G.maxDeg ^ 2) ^ 2 := by ring
        _ ≤ (49 * d ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 49 ^ 2 * d ^ 4 := by ring
    have h3 : d * G.maxDeg ^ 4 ≤ d * (14 ^ 4 * d ^ 3 * B ^ 2) := by
      calc d * G.maxDeg ^ 4 ≤ (16 * P.L ^ 2 * B ^ 2) * G.maxDeg ^ 4 :=
            Nat.mul_le_mul_right _ (le_of_lt hd_lt_16)
        _ = 16 * B ^ 2 * (P.L ^ 2 * G.maxDeg ^ 4) := by ring
        _ ≤ 16 * B ^ 2 * (49 ^ 2 * d ^ 4) := Nat.mul_le_mul_left _ h2
        _ = d * (14 ^ 4 * d ^ 3 * B ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hdeg_real : (G.maxDeg : ℝ) ≤ 14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
    have hrhs0 : (0 : ℝ) ≤ 14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ) := by positivity
    have hpow4 : (G.maxDeg : ℝ) ^ (4 : ℕ) ≤ (14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ)) ^ (4 : ℕ) := by
      have hcalc : (14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ)) ^ (4 : ℕ) =
          14 ^ 4 * (d : ℝ) ^ 3 * (B : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hd3 : ((d : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (d : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd0, show (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 3 by norm_num,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hB2 : (Real.sqrt (B : ℝ)) ^ (4 : ℕ) = (B : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hB0]
        rw [hd3, hB2]
      rw [hcalc]
      exact_mod_cast hdeg4
    have hpow4' : (G.maxDeg : ℝ) ^ (4 : ℝ) ≤ (14 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (B : ℝ)) ^ (4 : ℝ) := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hpow4
    exact (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) hrhs0 (by norm_num)).mp hpow4'
  -- Parallel multiplicity bound: `w^2 <= 10^2 * d * B^2`
  have hw2 : P.w ^ 2 ≤ 10 ^ 2 * d * B ^ 2 := by
    have h3Lw : 3 * P.L * P.w ≤ 7 * d := by
      rw [← fc_edgeCount_eq P N prefLen prefVal]; exact le_of_lt hE7
    have hsq : 9 * P.L ^ 2 * P.w ^ 2 ≤ 49 * d ^ 2 := by
      calc 9 * P.L ^ 2 * P.w ^ 2 = (3 * P.L * P.w) ^ 2 := by ring
        _ ≤ (7 * d) ^ 2 := Nat.pow_le_pow_left h3Lw 2
        _ = 49 * d ^ 2 := by ring
    have hmul : 9 * d * P.w ^ 2 ≤ 9 * d * (10 ^ 2 * d * B ^ 2) := by
      calc 9 * d * P.w ^ 2 ≤ 9 * (16 * P.L ^ 2 * B ^ 2) * P.w ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 (le_of_lt hd_lt_16))
        _ = 16 * B ^ 2 * (9 * P.L ^ 2 * P.w ^ 2) := by ring
        _ ≤ 16 * B ^ 2 * (49 * d ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = 784 * d ^ 2 * B ^ 2 := by ring
        _ ≤ 900 * d ^ 2 * B ^ 2 := by nlinarith
        _ = 9 * d * (10 ^ 2 * d * B ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hw_real : (P.w : ℝ) ≤ 10 * Real.sqrt (d : ℝ) * (B : ℝ) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    have hrhs0 : (0 : ℝ) ≤ 10 * Real.sqrt (d : ℝ) * (B : ℝ) := by positivity
    have hsq : (P.w : ℝ) ^ 2 ≤ (10 * Real.sqrt (d : ℝ) * (B : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd0]
      exact_mod_cast hw2
    nlinarith [sq_nonneg ((10 * Real.sqrt (d : ℝ) * (B : ℝ)) - (P.w : ℝ))]
  exact ⟨fc_isProperTwoColoring P N prefLen prefVal, hE64, hE7, hdeg4, hdeg_real, hw2, hw_real⟩

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

private example :
    let P : FourierCarryParams :=
      { d := 4, j := 1, μ := 2, k := 1, m := 4,
        hd := by norm_num, hj1 := by norm_num, hjd := by norm_num,
        hμ := by norm_num, hk := by norm_num, hLk := by norm_num,
        hm_bound := by norm_num, hm_ge4 := by norm_num, hm_dvd := by norm_num }
    (fourierCarryFactorBTN P 15 0 0).Z = 1 ∧ (fourierCarryFactorBTN P 15 0 0).edgeCount = 60 := by
  intro P
  constructor
  · rw [fourierCarryFactor_parsimonious P 15 0 0 (by norm_num) (by norm_num) (by norm_num)]
    decide
  · rw [fc_edgeCount_eq]
    norm_num [P, FourierCarryParams.L, FourierCarryParams.w]

end SubexpFactoring.FourierCarryBTN
