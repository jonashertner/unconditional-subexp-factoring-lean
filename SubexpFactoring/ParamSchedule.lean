module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

import Mathlib.Tactic

/-!
# OpenAI [378] Theorem D.1 Concrete `p = 2, r = 64` Parameter Schedule

This module defines the explicit `p = 2, r = 64` recursion schedule for OpenAI [378]
Appendix D.4 (`Lam_0 = 2^22`, `s_0 = 2^(2^22)`, `K_u = 2048`, `H = s / sqrt(log_2 s)`),
and proves all parameter invariants needed by `CollisionPacking`, `ModeExpansion`,
`TaperedHermite`, `ChildFactorization`, and `ThmD1Main`:

1. Active depth and tapering width bounds (`8^d < sqrt(lam)`, `u_d >= 128`, `8 * lam^4 <= 2^(u_d)`),
2. Packing preconditions Eq. (D.6) (`2 * D_arr^2 * Delta_cap <= M`, `L_d * D_arr <= M`,
   `2 * L_d <= Delta_cap`, `M * (2 * L_d - 1) + 1 <= 2^(dExt)`),
3. Precision induction and absorption Eq. (D.11) (`p_t <= P_cap (d + 1) <= s^2` and
   `p_t <= 64 * M * D_t / u_d`),
4. Telescoping subexponential time exponent `remainingExp s d` yielding `C_D1 = 50000`
   for all `s >= 2` (both `s >= s_0` recursive regime and `2 <= s < s_0` leaf regime).
-/

@[expose] public section

namespace SubexpFactoring.ParamSchedule

/-! ### 1. Explicit `p = 2, r = 64` Parameter Definitions -/

def rParam : ℕ := 64
def KuParam : ℕ := 2048
def lam0 : ℕ := 2 ^ 22
def s0 : ℕ := 2 ^ lam0
lemma s0_eq : s0 = 2 ^ lam0 := rfl
attribute [irreducible] s0
def C_D1 : ℝ := 50000

def lam (s : ℕ) : ℕ := Nat.log 2 s
def H_param (s : ℕ) : ℕ := s / Nat.sqrt (lam s)
def Delta_cap (s : ℕ) : ℕ := 2 ^ ((9 * lam s + 9) / 10 + 1)
def u_sched (s d : ℕ) : ℕ := lam s / (KuParam * 2 ^ d)
def a_sched (s d : ℕ) : ℕ := 2 * ∑ j ∈ Finset.range (d + 1), u_sched s j

def a_prev (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => a_sched s d

def L_sched (s d : ℕ) : ℕ := 2 ^ (a_sched s d)
def Darr_sched (s d : ℕ) : ℕ := rParam ^ (2 * a_sched s d)
def P_cap (s d : ℕ) : ℕ := 40 * (d + 1) * s * (lam s + 1) * 2 ^ (a_prev s d)
def dExt_param (s : ℕ) : ℕ := 4 * (lam s + 1)
def h_sched (M u : ℕ) : ℕ := (3 * M + u - 1) / u
def pt_sched (P M a u i : ℕ) : ℕ := P + 8 * h_sched M u * 2 ^ (a - i) + 8 * M * (a + 1)
def K_common (M a u : ℕ) : ℕ := 6 * h_sched M u * 2 ^ a + 4 * M * (a + 1)
def ringOpBits (e Q : ℕ) : ℕ := (e + 1) ^ 2 * (Q + 1) ^ 2
def entryEvalOps (s : ℕ) : ℕ := (2 * (s + 1) ^ 3) ^ (2 ^ (lam s / 512))

/-- Inductive invariant on `(s, d, M, P, maxDeg)` at every active (non-leaf) recursive node. -/
def ActiveParamOk (s d M P maxDeg : ℕ) : Prop :=
  s0 ≤ s ∧
  H_param s < M ∧
  M ≤ s / 8 ^ d ∧
  1 ≤ P ∧
  P ≤ P_cap s d ∧
  maxDeg ≤ Delta_cap s

/-- Telescoping real exponent budget at recursion depth `d` for `s >= s0`. -/
noncomputable def remainingExp (s d : ℕ) : ℝ :=
  (20482 * (1 / 4 : ℝ) ^ d + 6) * ((s : ℝ) / Real.sqrt (lam s : ℝ))

/-! ### 2. Elementary `ℕ` Growth and Log Helpers -/

lemma linear_le_two_pow {c k0 : ℕ} (hk0 : c * (k0 + 1) ≤ 2 ^ k0) :
    ∀ k, k0 ≤ k → c * (k + 1) ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hk0
  | succ m hm ih =>
    have h1 : m + 2 ≤ 2 * (m + 1) := by omega
    calc c * (m + 1 + 1) = c * (m + 2) := rfl
      _ ≤ c * (2 * (m + 1)) := Nat.mul_le_mul_left c h1
      _ = 2 * (c * (m + 1)) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

lemma lt_two_pow_div {c k0 : ℕ} (hc : 1 ≤ c) (hk0 : c * (k0 + 1) ≤ 2 ^ k0)
    {n : ℕ} (hn : 2 ^ k0 ≤ n) : n < 2 ^ (n / c) := by
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ k0 := Nat.one_le_pow k0 2 (by norm_num)
    omega
  have hk_ge : k0 ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  have hlin := linear_le_two_pow hk0 (Nat.log 2 n) hk_ge
  have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hdiv : Nat.log 2 n + 1 ≤ n / c :=
    (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; exact le_trans hlin hpow_le)
  calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    _ ≤ 2 ^ (n / c) := Nat.pow_le_pow_right (by norm_num) hdiv

lemma lam0_le_lam {s : ℕ} (hs : s0 ≤ s) : lam0 ≤ lam s := by
  rw [s0_eq] at hs
  unfold lam
  have h1 := Nat.log_mono_right (b := 2) hs
  rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1

lemma two_pow_lam_le {s : ℕ} (hs : 1 ≤ s) : 2 ^ lam s ≤ s :=
  Nat.pow_log_le_self 2 (by omega)

lemma lt_two_pow_lam_succ (s : ℕ) : s < 2 ^ (lam s + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) s

lemma lam_le_s (s : ℕ) : lam s ≤ s := by
  by_cases hs : s = 0
  · subst hs; simp [lam]
  · have h1 : lam s < 2 ^ lam s := Nat.lt_two_pow_self
    have h2 : 2 ^ lam s ≤ s := Nat.pow_log_le_self 2 hs
    omega

lemma s0_pos : 1 ≤ s0 := by
  rw [s0_eq]; exact Nat.one_le_pow _ 2 (by norm_num)

lemma sqrt_lam_ge {s : ℕ} (hs : s0 ≤ s) : 2 ^ 11 ≤ Nat.sqrt (lam s) := by
  have hlam := lam0_le_lam hs
  rw [Nat.le_sqrt]
  have h0 : 2 ^ 11 * 2 ^ 11 = lam0 := by unfold lam0; norm_num
  omega

lemma sqrt_lam_pos {s : ℕ} (hs : s0 ≤ s) : 1 ≤ Nat.sqrt (lam s) :=
  le_trans (by norm_num : 1 ≤ 2 ^ 11) (sqrt_lam_ge hs)

lemma lam_lt_two_pow_div_100 {s : ℕ} (hs : s0 ≤ s) : lam s + 1 < 2 ^ (lam s / 100) := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hs
  have h1 : lam s < 2 ^ (lam s / 100) :=
    lt_two_pow_div (c := 100) (k0 := 12) (by norm_num) (by norm_num)
      (le_trans (by norm_num : 2 ^ 12 ≤ 2 ^ 22) hlam)
  have hdiv : 2 ^ 15 ≤ lam s / 100 := by
    have : 100 * 2 ^ 15 ≤ 2 ^ 22 := by norm_num
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have hne : lam s + 1 ≠ 2 ^ (lam s / 100) := by
    intro heq
    have h2 : lam s + 1 < 2 ^ (lam s / 200) * 2 := by
      have h3 : lam s < 2 ^ (lam s / 200) :=
        lt_two_pow_div (c := 200) (k0 := 13) (by norm_num) (by norm_num)
          (le_trans (by norm_num : 2 ^ 13 ≤ 2 ^ 22) hlam)
      omega
    have h4 : lam s / 200 + 1 ≤ lam s / 100 := by omega
    have h5 : 2 ^ (lam s / 200) * 2 ≤ 2 ^ (lam s / 100) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h4
    omega
  omega

lemma two_pow_lam_sub_le_H {s : ℕ} (hs : s0 ≤ s) :
    2 ^ (lam s - lam s / 50) ≤ H_param s := by
  have hlam := lam0_le_lam hs
  have hs1 : 1 ≤ s := le_trans s0_pos hs
  have hsqrt_le : Nat.sqrt (lam s) ≤ 2 ^ (lam s / 50) := by
    have h1 : Nat.sqrt (lam s) ≤ lam s := Nat.sqrt_le_self (lam s)
    have h2 : lam s < 2 ^ (lam s / 100) := by have := lam_lt_two_pow_div_100 hs; omega
    have h3 : lam s / 100 ≤ lam s / 50 := Nat.div_le_div_left (by norm_num) (by norm_num)
    exact le_trans (le_trans h1 (le_of_lt h2)) (Nat.pow_le_pow_right (by norm_num) h3)
  have hpos : 0 < Nat.sqrt (lam s) := sqrt_lam_pos hs
  unfold H_param
  rw [Nat.le_div_iff_mul_le hpos]
  calc 2 ^ (lam s - lam s / 50) * Nat.sqrt (lam s)
      ≤ 2 ^ (lam s - lam s / 50) * 2 ^ (lam s / 50) := Nat.mul_le_mul_left _ hsqrt_le
    _ = 2 ^ lam s := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self (lam s) 50)]
    _ ≤ s := two_pow_lam_le hs1

/-! ### 3. Active Depth, Tapering Width `u_d`, and `a_d` Bounds -/

private lemma sum_two_pow_range_le : ∀ d : ℕ, ∑ k ∈ Finset.range (d + 1), 2 ^ k ≤ 2 ^ (d + 1)
  | 0 => by norm_num
  | m + 1 => by
    rw [Finset.sum_range_succ, pow_succ' 2 (m + 1), two_mul]
    exact Nat.add_le_add_right (sum_two_pow_range_le m) _

lemma sum_div_two_pow_le (N d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), N / 2 ^ j ≤ 2 * N := by
  have hmul : 2 ^ d * ∑ j ∈ Finset.range (d + 1), N / 2 ^ j ≤ 2 ^ d * (2 * N) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (d + 1), 2 ^ d * (N / 2 ^ j) ≤ 2 ^ (d - j) * N := by
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsplit : 2 ^ d = 2 ^ (d - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hjd]
      rw [hsplit, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le N (2 ^ j))
    calc ∑ j ∈ Finset.range (d + 1), 2 ^ d * (N / 2 ^ j)
        ≤ ∑ j ∈ Finset.range (d + 1), 2 ^ (d - j) * N := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (d + 1), 2 ^ (d - j)) * N := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ (d + 1) * N := by
          refine Nat.mul_le_mul_right N ?_
          have hrev : ∑ j ∈ Finset.range (d + 1), 2 ^ (d - j) = ∑ k ∈ Finset.range (d + 1), 2 ^ k := by
            refine Finset.sum_bij (fun j _ => d - j)
              (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
              (fun j1 hj1 j2 hj2 heq => by
                have h1 := Finset.mem_range.mp hj1
                have h2 := Finset.mem_range.mp hj2
                omega)
              (fun k hk => ⟨d - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
                by have := Finset.mem_range.mp hk; omega⟩)
              (fun _ _ => rfl)
          rw [hrev]
          exact sum_two_pow_range_le d
      _ = 2 ^ d * (2 * N) := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by norm_num))

lemma a_sched_le_div_512 (s d : ℕ) : a_sched s d ≤ lam s / 512 := by
  unfold a_sched u_sched KuParam
  have hrew : ∀ j : ℕ, lam s / (2048 * 2 ^ j) = (lam s / 2048) / 2 ^ j :=
    fun j => (Nat.div_div_eq_div_mul (lam s) 2048 (2 ^ j)).symm
  simp_rw [hrew]
  have h1 : 2 * ∑ j ∈ Finset.range (d + 1), (lam s / 2048) / 2 ^ j ≤ 4 * (lam s / 2048) := by
    have := sum_div_two_pow_le (lam s / 2048) d
    omega
  have h2 : 4 * (lam s / 2048) ≤ lam s / 512 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 512)]
    have := Nat.mul_div_le (lam s) 2048
    omega
  exact le_trans h1 h2

lemma a_prev_le_div_512 (s d : ℕ) : a_prev s d ≤ lam s / 512 := by
  cases d with
  | zero => exact Nat.zero_le _
  | succ m => exact a_sched_le_div_512 s m

lemma a_sched_eq_prev_add (s d : ℕ) : a_sched s d = a_prev s d + 2 * u_sched s d := by
  cases d with
  | zero =>
    simp [a_sched, a_prev]
  | succ m =>
    unfold a_sched
    rw [Finset.sum_range_succ, mul_add]
    rfl

lemma a_prev_le_a_sched (s d : ℕ) : a_prev s d ≤ a_sched s d := by
  rw [a_sched_eq_prev_add]; omega

lemma active_eight_pow_lt_sqrt_lam {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : 8 ^ d < Nat.sqrt (lam s) := by
  by_contra hnot
  have hge : Nat.sqrt (lam s) ≤ 8 ^ d := le_of_not_gt hnot
  have hdiv : s / 8 ^ d ≤ H_param s :=
    Nat.div_le_div_left hge (sqrt_lam_pos hok.1)
  have h1 := hok.2.1
  have h2 := hok.2.2.1
  omega

lemma active_two_pow_d_pow_six_le_lam {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : (2 ^ d) ^ 6 ≤ lam s := by
  have h8 := active_eight_pow_lt_sqrt_lam hok
  have hsq : (8 ^ d) ^ 2 ≤ lam s := by
    calc (8 ^ d) ^ 2 ≤ (Nat.sqrt (lam s)) ^ 2 := Nat.pow_le_pow_left (le_of_lt h8) 2
      _ ≤ lam s := by rw [sq]; exact Nat.sqrt_le (lam s)
  have heq : (2 ^ d) ^ 6 = (8 ^ d) ^ 2 := by
    have h8eq : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8eq, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [heq]; exact hsq

lemma active_d_le_lam {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : d + 1 ≤ lam s := by
  have h6 := active_two_pow_d_pow_six_le_lam hok
  have h2d : d < 2 ^ d := Nat.lt_two_pow_self
  have hle : 2 ^ d ≤ (2 ^ d) ^ 6 := Nat.le_self_pow (by norm_num) (2 ^ d)
  omega

lemma active_u_sched_ge_128 {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : 128 ≤ u_sched s d := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have h6 := active_two_pow_d_pow_six_le_lam hok
  unfold u_sched KuParam
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hpow6 : (128 * (2048 * 2 ^ d)) ^ 6 ≤ (lam s) ^ 6 := by
    have hlhs : (128 * (2048 * 2 ^ d)) ^ 6 = 2 ^ 108 * (2 ^ d) ^ 6 := by
      have : 128 * 2048 = 2 ^ 18 := by norm_num
      calc (128 * (2048 * 2 ^ d)) ^ 6 = ((128 * 2048) * 2 ^ d) ^ 6 := by ring
        _ = (2 ^ 18) ^ 6 * (2 ^ d) ^ 6 := by rw [this, mul_pow]
        _ = 2 ^ 108 * (2 ^ d) ^ 6 := by norm_num
    rw [hlhs]
    have h5 : 2 ^ 108 ≤ (lam s) ^ 5 := by
      calc (2 ^ 108 : ℕ) ≤ (2 ^ 22) ^ 5 := by norm_num
        _ ≤ (lam s) ^ 5 := Nat.pow_le_pow_left hlam 5
    calc 2 ^ 108 * (2 ^ d) ^ 6 ≤ (lam s) ^ 5 * lam s := Nat.mul_le_mul h5 h6
      _ = (lam s) ^ 6 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num : 6 ≠ 0)).mp hpow6

lemma active_u_sched_pos {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : 1 ≤ u_sched s d :=
  le_trans (by norm_num) (active_u_sched_ge_128 hok)

lemma active_u_sched_le_a_sched {s d : ℕ} : u_sched s d ≤ a_sched s d := by
  rw [a_sched_eq_prev_add]; omega

lemma active_a_sched_pos {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : 1 ≤ a_sched s d :=
  le_trans (active_u_sched_pos hok) active_u_sched_le_a_sched

lemma active_u_sched_le_M {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : u_sched s d ≤ M := by
  have hu : u_sched s d ≤ lam s := Nat.div_le_self _ _
  have hH := two_pow_lam_sub_le_H hok.1
  have hlt := lam_lt_two_pow_div_100 hok.1
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have hdiv : lam s / 100 ≤ lam s - lam s / 50 := by omega
  have hle : lam s ≤ H_param s :=
    le_trans (le_of_lt (by omega : lam s < 2 ^ (lam s / 100)))
      (le_trans (Nat.pow_le_pow_right (by norm_num) hdiv) hH)
  have hM := hok.2.1
  omega

private lemma aux_poly6_le_pow5 : ∀ k, 22 ≤ k → ((4 * k + 7) * 2048) ^ 6 ≤ 2 ^ (5 * k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (4 * (m + 1) + 7) ^ 6 ≤ 32 * (4 * m + 7) ^ 6 := by
      have h1 : 2 * (4 * (m + 1) + 7) ≤ 3 * (4 * m + 7) := by omega
      have h2 : (2 * (4 * (m + 1) + 7)) ^ 6 ≤ (3 * (4 * m + 7)) ^ 6 := Nat.pow_le_pow_left h1 6
      rw [mul_pow, mul_pow] at h2
      have h3 : (3 ^ 6 : ℕ) ≤ 32 * 2 ^ 6 := by norm_num
      have h4 : 2 ^ 6 * (4 * (m + 1) + 7) ^ 6 ≤ 2 ^ 6 * (32 * (4 * m + 7) ^ 6) := by
        calc 2 ^ 6 * (4 * (m + 1) + 7) ^ 6 ≤ 3 ^ 6 * (4 * m + 7) ^ 6 := h2
          _ ≤ (32 * 2 ^ 6) * (4 * m + 7) ^ 6 := Nat.mul_le_mul_right _ h3
          _ = 2 ^ 6 * (32 * (4 * m + 7) ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
    calc ((4 * (m + 1) + 7) * 2048) ^ 6
        = (4 * (m + 1) + 7) ^ 6 * 2048 ^ 6 := mul_pow _ _ 6
      _ ≤ (32 * (4 * m + 7) ^ 6) * 2048 ^ 6 := Nat.mul_le_mul_right _ hstep
      _ = 32 * ((4 * m + 7) * 2048) ^ 6 := by rw [mul_pow]; ring
      _ ≤ 32 * 2 ^ (5 * m) := Nat.mul_le_mul_left 32 ih
      _ = 2 ^ (5 * (m + 1)) := by
          have : 5 * (m + 1) = 5 + 5 * m := by omega
          rw [this, pow_add]; norm_num

lemma active_eight_lam_pow4_le_two_pow_u {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) : 8 * (lam s) ^ 4 ≤ 2 ^ (u_sched s d) := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have hlam0 : lam s ≠ 0 := by omega
  set k := Nat.log 2 (lam s)
  have hk22 : 22 ≤ k := by
    have h1 := Nat.log_mono_right (b := 2) hlam
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  have hlam_lt : lam s < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (lam s)
  have h2k_le : 2 ^ k ≤ lam s := Nat.pow_log_le_self 2 hlam0
  have h6 := active_two_pow_d_pow_six_le_lam hok
  have hexp_le : 4 * k + 7 ≤ u_sched s d := by
    unfold u_sched KuParam
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hpow6 : ((4 * k + 7) * (2048 * 2 ^ d)) ^ 6 ≤ (lam s) ^ 6 := by
      calc ((4 * k + 7) * (2048 * 2 ^ d)) ^ 6
          = ((4 * k + 7) * 2048) ^ 6 * (2 ^ d) ^ 6 := by rw [← mul_assoc, mul_pow]
        _ ≤ 2 ^ (5 * k) * lam s := Nat.mul_le_mul (aux_poly6_le_pow5 k hk22) h6
        _ = (2 ^ k) ^ 5 * lam s := by rw [mul_comm 5 k, pow_mul]
        _ ≤ (lam s) ^ 5 * lam s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2k_le 5)
        _ = (lam s) ^ 6 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num : 6 ≠ 0)).mp hpow6
  calc 8 * (lam s) ^ 4 ≤ 8 * (2 ^ (k + 1)) ^ 4 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (le_of_lt hlam_lt) 4)
    _ = 2 ^ (4 * k + 7) := by
        rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
        congr 1; omega
    _ ≤ 2 ^ (u_sched s d) := Nat.pow_le_pow_right (by norm_num) hexp_le

/-! ### 4. Eq. (D.6) Packing Preconditions & Degree Cap -/

lemma maxDeg_le_Delta_cap {s maxDeg : ℕ} (hdeg : maxDeg ^ 10 ≤ s ^ 9) :
    maxDeg ≤ Delta_cap s := by
  have hs_lt : s < 2 ^ (lam s + 1) := lt_two_pow_lam_succ s
  have h1 : maxDeg ^ 10 < (Delta_cap s) ^ 10 := by
    calc maxDeg ^ 10 ≤ s ^ 9 := hdeg
      _ < (2 ^ (lam s + 1)) ^ 9 := Nat.pow_lt_pow_left hs_lt (by norm_num)
      _ = 2 ^ (9 * lam s + 9) := by rw [← pow_mul]; congr 1; omega
      _ ≤ 2 ^ (10 * ((9 * lam s + 9) / 10 + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (Delta_cap s) ^ 10 := by unfold Delta_cap; rw [← pow_mul, mul_comm]
  exact le_of_lt ((Nat.pow_lt_pow_iff_left (by norm_num : 10 ≠ 0)).mp h1)

lemma Darr_sched_eq (s d : ℕ) : Darr_sched s d = 2 ^ (12 * a_sched s d) := by
  unfold Darr_sched rParam
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
  congr 1; ring

lemma active_D6_deg {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    2 * (Darr_sched s d) ^ 2 * Delta_cap s ≤ M := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have ha : a_sched s d ≤ lam s / 512 := a_sched_le_div_512 s d
  have hexp : 1 + 24 * a_sched s d + ((9 * lam s + 9) / 10 + 1) ≤ lam s - lam s / 50 := by omega
  have hpow : 2 * (Darr_sched s d) ^ 2 * Delta_cap s =
      2 ^ (1 + 24 * a_sched s d + ((9 * lam s + 9) / 10 + 1)) := by
    rw [Darr_sched_eq, ← pow_mul]
    unfold Delta_cap
    rw [pow_add, pow_add, pow_one]
    congr 1; ring
  rw [hpow]
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp)
    (le_trans (two_pow_lam_sub_le_H hok.1) (le_of_lt hok.2.1))

lemma active_D6_len {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    L_sched s d * Darr_sched s d ≤ M := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have ha : a_sched s d ≤ lam s / 512 := a_sched_le_div_512 s d
  have hexp : 13 * a_sched s d ≤ lam s - lam s / 50 := by omega
  have hpow : L_sched s d * Darr_sched s d = 2 ^ (13 * a_sched s d) := by
    unfold L_sched; rw [Darr_sched_eq, ← pow_add]; congr 1; omega
  rw [hpow]
  exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp)
    (le_trans (two_pow_lam_sub_le_H hok.1) (le_of_lt hok.2.1))

lemma active_two_mul_L_le_Delta_cap {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    2 * L_sched s d ≤ Delta_cap s := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have ha : a_sched s d ≤ lam s / 512 := a_sched_le_div_512 s d
  unfold L_sched Delta_cap
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma active_interp_points_le {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    M * (2 * L_sched s d - 1) + 1 ≤ 2 ^ (dExt_param s) := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have ha : a_sched s d ≤ lam s / 512 := a_sched_le_div_512 s d
  have hM_le : M ≤ s := le_trans hok.2.2.1 (Nat.div_le_self _ _)
  have hM_lt : M < 2 ^ (lam s + 1) := lt_of_le_of_lt hM_le (lt_two_pow_lam_succ s)
  have hL_le : 2 * L_sched s d ≤ 2 ^ (lam s + 1) := by
    unfold L_sched; rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : M * (2 * L_sched s d - 1) + 1 ≤ 2 ^ (lam s + 1) * 2 ^ (lam s + 1) := by
    have hpos : 1 ≤ 2 * L_sched s d := by
      unfold L_sched
      have := Nat.one_le_pow (a_sched s d) 2 (by norm_num)
      omega
    calc M * (2 * L_sched s d - 1) + 1 ≤ M * (2 * L_sched s d - 1) + 2 ^ (lam s + 1) := by
          have := Nat.one_le_pow (lam s + 1) 2 (by norm_num); omega
      _ ≤ 2 ^ (lam s + 1) * (2 * L_sched s d - 1) + 2 ^ (lam s + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_of_lt hM_lt)) _
      _ = 2 ^ (lam s + 1) * (2 * L_sched s d) := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
          exact Nat.le_mul_of_pos_right _ hpos
      _ ≤ 2 ^ (lam s + 1) * 2 ^ (lam s + 1) := Nat.mul_le_mul_left _ hL_le
  refine le_trans h1 ?_
  rw [← pow_add]
  unfold dExt_param
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### 5. Eq. (D.11) Precision Induction & Absorption -/

lemma P_cap_le_sq {s d : ℕ} (hs : s0 ≤ s) (hd : d ≤ lam s) : P_cap s d ≤ s ^ 2 := by
  have hs1 : 1 ≤ s := le_trans s0_pos hs
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hs
  have ha : a_prev s d ≤ lam s / 512 := a_prev_le_div_512 s d
  have hlp := lam_lt_two_pow_div_100 hs
  have hcoef : 40 * (d + 1) * (lam s + 1) * 2 ^ (a_prev s d) ≤ s := by
    calc 40 * (d + 1) * (lam s + 1) * 2 ^ (a_prev s d)
        ≤ 64 * (lam s + 1) * (lam s + 1) * 2 ^ (lam s / 512) := by
          have h1 : 40 * (d + 1) ≤ 64 * (lam s + 1) := by nlinarith
          have h2 : 40 * (d + 1) * (lam s + 1) ≤ 64 * (lam s + 1) * (lam s + 1) :=
            Nat.mul_le_mul_right _ h1
          exact Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by norm_num) ha)
      _ ≤ 2 ^ 6 * 2 ^ (lam s / 100) * 2 ^ (lam s / 100) * 2 ^ (lam s / 512) := by
          have h64 : (64 : ℕ) = 2 ^ 6 := by norm_num
          rw [h64]
          refine Nat.mul_le_mul_right _ ?_
          refine Nat.mul_le_mul ?_ (le_of_lt hlp)
          exact Nat.mul_le_mul_left _ (le_of_lt hlp)
      _ = 2 ^ (6 + lam s / 100 + lam s / 100 + lam s / 512) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ lam s := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ s := two_pow_lam_le hs1
  unfold P_cap
  calc 40 * (d + 1) * s * (lam s + 1) * 2 ^ a_prev s d
      = (40 * (d + 1) * (lam s + 1) * 2 ^ a_prev s d) * s := by ring
    _ ≤ s * s := Nat.mul_le_mul_right s hcoef
    _ = s ^ 2 := by rw [sq]

lemma active_pt_sched_le_P_cap_succ {s d M P maxDeg i : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    pt_sched P M (a_sched s d) (u_sched s d) i ≤ P_cap s (d + 1) := by
  have hu : 1 ≤ u_sched s d := active_u_sched_pos hok
  have hM : M ≤ s := le_trans hok.2.2.1 (Nat.div_le_self _ _)
  have ha_le : a_sched s d ≤ lam s := le_trans (a_sched_le_div_512 s d) (Nat.div_le_self _ _)
  have hh_le : h_sched M (u_sched s d) ≤ 4 * s := by
    unfold h_sched
    have h1 : (3 * M + u_sched s d - 1) / u_sched s d ≤ 3 * M + u_sched s d - 1 := Nat.div_le_self _ _
    have huM : u_sched s d ≤ M := active_u_sched_le_M hok
    omega
  have hDt_le : 2 ^ (a_sched s d - i) ≤ 2 ^ (a_sched s d) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hprev_le : 2 ^ (a_prev s d) ≤ 2 ^ (a_sched s d) :=
    Nat.pow_le_pow_right (by norm_num) (a_prev_le_a_sched s d)
  have hP_le : P ≤ 40 * (d + 1) * s * (lam s + 1) * 2 ^ (a_sched s d) :=
    le_trans hok.2.2.2.2.1 (Nat.mul_le_mul_left _ hprev_le)
  have hterm2 : 8 * h_sched M (u_sched s d) * 2 ^ (a_sched s d - i) ≤ 32 * s * 2 ^ (a_sched s d) := by
    calc 8 * h_sched M (u_sched s d) * 2 ^ (a_sched s d - i)
        ≤ 8 * (4 * s) * 2 ^ (a_sched s d) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hh_le) hDt_le
      _ = 32 * s * 2 ^ (a_sched s d) := by ring
  have hterm3 : 8 * M * (a_sched s d + 1) ≤ 8 * s * (lam s + 1) * 2 ^ (a_sched s d) := by
    have hpow1 : 1 ≤ 2 ^ (a_sched s d) := Nat.one_le_pow _ 2 (by norm_num)
    calc 8 * M * (a_sched s d + 1) ≤ 8 * s * (lam s + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 hM) (by omega)
      _ ≤ 8 * s * (lam s + 1) * 2 ^ (a_sched s d) := Nat.le_mul_of_pos_right _ hpow1
  have h32_le : 32 * s * 2 ^ (a_sched s d) ≤ 32 * s * (lam s + 1) * 2 ^ (a_sched s d) := by
    have : 1 ≤ lam s + 1 := by omega
    calc 32 * s * 2 ^ (a_sched s d) = 32 * s * 1 * 2 ^ (a_sched s d) := by ring
      _ ≤ 32 * s * (lam s + 1) * 2 ^ (a_sched s d) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  unfold pt_sched P_cap a_prev
  calc P + 8 * h_sched M (u_sched s d) * 2 ^ (a_sched s d - i) + 8 * M * (a_sched s d + 1)
      ≤ 40 * (d + 1) * s * (lam s + 1) * 2 ^ (a_sched s d) +
        32 * s * (lam s + 1) * 2 ^ (a_sched s d) +
        8 * s * (lam s + 1) * 2 ^ (a_sched s d) := by omega
    _ = 40 * (d + 1 + 1) * s * (lam s + 1) * 2 ^ (a_sched s d) := by ring

lemma active_pt_sched_absorption {s d M P maxDeg i : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) (hi : i < u_sched s d) :
    pt_sched P M (a_sched s d) (u_sched s d) i ≤
      64 * M * 2 ^ (a_sched s d - i) / u_sched s d := by
  have hu : 1 ≤ u_sched s d := active_u_sched_pos hok
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have hd : d + 1 ≤ lam s := active_d_le_lam hok
  have hu_le_lam : u_sched s d ≤ lam s := Nat.div_le_self _ _
  have ha_le : a_sched s d ≤ lam s := le_trans (a_sched_le_div_512 s d) (Nat.div_le_self _ _)
  have h2u : 8 * (lam s) ^ 4 ≤ 2 ^ (u_sched s d) := active_eight_lam_pow4_le_two_pow_u hok
  -- Bound `s <= 2 * M * lam` from `s / sqrt(lam) < M`
  have hs_le : s ≤ 2 * M * lam s := by
    have hsqrt_le : Nat.sqrt (lam s) ≤ lam s := Nat.sqrt_le_self _
    have hsqrt_pos : 0 < Nat.sqrt (lam s) := sqrt_lam_pos hok.1
    have hdiv_lt : s < (H_param s + 1) * Nat.sqrt (lam s) := by
      unfold H_param
      have hrem := Nat.div_add_mod s (Nat.sqrt (lam s))
      have hmod := Nat.mod_lt s hsqrt_pos
      nlinarith
    have hH1 : H_param s + 1 ≤ M := hok.2.1
    have : s ≤ M * lam s := le_trans (le_of_lt hdiv_lt) (Nat.mul_le_mul hH1 hsqrt_le)
    nlinarith
  -- Lower bound `Dt >= 2^(a_prev) * 2^(u_d)`
  have hDt_ge : 2 ^ (a_prev s d) * 2 ^ (u_sched s d) ≤ 2 ^ (a_sched s d - i) := by
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [a_sched_eq_prev_add]
    omega
  have hDt_ge_2u : 2 ^ (u_sched s d) ≤ 2 ^ (a_sched s d - i) :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))) hDt_ge
  -- Prove `u_d * pt_sched <= 64 * M * Dt`
  rw [Nat.le_div_iff_mul_le hu]
  have h1 : P * u_sched s d ≤ 20 * M * 2 ^ (a_sched s d - i) := by
    have hlp : lam s + 1 ≤ 2 * lam s := by omega
    calc P * u_sched s d
        ≤ (40 * (d + 1) * s * (lam s + 1) * 2 ^ (a_prev s d)) * lam s :=
          Nat.mul_le_mul hok.2.2.2.2.1 hu_le_lam
      _ ≤ (40 * lam s * (2 * M * lam s) * (2 * lam s) * 2 ^ (a_prev s d)) * lam s := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          refine Nat.mul_le_mul ?_ hlp
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 40 hd) hs_le
      _ = 20 * M * (2 ^ (a_prev s d) * (8 * (lam s) ^ 4)) := by ring
      _ ≤ 20 * M * (2 ^ (a_prev s d) * 2 ^ (u_sched s d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2u)
      _ ≤ 20 * M * 2 ^ (a_sched s d - i) := Nat.mul_le_mul_left _ hDt_ge
  have h2 : 8 * h_sched M (u_sched s d) * 2 ^ (a_sched s d - i) * u_sched s d ≤
      32 * M * 2 ^ (a_sched s d - i) := by
    have hhu : h_sched M (u_sched s d) * u_sched s d ≤ 4 * M := by
      unfold h_sched
      have hdiv := Nat.div_mul_le_self (3 * M + u_sched s d - 1) (u_sched s d)
      have huM := active_u_sched_le_M hok
      omega
    calc 8 * h_sched M (u_sched s d) * 2 ^ (a_sched s d - i) * u_sched s d
        = 8 * (h_sched M (u_sched s d) * u_sched s d) * 2 ^ (a_sched s d - i) := by ring
      _ ≤ 8 * (4 * M) * 2 ^ (a_sched s d - i) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hhu)
      _ = 32 * M * 2 ^ (a_sched s d - i) := by ring
  have h3 : 8 * M * (a_sched s d + 1) * u_sched s d ≤ 8 * M * 2 ^ (a_sched s d - i) := by
    have hl2 : (a_sched s d + 1) * u_sched s d ≤ 8 * (lam s) ^ 4 := by
      have h0 : (a_sched s d + 1) * u_sched s d ≤ (lam s + 1) * lam s :=
        Nat.mul_le_mul (by omega) hu_le_lam
      have hlam1 : 1 ≤ lam s := by omega
      have hsq : lam s * lam s ≤ (lam s) ^ 4 := by
        have h1 : 1 ≤ lam s * lam s := by nlinarith
        calc lam s * lam s = (lam s * lam s) * 1 := (mul_one _).symm
          _ ≤ (lam s * lam s) * (lam s * lam s) := Nat.mul_le_mul_left _ h1
          _ = (lam s) ^ 4 := by ring
      nlinarith
    calc 8 * M * (a_sched s d + 1) * u_sched s d
        = 8 * M * ((a_sched s d + 1) * u_sched s d) := by ring
      _ ≤ 8 * M * (8 * (lam s) ^ 4) := Nat.mul_le_mul_left _ hl2
      _ ≤ 8 * M * 2 ^ (u_sched s d) := Nat.mul_le_mul_left _ h2u
      _ ≤ 8 * M * 2 ^ (a_sched s d - i) := Nat.mul_le_mul_left _ hDt_ge_2u
  unfold pt_sched
  rw [add_mul, add_mul]
  calc P * u_sched s d + 8 * h_sched M (u_sched s d) * 2 ^ (a_sched s d - i) * u_sched s d +
        8 * M * (a_sched s d + 1) * u_sched s d
      ≤ 20 * M * 2 ^ (a_sched s d - i) + 32 * M * 2 ^ (a_sched s d - i) +
        8 * M * 2 ^ (a_sched s d - i) := by omega
    _ ≤ 64 * M * 2 ^ (a_sched s d - i) := by nlinarith

lemma active_K_common_le_sq {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    K_common M (a_sched s d) (u_sched s d) ≤ s ^ 2 := by
  have h1 : K_common M (a_sched s d) (u_sched s d) ≤
      pt_sched P M (a_sched s d) (u_sched s d) 0 := by
    unfold K_common pt_sched
    simp only [Nat.sub_zero]
    have h2 : 6 * h_sched M (u_sched s d) * 2 ^ (a_sched s d) ≤
        8 * h_sched M (u_sched s d) * 2 ^ (a_sched s d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    have h3 : 4 * M * (a_sched s d + 1) ≤ 8 * M * (a_sched s d + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    omega
  exact le_trans h1 (le_trans (active_pt_sched_le_P_cap_succ hok)
    (P_cap_le_sq hok.1 (active_d_le_lam hok)))

lemma active_child_ok {s d M P maxDeg i M_c : ℕ}
    (hok : ActiveParamOk s d M P maxDeg)
    (hMc_gt : H_param s < M_c) (hMc_le : M_c ≤ M / 8)
    {deg_c : ℕ} (hdeg_c : deg_c ≤ max maxDeg (2 * L_sched s d)) :
    ActiveParamOk s (d + 1) M_c (pt_sched P M (a_sched s d) (u_sched s d) i) deg_c := by
  refine ⟨hok.1, hMc_gt, ?_, ?_, active_pt_sched_le_P_cap_succ hok, ?_⟩
  · calc M_c ≤ M / 8 := hMc_le
      _ ≤ (s / 8 ^ d) / 8 := Nat.div_le_div_right hok.2.2.1
      _ = s / 8 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  · unfold pt_sched; have := hok.2.2.2.1; omega
  · exact le_trans hdeg_c (max_le hok.2.2.2.2.2 (active_two_mul_L_le_Delta_cap hok))

/-! ### 6. Subexponential Real Exponent Bounds & Telescoping Lemma -/

lemma real_u_sched_ge {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    (lam s : ℝ) / (4096 * (2 : ℝ) ^ d) ≤ (u_sched s d : ℝ) := by
  have hu : 128 ≤ u_sched s d := active_u_sched_ge_128 hok
  have hnat : lam s < (u_sched s d + 1) * (KuParam * 2 ^ d) := by
    unfold u_sched
    have hrem := Nat.div_add_mod (lam s) (KuParam * 2 ^ d)
    have hpos : 0 < KuParam * 2 ^ d := by unfold KuParam; positivity
    have hmod := Nat.mod_lt (lam s) hpos
    nlinarith
  have h2u : lam s ≤ 2 * u_sched s d * (2048 * 2 ^ d) := by
    unfold KuParam at hnat
    have : u_sched s d + 1 ≤ 2 * u_sched s d := by omega
    nlinarith
  have hcast : (lam s : ℝ) ≤ (u_sched s d : ℝ) * (4096 * (2 : ℝ) ^ d) := by
    have h3 : (lam s : ℝ) ≤ ((2 * u_sched s d * (2048 * 2 ^ d) : ℕ) : ℝ) := by exact_mod_cast h2u
    push_cast at h3
    linarith
  rw [div_le_iff₀ (by positivity)]
  exact hcast

lemma active_mode_branch_exp {s d M P maxDeg i : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) (hi : i < u_sched s d) :
    let Dt := 2 ^ (a_sched s d - i)
    let K := 6 * M / Dt
    let pt := pt_sched P M (a_sched s d) (u_sched s d) i
    12 * Real.sqrt ((K : ℝ) * (pt : ℝ)) ≤
      15360 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d := by
  intro Dt K pt
  have hDt_pos : (0 : ℝ) < (Dt : ℝ) := by positivity
  have hu_pos : (0 : ℝ) < (u_sched s d : ℝ) := by
    have := active_u_sched_pos hok; positivity
  have hlam_pos : (0 : ℝ) < (lam s : ℝ) := by
    have := lam0_le_lam hok.1; unfold lam0 at this; positivity
  have hK_le : (K : ℝ) ≤ 6 * (M : ℝ) / (Dt : ℝ) := by
    rw [le_div_iff₀ hDt_pos]
    exact_mod_cast Nat.div_mul_le_self (6 * M) Dt
  have hpt_le : (pt : ℝ) ≤ 64 * (M : ℝ) * (Dt : ℝ) / (u_sched s d : ℝ) := by
    have hnat := active_pt_sched_absorption hok hi
    have h1 : (pt : ℝ) ≤ ((64 * M * Dt / u_sched s d : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : ((64 * M * Dt / u_sched s d : ℕ) : ℝ) ≤ (64 * M * Dt : ℝ) / (u_sched s d : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      exact_mod_cast Nat.div_mul_le_self (64 * M * Dt) (u_sched s d)
    exact le_trans h1 h2
  have hKpt : (K : ℝ) * (pt : ℝ) ≤ 400 * (M : ℝ) ^ 2 / (u_sched s d : ℝ) := by
    have hprod := mul_le_mul hK_le hpt_le (Nat.cast_nonneg pt) (by positivity)
    have hsimp : (6 * (M : ℝ) / (Dt : ℝ)) * (64 * (M : ℝ) * (Dt : ℝ) / (u_sched s d : ℝ)) =
        384 * (M : ℝ) ^ 2 / (u_sched s d : ℝ) := by
      field_simp [ne_of_gt hDt_pos, ne_of_gt hu_pos]
      ring
    rw [hsimp] at hprod
    refine le_trans hprod ?_
    exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hu_pos)
  have hsqrt_Kpt : Real.sqrt ((K : ℝ) * (pt : ℝ)) ≤ 20 * (M : ℝ) / Real.sqrt (u_sched s d : ℝ) := by
    calc Real.sqrt ((K : ℝ) * (pt : ℝ))
        ≤ Real.sqrt (400 * (M : ℝ) ^ 2 / (u_sched s d : ℝ)) := Real.sqrt_le_sqrt hKpt
      _ = Real.sqrt ((20 * (M : ℝ)) ^ 2) / Real.sqrt (u_sched s d : ℝ) := by
          rw [Real.sqrt_div (by positivity)]; congr 2; ring
      _ = 20 * (M : ℝ) / Real.sqrt (u_sched s d : ℝ) := by
          rw [Real.sqrt_sq (by positivity)]
  have hM_le : (M : ℝ) ≤ (s : ℝ) / (8 : ℝ) ^ d := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : M * 8 ^ d ≤ s := le_trans (Nat.mul_le_mul_right _ hok.2.2.1) (Nat.div_mul_le_self s (8 ^ d))
    exact_mod_cast h1
  have hsqrt_u : Real.sqrt (lam s : ℝ) / (64 * (2 : ℝ) ^ d) ≤ Real.sqrt (u_sched s d : ℝ) := by
    have hu_ge := real_u_sched_ge hok
    have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h2d_le_sq : (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ d) ^ 2 := by nlinarith
    have h4096 : (lam s : ℝ) / (64 * (2 : ℝ) ^ d) ^ 2 ≤ (lam s : ℝ) / (4096 * (2 : ℝ) ^ d) := by
      refine div_le_div_of_nonneg_left (le_of_lt hlam_pos) (by positivity) ?_
      have : (64 * (2 : ℝ) ^ d) ^ 2 = 4096 * ((2 : ℝ) ^ d) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2d_le_sq (by norm_num)
    calc Real.sqrt (lam s : ℝ) / (64 * (2 : ℝ) ^ d)
        = Real.sqrt ((lam s : ℝ) / (64 * (2 : ℝ) ^ d) ^ 2) := by
          rw [Real.sqrt_div (le_of_lt hlam_pos), Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (u_sched s d : ℝ) := Real.sqrt_le_sqrt (le_trans h4096 hu_ge)
  have hdiv_step : (M : ℝ) / Real.sqrt (u_sched s d : ℝ) ≤
      64 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d := by
    have hsu_pos : 0 < Real.sqrt (u_sched s d : ℝ) := Real.sqrt_pos.mpr hu_pos
    have hsl_pos : 0 < Real.sqrt (lam s : ℝ) := Real.sqrt_pos.mpr hlam_pos
    calc (M : ℝ) / Real.sqrt (u_sched s d : ℝ)
        ≤ ((s : ℝ) / (8 : ℝ) ^ d) / (Real.sqrt (lam s : ℝ) / (64 * (2 : ℝ) ^ d)) :=
          div_le_div₀ (by positivity) hM_le (by positivity) hsqrt_u
      _ = 64 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d := by
          have h8 : (8 : ℝ) ^ d = (4 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
          rw [one_div_pow, h8]
          field_simp [ne_of_gt hsl_pos]
  calc 12 * Real.sqrt ((K : ℝ) * (pt : ℝ))
      ≤ 12 * (20 * (M : ℝ) / Real.sqrt (u_sched s d : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_Kpt (by norm_num)
    _ = 240 * ((M : ℝ) / Real.sqrt (u_sched s d : ℝ)) := by ring
    _ ≤ 240 * (64 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hdiv_step (by norm_num)
    _ = 15360 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d := by ring

lemma active_poly_overhead_exp {s d M P maxDeg : ℕ}
    (hok : ActiveParamOk s d M P maxDeg) :
    (40 * (lam s + 1 : ℝ)) ≤ ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d := by
  have hs1 : 1 ≤ s := le_trans s0_pos hok.1
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hok.1
  have hlam_pos : (0 : ℝ) < (lam s : ℝ) := by positivity
  have h8 := active_eight_pow_lt_sqrt_lam hok
  have h4d_le : 4 ^ d ≤ lam s := by
    have h1 : 4 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by norm_num) d
    have h2 : Nat.sqrt (lam s) ≤ lam s := Nat.sqrt_le_self _
    omega
  have hlp := lam_lt_two_pow_div_100 hok.1
  -- Show `4^d * 40 * (lam + 1) * lam <= 2^lam <= s`, and use `Real.sqrt (lam s) <= lam s`
  have hnat : 4 ^ d * (40 * (lam s + 1)) * lam s ≤ s := by
    calc 4 ^ d * (40 * (lam s + 1)) * lam s
        ≤ lam s * (64 * (lam s + 1)) * lam s := by
          have : 40 * (lam s + 1) ≤ 64 * (lam s + 1) := by omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h4d_le this)
      _ ≤ 2 ^ (lam s / 100) * (2 ^ 6 * 2 ^ (lam s / 100)) * 2 ^ (lam s / 100) := by
          have h64 : (64 : ℕ) = 2 ^ 6 := by norm_num
          rw [h64]
          have hlam_lt : lam s ≤ 2 ^ (lam s / 100) := by omega
          exact Nat.mul_le_mul
            (Nat.mul_le_mul hlam_lt (Nat.mul_le_mul_left _ (le_of_lt hlp))) hlam_lt
      _ = 2 ^ (6 + lam s / 100 + lam s / 100 + lam s / 100) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ lam s := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ s := two_pow_lam_le hs1
  have hsqrt_le : Real.sqrt (lam s : ℝ) ≤ (lam s : ℝ) := by
    have h1 : (1 : ℝ) ≤ (lam s : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam s)
    exact Real.sqrt_le_iff.mpr ⟨le_of_lt hlam_pos, by nlinarith⟩
  have hreal_nat : (4 : ℝ) ^ d * (40 * (lam s + 1 : ℝ)) * (lam s : ℝ) ≤ (s : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at h
    exact h
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have hsl_pos : 0 < Real.sqrt (lam s : ℝ) := Real.sqrt_pos.mpr hlam_pos
  rw [one_div_pow, div_mul_div_comm, mul_one, le_div_iff₀ (mul_pos hsl_pos h4pos)]
  calc 40 * (lam s + 1 : ℝ) * (Real.sqrt (lam s : ℝ) * (4 : ℝ) ^ d)
      = (4 : ℝ) ^ d * (40 * (lam s + 1 : ℝ)) * Real.sqrt (lam s : ℝ) := by ring
    _ ≤ (4 : ℝ) ^ d * (40 * (lam s + 1 : ℝ)) * (lam s : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ ≤ (s : ℝ) := hreal_nat

lemma entryEvalOps_le_two_pow_H {s : ℕ} (hs : s0 ≤ s) :
    entryEvalOps s ≤ 2 ^ (H_param s) := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hs
  have hs_lt : s + 1 ≤ 2 ^ (lam s + 1) := lt_two_pow_lam_succ s
  have hbase : 2 * (s + 1) ^ 3 ≤ 2 ^ (4 * (lam s + 1)) := by
    calc 2 * (s + 1) ^ 3 ≤ 2 * (2 ^ (lam s + 1)) ^ 3 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs_lt 3)
      _ = 2 ^ (1 + 3 * (lam s + 1)) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
      _ ≤ 2 ^ (4 * (lam s + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hexp : 4 * (lam s + 1) * 2 ^ (lam s / 512) ≤ H_param s := by
    have hlp := lam_lt_two_pow_div_100 hs
    calc 4 * (lam s + 1) * 2 ^ (lam s / 512)
        ≤ 2 ^ 2 * 2 ^ (lam s / 100) * 2 ^ (lam s / 512) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (le_of_lt hlp))
      _ = 2 ^ (2 + lam s / 100 + lam s / 512) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (lam s - lam s / 50) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ H_param s := two_pow_lam_sub_le_H hs
  unfold entryEvalOps
  calc (2 * (s + 1) ^ 3) ^ (2 ^ (lam s / 512))
      ≤ (2 ^ (4 * (lam s + 1))) ^ (2 ^ (lam s / 512)) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (4 * (lam s + 1) * 2 ^ (lam s / 512)) := by rw [← pow_mul]
    _ ≤ 2 ^ (H_param s) := Nat.pow_le_pow_right (by norm_num) hexp

lemma leaf_cost_le_remainingExp {s d M nRow nCol : ℕ}
    (hs : s0 ≤ s) (hM : M ≤ H_param s) (hV : nRow + nCol ≤ (s + 1) ^ 2) :
    ((2 ^ M * (nRow + nCol + 1) * entryEvalOps s *
        ringOpBits (dExt_param s) (s ^ 2) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (remainingExp s d) := by
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hs
  have hs_lt : s + 1 ≤ 2 ^ (lam s + 1) := lt_two_pow_lam_succ s
  have hV_pow : nRow + nCol + 1 ≤ 2 ^ (3 * (lam s + 1)) := by
    have h1 : (s + 1) ^ 2 + 1 ≤ 2 * (s + 1) ^ 2 := by nlinarith
    calc nRow + nCol + 1 ≤ (s + 1) ^ 2 + 1 := by omega
      _ ≤ 2 * (s + 1) ^ 2 := h1
      _ ≤ 2 * (2 ^ (lam s + 1)) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs_lt 2)
      _ = 2 ^ (1 + 2 * (lam s + 1)) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
      _ ≤ 2 ^ (3 * (lam s + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hring_pow : ringOpBits (dExt_param s) (s ^ 2) ≤ 2 ^ (12 * (lam s + 1)) := by
    unfold ringOpBits dExt_param
    have he : 4 * (lam s + 1) + 1 ≤ 2 ^ (lam s + 1) := by
      have hlp := lam_lt_two_pow_div_100 hs
      have hdiv : lam s / 100 + 3 ≤ lam s + 1 := by omega
      calc 4 * (lam s + 1) + 1 ≤ 8 * (lam s + 1) := by omega
        _ ≤ 2 ^ 3 * 2 ^ (lam s / 100) := Nat.mul_le_mul_left 8 (le_of_lt hlp)
        _ = 2 ^ (lam s / 100 + 3) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ (lam s + 1) := Nat.pow_le_pow_right (by norm_num) hdiv
    have hq : s ^ 2 + 1 ≤ 2 ^ (3 * (lam s + 1)) := by
      have h1 : s ^ 2 + 1 ≤ (s + 1) ^ 2 := by nlinarith
      calc s ^ 2 + 1 ≤ (s + 1) ^ 2 := h1
        _ ≤ (2 ^ (lam s + 1)) ^ 2 := Nat.pow_le_pow_left hs_lt 2
        _ = 2 ^ (2 * (lam s + 1)) := by rw [← pow_mul]; congr 1; omega
        _ ≤ 2 ^ (3 * (lam s + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (4 * (lam s + 1) + 1) ^ 2 * (s ^ 2 + 1) ^ 2
        ≤ (2 ^ (lam s + 1)) ^ 2 * (2 ^ (3 * (lam s + 1))) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left he 2) (Nat.pow_le_pow_left hq 2)
      _ = 2 ^ (8 * (lam s + 1)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (12 * (lam s + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h15_le_H : 15 * (lam s + 1) ≤ H_param s := by
    have hlp := lam_lt_two_pow_div_100 hs
    calc 15 * (lam s + 1) ≤ 2 ^ 4 * 2 ^ (lam s / 100) :=
          Nat.mul_le_mul (by norm_num) (le_of_lt hlp)
      _ = 2 ^ (4 + lam s / 100) := by rw [← pow_add]
      _ ≤ 2 ^ (lam s - lam s / 50) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ H_param s := two_pow_lam_sub_le_H hs
  have hnat : 2 ^ M * (nRow + nCol + 1) * entryEvalOps s * ringOpBits (dExt_param s) (s ^ 2) ≤
      2 ^ (3 * H_param s) := by
    calc 2 ^ M * (nRow + nCol + 1) * entryEvalOps s * ringOpBits (dExt_param s) (s ^ 2)
        ≤ 2 ^ (H_param s) * 2 ^ (3 * (lam s + 1)) * 2 ^ (H_param s) * 2 ^ (12 * (lam s + 1)) := by
          refine Nat.mul_le_mul ?_ hring_pow
          refine Nat.mul_le_mul ?_ (entryEvalOps_le_two_pow_H hs)
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hM) hV_pow
      _ = 2 ^ (2 * H_param s + 15 * (lam s + 1)) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (3 * H_param s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hH_real : (H_param s : ℝ) ≤ 2 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) := by
    have hlam_pos : (0 : ℝ) < (lam s : ℝ) := by positivity
    have hsqrt_ge := sqrt_lam_ge hs
    have hsqrt_le : Real.sqrt (lam s : ℝ) ≤ 2 * (Nat.sqrt (lam s) : ℝ) := by
      have h1 : lam s < (Nat.sqrt (lam s) + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt (lam s)
      have h2 : (Nat.sqrt (lam s) + 1) ≤ 2 * Nat.sqrt (lam s) := by omega
      have h3 : (lam s : ℝ) ≤ (2 * (Nat.sqrt (lam s) : ℝ)) ^ 2 := by
        have : lam s ≤ (2 * Nat.sqrt (lam s)) ^ 2 := le_trans (le_of_lt h1) (Nat.pow_le_pow_left h2 2)
        exact_mod_cast this
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h3⟩
    have hdiv : (H_param s : ℝ) * (Nat.sqrt (lam s) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s (Nat.sqrt (lam s))
    rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos)]
    calc (H_param s : ℝ) * Real.sqrt (lam s : ℝ)
        ≤ (H_param s : ℝ) * (2 * (Nat.sqrt (lam s) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
      _ = 2 * ((H_param s : ℝ) * (Nat.sqrt (lam s) : ℝ)) := by ring
      _ ≤ 2 * (s : ℝ) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hcast : ((2 ^ M * (nRow + nCol + 1) * entryEvalOps s *
      ringOpBits (dExt_param s) (s ^ 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) * (H_param s : ℝ)) := by
    have h1 : ((2 ^ M * (nRow + nCol + 1) * entryEvalOps s *
        ringOpBits (dExt_param s) (s ^ 2) : ℕ) : ℝ) ≤ ((2 ^ (3 * H_param s) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((2 ^ (3 * H_param s) : ℕ) : ℝ) = (2 : ℝ) ^ ((3 : ℝ) * (H_param s : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact h2 ▸ h1
  refine le_trans hcast (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  unfold remainingExp
  have hnn : 0 ≤ 20482 * (1 / 4 : ℝ) ^ d * ((s : ℝ) / Real.sqrt (lam s : ℝ)) := by positivity
  linarith

lemma telescoping_step {s d : ℕ} :
    (15360 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d) +
      (((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d) +
      remainingExp s (d + 1) ≤ remainingExp s d := by
  unfold remainingExp
  have hnn : 0 ≤ (s : ℝ) / Real.sqrt (lam s : ℝ) := by positivity
  have h4nn : 0 ≤ (1 / 4 : ℝ) ^ d := by positivity
  have hrew : (1 / 4 : ℝ) ^ (d + 1) = (1 / 4 : ℝ) ^ d * (1 / 4 : ℝ) := pow_succ _ d
  rw [hrew]
  nlinarith

lemma two_le_s0 : 2 ≤ s0 := by
  rw [s0_eq]
  have h1 : 1 ≤ lam0 := by unfold lam0; norm_num
  calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ lam0 := Nat.pow_le_pow_right (by norm_num) h1

lemma remainingExp_zero_le_C_D1 {s : ℕ} (hs : s0 ≤ s) :
    remainingExp s 0 ≤ C_D1 * (s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ)) := by
  have hs1 : 1 ≤ s := le_trans s0_pos hs
  have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hlam_pos : (0 : ℝ) < (lam s : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 (s : ℝ) := by
    refine Real.logb_pos (by norm_num) ?_
    have : 2 ≤ s := le_trans two_le_s0 hs
    exact_mod_cast (by omega : 1 < s)
  -- `log_2 s <= lam s + 1 <= 2 * lam s`
  have hlog_le : Real.logb 2 (s : ℝ) ≤ 2 * (lam s : ℝ) := by
    have hlt : (s : ℝ) ≤ (2 : ℝ) ^ (lam s + 1) := by exact_mod_cast le_of_lt (lt_two_pow_lam_succ s)
    have h1 : Real.logb 2 (s : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (lam s + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) hs_pos hlt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    push_cast at h1
    have : (1 : ℝ) ≤ (lam s : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam s)
    linarith
  have hsqrt_le : Real.sqrt (Real.logb 2 (s : ℝ)) ≤ 2 * Real.sqrt (lam s : ℝ) := by
    calc Real.sqrt (Real.logb 2 (s : ℝ))
        ≤ Real.sqrt (4 * (lam s : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 ^ 2 * (lam s : ℝ)) := by norm_num
      _ = 2 * Real.sqrt (lam s : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold remainingExp C_D1
  simp only [pow_zero, mul_one]
  rw [mul_div_assoc]
  have hdiv : (s : ℝ) / Real.sqrt (lam s : ℝ) ≤ 2 * ((s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ))) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos) (Real.sqrt_pos.mpr hlog_pos)]
    calc (s : ℝ) * Real.sqrt (Real.logb 2 (s : ℝ))
        ≤ (s : ℝ) * (2 * Real.sqrt (lam s : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hs_pos)
      _ = 2 * (s : ℝ) * Real.sqrt (lam s : ℝ) := by ring
  have hnn : 0 ≤ (s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ)) := by positivity
  linarith

lemma small_s_exp_le_C_D1 {s : ℕ} (hs2 : 2 ≤ s) (hsmall : s < s0) :
    15 * (s : ℝ) ≤ C_D1 * (s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 (s : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < s))
  have hlog_le : Real.logb 2 (s : ℝ) ≤ (lam0 : ℝ) := by
    rw [s0_eq] at hsmall
    have h1 : (s : ℝ) ≤ (2 : ℝ) ^ lam0 := by exact_mod_cast le_of_lt hsmall
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs_pos h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hsqrt_le : Real.sqrt (Real.logb 2 (s : ℝ)) ≤ 2048 := by
    calc Real.sqrt (Real.logb 2 (s : ℝ)) ≤ Real.sqrt (lam0 : ℝ) := Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt ((2048 : ℝ) ^ 2) := by unfold lam0; norm_num
      _ = 2048 := Real.sqrt_sq (by norm_num)
  unfold C_D1
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
  calc 15 * (s : ℝ) * Real.sqrt (Real.logb 2 (s : ℝ))
      ≤ 15 * (s : ℝ) * 2048 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ ≤ 50000 * (s : ℝ) := by linarith

/-! ### 7. Concrete Non-Degenerate Witness for `ActiveParamOk` -/

private example : ActiveParamOk s0 0 s0 (s0 + 1) 2 := by
  refine ⟨le_rfl, ?_, by rw [pow_zero, Nat.div_one], Nat.le_add_left 1 s0, ?_, ?_⟩
  · unfold H_param
    have hsqrt : 2 ≤ Nat.sqrt (lam s0) := le_trans (by norm_num) (sqrt_lam_ge le_rfl)
    exact Nat.div_lt_self s0_pos hsqrt
  · unfold P_cap a_prev
    have hlam : lam s0 = lam0 := by unfold lam; rw [s0_eq]; exact Nat.log_pow (by norm_num) lam0
    rw [hlam, pow_zero, mul_one]
    have hcoef : 2 ≤ 40 * (0 + 1) * (lam0 + 1) := by unfold lam0; norm_num
    have hs1 : 1 ≤ s0 := s0_pos
    calc s0 + 1 ≤ 2 * s0 := by rw [two_mul]; exact Nat.add_le_add_left hs1 s0
      _ ≤ (40 * (0 + 1) * (lam0 + 1)) * s0 := Nat.mul_le_mul_right s0 hcoef
      _ = 40 * (0 + 1) * s0 * (lam0 + 1) := by ring
  · unfold Delta_cap
    have : 1 ≤ (9 * lam s0 + 9) / 10 + 1 := by omega
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((9 * lam s0 + 9) / 10 + 1) := Nat.pow_le_pow_right (by norm_num) this

end SubexpFactoring.ParamSchedule
