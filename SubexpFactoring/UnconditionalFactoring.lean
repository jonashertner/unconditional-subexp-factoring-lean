module

public import SubexpFactoring.FourierCarryBTN
public import SubexpFactoring.ThmD1Main

import Mathlib.Tactic

/-!
# Unconditional Deterministic `2^(O(d / sqrt(log d)))` Polynomial-Space Integer Factoring

This module combines our unconditional OpenAI [378] Theorem D.1 `#BTN` contraction algorithm
(`SubexpFactoring.ThmD1Main.contractBTN`) with our exact parsimonious Fourier-Carry factoring
tensor network (`SubexpFactoring.FourierCarryBTN.fourierCarryFactorBTN` with `fcOptimalParams`)
to obtain a completely deterministic, polynomial-space integer factoring algorithm
`deterministicFactor (d N : Nat) : MeteredResult (Option Nat)` with zero oracle access:

1. For `d < 1024` (constant threshold), `deterministicFactor` runs honest trial division
   `trialDivide` checking `p = 2, ..., N - 1`, charging `(d + 1)^2` bitOps per division and
   `4 * (d + 1)` bits of space.
2. For `d >= 1024`, `deterministicFactor` strictly invokes `contractBTN` on
   `fourierCarryFactorBTN (fcOptimalParams d j ...) N prefLen prefVal`:
   - First searching bit-length slices `j = 1, ..., d - 2` at `prefLen = 0, prefVal = 0` to
     detect a slice containing a nontrivial divisor `p in [2^j, 2^(j + 1))`,
   - Then performing `d`-step binary prefix search (`prefLen = 0 -> ... -> d`) calling
     `contractBTN` on `(k + 1, 2 * prefVal)` at each step to recover an exact nontrivial divisor!
3. Historic headline theorems:
   - `unconditional_deterministic_factor_correct`: exact composite/prime specification for all
     `d >= 2` and `2^(d - 1) <= N < 2^d`.
   - `unconditional_deterministic_factor_subexp_poly_space`: explicit constants
     `C_fact = 350010`, `C_sp_fact = 16777216`, `k_sp_fact = 6` such that for all `d >= 2` and
     all `2^(d - 1) <= N < 2^d`,
     `bitOps <= 2^(C_fact * d / sqrt(log_2 d))` and `peakBits <= C_sp_fact * d^k_sp_fact`.
-/

@[expose] public section

namespace SubexpFactoring.UnconditionalFactoring

open FactoringBTN.MergedBailey
open SubexpFactoring.FourierCarryBTN
open SubexpFactoring.ParamSchedule
open SubexpFactoring.ThmD1Main

/-! ### 1. Constants & Small-`d` Honest Trial Division (`d < 1024`) -/

def d0_fact : ℕ := 2 ^ 10
def C_fact : ℝ := 350010
def C_sp_fact : ℕ := 16777216
def k_sp_fact : ℕ := 6

/-- Honest sequential trial division testing `p = k, k + 1, ..., k + fuel - 1`. -/
def trialDivLoop (d N : ℕ) : ℕ → ℕ → MeteredResult (Option ℕ)
  | _, 0 =>
    { val := none
      bitOps := 1
      peakBits := 4 * (d + 1) }
  | k, fuel + 1 =>
    let stepOps := (d + 1) ^ 2
    if k ∣ N then
      { val := some k
        bitOps := stepOps
        peakBits := 4 * (d + 1) }
    else
      let rest := trialDivLoop d N (k + 1) fuel
      { val := rest.val
        bitOps := stepOps + rest.bitOps
        peakBits := max (4 * (d + 1)) rest.peakBits }

/-- Trial division testing all `p in {2, ..., N - 1}` (used ONLY for constant-size `d < 1024`). -/
def trialDivide (d N : ℕ) : MeteredResult (Option ℕ) :=
  trialDivLoop d N 2 (N - 2)

lemma trialDivLoop_sound {d N : ℕ} :
    ∀ (fuel k : ℕ) {p : ℕ}, (trialDivLoop d N k fuel).val = some p →
      k ≤ p ∧ p < k + fuel ∧ p ∣ N := by
  intro fuel
  induction fuel with
  | zero =>
    intro k p h
    simp [trialDivLoop] at h
  | succ m ih =>
    intro k p h
    unfold trialDivLoop at h
    dsimp only at h
    split_ifs at h with hdvd
    · cases h
      exact ⟨le_rfl, by omega, hdvd⟩
    · obtain ⟨h1, h2, h3⟩ := ih (k + 1) h
      exact ⟨by omega, by omega, h3⟩

lemma trialDivLoop_complete {d N : ℕ} :
    ∀ (fuel k : ℕ), (∃ p, k ≤ p ∧ p < k + fuel ∧ p ∣ N) →
      ∃ p, (trialDivLoop d N k fuel).val = some p ∧ k ≤ p ∧ p < k + fuel ∧ p ∣ N := by
  intro fuel
  induction fuel with
  | zero =>
    intro k ⟨p, h1, h2, _⟩
    omega
  | succ m ih =>
    intro k ⟨p, h1, h2, h3⟩
    unfold trialDivLoop
    dsimp only
    split_ifs with hdvd
    · exact ⟨k, rfl, le_rfl, by omega, hdvd⟩
    · have hne : p ≠ k := fun h => hdvd (h ▸ h3)
      obtain ⟨q, hqval, hq1, hq2, hq3⟩ := ih (k + 1) ⟨p, by omega, by omega, h3⟩
      exact ⟨q, hqval, by omega, by omega, hq3⟩

lemma trialDivLoop_bitOps_le (d N : ℕ) :
    ∀ (fuel k : ℕ), (trialDivLoop d N k fuel).bitOps ≤ (fuel + 1) * (d + 1) ^ 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k
    simp only [trialDivLoop, zero_add, one_mul]
    exact Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
  | succ m ih =>
    intro k
    unfold trialDivLoop
    dsimp only
    split_ifs
    · have : 1 ≤ m + 1 + 1 := by omega
      nlinarith
    · have h := ih (k + 1)
      calc (d + 1) ^ 2 + (trialDivLoop d N (k + 1) m).bitOps
          ≤ (d + 1) ^ 2 + (m + 1) * (d + 1) ^ 2 := Nat.add_le_add_left h _
        _ = (m + 1 + 1) * (d + 1) ^ 2 := by ring

lemma trialDivLoop_peakBits_le (d N : ℕ) :
    ∀ (fuel k : ℕ), (trialDivLoop d N k fuel).peakBits ≤ 4 * (d + 1) := by
  intro fuel
  induction fuel with
  | zero => intro k; simp [trialDivLoop]
  | succ m ih =>
    intro k
    unfold trialDivLoop
    dsimp only
    split_ifs
    · exact le_rfl
    · exact max_le le_rfl (ih (k + 1))

/-! ### 2. Large-`d` Deterministic `#BTN` Prefix-Search Factoring (`d >= 1024`) -/

/-- Exact vertex and edge bounds for `fourierCarryFactorBTN` with `fcOptimalParams` (`d >= 1024`). -/
lemma fcOptimal_contract_hypotheses {d j : ℕ} (hd : d0_fact ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcOptimalParams d j (by unfold d0_fact at hd; omega) hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    2 ≤ G.edgeCount ∧
    d ≤ G.edgeCount ∧
    G.edgeCount < 7 * d ∧
    G.maxDeg ^ 10 ≤ G.edgeCount ^ 9 ∧
    Fintype.card G.V ≤ (G.edgeCount + 1) ^ 2 := by
  intro P G
  have hbd := fcOptimal_bounds (d := d) (j := j) hd hj1 hjd N prefLen prefVal
  have hE_eq : G.edgeCount = 3 * P.L * P.w := fc_edgeCount_eq P N prefLen prefVal
  -- Lower bound `6 * d <= G.edgeCount`
  have hw_ge : 2 * P.k ≤ P.w := by
    unfold FourierCarryParams.w
    have hm_ge : 2 * P.k + P.μ ≤ P.m := by
      change 2 * P.k + P.μ ≤
        ((2 * P.k + P.μ + 2 ^ (P.μ - 1) - 1) / 2 ^ (P.μ - 1)) * 2 ^ (P.μ - 1)
      exact le_mul_ceil_div_fc (Nat.two_pow_pos _)
    omega
  have h6d_le : 6 * d ≤ G.edgeCount := by
    rw [hE_eq]
    have hLk : d ≤ P.L * P.k := P.hLk
    calc 6 * d ≤ 6 * (P.L * P.k) := Nat.mul_le_mul_left 6 hLk
      _ = 3 * P.L * (2 * P.k) := by ring
      _ ≤ 3 * P.L * P.w := Nat.mul_le_mul_left (3 * P.L) hw_ge
  have h2_le : 2 ≤ G.edgeCount := by unfold d0_fact at hd; omega
  have hd_le : d ≤ G.edgeCount := by omega
  -- Vertex count bound `Fintype.card G.V <= (G.edgeCount + 1)^2`
  have hV_le : Fintype.card G.V ≤ (G.edgeCount + 1) ^ 2 := by
    have hcardV : Fintype.card G.V = 3 * P.L2 + P.L1 := by
      change Fintype.card (FCVertex P) = 3 * P.L2 + P.L1
      rw [Fintype.card_congr (fcVertexEquiv P)]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have hst : Fintype.card FCStream = 3 := by decide
      rw [hst]
    rw [hcardV, hE_eq]
    have hL1_le : P.L1 ≤ P.L := by
      have h1 := P.L1_mul_L2
      have h2 := P.L2_pos
      nlinarith
    have hL2_le : P.L2 ≤ P.L := by
      have h1 := P.L1_mul_L2
      have h2 := P.L1_pos
      nlinarith
    have hw1 : 1 ≤ P.w := by have := P.hk; omega
    have h4L : 3 * P.L2 + P.L1 ≤ 4 * P.L := by omega
    have h4Lw : 4 * P.L ≤ 4 * P.L * P.w := Nat.le_mul_of_pos_right _ hw1
    have hsq : 4 * P.L * P.w ≤ (3 * P.L * P.w + 1) ^ 2 := by nlinarith
    omega
  exact ⟨h2_le, hd_le, hbd.2.2.2.1, hbd.2.2.2.2.1, hV_le⟩

/-- Single-call `contractBTN` complexity bound on `fourierCarryFactorBTN` (`d >= 1024`). -/
lemma fcOptimal_contractBTN_bounds {d j : ℕ} (hd : d0_fact ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (N prefLen prefVal : ℕ) :
    let P := fcOptimalParams d j (by unfold d0_fact at hd; omega) hj1 hjd
    let G := fourierCarryFactorBTN P N prefLen prefVal
    let res := contractBTN G (fc_isProperTwoColoring P N prefLen prefVal)
    (res.bitOps : ℝ) ≤ (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) ∧
    res.peakBits + 4 * (d + 1) ≤ C_sp_fact * d ^ k_sp_fact := by
  intro P G res
  obtain ⟨h2_le, hd_le, hlt7, hdeg10, hV_le⟩ :=
    fcOptimal_contract_hypotheses hd hj1 hjd N prefLen prefVal
  obtain ⟨htime, hspace⟩ :=
    thmD1_contractBTN_time_space G (fc_isProperTwoColoring P N prefLen prefVal) h2_le hdeg10 hV_le
  constructor
  · refine le_trans htime (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by unfold d0_fact at hd; positivity
    have hlogd_pos : 0 < Real.logb 2 (d : ℝ) := by
      refine Real.logb_pos (by norm_num) ?_
      unfold d0_fact at hd; exact_mod_cast (by omega : 1 < d)
    have hlogE_ge : Real.logb 2 (d : ℝ) ≤ Real.logb 2 (G.edgeCount : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hd_pos (by exact_mod_cast hd_le)
    have hsqrt_ge : Real.sqrt (Real.logb 2 (d : ℝ)) ≤ Real.sqrt (Real.logb 2 (G.edgeCount : ℝ)) :=
      Real.sqrt_le_sqrt hlogE_ge
    have hE_le : (G.edgeCount : ℝ) ≤ 7 * (d : ℝ) := by exact_mod_cast le_of_lt hlt7
    unfold C_D1
    calc 50000 * (G.edgeCount : ℝ) / Real.sqrt (Real.logb 2 (G.edgeCount : ℝ))
        ≤ 50000 * (7 * (d : ℝ)) / Real.sqrt (Real.logb 2 (d : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith) (Real.sqrt_pos.mpr hlogd_pos) hsqrt_ge
      _ = 350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)) := by ring
  · have hle7 : G.edgeCount + 1 ≤ 7 * d := by
      change G.edgeCount < 7 * d at hlt7
      omega
    have hsp1 : res.peakBits ≤ 64 * (7 * d) ^ 6 :=
      le_trans hspace (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hle7 6))
    have hd1 : 1 ≤ d := by unfold d0_fact at hd; omega
    have hpow : d ≤ d ^ 6 := Nat.le_self_pow (by norm_num) d
    have hframe : 4 * (d + 1) ≤ 8 * d ^ 6 := by nlinarith
    have hsum : 64 * (7 * d) ^ 6 + 8 * d ^ 6 ≤ C_sp_fact * d ^ k_sp_fact := by
      unfold C_sp_fact k_sp_fact
      have h7 : 64 * (7 * d) ^ 6 = 7529536 * d ^ 6 := by ring
      omega
    omega

/-- Sequential search over bit-length slices `j = start, ..., start + fuel - 1` using ONLY
`contractBTN` on `fourierCarryFactorBTN` at `prefLen = 0, prefVal = 0`.
Charges `(d + 1)^2` bitOps per outer-loop step (for `fcOptimalParams` setup and `0 < res.val`
comparison) and holds a `4 * (d + 1)`-bit caller frame live during each `contractBTN` call. -/
noncomputable def findSliceLoop (d N : ℕ) (hd : d0_fact ≤ d) :
    (start fuel : ℕ) → 1 ≤ start → start + fuel ≤ d - 1 → MeteredResult (Option ℕ)
  | _, 0, _, _ =>
    { val := none
      bitOps := 1
      peakBits := 4 * (d + 1) }
  | j, fuel + 1, hj1, hbound =>
    have hjd : j ≤ d - 2 := by omega
    let P := fcOptimalParams d j (by unfold d0_fact at hd; omega) hj1 hjd
    let G := fourierCarryFactorBTN P N 0 0
    let res := contractBTN G (fc_isProperTwoColoring P N 0 0)
    if 0 < res.val then
      { val := some j
        bitOps := res.bitOps + (d + 1) ^ 2
        peakBits := res.peakBits + 4 * (d + 1) }
    else
      let rest := findSliceLoop d N hd (j + 1) fuel (by omega) (by omega)
      { val := rest.val
        bitOps := res.bitOps + (d + 1) ^ 2 + rest.bitOps
        peakBits := max (res.peakBits + 4 * (d + 1)) rest.peakBits }

/-- `d`-step deterministic binary prefix search recovering the exact divisor in slice `j`,
calling `contractBTN` once per bit on `(prefLen = k + 1, prefVal = 2 * acc)`.
Charges `(d + 1)^2` bitOps per outer-loop step (for `fcOptimalParams` setup, positivity check,
and `2 * acc + 1` update) and holds a `4 * (d + 1)`-bit caller frame live during each call. -/
noncomputable def binaryPrefixLoop (d j N : ℕ) (hd : d0_fact ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) :
    (k : ℕ) → k ≤ d → ℕ → MeteredResult ℕ
  | k, hk, acc =>
    if hlt : k < d then
      let P := fcOptimalParams d j (by unfold d0_fact at hd; omega) hj1 hjd
      let G := fourierCarryFactorBTN P N (k + 1) (2 * acc)
      let res := contractBTN G (fc_isProperTwoColoring P N (k + 1) (2 * acc))
      let nextAcc := if 0 < res.val then 2 * acc else 2 * acc + 1
      let rest := binaryPrefixLoop d j N hd hj1 hjd (k + 1) (by omega) nextAcc
      { val := rest.val
        bitOps := res.bitOps + (d + 1) ^ 2 + rest.bitOps
        peakBits := max (res.peakBits + 4 * (d + 1)) rest.peakBits }
    else
      { val := acc
        bitOps := 1
        peakBits := 4 * (d + 1) }
termination_by k _ _ => d - k

/-- Full `#BTN`-based deterministic factoring routine for `d >= 1024`. -/
noncomputable def prefixSearchFactor (d N : ℕ) (hd : d0_fact ≤ d) : MeteredResult (Option ℕ) :=
  let sliceRes := findSliceLoop d N hd 1 (d - 2) le_rfl (by unfold d0_fact at hd; omega)
  match sliceRes.val with
  | none =>
    { val := none
      bitOps := sliceRes.bitOps
      peakBits := sliceRes.peakBits }
  | some j =>
    if hj : 1 ≤ j ∧ j ≤ d - 2 then
      let pRes := binaryPrefixLoop d j N hd hj.1 hj.2 0 (Nat.zero_le d) 0
      { val := some pRes.val
        bitOps := sliceRes.bitOps + pRes.bitOps
        peakBits := max sliceRes.peakBits pRes.peakBits }
    else
      { val := none
        bitOps := sliceRes.bitOps
        peakBits := sliceRes.peakBits }

/-- **UNCONDITIONAL DETERMINISTIC SUBEXPONENTIAL POLY-SPACE FACTORING ALGORITHM:**
- For constant-size `d < 1024`: honest trial division `trialDivide d N`.
- For all `d >= 1024`: bit-length slice search + `d`-step binary prefix search strictly calling
  `contractBTN` on `fourierCarryFactorBTN (fcOptimalParams ...)`.
ZERO oracle access (`Nat.minFac`, `Nat.primeFactors`, divisor witnesses NEVER used)! -/
noncomputable def deterministicFactor (d N : ℕ) : MeteredResult (Option ℕ) :=
  if hd : d0_fact ≤ d then
    prefixSearchFactor d N hd
  else
    trialDivide d N

/-! ### 3. Correctness Proofs for `findSliceLoop` and `binaryPrefixLoop` -/

/-- Exact set of divisors of `N` in bit-length slice `[2^j, 2^(j+1))` matching `(prefLen, prefVal)`. -/
def sliceDivisors (d j N prefLen prefVal : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
    (fun p => p ∣ N ∧ p / 2 ^ (d - prefLen) = prefVal)

lemma fcOptimal_contract_val_eq_card {d j N prefLen prefVal : ℕ}
    (hd : d0_fact ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (hN_hi : N < 2 ^ d) (hpref : prefLen ≤ d) (hpv : prefVal < 2 ^ prefLen) :
    let P := fcOptimalParams d j (by unfold d0_fact at hd; omega) hj1 hjd
    (contractBTN (fourierCarryFactorBTN P N prefLen prefVal)
      (fc_isProperTwoColoring P N prefLen prefVal)).val =
      (sliceDivisors d j N prefLen prefVal).card := by
  intro P
  rw [thmD1_contractBTN_exact]
  have hpar := fourierCarryFactor_parsimonious P N prefLen prefVal
    (by exact hN_hi) (by exact hpref) hpv
  exact hpar

lemma findSliceLoop_sound {d N : ℕ} (hd : d0_fact ≤ d) (hN_hi : N < 2 ^ d) :
    ∀ (fuel start : ℕ) (h1 : 1 ≤ start) (hb : start + fuel ≤ d - 1) {j : ℕ},
      (findSliceLoop d N hd start fuel h1 hb).val = some j →
        start ≤ j ∧ j < start + fuel ∧ (sliceDivisors d j N 0 0).Nonempty := by
  intro fuel
  induction fuel with
  | zero =>
    intro start h1 hb j h
    simp [findSliceLoop] at h
  | succ m ih =>
    intro start h1 hb j h
    unfold findSliceLoop at h
    dsimp only at h
    split_ifs at h with hpos
    · cases h
      refine ⟨le_rfl, by omega, ?_⟩
      rw [fcOptimal_contract_val_eq_card hd h1 (by omega) hN_hi (Nat.zero_le d) (by norm_num)] at hpos
      exact Finset.card_pos.mp hpos
    · obtain ⟨h1', h2', hne⟩ := ih (start + 1) (by omega) (by omega) h
      exact ⟨by omega, by omega, hne⟩

lemma findSliceLoop_complete {d N : ℕ} (hd : d0_fact ≤ d) (hN_hi : N < 2 ^ d) :
    ∀ (fuel start : ℕ) (h1 : 1 ≤ start) (hb : start + fuel ≤ d - 1),
      (∃ j, start ≤ j ∧ j < start + fuel ∧ (sliceDivisors d j N 0 0).Nonempty) →
        ∃ j, (findSliceLoop d N hd start fuel h1 hb).val = some j ∧
          start ≤ j ∧ j < start + fuel ∧ (sliceDivisors d j N 0 0).Nonempty := by
  intro fuel
  induction fuel with
  | zero =>
    intro start _ _ ⟨j, h1, h2, _⟩; omega
  | succ m ih =>
    intro start h1 hb ⟨j, hj_lo, hj_hi, hj_ne⟩
    unfold findSliceLoop
    dsimp only
    split_ifs with hpos
    · refine ⟨start, rfl, le_rfl, by omega, ?_⟩
      rw [fcOptimal_contract_val_eq_card hd h1 (by omega) hN_hi (Nat.zero_le d) (by norm_num)] at hpos
      exact Finset.card_pos.mp hpos
    · have hne_j : j ≠ start := by
        intro heq; subst heq
        apply hpos
        rw [fcOptimal_contract_val_eq_card hd h1 (by omega) hN_hi (Nat.zero_le d) (by norm_num)]
        exact Finset.card_pos.mpr hj_ne
      obtain ⟨j', hj'val, hj'1, hj'2, hj'ne⟩ :=
        ih (start + 1) (by omega) (by omega) ⟨j, by omega, by omega, hj_ne⟩
      exact ⟨j', hj'val, by omega, by omega, hj'ne⟩

lemma binaryPrefixLoop_spec {d j N : ℕ} (hd : d0_fact ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2)
    (hN_hi : N < 2 ^ d) :
    ∀ (rem k : ℕ) (hk : k ≤ d), d - k = rem → ∀ (acc : ℕ),
      acc < 2 ^ k →
      (sliceDivisors d j N k acc).Nonempty →
      (binaryPrefixLoop d j N hd hj1 hjd k hk acc).val ∈ sliceDivisors d j N d
        (binaryPrefixLoop d j N hd hj1 hjd k hk acc).val := by
  intro rem
  induction rem with
  | zero =>
    intro k hk hrem acc hacc hne
    have hkd : k = d := by omega
    subst k
    rw [binaryPrefixLoop]
    dsimp only
    rw [dite_eq_right (lt_irrefl d)]
    dsimp only
    obtain ⟨p, hp⟩ := hne
    have hp_eq : p = acc := by
      have hdiv := (Finset.mem_filter.mp hp).2.2
      simp only [Nat.sub_self, pow_zero, Nat.div_one] at hdiv
      exact hdiv
    subst hp_eq
    exact hp
  | succ m ih =>
    intro k hk hrem acc hacc hne
    have hlt : k < d := by omega
    rw [binaryPrefixLoop]
    dsimp only
    rw [dite_eq_left hlt]
    have hacc0 : 2 * acc < 2 ^ (k + 1) := by rw [pow_succ']; omega
    have hacc1 : 2 * acc + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
    have hval := fcOptimal_contract_val_eq_card hd hj1 hjd hN_hi (by omega : k + 1 ≤ d) hacc0
    split_ifs with hpos
    · rw [hval] at hpos
      exact ih (k + 1) (by omega) (by omega) (2 * acc) hacc0 (Finset.card_pos.mp hpos)
    · rw [hval] at hpos
      have hempty0 : sliceDivisors d j N (k + 1) (2 * acc) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hne1 : (sliceDivisors d j N (k + 1) (2 * acc + 1)).Nonempty := by
        obtain ⟨p, hp⟩ := hne
        have hp_mem := Finset.mem_filter.mp hp
        have hstep : p / 2 ^ (d - k) = (p / 2 ^ (d - (k + 1))) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
          congr 2; omega
        have hq_div : (p / 2 ^ (d - (k + 1))) / 2 = acc := by
          rw [← hstep]; exact hp_mem.2.2
        have hmod := Nat.div_add_mod (p / 2 ^ (d - (k + 1))) 2
        have hrem2 := Nat.mod_lt (p / 2 ^ (d - (k + 1))) (by norm_num : 0 < 2)
        have hcases : p / 2 ^ (d - (k + 1)) = 2 * acc ∨ p / 2 ^ (d - (k + 1)) = 2 * acc + 1 := by
          omega
        rcases hcases with h0 | h1
        · exfalso
          have hmem0 : p ∈ sliceDivisors d j N (k + 1) (2 * acc) :=
            Finset.mem_filter.mpr ⟨hp_mem.1, hp_mem.2.1, h0⟩
          rw [hempty0] at hmem0
          exact Finset.notMem_empty p hmem0
        · exact ⟨p, Finset.mem_filter.mpr ⟨hp_mem.1, hp_mem.2.1, h1⟩⟩
      exact ih (k + 1) (by omega) (by omega) (2 * acc + 1) hacc1 hne1

/-! ### 4. Time & Space Bounds for `findSliceLoop` and `binaryPrefixLoop` -/

/-- For `d >= 1024`, `4 * d <= 2^(10 * d / sqrt(log_2 d))`. -/
lemma four_mul_le_exp10 {d : ℕ} (hd : d0_fact ≤ d) :
    4 * (d : ℝ) ≤ (2 : ℝ) ^ (10 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by unfold d0_fact at hd; positivity
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by unfold d0_fact at hd; exact_mod_cast (by omega : 1 < d))
  have h4d_le2 : 4 * (d : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (d : ℝ) + 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd_pos]
    norm_num
    linarith
  refine le_trans h4d_le2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
  have hlog_le_sqrt : (Real.logb 2 (d : ℝ) + 2) ^ 2 ≤ 10 * (d : ℝ) := by
    have hlog_nat : Real.logb 2 (d : ℝ) ≤ ((Nat.log 2 d + 1 : ℕ) : ℝ) := by
      have hlt : (d : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 d + 1) := by
        exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) d)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hd_pos hlt
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hnat : (Nat.log 2 d + 3) ^ 2 ≤ 10 * d := by
      have hk10 : 10 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) hd
      have h2k : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by unfold d0_fact at hd; omega)
      have hpow : ∀ k, 10 ≤ k → (k + 3) ^ 2 ≤ 10 * 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ' 2 m]
          have h1 : (m + 1 + 3) ^ 2 ≤ 2 * (m + 3) ^ 2 := by nlinarith
          omega
      exact le_trans (hpow _ hk10) (Nat.mul_le_mul_left 10 h2k)
    have hcast : ((Nat.log 2 d + 3 : ℕ) : ℝ) ^ 2 ≤ 10 * (d : ℝ) := by exact_mod_cast hnat
    have hle3 : Real.logb 2 (d : ℝ) + 2 ≤ ((Nat.log 2 d + 3 : ℕ) : ℝ) := by
      push_cast at hlog_nat ⊢; linarith
    have hsq := pow_le_pow_left₀ (by linarith) hle3 2
    exact le_trans hsq hcast
  have hsqrt_le2 : Real.sqrt (Real.logb 2 (d : ℝ)) ≤ Real.logb 2 (d : ℝ) + 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc (Real.logb 2 (d : ℝ) + 2) * Real.sqrt (Real.logb 2 (d : ℝ))
      ≤ (Real.logb 2 (d : ℝ) + 2) * (Real.logb 2 (d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hsqrt_le2 (by linarith)
    _ = (Real.logb 2 (d : ℝ) + 2) ^ 2 := (sq _).symm
    _ ≤ 10 * (d : ℝ) := hlog_le_sqrt

/-- For `d >= 1024`, outer-loop overhead `(d + 1)^2` is dominated by a single `contractBTN`
time budget `2^(350000 * d / sqrt(log_2 d))`. -/
lemma sq_succ_le_contract_budget {d : ℕ} (hd : d0_fact ≤ d) :
    (((d + 1) ^ 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by unfold d0_fact at hd; positivity
  have h4 := four_mul_le_exp10 hd
  have hle4d : ((d + 1 : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (d : ℝ) := by unfold d0_fact at hd; exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hsq : (((d + 1) ^ 2 : ℕ) : ℝ) ≤ (4 * (d : ℝ)) ^ 2 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hle4d 2
  refine le_trans hsq (le_trans (pow_le_pow_left₀ (by positivity) h4 2) ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hdiv_nn : 0 ≤ (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)) :=
    div_nonneg (le_of_lt hd_pos) (Real.sqrt_nonneg _)
  have h1 : 10 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)) * ((2 : ℕ) : ℝ) =
      20 * ((d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) := by push_cast; ring
  have h2 : 350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)) =
      350000 * ((d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) := by ring
  rw [h1, h2]
  linarith

lemma findSliceLoop_bounds {d N : ℕ} (hd : d0_fact ≤ d) :
    ∀ (fuel start : ℕ) (h1 : 1 ≤ start) (hb : start + fuel ≤ d - 1),
      ((findSliceLoop d N hd start fuel h1 hb).bitOps : ℝ) ≤
        ((fuel + 1 : ℕ) : ℝ) *
          (2 * (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)))) ∧
      (findSliceLoop d N hd start fuel h1 hb).peakBits ≤ C_sp_fact * d ^ k_sp_fact := by
  intro fuel
  have hsq_le : (((d + 1) ^ 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) :=
    sq_succ_le_contract_budget hd
  have hB_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  induction fuel with
  | zero =>
    intro start _ _
    simp only [findSliceLoop, zero_add, Nat.cast_one, one_mul]
    constructor
    · linarith
    · have hd1 : 1 ≤ d := by unfold d0_fact at hd; omega
      have hpow : d ≤ d ^ k_sp_fact := Nat.le_self_pow (by unfold k_sp_fact; norm_num) d
      unfold C_sp_fact; nlinarith
  | succ m ih =>
    intro start h1 hb
    unfold findSliceLoop
    dsimp only
    obtain ⟨htime, hspace⟩ := fcOptimal_contractBTN_bounds hd h1 (by omega : start ≤ d - 2) N 0 0
    obtain ⟨ih_t, ih_s⟩ := ih (start + 1) (by omega) (by omega)
    set B : ℝ := (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)))
    split_ifs
    · refine ⟨?_, hspace⟩
      rw [Nat.cast_add]
      have h1_le : (1 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1 + 1)
      have hB_nn : 0 ≤ 2 * B := by positivity
      calc ((contractBTN _ _).bitOps : ℝ) + (((d + 1) ^ 2 : ℕ) : ℝ)
          ≤ 2 * B := by linarith
        _ = 1 * (2 * B) := (one_mul _).symm
        _ ≤ ((m + 1 + 1 : ℕ) : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right h1_le hB_nn
    · refine ⟨?_, max_le hspace ih_s⟩
      rw [Nat.cast_add, Nat.cast_add]
      have hsum : ((m + 1 + 1 : ℕ) : ℝ) * (2 * B) = (2 * B) + ((m + 1 : ℕ) : ℝ) * (2 * B) := by
        push_cast; ring
      rw [hsum]
      linarith

lemma binaryPrefixLoop_bounds {d j N : ℕ} (hd : d0_fact ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d - 2) :
    ∀ (rem k : ℕ) (hk : k ≤ d), d - k = rem → ∀ (acc : ℕ),
      ((binaryPrefixLoop d j N hd hj1 hjd k hk acc).bitOps : ℝ) ≤
        ((rem + 1 : ℕ) : ℝ) *
          (2 * (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)))) ∧
      (binaryPrefixLoop d j N hd hj1 hjd k hk acc).peakBits ≤ C_sp_fact * d ^ k_sp_fact := by
  intro rem
  have hsq_le : (((d + 1) ^ 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) :=
    sq_succ_le_contract_budget hd
  have hB_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  induction rem with
  | zero =>
    intro k hk hrem acc
    have hkd : k = d := by omega
    subst k
    rw [binaryPrefixLoop]
    dsimp only
    rw [dite_eq_right (lt_irrefl d)]
    simp only [zero_add, Nat.cast_one, one_mul]
    constructor
    · linarith
    · have hd1 : 1 ≤ d := by unfold d0_fact at hd; omega
      have hpow : d ≤ d ^ k_sp_fact := Nat.le_self_pow (by unfold k_sp_fact; norm_num) d
      unfold C_sp_fact; nlinarith
  | succ m ih =>
    intro k hk hrem acc
    have hlt : k < d := by omega
    rw [binaryPrefixLoop]
    dsimp only
    rw [dite_eq_left hlt]
    obtain ⟨htime, hspace⟩ := fcOptimal_contractBTN_bounds hd hj1 hjd N (k + 1) (2 * acc)
    obtain ⟨ih_t, ih_s⟩ := ih (k + 1) (by omega) (by omega) _
    set B : ℝ := (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)))
    refine ⟨?_, max_le hspace ih_s⟩
    rw [Nat.cast_add, Nat.cast_add]
    have hsum : ((m + 1 + 1 : ℕ) : ℝ) * (2 * B) = (2 * B) + ((m + 1 : ℕ) : ℝ) * (2 * B) := by
      push_cast; ring
    rw [hsum]
    linarith

/-! ### 5. Historic Unconditional Factoring Headline Theorems -/

/-- **HISTORIC HEADLINE THEOREM 1 (Unconditional Exactness of `deterministicFactor`):**
For EVERY `d >= 2` and EVERY `d`-bit integer `N` (`2^(d - 1) <= N < 2^d`):
- If `N` is composite (`∃ p, 1 < p ∧ p < N ∧ p ∣ N`), then `deterministicFactor d N` outputs
  `some p` with `1 < p ∧ p < N ∧ p ∣ N`;
- If `N` is prime, then `deterministicFactor d N` outputs `none`! -/
theorem unconditional_deterministic_factor_correct {d N : ℕ}
    (hd : 2 ≤ d) (hN_lo : 2 ^ (d - 1) ≤ N) (hN_hi : N < 2 ^ d) :
    ((∃ p, 1 < p ∧ p < N ∧ p ∣ N) →
      ∃ p, (deterministicFactor d N).val = some p ∧ 1 < p ∧ p < N ∧ p ∣ N) ∧
    (Nat.Prime N → (deterministicFactor d N).val = none) := by
  unfold deterministicFactor
  split_ifs with hbig
  · -- Large regime `d >= 1024`: `prefixSearchFactor` via `contractBTN` on `fourierCarryFactorBTN`
    have hN2 : 2 ≤ N := by
      have h1 : 2 ≤ 2 ^ (d - 1) := by
        calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by unfold d0_fact at hbig; omega)
      omega
    -- Every nontrivial divisor `1 < p < N` of `N` belongs to `sliceDivisors d j N 0 0` for some `1 <= j <= d - 2`
    have hdiv_to_slice : ∀ p, 1 < p → p < N → p ∣ N →
        ∃ j, 1 ≤ j ∧ j ≤ d - 2 ∧ p ∈ sliceDivisors d j N 0 0 := by
      intro p hp1 hpN hdvd
      have hp_half : p < 2 ^ (d - 1) := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hlt
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have h2p : 2 * p < 2 * 2 ^ (d - 1) := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
          calc 2 * p ≤ p * q := by nlinarith
            _ = N := hq.symm
            _ < 2 ^ d := hN_hi
        omega
      refine ⟨Nat.log 2 p, ?_, ?_, ?_⟩
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
      · have hlt : Nat.log 2 p < d - 1 :=
          (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hp_half
        omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) p⟩,
          hdvd, ?_⟩
        simp only [Nat.sub_zero]
        exact Nat.div_eq_of_lt (lt_trans hpN hN_hi)
    -- Every element of `sliceDivisors d j N ...` with `1 <= j <= d - 2` is a nontrivial divisor `1 < p < N`
    have hslice_to_div : ∀ j p, 1 ≤ j → j ≤ d - 2 →
        p ∈ sliceDivisors d j N d p → 1 < p ∧ p < N ∧ p ∣ N := by
      intro j p hj1 hjd hp
      have hmem := Finset.mem_filter.mp hp
      have hico := Finset.mem_Ico.mp hmem.1
      have h2j : 2 ≤ 2 ^ j :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hj1)
      have h2j1 : 2 ^ (j + 1) ≤ 2 ^ (d - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨by omega, by omega, hmem.2.1⟩
    constructor
    · rintro ⟨p0, hp01, hp0N, hp0dvd⟩
      obtain ⟨j0, hj01, hj0d, hp0_mem⟩ := hdiv_to_slice p0 hp01 hp0N hp0dvd
      have hex_slice : ∃ j, 1 ≤ j ∧ j < 1 + (d - 2) ∧ (sliceDivisors d j N 0 0).Nonempty :=
        ⟨j0, hj01, by omega, ⟨p0, hp0_mem⟩⟩
      obtain ⟨j, hj_eq, hj1, hj_lt, hj_ne⟩ :=
        findSliceLoop_complete hbig hN_hi (d - 2) 1 le_rfl (by unfold d0_fact at hbig; omega) hex_slice
      have hjd : j ≤ d - 2 := by omega
      unfold prefixSearchFactor
      dsimp only
      rw [hj_eq]
      dsimp only
      have hj_both : 1 ≤ j ∧ j ≤ d - 2 := ⟨hj1, hjd⟩
      rw [dite_eq_left hj_both]
      set p := (binaryPrefixLoop d j N hbig hj1 hjd 0 (Nat.zero_le d) 0).val
      have hp_mem : p ∈ sliceDivisors d j N d p :=
        binaryPrefixLoop_spec hbig hj1 hjd hN_hi d 0 (Nat.zero_le d) (Nat.sub_zero d) 0
          (by norm_num) hj_ne
      obtain ⟨h1, h2, h3⟩ := hslice_to_div j p hj1 hjd hp_mem
      exact ⟨p, rfl, h1, h2, h3⟩
    · intro hprime
      unfold prefixSearchFactor
      dsimp only
      cases hval : (findSliceLoop d N hbig 1 (d - 2) le_rfl (by unfold d0_fact at hbig; omega)).val with
      | none => rfl
      | some j =>
        exfalso
        obtain ⟨hj1, hj_lt, ⟨p, hp⟩⟩ :=
          findSliceLoop_sound hbig hN_hi (d - 2) 1 le_rfl (by unfold d0_fact at hbig; omega) hval
        have hmem := Finset.mem_filter.mp hp
        have hico := Finset.mem_Ico.mp hmem.1
        have h2j : 2 ≤ 2 ^ j :=
          le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hj1)
        have h2j1 : 2 ^ (j + 1) ≤ 2 ^ (d - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rcases hprime.eq_one_or_self_of_dvd p hmem.2.1 with rfl | rfl <;> omega
  · -- Small constant-size regime `2 <= d < 1024`: exactness of `trialDivide`
    have hN2 : 2 ≤ N := by
      have h1 : 2 ≤ 2 ^ (d - 1) :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have h2add : 2 + (N - 2) = N := by omega
    unfold trialDivide
    constructor
    · rintro ⟨p0, hp01, hp0N, hp0dvd⟩
      obtain ⟨p, hpval, hp1, hp2, hp3⟩ :=
        trialDivLoop_complete (d := d) (N := N) (N - 2) 2 ⟨p0, by omega, by omega, hp0dvd⟩
      exact ⟨p, hpval, by omega, by omega, hp3⟩
    · intro hprime
      cases hval : (trialDivLoop d N 2 (N - 2)).val with
      | none => rfl
      | some p =>
        exfalso
        obtain ⟨hp1, hp2, hp3⟩ := trialDivLoop_sound (N - 2) 2 hval
        rcases hprime.eq_one_or_self_of_dvd p hp3 with rfl | rfl <;> omega

/-- **HISTORIC HEADLINE THEOREM 2 (Unconditional `2^(O(d / sqrt(log d)))` Time & Poly Space):**
For ALL `d >= 2` and ALL `d`-bit integers `N` (`2^(d - 1) <= N < 2^d`):
- `((deterministicFactor d N).bitOps : ℝ) <= 2^(350010 * d / sqrt(log_2 d))`
- `(deterministicFactor d N).peakBits <= 16777216 * d^6`! -/
theorem unconditional_deterministic_factor_subexp_poly_space {d N : ℕ}
    (hd : 2 ≤ d) (_hN_lo : 2 ^ (d - 1) ≤ N) (hN_hi : N < 2 ^ d) :
    ((deterministicFactor d N).bitOps : ℝ) ≤
      (2 : ℝ) ^ (C_fact * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) ∧
    (deterministicFactor d N).peakBits ≤ C_sp_fact * d ^ k_sp_fact := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < d))
  unfold deterministicFactor
  split_ifs with hbig
  · -- Large regime `d >= 1024`
    unfold prefixSearchFactor
    dsimp only
    obtain ⟨hs_t, hs_s⟩ :=
      findSliceLoop_bounds (N := N) hbig (d - 2) 1 le_rfl (by unfold d0_fact at hbig; omega)
    set B : ℝ := (2 : ℝ) ^ (350000 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ)))
    have h4d_le : (4 * (d : ℝ)) * B ≤
        (2 : ℝ) ^ (C_fact * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) := by
      calc (4 * (d : ℝ)) * B
          ≤ (2 : ℝ) ^ (10 * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) * B :=
            mul_le_mul_of_nonneg_right (four_mul_le_exp10 hbig) (by positivity)
        _ = (2 : ℝ) ^ (C_fact * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) := by
            dsimp only [B]
            rw [← Real.rpow_add (by norm_num)]
            congr 1; unfold C_fact; ring
    have hslice_le : ((findSliceLoop d N hbig 1 (d - 2) le_rfl (by unfold d0_fact at hbig; omega)).bitOps : ℝ) ≤
        (2 * (d : ℝ)) * B := by
      have hdm : ((d - 2 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by unfold d0_fact at hbig; omega : d - 2 + 1 ≤ d)
      calc _ ≤ ((d - 2 + 1 : ℕ) : ℝ) * (2 * B) := hs_t
        _ ≤ (d : ℝ) * (2 * B) := mul_le_mul_of_nonneg_right hdm (by positivity)
        _ = (2 * (d : ℝ)) * B := by ring
    cases hval : (findSliceLoop d N hbig 1 (d - 2) le_rfl (by unfold d0_fact at hbig; omega)).val with
    | none =>
      refine ⟨le_trans hslice_le (le_trans (by nlinarith) h4d_le), hs_s⟩
    | some j =>
      dsimp only
      split_ifs with hj
      · obtain ⟨hp_t, hp_s⟩ :=
          binaryPrefixLoop_bounds (N := N) hbig hj.1 hj.2 d 0 (Nat.zero_le d) (Nat.sub_zero d) 0
        -- Combine `hs_t` and `hp_t` directly: `(d - 1 + (d + 1)) * (2 * B) = 4 * d * B`!
        refine ⟨?_, max_le hs_s hp_s⟩
        rw [Nat.cast_add]
        have hsum_coef : ((d - 2 + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) = 2 * (d : ℝ) := by
          have : (d - 2 + 1) + (d + 1) = 2 * d := by unfold d0_fact at hbig; omega
          exact_mod_cast this
        calc _ ≤ ((d - 2 + 1 : ℕ) : ℝ) * (2 * B) + ((d + 1 : ℕ) : ℝ) * (2 * B) := add_le_add hs_t hp_t
          _ = (((d - 2 + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ)) * (2 * B) := (add_mul _ _ _).symm
          _ = (2 * (d : ℝ)) * (2 * B) := by rw [hsum_coef]
          _ = (4 * (d : ℝ)) * B := by ring
          _ ≤ (2 : ℝ) ^ (C_fact * (d : ℝ) / Real.sqrt (Real.logb 2 (d : ℝ))) := h4d_le
      · refine ⟨le_trans hslice_le (le_trans (by nlinarith) h4d_le), hs_s⟩
  · -- Small constant-size regime `2 <= d < 1024`: `trialDivide`
    have hd_lt : d < 1024 := Nat.lt_of_not_ge hbig
    unfold trialDivide
    constructor
    · have hops := trialDivLoop_bitOps_le d N (N - 2) 2
      have hN_le : N - 2 + 1 ≤ 2 ^ d := by omega
      have hd1_le : (d + 1) ^ 2 ≤ 2 ^ (2 * d) := by
        have h1 : d + 1 ≤ 2 ^ d := Nat.succ_le_of_lt Nat.lt_two_pow_self
        calc (d + 1) ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
      have htot : (trialDivLoop d N 2 (N - 2)).bitOps ≤ 2 ^ (3 * d) := by
        calc (trialDivLoop d N 2 (N - 2)).bitOps
            ≤ (N - 2 + 1) * (d + 1) ^ 2 := hops
          _ ≤ 2 ^ d * 2 ^ (2 * d) := Nat.mul_le_mul hN_le hd1_le
          _ = 2 ^ (3 * d) := by rw [← pow_add]; congr 1; omega
      have hcast : ((trialDivLoop d N 2 (N - 2)).bitOps : ℝ) ≤ (2 : ℝ) ^ (3 * (d : ℝ)) := by
        have h0 : ((trialDivLoop d N 2 (N - 2)).bitOps : ℝ) ≤ ((2 ^ (3 * d) : ℕ) : ℝ) :=
          Nat.cast_le.mpr htot
        have h2 : ((2 ^ (3 * d) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * (d : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
        exact h2 ▸ h0
      refine le_trans hcast (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hlog_le : Real.logb 2 (d : ℝ) ≤ 10 := by
        have h1 : (d : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by exact_mod_cast le_of_lt hd_lt
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hd_pos h1
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
      have hsqrt_le : Real.sqrt (Real.logb 2 (d : ℝ)) ≤ 4 := by
        calc Real.sqrt (Real.logb 2 (d : ℝ)) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 4 := Real.sqrt_sq (by norm_num)
      unfold C_fact
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
      calc 3 * (d : ℝ) * Real.sqrt (Real.logb 2 (d : ℝ))
          ≤ 3 * (d : ℝ) * 4 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ ≤ 350010 * (d : ℝ) := by linarith
    · have hsp := trialDivLoop_peakBits_le d N (N - 2) 2
      have hpow : d ≤ d ^ k_sp_fact := Nat.le_self_pow (by unfold k_sp_fact; norm_num) d
      unfold C_sp_fact
      nlinarith

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witnesses -/

private example :
    (deterministicFactor 2 2).val = none ∧
    (deterministicFactor 2 3).val = none ∧
    (deterministicFactor 3 4).val = some 2 ∧
    (deterministicFactor 4 15).val = some 3 ∧
    (deterministicFactor 3 7).val = none := by
  have h2 : ¬ d0_fact ≤ 2 := by unfold d0_fact; norm_num
  have h3 : ¬ d0_fact ≤ 3 := by unfold d0_fact; norm_num
  have h4 : ¬ d0_fact ≤ 4 := by unfold d0_fact; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold deterministicFactor; rw [dite_eq_right h2]; decide
  · unfold deterministicFactor; rw [dite_eq_right h2]; decide
  · unfold deterministicFactor; rw [dite_eq_right h3]; decide
  · unfold deterministicFactor; rw [dite_eq_right h4]; decide
  · unfold deterministicFactor; rw [dite_eq_right h3]; decide

end SubexpFactoring.UnconditionalFactoring
