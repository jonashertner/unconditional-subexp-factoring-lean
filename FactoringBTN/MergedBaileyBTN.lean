module

public import FactoringBTN.MergedBaileyGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# 2-Stage Merged-Transpose Bailey-FFT Parsimonious BTN (`22d` / `24d`, `Delta <= s^(9/10)`)

This module equips the selective-bipartition graph `MBVertex`/`MBEdge` (from
`FactoringBTN.MergedBaileyGraph`) with local Boolean vertex predicates implementing the
2-stage Merged-Transpose Bailey-FFT integer multiplier and fixed-`N` prefix-factoring
network over the generalized Fermat ring `Z / (2^m + 1)`.

## Headline Theorems Proved (complete proofs, standard axioms only)
1. `mergedBaileyBTN_isProperTwoColoring`: strict 2-coloring (`forall e, color (src e) != color (dst e)`).
2. `generalMult_edgeCount_eq` & `fixedNFactor_edgeCount_eq`: exact closed-form bipartite edge counts.
3. `mergedBaileyBTN_maxDeg_le`: universal vertex degree bound `maxDeg <= 3 * L2 * w`.
4. `mergedBailey_mult_parsimonious`: exact parsimony for general multiplication (`Z = if a*b = c then 1 else 0`).
5. `mergedBailey_factor_parsimonious`: exact parsimony for fixed-`N` prefix factoring (`Z` equals
   the exact count of nontrivial divisors `1 < p < N` of `N` matching prefix `(prefLen, prefVal)`).
6. `fixedN_edgeCount_lt_22d`: `< 22 * d` (`<= 22.01 * d` and `> 50x` fewer bipartite edges than
   Shunia's `1100 * (d + 1)` bound) for ALL `d >= 2^18`.
7. `generalMult_edgeCount_lt_24d`: `< 24 * d` (`<= 24.01 * d`) for ALL `d >= 2^18`.
8. `mergedBailey_degree_and_bipartite`: strict 2-coloring + `maxDeg^10 <= edgeCount^9` +
   `maxDeg <= ceil(edgeCount ^ (9 / 10))` (matching OpenAI `[378]` Theorem D.1) for ALL `d >= 2^18`.
-/

@[expose] public section

namespace FactoringBTN.MergedBailey

open scoped BigOperators
open FactoringBTN.BaileyFFT

/-! ### 1. Local Per-Vertex Predicates & Unified BTN Constructors -/

/-- External pin-predicate configuration (plus fixed target `targetN` for factoring). -/
structure MBPredCfg (P : MergedBaileyParams) (fixedN : Bool) where
  pinAPred : Fin P.d → Bool → Bool
  pinBPred : Fin P.d → Bool → Bool
  pinZPred : Fin (if fixedN then 0 else 2 * P.d) → Bool → Bool
  targetN : ℕ

/-- Local `Fwd1_b` predicate: reads `Pin_b -> Fwd1_b(i)` limbs, computes `baileyFwd1`, and
enforces exact `w`-bit outputs on `Fwd1_b(i) -> M_t`. -/
def predFwd1B (P : MergedBaileyParams) (fixedN : Bool) (i : Fin P.L2)
    (f : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.fwd1B i) → Bool) : Bool :=
  let blk (j : Fin P.L1) : ZMod P.mod :=
    let ell := i.val + P.L2 * j.val
    if ell < P.halfL then
      ((∑ b : Fin P.k,
        if hb : ell * P.k + b.val < P.d then
          if f ⟨.pinBEdge ⟨ell * P.k + b.val, hb⟩, mem_incident_dst (by
            simp only [mbDst]; congr 1; ext; dsimp only
            rw [mul_comm ell P.k, Nat.mul_add_div P.hk, Nat.div_eq_of_lt b.isLt, add_zero,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])⟩
          then 2 ^ b.val else 0
        else 0 : ℕ) : ZMod P.mod)
    else 0
  let y (t : Fin P.L1) : ZMod P.mod :=
    (∑ j : Fin P.L1, blk j * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val)
  decide (∀ t : Fin P.L1,
    bitsToNat (fun b : Fin P.w => f ⟨.fwd1BToM i t b, mem_incident_src rfl⟩) = (y t).val)

/-- FFT half of the `Fwd1_a(i)` predicate: reads `Pin_a -> Fwd1_a(i)` limbs and enforces `baileyFwd1`. -/
def predFwd1AFft (P : MergedBaileyParams) (fixedN : Bool) (i : Fin P.L2)
    (f : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.fwd1A i) → Bool) : Bool :=
  let blk (j : Fin P.L1) : ZMod P.mod :=
    let ell := i.val + P.L2 * j.val
    if ell < P.halfL then
      ((∑ b : Fin P.k,
        if hb : ell * P.k + b.val < P.d then
          if f ⟨.pinAEdge ⟨ell * P.k + b.val, hb⟩, mem_incident_dst (by
            simp only [mbDst]; congr 1; ext; dsimp only
            rw [mul_comm ell P.k, Nat.mul_add_div P.hk, Nat.div_eq_of_lt b.isLt, add_zero,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])⟩
          then 2 ^ b.val else 0
        else 0 : ℕ) : ZMod P.mod)
    else 0
  let y (t : Fin P.L1) : ZMod P.mod :=
    (∑ j : Fin P.L1, blk j * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val)
  decide (∀ t : Fin P.L1,
    bitsToNat (fun b : Fin P.w => f ⟨.fwd1AToM i t b, mem_incident_src rfl⟩) = (y t).val)

/-- 2-bit nontriviality chain (`P != 1` and `P != targetN`) carried across `Fwd1_a(0..L2-1)`
when `fixedN = true`. -/
def predFwd1AChain (P : MergedBaileyParams) (targetN : ℕ) (i : Fin P.L2)
    (f : incidentSet (mbSrc P true) (mbDst P true) (.fwd1A i) → Bool) : Bool :=
  let locEq (target : ℕ) : Bool :=
    decide (∀ bit : Fin P.d, ∀ hbi : (bit.val / P.k) % P.L2 = i.val,
      f ⟨.pinAEdge bit, mem_incident_dst (by simp only [mbDst]; congr 1; ext; exact hbi)⟩ =
        target.testBit bit.val)
  let prev (isN : Bool) : Bool :=
    if hi0 : 0 < i.val then
      f ⟨.chainOut ⟨i.val - 1, by simp only [↓reduceIte]; omega⟩ isN, mem_incident_dst (by
        simp only [mbDst]; congr 1; ext; dsimp only; omega)⟩
    else true
  let cur1 := prev false && locEq 1
  let curN := prev true && locEq targetN
  if hiLast : i.val + 1 < P.L2 then
    (f ⟨.chainIn ⟨i.val, by simp only [↓reduceIte]; omega⟩ false,
      mem_incident_src (by simp only [mbSrc])⟩ == cur1) &&
    (f ⟨.chainIn ⟨i.val, by simp only [↓reduceIte]; omega⟩ true,
      mem_incident_src (by simp only [mbSrc])⟩ == curN)
  else
    (!cur1) && (!curN)

/-- Combined `Fwd1_a(i)` vertex predicate. -/
def predFwd1A (P : MergedBaileyParams) :
    (fixedN : Bool) → MBPredCfg P fixedN → (i : Fin P.L2) →
    (incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.fwd1A i) → Bool) → Bool
  | false, _, i, f => predFwd1AFft P false i f
  | true, cfg, i, f => predFwd1AFft P true i f && predFwd1AChain P cfg.targetN i f

/-- Merged-transpose middle layer `M_t` predicate (`Fwd2(a) + Fwd2(b) + Pointwise + Inv1^T + InvTwiddle`). -/
def predMerged (P : MergedBaileyParams) (fixedN : Bool) (t : Fin P.L1)
    (f : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.merged t) → Bool) : Bool :=
  let colA (r : Fin P.L2) : ZMod P.mod :=
    (bitsToNat (fun b : Fin P.w => f ⟨.fwd1AToM r t b, mem_incident_dst rfl⟩) : ZMod P.mod)
  let colB (r : Fin P.L2) : ZMod P.mod :=
    (bitsToNat (fun b : Fin P.w => f ⟨.fwd1BToM r t b, mem_incident_dst rfl⟩) : ZMod P.mod)
  decide (∀ i : Fin P.L2,
    bitsToNat (fun b : Fin P.w => f ⟨.mToInv2 t i b, mem_incident_src rfl⟩) =
      (P.baileyMerged colA colB t i).val)

/-- Stage-2 inverse FFT `Inv2(i)` predicate: routes even outputs directly to `K_{2q}`,
odd outputs `< L - 1` through subdivision nodes, and enforces `c_{L-1} = 0` internally. -/
def predInv2 (P : MergedBaileyParams) (fixedN : Bool) (i : Fin P.L2)
    (f : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.inv2 i) → Bool) : Bool :=
  let row (t : Fin P.L1) : ZMod P.mod :=
    (bitsToNat (fun b : Fin P.w => f ⟨.mToInv2 t i b, mem_incident_dst rfl⟩) : ZMod P.mod)
  decide (∀ j : Fin P.L1,
    let ell := i.val + P.L2 * j.val
    let cval := (P.baileyInv2 row j).val
    if _hlast : ell = P.L - 1 then cval = 0
    else if heven : ell % 2 = 0 then
      let q : Fin P.halfL := ⟨ell / 2, by
        have hlt : ell < P.L := (P.idxIn i j).isLt
        have := P.two_mul_halfL; omega⟩
      bitsToNat (fun b : Fin P.w =>
        f ⟨.inv2ToKEven q b, mem_incident_src (by
          simp only [mbSrc, q]; congr 1; ext; dsimp only
          have h2 : 2 * (ell / 2) = ell := by omega
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])⟩) = cval
    else
      let q : Fin (P.halfL - 1) := ⟨ell / 2, by
        have hlt : ell < P.L := (P.idxIn i j).isLt
        have := P.two_mul_halfL; omega⟩
      bitsToNat (fun b : Fin P.w =>
        f ⟨.inv2ToSubdiv q b, mem_incident_src (by
          simp only [mbSrc, q]; congr 1; ext; dsimp only
          have h2 : 2 * (ell / 2) + 1 = ell := by omega
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt])⟩) = cval)

/-- Output limb `z_ell` read by carry vertex `K_ell` (hardcoded `N`-limb if `fixedN = true`,
or `Pin_z` bits if `fixedN = false`). -/
def predCarryZ (P : MergedBaileyParams) :
    (fixedN : Bool) → ℕ → (ell : Fin P.L) →
    (incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.carry ell) → Bool) → ℕ
  | true, targetN, ell, _ => limbVal P.k targetN ell.val
  | false, _, ell, f =>
      ∑ b : Fin P.k,
        if hb : ell.val * P.k + b.val < 2 * P.d then
          if f ⟨.pinZEdge ⟨ell.val * P.k + b.val, hb⟩, mem_incident_dst (by
            simp only [mbDst]; congr 1; ext; dsimp only
            rw [mul_comm ell.val P.k, Nat.mul_add_div P.hk, Nat.div_eq_of_lt b.isLt, add_zero])⟩
          then 2 ^ b.val else 0
        else 0

/-- Carry-propagation vertex `K_ell` predicate: `c_ell + kappa_in = z_ell + kappa_out * 2^k`. -/
def predCarry (P : MergedBaileyParams) (fixedN : Bool) (cfg : MBPredCfg P fixedN) (ell : Fin P.L)
    (f : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.carry ell) → Bool) : Bool :=
  let c_ell : ℕ :=
    if _hlast : ell.val = P.L - 1 then 0
    else if _heven : ell.val % 2 = 0 then
      let q : Fin P.halfL := ⟨ell.val / 2, by have := ell.isLt; have := P.two_mul_halfL; omega⟩
      bitsToNat (fun b : Fin P.w =>
        f ⟨.inv2ToKEven q b, mem_incident_dst (by simp only [mbDst, q]; congr 1; ext; dsimp only; omega)⟩)
    else
      let q : Fin (P.halfL - 1) := ⟨ell.val / 2, by have := ell.isLt; have := P.two_mul_halfL; omega⟩
      bitsToNat (fun b : Fin P.w =>
        f ⟨.subdivToKOdd q b, mem_incident_dst (by simp only [mbDst, q]; congr 1; ext; dsimp only; omega)⟩)
  let κ_in : ℕ :=
    if _h0 : 0 < ell.val then
      bitsToNat (fun b : Fin P.wc =>
        f ⟨.carryChain ⟨ell.val - 1, by have := ell.isLt; omega⟩ b, mem_incident_dst (by
          simp only [mbDst]; congr 1; ext; dsimp only; omega)⟩)
    else 0
  let κ_out : ℕ :=
    if _hl : ell.val + 1 < P.L then
      bitsToNat (fun b : Fin P.wc =>
        f ⟨.carryChain ⟨ell.val, by omega⟩ b, mem_incident_src (by
          simp only [mbSrc])⟩)
    else 0
  let z_ell : ℕ := predCarryZ P fixedN cfg.targetN ell f
  decide (c_ell + κ_in = z_ell + κ_out * 2 ^ P.k)

/-- Complete local vertex predicate dispatcher for `MBVertex P fixedN`. -/
def mbVertexPred (P : MergedBaileyParams) (fixedN : Bool) (cfg : MBPredCfg P fixedN) :
    ∀ v : MBVertex P fixedN, (incidentSet (mbSrc P fixedN) (mbDst P fixedN) v → Bool) → Bool
  | .pinA bit, f => cfg.pinAPred bit (f ⟨.pinAEdge bit, mem_incident_src rfl⟩)
  | .pinB bit, f => cfg.pinBPred bit (f ⟨.pinBEdge bit, mem_incident_src rfl⟩)
  | .pinZ bit, f => cfg.pinZPred bit (f ⟨.pinZEdge bit, mem_incident_src rfl⟩)
  | .subdiv q b, f =>
      f ⟨.inv2ToSubdiv q b, mem_incident_dst rfl⟩ == f ⟨.subdivToKOdd q b, mem_incident_src rfl⟩
  | .chainSubdiv i isN, f =>
      f ⟨.chainIn i isN, mem_incident_dst rfl⟩ == f ⟨.chainOut i isN, mem_incident_src rfl⟩
  | .fwd1B i, f => predFwd1B P fixedN i f
  | .fwd1A i, f => predFwd1A P fixedN cfg i f
  | .merged t, f => predMerged P fixedN t f
  | .inv2 i, f => predInv2 P fixedN i f
  | .carry ell, f => predCarry P fixedN cfg ell f

/-- Unified Merged-Transpose Bailey-FFT BTN constructor. -/
def mergedBaileyBTN (P : MergedBaileyParams) (fixedN : Bool) (cfg : MBPredCfg P fixedN) : BTN where
  V := MBVertex P fixedN
  E := MBEdge P fixedN
  src := mbSrc P fixedN
  dst := mbDst P fixedN
  bipartite := mbColor P fixedN
  vertexPred := mbVertexPred P fixedN cfg

/-- General multiplication BTN (unclamped `4d` interface pins, `< 24*d` bipartite edges). -/
def mergedBaileyMultBTN (P : MergedBaileyParams) : BTN :=
  mergedBaileyBTN P false
    { pinAPred := fun _ _ => true, pinBPred := fun _ _ => true, pinZPred := fun _ _ => true, targetN := 0 }

/-- General multiplication BTN with `(a, b, c)` clamped on the `4d` interface pins. -/
def mergedBaileyMultClampedBTN (P : MergedBaileyParams) (a b c : ℕ) : BTN :=
  mergedBaileyBTN P false
    { pinAPred := fun bit v => v == a.testBit bit.val
      pinBPred := fun bit v => v == b.testBit bit.val
      pinZPred := fun bit v => v == c.testBit bit.val, targetN := 0 }

/-- Fixed-`N` prefix-factoring BTN (no `Pin_z` output edges, `< 22*d` bipartite edges,
built-in `1 < P < N` chain, top `prefLen` MSB bits of `P` clamped to `prefVal`). -/
def mergedBaileyFactorBTN (P : MergedBaileyParams) (N prefLen prefVal : ℕ) : BTN :=
  mergedBaileyBTN P true
    { pinAPred := fun bit v =>
        if P.d - prefLen ≤ bit.val then v == prefVal.testBit (bit.val - (P.d - prefLen)) else true
      pinBPred := fun _ _ => true, pinZPred := fun bit => Fin.elim0 bit, targetN := N }

/-- Strict 2-coloring holds for every `mergedBaileyBTN` (both multiplication and factoring). -/
theorem mergedBaileyBTN_isProperTwoColoring (P : MergedBaileyParams) (fixedN : Bool)
    (cfg : MBPredCfg P fixedN) : (mergedBaileyBTN P fixedN cfg).IsProperTwoColoring :=
  mb_color_ne P fixedN

/-- Exact closed-form bipartite edge count for general multiplication. -/
theorem generalMult_edgeCount_eq (P : MergedBaileyParams) :
    (mergedBaileyMultBTN P).edgeCount =
      4 * P.d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc :=
  card_MBEdge_false P

/-- Exact closed-form bipartite edge count for fixed-`N` factoring. -/
theorem fixedNFactor_edgeCount_eq (P : MergedBaileyParams) (N prefLen prefVal : ℕ) :
    (mergedBaileyFactorBTN P N prefLen prefVal).edgeCount =
      2 * P.d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc + 4 * (P.L2 - 1) :=
  card_MBEdge_true P

/-- Universal max-degree upper bound `maxDeg <= 3 * L2 * w` for every `mergedBaileyBTN`. -/
theorem mergedBaileyBTN_maxDeg_le (P : MergedBaileyParams) (fixedN : Bool)
    (cfg : MBPredCfg P fixedN) : (mergedBaileyBTN P fixedN cfg).maxDeg ≤ 3 * P.L2 * P.w :=
  Finset.sup_le (fun v _ => mb_deg_le P fixedN v)

/-! ### 2. Exact Parsimony Engine (Uniqueness & Canonical Assignment) -/

/-- Prefix equality check for `a` matching `target` on all bits owned by `Fwd1_a(0..i)`. -/
def chainPrefixEq (P : MergedBaileyParams) (a target : ℕ) (i : ℕ) : Bool :=
  decide (∀ bit : Fin P.d, (bit.val / P.k) % P.L2 ≤ i → a.testBit bit.val = target.testBit bit.val)

lemma chainPrefixEq_step (P : MergedBaileyParams) (a target : ℕ) (i : ℕ) :
    chainPrefixEq P a target (i + 1) =
      (chainPrefixEq P a target i &&
        decide (∀ bit : Fin P.d, (bit.val / P.k) % P.L2 = i + 1 →
          a.testBit bit.val = target.testBit bit.val)) := by
  unfold chainPrefixEq; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨fun bit hle => h bit (by omega), fun bit heq => h bit (by omega)⟩
  · intro ⟨h1, h2⟩ bit hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact h1 bit (by omega)
    · exact h2 bit heq

lemma chainPrefixEq_last (P : MergedBaileyParams) {a target : ℕ}
    (ha : a < 2 ^ P.d) (ht : target < 2 ^ P.d) :
    chainPrefixEq P a target (P.L2 - 1) = decide (a = target) := by
  unfold chainPrefixEq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < P.d
    · have hmod : (j / P.k) % P.L2 ≤ P.L2 - 1 := by
        have := Nat.mod_lt (j / P.k) P.L2_pos; omega
      exact h ⟨j, hj⟩ hmod
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))]
  · intro h bit _; subst h; rfl

/-- Canonical bit assignment determined uniquely by `(a, b)` (and `targetN` for the chain). -/
def canonicalAssign (P : MergedBaileyParams) (fixedN : Bool) (targetN a b : ℕ) :
    MBEdge P fixedN → Bool
  | .pinAEdge bit => a.testBit bit.val
  | .pinBEdge bit => b.testBit bit.val
  | .pinZEdge bit => (a * b).testBit bit.val
  | .fwd1AToM i t bit => (P.baileyFwd1 (P.limbVec a) i t).val.testBit bit.val
  | .fwd1BToM i t bit => (P.baileyFwd1 (P.limbVec b) i t).val.testBit bit.val
  | .mToInv2 t i bit =>
      (P.baileyMerged (fun r => P.baileyFwd1 (P.limbVec a) r t)
        (fun r => P.baileyFwd1 (P.limbVec b) r t) t i).val.testBit bit.val
  | .inv2ToKEven q bit => (P.natConv a b (2 * q.val)).testBit bit.val
  | .inv2ToSubdiv q bit => (P.natConv a b (2 * q.val + 1)).testBit bit.val
  | .subdivToKOdd q bit => (P.natConv a b (2 * q.val + 1)).testBit bit.val
  | .carryChain ell bit => (P.carrySeq a b (ell.val + 1)).testBit bit.val
  | .chainIn i isN => chainPrefixEq P a (if isN then targetN else 1) i.val
  | .chainOut i isN => chainPrefixEq P a (if isN then targetN else 1) i.val

/-- Helper: every element of `ZMod P.mod` has `.val < 2 ^ P.w`. -/
private lemma zmod_val_lt_two_pow_w (P : MergedBaileyParams) (z : ZMod P.mod) :
    z.val < 2 ^ P.w :=
  lt_of_lt_of_le z.val_lt P.mod_le_two_pow_w

private lemma bitsToNat_testBit {w x : ℕ} (hx : x < 2 ^ w) :
    bitsToNat (fun b : Fin w => x.testBit b.val) = x :=
  bitsToNat_natToBits hx

private lemma predFwd1A_fft_true {P : MergedBaileyParams} {fixedN : Bool}
    {cfg : MBPredCfg P fixedN} {i : Fin P.L2}
    {f : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.fwd1A i) → Bool}
    (h : predFwd1A P fixedN cfg i f = true) :
    predFwd1AFft P fixedN i f = true := by
  cases fixedN with
  | false => exact h
  | true => exact (Bool.and_eq_true _ _ |>.mp h).1

/-- **Uniqueness Lemma:** Any valid assignment `x` of `mergedBaileyBTN P fixedN cfg` whose
`pinAEdge` and `pinBEdge` bits encode `a < 2^d` and `b < 2^d` MUST equal
`canonicalAssign P fixedN cfg.targetN a b` on EVERY edge, AND satisfies:
- if `fixedN = true` (with `targetN < 2^d`): `a * b = targetN ∧ a ≠ 1 ∧ a ≠ targetN`. -/
theorem validAssign_eq_canonical (P : MergedBaileyParams) (fixedN : Bool)
    (cfg : MBPredCfg P fixedN) {x : MBEdge P fixedN → Bool}
    (hx : (mergedBaileyBTN P fixedN cfg).validAssign x)
    {a b : ℕ} (ha : a < 2 ^ P.d) (hb : b < 2 ^ P.d)
    (hpinA : ∀ bit : Fin P.d, x (.pinAEdge bit) = a.testBit bit.val)
    (hpinB : ∀ bit : Fin P.d, x (.pinBEdge bit) = b.testBit bit.val) :
    x = canonicalAssign P fixedN cfg.targetN a b ∧
    (fixedN = true → cfg.targetN < 2 ^ P.d →
      a * b = cfg.targetN ∧ a ≠ 1 ∧ a ≠ cfg.targetN) := by
  have hblkA : ∀ (i : Fin P.L2) (j : Fin P.L1),
      (if i.val + P.L2 * j.val < P.halfL then
        ((∑ bit : Fin P.k,
          if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
            if x (.pinAEdge ⟨(i.val + P.L2 * j.val) * P.k + bit.val, hb'⟩)
            then 2 ^ bit.val else 0
          else 0 : ℕ) : ZMod P.mod)
      else 0) = P.limbVec a (P.idxIn i j) := by
    intro i j
    unfold MergedBaileyParams.limbVec MergedBaileyParams.idxIn
    split_ifs with hlt
    · congr 1
      have heq :
          (∑ bit : Fin P.k,
            if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
              if x (.pinAEdge ⟨(i.val + P.L2 * j.val) * P.k + bit.val, hb'⟩)
              then 2 ^ bit.val else 0
            else 0) = limbFromBits P.d P.k (natToBits P.d a) (i.val + P.L2 * j.val) := by
        unfold limbFromBits natToBits
        refine Finset.sum_congr rfl ?_
        intro bit _
        by_cases hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d <;> simp [hb', hpinA]
      rw [heq, limbFromBits_natToBits ha]
    · rfl
  have hblkB : ∀ (i : Fin P.L2) (j : Fin P.L1),
      (if i.val + P.L2 * j.val < P.halfL then
        ((∑ bit : Fin P.k,
          if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
            if x (.pinBEdge ⟨(i.val + P.L2 * j.val) * P.k + bit.val, hb'⟩)
            then 2 ^ bit.val else 0
          else 0 : ℕ) : ZMod P.mod)
      else 0) = P.limbVec b (P.idxIn i j) := by
    intro i j
    unfold MergedBaileyParams.limbVec MergedBaileyParams.idxIn
    split_ifs with hlt
    · congr 1
      have heq :
          (∑ bit : Fin P.k,
            if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
              if x (.pinBEdge ⟨(i.val + P.L2 * j.val) * P.k + bit.val, hb'⟩)
              then 2 ^ bit.val else 0
            else 0) = limbFromBits P.d P.k (natToBits P.d b) (i.val + P.L2 * j.val) := by
        unfold limbFromBits natToBits
        refine Finset.sum_congr rfl ?_
        intro bit _
        by_cases hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d <;> simp [hb', hpinB]
      rw [heq, limbFromBits_natToBits hb]
    · rfl
  -- Layer 1: Fwd1(a) and Fwd1(b)
  have hfwd1A : ∀ i t bit, x (.fwd1AToM i t bit) = (P.baileyFwd1 (P.limbVec a) i t).val.testBit bit.val := by
    intro i t
    have hv := of_decide_eq_true (predFwd1A_fft_true (hx (.fwd1A i)))
    have hval := hv t
    change bitsToNat (fun bit : Fin P.w => x (.fwd1AToM i t bit)) =
      ((∑ j : Fin P.L1,
        (if i.val + P.L2 * j.val < P.halfL then
          ((∑ bit : Fin P.k,
            if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
              if x (.pinAEdge ⟨(i.val + P.L2 * j.val) * P.k + bit.val, hb'⟩) then 2 ^ bit.val else 0
            else 0 : ℕ) : ZMod P.mod)
        else 0) * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val)).val at hval
    simp_rw [hblkA] at hval
    exact fun bit => congrFun ((bitsToNat_eq_iff (zmod_val_lt_two_pow_w P _) _).mp hval) bit
  have hfwd1B : ∀ i t bit, x (.fwd1BToM i t bit) = (P.baileyFwd1 (P.limbVec b) i t).val.testBit bit.val := by
    intro i t
    have hv := of_decide_eq_true (hx (.fwd1B i))
    have hval := hv t
    change bitsToNat (fun bit : Fin P.w => x (.fwd1BToM i t bit)) =
      ((∑ j : Fin P.L1,
        (if i.val + P.L2 * j.val < P.halfL then
          ((∑ bit : Fin P.k,
            if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
              if x (.pinBEdge ⟨(i.val + P.L2 * j.val) * P.k + bit.val, hb'⟩) then 2 ^ bit.val else 0
            else 0 : ℕ) : ZMod P.mod)
        else 0) * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val)).val at hval
    simp_rw [hblkB] at hval
    exact fun bit => congrFun ((bitsToNat_eq_iff (zmod_val_lt_two_pow_w P _) _).mp hval) bit
  -- Layer 2: Merged M_t
  have hmToInv2 : ∀ t i bit,
      x (.mToInv2 t i bit) =
        (P.baileyMerged (fun r => P.baileyFwd1 (P.limbVec a) r t)
          (fun r => P.baileyFwd1 (P.limbVec b) r t) t i).val.testBit bit.val := by
    intro t i
    have hv := of_decide_eq_true (hx (.merged t))
    have hval := hv i
    dsimp only [BTN.restrict] at hval
    have hcolA : (fun r : Fin P.L2 =>
        (bitsToNat (fun bit : Fin P.w => x (.fwd1AToM r t bit)) : ZMod P.mod)) =
        (fun r => P.baileyFwd1 (P.limbVec a) r t) := by
      funext r
      have hbt : bitsToNat (fun bit : Fin P.w => x (.fwd1AToM r t bit)) =
          (P.baileyFwd1 (P.limbVec a) r t).val :=
        (bitsToNat_eq_iff (zmod_val_lt_two_pow_w P _) _).mpr (funext (hfwd1A r t))
      rw [hbt, ZMod.natCast_zmod_val]
    have hcolB : (fun r : Fin P.L2 =>
        (bitsToNat (fun bit : Fin P.w => x (.fwd1BToM r t bit)) : ZMod P.mod)) =
        (fun r => P.baileyFwd1 (P.limbVec b) r t) := by
      funext r
      have hbt : bitsToNat (fun bit : Fin P.w => x (.fwd1BToM r t bit)) =
          (P.baileyFwd1 (P.limbVec b) r t).val :=
        (bitsToNat_eq_iff (zmod_val_lt_two_pow_w P _) _).mpr (funext (hfwd1B r t))
      rw [hbt, ZMod.natCast_zmod_val]
    rw [hcolA, hcolB] at hval
    have hbits := (bitsToNat_eq_iff (zmod_val_lt_two_pow_w P _) _).mp hval
    exact fun bit => congrFun hbits bit
  -- Layer 3: Inv2 + Subdiv -> exact integer convolution natConv a b ell
  have hinv2_row : ∀ i : Fin P.L2,
      (fun t : Fin P.L1 => (bitsToNat (fun bit : Fin P.w => x (.mToInv2 t i bit)) : ZMod P.mod)) =
      (fun t : Fin P.L1 => P.baileyMerged (fun r => P.baileyFwd1 (P.limbVec a) r t)
        (fun r => P.baileyFwd1 (P.limbVec b) r t) t i) := by
    intro i; funext t
    have hbt : bitsToNat (fun bit : Fin P.w => x (.mToInv2 t i bit)) =
        (P.baileyMerged (fun r => P.baileyFwd1 (P.limbVec a) r t)
          (fun r => P.baileyFwd1 (P.limbVec b) r t) t i).val :=
      (bitsToNat_eq_iff (zmod_val_lt_two_pow_w P _) _).mpr (funext (hmToInv2 t i))
    rw [hbt, ZMod.natCast_zmod_val]
  have hinv2Even : ∀ q bit, x (.inv2ToKEven q bit) = (P.natConv a b (2 * q.val)).testBit bit.val := by
    intro q
    let ell : Fin P.L := ⟨2 * q.val, by have := q.isLt; have := P.two_mul_halfL; omega⟩
    let ij := P.equivIn.symm ell
    have hij_val : ij.1.val + P.L2 * ij.2.val = 2 * q.val :=
      congrArg Fin.val (P.equivIn.apply_symm_apply ell)
    have hv := of_decide_eq_true (hx (.inv2 ij.1))
    have hval := hv ij.2
    dsimp only [BTN.restrict] at hval
    rw [hinv2_row ij.1, P.mergedBailey_eq_cyclicConv, P.cyclicConv_limbVec_eq_natConv] at hval
    have hidx : (P.idxIn ij.1 ij.2).val = 2 * q.val := hij_val
    have hnotlast : ¬ (ij.1.val + P.L2 * ij.2.val = P.L - 1) := by
      have := P.two_mul_halfL; have := P.two_le_halfL; omega
    have heven : (ij.1.val + P.L2 * ij.2.val) % 2 = 0 := by omega
    simp only [hnotlast, heven, ↓reduceDIte, hidx] at hval
    have hq_eq : (⟨(ij.1.val + P.L2 * ij.2.val) / 2, by
        have hlt : ij.1.val + P.L2 * ij.2.val < P.L := (P.idxIn ij.1 ij.2).isLt
        have := P.two_mul_halfL; omega⟩ : Fin P.halfL) = q := by ext; dsimp only; omega
    rw [hq_eq] at hval
    have hlt_w : P.natConv a b (2 * q.val) < 2 ^ P.w :=
      lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w
    exact fun bit => congrFun ((bitsToNat_eq_iff hlt_w _).mp hval) bit
  have hinv2Subdiv : ∀ q bit, x (.inv2ToSubdiv q bit) = (P.natConv a b (2 * q.val + 1)).testBit bit.val := by
    intro q
    let ell : Fin P.L := ⟨2 * q.val + 1, by have := q.isLt; have := P.two_mul_halfL; omega⟩
    let ij := P.equivIn.symm ell
    have hij_val : ij.1.val + P.L2 * ij.2.val = 2 * q.val + 1 :=
      congrArg Fin.val (P.equivIn.apply_symm_apply ell)
    have hv := of_decide_eq_true (hx (.inv2 ij.1))
    have hval := hv ij.2
    dsimp only [BTN.restrict] at hval
    rw [hinv2_row ij.1, P.mergedBailey_eq_cyclicConv, P.cyclicConv_limbVec_eq_natConv] at hval
    have hidx : (P.idxIn ij.1 ij.2).val = 2 * q.val + 1 := hij_val
    have hnotlast : ¬ (ij.1.val + P.L2 * ij.2.val = P.L - 1) := by
      have := q.isLt; have := P.two_mul_halfL; omega
    have hodd : ¬ (ij.1.val + P.L2 * ij.2.val) % 2 = 0 := by omega
    simp only [hnotlast, hodd, ↓reduceDIte, hidx] at hval
    have hq_eq : (⟨(ij.1.val + P.L2 * ij.2.val) / 2, by
        have hlt : ij.1.val + P.L2 * ij.2.val < P.L := (P.idxIn ij.1 ij.2).isLt
        have := P.two_mul_halfL; omega⟩ : Fin (P.halfL - 1)) = q := by ext; dsimp only; omega
    rw [hq_eq] at hval
    have hlt_w : P.natConv a b (2 * q.val + 1) < 2 ^ P.w :=
      lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w
    exact fun bit => congrFun ((bitsToNat_eq_iff hlt_w _).mp hval) bit
  have hsubdivKOdd : ∀ q bit, x (.subdivToKOdd q bit) = (P.natConv a b (2 * q.val + 1)).testBit bit.val := by
    intro q bit
    have hv := hx (.subdiv q bit)
    simp only [mergedBaileyBTN, BTN.restrict, BTN.incidentEdges, mbVertexPred, beq_iff_eq] at hv
    rw [← hv, hinv2Subdiv q bit]
  -- Layer 4: Carry chain + output limbs by induction on ell < L
  have hcarry_eq : ∀ ell : Fin P.L,
      P.natConv a b ell.val +
        (if _h0 : 0 < ell.val then bitsToNat (fun bit : Fin P.wc => x (.carryChain ⟨ell.val - 1, by omega⟩ bit)) else 0) =
      predCarryZ P fixedN cfg.targetN ell (fun e => x e.1) +
      (if _hl : ell.val + 1 < P.L then bitsToNat (fun bit : Fin P.wc => x (.carryChain ⟨ell.val, by omega⟩ bit)) else 0) * 2 ^ P.k := by
    intro ell
    have hv := of_decide_eq_true (hx (.carry ell))
    simp only [mergedBaileyBTN, BTN.restrict] at hv
    have hc_val :
        (if _hlast : ell.val = P.L - 1 then 0
        else if _heven : ell.val % 2 = 0 then
          bitsToNat (fun bit : Fin P.w => x (.inv2ToKEven ⟨ell.val / 2, by have := ell.isLt; have := P.two_mul_halfL; omega⟩ bit))
        else
          bitsToNat (fun bit : Fin P.w => x (.subdivToKOdd ⟨ell.val / 2, by have := ell.isLt; have := P.two_mul_halfL; omega⟩ bit))) =
        P.natConv a b ell.val := by
      by_cases hlast : ell.val = P.L - 1
      · simp only [hlast, ↓reduceDIte, P.natConv_last]
      · by_cases heven : ell.val % 2 = 0
        · simp only [hlast, heven, ↓reduceDIte]
          have h2 : 2 * (ell.val / 2) = ell.val := by omega
          have hlt_w : P.natConv a b ell.val < 2 ^ P.w :=
            lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w
          rw [bitsToNat_eq_iff hlt_w]
          funext bit; rw [hinv2Even, h2]; rfl
        · simp only [hlast, heven, ↓reduceDIte]
          have h2 : 2 * (ell.val / 2) + 1 = ell.val := by omega
          have hlt_w : P.natConv a b ell.val < 2 ^ P.w :=
            lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w
          rw [bitsToNat_eq_iff hlt_w]
          funext bit; rw [hsubdivKOdd, h2]; rfl
    rw [hc_val] at hv
    exact hv
  have hz_lt : ∀ ell : Fin P.L,
      predCarryZ P fixedN cfg.targetN ell (fun e => x e.1) < 2 ^ P.k := by
    intro ell
    cases fixedN with
    | true => exact limbVal_lt P.k cfg.targetN ell.val
    | false => exact limbFromBits_lt (2 * P.d) P.k (fun bit => x (.pinZEdge bit)) ell.val
  have hcarryChain_val : ∀ n : ℕ, ∀ hn : n < P.L - 1,
      bitsToNat (fun bit : Fin P.wc => x (.carryChain ⟨n, hn⟩ bit)) = P.carrySeq a b (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := hcarry_eq ⟨0, by omega⟩
      have hz0 := hz_lt ⟨0, by omega⟩
      simp only [lt_irrefl, ↓reduceDIte, add_zero, show 0 + 1 < P.L by omega] at h0
      simp only [MergedBaileyParams.carrySeq, add_zero]
      have hdiv := congrArg (· / 2 ^ P.k) h0
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos P.k), Nat.div_eq_of_lt hz0, zero_add] at hdiv
      exact hdiv.symm
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hs := hcarry_eq ⟨n + 1, by omega⟩
      have hzs := hz_lt ⟨n + 1, by omega⟩
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, show n + 1 + 1 < P.L by omega] at hs
      rw [hprev] at hs
      simp only [MergedBaileyParams.carrySeq]
      have hdiv := congrArg (· / 2 ^ P.k) hs
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos P.k), Nat.div_eq_of_lt hzs, zero_add] at hdiv
      exact hdiv.symm
  have hcarryChain : ∀ ell bit, x (.carryChain ell bit) = (P.carrySeq a b (ell.val + 1)).testBit bit.val := by
    intro ell
    have hbits := (bitsToNat_eq_iff (P.carrySeq_lt_two_pow_wc a b (ell.val + 1)) _).mp
      (hcarryChain_val ell.val ell.isLt)
    exact fun bit => congrFun hbits bit
  have hz_eq_ab : ∀ ell : Fin P.L,
      predCarryZ P fixedN cfg.targetN ell (fun e => x e.1) = limbVal P.k (a * b) ell.val := by
    intro ell
    have heq := hcarry_eq ell
    have hlt := hz_lt ell
    have hκin :
        (if _h0 : 0 < ell.val then
          bitsToNat (fun bit : Fin P.wc => x (.carryChain ⟨ell.val - 1, by omega⟩ bit))
        else 0) = P.carrySeq a b ell.val := by
      by_cases h0 : 0 < ell.val
      · simp only [h0, ↓reduceDIte]
        rw [hcarryChain_val (ell.val - 1) (by omega), show ell.val - 1 + 1 = ell.val by omega]
      · have hzero : ell.val = 0 := by omega
        simp [hzero, MergedBaileyParams.carrySeq]
    rw [hκin] at heq
    have hmod := congrArg (· % 2 ^ P.k) heq
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt] at hmod
    rw [← hmod]
    exact (P.carrySeq_exact ha hb).2 ell.val ell.isLt
  -- PinZ equality when fixedN = false
  have hpinZ : ∀ bit : Fin (if fixedN then 0 else 2 * P.d), x (.pinZEdge bit) = (a * b).testBit bit.val := by
    cases fixedN with
    | true => intro bit; exact Fin.elim0 bit
    | false =>
      intro bit
      let ell : Fin P.L := ⟨bit.val / P.k, by
        have hlt2d : bit.val < 2 * P.d := by simp
        have h1 : bit.val < P.k * P.L := by
          rw [mul_comm P.k P.L]; exact lt_of_lt_of_le hlt2d P.two_mul_d_le_L_mul_k
        exact Nat.div_lt_of_lt_mul h1⟩
      have hz := hz_eq_ab ell
      simp only [predCarryZ] at hz
      have hab_lt : a * b < 2 ^ (2 * P.d) := by
        rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' ha hb
      rw [← limbFromBits_natToBits hab_lt ell.val] at hz
      let f1 : Fin P.k → Bool := fun bIdx =>
        if hb' : ell.val * P.k + bIdx.val < 2 * P.d then x (.pinZEdge ⟨ell.val * P.k + bIdx.val, hb'⟩) else false
      let f2 : Fin P.k → Bool := fun bIdx =>
        if hb' : ell.val * P.k + bIdx.val < 2 * P.d then (a * b).testBit (ell.val * P.k + bIdx.val) else false
      have hf1 : bitsToNat f1 =
          ∑ bIdx : Fin P.k, if hb' : ell.val * P.k + bIdx.val < 2 * P.d then
            if x (.pinZEdge ⟨ell.val * P.k + bIdx.val, hb'⟩) then 2 ^ bIdx.val else 0 else 0 := by
        unfold bitsToNat f1
        refine Finset.sum_congr rfl ?_
        intro bIdx _; by_cases hb' : ell.val * P.k + bIdx.val < 2 * P.d <;> simp [hb']
      have hf2 : bitsToNat f2 = limbFromBits (2 * P.d) P.k (natToBits (2 * P.d) (a * b)) ell.val := by
        unfold bitsToNat limbFromBits natToBits f2
        refine Finset.sum_congr rfl ?_
        intro bIdx _; by_cases hb' : ell.val * P.k + bIdx.val < 2 * P.d <;> simp [hb']
      have heqf : f1 = f2 := bitsToNat_injective (by rw [hf1, hf2]; exact hz)
      have hb_eval := congrFun heqf ⟨bit.val % P.k, Nat.mod_lt _ P.hk⟩
      have hre : ell.val * P.k + bit.val % P.k = bit.val := by
        dsimp only [ell]; rw [mul_comm]; exact Nat.div_add_mod bit.val P.k
      have hlt2d : ell.val * P.k + bit.val % P.k < 2 * P.d := hre.symm ▸ bit.isLt
      simp only [f1, f2, hlt2d, ↓reduceDIte] at hb_eval
      have hfin : (⟨ell.val * P.k + bit.val % P.k, hlt2d⟩ : Fin (2 * P.d)) = bit := Fin.ext hre
      rw [hfin] at hb_eval
      rwa [hre] at hb_eval
  -- Chain equality when fixedN = true
  have hchain :
      (∀ i isN, x (.chainIn i isN) = chainPrefixEq P a (if isN then cfg.targetN else 1) i.val) ∧
      (∀ i isN, x (.chainOut i isN) = chainPrefixEq P a (if isN then cfg.targetN else 1) i.val) ∧
      (fixedN = true → cfg.targetN < 2 ^ P.d → a ≠ 1 ∧ a ≠ cfg.targetN) := by
    cases fixedN with
    | false =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun h => absurd h Bool.false_ne_true⟩
    | true =>
      have hsub : ∀ i isN, x (.chainIn i isN) = x (.chainOut i isN) := by
        intro i isN
        have hv := hx (.chainSubdiv i isN)
        simp only [mergedBaileyBTN, BTN.restrict, BTN.incidentEdges, mbVertexPred, beq_iff_eq] at hv
        exact hv
      have hind : ∀ n : ℕ, ∀ hn : n < P.L2 - 1, ∀ isN : Bool,
          x (.chainIn ⟨n, hn⟩ isN) = chainPrefixEq P a (if isN then cfg.targetN else 1) n := by
        intro n
        induction n with
        | zero =>
          intro hn isN
          have hv := hx (.fwd1A ⟨0, by omega⟩)
          simp only [mergedBaileyBTN, BTN.restrict, BTN.incidentEdges, mbVertexPred, predFwd1A,
            predFwd1AChain, Bool.and_eq_true, lt_irrefl, ↓reduceDIte, show 0 + 1 < P.L2 by omega,
            Bool.true_and, beq_iff_eq, hpinA] at hv
          cases isN
          · rw [hv.2.1]; unfold chainPrefixEq
            apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, decide_eq_true_iff]
            exact ⟨fun h bit hle => h bit (Nat.le_zero.mp hle), fun h bit heq => h bit (by omega)⟩
          · rw [hv.2.2]; unfold chainPrefixEq
            apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, decide_eq_true_iff]
            exact ⟨fun h bit hle => h bit (Nat.le_zero.mp hle), fun h bit heq => h bit (by omega)⟩
        | succ n ih =>
          intro hn isN
          have hprev_in := ih (by omega)
          have hprev_out : ∀ b, x (.chainOut ⟨n, by simp only [↓reduceIte]; omega⟩ b) =
              chainPrefixEq P a (if b then cfg.targetN else 1) n := fun b =>
            (hsub ⟨n, by simp only [↓reduceIte]; omega⟩ b).symm.trans (hprev_in b)
          have hv := hx (.fwd1A ⟨n + 1, by omega⟩)
          simp only [mergedBaileyBTN, BTN.restrict, BTN.incidentEdges, mbVertexPred, predFwd1A,
            predFwd1AChain, Bool.and_eq_true, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
            show n + 1 + 1 < P.L2 by omega, beq_iff_eq, hpinA, hprev_out,
            Bool.false_eq_true, ↓reduceIte] at hv
          cases isN
          · simpa only [Bool.false_eq_true, ↓reduceIte] using hv.2.1.trans (chainPrefixEq_step P a 1 n).symm
          · simpa only [↓reduceIte] using hv.2.2.trans (chainPrefixEq_step P a cfg.targetN n).symm
      have hlast : cfg.targetN < 2 ^ P.d → a ≠ 1 ∧ a ≠ cfg.targetN := by
        intro hNlt
        have hprev_out : ∀ b,
            x (.chainOut ⟨P.L2 - 2, by simp only [↓reduceIte]; have := P.two_le_L2; omega⟩ b) =
            chainPrefixEq P a (if b then cfg.targetN else 1) (P.L2 - 2) := fun b =>
          (hsub ⟨P.L2 - 2, by simp only [↓reduceIte]; have := P.two_le_L2; omega⟩ b).symm.trans
            (hind (P.L2 - 2) (by have := P.two_le_L2; omega) b)
        have hv := hx (.fwd1A ⟨P.L2 - 1, by have := P.two_le_L2; omega⟩)
        have hpos : 0 < P.L2 - 1 := by have := P.two_le_L2; omega
        have hnotlt : ¬ (P.L2 - 1 + 1 < P.L2) := by omega
        simp only [mergedBaileyBTN, BTN.restrict, BTN.incidentEdges, mbVertexPred, predFwd1A,
          predFwd1AChain, Bool.and_eq_true, hpos, hnotlt, ↓reduceDIte, hpinA, Bool.not_eq_true'] at hv
        have heq1_idx : (⟨P.L2 - 1 - 1, by simp only [↓reduceIte]; have := P.two_le_L2; omega⟩ :
            Fin (if true then P.L2 - 1 else 0)) =
            ⟨P.L2 - 2, by simp only [↓reduceIte]; have := P.two_le_L2; omega⟩ := by ext; dsimp only; omega
        rw [heq1_idx, hprev_out false, hprev_out true] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv
        have hstep1 : (P.L2 - 2) + 1 = P.L2 - 1 := by have := P.two_le_L2; omega
        have h1_eq : chainPrefixEq P a 1 (P.L2 - 1) = false := by
          rw [← hstep1, chainPrefixEq_step, hstep1]; exact hv.2.1
        have hN_eq : chainPrefixEq P a cfg.targetN (P.L2 - 1) = false := by
          rw [← hstep1, chainPrefixEq_step, hstep1]; exact hv.2.2
        have h1_lt : 1 < 2 ^ P.d := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by norm_num) P.hd)
        rw [chainPrefixEq_last P ha h1_lt] at h1_eq
        rw [chainPrefixEq_last P ha hNlt] at hN_eq
        simp only [decide_eq_false_iff_not] at h1_eq hN_eq
        exact ⟨h1_eq, hN_eq⟩
      exact ⟨fun i isN => hind i.val (by simp) isN,
        fun i isN => (hsub i isN).symm.trans (hind i.val (by simp) isN),
        fun _ hNlt => hlast hNlt⟩
  refine ⟨?_, ?_⟩
  · funext e
    cases e with
    | pinAEdge bit => exact hpinA bit
    | pinBEdge bit => exact hpinB bit
    | pinZEdge bit => exact hpinZ bit
    | fwd1AToM i t bit => exact hfwd1A i t bit
    | fwd1BToM i t bit => exact hfwd1B i t bit
    | mToInv2 t i bit => exact hmToInv2 t i bit
    | inv2ToKEven q bit => exact hinv2Even q bit
    | inv2ToSubdiv q bit => exact hinv2Subdiv q bit
    | subdivToKOdd q bit => exact hsubdivKOdd q bit
    | carryChain ell bit => exact hcarryChain ell bit
    | chainIn i isN => exact hchain.1 i isN
    | chainOut i isN => exact hchain.2.1 i isN
  · intro hfn hNlt
    subst hfn
    have hprod_eq : a * b = cfg.targetN := by
      have hab_lt : a * b < 2 ^ (P.L * P.k) := by
        have h1 : a * b < 2 ^ (2 * P.d) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' ha hb
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) P.two_mul_d_le_L_mul_k)
      have hN_ltL : cfg.targetN < 2 ^ (P.L * P.k) := by
        have h1 : P.d ≤ P.L * P.k := by have := P.two_mul_d_le_L_mul_k; omega
        exact lt_of_lt_of_le hNlt (Nat.pow_le_pow_right (by norm_num) h1)
      rw [← sum_limbVal_eq P.k P.L (a * b) hab_lt, ← sum_limbVal_eq P.k P.L cfg.targetN hN_ltL]
      refine Finset.sum_congr rfl ?_
      intro ell hell
      rw [Finset.mem_range] at hell
      congr 1; exact (hz_eq_ab ⟨ell, hell⟩).symm
    exact ⟨hprod_eq, hchain.2.2 rfl hNlt⟩

/-- **Existence / Soundness Lemma:** The canonical assignment `canonicalAssign P fixedN targetN a b`
satisfies EVERY internal vertex predicate whenever `a < 2^d`, `b < 2^d` (and for `fixedN = true`,
`a * b = targetN`, `1 < a < targetN < 2^d`). -/
theorem canonicalAssign_valid (P : MergedBaileyParams) (fixedN : Bool)
    (cfg : MBPredCfg P fixedN) {a b : ℕ}
    (ha : a < 2 ^ P.d) (hb : b < 2 ^ P.d)
    (hpinA : ∀ bit : Fin P.d, cfg.pinAPred bit (a.testBit bit.val) = true)
    (hpinB : ∀ bit : Fin P.d, cfg.pinBPred bit (b.testBit bit.val) = true)
    (hpinZ : ∀ bit : Fin (if fixedN then 0 else 2 * P.d), cfg.pinZPred bit ((a * b).testBit bit.val) = true)
    (hfix : fixedN = true → cfg.targetN < 2 ^ P.d ∧ a * b = cfg.targetN ∧ a ≠ 1 ∧ a ≠ cfg.targetN) :
    (mergedBaileyBTN P fixedN cfg).validAssign (canonicalAssign P fixedN cfg.targetN a b) := by
  intro v
  have hblk : ∀ (x : ℕ), x < 2 ^ P.d → ∀ (i : Fin P.L2) (j : Fin P.L1),
      (if i.val + P.L2 * j.val < P.halfL then
        ((∑ bit : Fin P.k,
          if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
            if x.testBit ((i.val + P.L2 * j.val) * P.k + bit.val)
            then 2 ^ bit.val else 0
          else 0 : ℕ) : ZMod P.mod)
      else 0) = P.limbVec x (P.idxIn i j) := by
    intro x hx i j
    unfold MergedBaileyParams.limbVec MergedBaileyParams.idxIn
    split_ifs with hlt
    · congr 1; exact limbFromBits_natToBits hx (i.val + P.L2 * j.val)
    · rfl
  cases v with
  | pinA bit => exact hpinA bit
  | pinB bit => exact hpinB bit
  | pinZ bit => exact hpinZ bit
  | subdiv q bit => simp [mergedBaileyBTN, BTN.restrict, mbVertexPred, canonicalAssign]
  | chainSubdiv i isN => simp [mergedBaileyBTN, BTN.restrict, mbVertexPred, canonicalAssign]
  | fwd1B i =>
    refine decide_eq_true (fun t => ?_)
    change bitsToNat (fun bit : Fin P.w => (P.baileyFwd1 (P.limbVec b) i t).val.testBit bit.val) =
      ((∑ j : Fin P.L1,
        (if i.val + P.L2 * j.val < P.halfL then
          ((∑ bit : Fin P.k,
            if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
              if b.testBit ((i.val + P.L2 * j.val) * P.k + bit.val) then 2 ^ bit.val else 0
            else 0 : ℕ) : ZMod P.mod)
        else 0) * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val)).val
    simp_rw [hblk b hb i]
    exact bitsToNat_testBit (zmod_val_lt_two_pow_w P _)
  | fwd1A i =>
    have hfft : predFwd1AFft P fixedN i
        ((mergedBaileyBTN P fixedN cfg).restrict (canonicalAssign P fixedN cfg.targetN a b)
          ((mergedBaileyBTN P fixedN cfg).incidentEdges (.fwd1A i))) = true := by
      refine decide_eq_true (fun t => ?_)
      change bitsToNat (fun bit : Fin P.w => (P.baileyFwd1 (P.limbVec a) i t).val.testBit bit.val) =
        ((∑ j : Fin P.L1,
          (if i.val + P.L2 * j.val < P.halfL then
            ((∑ bit : Fin P.k,
              if hb' : (i.val + P.L2 * j.val) * P.k + bit.val < P.d then
                if a.testBit ((i.val + P.L2 * j.val) * P.k + bit.val) then 2 ^ bit.val else 0
              else 0 : ℕ) : ZMod P.mod)
          else 0) * (P.ω ^ P.L2) ^ (t.val * j.val)) * P.ω ^ (i.val * t.val)).val
      simp_rw [hblk a ha i]
      exact bitsToNat_testBit (zmod_val_lt_two_pow_w P _)
    cases fixedN with
    | false => exact hfft
    | true =>
      simp only [mergedBaileyBTN, mbVertexPred, predFwd1A, Bool.and_eq_true]
      refine ⟨hfft, ?_⟩
      obtain ⟨hNlt, _, hne1, hneN⟩ := hfix rfl
      simp only [BTN.restrict, predFwd1AChain, canonicalAssign, Bool.false_eq_true, ↓reduceIte]
      have hstep_loc : ∀ target : ℕ,
          ((if _hi0 : 0 < i.val then chainPrefixEq P a target (i.val - 1) else true) &&
            decide (∀ bit : Fin P.d, (bit.val / P.k) % P.L2 = i.val →
              a.testBit bit.val = target.testBit bit.val)) =
          chainPrefixEq P a target i.val := by
        intro target
        by_cases hi0 : 0 < i.val
        · simp only [hi0, ↓reduceDIte]
          have h1 : i.val - 1 + 1 = i.val := by omega
          have hstep := chainPrefixEq_step P a target (i.val - 1)
          rw [h1] at hstep; exact hstep.symm
        · have h0 : i.val = 0 := by omega
          simp only [hi0, ↓reduceDIte, Bool.true_and]
          rw [h0]; unfold chainPrefixEq
          apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, decide_eq_true_iff]
          exact ⟨fun h bit hle => h bit (Nat.le_zero.mp hle), fun h bit heq => h bit (by omega)⟩
      by_cases hiLast : i.val + 1 < P.L2
      · simp only [hiLast, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
        exact ⟨(hstep_loc 1).symm, (hstep_loc cfg.targetN).symm⟩
      · have hi_eq : i.val = P.L2 - 1 := by omega
        simp only [hiLast, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true']
        have h1_lt : 1 < 2 ^ P.d := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by norm_num) P.hd)
        constructor
        · exact (hstep_loc 1).trans (by rw [hi_eq, chainPrefixEq_last P ha h1_lt]; simp [hne1])
        · exact (hstep_loc cfg.targetN).trans (by rw [hi_eq, chainPrefixEq_last P ha hNlt]; simp [hneN])
  | merged t =>
    refine decide_eq_true (fun i => ?_)
    dsimp only [BTN.restrict, canonicalAssign]
    have hcolA : (fun r : Fin P.L2 =>
        (bitsToNat (fun bit : Fin P.w => (P.baileyFwd1 (P.limbVec a) r t).val.testBit bit.val) : ZMod P.mod)) =
        (fun r => P.baileyFwd1 (P.limbVec a) r t) := by
      funext r; rw [bitsToNat_testBit (zmod_val_lt_two_pow_w P _), ZMod.natCast_zmod_val]
    have hcolB : (fun r : Fin P.L2 =>
        (bitsToNat (fun bit : Fin P.w => (P.baileyFwd1 (P.limbVec b) r t).val.testBit bit.val) : ZMod P.mod)) =
        (fun r => P.baileyFwd1 (P.limbVec b) r t) := by
      funext r; rw [bitsToNat_testBit (zmod_val_lt_two_pow_w P _), ZMod.natCast_zmod_val]
    rw [hcolA, hcolB]
    exact bitsToNat_testBit (zmod_val_lt_two_pow_w P _)
  | inv2 i =>
    refine decide_eq_true (fun j => ?_)
    dsimp only [BTN.restrict, canonicalAssign]
    have hrow : (fun t : Fin P.L1 =>
        (bitsToNat (fun bit : Fin P.w =>
          (P.baileyMerged (fun r => P.baileyFwd1 (P.limbVec a) r t)
            (fun r => P.baileyFwd1 (P.limbVec b) r t) t i).val.testBit bit.val) : ZMod P.mod)) =
        (fun t => P.baileyMerged (fun r => P.baileyFwd1 (P.limbVec a) r t)
          (fun r => P.baileyFwd1 (P.limbVec b) r t) t i) := by
      funext t; rw [bitsToNat_testBit (zmod_val_lt_two_pow_w P _), ZMod.natCast_zmod_val]
    rw [hrow, P.mergedBailey_eq_cyclicConv, P.cyclicConv_limbVec_eq_natConv]
    change (if _hlast : i.val + P.L2 * j.val = P.L - 1 then P.natConv a b (i.val + P.L2 * j.val) = 0
      else if _heven : (i.val + P.L2 * j.val) % 2 = 0 then
        bitsToNat (fun bit : Fin P.w => (P.natConv a b (2 * ((i.val + P.L2 * j.val) / 2))).testBit bit.val) =
          P.natConv a b (i.val + P.L2 * j.val)
      else
        bitsToNat (fun bit : Fin P.w => (P.natConv a b (2 * ((i.val + P.L2 * j.val) / 2) + 1)).testBit bit.val) =
          P.natConv a b (i.val + P.L2 * j.val))
    by_cases hlast : i.val + P.L2 * j.val = P.L - 1
    · simp only [hlast, ↓reduceDIte, P.natConv_last]
    · by_cases heven : (i.val + P.L2 * j.val) % 2 = 0
      · simp only [hlast, heven, ↓reduceDIte, show 2 * ((i.val + P.L2 * j.val) / 2) = i.val + P.L2 * j.val by omega]
        exact bitsToNat_natToBits (lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w)
      · simp only [hlast, heven, ↓reduceDIte, show 2 * ((i.val + P.L2 * j.val) / 2) + 1 = i.val + P.L2 * j.val by omega]
        exact bitsToNat_natToBits (lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w)
  | carry ell =>
    refine decide_eq_true ?_
    simp only [mergedBaileyBTN, BTN.restrict, canonicalAssign]
    have hc :
        (if _hlast : ell.val = P.L - 1 then 0
        else if _heven : ell.val % 2 = 0 then
          bitsToNat (fun bit : Fin P.w => (P.natConv a b (2 * (ell.val / 2))).testBit bit.val)
        else
          bitsToNat (fun bit : Fin P.w => (P.natConv a b (2 * (ell.val / 2) + 1)).testBit bit.val)) =
        P.natConv a b ell.val := by
      by_cases hlast : ell.val = P.L - 1
      · simp only [hlast, ↓reduceDIte, P.natConv_last]
      · by_cases heven : ell.val % 2 = 0
        · simp only [hlast, heven, ↓reduceDIte, show 2 * (ell.val / 2) = ell.val by omega]
          exact bitsToNat_natToBits (lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w)
        · simp only [hlast, heven, ↓reduceDIte, show 2 * (ell.val / 2) + 1 = ell.val by omega]
          exact bitsToNat_natToBits (lt_of_lt_of_le (P.natConv_lt_mod a b _) P.mod_le_two_pow_w)
    have hκin :
        (if _h0 : 0 < ell.val then
          bitsToNat (fun bit : Fin P.wc => (P.carrySeq a b (ell.val - 1 + 1)).testBit bit.val)
        else 0) = P.carrySeq a b ell.val := by
      by_cases h0 : 0 < ell.val
      · simp only [h0, ↓reduceDIte, show ell.val - 1 + 1 = ell.val by omega]
        exact bitsToNat_natToBits (P.carrySeq_lt_two_pow_wc a b ell.val)
      · have : ell.val = 0 := by omega
        simp [this, MergedBaileyParams.carrySeq]
    have hκout :
        (if _hl : ell.val + 1 < P.L then
          bitsToNat (fun bit : Fin P.wc => (P.carrySeq a b (ell.val + 1)).testBit bit.val)
        else 0) = P.carrySeq a b (ell.val + 1) := by
      by_cases hl : ell.val + 1 < P.L
      · simp only [hl, ↓reduceDIte]
        exact bitsToNat_natToBits (P.carrySeq_lt_two_pow_wc a b (ell.val + 1))
      · have hlast : ell.val + 1 = P.L := by omega
        simp only [hl, ↓reduceDIte]; rw [hlast, (P.carrySeq_exact ha hb).1]
    have hz :
        predCarryZ P fixedN cfg.targetN ell (fun e => canonicalAssign P fixedN cfg.targetN a b e.1) =
          limbVal P.k (a * b) ell.val := by
      cases fixedN with
      | true => simp only [predCarryZ]; rw [(hfix rfl).2.1]
      | false =>
        simp only [predCarryZ, canonicalAssign]
        have hab_lt : a * b < 2 ^ (2 * P.d) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' ha hb
        exact limbFromBits_natToBits hab_lt ell.val
    rw [hc, hκin, hκout]
    change P.natConv a b ell.val + P.carrySeq a b ell.val =
      predCarryZ P fixedN cfg.targetN ell (fun e => canonicalAssign P fixedN cfg.targetN a b e.1) +
      P.carrySeq a b (ell.val + 1) * 2 ^ P.k
    rw [hz, ← (P.carrySeq_exact ha hb).2 ell.val ell.isLt]
    simp only [MergedBaileyParams.carrySeq]
    have h := Nat.div_add_mod (P.natConv a b ell.val + P.carrySeq a b ell.val) (2 ^ P.k)
    linarith

/-! ### 3. Headline Parsimony Theorems (General Multiplication & Fixed-`N` Factoring) -/

/-- **Headline Theorem 1A (Exact Multiplication Parsimony):**
For EVERY valid `P : MergedBaileyParams` and EVERY `(a, b, c) in [0, 2^d)^2 x [0, 2^(2d))`:
1. There exists a UNIQUE valid assignment of `mergedBaileyMultBTN P` matching `(a, b, c)`
   on its interface pins iff `a * b = c`.
2. Equivalently, `(mergedBaileyMultClampedBTN P a b c).Z = if a * b = c then 1 else 0`. -/
theorem mergedBailey_mult_parsimonious (P : MergedBaileyParams) {a b c : ℕ}
    (ha : a < 2 ^ P.d) (hb : b < 2 ^ P.d) (hc : c < 2 ^ (2 * P.d)) :
    ((a * b = c ↔
      ∃! x : (mergedBaileyMultBTN P).E → Bool,
        (mergedBaileyMultBTN P).validAssign x ∧
        (∀ bit : Fin P.d, x (.pinAEdge bit) = a.testBit bit.val) ∧
        (∀ bit : Fin P.d, x (.pinBEdge bit) = b.testBit bit.val) ∧
        (∀ bit : Fin (2 * P.d), x (.pinZEdge bit) = c.testBit bit.val))) ∧
    ((mergedBaileyMultClampedBTN P a b c).Z = if a * b = c then 1 else 0) := by
  have hclamped_iff : ∀ x : MBEdge P false → Bool,
      (mergedBaileyMultClampedBTN P a b c).validAssign x ↔
        (a * b = c ∧ x = canonicalAssign P false 0 a b) := by
    intro x
    constructor
    · intro hx
      have hpinA : ∀ bit : Fin P.d, x (.pinAEdge bit) = a.testBit bit.val := fun bit => by
        simpa [mergedBaileyMultClampedBTN, mergedBaileyBTN, BTN.restrict, mbVertexPred] using hx (.pinA bit)
      have hpinB : ∀ bit : Fin P.d, x (.pinBEdge bit) = b.testBit bit.val := fun bit => by
        simpa [mergedBaileyMultClampedBTN, mergedBaileyBTN, BTN.restrict, mbVertexPred] using hx (.pinB bit)
      have hpinZ : ∀ bit : Fin (2 * P.d), x (.pinZEdge bit) = c.testBit bit.val := fun bit => by
        simpa [mergedBaileyMultClampedBTN, mergedBaileyBTN, BTN.restrict, mbVertexPred] using hx (.pinZ bit)
      have huniq := (validAssign_eq_canonical P false _ hx ha hb hpinA hpinB).1
      have hab_eq_c : a * b = c := by
        have hab_lt : a * b < 2 ^ (2 * P.d) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' ha hb
        apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < 2 * P.d
        · have h1 := congrFun huniq (.pinZEdge ⟨j, hj⟩); rw [hpinZ ⟨j, hj⟩] at h1; exact h1.symm
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hab_lt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))]
      exact ⟨hab_eq_c, huniq⟩
    · rintro ⟨hab, rfl⟩
      exact canonicalAssign_valid P false _ ha hb (fun _ => by simp) (fun _ => by simp)
        (fun _ => by simp [hab]) (fun h => absurd h Bool.false_ne_true)
  constructor
  · constructor
    · intro hab
      refine ⟨canonicalAssign P false 0 a b,
        ⟨canonicalAssign_valid P false _ ha hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun h => absurd h Bool.false_ne_true),
          fun _ => rfl, fun _ => rfl, fun _ => by simp [canonicalAssign, hab]⟩, ?_⟩
      rintro y ⟨hy, hyA, hyB, _⟩; exact (validAssign_eq_canonical P false _ hy ha hb hyA hyB).1
    · rintro ⟨x, ⟨hx, hxA, hxB, hxZ⟩, _⟩
      have huniq := (validAssign_eq_canonical P false _ hx ha hb hxA hxB).1
      have hab_lt : a * b < 2 ^ (2 * P.d) := by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' ha hb
      apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < 2 * P.d
      · have h1 := congrFun huniq (.pinZEdge ⟨j, hj⟩); rw [hxZ ⟨j, hj⟩] at h1; exact h1.symm
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hab_lt (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))]
  · unfold BTN.Z
    set G := mergedBaileyMultClampedBTN P a b c
    let x0 : G.E → Bool := canonicalAssign P false 0 a b
    change (Finset.univ.filter (fun x : G.E → Bool => G.validAssign x)).card = if a * b = c then 1 else 0
    by_cases hab : a * b = c
    · simp only [hab, ↓reduceIte]
      have hset : Finset.univ.filter (fun x : G.E → Bool => G.validAssign x) = {x0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (hclamped_iff x).trans (by simp [hab]; rfl)
      rw [hset, Finset.card_singleton]
    · simp only [hab, ↓reduceIte]
      have hset : Finset.univ.filter (fun x : G.E → Bool => G.validAssign x) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hx => hab ((hclamped_iff x).mp hx).1
      rw [hset, Finset.card_empty]

/-- Helper: bit-prefix equivalence for MSB-first prefix of length `prefLen <= d`. -/
private lemma prefix_bits_iff {d prefLen prefVal p : ℕ}
    (hpref : prefLen ≤ d) (hval : prefVal < 2 ^ prefLen) (hp : p < 2 ^ d) :
    (∀ bit : Fin d, d - prefLen ≤ bit.val →
      p.testBit bit.val = prefVal.testBit (bit.val - (d - prefLen))) ↔
    p / 2 ^ (d - prefLen) = prefVal := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow]
    by_cases hj : j < prefLen
    · have hlt : j + (d - prefLen) < d := by omega
      simpa [Nat.add_sub_cancel] using h ⟨j + (d - prefLen), hlt⟩ (by dsimp only; omega)
    · have h2 : p.testBit (j + (d - prefLen)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h3 : prefVal.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))
      rw [h2, h3]
  · intro h bit hge
    rw [← h, Nat.testBit_div_two_pow, show bit.val - (d - prefLen) + (d - prefLen) = bit.val by omega]

/-- **Headline Theorem 1B (Exact Fixed-`N` Factoring Parsimony):**
For EVERY valid `P : MergedBaileyParams`, EVERY `1 < N < 2^P.d`, and EVERY MSB-prefix
`(prefLen, prefVal)` (`prefLen <= P.d`, `prefVal < 2^prefLen`):
the exact partition function `Z(mergedBaileyFactorBTN P N prefLen prefVal)` equals the
EXACT count of nontrivial divisors `1 < p < N` of `N` matching prefix `(prefLen, prefVal)`! -/
theorem mergedBailey_factor_parsimonious (P : MergedBaileyParams) {N prefLen prefVal : ℕ}
    (hN1 : 1 < N) (hNlt : N < 2 ^ P.d) (hpref : prefLen ≤ P.d) (hval : prefVal < 2 ^ prefLen) :
    (mergedBaileyFactorBTN P N prefLen prefVal).Z =
      ((Finset.range N).filter (fun p => 1 < p ∧ p ∣ N ∧ p / 2 ^ (P.d - prefLen) = prefVal)).card := by
  unfold BTN.Z
  set G := mergedBaileyFactorBTN P N prefLen prefVal
  change (Finset.univ.filter (fun x : G.E → Bool => G.validAssign x)).card = _
  symm
  refine Finset.card_bij (fun p _ => (canonicalAssign P true N p (N / p) : G.E → Bool)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hp_ltN, hp1, hdvd, hmatch⟩ := hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hp_lt : p < 2 ^ P.d := lt_trans hp_ltN hNlt
    have hq_lt : N / p < 2 ^ P.d := lt_of_le_of_lt (Nat.div_le_self N p) hNlt
    have hmul : p * (N / p) = N := Nat.mul_div_cancel' hdvd
    refine canonicalAssign_valid P true _ hp_lt hq_lt ?_ (fun _ => rfl) (fun bit => Fin.elim0 bit)
      (fun _ => ⟨hNlt, hmul, by omega, by dsimp only; omega⟩)
    intro bit
    by_cases hge : P.d - prefLen ≤ bit.val
    · simp only [hge, ↓reduceIte, beq_iff_eq]
      exact (prefix_bits_iff hpref hval hp_lt).mpr hmatch bit hge
    · simp [hge]
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hp1 hp2
    have h1 : p1 < 2 ^ P.d := lt_trans hp1.1 hNlt
    have h2 : p2 < 2 ^ P.d := lt_trans hp2.1 hNlt
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < P.d
    · exact congrFun heq (.pinAEdge ⟨j, hj⟩)
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))]
  · intro x hx
    replace hx : G.validAssign x := (Finset.mem_filter.mp hx).2
    let a := bitsToNat (fun bit : Fin P.d => x (.pinAEdge bit))
    let b := bitsToNat (fun bit : Fin P.d => x (.pinBEdge bit))
    have ha : a < 2 ^ P.d := bitsToNat_lt _
    have hb : b < 2 ^ P.d := bitsToNat_lt _
    have hpinA : ∀ bit : Fin P.d, x (.pinAEdge bit) = a.testBit bit.val := fun bit =>
      (congrFun (natToBits_bitsToNat (fun bit : Fin P.d => x (.pinAEdge bit))) bit).symm
    have hpinB : ∀ bit : Fin P.d, x (.pinBEdge bit) = b.testBit bit.val := fun bit =>
      (congrFun (natToBits_bitsToNat (fun bit : Fin P.d => x (.pinBEdge bit))) bit).symm
    obtain ⟨hcanon, hfix⟩ := validAssign_eq_canonical P true _ hx ha hb hpinA hpinB
    obtain ⟨hab, hne1, hneN⟩ := hfix rfl hNlt
    dsimp only at hcanon hab hneN
    have ha_pos : 0 < a := by by_contra h0; have h : a = 0 := (by omega); rw [h, zero_mul] at hab; omega
    have hb_pos : 0 < b := by by_contra h0; have h : b = 0 := (by omega); rw [h, mul_zero] at hab; omega
    have ha_leN : a ≤ N := by
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * b := Nat.mul_le_mul_left a hb_pos
        _ = N := hab
    have ha_ltN : a < N := by omega
    have ha_gt1 : 1 < a := by omega
    have hdvd : a ∣ N := ⟨b, hab.symm⟩
    have hb_eq : b = N / a := by rw [← hab, Nat.mul_div_cancel_left b ha_pos]
    have hmatch : a / 2 ^ (P.d - prefLen) = prefVal := by
      rw [← prefix_bits_iff hpref hval ha]; intro bit hge
      have hv := hx (.pinA bit)
      simp only [G, mergedBaileyFactorBTN, mergedBaileyBTN, BTN.restrict, mbVertexPred,
        hge, ↓reduceIte, beq_iff_eq] at hv
      rw [← hpinA bit, hv]
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_ltN, ha_gt1, hdvd, hmatch⟩, ?_⟩
    rw [← hb_eq, hcanon]

/-! ### 4. Optimal Parameter Schedule & Unconditional `22d` / `24d` / `s^(9/10)` Bounds -/

lemma le_mul_ceil_div {x m : ℕ} (hm : 0 < m) : x ≤ ((x + m - 1) / m) * m := by
  have h1 := Nat.div_add_mod (x + m - 1) m
  have h2 := Nat.mod_lt (x + m - 1) hm
  rw [mul_comm] at h1; omega

lemma mul_ceil_div_le {x m : ℕ} : ((x + m - 1) / m) * m ≤ x + m - 1 :=
  Nat.div_mul_le_self (x + m - 1) m

/-- Optimal power-of-2 transform schedule `mu = max 2 (log_2(d) / 3)` (`L ~ d^(1/3)`),
achieving `< 22 * d` fixed-`N` bipartite edges, `< 24 * d` general multiplication edges,
and `maxDeg <= ceil(edgeCount ^ (9 / 10))` unconditionally for all `d >= 2^18`! -/
def optimalParams (d : ℕ) (hd : 1 ≤ d) : MergedBaileyParams :=
  let μ := max 2 (Nat.log 2 d / 3)
  let L := 2 ^ μ
  let halfL := 2 ^ (μ - 1)
  let k := (2 * d + L - 1) / L
  let m := ((2 * k + μ + halfL - 1) / halfL) * halfL
  { d := d
    μ := μ
    k := k
    m := m
    hd := hd
    hμ := le_max_left 2 _
    hk := Nat.div_pos (by have : 1 ≤ 2 ^ μ := Nat.one_le_two_pow; omega) (Nat.one_le_two_pow)
    hLk := by
      have h2 : 2 ^ μ = 2 * 2 ^ (μ - 1) := by
        rw [← pow_succ', show μ - 1 + 1 = μ by have : 2 ≤ μ := le_max_left 2 _; omega]
      have hmul : 2 * d ≤ k * (2 * 2 ^ (μ - 1)) := by
        rw [← h2]; exact le_mul_ceil_div (Nat.two_pow_pos μ)
      linarith
    hm_ge := le_mul_ceil_div (Nat.two_pow_pos _)
    hm_dvd := dvd_mul_left _ _ }

/-- Helper: `mu <= 2 ^ (mu - 1)` for all `mu >= 2`. -/
private lemma le_two_pow_pred : ∀ μ : ℕ, 2 ≤ μ → μ ≤ 2 ^ (μ - 1) := by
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

/-- Key cubic-scale bounds for `optimalParams d` when `d >= 2^18`. -/
private lemma optimalParams_scale {d : ℕ} (hd : 2 ^ 18 ≤ d) :
    let P := optimalParams d (by omega)
    6 ≤ P.μ ∧ 32 ≤ P.halfL ∧ 64 ≤ P.L ∧ P.L ^ 3 ≤ d ∧ d < 8 * P.L ^ 3 ∧
    P.L * P.k ≤ 2 * d + P.L ∧ P.w ≤ 2 * P.k + P.μ + P.halfL ∧ P.L * P.w ≤ 5 * d := by
  intro P
  have hlog_ge : 18 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by norm_num) hd
  have hμ_eq : P.μ = Nat.log 2 d / 3 := by
    change max 2 (Nat.log 2 d / 3) = Nat.log 2 d / 3
    exact max_eq_right (by omega)
  have hμ6 : 6 ≤ P.μ := by omega
  have hhalfL32 : 32 ≤ P.halfL := by
    unfold MergedBaileyParams.halfL
    exact le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hL64 : 64 ≤ P.L := by have := P.two_mul_halfL; omega
  have hL3_le : P.L ^ 3 ≤ d := by
    unfold MergedBaileyParams.L; rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))
  have hd_lt : d < 8 * P.L ^ 3 := by
    unfold MergedBaileyParams.L; rw [← pow_mul, show 8 = 2 ^ 3 by norm_num, ← pow_add]
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) d)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hLk_le : P.L * P.k ≤ 2 * d + P.L := by
    have h1 : P.k * P.L ≤ 2 * d + P.L - 1 := mul_ceil_div_le
    rw [mul_comm] at h1; omega
  have hw_le : P.w ≤ 2 * P.k + P.μ + P.halfL := by
    unfold MergedBaileyParams.w
    have hm_le : P.m ≤ 2 * P.k + P.μ + P.halfL - 1 := mul_ceil_div_le
    have := P.halfL_pos; omega
  have hLw_le : P.L * P.w ≤ 5 * d := by
    have h1 : P.L * P.w ≤ P.L * (2 * P.k + P.μ + P.halfL) := Nat.mul_le_mul_left P.L hw_le
    have hμ_le_half : P.μ ≤ P.halfL := le_two_pow_pred P.μ P.hμ
    have hμ_le_L : P.μ ≤ P.L := by have := P.two_mul_halfL; omega
    have hhalf_le_L : P.halfL ≤ P.L := by have := P.two_mul_halfL; omega
    have hL2_small : 2 * P.L + P.L * P.μ + P.L * P.halfL ≤ P.L ^ 3 := by
      have hA : P.L * P.μ ≤ P.L * P.L := Nat.mul_le_mul_left P.L hμ_le_L
      have hB : P.L * P.halfL ≤ P.L * P.L := Nat.mul_le_mul_left P.L hhalf_le_L
      have hC : 2 * P.L ≤ P.L * P.L := by nlinarith
      have hD : 3 * (P.L * P.L) ≤ P.L ^ 3 := by
        rw [show P.L ^ 3 = P.L * (P.L * P.L) by ring]
        exact Nat.mul_le_mul_right (P.L * P.L) (by omega)
      omega
    have hexp : P.L * (2 * P.k + P.μ + P.halfL) = 2 * (P.L * P.k) + P.L * P.μ + P.L * P.halfL := by ring
    omega
  exact ⟨hμ6, hhalfL32, hL64, hL3_le, hd_lt, hLk_le, hw_le, hLw_le⟩

/-- **Headline Theorem 2A (`< 22 * d` Fixed-`N` Bipartite Edge Count & `> 50x` Shunia Compression):**
For EVERY `d >= 2^18`, the fixed-`N` Merged-Transpose Bailey-FFT factoring BTN satisfies:
- `edgeCount < 22 * d` (strictly stronger than `<= 22.01 * d`!),
- `((edgeCount : R) <= 22.01 * d)`,
- `50 * edgeCount < 1100 * (d + 1)` (strictly `> 50x` fewer bipartite edges than Shunia's bound!). -/
theorem fixedN_edgeCount_lt_22d {d : ℕ} (hd : 2 ^ 18 ≤ d) (N prefLen prefVal : ℕ) :
    let P := optimalParams d (by omega)
    let G := mergedBaileyFactorBTN P N prefLen prefVal
    G.edgeCount < 22 * d ∧
    (G.edgeCount : ℝ) ≤ 22.01 * (d : ℝ) ∧
    50 * G.edgeCount < 1100 * (d + 1) := by
  intro P G
  have hscale : 6 ≤ P.μ ∧ 32 ≤ P.halfL ∧ 64 ≤ P.L ∧ P.L ^ 3 ≤ d ∧ d < 8 * P.L ^ 3 ∧
      P.L * P.k ≤ 2 * d + P.L ∧ P.w ≤ 2 * P.k + P.μ + P.halfL ∧ P.L * P.w ≤ 5 * d :=
    optimalParams_scale hd
  obtain ⟨hμ6, hhalf32, hL64, hL3_le, _, hLk_le, hw_le, _⟩ := hscale
  have hPd : P.d = d := rfl
  have hE : G.edgeCount =
      2 * d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc + 4 * (P.L2 - 1) := by
    simpa only [hPd] using fixedNFactor_edgeCount_eq P N prefLen prefVal
  have h2half : 2 * P.halfL = P.L := P.two_mul_halfL
  have hLk_ge : 2 * d ≤ P.L * P.k := by simpa only [hPd] using P.two_mul_d_le_L_mul_k
  have hw_ge : 2 * P.k ≤ P.w := by unfold MergedBaileyParams.w; have := P.hm_ge; omega
  have hL2_le : P.L2 ≤ P.L := by have := P.L1_mul_L2; have := P.L1_pos; nlinarith
  have hμ_le_half : P.μ ≤ P.halfL := le_two_pow_pred P.μ P.hμ
  have hE_add : G.edgeCount + 5 * P.k ≤
      22 * d + (9 * P.halfL ^ 2 + 11 * P.halfL * P.μ + 28 * P.halfL) := by
    have hsub_eq : (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + 2 * P.w = 9 * P.halfL * P.w := by
      have h1 : 1 ≤ 4 * P.L := by omega
      have h2 : 1 ≤ P.halfL := by omega
      zify [h1, h2]; have h2z : (2 : ℤ) * (P.halfL : ℤ) = (P.L : ℤ) := by exact_mod_cast h2half
      rw [← h2z]; ring
    have hwc_eq : (P.L - 1) * P.wc + P.wc = P.L * P.wc := by
      have h1 : 1 ≤ P.L := by omega
      zify [h1]; ring
    have hwc_ge_k : P.k ≤ P.wc := by unfold MergedBaileyParams.wc; omega
    have hchain_le : 4 * (P.L2 - 1) ≤ 8 * P.halfL := by omega
    have h9w : 9 * P.halfL * P.w ≤ 9 * (P.L * P.k) + 9 * P.halfL * P.μ + 9 * P.halfL ^ 2 := by
      have h1 := Nat.mul_le_mul_left (9 * P.halfL) hw_le
      have h2 : 9 * P.halfL * (2 * P.k + P.μ + P.halfL) =
          9 * ((2 * P.halfL) * P.k) + 9 * P.halfL * P.μ + 9 * P.halfL ^ 2 := by ring
      rw [h2, h2half] at h1; exact h1
    have hLwc : P.L * P.wc = P.L * P.k + 2 * P.halfL * P.μ := by
      unfold MergedBaileyParams.wc; rw [← h2half]; ring
    have h10Lk : 10 * (P.L * P.k) ≤ 20 * d + 20 * P.halfL := by
      have := Nat.mul_le_mul_left 10 hLk_le; omega
    have h11 : 9 * P.halfL * P.μ + 2 * P.halfL * P.μ = 11 * P.halfL * P.μ := by ring
    omega
  have hstrict : G.edgeCount < 22 * d := by
    have hmul := Nat.mul_le_mul_left P.L hE_add
    have h5Lk : 10 * d ≤ P.L * (5 * P.k) := by rw [show P.L * (5 * P.k) = 5 * (P.L * P.k) by ring]; omega
    have h80 : 80 * P.halfL ^ 3 ≤ 10 * d := by
      have : 8 * P.halfL ^ 3 = P.L ^ 3 := by rw [← h2half]; ring
      omega
    have herr : P.L * (9 * P.halfL ^ 2 + 11 * P.halfL * P.μ + 28 * P.halfL) < 80 * P.halfL ^ 3 := by
      rw [show P.L * (9 * P.halfL ^ 2 + 11 * P.halfL * P.μ + 28 * P.halfL) =
          18 * P.halfL ^ 3 + 22 * P.halfL ^ 2 * P.μ + 56 * P.halfL ^ 2 by rw [← h2half]; ring]
      have hA : 22 * P.halfL ^ 2 * P.μ ≤ 22 * P.halfL ^ 3 := by
        rw [show 22 * P.halfL ^ 3 = 22 * P.halfL ^ 2 * P.halfL by ring]
        exact Nat.mul_le_mul_left (22 * P.halfL ^ 2) hμ_le_half
      have hB : 56 * P.halfL ^ 2 ≤ 2 * P.halfL ^ 3 := by
        rw [show 2 * P.halfL ^ 3 = (2 * P.halfL) * P.halfL ^ 2 by ring]
        exact Nat.mul_le_mul_right (P.halfL ^ 2) (by omega)
      have hpos : 0 < P.halfL ^ 3 := by positivity
      omega
    exact Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_add, Nat.mul_add] at hmul; omega : P.L * G.edgeCount < P.L * (22 * d))
  refine ⟨hstrict, ?_, by omega⟩
  have hcast : (G.edgeCount : ℝ) < 22 * (d : ℝ) := by exact_mod_cast hstrict
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

/-- **Headline Theorem 2B (`< 24 * d` General Multiplication Bipartite Edge Count):**
For EVERY `d >= 2^18`, the general multiplication Merged-Transpose Bailey-FFT BTN has
`edgeCount < 24 * d` (strictly stronger than `<= 24.01 * d`!). -/
theorem generalMult_edgeCount_lt_24d {d : ℕ} (hd : 2 ^ 18 ≤ d) :
    let P := optimalParams d (by omega)
    let G := mergedBaileyMultBTN P
    G.edgeCount < 24 * d ∧ (G.edgeCount : ℝ) ≤ 24.01 * (d : ℝ) := by
  intro P G
  have hPd : P.d = d := rfl
  have hfix : (mergedBaileyFactorBTN P 0 0 0).edgeCount < 22 * d := (fixedN_edgeCount_lt_22d hd 0 0 0).1
  have hEgen : G.edgeCount =
      4 * d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc := by
    simpa only [hPd] using generalMult_edgeCount_eq P
  have hEfix := fixedNFactor_edgeCount_eq P 0 0 0
  rw [hPd] at hEfix
  have hlt : G.edgeCount < 24 * d := by omega
  refine ⟨hlt, ?_⟩
  have hcast : (G.edgeCount : ℝ) < 24 * (d : ℝ) := by exact_mod_cast hlt
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

/-- **Headline Theorem 3 (OpenAI [378] Theorem D.1 Degree Condition `maxDeg <= ceil(s^(9/10))`):**
For EVERY `d >= 2^18` under `optimalParams d`, BOTH the fixed-`N` factoring BTN and the
general multiplication BTN satisfy strict 2-coloring, `maxDeg ^ 10 <= edgeCount ^ 9`, and
`maxDeg <= Nat.ceil ((edgeCount : R) ^ (9 / 10))`. -/
theorem mergedBailey_degree_and_bipartite {d : ℕ} (hd : 2 ^ 18 ≤ d) (N prefLen prefVal : ℕ) :
    let P := optimalParams d (by omega)
    let Gfix := mergedBaileyFactorBTN P N prefLen prefVal
    let Ggen := mergedBaileyMultBTN P
    Gfix.IsProperTwoColoring ∧ Ggen.IsProperTwoColoring ∧
    Gfix.maxDeg ^ 10 ≤ Gfix.edgeCount ^ 9 ∧ Ggen.maxDeg ^ 10 ≤ Ggen.edgeCount ^ 9 ∧
    Gfix.maxDeg ≤ Nat.ceil ((Gfix.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) ∧
    Ggen.maxDeg ≤ Nat.ceil ((Ggen.edgeCount : ℝ) ^ ((9 : ℝ) / 10)) := by
  intro P Gfix Ggen
  have hscale : 6 ≤ P.μ ∧ 32 ≤ P.halfL ∧ 64 ≤ P.L ∧ P.L ^ 3 ≤ d ∧ d < 8 * P.L ^ 3 ∧
      P.L * P.k ≤ 2 * d + P.L ∧ P.w ≤ 2 * P.k + P.μ + P.halfL ∧ P.L * P.w ≤ 5 * d :=
    optimalParams_scale hd
  obtain ⟨_, hhalf32, hL64, hL3_le, hd_lt, _, _, hLw_le⟩ := hscale
  have hPd : P.d = d := rfl
  have hEfix_ge : 16 * d ≤ Gfix.edgeCount := by
    have hE : Gfix.edgeCount =
        2 * d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc + 4 * (P.L2 - 1) := by
      simpa only [hPd] using fixedNFactor_edgeCount_eq P N prefLen prefVal
    have h2half := P.two_mul_halfL
    have hLk_ge : 2 * d ≤ P.L * P.k := by simpa only [hPd] using P.two_mul_d_le_L_mul_k
    have hw_ge : 2 * P.k ≤ P.w := by unfold MergedBaileyParams.w; have := P.hm_ge; omega
    have hsub : (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + 2 * P.w = 9 * P.halfL * P.w := by
      have h1 : 1 ≤ 4 * P.L := by omega
      have h2 : 1 ≤ P.halfL := by omega
      zify [h1, h2]; have h2z : (2 : ℤ) * (P.halfL : ℤ) = (P.L : ℤ) := by exact_mod_cast h2half
      rw [← h2z]; ring
    have h9 : 18 * d ≤ 9 * P.halfL * P.w := by
      have : 9 * (P.L * P.k) ≤ 9 * P.halfL * P.w := by rw [← h2half]; nlinarith
      omega
    have h2w : 2 * P.w ≤ d := by have := Nat.mul_le_mul_right P.w hL64; omega
    omega
  have hEgen_ge : 16 * d ≤ Ggen.edgeCount := by
    have h1 : Ggen.edgeCount =
        4 * d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc := by
      simpa only [hPd] using generalMult_edgeCount_eq P
    have h2 : Gfix.edgeCount =
        2 * d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc + 4 * (P.L2 - 1) := by
      simpa only [hPd] using fixedNFactor_edgeCount_eq P N prefLen prefVal
    have hL2_le : P.L2 ≤ P.L := by have := P.L1_mul_L2; have := P.L1_pos; nlinarith
    have h4L2 : 4 * (P.L2 - 1) ≤ 2 * d := by
      have : 4 * P.L ≤ P.L ^ 3 := by
        rw [show 4 * P.L = P.L * 4 by ring, show P.L ^ 3 = P.L * (P.L * P.L) by ring]
        exact Nat.mul_le_mul_left P.L (by nlinarith)
      omega
    omega
  have hpow_bound : ∀ {G : BTN}, G.maxDeg ≤ 3 * P.L2 * P.w → 16 * d ≤ G.edgeCount →
      G.maxDeg ^ 10 ≤ G.edgeCount ^ 9 := by
    intro G hdeg hEge
    have h1 : P.L * G.maxDeg ≤ 15 * P.L2 * d := by
      calc P.L * G.maxDeg ≤ P.L * (3 * P.L2 * P.w) := Nat.mul_le_mul_left P.L hdeg
        _ = 3 * P.L2 * (P.L * P.w) := by ring
        _ ≤ 3 * P.L2 * (5 * d) := Nat.mul_le_mul_left (3 * P.L2) hLw_le
        _ = 15 * P.L2 * d := by ring
    have h2 : P.L * G.maxDeg ^ 2 ≤ 450 * d ^ 2 := by
      have hsq := Nat.pow_le_pow_left h1 2
      have hL2sq := P.L2_sq_le_two_mul_L
      have h3 : P.L * (P.L * G.maxDeg ^ 2) ≤ P.L * (450 * d ^ 2) := by
        calc P.L * (P.L * G.maxDeg ^ 2) = (P.L * G.maxDeg) ^ 2 := by ring
          _ ≤ (15 * P.L2 * d) ^ 2 := hsq
          _ = 225 * P.L2 ^ 2 * d ^ 2 := by ring
          _ ≤ 225 * (2 * P.L) * d ^ 2 :=
              Nat.mul_le_mul_right (d ^ 2) (Nat.mul_le_mul_left 225 hL2sq)
          _ = P.L * (450 * d ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h3 P.L_pos
    have h5 : P.L ^ 5 * G.maxDeg ^ 10 ≤ 450 ^ 5 * d ^ 10 := by
      calc P.L ^ 5 * G.maxDeg ^ 10 = (P.L * G.maxDeg ^ 2) ^ 5 := by ring
        _ ≤ (450 * d ^ 2) ^ 5 := Nat.pow_le_pow_left h2 5
        _ = 450 ^ 5 * d ^ 10 := by ring
    have hconst : 450 ^ 5 * 8 ≤ 16 ^ 9 * 4096 := by norm_num
    have hL2_4096 : 4096 ≤ P.L ^ 2 := by nlinarith
    have hrhs : 450 ^ 5 * d ^ 10 ≤ P.L ^ 5 * G.edgeCount ^ 9 := by
      calc 450 ^ 5 * d ^ 10 = 450 ^ 5 * d * d ^ 9 := by ring
        _ ≤ 450 ^ 5 * (8 * P.L ^ 3) * d ^ 9 :=
            Nat.mul_le_mul_right (d ^ 9) (Nat.mul_le_mul_left (450 ^ 5) (le_of_lt hd_lt))
        _ = (450 ^ 5 * 8) * P.L ^ 3 * d ^ 9 := by ring
        _ ≤ (16 ^ 9 * 4096) * P.L ^ 3 * d ^ 9 :=
            Nat.mul_le_mul_right (d ^ 9) (Nat.mul_le_mul_right (P.L ^ 3) hconst)
        _ ≤ (16 ^ 9 * P.L ^ 2) * P.L ^ 3 * d ^ 9 :=
            Nat.mul_le_mul_right (d ^ 9) (Nat.mul_le_mul_right (P.L ^ 3) (Nat.mul_le_mul_left _ hL2_4096))
        _ = P.L ^ 5 * (16 * d) ^ 9 := by ring
        _ ≤ P.L ^ 5 * G.edgeCount ^ 9 := Nat.mul_le_mul_left (P.L ^ 5) (Nat.pow_le_pow_left hEge 9)
    exact Nat.le_of_mul_le_mul_left (le_trans h5 hrhs) (pow_pos P.L_pos 5)
  have hceil_of_pow : ∀ {a b : ℕ}, a ^ 10 ≤ b ^ 9 → a ≤ Nat.ceil ((b : ℝ) ^ ((9 : ℝ) / 10)) := by
    intro a b hle
    have hreal : (a : ℝ) ≤ (b : ℝ) ^ ((9 : ℝ) / 10) := by
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hr : ((a : ℝ) ^ (10 : ℕ)) ≤ (b : ℝ) ^ (9 : ℕ) := by exact_mod_cast hle
      have hr' : (a : ℝ) ^ (10 : ℝ) ≤ ((b : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℝ) := by
        rw [← Real.rpow_mul hb0, show (9 : ℝ) / 10 * 10 = 9 by norm_num,
          show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]; exact hr
      exact (Real.rpow_le_rpow_iff ha0 (Real.rpow_nonneg hb0 _) (by norm_num)).mp hr'
    exact_mod_cast le_trans hreal (Nat.le_ceil _)
  have hfix10 := hpow_bound (mergedBaileyBTN_maxDeg_le P true _) hEfix_ge
  have hgen10 := hpow_bound (mergedBaileyBTN_maxDeg_le P false _) hEgen_ge
  exact ⟨mergedBaileyBTN_isProperTwoColoring P true _, mergedBaileyBTN_isProperTwoColoring P false _,
    hfix10, hgen10, hceil_of_pow hfix10, hceil_of_pow hgen10⟩

end FactoringBTN.MergedBailey
