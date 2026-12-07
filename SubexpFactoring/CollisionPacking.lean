module

public import SubexpFactoring.CauchyKernel
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Deterministic Collision Packing into Packets (OpenAI [378] Lemma D.3)

This module formalizes OpenAI [378] Appendix D.4.2 (Lemma D.3) completely deterministically
over exact natural-number arithmetic (zero floating-point or randomized choices):

1. **Deterministic Method of Conditional Expectations (`greedyLabel`, `greedyLabel_load_bound`):**
   For any bipartite multigraph `(rowOf, colOf)` with `M` edges and max degree `<= Delta`,
   and any label alphabet size `R = r^a >= 1`, the exact integer scaled potential
   `Phi = sum_{e1, e2} rowFactor * colFactor` satisfies the exact averaging identity
   `sum_{c : Fin R} Phi(k+1, update f v c) = R * Phi(k, f)` and initial bound
   `Phi(0) <= M^2 + 2 * M * Delta * R^2`. Choosing the deterministic `argmin` at each
   vertex produces a vertex labeling `(fR, fC)` achieving
   `sum_gamma (R^2 * X_gamma - M)^2 <= 2 * M * Delta * R^4`, and hence
   `R^2 * X_gamma <= 2 * M` for every pair-label `gamma` whenever `2 * R^4 * Delta <= M`.
2. **Base-`r` Coordinate Coding & Binary Bit Assembly (`coordsEquiv`, `natOfBits`):**
   Explicit computable bijections `(Fin a -> Fin r) ≃ Fin (r^a)` and
   `(Fin a -> Bool) -> Fin (2^a)` for deterministic slot orientation.
3. **Explicit Packet Embedding (`PacketPacking`, `buildPacketPacking`):**
   Under Eq. (D.6) (`2 * D_arr^2 * Delta <= M`, `L * D_arr <= M` with `L = 2^a`,
   `D_arr = r^(2*a)`), deterministically embeds all `M` edges injectively into
   `numPkts <= 3 * M / L` packets of `L` slots such that:
   - In every packet and every coordinate `i < a`, the unordered pair of row and column
     symbols is fixed, with bit `i` of the slot specifying their orientation when distinct.
   - For every coordinate `i < a` and symbol `g : Fin r`, at most `3 * M / r` real ports
     on each side belong to vertices with symbol `g`.
   - **Strict Bit-`i` Locality (`pkt_local_of_sub_eq_t`) & Crossing Characterization
     (`pkt_crossing_iff`):** For any `t in gridS 2 a \ {0}` with `i = intVal 2 t < a`,
     `y - x = t` flips bit `i` (`rowSym = colSym`), while crossing pairs satisfy
     `rowSym != colSym <-> (pktPair i).1 != (pktPair i).2 /\ testBit x i = testBit y i`.
-/

@[expose] public section

namespace SubexpFactoring.CollisionPacking

open scoped BigOperators
open SubexpFactoring.CauchyKernel

/-! ### 1. Deterministic `argmin` over `Fin R` and Base-`r` / Binary Codings -/

/-- Deterministic `argmin` over `Fin R` (`0 < R`), returning the smallest index achieving the
minimum value of `score`. -/
def argminFinAux {R : ℕ} (score : Fin R → ℕ) : ∀ (k : ℕ), k < R → Fin R
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
    let best := argminFinAux score k (Nat.lt_of_succ_lt hk)
    let cur : Fin R := ⟨k + 1, hk⟩
    if score cur < score best then cur else best

private lemma argminFinAux_le {R : ℕ} (score : Fin R → ℕ) :
    ∀ (k : ℕ) (hk : k < R) (c : Fin R), c.val ≤ k → score (argminFinAux score k hk) ≤ score c
  | 0, hk, c, hc => by
    have h0 : c = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
    subst h0
    simp [argminFinAux]
  | k + 1, hk, c, hc => by
    unfold argminFinAux
    dsimp only
    by_cases hlt : score ⟨k + 1, hk⟩ < score (argminFinAux score k (Nat.lt_of_succ_lt hk))
    · simp only [hlt, ↓reduceIte]
      by_cases hck : c.val ≤ k
      · exact le_trans (le_of_lt hlt) (argminFinAux_le score k (Nat.lt_of_succ_lt hk) c hck)
      · have hceq : c = ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [hceq]
    · simp only [hlt, ↓reduceIte]
      by_cases hck : c.val ≤ k
      · exact argminFinAux_le score k (Nat.lt_of_succ_lt hk) c hck
      · have hceq : c = ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [hceq]
        omega

/-- Deterministic `argmin` over all `c : Fin R` (`0 < R`). -/
def argminFin {R : ℕ} (hR : 0 < R) (score : Fin R → ℕ) : Fin R :=
  argminFinAux score (R - 1) (Nat.sub_lt hR Nat.one_pos)

theorem argminFin_le {R : ℕ} (hR : 0 < R) (score : Fin R → ℕ) (c : Fin R) :
    score (argminFin hR score) ≤ score c :=
  argminFinAux_le score (R - 1) (Nat.sub_lt hR Nat.one_pos) c (Nat.le_sub_one_of_lt c.isLt)

theorem mul_score_argminFin_le_sum {R : ℕ} (hR : 0 < R) (score : Fin R → ℕ) :
    R * score (argminFin hR score) ≤ ∑ c : Fin R, score c := by
  calc R * score (argminFin hR score)
      = ∑ _c : Fin R, score (argminFin hR score) := by simp
    _ ≤ ∑ c : Fin R, score c := Finset.sum_le_sum (fun c _ => argminFin_le hR score c)

/-- Base-`r` encoding `(Fin a -> Fin r) -> N`. -/
def encodeCoords (r : ℕ) : ∀ {a : ℕ}, (Fin a → Fin r) → ℕ
  | 0, _ => 0
  | _ + 1, f => (f ⟨0, Nat.zero_lt_succ _⟩).val + r * encodeCoords r (fun i => f i.succ)

lemma encodeCoords_lt (r : ℕ) : ∀ {a : ℕ} (f : Fin a → Fin r), encodeCoords r f < r ^ a
  | 0, _ => by simp [encodeCoords]
  | a + 1, f => by
    unfold encodeCoords
    have h1 := (f ⟨0, Nat.zero_lt_succ a⟩).isLt
    have h2 := encodeCoords_lt r (fun i => f i.succ)
    rw [pow_succ']
    have hr : 1 ≤ r := by omega
    nlinarith

/-- Base-`r` decoding `N -> (Fin a -> Fin r)` for `0 < r`. -/
def decodeCoords (r : ℕ) (hr : 0 < r) : ∀ (a : ℕ), ℕ → (Fin a → Fin r)
  | 0, _ => Fin.elim0
  | a + 1, n => Fin.cons ⟨n % r, Nat.mod_lt n hr⟩ (decodeCoords r hr a (n / r))

lemma decodeCoords_encodeCoords (r : ℕ) (hr : 0 < r) :
    ∀ {a : ℕ} (f : Fin a → Fin r), decodeCoords r hr a (encodeCoords r f) = f
  | 0, f => by ext i; exact Fin.elim0 i
  | a + 1, f => by
    unfold encodeCoords decodeCoords
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      apply Fin.ext
      change ((f ⟨0, Nat.zero_lt_succ a⟩).val + r * encodeCoords r (fun k => f k.succ)) % r = (f 0).val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f ⟨0, Nat.zero_lt_succ a⟩).isLt]
      rfl
    · intro j
      simp only [Fin.cons_succ]
      rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (f ⟨0, Nat.zero_lt_succ a⟩).isLt, zero_add]
      exact congrFun (decodeCoords_encodeCoords r hr (fun k => f k.succ)) j

lemma encodeCoords_decodeCoords (r : ℕ) (hr : 0 < r) :
    ∀ {a : ℕ} {n : ℕ}, n < r ^ a → encodeCoords r (decodeCoords r hr a n) = n
  | 0, n, hn => by simp only [pow_zero] at hn; simp [encodeCoords]; omega
  | a + 1, n, hn => by
    unfold decodeCoords encodeCoords
    simp only [Fin.cons_succ]
    have hdiv : n / r < r ^ a := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    rw [encodeCoords_decodeCoords r hr hdiv]
    exact Nat.mod_add_div n r

/-- Explicit computable equivalence `(Fin a -> Fin r) ≃ Fin (r ^ a)` for `0 < r`. -/
def coordsEquiv (r : ℕ) (hr : 0 < r) (a : ℕ) : (Fin a → Fin r) ≃ Fin (r ^ a) where
  toFun f := ⟨encodeCoords r f, encodeCoords_lt r f⟩
  invFun n := decodeCoords r hr a n.val
  left_inv f := decodeCoords_encodeCoords r hr f
  right_inv n := Fin.ext (encodeCoords_decodeCoords r hr n.isLt)

/-- Assemble a bit-vector `Fin a -> Bool` into a natural number `< 2 ^ a`. -/
def natOfBits : ∀ {a : ℕ}, (Fin a → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + 2 * natOfBits (fun i => f i.succ)

lemma natOfBits_lt : ∀ {a : ℕ} (f : Fin a → Bool), natOfBits f < 2 ^ a
  | 0, _ => by simp [natOfBits]
  | a + 1, f => by
    unfold natOfBits
    have h := natOfBits_lt (fun i => f i.succ)
    rw [pow_succ']
    split_ifs <;> omega

lemma testBit_natOfBits : ∀ {a : ℕ} (f : Fin a → Bool) (i : Fin a),
    (natOfBits f).testBit i.val = f i
  | 0, _, i => Fin.elim0 i
  | a + 1, f, i => by
    unfold natOfBits
    refine Fin.cases ?_ ?_ i
    · change ((if f ⟨0, Nat.zero_lt_succ a⟩ then 1 else 0) + 2 * natOfBits (fun k => f k.succ)).testBit 0 =
        f ⟨0, Nat.zero_lt_succ a⟩
      rw [Nat.testBit_zero]
      cases h : f ⟨0, Nat.zero_lt_succ a⟩ <;> simp
    · intro j
      change ((if f ⟨0, Nat.zero_lt_succ a⟩ then 1 else 0) + 2 * natOfBits (fun k => f k.succ)).testBit (j.val + 1) = _
      rw [Nat.testBit_succ]
      have hdiv : ((if f ⟨0, Nat.zero_lt_succ a⟩ then 1 else 0) + 2 * natOfBits (fun k => f k.succ)) / 2 =
          natOfBits (fun k => f k.succ) := by
        cases f ⟨0, Nat.zero_lt_succ a⟩ <;> simp; omega
      rw [hdiv]
      exact testBit_natOfBits (fun k => f k.succ) j

lemma natOfBits_inj {a : ℕ} {f g : Fin a → Bool} (h : natOfBits f = natOfBits g) : f = g := by
  funext i
  rw [← testBit_natOfBits f i, ← testBit_natOfBits g i, h]

/-! ### 2. Deterministic Conditional-Expectation Labeling (OpenAI [378] Lemma D.3, Part 1) -/

section GreedyLabeling

variable {nRow nCol M : ℕ}

/-- Scaled single-side agreement weight (`R * P[f(u1) = f(u2) | first k vertices fixed]`) in `N`. -/
def sideFactor (R : ℕ) {n : ℕ} (k : ℕ) (f : Fin n → Fin R) (u1 u2 : Fin n) : ℕ :=
  if u1 = u2 then R
  else if u1.val < k ∧ u2.val < k then (if f u1 = f u2 then R else 0)
  else 1

/-- Exact integer scaled conditional expectation `R^2 * E[sum_{e1, e2} 1_{label(e1) = label(e2)}]`. -/
def phiPotential (R : ℕ) (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (kRow kCol : ℕ) (fR : Fin nRow → Fin R) (fC : Fin nCol → Fin R) : ℕ :=
  ∑ e1 : Fin M, ∑ e2 : Fin M,
    sideFactor R kRow fR (rowOf e1) (rowOf e2) * sideFactor R kCol fC (colOf e1) (colOf e2)

/-- Exact averaging identity for `sideFactor` when advancing vertex `k` over all `c : Fin R`. -/
lemma sum_sideFactor_update {R n : ℕ} (k : ℕ) (hk : k < n) (f : Fin n → Fin R) (u1 u2 : Fin n) :
    ∑ c : Fin R, sideFactor R (k + 1) (Function.update f ⟨k, hk⟩ c) u1 u2 =
      R * sideFactor R k f u1 u2 := by
  unfold sideFactor
  by_cases heq : u1 = u2
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    by_cases hboth : u1.val < k ∧ u2.val < k
    · have hboth1 : u1.val < k + 1 ∧ u2.val < k + 1 := ⟨by omega, by omega⟩
      have hne1 : u1 ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : u2 ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hboth, hboth1, Function.update_of_ne hne1, Function.update_of_ne hne2]
    · simp only [hboth, ↓reduceIte, mul_one]
      by_cases hboth1 : u1.val < k + 1 ∧ u2.val < k + 1
      · simp only [ite_eq_left hboth1]
        by_cases hu1k : u1.val = k
        · have hu1 : u1 = ⟨k, hk⟩ := Fin.ext hu1k
          have hu2_lt : u2.val < k := by
            by_contra hge
            have hu2 : u2 = ⟨k, hk⟩ := Fin.ext (by omega)
            exact heq (hu1.trans hu2.symm)
          have hne2 : u2 ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [hu1, Function.update_self, Function.update_of_ne hne2]
          rw [Finset.sum_ite_eq' Finset.univ (f u2) (fun _ => R)]
          simp
        · have hu1_lt : u1.val < k := by omega
          have hu2k : u2.val = k := by omega
          have hu2 : u2 = ⟨k, hk⟩ := Fin.ext hu2k
          have hne1 : u1 ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [hu2, Function.update_self, Function.update_of_ne hne1]
          rw [Finset.sum_ite_eq Finset.univ (f u1) (fun _ => R)]
          simp
      · simp only [ite_eq_right hboth1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

lemma sum_phi_row_update {R : ℕ} (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (k : ℕ) (hk : k < nRow) (kCol : ℕ) (fR : Fin nRow → Fin R) (fC : Fin nCol → Fin R) :
    ∑ c : Fin R, phiPotential R rowOf colOf (k + 1) kCol (Function.update fR ⟨k, hk⟩ c) fC =
      R * phiPotential R rowOf colOf k kCol fR fC := by
  unfold phiPotential
  rw [Finset.mul_sum]
  calc ∑ c : Fin R, ∑ e1 : Fin M, ∑ e2 : Fin M,
          sideFactor R (k + 1) (Function.update fR ⟨k, hk⟩ c) (rowOf e1) (rowOf e2) *
            sideFactor R kCol fC (colOf e1) (colOf e2)
      = ∑ e1 : Fin M, ∑ c : Fin R, ∑ e2 : Fin M,
          sideFactor R (k + 1) (Function.update fR ⟨k, hk⟩ c) (rowOf e1) (rowOf e2) *
            sideFactor R kCol fC (colOf e1) (colOf e2) := Finset.sum_comm
    _ = ∑ e1 : Fin M, ∑ e2 : Fin M, ∑ c : Fin R,
          sideFactor R (k + 1) (Function.update fR ⟨k, hk⟩ c) (rowOf e1) (rowOf e2) *
            sideFactor R kCol fC (colOf e1) (colOf e2) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ e1 : Fin M, R * ∑ e2 : Fin M,
          sideFactor R k fR (rowOf e1) (rowOf e2) *
            sideFactor R kCol fC (colOf e1) (colOf e2) := by
        refine Finset.sum_congr rfl (fun e1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e2 _ => ?_)
        rw [← Finset.sum_mul, sum_sideFactor_update, mul_assoc]

lemma sum_phi_col_update {R : ℕ} (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (kRow : ℕ) (l : ℕ) (hl : l < nCol) (fR : Fin nRow → Fin R) (fC : Fin nCol → Fin R) :
    ∑ c : Fin R, phiPotential R rowOf colOf kRow (l + 1) fR (Function.update fC ⟨l, hl⟩ c) =
      R * phiPotential R rowOf colOf kRow l fR fC := by
  unfold phiPotential
  rw [Finset.mul_sum]
  calc ∑ c : Fin R, ∑ e1 : Fin M, ∑ e2 : Fin M,
          sideFactor R kRow fR (rowOf e1) (rowOf e2) *
            sideFactor R (l + 1) (Function.update fC ⟨l, hl⟩ c) (colOf e1) (colOf e2)
      = ∑ e1 : Fin M, ∑ c : Fin R, ∑ e2 : Fin M,
          sideFactor R kRow fR (rowOf e1) (rowOf e2) *
            sideFactor R (l + 1) (Function.update fC ⟨l, hl⟩ c) (colOf e1) (colOf e2) := Finset.sum_comm
    _ = ∑ e1 : Fin M, ∑ e2 : Fin M, ∑ c : Fin R,
          sideFactor R kRow fR (rowOf e1) (rowOf e2) *
            sideFactor R (l + 1) (Function.update fC ⟨l, hl⟩ c) (colOf e1) (colOf e2) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ e1 : Fin M, R * ∑ e2 : Fin M,
          sideFactor R kRow fR (rowOf e1) (rowOf e2) *
            sideFactor R l fC (colOf e1) (colOf e2) := by
        refine Finset.sum_congr rfl (fun e1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e2 _ => ?_)
        rw [← Finset.mul_sum, sum_sideFactor_update]
        ring

/-- Deterministic greedy labeling of the first `k` row vertices. -/
def greedyRowLoop (R : ℕ) (hR : 0 < R) (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol) :
    ∀ (k : ℕ), k ≤ nRow → (Fin nRow → Fin R)
  | 0, _ => fun _ => ⟨0, hR⟩
  | k + 1, hk =>
    let prev := greedyRowLoop R hR rowOf colOf k (Nat.le_of_succ_le hk)
    let cBest := argminFin hR (fun c =>
      phiPotential R rowOf colOf (k + 1) 0 (Function.update prev ⟨k, hk⟩ c) (fun _ => ⟨0, hR⟩))
    Function.update prev ⟨k, hk⟩ cBest

/-- Deterministic greedy labeling of the first `l` column vertices after all row vertices are labeled. -/
def greedyColLoop (R : ℕ) (hR : 0 < R) (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (fR : Fin nRow → Fin R) : ∀ (l : ℕ), l ≤ nCol → (Fin nCol → Fin R)
  | 0, _ => fun _ => ⟨0, hR⟩
  | l + 1, hl =>
    let prev := greedyColLoop R hR rowOf colOf fR l (Nat.le_of_succ_le hl)
    let cBest := argminFin hR (fun c =>
      phiPotential R rowOf colOf nRow (l + 1) fR (Function.update prev ⟨l, hl⟩ c))
    Function.update prev ⟨l, hl⟩ cBest

lemma greedyRowLoop_phi_le (R : ℕ) (hR : 0 < R) (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol) :
    ∀ (k : ℕ) (hk : k ≤ nRow),
      phiPotential R rowOf colOf k 0 (greedyRowLoop R hR rowOf colOf k hk) (fun _ => ⟨0, hR⟩) ≤
        phiPotential R rowOf colOf 0 0 (fun _ => ⟨0, hR⟩) (fun _ => ⟨0, hR⟩)
  | 0, _ => le_rfl
  | k + 1, hk => by
    unfold greedyRowLoop
    dsimp only
    set prev := greedyRowLoop R hR rowOf colOf k (Nat.le_of_succ_le hk)
    have hstep :
        R * phiPotential R rowOf colOf (k + 1) 0
              (Function.update prev ⟨k, hk⟩
                (argminFin hR (fun c =>
                  phiPotential R rowOf colOf (k + 1) 0 (Function.update prev ⟨k, hk⟩ c)
                    (fun _ => ⟨0, hR⟩))))
              (fun _ => ⟨0, hR⟩) ≤
          R * phiPotential R rowOf colOf k 0 prev (fun _ => ⟨0, hR⟩) := by
      calc _ ≤ ∑ c : Fin R,
                phiPotential R rowOf colOf (k + 1) 0 (Function.update prev ⟨k, hk⟩ c) (fun _ => ⟨0, hR⟩) :=
              mul_score_argminFin_le_sum hR _
        _ = R * phiPotential R rowOf colOf k 0 prev (fun _ => ⟨0, hR⟩) :=
              sum_phi_row_update rowOf colOf k hk 0 prev _
    exact le_trans (Nat.le_of_mul_le_mul_left hstep hR)
      (greedyRowLoop_phi_le R hR rowOf colOf k (Nat.le_of_succ_le hk))

lemma greedyColLoop_phi_le (R : ℕ) (hR : 0 < R) (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (fR : Fin nRow → Fin R) :
    ∀ (l : ℕ) (hl : l ≤ nCol),
      phiPotential R rowOf colOf nRow l fR (greedyColLoop R hR rowOf colOf fR l hl) ≤
        phiPotential R rowOf colOf nRow 0 fR (fun _ => ⟨0, hR⟩)
  | 0, _ => le_rfl
  | l + 1, hl => by
    unfold greedyColLoop
    dsimp only
    set prev := greedyColLoop R hR rowOf colOf fR l (Nat.le_of_succ_le hl)
    have hstep :
        R * phiPotential R rowOf colOf nRow (l + 1) fR
              (Function.update prev ⟨l, hl⟩
                (argminFin hR (fun c =>
                  phiPotential R rowOf colOf nRow (l + 1) fR (Function.update prev ⟨l, hl⟩ c)))) ≤
          R * phiPotential R rowOf colOf nRow l fR prev := by
      calc _ ≤ ∑ c : Fin R,
                phiPotential R rowOf colOf nRow (l + 1) fR (Function.update prev ⟨l, hl⟩ c) :=
              mul_score_argminFin_le_sum hR _
        _ = R * phiPotential R rowOf colOf nRow l fR prev :=
              sum_phi_col_update rowOf colOf nRow l hl fR prev
    exact le_trans (Nat.le_of_mul_le_mul_left hstep hR)
      (greedyColLoop_phi_le R hR rowOf colOf fR l (Nat.le_of_succ_le hl))

/-- Complete deterministic conditional-expectation labeling `(fR, fC)` of all vertices. -/
def greedyLabel (R : ℕ) (hR : 0 < R) (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol) :
    (Fin nRow → Fin R) × (Fin nCol → Fin R) :=
  let fR := greedyRowLoop R hR rowOf colOf nRow le_rfl
  let fC := greedyColLoop R hR rowOf colOf fR nCol le_rfl
  (fR, fC)

/-- Pair-label edge load `X_gamma` for a pair of vertex labels `gamma : Fin R x Fin R`. -/
def pairLoad {R : ℕ} (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (fR : Fin nRow → Fin R) (fC : Fin nCol → Fin R) (γ : Fin R × Fin R) : ℕ :=
  (Finset.univ.filter (fun e : Fin M => fR (rowOf e) = γ.1 ∧ fC (colOf e) = γ.2)).card

lemma sum_pairLoad_eq_M {R : ℕ} (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (fR : Fin nRow → Fin R) (fC : Fin nCol → Fin R) :
    ∑ γ : Fin R × Fin R, pairLoad rowOf colOf fR fC γ = M := by
  unfold pairLoad
  have h := Finset.card_eq_sum_card_fiberwise (f := fun e : Fin M => (fR (rowOf e), fC (colOf e)))
    (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin R × Fin R)))
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  congr 1

lemma phiPotential_final_eq {R : ℕ} (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (fR : Fin nRow → Fin R) (fC : Fin nCol → Fin R) :
    phiPotential R rowOf colOf nRow nCol fR fC =
      R ^ 2 * ∑ γ : Fin R × Fin R, (pairLoad rowOf colOf fR fC γ) ^ 2 := by
  have hsf : ∀ {n : ℕ} (f : Fin n → Fin R) (u1 u2 : Fin n),
      sideFactor R n f u1 u2 = if f u1 = f u2 then R else 0 := by
    intro n f u1 u2
    unfold sideFactor
    by_cases heq : u1 = u2
    · subst heq; simp
    · simp [heq, u1.isLt, u2.isLt]
  unfold phiPotential
  simp_rw [hsf]
  have hterm : ∀ e1 e2 : Fin M,
      (if fR (rowOf e1) = fR (rowOf e2) then R else 0) *
          (if fC (colOf e1) = fC (colOf e2) then R else 0) =
        R ^ 2 * (if fR (rowOf e1) = fR (rowOf e2) ∧ fC (colOf e1) = fC (colOf e2) then 1 else 0) := by
    intro e1 e2
    by_cases h1 : fR (rowOf e1) = fR (rowOf e2) <;>
      by_cases h2 : fC (colOf e1) = fC (colOf e2) <;> simp [h1, h2, sq]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum_sq : ∀ γ : Fin R × Fin R,
      (pairLoad rowOf colOf fR fC γ) ^ 2 =
        ∑ e1 ∈ Finset.univ.filter (fun e : Fin M => fR (rowOf e) = γ.1 ∧ fC (colOf e) = γ.2),
          ∑ e2 ∈ Finset.univ.filter (fun e : Fin M => fR (rowOf e) = γ.1 ∧ fC (colOf e) = γ.2),
            (1 : ℕ) := by
    intro γ
    unfold pairLoad
    simp [sq]
  simp_rw [hsum_sq]
  have hpair_eq : ∀ γ : Fin R × Fin R,
      (∑ e1 ∈ Finset.univ.filter (fun e : Fin M => fR (rowOf e) = γ.1 ∧ fC (colOf e) = γ.2),
        ∑ e2 ∈ Finset.univ.filter (fun e : Fin M => fR (rowOf e) = γ.1 ∧ fC (colOf e) = γ.2), (1 : ℕ)) =
      ∑ e1 ∈ Finset.univ.filter (fun e : Fin M => fR (rowOf e) = γ.1 ∧ fC (colOf e) = γ.2),
        ∑ e2 : Fin M, if fR (rowOf e1) = fR (rowOf e2) ∧ fC (colOf e1) = fC (colOf e2) then 1 else 0 := by
    intro γ
    refine Finset.sum_congr rfl (fun e1 he1 => ?_)
    have h1 := (Finset.mem_filter.mp he1).2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e2 _ => ?_)
    simp [h1.1, h1.2, eq_comm]
  simp_rw [hpair_eq]
  symm
  have hpart := Finset.sum_fiberwise_of_maps_to
    (g := fun e : Fin M => (fR (rowOf e), fC (colOf e)))
    (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin R × Fin R)))
    (fun _ _ => Finset.mem_univ _)
    (fun e1 => ∑ e2 : Fin M, if fR (rowOf e1) = fR (rowOf e2) ∧ fC (colOf e1) = fC (colOf e2) then 1 else 0)
  rw [← hpart]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e; simp [Prod.ext_iff]

lemma phiPotential_init_le {R Delta : ℕ}
    (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (hDegR : ∀ u : Fin nRow, (Finset.univ.filter (fun e : Fin M => rowOf e = u)).card ≤ Delta)
    (hDegC : ∀ v : Fin nCol, (Finset.univ.filter (fun e : Fin M => colOf e = v)).card ≤ Delta)
    (fR0 : Fin nRow → Fin R) (fC0 : Fin nCol → Fin R) :
    phiPotential R rowOf colOf 0 0 fR0 fC0 ≤ M ^ 2 + 2 * M * Delta * R ^ 2 := by
  unfold phiPotential sideFactor
  have hpt : ∀ e1 e2 : Fin M,
      (if rowOf e1 = rowOf e2 then R else 1) * (if colOf e1 = colOf e2 then R else 1) ≤
        1 + (if rowOf e1 = rowOf e2 then R ^ 2 else 0) + (if colOf e1 = colOf e2 then R ^ 2 else 0) := by
    intro e1 e2
    by_cases h1 : rowOf e1 = rowOf e2 <;> by_cases h2 : colOf e1 = colOf e2
    · simp only [h1, h2, ↓reduceIte]; nlinarith [sq_nonneg R]
    · simp only [h1, h2, ↓reduceIte, mul_one, add_zero]
      have : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_self R
      omega
    · simp only [h1, h2, ↓reduceIte, one_mul, add_zero]
      have : R ≤ R ^ 2 := by rw [sq]; exact Nat.le_mul_self R
      omega
    · simp [h1, h2]
  calc ∑ e1 : Fin M, ∑ e2 : Fin M,
        (if rowOf e1 = rowOf e2 then R else if (rowOf e1).val < 0 ∧ (rowOf e2).val < 0 then
          (if fR0 (rowOf e1) = fR0 (rowOf e2) then R else 0) else 1) *
        (if colOf e1 = colOf e2 then R else if (colOf e1).val < 0 ∧ (colOf e2).val < 0 then
          (if fC0 (colOf e1) = fC0 (colOf e2) then R else 0) else 1)
      = ∑ e1 : Fin M, ∑ e2 : Fin M,
          (if rowOf e1 = rowOf e2 then R else 1) * (if colOf e1 = colOf e2 then R else 1) := by
        refine Finset.sum_congr rfl (fun e1 _ => Finset.sum_congr rfl (fun e2 _ => by simp))
    _ ≤ ∑ e1 : Fin M, ∑ e2 : Fin M,
          (1 + (if rowOf e1 = rowOf e2 then R ^ 2 else 0) + (if colOf e1 = colOf e2 then R ^ 2 else 0)) :=
        Finset.sum_le_sum (fun e1 _ => Finset.sum_le_sum (fun e2 _ => hpt e1 e2))
    _ = M ^ 2 +
        (∑ e1 : Fin M, ∑ e2 : Fin M, if rowOf e1 = rowOf e2 then R ^ 2 else 0) +
        (∑ e1 : Fin M, ∑ e2 : Fin M, if colOf e1 = colOf e2 then R ^ 2 else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, sq]
    _ ≤ M ^ 2 + M * (Delta * R ^ 2) + M * (Delta * R ^ 2) := by
        have hsumR : ∑ e1 : Fin M, ∑ e2 : Fin M, (if rowOf e1 = rowOf e2 then R ^ 2 else 0) ≤
            M * (Delta * R ^ 2) := by
          calc ∑ e1 : Fin M, ∑ e2 : Fin M, (if rowOf e1 = rowOf e2 then R ^ 2 else 0)
              = ∑ e1 : Fin M, (Finset.univ.filter (fun e2 : Fin M => rowOf e2 = rowOf e1)).card * R ^ 2 := by
                refine Finset.sum_congr rfl (fun e1 _ => ?_)
                rw [← Finset.sum_filter]
                simp only [Finset.sum_const, smul_eq_mul]
                congr 2; ext e2; simp [eq_comm]
            _ ≤ ∑ _e1 : Fin M, Delta * R ^ 2 :=
                Finset.sum_le_sum (fun e1 _ => Nat.mul_le_mul_right _ (hDegR (rowOf e1)))
            _ = M * (Delta * R ^ 2) := by simp
        have hsumC : ∑ e1 : Fin M, ∑ e2 : Fin M, (if colOf e1 = colOf e2 then R ^ 2 else 0) ≤
            M * (Delta * R ^ 2) := by
          calc ∑ e1 : Fin M, ∑ e2 : Fin M, (if colOf e1 = colOf e2 then R ^ 2 else 0)
              = ∑ e1 : Fin M, (Finset.univ.filter (fun e2 : Fin M => colOf e2 = colOf e1)).card * R ^ 2 := by
                refine Finset.sum_congr rfl (fun e1 _ => ?_)
                rw [← Finset.sum_filter]
                simp only [Finset.sum_const, smul_eq_mul]
                congr 2; ext e2; simp [eq_comm]
            _ ≤ ∑ _e1 : Fin M, Delta * R ^ 2 :=
                Finset.sum_le_sum (fun e1 _ => Nat.mul_le_mul_right _ (hDegC (colOf e1)))
            _ = M * (Delta * R ^ 2) := by simp
        omega
    _ = M ^ 2 + 2 * M * Delta * R ^ 2 := by ring

/-- **OpenAI [378] Lemma D.3 (Deterministic Second-Moment Collision Bound):**
The deterministic conditional-expectation labeling `(fR, fC) = greedyLabel R hR rowOf colOf`
achieves `sum_gamma (R^2 * X_gamma - M)^2 <= 2 * M * Delta * R^4`, and hence
`R^2 * X_gamma <= 2 * M` for every pair-label `gamma` whenever `2 * R^4 * Delta <= M`. -/
theorem greedyLabel_variance_bound {R Delta : ℕ} (hR : 0 < R)
    (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (hDegR : ∀ u : Fin nRow, (Finset.univ.filter (fun e : Fin M => rowOf e = u)).card ≤ Delta)
    (hDegC : ∀ v : Fin nCol, (Finset.univ.filter (fun e : Fin M => colOf e = v)).card ≤ Delta) :
    let lbl := greedyLabel R hR rowOf colOf
    ∑ γ : Fin R × Fin R,
        ((R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) - (M : ℤ)) ^ 2 ≤
      2 * (M : ℤ) * (Delta : ℤ) * (R : ℤ) ^ 4 := by
  intro lbl
  have hphi : R ^ 2 * ∑ γ : Fin R × Fin R, (pairLoad rowOf colOf lbl.1 lbl.2 γ) ^ 2 ≤
      M ^ 2 + 2 * M * Delta * R ^ 2 := by
    rw [← phiPotential_final_eq]
    exact le_trans (greedyColLoop_phi_le R hR rowOf colOf _ nCol le_rfl)
      (le_trans (greedyRowLoop_phi_le R hR rowOf colOf nRow le_rfl)
        (phiPotential_init_le rowOf colOf hDegR hDegC _ _))
  have hsumX : (∑ γ : Fin R × Fin R, (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ)) = (M : ℤ) := by
    exact_mod_cast sum_pairLoad_eq_M rowOf colOf lbl.1 lbl.2
  have hcard : ((Finset.univ : Finset (Fin R × Fin R)).card : ℤ) = (R : ℤ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have hexpand :
      ∑ γ : Fin R × Fin R, ((R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) - (M : ℤ)) ^ 2 =
        (R : ℤ) ^ 2 *
          ((R : ℤ) ^ 2 * (∑ γ : Fin R × Fin R, (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) ^ 2) - (M : ℤ) ^ 2) := by
    have h1 : ∀ γ : Fin R × Fin R,
        ((R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) - (M : ℤ)) ^ 2 =
          (R : ℤ) ^ 4 * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) ^ 2 -
            2 * (R : ℤ) ^ 2 * (M : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) + (M : ℤ) ^ 2 := by
      intro γ; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hsumX, hcard]
    ring
  rw [hexpand]
  have hphi_z :
      (R : ℤ) ^ 2 * (∑ γ : Fin R × Fin R, (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) ^ 2) ≤
        (M : ℤ) ^ 2 + 2 * (M : ℤ) * (Delta : ℤ) * (R : ℤ) ^ 2 := by
    exact_mod_cast hphi
  have hR2_nn : (0 : ℤ) ≤ (R : ℤ) ^ 2 := sq_nonneg _
  nlinarith

theorem greedyLabel_load_bound {R Delta : ℕ} (hR : 0 < R)
    (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (hDegR : ∀ u : Fin nRow, (Finset.univ.filter (fun e : Fin M => rowOf e = u)).card ≤ Delta)
    (hDegC : ∀ v : Fin nCol, (Finset.univ.filter (fun e : Fin M => colOf e = v)).card ≤ Delta)
    (hD6 : 2 * R ^ 4 * Delta ≤ M)
    (γ : Fin R × Fin R) :
    let lbl := greedyLabel R hR rowOf colOf
    R ^ 2 * pairLoad rowOf colOf lbl.1 lbl.2 γ ≤ 2 * M := by
  intro lbl
  have hvar := greedyLabel_variance_bound hR rowOf colOf hDegR hDegC
  have hsingle :
      ((R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) - (M : ℤ)) ^ 2 ≤
        2 * (M : ℤ) * (Delta : ℤ) * (R : ℤ) ^ 4 :=
    le_trans
      (Finset.single_le_sum
        (f := fun γ' : Fin R × Fin R =>
          ((R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ' : ℤ) - (M : ℤ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ γ))
      hvar
  have hM2 : 2 * (M : ℤ) * (Delta : ℤ) * (R : ℤ) ^ 4 ≤ (M : ℤ) ^ 2 := by
    have hD6_z : 2 * (R : ℤ) ^ 4 * (Delta : ℤ) ≤ (M : ℤ) := by exact_mod_cast hD6
    have hM_nn : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
    nlinarith
  have hsq : ((R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) - (M : ℤ)) ^ 2 ≤ (M : ℤ) ^ 2 :=
    le_trans hsingle hM2
  have hle_z : (R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) ≤ 2 * (M : ℤ) := by
    nlinarith [sq_nonneg ((R ^ 2 : ℤ) * (pairLoad rowOf colOf lbl.1 lbl.2 γ : ℤ) - (M : ℤ))]
  exact_mod_cast hle_z

end GreedyLabeling

/-! ### 3. Explicit Packet Embedding & Bit-`i` Locality (OpenAI [378] Lemma D.3, Part 2) -/

/-- Canonical ordered pair `(min u v, max u v)` for an unordered pair of symbols. -/
def canonPair {r : ℕ} (u v : Fin r) : Fin r × Fin r :=
  if u ≤ v then (u, v) else (v, u)

lemma canonPair_le {r : ℕ} (u v : Fin r) : (canonPair u v).1 ≤ (canonPair u v).2 := by
  unfold canonPair
  split_ifs with h
  · exact h
  · exact le_of_not_ge h

/-- Row symbol of slot `x : Fin (2^a)` in coordinate `i : Fin a` for a packet with canonical
coordinate pairs `pktPair`. -/
def pktRowSym {r a : ℕ} (pktPair : Fin a → Fin r × Fin r) (x : Fin (2 ^ a)) (i : Fin a) : Fin r :=
  if x.val.testBit i.val then (pktPair i).2 else (pktPair i).1

/-- Column symbol of slot `y : Fin (2^a)` in coordinate `i : Fin a` for a packet with canonical
coordinate pairs `pktPair`. -/
def pktColSym {r a : ℕ} (pktPair : Fin a → Fin r × Fin r) (y : Fin (2 ^ a)) (i : Fin a) : Fin r :=
  if y.val.testBit i.val then (pktPair i).1 else (pktPair i).2

/-- **Bit-`i` Flip Lemma:** If `t != 0` has `i = intVal 2 t`, then for any
slots `x, y : N` with `y - x = t`, bit `i` of `x` and `y` MUST differ. -/
theorem sub_eq_t_testBit_ne {t : ℤ} (ht0 : t ≠ 0)
    {x y : ℕ} (hsub : (y : ℤ) - (x : ℤ) = t) :
    x.testBit (intVal 2 t) ≠ y.testBit (intVal 2 t) := by
  set i := intVal 2 t
  have hdvd : ((2 : ℤ) ^ i) ∣ t := pow_intVal_dvd_int 2 t
  have hndvd : ¬ (((2 : ℤ) ^ (i + 1)) ∣ t) := by
    intro h
    have hle := (pow_dvd_int_iff_le_intVal Nat.prime_two ht0 (i + 1)).mp h
    omega
  obtain ⟨u, hu⟩ := hdvd
  have hu_odd : u % 2 ≠ 0 := by
    intro h0
    apply hndvd
    obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h0
    refine ⟨w, ?_⟩
    rw [hu, hw, pow_succ]; ring
  have h2i_pos : (0 : ℤ) < (2 : ℤ) ^ i := pow_pos (by norm_num) i
  have hdiv_eq : (y : ℤ) / (2 : ℤ) ^ i - (x : ℤ) / (2 : ℤ) ^ i = u := by
    have h1 : (y : ℤ) = (x : ℤ) + (2 : ℤ) ^ i * u := by linarith
    have h2 : ((x : ℤ) + (2 : ℤ) ^ i * u) / (2 : ℤ) ^ i = (x : ℤ) / (2 : ℤ) ^ i + u := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt h2i_pos)]
    rw [h1, h2]; ring
  have hpar : ((y / 2 ^ i : ℕ) : ℤ) % 2 ≠ ((x / 2 ^ i : ℕ) : ℤ) % 2 := by
    have h1 : ((y / 2 ^ i : ℕ) : ℤ) = (y : ℤ) / (2 : ℤ) ^ i := by exact_mod_cast rfl
    have h2 : ((x / 2 ^ i : ℕ) : ℤ) = (x : ℤ) / (2 : ℤ) ^ i := by exact_mod_cast rfl
    rw [h1, h2]
    intro heq
    apply hu_odd
    have hsub_eq : u = (y : ℤ) / (2 : ℤ) ^ i - (x : ℤ) / (2 : ℤ) ^ i := hdiv_eq.symm
    rw [hsub_eq, Int.sub_emod, heq, sub_self, Int.zero_emod]
  intro htb
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at htb
  have hmod_eq : (x / 2 ^ i) % 2 = (y / 2 ^ i) % 2 := by
    have hlt1 : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hlt2 : (y / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have := decide_eq_decide.mp htb
    omega
  apply hpar
  exact_mod_cast hmod_eq.symm

/-- **Strict Bit-`i` Locality Theorem:** For any packet template `pktPair`, any `t != 0` with
`i = intVal 2 t < a`, and any slots `x, y : Fin (2^a)` with `y - x = t`, the row symbol at `x`
and column symbol at `y` in coordinate `i` are GUARANTEED EQUAL (`W(t)` is strictly local!). -/
theorem pkt_local_of_sub_eq_t {r a : ℕ} (pktPair : Fin a → Fin r × Fin r)
    {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y : Fin (2 ^ a)} (hsub : (y.val : ℤ) - (x.val : ℤ) = t) :
    pktRowSym pktPair x ⟨intVal 2 t, hi⟩ = pktColSym pktPair y ⟨intVal 2 t, hi⟩ := by
  have hne := sub_eq_t_testBit_ne ht0 hsub
  unfold pktRowSym pktColSym
  cases hx : x.val.testBit (intVal 2 t) <;> cases hy : y.val.testBit (intVal 2 t)
  · exact absurd (hx.trans hy.symm) hne
  · rfl
  · rfl
  · exact absurd (hx.trans hy.symm) hne

/-- **Exact Crossing Characterization:** `rowSym(x) != colSym(y)` in coordinate `i` iff the
packet's two symbols in coordinate `i` are distinct AND `x` and `y` agree in bit `i`. -/
theorem pkt_crossing_iff {r a : ℕ} (pktPair : Fin a → Fin r × Fin r)
    (x y : Fin (2 ^ a)) (i : Fin a) :
    pktRowSym pktPair x i ≠ pktColSym pktPair y i ↔
      (pktPair i).1 ≠ (pktPair i).2 ∧ x.val.testBit i.val = y.val.testBit i.val := by
  unfold pktRowSym pktColSym
  cases hx : x.val.testBit i.val <;> cases hy : y.val.testBit i.val
  · simp
  · simp
  · simp
  · simp [ne_comm]

/-- A complete Lemma D.3 packet packing of a bipartite multigraph `(rowOf, colOf)` into packets
of `2 ^ a` slots with alphabet size `r`. -/
structure PacketPacking {nRow nCol M : ℕ} (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    (r a : ℕ) where
  symRow : Fin nRow → Fin a → Fin r
  symCol : Fin nCol → Fin a → Fin r
  numPkts : ℕ
  pktPair : Fin numPkts → Fin a → Fin r × Fin r
  pktPair_le : ∀ pkt i, (pktPair pkt i).1 ≤ (pktPair pkt i).2
  edgePkt : Fin M → Fin numPkts
  edgeSlot : Fin M → Fin (2 ^ a)
  edge_inj : Function.Injective (fun e => (edgePkt e, edgeSlot e))
  edge_rowSym_eq : ∀ e i, symRow (rowOf e) i = pktRowSym (pktPair (edgePkt e)) (edgeSlot e) i
  edge_colSym_eq : ∀ e i, symCol (colOf e) i = pktColSym (pktPair (edgePkt e)) (edgeSlot e) i
  numPkts_mul_L_le : numPkts * 2 ^ a ≤ 3 * M
  rowPorts_card_le : ∀ (i : Fin a) (g : Fin r),
    (Finset.univ.filter (fun e : Fin M => symRow (rowOf e) i = g)).card * r ≤ 3 * M
  colPorts_card_le : ∀ (i : Fin a) (g : Fin r),
    (Finset.univ.filter (fun e : Fin M => symCol (colOf e) i = g)).card * r ≤ 3 * M

/-- For a fixed pair-label `(α, β)` and within-block index `k : Fin (2^a)`, build the
orientation pair-label `(α', β')` whose canonical unordered template equals `canonPair (α i) (β i)`. -/
def orientPair {r a : ℕ} (α β : Fin a → Fin r) (k : Fin (2 ^ a)) :
    (Fin a → Fin r) × (Fin a → Fin r) :=
  (fun i =>
    if α i = β i then α i
    else if k.val.testBit i.val then (canonPair (α i) (β i)).2 else (canonPair (α i) (β i)).1,
   fun i =>
    if α i = β i then α i
    else if k.val.testBit i.val then (canonPair (α i) (β i)).1 else (canonPair (α i) (β i)).2)

/-- For a fixed pair-label `(α, β)` and within-block index `k : Fin (2^a)`, build the slot in
`Fin (2^a)` encoding orientation on unequal coordinates and copy index on equal coordinates. -/
def orientSlot {r a : ℕ} (α β : Fin a → Fin r) (k : Fin (2 ^ a)) : Fin (2 ^ a) :=
  ⟨natOfBits (fun i : Fin a =>
      if α i = β i then k.val.testBit i.val else decide (β i < α i)),
   natOfBits_lt _⟩

lemma canonPair_orientPair {r a : ℕ} (α β : Fin a → Fin r) (k : Fin (2 ^ a)) (i : Fin a) :
    canonPair ((orientPair α β k).1 i) ((orientPair α β k).2 i) = canonPair (α i) (β i) := by
  unfold orientPair canonPair
  by_cases heq : α i = β i
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    by_cases hle : α i ≤ β i
    · have hlt : α i < β i := lt_of_le_of_ne hle heq
      have hnot : ¬ (β i ≤ α i) := not_le.mpr hlt
      cases hk : k.val.testBit i.val <;> simp [hle, hnot]
    · have hlt : β i < α i := lt_of_not_ge hle
      have hle' : β i ≤ α i := le_of_lt hlt
      cases hk : k.val.testBit i.val <;> simp [hle, hle']

lemma pktRowSym_orientSlot {r a : ℕ} (α β : Fin a → Fin r) (k : Fin (2 ^ a)) (i : Fin a) :
    pktRowSym (fun j => canonPair ((orientPair α β k).1 j) ((orientPair α β k).2 j))
      (orientSlot α β k) i = α i := by
  rw [pktRowSym, canonPair_orientPair]
  unfold orientSlot
  rw [testBit_natOfBits]
  by_cases heq : α i = β i
  · simp [heq, canonPair]
  · simp only [heq, ↓reduceIte]
    unfold canonPair
    by_cases hlt : β i < α i
    · have hnot : ¬ (α i ≤ β i) := not_le.mpr hlt
      simp [hlt, hnot]
    · have hle : α i ≤ β i := le_of_not_gt hlt
      simp [hlt, hle]

lemma pktColSym_orientSlot {r a : ℕ} (α β : Fin a → Fin r) (k : Fin (2 ^ a)) (i : Fin a) :
    pktColSym (fun j => canonPair ((orientPair α β k).1 j) ((orientPair α β k).2 j))
      (orientSlot α β k) i = β i := by
  rw [pktColSym, canonPair_orientPair]
  unfold orientSlot
  rw [testBit_natOfBits]
  by_cases heq : α i = β i
  · simp [heq, canonPair]
  · simp only [heq, ↓reduceIte]
    unfold canonPair
    by_cases hlt : β i < α i
    · have hnot : ¬ (α i ≤ β i) := not_le.mpr hlt
      simp [hlt, hnot]
    · have hle : α i ≤ β i := le_of_not_gt hlt
      simp [hlt, hle]

lemma orient_inj {r a : ℕ} {α1 β1 α2 β2 : Fin a → Fin r} {k1 k2 : Fin (2 ^ a)}
    (hp : orientPair α1 β1 k1 = orientPair α2 β2 k2)
    (hs : orientSlot α1 β1 k1 = orientSlot α2 β2 k2) :
    α1 = α2 ∧ β1 = β2 ∧ k1 = k2 := by
  have hα : α1 = α2 := by
    funext i
    rw [← pktRowSym_orientSlot α1 β1 k1 i, ← pktRowSym_orientSlot α2 β2 k2 i, hp, hs]
  have hβ : β1 = β2 := by
    funext i
    rw [← pktColSym_orientSlot α1 β1 k1 i, ← pktColSym_orientSlot α2 β2 k2 i, hp, hs]
  subst hα; subst hβ
  refine ⟨rfl, rfl, Fin.ext (Nat.eq_of_testBit_eq fun n => ?_)⟩
  by_cases hn : n < a
  · let i : Fin a := ⟨n, hn⟩
    by_cases heq : α1 i = β1 i
    · have htb := congrArg (fun x : Fin (2 ^ a) => x.val.testBit n) hs
      simp only [orientSlot] at htb
      have h1 := testBit_natOfBits (fun j : Fin a => if α1 j = β1 j then k1.val.testBit j.val else decide (β1 j < α1 j)) i
      have h2 := testBit_natOfBits (fun j : Fin a => if α1 j = β1 j then k2.val.testBit j.val else decide (β1 j < α1 j)) i
      change (natOfBits _).testBit i.val = (natOfBits _).testBit i.val at htb
      rw [h1, h2] at htb
      simpa [heq, i] using htb
    · have hp1 := congrArg (fun p => p.1 i) hp
      simp only [orientPair, heq, ↓reduceIte] at hp1
      have hne_c : (canonPair (α1 i) (β1 i)).1 ≠ (canonPair (α1 i) (β1 i)).2 := by
        unfold canonPair
        split_ifs with h
        · exact heq
        · exact Ne.symm heq
      cases h1 : k1.val.testBit n <;> cases h2 : k2.val.testBit n
      · rfl
      · exfalso
        simp only [i, h1, h2, Bool.false_eq_true, ↓reduceIte] at hp1
        exact hne_c hp1
      · exfalso
        simp only [i, h1, h2, Bool.false_eq_true, ↓reduceIte] at hp1
        exact hne_c hp1.symm
      · rfl
  · have hge : a ≤ n := not_lt.mp hn
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le k1.isLt (Nat.pow_le_pow_right (by norm_num) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le k2.isLt (Nat.pow_le_pow_right (by norm_num) hge))]

/-- **OpenAI [378] Lemma D.3 (Complete Deterministic Packet Packing Constructor):**
Given any bipartite multigraph with `M` edges and max degree `<= Delta`, alphabet size `r >= 1`,
and bit-depth `a >= 1` satisfying Eq. (D.6) (`2 * r^(4*a) * Delta <= M` and `2^a * r^(2*a) <= M`),
deterministically builds a `PacketPacking` with `<= 3 * M / 2^a` packets and `<= 3 * M / r` real
ports per group on each side. -/
def buildPacketPacking {nRow nCol M : ℕ}
    (rowOf : Fin M → Fin nRow) (colOf : Fin M → Fin nCol)
    {r a Delta : ℕ} (hr : 1 ≤ r) (_ha : 1 ≤ a)
    (hDegR : ∀ u : Fin nRow, (Finset.univ.filter (fun e : Fin M => rowOf e = u)).card ≤ Delta)
    (hDegC : ∀ v : Fin nCol, (Finset.univ.filter (fun e : Fin M => colOf e = v)).card ≤ Delta)
    (hD6_deg : 2 * (r ^ (2 * a)) ^ 2 * Delta ≤ M)
    (hD6_len : 2 ^ a * r ^ (2 * a) ≤ M) :
    PacketPacking rowOf colOf r a :=
  let R := r ^ a
  have hR_pos : 0 < R := pow_pos (by omega) a
  have hr_pos : 0 < r := by omega
  let D_arr := R ^ 2
  have hD_arr_eq : D_arr = r ^ (2 * a) := by
    simp only [D_arr, R, ← pow_mul, mul_comm]
  let L := 2 ^ a
  have hL_pos : 0 < L := Nat.two_pow_pos a
  let lbl := greedyLabel R hR_pos rowOf colOf
  let fR := lbl.1
  let fC := lbl.2
  let symRow : Fin nRow → Fin a → Fin r := fun u => decodeCoords r hr_pos a (fR u).val
  let symCol : Fin nCol → Fin a → Fin r := fun v => decodeCoords r hr_pos a (fC v).val
  let maxLoad : ℕ := Finset.univ.sup (pairLoad rowOf colOf fR fC)
  let B : ℕ := (maxLoad + L - 1) / L
  let H_pad : ℕ := B * L
  have hLoad_bound : ∀ γ : Fin R × Fin R, D_arr * pairLoad rowOf colOf fR fC γ ≤ 2 * M := by
    intro γ
    have hD6' : 2 * R ^ 4 * Delta ≤ M := by
      have : R ^ 4 = (r ^ (2 * a)) ^ 2 := by
        simp only [R, ← pow_mul]; congr 1; ring
      rw [this]; exact hD6_deg
    exact greedyLabel_load_bound hR_pos rowOf colOf hDegR hDegC hD6' γ
  have hMax_bound : D_arr * maxLoad ≤ 2 * M := by
    have h1 : maxLoad ≤ 2 * M / D_arr := by
      refine Finset.sup_le (fun γ _ => ?_)
      have hD_pos : 0 < D_arr := sq_pos_of_pos hR_pos
      exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact hLoad_bound γ)
    calc D_arr * maxLoad ≤ D_arr * (2 * M / D_arr) := Nat.mul_le_mul_left D_arr h1
      _ ≤ 2 * M := Nat.mul_div_le (2 * M) D_arr
  have hMax_le_H : maxLoad ≤ H_pad := by
    change maxLoad ≤ ((maxLoad + L - 1) / L) * L
    have h1 := Nat.div_add_mod (maxLoad + L - 1) L
    have h2 := Nat.mod_lt (maxLoad + L - 1) hL_pos
    rw [mul_comm] at h1; omega
  have hH_le : H_pad ≤ maxLoad + L := by
    change ((maxLoad + L - 1) / L) * L ≤ maxLoad + L
    have h1 := Nat.div_mul_le_self (maxLoad + L - 1) L
    omega
  have hDH_le : D_arr * H_pad ≤ 3 * M := by
    have hLD : L * D_arr ≤ M := by rw [hD_arr_eq]; exact hD6_len
    calc D_arr * H_pad ≤ D_arr * (maxLoad + L) := Nat.mul_le_mul_left D_arr hH_le
      _ = D_arr * maxLoad + L * D_arr := by ring
      _ ≤ 2 * M + M := by omega
      _ = 3 * M := by ring
  let numPkts := B * D_arr
  let pktEncode : Fin B × Fin R × Fin R → Fin numPkts := fun ⟨b, c1, c2⟩ =>
    ⟨b.val * D_arr + (c1.val * R + c2.val), by
      have hb := b.isLt; have hc1 := c1.isLt; have hc2 := c2.isLt
      have h1 : c1.val * R + c2.val < D_arr := by
        simp only [D_arr, sq]; nlinarith
      simp only [numPkts]; nlinarith⟩
  let pktDecode : Fin numPkts → Fin B × Fin R × Fin R := fun pkt =>
    have hD_pos : 0 < D_arr := sq_pos_of_pos hR_pos
    let b := pkt.val / D_arr
    let rem := pkt.val % D_arr
    let c1 := rem / R
    let c2 := rem % R
    (⟨b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact pkt.isLt)⟩,
     ⟨c1, Nat.div_lt_of_lt_mul (by
        have hrem : rem < D_arr := Nat.mod_lt _ hD_pos
        simpa only [D_arr, sq] using hrem)⟩,
     ⟨c2, Nat.mod_lt _ hR_pos⟩)
  have hpkt_left : ∀ x, pktDecode (pktEncode x) = x := by
    rintro ⟨b, c1, c2⟩
    have hD_pos : 0 < D_arr := sq_pos_of_pos hR_pos
    have hrem_lt : c1.val * R + c2.val < D_arr := by
      have := c1.isLt; have := c2.isLt; simp only [D_arr, sq]; nlinarith
    have hdivD : (b.val * D_arr + (c1.val * R + c2.val)) / D_arr = b.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hD_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
    have hmodD : (b.val * D_arr + (c1.val * R + c2.val)) % D_arr = c1.val * R + c2.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hdivR : (c1.val * R + c2.val) / R = c1.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hR_pos, Nat.div_eq_of_lt c2.isLt, zero_add]
    have hmodR : (c1.val * R + c2.val) % R = c2.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c2.isLt]
    simp only [pktDecode, pktEncode, hdivD, hmodD, hdivR, hmodR]
  let pktPair : Fin numPkts → Fin a → Fin r × Fin r := fun pkt i =>
    let ⟨_, c1, c2⟩ := pktDecode pkt
    canonPair (decodeCoords r hr_pos a c1.val i) (decodeCoords r hr_pos a c2.val i)
  let edgeRank : Fin M → ℕ := fun e =>
    (Finset.univ.filter (fun e' : Fin M =>
      fR (rowOf e') = fR (rowOf e) ∧ fC (colOf e') = fC (colOf e) ∧ e'.val < e.val)).card
  have hRank_lt_load : ∀ e : Fin M, edgeRank e < pairLoad rowOf colOf fR fC (fR (rowOf e), fC (colOf e)) := by
    intro e
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e, ?_, ?_⟩
      · simp
      · simp
    · intro e' he'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      exact ⟨he'.1, he'.2.1⟩
  have hRank_lt_H : ∀ e : Fin M, edgeRank e < H_pad := fun e =>
    lt_of_lt_of_le (hRank_lt_load e)
      (le_trans (Finset.le_sup (f := pairLoad rowOf colOf fR fC) (Finset.mem_univ _)) hMax_le_H)
  let edgePkt : Fin M → Fin numPkts := fun e =>
    let α := symRow (rowOf e)
    let β := symCol (colOf e)
    let rk := edgeRank e
    let b : Fin B := ⟨rk / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hRank_lt_H e)⟩
    let k : Fin L := ⟨rk % L, Nat.mod_lt rk hL_pos⟩
    let op := orientPair α β k
    pktEncode (b, ⟨encodeCoords r op.1, encodeCoords_lt r op.1⟩,
                  ⟨encodeCoords r op.2, encodeCoords_lt r op.2⟩)
  let edgeSlot : Fin M → Fin L := fun e =>
    let α := symRow (rowOf e)
    let β := symCol (colOf e)
    let k : Fin L := ⟨edgeRank e % L, Nat.mod_lt _ hL_pos⟩
    orientSlot α β k
  have hPktPair_edge : ∀ e i,
      pktPair (edgePkt e) i =
        canonPair ((orientPair (symRow (rowOf e)) (symCol (colOf e)) ⟨edgeRank e % L, Nat.mod_lt _ hL_pos⟩).1 i)
                  ((orientPair (symRow (rowOf e)) (symCol (colOf e)) ⟨edgeRank e % L, Nat.mod_lt _ hL_pos⟩).2 i) := by
    intro e i
    simp only [pktPair, edgePkt, hpkt_left, decodeCoords_encodeCoords]
  { symRow := symRow
    symCol := symCol
    numPkts := numPkts
    pktPair := pktPair
    pktPair_le := fun pkt i => canonPair_le _ _
    edgePkt := edgePkt
    edgeSlot := edgeSlot
    edge_inj := by
      intro e1 e2 heq
      have hpkt_eq : edgePkt e1 = edgePkt e2 := congrArg Prod.fst heq
      have hslot_eq : edgeSlot e1 = edgeSlot e2 := congrArg Prod.snd heq
      have hdec := congrArg pktDecode hpkt_eq
      simp only [edgePkt, hpkt_left] at hdec
      have hb_eq : edgeRank e1 / L = edgeRank e2 / L := congrArg (fun x => x.1.val) hdec
      have hc1_eq : encodeCoords r (orientPair (symRow (rowOf e1)) (symCol (colOf e1))
          ⟨edgeRank e1 % L, Nat.mod_lt _ hL_pos⟩).1 =
        encodeCoords r (orientPair (symRow (rowOf e2)) (symCol (colOf e2))
          ⟨edgeRank e2 % L, Nat.mod_lt _ hL_pos⟩).1 := congrArg (fun x => x.2.1.val) hdec
      have hc2_eq : encodeCoords r (orientPair (symRow (rowOf e1)) (symCol (colOf e1))
          ⟨edgeRank e1 % L, Nat.mod_lt _ hL_pos⟩).2 =
        encodeCoords r (orientPair (symRow (rowOf e2)) (symCol (colOf e2))
          ⟨edgeRank e2 % L, Nat.mod_lt _ hL_pos⟩).2 := congrArg (fun x => x.2.2.val) hdec
      have hop1 : (orientPair (symRow (rowOf e1)) (symCol (colOf e1)) ⟨edgeRank e1 % L, Nat.mod_lt _ hL_pos⟩).1 =
          (orientPair (symRow (rowOf e2)) (symCol (colOf e2)) ⟨edgeRank e2 % L, Nat.mod_lt _ hL_pos⟩).1 := by
        rw [← decodeCoords_encodeCoords r hr_pos (orientPair _ _ _).1, hc1_eq, decodeCoords_encodeCoords]
      have hop2 : (orientPair (symRow (rowOf e1)) (symCol (colOf e1)) ⟨edgeRank e1 % L, Nat.mod_lt _ hL_pos⟩).2 =
          (orientPair (symRow (rowOf e2)) (symCol (colOf e2)) ⟨edgeRank e2 % L, Nat.mod_lt _ hL_pos⟩).2 := by
        rw [← decodeCoords_encodeCoords r hr_pos (orientPair _ _ _).2, hc2_eq, decodeCoords_encodeCoords]
      have hop_eq : orientPair (symRow (rowOf e1)) (symCol (colOf e1)) ⟨edgeRank e1 % L, Nat.mod_lt _ hL_pos⟩ =
          orientPair (symRow (rowOf e2)) (symCol (colOf e2)) ⟨edgeRank e2 % L, Nat.mod_lt _ hL_pos⟩ :=
        Prod.ext hop1 hop2
      obtain ⟨hα, hβ, hk⟩ := orient_inj hop_eq hslot_eq
      have hmod_eq : edgeRank e1 % L = edgeRank e2 % L := congrArg Fin.val hk
      have hrk_eq : edgeRank e1 = edgeRank e2 := by
        rw [← Nat.div_add_mod (edgeRank e1) L, ← Nat.div_add_mod (edgeRank e2) L, hb_eq, hmod_eq]
      have hfR_eq : fR (rowOf e1) = fR (rowOf e2) := by
        apply Fin.ext
        rw [← encodeCoords_decodeCoords r hr_pos (fR (rowOf e1)).isLt,
            ← encodeCoords_decodeCoords r hr_pos (fR (rowOf e2)).isLt]
        exact congrArg (encodeCoords r) hα
      have hfC_eq : fC (colOf e1) = fC (colOf e2) := by
        apply Fin.ext
        rw [← encodeCoords_decodeCoords r hr_pos (fC (colOf e1)).isLt,
            ← encodeCoords_decodeCoords r hr_pos (fC (colOf e2)).isLt]
        exact congrArg (encodeCoords r) hβ
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hlt_rk : edgeRank e1 < edgeRank e2 := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨e1, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hfR_eq, hfC_eq, hlt⟩
            · simp
          · intro e' he'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
            exact ⟨he'.1.trans hfR_eq, he'.2.1.trans hfC_eq, lt_trans he'.2.2 hlt⟩
        omega
      · have hgt_rk : edgeRank e2 < edgeRank e1 := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨e2, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hfR_eq.symm, hfC_eq.symm, hgt⟩
            · simp
          · intro e' he'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
            exact ⟨he'.1.trans hfR_eq.symm, he'.2.1.trans hfC_eq.symm, lt_trans he'.2.2 hgt⟩
        omega
    edge_rowSym_eq := fun e i => by
      have h1 := pktRowSym_orientSlot (symRow (rowOf e)) (symCol (colOf e))
        ⟨edgeRank e % L, Nat.mod_lt _ hL_pos⟩ i
      rw [← h1]
      unfold pktRowSym
      rw [hPktPair_edge e i]
    edge_colSym_eq := fun e i => by
      have h1 := pktColSym_orientSlot (symRow (rowOf e)) (symCol (colOf e))
        ⟨edgeRank e % L, Nat.mod_lt _ hL_pos⟩ i
      rw [← h1]
      unfold pktColSym
      rw [hPktPair_edge e i]
    numPkts_mul_L_le := by
      calc numPkts * 2 ^ a = D_arr * H_pad := by simp only [numPkts, H_pad, L]; ring
        _ ≤ 3 * M := hDH_le
    rowPorts_card_le := fun i g => by
      -- Partition `{e | symRow (rowOf e) i = g}` by pair-label `(fR (rowOf e), fC (colOf e))`.
      let S_g := Finset.univ.filter (fun γ : Fin R × Fin R => decodeCoords r hr_pos a γ.1.val i = g)
      have hcard_Sg : S_g.card * r = D_arr := by
        have hslice : (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card * r = R := by
          let eqv := coordsEquiv r hr_pos a
          have hbij : (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card =
              (Finset.univ.filter (fun f : Fin a → Fin r => f i = g)).card := by
            refine Finset.card_nbij (fun c => eqv.symm c) ?_ ?_ ?_
            · intro c hc
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
              exact hc
            · intro c1 _ c2 _ h; exact eqv.symm.injective h
            · intro f hf
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
              refine ⟨eqv f, ?_, eqv.symm_apply_apply f⟩
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              change (eqv.symm (eqv f)) i = g
              rw [eqv.symm_apply_apply]; exact hf
          rw [hbij]
          have hconst : ∀ g' : Fin r,
              (Finset.univ.filter (fun f : Fin a → Fin r => f i = g')).card =
                (Finset.univ.filter (fun f : Fin a → Fin r => f i = g)).card := by
            intro g'
            let swap : Fin r → Fin r := Equiv.swap g g'
            refine Finset.card_nbij (fun f j => swap (f j)) ?_ ?_ ?_
            · intro f hf
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              simp [swap, hf]
            · intro f1 _ f2 _ h
              funext j
              exact (Equiv.swap g g').injective (congrFun h j)
            · intro f hf
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
              refine ⟨fun j => swap (f j), ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                simp [swap, hf]
              · funext j; simp [swap]
          have hsum := Finset.card_eq_sum_card_fiberwise (f := fun f : Fin a → Fin r => f i)
            (s := (Finset.univ : Finset (Fin a → Fin r))) (t := (Finset.univ : Finset (Fin r)))
            (fun _ _ => Finset.mem_univ _)
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
          have hsum2 : ∑ g' : Fin r, (Finset.univ.filter (fun f : Fin a → Fin r => f i = g')).card =
              r * (Finset.univ.filter (fun f : Fin a → Fin r => f i = g)).card := by
            rw [Finset.sum_congr rfl (fun g' _ => hconst g')]
            simp
          rw [hsum2] at hsum
          rw [mul_comm]; exact hsum.symm
        have hprod : S_g = (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)) ×ˢ
            (Finset.univ : Finset (Fin R)) := by
          ext ⟨c1, c2⟩; simp [S_g]
        rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        calc (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card * R * r
            = ((Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card * r) * R := by ring
          _ = R * R := by rw [hslice]
          _ = D_arr := by simp [D_arr, sq]
      have hcard_eq : (Finset.univ.filter (fun e : Fin M => symRow (rowOf e) i = g)).card =
          ∑ γ ∈ S_g, pairLoad rowOf colOf fR fC γ := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := fun e : Fin M => (fR (rowOf e), fC (colOf e)))
          (s := Finset.univ.filter (fun e : Fin M => symRow (rowOf e) i = g))
          (t := S_g)
          (by intro e he
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S_g] at he ⊢
              exact he)
        rw [h]
        refine Finset.sum_congr rfl (fun γ hγ => ?_)
        unfold pairLoad
        congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, S_g] at hγ ⊢
        constructor
        · intro he; exact he.2
        · intro he; refine ⟨?_, he⟩; simp [symRow, he.1, hγ]
      have hle : (Finset.univ.filter (fun e : Fin M => symRow (rowOf e) i = g)).card ≤ S_g.card * H_pad := by
        rw [hcard_eq]
        calc ∑ γ ∈ S_g, pairLoad rowOf colOf fR fC γ
            ≤ ∑ _γ ∈ S_g, H_pad :=
              Finset.sum_le_sum (fun γ _ => le_trans (Finset.le_sup (Finset.mem_univ γ)) hMax_le_H)
          _ = S_g.card * H_pad := by simp
      calc (Finset.univ.filter (fun e : Fin M => symRow (rowOf e) i = g)).card * r
          ≤ (S_g.card * H_pad) * r := Nat.mul_le_mul_right r hle
        _ = (S_g.card * r) * H_pad := by ring
        _ = D_arr * H_pad := by rw [hcard_Sg]
        _ ≤ 3 * M := hDH_le
    colPorts_card_le := fun i g => by
      let S_g := Finset.univ.filter (fun γ : Fin R × Fin R => decodeCoords r hr_pos a γ.2.val i = g)
      have hcard_Sg : S_g.card * r = D_arr := by
        have hslice : (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card * r = R := by
          let eqv := coordsEquiv r hr_pos a
          have hbij : (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card =
              (Finset.univ.filter (fun f : Fin a → Fin r => f i = g)).card := by
            refine Finset.card_nbij (fun c => eqv.symm c) ?_ ?_ ?_
            · intro c hc
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
              exact hc
            · intro c1 _ c2 _ h; exact eqv.symm.injective h
            · intro f hf
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
              refine ⟨eqv f, ?_, eqv.symm_apply_apply f⟩
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              change (eqv.symm (eqv f)) i = g
              rw [eqv.symm_apply_apply]; exact hf
          rw [hbij]
          have hconst : ∀ g' : Fin r,
              (Finset.univ.filter (fun f : Fin a → Fin r => f i = g')).card =
                (Finset.univ.filter (fun f : Fin a → Fin r => f i = g)).card := by
            intro g'
            let swap : Fin r → Fin r := Equiv.swap g g'
            refine Finset.card_nbij (fun f j => swap (f j)) ?_ ?_ ?_
            · intro f hf
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              simp [swap, hf]
            · intro f1 _ f2 _ h
              funext j
              exact (Equiv.swap g g').injective (congrFun h j)
            · intro f hf
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
              refine ⟨fun j => swap (f j), ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                simp [swap, hf]
              · funext j; simp [swap]
          have hsum := Finset.card_eq_sum_card_fiberwise (f := fun f : Fin a → Fin r => f i)
            (s := (Finset.univ : Finset (Fin a → Fin r))) (t := (Finset.univ : Finset (Fin r)))
            (fun _ _ => Finset.mem_univ _)
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
          have hsum2 : ∑ g' : Fin r, (Finset.univ.filter (fun f : Fin a → Fin r => f i = g')).card =
              r * (Finset.univ.filter (fun f : Fin a → Fin r => f i = g)).card := by
            rw [Finset.sum_congr rfl (fun g' _ => hconst g')]
            simp
          rw [hsum2] at hsum
          rw [mul_comm]; exact hsum.symm
        have hprod : S_g = (Finset.univ : Finset (Fin R)) ×ˢ
            (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)) := by
          ext ⟨c1, c2⟩; simp [S_g]
        rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        calc R * (Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card * r
            = R * ((Finset.univ.filter (fun c : Fin R => decodeCoords r hr_pos a c.val i = g)).card * r) := by ring
          _ = R * R := by rw [hslice]
          _ = D_arr := by simp [D_arr, sq]
      have hcard_eq : (Finset.univ.filter (fun e : Fin M => symCol (colOf e) i = g)).card =
          ∑ γ ∈ S_g, pairLoad rowOf colOf fR fC γ := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := fun e : Fin M => (fR (rowOf e), fC (colOf e)))
          (s := Finset.univ.filter (fun e : Fin M => symCol (colOf e) i = g))
          (t := S_g)
          (by intro e he
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S_g] at he ⊢
              exact he)
        rw [h]
        refine Finset.sum_congr rfl (fun γ hγ => ?_)
        unfold pairLoad
        congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, S_g] at hγ ⊢
        constructor
        · intro he; exact he.2
        · intro he; refine ⟨?_, he⟩; simp [symCol, he.2, hγ]
      have hle : (Finset.univ.filter (fun e : Fin M => symCol (colOf e) i = g)).card ≤ S_g.card * H_pad := by
        rw [hcard_eq]
        calc ∑ γ ∈ S_g, pairLoad rowOf colOf fR fC γ
            ≤ ∑ _γ ∈ S_g, H_pad :=
              Finset.sum_le_sum (fun γ _ => le_trans (Finset.le_sup (Finset.mem_univ γ)) hMax_le_H)
          _ = S_g.card * H_pad := by simp
      calc (Finset.univ.filter (fun e : Fin M => symCol (colOf e) i = g)).card * r
          ≤ (S_g.card * H_pad) * r := Nat.mul_le_mul_right r hle
        _ = (S_g.card * r) * H_pad := by ring
        _ = D_arr * H_pad := by rw [hcard_Sg]
        _ ≤ 3 * M := hDH_le }

/-- Total retained ports (row + column) in group `g` for coordinate `i` is at most `6 * M / r`. -/
theorem PacketPacking.groupPorts_card_le {nRow nCol M r a : ℕ}
    {rowOf : Fin M → Fin nRow} {colOf : Fin M → Fin nCol}
    (pk : PacketPacking rowOf colOf r a) (hr : 0 < r) (i : Fin a) (g : Fin r) :
    (Finset.univ.filter (fun e : Fin M => pk.symRow (rowOf e) i = g)).card +
      (Finset.univ.filter (fun e : Fin M => pk.symCol (colOf e) i = g)).card ≤ 6 * M / r := by
  have h1 := pk.rowPorts_card_le i g
  have h2 := pk.colPorts_card_le i g
  exact (Nat.le_div_iff_mul_le hr).mpr (by linarith)

/-- For `r = 64`, every child group retains at most `M / 8` edges (`8 * M_child <= M`, and
strictly `< M` whenever `M >= 1`). -/
theorem PacketPacking.groupPorts_le_div_eight {nRow nCol M a : ℕ}
    {rowOf : Fin M → Fin nRow} {colOf : Fin M → Fin nCol}
    (pk : PacketPacking rowOf colOf 64 a) (i : Fin a) (g : Fin 64) :
    (Finset.univ.filter (fun e : Fin M => pk.symRow (rowOf e) i = g)).card +
      (Finset.univ.filter (fun e : Fin M => pk.symCol (colOf e) i = g)).card ≤ M / 8 := by
  have h := pk.groupPorts_card_le (by norm_num) i g
  omega

/-- Concrete non-degenerate intended-domain witness: `buildPacketPacking` on a 32-edge
1-regular matching (`Delta = 1`, `r = 2`, `a = 1`, `L = 2`, `D_arr = 4`). -/
private example :
    let rowOf : Fin 32 → Fin 32 := id
    let colOf : Fin 32 → Fin 32 := id
    let pk := buildPacketPacking rowOf colOf (r := 2) (a := 1) (Delta := 1)
      (by norm_num) (by norm_num)
      (fun u => by
        have h : (Finset.univ.filter (fun e : Fin 32 => e = u)) = {u} := by ext e; simp
        simp [rowOf, h])
      (fun v => by
        have h : (Finset.univ.filter (fun e : Fin 32 => e = v)) = {v} := by ext e; simp
        simp [colOf, h])
      (by norm_num) (by norm_num)
    pk.numPkts * 2 ≤ 96 := by
  intro rowOf colOf pk
  exact pk.numPkts_mul_L_le

end SubexpFactoring.CollisionPacking
