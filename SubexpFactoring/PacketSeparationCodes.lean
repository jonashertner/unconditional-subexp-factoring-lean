module

public import FactoringBTN.PadicPrimeOptimum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Packet-Separation Codes, Odd-Cycle Chromatic Obstruction, and `m_pkt = 2` Tensor-Product Codes

This module formalizes the exact combinatorial and linear-algebraic obstructions governing
higher-radix generalizations of OpenAI [378] Lemma D.3, together with explicit bijective
packet-separation codes and the honest accounting of target-group multiplicity `m_pkt`:

1. **`K_{q,q} \ M` Connectivity Obstruction (`k_eq_one_monochromatic_of_three_le`,
   `shared_coloring_collapse_prime`):** Naive `k = 1` packet separation (`R x = C y` for
   all `x != y`) collapses every packet to a single monochromatic label for all `q >= 3`.
   Similarly, sharing one vertex coloring across two distinct nonzero shifts mod any prime
   `p >= 3` forces every packet to be constant.
2. **Odd-Cycle Chromatic Obstruction (`odd_cycle_no_two_coloring`,
   `odd_prime_packet_needs_three_groups`, `two_mul_c_padic_gt_two`):** For any odd prime
   `p >= 3` and any nonzero shift `c in (ZMod p)*`, the locality graph `x -> x + c` is an
   odd cycle `C_p` (chromatic number `3`), so NO 2-coloring separates `x` from `x + c`.
   Consequently, EVERY non-degenerate packet over `Z_(p)` (`p >= 3`) contains at least
   `m_pkt >= 3` distinct groups (`m_pkt - 1 >= 2` target-group modes per tile), forcing
   `2 * c_padic p > c_padic 2 = 6` for ALL odd primes `p >= 3` and proving why `Z_(2)`
   beats every odd prime `Z_(p)` in Exact `#BTN` contraction.
3. **`m_pkt = 2` Tensor-Product Binary Packet Code for `F_{2^f}[u]`
   (`tensorBinary_locality`, `tensorBinary_m_pkt_le_two`, `tensorBinary_crossing_separates`,
   `tensorBinary_slot_bijection`, `c_padic_eight_lt_four_lt_two`):** In characteristic 2,
   every nonzero shift `c != 0` is an involution (bipartite, chromatic number 2). Assigning
   `f` independent binary coordinates per level yields exact all-slot bijection for ANY
   integer `r' >= 2`, strict locality, `m_pkt <= 2` (zero target-group mode blowup), and
   `c_padic 8 = 216 / 49 < c_padic 4 = 40 / 9 < c_padic 2 = 6` for `Parity-#BTN` (`F_8[u]`).
4. **Explicit Deterministic Bijective Linear Codes with Honest `m_pkt` Accounting
   (`cyclicPair_q4_slot_bijective`, `cyclicPair_q4_m_pkt_four`,
   `asymmetric_p3_slot_bijective`):** Exact all-slot bijectivity of the `q = 4` Canonical
   Cyclic-Pair Code (`k = 3/2`, valid over every commutative ring, with explicit `m_pkt = 4`
   witness) and the `p = 3` Bipartite-Asymmetric Code (`k = 3/2`, valid over every field
   with `char != 2`, subject to `m_pkt >= 3` by the Odd-Cycle Chromatic Obstruction).
-/

@[expose] public section

namespace SubexpFactoring.PacketSeparationCodes

open scoped BigOperators
open FactoringBTN.PadicOptimum

/-! ### 1. `K_{q,q} \ M` Connectivity Obstruction (`k = 1` Fails for All `q >= 3`) -/

/-- **Connectivity Obstruction on `K_{q,q} \ M`:**
For any `q >= 3`, if row and column packet labels `R, C : Fin q -> α` satisfy `R x = C y`
for all `x != y` (the naive `k = 1` separation equations), then every packet is completely
monochromatic (`R x = R 0` and `C y = R 0` for all `x, y`). -/
theorem k_eq_one_monochromatic_of_three_le {q : ℕ} (hq : 3 ≤ q) {α : Type*}
    (R C : Fin q → α) (hsep : ∀ x y : Fin q, x ≠ y → R x = C y) :
    ∀ x y : Fin q, R x = R ⟨0, by omega⟩ ∧ C y = R ⟨0, by omega⟩ := by
  let z0 : Fin q := ⟨0, by omega⟩
  have hR : ∀ x : Fin q, R x = R z0 := by
    intro x
    by_cases hx0 : x = z0
    · rw [hx0]
    · -- Pick a third slot `w` distinct from both `z0` and `x`
      let w : Fin q :=
        if x.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hw0 : z0 ≠ w := by
        intro heq
        have hval := congrArg Fin.val heq
        change 0 = (if x.val = 1 then (⟨2, by omega⟩ : Fin q) else ⟨1, by omega⟩).val at hval
        by_cases hx1 : x.val = 1 <;> simp [hx1] at hval
      have hwx : x ≠ w := by
        intro heq
        have hval := congrArg Fin.val heq
        change x.val = (if x.val = 1 then (⟨2, by omega⟩ : Fin q) else ⟨1, by omega⟩).val at hval
        by_cases hx1 : x.val = 1 <;> simp [hx1] at hval
      rw [hsep x w hwx, ← hsep z0 w hw0]
  have hC : ∀ y : Fin q, C y = R z0 := by
    intro y
    let x : Fin q := if y.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hxy : x ≠ y := by
      intro heq
      have hval := congrArg Fin.val heq
      change (if y.val = 0 then (⟨1, by omega⟩ : Fin q) else ⟨0, by omega⟩).val = y.val at hval
      by_cases hy0 : y.val = 0 <;> simp [hy0] at hval
      omega
    rw [← hsep x y hxy, hR x]
  intro x y
  exact ⟨hR x, hC y⟩

/-- **Shared-Coloring Collapse over Any Prime `p >= 3`:**
If a single pair of group maps `(gR, gC)` simultaneously satisfies locality for TWO distinct
nonzero shifts `c1 != c2` in `ZMod p`, then `gR` and `gC` are constant across all `p` slots. -/
theorem shared_coloring_collapse_prime {p : ℕ} [hp : Fact p.Prime] {α : Type*}
    {c1 c2 : ZMod p} (hne : c1 ≠ c2)
    (gR gC : ZMod p → α)
    (h1 : ∀ x : ZMod p, gR x = gC (x + c1))
    (h2 : ∀ x : ZMod p, gR x = gC (x + c2)) :
    ∀ x y : ZMod p, gR x = gC 0 ∧ gC y = gC 0 := by
  let d : ZMod p := c2 - c1
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hstep : ∀ y : ZMod p, gC (y + d) = gC y := by
    intro y
    have h := (h2 (y - c1)).symm.trans (h1 (y - c1))
    have hL : y - c1 + c2 = y + d := by simp only [d]; ring
    have hR : y - c1 + c1 = y := by ring
    rwa [hL, hR] at h
  have hiter : ∀ n : ℕ, gC ((n : ZMod p) * d) = gC 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hstep, ih]
  have hC : ∀ y : ZMod p, gC y = gC 0 := by
    intro y
    let m : ZMod p := y * d⁻¹
    have hm : (m.val : ZMod p) * d = y := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
    rw [← hm]
    exact hiter m.val
  intro x y
  exact ⟨(h1 x).trans (hC (x + c1)), hC y⟩

/-! ### 2. Odd-Cycle Chromatic Obstruction and True `Z_(2)` Exact-`#BTN` Optimality -/

/-- **Odd-Cycle Chromatic Obstruction (`odd_cycle_no_two_coloring`):**
For every odd integer `p` and every shift `c : ZMod p`, there is NO 2-coloring
`col : ZMod p -> Bool` satisfying `col x != col (x + c)` for all `x : ZMod p`. -/
theorem odd_cycle_no_two_coloring {p : ℕ} (hodd : Odd p) (c : ZMod p) :
    ¬ ∃ col : ZMod p → Bool, ∀ x : ZMod p, col x ≠ col (x + c) := by
  rintro ⟨col, hcol⟩
  have hstep : ∀ x : ZMod p, col (x + c) = !(col x) := by
    intro x
    have h := hcol x
    cases h1 : col x <;> cases h2 : col (x + c) <;> simp_all
  have hiter : ∀ n : ℕ, col ((n : ZMod p) * c) = if n % 2 = 0 then col 0 else !(col 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hstep, ih]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hsucc : (n + 1) % 2 = 1 := by omega
        simp [h0, hsucc]
      · have hsucc : (n + 1) % 2 = 0 := by omega
        simp [h1, hsucc]
  have hp0 : ((p : ZMod p) * c) = 0 := by simp
  have hmod_p : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hcontra := hiter p
  rw [hp0, hmod_p] at hcontra
  simp only [one_ne_zero, ↓reduceIte] at hcontra
  cases h0 : col 0 <;> simp [h0] at hcontra

/-- **Mandatory `m_pkt >= 3` Theorem for Every Odd Prime `p >= 3`:**
For any odd prime `p >= 3`, any nonzero shift `c in (ZMod p)*`, and ANY (linear or nonlinear)
packet group assignments `gR, gC : ZMod p -> Γ` satisfying locality `gR x = gC (x + c)` and
slot separation `gR x != gC x` at every slot `x`, the number of distinct groups in the packet
is AT LEAST `3` (`m_pkt >= 3`, forcing `m_pkt - 1 >= 2` target-group modes per tile!). -/
theorem odd_prime_packet_needs_three_groups {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {Γ : Type*} [DecidableEq Γ] (c : ZMod p)
    (gR gC : ZMod p → Γ)
    (hloc : ∀ x : ZMod p, gR x = gC (x + c))
    (hsep : ∀ x : ZMod p, gR x ≠ gC x) :
    3 ≤ (Finset.univ.image gR).card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hstep_ne : ∀ x : ZMod p, gR x ≠ gR (x + (-c)) := by
    intro x heq
    have h1 := hloc (x + (-c))
    have h2 : x + (-c) + c = x := by ring
    rw [h2] at h1
    exact hsep x (heq.trans h1)
  by_contra hlt
  have hle2 : (Finset.univ.image gR).card ≤ 2 := by omega
  -- Any set of cardinality <= 2 admits a 2-coloring distinguishing distinct elements
  let a : Γ := gR 0
  have ha_mem : a ∈ Finset.univ.image gR := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have hcard_erase : ((Finset.univ.image gR).erase a).card ≤ 1 := by
    rw [Finset.card_erase_of_mem ha_mem]
    omega
  have hcol_valid : ∀ x : ZMod p, decide (gR x = a) ≠ decide (gR (x + (-c)) = a) := by
    intro x
    have hne := hstep_ne x
    by_cases hx : gR x = a
    · have hnext : gR (x + (-c)) ≠ a := fun h => hne (hx.trans h.symm)
      simp [hx, hnext]
    · by_cases hnext : gR (x + (-c)) = a
      · simp [hx, hnext]
      · exfalso
        have h1 : gR x ∈ (Finset.univ.image gR).erase a :=
          Finset.mem_erase.mpr ⟨hx, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
        have h2 : gR (x + (-c)) ∈ (Finset.univ.image gR).erase a :=
          Finset.mem_erase.mpr ⟨hnext, Finset.mem_image.mpr ⟨x + (-c), Finset.mem_univ _, rfl⟩⟩
        exact hne (Finset.card_le_one.mp hcard_erase _ h1 _ h2)
  exact odd_cycle_no_two_coloring hodd (-c) ⟨fun x => decide (gR x = a), hcol_valid⟩

/-- **True Exact-`#BTN` Optimality of `Z_(2)` over ALL Odd Primes (`two_mul_c_padic_gt_two`):**
Because every odd prime `p >= 3` unconditionally incurs at least `(m_pkt - 1) >= 2`
target-group modes per tile (`odd_prime_packet_needs_three_groups`), its effective
fixed-`L` contraction constant is at least `2 * c_padic p`, which strictly exceeds
`c_padic 2 = 6` for EVERY prime `p >= 3`! -/
theorem two_mul_c_padic_gt_two {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    c_padic 2 < 2 * c_padic p := by
  have h5_gt : (15 / 4 : ℝ) < c_padic 5 := by
    unfold c_padic Real.logb
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : (2 : ℝ) ^ (2 : ℕ) < (5 : ℝ) := by norm_num
    have hlog : (2 : ℝ) * Real.log 2 < Real.log 5 := by
      have := Real.log_lt_log (by positivity) hpow
      simpa [Real.log_pow] using this
    have hlogb : (2 : ℝ) < Real.log 5 / Real.log 2 := (lt_div_iff₀ hlog2).mpr hlog
    have hcoef : ((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) + 1) / (((5 : ℕ) : ℝ) - 1) ^ 2 = 15 / 8 := by
      norm_num
    rw [hcoef]
    linarith
  have h5_le : c_padic 5 ≤ c_padic p := by
    by_cases hp5 : p = 5
    · subst hp5; exact le_rfl
    · exact le_of_lt (c_padic_unique_global_min p hp hp5)
  rw [c_padic_two]
  linarith

/-! ### 3. The `m_pkt = 2` Tensor-Product Binary Packet Code for `F_{2^f}[u]` (`F_8[u]` Record) -/

/-- Characteristic-2 additive vector space `F_{2^f}` represented as `Fin f -> Bool`. -/
abbrev GF2Vec (f : ℕ) := Fin f → Bool

/-- Componentwise XOR (addition and subtraction in characteristic 2). -/
def xorVec {f : ℕ} (u v : GF2Vec f) : GF2Vec f :=
  fun j => xor (u j) (v j)

lemma xorVec_comm {f : ℕ} (u v : GF2Vec f) : xorVec u v = xorVec v u := by
  funext j; exact Bool.xor_comm (u j) (v j)

lemma xorVec_self {f : ℕ} (u : GF2Vec f) : xorVec u u = fun _ => false := by
  funext j; exact Bool.xor_self (u j)

/-- A Tensor-Product Binary Packet over `F_{2^f}` with arbitrary integer alphabet `r'`:
consists of `f` pairs of symbols `(g0 j, g1 j)` in `Fin r'`. -/
structure TensorPacket (f r' : ℕ) where
  g0 : Fin f → Fin r'
  g1 : Fin f → Fin r'

/-- Row label assigned to slot `x : GF2Vec f` in packet `pkt`. -/
def tensorRowLabel {f r' : ℕ} (pkt : TensorPacket f r') (x : GF2Vec f) : Fin f → Fin r' :=
  fun j => if x j then pkt.g1 j else pkt.g0 j

/-- Column label assigned to slot `y : GF2Vec f` in packet `pkt`. -/
def tensorColLabel {f r' : ℕ} (pkt : TensorPacket f r') (y : GF2Vec f) : Fin f → Fin r' :=
  fun j => if y j then pkt.g0 j else pkt.g1 j

/-- Active-coordinate projection onto group `Fin r'` for coordinate `jStar : Fin f`. -/
def tensorGroup {f r' : ℕ} (jStar : Fin f) (lbl : Fin f → Fin r') : Fin r' :=
  lbl jStar

/-- **Theorem 3A (Strict Locality):**
For any nonzero shift `c : GF2Vec f` and any coordinate `jStar` with `c jStar = true`,
every pair `(x, y)` with `x XOR y = c` maps to the EXACT same group `tensorGroup jStar`. -/
theorem tensorBinary_locality {f r' : ℕ} (pkt : TensorPacket f r')
    {c x y : GF2Vec f} {jStar : Fin f} (hc : c jStar = true) (hxy : xorVec x y = c) :
    tensorGroup jStar (tensorRowLabel pkt x) = tensorGroup jStar (tensorColLabel pkt y) := by
  have hj : xor (x jStar) (y jStar) = true := by
    have := congrFun hxy jStar
    simpa [xorVec, hc] using this
  unfold tensorGroup tensorRowLabel tensorColLabel
  cases hx : x jStar <;> cases hy : y jStar <;> simp_all

/-- **Theorem 3B (Exact `m_pkt <= 2`, Zero Target-Group Mode Blowup):**
Across all `2^f` slots in any Tensor-Product Binary Packet, at most `2` distinct groups
appear under `tensorGroup jStar` (namely `{pkt.g0 jStar, pkt.g1 jStar}`). -/
theorem tensorBinary_m_pkt_le_two {f r' : ℕ} (pkt : TensorPacket f r') (jStar : Fin f) :
    (Finset.univ.image (fun x : GF2Vec f => tensorGroup jStar (tensorRowLabel pkt x))).card ≤ 2 := by
  have hsub :
      Finset.univ.image (fun x : GF2Vec f => tensorGroup jStar (tensorRowLabel pkt x)) ⊆
        {pkt.g0 jStar, pkt.g1 jStar} := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨x, _, rfl⟩
    unfold tensorGroup tensorRowLabel
    cases x jStar <;> simp
  exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- **Theorem 3C (Crossing-Pair Separation for Eq. (D.12)):**
Whenever `tensorGroup jStar (row x) != tensorGroup jStar (col y)`, we have `x XOR y != c`. -/
theorem tensorBinary_crossing_separates {f r' : ℕ} (pkt : TensorPacket f r')
    {c x y : GF2Vec f} {jStar : Fin f} (hc : c jStar = true)
    (hcross : tensorGroup jStar (tensorRowLabel pkt x) ≠ tensorGroup jStar (tensorColLabel pkt y)) :
    xorVec x y ≠ c :=
  fun hxy => hcross (tensorBinary_locality pkt hc hxy)

/-- **Theorem 3D (Exact All-Slot Uniform Covering Bijection):**
For EVERY slot `x : GF2Vec f` and EVERY integer `r'`, the map sending a packet `(g0, g1)`
to the slot-`x` pair `(rowLabel x, colLabel x)` is a BIJECTION on `(Fin f -> Fin r')^2`. -/
def tensorBinarySlotEquiv {f r' : ℕ} (x : GF2Vec f) :
    ((Fin f → Fin r') × (Fin f → Fin r')) ≃ ((Fin f → Fin r') × (Fin f → Fin r')) where
  toFun p := (tensorRowLabel ⟨p.1, p.2⟩ x, tensorColLabel ⟨p.1, p.2⟩ x)
  invFun q :=
    (fun j => if x j then q.2 j else q.1 j,
     fun j => if x j then q.1 j else q.2 j)
  left_inv p := by
    ext j <;> simp only [tensorRowLabel, tensorColLabel] <;> cases x j <;> simp
  right_inv q := by
    ext j <;> simp only [tensorRowLabel, tensorColLabel] <;> cases x j <;> simp

/-- **Certified `Parity-#BTN` Constant Comparison (`F_8[u]` beats `F_4[u]` and `F_2[u]`):**
With `m_pkt = 2` achieved across all `F_{2^f}[u]` by `TensorPacket`, we have
`c_padic 8 = 216 / 49 < c_padic 4 = 40 / 9 < c_padic 2 = 6`. -/
theorem c_padic_eight_lt_four_lt_two :
    c_padic 8 = 216 / 49 ∧ c_padic 4 = 40 / 9 ∧ c_padic 8 < c_padic 4 ∧ c_padic 4 < c_padic 2 := by
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  have hlog8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  have hc8 : c_padic 8 = 216 / 49 := by
    unfold c_padic
    rw [show ((8 : ℕ) : ℝ) = 8 by norm_num, hlog8]
    norm_num
  have hc4 : c_padic 4 = 40 / 9 := by
    unfold c_padic
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, hlog4]
    norm_num
  refine ⟨hc8, hc4, ?_, ?_⟩
  · rw [hc8, hc4]; norm_num
  · rw [hc4, c_padic_two]; norm_num

/-! ### 4. Explicit Deterministic Bijective Linear Codes (with Honest `m_pkt` Accounting) -/

section CyclicPairQ4

/-- XOR addition on `Fin 4` (identifying `Fin 4` with `F_4 = Z_2^2`). -/
def xor4 (x y : Fin 4) : Fin 4 :=
  ⟨Nat.xor x.val y.val, by
    fin_cases x <;> fin_cases y <;> decide⟩

/-- The `q = 4` Canonical Cyclic-Pair projections `G_1(x,y,z)=(x,y), G_2=(y,z), G_3=(z,x)`. -/
def cyclicPairProj {R : Type*} (c : Fin 4) (v : R × R × R) : R × R :=
  match c.val with
  | 1 => (v.1, v.2.1)
  | 2 => (v.2.1, v.2.2)
  | 3 => (v.2.2, v.1)
  | _ => (v.1, v.2.1)

/-- Valid packet predicate for the `q = 4` Canonical Cyclic-Pair Code (`k = 3/2`, symmetric `GR = GC`). -/
def IsValidCyclicPairPacket {R : Type*} (Rlbl Clbl : Fin 4 → R × R × R) : Prop :=
  ∀ x y : Fin 4, x ≠ y → cyclicPairProj (xor4 x y) (Rlbl x) = cyclicPairProj (xor4 x y) (Clbl y)

/-- Explicit closed-form valid packet from slot-`0` pair `(r0, c0)` (denominator-free over EVERY ring!). -/
def cyclicPairPacketFrom0 {R : Type*} (r0 c0 : R × R × R) :
    (Fin 4 → R × R × R) × (Fin 4 → R × R × R) :=
  let Rlbl : Fin 4 → R × R × R := fun x =>
    match x.val with
    | 0 => (r0.1, r0.2.1, r0.2.2)
    | 1 => (c0.1, c0.2.1, r0.2.2)
    | 2 => (r0.1, c0.2.1, c0.2.2)
    | _ => (c0.1, r0.2.1, c0.2.2)
  let Clbl : Fin 4 → R × R × R := fun y =>
    match y.val with
    | 0 => (c0.1, c0.2.1, c0.2.2)
    | 1 => (r0.1, r0.2.1, c0.2.2)
    | 2 => (c0.1, r0.2.1, r0.2.2)
    | _ => (r0.1, c0.2.1, r0.2.2)
  (Rlbl, Clbl)

/-- **Exact All-Slot Bijectivity of the `q = 4` Canonical Cyclic-Pair Code (`k = 3/2`):**
Over EVERY type/ring `R` (in particular every odd prime field `ZMod P`, `P >= 3`), for EVERY
slot `s : Fin 4` and EVERY pair `(rs, cs) in R^3 x R^3`, there exists a UNIQUE valid
Cyclic-Pair packet `(Rlbl, Clbl)` with `(Rlbl s, Clbl s) = (rs, cs)`. -/
theorem cyclicPair_q4_slot_bijective {R : Type*} (s : Fin 4) (rs cs : R × R × R) :
    ∃! pkt : (Fin 4 → R × R × R) × (Fin 4 → R × R × R),
      IsValidCyclicPairPacket pkt.1 pkt.2 ∧ pkt.1 s = rs ∧ pkt.2 s = cs := by
  -- First prove exact unique reconstruction from slot 0
  have hslot0 : ∀ r0 c0 : R × R × R,
      IsValidCyclicPairPacket (cyclicPairPacketFrom0 r0 c0).1 (cyclicPairPacketFrom0 r0 c0).2 ∧
      (cyclicPairPacketFrom0 r0 c0).1 0 = r0 ∧ (cyclicPairPacketFrom0 r0 c0).2 0 = c0 ∧
      ∀ (Rl Cl : Fin 4 → R × R × R),
        IsValidCyclicPairPacket Rl Cl → Rl 0 = r0 → Cl 0 = c0 →
        (Rl, Cl) = cyclicPairPacketFrom0 r0 c0 := by
    intro r0 c0
    refine ⟨?_, rfl, rfl, ?_⟩
    · intro x y hne
      fin_cases x <;> fin_cases y <;> simp_all [xor4, cyclicPairProj, cyclicPairPacketFrom0]
    · intro Rl Cl hval hR0 hC0
      have h01 := hval 0 1 (by decide)
      have h02 := hval 0 2 (by decide)
      have h03 := hval 0 3 (by decide)
      have h10 := hval 1 0 (by decide)
      have h20 := hval 2 0 (by decide)
      have h30 := hval 3 0 (by decide)
      have h13 := hval 1 3 (by decide)
      have h31 := hval 3 1 (by decide)
      have h23 := hval 2 3 (by decide)
      have h32 := hval 3 2 (by decide)
      have h12 := hval 1 2 (by decide)
      have h21 := hval 2 1 (by decide)
      have hx01 : (xor4 0 1).val = 1 := by decide
      have hx02 : (xor4 0 2).val = 2 := by decide
      have hx03 : (xor4 0 3).val = 3 := by decide
      have hx10 : (xor4 1 0).val = 1 := by decide
      have hx20 : (xor4 2 0).val = 2 := by decide
      have hx30 : (xor4 3 0).val = 3 := by decide
      have hx13 : (xor4 1 3).val = 2 := by decide
      have hx31 : (xor4 3 1).val = 2 := by decide
      have hx23 : (xor4 2 3).val = 1 := by decide
      have hx32 : (xor4 3 2).val = 1 := by decide
      have hx12 : (xor4 1 2).val = 3 := by decide
      have hx21 : (xor4 2 1).val = 3 := by decide
      simp only [cyclicPairProj, hx01, hx02, hx03, hx10, hx20, hx30, hx13, hx31, hx23, hx32,
        hx12, hx21, hR0, hC0, Prod.mk.injEq] at h01 h02 h03 h10 h20 h30 h13 h31 h23 h32 h12 h21
      apply Prod.ext
      · funext x
        fin_cases x <;>
          simp only [cyclicPairPacketFrom0, Prod.ext_iff] <;>
          simp_all
      · funext x
        fin_cases x <;>
          simp only [cyclicPairPacketFrom0, Prod.ext_iff] <;>
          simp_all
  -- Translate slot `s` to slot `0` via XOR automorphism `x |-> xor4 x s`
  have hxor_inv : ∀ x : Fin 4, xor4 (xor4 x s) s = x := by
    intro x; fin_cases x <;> fin_cases s <;> decide
  have hxor_diff : ∀ x y : Fin 4, xor4 (xor4 x s) (xor4 y s) = xor4 x y := by
    intro x y; fin_cases x <;> fin_cases y <;> fin_cases s <;> decide
  have hxor_self : xor4 s s = 0 := by fin_cases s <;> decide
  obtain ⟨hval0, hR0, hC0, huniq0⟩ := hslot0 rs cs
  let base := cyclicPairPacketFrom0 rs cs
  refine ⟨(fun x => base.1 (xor4 x s), fun y => base.2 (xor4 y s)), ?_, ?_⟩
  · refine ⟨?_, by simp [hxor_self, base, hR0], by simp [hxor_self, base, hC0]⟩
    intro x y hne
    have hne' : xor4 x s ≠ xor4 y s := by
      intro heq; apply hne
      have := congrArg (fun z => xor4 z s) heq
      rwa [hxor_inv, hxor_inv] at this
    have h := hval0 (xor4 x s) (xor4 y s) hne'
    rwa [hxor_diff] at h
  · rintro ⟨Rl, Cl⟩ ⟨hval, hRs, hCs⟩
    have hshift_val : IsValidCyclicPairPacket (fun x => Rl (xor4 x s)) (fun y => Cl (xor4 y s)) := by
      intro x y hne
      have hne' : xor4 x s ≠ xor4 y s := by
        intro heq; apply hne
        have := congrArg (fun z => xor4 z s) heq
        rwa [hxor_inv, hxor_inv] at this
      have h := hval (xor4 x s) (xor4 y s) hne'
      rwa [hxor_diff] at h
    have h0s : xor4 0 s = s := by fin_cases s <;> decide
    have heq := huniq0 (fun x => Rl (xor4 x s)) (fun y => Cl (xor4 y s)) hshift_val
      (by simpa [h0s] using hRs) (by simpa [h0s] using hCs)
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    apply Prod.ext
    · funext x
      have := congrFun h1 (xor4 x s)
      rwa [hxor_inv] at this
    · funext y
      have := congrFun h2 (xor4 y s)
      rwa [hxor_inv] at this

/-- **Honest `m_pkt = 4` Audit Witness for the `q = 4` Cyclic-Pair Code:**
Even though the `q = 4` Cyclic-Pair Code is bijective at every slot, a generic valid packet
has `4` pairwise distinct groups under `G_1` (`m_pkt = 4`, incurring a `3x` mode-variable
blowup in [378] Eq. (D.12), which is why the `m_pkt = 2` Tensor-Product Binary Code beats it). -/
theorem cyclicPair_q4_m_pkt_four :
    let pkt := cyclicPairPacketFrom0 ((0 : ZMod 5), 0, 0) ((1 : ZMod 5), 1, 1)
    IsValidCyclicPairPacket pkt.1 pkt.2 ∧
    (Finset.univ.image (fun x : Fin 4 => cyclicPairProj 1 (pkt.1 x))).card = 4 := by
  intro pkt
  refine ⟨?_, ?_⟩
  · intro x y hne
    fin_cases x <;> fin_cases y <;> simp_all [pkt, xor4, cyclicPairProj, cyclicPairPacketFrom0]
  · decide

end CyclicPairQ4

section AsymmetricP3

/-- Explicit `(a = 3, b = 2)` bipartite-asymmetric linear projections for `p = 3` (`k = 3/2`):
`GR_1(x,y,z) = (x, y)`, `GR_2(x,y,z) = (y, z)`,
`GC_1(x,y,z) = (x + z, y + z)`, `GC_2(x,y,z) = (x + y, y + 2*z)`. -/
def asymP3Row {F : Type*} [CommRing F] (c : Fin 3) (v : F × F × F) : F × F :=
  match c.val with
  | 1 => (v.1, v.2.1)
  | 2 => (v.2.1, v.2.2)
  | _ => (v.1, v.2.1)

def asymP3Col {F : Type*} [CommRing F] (c : Fin 3) (v : F × F × F) : F × F :=
  match c.val with
  | 1 => (v.1 + v.2.2, v.2.1 + v.2.2)
  | 2 => (v.1 + v.2.1, v.2.1 + 2 * v.2.2)
  | _ => (v.1, v.2.1)

/-- Cyclic subtraction `(y - x) mod 3` on `Fin 3`. -/
def sub3 (y x : Fin 3) : Fin 3 :=
  ⟨(y.val + 3 - x.val) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Valid packet predicate for the `p = 3` `(a = 3, b = 2)` bipartite-asymmetric code. -/
def IsValidAsymP3Packet {F : Type*} [CommRing F] (Rlbl Clbl : Fin 3 → F × F × F) : Prop :=
  ∀ x y : Fin 3, x ≠ y → asymP3Row (sub3 y x) (Rlbl x) = asymP3Col (sub3 y x) (Clbl y)

/-- Explicit closed-form valid packet from slot-`0` pair `(r0, c0)` over any field with `2 != 0`. -/
noncomputable def asymP3PacketFrom0 {F : Type*} [Field F] (r0 c0 : F × F × F) :
    (Fin 3 → F × F × F) × (Fin 3 → F × F × F) :=
  let (r00, r01, r02) := r0
  let (c00, c01, c02) := c0
  let inv2 : F := (2 : F)⁻¹
  let Rlbl : Fin 3 → F × F × F := fun x =>
    match x.val with
    | 0 => (r00, r01, r02)
    | 1 => (r01 + 2 * r02 - 3 * c00 - 3 * c01, c00 + c01, c01 + 2 * c02)
    | _ => (c00 + c02, c01 + c02, inv2 * (r00 + 3 * r01 - c01 - c02))
  let Clbl : Fin 3 → F × F × F := fun y =>
    match y.val with
    | 0 => (c00, c01, c02)
    | 1 => (inv2 * (r00 - r01 + c01 + c02), inv2 * (-r00 + r01 + c01 + c02),
            inv2 * (r00 + r01 - c01 - c02))
    | _ => (r01 + r02 - 2 * c00 - 2 * c01, -r02 + 2 * c00 + 2 * c01, r02 - c00 - c01)
  (Rlbl, Clbl)

/-- **Exact All-Slot Bijectivity of the `p = 3` `(a = 3, b = 2)` Bipartite-Asymmetric Code (`k = 3/2`):**
Over EVERY field `F` of characteristic `!= 2` (in particular `ZMod P` for every odd prime `P >= 3`),
for EVERY slot `s : Fin 3` and EVERY pair `(rs, cs) in F^3 x F^3`, there exists a UNIQUE valid
packet `(Rlbl, Clbl)` with `(Rlbl s, Clbl s) = (rs, cs)`. (By `odd_prime_packet_needs_three_groups`,
generic packets still have `m_pkt = 3` distinct groups.) -/
theorem asymmetric_p3_slot_bijective {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (s : Fin 3) (rs cs : F × F × F) :
    ∃! pkt : (Fin 3 → F × F × F) × (Fin 3 → F × F × F),
      IsValidAsymP3Packet pkt.1 pkt.2 ∧ pkt.1 s = rs ∧ pkt.2 s = cs := by
  have hslot0 : ∀ r0 c0 : F × F × F,
      IsValidAsymP3Packet (asymP3PacketFrom0 r0 c0).1 (asymP3PacketFrom0 r0 c0).2 ∧
      (asymP3PacketFrom0 r0 c0).1 0 = r0 ∧ (asymP3PacketFrom0 r0 c0).2 0 = c0 ∧
      ∀ (Rl Cl : Fin 3 → F × F × F),
        IsValidAsymP3Packet Rl Cl → Rl 0 = r0 → Cl 0 = c0 →
        (Rl, Cl) = asymP3PacketFrom0 r0 c0 := by
    rintro ⟨r00, r01, r02⟩ ⟨c00, c01, c02⟩
    refine ⟨?_, rfl, rfl, ?_⟩
    · intro x y hne
      fin_cases x <;> fin_cases y <;>
        simp_all only [ne_eq, not_true_eq_false, sub3, asymP3Row, asymP3Col, asymP3PacketFrom0,
          Prod.mk.injEq] <;>
        constructor <;> field_simp [h2] <;> ring
    · intro Rl Cl hval hR0 hC0
      have h01 := hval 0 1 (by decide)
      have h02 := hval 0 2 (by decide)
      have h10 := hval 1 0 (by decide)
      have h12 := hval 1 2 (by decide)
      have h20 := hval 2 0 (by decide)
      have h21 := hval 2 1 (by decide)
      have hs01 : (sub3 1 0).val = 1 := by decide
      have hs02 : (sub3 2 0).val = 2 := by decide
      have hs10 : (sub3 0 1).val = 2 := by decide
      have hs12 : (sub3 2 1).val = 1 := by decide
      have hs20 : (sub3 0 2).val = 1 := by decide
      have hs21 : (sub3 1 2).val = 2 := by decide
      simp only [asymP3Row, asymP3Col, hs01, hs02, hs10, hs12, hs20, hs21, hR0, hC0,
        Prod.mk.injEq] at h01 h02 h10 h12 h20 h21
      rcases h01 with ⟨e01a, e01b⟩; rcases h02 with ⟨e02a, e02b⟩
      rcases h10 with ⟨e10a, e10b⟩; rcases h12 with ⟨e12a, e12b⟩
      rcases h20 with ⟨e20a, e20b⟩; rcases h21 with ⟨e21a, e21b⟩
      have hC1_2 : (Cl 1).2.2 = (2 : F)⁻¹ * (r00 + r01 - c01 - c02) := by
        field_simp [h2]; linear_combination -e01a - e01b + e21a - e20b
      have hC1_0 : (Cl 1).1 = (2 : F)⁻¹ * (r00 - r01 + c01 + c02) := by
        field_simp [h2]; linear_combination -e01a + e01b - e21a + e20b
      have hC1_1 : (Cl 1).2.1 = (2 : F)⁻¹ * (-r00 + r01 + c01 + c02) := by
        field_simp [h2]; linear_combination e01a - e01b - e21a + e20b
      have hR2_2 : (Rl 2).2.2 = (2 : F)⁻¹ * (r00 + 3 * r01 - c01 - c02) := by
        field_simp [h2]; linear_combination -e01a - 3 * e01b + e21a + 2 * e21b - e20b
      have hC2_2 : (Cl 2).2.2 = r02 - c00 - c01 := by linear_combination -e02b + e12b - e10a
      have hC2_1 : (Cl 2).2.1 = -r02 + 2 * c00 + 2 * c01 := by linear_combination e02b - 2 * e12b + 2 * e10a
      have hC2_0 : (Cl 2).1 = r01 + r02 - 2 * c00 - 2 * c01 := by
        linear_combination -e02a - e02b + 2 * e12b - 2 * e10a
      have hR1_0 : (Rl 1).1 = r01 + 2 * r02 - 3 * c00 - 3 * c01 := by
        linear_combination e12a - e02a - 2 * e02b + 3 * e12b - 3 * e10a
      apply Prod.ext
      · funext x
        fin_cases x
        · exact hR0
        · simp only [asymP3PacketFrom0, Prod.ext_iff]; exact ⟨hR1_0, e10a, e10b⟩
        · simp only [asymP3PacketFrom0, Prod.ext_iff]; exact ⟨e20a, e20b, hR2_2⟩
      · funext x
        fin_cases x
        · exact hC0
        · simp only [asymP3PacketFrom0, Prod.ext_iff]; exact ⟨hC1_0, hC1_1, hC1_2⟩
        · simp only [asymP3PacketFrom0, Prod.ext_iff]; exact ⟨hC2_0, hC2_1, hC2_2⟩
  -- Cyclic shift symmetry on `Fin 3` extends slot-0 bijectivity to EVERY slot `s : Fin 3`
  let add3 (x y : Fin 3) : Fin 3 := ⟨(x.val + y.val) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hsub_add : ∀ x y : Fin 3, sub3 (add3 y s) (add3 x s) = sub3 y x := by
    intro x y; fin_cases x <;> fin_cases y <;> fin_cases s <;> decide
  have hadd_sub : ∀ x : Fin 3, add3 (sub3 x s) s = x := by
    intro x; fin_cases x <;> fin_cases s <;> decide
  have hsub_add_cancel : ∀ x : Fin 3, sub3 (add3 x s) s = x := by
    intro x; fin_cases x <;> fin_cases s <;> decide
  have hsub_self : sub3 s s = 0 := by fin_cases s <;> decide
  have hadd_zero : add3 0 s = s := by fin_cases s <;> decide
  obtain ⟨hval0, hR0, hC0, huniq0⟩ := hslot0 rs cs
  let base := asymP3PacketFrom0 rs cs
  refine ⟨(fun x => base.1 (sub3 x s), fun y => base.2 (sub3 y s)), ?_, ?_⟩
  · refine ⟨?_, by simp [hsub_self, base, hR0], by simp [hsub_self, base, hC0]⟩
    intro x y hne
    have hne' : sub3 x s ≠ sub3 y s := by
      intro heq; apply hne
      have := congrArg (fun z => add3 z s) heq
      rwa [hadd_sub, hadd_sub] at this
    have h := hval0 (sub3 x s) (sub3 y s) hne'
    have hdiff : sub3 (sub3 y s) (sub3 x s) = sub3 y x := by
      fin_cases x <;> fin_cases y <;> fin_cases s <;> decide
    rwa [hdiff] at h
  · rintro ⟨Rl, Cl⟩ ⟨hval, hRs, hCs⟩
    have hshift_val : IsValidAsymP3Packet (fun x => Rl (add3 x s)) (fun y => Cl (add3 y s)) := by
      intro x y hne
      have hne' : add3 x s ≠ add3 y s := by
        intro heq; apply hne
        have := congrArg (fun z => sub3 z s) heq
        rwa [hsub_add_cancel, hsub_add_cancel] at this
      have h := hval (add3 x s) (add3 y s) hne'
      rwa [hsub_add] at h
    have heq := huniq0 (fun x => Rl (add3 x s)) (fun y => Cl (add3 y s)) hshift_val
      (by simpa [hadd_zero] using hRs) (by simpa [hadd_zero] using hCs)
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    apply Prod.ext
    · funext x
      have := congrFun h1 (sub3 x s)
      rwa [hadd_sub] at this
    · funext y
      have := congrFun h2 (sub3 y s)
      rwa [hadd_sub] at this

end AsymmetricP3

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

private example : ∃ (R C : Fin 3 → ℚ × ℚ × ℚ),
    IsValidAsymP3Packet R C ∧ R 0 = (1, 2, 3) ∧ C 0 = (4, 5, 6) := by
  obtain ⟨⟨R, C⟩, ⟨hval, hR0, hC0⟩, _⟩ :=
    asymmetric_p3_slot_bijective (F := ℚ) (by norm_num) 0 (1, 2, 3) (4, 5, 6)
  exact ⟨R, C, hval, hR0, hC0⟩

end SubexpFactoring.PacketSeparationCodes
