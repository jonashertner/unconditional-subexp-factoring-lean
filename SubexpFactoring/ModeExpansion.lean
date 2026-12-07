module

public import SubexpFactoring.CauchyKernel
public import SubexpFactoring.CollisionPacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Ultrametric Geometric-Series Mode Expansion & Laplace Counting (OpenAI [378] Eqs. (D.12)-(D.15))

This module formalizes OpenAI [378] Appendix D.4.5 for `p = 2`:

1. **Bit-`i` Column Tiling & Crossing Valuation Bound (`tileBase`, `tileIdx`,
   `crossing_sub_val_le`):** Writing `y = y0 + 2^(i+1) * j` (`0 <= y0 < 2^(i+1)`) keeps
   bit `i` constant on each tile and proves `intVal 2 (t - y0 + x) <= i` (and `!= 0`)
   for every crossing row slot `x` (`x.testBit i = y0.testBit i`).
2. **Exact Finite Geometric-Series Expansion Eq. (D.12) (`modeCoeffDVR`, `modeCoeffQuot`,
   `modeCoeffDVR_dvd`, `modeExpansion_dvr_dvd`, `modeExpansion_quot_eq`):**
   Over `O = Z_(2)[U]/(f)` and `O / (2^P)`, proves the exact congruence
   `W_{xy}(t + 2^(a+1) * zeta) = sum_{b < P - 1} modeCoeff(x, y0, b) * j^b (mod 2^P)`
   with zero truncation error and exact `2^(b + 1)` divisibility of every mode coefficient.
3. **Deterministic Weighted Mode-Tuple Enumerator (`enumWeightedTuples`,
   `mem_enumWeightedTuples_iff`, `nodup_enumWeightedTuples`):**
   Executable DFS enumerator for all mode-exponent tuples `beta` with `sum w_Z beta_Z < B`,
   together with its exact bijection to `validModeTuples`.
4. **Laplace Generating-Function Bound Eq. (D.15) (`card_validModeTuples_le_exp`,
   `card_validModeTuples_le_two_pow`):**
   Proves `#{beta : sum w_Z beta_Z < B} <= exp(6 * sqrt(K * B)) <= 2^(12 * sqrt(K * B))`
   whenever at most `K` modes have any given weight `j >= 1`.
-/

@[expose] public section

namespace SubexpFactoring.ModeExpansion

open scoped BigOperators
open Polynomial SubexpFactoring.UnramifiedRing SubexpFactoring.CauchyKernel
open SubexpFactoring.CollisionPacking

/-! ### 1. Bit-`i` Column Tiling and Crossing Valuation Bound -/

/-- Column tile residue `y0 = y % 2^(i + 1)`. -/
def tileBase (i y : ℕ) : ℕ := y % 2 ^ (i + 1)

/-- Column tile index `j = y / 2^(i + 1)`. -/
def tileIdx (i y : ℕ) : ℕ := y / 2 ^ (i + 1)

lemma tileBase_lt (i y : ℕ) : tileBase i y < 2 ^ (i + 1) :=
  Nat.mod_lt y (Nat.two_pow_pos (i + 1))

lemma tileBase_add_mul_tileIdx (i y : ℕ) :
    tileBase i y + 2 ^ (i + 1) * tileIdx i y = y := by
  unfold tileBase tileIdx
  rw [Nat.mod_add_div]

lemma testBit_tileBase (i y : ℕ) : (tileBase i y).testBit i = y.testBit i := by
  unfold tileBase
  rw [Nat.testBit_mod_two_pow]
  simp

/-- **Crossing Valuation Bound (OpenAI [378] Section D.4.5):**
If `t != 0` has `i = intVal 2 t`, and `x, y0 : N` agree in bit `i`, then `2^(i+1)` does NOT
divide `t - y0 + x`. Consequently `t - y0 + x != 0` and `intVal 2 (t - y0 + x) <= i`. -/
theorem not_two_pow_succ_dvd_crossing {t : ℤ} (ht0 : t ≠ 0) {x y0 : ℕ}
    (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t)) :
    ¬ (((2 : ℤ) ^ (intVal 2 t + 1)) ∣ (t - (y0 : ℤ) + (x : ℤ))) := by
  set i := intVal 2 t
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hsub : (y0 : ℤ) - (x : ℤ) = t - (2 : ℤ) ^ (i + 1) * k := by linarith
  have ht_dvd : ((2 : ℤ) ^ i) ∣ t := pow_intVal_dvd_int 2 t
  have ht_ndvd : ¬ (((2 : ℤ) ^ (i + 1)) ∣ t) := by
    intro h
    have hle := (pow_dvd_int_iff_le_intVal Nat.prime_two ht0 (i + 1)).mp h
    omega
  obtain ⟨u, hu⟩ := ht_dvd
  have hu_odd : u % 2 ≠ 0 := by
    intro h0
    apply ht_ndvd
    obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h0
    refine ⟨w, ?_⟩
    rw [hu, hw, pow_succ]; ring
  have h2i_pos : (0 : ℤ) < (2 : ℤ) ^ i := pow_pos (by norm_num) i
  have hdiff : (y0 : ℤ) = (x : ℤ) + (2 : ℤ) ^ i * (u - 2 * k) := by
    rw [pow_succ] at hsub; linarith
  have hdiv : (y0 : ℤ) / (2 : ℤ) ^ i - (x : ℤ) / (2 : ℤ) ^ i = u - 2 * k := by
    have h1 : ((x : ℤ) + (2 : ℤ) ^ i * (u - 2 * k)) / (2 : ℤ) ^ i =
        (x : ℤ) / (2 : ℤ) ^ i + (u - 2 * k) :=
      Int.add_mul_ediv_left _ _ (ne_of_gt h2i_pos)
    rw [hdiff, h1]; ring
  have hmod_eq : (x / 2 ^ i) % 2 = (y0 / 2 ^ i) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hcross
    have hlt1 : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hlt2 : (y0 / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have := decide_eq_decide.mp hcross
    omega
  have hmod_z : ((y0 : ℤ) / (2 : ℤ) ^ i) % 2 = ((x : ℤ) / (2 : ℤ) ^ i) % 2 := by
    have h1 : ((y0 / 2 ^ i : ℕ) : ℤ) = (y0 : ℤ) / (2 : ℤ) ^ i := by exact_mod_cast rfl
    have h2 : ((x / 2 ^ i : ℕ) : ℤ) = (x : ℤ) / (2 : ℤ) ^ i := by exact_mod_cast rfl
    rw [← h1, ← h2]
    exact_mod_cast hmod_eq.symm
  have hsub_mod : (u - 2 * k) % 2 = 0 := by
    rw [← hdiv, Int.sub_emod, hmod_z, sub_self, Int.zero_emod]
  have hu_mod : u % 2 = 0 := by omega
  exact hu_odd hu_mod

theorem crossing_sub_ne_zero {t : ℤ} (ht0 : t ≠ 0) {x y0 : ℕ}
    (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t)) :
    t - (y0 : ℤ) + (x : ℤ) ≠ 0 := by
  intro h0
  exact not_two_pow_succ_dvd_crossing ht0 hcross (by rw [h0]; exact dvd_zero _)

theorem crossing_sub_val_le {t : ℤ} (ht0 : t ≠ 0) {x y0 : ℕ}
    (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t)) :
    intVal 2 (t - (y0 : ℤ) + (x : ℤ)) ≤ intVal 2 t := by
  by_contra hgt
  have hge : intVal 2 t + 1 ≤ intVal 2 (t - (y0 : ℤ) + (x : ℤ)) := by omega
  have hne := crossing_sub_ne_zero ht0 hcross
  have hdvd := (pow_dvd_int_iff_le_intVal Nat.prime_two hne (intVal 2 t + 1)).mpr hge
  exact not_two_pow_succ_dvd_crossing ht0 hcross hdvd

/-! ### 2. Exact Finite Geometric-Series Expansion Eq. (D.12) over `O` and `O / (2^P)` -/

section GeometricExpansion

variable (D : UnramData 2)

/-- Odd part `u0 = (t - y0 + x) / 2^(intVal 2 (t - y0 + x))` of the crossing shift. -/
def crossingOddPart (t : ℤ) (x y0 : ℕ) : ℤ :=
  (t - (y0 : ℤ) + (x : ℤ)) / (2 : ℤ) ^ intVal 2 (t - (y0 : ℤ) + (x : ℤ))

lemma crossingOddPart_not_even {t : ℤ} (ht0 : t ≠ 0) {x y0 : ℕ}
    (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t)) :
    ¬ ((2 : ℤ) ∣ crossingOddPart t x y0) := by
  set d0 : ℤ := t - (y0 : ℤ) + (x : ℤ)
  set v := intVal 2 d0
  have hd0_ne : d0 ≠ 0 := crossing_sub_ne_zero ht0 hcross
  have hmul : (2 : ℤ) ^ v * crossingOddPart t x y0 = d0 :=
    Int.mul_ediv_cancel' (pow_intVal_dvd_int 2 d0)
  rintro ⟨w, hw⟩
  have hdvd : ((2 : ℤ) ^ (v + 1)) ∣ d0 := by
    refine ⟨w, ?_⟩
    calc d0 = (2 : ℤ) ^ v * crossingOddPart t x y0 := hmul.symm
      _ = (2 : ℤ) ^ v * (2 * w) := by rw [hw]
      _ = (2 : ℤ) ^ (v + 1) * w := by rw [pow_succ]; ring
  have hle := (pow_dvd_int_iff_le_intVal Nat.prime_two hd0_ne (v + 1)).mp hdvd
  omega

/-- Unit factor `U = u0 + 2^(a + 1 - v) * zeta` in `O = D.UnramDVR` so that
`t + 2^(a+1)*zeta - y0 + x = 2^v * U`. -/
noncomputable def denomUnitDVR (a : ℕ) (t : ℤ) (x y0 : ℕ) (ζ : D.UnramDVR) : D.UnramDVR :=
  (crossingOddPart t x y0 : D.UnramDVR) +
    (2 : D.UnramDVR) ^ (a + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) * ζ

/-- Reduction of `denomUnitDVR` to `O / (2^P)`. -/
noncomputable def denomUnitQuot (a P : ℕ) (t : ℤ) (x y0 : ℕ) (ζq : D.UnramQuot P) : D.UnramQuot P :=
  (crossingOddPart t x y0 : D.UnramQuot P) +
    (2 : D.UnramQuot P) ^ (a + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) * ζq

lemma dvrToQuot_denomUnitDVR (a P : ℕ) (t : ℤ) (x y0 : ℕ) (ζ : D.UnramDVR) :
    D.dvrToQuot P (denomUnitDVR D a t x y0 ζ) =
      denomUnitQuot D a P t x y0 (D.dvrToQuot P ζ) := by
  simp only [denomUnitDVR, denomUnitQuot, map_add, map_mul, map_pow, map_intCast, map_ofNat]

lemma denomUnitDVR_isUnit {a : ℕ} {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζ : D.UnramDVR) :
    IsUnit (denomUnitDVR D a t x y0 ζ) := by
  have hv_le : intVal 2 (t - (y0 : ℤ) + (x : ℤ)) ≤ intVal 2 t := crossing_sub_val_le ht0 hcross
  have hexp : 1 ≤ a + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ)) := by omega
  apply D.isUnit_dvr_of_dvrToModP_ne_zero
  unfold denomUnitDVR
  rw [map_add, map_mul, map_pow, map_intCast, map_ofNat]
  have h2zero : (2 : D.ResidueField) = 0 := by
    have h1 : (2 : D.ResidueField) = AdjoinRoot.of D.fModP (2 : ZMod 2) := by
      rw [map_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h1, h2, map_zero]
  have hpow0 : (2 : D.ResidueField) ^ (a + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) = 0 := by
    rw [h2zero, zero_pow (by omega)]
  rw [hpow0, zero_mul, add_zero]
  have hodd : ¬ ((2 : ℤ) ∣ crossingOddPart t x y0) := crossingOddPart_not_even ht0 hcross
  have hmod2 : (crossingOddPart t x y0 : ZMod 2) = 1 := by
    have hne : (crossingOddPart t x y0 : ZMod 2) ≠ 0 := by
      intro h0
      exact hodd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
    apply ZMod.val_injective
    have hlt : (crossingOddPart t x y0 : ZMod 2).val < 2 := ZMod.val_lt _
    have hne0 : (crossingOddPart t x y0 : ZMod 2).val ≠ 0 := by
      intro h0
      exact hne (ZMod.val_injective _ (by simpa using h0))
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    omega
  have hcast : (crossingOddPart t x y0 : D.ResidueField) =
      AdjoinRoot.of D.fModP (crossingOddPart t x y0 : ZMod 2) := by
    rw [map_intCast]
  rw [hcast, hmod2, map_one]
  exact one_ne_zero

lemma denomUnitQuot_isUnit {a P : ℕ} (hP : 1 ≤ P) {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζq : D.UnramQuot P) :
    IsUnit (denomUnitQuot D a P t x y0 ζq) := by
  have hlift : D.dvrToQuot P (D.canonLiftToDVR ζq) = ζq := by
    rw [D.dvrToQuot_canonLiftToDVR hP]
    have := D.reduceQuot_canonLift hP le_rfl ζq
    simpa [D.reduceQuot_refl] using this
  rw [← hlift, ← dvrToQuot_denomUnitDVR]
  exact (denomUnitDVR_isUnit D ht0 hi hcross (D.canonLiftToDVR ζq)).map (D.dvrToQuot P)

/-- Geometric ratio `2^(i + 1) / (T - y0 + x) = 2^(i + 1 - v) * U^(-1)` in `O = D.UnramDVR`. -/
noncomputable def modeRatioDVR {a : ℕ} {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζ : D.UnramDVR) : D.UnramDVR :=
  (2 : D.UnramDVR) ^ (intVal 2 t + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) *
    ((denomUnitDVR_isUnit D ht0 hi hcross ζ).unit⁻¹ : D.UnramDVRˣ)

/-- Leading mode factor `C(T) / (C'(0) * (T - y0 + x))` in `O = D.UnramDVR`. -/
noncomputable def modeLeadDVR {a : ℕ} {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζ : D.UnramDVR) : D.UnramDVR :=
  (2 : D.UnramDVR) ^ (a + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) * ζ *
    (WShiftedDVR D a t t).eval ζ *
    ((denomUnitDVR_isUnit D ht0 hi hcross ζ).unit⁻¹ : D.UnramDVRˣ)

/-- Mode coefficient `c_{x, y0, b}` in `O = D.UnramDVR` (`modeLead * modeRatio^b`). -/
noncomputable def modeCoeffDVR {a : ℕ} {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζ : D.UnramDVR) (b : ℕ) : D.UnramDVR :=
  modeLeadDVR D ht0 hi hcross ζ * (modeRatioDVR D ht0 hi hcross ζ) ^ b

/-- Geometric ratio directly in `O / (2^P)`. -/
noncomputable def modeRatioQuot {a P : ℕ} (hP : 1 ≤ P) {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζq : D.UnramQuot P) : D.UnramQuot P :=
  (2 : D.UnramQuot P) ^ (intVal 2 t + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) *
    ((denomUnitQuot_isUnit D hP ht0 hi hcross ζq).unit⁻¹ : (D.UnramQuot P)ˣ)

/-- Leading mode factor directly in `O / (2^P)`. -/
noncomputable def modeLeadQuot {a P : ℕ} (hP : 1 ≤ P) {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζq : D.UnramQuot P) : D.UnramQuot P :=
  (2 : D.UnramQuot P) ^ (a + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) * ζq *
    (WShiftedQuot D a P t t).eval ζq *
    ((denomUnitQuot_isUnit D hP ht0 hi hcross ζq).unit⁻¹ : (D.UnramQuot P)ˣ)

/-- Mode coefficient `c_{x, y0, b}` directly in `O / (2^P)` (zero DVR access at runtime!). -/
noncomputable def modeCoeffQuot {a P : ℕ} (hP : 1 ≤ P) {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζq : D.UnramQuot P) (b : ℕ) : D.UnramQuot P :=
  modeLeadQuot D hP ht0 hi hcross ζq * (modeRatioQuot D hP ht0 hi hcross ζq) ^ b

private lemma unit_inv_eq_of_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R} {b : S} (ha : IsUnit a) (hb : IsUnit b) (h : φ a = b) :
    φ (ha.unit⁻¹ : Rˣ) = (hb.unit⁻¹ : Sˣ) := by
  have h1 : b * φ (ha.unit⁻¹ : Rˣ) = 1 := by
    rw [← h, ← map_mul, show a * (ha.unit⁻¹ : Rˣ) = (ha.unit : R) * (ha.unit⁻¹ : Rˣ) from
      by rw [ha.unit_spec], Units.mul_inv, map_one]
  calc φ (ha.unit⁻¹ : Rˣ)
      = 1 * φ (ha.unit⁻¹ : Rˣ) := (one_mul _).symm
    _ = ((hb.unit⁻¹ : Sˣ) * (hb.unit : S)) * φ (ha.unit⁻¹ : Rˣ) := by rw [Units.inv_mul]
    _ = (hb.unit⁻¹ : Sˣ) * (b * φ (ha.unit⁻¹ : Rˣ)) := by rw [hb.unit_spec, mul_assoc]
    _ = (hb.unit⁻¹ : Sˣ) := by rw [h1, mul_one]

lemma dvrToQuot_modeCoeffDVR {a P : ℕ} (hP : 1 ≤ P) {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζ : D.UnramDVR) (b : ℕ) :
    D.dvrToQuot P (modeCoeffDVR D ht0 hi hcross ζ b) =
      modeCoeffQuot D hP ht0 hi hcross (D.dvrToQuot P ζ) b := by
  have hinv := unit_inv_eq_of_map (D.dvrToQuot P)
    (denomUnitDVR_isUnit D ht0 hi hcross ζ)
    (denomUnitQuot_isUnit D hP ht0 hi hcross (D.dvrToQuot P ζ))
    (dvrToQuot_denomUnitDVR D a P t x y0 ζ)
  have hW : D.dvrToQuot P ((WShiftedDVR D a t t).eval ζ) =
      (WShiftedQuot D a P t t).eval (D.dvrToQuot P ζ) := by
    unfold WShiftedQuot
    rw [Polynomial.eval_map_apply]
  unfold modeCoeffDVR modeCoeffQuot modeLeadDVR modeLeadQuot modeRatioDVR modeRatioQuot
  simp only [map_mul, map_pow, map_ofNat, hinv, hW]

/-- **Exact `2^(b+1)` Divisibility of Mode Coefficients (Weight `w_Z = b + 1`):**
Every mode coefficient `modeCoeffDVR` of degree `b` is divisible by `2^(b + 1)` in `O`. -/
theorem modeCoeffDVR_dvd {a : ℕ} {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζ : D.UnramDVR) (b : ℕ) :
    (2 : D.UnramDVR) ^ (b + 1) ∣ modeCoeffDVR D ht0 hi hcross ζ b := by
  have hv_le : intVal 2 (t - (y0 : ℤ) + (x : ℤ)) ≤ intVal 2 t := crossing_sub_val_le ht0 hcross
  have h2_lead : (2 : D.UnramDVR) ∣ modeLeadDVR D ht0 hi hcross ζ := by
    unfold modeLeadDVR
    have h1 : (2 : D.UnramDVR) ∣ (2 : D.UnramDVR) ^ (a + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) :=
      dvd_pow_self _ (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _) _
  have h2_ratio : (2 : D.UnramDVR) ∣ modeRatioDVR D ht0 hi hcross ζ := by
    unfold modeRatioDVR
    have h1 : (2 : D.UnramDVR) ∣ (2 : D.UnramDVR) ^ (intVal 2 t + 1 - intVal 2 (t - (y0 : ℤ) + (x : ℤ))) :=
      dvd_pow_self _ (by omega)
    exact dvd_mul_of_dvd_left h1 _
  unfold modeCoeffDVR
  rw [pow_succ']
  exact mul_dvd_mul h2_lead (pow_dvd_pow_of_dvd h2_ratio b)

theorem modeCoeffQuot_dvd {a P : ℕ} (hP : 1 ≤ P) {t : ℤ} (ht0 : t ≠ 0) (hi : intVal 2 t < a)
    {x y0 : ℕ} (hcross : x.testBit (intVal 2 t) = y0.testBit (intVal 2 t))
    (ζq : D.UnramQuot P) (b : ℕ) :
    (2 : D.UnramQuot P) ^ (b + 1) ∣ modeCoeffQuot D hP ht0 hi hcross ζq b := by
  have hlift : D.dvrToQuot P (D.canonLiftToDVR ζq) = ζq := by
    rw [D.dvrToQuot_canonLiftToDVR hP]
    simpa [D.reduceQuot_refl] using D.reduceQuot_canonLift hP le_rfl ζq
  rw [← hlift, ← dvrToQuot_modeCoeffDVR]
  obtain ⟨w, hw⟩ := modeCoeffDVR_dvd D ht0 hi hcross (D.canonLiftToDVR ζq) b
  exact ⟨D.dvrToQuot P w, by rw [hw, map_mul, map_pow, map_ofNat]⟩

/-- Helper telescoping identity for finite geometric series in any commutative ring. -/
private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (r : R) (N : ℕ) :
    (1 - r) * (∑ b ∈ Finset.range N, r ^ b) = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **OpenAI [378] Eq. (D.12) in `O = D.UnramDVR`:**
For every active `t in gridS 2 a \ {0}` with `i = intVal 2 t < a`, every crossing pair `(x, y)`
(`x, y < 2^a`, `x.testBit i = y.testBit i`), `y0 = tileBase i y`, `j = tileIdx i y`, and any
`P >= 1`, the difference between `W_{xy}(t + 2^(a+1)*zeta)` and the truncated geometric sum
`sum_{b < P - 1} modeCoeffDVR(b) * j^b` is divisible by `2^P` in `D.UnramDVR`. -/
theorem modeExpansion_dvr_dvd {a P : ℕ} (hP : 1 ≤ P)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    {x y : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ a)
    (hcross : x.testBit (intVal 2 t) = y.testBit (intVal 2 t))
    (ζ : D.UnramDVR) :
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hcross0 : x.testBit (intVal 2 t) = (tileBase (intVal 2 t) y).testBit (intVal 2 t) := by
      rw [testBit_tileBase]; exact hcross
    (2 : D.UnramDVR) ^ P ∣
      ((WShiftedDVR D a t ((y : ℤ) - (x : ℤ))).eval ζ -
        ∑ b ∈ Finset.range (P - 1),
          modeCoeffDVR D ht0 hi hcross0 ζ b * ((tileIdx (intVal 2 t) y : ℕ) : D.UnramDVR) ^ b) := by
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have htS : t ∈ gridS 2 a := (Finset.mem_erase.mp ht).2
  have hcross0 : x.testBit (intVal 2 t) = (tileBase (intVal 2 t) y).testBit (intVal 2 t) := by
    rw [testBit_tileBase]; exact hcross
  set i := intVal 2 t
  set y0 := tileBase i y
  set j := tileIdx i y
  set d : ℤ := (y : ℤ) - (x : ℤ)
  set d0 : ℤ := t - (y0 : ℤ) + (x : ℤ)
  set v := intVal 2 d0
  set U := denomUnitDVR D a t x y0 ζ
  set r := modeRatioDVR D ht0 hi hcross0 ζ
  set c0 := modeLeadDVR D ht0 hi hcross0 ζ
  set Wval := (WShiftedDVR D a t d).eval ζ
  have hv_le : v ≤ i := crossing_sub_val_le ht0 hcross0
  have hd_mem : d ∈ gridS 2 a := sub_mem_gridS hx hy
  have hU_unit := denomUnitDVR_isUnit D ht0 hi hcross0 ζ
  -- Step 1: Prove `(1 - r * j) * Wval = c0` in `D.UnramDVR` by mapping into `D.UnramField`.
  have hkey : (1 - r * (j : D.UnramDVR)) * Wval = c0 := by
    have hmul_U : ((2 : D.UnramDVR) ^ v * U) * ((1 - r * (j : D.UnramDVR)) * Wval) =
        ((2 : D.UnramDVR) ^ v * U) * c0 := by
      apply D.dvrToField_injective
      -- Express `2^v * U` as `T - y0 + x` where `T = t + 2^(a+1) * zeta`.
      have h2vU : (2 : D.UnramDVR) ^ v * U =
          (t : D.UnramDVR) + (2 : D.UnramDVR) ^ (a + 1) * ζ - (y0 : D.UnramDVR) + (x : D.UnramDVR) := by
        have hmul_int : (2 : ℤ) ^ v * crossingOddPart t x y0 = d0 :=
          Int.mul_ediv_cancel' (pow_intVal_dvd_int 2 d0)
        have hmul_dvr : (2 : D.UnramDVR) ^ v * (crossingOddPart t x y0 : D.UnramDVR) = (d0 : D.UnramDVR) := by
          have := congrArg (Int.cast (R := D.UnramDVR)) hmul_int
          simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using this
        have hpow : (2 : D.UnramDVR) ^ v * (2 : D.UnramDVR) ^ (a + 1 - v) = (2 : D.UnramDVR) ^ (a + 1) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc (2 : D.UnramDVR) ^ v * U
            = (2 : D.UnramDVR) ^ v * (crossingOddPart t x y0 : D.UnramDVR) +
                ((2 : D.UnramDVR) ^ v * (2 : D.UnramDVR) ^ (a + 1 - v)) * ζ := by
                  simp only [U, denomUnitDVR]; ring
          _ = (d0 : D.UnramDVR) + (2 : D.UnramDVR) ^ (a + 1) * ζ := by rw [hmul_dvr, hpow]
          _ = (t : D.UnramDVR) + (2 : D.UnramDVR) ^ (a + 1) * ζ - (y0 : D.UnramDVR) + (x : D.UnramDVR) := by
                  simp only [d0]; push_cast; ring
      have hU_inv : U * (hU_unit.unit⁻¹ : D.UnramDVRˣ) = 1 := by
        calc U * (hU_unit.unit⁻¹ : D.UnramDVRˣ)
            = (hU_unit.unit : D.UnramDVR) * (hU_unit.unit⁻¹ : D.UnramDVRˣ) :=
              congrArg (· * _) hU_unit.unit_spec.symm
          _ = 1 := Units.mul_inv hU_unit.unit
      have h2vU_r : ((2 : D.UnramDVR) ^ v * U) * r = (2 : D.UnramDVR) ^ (i + 1) := by
        have hpow : (2 : D.UnramDVR) ^ v * (2 : D.UnramDVR) ^ (i + 1 - v) = (2 : D.UnramDVR) ^ (i + 1) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc ((2 : D.UnramDVR) ^ v * U) * r
            = ((2 : D.UnramDVR) ^ v * (2 : D.UnramDVR) ^ (i + 1 - v)) * (U * (hU_unit.unit⁻¹ : D.UnramDVRˣ)) := by
                simp only [r, modeRatioDVR]; ring
          _ = (2 : D.UnramDVR) ^ (i + 1) * 1 := by rw [hpow, hU_inv]
          _ = (2 : D.UnramDVR) ^ (i + 1) := mul_one _
      have h2vU_c0 : ((2 : D.UnramDVR) ^ v * U) * c0 =
          (2 : D.UnramDVR) ^ (a + 1) * ζ * (WShiftedDVR D a t t).eval ζ := by
        have hpow : (2 : D.UnramDVR) ^ v * (2 : D.UnramDVR) ^ (a + 1 - v) = (2 : D.UnramDVR) ^ (a + 1) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc ((2 : D.UnramDVR) ^ v * U) * c0
            = ((2 : D.UnramDVR) ^ v * (2 : D.UnramDVR) ^ (a + 1 - v)) * ζ *
                (WShiftedDVR D a t t).eval ζ * (U * (hU_unit.unit⁻¹ : D.UnramDVRˣ)) := by
                  simp only [c0, modeLeadDVR]; ring
          _ = (2 : D.UnramDVR) ^ (a + 1) * ζ * (WShiftedDVR D a t t).eval ζ * 1 := by
                  rw [hpow, hU_inv]
          _ = (2 : D.UnramDVR) ^ (a + 1) * ζ * (WShiftedDVR D a t t).eval ζ := mul_one _
      have hlin_dvr : ((2 : D.UnramDVR) ^ v * U) * (1 - r * (j : D.UnramDVR)) =
          (t : D.UnramDVR) + (2 : D.UnramDVR) ^ (a + 1) * ζ - (d : D.UnramDVR) := by
        have hy_eq : (y : D.UnramDVR) = (y0 : D.UnramDVR) + (2 : D.UnramDVR) ^ (i + 1) * (j : D.UnramDVR) := by
          have := congrArg (Nat.cast (R := D.UnramDVR)) (tileBase_add_mul_tileIdx i y)
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this.symm
        calc ((2 : D.UnramDVR) ^ v * U) * (1 - r * (j : D.UnramDVR))
            = (2 : D.UnramDVR) ^ v * U - (((2 : D.UnramDVR) ^ v * U) * r) * (j : D.UnramDVR) := by ring
          _ = ((t : D.UnramDVR) + (2 : D.UnramDVR) ^ (a + 1) * ζ - (y0 : D.UnramDVR) + (x : D.UnramDVR)) -
                (2 : D.UnramDVR) ^ (i + 1) * (j : D.UnramDVR) := by rw [h2vU_r, h2vU]
          _ = (t : D.UnramDVR) + (2 : D.UnramDVR) ^ (a + 1) * ζ - (d : D.UnramDVR) := by
                simp only [d]; push_cast; rw [hy_eq]; ring
      rw [← mul_assoc, hlin_dvr, h2vU_c0]
      -- Map `WShiftedDVR` to `UnramField` and apply `WPoly_mul_linear` for `d` and `t`.
      have hmap_W : ∀ s ∈ gridS 2 a,
          D.dvrToField ((WShiftedDVR D a t s).eval ζ) =
            ((WPoly 2 a s).map (AdjoinRoot.of D.fRat)).eval
              ((t : D.UnramField) + (2 : D.UnramField) ^ (a + 1) * D.dvrToField ζ) := by
        intro s hs
        have hcomp : D.dvrToField.comp (AdjoinRoot.of D.fZLoc) =
            (AdjoinRoot.of D.fRat).comp (ZLoc 2).subtype := by
          ext q; simp [UnramData.dvrToField]
        have h1 : (WShiftedDVR D a t s).map D.dvrToField =
            (WShifted 2 a t s).map (AdjoinRoot.of D.fRat) := by
          unfold WShiftedDVR
          rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, WShiftedZLoc_map_eq 2 a htS hs]
        rw [← Polynomial.eval_map_apply, h1]
        unfold WShifted
        rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_C,
          eval_C, eval_X, map_intCast, map_natCast, Nat.cast_pow, Nat.cast_ofNat]
      set T_F : D.UnramField := (t : D.UnramField) + (2 : D.UnramField) ^ (a + 1) * D.dvrToField ζ
      have hmul_lin : ∀ s ∈ gridS 2 a,
          (T_F - (s : D.UnramField)) * ((WPoly 2 a s).map (AdjoinRoot.of D.fRat)).eval T_F =
            ((C ((((CInt 2 a).derivative.eval (0 : ℤ) : ℤ) : ℚ)⁻¹) * CRat 2 a).map
              (AdjoinRoot.of D.fRat)).eval T_F := by
        intro s hs
        have hpoly := congrArg (fun P => (P.map (AdjoinRoot.of D.fRat)).eval T_F) (WPoly_mul_linear 2 a hs)
        simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hpoly
      simp only [map_mul, map_sub, map_add, map_pow, map_intCast, map_ofNat, Wval,
        hmap_W d hd_mem, hmap_W t htS]
      have h1 := hmul_lin d hd_mem
      have h2 := hmul_lin t htS
      have hT_sub_t : T_F - (t : D.UnramField) = (2 : D.UnramField) ^ (a + 1) * D.dvrToField ζ := by
        simp only [T_F]; ring
      rw [hT_sub_t] at h2
      change (T_F - (d : D.UnramField)) * ((WPoly 2 a d).map (AdjoinRoot.of D.fRat)).eval T_F =
        ((2 : D.UnramField) ^ (a + 1) * D.dvrToField ζ) * ((WPoly 2 a t).map (AdjoinRoot.of D.fRat)).eval T_F
      rw [h1, h2]
    have h2vU_ne : (2 : D.UnramDVR) ^ v * U ≠ 0 :=
      mul_ne_zero (pow_ne_zero v D.natCast_p_ne_zero_dvr) hU_unit.ne_zero
    exact mul_left_cancel₀ h2vU_ne hmul_U
  -- Step 2: Telescoping identity gives `(1 - r*j) * (Wval - sum_{b < P-1} c0 * r^b * j^b) = c0 * (r*j)^(P-1)`.
  have htel :
      (1 - r * (j : D.UnramDVR)) *
          (Wval - ∑ b ∈ Finset.range (P - 1), c0 * r ^ b * (j : D.UnramDVR) ^ b) =
        c0 * (r * (j : D.UnramDVR)) ^ (P - 1) := by
    have hsum :
        (∑ b ∈ Finset.range (P - 1), c0 * r ^ b * (j : D.UnramDVR) ^ b) =
          c0 * ∑ b ∈ Finset.range (P - 1), (r * (j : D.UnramDVR)) ^ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by rw [mul_pow, mul_assoc])
    rw [hsum, mul_sub, hkey]
    calc c0 - (1 - r * (j : D.UnramDVR)) * (c0 * ∑ b ∈ Finset.range (P - 1), (r * (j : D.UnramDVR)) ^ b)
        = c0 - c0 * ((1 - r * (j : D.UnramDVR)) * ∑ b ∈ Finset.range (P - 1), (r * (j : D.UnramDVR)) ^ b) := by ring
      _ = c0 - c0 * (1 - (r * (j : D.UnramDVR)) ^ (P - 1)) := by rw [one_sub_mul_geom_sum]
      _ = c0 * (r * (j : D.UnramDVR)) ^ (P - 1) := by ring
  -- Step 3: `1 - r*j` is a unit in `D.UnramDVR` (`2 | r`), and `2^P | c0 * (r*j)^(P-1)`.
  have h2_r : (2 : D.UnramDVR) ∣ r := by
    unfold r modeRatioDVR
    have hv_le' : intVal 2 (t - (y0 : ℤ) + (x : ℤ)) ≤ intVal 2 t := hv_le
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h1_unit : IsUnit (1 - r * (j : D.UnramDVR)) := by
    apply D.isUnit_dvr_of_dvrToModP_ne_zero
    have hr0 : D.dvrToModP r = 0 := (D.p_dvd_dvr_iff_dvrToModP_eq_zero r).mp h2_r
    rw [map_sub, map_one, map_mul, hr0, zero_mul, sub_zero]
    exact one_ne_zero
  have hdvd_rhs : (2 : D.UnramDVR) ^ P ∣ c0 * (r * (j : D.UnramDVR)) ^ (P - 1) := by
    have h1 : (2 : D.UnramDVR) ^ (P - 1 + 1) ∣ modeCoeffDVR D ht0 hi hcross0 ζ (P - 1) :=
      modeCoeffDVR_dvd D ht0 hi hcross0 ζ (P - 1)
    rw [show P - 1 + 1 = P by omega] at h1
    have hrhs_eq : c0 * (r * (j : D.UnramDVR)) ^ (P - 1) =
        modeCoeffDVR D ht0 hi hcross0 ζ (P - 1) * (j : D.UnramDVR) ^ (P - 1) := by
      unfold modeCoeffDVR; rw [mul_pow]; ring
    rw [hrhs_eq]
    exact dvd_mul_of_dvd_left h1 _
  obtain ⟨w, hw⟩ := hdvd_rhs
  refine ⟨(h1_unit.unit⁻¹ : D.UnramDVRˣ) * w, ?_⟩
  have hinv_l : ((h1_unit.unit⁻¹ : D.UnramDVRˣ) : D.UnramDVR) * (1 - r * (j : D.UnramDVR)) = 1 := by
    conv_rhs => rw [← Units.inv_mul h1_unit.unit]
    rw [h1_unit.unit_spec]
  calc Wval - ∑ b ∈ Finset.range (P - 1), c0 * r ^ b * (j : D.UnramDVR) ^ b
      = ((h1_unit.unit⁻¹ : D.UnramDVRˣ) : D.UnramDVR) *
          ((1 - r * (j : D.UnramDVR)) *
            (Wval - ∑ b ∈ Finset.range (P - 1), c0 * r ^ b * (j : D.UnramDVR) ^ b)) := by
            rw [← mul_assoc, hinv_l, one_mul]
    _ = ((h1_unit.unit⁻¹ : D.UnramDVRˣ) : D.UnramDVR) * (c0 * (r * (j : D.UnramDVR)) ^ (P - 1)) := by
            rw [htel]
    _ = ((h1_unit.unit⁻¹ : D.UnramDVRˣ) : D.UnramDVR) * ((2 : D.UnramDVR) ^ P * w) := by rw [hw]
    _ = (2 : D.UnramDVR) ^ P * (((h1_unit.unit⁻¹ : D.UnramDVRˣ) : D.UnramDVR) * w) := by ring

/-- **OpenAI [378] Eq. (D.12) Directly in `O / (2^P)` (`modeExpansion_quot_eq`):**
For EVERY `ζq : D.UnramQuot P` (`P >= 1`), `t in gridS 2 a \ {0}` with `i = intVal 2 t < a`,
and crossing slots `(x, y)` (`x, y < 2^a`, `x.testBit i = y.testBit i`):
`W_{xy}(t + 2^(a+1) * ζq) = sum_{b < P - 1} modeCoeffQuot(x, y0, b) * j^b` EXACTLY in `O / (2^P)`! -/
theorem modeExpansion_quot_eq {a P : ℕ} (hP : 1 ≤ P)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    {x y : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ a)
    (hcross : x.testBit (intVal 2 t) = y.testBit (intVal 2 t))
    (ζq : D.UnramQuot P) :
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hcross0 : x.testBit (intVal 2 t) = (tileBase (intVal 2 t) y).testBit (intVal 2 t) := by
      rw [testBit_tileBase]; exact hcross
    (WShiftedQuot D a P t ((y : ℤ) - (x : ℤ))).eval ζq =
      ∑ b ∈ Finset.range (P - 1),
        modeCoeffQuot D hP ht0 hi hcross0 ζq b * ((tileIdx (intVal 2 t) y : ℕ) : D.UnramQuot P) ^ b := by
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have hcross0 : x.testBit (intVal 2 t) = (tileBase (intVal 2 t) y).testBit (intVal 2 t) := by
    rw [testBit_tileBase]; exact hcross
  set ζ := D.canonLiftToDVR ζq
  have hζ : D.dvrToQuot P ζ = ζq := by
    rw [D.dvrToQuot_canonLiftToDVR hP]
    simpa [D.reduceQuot_refl] using D.reduceQuot_canonLift hP le_rfl ζq
  obtain ⟨w, hw⟩ := modeExpansion_dvr_dvd D hP ht hi hx hy hcross ζ
  have hmap := congrArg (D.dvrToQuot P) hw
  have h2P_zero : (2 : D.UnramQuot P) ^ P = 0 := by
    have h0 : ((2 ^ P : ℕ) : ZMod (2 ^ P)) = 0 := ZMod.natCast_self (2 ^ P)
    have h1 : (2 : D.UnramQuot P) ^ P = AdjoinRoot.of (D.fModPow P) ((2 ^ P : ℕ) : ZMod (2 ^ P)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [h1, h0, map_zero]
  rw [map_sub, map_mul, map_pow, map_ofNat, h2P_zero, zero_mul] at hmap
  have heq := sub_eq_zero.mp hmap
  have hlhs : D.dvrToQuot P ((WShiftedDVR D a t ((y : ℤ) - (x : ℤ))).eval ζ) =
      (WShiftedQuot D a P t ((y : ℤ) - (x : ℤ))).eval ζq := by
    unfold WShiftedQuot
    rw [← hζ, Polynomial.eval_map_apply]
  rw [hlhs, map_sum] at heq
  rw [heq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_mul, map_pow, map_natCast, dvrToQuot_modeCoeffDVR D hP ht0 hi hcross0 ζ b, hζ]

end GeometricExpansion

/-! ### 3. Deterministic Mode-Tuple Enumerator & Laplace Bound (OpenAI [378] Eq. (D.15)) -/

/-- Weighted sum `sum_k weights[k] * tuple[k]` for equal-length lists of natural numbers. -/
def weightedSum : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, e :: es => w * e + weightedSum ws es

/-- Deterministic DFS enumerator for all exponent tuples `t` of length `weights.length`
with `weightedSum weights t < budget` (every weight positive). -/
def enumWeightedTuples : List ℕ → ℕ → List (List ℕ)
  | [], budget => if 0 < budget then [[]] else []
  | w :: ws, budget =>
    if w = 0 then []
    else
      (List.range ((budget - 1) / w + 1)).flatMap fun e =>
        if e * w < budget then
          (enumWeightedTuples ws (budget - e * w)).map (fun rest => e :: rest)
        else []

/-- Exact soundness and completeness of `enumWeightedTuples`. -/
theorem mem_enumWeightedTuples_iff :
    ∀ (weights : List ℕ) (_hw : ∀ w ∈ weights, 0 < w) (budget : ℕ) (t : List ℕ),
      t ∈ enumWeightedTuples weights budget ↔
        t.length = weights.length ∧ weightedSum weights t < budget
  | [], _, budget, t => by
    unfold enumWeightedTuples
    split_ifs with hb
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp [weightedSum, hb]
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro _; simp [weightedSum]; omega
  | w :: ws, hw, budget, t => by
    have hw0 : 0 < w := hw w (List.mem_cons_self ..)
    have hws : ∀ u ∈ ws, 0 < u := fun u hu => hw u (List.mem_cons_of_mem w hu)
    unfold enumWeightedTuples
    simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨e, _, ht_in⟩
      split_ifs at ht_in with hew
      · rw [List.mem_map] at ht_in
        rcases ht_in with ⟨rest, hrest, rfl⟩
        have ih := (mem_enumWeightedTuples_iff ws hws (budget - e * w) rest).mp hrest
        refine ⟨by simp [ih.1], ?_⟩
        simp only [weightedSum]
        have : w * e = e * w := mul_comm w e
        omega
      · simp at ht_in
    · rintro ⟨hlen, hsum⟩
      cases t with
      | nil => simp at hlen
      | cons e rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [weightedSum] at hsum
        have hew : e * w < budget := by nlinarith
        have he_lt : e < (budget - 1) / w + 1 := by
          have : e * w ≤ budget - 1 := by omega
          have hdiv : e ≤ (budget - 1) / w := (Nat.le_div_iff_mul_le hw0).mpr this
          omega
        refine ⟨e, he_lt, ?_⟩
        simp only [hew, ↓reduceIte, List.mem_map]
        refine ⟨rest, ?_, rfl⟩
        exact (mem_enumWeightedTuples_iff ws hws (budget - e * w) rest).mpr
          ⟨hlen, by have : w * e = e * w := mul_comm w e; omega⟩

/-- Duplicate-freeness of `enumWeightedTuples`. -/
theorem nodup_enumWeightedTuples :
    ∀ (weights : List ℕ) (budget : ℕ), (enumWeightedTuples weights budget).Nodup
  | [], budget => by
    unfold enumWeightedTuples
    split_ifs <;> simp
  | w :: ws, budget => by
    unfold enumWeightedTuples
    split_ifs with hw0
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun e _ => ?_, ?_⟩
      · split_ifs
        · exact (nodup_enumWeightedTuples ws (budget - e * w)).map (fun _ _ h => (List.cons.inj h).2)
        · simp
      · exact List.nodup_range.pairwise_of_forall_ne (fun e1 _ e2 _ hne => by
          intro x hx1 hx2
          dsimp only at hx1 hx2
          split_ifs at hx1 hx2
          · rw [List.mem_map] at hx1 hx2
            rcases hx1 with ⟨r1, _, rfl⟩
            rcases hx2 with ⟨r2, _, heq⟩
            exact hne (List.cons.inj heq).1.symm
          · simp at hx2
          · simp at hx1
          · simp at hx1)

/-- Finset of valid mode-exponent tuples `beta : Mode -> Fin B` satisfying `sum_z w(z)*beta(z) < B`. -/
def validModeTuples {Mode : Type*} [Fintype Mode] [DecidableEq Mode] (w : Mode → ℕ) (B : ℕ) :
    Finset (Mode → Fin B) :=
  Finset.univ.filter (fun β => ∑ z : Mode, w z * (β z).val < B)

private lemma weightedSum_ge_term :
    ∀ {n : ℕ} (w : Fin n → ℕ) (t : List ℕ),
      t.length = n → ∀ i : Fin n, w i * t.getD i.val 0 ≤ weightedSum (List.ofFn w) t
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, w, t, hlen, i => by
    cases t with
    | nil => simp at hlen
    | cons e rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.ofFn_succ, weightedSum]
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        have h1 := weightedSum_ge_term (fun k => w k.succ) rest hlen j
        change w j.succ * rest.getD j.val 0 ≤ w 0 * e + weightedSum (List.ofFn fun k => w k.succ) rest
        omega

/-- Exact length equality between `enumWeightedTuples` and `validModeTuples` on `Fin n`. -/
theorem length_enumWeightedTuples_eq_card {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (B : ℕ) :
    (enumWeightedTuples (List.ofFn w) B).length = (validModeTuples w B).card := by
  have hws : ∀ u ∈ List.ofFn w, 0 < u := by
    intro u hu
    rw [List.mem_ofFn] at hu
    rcases hu with ⟨i, rfl⟩
    exact hw i
  by_cases hB : B = 0
  · subst hB
    have h1 : enumWeightedTuples (List.ofFn w) 0 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have := ((mem_enumWeightedTuples_iff (List.ofFn w) hws 0 t).mp ht).2
      omega
    have h2 : validModeTuples w 0 = ∅ := by
      ext β; simp [validModeTuples]
    rw [h1, h2]; simp
  have hB_pos : 0 < B := Nat.pos_of_ne_zero hB
  have hwsum : ∀ {m : ℕ} (wm : Fin m → ℕ) (β : Fin m → Fin B),
      weightedSum (List.ofFn wm) (List.ofFn (fun i => (β i).val)) = ∑ i : Fin m, wm i * (β i).val := by
    intro m
    induction m with
    | zero => intro wm β; simp [weightedSum]
    | succ m ih =>
      intro wm β
      rw [List.ofFn_succ, List.ofFn_succ, weightedSum, Fin.sum_univ_succ]
      congr 1
      exact ih (fun i => wm i.succ) (fun i => β i.succ)
  rw [← List.toFinset_card_of_nodup (nodup_enumWeightedTuples (List.ofFn w) B)]
  refine Finset.card_nbij'
    (fun (t : List ℕ) (i : Fin n) =>
      if h : t.getD i.val 0 < B then ⟨t.getD i.val 0, h⟩ else ⟨0, hB_pos⟩)
    (fun (β : Fin n → Fin B) => List.ofFn (fun i => (β i).val))
    ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, List.mem_toFinset, mem_enumWeightedTuples_iff (List.ofFn w) hws B t] at ht
    rcases ht with ⟨hlen, hsum⟩
    rw [List.length_ofFn] at hlen
    have hlt_each : ∀ i : Fin n, t.getD i.val 0 < B := by
      intro i
      have hterm := weightedSum_ge_term w t hlen i
      have hwi : 1 ≤ w i := hw i
      nlinarith
    have ht_eq : t = List.ofFn (fun i : Fin n => t.getD i.val 0) := by
      refine List.ext_getElem (by simp [hlen]) (fun k hk1 hk2 => ?_)
      simp [List.getD_eq_getElem?_getD, hk1]
    rw [Finset.mem_coe, validModeTuples, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsum_eq : ∑ i : Fin n, w i *
        (if h : t.getD i.val 0 < B then (⟨t.getD i.val 0, h⟩ : Fin B) else ⟨0, hB_pos⟩).val =
        weightedSum (List.ofFn w) t := by
      conv_rhs => rw [ht_eq]
      rw [hwsum w (fun i => ⟨t.getD i.val 0, hlt_each i⟩)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [dite_eq_left (hlt_each i)]
    rw [hsum_eq]; exact hsum
  · intro β hβ
    rw [Finset.mem_coe, validModeTuples, Finset.mem_filter] at hβ
    rw [Finset.mem_coe, List.mem_toFinset, mem_enumWeightedTuples_iff (List.ofFn w) hws B]
    refine ⟨by simp, ?_⟩
    rw [hwsum w β]; exact hβ.2
  · intro t ht
    rw [Finset.mem_coe, List.mem_toFinset, mem_enumWeightedTuples_iff (List.ofFn w) hws B t] at ht
    rcases ht with ⟨hlen, hsum⟩
    rw [List.length_ofFn] at hlen
    have hlt_each : ∀ i : Fin n, t.getD i.val 0 < B := by
      intro i
      have hterm := weightedSum_ge_term w t hlen i
      have hwi : 1 ≤ w i := hw i
      nlinarith
    refine List.ext_getElem (by simp [hlen]) (fun k hk1 hk2 => ?_)
    have hk_n : k < n := by omega
    have hlt_k : t[k] < B := by
      have h1 := hlt_each ⟨k, hk_n⟩
      simpa [List.getD_eq_getElem?_getD, hk2] using h1
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, hk2, getElem?_pos, Option.getD_some]
    simp [hlt_k]
  · intro β _
    funext i
    apply Fin.ext
    simp [List.getD_eq_getElem?_getD, i.isLt]

/-! ### 4. Elementary Laplace Generating-Function Bound (OpenAI [378] Eq. (D.15)) -/

private lemma neg_log_one_sub_exp_le_of_ge_one {y : ℝ} (hy : 1 ≤ y) :
    -Real.log (1 - Real.exp (-y)) ≤ 2 * Real.exp (-y) := by
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  set r := Real.exp (-y)
  have hr_pos : 0 < r := Real.exp_pos (-y)
  have hr_le : r ≤ 1 / 2 := by
    have hr_inv : r = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [hr_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hexp_ge2)
  have h1r_pos : 0 < 1 - r := by linarith
  have hprod : (1 : ℝ) ≤ (1 + 2 * r) * (1 - r) := by nlinarith
  have hexp2r : 1 + 2 * r ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
  have hbound : Real.exp (-2 * r) ≤ 1 - r := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * r) * (1 - r) :=
      le_trans hprod (mul_le_mul_of_nonneg_right hexp2r (le_of_lt h1r_pos))
    have h2 : Real.exp (-2 * r) = (Real.exp (2 * r))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h2]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * r))).mpr (by linarith)
  have hlog := Real.log_le_log (Real.exp_pos (-2 * r)) hbound
  rw [Real.log_exp] at hlog
  linarith

private lemma neg_log_one_sub_exp_le_of_lt_one {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    -Real.log (1 - Real.exp (-y)) ≤ 2 * Real.sqrt (2 / y) := by
  have hsum : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg (le_of_lt hy0) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
    linarith
  have hprod : (1 : ℝ) ≤ (1 + y + y ^ 2 / 2) * (1 - y / 2) := by
    have hy3 : y ^ 3 ≤ y := by nlinarith [sq_nonneg y]
    nlinarith
  have h1ey_ge : y / 2 ≤ 1 - Real.exp (-y) := by
    have h1 : (1 : ℝ) ≤ Real.exp y * (1 - y / 2) :=
      le_trans hprod (mul_le_mul_of_nonneg_right hsum (by linarith))
    have hinv : Real.exp (-y) ≤ 1 - y / 2 := by
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos y)).mpr (by linarith)
    linarith
  have h1ey_pos : 0 < 1 - Real.exp (-y) := by linarith
  have hlog : Real.log (y / 2) ≤ Real.log (1 - Real.exp (-y)) :=
    Real.log_le_log (by linarith) h1ey_ge
  have hneg : -Real.log (1 - Real.exp (-y)) ≤ Real.log (2 / y) := by
    have hinv : Real.log (2 / y) = -Real.log (y / 2) := by
      rw [show (2 : ℝ) / y = (y / 2)⁻¹ by field_simp, Real.log_inv]
    linarith
  have h2y_pos : 0 < 2 / y := div_pos (by norm_num) hy0
  have hsq : Real.log (2 / y) = 2 * Real.log (Real.sqrt (2 / y)) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt h2y_pos)]
    rw [Real.log_pow]
    ring
  have hlog_le : Real.log (Real.sqrt (2 / y)) ≤ Real.sqrt (2 / y) := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2y_pos)
    linarith
  linarith

private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hn1_pos : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ hn1_pos]
      have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hsq_prod : Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 / 2 := by
        have h1 : (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          push_cast; nlinarith
        nlinarith [sq_nonneg ((n : ℝ) + 1 / 2 - Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)),
          Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      nlinarith
    linarith

private lemma sum_exp_neg_le {θ : ℝ} (hθ : 0 < θ) (B : ℕ) :
    ∑ j ∈ Finset.Icc 1 B, Real.exp (-θ * (j : ℝ)) ≤ 1 / θ := by
  set r := Real.exp (-θ)
  have hr_pos : 0 < r := Real.exp_pos (-θ)
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  have hgeom : (1 - r) * (∑ j ∈ Finset.Icc 1 B, Real.exp (-θ * (j : ℝ))) = r * (1 - r ^ B) := by
    have hpow : ∀ j : ℕ, Real.exp (-θ * (j : ℝ)) = r ^ j := by
      intro j; rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    induction B with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, pow_succ]
      ring
  have hle_r : ∑ j ∈ Finset.Icc 1 B, Real.exp (-θ * (j : ℝ)) ≤ r / (1 - r) := by
    rw [le_div_iff₀ h1r_pos, mul_comm, hgeom]
    have hrB : 0 ≤ r ^ B := pow_nonneg (le_of_lt hr_pos) B
    nlinarith
  have hr_bound : r / (1 - r) ≤ 1 / θ := by
    rw [div_le_div_iff₀ h1r_pos hθ]
    have h1 : 1 + θ ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
    have hmul : r * Real.exp θ = 1 := by
      simp only [r, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : r * (1 + θ) ≤ 1 := by
      calc r * (1 + θ) ≤ r * Real.exp θ := mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
        _ = 1 := hmul
    linarith
  exact le_trans hle_r hr_bound

/-- Elementary finite-sum bound for the Laplace log-generating sum (zero infinite series!). -/
theorem sum_neg_log_one_sub_exp_le {θ : ℝ} (hθ : 0 < θ) (B : ℕ) :
    ∑ j ∈ Finset.Icc 1 B, (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) ≤ 8 / θ := by
  let S1 : Finset ℕ := (Finset.Icc 1 B).filter (fun j : ℕ => θ * (j : ℝ) < 1)
  let S2 : Finset ℕ := (Finset.Icc 1 B).filter (fun j : ℕ => ¬ (θ * (j : ℝ) < 1))
  have hsplit :
      ∑ j ∈ Finset.Icc 1 B, (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) =
        (∑ j ∈ S1, (-Real.log (1 - Real.exp (-θ * (j : ℝ))))) +
        (∑ j ∈ S2, (-Real.log (1 - Real.exp (-θ * (j : ℝ))))) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 B) (fun j : ℕ => θ * (j : ℝ) < 1) _).symm
  rw [hsplit]
  -- Part 1: `θ * j < 1`
  have hS1_le : ∑ j ∈ S1, (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) ≤ 6 / θ := by
    let N := Nat.floor (1 / θ)
    have hsub : S1 ⊆ Finset.Icc 1 N := by
      intro j hj
      simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨hj.1.1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hθ]
      linarith
    calc ∑ j ∈ S1, (-Real.log (1 - Real.exp (-θ * (j : ℝ))))
        ≤ ∑ j ∈ S1, 2 * Real.sqrt (2 / (θ * (j : ℝ))) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hj
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [show -θ * (j : ℝ) = -(θ * (j : ℝ)) by ring]
          exact neg_log_one_sub_exp_le_of_lt_one (mul_pos hθ hj_pos) (le_of_lt hj.2)
      _ = 2 * Real.sqrt (2 / θ) * ∑ j ∈ S1, 1 / Real.sqrt (j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hrew : 2 / (θ * (j : ℝ)) = (2 / θ) * (1 / (j : ℝ)) := by ring
          rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_div' 1 (Nat.cast_nonneg j), Real.sqrt_one]
          ring
      _ ≤ 2 * Real.sqrt (2 / θ) * ∑ j ∈ Finset.Icc 1 N, 1 / Real.sqrt (j : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 * Real.sqrt (2 / θ) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (by positivity)
      _ ≤ 2 * Real.sqrt (2 / θ) * (2 * Real.sqrt (1 / θ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
          exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
      _ = 4 * Real.sqrt 2 / θ := by
          have h1 : Real.sqrt (2 / θ) = Real.sqrt 2 * Real.sqrt (1 / θ) := by
            rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
          rw [h1]
          have h2 : Real.sqrt (1 / θ) * Real.sqrt (1 / θ) = 1 / θ := Real.mul_self_sqrt (by positivity)
          calc 2 * (Real.sqrt 2 * Real.sqrt (1 / θ)) * (2 * Real.sqrt (1 / θ))
              = 4 * Real.sqrt 2 * (Real.sqrt (1 / θ) * Real.sqrt (1 / θ)) := by ring
            _ = 4 * Real.sqrt 2 * (1 / θ) := by rw [h2]
            _ = 4 * Real.sqrt 2 / θ := by ring
      _ ≤ 6 / θ := by
          have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
            have : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [sq_nonneg (3 / 2 - Real.sqrt 2), Real.sqrt_nonneg 2]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hθ)
  -- Part 2: `θ * j >= 1`
  have hS2_le : ∑ j ∈ S2, (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) ≤ 2 / θ := by
    calc ∑ j ∈ S2, (-Real.log (1 - Real.exp (-θ * (j : ℝ))))
        ≤ ∑ j ∈ S2, 2 * Real.exp (-θ * (j : ℝ)) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          simp only [S2, Finset.mem_filter] at hj
          rw [show -θ * (j : ℝ) = -(θ * (j : ℝ)) by ring]
          exact neg_log_one_sub_exp_le_of_ge_one (not_lt.mp hj.2)
      _ = 2 * ∑ j ∈ S2, Real.exp (-θ * (j : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ j ∈ Finset.Icc 1 B, Real.exp (-θ * (j : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => le_of_lt (Real.exp_pos _))
      _ ≤ 2 * (1 / θ) := mul_le_mul_of_nonneg_left (sum_exp_neg_le hθ B) (by norm_num)
      _ = 2 / θ := by ring
  calc (∑ j ∈ S1, (-Real.log (1 - Real.exp (-θ * (j : ℝ))))) +
          (∑ j ∈ S2, (-Real.log (1 - Real.exp (-θ * (j : ℝ)))))
      ≤ 6 / θ + 2 / θ := add_le_add hS1_le hS2_le
    _ = 8 / θ := by ring

/-- **OpenAI [378] Eq. (D.15) (Laplace Generating-Function Mode-Tuple Bound):**
For ANY finite mode type `Mode` with positive weights `w : Mode -> N` (`w z >= 1`) having
at most `K >= 1` modes of each weight `j >= 1`, and any budget `B >= 1`, the number of tuples
`beta : Mode -> Fin B` with `sum_z w(z) * beta(z) < B` satisfies
`#(validModeTuples w B) <= exp(6 * sqrt(K * B))`. -/
theorem card_validModeTuples_le_exp {Mode : Type*} [Fintype Mode] [DecidableEq Mode]
    (w : Mode → ℕ) (hw : ∀ z, 1 ≤ w z) {K B : ℕ} (hK_pos : 1 ≤ K) (hB_pos : 1 ≤ B)
    (hK : ∀ j : ℕ, 1 ≤ j → (Finset.univ.filter (fun z : Mode => w z = j)).card ≤ K) :
    ((validModeTuples w B).card : ℝ) ≤ Real.exp (6 * Real.sqrt ((K : ℝ) * (B : ℝ))) := by
  -- Only modes with `w z < B` can have nonzero exponent in a valid tuple; ignore modes with `w z >= B`
  -- by restricting to `Active := {z | w z <= B}` (actually `w z < B`, so `1 <= w z <= B`).
  let Active := Finset.univ.filter (fun z : Mode => w z < B)
  set θ : ℝ := Real.sqrt (8 * (K : ℝ) / (B : ℝ))
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hB_r : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  -- Step 1: Exponential Markov / Chernoff upper bound on `|validModeTuples w B|`.
  have hmarkov :
      ((validModeTuples w B).card : ℝ) ≤
        Real.exp (θ * (B : ℝ)) *
          ∏ z ∈ Active, (1 - Real.exp (-θ * (w z : ℝ)))⁻¹ := by
    have hsum_ge :
        ((validModeTuples w B).card : ℝ) ≤
          ∑ β ∈ validModeTuples w B,
            Real.exp (θ * (B : ℝ)) * ∏ z ∈ Active, (Real.exp (-θ * (w z : ℝ))) ^ (β z).val := by
      have hcard_eq : ((validModeTuples w B).card : ℝ) = ∑ _β ∈ validModeTuples w B, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq]
      refine Finset.sum_le_sum (fun β hβ => ?_)
      rw [validModeTuples, Finset.mem_filter] at hβ
      have hprod_exp :
          ∏ z ∈ Active, (Real.exp (-θ * (w z : ℝ))) ^ (β z).val =
            Real.exp (-(θ * ∑ z ∈ Active, ((w z * (β z).val : ℕ) : ℝ))) := by
        have h1 : ∀ z : Mode, (Real.exp (-θ * (w z : ℝ))) ^ (β z).val =
            Real.exp (-(θ * ((w z * (β z).val : ℕ) : ℝ))) := by
          intro z
          rw [← Real.exp_nat_mul]
          congr 1; push_cast; ring
        simp_rw [h1]
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hprod_exp, ← Real.exp_add]
      have hsub_le : ∑ z ∈ Active, w z * (β z).val ≤ B :=
        le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (le_of_lt hβ.2)
      have harg : 0 ≤ θ * (B : ℝ) + -(θ * ∑ z ∈ Active, ((w z * (β z).val : ℕ) : ℝ)) := by
        have hcast : (∑ z ∈ Active, ((w z * (β z).val : ℕ) : ℝ)) ≤ (B : ℝ) := by
          exact_mod_cast hsub_le
        nlinarith
      exact Real.one_le_exp harg
    -- On `validModeTuples w B`, every `z ∉ Active` (`w z >= B`) is FORCED to have `β z = 0`!
    have hzero_out : ∀ β ∈ validModeTuples w B, ∀ z : Mode, z ∉ Active → β z = ⟨0, hB_pos⟩ := by
      intro β hβ z hz
      rw [validModeTuples, Finset.mem_filter] at hβ
      simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
      have hterm : w z * (β z).val ≤ ∑ u : Mode, w u * (β u).val :=
        Finset.single_le_sum (f := fun u : Mode => w u * (β u).val) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ z)
      apply Fin.ext
      dsimp only
      nlinarith
    -- Reindex `Active` by `Fin m` (`m = Active.card`) so `Fintype.prod_sum` is instant!
    let eAct : Fin Active.card ≃ {z : Mode // z ∈ Active} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Active)).symm
    let rFin : Fin Active.card → ℝ := fun k => Real.exp (-θ * (w (eAct k).1 : ℝ))
    let restrictFn : (Mode → Fin B) → (Fin Active.card → Fin B) := fun β k => β (eAct k).1
    have hsum_eq :
        ∑ β ∈ validModeTuples w B, (∏ z ∈ Active, (Real.exp (-θ * (w z : ℝ))) ^ (β z).val) =
          ∑ f ∈ (validModeTuples w B).image restrictFn,
            ∏ k : Fin Active.card, (rFin k) ^ (f k).val := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun β _ => ?_)
        rw [← Finset.prod_attach Active (fun z => (Real.exp (-θ * (w z : ℝ))) ^ (β z).val)]
        exact (Equiv.prod_comp eAct (fun z => (Real.exp (-θ * (w z.1 : ℝ))) ^ (β z.1).val)).symm
      · intro β1 hβ1 β2 hβ2 heq
        funext z
        by_cases hz : z ∈ Active
        · have hk := congrFun heq (eAct.symm ⟨z, hz⟩)
          simpa [restrictFn] using hk
        · rw [hzero_out β1 hβ1 z hz, hzero_out β2 hβ2 z hz]
    have hinj :
        ∑ β ∈ validModeTuples w B, (∏ z ∈ Active, (Real.exp (-θ * (w z : ℝ))) ^ (β z).val) ≤
          ∑ f : Fin Active.card → Fin B, ∏ k : Fin Active.card, (rFin k) ^ (f k).val := by
      rw [hsum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _))
    have hprod_sum :
        (∑ f : Fin Active.card → Fin B, ∏ k : Fin Active.card, (rFin k) ^ (f k).val) =
          ∏ k : Fin Active.card, ∑ e : Fin B, (rFin k) ^ e.val :=
      (Fintype.prod_sum (fun k (e : Fin B) => (rFin k) ^ e.val)).symm
    have hgeom_each : ∀ k : Fin Active.card,
        ∑ e : Fin B, (rFin k) ^ e.val ≤ (1 - rFin k)⁻¹ := by
      intro k
      set r := rFin k
      have hwz : (1 : ℝ) ≤ (w (eAct k).1 : ℝ) := by exact_mod_cast hw (eAct k).1
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h1r_pos : 0 < 1 - r := by linarith
      rw [Fin.sum_univ_eq_sum_range (fun e => r ^ e), inv_eq_one_div, le_div_iff₀ h1r_pos,
        mul_comm, one_sub_mul_geom_sum]
      have : 0 ≤ r ^ B := pow_nonneg (le_of_lt hr_pos) B
      linarith
    have hprod_back :
        ∏ k : Fin Active.card, (1 - rFin k)⁻¹ =
          ∏ z ∈ Active, (1 - Real.exp (-θ * (w z : ℝ)))⁻¹ := by
      rw [← Finset.prod_attach Active (fun z => (1 - Real.exp (-θ * (w z : ℝ)))⁻¹)]
      exact Equiv.prod_comp eAct (fun z => (1 - Real.exp (-θ * (w z.1 : ℝ)))⁻¹)
    calc ((validModeTuples w B).card : ℝ)
        ≤ Real.exp (θ * (B : ℝ)) *
            ∑ β ∈ validModeTuples w B, ∏ z ∈ Active, (Real.exp (-θ * (w z : ℝ))) ^ (β z).val := by
          rwa [Finset.mul_sum]
      _ ≤ Real.exp (θ * (B : ℝ)) *
            ∑ f : Fin Active.card → Fin B, ∏ k : Fin Active.card, (rFin k) ^ (f k).val :=
          mul_le_mul_of_nonneg_left hinj (le_of_lt (Real.exp_pos _))
      _ = Real.exp (θ * (B : ℝ)) * ∏ k : Fin Active.card, ∑ e : Fin B, (rFin k) ^ e.val := by
          rw [hprod_sum]
      _ ≤ Real.exp (θ * (B : ℝ)) * ∏ k : Fin Active.card, (1 - rFin k)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
          have hprod_mono : ∀ (s : Finset (Fin Active.card)),
              ∏ k ∈ s, ∑ e : Fin B, (rFin k) ^ e.val ≤ ∏ k ∈ s, (1 - rFin k)⁻¹ := by
            intro s
            refine Finset.induction_on s (by simp) (fun k s hk ih => ?_)
            rw [Finset.prod_insert hk, Finset.prod_insert hk]
            have hf_nn : 0 ≤ ∑ e : Fin B, (rFin k) ^ e.val :=
              Finset.sum_nonneg (fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _)
            have hg_nn : 0 ≤ ∏ j ∈ s, (1 - rFin j)⁻¹ :=
              Finset.prod_nonneg (fun j _ => le_trans (Finset.sum_nonneg (fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _)) (hgeom_each j))
            exact mul_le_mul (hgeom_each k) ih
              (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pow_nonneg (le_of_lt (Real.exp_pos _)) _)))
              (le_trans hf_nn (hgeom_each k))
          exact hprod_mono Finset.univ
      _ = Real.exp (θ * (B : ℝ)) * ∏ z ∈ Active, (1 - Real.exp (-θ * (w z : ℝ)))⁻¹ := by
          rw [hprod_back]
  -- Step 2: Convert the product to `exp(sum (-log(1 - exp(-θ * w z))))` and group by `j = w z in Icc 1 B`.
  have hprod_eq :
      ∏ z ∈ Active, (1 - Real.exp (-θ * (w z : ℝ)))⁻¹ =
        Real.exp (∑ z ∈ Active, (-Real.log (1 - Real.exp (-θ * (w z : ℝ))))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun z _ => ?_)
    have hwz : (1 : ℝ) ≤ (w z : ℝ) := by exact_mod_cast hw z
    have hpos : 0 < 1 - Real.exp (-θ * (w z : ℝ)) := by
      have : Real.exp (-θ * (w z : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    rw [Real.exp_neg, Real.exp_log hpos]
  have hsum_group :
      ∑ z ∈ Active, (-Real.log (1 - Real.exp (-θ * (w z : ℝ)))) ≤
        (K : ℝ) * ∑ j ∈ Finset.Icc 1 B, (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := w) (s := Active) (t := Finset.Icc 1 B)
      (fun z hz => by
        simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_Icc.mpr ⟨hw z, le_of_lt hz⟩)
      (fun z => -Real.log (1 - Real.exp (-θ * (w z : ℝ))))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hterm_nn : 0 ≤ -Real.log (1 - Real.exp (-θ * (j : ℝ))) := by
      have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hlt : 1 - Real.exp (-θ * (j : ℝ)) < 1 := by linarith [Real.exp_pos (-θ * (j : ℝ))]
      have hpos : 0 < 1 - Real.exp (-θ * (j : ℝ)) := by
        have : Real.exp (-θ * (j : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        linarith
      have := Real.log_nonpos (le_of_lt hpos) (le_of_lt hlt)
      linarith
    have hconst :
        ∑ z ∈ Active.filter (fun z => w z = j), (-Real.log (1 - Real.exp (-θ * (w z : ℝ)))) =
          ((Active.filter (fun z => w z = j)).card : ℝ) * (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) := by
      calc ∑ z ∈ Active.filter (fun z => w z = j), (-Real.log (1 - Real.exp (-θ * (w z : ℝ))))
          = ∑ _z ∈ Active.filter (fun z => w z = j), (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) := by
            refine Finset.sum_congr rfl (fun z hz => ?_)
            rw [(Finset.mem_filter.mp hz).2]
        _ = ((Active.filter (fun z => w z = j)).card : ℝ) * (-Real.log (1 - Real.exp (-θ * (j : ℝ)))) := by
            simp
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ hterm_nn
    have hsub : Active.filter (fun z => w z = j) ⊆ Finset.univ.filter (fun z => w z = j) :=
      fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (hK j hj1)
  -- Step 3: Optimize `θ = sqrt(8 * K / B)` -> `θ * B + 8 * K / θ = 2 * sqrt(8 * K * B) <= 6 * sqrt(K * B)`.
  have harg_le : θ * (B : ℝ) + (K : ℝ) * (8 / θ) ≤ 6 * Real.sqrt ((K : ℝ) * (B : ℝ)) := by
    have h1 : θ * (B : ℝ) = Real.sqrt (8 * (K : ℝ) * (B : ℝ)) := by
      simp only [θ]
      rw [Real.sqrt_div (by positivity), div_mul_eq_mul_div]
      have hBsq : (B : ℝ) = Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
      calc Real.sqrt (8 * (K : ℝ)) * (B : ℝ) / Real.sqrt (B : ℝ)
          = Real.sqrt (8 * (K : ℝ)) * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) / Real.sqrt (B : ℝ) := by
              rw [← hBsq]
        _ = Real.sqrt (8 * (K : ℝ)) * Real.sqrt (B : ℝ) := by
              field_simp [ne_of_gt (Real.sqrt_pos.mpr hB_r)]
        _ = Real.sqrt (8 * (K : ℝ) * (B : ℝ)) := (Real.sqrt_mul (by positivity) _).symm
    have h2 : (K : ℝ) * (8 / θ) = Real.sqrt (8 * (K : ℝ) * (B : ℝ)) := by
      have hθ_sq : θ * θ = 8 * (K : ℝ) / (B : ℝ) := Real.mul_self_sqrt (by positivity)
      have hmul : θ * ((K : ℝ) * (8 / θ)) = θ * Real.sqrt (8 * (K : ℝ) * (B : ℝ)) := by
        rw [← h1]
        have hL : θ * ((K : ℝ) * (8 / θ)) = 8 * (K : ℝ) := by
          field_simp [ne_of_gt hθ_pos]
        have hR : θ * (θ * (B : ℝ)) = 8 * (K : ℝ) := by
          rw [← mul_assoc, hθ_sq]; field_simp [ne_of_gt hB_r]
        rw [hL, hR]
      exact mul_left_cancel₀ (ne_of_gt hθ_pos) hmul
    rw [h1, h2]
    have hrt8 : Real.sqrt (8 * (K : ℝ) * (B : ℝ)) ≤ 3 * Real.sqrt ((K : ℝ) * (B : ℝ)) := by
      rw [show 8 * (K : ℝ) * (B : ℝ) = 8 * ((K : ℝ) * (B : ℝ)) by ring,
        Real.sqrt_mul (by norm_num)]
      have h8 : Real.sqrt 8 ≤ 3 := by
        have : (Real.sqrt 8) ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [sq_nonneg (3 - Real.sqrt 8), Real.sqrt_nonneg 8]
      exact mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)
    linarith
  calc ((validModeTuples w B).card : ℝ)
      ≤ Real.exp (θ * (B : ℝ)) * Real.exp (∑ z ∈ Active, (-Real.log (1 - Real.exp (-θ * (w z : ℝ))))) := by
        rwa [← hprod_eq]
    _ = Real.exp (θ * (B : ℝ) + ∑ z ∈ Active, (-Real.log (1 - Real.exp (-θ * (w z : ℝ))))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (θ * (B : ℝ) + (K : ℝ) * (8 / θ)) := by
        refine Real.exp_le_exp.mpr ?_
        have := le_trans hsum_group (mul_le_mul_of_nonneg_left (sum_neg_log_one_sub_exp_le hθ_pos B) (le_of_lt hK_r))
        linarith
    _ ≤ Real.exp (6 * Real.sqrt ((K : ℝ) * (B : ℝ))) := Real.exp_le_exp.mpr harg_le

/-- Base-2 corollary of Eq. (D.15): `exp(x) <= 2^(2*x)` for all `x >= 0`, hence
`#(validModeTuples w B) <= 2^(12 * sqrt(K * B))`. -/
theorem card_validModeTuples_le_two_pow {Mode : Type*} [Fintype Mode] [DecidableEq Mode]
    (w : Mode → ℕ) (hw : ∀ z, 1 ≤ w z) {K B : ℕ} (hK_pos : 1 ≤ K) (hB_pos : 1 ≤ B)
    (hK : ∀ j : ℕ, 1 ≤ j → (Finset.univ.filter (fun z : Mode => w z = j)).card ≤ K) :
    ((validModeTuples w B).card : ℝ) ≤ (2 : ℝ) ^ (12 * Real.sqrt ((K : ℝ) * (B : ℝ))) := by
  have hexp := card_validModeTuples_le_exp w hw hK_pos hB_pos hK
  have he_le4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.log_le_log (Real.exp_pos 1) he_le4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h
    simpa using h
  have hrt_nn : 0 ≤ Real.sqrt ((K : ℝ) * (B : ℝ)) := Real.sqrt_nonneg _
  have h2pow : Real.exp (6 * Real.sqrt ((K : ℝ) * (B : ℝ))) ≤
      (2 : ℝ) ^ (12 * Real.sqrt ((K : ℝ) * (B : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  exact le_trans hexp h2pow

/-- Concrete non-degenerate intended-domain witness: `enumWeightedTuples [1, 2] 4`
enumerates the exact 6 tuples `[[0,0], [0,1], [1,0], [1,1], [2,0], [3,0]]`. -/
private example : (enumWeightedTuples [1, 2] 4).length = 6 := by decide

end SubexpFactoring.ModeExpansion
