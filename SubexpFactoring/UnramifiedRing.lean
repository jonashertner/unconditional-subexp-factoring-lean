module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Unramified `p`-Adic Extensions, Residue Quotients `O / (p^P)`, and Canonical Lifting

This module formalizes the coefficient ring infrastructure of OpenAI [378] Appendix D.4.1
generalized cleanly to any prime `p` (covering both `p = 2` and odd primes `p = 3, 5`):

1. **Localized Integers `ZLoc p` (`Z_(p)`):** Rational numbers with denominator not divisible
   by `p`, equipped with canonical reduction homs `ZLoc.toZModPow : ZLoc p ->+* ZMod (p^P)`
   and exact divisibility characterization `(p : ZLoc p)^k | q`.
2. **Existence of Unramified Defining Polynomials (`exists_monic_int_irreducible_mod_p`):**
   For every prime `p` and degree `d >= 1`, there exists a monic `f : Z[X]` of degree `d`
   with coefficients in `{0, ..., p - 1}` below its leading term whose reduction mod `p`
   is irreducible over `ZMod p`.
3. **Unramified DVR `O = Z_(p)[U]/(f)`, Fraction Field `K = Q[U]/(f)`, and Finite-Precision
   Quotient Rings `O / (p^P) = (ZMod (p^P))[U]/(f)`:** Equipped with power-basis coordinate
   maps commuting with all reductions `reduceQuot`, `reduceModP`, and `dvrToQuot`.
4. **Valuation Lifting and Prime Ideal `(p)` (`p_dvd_mul_iff`, `valDVR_mul`):** Reduction
   mod `p` maps `O` onto the finite field `F_{p^d}`, yielding exact coordinatewise
   divisibility `(p^k | x)` and multiplicativity `valDVR (x * y) = valDVR x + valDVR y`.
5. **Unit Criterion and Hensel-Newton Lifting (`isUnit_of_reduceModP_ne_zero`,
   `isUnit_dvr_of_dvrToModP_ne_zero`, `one_sub_mul_newtonStep`):** Elements nonzero mod `p`
   are units in both `O / (p^P)` and `O`.
6. **Exact Quotient Division by `p^k` (`divP`, `divP_mul_pow`, `divP_dvrToQuot`):** Cancels
   known powers of `p` cleanly across `O / (p^P) -> O / (p^(P - k))` with zero precision loss.
7. **Canonical Creation-Precision Lifting (`canonLift`, `canonLift_comp`, `canonLiftToDVR`)
   and Residue-Field Interpolation Lifts (`residueLifts`, `residueLifts_sub_isUnit`):**
   Creation-time integer representatives remain canonical across all strictly increasing
   precisions `P0 <= P1 <= P2`, and `p`-ary residue lifts have pairwise unit differences.
-/

@[expose] public section

namespace SubexpFactoring.UnramifiedRing

open scoped BigOperators
open Polynomial

/-! ### 1. `p`-Local Rationals `ZLoc p` (`Z_(p)`) -/

section ZLoc

variable (p : ℕ) [hp : Fact p.Prime]

/-- The subring `Z_(p)` of rational numbers whose reduced denominator is not divisible by `p`. -/
def ZLoc : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' {a b} ha hb := by
    intro hdiv
    have hdvd : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    have hmul : p ∣ a.den * b.den := dvd_trans hdiv hdvd
    rcases hp.out.dvd_mul.mp hmul with h | h
    · exact ha h
    · exact hb h
  one_mem' := by
    change ¬ p ∣ (1 : ℚ).den
    simpa using hp.out.not_dvd_one
  add_mem' {a b} ha hb := by
    intro hdiv
    have hdvd : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    have hmul : p ∣ a.den * b.den := dvd_trans hdiv hdvd
    rcases hp.out.dvd_mul.mp hmul with h | h
    · exact ha h
    · exact hb h
  zero_mem' := by
    change ¬ p ∣ (0 : ℚ).den
    simpa using hp.out.not_dvd_one
  neg_mem' {a} ha := by
    change ¬ p ∣ (-a).den
    simpa using ha

lemma ZLoc.mem_iff {q : ℚ} : q ∈ ZLoc p ↔ ¬ p ∣ q.den := Iff.rfl

lemma ZLoc.coprime_den (x : ZLoc p) (P : ℕ) : Nat.Coprime x.1.den (p ^ P) := by
  have hcp : Nat.Coprime p x.1.den := hp.out.coprime_iff_not_dvd.mpr x.2
  exact hcp.symm.pow_right P

lemma ZLoc.isUnit_den_zmod (x : ZLoc p) (P : ℕ) : IsUnit (x.1.den : ZMod (p ^ P)) :=
  (ZMod.isUnit_iff_coprime x.1.den (p ^ P)).mpr (ZLoc.coprime_den p x P)

/-- Canonical reduction map `Z_(p) -> ZMod (p^P)` sending `a / b` to `a * b^(-1) mod p^P`. -/
noncomputable def ZLoc.toZModPowFun (P : ℕ) (x : ZLoc p) : ZMod (p ^ P) :=
  (x.1.num : ZMod (p ^ P)) * ((ZLoc.isUnit_den_zmod p x P).unit⁻¹ : (ZMod (p ^ P))ˣ)

lemma ZLoc.toZModPowFun_mul_den (P : ℕ) (x : ZLoc p) :
    ZLoc.toZModPowFun p P x * (x.1.den : ZMod (p ^ P)) = (x.1.num : ZMod (p ^ P)) := by
  unfold ZLoc.toZModPowFun
  rw [mul_assoc]
  set u := (ZLoc.isUnit_den_zmod p x P).unit
  have hu : (u : ZMod (p ^ P)) = (x.1.den : ZMod (p ^ P)) := (ZLoc.isUnit_den_zmod p x P).unit_spec
  rw [← hu, Units.inv_mul, mul_one]

lemma ZLoc.toZModPowFun_eq_of_eq (P : ℕ) (x : ZLoc p) (n : ℤ) (d : ℕ)
    (hd_pos : 0 < d) (h : x.1 = (n : ℚ) / (d : ℚ)) :
    ZLoc.toZModPowFun p P x * (d : ZMod (p ^ P)) = (n : ZMod (p ^ P)) := by
  have hmul_q : (x.1.num : ℚ) * (d : ℚ) = (n : ℚ) * (x.1.den : ℚ) := by
    have hx := Rat.num_div_den x.1
    have hden_ne : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd_pos)
    rw [← hx] at h
    field_simp [hden_ne, hd_ne] at h
    linarith
  have hmul_z : x.1.num * (d : ℤ) = n * (x.1.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_mod : (x.1.num : ZMod (p ^ P)) * (d : ZMod (p ^ P)) =
      (n : ZMod (p ^ P)) * (x.1.den : ZMod (p ^ P)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ P)) hmul_z
    simpa using this
  have hden_unit := ZLoc.isUnit_den_zmod p x P
  have hcalc : (ZLoc.toZModPowFun p P x * (d : ZMod (p ^ P))) * (x.1.den : ZMod (p ^ P)) =
      (n : ZMod (p ^ P)) * (x.1.den : ZMod (p ^ P)) := by
    calc (ZLoc.toZModPowFun p P x * (d : ZMod (p ^ P))) * (x.1.den : ZMod (p ^ P))
        = (ZLoc.toZModPowFun p P x * (x.1.den : ZMod (p ^ P))) * (d : ZMod (p ^ P)) := by ring
      _ = (x.1.num : ZMod (p ^ P)) * (d : ZMod (p ^ P)) := by rw [ZLoc.toZModPowFun_mul_den]
      _ = (n : ZMod (p ^ P)) * (x.1.den : ZMod (p ^ P)) := hmul_mod
  exact hden_unit.mul_right_cancel hcalc

/-- Canonical reduction ring homomorphism `Z_(p) ->+* ZMod (p^P)`. -/
noncomputable def ZLoc.toZModPow (P : ℕ) : ZLoc p →+* ZMod (p ^ P) where
  toFun := ZLoc.toZModPowFun p P
  map_one' := by
    have h := ZLoc.toZModPowFun_mul_den p P 1
    have hden : ((1 : ZLoc p).1.den : ZMod (p ^ P)) = 1 := by simp
    have hnum : ((1 : ZLoc p).1.num : ZMod (p ^ P)) = 1 := by simp
    rw [hden, hnum, mul_one] at h
    exact h
  map_zero' := by
    have h := ZLoc.toZModPowFun_mul_den p P 0
    have hden : ((0 : ZLoc p).1.den : ZMod (p ^ P)) = 1 := by simp
    have hnum : ((0 : ZLoc p).1.num : ZMod (p ^ P)) = 0 := by simp
    rw [hden, hnum, mul_one] at h
    exact h
  map_mul' x y := by
    have hu := (ZLoc.isUnit_den_zmod p x P).mul (ZLoc.isUnit_den_zmod p y P)
    apply hu.mul_right_cancel
    have hxy_eq : (x * y).1 = ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
      change x.1 * y.1 = _
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      push_cast
      ring
    have hd_pos : 0 < x.1.den * y.1.den := Nat.mul_pos x.1.den_pos y.1.den_pos
    have hlhs := ZLoc.toZModPowFun_eq_of_eq p P (x * y) (x.1.num * y.1.num) (x.1.den * y.1.den)
      hd_pos hxy_eq
    push_cast at hlhs
    rw [hlhs]
    symm
    calc (ZLoc.toZModPowFun p P x * ZLoc.toZModPowFun p P y) *
            ((x.1.den : ZMod (p ^ P)) * (y.1.den : ZMod (p ^ P)))
        = (ZLoc.toZModPowFun p P x * (x.1.den : ZMod (p ^ P))) *
            (ZLoc.toZModPowFun p P y * (y.1.den : ZMod (p ^ P))) := by ring
      _ = (x.1.num : ZMod (p ^ P)) * (y.1.num : ZMod (p ^ P)) := by
          rw [ZLoc.toZModPowFun_mul_den, ZLoc.toZModPowFun_mul_den]
  map_add' x y := by
    have hu := (ZLoc.isUnit_den_zmod p x P).mul (ZLoc.isUnit_den_zmod p y P)
    apply hu.mul_right_cancel
    have hxy_eq : (x + y).1 =
        ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
          ((x.1.den * y.1.den : ℕ) : ℚ) := by
      change x.1 + y.1 = _
      conv_lhs => rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1]
      have hx : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have hy : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
      push_cast
      field_simp [hx, hy]
    have hd_pos : 0 < x.1.den * y.1.den := Nat.mul_pos x.1.den_pos y.1.den_pos
    have hlhs := ZLoc.toZModPowFun_eq_of_eq p P (x + y)
      (x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ)) (x.1.den * y.1.den) hd_pos hxy_eq
    push_cast at hlhs
    rw [hlhs]
    symm
    calc (ZLoc.toZModPowFun p P x + ZLoc.toZModPowFun p P y) *
            ((x.1.den : ZMod (p ^ P)) * (y.1.den : ZMod (p ^ P)))
        = (ZLoc.toZModPowFun p P x * (x.1.den : ZMod (p ^ P))) * (y.1.den : ZMod (p ^ P)) +
            (ZLoc.toZModPowFun p P y * (y.1.den : ZMod (p ^ P))) * (x.1.den : ZMod (p ^ P)) := by
          ring
      _ = (x.1.num : ZMod (p ^ P)) * (y.1.den : ZMod (p ^ P)) +
            (y.1.num : ZMod (p ^ P)) * (x.1.den : ZMod (p ^ P)) := by
          rw [ZLoc.toZModPowFun_mul_den, ZLoc.toZModPowFun_mul_den]

lemma ZLoc.toZModPow_intCast (P : ℕ) (n : ℤ) :
    ZLoc.toZModPow p P (n : ZLoc p) = (n : ZMod (p ^ P)) :=
  map_intCast (ZLoc.toZModPow p P) n

lemma ZLoc.castHom_comp_toZModPow {P1 P2 : ℕ} (h : P1 ≤ P2) (x : ZLoc p) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1)) (ZLoc.toZModPow p P2 x) =
      ZLoc.toZModPow p P1 x := by
  have hu : IsUnit (x.1.den : ZMod (p ^ P1)) := ZLoc.isUnit_den_zmod p x P1
  apply hu.mul_right_cancel
  have h1 := congrArg (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1)))
    (ZLoc.toZModPowFun_mul_den p P2 x)
  simp only [map_mul, map_natCast, map_intCast] at h1
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1)) (ZLoc.toZModPowFun p P2 x) *
      (x.1.den : ZMod (p ^ P1)) =
    ZLoc.toZModPowFun p P1 x * (x.1.den : ZMod (p ^ P1))
  rw [h1, ZLoc.toZModPowFun_mul_den]

/-- Exact divisibility in `Z_(p)`: `p^k | x` in `Z_(p)` iff `p^k | x.num` in `Z`. -/
lemma ZLoc.pow_dvd_iff (k : ℕ) (x : ZLoc p) :
    ((p : ZLoc p) ^ k ∣ x) ↔ ((p : ℤ) ^ k ∣ x.1.num) := by
  constructor
  · rintro ⟨y, hy⟩
    have hq : x.1 = ((p : ℤ) ^ k : ℚ) * y.1 := by
      have := congrArg Subtype.val hy
      simpa using this
    have hmul : (x.1.num : ℚ) * (y.1.den : ℚ) = ((p : ℤ) ^ k : ℚ) * (y.1.num : ℚ) * (x.1.den : ℚ) := by
      have hx := Rat.num_div_den x.1
      have hy' := Rat.num_div_den y.1
      have hxd : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have hyd : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
      rw [← hx, ← hy'] at hq
      field_simp [hxd, hyd] at hq
      linarith
    have hmul_z : x.1.num * (y.1.den : ℤ) = (p : ℤ) ^ k * (y.1.num * (x.1.den : ℤ)) := by
      have : x.1.num * (y.1.den : ℤ) = (p : ℤ) ^ k * y.1.num * (x.1.den : ℤ) := by
        exact_mod_cast hmul
      linarith
    have hdvd_prod : (p : ℤ) ^ k ∣ x.1.num * (y.1.den : ℤ) := ⟨y.1.num * (x.1.den : ℤ), hmul_z⟩
    have hcp : IsCoprime ((p : ℤ) ^ k) (y.1.den : ℤ) := by
      have hnat : Nat.Coprime (p ^ k) y.1.den := (ZLoc.coprime_den p y k).symm
      exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hnat)
    exact hcp.dvd_of_dvd_mul_right hdvd_prod
  · rintro ⟨m, hm⟩
    let q : ℚ := (m : ℚ) / (x.1.den : ℚ)
    have hq_mem : q ∈ ZLoc p := by
      intro hdiv
      have hdvd : q.den ∣ x.1.den := by
        have h1 : q = Rat.divInt m x.1.den := by
          simp [q, Rat.divInt_eq_div]
        rw [h1]
        have h2 : ((Rat.divInt m (x.1.den : ℤ)).den : ℤ) ∣ (x.1.den : ℤ) := Rat.den_dvd m x.1.den
        exact Int.ofNat_dvd.mp h2
      exact x.2 (dvd_trans hdiv hdvd)
    refine ⟨⟨q, hq_mem⟩, ?_⟩
    apply Subtype.ext
    change x.1 = (p : ℚ) ^ k * q
    rw [← Rat.num_div_den x.1, hm]
    simp only [q]
    push_cast
    ring

lemma ZLoc.toZModPow_eq_zero_iff (P : ℕ) (x : ZLoc p) :
    ZLoc.toZModPow p P x = 0 ↔ ((p : ZLoc p) ^ P ∣ x) := by
  rw [ZLoc.pow_dvd_iff]
  constructor
  · intro h0
    have h1 := ZLoc.toZModPowFun_mul_den p P x
    change ZLoc.toZModPow p P x * (x.1.den : ZMod (p ^ P)) = (x.1.num : ZMod (p ^ P)) at h1
    rw [h0, zero_mul] at h1
    have h2 : (x.1.num : ZMod (p ^ P)) = 0 := h1.symm
    have h3 : ((p ^ P : ℕ) : ℤ) ∣ x.1.num := (ZMod.intCast_zmod_eq_zero_iff_dvd x.1.num (p ^ P)).mp h2
    simpa using h3
  · intro hdvd
    have hu := ZLoc.isUnit_den_zmod p x P
    apply hu.mul_right_cancel
    rw [zero_mul]
    change ZLoc.toZModPowFun p P x * (x.1.den : ZMod (p ^ P)) = 0
    rw [ZLoc.toZModPowFun_mul_den]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.1.num (p ^ P)).mpr (by simpa using hdvd)

/-- Nonzero elements of `Z_(p)` not divisible by `p` are units in `Z_(p)`. -/
lemma ZLoc.isUnit_of_not_dvd {x : ZLoc p} (hx : ¬ (p : ZLoc p) ∣ x) : IsUnit x := by
  have hnot : ¬ (p : ℤ) ∣ x.1.num := by
    intro h
    apply hx
    have h1 := (ZLoc.pow_dvd_iff p 1 x).mpr (by simpa using h)
    simpa using h1
  have hxne : x.1 ≠ 0 := by
    intro h0
    apply hnot
    simp [h0]
  have hinv_mem : x.1⁻¹ ∈ ZLoc p := by
    intro hdiv
    set y : ℚ := x.1⁻¹
    have hmul : x.1 * y = 1 := mul_inv_cancel₀ hxne
    have hq : (x.1.num : ℚ) * (y.num : ℚ) = (x.1.den : ℚ) * (y.den : ℚ) := by
      have h1 := Rat.num_div_den x.1
      have h2 := Rat.num_div_den y
      have hd1 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have hd2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      rw [← h1, ← h2] at hmul
      field_simp [hd1, hd2] at hmul
      linarith
    have hz : x.1.num * y.num = (x.1.den : ℤ) * (y.den : ℤ) := by exact_mod_cast hq
    have hdvd_nat : y.den ∣ x.1.num.natAbs * y.num.natAbs := by
      have habs := congrArg Int.natAbs hz
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
      exact ⟨x.1.den, habs.trans (mul_comm _ _)⟩
    have hcp : Nat.Coprime y.den y.num.natAbs := y.reduced.symm
    have hdvd_num : y.den ∣ x.1.num.natAbs := hcp.dvd_of_dvd_mul_right hdvd_nat
    exact hnot (Int.natCast_dvd.mpr (dvd_trans hdiv hdvd_num))
  refine isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, hinv_mem⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ hxne

end ZLoc

/-! ### 2. Existence of Monic Integer Polynomials Irreducible Modulo `p` -/

/-- For every prime `p` and degree `d >= 1`, there exists a monic integer polynomial `f : Z[X]`
of degree `d`, with lower coefficients in `{0, ..., p - 1}`, whose reduction modulo `p` is
irreducible over `ZMod p`. -/
theorem exists_monic_int_irreducible_mod_p (p : ℕ) [hp : Fact p.Prime] {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
      Irreducible (f.map (Int.castRingHom (ZMod p))) ∧
      (∀ i < d, 0 ≤ f.coeff i ∧ f.coeff i < (p : ℤ)) := by
  have hd0 : d ≠ 0 := by omega
  let K := GaloisField p d
  have hfinrank : Module.finrank (ZMod p) K = d := GaloisField.finrank p hd0
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) K
  let g : (ZMod p)[X] := minpoly (ZMod p) α
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  have hg_monic : g.Monic := minpoly.monic hint
  have hg_irred : Irreducible g := minpoly.irreducible hint
  have hg_deg : g.natDegree = d := by
    have h1 : Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {α}) = g.natDegree :=
      IntermediateField.adjoin.finrank hint
    rw [hα] at h1
    have h2 : Module.finrank (ZMod p) (⊤ : IntermediateField (ZMod p) K) =
        Module.finrank (ZMod p) K := IntermediateField.finrank_top'
    omega
  let s : ℤ[X] := ∑ i ∈ Finset.range d, C ((g.coeff i).val : ℤ) * X ^ i
  let f : ℤ[X] := X ^ d + s
  have hs_deg : s.degree < (d : WithBot ℕ) := by
    refine (degree_sum_le (Finset.range d) _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr (fun i hi => by
      rw [Finset.mem_range] at hi
      exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr hi))
  have hs_natDeg : s.natDegree < d := by
    by_cases h0 : s = 0
    · rw [h0, natDegree_zero]; omega
    · rw [degree_eq_natDegree h0] at hs_deg
      exact WithBot.coe_lt_coe.mp hs_deg
  have hf_monic : f.Monic := by
    refine Monic.add_of_left (monic_X_pow d) ?_
    simpa [degree_X_pow] using hs_deg
  have hf_deg : f.natDegree = d := by
    have h1 : f.natDegree = (X ^ d : ℤ[X]).natDegree :=
      natDegree_add_eq_left_of_natDegree_lt (by simpa using hs_natDeg)
    simpa using h1
  have hf_coeff : ∀ i < d, f.coeff i = ((g.coeff i).val : ℤ) := by
    intro i hi
    simp only [f, s, coeff_add, coeff_X_pow, ite_eq_right (ne_of_lt hi), zero_add, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow]; simp
    · intro j _ hji
      rw [coeff_C_mul_X_pow]; simp [hji.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
  have hf_map : f.map (Int.castRingHom (ZMod p)) = g := by
    ext i
    rw [coeff_map]
    rcases lt_trichotomy i d with hlt | heq | hgt
    · rw [hf_coeff i hlt]
      simp
    · subst heq
      have h1 : f.coeff i = 1 := by
        rw [← hf_deg]; exact hf_monic.leadingCoeff
      have h2 : g.coeff i = 1 := by
        rw [← hg_deg]; exact hg_monic.leadingCoeff
      rw [h1, h2]; simp
    · have h1 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2]; simp
  refine ⟨f, hf_monic, hf_deg, hf_map ▸ hg_irred, ?_⟩
  intro i hi
  rw [hf_coeff i hi]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt (g.coeff i))⟩

/-! ### 3. Unramified Extension Rings `O / (p^P)`, `O = Z_(p)[U]/(f)`, and `K = Q[U]/(f)` -/

/-- Defining data of an unramified degree-`d_ext` extension at prime `p`:
a monic `f : Z[X]` of positive degree irreducible modulo `p`. -/
structure UnramData (p : ℕ) [Fact p.Prime] where
  f : ℤ[X]
  monic : f.Monic
  deg_pos : 1 ≤ f.natDegree
  irred_mod_p : Irreducible (f.map (Int.castRingHom (ZMod p)))

namespace UnramData

variable {p : ℕ} [hp : Fact p.Prime] (D : UnramData p)

/-- Extension degree `d_ext = deg(f)`. -/
abbrev dExt : ℕ := D.f.natDegree

/-- Reduction of `f` to `(ZMod p)[X]`. -/
noncomputable def fModP : (ZMod p)[X] := D.f.map (Int.castRingHom (ZMod p))

/-- Reduction of `f` to `(ZMod (p^P))[X]`. -/
noncomputable def fModPow (P : ℕ) : (ZMod (p ^ P))[X] := D.f.map (Int.castRingHom (ZMod (p ^ P)))

/-- Image of `f` in `(ZLoc p)[X]`. -/
noncomputable def fZLoc : (ZLoc p)[X] := D.f.map (Int.castRingHom (ZLoc p))

/-- Image of `f` in `Q[X]`. -/
noncomputable def fRat : ℚ[X] := D.f.map (Int.castRingHom ℚ)

lemma fModP_monic : D.fModP.Monic := D.monic.map _
lemma fModPow_monic (P : ℕ) : (D.fModPow P).Monic := D.monic.map _
lemma fZLoc_monic : D.fZLoc.Monic := D.monic.map _
lemma fRat_monic : D.fRat.Monic := D.monic.map _

lemma nontrivial_zmod_pow {P : ℕ} (hP : 1 ≤ P) : Nontrivial (ZMod (p ^ P)) := by
  have hgt : 1 < p ^ P := one_lt_pow₀ hp.out.one_lt (by omega)
  exact ZMod.nontrivial_iff.mpr (ne_of_gt hgt)

lemma fModP_natDegree : D.fModP.natDegree = D.dExt :=
  D.monic.natDegree_map (Int.castRingHom (ZMod p))

lemma fModPow_natDegree {P : ℕ} (hP : 1 ≤ P) : (D.fModPow P).natDegree = D.dExt := by
  have : Nontrivial (ZMod (p ^ P)) := nontrivial_zmod_pow (p := p) hP
  exact D.monic.natDegree_map (Int.castRingHom (ZMod (p ^ P)))

lemma fZLoc_natDegree : D.fZLoc.natDegree = D.dExt :=
  D.monic.natDegree_map (Int.castRingHom (ZLoc p))

lemma fRat_natDegree : D.fRat.natDegree = D.dExt :=
  D.monic.natDegree_map (Int.castRingHom ℚ)

lemma f_irred_int : Irreducible D.f :=
  D.monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) D.f D.irred_mod_p

lemma fRat_irred : Irreducible D.fRat := by
  have hprim : D.f.IsPrimitive := D.monic.isPrimitive
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp D.f_irred_int

/-- Residue field `F_{p^{d_ext}} = (ZMod p)[U]/(f)`. -/
abbrev ResidueField := AdjoinRoot D.fModP

/-- Finite-precision unramified quotient ring `O / (p^P) = (ZMod (p^P))[U]/(f)`. -/
abbrev UnramQuot (P : ℕ) := AdjoinRoot (D.fModPow P)

/-- Unramified discrete valuation ring `O = Z_(p)[U]/(f)`. -/
abbrev UnramDVR := AdjoinRoot D.fZLoc

/-- Unramified fraction field `K = Q[U]/(f)`. -/
abbrev UnramField := AdjoinRoot D.fRat

instance instFactIrredModP : Fact (Irreducible D.fModP) := ⟨D.irred_mod_p⟩
instance instFactIrredRat : Fact (Irreducible D.fRat) := ⟨D.fRat_irred⟩

noncomputable instance instFieldResidueField : Field D.ResidueField := AdjoinRoot.instField
noncomputable instance instFieldUnramField : Field D.UnramField := AdjoinRoot.instField

/-! #### Canonical Reduction and Embedding Ring Homomorphisms -/

private lemma comp_intCast_eq {R : Type*} [Ring R] (φ : ℤ →+* R) : φ = Int.castRingHom R := by
  ext n; simp

/-- Canonical reduction hom `O / (p^P2) ->+* O / (p^P1)` for `P1 <= P2`. -/
noncomputable def reduceQuot {P1 P2 : ℕ} (h : P1 ≤ P2) : D.UnramQuot P2 →+* D.UnramQuot P1 :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (D.fModPow P1)).comp (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1))))
    (AdjoinRoot.root (D.fModPow P1))
    (by
      rw [show D.fModPow P2 = D.f.map (Int.castRingHom (ZMod (p ^ P2))) from rfl, eval₂_map]
      have hcomp :
          ((AdjoinRoot.of (D.fModPow P1)).comp (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1)))).comp
            (Int.castRingHom (ZMod (p ^ P2))) =
          (AdjoinRoot.of (D.fModPow P1)).comp (Int.castRingHom (ZMod (p ^ P1))) :=
        (comp_intCast_eq _).trans (comp_intCast_eq _).symm
      rw [hcomp, ← eval₂_map]
      exact AdjoinRoot.eval₂_root (D.fModPow P1))

/-- Canonical reduction hom `O / (p^P) ->+* F_{p^d}` (`P >= 1`). -/
noncomputable def reduceModP {P : ℕ} (hP : 1 ≤ P) : D.UnramQuot P →+* D.ResidueField :=
  AdjoinRoot.lift
    ((AdjoinRoot.of D.fModP).comp (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)))
    (AdjoinRoot.root D.fModP)
    (by
      unfold fModPow
      rw [eval₂_map]
      have hcomp :
          ((AdjoinRoot.of D.fModP).comp (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))).comp
            (Int.castRingHom (ZMod (p ^ P))) =
          (AdjoinRoot.of D.fModP).comp (Int.castRingHom (ZMod p)) :=
        (comp_intCast_eq _).trans (comp_intCast_eq _).symm
      rw [hcomp, ← eval₂_map]
      exact AdjoinRoot.eval₂_root D.fModP)

/-- Canonical reduction hom `O = Z_(p)[U]/(f) ->+* O / (p^P)`. -/
noncomputable def dvrToQuot (P : ℕ) : D.UnramDVR →+* D.UnramQuot P :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (D.fModPow P)).comp (ZLoc.toZModPow p P))
    (AdjoinRoot.root (D.fModPow P))
    (by
      unfold fZLoc
      rw [eval₂_map]
      have hcomp :
          ((AdjoinRoot.of (D.fModPow P)).comp (ZLoc.toZModPow p P)).comp
            (Int.castRingHom (ZLoc p)) =
          (AdjoinRoot.of (D.fModPow P)).comp (Int.castRingHom (ZMod (p ^ P))) :=
        (comp_intCast_eq _).trans (comp_intCast_eq _).symm
      rw [hcomp, ← eval₂_map]
      exact AdjoinRoot.eval₂_root (D.fModPow P))

/-- Canonical reduction hom `O = Z_(p)[U]/(f) ->+* F_{p^d}`. -/
noncomputable def dvrToModP : D.UnramDVR →+* D.ResidueField :=
  (D.reduceModP le_rfl).comp (D.dvrToQuot 1)

/-- Canonical embedding `O = Z_(p)[U]/(f) ->+* K = Q[U]/(f)`. -/
noncomputable def dvrToField : D.UnramDVR →+* D.UnramField :=
  AdjoinRoot.lift
    ((AdjoinRoot.of D.fRat).comp (ZLoc p).subtype)
    (AdjoinRoot.root D.fRat)
    (by
      unfold fZLoc
      rw [eval₂_map]
      have hcomp :
          ((AdjoinRoot.of D.fRat).comp (ZLoc p).subtype).comp (Int.castRingHom (ZLoc p)) =
          (AdjoinRoot.of D.fRat).comp (Int.castRingHom ℚ) :=
        (comp_intCast_eq _).trans (comp_intCast_eq _).symm
      rw [hcomp, ← eval₂_map]
      exact AdjoinRoot.eval₂_root D.fRat)

lemma reduceQuot_mk {P1 P2 : ℕ} (h : P1 ≤ P2) (q : (ZMod (p ^ P2))[X]) :
    D.reduceQuot h (AdjoinRoot.mk (D.fModPow P2) q) =
      AdjoinRoot.mk (D.fModPow P1) (q.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1)))) := by
  unfold reduceQuot
  rw [AdjoinRoot.lift_mk]
  induction q using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [ih1, ih2]
  | monomial n a =>
    rw [eval₂_monomial, map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl

lemma reduceModP_mk {P : ℕ} (hP : 1 ≤ P) (q : (ZMod (p ^ P))[X]) :
    D.reduceModP hP (AdjoinRoot.mk (D.fModPow P) q) =
      AdjoinRoot.mk D.fModP (q.map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))) := by
  unfold reduceModP
  rw [AdjoinRoot.lift_mk]
  induction q using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [ih1, ih2]
  | monomial n a =>
    rw [eval₂_monomial, map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl

lemma dvrToQuot_mk (P : ℕ) (q : (ZLoc p)[X]) :
    D.dvrToQuot P (AdjoinRoot.mk D.fZLoc q) =
      AdjoinRoot.mk (D.fModPow P) (q.map (ZLoc.toZModPow p P)) := by
  unfold dvrToQuot
  rw [AdjoinRoot.lift_mk]
  induction q using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [ih1, ih2]
  | monomial n a =>
    rw [eval₂_monomial, map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl

lemma dvrToField_mk (q : (ZLoc p)[X]) :
    D.dvrToField (AdjoinRoot.mk D.fZLoc q) =
      AdjoinRoot.mk D.fRat (q.map (ZLoc p).subtype) := by
  unfold dvrToField
  rw [AdjoinRoot.lift_mk]
  induction q using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [ih1, ih2]
  | monomial n a =>
    rw [eval₂_monomial, map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl

lemma reduceQuot_comp {P0 P1 P2 : ℕ} (h01 : P0 ≤ P1) (h12 : P1 ≤ P2) (x : D.UnramQuot P2) :
    D.reduceQuot h01 (D.reduceQuot h12 x) = D.reduceQuot (h01.trans h12) x := by
  refine AdjoinRoot.induction_on (D.fModPow P2) x (fun q => ?_)
  rw [reduceQuot_mk, reduceQuot_mk, reduceQuot_mk, Polynomial.map_map]
  congr 2
  exact ZMod.castHom_comp (pow_dvd_pow p h01) (pow_dvd_pow p h12)

lemma reduceQuot_refl (P : ℕ) (x : D.UnramQuot P) : D.reduceQuot le_rfl x = x := by
  refine AdjoinRoot.induction_on (D.fModPow P) x (fun q => ?_)
  rw [reduceQuot_mk]
  simp

lemma reduceQuot_dvrToQuot {P1 P2 : ℕ} (h : P1 ≤ P2) (x : D.UnramDVR) :
    D.reduceQuot h (D.dvrToQuot P2 x) = D.dvrToQuot P1 x := by
  refine AdjoinRoot.induction_on D.fZLoc x (fun q => ?_)
  rw [dvrToQuot_mk, reduceQuot_mk, dvrToQuot_mk, Polynomial.map_map]
  congr 2
  ext y
  exact ZLoc.castHom_comp_toZModPow p h y

lemma reduceModP_reduceQuot {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (h : P1 ≤ P2) (x : D.UnramQuot P2) :
    D.reduceModP hP1 (D.reduceQuot h x) = D.reduceModP (hP1.trans h) x := by
  refine AdjoinRoot.induction_on (D.fModPow P2) x (fun q => ?_)
  rw [reduceQuot_mk, reduceModP_mk, reduceModP_mk, Polynomial.map_map]
  congr 2
  exact ZMod.castHom_comp (dvd_pow_self p (by omega)) (pow_dvd_pow p h)

lemma reduceModP_dvrToQuot {P : ℕ} (hP : 1 ≤ P) (x : D.UnramDVR) :
    D.reduceModP hP (D.dvrToQuot P x) = D.dvrToModP x := by
  unfold dvrToModP
  rw [RingHom.comp_apply, ← D.reduceQuot_dvrToQuot hP x, D.reduceModP_reduceQuot le_rfl hP]

/-! ### 4. Power-Basis Coordinates, Commutation, and `p`-Adic Valuation Lifting -/

/-- Coordinate vector of `x : O / (p^P)` in the power basis `1, U, ..., U^(d_ext - 1)`. -/
noncomputable def coordsQuot (P : ℕ) (x : D.UnramQuot P) (i : Fin D.dExt) : ZMod (p ^ P) :=
  (AdjoinRoot.modByMonicHom (D.fModPow_monic P) x).coeff i.val

/-- Reconstruct an element of `O / (p^P)` from its `d_ext` power-basis coordinates. -/
noncomputable def ofCoordsQuot (P : ℕ) (c : Fin D.dExt → ZMod (p ^ P)) : D.UnramQuot P :=
  AdjoinRoot.mk (D.fModPow P) (∑ i : Fin D.dExt, Polynomial.monomial i.val (c i))

/-- Coordinate vector of `x : O / (p)` in `1, U, ..., U^(d_ext - 1)`. -/
noncomputable def coordsModP (x : D.ResidueField) (i : Fin D.dExt) : ZMod p :=
  (AdjoinRoot.modByMonicHom D.fModP_monic x).coeff i.val

/-- Coordinate vector of `x : O = Z_(p)[U]/(f)` in `1, U, ..., U^(d_ext - 1)`. -/
noncomputable def coordsDVR (x : D.UnramDVR) (i : Fin D.dExt) : ZLoc p :=
  (AdjoinRoot.modByMonicHom D.fZLoc_monic x).coeff i.val

/-- Reconstruct an element of `O = Z_(p)[U]/(f)` from its `d_ext` power-basis coordinates. -/
noncomputable def ofCoordsDVR (c : Fin D.dExt → ZLoc p) : D.UnramDVR :=
  AdjoinRoot.mk D.fZLoc (∑ i : Fin D.dExt, Polynomial.monomial i.val (c i))

/-- Coordinate vector of `x : K = Q[U]/(f)` in `1, U, ..., U^(d_ext - 1)`. -/
noncomputable def coordsField (x : D.UnramField) (i : Fin D.dExt) : ℚ :=
  (AdjoinRoot.modByMonicHom D.fRat_monic x).coeff i.val

lemma coordsQuot_add (P : ℕ) (x y : D.UnramQuot P) (i : Fin D.dExt) :
    D.coordsQuot P (x + y) i = D.coordsQuot P x i + D.coordsQuot P y i := by
  simp [coordsQuot, map_add]

lemma coordsQuot_smul (P : ℕ) (a : ZMod (p ^ P)) (x : D.UnramQuot P) (i : Fin D.dExt) :
    D.coordsQuot P (AdjoinRoot.of (D.fModPow P) a * x) i = a * D.coordsQuot P x i := by
  have hsmul : AdjoinRoot.of (D.fModPow P) a * x = a • x := (Algebra.smul_def a x).symm
  rw [coordsQuot, hsmul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rfl

lemma coordsDVR_smul (a : ZLoc p) (x : D.UnramDVR) (i : Fin D.dExt) :
    D.coordsDVR (AdjoinRoot.of D.fZLoc a * x) i = a * D.coordsDVR x i := by
  have hsmul : AdjoinRoot.of D.fZLoc a * x = a • x := (Algebra.smul_def a x).symm
  rw [coordsDVR, hsmul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rfl

lemma coordsField_smul (a : ℚ) (x : D.UnramField) (i : Fin D.dExt) :
    D.coordsField (AdjoinRoot.of D.fRat a * x) i = a * D.coordsField x i := by
  have hsmul : AdjoinRoot.of D.fRat a * x = a • x := (Algebra.smul_def a x).symm
  rw [coordsField, hsmul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rfl

lemma coordsQuot_ofCoordsQuot {P : ℕ} (hP : 1 ≤ P) (c : Fin D.dExt → ZMod (p ^ P)) (i : Fin D.dExt) :
    D.coordsQuot P (D.ofCoordsQuot P c) i = c i := by
  have : Nontrivial (ZMod (p ^ P)) := nontrivial_zmod_pow (p := p) hP
  unfold coordsQuot ofCoordsQuot
  rw [AdjoinRoot.modByMonicHom_mk]
  have hdeg : (∑ j : Fin D.dExt, Polynomial.monomial j.val (c j)).degree < (D.fModPow P).degree := by
    rw [degree_eq_natDegree (D.fModPow_monic P).ne_zero, D.fModPow_natDegree hP]
    refine (degree_sum_le Finset.univ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe D.dExt)).mpr (fun j _ =>
      (degree_monomial_le j.val (c j)).trans_lt (WithBot.coe_lt_coe.mpr j.isLt))
  rw [(Polynomial.modByMonic_eq_self_iff (D.fModPow_monic P)).mpr hdeg, finsetSum_coeff]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Fin.val_ne_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma ofCoordsQuot_coordsQuot {P : ℕ} (hP : 1 ≤ P) (x : D.UnramQuot P) :
    D.ofCoordsQuot P (D.coordsQuot P x) = x := by
  have : Nontrivial (ZMod (p ^ P)) := nontrivial_zmod_pow (p := p) hP
  refine AdjoinRoot.induction_on (D.fModPow P) x (fun q => ?_)
  unfold ofCoordsQuot coordsQuot
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.mk_eq_mk]
  have hlt : (q %ₘ D.fModPow P).natDegree < D.dExt ∨ q %ₘ D.fModPow P = 0 := by
    by_cases h0 : q %ₘ D.fModPow P = 0
    · exact Or.inr h0
    · left
      have hd := Polynomial.degree_modByMonic_lt q (D.fModPow_monic P)
      rw [degree_eq_natDegree h0, degree_eq_natDegree (D.fModPow_monic P).ne_zero,
        D.fModPow_natDegree hP] at hd
      exact WithBot.coe_lt_coe.mp hd
  have hsum_eq : ∑ i : Fin D.dExt, Polynomial.monomial i.val ((q %ₘ D.fModPow P).coeff i.val) =
      q %ₘ D.fModPow P := by
    ext n
    rw [finsetSum_coeff]
    simp_rw [coeff_monomial]
    by_cases hn : n < D.dExt
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hj; simp [show j.val ≠ n from fun h => hj (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · rcases hlt with hdeg | h0
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · simp [h0]
      · intro j _; simp [show j.val ≠ n by omega]
  rw [hsum_eq]
  have hdiv := Polynomial.modByMonic_add_div q (D.fModPow P)
  refine ⟨-(q /ₘ D.fModPow P), ?_⟩
  linear_combination hdiv

lemma coordsDVR_ofCoordsDVR (c : Fin D.dExt → ZLoc p) (i : Fin D.dExt) :
    D.coordsDVR (D.ofCoordsDVR c) i = c i := by
  unfold coordsDVR ofCoordsDVR
  rw [AdjoinRoot.modByMonicHom_mk]
  have hdeg : (∑ j : Fin D.dExt, Polynomial.monomial j.val (c j)).degree < D.fZLoc.degree := by
    rw [degree_eq_natDegree D.fZLoc_monic.ne_zero, D.fZLoc_natDegree]
    refine (degree_sum_le Finset.univ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe D.dExt)).mpr (fun j _ =>
      (degree_monomial_le j.val (c j)).trans_lt (WithBot.coe_lt_coe.mpr j.isLt))
  rw [(Polynomial.modByMonic_eq_self_iff D.fZLoc_monic).mpr hdeg, finsetSum_coeff]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Fin.val_ne_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma ofCoordsDVR_coordsDVR (x : D.UnramDVR) : D.ofCoordsDVR (D.coordsDVR x) = x := by
  refine AdjoinRoot.induction_on D.fZLoc x (fun q => ?_)
  unfold ofCoordsDVR coordsDVR
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.mk_eq_mk]
  have hlt : (q %ₘ D.fZLoc).natDegree < D.dExt ∨ q %ₘ D.fZLoc = 0 := by
    by_cases h0 : q %ₘ D.fZLoc = 0
    · exact Or.inr h0
    · left
      have hd := Polynomial.degree_modByMonic_lt q D.fZLoc_monic
      rw [degree_eq_natDegree h0, degree_eq_natDegree D.fZLoc_monic.ne_zero, D.fZLoc_natDegree] at hd
      exact WithBot.coe_lt_coe.mp hd
  have hsum_eq : ∑ i : Fin D.dExt, Polynomial.monomial i.val ((q %ₘ D.fZLoc).coeff i.val) =
      q %ₘ D.fZLoc := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    rw [finsetSum_coeff]
    simp_rw [coeff_monomial]
    by_cases hn : n < D.dExt
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hj; simp [show j.val ≠ n from fun h => hj (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · rcases hlt with hdeg | h0
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · simp [h0]
      · intro j _; simp [show j.val ≠ n by omega]
  rw [hsum_eq]
  have hdiv := Polynomial.modByMonic_add_div q D.fZLoc
  refine ⟨-(q /ₘ D.fZLoc), ?_⟩
  linear_combination hdiv

lemma coordsQuot_eq_zero_iff {P : ℕ} (hP : 1 ≤ P) (x : D.UnramQuot P) :
    x = 0 ↔ ∀ i : Fin D.dExt, D.coordsQuot P x i = 0 := by
  constructor
  · intro h i; subst h; simp [coordsQuot]
  · intro h
    rw [← D.ofCoordsQuot_coordsQuot hP x]
    unfold ofCoordsQuot
    simp [h]

lemma coordsModP_eq_zero_iff (x : D.ResidueField) :
    x = 0 ↔ ∀ i : Fin D.dExt, D.coordsModP x i = 0 := by
  constructor
  · intro h i; subst h; simp [coordsModP]
  · intro h
    revert h
    refine AdjoinRoot.induction_on D.fModP x (fun q h => ?_)
    rw [AdjoinRoot.mk_eq_zero]
    have hrem : q %ₘ D.fModP = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      by_cases hn : n < D.dExt
      · simpa [coordsModP] using h ⟨n, hn⟩
      · by_cases h0 : q %ₘ D.fModP = 0
        · simp [h0]
        · have hd := Polynomial.degree_modByMonic_lt q D.fModP_monic
          rw [degree_eq_natDegree h0, degree_eq_natDegree D.fModP_monic.ne_zero,
            D.fModP_natDegree] at hd
          have hlt : (q %ₘ D.fModP).natDegree < D.dExt := WithBot.coe_lt_coe.mp hd
          rw [coeff_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hdiv := Polynomial.modByMonic_add_div q D.fModP
    rw [hrem, zero_add] at hdiv
    exact ⟨q /ₘ D.fModP, hdiv.symm⟩

lemma coordsField_eq_zero_iff (x : D.UnramField) :
    x = 0 ↔ ∀ i : Fin D.dExt, D.coordsField x i = 0 := by
  constructor
  · intro h i; subst h; simp [coordsField]
  · intro h
    revert h
    refine AdjoinRoot.induction_on D.fRat x (fun q h => ?_)
    rw [AdjoinRoot.mk_eq_zero]
    have hrem : q %ₘ D.fRat = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      by_cases hn : n < D.dExt
      · simpa [coordsField] using h ⟨n, hn⟩
      · by_cases h0 : q %ₘ D.fRat = 0
        · simp [h0]
        · have hd := Polynomial.degree_modByMonic_lt q D.fRat_monic
          rw [degree_eq_natDegree h0, degree_eq_natDegree D.fRat_monic.ne_zero, D.fRat_natDegree] at hd
          have hlt : (q %ₘ D.fRat).natDegree < D.dExt := WithBot.coe_lt_coe.mp hd
          rw [coeff_zero]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hdiv := Polynomial.modByMonic_add_div q D.fRat
    rw [hrem, zero_add] at hdiv
    exact ⟨q /ₘ D.fRat, hdiv.symm⟩

/-- Commutation of coordinates with `reduceQuot`. -/
lemma coordsQuot_reduceQuot {P1 P2 : ℕ} (h : P1 ≤ P2) (x : D.UnramQuot P2) (i : Fin D.dExt) :
    D.coordsQuot P1 (D.reduceQuot h x) i =
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1)) (D.coordsQuot P2 x i) := by
  refine AdjoinRoot.induction_on (D.fModPow P2) x (fun q => ?_)
  rw [reduceQuot_mk]
  simp only [coordsQuot, AdjoinRoot.modByMonicHom_mk]
  have hfmap : (D.fModPow P2).map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1))) =
      D.fModPow P1 := by
    unfold fModPow
    rw [Polynomial.map_map]
    congr 1
    exact comp_intCast_eq _
  rw [← hfmap, ← Polynomial.map_modByMonic (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ P1)))
    (D.fModPow_monic P2), coeff_map]

/-- Commutation of coordinates with `reduceModP`. -/
lemma coordsModP_reduceModP {P : ℕ} (hP : 1 ≤ P) (x : D.UnramQuot P) (i : Fin D.dExt) :
    D.coordsModP (D.reduceModP hP x) i =
      ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (D.coordsQuot P x i) := by
  refine AdjoinRoot.induction_on (D.fModPow P) x (fun q => ?_)
  rw [reduceModP_mk]
  simp only [coordsModP, coordsQuot, AdjoinRoot.modByMonicHom_mk]
  have hfmap : (D.fModPow P).map (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) = D.fModP := by
    unfold fModPow fModP
    rw [Polynomial.map_map]
    congr 1
    exact comp_intCast_eq _
  rw [← hfmap, ← Polynomial.map_modByMonic (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p))
    (D.fModPow_monic P), coeff_map]

/-- Commutation of coordinates with `dvrToQuot`. -/
lemma coordsQuot_dvrToQuot (P : ℕ) (x : D.UnramDVR) (i : Fin D.dExt) :
    D.coordsQuot P (D.dvrToQuot P x) i = ZLoc.toZModPow p P (D.coordsDVR x i) := by
  refine AdjoinRoot.induction_on D.fZLoc x (fun q => ?_)
  rw [dvrToQuot_mk]
  simp only [coordsQuot, coordsDVR, AdjoinRoot.modByMonicHom_mk]
  have hfmap : D.fZLoc.map (ZLoc.toZModPow p P) = D.fModPow P := by
    unfold fZLoc fModPow
    rw [Polynomial.map_map]
    congr 1
    exact comp_intCast_eq _
  rw [← hfmap, ← Polynomial.map_modByMonic (ZLoc.toZModPow p P) D.fZLoc_monic, coeff_map]

/-- Commutation of coordinates with `dvrToField`. -/
lemma coordsField_dvrToField (x : D.UnramDVR) (i : Fin D.dExt) :
    D.coordsField (D.dvrToField x) i = (D.coordsDVR x i).1 := by
  refine AdjoinRoot.induction_on D.fZLoc x (fun q => ?_)
  rw [dvrToField_mk]
  simp only [coordsField, coordsDVR, AdjoinRoot.modByMonicHom_mk]
  have hfmap : D.fZLoc.map (ZLoc p).subtype = D.fRat := by
    unfold fZLoc fRat
    rw [Polynomial.map_map]
    congr 1
  rw [← hfmap, ← Polynomial.map_modByMonic (ZLoc p).subtype D.fZLoc_monic, coeff_map]
  rfl

/-- `dvrToField : O ->+* K` is injective. -/
theorem dvrToField_injective : Function.Injective D.dvrToField := by
  intro x y hxy
  rw [← D.ofCoordsDVR_coordsDVR x, ← D.ofCoordsDVR_coordsDVR y]
  congr 1
  funext i
  apply Subtype.ext
  rw [← D.coordsField_dvrToField x i, ← D.coordsField_dvrToField y i, hxy]

/-- `O = Z_(p)[U]/(f)` is an integral domain (`IsDomain`). -/
instance instIsDomainUnramDVR : IsDomain D.UnramDVR :=
  D.dvrToField_injective.isDomain D.dvrToField

lemma natCast_p_ne_zero_field : (p : D.UnramField) ≠ 0 := by
  intro h0
  have h1 : (p : ℚ) = 0 := by
    have h2 := congrArg (fun z => D.coordsField z ⟨0, D.deg_pos⟩) h0
    have hcast : (p : D.UnramField) = AdjoinRoot.of D.fRat (p : ℚ) := by simp
    have hc : D.coordsField (AdjoinRoot.of D.fRat (p : ℚ)) ⟨0, D.deg_pos⟩ = (p : ℚ) := by
      unfold coordsField
      change (AdjoinRoot.modByMonicHom D.fRat_monic (AdjoinRoot.mk D.fRat (C (p : ℚ)))).coeff 0 = (p : ℚ)
      rw [AdjoinRoot.modByMonicHom_mk]
      have hdeg : (C (p : ℚ)).degree < D.fRat.degree := by
        rw [degree_eq_natDegree D.fRat_monic.ne_zero, D.fRat_natDegree]
        exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr D.deg_pos)
      rw [(Polynomial.modByMonic_eq_self_iff D.fRat_monic).mpr hdeg]
      simp
    have h0' : D.coordsField 0 ⟨0, D.deg_pos⟩ = 0 := by simp [coordsField]
    rw [hcast, hc, h0'] at h2
    exact h2
  exact hp.out.ne_zero (by exact_mod_cast h1)

lemma natCast_p_ne_zero_dvr : (p : D.UnramDVR) ≠ 0 := by
  intro h0
  apply D.natCast_p_ne_zero_field
  have := congrArg D.dvrToField h0
  simpa using this

/-- Exact coordinatewise criterion for `p^k | x` in `O / (p^P)` (`k <= P`). -/
theorem pow_dvd_quot_iff {P k : ℕ} (hP : 1 ≤ P) (hk : k ≤ P) (x : D.UnramQuot P) :
    ((p : D.UnramQuot P) ^ k ∣ x) ↔ ∀ i : Fin D.dExt, p ^ k ∣ (D.coordsQuot P x i).val := by
  have hcast : ∀ (y : D.UnramQuot P) (i : Fin D.dExt),
      D.coordsQuot P ((p : D.UnramQuot P) ^ k * y) i =
        ((p ^ k : ℕ) : ZMod (p ^ P)) * D.coordsQuot P y i := by
    intro y i
    have hpk : (p : D.UnramQuot P) ^ k = AdjoinRoot.of (D.fModPow P) ((p ^ k : ℕ) : ZMod (p ^ P)) := by
      simp
    rw [hpk, D.coordsQuot_smul]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [hcast y i]
    have : NeZero (p ^ P) := ⟨pow_ne_zero P hp.out.ne_zero⟩
    have hmod : (p ^ k * (D.coordsQuot P y i).val) % (p ^ P) =
        (((p ^ k : ℕ) : ZMod (p ^ P)) * D.coordsQuot P y i).val := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [← hmod]
    exact (Nat.dvd_mod_iff (pow_dvd_pow p hk)).mpr (dvd_mul_right _ _)
  · intro hdiv
    let c : Fin D.dExt → ZMod (p ^ P) := fun i => ((D.coordsQuot P x i).val / p ^ k : ℕ)
    refine ⟨D.ofCoordsQuot P c, ?_⟩
    rw [← D.ofCoordsQuot_coordsQuot hP x,
      ← D.ofCoordsQuot_coordsQuot hP ((p : D.UnramQuot P) ^ k * D.ofCoordsQuot P c)]
    congr 1
    funext i
    rw [hcast, D.coordsQuot_ofCoordsQuot hP]
    simp only [c]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdiv i), ZMod.natCast_zmod_val]

/-- Exact coordinatewise criterion for `p^k | x` in `O = Z_(p)[U]/(f)`. -/
theorem pow_dvd_dvr_iff (k : ℕ) (x : D.UnramDVR) :
    ((p : D.UnramDVR) ^ k ∣ x) ↔ ∀ i : Fin D.dExt, ((p : ZLoc p) ^ k ∣ D.coordsDVR x i) := by
  have hcast : ∀ (y : D.UnramDVR) (i : Fin D.dExt),
      D.coordsDVR ((p : D.UnramDVR) ^ k * y) i = (p : ZLoc p) ^ k * D.coordsDVR y i := by
    intro y i
    have hpk : (p : D.UnramDVR) ^ k = AdjoinRoot.of D.fZLoc ((p : ZLoc p) ^ k) := by simp
    rw [hpk, D.coordsDVR_smul]
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [hcast]
    exact dvd_mul_right _ _
  · intro hdiv
    choose c hc using hdiv
    refine ⟨D.ofCoordsDVR c, ?_⟩
    rw [← D.ofCoordsDVR_coordsDVR x,
      ← D.ofCoordsDVR_coordsDVR ((p : D.UnramDVR) ^ k * D.ofCoordsDVR c)]
    congr 1
    funext i
    rw [hcast, D.coordsDVR_ofCoordsDVR, ← hc i]

/-- `p | x` in `O` iff `x` reduces to `0` in the residue field `F_{p^d}`. -/
theorem p_dvd_dvr_iff_dvrToModP_eq_zero (x : D.UnramDVR) :
    ((p : D.UnramDVR) ∣ x) ↔ D.dvrToModP x = 0 := by
  rw [show (p : D.UnramDVR) = (p : D.UnramDVR) ^ 1 by simp, D.pow_dvd_dvr_iff 1 x]
  rw [D.coordsModP_eq_zero_iff]
  refine forall_congr' (fun i => ?_)
  unfold dvrToModP
  rw [RingHom.comp_apply, D.coordsModP_reduceModP le_rfl, D.coordsQuot_dvrToQuot 1 x i]
  have hcast :
      ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) (ZLoc.toZModPow p 1 (D.coordsDVR x i)) = 0 ↔
        ZLoc.toZModPow p 1 (D.coordsDVR x i) = 0 := by
    set z : ZMod (p ^ 1) := ZLoc.toZModPow p 1 (D.coordsDVR x i)
    constructor
    · intro h
      have h1 : (z.val : ZMod p) = 0 := by
        have hz : ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p) z = (z.val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          simp
        rw [← hz]; exact h
      have hdvd : p ∣ z.val := (ZMod.natCast_eq_zero_iff z.val p).mp h1
      have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
      have hlt : z.val < p := by simpa using ZMod.val_lt z
      have hz0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]
    · intro h; rw [h, map_zero]
  rw [hcast, ZLoc.toZModPow_eq_zero_iff]

/-- Prime ideal property: `(p)` is a prime ideal of `O = Z_(p)[U]/(f)` because `O/(p) = F_{p^d}` is a field. -/
theorem p_dvd_mul_iff (x y : D.UnramDVR) :
    ((p : D.UnramDVR) ∣ x * y) ↔ ((p : D.UnramDVR) ∣ x ∨ (p : D.UnramDVR) ∣ y) := by
  rw [D.p_dvd_dvr_iff_dvrToModP_eq_zero, D.p_dvd_dvr_iff_dvrToModP_eq_zero,
    D.p_dvd_dvr_iff_dvrToModP_eq_zero, map_mul, mul_eq_zero]

/-- Exact `p`-adic valuation existence on nonzero elements of `O`. -/
lemma exists_max_p_pow_dvd {x : D.UnramDVR} (hx : x ≠ 0) :
    ∃ k : ℕ, ((p : D.UnramDVR) ^ k ∣ x) ∧ ¬ ((p : D.UnramDVR) ^ (k + 1) ∣ x) := by
  have hex_i : ∃ i : Fin D.dExt, D.coordsDVR x i ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    rw [← D.ofCoordsDVR_coordsDVR x]
    unfold ofCoordsDVR
    simp [h]
  obtain ⟨i0, hi0⟩ := hex_i
  have hnum0 : (D.coordsDVR x i0).1.num ≠ 0 := by
    intro h0
    apply hi0
    apply Subtype.ext
    exact Rat.num_eq_zero.mp h0
  let B := (D.coordsDVR x i0).1.num.natAbs
  have hB : 0 < B := Int.natAbs_pos.mpr hnum0
  have hnotB : ¬ ((p : D.UnramDVR) ^ (B + 1) ∣ x) := by
    intro hdvd
    have h1 := (D.pow_dvd_dvr_iff (B + 1) x).mp hdvd i0
    have h2 : (p : ℤ) ^ (B + 1) ∣ (D.coordsDVR x i0).1.num := (ZLoc.pow_dvd_iff p (B + 1) _).mp h1
    have h3 : p ^ (B + 1) ∣ B := Int.natCast_dvd.mp (by simpa using h2)
    have h4 : p ^ (B + 1) ≤ B := Nat.le_of_dvd hB h3
    have h5 : B + 1 < p ^ (B + 1) := Nat.lt_pow_self hp.out.one_lt
    omega
  classical
  have hex : ∃ m : ℕ, ¬ ((p : D.UnramDVR) ^ (m + 1) ∣ x) := ⟨B, hnotB⟩
  set m := Nat.find hex
  have hm_not : ¬ ((p : D.UnramDVR) ^ (m + 1) ∣ x) := Nat.find_spec hex
  have hm_dvd : ((p : D.UnramDVR) ^ m ∣ x) := by
    cases hmeq : m with
    | zero => simp
    | succ k =>
      have hlt : k < m := by omega
      by_contra h
      exact Nat.find_min hex hlt h
  exact ⟨m, hm_dvd, hm_not⟩

/-- Exact `p`-adic valuation `v_p(x)` on `O = Z_(p)[U]/(f)` (defined as `0` at `x = 0`). -/
noncomputable def valDVR (x : D.UnramDVR) : ℕ :=
  open Classical in
  if hx : x = 0 then 0 else Nat.find (D.exists_max_p_pow_dvd hx)

lemma valDVR_spec {x : D.UnramDVR} (hx : x ≠ 0) :
    ((p : D.UnramDVR) ^ (D.valDVR x) ∣ x) ∧ ¬ ((p : D.UnramDVR) ^ (D.valDVR x + 1) ∣ x) := by
  classical
  unfold valDVR
  rw [dite_eq_right hx]
  exact Nat.find_spec (D.exists_max_p_pow_dvd hx)

/-- **Multiplicativity of the `p`-adic valuation on `O = Z_(p)[U]/(f)`:**
`v_p(x * y) = v_p(x) + v_p(y)` for all nonzero `x, y : O`. -/
theorem valDVR_mul {x y : D.UnramDVR} (hx : x ≠ 0) (hy : y ≠ 0) :
    D.valDVR (x * y) = D.valDVR x + D.valDVR y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  set vx := D.valDVR x
  set vy := D.valDVR y
  obtain ⟨⟨ux, hux⟩, hnx⟩ := D.valDVR_spec hx
  obtain ⟨⟨uy, huy⟩, hny⟩ := D.valDVR_spec hy
  have hux_not : ¬ ((p : D.UnramDVR) ∣ ux) := by
    rintro ⟨w, hw⟩
    apply hnx
    refine ⟨w, ?_⟩
    calc x = (p : D.UnramDVR) ^ vx * ux := hux
      _ = (p : D.UnramDVR) ^ vx * ((p : D.UnramDVR) * w) := by rw [hw]
      _ = (p : D.UnramDVR) ^ (vx + 1) * w := by rw [pow_succ]; ring
  have huy_not : ¬ ((p : D.UnramDVR) ∣ uy) := by
    rintro ⟨w, hw⟩
    apply hny
    refine ⟨w, ?_⟩
    calc y = (p : D.UnramDVR) ^ vy * uy := huy
      _ = (p : D.UnramDVR) ^ vy * ((p : D.UnramDVR) * w) := by rw [hw]
      _ = (p : D.UnramDVR) ^ (vy + 1) * w := by rw [pow_succ]; ring
  have hprod_not : ¬ ((p : D.UnramDVR) ∣ ux * uy) := by
    intro h
    rcases (D.p_dvd_mul_iff ux uy).mp h with h1 | h2
    · exact hux_not h1
    · exact huy_not h2
  have hdvd : (p : D.UnramDVR) ^ (vx + vy) ∣ x * y := by
    refine ⟨ux * uy, ?_⟩
    calc x * y = ((p : D.UnramDVR) ^ vx * ux) * ((p : D.UnramDVR) ^ vy * uy) := by rw [← hux, ← huy]
      _ = (p : D.UnramDVR) ^ (vx + vy) * (ux * uy) := by rw [pow_add]; ring
  have hnot : ¬ ((p : D.UnramDVR) ^ (vx + vy + 1) ∣ x * y) := by
    rintro ⟨w, hw⟩
    apply hprod_not
    refine ⟨w, ?_⟩
    have hpow_ne : (p : D.UnramDVR) ^ (vx + vy) ≠ 0 := pow_ne_zero _ D.natCast_p_ne_zero_dvr
    apply mul_left_cancel₀ hpow_ne
    calc (p : D.UnramDVR) ^ (vx + vy) * (ux * uy)
        = ((p : D.UnramDVR) ^ vx * ux) * ((p : D.UnramDVR) ^ vy * uy) := by rw [pow_add]; ring
      _ = x * y := by rw [← hux, ← huy]
      _ = (p : D.UnramDVR) ^ (vx + vy + 1) * w := hw
      _ = (p : D.UnramDVR) ^ (vx + vy) * ((p : D.UnramDVR) * w) := by rw [pow_succ]; ring
  obtain ⟨hdvd_v, hnot_v⟩ := D.valDVR_spec hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : D.valDVR (x * y) + 1 ≤ vx + vy := by omega
    exact hnot_v (dvd_trans (pow_dvd_pow (p : D.UnramDVR) hle) hdvd)
  · have hle : vx + vy + 1 ≤ D.valDVR (x * y) := by omega
    exact hnot (dvd_trans (pow_dvd_pow (p : D.UnramDVR) hle) hdvd_v)

/-! ### 5. Unit Criterion and Hensel-Newton Lifting -/

/-- Newton-Hensel reciprocal refinement step `y |-> y * (2 - x * y)`. -/
def newtonStep {R : Type*} [CommRing R] (x y : R) : R :=
  y * (2 - x * y)

/-- Quadratic error squaring of `newtonStep`: `1 - x * newtonStep x y = (1 - x * y)^2`. -/
theorem one_sub_mul_newtonStep {R : Type*} [CommRing R] (x y : R) :
    1 - x * newtonStep x y = (1 - x * y) ^ 2 := by
  unfold newtonStep
  ring

/-- Iterated Newton-Hensel step doubling precision at each step. -/
def newtonIter {R : Type*} [CommRing R] (x y : R) : ℕ → R
  | 0 => y
  | n + 1 => newtonStep x (newtonIter x y n)

theorem one_sub_mul_newtonIter {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    1 - x * newtonIter x y n = (1 - x * y) ^ (2 ^ n) := by
  induction n with
  | zero => simp [newtonIter]
  | succ n ih =>
    simp only [newtonIter, one_sub_mul_newtonStep, ih, pow_succ, pow_mul]

/-- **Unit Criterion in `O / (p^P)`:** Every element whose reduction modulo `p` is nonzero
in `F_{p^d}` is a unit in `O / (p^P)`. -/
theorem isUnit_of_reduceModP_ne_zero {P : ℕ} (hP : 1 ≤ P) {x : D.UnramQuot P}
    (hx : D.reduceModP hP x ≠ 0) : IsUnit x := by
  have hsurj : Function.Surjective (D.reduceModP hP) := by
    intro z
    refine AdjoinRoot.induction_on D.fModP z (fun q => ?_)
    let qLift : (ZMod (p ^ P))[X] :=
      ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i ((q.coeff i).val : ZMod (p ^ P))
    refine ⟨AdjoinRoot.mk (D.fModPow P) qLift, ?_⟩
    rw [reduceModP_mk]
    congr 1
    ext i
    rw [coeff_map]
    simp only [qLift, finsetSum_coeff, coeff_monomial]
    by_cases hi : i < q.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj; rw [Finset.mem_range] at hj; simp [show j ≠ i by omega]
  obtain ⟨y0, hy0⟩ := hsurj (D.reduceModP hP x)⁻¹
  let e : D.UnramQuot P := 1 - x * y0
  have he0 : D.reduceModP hP e = 0 := by
    simp [e, hy0, mul_inv_cancel₀ hx]
  have he_div : (p : D.UnramQuot P) ∣ e := by
    rw [show (p : D.UnramQuot P) = (p : D.UnramQuot P) ^ 1 by simp, D.pow_dvd_quot_iff hP hP e]
    intro i
    have hci : D.coordsModP (D.reduceModP hP e) i = 0 := by rw [he0]; simp [coordsModP]
    rw [D.coordsModP_reduceModP hP e i] at hci
    have hnat : ((D.coordsQuot P e i).val : ZMod p) = 0 := by
      have hz : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (D.coordsQuot P e i) =
          ((D.coordsQuot P e i).val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (D.coordsQuot P e i)]
        simp
      rw [← hz]; exact hci
    simpa using (ZMod.natCast_eq_zero_iff _ p).mp hnat
  have he_nil : e ^ P = 0 := by
    obtain ⟨r, hr⟩ := he_div
    rw [hr, mul_pow]
    have hpP : (p : D.UnramQuot P) ^ P = 0 := by
      have h0 : ((p ^ P : ℕ) : ZMod (p ^ P)) = 0 := ZMod.natCast_self (p ^ P)
      have hof : (p : D.UnramQuot P) ^ P =
          AdjoinRoot.of (D.fModPow P) ((p ^ P : ℕ) : ZMod (p ^ P)) := by
        rw [map_natCast, Nat.cast_pow]
      rw [hof, h0, map_zero]
    rw [hpP, zero_mul]
  have h1 : x * (y0 * ∑ k ∈ Finset.range P, e ^ k) = 1 := by
    calc x * (y0 * ∑ k ∈ Finset.range P, e ^ k)
        = (∑ k ∈ Finset.range P, e ^ k) * (1 - e) := by simp only [e]; ring
      _ = 1 - e ^ P := geom_sum_mul_neg e P
      _ = 1 := by rw [he_nil, sub_zero]
  exact isUnit_iff_exists_inv.mpr ⟨y0 * ∑ k ∈ Finset.range P, e ^ k, h1⟩

/-- **Unit Criterion in `O = Z_(p)[U]/(f)`:** Every element of `O` nonzero modulo `p` is a unit
in `O`. -/
theorem isUnit_dvr_of_dvrToModP_ne_zero {x : D.UnramDVR} (hx : D.dvrToModP x ≠ 0) : IsUnit x := by
  have hx_ne : x ≠ 0 := by intro h; subst h; exact hx (map_zero _)
  have hxF_ne : D.dvrToField x ≠ 0 := fun h => hx_ne (D.dvrToField_injective (by simpa using h))
  let yF : D.UnramField := (D.dvrToField x)⁻¹
  let k : ℕ := Finset.univ.sup (fun i : Fin D.dExt => (D.coordsField yF i).den.factorization p)
  have hmem : ∀ i : Fin D.dExt, ((p : ℚ) ^ k * D.coordsField yF i) ∈ ZLoc p := by
    intro i
    change ¬ p ∣ ((p : ℚ) ^ k * D.coordsField yF i).den
    set q := D.coordsField yF i
    set v := q.den.factorization p
    have hki : v ≤ k :=
      Finset.le_sup (f := fun j : Fin D.dExt => (D.coordsField yF j).den.factorization p) (Finset.mem_univ i)
    have hpk_dvd : p ^ v ∣ q.den := Nat.ordProj_dvd q.den p
    set d0 := q.den / p ^ v
    have hd0_mul : p ^ v * d0 = q.den := Nat.mul_div_cancel' hpk_dvd
    have hd0_not : ¬ p ∣ d0 := by
      have hcp : Nat.Coprime p d0 := Nat.coprime_ordCompl hp.out q.den_nz
      exact hp.out.coprime_iff_not_dvd.mp hcp
    have hq_eq : (p : ℚ) ^ k * q =
        (((p : ℤ) ^ (k - v) * q.num : ℤ) : ℚ) / (d0 : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q, ← hd0_mul]
      have h1 : (p : ℚ) ^ k = (p : ℚ) ^ (k - v) * (p : ℚ) ^ v := by
        rw [← pow_add, Nat.sub_add_cancel hki]
      have hpp : (p : ℚ) ^ v ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [h1]
      push_cast
      field_simp [hpp]
    rw [hq_eq]
    intro hdiv
    have hdiv_d0 : (((p : ℤ) ^ (k - v) * q.num : ℤ) / (d0 : ℚ)).den ∣ d0 := by
      have h2 : (((p : ℤ) ^ (k - v) * q.num : ℤ) : ℚ) / (d0 : ℚ) =
          Rat.divInt ((p : ℤ) ^ (k - v) * q.num) d0 := by
        rw [Rat.divInt_eq_div]
        push_cast
        rfl
      rw [h2]
      exact Int.ofNat_dvd.mp (Rat.den_dvd _ d0)
    exact hd0_not (dvd_trans hdiv hdiv_d0)
  let z : D.UnramDVR := D.ofCoordsDVR (fun i => ⟨(p : ℚ) ^ k * D.coordsField yF i, hmem i⟩)
  have hzF : D.dvrToField z = (p : D.UnramField) ^ k * yF := by
    apply sub_eq_zero.mp
    rw [D.coordsField_eq_zero_iff]
    intro i
    have hsub : D.coordsField (D.dvrToField z - (p : D.UnramField) ^ k * yF) i =
        D.coordsField (D.dvrToField z) i - D.coordsField ((p : D.UnramField) ^ k * yF) i := by
      simp [coordsField, map_sub]
    rw [hsub, D.coordsField_dvrToField, D.coordsDVR_ofCoordsDVR]
    have hpk : (p : D.UnramField) ^ k = AdjoinRoot.of D.fRat ((p : ℚ) ^ k) := by
      rw [map_pow, map_natCast]
    rw [hpk, D.coordsField_smul]
    exact sub_self _
  have hxz : x * z = (p : D.UnramDVR) ^ k := by
    apply D.dvrToField_injective
    rw [map_mul, hzF, map_pow, map_natCast]
    calc D.dvrToField x * ((p : D.UnramField) ^ k * yF)
        = (p : D.UnramField) ^ k * (D.dvrToField x * (D.dvrToField x)⁻¹) := by ring
      _ = (p : D.UnramField) ^ k * 1 := by rw [mul_inv_cancel₀ hxF_ne]
      _ = (p : D.UnramField) ^ k := mul_one _
  have hpk_dvd_z : (p : D.UnramDVR) ^ k ∣ z := by
    have hnot_x : ¬ ((p : D.UnramDVR) ∣ x) := fun h =>
      hx ((D.p_dvd_dvr_iff_dvrToModP_eq_zero x).mp h)
    have hiter : ∀ m : ℕ, (p : D.UnramDVR) ^ m ∣ x * z → (p : D.UnramDVR) ^ m ∣ z := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : (p : D.UnramDVR) ^ m ∣ x * z := dvd_trans (pow_dvd_pow _ (Nat.le_succ m)) hm
        obtain ⟨z', hz'⟩ := ih hm'
        have hp_dvd : (p : D.UnramDVR) ∣ x * z' := by
          obtain ⟨w, hw⟩ := hm
          refine ⟨w, ?_⟩
          apply mul_left_cancel₀ (pow_ne_zero m D.natCast_p_ne_zero_dvr)
          calc (p : D.UnramDVR) ^ m * (x * z')
              = x * ((p : D.UnramDVR) ^ m * z') := by ring
            _ = x * z := by rw [← hz']
            _ = (p : D.UnramDVR) ^ (m + 1) * w := hw
            _ = (p : D.UnramDVR) ^ m * ((p : D.UnramDVR) * w) := by rw [pow_succ]; ring
        rcases (D.p_dvd_mul_iff x z').mp hp_dvd with h1 | ⟨w', hw'⟩
        · exact absurd h1 hnot_x
        · refine ⟨w', ?_⟩
          rw [hz', hw', pow_succ]
          ring
    exact hiter k ⟨1, by rw [hxz, mul_one]⟩
  obtain ⟨y, hy⟩ := hpk_dvd_z
  refine isUnit_iff_exists_inv.mpr ⟨y, ?_⟩
  apply D.dvrToField_injective
  have h1 := congrArg D.dvrToField hxz
  rw [hy] at h1
  simp only [map_mul, map_pow, map_natCast, map_one] at h1 ⊢
  apply mul_left_cancel₀ (pow_ne_zero k D.natCast_p_ne_zero_field)
  calc (p : D.UnramField) ^ k * (D.dvrToField x * D.dvrToField y)
      = D.dvrToField x * ((p : D.UnramField) ^ k * D.dvrToField y) := by ring
    _ = (p : D.UnramField) ^ k := h1
    _ = (p : D.UnramField) ^ k * 1 := (mul_one _).symm

/-! ### 6. Exact Quotient Division by `p^k` (`divP`) -/

/-- Exact coordinatewise division by `p^k` mapping `O / (p^P) -> O / (p^(P - k))`. -/
noncomputable def divP {P k : ℕ} (x : D.UnramQuot P) : D.UnramQuot (P - k) :=
  D.ofCoordsQuot (P - k) (fun i => (((D.coordsQuot P x i).val / p ^ k : ℕ) : ZMod (p ^ (P - k))))

/-- Exact cancellation theorem for `divP`: dividing `p^k * w` in `O / (p^P)` by `p^k`
recovers `reduceQuot w` in `O / (p^(P - k))` with zero precision loss. -/
theorem divP_mul_pow {P k : ℕ} (hk : k < P) (w : D.UnramQuot P) :
    D.divP (k := k) ((p : D.UnramQuot P) ^ k * w) = D.reduceQuot (Nat.sub_le P k) w := by
  have hPk : 1 ≤ P - k := by omega
  rw [← D.ofCoordsQuot_coordsQuot hPk (D.reduceQuot (Nat.sub_le P k) w)]
  unfold divP
  congr 1
  funext i
  rw [D.coordsQuot_reduceQuot]
  have hpk : (p : D.UnramQuot P) ^ k = AdjoinRoot.of (D.fModPow P) ((p ^ k : ℕ) : ZMod (p ^ P)) := by
    simp
  rw [hpk, D.coordsQuot_smul]
  have : NeZero (p ^ P) := ⟨pow_ne_zero P hp.out.ne_zero⟩
  have : NeZero (p ^ (P - k)) := ⟨pow_ne_zero (P - k) hp.out.ne_zero⟩
  have hpow : p ^ P = p ^ k * p ^ (P - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
  have hval : (((p ^ k : ℕ) : ZMod (p ^ P)) * D.coordsQuot P w i).val =
      (p ^ k * (D.coordsQuot P w i).val) % (p ^ k * p ^ (P - k)) := by
    rw [← hpow, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hval, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos k)]
  have hcast :
      ZMod.castHom (pow_dvd_pow p (Nat.sub_le P k)) (ZMod (p ^ (P - k))) (D.coordsQuot P w i) =
        ((D.coordsQuot P w i).val : ZMod (p ^ (P - k))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (D.coordsQuot P w i)]
    simp
  rw [hcast, ZMod.natCast_mod]

/-- Exact DVR cancellation theorem: `divP k (dvrToQuot P (p^k * x)) = dvrToQuot (P - k) x`. -/
theorem divP_dvrToQuot {P k : ℕ} (hk : k < P) (x : D.UnramDVR) :
    D.divP (k := k) (D.dvrToQuot P ((p : D.UnramDVR) ^ k * x)) = D.dvrToQuot (P - k) x := by
  rw [map_mul, map_pow, map_natCast, D.divP_mul_pow hk, D.reduceQuot_dvrToQuot]

/-! ### 7. Canonical Creation-Precision Lifting and Residue-Field Interpolation Lifts -/

/-- Canonical creation-precision lift `O / (p^P0) -> O / (p^P1)` (`P0 <= P1`) using each
coordinate's canonical integer representative in `{0, ..., p^P0 - 1}`. -/
noncomputable def canonLift {P0 P1 : ℕ} (x : D.UnramQuot P0) : D.UnramQuot P1 :=
  D.ofCoordsQuot P1 (fun i => ((D.coordsQuot P0 x i).val : ZMod (p ^ P1)))

/-- Canonical integer-coordinate lift directly into `O = Z_(p)[U]/(f)`. -/
noncomputable def canonLiftToDVR {P0 : ℕ} (x : D.UnramQuot P0) : D.UnramDVR :=
  D.ofCoordsDVR (fun i => ((D.coordsQuot P0 x i).val : ZLoc p))

lemma coordsQuot_canonLift {P0 P1 : ℕ} (hP1 : 1 ≤ P1) (x : D.UnramQuot P0) (i : Fin D.dExt) :
    D.coordsQuot P1 (D.canonLift (P1 := P1) x) i = ((D.coordsQuot P0 x i).val : ZMod (p ^ P1)) :=
  D.coordsQuot_ofCoordsQuot hP1 _ i

/-- `canonLift` is a right inverse (section) of `reduceQuot`. -/
theorem reduceQuot_canonLift {P0 P1 : ℕ} (hP0 : 1 ≤ P0) (h : P0 ≤ P1) (x : D.UnramQuot P0) :
    D.reduceQuot h (D.canonLift (P1 := P1) x) = x := by
  have hP1 : 1 ≤ P1 := le_trans hP0 h
  conv_lhs => rw [← D.ofCoordsQuot_coordsQuot hP0 (D.reduceQuot h (D.canonLift x))]
  conv_rhs => rw [← D.ofCoordsQuot_coordsQuot hP0 x]
  congr 1
  funext i
  rw [D.coordsQuot_reduceQuot, D.coordsQuot_canonLift hP1, map_natCast, ZMod.natCast_zmod_val]

/-- **Creation-Precision Persistence Theorem (`canonLift_comp`):**
If `P0 <= P1 <= P2`, lifting canonically from `P0` to `P1` and then from `P1` to `P2` produces
the EXACT same element as lifting directly from `P0` to `P2` (OpenAI [378] Section D.4.1). -/
theorem canonLift_comp {P0 P1 P2 : ℕ} (hP0 : 1 ≤ P0) (h01 : P0 ≤ P1) (x : D.UnramQuot P0) :
    D.canonLift (P1 := P2) (D.canonLift (P1 := P1) x) = D.canonLift (P1 := P2) x := by
  have hP1 : 1 ≤ P1 := le_trans hP0 h01
  have : NeZero (p ^ P0) := ⟨pow_ne_zero P0 hp.out.ne_zero⟩
  have : NeZero (p ^ P1) := ⟨pow_ne_zero P1 hp.out.ne_zero⟩
  unfold canonLift
  congr 1
  funext i
  rw [D.coordsQuot_ofCoordsQuot hP1]
  have hlt : (D.coordsQuot P0 x i).val < p ^ P1 :=
    lt_of_lt_of_le (ZMod.val_lt _) (Nat.pow_le_pow_right hp.out.pos h01)
  rw [ZMod.val_natCast_of_lt hlt]

/-- `canonLiftToDVR` reduces to `canonLift` at EVERY higher precision `P1 >= P0`. -/
theorem dvrToQuot_canonLiftToDVR {P0 P1 : ℕ} (hP1 : 1 ≤ P1) (x : D.UnramQuot P0) :
    D.dvrToQuot P1 (D.canonLiftToDVR x) = D.canonLift (P1 := P1) x := by
  rw [← D.ofCoordsQuot_coordsQuot hP1 (D.dvrToQuot P1 (D.canonLiftToDVR x))]
  unfold canonLift canonLiftToDVR
  congr 1
  funext i
  rw [D.coordsQuot_dvrToQuot, D.coordsDVR_ofCoordsDVR, map_natCast]

/-- Canonical lifts of the `p^(d_ext)` residue-field elements into `O / (p^P)` with coordinates
in `{0, ..., p - 1}`. -/
noncomputable def residueLifts (P : ℕ) (v : Fin D.dExt → Fin p) : D.UnramQuot P :=
  D.ofCoordsQuot P (fun i => ((v i).val : ZMod (p ^ P)))

/-- Pairwise differences of distinct `residueLifts` are units in `O / (p^P)` (enabling unit-only
Lagrange interpolation over `O / (p^P)`). -/
theorem residueLifts_sub_isUnit {P : ℕ} (hP : 1 ≤ P) {v w : Fin D.dExt → Fin p} (hvw : v ≠ w) :
    IsUnit (D.residueLifts P v - D.residueLifts P w) := by
  apply D.isUnit_of_reduceModP_ne_zero hP
  intro h0
  apply hvw
  funext i
  have hci : D.coordsModP (D.reduceModP hP (D.residueLifts P v - D.residueLifts P w)) i = 0 := by
    rw [h0]; simp [coordsModP]
  rw [D.coordsModP_reduceModP hP] at hci
  have hsub : D.coordsQuot P (D.residueLifts P v - D.residueLifts P w) i =
      D.coordsQuot P (D.residueLifts P v) i - D.coordsQuot P (D.residueLifts P w) i := by
    simp [coordsQuot, map_sub]
  rw [hsub] at hci
  simp only [residueLifts] at hci
  rw [D.coordsQuot_ofCoordsQuot hP, D.coordsQuot_ofCoordsQuot hP,
    map_sub, map_natCast, map_natCast, sub_eq_zero] at hci
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hval := congrArg ZMod.val hci
  rw [ZMod.val_natCast_of_lt (v i).isLt, ZMod.val_natCast_of_lt (w i).isLt] at hval
  exact Fin.ext hval

end UnramData

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

private example : ∃ D : UnramData 2, D.dExt = 2 := by
  obtain ⟨f, hmonic, hdeg, hirred, _⟩ := exists_monic_int_irreducible_mod_p 2 (by norm_num : 1 ≤ 2)
  exact ⟨⟨f, hmonic, by omega, hirred⟩, hdeg⟩

end SubexpFactoring.UnramifiedRing
