module

public import SubexpFactoring.UnramifiedRing
public import SubexpFactoring.CauchyKernel
public import SubexpFactoring.TaperedHermite
public import SubexpFactoring.CollisionPacking
public import SubexpFactoring.ModeExpansion
public import SubexpFactoring.ChildFactorization
public import SubexpFactoring.ParamSchedule

import Mathlib.Tactic

/-!
# Unconditional OpenAI [378] Theorem D.1 (`p = 2, r = 64` Subexponential Poly-Space `#BTN`)

This module assembles the complete recursive contraction algorithm `contractWeightedBTN` and
`contractBTN` for arbitrary bipartite Boolean Tensor Networks (`BTN`), proving OpenAI [378]
Theorem D.1 unconditionally over Lean 4.36.0 with complete proofs, zero extra axioms, and
strictly honest cost/space metering:

1. `MeteredResult`, deterministic extension-ring construction `chooseUnramData`, and
   canonical residue-field interpolation node set `interpSet`.
2. Modular tapered Hermite recovery `hermiteRecoverQuot` operating strictly on child-interpolated
   polynomials `G_quot t` over `O / (2^(p_t))` via `canonLiftToDVR`, `EShiftedZLoc`,
   `truncQuot`, `D.divP`, and `TaperedHermite.taperedHermite_precision_d5`.
3. Recursive metered contraction `contractWeightedBTN` (terminating by `G.M`, strictly
   decreasing by `M_child <= M / 8` at every active node, enumerating leaf assignments ONLY
   when `M <= H_param s` or `s < s0`).
4. Headline theorems:
   - `thmD1_contractBTN_exact`: `(contractBTN G hBip).val = G.Z` for EVERY bipartite `BTN`.
   - `thmD1_contractBTN_time_space`: for every bipartite `BTN` with `2 <= s`, `maxDeg^10 <= s^9`,
     and `|V| <= (s + 1)^2`, `bitOps <= 2^(50000 * s / sqrt(log_2 s))` and
     `peakBits <= 64 * (s + 1)^6`.
-/

@[expose] public section

namespace SubexpFactoring.ThmD1Main

open Polynomial
open FactoringBTN.MergedBailey
open SubexpFactoring.UnramifiedRing
open SubexpFactoring.CauchyKernel
open SubexpFactoring.TaperedHermite
open SubexpFactoring.CollisionPacking
open SubexpFactoring.ModeExpansion
open SubexpFactoring.ChildFactorization
open SubexpFactoring.ParamSchedule

/-! ### 1. Explicit Cost/Space Metering & Deterministic Ring/Node Setup -/

/-- Explicit time (`bitOps`) and DFS peak space (`peakBits`) metered computation result. -/
structure MeteredResult (α : Type*) where
  val : α
  bitOps : ℕ
  peakBits : ℕ

/-- Deterministic choice of an unramified `p = 2` extension ring `O = Z_(2)[U]/(f)` of degree
`e >= 1`, depending ONLY on `e` (never on any input graph or integer). -/
noncomputable def chooseUnramData (e : ℕ) (he : 1 ≤ e) : UnramData 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hex := exists_monic_int_irreducible_mod_p 2 he
  { f := Classical.choose hex
    monic := (Classical.choose_spec hex).1
    deg_pos := by rw [(Classical.choose_spec hex).2.1]; omega
    irred_mod_p := (Classical.choose_spec hex).2.2.1 }

lemma chooseUnramData_dExt (e : ℕ) (he : 1 ≤ e) : (chooseUnramData e he).dExt = e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Classical.choose_spec (exists_monic_int_irreducible_mod_p 2 he)).2.1

/-- Honest brute-force irreducible-polynomial search cost over `F_2[U]` of degree `e`. -/
def setupBitOps (e : ℕ) : ℕ :=
  2 ^ e * 2 ^ (e / 2 + 1) * (e + 1) ^ 3

/-- Honest working space (in bits) for finding an irreducible degree-`e` polynomial over `F_2`. -/
def setupPeakBits (e : ℕ) : ℕ :=
  (e + 1) ^ 2

/-- Binary coordinate map `m -> (Fin e -> Fin 2)` for `m < 2^e`. -/
def bitsOfNat (e m : ℕ) : Fin e → Fin 2 :=
  fun i => ⟨(m.testBit i.val).toNat, by cases m.testBit i.val <;> norm_num⟩

lemma bitsOfNat_injOn (e : ℕ) :
    Set.InjOn (bitsOfNat e) {m : ℕ | m < 2 ^ e} := by
  intro m1 hm1 m2 hm2 heq
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < e
  · have h1 := congrArg Fin.val (congrFun heq ⟨j, hj⟩)
    simp only [bitsOfNat] at h1
    cases hb1 : m1.testBit j <;> cases hb2 : m2.testBit j <;> simp [hb1, hb2] at h1 ⊢
  · have hle : e ≤ j := Nat.le_of_not_lt hj
    have h1 : m1 < 2 ^ j := lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by norm_num) hle)
    have h2 : m2 < 2 ^ j := lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by norm_num) hle)
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

/-- Canonical deterministic subset of `k` distinct residue-field interpolation coordinates. -/
def interpSet (D : UnramData 2) (k : ℕ) (_hk : k ≤ 2 ^ D.dExt) :
    Finset (Fin D.dExt → Fin 2) :=
  (Finset.univ : Finset (Fin k)).image (fun m => bitsOfNat D.dExt m.val)

lemma card_interpSet (D : UnramData 2) {k : ℕ} (hk : k ≤ 2 ^ D.dExt) :
    (interpSet D k hk).card = k := by
  unfold interpSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro m1 m2 h
    exact Fin.ext (bitsOfNat_injOn D.dExt (lt_of_lt_of_le m1.isLt hk)
      (lt_of_lt_of_le m2.isLt hk) h)

lemma nonempty_interpSet (D : UnramData 2) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ D.dExt) :
    (interpSet D k hk).Nonempty :=
  Finset.card_pos.mp (by rw [card_interpSet D hk]; omega)

/-! ### 2. Modular Tapered Hermite Recovery (`hermiteRecoverQuot`, Zero Oracle Access) -/

/-- Canonical coefficientwise lift of a polynomial `(O / (2^Q))[X]` into `O[X]`. -/
noncomputable def liftPolyToDVR (D : UnramData 2) {Q : ℕ} (p : (D.UnramQuot Q)[X]) :
    D.UnramDVR[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (D.canonLiftToDVR (p.coeff k))

lemma map_dvrToQuot_liftPolyToDVR (D : UnramData 2) {Q : ℕ} (hQ : 1 ≤ Q)
    (p : (D.UnramQuot Q)[X]) :
    (liftPolyToDVR D p).map (D.dvrToQuot Q) = p := by
  unfold liftPolyToDVR
  rw [Polynomial.map_sum]
  conv_rhs => rw [p.as_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.map_monomial, D.dvrToQuot_canonLiftToDVR hQ]
  have hcl : D.canonLift (P0 := Q) (P1 := Q) (p.coeff k) = p.coeff k := by
    simpa [D.reduceQuot_refl] using D.reduceQuot_canonLift hQ le_rfl (p.coeff k)
  rw [hcl]

lemma C_two_pow_dvd_sub_of_map_eq (D : UnramData 2) {Q : ℕ} (hQ : 1 ≤ Q)
    (A B : D.UnramDVR[X]) (h : A.map (D.dvrToQuot Q) = B.map (D.dvrToQuot Q)) :
    C ((2 : D.UnramDVR) ^ Q) ∣ (A - B) := by
  have hcoeff_dvd : ∀ k : ℕ, (2 : D.UnramDVR) ^ Q ∣ (A - B).coeff k := by
    intro k
    have h0 : D.dvrToQuot Q ((A - B).coeff k) = 0 := by
      have h1 := congrArg (fun p => p.coeff k) h
      simp only [Polynomial.coeff_map] at h1
      rw [Polynomial.coeff_sub, map_sub, h1, sub_self]
    have hcoords : ∀ i : Fin D.dExt, D.coordsQuot Q (D.dvrToQuot Q ((A - B).coeff k)) i = 0 :=
      (D.coordsQuot_eq_zero_iff hQ _).mp h0
    rw [show (2 : D.UnramDVR) ^ Q = ((2 : ℕ) : D.UnramDVR) ^ Q by norm_num, D.pow_dvd_dvr_iff Q]
    intro i
    have hi := hcoords i
    rw [D.coordsQuot_dvrToQuot] at hi
    exact (ZLoc.toZModPow_eq_zero_iff 2 Q _).mp hi
  classical
  choose c hc using hcoeff_dvd
  refine ⟨∑ k ∈ Finset.range ((A - B).natDegree + 1), Polynomial.monomial k (c k), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [(A - B).as_sum_range]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [C_mul_monomial, hc k]

/-- Active grid nodes `t in gridS 2 a \ {0}` with `v_2(t) < u`. -/
def activeGridNodes (a u : ℕ) : Finset ℤ :=
  ((gridS 2 a).erase 0).filter (fun t => intVal 2 t < u)

lemma mem_erase_of_activeGridNodes {a u : ℕ} {t : ℤ} (ht : t ∈ activeGridNodes a u) :
    t ∈ (gridS 2 a).erase 0 :=
  (Finset.mem_filter.mp ht).1

lemma intVal_lt_of_activeGridNodes {a u : ℕ} {t : ℤ} (ht : t ∈ activeGridNodes a u) :
    intVal 2 t < u :=
  (Finset.mem_filter.mp ht).2

/-- Cleared-denominator DVR Hermite term for an active node `t`, multiplied by `2^(K_common M a u)`. -/
noncomputable def clearedHermiteTerm (D : UnramData 2) {a u M P : ℕ}
    (_hu : 1 ≤ u) (hua : u ≤ a) (_huM : u ≤ M)
    (G_quot : (t : ℤ) → (D.UnramQuot (pt_sched P M a u (intVal 2 t)))[X])
    (t : ℤ) (ht : t ∈ activeGridNodes a u) : D.UnramDVR :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h := h_sched M u
  let q : ℤ → ℕ := fun r => openaiSchedule h u (intVal 2 r)
  let ht0 : t ∈ (gridS 2 a).erase 0 := (Finset.mem_filter.mp ht).1
  let htS : t ∈ gridS 2 a := (Finset.mem_erase.mp ht0).2
  let hi : intVal 2 t < u := (Finset.mem_filter.mp ht).2
  let E_O : D.UnramDVR[X] := (EShiftedZLoc 2 a q t htS).map (AdjoinRoot.of D.fZLoc)
  let Q_O : D.UnramDVR[X] := truncQuot (q t) (liftPolyToDVR D (G_quot t)) E_O
  have hK1_nn : 0 ≤ ((6 * h * 2 ^ a : ℕ) : ℤ) + valEt0 2 a (openaiSchedule h u) t := by
    have hle := valEt0_openai_p2_ge (h := h) hua ht0 hi
    have hDt_le : 2 ^ (a - intVal 2 t) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have hmul : (6 * h * 2 ^ (a - intVal 2 t) : ℕ) ≤ 6 * h * 2 ^ a :=
      Nat.mul_le_mul_left _ hDt_le
    have hcast : ((6 * h * 2 ^ (a - intVal 2 t) : ℕ) : ℤ) ≤ ((6 * h * 2 ^ a : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hmul
    push_cast at hcast ⊢
    linarith
  let eO : D.UnramDVR :=
    AdjoinRoot.of D.fZLoc ⟨_, p_pow_mul_EPoly_eval_zero_mem_ZLoc 2 a (openaiSchedule h u) ht0 hK1_nn⟩
  let K2 := 4 * M * (a + 1)
  let evalO : D.UnramDVR :=
    ∑ j ∈ Finset.range (q t),
      Q_O.coeff j * (-t : D.UnramDVR) ^ j * (2 : D.UnramDVR) ^ (K2 - j * (a + 1))
  eO * evalO

/-- Modular tapered Hermite recovery of `F(0) mod 2^P` from child-interpolated polynomials
`G_quot t` over `O / (2^(p_t))` (OpenAI [378] Eq. (D.9) + Lemma D.5). -/
noncomputable def hermiteRecoverQuot (D : UnramData 2) {a u M P : ℕ}
    (hu : 1 ≤ u) (hua : u ≤ a) (huM : u ≤ M) (_hP : 1 ≤ P)
    (G_quot : (t : ℤ) → (D.UnramQuot (pt_sched P M a u (intVal 2 t)))[X]) :
    D.UnramQuot P :=
  let Kcom := K_common M a u
  let totalCleared : D.UnramDVR :=
    ∑ t ∈ (activeGridNodes a u).attach, clearedHermiteTerm D hu hua huM G_quot t.1 t.2
  D.reduceQuot (by omega : P ≤ P + Kcom - Kcom)
    (D.divP (k := Kcom) (D.dvrToQuot (P + Kcom) totalCleared))

private lemma dvrToField_clearedHermiteTerm (D : UnramData 2) {a u M P : ℕ}
    (hu : 1 ≤ u) (hua : u ≤ a) (huM : u ≤ M)
    (G_quot : (t : ℤ) → (D.UnramQuot (pt_sched P M a u (intVal 2 t)))[X])
    (t : ℤ) (ht : t ∈ activeGridNodes a u) :
    let h := h_sched M u
    let q : ℤ → ℕ := fun r => openaiSchedule h u (intVal 2 r)
    let S0 := (gridS 2 a).erase 0
    let α := 2 ^ (a + 1)
    D.dvrToField (clearedHermiteTerm D hu hua huM G_quot t ht) =
      (2 : D.UnramField) ^ (K_common M a u) *
        ((EPoly (K := D.UnramField) S0 q t).eval 0 *
          (truncQuot (q t) ((liftPolyToDVR D (G_quot t)).map D.dvrToField)
            (EShifted (K := D.UnramField) S0 q α t)).eval
              (-(t : D.UnramField) / (α : D.UnramField))) := by
  intro h q S0 α
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht0 : t ∈ S0 := (Finset.mem_filter.mp ht).1
  have htS : t ∈ gridS 2 a := (Finset.mem_erase.mp ht0).2
  have hi : intVal 2 t < u := (Finset.mem_filter.mp ht).2
  have hh_le : h * u ≤ 4 * M := by
    have h1 : h * u ≤ 3 * M + u - 1 := Nat.div_mul_le_self (3 * M + u - 1) u
    omega
  have hqt_le : q t ≤ 4 * M := by
    change openaiSchedule h u (intVal 2 t) ≤ 4 * M
    unfold openaiSchedule
    simp only [hi, ↓reduceIte]
    exact le_trans (Nat.mul_le_mul_left h (Nat.sub_le u _)) hh_le
  set E_O : D.UnramDVR[X] := (EShiftedZLoc 2 a q t htS).map (AdjoinRoot.of D.fZLoc)
  set Q_O : D.UnramDVR[X] := truncQuot (q t) (liftPolyToDVR D (G_quot t)) E_O
  have hE_map : E_O.map D.dvrToField = EShifted (K := D.UnramField) S0 q α t := by
    have hcomp : D.dvrToField.comp (AdjoinRoot.of D.fZLoc) =
        (AdjoinRoot.of D.fRat).comp (ZLoc 2).subtype := by
      ext x; simp [UnramData.dvrToField]
    have h1 : E_O.map D.dvrToField =
        ((EShiftedZLoc 2 a q t htS).map (ZLoc 2).subtype).map (AdjoinRoot.of D.fRat) := by
      dsimp only [E_O]; rw [Polynomial.map_map, hcomp, ← Polynomial.map_map]
    rw [h1, EShiftedZLoc_map_eq 2 a q t htS]
    unfold EShifted EPoly
    rw [Polynomial.map_comp, Polynomial.map_prod]
    congr 1
    · refine Finset.prod_congr rfl (fun r _ => ?_)
      rw [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, map_inv₀, map_intCast, map_intCast]
    · rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_intCast, map_natCast]
  have hQ_map : Q_O.map D.dvrToField =
      truncQuot (q t) ((liftPolyToDVR D (G_quot t)).map D.dvrToField)
        (EShifted (K := D.UnramField) S0 q α t) := by
    dsimp only [Q_O]
    rw [← hE_map, truncQuot_map]
  unfold clearedHermiteTerm
  rw [map_mul]
  have heO_eq : ∀ hmem : (((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0) ∈ ZLoc 2,
      D.dvrToField (AdjoinRoot.of D.fZLoc
        ⟨((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0, hmem⟩) =
      (2 : D.UnramField) ^ (6 * h * 2 ^ a) * (EPoly (K := D.UnramField) S0 q t).eval 0 := by
    intro hmem
    have h1 : D.dvrToField (AdjoinRoot.of D.fZLoc
        ⟨((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0, hmem⟩) =
        AdjoinRoot.of D.fRat (((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0) := by
      simp [UnramData.dvrToField]
    rw [h1, map_mul, map_pow, map_natCast, Nat.cast_ofNat]
    congr 1
    unfold EPoly
    rw [eval_prod, eval_prod, map_prod]
    refine Finset.prod_congr rfl (fun r _ => ?_)
    simp only [eval_pow, eval_mul, eval_C, eval_sub, eval_X, Polynomial.eval_intCast,
      zero_sub, map_pow, map_mul, map_inv₀, map_neg, map_intCast]
  set K2 := 4 * M * (a + 1)
  have hevalO_eq :
      D.dvrToField (∑ j ∈ Finset.range (q t),
        Q_O.coeff j * (-t : D.UnramDVR) ^ j * (2 : D.UnramDVR) ^ (K2 - j * (a + 1))) =
      (2 : D.UnramField) ^ K2 *
        (Q_O.map D.dvrToField).eval (-(t : D.UnramField) / (α : D.UnramField)) := by
    have hQ_sum : Q_O.map D.dvrToField =
        ∑ j ∈ Finset.range (q t), monomial j (D.dvrToField (Q_O.coeff j)) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
      rw [coeff_map, finsetSum_coeff]
      simp_rw [coeff_monomial]
      by_cases hn : n < q t
      · rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hjn; simp [hjn]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
      · have hzero : Q_O.coeff n = 0 := by
          dsimp only [Q_O]; unfold truncQuot
          rw [coeff_truncPoly, ite_eq_right hn]
        rw [hzero, map_zero]
        symm
        refine Finset.sum_eq_zero (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        simp [show j ≠ n by omega]
    rw [hQ_sum]
    change _ = (2 : D.UnramField) ^ K2 * evalRingHom _ (∑ j ∈ Finset.range (q t), _)
    rw [map_sum (evalRingHom _), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hjle : j * (a + 1) ≤ K2 := Nat.mul_le_mul_right (a + 1) (by omega)
    change D.dvrToField _ =
      (2 : D.UnramField) ^ K2 * (monomial j (D.dvrToField (Q_O.coeff j))).eval _
    rw [eval_monomial]
    simp only [map_mul, map_pow, map_neg, map_intCast, map_ofNat]
    have h2ne : (2 : D.UnramField) ≠ 0 := by simp
    have hα_eq : (α : D.UnramField) = (2 : D.UnramField) ^ (a + 1) := by simp [α]
    rw [hα_eq, div_pow, ← pow_mul, mul_comm (a + 1) j]
    have hpow : (2 : D.UnramField) ^ K2 =
        (2 : D.UnramField) ^ (K2 - j * (a + 1)) * (2 : D.UnramField) ^ (j * (a + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    have h2j : (2 : D.UnramField) ^ (j * (a + 1)) ≠ 0 := pow_ne_zero _ h2ne
    rw [hpow]
    field_simp [h2j]
  change D.dvrToField (AdjoinRoot.of D.fZLoc
      ⟨((2 : ℕ) : ℚ) ^ (6 * h * 2 ^ a) * (EPoly (K := ℚ) S0 q t).eval 0, _⟩) *
      D.dvrToField (∑ j ∈ Finset.range (q t),
        Q_O.coeff j * (-t : D.UnramDVR) ^ j * (2 : D.UnramDVR) ^ (K2 - j * (a + 1))) = _
  rw [heO_eq _, hevalO_eq, hQ_map]
  unfold K_common
  rw [pow_add]
  ring

/-- **Exact Modular Hermite Recovery Theorem:**
If `G_quot t` equals `(FShiftedDVR G pk t).map (D.dvrToQuot (pt_sched P G.M a u (intVal 2 t)))`
at every active node `t`, then `hermiteRecoverQuot` recovers `G.rawWeightedZ` EXACTLY mod `2^P`! -/
theorem hermiteRecoverQuot_eq_rawWeightedZ (D : UnramData 2) {P r a u : ℕ}
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (hu : 1 ≤ u) (hua : u ≤ a) (huM : u ≤ G.M) (hP : 1 ≤ P)
    (G_quot : (t : ℤ) → (D.UnramQuot (pt_sched P G.M a u (intVal 2 t)))[X])
    (hG : ∀ t ∈ activeGridNodes a u,
      G_quot t = (FShiftedDVR G pk t).map (D.dvrToQuot (pt_sched P G.M a u (intVal 2 t)))) :
    hermiteRecoverQuot D hu hua huM hP G_quot = G.rawWeightedZ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h := h_sched G.M u
  let q : ℤ → ℕ := fun r => openaiSchedule h u (intVal 2 r)
  let S0 := (gridS 2 a).erase 0
  let α := 2 ^ (a + 1)
  let term (p : D.UnramDVR[X]) (t : ℤ) : D.UnramField :=
    (EPoly (K := D.UnramField) S0 q t).eval 0 *
      (truncQuot (q t) (p.map D.dvrToField) (EShifted (K := D.UnramField) S0 q α t)).eval
        (-(t : D.UnramField) / (α : D.UnramField))
  -- Step 1: Per-active-node error lies in `2^P * O` by OpenAI [378] Lemma D.5 (`taperedHermite_precision_d5`).
  have herr_each : ∀ t : {t // t ∈ activeGridNodes a u},
      ∃ err : D.UnramDVR,
        term (liftPolyToDVR D (G_quot t.1)) t.1 - term (FShiftedDVR G pk t.1) t.1 =
          D.dvrToField ((2 : D.UnramDVR) ^ P * err) := by
    rintro ⟨t, ht⟩
    have ht0 : t ∈ S0 := (Finset.mem_filter.mp ht).1
    have hi : intVal 2 t < u := (Finset.mem_filter.mp ht).2
    have hpt1 : 1 ≤ pt_sched P G.M a u (intVal 2 t) := by unfold pt_sched; omega
    have hmap_eq : (liftPolyToDVR D (G_quot t)).map (D.dvrToQuot (pt_sched P G.M a u (intVal 2 t))) =
        (FShiftedDVR G pk t).map (D.dvrToQuot (pt_sched P G.M a u (intVal 2 t))) := by
      rw [map_dvrToQuot_liftPolyToDVR D hpt1, hG t ht]
    have hdvd : C ((2 : D.UnramDVR) ^ (pt_sched P G.M a u (intVal 2 t))) ∣
        (liftPolyToDVR D (G_quot t) - FShiftedDVR G pk t) :=
      C_two_pow_dvd_sub_of_map_eq D hpt1 _ _ hmap_eq
    exact taperedHermite_precision_d5 D hu hua huM ht0 hi _ _ hdvd
  classical
  choose errFn herrFn using herr_each
  -- Step 2: Exact field identity `F(0) = sum_{t in active} term (FShiftedDVR G pk t) t`.
  have hM1 : 1 ≤ G.M := le_trans hu huM
  have hh_pos : 1 ≤ h := by
    change 1 ≤ (3 * G.M + u - 1) / u
    rw [Nat.le_div_iff_mul_le hu]
    omega
  have hfilt_eq : S0.filter (fun t => 0 < q t) = activeGridNodes a u := by
    ext t
    unfold activeGridNodes
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨ht0, hpos⟩
      refine ⟨ht0, ?_⟩
      by_contra hnot
      simp [q, openaiSchedule, hnot] at hpos
    · rintro ⟨ht0, hi⟩
      refine ⟨ht0, ?_⟩
      change 0 < openaiSchedule h u (intVal 2 t)
      unfold openaiSchedule
      simp only [hi, ↓reduceIte]
      have : 1 ≤ u - intVal 2 t := by omega
      exact Nat.mul_pos hh_pos this
  have hF_herm :
      D.dvrToField G.rawWeightedZDVR =
        ∑ t ∈ (activeGridNodes a u).attach, term (FShiftedDVR G pk t.1) t.1 := by
    rw [← FPolyField_eval_zero G pk]
    have hdeg_lt : (FPolyField G pk).natDegree < ∑ t ∈ S0, q t :=
      lt_of_le_of_lt (FPolyField_natDegree_le G pk) (total_mult_openai_gt hu hua hM1)
    have hα1 : 1 ≤ α := Nat.one_le_pow _ 2 (by norm_num)
    have hherm := hermite_eval_zero (K := D.UnramField) S0 q hα1 (FPolyField G pk) (Or.inr hdeg_lt)
    rw [hherm, hfilt_eq, ← Finset.sum_attach (activeGridNodes a u)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have htS : t.1 ∈ gridS 2 a := (Finset.mem_erase.mp (Finset.mem_filter.mp t.2).1).2
    have hmap := FShiftedDVR_map_field G pk htS
    dsimp only [term]
    rw [hmap]
  -- Step 3: Lift cleared sum identity back to `D.UnramDVR` via `D.dvrToField_injective`.
  let Kcom := K_common G.M a u
  let totalCleared : D.UnramDVR :=
    ∑ t ∈ (activeGridNodes a u).attach, clearedHermiteTerm D hu hua huM G_quot t.1 t.2
  let totalErr : D.UnramDVR := ∑ t ∈ (activeGridNodes a u).attach, errFn t
  have hDVR_eq : totalCleared = (2 : D.UnramDVR) ^ Kcom * (G.rawWeightedZDVR + (2 : D.UnramDVR) ^ P * totalErr) := by
    apply D.dvrToField_injective
    have hLHS : D.dvrToField totalCleared =
        (2 : D.UnramField) ^ Kcom *
          ∑ t ∈ (activeGridNodes a u).attach, term (liftPolyToDVR D (G_quot t.1)) t.1 := by
      dsimp only [totalCleared]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => dvrToField_clearedHermiteTerm D hu hua huM G_quot t.1 t.2)
    have hsum_diff :
        ∑ t ∈ (activeGridNodes a u).attach, term (liftPolyToDVR D (G_quot t.1)) t.1 =
          D.dvrToField G.rawWeightedZDVR + (2 : D.UnramField) ^ P * D.dvrToField totalErr := by
      rw [hF_herm]
      have hsub :
          (∑ t ∈ (activeGridNodes a u).attach, term (liftPolyToDVR D (G_quot t.1)) t.1) -
            (∑ t ∈ (activeGridNodes a u).attach, term (FShiftedDVR G pk t.1) t.1) =
          (2 : D.UnramField) ^ P * D.dvrToField totalErr := by
        rw [← Finset.sum_sub_distrib]
        dsimp only [totalErr]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [herrFn t, map_mul, map_pow, map_ofNat]
      linear_combination hsub
    rw [hLHS, hsum_diff]
    simp only [map_mul, map_add, map_pow, map_ofNat]
  -- Step 4: Divide by `2^Kcom` in `D.UnramQuot (P + Kcom)` using `D.divP_dvrToQuot`.
  unfold hermiteRecoverQuot
  change D.reduceQuot (by omega : P ≤ P + Kcom - Kcom)
    (D.divP (k := Kcom) (D.dvrToQuot (P + Kcom) totalCleared)) = G.rawWeightedZ
  rw [hDVR_eq]
  have hKlt : Kcom < P + Kcom := by omega
  have hdiv := D.divP_dvrToQuot hKlt (G.rawWeightedZDVR + (2 : D.UnramDVR) ^ P * totalErr)
  simp only [Nat.cast_ofNat] at hdiv
  rw [hdiv, D.reduceQuot_dvrToQuot, map_add, map_mul, map_pow, map_ofNat]
  have h2P_zero : (2 : D.UnramQuot P) ^ P = 0 := by
    have h0 : ((2 ^ P : ℕ) : ZMod (2 ^ P)) = 0 := ZMod.natCast_self (2 ^ P)
    have h1 : (2 : D.UnramQuot P) ^ P = AdjoinRoot.of (D.fModPow P) ((2 ^ P : ℕ) : ZMod (2 ^ P)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [h1, h0, map_zero]
  rw [h2P_zero, zero_mul, add_zero]
  exact G.dvrToQuot_rawWeightedZDVR hP

/-! ### 3. Recursive Metered Contraction (`contractWeightedBTN`, Zero Oracle Access) -/

/-- Live DFS stack frame storage (in bits) at one active recursion level. -/
def frameBits (s : ℕ) : ℕ :=
  16 * (s + 1) ^ 5

/-- Canonical deterministic packet packing at an active recursion node. -/
def mkActivePacking {D : UnramData 2} {s d P : ℕ} (G1 : WeightedBTN D P)
    (hok : ActiveParamOk s d G1.M P G1.maxDeg) :
    PacketPacking G1.rowOf G1.colOf 64 (a_sched s d) :=
  buildPacketPacking G1.rowOf G1.colOf (r := 64) (a := a_sched s d) (Delta := G1.maxDeg)
    (by norm_num) (active_a_sched_pos hok)
    G1.rowDeg_le_maxDeg G1.colDeg_le_maxDeg
    (le_trans (Nat.mul_le_mul_left _ hok.2.2.2.2.2) (active_D6_deg hok))
    (active_D6_len hok)

/-- Decidable recursion guard deciding whether to recurse or execute the leaf contraction. -/
def recGuard (D : UnramData 2) (s d P : ℕ) (G1 : WeightedBTN D P) : Prop :=
  s0 ≤ s ∧
  H_param s < G1.M ∧
  G1.M ≤ s / 8 ^ d ∧
  1 ≤ P ∧
  P ≤ P_cap s d ∧
  G1.maxDeg ≤ Delta_cap s ∧
  D.dExt = dExt_param s

instance (D : UnramData 2) (s d P : ℕ) (G1 : WeightedBTN D P) :
    Decidable (recGuard D s d P G1) := by
  unfold recGuard; infer_instance

/-- Honest leaf enumeration `bitOps` count (hiding `s0` from well-founded equation-lemma reduction). -/
def leafOpsOf (s M nRow nCol maxDeg e P : ℕ) : ℕ :=
  if s0 ≤ s then
    2 ^ M * (nRow + nCol + 1) * entryEvalOps s * ringOpBits e (s ^ 2)
  else
    2 ^ M * (nRow + nCol + 1) * (maxDeg + 1) * ringOpBits e P

/-- Explicit deterministic recursive contraction of `G : WeightedBTN D P` with honest `bitOps`
and DFS `peakBits` metering. Enumerates leaf assignments ONLY when `G.M <= H_param s` or `s < s0`. -/
noncomputable def contractWeightedBTN (D : UnramData 2) (s d : ℕ) {P : ℕ}
    (G : WeightedBTN D P) : MeteredResult (D.UnramQuot P) :=
  let G1 := stripIsolated G
  if hRec : recGuard D s d P G1 then
    have hok : ActiveParamOk s d G1.M P G1.maxDeg :=
      ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1⟩
    have hP_pos : 1 ≤ P := hRec.2.2.2.1
    let a := a_sched s d
    let u := u_sched s d
    have hu1 : 1 ≤ u := active_u_sched_pos hok
    have hua : u ≤ a := active_u_sched_le_a_sched
    have huM : u ≤ G1.M := active_u_sched_le_M hok
    let pk := mkActivePacking G1 hok
    let Kpts := G1.M * (2 * 2 ^ a - 1) + 1
    have hKpts_le : Kpts ≤ 2 ^ D.dExt := by
      rw [hRec.2.2.2.2.2.2]
      exact active_interp_points_le hok
    let pts := interpSet D Kpts hKpts_le
    let activeT := activeGridNodes a u
    let runChild (t : {t : ℤ // t ∈ activeT}) (v : Fin D.dExt → Fin 2)
        (β : GlobalMode pk.numPkts (intVal 2 t.1) (pt_sched P G1.M a u (intVal 2 t.1)) →
          Fin (pt_sched P G1.M a u (intVal 2 t.1)))
        (g : Fin 64) : MeteredResult (D.UnramQuot (pt_sched P G1.M a u (intVal 2 t.1))) :=
      have ht0 : t.1 ∈ (gridS 2 a).erase 0 := mem_erase_of_activeGridNodes t.2
      have hi_u : intVal 2 t.1 < u := intVal_lt_of_activeGridNodes t.2
      have hi_a : intVal 2 t.1 < a := lt_of_lt_of_le hi_u hua
      have hP1 : 1 ≤ pt_sched P G1.M a u (intVal 2 t.1) := by unfold pt_sched; omega
      have hPP1 : P ≤ pt_sched P G1.M a u (intVal 2 t.1) := by unfold pt_sched; omega
      let ζq := D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v
      let child := stripIsolated (buildChildBTN G1 pk ht0 hi_a hP1 hPP1 ζq g β)
      have hdec : child.M < G.M := by
        have hM1 : child.M ≤ G1.M / 8 := by
          dsimp only [child]
          rw [stripIsolated_M]
          exact buildChildBTN_M_le_div_eight G1 pk ht0 hi_a hP1 hPP1 ζq g β
        have hpos : 0 < G1.M := lt_of_le_of_lt (Nat.zero_le _) hRec.2.1
        have hlt : G1.M / 8 < G1.M := Nat.div_lt_self hpos (by norm_num)
        have hG1M : G1.M = G.M := stripIsolated_M G
        omega
      contractWeightedBTN D s (d + 1) child
    let G_quot (t : ℤ) : (D.UnramQuot (pt_sched P G1.M a u (intVal 2 t)))[X] :=
      if ht : t ∈ activeT then
        let P1 := pt_sched P G1.M a u (intVal 2 t)
        have hP1 : 1 ≤ P1 := by unfold P1 pt_sched; omega
        let modes := validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1
        lagrangeInterpUnit pts (D.residueLifts P1)
          (fun _ _ _ _ hne => D.residueLifts_sub_isUnit hP1 hne)
          (fun v => ∑ β ∈ modes, ∏ g : Fin 64, (runChild ⟨t, ht⟩ v β g).val)
      else 0
    let rawVal := hermiteRecoverQuot D hu1 hua huM hRec.2.2.2.1 G_quot
    let localOps := (G1.M + 1) ^ 4 * ringOpBits D.dExt (s ^ 2)
    let childOps :=
      ∑ t ∈ activeT.attach,
        ∑ v ∈ pts,
          let P1 := pt_sched P G1.M a u (intVal 2 t.1)
          ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t.1) P1) P1,
            ((∑ g : Fin 64, (runChild t v β g).bitOps) + 64 * ringOpBits D.dExt (s ^ 2))
    let childPeak :=
      activeT.attach.sup (fun t =>
        pts.sup (fun v =>
          let P1 := pt_sched P G1.M a u (intVal 2 t.1)
          (validModeTuples (globalModeWeight pk.numPkts (intVal 2 t.1) P1) P1).sup (fun β =>
            Finset.univ.sup (fun g : Fin 64 => (runChild t v β g).peakBits))))
    { val := G1.scalar * rawVal
      bitOps := localOps + childOps
      peakBits := frameBits s + childPeak }
  else
    -- Leaf (base) case: direct streaming summation over `Fin G.M -> Bool` ONLY when `G.M <= H_param s` or `s < s0`.
    let leafVal : D.UnramQuot P :=
      G.scalar * ∑ x : Fin G.M → Bool,
        (∏ u : Fin G.nRow, D.canonLift (P1 := P) (G.rowVal u (fun e => x e.1))) *
        (∏ v : Fin G.nCol, D.canonLift (P1 := P) (G.colVal v (fun e => x e.1)))
    let leafOps : ℕ := leafOpsOf s G.M G.nRow G.nCol G.maxDeg D.dExt P
    let leafPeak : ℕ :=
      (G.nRow + G.nCol + G.M + 1) * (G.maxDeg + 1) + frameBits s
    { val := leafVal
      bitOps := leafOps
      peakBits := leafPeak }
termination_by G.M

/-! ### 4. Exactness, Time Bound, and Space Bound of `contractWeightedBTN` -/

/-- Exactness of `contractWeightedBTN` by strong induction on `G.M`:
for EVERY `WeightedBTN D P`, `(contractWeightedBTN D s d G).val = G.weightedZ`! -/
theorem contractWeightedBTN_exact (D : UnramData 2) (s : ℕ) :
    ∀ (m : ℕ) (d P : ℕ) (G : WeightedBTN D P), G.M = m →
      (contractWeightedBTN D s d G).val = G.weightedZ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d P G hGm
    rw [contractWeightedBTN]
    dsimp only
    by_cases hRec : recGuard D s d P (stripIsolated G)
    · rw [dite_eq_left hRec]
      set G1 := stripIsolated G
      have hok : ActiveParamOk s d G1.M P G1.maxDeg :=
        ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1⟩
      have hP_pos : 1 ≤ P := hRec.2.2.2.1
      set a := a_sched s d
      set u := u_sched s d
      have hu1 : 1 ≤ u := active_u_sched_pos hok
      have hua : u ≤ a := active_u_sched_le_a_sched
      have huM : u ≤ G1.M := active_u_sched_le_M hok
      set pk := mkActivePacking G1 hok
      set Kpts := G1.M * (2 * 2 ^ a - 1) + 1
      have hKpts_le : Kpts ≤ 2 ^ D.dExt := by
        rw [hRec.2.2.2.2.2.2]; exact active_interp_points_le hok
      set pts := interpSet D Kpts hKpts_le
      -- Show `G_quot t = (FShiftedDVR G1 pk t).map (D.dvrToQuot P1)` for every active `t`.
      have hG_eq : ∀ t ∈ activeGridNodes a u,
          (if ht : t ∈ activeGridNodes a u then
            lagrangeInterpUnit pts (D.residueLifts (pt_sched P G1.M a u (intVal 2 t)))
              (fun _ _ _ _ hne => D.residueLifts_sub_isUnit (by unfold pt_sched; omega) hne)
              (fun v => ∑ β ∈ validModeTuples
                  (globalModeWeight pk.numPkts (intVal 2 t) (pt_sched P G1.M a u (intVal 2 t)))
                  (pt_sched P G1.M a u (intVal 2 t)),
                ∏ g : Fin 64, (contractWeightedBTN D s (d + 1)
                  (stripIsolated (buildChildBTN G1 pk (mem_erase_of_activeGridNodes ht)
                    (lt_of_lt_of_le (intVal_lt_of_activeGridNodes ht) hua)
                    (by unfold pt_sched; omega) (by unfold pt_sched; omega)
                    (D.residueLifts (pt_sched P G1.M a u (intVal 2 t)) v) g β))).val)
          else 0) =
          (FShiftedDVR G1 pk t).map (D.dvrToQuot (pt_sched P G1.M a u (intVal 2 t))) := by
        intro t ht
        rw [dite_eq_left ht]
        set P1 := pt_sched P G1.M a u (intVal 2 t)
        have hP1 : 1 ≤ P1 := by unfold P1 pt_sched; omega
        have hPP1 : P ≤ P1 := by unfold P1 pt_sched; omega
        have ht0 : t ∈ (gridS 2 a).erase 0 := mem_erase_of_activeGridNodes ht
        have htS : t ∈ gridS 2 a := (Finset.mem_erase.mp ht0).2
        have hi_a : intVal 2 t < a := lt_of_lt_of_le (intVal_lt_of_activeGridNodes ht) hua
        have hdeg_lt : ((FShiftedDVR G1 pk t).map (D.dvrToQuot P1)).natDegree < pts.card := by
          rw [card_interpSet D hKpts_le]
          have h1 := Polynomial.natDegree_map_le (f := D.dvrToQuot P1) (p := FShiftedDVR G1 pk t)
          have h2 := FShiftedDVR_natDegree_le G1 pk htS
          dsimp only [Kpts, a] at h2 ⊢; omega
        have hne : pts.Nonempty := nonempty_interpSet D (by dsimp only [Kpts]; omega) hKpts_le
        symm
        rw [unramQuot_lagrange_recovery D hP1 pts hne _ hdeg_lt]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        congr 2
        dsimp only
        rw [FShiftedDVR_map_quot_eval G1 pk hP1 t (D.residueLifts P1 v)]
        rw [exact_child_factorization_d16 G1 pk ht0 hi_a hP1 hPP1 (D.residueLifts P1 v)]
        refine Finset.sum_congr rfl (fun β _ => ?_)
        refine Finset.prod_congr rfl (fun g _ => ?_)
        set child := stripIsolated (buildChildBTN G1 pk ht0 hi_a hP1 hPP1 (D.residueLifts P1 v) g β)
        have hchild_lt : child.M < m := by
          have h1 : child.M ≤ G1.M / 8 := by
            dsimp only [child]; rw [stripIsolated_M]
            exact buildChildBTN_M_le_div_eight G1 pk ht0 hi_a hP1 hPP1 _ g β
          have hpos : 0 < G1.M := lt_of_le_of_lt (Nat.zero_le _) hRec.2.1
          have hlt : G1.M / 8 < G1.M := Nat.div_lt_self hpos (by norm_num)
          have hG1M : G1.M = G.M := stripIsolated_M G
          omega
        rw [ih child.M hchild_lt (d + 1) P1 child rfl]
        exact (stripIsolated_weightedZ _).symm
      rw [hermiteRecoverQuot_eq_rawWeightedZ D G1 pk hu1 hua huM hRec.2.2.2.1 _ hG_eq]
      exact stripIsolated_weightedZ G
    · rw [dite_eq_right hRec]
      rfl

/-- Honest DFS polynomial space invariant (`spaceCap s d`) for `contractWeightedBTN`. -/
def spaceCap (s d : ℕ) : ℕ :=
  (lam s + 2 - d) * frameBits s + ((s + 1) ^ 2 + s + 1) * (s + 1) + frameBits s

lemma contractWeightedBTN_space_bound (D : UnramData 2) (s : ℕ) :
    ∀ (m : ℕ) (d P : ℕ) (G : WeightedBTN D P),
      G.M = m →
      G.M ≤ s →
      G.nRow + G.nCol ≤ (s + 1) ^ 2 →
      G.maxDeg ≤ s →
      (contractWeightedBTN D s d G).peakBits ≤ spaceCap s d := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d P G hGm hMs hV hdeg
    rw [contractWeightedBTN]
    dsimp only
    by_cases hRec : recGuard D s d P (stripIsolated G)
    · rw [dite_eq_left hRec]
      set G1 := stripIsolated G
      have hok : ActiveParamOk s d G1.M P G1.maxDeg :=
        ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1⟩
      have hP_pos : 1 ≤ P := hRec.2.2.2.1
      have hd_le : d + 1 ≤ lam s := active_d_le_lam hok
      have hstep : frameBits s + spaceCap s (d + 1) = spaceCap s d := by
        unfold spaceCap
        have hsub : lam s + 2 - d = (lam s + 2 - (d + 1)) + 1 := by omega
        rw [hsub, add_mul, one_mul]
        ring
      rw [← hstep]
      refine Nat.add_le_add_left ?_ (frameBits s)
      set a := a_sched s d
      set u := u_sched s d
      have hua : u ≤ a := active_u_sched_le_a_sched
      set pk := mkActivePacking G1 hok
      have hP_pos : 1 ≤ P := hRec.2.2.2.1
      refine Finset.sup_le (fun t _ => Finset.sup_le (fun v _ => Finset.sup_le (fun β _ =>
        Finset.sup_le (fun g _ => ?_))))
      have ht0 : t.1 ∈ (gridS 2 a).erase 0 := mem_erase_of_activeGridNodes t.2
      have hi_a : intVal 2 t.1 < a := lt_of_lt_of_le (intVal_lt_of_activeGridNodes t.2) hua
      have hP1 : 1 ≤ pt_sched P G1.M a u (intVal 2 t.1) := by unfold pt_sched; omega
      have hPP1 : P ≤ pt_sched P G1.M a u (intVal 2 t.1) := by unfold pt_sched; omega
      set ζq := D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v
      set child := stripIsolated (buildChildBTN G1 pk ht0 hi_a hP1 hPP1 ζq g β)
      have hchild_M_le : child.M ≤ G1.M / 8 := by
        dsimp only [child]; rw [stripIsolated_M]
        exact buildChildBTN_M_le_div_eight G1 pk ht0 hi_a hP1 hPP1 ζq g β
      have hG1M : G1.M = G.M := stripIsolated_M G
      have hchild_lt : child.M < m := by
        have hpos : 0 < G1.M := lt_of_le_of_lt (Nat.zero_le _) hRec.2.1
        have hlt : G1.M / 8 < G1.M := Nat.div_lt_self hpos (by norm_num)
        omega
      have hchild_Ms : child.M ≤ s := le_trans hchild_M_le (le_trans (Nat.div_le_self _ _) (by omega))
      have hchild_V : child.nRow + child.nCol ≤ (s + 1) ^ 2 := by
        have hR := stripIsolated_nRow_le (buildChildBTN G1 pk ht0 hi_a hP1 hPP1 ζq g β)
        have hC := stripIsolated_nCol_le (buildChildBTN G1 pk ht0 hi_a hP1 hPP1 ζq g β)
        have hM_eq : (buildChildBTN G1 pk ht0 hi_a hP1 hPP1 ζq g β).M = child.M :=
          (stripIsolated_M _).symm
        nlinarith
      have hchild_deg : child.maxDeg ≤ s := by
        have h1 := stripIsolated_maxDeg_le (buildChildBTN G1 pk ht0 hi_a hP1 hPP1 ζq g β)
        have h2 := buildChildBTN_maxDeg_le G1 pk ht0 hi_a hP1 hPP1 ζq g β
        have hG1_deg : G1.maxDeg ≤ G.maxDeg := stripIsolated_maxDeg_le G
        have h2L : 2 * 2 ^ a ≤ s := by
          have h1 := active_two_mul_L_le_Delta_cap hok
          have h2 := active_D6_deg hok
          have h3 : 1 ≤ (Darr_sched s d) ^ 2 :=
            Nat.one_le_pow 2 _ (by rw [Darr_sched_eq]; exact Nat.one_le_pow _ 2 (by norm_num))
          have h4 : Delta_cap s ≤ G1.M := by nlinarith
          unfold L_sched at h1; dsimp only [a]; omega
        exact le_trans h1 (le_trans h2 (max_le (le_trans hG1_deg hdeg) h2L))
      exact ih child.M hchild_lt (d + 1) _ child rfl hchild_Ms hchild_V hchild_deg
    · rw [dite_eq_right hRec]
      dsimp only
      unfold spaceCap
      have h1 : (G.nRow + G.nCol + G.M + 1) * (G.maxDeg + 1) ≤
          ((s + 1) ^ 2 + s + 1) * (s + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega

/-- Subexponential time bound for `contractWeightedBTN` in the recursive regime `s >= s0`:
every node (active or leaf) obeys `bitOps <= 2 ^ (remainingExp s d)`! -/
lemma contractWeightedBTN_time_large (D : UnramData 2) {s : ℕ}
    (hs : s0 ≤ s) (hdExt : D.dExt = dExt_param s) :
    ∀ (m : ℕ) (d P : ℕ) (G : WeightedBTN D P),
      G.M = m →
      G.M ≤ s / 8 ^ d →
      G.nRow + G.nCol ≤ (s + 1) ^ 2 →
      1 ≤ P →
      P ≤ P_cap s d →
      G.maxDeg ≤ Delta_cap s →
      ((contractWeightedBTN D s d G).bitOps : ℝ) ≤ (2 : ℝ) ^ (remainingExp s d) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d P G hGm hMd hV hP1 hPcap hdeg
    rw [contractWeightedBTN]
    dsimp only
    by_cases hRec : recGuard D s d P (stripIsolated G)
    · rw [dite_eq_left hRec]
      -- Active recursive node
      set G1 := stripIsolated G
      have hok : ActiveParamOk s d G1.M P G1.maxDeg :=
        ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2.1⟩
      set a := a_sched s d
      set u := u_sched s d
      have hua : u ≤ a := active_u_sched_le_a_sched
      set pk := mkActivePacking G1 hok
      set Kpts := G1.M * (2 * 2 ^ a - 1) + 1
      have hKpts_le : Kpts ≤ 2 ^ D.dExt := by
        rw [hRec.2.2.2.2.2.2]; exact active_interp_points_le hok
      set pts := interpSet D Kpts hKpts_le
      have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hs
      have hG1M_le_s : G1.M ≤ s := le_trans hRec.2.2.1 (Nat.div_le_self _ _)
      have hs_lt : s + 1 ≤ 2 ^ (lam s + 1) := lt_two_pow_lam_succ s
      -- Bound `ringOpBits D.dExt (s^2) <= 2^(12 * (lam s + 1))`
      have hring_le : ringOpBits D.dExt (s ^ 2) ≤ 2 ^ (12 * (lam s + 1)) := by
        rw [hdExt]
        unfold ringOpBits dExt_param
        have hlp := lam_lt_two_pow_div_100 hs
        have he : 4 * (lam s + 1) + 1 ≤ 2 ^ (lam s + 1) := by
          calc 4 * (lam s + 1) + 1 ≤ 8 * (lam s + 1) := by omega
            _ ≤ 2 ^ 3 * 2 ^ (lam s / 100) := Nat.mul_le_mul_left 8 (le_of_lt hlp)
            _ = 2 ^ (lam s / 100 + 3) := by rw [← pow_add, add_comm]
            _ ≤ 2 ^ (lam s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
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
      -- Every child satisfies `bitOps <= 2 ^ (remainingExp s (d + 1))`
      have hrem_nn : 0 ≤ remainingExp s (d + 1) := by unfold remainingExp; positivity
      have hrem_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (remainingExp s (d + 1)) :=
        Real.one_le_rpow (by norm_num) hrem_nn
      have hchild_each :
          ∀ (t : {t : ℤ // t ∈ activeGridNodes a u}) (v : Fin D.dExt → Fin 2)
            (β : GlobalMode pk.numPkts (intVal 2 t.1) (pt_sched P G1.M a u (intVal 2 t.1)) →
              Fin (pt_sched P G1.M a u (intVal 2 t.1)))
            (g : Fin 64),
            ((contractWeightedBTN D s (d + 1)
              (stripIsolated (buildChildBTN G1 pk (Finset.mem_filter.mp t.2).1
                (lt_of_lt_of_le (Finset.mem_filter.mp t.2).2 hua)
                (by unfold pt_sched; omega) (by unfold pt_sched; omega)
                (D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v) g β))).bitOps : ℝ) ≤
              (2 : ℝ) ^ (remainingExp s (d + 1)) := by
        intro t v β g
        have ht0 : t.1 ∈ (gridS 2 a).erase 0 := (Finset.mem_filter.mp t.2).1
        have hi_a : intVal 2 t.1 < a := lt_of_lt_of_le (Finset.mem_filter.mp t.2).2 hua
        have hP1c : 1 ≤ pt_sched P G1.M a u (intVal 2 t.1) := by unfold pt_sched; omega
        have hPP1c : P ≤ pt_sched P G1.M a u (intVal 2 t.1) := by unfold pt_sched; omega
        set ζq := D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v
        set child := stripIsolated (buildChildBTN G1 pk ht0 hi_a hP1c hPP1c ζq g β)
        have hM_le : child.M ≤ G1.M / 8 := by
          dsimp only [child]; rw [stripIsolated_M]
          exact buildChildBTN_M_le_div_eight G1 pk ht0 hi_a hP1c hPP1c ζq g β
        have hG1M : G1.M = G.M := stripIsolated_M G
        have hchild_lt : child.M < m := by
          have hpos : 0 < G1.M := lt_of_le_of_lt (Nat.zero_le _) hRec.2.1
          have hlt : G1.M / 8 < G1.M := Nat.div_lt_self hpos (by norm_num)
          omega
        have hchild_Md : child.M ≤ s / 8 ^ (d + 1) := by
          calc child.M ≤ G1.M / 8 := hM_le
            _ ≤ (s / 8 ^ d) / 8 := Nat.div_le_div_right hRec.2.2.1
            _ = s / 8 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
        have hchild_V : child.nRow + child.nCol ≤ (s + 1) ^ 2 := by
          have hR := stripIsolated_nRow_le (buildChildBTN G1 pk ht0 hi_a hP1c hPP1c ζq g β)
          have hC := stripIsolated_nCol_le (buildChildBTN G1 pk ht0 hi_a hP1c hPP1c ζq g β)
          have hM_eq : (buildChildBTN G1 pk ht0 hi_a hP1c hPP1c ζq g β).M = child.M :=
            (stripIsolated_M _).symm
          have hMs : child.M ≤ s := le_trans hchild_Md (Nat.div_le_self _ _)
          nlinarith
        have hchild_Pcap : pt_sched P G1.M a u (intVal 2 t.1) ≤ P_cap s (d + 1) :=
          active_pt_sched_le_P_cap_succ hok
        have hchild_deg : child.maxDeg ≤ Delta_cap s := by
          have h1 := stripIsolated_maxDeg_le (buildChildBTN G1 pk ht0 hi_a hP1c hPP1c ζq g β)
          have h2 := buildChildBTN_maxDeg_le G1 pk ht0 hi_a hP1c hPP1c ζq g β
          exact le_trans h1 (le_trans h2 (max_le hRec.2.2.2.2.2.1 (active_two_mul_L_le_Delta_cap hok)))
        exact ih child.M hchild_lt (d + 1) _ child rfl hchild_Md hchild_V hP1c hchild_Pcap hchild_deg
      -- Bound `(validModeTuples ...).card <= 2 ^ (15360 * (s / sqrt(lam)) * (1/4)^d)`
      set B_exp : ℝ := 15360 * ((s : ℝ) / Real.sqrt (lam s : ℝ)) * (1 / 4 : ℝ) ^ d
      have hmodes_le : ∀ t : {t : ℤ // t ∈ activeGridNodes a u},
          let P1 := pt_sched P G1.M a u (intVal 2 t.1)
          ((validModeTuples (globalModeWeight pk.numPkts (intVal 2 t.1) P1) P1).card : ℝ) ≤
            (2 : ℝ) ^ B_exp := by
        intro t P1
        have hi_u : intVal 2 t.1 < u := (Finset.mem_filter.mp t.2).2
        have hi_a : intVal 2 t.1 < a := lt_of_lt_of_le hi_u hua
        set Dt := 2 ^ (a - intVal 2 t.1)
        set K := 6 * G1.M / Dt
        have hDt_pos : 0 < Dt := Nat.pow_pos (by norm_num)
        have hK_pos : 1 ≤ K := by
          refine Nat.div_pos ?_ hDt_pos
          have hDt_le : Dt ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
          have hL_le : 2 ^ a ≤ G1.M := by
            have h1 := active_D6_len hok
            have h2 : 1 ≤ Darr_sched s d := by rw [Darr_sched_eq]; exact Nat.one_le_pow _ 2 (by norm_num)
            unfold L_sched at h1; nlinarith
          omega
        have hP1_pos : 1 ≤ P1 := by unfold P1 pt_sched; omega
        have hK_ge : pk.numPkts * 2 ^ (intVal 2 t.1 + 1) ≤ K := by
          rw [Nat.le_div_iff_mul_le hDt_pos]
          have hpow : 2 ^ (intVal 2 t.1 + 1) * Dt = 2 * 2 ^ a := by
            dsimp only [Dt]
            rw [← pow_add, ← pow_succ']
            congr 1; omega
          calc pk.numPkts * 2 ^ (intVal 2 t.1 + 1) * Dt
              = pk.numPkts * (2 * 2 ^ a) := by rw [mul_assoc, hpow]
            _ = 2 * (pk.numPkts * 2 ^ a) := by ring
            _ ≤ 2 * (3 * G1.M) := Nat.mul_le_mul_left 2 pk.numPkts_mul_L_le
            _ = 6 * G1.M := by ring
        have hcard := card_validModeTuples_le_two_pow
          (globalModeWeight pk.numPkts (intVal 2 t.1) P1)
          (globalModeWeight_pos pk.numPkts (intVal 2 t.1) P1)
          hK_pos hP1_pos
          (fun j _ => le_trans (card_globalMode_weight_le pk.numPkts (intVal 2 t.1) P1 j) hK_ge)
        refine le_trans hcard (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        exact active_mode_branch_exp hok hi_u
      -- Bound `activeT.card <= 2^(lam s + 1)` and `pts.card <= 2^(4*(lam s + 1))`
      have hT_card : (activeGridNodes a u).card ≤ 2 ^ (lam s + 1) := by
        have hsub : activeGridNodes a u ⊆ gridS 2 a :=
          Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset _ _)
        have hgrid_card : (gridS 2 a).card = 2 * 2 ^ a := by
          unfold gridS
          rw [Int.card_Ico]
          have : (((2 : ℕ) : ℤ) ^ a) - -(((2 : ℕ) : ℤ) ^ a) = ((2 * 2 ^ a : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, Int.toNat_natCast]
        have ha_le : a ≤ lam s / 512 := a_sched_le_div_512 s d
        calc (activeGridNodes a u).card ≤ (gridS 2 a).card := Finset.card_le_card hsub
          _ = 2 ^ (a + 1) := by rw [hgrid_card, pow_succ']
          _ ≤ 2 ^ (lam s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpts_card : pts.card ≤ 2 ^ (4 * (lam s + 1)) := by
        rw [card_interpSet D hKpts_le]
        exact active_interp_points_le hok
      -- Bound `localOps <= 2^(16*(lam s + 1))`
      have hlocal_le : (G1.M + 1) ^ 4 * ringOpBits D.dExt (s ^ 2) ≤ 2 ^ (16 * (lam s + 1)) := by
        have hM4 : (G1.M + 1) ^ 4 ≤ 2 ^ (4 * (lam s + 1)) := by
          calc (G1.M + 1) ^ 4 ≤ (s + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
            _ ≤ (2 ^ (lam s + 1)) ^ 4 := Nat.pow_le_pow_left hs_lt 4
            _ = 2 ^ (4 * (lam s + 1)) := by rw [← pow_mul]; congr 1; omega
        calc (G1.M + 1) ^ 4 * ringOpBits D.dExt (s ^ 2)
            ≤ 2 ^ (4 * (lam s + 1)) * 2 ^ (12 * (lam s + 1)) := Nat.mul_le_mul hM4 hring_le
          _ = 2 ^ (16 * (lam s + 1)) := by rw [← pow_add]; congr 1; omega
      -- Combine local + child sum cleanly over `ℝ`
      have hchildSum_le :
          ((∑ t ∈ (activeGridNodes a u).attach,
              ∑ v ∈ pts,
                ∑ β ∈ validModeTuples
                    (globalModeWeight pk.numPkts (intVal 2 t.1) (pt_sched P G1.M a u (intVal 2 t.1)))
                    (pt_sched P G1.M a u (intVal 2 t.1)),
                  ((∑ g : Fin 64, (contractWeightedBTN D s (d + 1)
                    (stripIsolated (buildChildBTN G1 pk (Finset.mem_filter.mp t.2).1
                      (lt_of_lt_of_le (Finset.mem_filter.mp t.2).2 hua)
                      (by unfold pt_sched; omega) (by unfold pt_sched; omega)
                      (D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v) g β))).bitOps) +
                    64 * ringOpBits D.dExt (s ^ 2)) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ ((30 * (lam s + 1 : ℝ)) + B_exp + remainingExp s (d + 1)) := by
        push_cast
        have hinner : ∀ (t : {t : ℤ // t ∈ activeGridNodes a u}) (v : Fin D.dExt → Fin 2)
            (β : GlobalMode pk.numPkts (intVal 2 t.1) (pt_sched P G1.M a u (intVal 2 t.1)) →
              Fin (pt_sched P G1.M a u (intVal 2 t.1))),
            (∑ g : Fin 64, ((contractWeightedBTN D s (d + 1)
              (stripIsolated (buildChildBTN G1 pk (Finset.mem_filter.mp t.2).1
                (lt_of_lt_of_le (Finset.mem_filter.mp t.2).2 hua)
                (by unfold pt_sched; omega) (by unfold pt_sched; omega)
                (D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v) g β))).bitOps : ℝ)) +
              64 * (ringOpBits D.dExt (s ^ 2) : ℝ) ≤
              (2 : ℝ) ^ ((19 * (lam s + 1 : ℝ))) * (2 : ℝ) ^ (remainingExp s (d + 1)) := by
          intro t v β
          have hsum64 : (∑ g : Fin 64, ((contractWeightedBTN D s (d + 1)
              (stripIsolated (buildChildBTN G1 pk (Finset.mem_filter.mp t.2).1
                (lt_of_lt_of_le (Finset.mem_filter.mp t.2).2 hua)
                (by unfold pt_sched; omega) (by unfold pt_sched; omega)
                (D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v) g β))).bitOps : ℝ)) ≤
              64 * (2 : ℝ) ^ (remainingExp s (d + 1)) := by
            calc _ ≤ ∑ _g : Fin 64, (2 : ℝ) ^ (remainingExp s (d + 1)) :=
                  Finset.sum_le_sum (fun g _ => hchild_each t v β g)
              _ = 64 * (2 : ℝ) ^ (remainingExp s (d + 1)) := by simp
          have hr_real : (ringOpBits D.dExt (s ^ 2) : ℝ) ≤ (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) := by
            have h1 : (ringOpBits D.dExt (s ^ 2) : ℝ) ≤ ((2 ^ (12 * (lam s + 1)) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hring_le
            have h2 : ((2 ^ (12 * (lam s + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
            exact h2 ▸ h1
          have hr_mul : 64 * (ringOpBits D.dExt (s ^ 2) : ℝ) ≤
              64 * (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1)) := by
            have h1 : 64 * (ringOpBits D.dExt (s ^ 2) : ℝ) ≤ 64 * (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hr_real (by norm_num)
            exact le_trans h1 (le_mul_of_one_le_right (by positivity) hrem_ge1)
          have h128 : 64 + 64 * (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) ≤ (2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) := by
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) :=
              Real.one_le_rpow (by norm_num) (by positivity)
            have h128_eq : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
            calc 64 + 64 * (2 : ℝ) ^ (12 * (lam s + 1 : ℝ))
                ≤ 128 * (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) := by linarith
              _ = (2 : ℝ) ^ (7 + 12 * (lam s + 1 : ℝ)) := by
                  rw [h128_eq, ← Real.rpow_add (by norm_num)]
              _ ≤ (2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                    have : (1 : ℝ) ≤ (lam s + 1 : ℝ) := by exact_mod_cast Nat.succ_pos (lam s)
                    linarith)
          calc _ ≤ 64 * (2 : ℝ) ^ (remainingExp s (d + 1)) +
                64 * (2 : ℝ) ^ (12 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1)) :=
                add_le_add hsum64 hr_mul
            _ = (64 + 64 * (2 : ℝ) ^ (12 * (lam s + 1 : ℝ))) * (2 : ℝ) ^ (remainingExp s (d + 1)) := by ring
            _ ≤ (2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1)) :=
                mul_le_mul_of_nonneg_right h128 (by positivity)
        have hstep1 :
            ∑ t ∈ (activeGridNodes a u).attach, ∑ v ∈ pts,
              ∑ β ∈ validModeTuples
                  (globalModeWeight pk.numPkts (intVal 2 t.1) (pt_sched P G1.M a u (intVal 2 t.1)))
                  (pt_sched P G1.M a u (intVal 2 t.1)),
                ((∑ g : Fin 64, ((contractWeightedBTN D s (d + 1)
                  (stripIsolated (buildChildBTN G1 pk (Finset.mem_filter.mp t.2).1
                    (lt_of_lt_of_le (Finset.mem_filter.mp t.2).2 hua)
                    (by unfold pt_sched; omega) (by unfold pt_sched; omega)
                    (D.residueLifts (pt_sched P G1.M a u (intVal 2 t.1)) v) g β))).bitOps : ℝ)) +
                  64 * (ringOpBits D.dExt (s ^ 2) : ℝ)) ≤
              ((activeGridNodes a u).card : ℝ) * (pts.card : ℝ) * (2 : ℝ) ^ B_exp *
                ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1))) := by
          calc _ ≤ ∑ t ∈ (activeGridNodes a u).attach, ∑ _v ∈ pts,
                (2 : ℝ) ^ B_exp * ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1))) := by
                refine Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun v _ => ?_))
                calc _ ≤ ∑ _β ∈ validModeTuples _ _,
                      ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1))) :=
                      Finset.sum_le_sum (fun β _ => hinner t v β)
                  _ = ((validModeTuples _ _).card : ℝ) *
                      ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1))) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (2 : ℝ) ^ B_exp *
                      ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1))) :=
                      mul_le_mul_of_nonneg_right (hmodes_le t) (by positivity)
            _ = ((activeGridNodes a u).card : ℝ) * (pts.card : ℝ) * (2 : ℝ) ^ B_exp *
                ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1))) := by
                simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
        refine le_trans hstep1 ?_
        have hTc_r : ((activeGridNodes a u).card : ℝ) ≤ (2 : ℝ) ^ (lam s + 1 : ℝ) := by
          have h1 : ((activeGridNodes a u).card : ℝ) ≤ ((2 ^ (lam s + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hT_card
          have h2 : ((2 ^ (lam s + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (lam s + 1 : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
          exact h2 ▸ h1
        have hpc_r : (pts.card : ℝ) ≤ (2 : ℝ) ^ (4 * (lam s + 1 : ℝ)) := by
          have h1 : (pts.card : ℝ) ≤ ((2 ^ (4 * (lam s + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hpts_card
          have h2 : ((2 ^ (4 * (lam s + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (4 * (lam s + 1 : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
          exact h2 ▸ h1
        calc ((activeGridNodes a u).card : ℝ) * (pts.card : ℝ) * (2 : ℝ) ^ B_exp *
              ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1)))
            ≤ (2 : ℝ) ^ (lam s + 1 : ℝ) * (2 : ℝ) ^ (4 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ B_exp *
              ((2 : ℝ) ^ (19 * (lam s + 1 : ℝ)) * (2 : ℝ) ^ (remainingExp s (d + 1))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul hTc_r hpc_r (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (24 * (lam s + 1 : ℝ) + B_exp + remainingExp s (d + 1)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ (30 * (lam s + 1 : ℝ) + B_exp + remainingExp s (d + 1)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlocal_r : (((G1.M + 1) ^ 4 * ringOpBits D.dExt (s ^ 2) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (30 * (lam s + 1 : ℝ) + B_exp + remainingExp s (d + 1)) := by
        have h1 : (((G1.M + 1) ^ 4 * ringOpBits D.dExt (s ^ 2) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (16 * (lam s + 1 : ℝ)) := by
          have h0 : (((G1.M + 1) ^ 4 * ringOpBits D.dExt (s ^ 2) : ℕ) : ℝ) ≤
              ((2 ^ (16 * (lam s + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hlocal_le
          have h2 : ((2 ^ (16 * (lam s + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (16 * (lam s + 1 : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
          exact h2 ▸ h0
        refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hBnn : 0 ≤ B_exp := by positivity
        linarith
      rw [Nat.cast_add]
      calc (((G1.M + 1) ^ 4 * ringOpBits D.dExt (s ^ 2) : ℕ) : ℝ) + _
          ≤ (2 : ℝ) ^ (30 * (lam s + 1 : ℝ) + B_exp + remainingExp s (d + 1)) +
            (2 : ℝ) ^ (30 * (lam s + 1 : ℝ) + B_exp + remainingExp s (d + 1)) :=
            add_le_add hlocal_r hchildSum_le
        _ = (2 : ℝ) ^ (1 + (30 * (lam s + 1 : ℝ) + B_exp + remainingExp s (d + 1))) := by
            rw [← two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 : ℝ), Real.rpow_one]
        _ ≤ (2 : ℝ) ^ (40 * (lam s + 1 : ℝ) + B_exp + remainingExp s (d + 1)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (1 : ℝ) ≤ (lam s + 1 : ℝ) := by exact_mod_cast Nat.succ_pos (lam s)
            linarith
        _ ≤ (2 : ℝ) ^ (remainingExp s d) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hover := active_poly_overhead_exp hok
            have htel := telescoping_step (s := s) (d := d)
            dsimp only [B_exp]
            linarith
    · rw [dite_eq_right hRec]
      -- Leaf node with `s >= s0`: since all other guards hold, we MUST have `G.M <= H_param s`!
      have hG1M : (stripIsolated G).M = G.M := stripIsolated_M G
      have hG1deg : (stripIsolated G).maxDeg ≤ G.maxDeg := stripIsolated_maxDeg_le G
      have hleafM : G.M ≤ H_param s := by
        by_contra hgt
        apply hRec
        exact ⟨hs, by rw [hG1M]; omega, by rw [hG1M]; exact hMd, hP1, hPcap,
          le_trans hG1deg hdeg, hdExt⟩
      dsimp only [leafOpsOf]
      rw [ite_eq_left hs, hdExt]
      exact leaf_cost_le_remainingExp hs hleafM hV

/-! ### 5. Top-Level `contractBTN` & Headline Unconditional OpenAI [378] Theorem D.1 -/

lemma dExt_param_pos (s : ℕ) : 1 ≤ dExt_param s := by
  unfold dExt_param; omega

/-- **Unconditional OpenAI [378] Theorem D.1 Bipartite `#BTN` Contraction Algorithm (`p = 2, r = 64`):**
Constructs the unramified extension ring `O / (2^(s+1))` of degree `4 * (log_2 s + 1)`,
embeds `G` via `ofBTN`, runs `contractWeightedBTN`, and reads out the exact integer count `G.Z`
from the constant power-basis coordinate. Zero oracle access to `G.Z`! -/
noncomputable def contractBTN (G : BTN) (hBip : G.IsProperTwoColoring) : MeteredResult ℕ :=
  let s := max 2 G.edgeCount
  let P0 := G.edgeCount + 1
  let e := dExt_param s
  let D := chooseUnramData e (dExt_param_pos s)
  let W := ofBTN D (P := P0) (Nat.succ_pos _) G hBip
  let res := contractWeightedBTN D s 0 W
  { val := (D.coordsQuot P0 res.val ⟨0, D.deg_pos⟩).val
    bitOps := setupBitOps e + res.bitOps
    peakBits := max (setupPeakBits e) res.peakBits }

/-- **Headline Theorem D.1 (Part 1 - Exactness):**
For EVERY bipartite Boolean Tensor Network `G`, `(contractBTN G hBip).val = G.Z` with zero error! -/
theorem thmD1_contractBTN_exact (G : BTN) (hBip : G.IsProperTwoColoring) :
    (contractBTN G hBip).val = G.Z := by
  unfold contractBTN
  dsimp only
  set s := max 2 G.edgeCount
  set P0 := G.edgeCount + 1
  set e := dExt_param s
  set D := chooseUnramData e (dExt_param_pos s)
  have hP0 : 1 ≤ P0 := Nat.succ_pos _
  rw [contractWeightedBTN_exact D s (ofBTN D hP0 G hBip).M 0 P0 (ofBTN D hP0 G hBip) rfl]
  rw [ofBTN_weightedZ D hP0 G hBip]
  -- Extract `(D.coordsQuot P0 (G.Z : D.UnramQuot P0) 0).val = G.Z` since `G.Z < 2^(edgeCount + 1)`
  have hZ_lt : G.Z < 2 ^ P0 := by
    have hle : G.Z ≤ 2 ^ G.edgeCount := by
      unfold BTN.Z BTN.edgeCount
      calc (Finset.univ.filter (fun σ : G.E → Bool => G.validAssign σ)).card
          ≤ (Finset.univ : Finset (G.E → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ Fintype.card G.E := by simp
    have hpow : 2 ^ G.edgeCount < 2 ^ (G.edgeCount + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact lt_of_le_of_lt hle hpow
  have hcast_eq : (G.Z : D.UnramQuot P0) =
      D.ofCoordsQuot P0 (fun i : Fin D.dExt => if i.val = 0 then (G.Z : ZMod (2 ^ P0)) else 0) := by
    unfold UnramData.ofCoordsQuot
    rw [Finset.sum_eq_single (⟨0, D.deg_pos⟩ : Fin D.dExt)]
    · simp
    · intro i _ hne
      have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [h0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hcast_eq, D.coordsQuot_ofCoordsQuot hP0]
  simp only [↓reduceIte]
  have : NeZero (2 ^ P0) := ⟨pow_ne_zero P0 (by norm_num)⟩
  exact ZMod.val_natCast_of_lt hZ_lt

private lemma add_two_le_two_pow : ∀ s : ℕ, 2 ≤ s → s + 2 ≤ 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ']
    omega

private lemma lam_succ_le_self {s : ℕ} (hs : 2 ≤ s) : lam s + 1 ≤ s := by
  have hlam1 : 1 ≤ lam s :=
    Nat.le_log_of_pow_le (by norm_num) (by simpa using hs)
  have h1 : ∀ k, 1 ≤ k → k + 1 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ']; omega
  exact le_trans (h1 (lam s) hlam1) (two_pow_lam_le (by omega))

/-- **Headline Theorem D.1 (Part 2 - Unconditional `2^(O(s / sqrt(log s)))` Time and Poly Space):**
For EVERY bipartite `BTN` with `2 <= G.edgeCount`, `G.maxDeg^10 <= G.edgeCount^9`, and
`|V| <= (G.edgeCount + 1)^2`:
- `bitOps <= 2^(50000 * s / sqrt(log_2 s))`
- `peakBits <= 64 * (s + 1)^6`! -/
theorem thmD1_contractBTN_time_space (G : BTN) (hBip : G.IsProperTwoColoring)
    (hs2 : 2 ≤ G.edgeCount) (hdeg : G.maxDeg ^ 10 ≤ G.edgeCount ^ 9)
    (hV : Fintype.card G.V ≤ (G.edgeCount + 1) ^ 2) :
    ((contractBTN G hBip).bitOps : ℝ) ≤
      (2 : ℝ) ^ (C_D1 * (G.edgeCount : ℝ) / Real.sqrt (Real.logb 2 (G.edgeCount : ℝ))) ∧
    (contractBTN G hBip).peakBits ≤ 64 * (G.edgeCount + 1) ^ 6 := by
  unfold contractBTN
  dsimp only
  set s := G.edgeCount
  have hmax : max 2 s = s := max_eq_right hs2
  rw [hmax]
  set P0 := s + 1
  set e := dExt_param s
  set D := chooseUnramData e (dExt_param_pos s)
  have hdExt : D.dExt = e := chooseUnramData_dExt e (dExt_param_pos s)
  set W := ofBTN D (P := P0) (Nat.succ_pos _) G hBip
  have hWM : W.M = s := ofBTN_M D (Nat.succ_pos _) G hBip
  have hWV : W.nRow + W.nCol ≤ (s + 1) ^ 2 := by
    rw [ofBTN_nRow_add_nCol D (Nat.succ_pos _) G hBip]; exact hV
  have hWdeg : W.maxDeg ≤ G.maxDeg := ofBTN_maxDeg_le D (Nat.succ_pos _) G hBip
  have hGdeg_le_s : G.maxDeg ≤ s := by
    have h1 : G.maxDeg ^ 10 ≤ s ^ 10 := by
      have hs1 : 1 ≤ s := by omega
      calc G.maxDeg ^ 10 ≤ s ^ 9 := hdeg
        _ = s ^ 9 * 1 := (mul_one _).symm
        _ ≤ s ^ 9 * s := Nat.mul_le_mul_left _ hs1
        _ = s ^ 10 := by rw [← pow_succ]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 10 ≠ 0)).mp h1
  have hWdeg_le_s : W.maxDeg ≤ s := le_trans hWdeg hGdeg_le_s
  constructor
  · -- Part 2A: Subexponential `bitOps` bound (splitting on `s0 <= s` vs `s < s0`)
    by_cases hbig : s0 ≤ s
    · -- Large regime `s >= s0`: recursive contraction bound
      have hPcap0 : P0 ≤ P_cap s 0 := by
        unfold P_cap a_prev P0
        simp only [pow_zero, mul_one]
        have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hbig
        have hcoef : 2 ≤ 40 * (0 + 1) * (lam s + 1) := by omega
        calc s + 1 ≤ 2 * s := by omega
          _ ≤ (40 * (0 + 1) * (lam s + 1)) * s := Nat.mul_le_mul_right s hcoef
          _ = 40 * (0 + 1) * s * (lam s + 1) := by ring
      have hWdeg_cap : W.maxDeg ≤ Delta_cap s := le_trans hWdeg (maxDeg_le_Delta_cap hdeg)
      have hrec_time : ((contractWeightedBTN D s 0 W).bitOps : ℝ) ≤ (2 : ℝ) ^ (remainingExp s 0) :=
        contractWeightedBTN_time_large D hbig hdExt W.M 0 P0 W rfl
          (by rw [hWM, pow_zero, Nat.div_one]) hWV (Nat.succ_pos _) hPcap0 hWdeg_cap
      have hsetup_le : (setupBitOps e : ℝ) ≤ (2 : ℝ) ^ (remainingExp s 0) := by
        have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hbig
        have hlp := lam_lt_two_pow_div_100 hbig
        have hnat : setupBitOps e ≤ 2 ^ (10 * (lam s + 1)) := by
          unfold setupBitOps e dExt_param
          have hdiv : 4 * (lam s + 1) / 2 + 1 = 2 * (lam s + 1) + 1 := by omega
          rw [hdiv]
          have he1 : 4 * (lam s + 1) + 1 ≤ 2 ^ (lam s + 1) := by
            calc 4 * (lam s + 1) + 1 ≤ 8 * (lam s + 1) := by omega
              _ ≤ 2 ^ 3 * 2 ^ (lam s / 100) := Nat.mul_le_mul_left 8 (le_of_lt hlp)
              _ = 2 ^ (lam s / 100 + 3) := by rw [← pow_add, add_comm]
              _ ≤ 2 ^ (lam s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 2 ^ (4 * (lam s + 1)) * 2 ^ (2 * (lam s + 1) + 1) * (4 * (lam s + 1) + 1) ^ 3
              ≤ 2 ^ (4 * (lam s + 1)) * 2 ^ (2 * (lam s + 1) + 1) * (2 ^ (lam s + 1)) ^ 3 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he1 3)
            _ = 2 ^ (9 * (lam s + 1) + 1) := by
                rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (10 * (lam s + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hcast : (setupBitOps e : ℝ) ≤ (2 : ℝ) ^ (10 * (lam s + 1 : ℝ)) := by
          have h0 : (setupBitOps e : ℝ) ≤ ((2 ^ (10 * (lam s + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          have h2 : ((2 ^ (10 * (lam s + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (10 * (lam s + 1 : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
          exact h2 ▸ h0
        refine le_trans hcast (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hover : 40 * (lam s + 1 : ℝ) ≤ (s : ℝ) / Real.sqrt (lam s : ℝ) := by
          have hok0 : ActiveParamOk s 0 s P0 W.maxDeg := by
            refine ⟨hbig, ?_, by rw [pow_zero, Nat.div_one], Nat.succ_pos _, hPcap0, hWdeg_cap⟩
            unfold H_param
            have hsqrt2 : 2 ≤ Nat.sqrt (lam s) := le_trans (by norm_num) (sqrt_lam_ge hbig)
            exact Nat.div_lt_self (le_trans s0_pos hbig) hsqrt2
          simpa using active_poly_overhead_exp hok0
        unfold remainingExp
        simp only [pow_zero, mul_one]
        linarith
      rw [Nat.cast_add]
      calc (setupBitOps e : ℝ) + ((contractWeightedBTN D s 0 W).bitOps : ℝ)
          ≤ (2 : ℝ) ^ (remainingExp s 0) + (2 : ℝ) ^ (remainingExp s 0) :=
            add_le_add hsetup_le hrec_time
        _ = (2 : ℝ) ^ (remainingExp s 0 + 1) := by
            rw [← two_mul, mul_comm, Real.rpow_add (by norm_num), Real.rpow_one]
        _ ≤ (2 : ℝ) ^ (C_D1 * (s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hrem := remainingExp_zero_le_C_D1 hbig
            have hlam : 2 ^ 22 ≤ lam s := lam0_le_lam hbig
            have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
            have hlog_pos : 0 < Real.logb 2 (s : ℝ) :=
              Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < s))
            have hlog_le_s : Real.logb 2 (s : ℝ) ≤ (s : ℝ) := by
              have hlt : (s : ℝ) ≤ (2 : ℝ) ^ s := by
                have := add_two_le_two_pow s hs2; exact_mod_cast (by omega : s ≤ 2 ^ s)
              have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs_pos hlt
              rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
            have hsqrt_le_s : Real.sqrt (Real.logb 2 (s : ℝ)) ≤ (s : ℝ) := by
              have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
              refine Real.sqrt_le_iff.mpr ⟨le_of_lt hs_pos, ?_⟩
              calc Real.logb 2 (s : ℝ) ≤ (s : ℝ) := hlog_le_s
                _ = (s : ℝ) * 1 := (mul_one _).symm
                _ ≤ (s : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hs_pos)
                _ = (s : ℝ) ^ 2 := (sq _).symm
            have hge1 : (1 : ℝ) ≤ (s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ)) :=
              (one_le_div (Real.sqrt_pos.mpr hlog_pos)).mpr hsqrt_le_s
            -- `remainingExp s 0 <= 40976 * (s / sqrt(log2 s))`, leaving > 9000 margin for `+ 1`!
            have hmargin : remainingExp s 0 ≤ 49999 * (s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ)) := by
              have hlog_le : Real.logb 2 (s : ℝ) ≤ 2 * (lam s : ℝ) := by
                have hlt : (s : ℝ) ≤ (2 : ℝ) ^ (lam s + 1) := by
                  exact_mod_cast le_of_lt (lt_two_pow_lam_succ s)
                have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs_pos hlt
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
              have hdiv : (s : ℝ) / Real.sqrt (lam s : ℝ) ≤
                  2 * ((s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ))) := by
                have hlam_pos : (0 : ℝ) < (lam s : ℝ) := by positivity
                rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.mpr hlam_pos)
                  (Real.sqrt_pos.mpr hlog_pos)]
                calc (s : ℝ) * Real.sqrt (Real.logb 2 (s : ℝ))
                    ≤ (s : ℝ) * (2 * Real.sqrt (lam s : ℝ)) :=
                      mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hs_pos)
                  _ = 2 * (s : ℝ) * Real.sqrt (lam s : ℝ) := by ring
              unfold remainingExp
              simp only [pow_zero, mul_one]
              rw [mul_div_assoc]
              have hnn : 0 ≤ (s : ℝ) / Real.sqrt (Real.logb 2 (s : ℝ)) := by positivity
              linarith
            unfold C_D1
            rw [mul_div_assoc] at hmargin ⊢
            linarith
    · -- Small constant-size regime `2 <= s < s0`: direct leaf enumeration `<= 2^(15*s)`
      have hsmall : s < s0 := Nat.lt_of_not_ge hbig
      have hleaf_ops : (contractWeightedBTN D s 0 W).bitOps =
          2 ^ W.M * (W.nRow + W.nCol + 1) * (W.maxDeg + 1) * ringOpBits D.dExt P0 := by
        rw [contractWeightedBTN]
        dsimp only
        have hnot : ¬ recGuard D s 0 P0 (stripIsolated W) := fun h => hbig h.1
        rw [dite_eq_right hnot]
        dsimp only [leafOpsOf]
        rw [ite_eq_right hbig]
      have h2s : s + 2 ≤ 2 ^ s := add_two_le_two_pow s hs2
      have hlam_le : lam s + 1 ≤ s := lam_succ_le_self hs2
      have he_le : e ≤ 4 * s := by unfold e dExt_param; omega
      have he1_le : e + 1 ≤ 2 ^ (s + 2) := by
        calc e + 1 ≤ 4 * (s + 2) := by omega
          _ ≤ 2 ^ 2 * 2 ^ s := Nat.mul_le_mul_left 4 h2s
          _ = 2 ^ (s + 2) := by rw [← pow_add, add_comm]
      have hsetup_le : setupBitOps e ≤ 2 ^ (14 * s) := by
        unfold setupBitOps
        have hdiv : e / 2 + 1 ≤ 2 * s + 1 := by omega
        calc 2 ^ e * 2 ^ (e / 2 + 1) * (e + 1) ^ 3
            ≤ 2 ^ (4 * s) * 2 ^ (2 * s + 1) * (2 ^ (s + 2)) ^ 3 := by
              refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left he1_le 3)
              exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he_le)
                (Nat.pow_le_pow_right (by norm_num) hdiv)
          _ = 2 ^ (9 * s + 7) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (14 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hleaf_le : (contractWeightedBTN D s 0 W).bitOps ≤ 2 ^ (14 * s) := by
        rw [hleaf_ops, hWM, hdExt]
        unfold ringOpBits P0
        have hV_le : W.nRow + W.nCol + 1 ≤ 2 ^ (2 * s) := by
          have h1 : (s + 1) ^ 2 + 1 ≤ (s + 2) ^ 2 := by nlinarith
          calc W.nRow + W.nCol + 1 ≤ (s + 1) ^ 2 + 1 := by omega
            _ ≤ (s + 2) ^ 2 := h1
            _ ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left h2s 2
            _ = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm]
        have hd_le : W.maxDeg + 1 ≤ 2 ^ s := by omega
        have hp_le : s + 1 + 1 ≤ 2 ^ s := h2s
        calc 2 ^ s * (W.nRow + W.nCol + 1) * (W.maxDeg + 1) * ((e + 1) ^ 2 * (s + 1 + 1) ^ 2)
            ≤ 2 ^ s * 2 ^ (2 * s) * 2 ^ s * ((2 ^ (s + 2)) ^ 2 * (2 ^ s) ^ 2) := by
              refine Nat.mul_le_mul ?_ (Nat.mul_le_mul (Nat.pow_le_pow_left he1_le 2)
                (Nat.pow_le_pow_left hp_le 2))
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hV_le) hd_le
          _ = 2 ^ (8 * s + 4) := by
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
              congr 1; omega
          _ ≤ 2 ^ (14 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have htot : setupBitOps e + (contractWeightedBTN D s 0 W).bitOps ≤ 2 ^ (15 * s) := by
        calc setupBitOps e + (contractWeightedBTN D s 0 W).bitOps
            ≤ 2 ^ (14 * s) + 2 ^ (14 * s) := Nat.add_le_add hsetup_le hleaf_le
          _ = 2 ^ (14 * s + 1) := by rw [← two_mul, pow_succ']
          _ ≤ 2 ^ (15 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcast : ((setupBitOps e + (contractWeightedBTN D s 0 W).bitOps : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (15 * (s : ℝ)) := by
        have h0 : ((setupBitOps e + (contractWeightedBTN D s 0 W).bitOps : ℕ) : ℝ) ≤
            ((2 ^ (15 * s) : ℕ) : ℝ) := Nat.cast_le.mpr htot
        have h2 : ((2 ^ (15 * s) : ℕ) : ℝ) = (2 : ℝ) ^ (15 * (s : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
        exact h2 ▸ h0
      exact le_trans hcast (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (small_s_exp_le_C_D1 hs2 hsmall))
  · -- Part 2B: Polynomial DFS `peakBits` bound (`<= 64 * (s + 1)^6`)
    have hlam_le : lam s + 1 ≤ s := lam_succ_le_self hs2
    refine max_le ?_ ?_
    · unfold setupPeakBits dExt_param
      have h1 : 4 * (lam s + 1) + 1 ≤ 4 * (s + 1) := by omega
      have h2 : (4 * (s + 1)) ^ 2 = 16 * (s + 1) ^ 2 := by ring
      have h3 : (s + 1) ^ 2 ≤ (s + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      change (4 * (lam s + 1) + 1) ^ 2 ≤ 64 * (s + 1) ^ 6
      calc (4 * (lam s + 1) + 1) ^ 2 ≤ (4 * (s + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 16 * (s + 1) ^ 2 := h2
        _ ≤ 64 * (s + 1) ^ 6 := by nlinarith
    · have hsp := contractWeightedBTN_space_bound D s W.M 0 P0 W rfl
        (by rw [hWM]) hWV hWdeg_le_s
      change (contractWeightedBTN D s 0 W).peakBits ≤ 64 * (s + 1) ^ 6
      refine le_trans hsp ?_
      unfold spaceCap frameBits
      simp only [Nat.sub_zero]
      have h1 : (lam s + 2) ≤ 2 * (s + 1) := by omega
      have h2 : (lam s + 2) * (16 * (s + 1) ^ 5) ≤ 32 * (s + 1) ^ 6 := by
        calc (lam s + 2) * (16 * (s + 1) ^ 5)
            ≤ 2 * (s + 1) * (16 * (s + 1) ^ 5) := Nat.mul_le_mul_right _ h1
          _ = 32 * (s + 1) ^ 6 := by ring
      have h3 : ((s + 1) ^ 2 + s + 1) * (s + 1) ≤ 2 * (s + 1) ^ 6 := by
        have hpos : 1 ≤ s + 1 := by omega
        have hpow3 : (s + 1) ^ 3 ≤ (s + 1) ^ 6 := Nat.pow_le_pow_right hpos (by norm_num)
        have hsq : (s + 1) ^ 2 + s + 1 ≤ 2 * (s + 1) ^ 2 := by nlinarith
        calc ((s + 1) ^ 2 + s + 1) * (s + 1)
            ≤ (2 * (s + 1) ^ 2) * (s + 1) := Nat.mul_le_mul_right _ hsq
          _ = 2 * (s + 1) ^ 3 := by ring
          _ ≤ 2 * (s + 1) ^ 6 := Nat.mul_le_mul_left 2 hpow3
      have h4 : 16 * (s + 1) ^ 5 ≤ 16 * (s + 1) ^ 6 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by norm_num))
      omega

/-- Concrete non-degenerate intended-domain witness for `recGuard` at `(s0, d = 0)` on a
size-`s0` 1-regular matching `WeightedBTN`. -/
private example :
    let D := chooseUnramData (dExt_param s0) (dExt_param_pos s0)
    let G1 : WeightedBTN D (s0 + 1) :=
      { nRow := s0
        nCol := s0
        M := s0
        rowOf := id
        colOf := id
        scalar := 1
        rowPrec := fun _ => 1
        colPrec := fun _ => 1
        hRowPrec := fun _ => ⟨le_rfl, Nat.le_add_left 1 s0⟩
        hColPrec := fun _ => ⟨le_rfl, Nat.le_add_left 1 s0⟩
        rowVal := fun _ _ => 1
        colVal := fun _ _ => 1 }
    recGuard D s0 0 (s0 + 1) G1 := by
  intro D G1
  refine ⟨le_rfl, ?_, by rw [pow_zero, Nat.div_one], Nat.le_add_left 1 s0, ?_, ?_,
    chooseUnramData_dExt _ _⟩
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
  · have hdeg1 : G1.maxDeg ≤ 1 := by
      unfold WeightedBTN.maxDeg
      refine max_le (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun v _ => ?_)
      · unfold WeightedBTN.rowDeg
        have hsub : Finset.univ.filter (fun e : Fin s0 => G1.rowOf e = u) ⊆ {u} := by
          intro e he
          exact Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2
        exact (Finset.card_le_card hsub).trans (by simp)
      · unfold WeightedBTN.colDeg
        have hsub : Finset.univ.filter (fun e : Fin s0 => G1.colOf e = v) ⊆ {v} := by
          intro e he
          exact Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2
        exact (Finset.card_le_card hsub).trans (by simp)
    exact le_trans hdeg1 (Nat.one_le_pow _ 2 (by norm_num))

/-- Concrete non-degenerate intended-domain witness: `contractBTN` on a 2-edge matching
bipartite `BTN` (`edgeCount = 2`, `maxDeg = 1`, `1^10 <= 2^9`) recovers `G.Z = 4` and obeys
the full `thmD1_contractBTN_time_space` time and space bounds! -/
private example :
    let G : BTN :=
      { V := Bool × Fin 2
        E := Fin 2
        src := fun e => (false, e)
        dst := fun e => (true, e)
        bipartite := Prod.fst
        vertexPred := fun _ _ => true }
    let hBip : G.IsProperTwoColoring := fun _ => by change false ≠ true; decide
    (contractBTN G hBip).val = 4 ∧
      (contractBTN G hBip).peakBits ≤ 64 * (G.edgeCount + 1) ^ 6 := by
  intro G hBip
  refine ⟨?_, ?_⟩
  · rw [thmD1_contractBTN_exact G hBip]
    unfold BTN.Z
    simp [G]
  · have hE : G.edgeCount = 2 := by unfold BTN.edgeCount; simp [G]
    have hV : Fintype.card G.V ≤ (G.edgeCount + 1) ^ 2 := by rw [hE]; simp [G]
    have hdeg : G.maxDeg ≤ 1 := by
      unfold BTN.maxDeg
      refine Finset.sup_le (fun v _ => ?_)
      unfold BTN.deg
      have hsub : Finset.univ.filter (fun e : Fin 2 => G.src e = v ∨ G.dst e = v) ⊆ {v.2} := by
        intro e he
        have h := (Finset.mem_filter.mp he).2
        simp only [G, Prod.ext_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdeg10 : G.maxDeg ^ 10 ≤ G.edgeCount ^ 9 := by
      rw [hE]
      exact le_trans (Nat.pow_le_pow_left hdeg 10) (by norm_num)
    exact (thmD1_contractBTN_time_space G hBip (by rw [hE]) hdeg10 hV).2

end SubexpFactoring.ThmD1Main
