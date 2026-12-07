module

public import FactoringBTN.MergedBaileyGraph
public import SubexpFactoring.ModeExpansion
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted Bipartite Tensor Networks, Child Construction, and Exact Factorization Eq. (D.16)

This module formalizes OpenAI [378] Appendices D.4.3 and D.4.6 for `p = 2`:

1. **`WeightedBTN D P` & Exact Embedding of Any Bipartite `BTN` (`ofBTN`, `ofBTN_weightedZ`):**
   Generalizes `FactoringBTN.MergedBailey.BTN` to `Fin`-indexed bipartite networks with
   vertex tensors tagged by their creation precisions `1 <= p_c <= P` over `D.UnramQuot p_c`,
   lifted canonically via `D.canonLift` / `D.canonLiftToDVR` (zero composition of entry
   evaluators across recursion depths!).
2. **Degree-0 Vertex Stripping (`stripIsolated`):**
   Absorbs isolated vertices into `scalar`, preserving `weightedZ`, `M`, and `maxDeg`
   while guaranteeing `nRow <= M` and `nCol <= M` inductively at every depth.
3. **Cauchy-Deformed Polynomial `FPolyField` & Shifted Integral Lift `FShiftedDVR` (Eq. (D.8)):**
   Proves `natDegree <= M * (2 * 2^a - 1)`, `FPolyField.eval 0 = D.dvrToField (rawWeightedZDVR G)`,
   and exact coincidence with `FShiftedDVR` over `D.UnramDVR[X]` and `FShiftedEvalQuot` over
   `D.UnramQuot P1`.
4. **General Product-Mode Extraction (`extractCoeff`, `prod_add_sum_eq_sum_extractCoeff`,
   `extractCoeff_dvd_of_mode_dvd`):**
   Purely combinatorial expansion of a product of affine linear forms in formal modes with
   exact `2^(sum w_m beta_m)` divisibility (zero `MvPolynomial` overhead!).
5. **Child Network Constructor (`buildChildBTN`) & Exact Factorization Theorem Eq. (D.16)
   (`exact_child_factorization_d16`):**
   Proves `M_child <= 6 * M / r` (`<= M / 8` for `r = 64`), `maxDeg_child <= max G.maxDeg (2 * 2^a)`,
   retained creation precisions, and the exact identity in `D.UnramQuot P1`:
   `FShiftedEvalQuot G pk P1 t zeta_q = sum_{beta in validModeTuples} prod_{g : Fin r} Z(child g beta)`.
-/

@[expose] public section

namespace SubexpFactoring.ChildFactorization

open scoped BigOperators
open Polynomial FactoringBTN.MergedBailey
open SubexpFactoring.UnramifiedRing SubexpFactoring.CauchyKernel
open SubexpFactoring.CollisionPacking SubexpFactoring.ModeExpansion

/-! ### 1. Ring-Valued Bipartite Tensor Networks (`WeightedBTN`) -/

/-- A `Fin`-indexed bipartite weighted tensor network at working precision `P` over `O / (2^P)`,
with every vertex tensor tagged by its creation precision `1 <= p_c <= P` (OpenAI [378] D.4.1). -/
structure WeightedBTN (D : UnramData 2) (P : ℕ) where
  nRow : ℕ
  nCol : ℕ
  M : ℕ
  rowOf : Fin M → Fin nRow
  colOf : Fin M → Fin nCol
  scalar : D.UnramQuot P
  rowPrec : Fin nRow → ℕ
  colPrec : Fin nCol → ℕ
  hRowPrec : ∀ u, 1 ≤ rowPrec u ∧ rowPrec u ≤ P
  hColPrec : ∀ v, 1 ≤ colPrec v ∧ colPrec v ≤ P
  rowVal : (u : Fin nRow) → ({e : Fin M // rowOf e = u} → Bool) → D.UnramQuot (rowPrec u)
  colVal : (v : Fin nCol) → ({e : Fin M // colOf e = v} → Bool) → D.UnramQuot (colPrec v)

namespace WeightedBTN

variable {D : UnramData 2} {P : ℕ}

def rowDeg (G : WeightedBTN D P) (u : Fin G.nRow) : ℕ :=
  (Finset.univ.filter (fun e : Fin G.M => G.rowOf e = u)).card

def colDeg (G : WeightedBTN D P) (v : Fin G.nCol) : ℕ :=
  (Finset.univ.filter (fun e : Fin G.M => G.colOf e = v)).card

def maxDeg (G : WeightedBTN D P) : ℕ :=
  max (Finset.univ.sup G.rowDeg) (Finset.univ.sup G.colDeg)

lemma rowDeg_le_maxDeg (G : WeightedBTN D P) (u : Fin G.nRow) : G.rowDeg u ≤ G.maxDeg :=
  le_trans (Finset.le_sup (Finset.mem_univ u)) (le_max_left _ _)

lemma colDeg_le_maxDeg (G : WeightedBTN D P) (v : Fin G.nCol) : G.colDeg v ≤ G.maxDeg :=
  le_trans (Finset.le_sup (Finset.mem_univ v)) (le_max_right _ _)

noncomputable def rowProdDVR (G : WeightedBTN D P) (Y : Fin G.M → Bool) : D.UnramDVR :=
  ∏ u : Fin G.nRow, D.canonLiftToDVR (G.rowVal u (fun e => Y e.1))

noncomputable def colProdDVR (G : WeightedBTN D P) (X : Fin G.M → Bool) : D.UnramDVR :=
  ∏ v : Fin G.nCol, D.canonLiftToDVR (G.colVal v (fun e => X e.1))

noncomputable def rawWeightedZDVR (G : WeightedBTN D P) : D.UnramDVR :=
  ∑ x : Fin G.M → Bool, G.rowProdDVR x * G.colProdDVR x

noncomputable def rawWeightedZAt (G : WeightedBTN D P) (P1 : ℕ) : D.UnramQuot P1 :=
  ∑ x : Fin G.M → Bool,
    (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => x e.1))) *
    (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => x e.1)))

noncomputable abbrev rawWeightedZ (G : WeightedBTN D P) : D.UnramQuot P :=
  G.rawWeightedZAt P

noncomputable def weightedZ (G : WeightedBTN D P) : D.UnramQuot P :=
  G.scalar * G.rawWeightedZ

lemma dvrToQuot_rowProdDVR (G : WeightedBTN D P) {P1 : ℕ} (hP1 : 1 ≤ P1) (Y : Fin G.M → Bool) :
    D.dvrToQuot P1 (G.rowProdDVR Y) =
      ∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => Y e.1)) := by
  unfold rowProdDVR
  rw [map_prod]
  exact Finset.prod_congr rfl (fun u _ => D.dvrToQuot_canonLiftToDVR hP1 _)

lemma dvrToQuot_colProdDVR (G : WeightedBTN D P) {P1 : ℕ} (hP1 : 1 ≤ P1) (X : Fin G.M → Bool) :
    D.dvrToQuot P1 (G.colProdDVR X) =
      ∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => X e.1)) := by
  unfold colProdDVR
  rw [map_prod]
  exact Finset.prod_congr rfl (fun v _ => D.dvrToQuot_canonLiftToDVR hP1 _)

theorem dvrToQuot_rawWeightedZDVR (G : WeightedBTN D P) {P1 : ℕ} (hP1 : 1 ≤ P1) :
    D.dvrToQuot P1 G.rawWeightedZDVR = G.rawWeightedZAt P1 := by
  unfold rawWeightedZDVR rawWeightedZAt
  rw [map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, G.dvrToQuot_rowProdDVR hP1, G.dvrToQuot_colProdDVR hP1]

end WeightedBTN

/-! ### 2. Exact Embedding of Any Bipartite `BTN` into `WeightedBTN D P` -/

lemma canonLift_zero (D : UnramData 2) {P0 P1 : ℕ} :
    D.canonLift (P0 := P0) (P1 := P1) 0 = 0 := by
  unfold UnramData.canonLift UnramData.ofCoordsQuot
  have hsum : (∑ i : Fin D.dExt,
      Polynomial.monomial i.val ((D.coordsQuot P0 0 i).val : ZMod (2 ^ P1))) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hc : D.coordsQuot P0 0 i = 0 := by simp [UnramData.coordsQuot]
    rw [hc]
    have : NeZero (2 ^ P0) := ⟨pow_ne_zero P0 (by norm_num)⟩
    simp only [ZMod.val_zero, Nat.cast_zero, Polynomial.monomial_zero_right]
  rw [hsum, map_zero]

lemma canonLift_one (D : UnramData 2) {P0 P1 : ℕ} (hP0 : 1 ≤ P0) :
    D.canonLift (P0 := P0) (P1 := P1) 1 = 1 := by
  have hone : ∀ Q : ℕ, (1 : D.UnramQuot Q) =
      D.ofCoordsQuot Q (fun i : Fin D.dExt => if i.val = 0 then (1 : ZMod (2 ^ Q)) else 0) := by
    intro Q
    unfold UnramData.ofCoordsQuot
    rw [Finset.sum_eq_single (⟨0, D.deg_pos⟩ : Fin D.dExt)]
    · simp
    · intro i _ hne
      have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [h0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h1 : D.coordsQuot P0 1 = fun i : Fin D.dExt => if i.val = 0 then (1 : ZMod (2 ^ P0)) else 0 := by
    funext i
    rw [hone P0, D.coordsQuot_ofCoordsQuot hP0]
  unfold UnramData.canonLift
  rw [h1, hone P1]
  congr 1
  funext i
  have : NeZero (2 ^ P0) := ⟨pow_ne_zero P0 (by norm_num)⟩
  have h2gt : 1 < 2 ^ P0 := one_lt_pow₀ (by norm_num) (by omega)
  have : Fact (1 < 2 ^ P0) := ⟨h2gt⟩
  by_cases hi : i.val = 0
  · simp [hi, ZMod.val_one]
  · simp [hi]

theorem coordsQuot_natCast_zero (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (n : ℕ) (hn : n < 2 ^ P) :
    (D.coordsQuot P (n : D.UnramQuot P) ⟨0, D.deg_pos⟩).val = n := by
  have hcast : (n : D.UnramQuot P) =
      D.ofCoordsQuot P (fun i : Fin D.dExt => if i.val = 0 then (n : ZMod (2 ^ P)) else 0) := by
    unfold UnramData.ofCoordsQuot
    rw [Finset.sum_eq_single (⟨0, D.deg_pos⟩ : Fin D.dExt)]
    · simp
    · intro i _ hne
      have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [h0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hcast, D.coordsQuot_ofCoordsQuot hP]
  simp only [↓reduceIte]
  have : NeZero (2 ^ P) := ⟨pow_ne_zero P (by norm_num)⟩
  exact ZMod.val_natCast_of_lt hn

def btnRowSet (G : BTN) : Finset G.V := Finset.univ.filter (fun v : G.V => G.bipartite v = false)
def btnColSet (G : BTN) : Finset G.V := Finset.univ.filter (fun v : G.V => G.bipartite v = true)

noncomputable def btnRowEquiv (G : BTN) : {v : G.V // v ∈ btnRowSet G} ≃ Fin (btnRowSet G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (btnRowSet G))

noncomputable def btnColEquiv (G : BTN) : {v : G.V // v ∈ btnColSet G} ≃ Fin (btnColSet G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (btnColSet G))

noncomputable def btnEdgeEquiv (G : BTN) : G.E ≃ Fin G.edgeCount :=
  Fintype.equivFin G.E

def btnRowEnd (G : BTN) (hBip : G.IsProperTwoColoring) (e : G.E) : {v : G.V // v ∈ btnRowSet G} :=
  if h : G.bipartite (G.src e) = false then
    ⟨G.src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  else
    ⟨G.dst e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hne := hBip e
      cases h1 : G.bipartite (G.src e) <;> cases h2 : G.bipartite (G.dst e) <;> simp_all⟩⟩

def btnColEnd (G : BTN) (hBip : G.IsProperTwoColoring) (e : G.E) : {v : G.V // v ∈ btnColSet G} :=
  if h : G.bipartite (G.src e) = false then
    ⟨G.dst e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hne := hBip e
      cases h1 : G.bipartite (G.src e) <;> cases h2 : G.bipartite (G.dst e) <;> simp_all⟩⟩
  else
    ⟨G.src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      cases h1 : G.bipartite (G.src e) <;> simp_all⟩⟩

/-- Embed ANY bipartite `BTN` `G` (`G.IsProperTwoColoring`) into a `Fin`-indexed `WeightedBTN D P`
at precision `P >= 1` with `{0, 1}` vertex weights. -/
noncomputable def ofBTN (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P)
    (G : BTN) (hBip : G.IsProperTwoColoring) : WeightedBTN D P where
  nRow := (btnRowSet G).card
  nCol := (btnColSet G).card
  M := G.edgeCount
  rowOf e := btnRowEquiv G (btnRowEnd G hBip ((btnEdgeEquiv G).symm e))
  colOf e := btnColEquiv G (btnColEnd G hBip ((btnEdgeEquiv G).symm e))
  scalar := 1
  rowPrec _ := P
  colPrec _ := P
  hRowPrec _ := ⟨hP, le_rfl⟩
  hColPrec _ := ⟨hP, le_rfl⟩
  rowVal u f :=
    let v := ((btnRowEquiv G).symm u).1
    let g : G.incidentEdges v → Bool := fun e =>
      f ⟨btnEdgeEquiv G e.1, by
        have hv : G.bipartite v = false := (Finset.mem_filter.mp ((btnRowEquiv G).symm u).2).2
        have hinc : G.src e.1 = v ∨ G.dst e.1 = v := (Finset.mem_filter.mp e.2).2
        have hre : (btnRowEnd G hBip e.1).1 = v := by
          unfold btnRowEnd
          rcases hinc with hs | hd
          · have hsf : G.bipartite (G.src e.1) = false := by rw [hs]; exact hv
            rw [dite_eq_left hsf]; exact hs
          · have hne := hBip e.1
            have hst : ¬ (G.bipartite (G.src e.1) = false) := by
              intro hsf; apply hne; rw [hsf, hd, hv]
            rw [dite_eq_right hst]; exact hd
        rw [(btnEdgeEquiv G).symm_apply_apply]
        have : btnRowEnd G hBip e.1 = (btnRowEquiv G).symm u := Subtype.ext hre
        rw [this, (btnRowEquiv G).apply_symm_apply]⟩
    if G.vertexPred v g then 1 else 0
  colVal u f :=
    let v := ((btnColEquiv G).symm u).1
    let g : G.incidentEdges v → Bool := fun e =>
      f ⟨btnEdgeEquiv G e.1, by
        have hv : G.bipartite v = true := (Finset.mem_filter.mp ((btnColEquiv G).symm u).2).2
        have hinc : G.src e.1 = v ∨ G.dst e.1 = v := (Finset.mem_filter.mp e.2).2
        have hce : (btnColEnd G hBip e.1).1 = v := by
          unfold btnColEnd
          rcases hinc with hs | hd
          · have hst : ¬ (G.bipartite (G.src e.1) = false) := by rw [hs, hv]; decide
            rw [dite_eq_right hst]; exact hs
          · have hne := hBip e.1
            have hsf : G.bipartite (G.src e.1) = false := by
              cases h1 : G.bipartite (G.src e.1)
              · rfl
              · exfalso; apply hne; rw [h1, hd, hv]
            rw [dite_eq_left hsf]; exact hd
        rw [(btnEdgeEquiv G).symm_apply_apply]
        have : btnColEnd G hBip e.1 = (btnColEquiv G).symm u := Subtype.ext hce
        rw [this, (btnColEquiv G).apply_symm_apply]⟩
    if G.vertexPred v g then 1 else 0

lemma ofBTN_M (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (G : BTN) (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).M = G.edgeCount := rfl

lemma ofBTN_nRow_add_nCol (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (G : BTN)
    (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).nRow + (ofBTN D hP G hBip).nCol = Fintype.card G.V := by
  change (btnRowSet G).card + (btnColSet G).card = Fintype.card G.V
  have hdisj : Disjoint (btnRowSet G) (btnColSet G) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [btnRowSet, btnColSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion : btnRowSet G ∪ btnColSet G = Finset.univ := by
    ext v; simp only [btnRowSet, btnColSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases G.bipartite v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma ofBTN_maxDeg_le (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (G : BTN)
    (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).maxDeg ≤ G.maxDeg := by
  unfold WeightedBTN.maxDeg
  refine max_le (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun u _ => ?_)
  · let v := ((btnRowEquiv G).symm u).1
    have hdeg_le : (ofBTN D hP G hBip).rowDeg u ≤ G.deg v := by
      unfold WeightedBTN.rowDeg BTN.deg BTN.incidentEdges incidentSet
      refine Finset.card_le_card_of_injOn (fun e => (btnEdgeEquiv G).symm e) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have h1 : (btnRowEnd G hBip ((btnEdgeEquiv G).symm e)).1 = v := by
          have := congrArg (fun x => ((btnRowEquiv G).symm x).1) he
          simpa [ofBTN, v] using this
        unfold btnRowEnd at h1
        split_ifs at h1
        · exact Or.inl h1
        · exact Or.inr h1
      · intro e1 _ e2 _ h; exact (btnEdgeEquiv G).symm.injective h
    exact le_trans hdeg_le (Finset.le_sup (f := G.deg) (Finset.mem_univ v))
  · let v := ((btnColEquiv G).symm u).1
    have hdeg_le : (ofBTN D hP G hBip).colDeg u ≤ G.deg v := by
      unfold WeightedBTN.colDeg BTN.deg BTN.incidentEdges incidentSet
      refine Finset.card_le_card_of_injOn (fun e => (btnEdgeEquiv G).symm e) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have h1 : (btnColEnd G hBip ((btnEdgeEquiv G).symm e)).1 = v := by
          have := congrArg (fun x => ((btnColEquiv G).symm x).1) he
          simpa [ofBTN, v] using this
        unfold btnColEnd at h1
        split_ifs at h1
        · exact Or.inr h1
        · exact Or.inl h1
      · intro e1 _ e2 _ h; exact (btnEdgeEquiv G).symm.injective h
    exact le_trans hdeg_le (Finset.le_sup (f := G.deg) (Finset.mem_univ v))

/-- **Exact Embedding Theorem:** The weighted partition function of `ofBTN D hP G hBip` equals
`(G.Z : D.UnramQuot P)`. -/
theorem ofBTN_weightedZ (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P)
    (G : BTN) (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).weightedZ = (G.Z : D.UnramQuot P) := by
  have hcl : ∀ b : Bool, D.canonLift (P0 := P) (P1 := P) (if b then (1 : D.UnramQuot P) else 0) =
      if b then 1 else 0 := by
    intro b; cases b
    · simpa using canonLift_zero D (P0 := P) (P1 := P)
    · simpa using canonLift_one D (P0 := P) (P1 := P) hP
  unfold WeightedBTN.weightedZ WeightedBTN.rawWeightedZ WeightedBTN.rawWeightedZAt
  change 1 * ∑ x : Fin G.edgeCount → Bool, _ = (G.Z : D.UnramQuot P)
  rw [one_mul]
  let eqAssign : (G.E → Bool) ≃ (Fin G.edgeCount → Bool) :=
    Equiv.arrowCongr (btnEdgeEquiv G) (Equiv.refl Bool)
  rw [← Equiv.sum_comp eqAssign]
  have hterm : ∀ x : G.E → Bool,
      (∏ u : Fin (ofBTN D hP G hBip).nRow,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1))) *
      (∏ u : Fin (ofBTN D hP G hBip).nCol,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1))) =
        if ∀ v : G.V, G.vertexPred v (G.restrict x (G.incidentEdges v)) = true then 1 else 0 := by
    intro x
    have hrow_prod :
        ∏ u : Fin (ofBTN D hP G hBip).nRow,
            D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1)) =
          ∏ v ∈ btnRowSet G, if G.vertexPred v (G.restrict x (G.incidentEdges v)) = true then (1 : D.UnramQuot P) else 0 := by
      have h1 : ∀ u : Fin (btnRowSet G).card,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1)) =
            if G.vertexPred ((btnRowEquiv G).symm u).1
                (G.restrict x (G.incidentEdges ((btnRowEquiv G).symm u).1)) = true
            then (1 : D.UnramQuot P) else 0 := by
        intro u
        dsimp only [ofBTN]
        rw [hcl]
        have hf : (fun e : G.incidentEdges ((btnRowEquiv G).symm u).1 => eqAssign x (btnEdgeEquiv G e.1)) =
            G.restrict x (G.incidentEdges ((btnRowEquiv G).symm u).1) := by
          funext e; simp [eqAssign, BTN.restrict]
        simp [hf]
      change ∏ u : Fin (btnRowSet G).card, _ = _
      simp_rw [h1]
      rw [← Finset.prod_attach (btnRowSet G)]
      exact Equiv.prod_comp (btnRowEquiv G).symm
        (fun v : {v // v ∈ btnRowSet G} =>
          if G.vertexPred v.1 (G.restrict x (G.incidentEdges v.1)) = true then (1 : D.UnramQuot P) else 0)
    have hcol_prod :
        ∏ u : Fin (ofBTN D hP G hBip).nCol,
            D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1)) =
          ∏ v ∈ btnColSet G, if G.vertexPred v (G.restrict x (G.incidentEdges v)) = true then (1 : D.UnramQuot P) else 0 := by
      have h1 : ∀ u : Fin (btnColSet G).card,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1)) =
            if G.vertexPred ((btnColEquiv G).symm u).1
                (G.restrict x (G.incidentEdges ((btnColEquiv G).symm u).1)) = true
            then (1 : D.UnramQuot P) else 0 := by
        intro u
        dsimp only [ofBTN]
        rw [hcl]
        have hf : (fun e : G.incidentEdges ((btnColEquiv G).symm u).1 => eqAssign x (btnEdgeEquiv G e.1)) =
            G.restrict x (G.incidentEdges ((btnColEquiv G).symm u).1) := by
          funext e; simp [eqAssign, BTN.restrict]
        simp [hf]
      change ∏ u : Fin (btnColSet G).card, _ = _
      simp_rw [h1]
      rw [← Finset.prod_attach (btnColSet G)]
      exact Equiv.prod_comp (btnColEquiv G).symm
        (fun v : {v // v ∈ btnColSet G} =>
          if G.vertexPred v.1 (G.restrict x (G.incidentEdges v.1)) = true then (1 : D.UnramQuot P) else 0)
    rw [hrow_prod, hcol_prod]
    have hdisj : Disjoint (btnRowSet G) (btnColSet G) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [btnRowSet, btnColSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      rw [hv1] at hv2; cases hv2
    have hunion : btnRowSet G ∪ btnColSet G = Finset.univ := by
      ext v; simp only [btnRowSet, btnColSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases G.bipartite v <;> simp
    rw [← Finset.prod_union hdisj, hunion]
    by_cases hall : ∀ v : G.V, G.vertexPred v (G.restrict x (G.incidentEdges v)) = true
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun v _ => by rw [ite_eq_left (hall v)])
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨v0, hv0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ v0) (by rw [ite_eq_right hv0])
  change ∑ x : G.E → Bool,
      (∏ u : Fin (ofBTN D hP G hBip).nRow,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1))) *
      (∏ u : Fin (ofBTN D hP G hBip).nCol,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1))) = _
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp [BTN.Z]

/-! ### 3. Isolated-Vertex Stripping (`stripIsolated`) -/

def stripActRow {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nRow) :=
  Finset.univ.filter (fun u : Fin G.nRow => 0 < G.rowDeg u)

def stripIsoRow {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nRow) :=
  Finset.univ.filter (fun u : Fin G.nRow => G.rowDeg u = 0)

def stripActCol {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nCol) :=
  Finset.univ.filter (fun v : Fin G.nCol => 0 < G.colDeg v)

def stripIsoCol {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nCol) :=
  Finset.univ.filter (fun v : Fin G.nCol => G.colDeg v = 0)

noncomputable def stripRowEquiv {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    {u : Fin G.nRow // u ∈ stripActRow G} ≃ Fin (stripActRow G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (stripActRow G))

noncomputable def stripColEquiv {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    {v : Fin G.nCol // v ∈ stripActCol G} ≃ Fin (stripActCol G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (stripActCol G))

/-- Strip all degree-0 vertices from a `WeightedBTN D P`, absorbing their constant tensor values
into `scalar`. Preserves `weightedZ`, `M`, and `maxDeg` while guaranteeing `nRow <= M` and `nCol <= M`. -/
noncomputable def stripIsolated {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : WeightedBTN D P where
  nRow := (stripActRow G).card
  nCol := (stripActCol G).card
  M := G.M
  rowOf e := stripRowEquiv G ⟨G.rowOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
  colOf e := stripColEquiv G ⟨G.colOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
  scalar := G.scalar *
    (∏ u ∈ stripIsoRow G, D.canonLift (P1 := P) (G.rowVal u (fun _ => false))) *
    (∏ v ∈ stripIsoCol G, D.canonLift (P1 := P) (G.colVal v (fun _ => false)))
  rowPrec u := G.rowPrec ((stripRowEquiv G).symm u).1
  colPrec v := G.colPrec ((stripColEquiv G).symm v).1
  hRowPrec u := G.hRowPrec ((stripRowEquiv G).symm u).1
  hColPrec v := G.hColPrec ((stripColEquiv G).symm v).1
  rowVal u f :=
    G.rowVal ((stripRowEquiv G).symm u).1 (fun e => f ⟨e.1, by
      have hsub : (⟨G.rowOf e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
          {x // x ∈ stripActRow G}) = (stripRowEquiv G).symm u := Subtype.ext e.2
      change stripRowEquiv G _ = u
      rw [hsub, (stripRowEquiv G).apply_symm_apply]⟩)
  colVal v f :=
    G.colVal ((stripColEquiv G).symm v).1 (fun e => f ⟨e.1, by
      have hsub : (⟨G.colOf e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
          {x // x ∈ stripActCol G}) = (stripColEquiv G).symm v := Subtype.ext e.2
      change stripColEquiv G _ = v
      rw [hsub, (stripColEquiv G).apply_symm_apply]⟩)

lemma stripIsolated_M {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).M = G.M := rfl

lemma stripIsolated_nRow_le {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).nRow ≤ G.M := by
  change (stripActRow G).card ≤ G.M
  have h1 : (stripActRow G).card ≤ ∑ u ∈ stripActRow G, G.rowDeg u := by
    calc (stripActRow G).card = ∑ _u ∈ stripActRow G, 1 := by simp
      _ ≤ ∑ u ∈ stripActRow G, G.rowDeg u :=
          Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
  have h2 : ∑ u ∈ stripActRow G, G.rowDeg u ≤ ∑ u : Fin G.nRow, G.rowDeg u :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ u : Fin G.nRow, G.rowDeg u = G.M := by
    unfold WeightedBTN.rowDeg
    have h := Finset.card_eq_sum_card_fiberwise (f := G.rowOf)
      (s := (Finset.univ : Finset (Fin G.M))) (t := (Finset.univ : Finset (Fin G.nRow)))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  omega

lemma stripIsolated_nCol_le {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).nCol ≤ G.M := by
  change (stripActCol G).card ≤ G.M
  have h1 : (stripActCol G).card ≤ ∑ v ∈ stripActCol G, G.colDeg v := by
    calc (stripActCol G).card = ∑ _v ∈ stripActCol G, 1 := by simp
      _ ≤ ∑ v ∈ stripActCol G, G.colDeg v :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
  have h2 : ∑ v ∈ stripActCol G, G.colDeg v ≤ ∑ v : Fin G.nCol, G.colDeg v :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ v : Fin G.nCol, G.colDeg v = G.M := by
    unfold WeightedBTN.colDeg
    have h := Finset.card_eq_sum_card_fiberwise (f := G.colOf)
      (s := (Finset.univ : Finset (Fin G.M))) (t := (Finset.univ : Finset (Fin G.nCol)))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  omega

lemma stripIsolated_maxDeg_le {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).maxDeg ≤ G.maxDeg := by
  unfold WeightedBTN.maxDeg
  refine max_le (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun v _ => ?_)
  · let u' : Fin (stripActRow G).card := u
    have heq : (stripIsolated G).rowDeg u = G.rowDeg ((stripRowEquiv G).symm u').1 := by
      unfold WeightedBTN.rowDeg
      refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg (fun x => ((stripRowEquiv G).symm x).1) h
        simpa [stripIsolated, u'] using h1
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hsub : (⟨G.rowOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
            {x // x ∈ stripActRow G}) = (stripRowEquiv G).symm u' := Subtype.ext h
        change stripRowEquiv G _ = u'
        rw [hsub, (stripRowEquiv G).apply_symm_apply]
    rw [heq]; exact G.rowDeg_le_maxDeg _
  · let v' : Fin (stripActCol G).card := v
    have heq : (stripIsolated G).colDeg v = G.colDeg ((stripColEquiv G).symm v').1 := by
      unfold WeightedBTN.colDeg
      refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg (fun x => ((stripColEquiv G).symm x).1) h
        simpa [stripIsolated, v'] using h1
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hsub : (⟨G.colOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
            {x // x ∈ stripActCol G}) = (stripColEquiv G).symm v' := Subtype.ext h
        change stripColEquiv G _ = v'
        rw [hsub, (stripColEquiv G).apply_symm_apply]
    rw [heq]; exact G.colDeg_le_maxDeg _

theorem stripIsolated_weightedZ {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).weightedZ = G.weightedZ := by
  have hRowSplit : ∀ x : Fin G.M → Bool,
      ∏ u : Fin G.nRow, D.canonLift (P1 := P) (G.rowVal u (fun e => x e.1)) =
        (∏ u ∈ stripIsoRow G, D.canonLift (P1 := P) (G.rowVal u (fun _ => false))) *
        (∏ u : Fin (stripIsolated G).nRow,
            D.canonLift (P1 := P) ((stripIsolated G).rowVal u (fun e => x e.1))) := by
    intro x
    have hdisj : Disjoint (stripIsoRow G) (stripActRow G) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [stripIsoRow, stripActRow, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : stripIsoRow G ∪ stripActRow G = Finset.univ := by
      ext u; simp only [stripIsoRow, stripActRow, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl (fun u hu => ?_)
      have h0 : G.rowDeg u = 0 := (Finset.mem_filter.mp hu).2
      have hfn : (fun e : {e : Fin G.M // G.rowOf e = u} => x e.1) = (fun _ => false) := by
        funext e; exfalso
        have hpos : 0 < G.rowDeg u :=
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        omega
      rw [hfn]
    · rw [← Finset.prod_attach (stripActRow G)]
      exact (Equiv.prod_comp (stripRowEquiv G).symm (fun u : {u // u ∈ stripActRow G} =>
        D.canonLift (P1 := P) (G.rowVal u.1 (fun e => x e.1)))).symm
  have hColSplit : ∀ x : Fin G.M → Bool,
      ∏ v : Fin G.nCol, D.canonLift (P1 := P) (G.colVal v (fun e => x e.1)) =
        (∏ v ∈ stripIsoCol G, D.canonLift (P1 := P) (G.colVal v (fun _ => false))) *
        (∏ v : Fin (stripIsolated G).nCol,
            D.canonLift (P1 := P) ((stripIsolated G).colVal v (fun e => x e.1))) := by
    intro x
    have hdisj : Disjoint (stripIsoCol G) (stripActCol G) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [stripIsoCol, stripActCol, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : stripIsoCol G ∪ stripActCol G = Finset.univ := by
      ext v; simp only [stripIsoCol, stripActCol, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      have h0 : G.colDeg v = 0 := (Finset.mem_filter.mp hv).2
      have hfn : (fun e : {e : Fin G.M // G.colOf e = v} => x e.1) = (fun _ => false) := by
        funext e; exfalso
        have hpos : 0 < G.colDeg v :=
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        omega
      rw [hfn]
    · rw [← Finset.prod_attach (stripActCol G)]
      exact (Equiv.prod_comp (stripColEquiv G).symm (fun v : {v // v ∈ stripActCol G} =>
        D.canonLift (P1 := P) (G.colVal v.1 (fun e => x e.1)))).symm
  unfold WeightedBTN.weightedZ WeightedBTN.rawWeightedZ WeightedBTN.rawWeightedZAt
  change (G.scalar * _ * _) * ∑ x : Fin G.M → Bool, _ = G.scalar * ∑ x : Fin G.M → Bool, _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hRowSplit x, hColSplit x]
  ring

/-! ### 4. Deformed Polynomial `FPolyField` and Shifted Integral Polynomial `FShiftedDVR` (Eq. (D.8)) -/

/-- Affine bit indicator `aff false z = 1 - z`, `aff true z = z`. -/
def aff {R : Type*} [Ring R] (b : Bool) (z : R) : R :=
  if b then z else 1 - z

lemma aff_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (b : Bool) (z : R) :
    φ (aff b z) = aff b (φ z) := by
  cases b <;> simp [aff]

lemma aff_natDegree_le {R : Type*} [Ring R] (b : Bool) (P : R[X]) :
    (aff b P).natDegree ≤ P.natDegree := by
  cases b
  · simp only [aff, Bool.false_eq_true, ↓reduceIte]
    exact (Polynomial.natDegree_sub_le 1 P).trans (by simp)
  · simp [aff]

section DeformedPoly

variable {D : UnramData 2} {P r a : ℕ}
variable (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)

noncomputable def WRowField (e : Fin G.M) (xBits : Fin G.M → Bool) : D.UnramField[X] :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e),
    if xBits e' then
      (WPoly 2 a ((pk.edgeSlot e').val - (pk.edgeSlot e).val)).map (AdjoinRoot.of D.fRat)
    else 0

noncomputable def FPolyField : D.UnramField[X] :=
  ∑ xBits : Fin G.M → Bool, ∑ yBits : Fin G.M → Bool,
    C (D.dvrToField (G.rowProdDVR yBits * G.colProdDVR xBits)) *
      ∏ e : Fin G.M, aff (yBits e) (WRowField G pk e xBits)

noncomputable def WRowShiftedDVR (t : ℤ) (e : Fin G.M) (xBits : Fin G.M → Bool) : D.UnramDVR[X] :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e),
    if xBits e' then WShiftedDVR D a t ((pk.edgeSlot e').val - (pk.edgeSlot e).val) else 0

noncomputable def FShiftedDVR (t : ℤ) : D.UnramDVR[X] :=
  ∑ xBits : Fin G.M → Bool, ∑ yBits : Fin G.M → Bool,
    C (G.rowProdDVR yBits * G.colProdDVR xBits) *
      ∏ e : Fin G.M, aff (yBits e) (WRowShiftedDVR G pk t e xBits)

noncomputable def WRowShiftedQuot (P1 : ℕ) (t : ℤ) (ζq : D.UnramQuot P1)
    (e : Fin G.M) (xBits : Fin G.M → Bool) : D.UnramQuot P1 :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e),
    if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val - (pk.edgeSlot e).val)).eval ζq else 0

noncomputable def FShiftedEvalQuot (P1 : ℕ) (t : ℤ) (ζq : D.UnramQuot P1) : D.UnramQuot P1 :=
  ∑ xBits : Fin G.M → Bool, ∑ yBits : Fin G.M → Bool,
    (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
    (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
      ∏ e : Fin G.M, aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits)

theorem FPolyField_natDegree_le :
    (FPolyField G pk).natDegree ≤ G.M * (2 * 2 ^ a - 1) := by
  unfold FPolyField
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun xBits _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun yBits _ => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ e : Fin G.M, (aff (yBits e) (WRowField G pk e xBits)).natDegree
      ≤ ∑ _e : Fin G.M, (2 * 2 ^ a - 1) := by
        refine Finset.sum_le_sum (fun e _ => (aff_natDegree_le _ _).trans ?_)
        unfold WRowField
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e' _ => ?_)
        change (if xBits e' then _ else (0 : D.UnramField[X])).natDegree ≤ _
        split_ifs
        · refine (Polynomial.natDegree_map_le).trans ?_
          rw [WPoly_natDegree Nat.prime_two
            (sub_mem_gridS (pk.edgeSlot e).isLt (pk.edgeSlot e').isLt)]
        · simp
    _ = G.M * (2 * 2 ^ a - 1) := by simp

theorem FPolyField_eval_zero :
    (FPolyField G pk).eval 0 = D.dvrToField G.rawWeightedZDVR := by
  have hrow0 : ∀ (e : Fin G.M) (xBits : Fin G.M → Bool),
      (WRowField G pk e xBits).eval 0 = if xBits e then 1 else 0 := by
    intro e xBits
    unfold WRowField
    change evalRingHom (0 : D.UnramField) _ = _
    rw [map_sum]
    rw [Finset.sum_eq_single e]
    · split_ifs
      · change ((WPoly 2 a _).map (AdjoinRoot.of D.fRat)).eval 0 = 1
        rw [sub_self, ← map_zero (AdjoinRoot.of D.fRat), Polynomial.eval_map_apply,
          WPoly_eval_zero Nat.prime_two (zero_mem_gridS Nat.prime_two a)]
        simp
      · simp
    · intro e' he' hne
      have hpkt : pk.edgePkt e' = pk.edgePkt e := (Finset.mem_filter.mp he').2
      have hslot_ne : pk.edgeSlot e' ≠ pk.edgeSlot e := by
        intro hs; exact hne (pk.edge_inj (Prod.ext hpkt hs))
      have hd_ne : ((pk.edgeSlot e').val : ℤ) - ((pk.edgeSlot e).val : ℤ) ≠ 0 := by
        intro h0; exact hslot_ne (Fin.ext (by omega))
      split_ifs
      · change ((WPoly 2 a _).map (AdjoinRoot.of D.fRat)).eval 0 = 0
        rw [← map_zero (AdjoinRoot.of D.fRat), Polynomial.eval_map_apply,
          WPoly_eval_zero Nat.prime_two
            (sub_mem_gridS (pk.edgeSlot e).isLt (pk.edgeSlot e').isLt)]
        simp [hd_ne]
      · simp
    · intro hnot
      have hmem : e ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩
      exact absurd hmem hnot
  unfold FPolyField WeightedBTN.rawWeightedZDVR
  change evalRingHom (0 : D.UnramField) _ = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun xBits _ => ?_)
  rw [map_sum]
  rw [Finset.sum_eq_single xBits]
  · change (C (D.dvrToField (G.rowProdDVR xBits * G.colProdDVR xBits)) * _).eval 0 = _
    rw [eval_mul, eval_C, eval_prod]
    have hprod1 : ∏ e : Fin G.M, (aff (xBits e) (WRowField G pk e xBits)).eval 0 = 1 := by
      refine Finset.prod_eq_one (fun e _ => ?_)
      change evalRingHom (0 : D.UnramField) (aff (xBits e) (WRowField G pk e xBits)) = 1
      rw [aff_map]
      change aff (xBits e) ((WRowField G pk e xBits).eval 0) = 1
      rw [hrow0]
      cases xBits e <;> simp [aff]
    rw [hprod1, mul_one]
  · intro yBits _ hYX
    change (C (D.dvrToField (G.rowProdDVR yBits * G.colProdDVR xBits)) * _).eval 0 = 0
    rw [eval_mul, eval_C, eval_prod]
    have hex : ∃ e : Fin G.M, yBits e ≠ xBits e := by
      by_contra hall; push Not at hall; exact hYX (funext hall)
    rcases hex with ⟨e0, he0⟩
    have hprod0 : ∏ e : Fin G.M, (aff (yBits e) (WRowField G pk e xBits)).eval 0 = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
      change evalRingHom (0 : D.UnramField) (aff (yBits e0) (WRowField G pk e0 xBits)) = 0
      rw [aff_map]
      change aff (yBits e0) ((WRowField G pk e0 xBits).eval 0) = 0
      rw [hrow0]
      cases h1 : yBits e0 <;> cases h2 : xBits e0 <;> simp_all [aff]
    rw [hprod0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ xBits) hnot

theorem FShiftedDVR_map_field {t : ℤ} (ht : t ∈ gridS 2 a) :
    (FShiftedDVR G pk t).map D.dvrToField =
      (FPolyField G pk).comp (C (t : D.UnramField) + C ((2 ^ (a + 1) : ℕ) : D.UnramField) * Polynomial.X) := by
  have hW_map : ∀ (e : Fin G.M) (xBits : Fin G.M → Bool),
      (WRowShiftedDVR G pk t e xBits).map D.dvrToField =
        (WRowField G pk e xBits).comp
          (C (t : D.UnramField) + C ((2 ^ (a + 1) : ℕ) : D.UnramField) * Polynomial.X) := by
    intro e xBits
    unfold WRowShiftedDVR WRowField
    rw [Polynomial.map_sum, Polynomial.sum_comp]
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    split_ifs
    · have hcomp : D.dvrToField.comp (AdjoinRoot.of D.fZLoc) =
          (AdjoinRoot.of D.fRat).comp (ZLoc 2).subtype := by
        ext q; simp [UnramData.dvrToField]
      have hd := sub_mem_gridS (pk.edgeSlot e).isLt (pk.edgeSlot e').isLt
      unfold WShiftedDVR
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, WShiftedZLoc_map_eq 2 a ht hd]
      unfold WShifted
      rw [Polynomial.map_comp]
      congr 1
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
        map_intCast, map_natCast]
    · simp
  unfold FShiftedDVR FPolyField
  rw [Polynomial.map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl (fun xBits _ => ?_)
  rw [Polynomial.map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl (fun yBits _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl (fun e _ => ?_)
  cases yBits e
  · simp only [aff, Bool.false_eq_true, ↓reduceIte, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.sub_comp, Polynomial.one_comp, hW_map]
  · simp only [aff, ↓reduceIte, hW_map]

theorem FShiftedDVR_map_quot_eval {P1 : ℕ} (hP1 : 1 ≤ P1) (t : ℤ) (ζq : D.UnramQuot P1) :
    ((FShiftedDVR G pk t).map (D.dvrToQuot P1)).eval ζq = FShiftedEvalQuot G pk P1 t ζq := by
  let φ : D.UnramDVR[X] →+* D.UnramQuot P1 := (evalRingHom ζq).comp (Polynomial.mapRingHom (D.dvrToQuot P1))
  change φ (FShiftedDVR G pk t) = FShiftedEvalQuot G pk P1 t ζq
  unfold FShiftedDVR FShiftedEvalQuot
  rw [map_sum]
  refine Finset.sum_congr rfl (fun xBits _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun yBits _ => ?_)
  rw [map_mul]
  have hC : φ (C (G.rowProdDVR yBits * G.colProdDVR xBits)) =
      (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
      (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) := by
    change ((C (G.rowProdDVR yBits * G.colProdDVR xBits)).map (D.dvrToQuot P1)).eval ζq = _
    rw [Polynomial.map_C, eval_C, map_mul, G.dvrToQuot_rowProdDVR hP1, G.dvrToQuot_colProdDVR hP1]
  rw [hC]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  rw [aff_map]
  congr 1
  unfold WRowShiftedDVR WRowShiftedQuot
  rw [map_sum]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  split_ifs
  · rfl
  · exact map_zero φ

theorem FShiftedDVR_natDegree_le {t : ℤ} (ht : t ∈ gridS 2 a) :
    (FShiftedDVR G pk t).natDegree ≤ G.M * (2 * 2 ^ a - 1) := by
  have hmap := FShiftedDVR_map_field G pk ht
  have hinj : Function.Injective D.dvrToField := D.dvrToField_injective
  have hdeg_eq : (FShiftedDVR G pk t).natDegree = ((FShiftedDVR G pk t).map D.dvrToField).natDegree :=
    (Polynomial.natDegree_map_eq_of_injective hinj _).symm
  rw [hdeg_eq, hmap]
  have hlin : (C (t : D.UnramField) + C ((2 ^ (a + 1) : ℕ) : D.UnramField) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact (Polynomial.natDegree_comp_le).trans (by
    have h1 := FPolyField_natDegree_le G pk
    calc (FPolyField G pk).natDegree *
            (C (t : D.UnramField) + C ((2 ^ (a + 1) : ℕ) : D.UnramField) * Polynomial.X).natDegree
        ≤ (G.M * (2 * 2 ^ a - 1)) * 1 := Nat.mul_le_mul h1 hlin
      _ = G.M * (2 * 2 ^ a - 1) := mul_one _)

end DeformedPoly

/-! ### 5. Combinatorial Product-Mode Extraction (Zero `MvPolynomial` Overhead!) -/

section ModeExtraction

variable {R : Type*} [CommRing R]
variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

def choiceCount (f : S → Option T) (m : T) : ℕ :=
  (Finset.univ.filter (fun e : S => f e = some m)).card

def choiceProd (loc : S → R) (coeff : S → T → R) (f : S → Option T) : R :=
  ∏ e : S, match f e with | none => loc e | some m => coeff e m

def extractCoeff (loc : S → R) (coeff : S → T → R) (β : T → ℕ) : R :=
  ∑ f ∈ Finset.univ.filter (fun f : S → Option T => choiceCount f = β), choiceProd loc coeff f

omit [DecidableEq S] [Fintype T] in
lemma choiceCount_le_card (f : S → Option T) (m : T) : choiceCount f m ≤ Fintype.card S :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem prod_add_sum_eq_sum_extractCoeff (loc : S → R) (coeff : S → T → R) (val : T → R) :
    ∏ e : S, (loc e + ∑ m : T, coeff e m * val m) =
      ∑ β : T → Fin (Fintype.card S + 1),
        extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
  have hopt : ∀ e : S,
      loc e + ∑ m : T, coeff e m * val m =
        ∑ o : Option T, match o with | none => loc e | some m => coeff e m * val m := by
    intro e
    rw [Fintype.sum_option]
  simp_rw [hopt]
  rw [Fintype.prod_sum]
  have hfactor : ∀ f : S → Option T,
      (∏ e : S, match f e with | none => loc e | some m => coeff e m * val m) =
        choiceProd loc coeff f * ∏ m : T, (val m) ^ (choiceCount f m) := by
    intro f
    have hsplit : ∀ e : S,
        (match f e with | none => loc e | some m => coeff e m * val m) =
          (match f e with | none => loc e | some m => coeff e m) *
          (match f e with | none => (1 : R) | some m => val m) := by
      intro e; cases f e <;> simp
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    have hfib := Finset.prod_fiberwise_of_maps_to
      (g := f) (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset (Option T)))
      (fun _ _ => Finset.mem_univ _)
      (fun e => match f e with | none => (1 : R) | some m => val m)
    rw [← hfib, Fintype.prod_option]
    have hnone : ∏ e ∈ Finset.univ.filter (fun e : S => f e = none),
        (match f e with | none => (1 : R) | some m => val m) = 1 :=
      Finset.prod_eq_one (fun e he => by rw [(Finset.mem_filter.mp he).2])
    rw [hnone, one_mul]
    refine Finset.prod_congr rfl (fun m _ => ?_)
    have hconst : ∏ e ∈ Finset.univ.filter (fun e : S => f e = some m),
        (match f e with | none => (1 : R) | some k => val k) =
        ∏ _e ∈ Finset.univ.filter (fun e : S => f e = some m), val m :=
      Finset.prod_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2])
    rw [hconst, Finset.prod_const]
    rfl
  simp_rw [hfactor]
  let toFin : (S → Option T) → (T → Fin (Fintype.card S + 1)) :=
    fun f m => ⟨choiceCount f m, Nat.lt_succ_of_le (choiceCount_le_card f m)⟩
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := toFin) (s := (Finset.univ : Finset (S → Option T)))
    (t := (Finset.univ : Finset (T → Fin (Fintype.card S + 1))))
    (fun _ _ => Finset.mem_univ _)
    (fun f => choiceProd loc coeff f * ∏ m : T, (val m) ^ (choiceCount f m))
  rw [← hfib]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have hsame : Finset.univ.filter (fun f : S → Option T => toFin f = β) =
      Finset.univ.filter (fun f : S → Option T => choiceCount f = fun m => (β m).val) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, toFin, Fin.ext_iff]
  rw [hsame]
  unfold extractCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [(Finset.mem_filter.mp hf).2]

theorem extractCoeff_dvd_of_mode_dvd (loc : S → R) (coeff : S → T → R) (w : T → ℕ)
    (hdvd : ∀ e m, (2 : R) ^ (w m) ∣ coeff e m) (β : T → ℕ) :
    (2 : R) ^ (∑ m : T, w m * β m) ∣ extractCoeff loc coeff β := by
  unfold extractCoeff
  refine Finset.dvd_sum (fun f hf => ?_)
  have hcf : choiceCount f = β := (Finset.mem_filter.mp hf).2
  unfold choiceProd
  have hfib := Finset.prod_fiberwise_of_maps_to
    (g := f) (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset (Option T)))
    (fun _ _ => Finset.mem_univ _)
    (fun e => match f e with | none => loc e | some m => coeff e m)
  rw [← hfib, Fintype.prod_option]
  refine dvd_mul_of_dvd_right ?_ _
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun m _ => ?_)
  have hpow : (2 : R) ^ (w m * β m) = ∏ _e ∈ Finset.univ.filter (fun e : S => f e = some m), (2 : R) ^ (w m) := by
    rw [Finset.prod_const, ← pow_mul]
    congr 1
    have hcm : choiceCount f m = β m := congrFun hcf m
    rw [← hcm]; rfl
  rw [hpow]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun e he => ?_)
  rw [(Finset.mem_filter.mp he).2]
  exact hdvd e m

theorem prod_add_sum_eq_sum_extractCoeff_quot {D : UnramData 2} {P1 : ℕ} (hP1 : 1 ≤ P1)
    (loc : S → D.UnramQuot P1) (coeff : S → T → D.UnramQuot P1) (val : T → D.UnramQuot P1)
    (w : T → ℕ) (hw : ∀ m, 1 ≤ w m) (hdvd : ∀ e m, (2 : D.UnramQuot P1) ^ (w m) ∣ coeff e m) :
    ∏ e : S, (loc e + ∑ m : T, coeff e m * val m) =
      ∑ β : T → Fin P1,
        extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
  have h2P1_zero : (2 : D.UnramQuot P1) ^ P1 = 0 := by
    have h0 : ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) = 0 := ZMod.natCast_self (2 ^ P1)
    have h1 : (2 : D.UnramQuot P1) ^ P1 = AdjoinRoot.of (D.fModPow P1) ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [h1, h0, map_zero]
  have hzero_of_ge : ∀ β : T → ℕ, (∃ m : T, P1 ≤ β m) → extractCoeff loc coeff β = 0 := by
    intro β ⟨m0, hm0⟩
    have hsum_ge : P1 ≤ ∑ m : T, w m * β m := by
      have hterm : w m0 * β m0 ≤ ∑ m : T, w m * β m :=
        Finset.single_le_sum (f := fun m : T => w m * β m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m0)
      have hw0 := hw m0
      nlinarith
    have h1 : (2 : D.UnramQuot P1) ^ P1 ∣ extractCoeff loc coeff β :=
      dvd_trans (pow_dvd_pow _ hsum_ge) (extractCoeff_dvd_of_mode_dvd loc coeff w hdvd β)
    rw [h2P1_zero, zero_dvd_iff] at h1
    exact h1
  have hzero_of_gt_card : ∀ β : T → ℕ, (∃ m : T, Fintype.card S < β m) → extractCoeff loc coeff β = 0 := by
    intro β ⟨m0, hm0⟩
    unfold extractCoeff
    refine Finset.sum_eq_zero (fun f hf => ?_)
    exfalso
    have hcf : choiceCount f m0 = β m0 := congrFun (Finset.mem_filter.mp hf).2 m0
    have hle := choiceCount_le_card f m0
    omega
  rw [prod_add_sum_eq_sum_extractCoeff]
  let M := min (Fintype.card S + 1) P1
  have hLHS :
      ∑ β : T → Fin (Fintype.card S + 1),
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val =
        ∑ β ∈ Finset.univ.filter (fun β : T → Fin (Fintype.card S + 1) => ∀ m : T, (β m).val < M),
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun β _ hnot => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot
    rcases hnot with ⟨m0, hm0⟩
    have hm_ge : P1 ≤ (β m0).val := by
      have hlt := (β m0).isLt
      simp only [M, min_le_iff] at hm0
      omega
    rw [hzero_of_ge _ ⟨m0, hm_ge⟩, zero_mul]
  have hRHS :
      ∑ β : T → Fin P1,
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val =
        ∑ β ∈ Finset.univ.filter (fun β : T → Fin P1 => ∀ m : T, (β m).val < M),
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun β _ hnot => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot
    rcases hnot with ⟨m0, hm0⟩
    have hm_gt : Fintype.card S < (β m0).val := by
      have hlt := (β m0).isLt
      simp only [M, min_le_iff] at hm0
      omega
    rw [hzero_of_gt_card _ ⟨m0, hm_gt⟩, zero_mul]
  rw [hLHS, hRHS]
  refine Finset.sum_nbij'
    (fun β m => if h : (β m).val < P1 then ⟨(β m).val, h⟩ else ⟨0, hP1⟩)
    (fun β m => if h : (β m).val < Fintype.card S + 1 then ⟨(β m).val, h⟩ else ⟨0, Nat.succ_pos _⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    intro m
    have hlt : (β m).val < P1 := lt_of_lt_of_le (hβ m) (min_le_right _ _)
    simpa [hlt] using hβ m
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    intro m
    have hlt : (β m).val < Fintype.card S + 1 := lt_of_lt_of_le (hβ m) (min_le_left _ _)
    simpa [hlt] using hβ m
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    funext m; apply Fin.ext
    have hlt1 : (β m).val < P1 := lt_of_lt_of_le (hβ m) (min_le_right _ _)
    simp [hlt1, (β m).isLt]
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    funext m; apply Fin.ext
    have hlt1 : (β m).val < Fintype.card S + 1 := lt_of_lt_of_le (hβ m) (min_le_left _ _)
    simp [hlt1, (β m).isLt]
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    have hpt : ∀ m : T, (if h : (β m).val < P1 then (⟨(β m).val, h⟩ : Fin P1) else ⟨0, hP1⟩).val = (β m).val := by
      intro m
      have hlt : (β m).val < P1 := lt_of_lt_of_le (hβ m) (min_le_right _ _)
      simp [hlt]
    have hfn : (fun m : T => (if h : (β m).val < P1 then (⟨(β m).val, h⟩ : Fin P1) else ⟨0, hP1⟩).val) =
        (fun m : T => (β m).val) := funext hpt
    rw [hfn]
    congr 1
    exact Finset.prod_congr rfl (fun m _ => by rw [hpt m])

end ModeExtraction

/-! ### 6. Child Network Construction & Exact Factorization Theorem Eq. (D.16) -/

section ChildConstruction

variable {D : UnramData 2} {P r a P1 : ℕ}

abbrev GlobalMode (numPkts i P1 : ℕ) := Fin numPkts × Fin (2 ^ (i + 1)) × Fin (P1 - 1)

def globalModeWeight (numPkts i P1 : ℕ) (m : GlobalMode numPkts i P1) : ℕ :=
  m.2.2.val + 1

lemma globalModeWeight_pos (numPkts i P1 : ℕ) (m : GlobalMode numPkts i P1) :
    1 ≤ globalModeWeight numPkts i P1 m :=
  Nat.succ_pos _

theorem card_globalMode_weight_le (numPkts i P1 j : ℕ) :
    (Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
      globalModeWeight numPkts i P1 m = j)).card ≤ numPkts * 2 ^ (i + 1) := by
  by_cases hj : 1 ≤ j ∧ j - 1 < P1 - 1
  · let b0 : Fin (P1 - 1) := ⟨j - 1, hj.2⟩
    have hsub : Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
        globalModeWeight numPkts i P1 m = j) ⊆
        (Finset.univ : Finset (Fin numPkts × Fin (2 ^ (i + 1)))).image
          (fun p => (p.1, p.2, b0)) := by
      intro ⟨pkt, y0, b⟩ hm
      have hmw : b.val + 1 = j := (Finset.mem_filter.mp hm).2
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(pkt, y0), ?_⟩
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp [b0]; omega)))
    calc (Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
            globalModeWeight numPkts i P1 m = j)).card
        ≤ ((Finset.univ : Finset (Fin numPkts × Fin (2 ^ (i + 1)))).image
            (fun p => (p.1, p.2, b0))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin numPkts × Fin (2 ^ (i + 1)))).card := Finset.card_image_le
      _ = numPkts * 2 ^ (i + 1) := by simp
  · have hemp : Finset.univ.filter (fun m : GlobalMode numPkts i P1 =>
        globalModeWeight numPkts i P1 m = j) = ∅ := by
      ext ⟨pkt, y0, b⟩
      simp only [Finset.notMem_empty, iff_false]
      intro hm
      have hmw : b.val + 1 = j := (Finset.mem_filter.mp hm).2
      have hblt := b.isLt
      omega
    rw [hemp]; simp

def modeSource {numPkts r a : ℕ} (pktPair : Fin numPkts → Fin a → Fin r × Fin r)
    (i : Fin a) (pkt : Fin numPkts) (y0 : Fin (2 ^ (i.val + 1))) : Fin r :=
  if y0.val.testBit i.val then (pktPair pkt i).1 else (pktPair pkt i).2

def modeTarget {numPkts r a : ℕ} (pktPair : Fin numPkts → Fin a → Fin r × Fin r)
    (i : Fin a) (pkt : Fin numPkts) (y0 : Fin (2 ^ (i.val + 1))) : Fin r :=
  if y0.val.testBit i.val then (pktPair pkt i).2 else (pktPair pkt i).1

abbrev PktTargetMode {numPkts r a : ℕ} (pktPair : Fin numPkts → Fin a → Fin r × Fin r)
    (i : Fin a) (P1 : ℕ) (pkt : Fin numPkts) (g : Fin r) :=
  {p : Fin (2 ^ (i.val + 1)) × Fin (P1 - 1) // modeTarget pktPair i pkt p.1 = g}

/-- Reusable helper: if `pktPair pkt i` has distinct symbols, `pktRowSym = g`, and
`modeTarget y0 = g`, then `x` and `y0` agree at bit `i` (eliminating dependent-rewrite issues!). -/
lemma cross_testBit_of_modeTarget {numPkts r a : ℕ}
    (pktPair : Fin numPkts → Fin a → Fin r × Fin r) {i : Fin a} {pkt : Fin numPkts} {g : Fin r}
    (hne : (pktPair pkt i).1 ≠ (pktPair pkt i).2)
    {x : Fin (2 ^ a)} {y0 : Fin (2 ^ (i.val + 1))}
    (hr : pktRowSym (pktPair pkt) x i = g) (hm : modeTarget pktPair i pkt y0 = g) :
    x.val.testBit i.val = y0.val.testBit i.val := by
  have hEq : pktRowSym (pktPair pkt) x i = modeTarget pktPair i pkt y0 := hr.trans hm.symm
  unfold pktRowSym modeTarget at hEq
  cases hx : x.val.testBit i.val <;> cases hy : y0.val.testBit i.val
  · rfl
  · exfalso; simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hEq; exact hne hEq
  · exfalso; simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at hEq; exact hne hEq.symm
  · rfl

lemma edge_pktRowSym_eq {nRow nCol M r a : ℕ} {rowOf : Fin M → Fin nRow} {colOf : Fin M → Fin nCol}
    (pk : PacketPacking rowOf colOf r a) (e : Fin M) (pkt : Fin pk.numPkts) (i : Fin a) (g : Fin r)
    (hpkt : pk.edgePkt e = pkt) (hgrp : pk.symRow (rowOf e) i = g) :
    pktRowSym (pk.pktPair pkt) (pk.edgeSlot e) i = g := by
  have h1 := pk.edge_rowSym_eq e i
  rw [hpkt] at h1
  exact h1.symm.trans hgrp

noncomputable def modeLinForm {nRow nCol M : ℕ} {rowOf : Fin M → Fin nRow} {colOf : Fin M → Fin nCol}
    (D : UnramData 2) (P1 : ℕ) (pk : PacketPacking rowOf colOf r a) (i : Fin a)
    (pkt : Fin pk.numPkts) (y0 : Fin (2 ^ (i.val + 1))) (b : Fin (P1 - 1))
    (xBits : Fin M → Bool) : D.UnramQuot P1 :=
  if (pk.pktPair pkt i).1 = (pk.pktPair pkt i).2 then 0
  else
    ∑ e' ∈ Finset.univ.filter (fun e' : Fin M =>
        pk.edgePkt e' = pkt ∧ tileBase i.val (pk.edgeSlot e').val = y0.val),
      if xBits e' then ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ b.val else 0

-- Top-level canonical child sets and equivalences (eliminating all duplicate-equiv mismatches!).
def childOldRowG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.nRow) :=
  Finset.univ.filter (fun u : Fin G.nRow => pk.symRow u i = g)

def childOldColG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.nCol) :=
  Finset.univ.filter (fun v : Fin G.nCol => pk.symCol v i = g)

def childRowPortsG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.symRow (G.rowOf e) i = g)

def childColPortsG (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.symCol (G.colOf e) i = g)

noncomputable def childVertEquiv (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) :
    ({u : Fin G.nRow // u ∈ childOldRowG G pk i g} ⊕ {v : Fin G.nCol // v ∈ childOldColG G pk i g}) ≃
      Fin ((childOldRowG G pk i g).card + (childOldColG G pk i g).card) :=
  (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childOldRowG G pk i g)))
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childOldColG G pk i g)))).trans finSumFinEquiv

noncomputable def childPortEquiv (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r) :
    ({e : Fin G.M // e ∈ childRowPortsG G pk i g} ⊕ {e : Fin G.M // e ∈ childColPortsG G pk i g}) ≃
      Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card) :=
  (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childRowPortsG G pk i g)))
    (Fintype.equivFinOfCardEq (Fintype.card_coe (childColPortsG G pk i g)))).trans finSumFinEquiv

def childPktRows (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.edgePkt e = pkt ∧ pk.symRow (G.rowOf e) i = g)

def childPktCols (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) : Finset (Fin G.M) :=
  Finset.univ.filter (fun e : Fin G.M => pk.edgePkt e = pkt ∧ pk.symCol (G.colOf e) i = g)

noncomputable def childRowOf (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r)
    (pe : Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card)) :
    Fin ((childOldRowG G pk i g).card + (childOldColG G pk i g).card) :=
  match (childPortEquiv G pk i g).symm pe with
  | Sum.inl e => childVertEquiv G pk i g (Sum.inl ⟨G.rowOf e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩⟩)
  | Sum.inr e => childVertEquiv G pk i g (Sum.inr ⟨G.colOf e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩⟩)

noncomputable def childColOf (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (g : Fin r)
    (pe : Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card)) :
    Fin pk.numPkts :=
  match (childPortEquiv G pk i g).symm pe with
  | Sum.inl e => pk.edgePkt e.1
  | Sum.inr e => pk.edgePkt e.1

lemma mem_childRowPortsG_of_pkt (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) {e : Fin G.M}
    (he : e ∈ childPktRows G pk i pkt g) : e ∈ childRowPortsG G pk i g :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩

lemma mem_childColPortsG_of_pkt (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (i : Fin a) (pkt : Fin pk.numPkts) (g : Fin r) {e : Fin G.M}
    (he : e ∈ childPktCols G pk i pkt g) : e ∈ childColPortsG G pk i g :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩

/-- Local affine term for row port `e` in `(pkt, g)` using `xBits, yBits`. -/
noncomputable def pktLocTerm (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    (P1 : ℕ) (t : ℤ) (hi : intVal 2 t < a) (ζq : D.UnramQuot P1)
    (pkt : Fin pk.numPkts) (g : Fin r)
    (getX : {e : Fin G.M // e ∈ childPktCols G pk ⟨intVal 2 t, hi⟩ pkt g} → Bool)
    (getY : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g} → Bool)
    (e : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g}) : D.UnramQuot P1 :=
  aff (getY e)
    (∑ e' ∈ (childPktCols G pk ⟨intVal 2 t, hi⟩ pkt g).attach,
      if getX e' then
        (WShiftedQuot D a P1 t ((pk.edgeSlot e'.1).val - (pk.edgeSlot e.1).val)).eval ζq
      else 0)

/-- Signed mode coefficient for row port `e` in `(pkt, g)` and target mode `m`. -/
noncomputable def pktModeCoeff (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1)
    (pkt : Fin pk.numPkts) (g : Fin r)
    (getY : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g} → Bool)
    (e : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g})
    (m : PktTargetMode pk.pktPair ⟨intVal 2 t, hi⟩ P1 pkt g) : D.UnramQuot P1 :=
  if hne : (pk.pktPair pkt ⟨intVal 2 t, hi⟩).1 ≠ (pk.pktPair pkt ⟨intVal 2 t, hi⟩).2 then
    have hcross : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = m.1.1.val.testBit (intVal 2 t) :=
      cross_testBit_of_modeTarget pk.pktPair hne
        (edge_pktRowSym_eq pk e.1 pkt ⟨intVal 2 t, hi⟩ g
          (Finset.mem_filter.mp e.2).2.1 (Finset.mem_filter.mp e.2).2.2)
        m.2
    let c := modeCoeffQuot D hP1 (Finset.mem_erase.mp ht).1 hi hcross ζq m.1.2.val
    if getY e then c else -c
  else 0

/-- Construct the child `WeightedBTN D P1` for group `g : Fin r` and mode-exponent tuple
`beta : GlobalMode pk.numPkts i P1 -> Fin P1` (OpenAI [378] Section D.4.6). -/
noncomputable def buildChildBTN
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    WeightedBTN D P1 :=
  let i : Fin a := ⟨intVal 2 t, hi⟩
  { nRow := (childOldRowG G pk i g).card + (childOldColG G pk i g).card
    nCol := pk.numPkts
    M := (childRowPortsG G pk i g).card + (childColPortsG G pk i g).card
    rowOf := childRowOf G pk i g
    colOf := childColOf G pk i g
    scalar := 1
    rowPrec := fun u =>
      match (childVertEquiv G pk i g).symm u with
      | Sum.inl uR => G.rowPrec uR.1
      | Sum.inr uC => G.colPrec uC.1
    colPrec := fun _ => P1
    hRowPrec := fun u => by
      cases (childVertEquiv G pk i g).symm u with
      | inl uR => exact ⟨(G.hRowPrec uR.1).1, le_trans (G.hRowPrec uR.1).2 hPP1⟩
      | inr uC => exact ⟨(G.hColPrec uC.1).1, le_trans (G.hColPrec uC.1).2 hPP1⟩
    hColPrec := fun _ => ⟨hP1, le_rfl⟩
    rowVal := fun u f =>
      match h : (childVertEquiv G pk i g).symm u with
      | Sum.inl uR =>
        G.rowVal uR.1 (fun e =>
          have hmem : e.1 ∈ childRowPortsG G pk i g := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [e.2]; exact (Finset.mem_filter.mp uR.2).2⟩
          f ⟨childPortEquiv G pk i g (Sum.inl ⟨e.1, hmem⟩), by
            simp only [childRowOf, Equiv.symm_apply_apply]
            have hsub : (⟨G.rowOf e.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩⟩ :
                {x // x ∈ childOldRowG G pk i g}) = uR := Subtype.ext e.2
            rw [hsub, ← h, Equiv.apply_symm_apply]⟩)
      | Sum.inr uC =>
        G.colVal uC.1 (fun e =>
          have hmem : e.1 ∈ childColPortsG G pk i g := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [e.2]; exact (Finset.mem_filter.mp uC.2).2⟩
          f ⟨childPortEquiv G pk i g (Sum.inr ⟨e.1, hmem⟩), by
            simp only [childRowOf, Equiv.symm_apply_apply]
            have hsub : (⟨G.colOf e.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩⟩ :
                {x // x ∈ childOldColG G pk i g}) = uC := Subtype.ext e.2
            rw [hsub, ← h, Equiv.apply_symm_apply]⟩)
    colVal := fun pkt f =>
      let getY : {e : Fin G.M // e ∈ childPktRows G pk i pkt g} → Bool := fun e =>
        f ⟨childPortEquiv G pk i g (Sum.inl ⟨e.1, mem_childRowPortsG_of_pkt G pk i pkt g e.2⟩), by
          simp only [childColOf, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp e.2).2.1⟩
      let getX : {e : Fin G.M // e ∈ childPktCols G pk i pkt g} → Bool := fun e =>
        f ⟨childPortEquiv G pk i g (Sum.inr ⟨e.1, mem_childColPortsG_of_pkt G pk i pkt g e.2⟩), by
          simp only [childColOf, Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp e.2).2.1⟩
      let coeffPart : D.UnramQuot P1 :=
        extractCoeff (pktLocTerm G pk P1 t hi ζq pkt g getX getY)
          (pktModeCoeff G pk ht hi hP1 ζq pkt g getY)
          (fun m => (β (pkt, m.1.1, m.1.2)).val)
      let sourcePart : D.UnramQuot P1 :=
        ∏ m ∈ Finset.univ.filter (fun p : Fin (2 ^ (i.val + 1)) × Fin (P1 - 1) =>
            modeSource pk.pktPair i pkt p.1 = g),
          (if (pk.pktPair pkt i).1 = (pk.pktPair pkt i).2 then (0 : D.UnramQuot P1)
           else
             ∑ e' ∈ (childPktCols G pk i pkt g).attach,
               if tileBase i.val (pk.edgeSlot e'.1).val = m.1.val ∧ getX e' then
                 ((tileIdx i.val (pk.edgeSlot e'.1).val : ℕ) : D.UnramQuot P1) ^ m.2.val
               else 0) ^ (β (pkt, m.1, m.2)).val
      coeffPart * sourcePart }

theorem buildChildBTN_M_le
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a) (hr : 0 < r)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M ≤ 6 * G.M / r :=
  pk.groupPorts_card_le hr ⟨intVal 2 t, hi⟩ g

theorem buildChildBTN_M_le_div_eight
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf 64 a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin 64) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M ≤ G.M / 8 :=
  pk.groupPorts_le_div_eight ⟨intVal 2 t, hi⟩ g

theorem buildChildBTN_maxDeg_le
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1)
    (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).maxDeg ≤ max G.maxDeg (2 * 2 ^ a) := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  unfold WeightedBTN.maxDeg
  refine max_le (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun pkt _ => ?_)
  · cases hu : (childVertEquiv G pk i g).symm u with
    | inl uR =>
      have hle : (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowDeg u ≤ G.rowDeg uR.1 := by
        unfold WeightedBTN.rowDeg
        refine Finset.card_le_card_of_injOn
          (fun pe => match (childPortEquiv G pk i g).symm pe with | Sum.inl e => e.1 | Sum.inr e => e.1) ?_ ?_
        · intro pe hpe
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe ⊢
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe) = Sum.inl uR := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe
          unfold childRowOf at h1
          cases hp : (childPortEquiv G pk i g).symm pe with
          | inl e =>
            rw [hp] at h1
            simp only [Equiv.symm_apply_apply] at h1
            exact congrArg Subtype.val (Sum.inl.inj h1)
          | inr e =>
            rw [hp] at h1
            simp only [Equiv.symm_apply_apply] at h1
            exact absurd h1 (by simp)
        · intro pe1 hpe1 pe2 hpe2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe1 hpe2
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe1) = Sum.inl uR := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe1
          have h2 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe2) = Sum.inl uR := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe2
          unfold childRowOf at h1 h2
          cases hp1 : (childPortEquiv G pk i g).symm pe1 with
          | inl e1 =>
            cases hp2 : (childPortEquiv G pk i g).symm pe2 with
            | inl e2 =>
              simp only [hp1, hp2] at heq
              apply (childPortEquiv G pk i g).symm.injective
              rw [hp1, hp2]
              exact congrArg Sum.inl (Subtype.ext heq)
            | inr e2 =>
              rw [hp2] at h2; simp only [Equiv.symm_apply_apply] at h2; exact absurd h2 (by simp)
          | inr e1 =>
            rw [hp1] at h1; simp only [Equiv.symm_apply_apply] at h1; exact absurd h1 (by simp)
      exact le_trans hle (le_trans (G.rowDeg_le_maxDeg uR.1) (le_max_left _ _))
    | inr uC =>
      have hle : (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowDeg u ≤ G.colDeg uC.1 := by
        unfold WeightedBTN.rowDeg WeightedBTN.colDeg
        refine Finset.card_le_card_of_injOn
          (fun pe => match (childPortEquiv G pk i g).symm pe with | Sum.inl e => e.1 | Sum.inr e => e.1) ?_ ?_
        · intro pe hpe
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe ⊢
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe) = Sum.inr uC := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe
          unfold childRowOf at h1
          cases hp : (childPortEquiv G pk i g).symm pe with
          | inl e =>
            rw [hp] at h1; simp only [Equiv.symm_apply_apply] at h1; exact absurd h1 (by simp)
          | inr e =>
            rw [hp] at h1; simp only [Equiv.symm_apply_apply] at h1
            exact congrArg Subtype.val (Sum.inr.inj h1)
        · intro pe1 hpe1 pe2 hpe2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe1 hpe2
          have h1 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe1) = Sum.inr uC := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe1
          have h2 : (childVertEquiv G pk i g).symm (childRowOf G pk i g pe2) = Sum.inr uC := by
            rw [← hu]; exact congrArg (childVertEquiv G pk i g).symm hpe2
          unfold childRowOf at h1 h2
          cases hp1 : (childPortEquiv G pk i g).symm pe1 with
          | inl e1 =>
            rw [hp1] at h1; simp only [Equiv.symm_apply_apply] at h1; exact absurd h1 (by simp)
          | inr e1 =>
            cases hp2 : (childPortEquiv G pk i g).symm pe2 with
            | inl e2 =>
              rw [hp2] at h2; simp only [Equiv.symm_apply_apply] at h2; exact absurd h2 (by simp)
            | inr e2 =>
              simp only [hp1, hp2] at heq
              apply (childPortEquiv G pk i g).symm.injective
              rw [hp1, hp2]
              exact congrArg Sum.inr (Subtype.ext heq)
      exact le_trans hle (le_trans (G.colDeg_le_maxDeg uC.1) (le_max_left _ _))
  · have hle : (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colDeg pkt ≤ 2 * 2 ^ a := by
      unfold WeightedBTN.colDeg
      calc (Finset.univ.filter (fun pe => (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colOf pe = pkt)).card
          ≤ (Finset.univ : Finset (Bool × Fin (2 ^ a))).card := by
            refine Finset.card_le_card_of_injOn
              (fun pe => match (childPortEquiv G pk i g).symm pe with
                | Sum.inl e => (false, pk.edgeSlot e.1)
                | Sum.inr e => (true, pk.edgeSlot e.1))
              (fun _ _ => Finset.mem_univ _) ?_
            intro pe1 hpe1 pe2 hpe2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hpe1 hpe2
            apply (childPortEquiv G pk i g).symm.injective
            change childColOf G pk i g pe1 = pkt at hpe1
            change childColOf G pk i g pe2 = pkt at hpe2
            unfold childColOf at hpe1 hpe2
            cases hp1 : (childPortEquiv G pk i g).symm pe1 with
            | inl e1 =>
              cases hp2 : (childPortEquiv G pk i g).symm pe2 with
              | inl e2 =>
                simp only [hp1, hp2, Prod.mk.injEq, true_and] at heq hpe1 hpe2
                exact congrArg Sum.inl (Subtype.ext (pk.edge_inj (Prod.ext (hpe1.trans hpe2.symm) heq)))
              | inr e2 => simp [hp1, hp2] at heq
            | inr e1 =>
              cases hp2 : (childPortEquiv G pk i g).symm pe2 with
              | inl e2 => simp [hp1, hp2] at heq
              | inr e2 =>
                simp only [hp1, hp2, Prod.mk.injEq, true_and] at heq hpe1 hpe2
                exact congrArg Sum.inr (Subtype.ext (pk.edge_inj (Prod.ext (hpe1.trans hpe2.symm) heq)))
        _ = 2 * 2 ^ a := by simp
    exact le_trans hle (le_max_right _ _)

/-! #### Factored Proof of Eq. (D.16) in 3 Clean Modular Lemmas -/

/-- Helper Lemma A: Row-level Eq. (D.12) expansion into local part + sum over targeted modes. -/
private lemma row_mode_expand_quot
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1)
    (xBits yBits : Fin G.M → Bool) (pkt : Fin pk.numPkts) (g : Fin r)
    (e : {e : Fin G.M // e ∈ childPktRows G pk ⟨intVal 2 t, hi⟩ pkt g}) :
    aff (yBits e.1) (WRowShiftedQuot G pk P1 t ζq e.1 xBits) =
      pktLocTerm G pk P1 t hi ζq pkt g (fun e' => xBits e'.1) (fun e' => yBits e'.1) e +
        ∑ m : PktTargetMode pk.pktPair ⟨intVal 2 t, hi⟩ P1 pkt g,
          pktModeCoeff G pk ht hi hP1 ζq pkt g (fun e' => yBits e'.1) e m *
            modeLinForm D P1 pk ⟨intVal 2 t, hi⟩ pkt m.1.1 m.1.2 xBits := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have he_pkt : pk.edgePkt e.1 = pkt := (Finset.mem_filter.mp e.2).2.1
  have he_grp : pk.symRow (G.rowOf e.1) i = g := (Finset.mem_filter.mp e.2).2.2
  have he_sym : pktRowSym (pk.pktPair pkt) (pk.edgeSlot e.1) i = g :=
    edge_pktRowSym_eq pk e.1 pkt i g he_pkt he_grp
  -- Split `WRowShiftedQuot` into local (`symCol = g`) and crossing (`symCol != g`).
  have hW_split :
      WRowShiftedQuot G pk P1 t ζq e.1 xBits =
        (∑ e' ∈ (childPktCols G pk i pkt g).attach,
          if xBits e'.1 then (WShiftedQuot D a P1 t ((pk.edgeSlot e'.1).val - (pk.edgeSlot e.1).val)).eval ζq else 0) +
        (∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧ pk.symCol (G.colOf e') i ≠ g),
          if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val - (pk.edgeSlot e.1).val)).eval ζq else 0) := by
    unfold WRowShiftedQuot
    simp_rw [he_pkt]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt))
      (fun e' : Fin G.M => pk.symCol (G.colOf e') i = g)]
    congr 1
    · rw [Finset.sum_attach (childPktCols G pk i pkt g)
        (fun e' => if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val - (pk.edgeSlot e.1).val)).eval ζq else 0)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e'; simp [childPktCols]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e'; simp
  -- Unsigned crossing expansion.
  have hcross_eq :
      (∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧ pk.symCol (G.colOf e') i ≠ g),
          if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val - (pk.edgeSlot e.1).val)).eval ζq else 0) =
        ∑ m : PktTargetMode pk.pktPair i P1 pkt g,
          (if hne : (pk.pktPair pkt i).1 ≠ (pk.pktPair pkt i).2 then
            modeCoeffQuot D hP1 ht0 hi (cross_testBit_of_modeTarget pk.pktPair hne he_sym m.2) ζq m.1.2.val
           else 0) * modeLinForm D P1 pk i pkt m.1.1 m.1.2 xBits := by
    by_cases hne : (pk.pktPair pkt i).1 = (pk.pktPair pkt i).2
    · have hemp : Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧ pk.symCol (G.colOf e') i ≠ g) = ∅ := by
        ext e'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
        intro he'
        have hcol : pk.symCol (G.colOf e') i = pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
          have := pk.edge_colSym_eq e' i; rwa [he'] at this
        rw [hcol, ← he_sym]
        unfold pktRowSym pktColSym
        cases (pk.edgeSlot e.1).val.testBit i.val <;> cases (pk.edgeSlot e').val.testBit i.val <;> simp [hne]
      rw [hemp, Finset.sum_empty]
      symm
      exact Finset.sum_eq_zero (fun m _ => by simp [hne])
    · have hcross_e' : ∀ e' : Fin G.M,
          (pk.edgePkt e' = pkt ∧ pk.symCol (G.colOf e') i ≠ g) ↔
            (pk.edgePkt e' = pkt ∧ modeTarget pk.pktPair i pkt
              ⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ = g) := by
        intro e'
        constructor
        · rintro ⟨hp, hcg⟩
          refine ⟨hp, ?_⟩
          have hcol : pk.symCol (G.colOf e') i = pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
            have := pk.edge_colSym_eq e' i; rwa [hp] at this
          have hne_sym : pktRowSym (pk.pktPair pkt) (pk.edgeSlot e.1) i ≠
              pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
            rw [he_sym, ← hcol]; exact Ne.symm hcg
          have hbits := ((pkt_crossing_iff (pk.pktPair pkt) (pk.edgeSlot e.1) (pk.edgeSlot e') i).mp hne_sym).2
          rw [← he_sym]
          unfold modeTarget pktRowSym
          simp only [testBit_tileBase, hbits]
        · rintro ⟨hp, hmt⟩
          refine ⟨hp, ?_⟩
          have hbits : (pk.edgeSlot e.1).val.testBit i.val = (pk.edgeSlot e').val.testBit i.val := by
            have h1 := cross_testBit_of_modeTarget pk.pktPair hne he_sym hmt
            simpa only [testBit_tileBase] using h1
          have hne_sym := (pkt_crossing_iff (pk.pktPair pkt) (pk.edgeSlot e.1) (pk.edgeSlot e') i).mpr ⟨hne, hbits⟩
          have hcol : pk.symCol (G.colOf e') i = pktColSym (pk.pktPair pkt) (pk.edgeSlot e') i := by
            have := pk.edge_colSym_eq e' i; rwa [hp] at this
          rw [hcol, ← he_sym]
          exact Ne.symm hne_sym
      let crossSet := Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pkt ∧ pk.symCol (G.colOf e') i ≠ g)
      let targetTiles := Finset.univ.filter (fun y0 : Fin (2 ^ (i.val + 1)) => modeTarget pk.pktPair i pkt y0 = g)
      have hfib := Finset.sum_fiberwise_of_maps_to
        (g := fun e' : Fin G.M => (⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ : Fin (2 ^ (i.val + 1))))
        (s := crossSet) (t := targetTiles)
        (fun e' he' => by
          simp only [crossSet, targetTiles, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
          exact ((hcross_e' e').mp he').2)
        (fun e' => if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val - (pk.edgeSlot e.1).val)).eval ζq else 0)
      change ∑ e' ∈ crossSet, _ = _
      rw [← hfib, ← Finset.sum_attach targetTiles]
      let eTM : PktTargetMode pk.pktPair i P1 pkt g ≃
          {y0 : Fin (2 ^ (i.val + 1)) // y0 ∈ targetTiles} × Fin (P1 - 1) :=
        { toFun := fun m => (⟨m.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩⟩, m.1.2)
          invFun := fun p => ⟨(p.1.1, p.2), (Finset.mem_filter.mp p.1.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eTM.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun y0 _ => ?_)
      have hy0_mt : modeTarget pk.pktPair i pkt y0.1 = g := (Finset.mem_filter.mp y0.2).2
      have hcross_y0 : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = y0.1.val.testBit (intVal 2 t) :=
        cross_testBit_of_modeTarget pk.pktPair hne he_sym hy0_mt
      have hset_eq :
          crossSet.filter (fun e' : Fin G.M =>
              (⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ : Fin (2 ^ (i.val + 1))) = y0.1) =
            Finset.univ.filter (fun e' : Fin G.M =>
              pk.edgePkt e' = pkt ∧ tileBase i.val (pk.edgeSlot e').val = y0.1.val) := by
        ext e'
        simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hp, _⟩, htb⟩; exact ⟨hp, congrArg Fin.val htb⟩
        · rintro ⟨hp, htb⟩
          have hmt' : modeTarget pk.pktPair i pkt ⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ = g := by
            have : (⟨tileBase i.val (pk.edgeSlot e').val, tileBase_lt _ _⟩ : Fin (2 ^ (i.val + 1))) = y0.1 :=
              Fin.ext htb
            rw [this]; exact hy0_mt
          exact ⟨(hcross_e' e').mpr ⟨hp, hmt'⟩, Fin.ext htb⟩
      rw [hset_eq]
      have hexp_e' : ∀ e' ∈ Finset.univ.filter (fun e' : Fin G.M =>
            pk.edgePkt e' = pkt ∧ tileBase i.val (pk.edgeSlot e').val = y0.1.val),
          (if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val - (pk.edgeSlot e.1).val)).eval ζq else 0) =
            ∑ b : Fin (P1 - 1),
              modeCoeffQuot D hP1 ht0 hi hcross_y0 ζq b.val *
                (if xBits e' then ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ b.val else 0) := by
        intro e' he'
        have htb : tileBase (intVal 2 t) (pk.edgeSlot e').val = y0.1.val := (Finset.mem_filter.mp he').2.2
        have hcross_e : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = (pk.edgeSlot e').val.testBit (intVal 2 t) := by
          rw [hcross_y0, ← htb, testBit_tileBase]
        by_cases hXe' : xBits e'
        · simp only [hXe', ↓reduceIte]
          rw [modeExpansion_quot_eq D hP1 ht hi (pk.edgeSlot e.1).isLt (pk.edgeSlot e').isLt hcross_e ζq]
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have hcoeff_eq : ∀ {y1 y2 : ℕ} (hy12 : y1 = y2)
              (hc1 : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = y1.testBit (intVal 2 t))
              (hc2 : (pk.edgeSlot e.1).val.testBit (intVal 2 t) = y2.testBit (intVal 2 t)),
              modeCoeffQuot D hP1 ht0 hi hc1 ζq b.val = modeCoeffQuot D hP1 ht0 hi hc2 ζq b.val := by
            intro y1 y2 hy12 hc1 hc2; subst hy12; rfl
          rw [hcoeff_eq htb _ hcross_y0]
        · simp [hXe']
      rw [Finset.sum_congr rfl hexp_e', Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.mul_sum]
      simp only [eTM, Equiv.coe_fn_symm_mk, dite_eq_left hne, modeLinForm, ite_eq_right hne]
  rw [hW_split, hcross_eq]
  cases hYe : yBits e.1
  · simp only [aff, pktLocTerm, pktModeCoeff, hYe, Bool.false_eq_true, ↓reduceIte, sub_add_eq_sub_sub]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    split_ifs <;> ring
  · simp only [aff, pktLocTerm, pktModeCoeff, hYe, ↓reduceIte]
    rfl

/-- Helper Lemma A2: `2^(sum (b+1)*beta)` divides each packet `extractCoeff`. -/
private lemma pkt_extractCoeff_dvd
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1) (xBits yBits : Fin G.M → Bool)
    (pkt : Fin pk.numPkts) (g : Fin r) (β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :
    (2 : D.UnramQuot P1) ^
        (∑ m : PktTargetMode pk.pktPair ⟨intVal 2 t, hi⟩ P1 pkt g,
          (m.1.2.val + 1) * (β (pkt, m.1.1, m.1.2)).val) ∣
      extractCoeff (pktLocTerm G pk P1 t hi ζq pkt g (fun e' => xBits e'.1) (fun e' => yBits e'.1))
        (pktModeCoeff G pk ht hi hP1 ζq pkt g (fun e' => yBits e'.1))
        (fun m => (β (pkt, m.1.1, m.1.2)).val) := by
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  exact extractCoeff_dvd_of_mode_dvd
    (pktLocTerm G pk P1 t hi ζq pkt g (fun e' => xBits e'.1) (fun e' => yBits e'.1))
    (pktModeCoeff G pk ht hi hP1 ζq pkt g (fun e' => yBits e'.1))
    (fun m => m.1.2.val + 1)
    (fun e m => by
      simp only [pktModeCoeff]
      split_ifs with hne hY
      · exact modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val
      · exact dvd_neg.mpr (modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val)
      · exact dvd_zero _)
    (fun m => (β (pkt, m.1.1, m.1.2)).val)

/-- Helper Lemma B: Full product over `e : Fin G.M` expanded into `validModeTuples`. -/
private lemma prod_row_expand_validModeTuples
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (ζq : D.UnramQuot P1) (xBits yBits : Fin G.M → Bool) :
    ∏ e : Fin G.M, aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits) =
      ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
        (∏ pg : Fin pk.numPkts × Fin r,
            extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
              (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
              (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
        (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
            (modeLinForm D P1 pk ⟨intVal 2 t, hi⟩ m.1 m.2.1 m.2.2 xBits) ^ (β m).val) := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have h2P1_zero : (2 : D.UnramQuot P1) ^ P1 = 0 := by
    have h0 : ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) = 0 := ZMod.natCast_self (2 ^ P1)
    have h1 : (2 : D.UnramQuot P1) ^ P1 = AdjoinRoot.of (D.fModPow P1) ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [h1, h0, map_zero]
  have hfib_e := Finset.prod_fiberwise_of_maps_to
    (g := fun e : Fin G.M => (pk.edgePkt e, pk.symRow (G.rowOf e) i))
    (s := (Finset.univ : Finset (Fin G.M)))
    (t := (Finset.univ : Finset (Fin pk.numPkts × Fin r)))
    (fun _ _ => Finset.mem_univ _)
    (fun e => aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits))
  rw [← hfib_e]
  have hpg_each : ∀ pg : Fin pk.numPkts × Fin r,
      (∏ e ∈ Finset.univ.filter (fun e : Fin G.M => (pk.edgePkt e, pk.symRow (G.rowOf e) i) = pg),
          aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits)) =
        ∑ β_pg : PktTargetMode pk.pktPair i P1 pg.1 pg.2 → Fin P1,
          extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (β_pg m).val) *
            ∏ m : PktTargetMode pk.pktPair i P1 pg.1 pg.2,
              (modeLinForm D P1 pk i pg.1 m.1.1 m.1.2 xBits) ^ (β_pg m).val := by
    intro ⟨pkt, g⟩
    have hfilt : Finset.univ.filter (fun e : Fin G.M => (pk.edgePkt e, pk.symRow (G.rowOf e) i) = (pkt, g)) =
        childPktRows G pk i pkt g := by
      ext e; simp [childPktRows, Prod.ext_iff]
    rw [hfilt, ← Finset.prod_attach (childPktRows G pk i pkt g)]
    change ∏ e : {e : Fin G.M // e ∈ childPktRows G pk i pkt g},
        aff (yBits e.1) (WRowShiftedQuot G pk P1 t ζq e.1 xBits) = _
    simp_rw [row_mode_expand_quot G pk ht hi hP1 ζq xBits yBits pkt g]
    refine prod_add_sum_eq_sum_extractCoeff_quot hP1 _ _ _
      (fun m => m.1.2.val + 1) (fun _ => Nat.succ_pos _) (fun e m => ?_)
    simp only [pktModeCoeff]
    split_ifs with hne hY
    · exact modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val
    · exact dvd_neg.mpr (modeCoeffQuot_dvd D hP1 ht0 hi _ ζq m.1.2.val)
    · exact dvd_zero _
  simp_rw [hpg_each]
  let eqMode :
      (∀ pg : Fin pk.numPkts × Fin r, PktTargetMode pk.pktPair i P1 pg.1 pg.2 → Fin P1) ≃
        (GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1) :=
    { toFun := fun βs m => βs (m.1, modeTarget pk.pktPair i m.1 m.2.1) ⟨(m.2.1, m.2.2), rfl⟩
      invFun := fun β pg m => β (pg.1, m.1.1, m.1.2)
      left_inv := fun βs => by
        funext ⟨pkt, g⟩ ⟨⟨y0, b⟩, hm⟩
        dsimp only at hm ⊢
        subst hm; rfl
      right_inv := fun β => by funext ⟨pkt, y0, b⟩; rfl }
  -- Helper bijection between `PktTargetMode` and the `(pkt, g)` fiber of `GlobalMode`.
  let fiberEquiv (pkt : Fin pk.numPkts) (g : Fin r) :
      PktTargetMode pk.pktPair i P1 pkt g ≃
        {m : GlobalMode pk.numPkts (intVal 2 t) P1 //
          m ∈ Finset.univ.filter (fun m => (m.1, modeTarget pk.pktPair i m.1 m.2.1) = (pkt, g))} :=
    { toFun := fun m => ⟨(pkt, m.1.1, m.1.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl m.2⟩⟩
      invFun := fun m => ⟨(m.1.2.1, m.1.2.2), by
        have h := (Finset.mem_filter.mp m.2).2
        have hp : m.1.1 = pkt := congrArg Prod.fst h
        have hg : modeTarget pk.pktPair i m.1.1 m.1.2.1 = g := congrArg Prod.snd h
        simpa [hp] using hg⟩
      left_inv := fun _ => rfl
      right_inv := fun m => by
        apply Subtype.ext
        have hp : m.1.1 = pkt := congrArg Prod.fst (Finset.mem_filter.mp m.2).2
        exact Prod.ext hp.symm rfl }
  rw [Fintype.prod_sum, ← Equiv.sum_comp eqMode.symm]
  have hterm_eq : ∀ β : GlobalMode pk.numPkts (intVal 2 t) P1 → Fin P1,
      (∏ pg : Fin pk.numPkts × Fin r,
          extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (eqMode.symm β pg m).val) *
          ∏ m : PktTargetMode pk.pktPair i P1 pg.1 pg.2,
            (modeLinForm D P1 pk i pg.1 m.1.1 m.1.2 xBits) ^ (eqMode.symm β pg m).val) =
        (∏ pg : Fin pk.numPkts × Fin r,
            extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
              (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
              (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
        (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
            (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val) := by
    intro β
    rw [Finset.prod_mul_distrib]
    congr 1
    have hfib_m := Finset.prod_fiberwise_of_maps_to
      (g := fun m : GlobalMode pk.numPkts (intVal 2 t) P1 => (m.1, modeTarget pk.pktPair i m.1 m.2.1))
      (s := (Finset.univ : Finset (GlobalMode pk.numPkts (intVal 2 t) P1)))
      (t := (Finset.univ : Finset (Fin pk.numPkts × Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun m => (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val)
    rw [← hfib_m]
    refine Finset.prod_congr rfl (fun ⟨pkt, g⟩ _ => ?_)
    rw [← Finset.prod_attach (Finset.univ.filter _)]
    exact Equiv.prod_comp (fiberEquiv pkt g)
      (fun m => (modeLinForm D P1 pk i m.1.1 m.1.2.1 m.1.2.2 xBits) ^ (β m.1).val)
  simp_rw [hterm_eq]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) (fun β _ hnot => ?_)
  simp only [validModeTuples, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
  have hsum_part :
      (∑ m : GlobalMode pk.numPkts (intVal 2 t) P1,
          globalModeWeight pk.numPkts (intVal 2 t) P1 m * (β m).val) =
        ∑ pg : Fin pk.numPkts × Fin r,
          ∑ m : PktTargetMode pk.pktPair i P1 pg.1 pg.2,
            (m.1.2.val + 1) * (β (pg.1, m.1.1, m.1.2)).val := by
    have hfib_w := Finset.sum_fiberwise_of_maps_to
      (g := fun m : GlobalMode pk.numPkts (intVal 2 t) P1 => (m.1, modeTarget pk.pktPair i m.1 m.2.1))
      (s := (Finset.univ : Finset (GlobalMode pk.numPkts (intVal 2 t) P1)))
      (t := (Finset.univ : Finset (Fin pk.numPkts × Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun m => globalModeWeight pk.numPkts (intVal 2 t) P1 m * (β m).val)
    rw [← hfib_w]
    refine Finset.sum_congr rfl (fun ⟨pkt, g⟩ _ => ?_)
    rw [← Finset.sum_attach (Finset.univ.filter _)]
    exact (Equiv.sum_comp (fiberEquiv pkt g)
      (fun m => globalModeWeight pk.numPkts (intVal 2 t) P1 m.1 * (β m.1).val)).symm
  have hdvd_prod :
      (2 : D.UnramQuot P1) ^ (∑ m : GlobalMode pk.numPkts (intVal 2 t) P1,
          globalModeWeight pk.numPkts (intVal 2 t) P1 m * (β m).val) ∣
        ∏ pg : Fin pk.numPkts × Fin r,
          extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (β (pg.1, m.1.1, m.1.2)).val) := by
    rw [hsum_part, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun ⟨pkt, g⟩ _ =>
      pkt_extractCoeff_dvd G pk ht hi hP1 ζq xBits yBits pkt g β)
  have hzero : ∏ pg : Fin pk.numPkts × Fin r,
      extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
        (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
        (fun m => (β (pg.1, m.1.1, m.1.2)).val) = 0 := by
    have h1 := dvd_trans (pow_dvd_pow (2 : D.UnramQuot P1) hnot) hdvd_prod
    rwa [h2P1_zero, zero_dvd_iff] at h1
  rw [hzero, zero_mul]

/-- **OpenAI [378] Exact Child Factorization Theorem Eq. (D.16):**
At every active node `t in gridS 2 a \ {0}` with `intVal 2 t < a` and every interpolation
point `ζq : D.UnramQuot P1` (`1 <= P <= P1`), the deformed partition function factors EXACTLY
modulo `2^P1` as the sum over valid mode-exponent tuples `beta` of the product of the `r`
child network contractions! -/
theorem exact_child_factorization_d16
    (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)
    {t : ℤ} (ht : t ∈ (gridS 2 a).erase 0) (hi : intVal 2 t < a)
    (hP1 : 1 ≤ P1) (hPP1 : P ≤ P1) (ζq : D.UnramQuot P1) :
    FShiftedEvalQuot G pk P1 t ζq =
      ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
        ∏ g : Fin r, (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).weightedZ := by
  let i : Fin a := ⟨intVal 2 t, hi⟩
  unfold FShiftedEvalQuot
  simp_rw [prod_row_expand_validModeTuples G pk ht hi hP1 ζq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ yBits : Fin G.M → Bool, ∑ xBits : Fin G.M → Bool,
          ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
            (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
              (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
              ((∏ pg : Fin pk.numPkts × Fin r,
                  extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
                    (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
                    (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
               (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                  (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val))) =
        ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
          ∑ xy : (Fin G.M → Bool) × (Fin G.M → Bool),
            (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => xy.2 e.1))) *
              (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xy.1 e.1))) *
              ((∏ pg : Fin pk.numPkts × Fin r,
                  extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xy.1 e'.1) (fun e' => xy.2 e'.1))
                    (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => xy.2 e'.1))
                    (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
               (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                  (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xy.1) ^ (β m).val)) := by
    have hinner : ∀ yBits : Fin G.M → Bool,
        (∑ xBits : Fin G.M → Bool,
            ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
              (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
                (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
                ((∏ pg : Fin pk.numPkts × Fin r,
                    extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
                      (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
                      (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
                 (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                    (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val))) =
          ∑ β ∈ validModeTuples (globalModeWeight pk.numPkts (intVal 2 t) P1) P1,
            ∑ xBits : Fin G.M → Bool,
              (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
                (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
                ((∏ pg : Fin pk.numPkts × Fin r,
                    extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
                      (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
                      (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
                 (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
                    (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val)) :=
      fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  -- Exact bit-partition equivalence between `(X, Y)` and `∀ g : Fin r, (Fin (child g).M → Bool)`.
  let fBits (xy : (Fin G.M → Bool) × (Fin G.M → Bool)) (g : Fin r)
      (pe : Fin ((childRowPortsG G pk i g).card + (childColPortsG G pk i g).card)) : Bool :=
    match (childPortEquiv G pk i g).symm pe with
    | Sum.inl e => xy.2 e.1
    | Sum.inr e => xy.1 e.1
  let eqBits : ((Fin G.M → Bool) × (Fin G.M → Bool)) ≃
      (∀ g : Fin r, Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M → Bool) :=
    { toFun := fBits
      invFun := fun bits =>
        (fun e => bits (pk.symCol (G.colOf e) i)
            (childPortEquiv G pk i _ (Sum.inr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)),
         fun e => bits (pk.symRow (G.rowOf e) i)
            (childPortEquiv G pk i _ (Sum.inl ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)))
      left_inv := fun ⟨xBits, yBits⟩ => by
        refine Prod.ext (funext fun e => ?_) (funext fun e => ?_) <;> simp [fBits]
      right_inv := fun bits => by
        funext g pe
        dsimp only [fBits]
        cases hp : (childPortEquiv G pk i g).symm pe with
        | inl e =>
          have hpe : pe = childPortEquiv G pk i g (Sum.inl e) :=
            ((Equiv.apply_symm_apply (childPortEquiv G pk i g) pe).symm.trans
              (congrArg (childPortEquiv G pk i g) hp))
          have hg : pk.symRow (G.rowOf e.1) i = g := (Finset.mem_filter.mp e.2).2
          have haux : ∀ (g1 g2 : Fin r) (h : g1 = g2) (e0 : Fin G.M)
              (h1 : e0 ∈ childRowPortsG G pk i g1) (h2 : e0 ∈ childRowPortsG G pk i g2),
              bits g1 (childPortEquiv G pk i g1 (Sum.inl ⟨e0, h1⟩)) =
                bits g2 (childPortEquiv G pk i g2 (Sum.inl ⟨e0, h2⟩)) := by
            rintro g1 _ rfl e0 h1 h2; rfl
          rw [hpe]
          exact haux _ g hg e.1 _ e.2
        | inr e =>
          have hpe : pe = childPortEquiv G pk i g (Sum.inr e) :=
            ((Equiv.apply_symm_apply (childPortEquiv G pk i g) pe).symm.trans
              (congrArg (childPortEquiv G pk i g) hp))
          have hg : pk.symCol (G.colOf e.1) i = g := (Finset.mem_filter.mp e.2).2
          have haux : ∀ (g1 g2 : Fin r) (h : g1 = g2) (e0 : Fin G.M)
              (h1 : e0 ∈ childColPortsG G pk i g1) (h2 : e0 ∈ childColPortsG G pk i g2),
              bits g1 (childPortEquiv G pk i g1 (Sum.inr ⟨e0, h1⟩)) =
                bits g2 (childPortEquiv G pk i g2 (Sum.inr ⟨e0, h2⟩)) := by
            rintro g1 _ rfl e0 h1 h2; rfl
          rw [hpe]
          exact haux _ g hg e.1 _ e.2 }
  have hfBits_inl : ∀ (xBits yBits : Fin G.M → Bool) (g : Fin r)
      (e : {e : Fin G.M // e ∈ childRowPortsG G pk ⟨intVal 2 t, hi⟩ g}),
      fBits (xBits, yBits) g (childPortEquiv G pk ⟨intVal 2 t, hi⟩ g (Sum.inl e)) = yBits e.1 :=
    fun xBits yBits g e => by simp only [fBits, i, Equiv.symm_apply_apply]
  have hfBits_inr : ∀ (xBits yBits : Fin G.M → Bool) (g : Fin r)
      (e : {e : Fin G.M // e ∈ childColPortsG G pk ⟨intVal 2 t, hi⟩ g}),
      fBits (xBits, yBits) g (childPortEquiv G pk ⟨intVal 2 t, hi⟩ g (Sum.inr e)) = xBits e.1 :=
    fun xBits yBits g e => by simp only [fBits, i, Equiv.symm_apply_apply]
  have hRHS_expand :
      ∏ g : Fin r, (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).weightedZ =
        ∑ xy : (Fin G.M → Bool) × (Fin G.M → Bool),
          ∏ g : Fin r,
            (∏ u : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nRow,
                D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u
                  (fun pe => fBits xy g pe.1))) *
            (∏ pkt : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nCol,
                D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colVal pkt
                  (fun pe => fBits xy g pe.1))) := by
    have hchildZ : ∀ g : Fin r,
        (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).weightedZ =
          ∑ bits : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).M → Bool,
            (∏ u : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nRow,
                D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u (fun pe => bits pe.1))) *
            (∏ pkt : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nCol,
                D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colVal pkt (fun pe => bits pe.1))) := by
      intro g
      unfold WeightedBTN.weightedZ WeightedBTN.rawWeightedZ WeightedBTN.rawWeightedZAt
      change 1 * _ = _
      rw [one_mul]
    simp_rw [hchildZ]
    rw [Fintype.prod_sum, ← Equiv.sum_comp eqBits]
    rfl
  rw [hRHS_expand]
  refine Finset.sum_congr rfl (fun ⟨xBits, yBits⟩ _ => ?_)
  -- Factor old row/col vertex products over `g : Fin r`.
  have hRowFactor :
      (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
      (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) =
        ∏ g : Fin r, ∏ u : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nRow,
          D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u
            (fun pe => fBits (xBits, yBits) g pe.1)) := by
    have hfibR := Finset.prod_fiberwise_of_maps_to
      (g := fun u : Fin G.nRow => pk.symRow u i)
      (s := (Finset.univ : Finset (Fin G.nRow))) (t := (Finset.univ : Finset (Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun u => D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1)))
    have hfibC := Finset.prod_fiberwise_of_maps_to
      (g := fun v : Fin G.nCol => pk.symCol v i)
      (s := (Finset.univ : Finset (Fin G.nCol))) (t := (Finset.univ : Finset (Fin r)))
      (fun _ _ => Finset.mem_univ _)
      (fun v => D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1)))
    rw [← hfibR, ← hfibC, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun g _ => ?_)
    change (∏ u ∈ childOldRowG G pk i g, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
      (∏ v ∈ childOldColG G pk i g, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) = _
    rw [← Finset.prod_attach (childOldRowG G pk i g), ← Finset.prod_attach (childOldColG G pk i g)]
    symm
    change ∏ u : Fin ((childOldRowG G pk i g).card + (childOldColG G pk i g).card),
        D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).rowVal u
          (fun pe => fBits (xBits, yBits) g pe.1)) = _
    rw [← Equiv.prod_comp (childVertEquiv G pk i g), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl (fun uR _ => ?_)
      dsimp only [buildChildBTN]
      generalize h : (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g).symm
        (childVertEquiv G pk i g (Sum.inl uR)) = x
      have hx : x = Sum.inl uR := by
        rw [← h]; exact Equiv.symm_apply_apply (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g) (Sum.inl uR)
      subst hx
      simp only [hfBits_inl]
    · refine Finset.prod_congr rfl (fun uC _ => ?_)
      dsimp only [buildChildBTN]
      generalize h : (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g).symm
        (childVertEquiv G pk i g (Sum.inr uC)) = x
      have hx : x = Sum.inr uC := by
        rw [← h]; exact Equiv.symm_apply_apply (childVertEquiv G pk ⟨intVal 2 t, hi⟩ g) (Sum.inr uC)
      subst hx
      simp only [hfBits_inr]
  -- Factor packet `extractCoeff` and source-mode `L_Z^beta_Z` products over `(g, pkt)`.
  have hPktFactor :
      (∏ pg : Fin pk.numPkts × Fin r,
          extractCoeff (pktLocTerm G pk P1 t hi ζq pg.1 pg.2 (fun e' => xBits e'.1) (fun e' => yBits e'.1))
            (pktModeCoeff G pk ht hi hP1 ζq pg.1 pg.2 (fun e' => yBits e'.1))
            (fun m => (β (pg.1, m.1.1, m.1.2)).val)) *
      (∏ m : GlobalMode pk.numPkts (intVal 2 t) P1,
          (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val) =
        ∏ g : Fin r, ∏ pkt : Fin (buildChildBTN G pk ht hi hP1 hPP1 ζq g β).nCol,
          D.canonLift (P1 := P1) ((buildChildBTN G pk ht hi hP1 hPP1 ζq g β).colVal pkt
            (fun pe => fBits (xBits, yBits) g pe.1)) := by
    have hcl_id : ∀ x : D.UnramQuot P1, D.canonLift (P0 := P1) (P1 := P1) x = x := fun x => by
      simpa [D.reduceQuot_refl] using D.reduceQuot_canonLift hP1 le_rfl x
    have hfib_src := Finset.prod_fiberwise_of_maps_to
      (g := fun m : GlobalMode pk.numPkts (intVal 2 t) P1 => (modeSource pk.pktPair i m.1 m.2.1, m.1))
      (s := (Finset.univ : Finset (GlobalMode pk.numPkts (intVal 2 t) P1)))
      (t := (Finset.univ : Finset (Fin r × Fin pk.numPkts)))
      (fun _ _ => Finset.mem_univ _)
      (fun m => (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val)
    rw [Fintype.prod_prod_type_right, ← hfib_src, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun g _ => ?_)
    rw [← Finset.prod_mul_distrib]
    change ∏ pkt : Fin pk.numPkts, _ = ∏ pkt : Fin pk.numPkts, _
    refine Finset.prod_congr rfl (fun pkt _ => ?_)
    dsimp only [buildChildBTN]
    rw [hcl_id]
    congr 1
    · simp only [hfBits_inl, hfBits_inr]
    · let srcSet := Finset.univ.filter (fun p : Fin (2 ^ (i.val + 1)) × Fin (P1 - 1) =>
        modeSource pk.pktPair i pkt p.1 = g)
      let eSrc : {p // p ∈ srcSet} ≃
          {m : GlobalMode pk.numPkts (intVal 2 t) P1 //
            m ∈ Finset.univ.filter (fun m => (modeSource pk.pktPair i m.1 m.2.1, m.1) = (g, pkt))} :=
        { toFun := fun p => ⟨(pkt, p.1.1, p.1.2), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp p.2).2 rfl⟩⟩
          invFun := fun m => ⟨(m.1.2.1, m.1.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp m.2).2
            have hp : m.1.1 = pkt := congrArg Prod.snd h
            have hg : modeSource pk.pktPair i m.1.1 m.1.2.1 = g := congrArg Prod.fst h
            simpa [hp] using hg⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun m => by
            apply Subtype.ext
            have hp : m.1.1 = pkt := congrArg Prod.snd (Finset.mem_filter.mp m.2).2
            exact Prod.ext hp.symm rfl }
      have hLHS_src :
          ∏ m ∈ Finset.univ.filter (fun m : GlobalMode pk.numPkts (intVal 2 t) P1 =>
              (modeSource pk.pktPair i m.1 m.2.1, m.1) = (g, pkt)),
            (modeLinForm D P1 pk i m.1 m.2.1 m.2.2 xBits) ^ (β m).val =
          ∏ p ∈ srcSet.attach,
            (modeLinForm D P1 pk i pkt p.1.1 p.1.2 xBits) ^ (β (pkt, p.1.1, p.1.2)).val := by
        rw [← Finset.prod_attach (Finset.univ.filter _)]
        exact (Equiv.prod_comp eSrc (fun m =>
          (modeLinForm D P1 pk i m.1.1 m.1.2.1 m.1.2.2 xBits) ^ (β m.1).val)).symm
      rw [hLHS_src]
      change _ = ∏ m ∈ srcSet, _
      rw [← Finset.prod_attach srcSet]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      congr 1
      have hp_src : modeSource pk.pktPair i pkt p.1.1 = g := (Finset.mem_filter.mp p.2).2
      dsimp only [modeLinForm]
      simp only [hfBits_inr]
      split_ifs with heq
      · rfl
      · rw [Finset.sum_attach (childPktCols G pk i pkt g)
          (fun e' => if tileBase i.val (pk.edgeSlot e').val = p.1.1.val ∧ xBits e' then
            ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ p.1.2.val else 0)]
        have hite : ∀ e' : Fin G.M,
            (if tileBase i.val (pk.edgeSlot e').val = p.1.1.val ∧ xBits e' then
              ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ p.1.2.val else 0) =
            if tileBase i.val (pk.edgeSlot e').val = p.1.1.val then
              (if xBits e' then ((tileIdx i.val (pk.edgeSlot e').val : ℕ) : D.UnramQuot P1) ^ p.1.2.val else 0)
            else 0 := by
              intro e'
              by_cases h1 : tileBase i.val (pk.edgeSlot e').val = p.1.1.val
              · by_cases h2 : xBits e' = true <;> simp [h1, h2]
              · simp [h1]
        have hRHS_filt : ∑ x ∈ childPktCols G pk i pkt g,
            (if tileBase i.val (pk.edgeSlot x).val = p.1.1.val ∧ xBits x = true then
              ((tileIdx i.val (pk.edgeSlot x).val : ℕ) : D.UnramQuot P1) ^ p.1.2.val else 0) =
            ∑ x ∈ (childPktCols G pk i pkt g).filter
                (fun e' => tileBase i.val (pk.edgeSlot e').val = p.1.1.val),
              if xBits x = true then
                ((tileIdx i.val (pk.edgeSlot x).val : ℕ) : D.UnramQuot P1) ^ p.1.2.val
              else 0 := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun e' _ => hite e')
        rw [hRHS_filt]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e'
        simp only [childPktCols, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpkt, htb⟩
          have hcol_g : pk.symCol (G.colOf e') i = g := by
            have h1 := pk.edge_colSym_eq e' i
            rw [hpkt] at h1
            rw [h1, ← hp_src]
            unfold pktColSym modeSource
            rw [← testBit_tileBase i.val (pk.edgeSlot e').val, htb]
          exact ⟨⟨hpkt, hcol_g⟩, htb⟩
        · rintro ⟨⟨hpkt, _⟩, htb⟩
          exact ⟨hpkt, htb⟩
  rw [hRowFactor, hPktFactor, ← Finset.prod_mul_distrib]

end ChildConstruction

/-- Concrete non-degenerate intended-domain witness: embedding a 1-edge unconstrained `BTN` into
`WeightedBTN D 2` preserves `Z = 2`! -/
private example (D : UnramData 2) :
    let G : BTN :=
      { V := Bool
        E := Unit
        src := fun _ => false
        dst := fun _ => true
        bipartite := id
        vertexPred := fun _ _ => true }
    let hBip : G.IsProperTwoColoring := fun _ => by change false ≠ true; decide
    (ofBTN D (P := 2) (by norm_num) G hBip).weightedZ = (2 : D.UnramQuot 2) := by
  intro G hBip
  rw [ofBTN_weightedZ D (by norm_num) G hBip]
  have hZ : G.Z = 2 := by
    unfold BTN.Z
    simp [G]
  rw [hZ, Nat.cast_ofNat]

end SubexpFactoring.ChildFactorization
