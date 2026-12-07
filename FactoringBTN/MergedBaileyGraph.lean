module

public import FactoringBTN.BaileyFFT
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boolean Tensor Network (`BTN`) Interface & Selective-Bipartition Graph Topology

This module defines honest Parsimonious Boolean Tensor Networks (`BTN`), the exact
partition function `Z(G)`, edge count, vertex degrees, max degree, and strict
2-coloring, and constructs the explicit bit-level bipartite graph of the 2-stage
Merged-Transpose Bailey-FFT network (proving strict 2-coloring, exact closed-form
bipartite edge counts for both general multiplication and fixed-`N` factoring,
and the universal vertex degree bound `deg v <= 3 * L2 * w`).
-/

@[expose] public section

namespace FactoringBTN.MergedBailey

open scoped BigOperators
open FactoringBTN.BaileyFFT

/-! ### 1. Honest Parsimonious Boolean Tensor Networks (`BTN`) -/

/-- Set of edges incident to vertex `v` in a graph with endpoint maps `src, dst`. -/
def incidentSet {V E : Type} [Fintype E] [DecidableEq V]
    (src dst : E → V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => src e = v ∨ dst e = v)

lemma mem_incident_src {V E : Type} [Fintype E] [DecidableEq V]
    {src dst : E → V} {e : E} {v : V} (h : src e = v) :
    e ∈ incidentSet src dst v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl h⟩

lemma mem_incident_dst {V E : Type} [Fintype E] [DecidableEq V]
    {src dst : E → V} {e : E} {v : V} (h : dst e = v) :
    e ∈ incidentSet src dst v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr h⟩

/-- A Boolean Tensor Network (`BTN`) with finite vertices `V`, finite bit-edges `E`,
endpoints `src, dst`, 2-coloring `bipartite : V -> Bool`, and local Boolean vertex
predicates `vertexPred v` depending ONLY on the incident edges of `v`. -/
structure BTN where
  V : Type
  E : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finE : Fintype E]
  [decE : DecidableEq E]
  src : E → V
  dst : E → V
  bipartite : V → Bool
  vertexPred : ∀ v : V, (incidentSet src dst v → Bool) → Bool

attribute [instance] BTN.finV BTN.decV BTN.finE BTN.decE

namespace BTN

/-- Incident edge finset of vertex `v`. -/
abbrev incidentEdges (G : BTN) (v : G.V) : Finset G.E :=
  incidentSet G.src G.dst v

/-- Restriction of a global bit assignment `x : G.E -> Bool` to a subset of edges `S`. -/
def restrict (G : BTN) (x : G.E → Bool) (S : Finset G.E) : S → Bool :=
  fun e => x e.1

/-- An assignment `x : G.E -> Bool` is valid iff every vertex predicate evaluates to `true`. -/
def validAssign (G : BTN) (x : G.E → Bool) : Prop :=
  ∀ v : G.V, G.vertexPred v (G.restrict x (G.incidentEdges v)) = true

instance (G : BTN) : DecidablePred G.validAssign :=
  fun x => Fintype.decidableForallFintype
    (p := fun v => G.vertexPred v (G.restrict x (G.incidentEdges v)) = true)

/-- Exact partition function `Z(G) = #{x : E -> Bool | forall v, vertexPred v (restrict x (incidentEdges v)) = true}`. -/
def Z (G : BTN) : ℕ :=
  (Finset.univ.filter (fun x : G.E → Bool =>
    ∀ v : G.V, G.vertexPred v (G.restrict x (G.incidentEdges v)) = true)).card

/-- Total number of bit-edges `|E(G)|`. -/
def edgeCount (G : BTN) : ℕ := Fintype.card G.E

/-- Degree of vertex `v` (`|incidentEdges v|`). -/
def deg (G : BTN) (v : G.V) : ℕ := (G.incidentEdges v).card

/-- Maximum vertex degree across all vertices of `G`. -/
def maxDeg (G : BTN) : ℕ := Finset.univ.sup G.deg

/-- Strict 2-coloring condition: every edge connects vertices of opposite colors. -/
def IsProperTwoColoring (G : BTN) : Prop :=
  ∀ e : G.E, G.bipartite (G.src e) ≠ G.bipartite (G.dst e)

end BTN

/-! ### 2. Bit-Level Bipartite Graph of the Merged-Transpose Bailey-FFT BTN -/

/-- Vertices of the 2-stage Merged-Transpose Bailey-FFT BTN. -/
inductive MBVertex (P : MergedBaileyParams) (fixedN : Bool) where
  | fwd1A (i : Fin P.L2)
  | fwd1B (i : Fin P.L2)
  | merged (t : Fin P.L1)
  | inv2 (i : Fin P.L2)
  | carry (ell : Fin P.L)
  | subdiv (q : Fin (P.halfL - 1)) (b : Fin P.w)
  | pinA (bit : Fin P.d)
  | pinB (bit : Fin P.d)
  | pinZ (bit : Fin (if fixedN then 0 else 2 * P.d))
  | chainSubdiv (i : Fin (if fixedN then P.L2 - 1 else 0)) (isN : Bool)
  deriving DecidableEq

/-- Bit-edges of the 2-stage Merged-Transpose Bailey-FFT BTN with selective bipartition
(subdividing ONLY the `(L/2 - 1) * w` `Inv2 -> K_odd` edges, plus `4*(L2 - 1)` edges for
the `1 < P < N` chain when `fixedN = true`). -/
inductive MBEdge (P : MergedBaileyParams) (fixedN : Bool) where
  | pinAEdge (bit : Fin P.d)
  | pinBEdge (bit : Fin P.d)
  | pinZEdge (bit : Fin (if fixedN then 0 else 2 * P.d))
  | fwd1AToM (i : Fin P.L2) (t : Fin P.L1) (b : Fin P.w)
  | fwd1BToM (i : Fin P.L2) (t : Fin P.L1) (b : Fin P.w)
  | mToInv2 (t : Fin P.L1) (i : Fin P.L2) (b : Fin P.w)
  | inv2ToKEven (q : Fin P.halfL) (b : Fin P.w)
  | inv2ToSubdiv (q : Fin (P.halfL - 1)) (b : Fin P.w)
  | subdivToKOdd (q : Fin (P.halfL - 1)) (b : Fin P.w)
  | carryChain (ell : Fin (P.L - 1)) (b : Fin P.wc)
  | chainIn (i : Fin (if fixedN then P.L2 - 1 else 0)) (isN : Bool)
  | chainOut (i : Fin (if fixedN then P.L2 - 1 else 0)) (isN : Bool)
  deriving DecidableEq

def mbVertexEquiv (P : MergedBaileyParams) (fixedN : Bool) :
    MBVertex P fixedN ≃
      (Fin P.L2 ⊕ Fin P.L2 ⊕ Fin P.L1 ⊕ Fin P.L2 ⊕ Fin P.L ⊕
        (Fin (P.halfL - 1) × Fin P.w) ⊕ Fin P.d ⊕ Fin P.d ⊕
        Fin (if fixedN then 0 else 2 * P.d) ⊕
        (Fin (if fixedN then P.L2 - 1 else 0) × Bool)) where
  toFun
    | .fwd1A i => Sum.inl i
    | .fwd1B i => Sum.inr (Sum.inl i)
    | .merged t => Sum.inr (Sum.inr (Sum.inl t))
    | .inv2 i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .carry ell => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ell))))
    | .subdiv q b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))))
    | .pinA bit => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl bit))))))
    | .pinB bit => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl bit)))))))
    | .pinZ bit => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl bit))))))))
    | .chainSubdiv i isN =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, isN)))))))))
  invFun
    | Sum.inl i => .fwd1A i
    | Sum.inr (Sum.inl i) => .fwd1B i
    | Sum.inr (Sum.inr (Sum.inl t)) => .merged t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .inv2 i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ell)))) => .carry ell
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))) => .subdiv q b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl bit)))))) => .pinA bit
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl bit))))))) => .pinB bit
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl bit)))))))) => .pinZ bit
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, isN))))))))) =>
        .chainSubdiv i isN
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with i | i | t | i | ell | ⟨q, b⟩ | bit | bit | bit | ⟨i, isN⟩ <;> rfl

def mbEdgeEquiv (P : MergedBaileyParams) (fixedN : Bool) :
    MBEdge P fixedN ≃
      (Fin P.d ⊕ Fin P.d ⊕ Fin (if fixedN then 0 else 2 * P.d) ⊕
        (Fin P.L2 × Fin P.L1 × Fin P.w) ⊕
        (Fin P.L2 × Fin P.L1 × Fin P.w) ⊕
        (Fin P.L1 × Fin P.L2 × Fin P.w) ⊕
        (Fin P.halfL × Fin P.w) ⊕
        (Fin (P.halfL - 1) × Fin P.w) ⊕
        (Fin (P.halfL - 1) × Fin P.w) ⊕
        (Fin (P.L - 1) × Fin P.wc) ⊕
        (Fin (if fixedN then P.L2 - 1 else 0) × Bool) ⊕
        (Fin (if fixedN then P.L2 - 1 else 0) × Bool)) where
  toFun
    | .pinAEdge bit => Sum.inl bit
    | .pinBEdge bit => Sum.inr (Sum.inl bit)
    | .pinZEdge bit => Sum.inr (Sum.inr (Sum.inl bit))
    | .fwd1AToM i t b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t, b))))
    | .fwd1BToM i t b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t, b)))))
    | .mToInv2 t i b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i, b))))))
    | .inv2ToKEven q b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))))
    | .inv2ToSubdiv q b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))))))
    | .subdivToKOdd q b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))))))
    | .carryChain ell b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ell, b))))))))))
    | .chainIn i isN =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, isN)))))))))))
    | .chainOut i isN =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, isN)))))))))))
  invFun
    | Sum.inl bit => .pinAEdge bit
    | Sum.inr (Sum.inl bit) => .pinBEdge bit
    | Sum.inr (Sum.inr (Sum.inl bit)) => .pinZEdge bit
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t, b)))) => .fwd1AToM i t b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, t, b))))) => .fwd1BToM i t b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, i, b)))))) => .mToInv2 t i b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))))) => .inv2ToKEven q b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))))) => .inv2ToSubdiv q b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))))))) => .subdivToKOdd q b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ell, b)))))))))) =>
        .carryChain ell b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, isN))))))))))) =>
        .chainIn i isN
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, isN))))))))))) =>
        .chainOut i isN
  left_inv e := by cases e <;> rfl
  right_inv s := by
    rcases s with bit | bit | bit | ⟨i, t, b⟩ | ⟨i, t, b⟩ | ⟨t, i, b⟩ | ⟨q, b⟩ | ⟨q, b⟩ | ⟨q, b⟩ | ⟨ell, b⟩ | ⟨i, isN⟩ | ⟨i, isN⟩ <;> rfl

instance (P : MergedBaileyParams) (fixedN : Bool) : Fintype (MBVertex P fixedN) :=
  Fintype.ofEquiv _ (mbVertexEquiv P fixedN).symm

instance (P : MergedBaileyParams) (fixedN : Bool) : Fintype (MBEdge P fixedN) :=
  Fintype.ofEquiv _ (mbEdgeEquiv P fixedN).symm

/-- Selective 2-coloring of `MBVertex P fixedN`. -/
def mbColor (P : MergedBaileyParams) (fixedN : Bool) : MBVertex P fixedN → Bool
  | .fwd1A _ => false
  | .fwd1B _ => false
  | .merged _ => true
  | .inv2 _ => false
  | .carry ell => ell.val % 2 == 0
  | .subdiv _ _ => true
  | .pinA _ => true
  | .pinB _ => true
  | .pinZ bit => !((bit.val / P.k) % 2 == 0)
  | .chainSubdiv _ _ => true

/-- Source endpoint of each bit-edge in `MBEdge P fixedN`. -/
def mbSrc (P : MergedBaileyParams) (fixedN : Bool) : MBEdge P fixedN → MBVertex P fixedN
  | .pinAEdge bit => .pinA bit
  | .pinBEdge bit => .pinB bit
  | .pinZEdge bit => .pinZ bit
  | .fwd1AToM i _ _ => .fwd1A i
  | .fwd1BToM i _ _ => .fwd1B i
  | .mToInv2 t _ _ => .merged t
  | .inv2ToKEven q _ => .inv2 ⟨(2 * q.val) % P.L2, Nat.mod_lt _ P.L2_pos⟩
  | .inv2ToSubdiv q _ => .inv2 ⟨(2 * q.val + 1) % P.L2, Nat.mod_lt _ P.L2_pos⟩
  | .subdivToKOdd q b => .subdiv q b
  | .carryChain ell _ => .carry ⟨ell.val, by omega⟩
  | .chainIn i _ => .fwd1A ⟨i.val, by
      cases fixedN with
      | false => exact absurd i.isLt (Nat.not_lt_zero _)
      | true => have hi := i.isLt; simp only [↓reduceIte] at hi; omega⟩
  | .chainOut i isN => .chainSubdiv i isN

/-- Destination endpoint of each bit-edge in `MBEdge P fixedN`. -/
def mbDst (P : MergedBaileyParams) (fixedN : Bool) : MBEdge P fixedN → MBVertex P fixedN
  | .pinAEdge bit => .fwd1A ⟨(bit.val / P.k) % P.L2, Nat.mod_lt _ P.L2_pos⟩
  | .pinBEdge bit => .fwd1B ⟨(bit.val / P.k) % P.L2, Nat.mod_lt _ P.L2_pos⟩
  | .pinZEdge bit => .carry ⟨bit.val / P.k, by
      cases fixedN with
      | true => exact absurd bit.isLt (Nat.not_lt_zero _)
      | false =>
        have hlt2d : bit.val < 2 * P.d := by simp
        have h1 : bit.val < P.k * P.L := by
          rw [mul_comm P.k P.L]
          exact lt_of_lt_of_le hlt2d P.two_mul_d_le_L_mul_k
        exact Nat.div_lt_of_lt_mul h1⟩
  | .fwd1AToM _ t _ => .merged t
  | .fwd1BToM _ t _ => .merged t
  | .mToInv2 _ i _ => .inv2 i
  | .inv2ToKEven q _ => .carry ⟨2 * q.val, by have := q.isLt; have := P.two_mul_halfL; omega⟩
  | .inv2ToSubdiv q b => .subdiv q b
  | .subdivToKOdd q _ => .carry ⟨2 * q.val + 1, by have := q.isLt; have := P.two_mul_halfL; omega⟩
  | .carryChain ell _ => .carry ⟨ell.val + 1, by have := ell.isLt; have := P.L_pos; omega⟩
  | .chainIn i isN => .chainSubdiv i isN
  | .chainOut i _ => .fwd1A ⟨i.val + 1, by
      cases fixedN with
      | false => exact absurd i.isLt (Nat.not_lt_zero _)
      | true => have hi := i.isLt; simp only [↓reduceIte] at hi; have := P.L2_pos; omega⟩

/-- **Strict 2-Coloring Theorem:** Every bit-edge in `MBEdge P fixedN` connects vertices
of strictly opposite colors (zero monochromatic edges). -/
theorem mb_color_ne (P : MergedBaileyParams) (fixedN : Bool) (e : MBEdge P fixedN) :
    mbColor P fixedN (mbSrc P fixedN e) ≠ mbColor P fixedN (mbDst P fixedN e) := by
  cases e with
  | pinAEdge _ => simp [mbSrc, mbDst, mbColor]
  | pinBEdge _ => simp [mbSrc, mbDst, mbColor]
  | pinZEdge bit =>
    simp only [mbSrc, mbDst, mbColor]
    cases ((bit.val / P.k) % 2 == 0) <;> decide
  | fwd1AToM _ _ _ => simp [mbSrc, mbDst, mbColor]
  | fwd1BToM _ _ _ => simp [mbSrc, mbDst, mbColor]
  | mToInv2 _ _ _ => simp [mbSrc, mbDst, mbColor]
  | inv2ToKEven q _ => simp [mbSrc, mbDst, mbColor]
  | inv2ToSubdiv _ _ => simp [mbSrc, mbDst, mbColor]
  | subdivToKOdd q _ =>
    simp only [mbSrc, mbDst, mbColor]
    have : (2 * q.val + 1) % 2 = 1 := by omega
    simp [this]
  | carryChain ell _ =>
    simp only [mbSrc, mbDst, mbColor]
    have h : ell.val % 2 = 0 ∨ ell.val % 2 = 1 := by omega
    rcases h with h0 | h1
    · have : (ell.val + 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (ell.val + 1) % 2 = 0 := by omega
      simp [h1, this]
  | chainIn _ _ => simp [mbSrc, mbDst, mbColor]
  | chainOut _ _ => simp [mbSrc, mbDst, mbColor]

/-! ### 3. Exact Closed-Form Bipartite Edge Count & Max-Degree Bounds -/

theorem card_MBEdge_false (P : MergedBaileyParams) :
    Fintype.card (MBEdge P false) =
      4 * P.d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc := by
  rw [Fintype.card_congr (mbEdgeEquiv P false)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
  have h1 : P.L1 * P.L2 = P.L := P.L1_mul_L2
  have h2 : 2 * P.halfL = P.L := P.two_mul_halfL
  have h3 : 2 ≤ P.halfL := P.two_le_halfL
  have h4 : 4 ≤ P.L := P.four_le_L
  have h1z : (P.L1 : ℤ) * P.L2 = P.L := by exact_mod_cast h1
  have h2z : 2 * (P.halfL : ℤ) = P.L := by exact_mod_cast h2
  zify [show 1 ≤ 4 * P.L by omega, show 1 ≤ P.L by omega, show 1 ≤ P.halfL by omega]
  nlinarith

theorem card_MBEdge_true (P : MergedBaileyParams) :
    Fintype.card (MBEdge P true) =
      2 * P.d + (4 * P.L - 1) * P.w + (P.halfL - 1) * P.w + (P.L - 1) * P.wc + 4 * (P.L2 - 1) := by
  rw [Fintype.card_congr (mbEdgeEquiv P true)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ↓reduceIte]
  have h1 : P.L1 * P.L2 = P.L := P.L1_mul_L2
  have h2 : 2 * P.halfL = P.L := P.two_mul_halfL
  have h3 : 2 ≤ P.halfL := P.two_le_halfL
  have h4 : 4 ≤ P.L := P.four_le_L
  have h5 : 2 ≤ P.L2 := P.two_le_L2
  have h1z : (P.L1 : ℤ) * P.L2 = P.L := by exact_mod_cast h1
  have h2z : 2 * (P.halfL : ℤ) = P.L := by exact_mod_cast h2
  zify [show 1 ≤ 4 * P.L by omega, show 1 ≤ P.L by omega,
    show 1 ≤ P.halfL by omega, show 1 ≤ P.L2 by omega]
  nlinarith

private lemma card_filter_le_of_inj {α β : Type} [Fintype α] [Fintype β]
    (p : α → Prop) [DecidablePred p] (f : {a : α // p a} → β) (hf : Function.Injective f) :
    (Finset.univ.filter p).card ≤ Fintype.card β := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_le_of_injective f hf

/-- Every vertex in `MBVertex P fixedN` has degree at most `3 * L2 * w`. -/
theorem mb_deg_le (P : MergedBaileyParams) (fixedN : Bool) (v : MBVertex P fixedN) :
    (incidentSet (mbSrc P fixedN) (mbDst P fixedN) v).card ≤ 3 * P.L2 * P.w := by
  have hL2_ge2 : 2 ≤ P.L2 := P.two_le_L2
  have hw_ge5 : 5 ≤ P.w := by unfold MergedBaileyParams.w; have := P.m_ge_four; omega
  have h3L2w_ge30 : 30 ≤ 3 * P.L2 * P.w := by nlinarith
  have hk_le_w : P.k ≤ P.w := by unfold MergedBaileyParams.w; have := P.hm_ge; omega
  have hL1_le_L2 : P.L1 ≤ P.L2 := P.L1_le_L2
  cases v with
  | pinA bit =>
    have hsub : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.pinA bit) ⊆ {.pinAEdge bit} := by
      intro e he
      simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases e <;> simp_all [mbSrc, mbDst]
    exact le_trans (Finset.card_le_card hsub) (by simp; omega)
  | pinB bit =>
    have hsub : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.pinB bit) ⊆ {.pinBEdge bit} := by
      intro e he
      simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases e <;> simp_all [mbSrc, mbDst]
    exact le_trans (Finset.card_le_card hsub) (by simp; omega)
  | pinZ bit =>
    have hsub : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.pinZ bit) ⊆ {.pinZEdge bit} := by
      intro e he
      simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases e <;> simp_all [mbSrc, mbDst]
    exact le_trans (Finset.card_le_card hsub) (by simp; omega)
  | subdiv q b =>
    have hsub : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.subdiv q b) ⊆
        {.inv2ToSubdiv q b, .subdivToKOdd q b} := by
      intro e he
      simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases e <;> simp_all [mbSrc, mbDst]
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_le_two) (by omega))
  | chainSubdiv i isN =>
    have hsub : incidentSet (mbSrc P fixedN) (mbDst P fixedN) (.chainSubdiv i isN) ⊆
        {.chainIn i isN, .chainOut i isN} := by
      intro e he
      simp only [incidentSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
      cases e <;> simp_all [mbSrc, mbDst]
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_le_two) (by omega))
  | merged t =>
    let f : {e : MBEdge P fixedN // mbSrc P fixedN e = .merged t ∨ mbDst P fixedN e = .merged t} →
        Fin 3 × Fin P.L2 × Fin P.w := fun ⟨e, he⟩ =>
      match e with
      | .fwd1AToM i _ b => (0, i, b)
      | .fwd1BToM i _ b => (1, i, b)
      | .mToInv2 _ i b => (2, i, b)
      | .pinAEdge _ | .pinBEdge _ | .pinZEdge _ | .inv2ToKEven _ _
      | .inv2ToSubdiv _ _ | .subdivToKOdd _ _ | .carryChain _ _
      | .chainIn _ _ | .chainOut _ _ => False.elim (by simp [mbSrc, mbDst] at he)
    have hle := card_filter_le_of_inj _ f (by
      rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
      cases e1 with
      | fwd1AToM i1 t1 b1 =>
        cases e2 with
        | fwd1AToM i2 t2 b2 =>
          simp only [f, mbSrc, mbDst, Prod.mk.injEq] at he1 he2 hEq
          have ht1 : t1 = t := by simpa [mbSrc, mbDst] using he1
          have ht2 : t2 = t := by simpa [mbSrc, mbDst] using he2
          obtain ⟨_, rfl, rfl⟩ := hEq; subst ht1; subst ht2; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | fwd1BToM i1 t1 b1 =>
        cases e2 with
        | fwd1BToM i2 t2 b2 =>
          simp only [f, mbSrc, mbDst, Prod.mk.injEq] at he1 he2 hEq
          have ht1 : t1 = t := by simpa [mbSrc, mbDst] using he1
          have ht2 : t2 = t := by simpa [mbSrc, mbDst] using he2
          obtain ⟨_, rfl, rfl⟩ := hEq; subst ht1; subst ht2; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | mToInv2 t1 i1 b1 =>
        cases e2 with
        | mToInv2 t2 i2 b2 =>
          simp only [f, mbSrc, mbDst, Prod.mk.injEq] at he1 he2 hEq
          have ht1 : t1 = t := by simpa [mbSrc, mbDst] using he1
          have ht2 : t2 = t := by simpa [mbSrc, mbDst] using he2
          obtain ⟨_, rfl, rfl⟩ := hEq; subst ht1; subst ht2; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | _ => simp [mbSrc, mbDst] at he1)
    simp only [Fintype.card_prod, Fintype.card_fin] at hle
    exact le_trans hle (by rw [mul_assoc])
  | inv2 i =>
    let f : {e : MBEdge P fixedN // mbSrc P fixedN e = .inv2 i ∨ mbDst P fixedN e = .inv2 i} →
        Bool × Fin P.L1 × Fin P.w := fun ⟨e, he⟩ =>
      match e with
      | .mToInv2 t _ b => (false, t, b)
      | .inv2ToKEven q b =>
          (true, ⟨(2 * q.val) / P.L2, by
            have h1 : 2 * q.val < P.L2 * P.L1 := by
              rw [P.L2_mul_L1]; have := q.isLt; have := P.two_mul_halfL; omega
            exact Nat.div_lt_of_lt_mul h1⟩, b)
      | .inv2ToSubdiv q b =>
          (true, ⟨(2 * q.val + 1) / P.L2, by
            have h1 : 2 * q.val + 1 < P.L2 * P.L1 := by
              rw [P.L2_mul_L1]; have := q.isLt; have := P.two_mul_halfL; omega
            exact Nat.div_lt_of_lt_mul h1⟩, b)
      | .pinAEdge _ | .pinBEdge _ | .pinZEdge _ | .fwd1AToM _ _ _
      | .fwd1BToM _ _ _ | .subdivToKOdd _ _ | .carryChain _ _
      | .chainIn _ _ | .chainOut _ _ => False.elim (by simp [mbSrc, mbDst] at he)
    have hle := card_filter_le_of_inj _ f (by
      rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
      cases e1 with
      | mToInv2 t1 i1 b1 =>
        cases e2 with
        | mToInv2 t2 i2 b2 =>
          have hi1 : i1 = i := by simpa [mbSrc, mbDst] using he1
          have hi2 : i2 = i := by simpa [mbSrc, mbDst] using he2
          simp only [f, Prod.mk.injEq] at hEq
          obtain ⟨_, rfl, rfl⟩ := hEq; subst hi1; subst hi2; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | inv2ToKEven q1 b1 =>
        cases e2 with
        | inv2ToKEven q2 b2 =>
          have hm1 : (2 * q1.val) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he1 :
              (⟨(2 * q1.val) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          have hm2 : (2 * q2.val) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he2 :
              (⟨(2 * q2.val) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          simp only [f, Prod.mk.injEq, Fin.ext_iff] at hEq
          obtain ⟨_, hdiv, hb⟩ := hEq
          have hb' : b1 = b2 := Fin.ext hb
          have hq : 2 * q1.val = 2 * q2.val := by
            rw [← Nat.div_add_mod (2 * q1.val) P.L2, ← Nat.div_add_mod (2 * q2.val) P.L2,
              hdiv, hm1, hm2]
          have hq' : q1 = q2 := Fin.ext (by omega)
          subst hb'; subst hq'; rfl
        | inv2ToSubdiv q2 b2 =>
          have hm1 : (2 * q1.val) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he1 :
              (⟨(2 * q1.val) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          have hm2 : (2 * q2.val + 1) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he2 :
              (⟨(2 * q2.val + 1) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          simp only [f, Prod.mk.injEq, Fin.ext_iff] at hEq
          obtain ⟨_, hdiv, _⟩ := hEq
          have hq : 2 * q1.val = 2 * q2.val + 1 := by
            rw [← Nat.div_add_mod (2 * q1.val) P.L2, ← Nat.div_add_mod (2 * q2.val + 1) P.L2,
              hdiv, hm1, hm2]
          omega
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | inv2ToSubdiv q1 b1 =>
        cases e2 with
        | inv2ToKEven q2 b2 =>
          have hm1 : (2 * q1.val + 1) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he1 :
              (⟨(2 * q1.val + 1) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          have hm2 : (2 * q2.val) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he2 :
              (⟨(2 * q2.val) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          simp only [f, Prod.mk.injEq, Fin.ext_iff] at hEq
          obtain ⟨_, hdiv, _⟩ := hEq
          have hq : 2 * q1.val + 1 = 2 * q2.val := by
            rw [← Nat.div_add_mod (2 * q1.val + 1) P.L2, ← Nat.div_add_mod (2 * q2.val) P.L2,
              hdiv, hm1, hm2]
          omega
        | inv2ToSubdiv q2 b2 =>
          have hm1 : (2 * q1.val + 1) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he1 :
              (⟨(2 * q1.val + 1) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          have hm2 : (2 * q2.val + 1) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he2 :
              (⟨(2 * q2.val + 1) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          simp only [f, Prod.mk.injEq, Fin.ext_iff] at hEq
          obtain ⟨_, hdiv, hb⟩ := hEq
          have hb' : b1 = b2 := Fin.ext hb
          have hq : 2 * q1.val + 1 = 2 * q2.val + 1 := by
            rw [← Nat.div_add_mod (2 * q1.val + 1) P.L2, ← Nat.div_add_mod (2 * q2.val + 1) P.L2,
              hdiv, hm1, hm2]
          have hq' : q1 = q2 := Fin.ext (by omega)
          subst hb'; subst hq'; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | _ => simp [mbSrc, mbDst] at he1)
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hle
    have hmul : 2 * (P.L1 * P.w) ≤ 3 * P.L2 * P.w := by nlinarith
    exact le_trans hle hmul
  | fwd1B i =>
    let f : {e : MBEdge P fixedN // mbSrc P fixedN e = .fwd1B i ∨ mbDst P fixedN e = .fwd1B i} →
        (Fin P.L1 × Fin P.k) ⊕ (Fin P.L1 × Fin P.w) := fun ⟨e, he⟩ =>
      match e with
      | .pinBEdge bit =>
          Sum.inl (⟨(bit.val / P.k) / P.L2, by
            have h1 : bit.val / P.k < P.L2 * P.L1 := by
              rw [P.L2_mul_L1]
              have hlt : bit.val < P.k * P.L := by
                rw [mul_comm]; have := bit.isLt; have := P.two_mul_d_le_L_mul_k; omega
              exact Nat.div_lt_of_lt_mul hlt
            exact Nat.div_lt_of_lt_mul h1⟩, ⟨bit.val % P.k, Nat.mod_lt _ P.hk⟩)
      | .fwd1BToM _ t b => Sum.inr (t, b)
      | .pinAEdge _ | .pinZEdge _ | .fwd1AToM _ _ _ | .mToInv2 _ _ _
      | .inv2ToKEven _ _ | .inv2ToSubdiv _ _ | .subdivToKOdd _ _
      | .carryChain _ _ | .chainIn _ _ | .chainOut _ _ =>
          False.elim (by simp [mbSrc, mbDst] at he)
    have hle := card_filter_le_of_inj _ f (by
      rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
      cases e1 with
      | pinBEdge bit1 =>
        cases e2 with
        | pinBEdge bit2 =>
          have hm1 : (bit1.val / P.k) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he1 :
              (⟨(bit1.val / P.k) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          have hm2 : (bit2.val / P.k) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he2 :
              (⟨(bit2.val / P.k) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          simp only [f, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at hEq
          obtain ⟨hdiv, hmod⟩ := hEq
          have hq : bit1.val / P.k = bit2.val / P.k := by
            rw [← Nat.div_add_mod (bit1.val / P.k) P.L2, ← Nat.div_add_mod (bit2.val / P.k) P.L2,
              hdiv, hm1, hm2]
          have hval : bit1.val = bit2.val := by
            rw [← Nat.div_add_mod bit1.val P.k, ← Nat.div_add_mod bit2.val P.k, hq, hmod]
          have hbit : bit1 = bit2 := Fin.ext hval
          subst hbit; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | fwd1BToM i1 t1 b1 =>
        cases e2 with
        | fwd1BToM i2 t2 b2 =>
          have hi1 : i1 = i := by simpa [mbSrc, mbDst] using he1
          have hi2 : i2 = i := by simpa [mbSrc, mbDst] using he2
          simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq; subst hi1; subst hi2; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | _ => simp [mbSrc, mbDst] at he1)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle
    have hmul : P.L1 * P.k + P.L1 * P.w ≤ 3 * P.L2 * P.w := by nlinarith
    exact le_trans hle hmul
  | fwd1A i =>
    let f : {e : MBEdge P fixedN // mbSrc P fixedN e = .fwd1A i ∨ mbDst P fixedN e = .fwd1A i} →
        (Fin P.L1 × Fin P.k) ⊕ (Fin P.L1 × Fin P.w) ⊕ (Bool × Bool) := fun ⟨e, he⟩ =>
      match e with
      | .pinAEdge bit =>
          Sum.inl (⟨(bit.val / P.k) / P.L2, by
            have h1 : bit.val / P.k < P.L2 * P.L1 := by
              rw [P.L2_mul_L1]
              have hlt : bit.val < P.k * P.L := by
                rw [mul_comm]; have := bit.isLt; have := P.two_mul_d_le_L_mul_k; omega
              exact Nat.div_lt_of_lt_mul hlt
            exact Nat.div_lt_of_lt_mul h1⟩, ⟨bit.val % P.k, Nat.mod_lt _ P.hk⟩)
      | .fwd1AToM _ t b => Sum.inr (Sum.inl (t, b))
      | .chainIn _ isN => Sum.inr (Sum.inr (false, isN))
      | .chainOut _ isN => Sum.inr (Sum.inr (true, isN))
      | .pinBEdge _ | .pinZEdge _ | .fwd1BToM _ _ _ | .mToInv2 _ _ _
      | .inv2ToKEven _ _ | .inv2ToSubdiv _ _ | .subdivToKOdd _ _
      | .carryChain _ _ => False.elim (by simp [mbSrc, mbDst] at he)
    have hle := card_filter_le_of_inj _ f (by
      rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
      cases e1 with
      | pinAEdge bit1 =>
        cases e2 with
        | pinAEdge bit2 =>
          have hm1 : (bit1.val / P.k) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he1 :
              (⟨(bit1.val / P.k) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          have hm2 : (bit2.val / P.k) % P.L2 = i.val := by
            simpa [mbSrc, mbDst] using congrArg Fin.val (by simpa [mbSrc, mbDst] using he2 :
              (⟨(bit2.val / P.k) % P.L2, Nat.mod_lt _ P.L2_pos⟩ : Fin P.L2) = i)
          simp only [f, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at hEq
          obtain ⟨hdiv, hmod⟩ := hEq
          have hq : bit1.val / P.k = bit2.val / P.k := by
            rw [← Nat.div_add_mod (bit1.val / P.k) P.L2, ← Nat.div_add_mod (bit2.val / P.k) P.L2,
              hdiv, hm1, hm2]
          have hval : bit1.val = bit2.val := by
            rw [← Nat.div_add_mod bit1.val P.k, ← Nat.div_add_mod bit2.val P.k, hq, hmod]
          have hbit : bit1 = bit2 := Fin.ext hval
          subst hbit; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | fwd1AToM i1 t1 b1 =>
        cases e2 with
        | fwd1AToM i2 t2 b2 =>
          have hi1 : i1 = i := by simpa [mbSrc, mbDst] using he1
          have hi2 : i2 = i := by simpa [mbSrc, mbDst] using he2
          simp only [f, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq; subst hi1; subst hi2; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | chainIn i1 isN1 =>
        cases e2 with
        | chainIn i2 isN2 =>
          simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hEq
          obtain ⟨_, rfl⟩ := hEq
          simp only [mbSrc, mbDst, MBVertex.fwd1A.injEq, Fin.ext_iff, reduceCtorEq, or_false] at he1 he2
          have hi : i1 = i2 := Fin.ext (he1.trans he2.symm)
          subst hi; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | chainOut i1 isN1 =>
        cases e2 with
        | chainOut i2 isN2 =>
          simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hEq
          obtain ⟨_, rfl⟩ := hEq
          simp only [mbSrc, mbDst, MBVertex.fwd1A.injEq, Fin.ext_iff, reduceCtorEq, false_or] at he1 he2
          have hi : i1 = i2 := Fin.ext (by omega)
          subst hi; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | _ => simp [mbSrc, mbDst] at he1)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
    have hmul : P.L1 * P.k + (P.L1 * P.w + 2 * 2) ≤ 3 * P.L2 * P.w := by nlinarith
    exact le_trans hle hmul
  | carry ell =>
    let f : {e : MBEdge P fixedN // mbSrc P fixedN e = .carry ell ∨ mbDst P fixedN e = .carry ell} →
        Fin P.k ⊕ Fin P.w ⊕ (Bool × Fin P.wc) := fun ⟨e, he⟩ =>
      match e with
      | .pinZEdge bit => Sum.inl ⟨bit.val % P.k, Nat.mod_lt _ P.hk⟩
      | .inv2ToKEven _ b => Sum.inr (Sum.inl b)
      | .subdivToKOdd _ b => Sum.inr (Sum.inl b)
      | .carryChain ell' b => Sum.inr (Sum.inr (decide (ell'.val = ell.val), b))
      | .pinAEdge _ | .pinBEdge _ | .fwd1AToM _ _ _ | .fwd1BToM _ _ _
      | .mToInv2 _ _ _ | .inv2ToSubdiv _ _ | .chainIn _ _ | .chainOut _ _ =>
          False.elim (by simp [mbSrc, mbDst] at he)
    have hle := card_filter_le_of_inj _ f (by
      rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hEq
      cases e1 with
      | pinZEdge bit1 =>
        cases e2 with
        | pinZEdge bit2 =>
          simp only [mbSrc, mbDst, MBVertex.carry.injEq, Fin.ext_iff, reduceCtorEq, false_or] at he1 he2
          simp only [f, Sum.inl.injEq, Fin.ext_iff] at hEq
          have hval : bit1.val = bit2.val := by
            rw [← Nat.div_add_mod bit1.val P.k, ← Nat.div_add_mod bit2.val P.k, he1, he2, hEq]
          have hbit : bit1 = bit2 := Fin.ext hval
          subst hbit; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | inv2ToKEven q1 b1 =>
        cases e2 with
        | inv2ToKEven q2 b2 =>
          simp only [mbSrc, mbDst, MBVertex.carry.injEq, Fin.ext_iff, reduceCtorEq, false_or] at he1 he2
          simp only [f, Sum.inr.injEq, Sum.inl.injEq] at hEq
          have hq : q1 = q2 := Fin.ext (by omega)
          subst hEq; subst hq; rfl
        | subdivToKOdd q2 b2 =>
          simp only [mbSrc, mbDst, MBVertex.carry.injEq, Fin.ext_iff, reduceCtorEq, false_or] at he1 he2
          omega
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | subdivToKOdd q1 b1 =>
        cases e2 with
        | inv2ToKEven q2 b2 =>
          simp only [mbSrc, mbDst, MBVertex.carry.injEq, Fin.ext_iff, reduceCtorEq, false_or] at he1 he2
          omega
        | subdivToKOdd q2 b2 =>
          simp only [mbSrc, mbDst, MBVertex.carry.injEq, Fin.ext_iff, reduceCtorEq, false_or] at he1 he2
          simp only [f, Sum.inr.injEq, Sum.inl.injEq] at hEq
          have hq : q1 = q2 := Fin.ext (by omega)
          subst hEq; subst hq; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | carryChain ell1 b1 =>
        cases e2 with
        | carryChain ell2 b2 =>
          simp only [f, Sum.inr.injEq, Prod.mk.injEq] at hEq
          obtain ⟨hflag, rfl⟩ := hEq
          simp only [mbSrc, mbDst, MBVertex.carry.injEq, Fin.ext_iff] at he1 he2
          rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
          · have hell : ell1 = ell2 := Fin.ext (h1.trans h2.symm)
            subst hell; rfl
          · simp [h1, show ¬ ell2.val = ell.val by omega] at hflag
          · simp [show ¬ ell1.val = ell.val by omega, h2] at hflag
          · have hell : ell1 = ell2 := Fin.ext (by omega)
            subst hell; rfl
        | _ => simp [f, mbSrc, mbDst] at he1 he2 hEq
      | _ => simp [mbSrc, mbDst] at he1)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
    have hwc_bound : P.k + (P.w + 2 * P.wc) ≤ 3 * P.w := by
      unfold MergedBaileyParams.w MergedBaileyParams.wc
      have := P.hm_ge; omega
    have hmul : 3 * P.w ≤ 3 * P.L2 * P.w := by nlinarith
    exact le_trans hle (le_trans hwc_bound hmul)

end FactoringBTN.MergedBailey
