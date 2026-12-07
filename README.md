# Unconditional Subexponential Polynomial-Space `#BTN` Contraction and Integer Factoring in Lean 4.36.0

This Lean 4.36.0 repository provides a complete, kernel-checked, zero-placeholder proof of OpenAI [378] Theorem D.1 (`p = 2, r = 64`) and unconditional deterministic `2^(O(d / sqrt(log_2 d)))`-time, polynomial-space integer factoring, with an explicit **galactic asymptotic activation threshold** `s0 = 2^(2^22)` and explicit formal constants `C_D1 = 50000`, `C_sp = 64`, `k_sp = 6`, `d0_fact = 1024`, `C_fact = 350010`, `C_sp_fact = 16777216`, and `k_sp_fact = 6`. This formalization is strictly an asymptotic theoretical complexity theorem (not a practical factoring implementation); tightened analytic constants derived on paper (such as the companion manuscript's `Z_(2)` `delta_0 = 1/4` constant `440.35 d / sqrt(log_2 d)` and the `Z_(2)` / `F_8[u]` `116.04` / `70.33` constants) remain paper-side refinements, while Lean formally verifies the unconditional `p = 2, r = 64` theorem with explicit, concrete constants.

## Headline Theorems

All four headline theorems depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, compile with `warningAsError = true`, `autoImplicit = false`, and `warn.sorry = true`, and contain zero oracle access (`G.Z`, `Nat.minFac`, `Nat.primeFactors`, or classical divisor witnesses are never invoked by the algorithms):

1. **`SubexpFactoring.ThmD1Main.thmD1_contractBTN_exact`**
   For every bipartite Boolean Tensor Network `G : BTN` (including arbitrary bipartite multigraphs with parallel edges) and proper 2-coloring `hBip : G.IsProperTwoColoring`:
   `(contractBTN G hBip).val = G.Z`.

2. **`SubexpFactoring.ThmD1Main.thmD1_contractBTN_time_space`**
   For every bipartite `G : BTN` with `2 <= G.edgeCount`, `G.maxDeg ^ 10 <= G.edgeCount ^ 9`, and `Fintype.card G.V <= (G.edgeCount + 1) ^ 2`:
   - `((contractBTN G hBip).bitOps : Real) <= 2 ^ (50000 * G.edgeCount / sqrt (Real.logb 2 G.edgeCount))`
   - `(contractBTN G hBip).peakBits <= 64 * (G.edgeCount + 1) ^ 6`

3. **`SubexpFactoring.UnconditionalFactoring.unconditional_deterministic_factor_correct`**
   For every `d >= 2` and every `d`-bit integer `N` (`2 ^ (d - 1) <= N < 2 ^ d`):
   - If `N` is composite (`∃ p, 1 < p ∧ p < N ∧ p ∣ N`), then `(deterministicFactor d N).val = some p` with `1 < p`, `p < N`, and `p ∣ N`.
   - If `N` is prime (`Nat.Prime N`), then `(deterministicFactor d N).val = none`.

4. **`SubexpFactoring.UnconditionalFactoring.unconditional_deterministic_factor_subexp_poly_space`**
   For every `d >= 2` and every `d`-bit integer `N` (`2 ^ (d - 1) <= N < 2 ^ d`):
   - `((deterministicFactor d N).bitOps : Real) <= 2 ^ (350010 * d / sqrt (Real.logb 2 d))`
   - `(deterministicFactor d N).peakBits <= 16777216 * d ^ 6`

## Cost Model (`MeteredResult`) and Explicit Trust Boundaries

The algorithms return `MeteredResult alpha := { val : alpha, bitOps : Nat, peakBits : Nat }`, a cost-instrumented functional specification in Lean 4 (not a mechanized Lean-to-Turing-machine compiler). Every computational and memory boundary is stated transparently below:

- **Recursive `#BTN` contraction (`contractWeightedBTN` / `contractBTN`, `SubexpFactoring/ThmD1Main.lean`):**
  - **DFS stack accounting:** Every active recursive node adds its full live frame `frameBits s = 16 * (s + 1)^5` on top of the maximum child peak (`frameBits s + childPeak`), telescoping across recursion depth `O(log log s)` to `<= 64 * (s + 1)^6`. Parent stack frames are never dropped.
  - **Active-node local and per-mode work:** `localOps = (G1.M + 1)^4 * ringOpBits D.dExt (s^2)` and per-`(t, v, beta)` overhead `64 * ringOpBits D.dExt (s^2)` are coarse-grained upper bounds using `P1 << s^2` headroom to dominate `stripIsolated`, deterministic `CollisionPacking.buildPacketPacking` (method of conditional expectations), unit-only Lagrange interpolation (`lagrangeInterpUnit`), tapered Hermite recovery (`hermiteRecoverQuot`), streaming mode-tuple enumeration, and child network construction.
  - **Leaf enumeration:** Brute-force enumeration over `Fin G.M -> Bool` occurs ONLY when `G.M <= H_param s = s / Nat.sqrt (Nat.log 2 s)` (in the active regime `s >= s0`) or in the constant-size regime `s < s0`. `contractWeightedBTN_time_large` proves that all other 6 invariants of `recGuard` hold inductively at every node for `s >= s0`, preventing any silent fallback to brute force at large `M`.
  - **Extension-ring setup (`chooseUnramData`):** Uses a single `Classical.choose` on `exists_monic_int_irreducible_mod_p 2 he` to fix a degree-`e` defining polynomial `f in Z[X]` irreducible modulo `2`, depending solely on `e = 4 * (lam s + 1)` (never on `G` or `N`). `contractBTN` explicitly charges full deterministic brute-force irreducibility-search time `setupBitOps e = 2^e * 2^(e/2 + 1) * (e + 1)^3` and working space `setupPeakBits e = (e + 1)^2`.
  - **Algebraic representation equivalence:** `hermiteRecoverQuot` is stated via `D.UnramDVR` (`clearedHermiteTerm`, `EShiftedZLoc`, `truncQuot`) and projected via `D.dvrToQuot (P + Kcom)` and `D.divP`; by `truncQuot_map` (`TaperedHermite.lean`) and `dvrToQuot_canonLiftToDVR`, its value is algebraically identical to modular arithmetic modulo `2^(P + Kcom)` with truncation modulo `X^(q t)`. Similarly, `validModeTuples` (`Finset`) is proved equinumerous to the computable streaming DFS enumerator `enumWeightedTuples` (`ModeExpansion.lean`).
  - **Vertex-predicate model:** In `thmD1_contractBTN_time_space`, `G.vertexPred` is an arbitrary Lean predicate on `deg(v)` bits (matching OpenAI [378] Theorem D.1's standard tensor-oracle / local-circuit model). In `UnconditionalFactoring.lean`, `fourierCarryFactorBTN` instantiates `vertexPred` with explicit `O(d^2)`-bit-op arithmetic circuits (`predFCFwd1`, `predFCMerged`) that fit inside the metered per-vertex budget.

- **Deterministic factoring outer loops (`SubexpFactoring/UnconditionalFactoring.lean`):**
  - **Small constant-size regime (`2 <= d < 1024`):** Runs honest sequential trial division `trialDivide` testing `k = 2, ..., N - 1`, charging `(d + 1)^2` bitOps per divisibility test and `4 * (d + 1)` bits of space.
  - **Large regime (`d >= 1024`):** `findSliceLoop` scans bit-length slices `j = 1, ..., d - 2` calling `contractBTN` on `fourierCarryFactorBTN (fcOptimalParams ...) N 0 0`; `binaryPrefixLoop` then executes a `d`-step binary prefix search calling `contractBTN` on `(prefLen = k + 1, prefVal = 2 * acc)`. Every outer-loop iteration explicitly charges `+ (d + 1)^2` bitOps (for parameter setup, positivity comparison, and `2 * acc + 1` update) and holds a live `+ 4 * (d + 1)`-bit caller frame (`res.peakBits + 4 * (d + 1)`) during each `contractBTN` call.

## Repository Architecture (17 Lean Files, 19,223 LOC)

### Root Umbrella Modules

| File | LOC | Role |
|---|---:|---|
| `SubexpFactoring.lean` | 17 | Public umbrella import for all 11 `SubexpFactoring.*` and 4 `FactoringBTN.*` modules |
| `FactoringBTN.lean` | 6 | Public umbrella import for `FactoringBTN.*` |

### `SubexpFactoring/` Core Modules (11 Modules)

| File | LOC | Role |
|---|---:|---|
| `SubexpFactoring/UnramifiedRing.lean` | 1,396 | Unramified `p`-adic ring stack `Z_(p)`, `O / (p^P)`, `O = Z_(p)[U]/(f)`, `K = Q[U]/(f)`, canonical lifts `canonLift`, unit criteria, and `residueLifts` |
| `SubexpFactoring/CauchyKernel.lean` | 856 | OpenAI [378] Eq. (D.10) Cauchy kernel `WShiftedZLoc`, off-diagonal divisibility, and unit-only Lagrange interpolation over non-domains `O / (p^P)` |
| `SubexpFactoring/TaperedHermite.lean` | 1,537 | OpenAI [378] Section D.3 / Lemma D.5 tapered Hermite interpolation (`truncQuot`, `hermite_crt_identity`, `taperedHermite_precision_d5`, exact bridge to `PadicPrimeOptimum`) |
| `SubexpFactoring/PacketSeparationCodes.lean` | 642 | Packet separation codes (`m_pkt = 2`, `m_pkt = 4`, asymmetric `p = 3` slot bijectivity, odd-prime chromatic obstruction) |
| `SubexpFactoring/FourierCarryBTN.lean` | 2,511 | Pure 2-layer `3 * L * w` (`6.00 d + 4 d^(2/3)`) parsimonious Fourier-Carry factoring BTN (`fourierCarryFactor_parsimonious`, `fcOptimalParams`, `fcLowDegParams`) |
| `SubexpFactoring/CollisionPacking.lean` | 1,214 | OpenAI [378] Lemma D.3 computable deterministic low-collision packet packing via method of conditional expectations (multigraph-safe) |
| `SubexpFactoring/ModeExpansion.lean` | 1,184 | OpenAI [378] Eqs. (D.12)-(D.16) ultrametric mode expansion, exact truncation mod `2^(p_t)`, computable `enumWeightedTuples`, and Laplace mode-count bound |
| `SubexpFactoring/ChildFactorization.lean` | 2,077 | `WeightedBTN`, `ofBTN`, `stripIsolated`, `buildChildBTN`, canonical lifting across recursion depths, and exact child factorization (`exact_child_factorization_d16`) |
| `SubexpFactoring/ParamSchedule.lean` | 970 | Concrete `p = 2, r = 64` parameter schedule (`lam0 = 2^22`, `@[irreducible] s0 = 2^lam0`, `C_D1 = 50000`, `ActiveParamOk`, telescoping exponent bounds) |
| `SubexpFactoring/ThmD1Main.lean` | 1,458 | `MeteredResult`, `hermiteRecoverQuot`, `contractWeightedBTN`, `contractBTN`, `thmD1_contractBTN_exact`, and `thmD1_contractBTN_time_space` |
| `SubexpFactoring/UnconditionalFactoring.lean` | 826 | `trialDivide`, `findSliceLoop`, `binaryPrefixLoop`, `prefixSearchFactor`, `deterministicFactor`, `unconditional_deterministic_factor_correct`, and `unconditional_deterministic_factor_subexp_poly_space` |

### `FactoringBTN/` Foundation Modules (4 Modules)

| File | LOC | Role |
|---|---:|---|
| `FactoringBTN/BaileyFFT.lean` | 1,037 | Composite-ring `2^nu`-point DFT algebra and cyclic convolution |
| `FactoringBTN/MergedBaileyGraph.lean` | 717 | Bipartite Boolean Tensor Network (`BTN`) abstraction, `BTN.Z`, `edgeCount`, `maxDeg`, `IsProperTwoColoring` |
| `FactoringBTN/MergedBaileyBTN.lean` | 1,391 | Merged Bailey BTN factorization groundwork |
| `FactoringBTN/PadicPrimeOptimum.lean` | 1,384 | `p`-adic Hermite parameter optimization (`M_p_finite`, `B_p_finite`, `p = 2` optimality) |

## Reproducing the Build and Axiom Audit

Requires Lean `v4.36.0` (pinned in `lean-toolchain`). Build without parallel flag overrides:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

Verify exact theorem types and axioms directly in the Lean 4.36.0 kernel:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean --stdin <<'EOF'
import SubexpFactoring

#check @SubexpFactoring.ThmD1Main.thmD1_contractBTN_exact
#check @SubexpFactoring.ThmD1Main.thmD1_contractBTN_time_space
#check @SubexpFactoring.UnconditionalFactoring.unconditional_deterministic_factor_correct
#check @SubexpFactoring.UnconditionalFactoring.unconditional_deterministic_factor_subexp_poly_space

#print axioms SubexpFactoring.ThmD1Main.thmD1_contractBTN_exact
#print axioms SubexpFactoring.ThmD1Main.thmD1_contractBTN_time_space
#print axioms SubexpFactoring.UnconditionalFactoring.unconditional_deterministic_factor_correct
#print axioms SubexpFactoring.UnconditionalFactoring.unconditional_deterministic_factor_subexp_poly_space
EOF
```

Expected `#print axioms` output for all four headline theorems:
`[propext, Classical.choice, Quot.sound]`.

## Companion Manuscript and Python Verifiers

- **Manuscript (`paper/`):**
  - `paper/2026-12-07_paperC_unconditional_btn_factoring.tex`: standalone LaTeX source for Paper C.
  - `paper/2026-12-07_paperC_unconditional_btn_factoring.pdf`: compiled PDF preprint.
- **Standalone Python verification scripts (`scripts/`, Python 3 standard library only):**
  - `scripts/audit_thm_d1_constants_and_gamma.py`: exact `fractions.Fraction` audit of Theorem D.1 constants and contraction parameters.
  - `scripts/execute_thm_d1_btn_contraction.py`: live executable implementation and verification of the recursive bipartite Boolean Tensor Network contraction algorithm and factoring pipeline.

