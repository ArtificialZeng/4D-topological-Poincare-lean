# Accepted Vacuous & Partially-Vacuous Theorems and Ledger Impact (`VACUOUS_THEOREMS.md`)

Baseline: `/Users/zeng/Lean4D-worktrees/integration` (`32ca0c1273`) + accepted R16 scopes cited below.
Per `COMMON_R16.md` (non-vacuity rule): a theorem whose statement is vacuously satisfied because an input structure/hypothesis is uninhabited under the consumer's hypotheses must NOT receive ledger credit.

---

## 1. Strictly Vacuous Accepted Theorems (Empty Input Under Consumer Hypotheses)

### A. Row 4 / Row 3 (`Row3Geometry Q` empty under `LowNonterminal Q 2`)
Empty input: `Poincare4D.Thm51Rows34.R2.Row3Geometry Q` (`B4X.row3Geometry_isEmpty_of_lowNonterminal`, `codex/lead_row4_b4b_r16_cx/native/source/B4XNative.lean:61`), which also empties `MovedCores E`, `Row3WhitneyDual R E`, and `Row3AlgebraicDualOutput R E` (`VAARow3Consumers`).

| Accepted Theorem / Definition | File | Empty Input / Refuted Premise | Impact |
|---|---|---|---|
| `Row4Design.B4X.geometricDualNegligibleTarget_holds` | `codex/lead_row4_b4b_r16_cx/native/source/B4XNative.lean:97` | `E : Row3Geometry Q` (with `hQ : LowNonterminal Q 2`) | **VACUOUS** (explicitly proved by `.elim` on `row3Geometry_isEmpty_of_lowNonterminal`) |
| `Row4Design.Row3WhitneyDual.toOutput` | `research/git_claude/lead_row4_design/source/R4DAssembly.lean:105` | `E : Row3Geometry T`, `D : Row3WhitneyDual R E` | **VACUOUS** for every nonterminal tree (`LowNonterminal T 2`) |
| `Row4Design.lemma31_of_parts` | `research/git_claude/lead_row4_design/source/R4DAssembly.lean:230` | `hQ : LowNonterminal Q 2`, `E : Row3Geometry Q` | **VACUOUS** (`lemma31Target` itself holds vacuously: `VAARow3Consumers.lemma31Target_vacuous`) |
| `Row4Design.theorem41Strong_of` / `theorem41Target_of` | `research/git_claude/lead_row4_design/source/R4DAssembly.lean:256,269` | `hA9 : a9Target` (FALSE: `VAARow3Consumers.not_a9Target`) | **VACUOUS REDUCTION** (assumes refuted `a9Target`) |

### B. Row 4 Collar Chain (`ImmersedCleanCollar`, `PortCollar`, `CollarChain` empty under `LowNonterminal Q 3`)
Empty inputs: `R2.ImmersedCleanCollar S I`, `Row4Design.PortCollar S' I' Q p`, and `Row4Design.CollarChain G w` (`VAACollars.immersedCleanCollar_isEmpty_of_lowNonterminal`, `portCollar_isEmpty_of_lowNonterminal`, `collarChain_isEmpty`). Also refutes `R2.cleanCollarTarget`, `Row4Design.cleanCollarStrong`, and `Row4Design.collarChainTarget` (`VAARow3Consumers`).

| Accepted Theorem | File | Empty Input / Refuted Premise | Impact |
|---|---|---|---|
| `Row4Design.cleanCollarTarget_of_strong` | `R4DAssembly.lean:218` | `h : cleanCollarStrong` (FALSE: `not_cleanCollarStrong`) | **VACUOUS REDUCTION** |
| `Row4Design.cleanCollarTarget_of` | `R4DAssembly.lean:294` | `hs : embeddedShadowTarget`, `hc : collarCorrectionTarget` (mutually inconsistent with `ImmersedCleanCollar` emptiness) | **VACUOUS REDUCTION** (cannot produce `R2.cleanCollarTarget`, which is FALSE) |
| `Row4Design.cleanCollarStrong_of` | `R4DAssembly.lean:301` | `hs : embeddedShadowStrong`, `hc : collarCorrectionTarget` | **VACUOUS REDUCTION** (`cleanCollarStrong` is FALSE) |
| `Row4Design.collarChain_zero` | `R4DAssembly.lean:309` | `h : cleanCollarStrong` (FALSE) | **VACUOUS REDUCTION** (`CollarChain G 0` is EMPTY) |
| `Row4Design.collarChainTarget_of` | `R4DAssembly.lean:332` | `h0 : cleanCollarStrong` (FALSE), `hstep : collarChainStepTarget` (vacuous) | **VACUOUS REDUCTION** (`collarChainTarget` is FALSE) |

### C. Row 4 SubTower, Graft & RestrictedTower (`SubTower`, `Graft`, `RestrictedTower` empty on canonical towers)
Empty inputs:
- `Row4Design.SubTower G a` (`B7A.not_nonempty_subTower_unaryCanonicalTower`, `B7A.not_subTowerTarget`, `lead_b7a_pinned_counterexample/source/B7APinnedUnary.lean:30,36`)
- `Row4Design.Graft G P J` (unconditionally empty for EVERY `G`: `not_nonempty_graft_of_root_seam` at `B7BExactGraftBoundary.lean:104`, upgraded unconditionally by `VAAGraftUnconditional.graft_isEmpty`)
- `Row4Design.RestrictedTower G` (`VAARestrictedTower.restrictedTower_linearCanonicalTower_isEmpty`, `not_restrictTowerTarget`)

| Accepted Theorem | File | Empty Input / Refuted Premise | Impact |
|---|---|---|---|
| `B7A.subTower_of_smoothInput` / `subTowerTarget_of_smoothInput` | `codex-3/lead_row4_b7a/source/B7AReduce.lean:37,53` | `SubTowerSmoothInput G a` (empty on canonical towers, refutes `subTowerTarget`) | **VACUOUS** on canonical towers (`subTowerTarget` is FALSE) |
| `Row4Design.RestrictedTower.pin` | `R4DAssembly.lean:142` | `G₀ : RestrictedTower G` | **VACUOUS** on canonical rounded towers (`linearCanonicalTower m`) |
| `Row4Design.theorem42Strong_of` / `theorem42Target_of` | `R4DAssembly.lean:275,287` | `hsub : subTowerTarget` (FALSE), `hgraft : graftTarget` (`Graft` EMPTY), `hpi : graftPi1Target` (vacuous) | **VACUOUS REDUCTION** |
| `Row4Design.theorem43Strong_of` / `theorem43Target_of` | `R4DAssembly.lean:342,355` | `hres : restrictTowerTarget` (FALSE), `hchain : collarChainTarget` (FALSE), `hV : triangularStageTarget` (vacuous) | **VACUOUS REDUCTION** |
| `Row4Design.theorem44Strong_of` / `theorem44Target_of` | `R4DAssembly.lean:361,373` | `hsub : subTowerTarget` (FALSE), `hgraft : graftTarget` (`Graft` EMPTY), `hadd : addendumSevenTarget` (vacuous) | **VACUOUS REDUCTION** |
| `Row4Design.row4_of_leaves` | `R4DAssembly.lean:380` | Assumes `a9Target`, `subTowerTarget`, `graftTarget`, `restrictTowerTarget`, `collarCorrectionTarget` (all FALSE/empty) and `lemma31MovesTarget`, `geometricDualNegligibleTarget`, `towerNeighbourhoodTarget`, `graftPi1Target`, `collarChainStepTarget`, `triangularStageTarget`, `addendumSevenTarget` (all VACUOUS) | **COMPLETELY VACUOUS REDUCTION** |
| `Row4Revision2.row4_of_leaves` / `Row4Design.R2.row4_of_leaves` *(R16 Row 4 refreezes)* | `codex-2/lead_row4_refreeze_r16_cx/source/R4XAssembly.lean:51`, `codex-3/lead_row4_refreeze_r16_agy/source/R4AAssembly.lean:100` | Repaired `SubTower`/`Graft` only; still assume refuted `a9Target`, `restrictTowerTarget`, `collarCorrectionTarget` and vacuous `Row3Geometry`/`CollarChain` leaves | **VACUOUS REDUCTION** (cannot instantiate Theorem 4.1 or Theorem 4.3!) |

### D. H2 B2 Handle Trading (Universal `B2S1`, `B2S2`, `B2S7` refuted)
Empty/refuted inputs:
- `B2S.MorseState D` empty on bad `D`: `exists_not_b2s1` (`codex-3/lead_h2_b2_chain_r16/source/B2CSeedObstruction.lean`)
- `B2S.B2S2 D` refuted on admissible triads: `exists_admissible_not_b2s2_R2` (`codex-3/lead_h2_b2_chain_r16/source/B2COrderObstruction.lean`)
- `B2S.B2S7 D` refuted on protected crossings: `not_b2s7_of_protected_crossing` (`lead_h2_b2s7_protected_collar_obstruction/source/B2SFixedCollar.lean:113`), `expandedCollarCounterexample_holds` (`B2SCollarRebase.lean:135`), `universal_b2s7_iff_no_crossing`

| Accepted Theorem | File | Empty Input / Refuted Premise | Impact |
|---|---|---|---|
| `B2S.b2_of_leaves` / `B2S.consumer_of_leaves` | `research/git_codex/lead_h2_b2_spike/source/B2SReduce.lean:22,37` | Assumes universal `B2S1 D`, `B2S2 D`, `B2S7 D` (all refuted as stated) | **VACUOUS REDUCTION** on arbitrary/protected `D` (needs R2/R3 `AdmissibleInput` + `B2CCrossingClearance` + local-window ordering) |
| `B2S.b2s8_of_universal_leaves` | `codex-3/lead_h2_b2_chain_r16/source/B2CDualReduction.lean:27` | Assumes `∀ Q B, B2S2 B` and `∀ Q B, B2S7 B` (both FALSE) | **VACUOUS REDUCTION** (`b2s8_of_reversed_leaves` on line 17 also fails whenever reversed `D` has protected crossings or non-reorderable orbits) |

---

## 2. Partially Vacuous Accepted Theorems (Valid on Sub-Domain, Empty on Required Branch)

| Accepted Theorem | File | Empty Sub-Domain | Valid Sub-Domain & Credit Note |
|---|---|---|---|
| `H1.Handle.handleNeatTargetR2_holds` (and split reductions `handleCollarTarget_holds`, `handleTubularTarget_holds_unconditional`, `handleNormalFormTarget_holds`, `handleModelExistsTargetR21_of_split`, `handleNeatTargetR2_attach_of_splitR21`) | `lead_h1_hnf_coordinates/source/HNFCFinal.lean:25`, `lead_h1_handle_leaf/source/H1HandleReduceR21.lean:25,32` | `HandleSiteR2 X N mode` with `placement = .mixed s` (`I3C.mixed_handleSiteR2_impossible`, `codex-2/lead_h1_i3_chain_r16/source/I3CMixedObstruction.lean:67`) | **Valid** for `.interior` and `.half s` sites (genuinely inhabited by `arcSiteLeaf_holds`, closing I2); **VACUOUS** for `.mixed s` sites needed by I3/I4! |
| `H1.Handle.improveTarget_three_of_R21` / `improveTarget_three_of_WR21` / `improveTargets_of_splitR21` / `H1FC.h1Target_of_i3_i4_i5_of_stagesMeetFrontier` | `H1HandleReduceR21.lean:106,113,119`, `codex/lead_h1_frontier_close_r16/source/H1FCMain.lean:28` | Arbitrary unanchored `R : OriginalRealization U` with `∀ u, level 4 < top_function u` (`H1FC.not_stagesMeetFrontier_of_topStrictlyAboveFour`, `H1FCMain.lean:44`) | **Valid** on anchored `R' := anchoredOriginalRealization R` (`H1FC.h1Target_of_i3_i4_i5`, `exists_anchored_h1Target_of_i3_i4_i5`); **VACUOUS** if called on an unanchored `R` violating `topBelowFour`. |

---

## 3. Register Ledger Rows That Lose Credit

1. **Row 8 (`lead_row4_design` / Theorem 5.1 Row 4):**
   - **`R08.4.ALL` (`Row4Design.row4_of_leaves`)** — **LOSE `CONDITIONAL` CREDIT** (all 4 theorem assemblies `theorem41..44Strong_of` and `cleanCollarStrong_of`/`collarChainTarget_of` assume refuted/empty inputs). *(Likewise R16 `R4AAssembly.row4_of_leaves` and `R4XAssembly.row4_of_leaves` CANNOT claim credit until `Row3Geometry`, `ImmersedCleanCollar`/`PortCollar`/`CollarChain`, and `RestrictedTower` are repaired alongside `SubTower`/`Graft`.)*
   - **`R08.4.NEGL` (`B4X.geometricDualNegligibleTarget_holds`)** — **ZERO CREDIT** (vacuous over empty `Row3Geometry Q`).
   - **`R08.4.SUB` (`B7A.subTower_of_smoothInput` / `subTowerTarget_of_smoothInput`)** — **LOSE CREDIT** (`SubTowerSmoothInput` empty on canonical towers; `subTowerTarget` refuted).
   - **Row 8 frozen targets now reclassified as REFUTED / EMPTY (cannot be proved as frozen):**
     - `R08.3.DUAL` (`a9Target`), `R2.torusTransverseOnceTarget`, `R2.row3AlgebraicDualTarget` — **REFUTED** (`Row3Geometry` empty).
     - `R08.4.SUB` (`subTowerTarget`) — **REFUTED** (`B7A.not_subTowerTarget`).
     - `R08.4.GRAFT` (`graftTarget`) — **UNCONDITIONALLY EMPTY** (`VAAGraftUnconditional.graft_isEmpty`).
     - `R08.4.RESTRICT` (`restrictTowerTarget`) — **REFUTED** (`VAARestrictedTower.not_restrictTowerTarget`).
     - `R08.4.COLLAR` (`collarCorrectionTarget` / `cleanCollarStrong` / `R2.cleanCollarTarget`) & `collarChainTarget` — **REFUTED** (`VAARow3Consumers.not_cleanCollarTarget`, `not_cleanCollarStrong`, `not_collarChainTarget`).
   - **Row 8 frozen targets now reclassified as VACUOUS (any proof over frozen types earns ZERO credit):**
     - `R08.4.MOVES` (`lemma31MovesTarget`), `lemma31Target`, `R08.4.NEGL` (`geometricDualNegligibleTarget`), `R08.4.NBHD` (`towerNeighbourhoodTarget`) — vacuous over empty `Row3Geometry Q`.
     - `R08.4.GRAFTPI1` (`graftPi1Target`), `R08.4.SEVEN` (`addendumSevenTarget`) — unconditionally vacuous over empty `Graft G P J`.
     - `R08.4.CHAIN` (`collarChainStepTarget`), `R08.4.TRIANGULAR` (`triangularStageTarget`) — unconditionally vacuous over empty `CollarChain G w`.
     - `R08.4.FIVE` (`addendumFiveTarget`) — vacuous on canonical rounded towers (`RestrictedTower` / `TriangularStage` empty).

2. **Row 15 (`lead_h2_b2_spike` & `lead_h1_handle_leaf`):**
   - **`R15.H2.B2` (`B2S.b2_of_leaves`, `B2S.consumer_of_leaves`)** — **LOSE `CONDITIONAL` CREDIT** as frozen (assumes refuted universal `B2S1`, `B2S2`, `B2S7`; re-credit only under R2/R3 admissible/cleared contracts).
   - **`R15.H2.B2.S8` (`B2S.b2s8_of_universal_leaves`, `B2S8Eliminate`)** — **LOSE `CONDITIONAL` CREDIT** (assumes refuted universal `B2S2`, `B2S7`).
   - **`R15.H1.HANDLE`, `R15.H1.COLLAR`, `R15.H1.TUBULAR`, `R15.H1.HA0C`, `R15.H1.HA1`, `R15.H1.HA2A`, `R15.H1.HA2B`** — **DOWNGRADE TO PARTIAL CREDIT (`.interior` / `.half` ONLY, sufficient for I2; ZERO credit for `.mixed s` sites required by I3/I4)**.
   - **`R15.H1.FRONTIER` / `improveTarget_three_of_WR21`** — **RESTRICT CREDIT TO ANCHORED `R'` ONLY** (`exists_anchored_h1Target_of_i3_i4_i5`), zero credit for arbitrary unanchored `R`.

*(Note: genuinely non-vacuous proved milestones — `R08.2.SMOOTH`, `R08.7.SMOOTH`, `R08.GP.GLOBAL`, `R15.H1.N`, `R15.H1.I1`, `R15.H1.I2`, `R15.H2.B2.S4`, `R15.H2.B2.S5`, `R10.A.*`, `R10.I.*`, and Theorem 9.1 shrinking `AdmissibleDiagram` — retain full credit.)*
