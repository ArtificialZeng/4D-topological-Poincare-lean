# HANDOFF — LEAD-R18-D (`Poincare4D.A9G`: `Row3GeometryR32` on a General Multi-Port Tree)

Status: **CLOSED** (`open leaves: 4 → 0`)
Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c`
Truth & edge-case audit: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/TRUTH.md` (`SURVIVES`)
Constant/axiom/syntactic-type audit probe: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/dev/probe/A9GAudit.lean` (`dev/probe/runs/006-A9GAudit/log.txt`, `exit=0`, `owned=118`, `closure=91953`, `std3=[propext, Classical.choice, Quot.sound]`, `0` unsafe / partial / `implemented_by` / `_unsafe_rec`).

---

## 1. GATE ROOTS (all **PROVED**, unconditional, official `build.py` `exit_code = 0`)

| Role | Fully Qualified Name | Module (`source/`) | Lines | Official Build Receipt (`build/`) |
|---|---|---|---|---|
| **T1 (main gate root)** | `Poincare4D.A9G.generalCollarGeometryR2` | `A9GInhabitants.lean` | 245 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GInhabitants-002.json` |
| **T2 (closed multi-port inhabitant)** | `Poincare4D.A9G.multiPortGeometryR2` | `A9GInhabitants.lean` | 245 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GInhabitants-002.json` |
| **T2 distinctness** | `Poincare4D.A9G.multiPortPos_ne_multiPortNeg` | `A9GInhabitants.lean` | 245 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GInhabitants-002.json` |
| **T2 opposite kink signs** | `Poincare4D.A9G.multiPort_opposite_signs` | `A9GInhabitants.lean` | 245 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GInhabitants-002.json` |
| **T2 sibling-block & child-count facts** | `Poincare4D.A9G.multiPort_same_parent`, `Poincare4D.A9G.multiPort_childCounts`, `Poincare4D.A9G.multiPortTree_low` | `A9GInhabitants.lean` | 245 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GInhabitants-002.json` |
| **Universal tree inhabitant** | `Poincare4D.A9G.everyPortTreeGeometryR2` | `A9GInhabitants.lean` | 245 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GInhabitants-002.json` |
| **Degenerate (0-child / 2-child, non-`LowNonterminal`) inhabitant** | `Poincare4D.A9G.zeroTwoGeometryR2`, `Poincare4D.A9G.zeroTwoPos_ne_zeroTwoNeg`, `Poincare4D.A9G.zeroTwo_counts` | `A9GInhabitants.lean` | 245 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GInhabitants-002.json` |
| **Graded clause (a)** | `Poincare4D.A9G.collarCore_disjoint` | `A9GDisjoint.lean` | 228 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GDisjoint-001.json` |
| **Graded clause (b)** | `Poincare4D.A9G.joinedTorus_disjoint_collarCore` | `A9GDisjoint.lean` | 228 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GDisjoint-001.json` |
| **Graded clause (c)** | `Poincare4D.A9G.collarCore_normalCrossings_general` | `A9GCrossingsBased.lean` | 279 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GCrossingsBased-002.json` |
| **Graded clause (d)** | `Poincare4D.A9G.collarCore_based` | `A9GCrossingsBased.lean` | 279 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GCrossingsBased-002.json` |
| **Unconditional complement connectivity** | `Poincare4D.A9G.complement_pathConnected_general` | `A9GCrossingsBased.lean` | 279 | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row8_gen_c/build/A9GCrossingsBased-002.json` |

### Syntactic Gate-Type Verification for T1 (`generalCollarGeometryR2`)
`dev/probe/A9GAudit.lean` strips the three uniqueness binders `(hport)`, `(k₀)`, `(hk)` from the accepted constant `Poincare4D.A9Y.unaryCollarGeometryR2` (`rest.lowerLooseBVars 3 3`) and verifies exact `Lean.Expr` syntactic equality (`==`) with `(env.find? ``Poincare4D.A9G.generalCollarGeometryR2).get!.type` (`GATE_TYPE_EXACT`). The basepoint in T1 is **unchanged**: `base := (collarPortParams S hSeam a₀).collarCore 0`.

---

## 2. Non-Vacuity Labels & Producers

- **`Poincare4D.A9G.multiPortGeometryR2` (`NON-VACUOUS — CLOSED TERM`)**:
  - **Named tree**: `Poincare4D.A9G.multiPortTree : LevelTree` (built with explicit `Nat.rec`, zero `_unsafe_rec`), having root kink count `1`, two sibling ports `multiPortPos ≠ multiPortNeg` (`multiPortPos_ne_multiPortNeg`) on the **same** level-1 block (`multiPort_same_parent`), opposite kink signs `false` and `true` (`multiPort_opposite_signs`), child kink counts `2` and `1` (`multiPort_childCounts`), and satisfying `LowNonterminal multiPortTree 2` (`multiPortTree_low`).
  - **Stage supplier**: `Poincare4D.A9G.multiPortStageR2` (`abbrev` for `suppliedStageR2 multiPortTree := (Poincare4D.A9Y.smoothStageWithSeamRead multiPortTree 2).choose`), with `SeamRead` witness `suppliedStageR2_seamRead` (`(smoothStageWithSeamRead _ 2).choose_spec`).
  - **Oriented atlas**: `Poincare4D.A9G.suppliedAtlasR2 multiPortTree multiPortPos`, defined via `Poincare4D.A9X.orientedStageInteriorAtlas` and `Poincare4D.A9X.stageInteriorReference_actual`, with compatibility `orientedStageInteriorAtlas_compatible` and interior coverage `orientedStageInteriorAtlas_cover`.
- **`Poincare4D.A9G.everyPortTreeGeometryR2` (`NON-VACUOUS — UNIVERSAL SUPPLIER`)**:
  - Inhabits `Row3GeometryR32 Q (suppliedStageR2 Q) joinSupportR2` for **every** `(Q : LevelTree)` and `(a₀ : PortIndex Q 1)` using `smoothStageWithSeamRead Q 2` and `orientedStageInteriorAtlas` at `stageInteriorReference_actual (suppliedStageR2 Q) a₀`.
- **`Poincare4D.A9G.zeroTwoGeometryR2` (`NON-VACUOUS — DEGENERATE / NON-LowNonterminal WITNESS`)**:
  - Closed-term inhabitant on `Poincare4D.A9G.zeroTwoChildTree`, which has two sibling level-1 ports with child kink counts `2` and `0` and satisfies `¬ LowNonterminal zeroTwoChildTree 2` (`zeroTwo_counts`), exercising both multiple-crossing and zero-crossing ports as well as terminal blocks in `complement_pathConnected_general`.
- **`Poincare4D.A9G.generalCollarGeometryR2` and graded clauses (a)–(d) (`NON-VACUOUS`)**:
  - All inputs `(Q, S, hSeam, a₀, C, hC, hcover)` are inhabited on every `(Q, a₀)` by `(suppliedStageR2 Q, suppliedStageR2_seamRead Q, a₀, suppliedAtlasR2 Q a₀, suppliedAtlasR2_compatible Q a₀, suppliedAtlasR2_cover Q a₀)`, and specifically on `multiPortTree`, `zeroTwoChildTree`, `negativePinTree`, and `positivePinTree`.

---

## 3. REDUCED Results
None. All targets and all four clauses (a)–(d) are proved unconditionally.

---

## 4. REFUTED Statements
None. All four clauses survived definition and edge-case testing (recorded in `TRUTH.md`).

---

## 5. NOT BUILT Material
None. Every file in `source/` (`A9GDisjoint.lean`, `A9GCrossingsBased.lean`, `A9GInhabitants.lean`) is officially built (`exit_code = 0`) and imported by `A9GAudit.lean`.

---

## 6. Next Steps & Decisions for the Lead

- **Decision for the lead**: Accept this `A9G` packet (`A9GDisjoint`, `A9GCrossingsBased`, `A9GInhabitants`) and wire `Poincare4D.A9G.generalCollarGeometryR2` / `Poincare4D.A9G.everyPortTreeGeometryR2` as the Row 8 (`Row3GeometryR32 Q S joinSupportR2`) supplier for general multi-port trees downstream in A9 and the B4/B5 R3.2 port.
- **Note for downstream B4/B5 work**: `Poincare4D.A9G.complement_pathConnected_general` removes the `LowNonterminal Q 2` hypothesis from `PathConnectedSpace (Complement Q)`, which may also simplify downstream basepoint/connectivity obligations on general trees.
