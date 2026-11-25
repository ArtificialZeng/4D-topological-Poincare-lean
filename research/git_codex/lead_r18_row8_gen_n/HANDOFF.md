# HANDOFF — LEAD-R18-D: `Row3GeometryR32` on General Multi-Port Trees

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_row8_gen_n`
Status: **CLOSED** (open leaves: 4 → 0)
Truth check: `TRUTH.md` (all four clauses (a)–(d) SURVIVE unconditionally for every `LevelTree`)

## 1. GATE ROOTS (all PROVED, official build exit 0, standard axioms only)

| Target | Fully Qualified Constant | Module | Receipt |
|---|---|---|---|
| **T1 (gate root)** | `Poincare4D.A9G.generalCollarGeometryR2` | `A9GGeneralGeometryR2` | `build/A9GGeneralGeometryR2-001.json` |
| **T2 (concrete multi-port closed term)** | `Poincare4D.A9G.multiPortGeometryR2` | `A9GGeneralGeometryR2` | `build/A9GGeneralGeometryR2-001.json` |
| **T2 (universal supplier for every tree with a level-1 port)** | `Poincare4D.A9G.anyTreeGeometryR2` | `A9GGeneralGeometryR2` | `build/A9GGeneralGeometryR2-001.json` |
| **Clause (a)** | `Poincare4D.A9G.collarCore_disjoint` | `A9GCoreDisjoint` | `build/A9GCoreDisjoint-001.json` |
| **Clause (b)** | `Poincare4D.A9G.joinedTorus_disjoint_collarCore` | `A9GCoreDisjoint` | `build/A9GCoreDisjoint-001.json` |
| **Clause (c)** | `Poincare4D.A9G.collarCore_normalCrossings_general` | `A9GCrossingsAndBase` | `build/A9GCrossingsAndBase-001.json` |
| **Clause (d)** | `Poincare4D.A9G.collarCore_based` | `A9GCrossingsAndBase` | `build/A9GCrossingsAndBase-001.json` |
| Support (unconditional path-joining) | `Poincare4D.A9G.complement_joined` | `A9GComplementConn` | `build/A9GComplementConn-001.json` |

### Official build receipts (all 4 modules ≤ 218 lines, attempt 1, exit 0, SHA-256 matched)
- `source/A9GCoreDisjoint.lean` (218 lines) → `build/A9GCoreDisjoint-001.json` (exit 0, peak RSS 4.48 GB)
- `source/A9GComplementConn.lean` (214 lines) → `build/A9GComplementConn-001.json` (exit 0, peak RSS 4.09 GB)
- `source/A9GCrossingsAndBase.lean` (118 lines) → `build/A9GCrossingsAndBase-001.json` (exit 0, peak RSS 4.13 GB)
- `source/A9GGeneralGeometryR2.lean` (152 lines) → `build/A9GGeneralGeometryR2-001.json` (exit 0, peak RSS 4.38 GB)

### Audit (`dev/probe/AuditA9G.lean`, run `006-AuditA9G`, exit 0, 95 s)
- Imported all 4 `A9G*` modules together with `A9ZInhabitantsR2`.
- `T1_type_exact=true` (defEq verified directly against `Poincare4D.A9Y.unaryCollarGeometryR2` with `hport`, `k₀`, `hk` stripped).
- Walked all **112 constants** across the 4 modules: `violations=0` (zero `_unsafe_rec`, zero `isUnsafe`, zero `implemented_by`, zero `sorryAx`, only `[propext, Classical.choice, Quot.sound]`).
- Same `base := (collarPortParams S hSeam a₀).collarCore 0` as `unaryCollarGeometryR2` (no change of basepoint needed).

## 2. Non-Vacuity Labels and Producers

- **All gate roots and graded clauses (a)–(d): NON-VACUOUS.**
- **Universal producer:** `Poincare4D.A9G.anyTreeGeometryR2 (Q : LevelTree) (a₀ : PortIndex Q 1) : Row3GeometryR32 Q (anyTreeStageR2 Q) joinSupportR2` inhabits `Row3GeometryR32` for EVERY tree `Q` having a level-1 port `a₀`, with no `LowNonterminal` or uniqueness hypothesis, using:
  - Stage supplier: `Poincare4D.A9Y.smoothStageWithSeamRead Q 2` (`A9YSupplierR2`), wrapped as `Poincare4D.A9G.anyTreeStageR2 Q` with `anyTreeStageR2_seamRead Q`.
  - Oriented atlas: `Poincare4D.A9X.orientedStageInteriorAtlas (anyTreeStageR2 Q) (stageInteriorReference_actual (anyTreeStageR2 Q) a₀)` (`A9XOrientedAtlas6` / `A9XInteriorBalls5`), wrapped as `Poincare4D.A9G.anyTreeAtlasR2 Q a₀`.
- **Concrete closed-term multi-port producer:** `Poincare4D.A9G.multiPortGeometryR2 : Row3GeometryR32 dualSignMultiPortTree multiPortStageR2 joinSupportR2` on `Poincare4D.A9G.dualSignMultiPortTree` (stage `multiPortStageR2 := anyTreeStageR2 dualSignMultiPortTree`, atlas `anyTreeAtlasR2 dualSignMultiPortTree multiPortA`), with compiled facts:
  - `multiPortA ≠ multiPortB` (`multiPortA_ne_multiPortB`)
  - Same level-1 block: `multiPortA.1 = multiPortB.1` (`multiPortA_same_block_B`)
  - Opposite kink signs: `dualSignMultiPortTree.sign 1 multiPortA.1 multiPortA.2 = false` (`multiPortA_sign`), `dualSignMultiPortTree.sign 1 multiPortB.1 multiPortB.2 = true` (`multiPortB_sign`)
  - Distinct level-1 block port: `multiPortA.1 ≠ multiPortC.1` (`multiPortA_diff_block_C`)
  - Child kink counts `2`, `0`, `1`: `multiPortA_childCount`, `multiPortB_childCount`, `multiPortC_childCount` (simultaneously exercising multi-kink crossings, zero-kink crossings, and non-`LowNonterminal` trees).

## 3. REDUCED Results
None. All targets and clauses are unconditionally PROVED.

## 4. REFUTED Statements
None.

## 5. NOT BUILT Material
None in `source/`. Probe scripts `dev/probe/LeadImport.lean`, `dev/probe/ProbeAll.lean`, and `dev/probe/AuditA9G.lean` live in `dev/probe/` and are not evidence on their own.

## 6. Next Steps and Lead Decisions
- **Lead decision:** Run the acceptance gate on `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_row8_gen_n` (`A9GCoreDisjoint`, `A9GComplementConn`, `A9GCrossingsAndBase`, `A9GGeneralGeometryR2`) and commit on acceptance.
- **Next downstream step (out of scope here):** Downstream Row 8 / B4 / B5 consumers can now consume `Poincare4D.A9G.generalCollarGeometryR2` / `anyTreeGeometryR2` on arbitrary multi-port trees (with `joinSupportR2`).
