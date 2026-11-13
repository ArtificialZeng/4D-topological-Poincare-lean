# REPORT — LEAD-CL-SMOOTH-STAGE

2026-11-13. Author: Claude, design author under the lead. Status: **REDUCTION PROVED; `SmoothStage` NOT
CONSTRUCTED.** Author-verified only; no independent review. The original theorem
`poincare_4d_topological` is INCOMPLETE. No `SmoothStage T m` term exists for any tree with a kink, and nothing
here changes that.

## 1. Answers

| Question | Answer | Evidence |
|---|---|---|
| Can the frozen `SmoothStage T m` hold for a tree with a kink (`m = 0`, `m = 1`)? | Yes, as far as I can determine. I found no obstruction. This is ARGUED, not proved. | PLAN section 0 |
| Does `blockSrc i` contain boundary or corner points of the block? | No. | `blockMap` is typed into `blockInterior`; `interiorImage_not_blockBoundary` (PROVED) |
| Is a revised statement needed? | No. `SmoothStageR4Target.lean` was not written. The consumers keep revision 3. | — |
| Can "every seam rounded" alone give `SmoothStage`? | No. A seam neighbourhood meets the rest of the atlas in physical-boundary points, where the canonical charts say nothing. The reduction needs an off-seam structure `StageBase`. | PLAN section 1 |
| Is the reduction proved? | Yes: `smoothStage_of_seams : smoothStageOfSeamsTarget`. | `build/SmoothStageReduction-001.json` |

## 2. Exact statements

Frozen in `source/SmoothStageTargets.lean` (sha256 `0abd07d2…`, `TARGET_FREEZE.sha256`). Namespace
`Poincare4D.SmoothStageLead`.

```lean
def smoothStageOfSeamsTarget : Prop :=                                    -- PROVED
  ∀ (T : LevelTree) (m : ℕ) (B : StageBase T m),
    (∀ s : SeamIndex T m, Nonempty (RoundedSeam B s)) → Nonempty (SmoothStage T m)

def singleSeamRoundingTarget : Prop :=                                    -- OPEN
  ∀ (T : LevelTree) (m : ℕ) (B : StageBase T m) (s : SeamIndex T m),
    SeamCollar B s → Nonempty (RoundedSeam B s)

def stageBaseTarget : Prop :=                                             -- OPEN
  ∀ (T : LevelTree) (m : ℕ), ∃ B : StageBase T m, ∀ s : SeamIndex T m, Nonempty (SeamCollar B s)

def smoothStageTarget : Prop := ∀ (T : LevelTree) (m : ℕ), Nonempty (SmoothStage T m)   -- OPEN
```

- `StageBase T m`: charts of the Stage, each off every closed seam; they cover every off-seam point, read
  `physicalBoundary` as height 0, are pairwise in `contDiffGroupoid ∞ (𝓡∂ 4)`, and are compatible with every
  `canonChart`.
- `RoundedSeam B s`: charts covering the closed seam `s` (rim included), off every other closed seam, reading
  the boundary, pairwise compatible, compatible with every chart of `B`.
- `SeamCollar B s`: `ε`, a map `Γ : ℂ × ℂ → Stage T m` on `seamModel s.delta ε` with the clauses of PLAN
  section 2, and the piece charts `parentChart`, `childChart` with explicit values and `Compat` with `B`.
  22 fields; the audit log lists them.

## 3. What is proved (official, exit 0, no warning)

| Module | Lines | Receipt | Content |
|---|---:|---|---|
| `StageInterior` | 205 | `build/StageInterior-001.json` | block interiors are open in `Stage T m`, pairwise disjoint, off `blockBoundary`; the block map is an open embedding on them |
| `ChartFamily` | 232 | `build/ChartFamily-001.json` | `Compat`, `compat_of_local`, `chartedOf`, `isManifoldOf`, `boundaryOf`, `AmbientPatch.half`, `half_compat` |
| `CanonCharts` | 184 | `build/CanonCharts-001.json` | `AmbientPatch.diffeoOf`, `canonChart`, `canon_compat`, `canon_reads` |
| `SmoothStageTargets` | 225 | `build/SmoothStageTargets-001.json` | FROZEN definitions and targets; no proof |
| `SmoothStageReduction` | 148 | `build/SmoothStageReduction-001.json` | `smoothStageOf`, `smoothStage_of_seams`, `smoothStage_of_targets`, `smoothStage_zero_of_base` |
| `SmoothStageSanity` | 169 | `build/SmoothStageSanity-001.json` | unary tree and its seam; seam facts; model checks; two refuted variants |
| `SmoothStageAudit` | 178 | `build/SmoothStageAudit-001.json` | throwing audit |

Results that are more than definitions:

1. `isOpenEmbedding_interiorMap`, `disjoint_interiorImage`, `interiorImage_not_blockBoundary`. Method: both
   ends of every original edge are block-boundary points, so by `evaluation_eq_iff_generated` a non-boundary
   point is identified with nothing.
2. `canon_compat`: any two canonical charts of the Stage are smoothly compatible.
3. `smoothStage_of_seams`, at its exact frozen type. The constructed term has the literal block maps as
   partial diffeomorphisms with source exactly `blockSrc i`, and boundary exactly `physicalBoundary`.
4. `smoothStage_of_targets : stageBaseTarget → singleSeamRoundingTarget → smoothStageTarget`. CONDITIONAL.
5. `smoothStage_zero_of_base : StageBase T 0 → Nonempty (SmoothStage T 0)`. CONDITIONAL on a base.
6. `false_variant_refuted`: "every closed seam lies in the canonical charts" is false for the unary tree.
   `false_model_variant_refuted`: "seam core and model boundary are disjoint" is false.

## 4. What is open

- `stageBaseTarget`: all block geometry. No term of `StageBase` or `SeamCollar` exists for any tree, including
  the zero-kink tree. PROOF_DAG part A, 3200–5700 lines estimated, with two leaves (A2, A3) whose formulas are
  only argued.
- `singleSeamRoundingTarget`: the rim rounding in the fixed model. PROOF_DAG part S, 1100–1600 lines estimated.
- Therefore rows 3–8 remain blocked on `SmoothStage` exactly as before. This work replaces "undesigned" by two
  frozen targets and a proved assembly.

## 5. Sanity delivered and its limits

- Inputs: `unaryTree` (one positive kink at every vertex), `unarySeam : SeamIndex unaryTree 1`,
  `unarySeam_delta_pos`, `parentMark_eq_childMark`, `closedSeam_nonempty`. These are the ORIGINAL combinatorial
  inputs only.
- NOT delivered: an inhabitant of `StageBase`, `SeamCollar` or `RoundedSeam` for the unary tree. The hypotheses
  of `singleSeamRoundingTarget` and of `smoothStage_of_seams` are therefore not shown non-vacuous. I could not
  meet "inputs inhabited" beyond the combinatorial inputs, because an inhabited base is the open geometry.
- False variant: probe `016-FalseVariant` (exit 1) is rejected; its negation is proved officially.
- Audit negative control: probe `026-AuditNeg` (exit 1) shows the closure walk rejecting `sorryAx`, after
  reporting that an unknown constant is detected.

## 6. Risks

1. `SeamCollar` has 22 fields and no instance. A field may be inconsistent with the real geometry. I checked
   each field against the proven three-stage statements by reading; nothing was compiled against them
   (`ThreeStageSmoothAtlas.childCoord`, `parentCoord`, `collarReal`, `jParent` are not importable here, so
   `childCoord` and `eArg` are restated in the frozen file).
2. `singleSeamRoundingTarget` is argued true (PLAN section 4). No part of the rim calculus was compiled.
3. The parent collar past the rim (PLAN 2.2) is the least certain item. Verbatim continuation of the existing
   formulas is not compatible with a natural base; the `D̃` regularisation is a proposal without estimates.
4. The base must make `parentChart` smooth at boundary points near each tube. This couples the block-boundary
   atlas to the tube collars, so the base is not a union of independent pieces.
5. The converse of the reduction is not compiled. `StageBase` could in principle be stronger than necessary;
   I expect not (restrict any atlas off the seams).
6. The statements use `Compat` (groupoid membership) with `canonChart`, a definition of this scope. A consumer
   that wants plain `ContDiffOn` clauses needs `mem_groupoid_of_pregroupoid` and `canonChart_apply`.

## 7. Audit

`SmoothStageAudit` (official, exit 0) throws unless: the frozen file matches `TARGET_FREEZE.sha256`; none of the
278 owned declarations is an axiom, unsafe, partial or `implemented_by`; the frozen file contains no
hand-written theorem; the closure of all owned declarations (81,612 constants, through types, bodies,
constructors and recursor rules, throwing on any unknown name) contains exactly `propext`, `Classical.choice`,
`Quot.sound`; `smoothStage_of_seams` has type `smoothStageOfSeamsTarget`; the three open targets are `Prop`
definitions that no owned declaration inhabits, and only `smoothStage_of_targets` mentions them; no owned
declaration returns a `StageBase` or a `SeamCollar`; the listed suppliers are really used. The audit does not
check the suppliers' own scopes beyond this closure.

## 8. Counts

Official builds: 7, all exit 0, none failed. Probes: 25 runs of mine (002–026), 16 exited nonzero:
`StageInterior` 3 (004–006), `SmoothStageAudit` 6 (017–022), scratch lookups 3 (002, 003, 011), `FalseVariant`
1 (deliberate), `AuditNeg` 3 (024, 025 wrong reason; 026 the intended rejection). No module reached a strike
limit.
