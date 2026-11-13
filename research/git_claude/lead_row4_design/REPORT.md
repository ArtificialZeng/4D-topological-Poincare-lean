# REPORT — LEAD-CL-ROW4-DESIGN (Claude, 2026-11-13)

The original theorem `poincare_4d_topological` is INCOMPLETE. Theorem 5.1 is incomplete. **No frozen revision-2 target of
row 4 is proved.** What exists after this session: a paper map, a frozen set of intermediate statements, and compiled
CONDITIONAL reductions of all six revision-2 row-4 targets to 14 unproved leaves, plus a few unconditional small leaves.

## 1. Deliverables

| # | Deliverable | Status |
|---|---|---|
| 1 | `SPEC.md` | written. Paper map F:1059–1105, F:1195–1202, F:1223–1482, per step: target served, existing names, missing, conclusion-in-disguise. Four findings in §0 |
| 2 | `source/R4DStatements.lean` (450 lines), `STATEMENT_FREEZE.sha256`, `source/R4DSanity.lean` | COMPILED (official exit 0). A9, B4 (a, b, whole), B5, B7a–c, B8 (a, s, c, chain, step), B9, B10 (two instances), terminal reduction as a Prop |
| 3 | `source/R4DAssembly.lean` (395 lines) | COMPILED (official exit 0). Reductions to `R2.theorem41Target … theorem44Target`, `R2.cleanCollarTarget`, `R2.embeddedShadowTarget`; leaves A9b, `compInternal`, pin, `π₁` functoriality |
| 4 | `PROOF_DAG.md`, `source/R4DAudit.lean`, this file, `HANDOFF.md` | written; audit COMPILED (official exit 0) |

## 2. Exactly what is proved (COMPILED; `Poincare4D.Row4Design`)

Unconditional:
- `pairing_of_whitneyPaired`, `Row3WhitneyDual.toOutput`: Freedman's definition of an algebraic dual (pairs of opposite
  sign with equal group label, F:1066–1071) implies the frozen group-ring Kronecker pairing of `R2.Row3AlgebraicDualOutput`.
- `pinned_spines`: `R2.BlockPin G → G.spines = SpinesR3Assembly.finiteSpines T m` (the B0 consumer pin as an equation).
- `compInternal` with `compInternal_agreement`, `compInternal_nullity`: internal towers compose.
- `map_comp_apply`, `map_comp_bijective`; `negligible_of_three`.

Conditional (every hypothesis is an UNPROVED frozen statement):

| Theorem | Hypotheses | Conclusion |
|---|---|---|
| `theorem41Target_of` | `a9Target`, `lemma31Target`, `towerNeighbourhoodTarget` | `R2.theorem41Target` |
| `theorem42Target_of` | `theorem41Strong`, `subTowerTarget`, `graftTarget`, `graftPi1Target` | `R2.theorem42Target` |
| `cleanCollarTarget_of` | `R2.embeddedShadowTarget`, `collarCorrectionTarget` | `R2.cleanCollarTarget` |
| `theorem43Target_of` | `restrictTowerTarget`, `collarChainTarget`, `triangularStageTarget`, `addendumFiveTarget` | `R2.theorem43Target` |
| `theorem44Target_of` | `theorem43Strong`, `subTowerTarget`, `graftTarget`, `addendumSevenTarget` | `R2.theorem44Target` |
| `row4_of_leaves` | the 14 leaves A9, B4a, B4b, B5, B7a, B7b, B7c, B8a, B8s, B8c, B8 step, B9, B10, B10′ | all four theorems, `R2.embeddedShadowTarget`, `R2.cleanCollarTarget` |

`theorem41Strong_of` is the only reduction that uses an existing proved theorem of the project
(`R2.r2_lowSpinePi1Target_holds`, row 3 revision 2, author-verified there, not independently reviewed) and a real
argument (composition of three `π₁`-bijections). The reductions for 4.2, 4.3, 4.4 are logic over the leaves, except
that nullity in 4.3 is derived from `TriangularStage.null`. They show that the frozen leaves suffice; they do not
reduce the mathematical difficulty.

## 3. Findings (ARGUED unless marked)

1. The frozen revision-2 targets assert agreement at one index and therefore do not chain; strong forms are frozen
   here and `strong → frozen` is COMPILED. The lead may want rows 5–8 to consume the strong forms.
2. `R2.row3AlgebraicDualTarget` cannot feed Theorem 4.1: its charts are not tied to the consumer's `SmoothStage`, and
   `Row3Geometry` has no normal-crossing field. `a9Target` adds both. This raises the bar for the (already blocked)
   row-3 geometry.
3. `R2.ImmersedCleanCollar.other_annulus` needs a diagonal family of geometric duals; Freedman's text gives a
   triangular one. The extra Norman-tubing step is mine, not checked.
4. "`T₁¹ = T₁⁰`" contradicts `boundary_meet` literally; `graftTarget` is stated with the root block left to the prover.
5. The layer that revision 1 found missing is now present only as DEFINITIONS (`R34IntersectionDefs`). No existence
   theorem of general position/transversality exists in the library. A9.4, B4a, B4b, B8c, B9, B10 all need it. In my
   judgment this, and B5.2 (tubular neighbourhood of an immersed disk as a smooth kinky handle), are where the row
   will actually be decided; the reductions above do not touch either.

## 4. What is NOT established

- None of the 14 leaves; not `terminalRow4Reduction` (frozen Prop, route DESIGN-OPEN).
- Consistency of the leaves: no instance of any of them exists; no inhabitant of `GeometricTower` with `BlockPin` is
  known, so the statements are untested on examples. Weak points I know of are listed in `PROOF_DAG.md` §5.
- That the leaves are TRUE as stated. `SubTower.spine_eq`, `CollarChain.port`, the sufficiency of `TriangularStage` for
  `addendumFiveTarget`, and `collarChainStepTarget` for an arbitrary chain are my readings of the paper.
- `R4DSanity` gives: one honest `WhitneyPaired` instance (two coordinate planes, pairing `= 1`), and two compiled
  rejections (`paired_sum_without_signs_false`, `identity_not_negligible`). It is not evidence for any target.

## 5. Evidence

Official builds (`python3 environment/build.py <Module>`, Lean 4.35.0, caps 240 s / 8 GiB, no watchdog kill):

| Receipt | Exit | Peak RSS KiB | Source SHA-256 |
|---|---|---|---|
| `R4DStatements-001` | 0 | 4204112 | `76465508…` (superseded, see below) |
| `R4DAssembly-001` | 0 | 4159392 | `70abf0c7…` |
| `R4DSanity-001` | 0 | 4105664 | `76d26a06…` (superseded) |
| `R4DStatements-002` | 0 | 4185120 | `25b5ce6751e65bd6fd5eebb92639abeb5d0872f78819d1c9ba9637317ee335a7` (FROZEN) |
| `R4DAssembly-002` | 0 | 4169328 | `70abf0c771d054ba736ae84045da40a1f703d6a1e7de758419642604d62aeab8` |
| `R4DSanity-002` | 0 | 4109520 | `4fffcf5605e599c04d870924da3d2f68d85bf6c6ce6f33a3c52eb77540416f1c` |
| `R4DAudit-001` | 0 | 4806384 | `a6b821f6682bf39f088588ffc44fab9607c20c5ad3532fba131fdbbd634ba080` |

Seven official attempts, all exit 0. The statement module was changed once BEFORE anything consumed the freeze:
`rootPortOf` was rewritten with `Nat.rec` because the equation-compiler version generates the auxiliary
`rootPortOf._unsafe_rec`, which my audit rejects as an owned unsafe constant (probe 017). Same function (`R4DSanity`
checks both defining equations by `rfl`). The freeze file records the `-002` hash.

`R4DAudit-001`: 437 owned declarations (189 theorems, including generated ones), 26 target definitions checked to be
Prop-valued definitions in the statement module, constant closure 84,137, axioms exactly `propext`, `Classical.choice`,
`Quot.sound`; 13 named roots walked separately. It throws on unknown/unsafe/partial closure constants, nonstandard
axioms, owned `implemented_by`, a theorem directly in the statement namespace other than `MovedCores.spine_sub`, and an
owned theorem whose type is a bare target. Limits of the audit: the "theorem in the statement module" check only looks
at names directly in `Poincare4D.Row4Design`; conditionality of the reductions is checked by five `example`s with the
exact types of the table in §2, not by a general analysis.

Probes: 16 runs by this session (003–018; 001–002 are the lead's), 10 nonzero exits: API inspection with unknown names
(003, 007, 015), wrong proofs of `map_comp_apply` (005, 006, 008, 009, 010), sanity fixes (013, 014), audit rejection
of `_unsafe_rec` (017). All archived under `dev/probe/runs/`. No module reached three strikes on official builds.

All writes are inside this scope. No Git state change, install, network, sub-agent or environment edit. One early
read-only inspection printed more than 8 KB (the environment file) and was truncated by the tool.
