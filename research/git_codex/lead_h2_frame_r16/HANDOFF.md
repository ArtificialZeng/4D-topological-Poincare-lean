# LEAD-R16-H2-FRAME handoff

## Exact result

The frame assembles the frozen conclusion at the anchored realization:

```lean
theorem h2Target_of_leaves (seed : OriginalRealization U) (h : H2Leaves seed) :
    H2TargetR21 (anchoredOriginalRealization seed)
```

`H2Leaves seed` requires `H2LeavesAt O` for every `O : H1Output
(anchoredOriginalRealization seed)`, as required by the frozen R2.1 universal.
`h1_h2_of_leaves` uses the lead-accepted H1 assembly from I3/I4/I5 and feeds the
very same obtained O into `h2TargetAt_of_leaves`. The root remains conditional.

## What the witness must supply

- E1 picks the actual selected cut indices and both provenance sandwiches.
  A1 supplies the charts on the resulting Y, Q and whole shells. A2 supplies
  the common collar and the literal enlarged carriers. A3 supplies the same
  rounded inputs and their admissible boundary data.
- B1 uses the actual inclusions from Y to Y⁺ and the two sets of face
  comparisons. B2 supplies ordered 2/3 Morse states on those boundary data.
  `b2_exists_of_repaired_leaves` invokes the B2 lane's `b2R2_of_leaves`
  with the proved S4/S5 suppliers. The repaired seed, ordering, lower-index
  elimination and their cleared crossings and reversed instances stay in that lane.
- B3a and B3b supply the same-cut attachments and whole native height
  transport. C1 supplies the actual finite carried basis. C2 requires its
  rank to match the retained kernel and supplies the actual labelled slide
  stages, subbody and B face comparisons. The accepted algebra supplies
  the possible operation list. `c2_boundary_zero` derives zero incidence.
- D1 provides the exact closed complement and same-cell reorder; D2 gives
  its face π₁ isomorphisms. A4 and B4 supply the final smoothness and Morse
  provenance on the actual B and X cores. E2 supplies the marked diagram
  and each of its literal sevenfold inclusions.
- E3 builds both legacy sphere records with the transported middle as the
  actual codomain, then builds the R2.1 exports and blueprint. C3 remains
  the frozen enlarged relative-pair comparison on that blueprint. If the
  stronger literal comparison is available, the accepted reduction supplies C3.

`frame_slabConvention`, `frame_inTail`, `frame_core_bracket` and
`frame_cores_eventually_disjoint` read the same blueprint. The A2e incidence
and MIDDLE/FLOW/INIT/SUPPORT/PAIRS/ORBITS/IDENT/COMPARE/JOINT belong to
later consumers. Their exact status is in [LANE_STATUS.md](LANE_STATUS.md).

## Nonvacuity and design

The A3 inputs have two distinct face residents at heights 0 and 1, a
nonempty fixed collar and a nonempty open seed region. The actual frontier
lies in a region where the boundary height is regular. See
[H2FSanity.lean](source/H2FSanity.lean) for these facts, the rejection of empty
shell/diagram proposals, the nonempty final cores and the H1 shell lemmas.
Legitimate zero-rank and zero-critical-point cases remain possible.

[DESIGN_QUESTIONS.md](DESIGN_QUESTIONS.md) records the choices required to
pin the initial piece, actual slab labels and push-off, native cuts, slide
bands and full relative reorder. [WAVE.md](WAVE.md) gives the lead's queue
with shared-input conditions for independent pairs.

## Environment and provenance

The proof baseline is `integration:32ca0c1273`, with the R16 lead decision
`d2178196b7` retaining the anchored realization. H1 acceptance
`f00bc7fc4e` and B2 chain acceptance `c83c35a6f4` are in the Claude
worktree. The same B2 worker's `B2CStatementsR2-001.json` is the
source-bound receipt for the repaired interface consumed here. As recorded
in [LANE_STATUS.md](LANE_STATUS.md), later B2 author results have separate
receipts and acceptance status.

The scope was created with `mkscope_from.py` from the B2 R16 environment,
using the H1 anchor, frozen H2 export and accepted C2 algebra object paths.
The B2 supplier object directory precedes the older H1 union so Lean
resolves the complete rearrangement namespace.

## Official verification

All seven final source modules passed a source-identical probe and an
official build. [STATEMENT_FREEZE.sha256](STATEMENT_FREEZE.sha256) verifies
the statement and assembly sources.

| Module | Final receipt | Exit |
|---|---|---|
| H2FData | [001](build/H2FData-001.json) | 0 |
| H2FMorseData | [001](build/H2FMorseData-001.json) | 0 |
| H2FStatements | [003](build/H2FStatements-003.json) | 0 |
| H2FExport | [003](build/H2FExport-003.json) | 0 |
| H2FFrame | [002](build/H2FFrame-002.json) | 0 |
| H2FSanity | [001](build/H2FSanity-001.json) | 0 |
| H2FAudit | [001](build/H2FAudit-001.json) | 0 |

The [throwing gate](source/H2FAudit.lean) checked the anchored root type,
H1 quantifier, declaration origins and all 528 owned declarations. It
resolved 72,133 constants in their transitive closure and found only
`propext`, `Classical.choice`, and `Quot.sound`. The official root
axiom check returned the same three names.
