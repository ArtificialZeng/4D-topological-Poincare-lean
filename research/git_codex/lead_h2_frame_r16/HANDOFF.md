# LEAD-R16-H2-FRAME handoff

The current contract is in the [R3 continuation](#r3-continuation).
The [R2 continuation](#r2-continuation) records the earlier obstructions.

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

## R2 continuation

The current contract is [H2FStatementsR2.lean](r2/source/H2FStatementsR2.lean).
[h2Target_of_leaves_R2](r2/source/H2FFrameR2.lean) reduces the unchanged
`H2TargetR21 (anchoredOriginalRealization seed)` to
`H2LeavesR2 seed labels`. At each actual H1 output this asks for one
`FrameDataR2`, its `VerifiedFrameR2` checks, and `C3TargetR2` on
the assembled blueprint. H1 and H2 still share the exact same output.

The remaining open construction checks are `E1SelectionR2`,
`E1Between`, `A1Target`, `A2TargetR2`, `A3Target`,
`E2IncidenceR2`, `B1TargetR2`, both `B2Target` instances,
both instances of `B3aTargetR2` and `B3bTargetR2`,
`C1Target`, `C2Target` with the retained-rank equality,
`D1TargetR2`, `D2Target`, `A4Target`, `B4Target`, and
the enlarged-pair `C3TargetR2`. The pure arithmetic part of E1 has
an explicit witness in `e1R2_arithmetic_exists`. C2 and D2 retain their
R1 signatures.

[H2FRefutations.lean](r2/source/H2FRefutations.lean) proves
`not_old_h2LeavesAt` at each actual H1 output and
`not_old_b3b_of_critical` for a state with a 2- or 3-critical point.
B1 now uses the true pushed carrier map with separate corner retractions.
B3 attaches after extending the side strip by the native product flow.
[H2FSanityR2.lean](r2/source/H2FSanityR2.lean) checks the new side-strip
placement, seed room, exact parity, diagram activity, and H6 raw-shell cover
from a literal optional consecutive cut. Pushed and exchanged H6 coverage
and continuation remain separate geometric obligations.

[H2FCompareR2.lean](r2/source/H2FCompareR2.lean) gives
`JointExportTargetR2` as an open H3-facing obligation.
It normalizes each available column in the appropriate local relative
quotient by the actual oriented characteristic cell. The canonical
coefficient isomorphism transports the R4 complex's integer coefficients
to the lifted integer coefficients of the integral topology API.
The two nonzero theorems require an actual generator in the relevant
degree. Flow gluing still needs common scaled height and smooth local
field germs on the seams, with global time/domain and support control.

[CHANGES_R2.md](CHANGES_R2.md) gives the declaration changes and the
information that must come from printed page 444. The chosen diagram is
passed in as `Diagram106Labels`. The [updated wave](WAVE.md) lists the
remaining work on the revised interfaces.

### R2 verification

All eight final R2 modules have source-identical successful probes and
official exit-0 receipts in [r2/build](r2/build/).
[H2FAuditR2](r2/source/H2FAuditR2.lean) checked 434 owned declarations and
resolved 69,248 constants, with only `propext`, `Classical.choice`, and
`Quot.sound`. The [official gate receipt](r2/build/H2FAuditR2-001.json)
matches the submitted source and object. Both statement freezes verify,
and the R1 environment still matches its original receipt. The new freeze
is [STATEMENT_FREEZE_R2.sha256](STATEMENT_FREEZE_R2.sha256).

## R3 continuation

**T1, T2, T4 compiled or written. T3 partial.** The outputs are local to this
scope. [CONSUMERS_B3](CONSUMERS_B3.md) gives the dependency census and
[CHANGES_R3](CHANGES_R3.md) the declaration map.
[STATEMENT_FREEZE_R3](STATEMENT_FREEZE_R3.sha256) pins the three statement and
assembly files. [WAVE_R3](WAVE_R3.md) records the per-leaf queues and rebases.

| Item | Evidence and scope of result |
|---|---|
| T1 hunt B3 | `HuntR3.b3a_b3b_forces_disjoint_traces` and its tube consequence compile in the reproduced module. `not_old_b3_R2_at_intersecting_traces` identifies the R2 obstruction when the actual canonical traces meet. These are conditional obstructions. |
| T1 hunt labels | `H2FHuntLabelsR3` reproduces the erased chunk-zero, gapped-window and empty-label probes. The empty inherited lists are a concrete NON-VACUOUS witness of the parameter defect. Gapped windows require an H1 output. |
| T1 repairs | `B3OpeningR3` retains the smooth time-one opening and exact height. `B3CellMatchingR3` uses same-trace inclusion with exact centres. `FrameChecksR3` checks H2 physical orientation, adjacency, and admissible labels. `E2IncidenceR3` checks zero, with Spec 5 inheritance restricted to non-away, non-S³ slots. |
| T2 assembly | `h2Target_of_leaves_R3` targets the frozen anchored `H2TargetR21`. Its fixed families are `windows`, `layouts`, `slabs` and `pushes`. `h1_h2_of_leaves_R3` applies it to the output of the accepted conditional H1 assembly. Both are conditional. Actual `H2LeavesR3` inhabitance remains OPEN. |
| T2 readouts | `frame_morseProvenanceR3`, `frame_slabConventionR3`, `frame_inTailR3`, `frame_Z_orientation_R3`, `frame_rawCover_R3`, `frame_footprints0_R3`, and the H3 `frame_init_R3` / `frame_h3_hypotheses_R3` proofs compile. Their inputs are the same checked R3 blueprint. Actual joint-frame instances remain OPEN. |
| T3 diagram | NON-VACUOUS `labels_admissible_nonempty_R3` and `e2_footprint0_carved_model_R3` have concrete witnesses. The latter exercises the exact footprint conjunct of E2 at zero on the accepted resident quarter slab. Actual away and inherited chains at zero, and the complete `E2IncidenceR3` on a jointly chosen layout, remain OPEN. |
| T3 old inputs | `not_old_degenerateLabels_admissible_R3` excludes the actual hunt labels. `not_old_degenerate_frame_R3`, `not_old_gapped_windows_consecutive_R3` and `not_old_erase_labelled_slab0_R3` apply the corresponding exclusions to candidate frames. |
| T3 joint B3 | OPEN `∃ M : MorsePresentationR2 S, JointB3ModelR3 M` on a sided `RoundedInput` and actual native state. This benchmark requires both B3 leaves on the SAME cuts and opened core and the strict intermediate critical value. `joint_B3_model_requires_positive_R51_R3` proves that both canonical handle counts are positive. |
| T4 queue | `WAVE_R3.md` records the E1/A1 producers, the earlier A2 instance and its conditional correction transport, and the B2 R3b rebasing path. A3 and orientation must be instantiated on the named corrected layout. |

### B3 supply gap

The local Morse model starts on the actual smooth compact cylinder
`S⁴ × [0,1]`. `ordered_native_state_with_intermediate_critical_R3`
has exactly four points with indices 2, 2, 3, 3 in increasing height.
`ordered_native_windows_R3` supplies the strict levels and unique critical
point on each closed window. `H2FNativeCellR3` also realizes two closed
chart cells in separated bands on that ordered model.
`ordered_native_cells_with_feet_R3` checks the cut data on one ordered
state at every critical point. It supplies a closed embedded handle with
the exact index and centre, the marked foot at the lower cut, and two
cut values with exactly one critical point in the closed window.
These are NON-VACUOUS native inputs. The same carrier is VACUOUS as a source of
a rounded chunk, by `isEmpty_rounded_productInput_for_B3_R3`.
The remaining inputs to the full benchmark are a marked sided
`RoundedInput`, the regular extending product collars and exact
before/after sublevel unions, the `CollaredAttachedCutR2` adjunctions,
and the smooth opening of the same positive canonical R5.1 filtration.

The accepted R5.1 cylinder `TriadContractR51.Cylinder.noHandles51` has
zero handles. It cannot pass `JointB3ModelR3`. The earlier
`lead_triad_one_pair4` construction has a two-layer and a three-foot map
on literal topological quotients. Its own handoff leaves the final upper
face and three-layer, smooth atlas and collars, and same-filtration
relative homology open. The R3 local incidence-one sphere calculation
supplies a transverse sign. These results together still lack a positive
sided R5.1 presentation and a bridge from the actual cuts.

### Integration

Use the actual `H2J.jointLayout`, its carving and push. The current
`jointLayoutFrom` interface has conditional A2 through
`a2_from_jointCorrection`. Its identity example verifies the A2
interface and its Q rounding input is VACUOUS. The R3 frame does not
import that lane. The orientation side equations are available directly
to H67 from `frame_Z_orientation_R3` and the even physical face readout.
The H345 owner can use the exact R3 blueprint readouts without a native
range equality. Its positive COMPARE remains outside this frame.

The lead needs the printed Diagram 10.6 transcription in
[LABELS_NEEDED](LABELS_NEEDED.md). The synthetic labels only test the
admissibility predicate. A checked H2 frame on the named layout is OPEN.


### Verification

The R1, R2 and R3 freeze checks all pass. `H2FAuditR3-003.json` is the
exit-0 receipt for the throwing frame audit. It checks 253 declarations
owned by R3 and 72,715 resolved declarations. The axiom closure is
`propext`, `Classical.choice` and `Quot.sound`.
The companion `H2FNativeAuditR3-001.json` also exits 0, with the same
axiom closure for its 75 owned declarations and 53,876 resolved
declarations. All 17 final builds match their source-identical
successful probes, source snapshots, environment and object hashes.
The positive B3 and full E2 inputs in the table remain OPEN.
