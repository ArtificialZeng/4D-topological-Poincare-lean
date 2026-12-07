STATUS: CLOSED (frontier of 2026-12-05T14:42:02Z, 7 residuals)

This status means the FR **engineering** acceptance is met: the frontier composition
compiled. It does not claim the mathematical residuals or the unconditional 4D
topological Poincaré theorem are closed.

## New theorem (verbatim)

Source: `Poincare4DModern/Final/Frontier_FR.lean`

SHA-256: `4980d747fcb8c915bf5945b0a2d463e5af6704f0c54a495861b08105097cc740`

```lean
namespace Poincare4DModern.Final

open scoped ContinuousMap

theorem poincare_4d_topological_of_open_residuals_FR
    (hCasson : Poincare4DModern.Core.P1ACassonSequentialPendingHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece)
    (hSep : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3)
    (hTrade : Poincare4DModern.Outer.W2PreparedLeveledTrade5D)
    (hStep3 : Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  poincare_4d_topological_of_active_BKKPR20_pipeline_v2
    (Poincare4DModern.Accept.det_closed hCasson hWhitney hTorus hSep hAssembly)
    (Poincare4DModern.Accept.step1B_closed hTrade)
    Poincare4DModern.Accept.step2_closed
    (Poincare4DModern.Accept.step3_closed hStep3)
    h

end Poincare4DModern.Final
```

The theorem has exactly the seven residual arguments of the live acceptance sources
(P1A + P1B = DET, S1B, S2, S3), no new definitions or bundled assumptions.
The target from `{M : Type*}` through the conclusion is unchanged character for character.

## Residuals

| # | Owner lane / Helpers | Residual `Prop` | Definition File and Line | Feeds Acceptance Theorem |
| -: | :--- | :--- | :--- | :--- |
| 1 | P1A / FAB1 | `Poincare4DModern.Core.P1ACassonSequentialPendingHyp` | `Poincare4DModern/Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20` | `Accept/P1A.lean` (`p1a_closed : hP1A_v3`) → `Accept/DET.lean` (`det_closed`) |
| 2 | P1A / A4 | `Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece` | `Poincare4DModern/Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126` | `Accept/P1A.lean` (`p1a_closed : hP1A_v3`) → `Accept/DET.lean` (`det_closed`) |
| 3 | P1A / A3 | `Poincare4DModern.Core.P1AStage4TorusAttachments_piece` | `Poincare4DModern/Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29` | `Accept/P1A.lean` (`p1a_closed : hP1A_v3`) → `Accept/DET.lean` (`det_closed`) |
| 4 | P1B | `Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3` | `Poincare4DModern/Core/OAIV3BalancedCapSeparation4D.lean:134` | `Accept/P1B.lean` (`p1b_closed : hP1B_v3`) → `Accept/DET.lean` (`det_closed`) |
| 5 | P1B / P1C / A8 / A9b / FAB2 | `Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3` | `Poincare4DModern/Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:20` | `Accept/P1B.lean` (`p1b_closed : hP1B_v3`) → `Accept/DET.lean` (`det_closed`) |
| 6 | S1B / A2 | `Poincare4DModern.Outer.W2PreparedLeveledTrade5D` | `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20` | `Accept/S1B.lean` (`step1B_closed : BKKPR20Step1BObligation5D_v2`) |
| 7 | S3 / A7 / A6 / FAB3 | `Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D` | `Poincare4DModern/Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14` | `Accept/S3.lean` (`step3_closed : BKKPR20Step3Obligation5D_preparedSmoothNecks`) |

## Build command and full output

Executed from the project root:

```sh
zsh coord_lead/W2/FR/build_frontier.sh > coord_lead/W2/FR/build_frontier.log 2>&1
```

Exit status: 0. Full captured stdout/stderr (both sequential Lean invocations):

```text
'Poincare4DModern.Final.poincare_4d_topological_of_active_BKKPR20_pipeline_v2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The final `#print axioms` command is

```lean
#print axioms Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR
```

Its exact output is

```text
'Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Only the three standard axioms appear; no `sorryAx`. The master reduction is first
built from its frozen source into FR's overlay, then the frontier is built there.
Both .olean and .ilean outputs are regular files in that overlay, not symlinks.

### Acceptance-object freshness

All selected acceptance objects were checked against the actual sources before the
build and again afterward. None was older, so no single-target rebuilds were necessary.

| Acceptance module | Source mtime (UTC) | Selected object mtime (UTC) |
| :--- | :--- | :--- |
| P1A | 2026-12-05T14:07:12Z | 2026-12-05T14:07:16Z |
| P1B | 2026-12-05T14:23:11Z | 2026-12-05T14:23:14Z |
| DET | 2026-12-05T14:23:40Z | 2026-12-05T14:23:42Z |
| S1B | 2026-12-05T14:32:18Z | 2026-12-05T14:32:22Z |
| S2 | 2026-12-05T13:50:30Z | 2026-12-05T13:50:34Z |
| S3 | 2026-12-05T13:47:57Z | 2026-12-05T13:48:00Z |
| A5e | 2026-12-05T14:23:07Z | 2026-12-05T14:23:21Z |

P1B and DET use the existing OAI-dependent direct objects; P1A, S1B, S2, S3,
and S1B's A5e dependency use the existing main library objects.

## Files touched

- `Poincare4DModern/Final/Frontier_FR.lean` (new).
- `coord_lead/W2/FR/build_frontier.sh` (new; copied from A9, uses only FR's overlay;
  guards own output paths against imported symlinks and captures both Lean outputs).
- `coord_lead/W2/FR/.direct/` (new symlink overlay and the two modules' generated artifacts).
- `coord_lead/W2/FR/build_master_overlay.log` and `build_frontier.log` (new).
- `coord_lead/W2/FRONTIER.md` (updated with current exact theorem, residuals and six
  absorbed FRONTIER lines).
- `coord_lead/W2/FR/REPORT.md` (this report).
- `coord_lead/W2/INTERFACE_NOTES.md` (one appended note).

No acceptance sources, other lane files/overlays, frozen files, `.lake/` or
`vendor/` were modified by FR. A9's source SHA-256 remains
`af84aacc47cf19dbf993f9935246f77a542378e0a7dba814abde92f8e7677866`;
`Final/MasterReductionV2.lean` remains
`00f298817838c8eb02a006c083a45c2fb6879679d103cb8c98178a6094d3c4cd`.
The four hard-frozen project source hashes still match RULES.md's prefixes.

## False statements / unresolved issues

No new mathematical claims, repairs or counterexamples were attempted. The previous
fixed-wall residual is no longer used (Decision 17 records S1B's mathematical counter-model
and distinguishes it from a compiled unconditional negation). All seven current residuals
remain assumptions. The lead's independent scratch recompilation and closure walk remain
the lead's acceptance check.

## Pause handover (LEAD Decision 18)

No FR work is in progress or uncompiled. The next step is the lead's independent
scratch rebuild and closure walk of the exact FR theorem above. On a future
authorized restart, read the then-current acceptance sources and FRONTIER lines
before updating FR again. FR stops here; no new build or residual is started.
