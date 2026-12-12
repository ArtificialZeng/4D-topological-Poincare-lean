> **Superseded (2026-12-08 — `ROOT READY`):** All 7 open residual propositions recorded in this 2026-12-05 Wave-2 snapshot have been **unconditionally discharged (`0` open residuals remaining)**. The complete zero-assumption theorem is wired in [`Poincare4DModern/Final/Poincare4DTopological.lean`](../../Poincare4DModern/Final/Poincare4DTopological.lean) (`151,778` kernel constants, standard 3 axioms only, `EXIT = 0`). See [`SWARM_STATE.md`](SWARM_STATE.md), [`CLAUDE_GATE_RESULTS.md`](CLAUDE_GATE_RESULTS.md), and [`../../../README.md`](../../../README.md). The 2026-12-05 frontier record below is preserved verbatim for historical provenance.

# Wave 2 Machine-Checked Frontier (`coord_lead/W2/FRONTIER.md`)

Updated: `2026-12-05T14:42:02Z` (Task W2-FR, rebuilt per LEAD Decisions 12 and 17).

> **Status**: CONDITIONAL reduction only. This file records the exact machine-checked theorem
> `Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR` in
> `Poincare4DModern/Final/Frontier_FR.lean` (SHA-256
> `4980d747fcb8c915bf5945b0a2d463e5af6704f0c54a495861b08105097cc740`), which reduces the exact
> frozen `problem.md` 4D topological Poincaré statement to the **7 currently open residual
> propositions** listed below by composing the live lane acceptance theorems (`Accept/DET` =
> `Accept/P1A` + `Accept/P1B` through `twoScaleGenuineSmoothCInfDETStatement_of_v3`,
> `Accept/S1B` on the prepared leveled trade residual per Decision 17,
> unconditional `Accept/S2` per Decision 12, and `Accept/S3`) with the frozen master reduction
> `Final/MasterReductionV2.lean`.
> It is conditional and is **not** an unconditional proof of the 4D topological Poincaré theorem.

## Exact Frontier Theorem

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

## The 7 Open Residual Propositions

| # | Owner lane / Helpers | Residual `Prop` | Definition File and Line | Feeds Acceptance Theorem |
| -: | :--- | :--- | :--- | :--- |
| 1 | P1A / FAB1 | `Poincare4DModern.Core.P1ACassonSequentialPendingHyp` | `Poincare4DModern/Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20` | `Accept/P1A.lean` (`p1a_closed : hP1A_v3`) → `Accept/DET.lean` (`det_closed`) |
| 2 | P1A / A4 | `Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece` | `Poincare4DModern/Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126` | `Accept/P1A.lean` (`p1a_closed : hP1A_v3`) → `Accept/DET.lean` (`det_closed`) |
| 3 | P1A / A3 | `Poincare4DModern.Core.P1AStage4TorusAttachments_piece` | `Poincare4DModern/Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29` | `Accept/P1A.lean` (`p1a_closed : hP1A_v3`) → `Accept/DET.lean` (`det_closed`) |
| 4 | P1B | `Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3` | `Poincare4DModern/Core/OAIV3BalancedCapSeparation4D.lean:134` | `Accept/P1B.lean` (`p1b_closed : hP1B_v3`) → `Accept/DET.lean` (`det_closed`) |
| 5 | P1B / P1C / A8 / A9b / FAB2 | `Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3` | `Poincare4DModern/Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:20` | `Accept/P1B.lean` (`p1b_closed : hP1B_v3`) → `Accept/DET.lean` (`det_closed`) |
| 6 | S1B / A2 | `Poincare4DModern.Outer.W2PreparedLeveledTrade5D` | `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20` | `Accept/S1B.lean` (`step1B_closed : BKKPR20Step1BObligation5D_v2`) |
| 7 | S3 / A7 / A6 / FAB3 | `Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D` | `Poincare4DModern/Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14` | `Accept/S3.lean` (`step3_closed : BKKPR20Step3Obligation5D_preparedSmoothNecks`) |

Step 2 has no residual (`Accept/S2.lean : step2_closed`, LEAD Decision 12).

## Changes since the previous frontier

The following six FRONTIER lines in `INTERFACE_NOTES.md` since A9's 14:00Z snapshot
(14:04Z state) are absorbed, in note order, including superseded intermediate repairs:

- `FRONTIER: P1ACassonPreparedActualCancellationHyp → P1ACassonSequentialPendingHyp`
- `FRONTIER: W2OneFourPlanHyp5D, W2SameLevelPlanHyp5D → W2WallTrappedOneFourTrade5D, W2WallTrappedSameLevel5D_A1`
- `### W2-P1B — 2026-12-05T14:23Z — FRONTIER: P1BPreparedGeometricTowerAssemblyV3 → P1BHeight2CoreCapSeparationV3, P1BSeparatedGeometricTowerAssemblyV3`
- `FRONTIER: W2SameLevelPlanHyp5D → discharged by a5e_closed through S1B's repaired consumer`
- `FRONTIER: W2WallTrappedSameLevel5D_A1 → discharged (Accept/A5e.lean, lead gate passed)`
- `FRONTIER: W2WallTrappedOneFourTrade5D → W2PreparedLeveledTrade5D`

The net count is unchanged: P1B's former single residual is replaced by two,
S1B's former two residuals by one, and P1A's Casson residual by the sequential pending version.
P1A's Whitney and torus residuals and S3's selected A7 raw-neck residual are unchanged.
Decision 17 retains the V3 handoff; the newly gated P1C statement is a downstream consumer,
not an additional frontier assumption.

## Cross-Lane Composition Check

All six acceptance modules (`Accept/P1A`, `Accept/P1B`, `Accept/DET`, `Accept/S1B`,
`Accept/S2`, `Accept/S3`) compose directly with `Final/MasterReductionV2.lean`.
The hypotheses match the current acceptance signatures exactly; the frozen target binders and
conclusion are character-for-character unchanged from `Final/Frontier_A9_V2.lean`.
All selected acceptance objects were current; no acceptance rebuild was required.

## Build Command and Axiom Audit

Compiled with `zsh coord_lead/W2/FR/build_frontier.sh` (exit 0; read-only symlink overlay
under `coord_lead/W2/FR/.direct`; no writes to `.lake/`,
`Poincare4DModern/Accept/.direct/`, `vendor/`, or A9's overlay).

```lean
#print axioms Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR
```

```text
'Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Full build output and verification details: `coord_lead/W2/FR/REPORT.md`.
