**Continuation 6 is a partial delivery.** Canonical compatibility and phase normalization are complete. The three boundary modules supply neighbourhood formulas and smooth inverse data. Their common boundary charts and chart-transition identities remain open. The new parent assembly and smooth terminal are conditional on three explicit common-chart case Props. The requested unconditional `parentCompatibilityTargetR4_holds` and single-input `smoothStage_of_A2certified` remain pending.

| Requested module | Status |
|---|---|
| `SBA5R4CanonicalBridge` | Complete, including both raw and Stage chart compatibility in both directions |
| `SBA5R4PhaseNormal` | Complete integer normalization and local/outside/cone classification |
| `SBA5R4BoundaryLocal` | Partial, strict-phase pinned formulas and ambient neighbourhood inverse data |
| `SBA5R4BoundaryOutside` | Partial, strict-phase pinned formulas and open-neighbourhood inverse data |
| `SBA5R4BoundaryCone` | Partial, strict-cone neighbourhood inverse and representative, plus polar agreement on the outside half |
| `SBA5R4ParentCompat2` | Compiled conditional reduction from the three common-chart cases |
| `SBA5R4Terminal` | Compiled conditional smooth terminal with four explicit hypotheses |
| `SBA5AuditR4b` | Cumulative throwing audit passes |

`SBA5R4CompatOnBridge` proves the standalone `compatOn_to_groupoid` translation. It first translates a `compatOn` witness into `ContDiffOn` of the actual coordinate transition, using actual overlap representatives and a MapsTo proof. Applying this in both directions proves membership in the half-space smooth groupoid.

`SBA5R4CanonicalParams` gives the smooth maps `parentCoords` and `parentParamsE` and their inverse identity. A parent/canonical overlap has strictly negative depth because canonical block charts lie in the block interior and `P.boundary` reads zero depth exactly. `SBA5R4CanonicalBridge.rawParentChart_canonical_compat` then applies both clauses of `P.smooth_neg`. The reverse canonical coordinate map uses `logMap` only where the canonical half-space coordinate has positive first component. `parentChart_canonical_compat` transports this result to every Stage parent chart and every canonical Stage chart. Other-block overlaps use A0 off-seam disjointness. These canonical results require the parent collar fields and carry no junction certificate premise.

`SBA5R4PhaseNormal` subtracts the integer floor of the real phase. It preserves the imaginary coordinate, disk coordinate, parent-piece membership and `P.G`. The normalized phase lies in `[0,1)`. It falls in the local interval `[η₀,1/2-η₀]`, the outside interval `[1/2,1]`, or one signed cone interval `0 ≤ jSide*(phase-jTau) < η₀`. The periodicity argument uses the frozen `P.periodic` field.

The boundary modules prove neighbourhood results for the analytic representatives. Local formulas hold throughout a neighbourhood of a strict local-phase point when restricted to the parent piece. The corner supplier gives a smooth model and smooth inverse on an ambient neighbourhood of any parent-piece point. The corresponding outside formulas hold for strict outside-phase points, and the outside supplier gives an open neighbourhood with smooth model and inverse. The cone certificate and accepted inverse-function theorem give a partial homeomorphism with smooth inverse at the original image point. On an open neighbourhood in the strict cone phase, its inverse agrees with the actual parameter and the pinned disk representative applies. `polar_outside_agreement` proves the redesigned polar map equals `jOut` on the outside half.

The common block boundary charts still need construction. The smooth parameter models must be identified with the actual A1 chart coordinates on neighbourhoods, including compatibility with the literal chart shapes and the phase-endpoint gluing. The strict-phase formula lemmas do not cover all endpoints required by the closed local/outside case intervals. The canonical overlap problem is discharged. The remaining issue is this boundary transition construction. No counterexample or false case has been established.

`SBA5R4BoundaryCases` records sufficient case obligations. `HasCommonBoundaryChart P τ e x` asks for a block chart containing `x`, compatible with the raw parent chart and with the literal A1 chart `e`. The three case Props require this at depth zero on the local, outside and cone intervals. `BOUNDARY_CASE_FREEZE_R4b.sha256` freezes their source. These are unproved sufficient hypotheses for the new conditional assembly.

`Poincare4D.SBA5.R4.parentCompatibilityTargetR4_of_boundary_cases` in `SBA5R4ParentCompat2` proves the parent target from those three Props. It uses the completed canonical family, the accepted boundary reduction and the proved phase normalization. It identifies the normalized parent image with the original overlap point and dispatches by the phase classification.

The exact new terminal is `Poincare4D.SBA5.R4.smoothStage_of_A2certified_and_boundary_cases`, with conclusion `smoothStageTarget`. Its hypotheses, in order, are

1. `Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2`
2. `Poincare4D.SBA5.R4.BoundaryLocalCaseTargetR4`
3. `Poincare4D.SBA5.R4.BoundaryOutsideCaseTargetR4`
4. `Poincare4D.SBA5.R4.BoundaryConeCaseTargetR4`

The parent conditional theorem takes the final three Props and concludes `ParentCompatibilityTargetR4`. The smooth terminal composes this with the accepted certified assembly. No new constant supplies an inhabitant of a case Prop or of the unconditional parent target.

All new official receipts are listed below.

| Module | Receipt | Exit code |
|---|---|---|
| `SBA5R4CompatOnBridge` | `build/SBA5R4CompatOnBridge-001.json` | 0 |
| `SBA5R4CanonicalParams` | `build/SBA5R4CanonicalParams-001.json` | 0 |
| `SBA5R4CanonicalBridge` | `build/SBA5R4CanonicalBridge-001.json` | 0 |
| `SBA5R4PhaseNormal` | `build/SBA5R4PhaseNormal-001.json` | 0 |
| `SBA5R4BoundaryLocal` | `build/SBA5R4BoundaryLocal-001.json` | 0 |
| `SBA5R4BoundaryOutside` | `build/SBA5R4BoundaryOutside-001.json` | 0 |
| `SBA5R4BoundaryCone` | `build/SBA5R4BoundaryCone-001.json` | 0 |
| `SBA5R4BoundaryCases` | `build/SBA5R4BoundaryCases-001.json` | 0 |
| `SBA5R4ParentCompat2` | `build/SBA5R4ParentCompat2-001.json` | 0 |
| `SBA5R4Terminal` | `build/SBA5R4Terminal-001.json` | 0 |
| `SBA5AuditR4b` | `build/SBA5AuditR4b-001.json` | 0 |

Every official build followed a successful byte-identical probe. `VERIFICATION_R4b.json` checks each successful probe's completion time precedes its official receipt's start time. There were zero new official failures. All new modules are at most 118 lines. Maximum official elapsed time was 18.967 seconds and maximum sampled official RSS was 4,812,608 KiB.

The cumulative audit checks 460 owned constants, including 322 theorem declarations. Its full closure contains 83,613 constants and its new-root closure contains 83,317. Both use exactly `propext`, `Quot.sound`, `Classical.choice`. Unknown constants throw. The walk follows declaration types, opaque bodies, inductive constructors and recursor right-hand sides. Owned axiom/unsafe/partial/implemented-by declarations, unsafe/partial closure declarations and nonstandard axioms cause errors. Exact-type checks verify canonical compatibility and both conditional theorem interfaces. The new roots exclude the old weak selected base, the R1 collar and the earlier residual inputs. The audit checks that the unconditional parent and smooth terminal declarations and all three case inhabitants are absent. It also throws if `SBA5R4ParentCompat` appears in the module imports.

The excluded `SBA5R4ParentCompat` source matches the accepted evidence hash. Its three historical failed official receipts are preserved, and its object remains absent. The new work never imports it. Fifteen freeze manifests verify, including the prior accepted statements, sources and inputs. `SOURCE_R4b_FREEZE.sha256` covers the eleven completed new modules. `INPUTS_R4b.json` and its freeze record fourteen current supplier source/object pairs. `REPORT_R4_ACCEPTED_20261114.md` and `HANDOFF_R4b_CHECKPOINT_HISTORY.md` preserve the accepted report and all this turn's per-module checkpoints.

All writes stayed in the allocated scope. The prepared Lean 4.35.0 wrappers were used for every probe and official build. The original `poincare_4d_topological` remains incomplete.
