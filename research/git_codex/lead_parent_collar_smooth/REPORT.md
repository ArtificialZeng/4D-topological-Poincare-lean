# LEAD-CX-PCOLL-SMOOTH — final report

All three requested frozen targets are proved, officially compiled with Lean 4.35.0, and included in the final throwing audit. No extra junction hypothesis is used. The original `poincare_4d_topological` remains INCOMPLETE.

## Exact results

All theorem names below are in `Poincare4D.ParentCollarLead`.

| Item | Exact theorem | Official final receipt | Exit |
|---|---|---|---|
| 1 | `pcollCornerSmoothTarget_holds : pcollCornerSmoothTarget` | `build/PCSSmooth-002.json` | 0 |
| 2 | `pcollA3OutsideTarget_holds : pcollA3OutsideTarget` | `build/PCSOutside-002.json` | 0 |
| 3 | `pcollParentHalfTargetR2_holds : pcollParentHalfTargetR2` | `build/PCSPlug-002.json` | 0 |
| Audit | `PCSAudit` | `build/PCSAudit-008.json` | 0 |

1. `PCSSmoothRegularity` proves smoothness of the admissible profile composed with the norm, including the locally constant case at zero; positivity and smoothness of regularized depth; forward corner-coordinate smoothness; and smoothness of the fixed-depth corner inverse. `PCSSmoothImplicit` proves smooth dependence of a continuous scalar fixed point by Mathlib's implicit function theorem. The accepted contraction bound makes its scalar partial derivative invertible. `PCSSmooth` applies this to the accepted `rStar`/`cornerQ` inverse. The accepted slab homeomorphism proves openness of the regularity-region image. This includes positive depth and the annulus across depth zero, exactly as frozen.
2. `PCSOutside` uses the accepted invertibility of the derivative of `gamma`, the inverse function theorem, and an explicit triangular local left inverse for the depth/base/normal-angle map. `PCSInverse` packages the open-set and pointwise inverse function theorem for the required source and target spaces. `SBaseBlockChartsFamily` is imported as requested.
3. `PCSPlugTopology` proves that an open block patch avoiding every attaching torus and its outer mark remains open in the finite stage. `PCSPlugParams` constructs the exact parent-piece half-space parametrization. `PCSPlug` combines these with the given `ParentCollarR2.emb`, `off_tubes`, `off_outer`, and `trace` fields to construct the chart with exactly the frozen source and readout. The plug requires a given `ParentCollarR2`, as its frozen type specifies; it does not prove the existence of these collars.

## Verification and build history

Only `python3 environment/build.py <Module>` was used for official Lean compilation. The auxiliary API-name probe used `python3 dev/probe/run.py dev/probe/PCSChecks.lean`; its failed name lookups are diagnostic only. Official snapshots, logs, receipts, source/object hashes and watchdog data are in `build/`. `VERIFICATION.json` records the final fresh source/object checks.

| Module | Official attempt exit codes |
|---|---|
| `PCSSmoothRegularity` | 1, 1, 0 |
| `PCSSmoothImplicit` | 1, 1, 0 |
| `PCSInverse` | 1, 0 |
| `PCSSmooth` | 1, 0 |
| `PCSOutside` | 1, 0 |
| `PCSPlugTopology` | 1, 0 |
| `PCSPlugParams` | 1, 1, 0 |
| `PCSPlug` | 1, 0 |
| `PCSAudit` | 1, 1, 0, 0, 0, 0, 0, 0 |

No module had three failed attempts. The first topology attempt exhausted the heartbeat limit while inferring a dependent count function; explicitly supplying that function resolved it. The first parametrization attempt preceded an unbuilt import; that unnecessary dependency was removed. Other failed attempts were elaboration or elementary proof corrections. Successful proof sources were preserved after compilation. Residual compiler warnings concern a redundant `ext` pattern and a deprecated set-membership lemma name.

The final throwing audit checks all 59 declarations owned by the eight proof modules, including generated declarations, and traverses 81,580 constants through types, bodies, constructors and recursor rules. It rejects unknown constants, owned axioms, unsafe/partial owned or closure declarations, owned compiler replacements, and any nonstandard axiom. The union of axioms is exactly `propext`, `Classical.choice`, `Quot.sound`. It checks each of the three theorem types syntactically against its frozen target and verifies the two frozen statement files against `FROZEN_INPUTS.sha256`. All checks passed. Independent review was not performed in this run.

## Scope and remaining work

This package does not prove `pcollA2TargetR2`, does not produce `ParentCollarR2`, and does not prove `pcollA3JunctionTargetR2`. Those remain outside the claims of this package. The R2 plug needs no extra junction hypothesis beyond the fields of its already-given collar. No completion of the original Poincare theorem is claimed.

All writes were confined to this scope. No Git state-changing commands, network, installs, configuration/toolchain changes, or sub-agents were used. Operational exception: some initial authority/source read batches exceeded the requested output cap; later read and log output was tightened. Frozen input files and other workers' sources were not edited.
