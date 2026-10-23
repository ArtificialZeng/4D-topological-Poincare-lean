# Actual outside normal cylinder and original seam normalization

Task CX-ACTUAL-OUTSIDE-NORMAL-CYLINDER. Author Codex root. No new geometric success premise.

For every original finite kink count, including zero, `outsideCylinder` identifies the original norm-radius boundary of `FiniteKinkPorts.Outside n` times `(0,1]` with its nonzero-normal complement. The forward map is pointwise the existing `FiniteKinkRetraction.outsideHomotopy` at complementary time. Its inverse leaves the original base unchanged, normalizes the nonzero normal by `normalRadius / norm`, and takes time `norm / normalRadius`. Original carriers, radius, base and homotopy are preserved.

`originalTraceNormalizationTarget_holds` normalizes an actual original trace with nonzero normal, retaining its kink index and full original angular parameter. Applying the original trace contraction recovers the entire original trace. This supplies the mixed local/outside seam input of global mapping-cylinder injectivity. Zero and one endpoint formulas and original port laws are also proved.

## Exact outputs and consumer

Namespace `Poincare4D.ActualOutsideNormalCylinder`:
- `originalOutsideNormalCylinderTarget_holds`; literal raw `actual_original_outside_cylinder`.
- `originalTraceNormalizationTarget_holds`; literal raw `actual_original_trace_normalization`.

Consumer: `actual_kinky_block_mapping_cylinder` on the original finite block and its original quotient relation. Mathematical source: Freedman1982 p.379 kinky block mapping-cylinder presentation; original local bookkeeping supplied by canonical `FiniteKinkPorts` and `FiniteKinkRetraction`. These are elementary norm-coordinate proofs, not controlled reembedding.

## Verification and limits

Five final modules actually compiled on pinned Lean4.35, zero errors/warnings; all35 owned declarations, private0/generated5; two exact raw types; standard-three axioms and owned safety passed. VERIFICATION.json pins source-bound receipts. Failed attempts and snapshots are preserved. Main target frozen in Target001. Supplemental trace target added in Ports, not claimed frozen before the main cylinder construction.

This package alone does not prove the whole block mapping cylinder, piecewise smoothness, multi-stage connecting spines, Freedman4.4/4.5/5.1, infinite Casson standardness, embedded Whitney disks, DET, cancellation or the final theorem. No independent semantic review or full canonical build is claimed.
