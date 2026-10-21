# Actual lowering model-radii preparation — AUTHOR PASS

The exact original native setting is retained. This checkpoint derives the scalar derivative-one germ, chooses genuine positive model radii, proves the exact two raw model constness identities on their whole closed balls, transfers cutoff invariance after the finite shrink, and invokes DS172 to produce an actual shrunk strip and relative flow with unchanged physical-end fields.

| Status | Exact theorem in `Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering` | File line |
|---|---|---:|
| PASS | `eventually_deriv_eq_one_of_translation` | `source/NativeLoweringModelRadii.lean:31` |
| PASS | `exists_native_lowering_model_radii` | `source/NativeLoweringModelRadii.lean:87` |
| PASS | `native_cutoff_invariant_of_shrink` | `source/NativeLoweringModelRadii.lean:181` |
| PASS | `exists_native_lowering_prepared_shrink` | `source/NativeLoweringModelRadii.lean:241` |

Official Lean 4.35.0 main008 passes. The sole checkpoint gate AuditLoweringModels001 audits all eight owned declarations, including private/compiler-generated declarations, against `propext`, `Classical.choice`, and `Quot.sound`; unsafe/partial/implementedBy/owned axiom declarations are excluded. Frozen CP1/M0 and DS172 supplier receipts are reused without rebuilding.

All main attempt logs and available failing-source snapshots are preserved. The final main has one unused existential flow-binder warning; the flow is actually supplied by DS172. No lint-only build was run.

The rescaled strip, positive-time reparametrization, and old-to-shrunk basin comparison belong to separate suppliers. This checkpoint does not yet conclude the new lowered strip/flow/good pair, isolation, cancellation, product, DET, Poincaré, or the original Freedman theorem. Independent semantic review and human expert review: **NOT_REVIEWED**. Original Freedman: **NOT_COMPLETE**.
