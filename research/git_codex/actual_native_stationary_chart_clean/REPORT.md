# Native stationary chart cleaning from complete original fibers

Task CX-ACTUAL-NATIVE-STATIONARY-CHART-CLEAN, integration `5b1a5b677`.
Author Codex `/root/relative_three_stage_next`. Only this scope is modified.

## Proved mathematical interface

`Poincare4D.ActualNativeStationaryChartClean.actual_native_clean_stationary_chart_from_fibers`
is the expanded raw form of `nativeStationaryChartCleanTarget_holds`.
It works in the original native target X, with its given half-space manifold model
JFour. Its D0 and resulting D use literally `(IPlane.prod IPlane)` as source model,
matching the root's actual whole-boundary chart. They are not silently converted
to the self model on FourSpace.

The whole original closed map `f : N → X` is retained. Inputs are the original
source chart a, delta/S into X, actual D0, compact central arc in D0.source,
D0's literal zero and sheet equations, original a/S sheet equation, the slightly
extended central-arc equality, and **all original fibers on the compact arc**.
The exact frozen Lean signature is in source/NativeStationaryCleanTarget.lean.

Outputs: a genuine restricted D with the same forward map as D0, the original
zero formula, a single uniform positive epsilon containing the complete
coordinate box over every t in [-1,1], and

```lean
∀ p ∈ D.source,
  D p ∈ Set.range f ↔
    Complex.normSq (UpperArc.radial p.1) = 1 ∧ p.2.re = 0
```

The neighborhood iff is a conclusion, never an input.

## Proof and provenance

This is the genuine codomain generalization of
research/whitney_boundary_realization/WholeStationaryChartClean.lean:17.
The generic `targetWindow` is implemented field by field, following
research/clean_arc_realization/ActualArcWholeMove.lean:40, now with arbitrary
source/target manifold models, arbitrary regularity and scalar field. It retains
both maps and has source D.source intersect D preimage W and target D.target
intersect W. Smoothness on the smaller sets is inherited, not assumed anew.

D1 is `(targetWindow D0.symm V hV).symm`, with actual coordinate constraints V.
A and W are sets of X. The existing general
`CoreReembedding.StraightArcWholeMove.exists_clean_neighborhood` removes every
remote original sheet using the full fiber hypothesis and closedness of f.
A second targetWindow creates D. Compactness of the actual central axis gives
one uniform epsilon via `IsCompact.exists_cthickening_subset_open`. The final
range equivalence follows from the true original sheet equation and injectivity
of D1 on its source, exactly as in the original geometric argument.

The earlier closed-sheet-localization result a46a97a2 remains valid auxiliary
infrastructure; this proof does not need to promote its relative closedness to
all FourSpace, and never asserts that false promotion.

## Exact remaining producers

This is a conditional geometric consumer, with every original premise retained.
A whole-boundary chart by itself does not yet supply:

1. The required zero equation for **every** z in the chosen global representative,
   and the complete original sheet equation for D0 on the stationary lift.
2. The compatible original source chart a and S, on their actual domains,
   together with every original central fiber; local coordinate equality alone
   must not replace the all-source quantifier.
3. The slightly extended common arc equality on an open J containing [-1,1].
4. For full moving/stationary band assembly: actual band producers and matching
   four-dimensional corner germs, with the moving-sheet formula retained.

These are not hidden assumptions or claimed outputs of the root's bare chart.
No embedded Whitney disk, ambient isotopy, DET, three-stage reembedding,
Casson standardness, or same-W product is proved here.

## Build and audit

Use environment/build.py with NativeStationaryCleanTarget,
NativeStationaryCleanCore, NativeStationaryCleanRaw, AuditNativeStationaryClean.
The official pinned Lean 4.35.0 is used. The current root whole-boundary environment
is inherited and the old coordinate-only development search path appended;
no existing sources or dependency banks are rebuilt. The source product model
and original target model are explicit in the frozen and raw types.
Target-002 was frozen before Core was written. Target-001's harmless unused-binder
warnings are retained; the final target uses underscore-prefixed proposition
binder names, without weakening or changing the proposition.
All-owned gate checks main/raw/target definitional equality, transitive standard
axioms only, no owned mathematical axiom, unsafe/partial/implementedBy substitution,
and includes generated/private declarations. See VERIFICATION.json and receipts.
