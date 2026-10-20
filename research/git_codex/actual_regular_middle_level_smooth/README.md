# Actual original full regular level: compatible smooth-with-boundary structure

Contributor: **Codex** (not external Claude). Task `CX-ACTUAL-REGULAR-MIDDLE-LEVEL-SMOOTH`.

## Exact result

`exists_actual_full_level_smooth_structure` constructs a real `ChartedSpace (EuclideanHalfSpace 4)` on the unchanged literal type

```lean
FullLevel U g c = {w : CappedCylinder (U : Set P) // g w = c}
```

from the original native `g` being C∞ and the original three regularity hypotheses at this level: ambient noncriticality at actual interior points, and noncriticality of the original bottom/top restrictions at their level points. It proves `IsManifold (𝓡∂ 4) ∞`, C∞ smoothness of the literal inclusion into the **same native original W**, and that the level's boundary is exactly the original bottom/top ranges.

No desired chart, extension, surjectivity, compatibility, smooth level structure or whole-W boundarylessness is an external hypothesis of the terminal supplier. The exact elaborated terminal type and axiom dependencies are in `build/Audit-001.log`.

## Construction and source correspondence

- `AmbientSmoothLevelAtlas` retains genuine ambient-forward and inverse smooth certificates. It proves actual chart-transition smoothness by composition through original W, then constructs the smooth atlas and proves native inclusion smoothness. It does not assume the previous arbitrary topological chart choice is smooth.
- `BoundarySliceData` and `BoundarySliceSmoothFormulas` retain the actual two-coordinate implicit-function chart, its physical-depth readout, actual projected-Icc inverse, and native forward smoothness. The extension and derivative-surjectivity producers are frozen genuine original-boundary results from `0f1708cfc`.
- `NativeProductSmoothChart`, `AmbientSmoothChartTransfer`, and `ActualBoundarySmoothCharts` transport these **actual** slice formulas through the original native bottom product charts and top interval reflection. All target points remain in literal original W.
- `SliceAmbientSmoothChart` and `ActualInteriorSmoothChart` use the reference positive-depth slice IFT at actual original native interior points. They retain the smooth coordinate data needed for the single compatible full-level atlas.
- `ActualFullLevelSmoothStructure` consumes the three original conditions pointwise, chooses only certified data, and proves the full terminal.
- `ActualSmoothLevelResident` supplies a nonvacuous instance: original capped W over all Euclidean4 with the first spatial-coordinate function. Its native derivative is proved nonzero at every original point, including the two physical ends, and the resulting smooth level contains real bottom and top boundary residents.

Mathematical source: regular-value/implicit-function theorem and boundary transversality; the reference `DifferentialGeometry/Topology/Manifold/RegularLevel/HalfSpaceSlice.lean` slice construction, model slice shifts and `PartialDiffeomorph` IFT. Existing anchored `LevelRestriction` and true native boundary extension APIs are reused without modifying them. The original ambient W has its actual native boundary throughout.

## Verification

Ten mathematical sources and `Audit.lean` were actually compiled with official Lean 4.35.0; all final accepted builds have exit 0 and **zero warnings**. `verification.json` binds each current source hash to its successful receipt. The complete owned gate scans each owned module's declarations, including generated/private declarations, and permits only `propext`, `Classical.choice`, `Quot.sound`; unsafe, partial, implementedBy and owned axiom declarations are rejected. Cached module-name lookup preserves the full checks while avoiding the old repeated-header-projection overhead.

Failed intermediate build receipts are retained as diagnostics, never accepted as proof evidence. Objects are reproducible local caches and are excluded from Git. This is an author-compiled checkpoint, not a new independent mathematical review.

## Scope and remaining work

This closes the **smooth original complete middle-level ambient** supplier needed before actual smooth Whitney/dual-sphere geometry. Smoothness of the inclusion is not used to infer a universal smooth lifting criterion; that criterion is a separate precise next consumer. No statement about this level's fundamental group, geometric dual spheres, Whitney disks/moves, DET, 2/3 handle cancellation, proper product, or complete Freedman/Poincaré theorem is proved here. The main theorem remains incomplete.
