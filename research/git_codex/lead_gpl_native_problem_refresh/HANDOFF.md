# Native GPL Problem refresh

Author packet for base `851f66cabecff3d6100d51a89de47c2017725c47`.
The original capture and one-step move are bound to their author receipts and
the sources integrated at `75603e1dbe` and `8519f77121`. The round-15 suppliers
and object bindings are recorded in `environment/ORIGINAL-BINDINGS.json`.

`Poincare4D.GPL.Global.nativeProblemRefresh_holds` takes the original Problem,
a movable incidence in both windows and `ε > 0`. It computes a positive
common chart margin, chooses the actual native one-step move with tolerance
`min ε margin`, and supplies the refreshed Problem on the literal moved map,
together with the native transversality in that same move's inner neighborhood.

- `firstChartMargin_holds` uses the compact image of each original piece and
  its literal source-chart inverse to place that image in its assigned chart.
  The compatible stored metric then gives a positive thickening in each
  assigned chart and one minimum for the finite family.
- `refresh_firstPiece` uses the original source centre and parameter chart
  identified by `S'.source = S.source`. It restricts the parameter open
  to the preimage of the old ambient chart after moving, proves smoothness
  there from the actual time-one chart action, and extends near the literal
  compact parameter image. Each new piece has the same compact set, centre
  and slot.
- `supportedProblemRefresh_holds` retains the original ambient carrier,
  metric, region, fixed set, both compact windows and the first interior
  cover. It reuses the second Window and normal witness. Support invariance
  gives movable admissibility and the old separation and displacement bound
  give the new buffer `P.buffer / 2`. The prepared open is the old prepared
  open intersected with the complement of the compact support. There the
  actual inverse is fixed and the maps have equal native germs, which
  transfers the original intersection determinant.
- `OneCommonMove.refresh` consumes the actual pasted time-one homeomorphism,
  marked native lift and same-source immersion.

`finite_prepared_tiles_c1` also gives one positive radius for a finite family
of prepared compact pair tiles under a jointly smooth marked variation with
one parameter-independent compact support. It uses `uniform_c1_local` on
the genuine chart-read domains and `c1_sheet_stability` on the prepared pair
tiles, giving transverse rank for every actual moved incidence in those
same source charts. The residual is to construct the specific fixed-support
family in the Sard vector parameter, impose this radius before selecting
that vector, and carry the prepared tiles through the finite-cover induction.
The global GPL result and original four-dimensional theorem remain open.

## Verified source-bound build

Official Lean 4.35.0 accepted all five `build/*-001.json` receipts under
the 240 s wall guard, `-M 8192` and 8,000,000 heartbeats. The final audit
checked the three exact target types, proof uses and the safety and axiom
closure for 90 owned declarations (50,388 reached). The only axioms are
`propext`, `Classical.choice` and `Quot.sound`.

Git staging was blocked by the sandbox at the linked worktree's
`index.lock`. The source, objects and receipts are present in the assigned
scope as an uncommitted handoff.
