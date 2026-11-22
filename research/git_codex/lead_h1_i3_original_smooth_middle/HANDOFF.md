# H1 I3 original common tip preparation

Author base `c4fc6d846540b3d4ffb3af7d43d91a5780968065`.
Accepted class bridge `a9bcec9635a64ab9dfcde3e44edfe3481045b4d4`.
Accepted strict lower supplier `17115632a187ffd84cb8ba3bd7f6dad2c505321f`.

## Actual tip geometry

The native side reads use `haIb` at the bottom and `haIt` on the
actual open cap at the top. The compact half-box uses a real native base
chart, two inverse coordinate laws, and genuine smoothness of its write
map. At the chosen two feet, the boxes read into disjoint neighborhoods
inside the original strict tail and band.

For a tip box (C) and base vector (v) of norm (C.radius/2), the
single signed coordinate germ is
`(C.center + t • v, (C.depth/2) * Real.smoothTransition (tipSigned first t))`.
The first lower half uses positive signed time and the second lower half
uses negative signed time. Inward depth at the top is one minus the
literal cylinder height. The germ is smooth, regular and injective on
`Ioo (-2) 2`. Both side and interior reads are restrictions of this same
curve. Regularity follows from the native smooth base-coordinate read
whose derivative is (v).

The two-end insertions use coordinate convexity with a continuous mask.
The mask agrees with the untouched read at the seam. The lower
homotopy stays strictly in the old tail and band and stays physically
interior at every non-tip parameter. The upper homotopy stays in the
original side and band. Both retain the two actual endpoints and fix
the entire central interval `[2*ε,1-2*ε]`.

## Exact class and overlap interfaces

`finite_original_common_tip_preparation` applies the accepted controlled
middle theorem and retains its actual feet, whiskers, lower path and
original `ηL`. The paired insertions start at that lower path and the
literal whiskered upper path. Their resulting lower/upper ranges still
intersect exactly at the original feet. The terminal theorem gives
the lower composite in the old set intersected with the band and the
full band composite using the unchanged original `Δ` and the upper
tip homotopy.

`PreparedTipPair` sets the cut at `a=ε/2` and `d=1-ε/2`, with
`0<ε<1/8`. The exact tip reads hold out to endpoint distance `ε`.
Use the compact overlap at endpoint distance in `[ε/2,3*ε/4]`;
it is inside the open smooth read `(0,ε)`.
`PreparedTipPair.middle_replacement` invokes the actual finite
graph-neighborhood bridge at this cut. For an actual later replacement,
`PreparedTipPair.protected_middle_replacement` consumes equality on
the compact overlaps as well and preserves both exact tip reads out
to distance `3*ε/4`.

## Reference-supplier adaptation

`open_diagonal_for_middle_window` constructs the open diagonal relation
by projecting the closed set of bad triples along the compact path
parameter. The actual `exists_smooth_loop_approx` and
`exists_embedded_slices` are applied with this relation in
`H1I3ApproximationWindow`. The resulting sample reads satisfy the
exact parameter-dependent graph tests for the prepared window.

`embedded_five_dimensional_loop_read` makes the auxiliary construction
on a supplied boundaryless five-manifold. The six-dimensional model
has `Prod.snd` as a regular scalar function. The lifted family is
`(g θ,0)`, the protected parameter sets are multiplied by the full
slice-parameter line, and the embedded slice descends by the first
projection with nonzero derivative and injectivity modulo period.
Protected reads and graph tests are preserved.

## Remaining application

The actual smooth regular embedded middle still needs a boundaryless
five-dimensional realization of the physical interior together with the
protected periodic auxiliary curve for the prepared path and a return
portion. In particular the approximation adapters take the periodic
reads and their protected open and closed sets as hypotheses.
The resulting actual middle read, smooth full circle, and admitted
collar remain open.

## Source and receipt provenance

The accepted strict-lower and controlled-middle sources, snapshots and
receipts were checked against their integration copies. The two
reference objects match their successful source-bound receipts.
Their exact object names enter the scoped path through local links,
with no dependency rebuild. The 26 scoped roots contain 41,367 relative
artifact names. All 10 overlaps are byte-identical. [Supplier pins](environment/supplier_pins.json)

[Native side coordinates](source/H1I3NativeSideDepth.lean)
[Compact native tip boxes](source/H1I3NativeTipBox.lean)
[Regular signed germ](source/H1I3CommonTipGerm.lean)
[Common prepared tip pair and open smooth overlap](source/H1I3PreparedTipPair.lean)
[Original classes and protected replacement](source/H1I3OriginalTipClasses.lean)
[Reference window adaptation](source/H1I3ApproximationWindow.lean)
[5D-to-6D auxiliary slice](source/H1I3AuxiliarySlice.lean)

## Audit and build evidence

The audit checks the expanded terminal type, the exact actual-path
replacement type and the signed depth equation. It checks the
pinned module owners and proof arcs for the native boxes, both
insertions, original relative class compositions, and reference
approximation adapters. Its full kernel walks from eight results
visit 57,574 declarations. The only axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The six stock `Init` runtime
implementations are outside that closure.
[Audit source](source/H1I3OriginalSmoothMiddleAudit.lean)
[Official audit log](build/H1I3OriginalSmoothMiddleAudit-001.log)

All 11 official builds exited 0 on their first attempt. The measured
limits were 240 seconds, 8 GiB and 8 million heartbeats with pinned
Lean 4.35.0. No guard fired. Earlier probes are retained, including
the exploratory import check that used a nonexistent instance name
and elaboration fixes around the native coordinate and tangent reads.
The insertion module has an unused-tactic lint warning.

| Module | Passing probe | Official receipt | Exit |
| --- | --- | --- | ---: |
| H1I3NativeSideDepth | 002 | [001](build/H1I3NativeSideDepth-001.json) | 0 |
| H1I3NativeTipBox | 002 | [001](build/H1I3NativeTipBox-001.json) | 0 |
| H1I3CommonTipGerm | 004 | [001](build/H1I3CommonTipGerm-001.json) | 0 |
| H1I3TipInsertion | 002 | [001](build/H1I3TipInsertion-001.json) | 0 |
| H1I3PairedTipInsertion | 002 | [001](build/H1I3PairedTipInsertion-001.json) | 0 |
| H1I3PreparedTipPair | 001 | [001](build/H1I3PreparedTipPair-001.json) | 0 |
| H1I3OriginalTipClasses | 001 | [001](build/H1I3OriginalTipClasses-001.json) | 0 |
| H1I3ApproximationWindow | 001 | [001](build/H1I3ApproximationWindow-001.json) | 0 |
| H1I3AuxiliaryModel | 001 | [001](build/H1I3AuxiliaryModel-001.json) | 0 |
| H1I3AuxiliarySlice | 001 | [001](build/H1I3AuxiliarySlice-001.json) | 0 |
| H1I3OriginalSmoothMiddleAudit | 001 | [001](build/H1I3OriginalSmoothMiddleAudit-001.json) | 0 |
