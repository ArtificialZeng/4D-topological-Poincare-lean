# HA2b construction — final implementation

Exact frozen target: `Poincare4D.H1.Handle.handleGlueTarget U` from
`H1HandleTargetR2`. `handleGlueTarget_holds` (module `HGMain`) is in the same
`Poincare4D.H1.Handle` namespace. HA2a (`modelRetractTarget`) is kept
as the hypothesis required by that target. The quantifier remains over
the original `HandleModel`, with no R2.1 inverse assumption.

## Charts and frontiers

`M.smooth i` gives continuity on the compact `modelRegion`; `M.injOn i`
and the Hausdorff codomain give a closed embedding and the homeomorphism
`hg_traceHomeomorph` of the compact trace onto its chart image.
`M.normal i` identifies old-tail membership. `M.disjoint` identifies
new-tail membership inside a chart without interference from other charts.
`M.isOpen_image i` and the embedding make the restricted open-chart map
open. Positive mu0/mu1 thus gives interior membership.

Zero mu0 is approached from outside X by shrinking the x block. This
argument also works on the closed chart edge. A zero mu1 point has
nonzero z; increasing z strictly decreases mu1 by monotonicity of beta.
This identifies the new frontier on `modelOpen`. Changes of the tail
are confined to the compact set with cutoff argument at most 1000,
strictly inside `modelOpen`. Hence the residual lies in both frontiers,
and the new-frontier identity extends to the entire closed model trace.

## Actual finite closed pasting

The global domain is `T := trace .attach X M.tail`. The index type is
`Option (Fin j)`. `hg_patches M none` is the preimage in T of
`T \ union_i (M.chart i '' modelOpen ...)`; `hg_patches M (some i)`
is the preimage in T of `M.chart i '' modelTrace ...`.
`hg_patches_closed` proves closedness, and `hg_patches_cover` proves
that these finitely many sets cover T.

For each model homotopy H, its stay-in-trace field turns it into a
continuous map with codomain the trace subtype. Conjugation with
`hg_traceHomeomorph` and its continuous inverse produces the chart map.
The residual map is the identity. Distinct chart pieces are disjoint
by `M.disjoint`. On an intersection with the residual, the point is
in the corresponding old/new frontier and so is fixed by HA2a.

At a thin edge point, one norm equals 40. The cutoff argument is at
least 1600, so beta = 0; trace inequalities force mu0 = mu1 = 0.
Thus both model fixed-point laws apply exactly at the seam. There is
no limit estimate or smooth-inverse assumption hidden in the pasting.
`hg_closedPaste` proves continuity using preimages of closed sets and
finite closed unions; `hg_paste_homotopies` applies it to time products.
`hg_stratRetract_of_closed_patches` checks every `StratRetract` law.
Its local record fields are `homotopy`, `initial`, `stays`, `ends`,
`fixes`, `bottom`, `top`. `M.face` and `M.off_face` convert model-face
preservation into preservation of each physical side; bottom and top
are disjoint by their literal cylinder heights.

## Cocores

`hg_cocore_radius_exists` supplies 0 < r <= 1 with
`-r^2 - 1 + 2 beta(2 r^2) = 0`. Strict radial decrease shows that
`modelCocore` is exactly `modelDomain intersect {x=0, norm z<=r}`.
`hg_stack` puts q.2 first and the coordinates of q.1 after it.
`hg_cubeMap` is `(r * min 1 (norm q) / norm (hg_stack q)) smul hg_stack q`.
It is continuous also at zero, injective on the sup-norm closed unit
ball, and surjective onto the Euclidean radius-r ball. Its norm is
`r * min 1 (norm q)` and it preserves the first-coordinate zero face
and nonnegative half-space. `hg_zMap` supplies the exact k=1,2 dimensions.
For half placements the globally defined input clamps q.2 to max q.2 0;
it agrees with q on `cocoreDom`. This makes the entire parametrization
land in `modelOpen`, so chart composition is globally continuous.

`hg_makeCocore` verifies the frozen `CocoreR2` fields: `map`,
`continuous`, `injOn`, `boundary`, `inside`, `in_stratum`, `in_support`.
`hg_makeCocore_set` identifies its set with the chart model cocore.
The same finite pasting then proves `hg_retract_cocore`.

## Assembly and verification

`HGMain` sets `tail := M.tail`, uses the supplied `closed` and `neat`,
and supplies `outside`, `nested`, `core_done`, `cocore`, `retract_core`,
and `retract_cocore` with the proved lemmas. Tail equality is reflexivity.
Each module is at most 400 lines and is compiled with the official
runner. HGAudit checks all owned declarations, generated declarations,
constant closure, allowed axioms, and the exact terminal type.
The original `poincare_4d_topological` remains incomplete.
