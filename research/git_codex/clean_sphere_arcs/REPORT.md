# CX-CODEX3-CLEAN-SPHERE-ARCS

Author: Codex CLI3 in the existing codex-3 worktree. Coordinator owns commits.
Parent LEAD014 host commit: `4cb7245d9` (coordinator-provided).
Status: **exact assigned clean-sphere-arcs leaf author-proved**, with its actual
same-W consumer. Independent semantic review is not claimed.

## Raw target and exact discharged input

Namespace `Poincare4D.CleanSphereArcs`.
All three raw Props were frozen in `source/CleanSphereArcsTarget.lean` and
compiled as Target001 before proof. Their source hash remains unchanged.

`cleanSphereSheetArcsTarget_holds : cleanSphereSheetArcsTarget` proves:
for a Hausdorff ambient V, original continuous injective maps
`f,g : C(SphereTwo,V)`, finite actual `range f ∩ range g`, and distinct specified
`x,y` in that intersection, there exists the **existing**
`Poincare4D.ActualWhitneyCircle.CleanArcPair V` such that:

- both arcs start at x and end at y;
- the entire left trace lies in `range f`, the right in `range g`;
- both arcs are injective, and meet one another only at their shared endpoints;
- every interior arc point avoids the entire original common image.

`SphereTwo` is literally `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
No clean arc, disk, desired embedding, simply-connected ambient, framing or
normal chart is assumed by this raw producer. The ambient universe is `Type u`.
Opposite signs are not needed for this elementary selection result; supplying
the actual algebraic/transverse pair for a Whitney application remains separate.

## Proof and consecutive checkpoints

Checkpoint 1, **ALL34**:

1. `exists_outside_finite_lines` chooses a first coordinate outside finitely many
   vertical line coordinates, then a second outside all forbidden nonvertical
   line heights. Vertical and nonvertical cases are proved explicitly.
2. `exists_clean_elbow` avoids the endpoint line and every line from either
   endpoint to a forbidden point.
3. `planarCleanArcTarget_holds` constructs the literal two-segment `polygonPoint`,
   proves corner continuity, injectivity, exact endpoints and all-time avoidance.
   Its cross-segment proof proves the two noncollinear affine lines meet only at
   the elbow; it does not assume an injective path.
4. `homeomorph_planar_arc` consumes that producer for an actual chart. This is
   the precise next stereographic-sphere edge, not another circle wrapper.

This checkpoint was recorded in `CHECKPOINT001.json`; work immediately continued
to the authorized successor **without review wait**.

Checkpoint 2, **ALL64 cumulative in this new scope**:

1. `sphereFiniteAvoidanceTarget_holds` chooses an actual pole outside all finite
   forbidden source points and both endpoints. Mathlib's genuine stereographic
   homeomorphism of the punctured unit S² and real plane coordinates transport
   the produced polygon back to that same sphere. `sphereTwo_infinite` is proved
   using the actual chart, so pole selection has no hidden nonemptiness premise.
2. `exists_one_sheet_arc` pulls back the actual common image minus `{x,y}` by the
   original injective sphere map. This forbidden source set is proved finite.
   The sphere arc is then composed with the original map, retaining exact point
   values, endpoints and whole-sheet range membership.
3. `cleanSphereSheetArcsTarget_holds` constructs both original image arcs and
   proves their cross-only-at-endpoints condition. Injectivity also excludes x
   and y from each arc interior, yielding avoidance of the full common image.

The count 64 includes the earlier 34, not 64 additional declarations.
`CHECKPOINT002.json` records completion of the exact sphere target and consumer.

## Actual source parametrization and same-W consumer

`clean_cell_sphere_sheet_arcs` accepts the original `CellBoundary 3` source
maps. It uses the known W02 `actualSphereTwoHomeomorph`, with both directions,
and proves equality of the **entire original ranges** after parametrization.
No unrelated sphere model or ambient component is substituted.

`native_clean_sphere_whitney_core` consumes these newly produced arcs in the
previous `actual_component_whitney_circle_core`. Its actual inputs are:
original U/g and three-stratum regularity, original injective sphere maps to
the same literal `FullLevel U g c`, finite actual common image, distinct common
points x/y, and the explicitly named `ActualWorkingComponentSC U g c x`.
`CleanArcPair` has disappeared from the input binder and is now returned.

The conclusion retains the original W02 component environment, a closed embedded
circle in the component of x, and a continuous disk with the whole exact circle
boundary there. The circle still agrees pointwise with the original full-level
map after forgetting component membership. The endpoint equality is eliminated
in Lean before applying the old core, preserving the **literal** component of x
without replacing it by a toy or merely homeomorphic ambient.

Only source sphere coordinates change in the planar/stereographic proof.
The ambient V and the original mapped points do not change. No new Boundaryless
instance on W or dimension-gate antecedent occurs. The actual coordinate fact
`finrank ℝ E3 = 3` is internally proved and is not an external success premise.

## Official compilation and receipts

Official Lean **4.35.0 Release**, arm64; compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
All builds were sequential through `python3 environment/build.py MODULE` from
this scope, with bounded heartbeat/timeout settings. No dependency was rebuilt.

| Check | Final receipt, relative to this scope | Result |
|---|---|---|
| Frozen raw Targets | `build/CleanSphereArcsTarget-001.json` | exit 0 |
| Finite line/elbow selection | `build/PlanarLineAvoidance-002.json` | exit 0 |
| Explicit planar arc | `build/PlanarCleanArc-002.json` | exit 0 |
| Planar exact/chart consumer | `build/PlanarCheckpointConsumer-001.json` | exit 0 |
| First all-owned gate | `build/AuditPlanarCheckpoint-001.json` | exit 0, ALL34 |
| Genuine S² finite avoidance | `build/SphereFiniteAvoidance-002.json` | exit 0 |
| Exact assigned sphere-pair producer | `build/CleanSphereSheetArcs-003.json` | exit 0 |
| Original parametrization + same-W consumer | `build/NativeCleanSphereArcsConsumer-002.json` | exit 0 |
| Exact raw consumer / printed types | `build/RawCleanSphereArcsConsumer-001.json` | exit 0 |
| Final all-owned gate | `build/AuditCleanSphereArcs-001.json` | exit 0, ALL64 |

All final builds have **zero warnings**. Both gates allow only `propext`,
`Classical.choice`, `Quot.sound` transitively and reject owned axiom, unsafe,
partial and implementedBy declarations. All eight mathematical modules are
covered, including private/generated declarations. Checking metaprograms are
infrastructure, not mathematical proof declarations. The final gate log lists
all 64 owned declarations and per-module counts.

`TARGET_FREEZE.json` binds the unchanged raw source to Target001.
`verification.json` binds every final source/snapshot/environment/log/object hash
to its real successful receipt. `DEPENDENCIES.json` pins read-only reused source
and resolved object hashes. The wrapper preserves every failed source snapshot,
log and receipt. Failures involved elementary determinant normalization,
renamed finite-set APIs, a reserved interval notation, and a dependent component
rewrite. They were repaired without weakening the frozen Targets. Previous
LEAD010/014 mathematical sources were preserved unchanged.

## Honest residual scope

The assigned clean-arc input is now discharged **under the exact retained
sphere-map and finite actual intersection hypotheses**. Producing those maps on
one actual common level, proving their injectivity/finite transverse
intersection data from the handle construction, and choosing algebraically
opposite pairs are still W03/placement obligations. This theorem is for
injective sphere maps, not arbitrary self-intersecting immersed sheets.

`ActualWorkingComponentSC` remains an input to the native continuous-disk
consumer. No simple connectivity is inferred from the five-dimensional W.
Local flatness/Whitney boundary germs, generic immersed fillings, actual normal
framing/Whitney-section identification and obstruction correction remain open.
A continuous disk has not been renamed a framed/immersed/embedded disk.
DET, geometric 2/3 cancellation and the same-W proper product remain open.
The generic arc theorem is universe-polymorphic; the actual native consumer
retains the earlier Type-0 W02 scope. The original Poincare theorem is incomplete.

No Git commands, model dispatch, push, coordination-file edits, foreign-worktree
writes, account/API/billing changes, or duplication of root's bottom/top/
modification, reaches_bottom, DS203 or W12 work occurred. Source/evidence writes
are confined to this new scope and the exact-edge addition in `det_lane_plan`.
