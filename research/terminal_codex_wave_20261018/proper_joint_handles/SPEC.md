# Same-W simultaneous three-stratum separation

## Read producer and consumer contracts

- `ProperMorseSlabCrossing.exists_actual_three_stratum_handles` in `research/parallel_codex/proper_morse_slab_crossing/ActualThreeStrataHandles.lean` supplies the original same U/W/g/f₀/f₁/ℓ/D/K/R/S witness, genuine noncritical boundary neighborhood, product-form neighborhoods and common regularity. Its terminal currently returns separate `HasSlabHandles`, `BottomMorseHalves`, `TopMorseHalves`.
- `bottom_morse_halves` and `top_morse_halves` produce the complete finite end critical sets and actual native charts. `exists_bottom_half_handle`/`exists_top_half_handle` choose positive uniform thickness across each complete closed base disk, retaining membership in the supplied open neighborhood.
- `ProperMorseHandleCharts.exists_finite_disjoint_handle_charts` produces native charts at a finite interior critical set in an arbitrary genuine open neighborhood. This is the exact shrinking producer to consume.
- `ProperMorseHandleAttachment.closedHandle_lower_iff` and `handleAdjunctionHomeomorph` consume these actual charts. The latter gives an adjunction homeomorphism to the actual lower sublevel union complete handle, not to the entire higher sublevel. `bent_value`/`bent_lower_iff` supply the whole end attaching-face equations.

## Exact new producer

Construct three finite families on a fixed actual slab `[a,b]` of the unchanged W and g. Retain native charts, whole closed embeddings, strict band control, the interior lower-preimage equation, and both end product and bent normal-form/lower-preimage equations with zero-time end control. Prove all six kinds of disjointness, including every interior versus every bottom/top box. End boxes lie in the supplied genuine noncritical boundary neighborhood. Interior charts remain native interior charts.

Choose new end thicknesses inside the intersection of the existing product-form neighborhood and the genuine noncritical boundary neighborhood. Their finite union is compact/closed and contains no ambient critical point. Shrink the interior native charts inside its open complement intersected with the strict original g band. Distinct critical points are separated by the already-proved finite T2 separation producer. No separated family or desired crossing map is an input.

Add a terminal theorem by reusing the entire existing actual controlled witness and appending the new joint certificate for every original adjacent pair; do not change any of the five StepControl conclusions, end retractions, smoothing assumption, g or exhaustion.

## Nonvacuity and limits

The three index sets are exactly all native critical points in the closed slab, not user-selected subsets or empty substitutes. No absence of interior critical points is assumed: only the actual boundary neighborhood is noncritical. Equal critical values are allowed. All index extremes are retained through native StandardHandle. Empty strata are allowed, but not required. The new hypotheses are already output by the existing actual controlled-Morse witness. Compatible puncture smoothing remains explicit. Full slab crossing, handle cancellation, Freedman product/DET and the original Poincare formalization remain outside this deliverable.

## Implemented declarations and consumer

`Poincare4D.ProperJointHandles.exists_joint_family` is the substantive joint producer. `JointFamily` retains `BottomFamily`, `TopFamily` and `InteriorFamily`; the latter avoids the entire `endRegion` already at the native chart-target level. `interior_disjoint_bottom` and `interior_disjoint_top` expose the cross-stratum separation. `uniform_scale` gives one positive bound for both end thickness families and the interior handle heights/radii, including empty strata. `interiorAdjunction` actually invokes the existing `handleAdjunctionHomeomorph` on the reselected interior chart.

`exists_actual_joint_slab_handles` consumes `ProperMorseSlabCrossing.exists_actual_three_stratum_handles` and returns its entire tuple verbatim, appending `HasJointSlabHandles` for the same U/W/g/f₀/f₁/ℓ and one genuine noncritical boundary neighborhood. The old separate handle certificates are retained, while the new certificate explicitly contains its own jointly separated chart choices.

The canonical conditional endpoint inspected is `Poincare4D.nonempty_homeomorph_sphere_of_euclidean_puncture` in `stable435/formal/Poincare4D/Endpoints.lean`. The actual same-W package is `ActualProductConsumer.exists_actual_W_package` in `research/parallel_codex/proper_recognition/round4/ActualWPackage.lean`. Neither claims a full slab crossing from the local adjunction. This task does not close those downstream recognition/product premises.
