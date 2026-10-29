# Bounded independent review: generic native LocalFamily orientation

**Verdict: PASS_WITH_SCOPE. No material mathematical or semantic defect found.** This accepts the generic physical-to-native transport and resulting `ManifoldOrientation` on the literal `lChartedSpace h`/`lIsManifold h`, with `PositivePhysicalChanges map` retained as an explicit input. It does not supply that input for the actual original incoming family.

Root proof: `5035bb1355741a43b89b86e7beccd7458bdec5ae`. Analytic supplier: `1c71f6c7ea7b425c9a64ccd6267ca4b170a1f9f9`. Raw freeze: `360752c3dc209f766b9ded50829755a67b4d23c1`. Contract: `integration/coord/lead/tasks/RV-LOCAL-FAMILY-NATIVE-ORIENTATION/TASK.md` at `acc1829fc`.

The reviewer did not author these reviewed root or analytic proofs. The review explicitly excludes independent acceptance of the reviewer's separate CP3 block-positivity source. No mathematical, environment, object or library source is written or rebuilt; only this report directory is changed.

## Exact generic inputs and outputs

The frozen `PositivePhysicalChanges map` quantifies over the **same** family maps and sources: for each ordered chart pair it supplies a total physical function `τ`, smooth on the actual `overlapDom`, the actual equal-chart-value coordinate equation, and positive real determinant of its full derivative on that overlap. The final native and orientation targets retain this premise. No original `T/hT/w` result, unrelated atlas, success orientation field or new normal frame is substituted.

`LocalFamilyNativeOrientationMain` actually supplies the pointwise analytic theorem from the proved analytic package, then applies the reviewed native transport and orientation constructors. The final constructors do not assume their analytic or native conclusions as hidden successful inputs. No connectedness or nonempty-manifold premise is added.

## Exact exp/A/physical/A-inverse/log transport

The analytic proof computes the derivative of the actual `expMap` and `logMap` through the existing `euclideanProduct` splitting. `axisScale c` conjugates a first-axis scalar map and a three-dimensional identity. `axisScale_det` uses determinant conjugation and the actual product determinant, obtaining exactly `c` without an orientation assumption on the splitting.

`expMap_hasFDerivAt` gives first-axis scale `exp(x₀)`, hence positive determinant everywhere. `logMap_hasFDerivAt` uses the explicit hypothesis `y₀ > 0`, giving first-axis scale `1/y₀` and positive determinant at that point. The other coordinates are retained exactly.

For `A = ambientEquiv`, `ambientConjugate D = A ∘ D ∘ A⁻¹` has determinant `det D` by `LinearMap.det_conj`; no sign hypothesis on `A` is assumed. The actual chain rule is applied to

`expMap ∘ A ∘ τ ∘ A⁻¹ ∘ logMap`

at the exact physical point `A⁻¹(logMap y)`. Its determinant is the product of the positive exponential scale, the given physical determinant, and the positive logarithmic scale. The source and destination evaluation points in `HalfModelPositiveMain.lean:31–54` agree with this ordered composition. This is ordinary real differentiation of the actual coordinate functions, not orientation inferred from smoothness or invertibility.

## Native tangent trivialization and genuine overlap germ

`NativeTangentCoordinateCore.lean:16–39` identifies the **actual** `tangentChartEquiv` with `tangentBundleCore.coordChange (achart x) (achart p) x`. It transports `hx` through the actual `TangentBundle.trivializationAt_baseSet` equality, applies `continuousLinearMapAt_trivializationAt_eq_core`, and compares the native trivialization's linear-equivalence value on every vector. The inspected native `Orientation` definition and Mathlib tangent-core definition confirm the chart order: coordinates from the preferred chart at `x` to the chart anchored at `p`.

Consequently its determinant is exactly that of

`fderivWithin ((extChartAt p) ∘ (extChartAt x).symm) (range (𝓡∂ 4)) ((extChartAt x) x)`.

`LocalFamilyNativePositiveCore` uses `i = (h.cover x).choose` and `j = (h.cover p).choose`; these are definitionally the preferred charts chosen by the literal `lChartedSpace h`. The equations identifying `lHalfChart h i/j` with those `chartAt` values are `rfl`. A different chart family is not selected.

The actual trivialization-base membership puts `x` in the chart anchored at `p`. Continuity of the extended inverse chart gives a neighborhood of the preferred coordinate point whose inverse remains in that chart source. The actual extended target is also a neighborhood **within the model range**. Together with model-range membership, these facts supply the source of the real chart overlap for every point in the resulting within-neighborhood.

The existing `lTransition_eq` is then applied pointwise on that overlap using the supplied actual coordinate equation. It gives both the exact exp/A/τ/A-inverse/log formula and membership of the corresponding physical point in the actual `overlapDom`. It also proves **strict `y₀ > 0`** for the actual preferred coordinate value, from the actual exponential half-space chart.

Positive physical determinant supplies point differentiability: if `τ` were not differentiable there, its defined full derivative would be zero, whose real determinant in the nonzero four-dimensional ambient space is zero. This contradicts strict positivity. Thus the pointwise analytic theorem's differentiability hypothesis is supplied; global smoothness of `τ` outside the overlap is unnecessary.

The native chart composite `F` and the explicit analytic composite `G` agree as germs in `𝓝[range (𝓡∂ 4)] y`. `Filter.EventuallyEq.fderivWithin_eq_of_mem` applies using the actual model-range membership. Only after strict `y₀ > 0` is established does the proof construct an open positive-half-space neighborhood inside `range (𝓡∂ 4)` and use `fderivWithin_of_mem_nhds`. This identifies the native within derivative with the full derivative of `G` at an interior model point. There is no unsupported within/full conversion at the model boundary.

## The actual orientation section law

`LocalFamilyOrientationCore` chooses the standard `Fin 4` orientation of `E4`. `Orientation.map_eq_iff_det_pos` and the proved native determinants show that every actual native tangent-chart map preserves it. The orientation data `fun _ => o` are justified by this transition compatibility; no global tangent frame is introduced.

The constructor proves the precise library `ManifoldOrientation.locally_constant` field: for arbitrary anchor `p` and point `x` in its native base, it chooses that same open base set as `U`. At every `y ∈ U`, both transported orientations equal `o`, so they equal the transported orientation at `x`. The dimension field is the literal four-dimensional model. The inspected native structure definition matches exactly this transported local-constancy statement.

## Final source-bound evidence

After explicit final readiness, read-only validation passed for all **ten** final modules (six root, four analytic). Their sources match the two fixed proof commits, and the root target source matches raw freeze `360752c3d`. Current source and pre/post source hashes, exact snapshots, logs, current objects, current/archived environments and wrappers match the accepted receipts; all ten have exit zero and no warnings/errors/sorryAx, timeout or watchdog failure. The twelve direct non-library import bindings resolve to their checked effective objects. The immediate existing `LocalAtlas` source/snapshot/log/object binding also passes; the inspected native tangent/orientation definitions are the existing 4.35 library providers.

The final root `AuditLocalFamilyNativeOrientation-003` checks all ten owned modules including private/generated declarations, allows only `propext`, `Classical.choice`, `Quot.sound`, and forbids new axiom/unsafe/partial/implementedBy declarations. It traverses the actual native/orientation producer closures, fails on missing or unsafe constants, checks all 45 required supplier edges, rejects the retired wholesale chart alias, and verifies three exact literal producer types. Result: **ALL32/private0/generated8/closure38176/std3**. Provider order and inherited aliases are preserved, and root modules are not shadowed. The author's final VERIFICATION agrees with the independently checked ten records and gate.

Earlier gate attempts remain preserved and are not accepted as final evidence: the actual native base-set transport was made explicit for the required edge; a subsequent audit qualification was corrected to `Bundle.Trivialization.continuousLinearMapAt_apply_of_mem`. The final gate checks existence and actual closure membership of every required name. No required criterion was dropped. These bookkeeping failures leave no mathematical defect in the final source.

## Explicit boundary

This acceptance is **generic native transport conditional on the actual `PositivePhysicalChanges map` input**. That full physical-overlap input for the actual original incoming family remains unsupplied by these reviewed modules. The author's separate block proof is not independently accepted here. No original orientation, prescribed whole Whitney frame, signed canonical handle identification, DET, infinite Casson/shrinking, marked cancellation, SAME-W product or full Poincare theorem is inferred. This is a bounded semantic delta, not a full-chain review.
