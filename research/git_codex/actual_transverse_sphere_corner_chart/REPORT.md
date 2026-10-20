# Actual simultaneous ambient chart at a transverse sphere meeting

Frozen mathematical result: two author-compiled math modules, official Lean 4.35.0, and all-owned standard-three audit PASS (53 declarations, including generated declarations). No old source, core, Git/index, or reference object bank was edited or rebuilt.

## Exact geometry produced

Namespace: `Poincare4D.ActualTransverseSphereCornerChart`.

The actual input is two genuine full normal product tube diffeomorphisms in the SAME four-dimensional manifold with its original halfspace model:

```lean
O Q : Opens X
T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O
S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q
a : NormalBall r
b : NormalBall s
u v : CellBoundary 3
h : normalSlice O T a u = normalSlice Q S b v
ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h
```

With `[IsManifold (𝓡∂ 4) ∞ X]`, the terminal theorem is:

```lean
exists_actual_corner_chart O T Q S a b u v h ht :
  Nonempty (ActualCornerChart O T Q S a b (normalSlice O T a u))
```

`ActualCornerChart` contains a produced `OpenPartialHomeomorph X (E2×E2)` `C`, with all of:

* The actual meeting `p` belongs to `C.source`; native `(𝓡∂ 4).IsInteriorPoint p` is proved.
* `C.source ⊆ O ∩ Q`. Both source and target are true open sets by the structure type.
* On the WHOLE source, the coordinate formula is exactly
  `C x = (ambientNormal O T x - a.val, ambientNormal Q S x - b.val)`.
* `C p = 0`, so zero belongs to the actual open target by `C.map_source`.
* `ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,E2×E2) ∞ C C.source` and
  `ContMDiffOn 𝓘(ℝ,E2×E2) (𝓡∂ 4) ∞ C.symm C.target`.
* For every `x ∈ C.source`, `(C x).1 = 0` iff `x ∈ range (normalSlice O T a)`.
* For every `x ∈ C.source`, `(C x).2 = 0` iff `x ∈ range (normalSlice Q S b)`.

These are exact ambient vanishing-coordinate locus equivalences, not just tangent equivalences, local injectivity of parameter pairs, or an assumed chart certificate. The two coordinate planes are respectively `{0}×E2` and `E2×{0}` in the actual chart target.

## Actual original-sphere consumer

`exists_actual_band_corner_chart` in the second module takes the existing original index-two `D₂` and index-three `D₃`, their exact asymmetric source heights in the actual regular band, the SAME existing smooth band transport family `B`, target `t`, an actual normal parameter `a′`, and a true meeting with existing `MeetTransverseAt`:

```lean
actualBandParallelBeltSphere D₂ h₂ B t ht a′ u =
  bandAttachingSphere D₃ h₃ B t ht v
```

It internally constructs the two actual normal tube diffeomorphisms using `bandBeltTube` and `bandAttachingTube`. The second slice parameter is actual normal zero. Its identification with the ORIGINAL attaching sphere uses `bandAttachingTube_zero_section`, not a new caller premise. The produced record retains the actual tube opens, both tube diffeomorphisms, and parameters, and the theorem additionally returns the literal equivalences

```lean
(C.chart x).1 = 0 ↔
  x ∈ range (actualBandParallelBeltSphere D₂ h₂ B t ht a′)
(C.chart x).2 = 0 ↔
  x ∈ range (bandAttachingSphere D₃ h₃ B t ht)
```

on the whole true chart source. The conclusion uses the canonical `bandLevelChartedSpace` and actual `actualFullLevel_isManifold` for that SAME level. The actual incoming/outgoing source levels, source atlas identities, and original `D₂,D₃,B` are retained. The result keeps `P` smooth and `g` native smooth, a genuine `RegularBand` and `SmoothTransportFamily` explicit. It does not construct a regular band across a critical point. Existing `exists_actual_band_transverse_belt_slice` supplies the required actual normal parameter and transversality for each actual meeting when its own hypotheses hold; this scope does not repeat Sard or finite-intersection proofs.

## Why the halfspace boundary issue is discharged

`wholeTube_isInteriorPoint` has NO boundaryless ambient assumption. It applies Mathlib's `MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv` to the literal whole tube map. The actual derivative is `wholeTubeDerivativeAt O T w`, an existing actual continuous linear equivalence, and the actual source `NormalProductModel` is boundaryless. Hence the meeting in `X` is native interior.

The IFT itself is applied on this actual boundaryless normal product, not directly on the halfspace ambient. Its actual normal-product chart has an open Euclidean target. The resulting true local inverse is then composed with the actual original tube homeomorphism to return to `X`.

No chosen chart, boundaryless `X`, desired inverse, determinant/rank, second normal projection differential, or straightening certificate is a terminal input.

## Differential and inverse-function proof path

`ambientNormal` is the actual normal coordinate on `O`, extended by zero only to provide an ambient function. It is used geometrically only on `O`; smoothness is proved at every actual point of `O`. Its exact value-level fiber identity throughout `O` gives the original complete slice range.

`ambientNormal_derivative_eq_zero_iff` uses the actual chain rule with the SAME `wholeTubeDerivativeAt` and proves the differential vanishes exactly when the inverse tube tangent vector has zero first coordinate. `ambientNormal_ker_eq_slice_range` identifies the actual kernel with the actual slice derivative range, not an abstract replacement subspace.

`paired_normal_linear_injective` uses the existing equality-certified `MeetTransverseAt`; the true meeting equality transports the second actual tangent fiber. The two normal kernels are disjoint. Finite-dimensionality on the actual source product then gives surjectivity, and `pairedNormal_derivative_invertible` constructs the actual differential isomorphism.

`exists_smooth_ift_chart` is a genuine normed IFT producer on an OPEN smoothness set. It shrinks to an actual open neighborhood where the true derivative remains invertible, using its continuity and openness of the invertible continuous-linear-map set. It constructs the local homeomorphism from the IFT and proves the inverse smooth at EVERY point of its actual target. This avoids the false inference that a `C∞`-at-one-point hypothesis alone supplies one common `C∞` neighborhood.

`exists_normal_product_ift_chart` transfers that construction through the actual boundaryless product chart. `exists_actual_corner_chart` transfers it through the actual whole tube to the original `X` and proves the exact paired-normal formula and both exact plane loci.

## Bounded duplicate check

Read only the directly relevant modules in `transverse_sphere_intersections`, `normal_tube_parallel_transversality`, actual original normal tubes, and the directly used actual band tube consumers. Existing `TransverseLocalMeetings`/`SmoothLocalInjectivity` give an IFT for the parameter-pair difference and local uniqueness; they do not construct an ambient simultaneous chart. DS089 supplies paired tangent-derivative equivalence; DS091 supplies the true projection/complement linear equivalence. Existing actual normal-coordinate chain rules do not contain this ambient straightening result. No DS100 endpoint velocity independence was re-proved.

A generic `ContinuousNormalFrame f` by itself is not a full second smooth tube in the API. The generic theorem honestly takes two actual full tubes. The original-D/B consumer supplies the second tube internally from the existing genuine original attaching-tube producer.

## Build and audit receipts

Only own changed/new sources were compiled; no unchanged reference module was rebuilt.

| Source | Final receipt | Exit | Source stable |
| --- | --- | --- | --- |
| `ActualPairedNormalProjection.lean` | `build/ActualPairedNormalProjection-011.json` | 0 | true |
| `ActualTransverseCornerChart.lean` | `build/ActualTransverseCornerChart-011.json` | 0 | true |
| `Audit.lean` | `build/Audit-001.json` | 0 | true |

`Audit.lean` enumerates EVERY constant owned by both actual module IDs, including generated/private declarations and any generated declarations whose namespace is imported. It checks axiom closure against exactly `propext`, `Classical.choice`, `Quot.sound`, and rejects owned axioms, `unsafe`, `partial`, and `implementedBy`. The result is `ActualPairedNormalProjection = 15`, `ActualTransverseCornerChart = 38`, total **53**. Its log also pins the exact terminal signatures and axiom closures. Earlier local failed elaboration receipts are retained as development evidence, not counted as successful checks.

Frozen math hashes:

* `ActualPairedNormalProjection.lean`: `dc6d9847546d5444dd9e864410aa26484674607632977c5fd480f13a3ebbc4c4`
* `ActualTransverseCornerChart.lean`: `eef18d188e2331db58116fc956f9dcc2afcacd279eab8710d5d5b01328d64ef7`

See `SOURCE_MANIFEST.json` for all owned source/document hashes. Objects are local reproduction aids, not an independent theorem premise.

## Exact remaining geometry and suggested next local consumer

This closes the actual simultaneous ambient germ-chart supplier at a true transverse meeting. It does not construct a Whitney disk, a global disk boundary, global disjoint arcs, compatible disk normal data, a Whitney move, a handle slide, DET, cancellation, or a product/cobordism theorem.

A precise next local geometric producer can now choose a genuinely small product neighborhood of zero in `C.target` and pull back the standard quadrant `(s,t) ↦ (s·e,t·f)` for nonzero directions `e,f ∈ E2`. The actual chart already proves its two coordinate-axis boundary germs lie on the two ORIGINAL spheres, while points with both coordinates nonzero avoid both spheres. A proof must still produce the neighborhood size, actual embedded/smooth corner parameterization and true domain restrictions; it must not take a desired local corner patch as input. DS100 owns the independent endpoint-velocity ingredient. Extending any local corner patch to a global embedded Whitney disk with the required boundary and interior disjointness remains a separate substantive supplier.
