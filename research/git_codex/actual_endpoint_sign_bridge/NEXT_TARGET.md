# Remaining actual orientation and incidence obligation

This is a source-grounded next-target specification, **not a proved result or a dispatch**. The present packet proves the bridge from actual cooriented index cancellation to the same chosen E and to the literal same-Z producer. It does not make arbitrary signed labels geometric.

## What the existing family actually retains

`codex-3/research/git_codex/signed_whitney_fillings/source/SignedWhitneyFillingsTarget.lean:19` defines `SignedFamilyGeometry` using the true two endpoints, whole sheet arcs, embedded circle, and exact continuous disk filling. Its `sign` argument selects `PositiveIndex sign`. It does **not** contain a native sign formula, and it does not even contain sign reversal.

`codex-4/research/git_codex/smooth_signed_whitney_boundaries/source/SmoothSignedBoundaryTarget.lean` separately exports `∀ x, sign (mate x) = -sign x`, conditional on an input sign field with values ±1 and its actual-label group-ring sum being zero. `ActualIntersectionLabelTarget` / `ActualIntersectionLabels` supply genuine whiskered path labels; that topology does not determine the integer sign multiplying each label. The current theorem `compatible_of_geometrically_identified_labels` therefore keeps both pointwise equalities between the two supplied labels and the actual native readings visible.

## First retain the actual sheets, not just their arcs

The current theorem computes the index of `normalSlice O T a` against the second tube reading `ambientNormal Q S`. `SignedFamilyGeometry` and the matched extension equations identify the points and arc maps, not the whole first-sheet derivative. The raw downstream assembly already has the literal global g identity, but no corresponding f identity. Therefore the next original-sphere consumer must first retain a genuine geometric identification. A sufficient precise raw intermediate is:

```lean
(∀ u, f u = normalSlice O T a (cellBoundary3Sphere.symm u)) ∧
(∀ u, g u = normalSlice Q S b (cellBoundary3Sphere.symm u))
```

This is a proposed **supplier output**, not a new proved fact or a silently added hypothesis of the frozen target. Actual open-germ equalities at the retained preimages would also suffice after the corresponding derivative/orientation transport. Merely identifying the one-dimensional matched arc derivatives does not determine either two-dimensional sheet orientation. If the original sphere parameterizations differ from the literal identity `cellBoundary3Sphere`, the producer must retain their true source diffeomorphisms and determinant signs. Only after that step do the coordinate coefficient and orientation-correction calculations below describe the original f/g intersections. The original normal-product zero-section identities are the named source for this retention; no arbitrary label-identification premise closes it.

## Precise conversion already proved

Use the existing same-E definitions in `actual_endpoint_intersection_coefficients/source/EndpointIntersectionTarget.lean` and `EndpointOrientationFactors.lean`:

```
ε(t) := originalLocalCoefficient E t
κ(t) := endpointOrientationFactor E t
     = integerSign (originalPairOrientation E t)
       * integerSign (originalRightNormalDet E t).
```

The actual theorem `actual_endpoint_coefficient_conversion E t ht` proves
`ε(t) * κ(t) = integerSign (endpointDelta E t)` for t=0 or 1, and `endpointOrientationFactor_sq` proves κ(t)²=1. The present endpoint bridge identifies this last integer with the cooriented index of any regular reference arc through the actual original intersection.

`EndpointIntersectionConsumer.lean:102`, `opposite_coefficients_endpoint_criterion`, already proves, under ε(0)ε(1)=−1,

```
endpointDelta E 0 * endpointDelta E 1 < 0 ↔ κ(0)=κ(1).
```

This does not establish κ equality. In particular, pointwise native E4 tangent coordinates are not a globally oriented trivialization. Even after a genuine ambient orientation is supplied, it is the **orientation-corrected** factor that should be constant; uncorrected κ can change with native chart orientation.

## Smallest genuine next geometric leaf

Input the original tubes, A/γL/γR/E/W and a genuine
`oX : DifferentialGeometry.ManifoldOrientation JFour X 4`. Do not input κ equality or desired endpoint signs. Convert oX with the existing
`ActualOrientedPlumbingSigns.ambientSmoothOrientation`.

Let `o₄` be the standard orientation of the literal E4 coordinate basis used by `sheetMatrix`/`jointMatrix`. Define the **computed** coordinate correction at `x(t)=A.arcs.leftExtension t` by

```
α(t) = if (ambientSmoothOrientation oX).val (x(t)) = o₄ then (1 : ℤ) else -1
εₒ(t) = α(t) * originalLocalCoefficient E t
χ(t) = α(t) * endpointOrientationFactor E t.
```

The target is `χ(0)=χ(1)` and χ(0)∈{1,−1}, with the literal resulting identities

```
actualCoorientedArcIndex O T Q S a η₀ t₀ = χ(0) * εₒ(0)
actualCoorientedArcIndex O T Q S a η₁ t₁ = χ(0) * εₒ(1)
```

for the same-point regular presentations already handled by the present packet. The exact Lean definition of `o₄` and its index transport must use the actual Euclidean coordinate basis; this document does not claim that definition or the target has been compiled.

A direct proof uses the actual second tube, not the first-sheet normal chart along an interval where the sheets do not meet. Define the native four-frame Q(t) by differentiating `wholeTube Q S` at `(b, γR t)`, on the ordered pair of standard normal directions followed by `(γR'(t), canonicalNativeNormal γR t)`. It is a genuine native continuous frame on [0,1], using the source rank only there. At each intersection the actual block determinant identity gives `integerSign(det Q(t))=κ(t)`: NS reads identity on the two normal directions and zero on the tangent pair, and the 2+2 block swap has positive sign. Pull back oX through this same tube/frame. Relative to the outward sphere pair, its orientation sign is locally constant and therefore constant on the interval. This proves χ(0)=χ(1) without declaring arbitrary E4 coordinate values globally continuous.

Relevant actual orientation APIs are in C4 `actual_oriented_plumbing_signs/source/FreePullbackOrientation.lean`: `ambientSmoothOrientation`, `pullbackSmoothOrientation`, and the actual locally-constant orientation comparison pattern. Its previous theorem about a free immersion on a contractible disk is **not itself** the desired second-sphere theorem. C1 `actual_regular_level_orientation/source/RegularLevelOrientationTarget.lean` already supplies a genuine orientation on the same full regular level from the original oriented P and actual regularity, rather than inferring an ambient orientation from disk contractibility.

After this geometric leaf, define the label coefficient to be the actual εₒ (with true sphere source orientations and a genuine ambient orientation). Then a pairing of opposite actual εₒ values yields opposite cooriented indices by one common χ. The present producer consumes that cancellation and constructs the literal prescribed zero-framing/thickening output. Defining a coefficient does **not** prove its group-ring sum vanishes.

## Actual W / 2–3 incidence source and remaining gap

There is a genuine source model, not merely abstract f/g:

- `codex/research/git_codex/actual_smooth_morse_normal_products/NativeTubeDiffeomorphs.lean:84,159` gives the original index-two belt and index-three attaching tube diffeomorphisms. `NativeTubeDiffeomorphIdentities.lean:53,84` retains their literal old zero-sphere sections; its ambient points are the same original W points through the full-level inclusion.
- `codex/research/git_codex/transverse_sphere_intersections/ActualBandSphereMeetings.lean:33`, `actual_band_belt_attaching_meetings_finite`, concerns exactly `bandBeltSphere D₂ h₂ B t ht` and `bandAttachingSphere D₃ h₃ B t ht` in the same `FullLevel U g t`. It supplies finite meetings from actual `MeetTransverseAt`, using the original regular-band flow and original Morse charts. It does not supply oriented intersection signs or an algebraic incidence cancellation theorem.
- `actual_intersection_sign/ActualIntersectionSignConsumers.lean`, `actualEuclideanMeetingCoefficient`, computes a true local sheet-difference derivative coefficient. Its orientation chart/source conversion data still must be tied to the above original W spheres and the same path labels.

The remaining incidence obligation is to identify the **actual oriented 2/3 incidence coefficient in the original W/Morse presentation** with the finite sum of these εₒ(x) times the canonical `actualIntersectionLabel` for those same spheres, and then to consume a proved vanishing statement for that actual coefficient. Neither `SignedFamilyGeometry` nor DS204's finite arithmetic proves this geometric identification or its vanishing. The bounded source inspection found no such producer among the named source-model, intersection-sign and signed-family APIs; this is not a full-project nonexistence assertion.

The local source boundary is Freedman 1982, printed p.437, local `research/sources/freedman1982.txt:3322–3354`: the two double points have opposite oriented signs, and that is what allows the prescribed θ to form a section. This supports keeping orientation/coorientation and actual incidence identification explicit; it does not justify replacing the geometric signs with freely assigned ±1 labels. Full Whitney/DET or cancellation is not proved by this packet.
