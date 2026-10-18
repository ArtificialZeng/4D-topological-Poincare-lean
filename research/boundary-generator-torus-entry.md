# Entry contract for an actual attaching solid torus

This is a read-only interface study after the 92-module freeze. No proof module or frozen source was changed, and no new large build was run. The next missing object is an actual embedding of `loopCircle × closedBall (0:Complex) 1` into `GlobalPlumbingBoundaryDefs.BoundarySpace negative`, with core exactly the constructed `GlobalPlumbingBoundaryLoop.circleLoop negative`, together with an actual open neighborhood of that core and a separately proved framing comparison.

## Subsequent implementation

The phase-window, local graph, port L-corner and outside flowboxes described
below have now been constructed in `BoundaryPhaseCoordinates`,
`BoundaryLocalFlowbox`, `BoundaryPortFlowbox`, and `BoundaryOutsideFlowbox`.
The local zero-section identities and the original path interiors are proved,
including the two negative-case joins. The outside module gives an actual
uniform transverse rectangle over any compact middle subinterval, with the
endpoint exclusion explicit. `BoundaryGeneratorNeighborhood` builds the
actual union of four flowbox ranges, proves that it contains the entire
original circle, and supplies a real three-dimensional topological atlas
on the original subtype topology. These are actual constructed results;
the next-target section below records the earlier entry plan.

The atlas and local central-section formulas do not supply a periodic
transverse map or a framing comparison. In particular, a chart transition
can mix longitudinal and transverse coordinates. Equality on the core,
or even construction of all actual coordinate transitions, is not yet a
proof that separately chosen disk sections paste to one circle product.

## What is already available

- `GlobalPlumbingBoundaryLoop.isClosedEmbedding_circleLoop` proves that the concrete concatenated loop descends to an embedded circle. Its local part consists of radial segments, with a genuine diagonal half-phase arc in the negative case; its outside part is the horizontal segment at imaginary height `portRadius`.
- `LocalPlumbingBoundary.lateralHomeomorph` is an actual homeomorphism from `Ioo (-(R-r)) (R-r) × Phase × Phase` onto the lateral physical boundary, where `Phase = sphere (0:Complex) 1`. The radius formulas are `a=r+max(σ,0)`, `b=r+max(-σ,0)`.
- `LocalPlumbingBoundary.boundaryChart` is an actual open embedding into the whole boundary subspace. It excludes the two outer ports, so it must be joined to the seam charts at the two ends.
- `GlobalPlumbingBoundarySeam.boundarySeamChart` openly embeds the actual annulus times the normal circle. Its full boundary-piece preimage proofs force normal norm exactly `r`; this source differs from the intrinsic-interior seam source.
- `GlobalPlumbingBoundaryGenerator.boundaryCircleHomotopyEquiv` has target the **whole compact plumbing space**, after boundary inclusion. It does not identify the boundary's homotopy type, prove local flatness, or supply a transverse disk.

## Reference APIs inspected and their real requirements

| Reference | Actual input and output | Use here |
| --- | --- | --- |
| Mathlib `Analysis/SpecialFunctions/Complex/Circle.lean`: `isLocalHomeomorph_circleExp`, `Circle.arg_exp`, `AddCircle.homeomorphCircle` | Exponential is locally a homeomorphism; argument inversion has an explicit angle window. The AddCircle equivalence needs nonzero period. | Construct short **real** angular charts on each actual phase circle. Principal argument is not a global continuous coordinate. |
| `External/TauCeti/Geometry/Manifold/LocallyFlat/Smooth.lean`: `IsImmersionAtOfComplement.exists_contMDiffOn_slice_chart` | Requires a smooth immersion normal form with an actual complement, an inducing map, and a boundaryless target model. | Not a theorem for an arbitrary topologically embedded circle. The current cornered loop has no proved smooth-immersion data. |
| `Topology/SphereSeparation/TubularBicollar.lean` | Its named tubular results concern a smooth embedded **two-sphere in Euclidean three-space**, an actual smooth normal field, and normal/nonzero or local-diffeomorphism conditions. | Not directly a codimension-two circle tube theorem; its compactness argument can be reused after constructing the actual local product map. |
| Mathlib `Topology/Separation/Hausdorff.lean`: `Set.InjOn.exists_isOpen_superset` | For a map into a T2 space: injectivity on a compact set, continuity at that set, and injectivity on a neighborhood of **each** point give injectivity on an open neighborhood of the compact set. | Useful only after the genuine transverse map and all local injectivity proofs exist. |
| Mathlib `Topology/Compactness/Compact.lean`: `generalized_tube_lemma` | An open neighborhood of a product of two compact sets contains a product of open neighborhoods. | Apply to the actual zero section and `{0}` to obtain a uniform positive disk radius. |
| `Topology/Embedding/ProductChartCurve.lean` and `ProductChartCollar.lean` | Already require an actual homeomorphism between prescribed open product sets; the latter also needs a full product strip contained in its source. | Transport/inside-image helpers, not constructors of a tubular neighborhood from circle embeddedness. |
| `Topology/Manifold/FramedCornerSmoothing.lean`: `exists_isotopy_smoothing_framed_corner` | For positive `η`, constructs an actual supported planar isotopy and its exact formula on `|u|≤η/8`, smoothing an absolute-value graph. | Optional concrete corner tool. It changes the curve; retaining the old core requires transporting the tube back through the actual inverse isotopy. |
| `Topology/VectorBundle/CircleBase/SolidTorusDiscApplications.lean` | Requires an actual smooth Riemannian rank-two vector bundle over AddCircle, smooth bundle data, and a smooth orthonormal frame; identifies its disk bundle with a standard solid torus. | Does not produce this loop's normal bundle or its embedding into the boundary. |
| `Topology/VectorBundle/CircleBase/OrthonormalFrame.lean` | Its global frame existence theorem assumes that actual smooth rank-two bundle and a smooth orientation on its total space. | Cannot replace the missing transverse geometry by an assumed frame/orientation. |
| `Topology/Manifold/ClosedSolidTorusTwist.lean` | Constructs the actual disk rotation `(v,z)↦(z^k v,z)` for any integer `k`, with exact action identities. | Useful for comparing proved product framings; existence of these twists does not show that the constructed attaching framing has integer zero. |

No applicable arbitrary-topological-circle tubular-neighborhood constructor was found in the inspected reference and Mathlib files. In particular, `ChartedSpace`, T2, embeddedness, or the generator homotopy equivalence alone do not discharge the missing hypotheses above.

## Concrete source and overlap formulas that must be proved

Write `r=1/8`, `R=1/4`, and use lifted phase angles in `z=a exp(iθ₁)`, `w=b exp(iθ₂)`. These are local lifts with proved ranges and inverses, not a replacement of either circle by all of `ℝ`.

On a left lateral/seam overlap the **actual** conversion is

```text
ρ = r+σ,   α=θ₁,   β=θ₂,                     σ>0.
```

On a right lateral/seam overlap it is

```text
ρ = r-σ,   (α,β)=(θ₂,θ₁)                  positive plumbing,
ρ = r-σ,   (α,β)=(-θ₂,-θ₁) mod 2π         negative plumbing,  σ<0.
```

These must follow from actual `signedSwap`, not only from equality of norms. On the negative loop's ending arc, choose lifts near `3π/2`; the right canonical seam lifts near `π/2` then use `(-θ₂+2π,-θ₁+2π)`. The outside conversion is the actual translation `base=center b+z`, with the same normal coordinate. Verify these identities for **all** small transverse parameters, not only on the central loop or port point.

The positive local loop has fixed phases `(π/2,π/2)` and decreases `σ` across zero. The negative local loop has three pieces in `(σ,μ,ν)`, where `μ=(θ₁+θ₂)/2`, `ν=(θ₁-θ₂)/2`:

```text
left radial:   μ=π/2,   ν=0, σ decreases to 0;
phase arc:     σ=0,     ν=0, μ increases π/2 → 3π/2;
right radial:  μ=3π/2, ν=0, σ decreases from 0.
```

A single lifted phase window slightly larger than `(π/2,3π/2)` has length less than `2π`; after rotating its midpoint, the actual exponential/argument API supplies the required angle inverse. Prove the Phase/Circle and radius-`r` sphere scaling homeomorphisms explicitly.

## Minimal local geometry: straightening actual graph corners

For the negative local arc use `t=μ-σ`, `q=μ+σ`. The three pieces form the graph

```text
q=g(t),   g(t)=π-t        on the left piece,
                 t       on the phase piece,
                 3π-t    on the right piece.
```

The formulas agree at the joins. The map `(t,u,v)↦(σ=(g(t)+u-t)/2, μ=(g(t)+u+t)/2, ν=v)` is an explicit continuous homeomorphism onto its coordinate image, with an explicit continuous inverse. Its zero transverse section is the actual arc after a proved monotone reparametrization. Restrict its source by proved strict-radius and phase-window margins. `Diffeomorph.graphShear` cannot be applied to a nonsmooth absolute-value graph by pretending that it is smooth; a topological shear with the displayed inverse suffices.

At either actual port the seam **Cartesian** base coordinate makes the radial arc and outside horizontal arc an exact planar L-corner: relative to `iR`, the radial branch is `(0,y≤0)`, while the outside branch has `(x≤0,0)` at the `+1` hole and `(x≥0,0)` at the `-1` hole. The second transverse coordinate is the local normal-circle angle. For one sign convention an explicit straightener is

```text
(t,u) ↦ ((t+|t|+u)/2, (t-|t|-u)/2),
inverse (x,y) ↦ (x+y, x-y-|x+y|).
```

Sign changes give the other L-corner. Prove the exact branch parameter formulas and inverse identities, and choose a small Cartesian box lying in the actual seam annulus. This handles the join itself, which is not a smooth radial continuation of the outside segment.

For the outside middle subarc, first remove small endpoint intervals. The remaining compact horizontal arc has distance **strictly greater** than `R` from both holes and norm strictly below three. A uniform small Cartesian strip and a normal-angle interval then lie in the actual outside boundary. An unrestricted strip along the **whole** outside arc is invalid: at a port, moving its height below `R` can enter the deleted hole. The seam L-corner charts must handle those endpoints.

## Next small, verifiable target

Implement only `BoundaryGeneratorFlowboxes.lean` next: explicit phase-window maps, the two local phase/radial graph joins, and the two port L-corner product maps. For each finite chosen subarc prove an actual open embedding from an open subset of `ℝ×ℝ²` into `BoundarySpace`, an exact central-section formula for the existing loop with its actual `Path.trans` reparametrization, and exact overlap coordinate formulas on a **full transverse neighborhood**. No tubular-neighborhood, framing, or manifold-recognition conclusion should be an input field.

The subsequent assembly must construct an actual map `F:U→BoundarySpace`, where `U` is an open neighborhood of `loopCircle×{0}` in `loopCircle×ℝ²`, with `F(z,0)=circleLoop z`, jointly continuous and locally an open embedding near every zero-section point. Finite segment maps with equal central sections alone do not define such an `F`: their full disk-face/overlap transitions and the final periodic closing condition must actually agree. A general disk-bundle assembly must also compute its return map and prove a trivialization; an arbitrary assumed disk bundle or “framing=0” field would merely relocate the gap.

Once this actual periodic product map exists, `InjOn.exists_isOpen_superset` uses the already proved central-circle injectivity to obtain one injective neighborhood. Intersect with the union of actual local open-embedding neighborhoods; use `generalized_tube_lemma` to fit `loopCircle×ball 0 (2δ)` for some `δ>0`. Local openness proves this restricted map is an open embedding. Restriction to the closed radius-`δ` disk and scaling then gives the desired actual `S¹×D²` closed embedding by compactness and the actual T2 target, with the core contained in the interior of its image. This proves genuine whole-neighborhood openness, not just continuity and injectivity of a closed tube.

## Framing remains a separate computed obligation

The overlap transport around the full loop must be calculated from the signed phase interchange, local graph straighteners, both port charts, and the outside strip. Its oriented or trivial return cannot be inferred merely from local product charts. If the return is an actual rotation, an explicit compensating rotation can close the disk coordinates; more general return data require a proved isotopy. Even a successful product tube still leaves an integer ambiguity of twisting along its core. A zero-framing comparison requires a specified geometric reference push-off/longitude and a proof that this tube's transported disk direction matches that reference without extra winding. The circle generator calculation and arbitrary choice of a product trivialization do not supply that comparison.
