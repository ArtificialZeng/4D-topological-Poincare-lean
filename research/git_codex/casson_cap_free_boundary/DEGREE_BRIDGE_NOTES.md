# Product-boundary bridge required by the SAME actual cap

Status: the following proof route is implemented in the six frozen own sources and all have development whole-source compile exit 0; formal fresh/all-owned and independent review remain pending. The actual endpoint is `exists_actual_cap_meridian_filling`, not merely a degree integer. The prospective language in the original planning details below records the obligations discharged by these source bodies.

## Exact minimal topological bridge

Write `D = closedBall (0 : ℂ) 1`, `S = sphere (0 : ℂ) 1`, and `H(R,r)=closedBall 0 R × closedBall 0 r`. For `R,r>0`, let `F,G : C(D,H(R,r))`. The proposed bridge has ONLY these geometric inputs:

* `∀θ:S, F θ = (R • θ,0)` (literal retained longitude);
* `∀z:D, ‖(F z).2‖ < r`;
* `∀w:D, ‖(G w).1‖ < R`;
* `∀θ:S, ‖(G θ).2‖ = r`;
* `Disjoint (range F) (range G)`.

The output must be an actual `Δ : C(D, ball (0:ℂ) R × sphere (0:ℂ) r)` whose entire boundary equals `G` on the original circle. In Lean the final equality is expressed after the literal inclusion into `H(R,r)`. No degree-zero/nullhomotopy/filling conclusion is supplied as an input. Neither `F` nor `G` is assumed embedded; the actual cap gives stronger embedding data separately.

## Actual cap substitution

`G(w)=cap sign k q (0,r • w)`. `cap_first_norm_lt` and `cap_free_boundary_iff` supply its strict first bound and exact boundary normal norm.

Take the original finite core disk, followed by `ArbitraryTree.block sign`, for `F₀`. Its boundary is the literal retained longitude because `markingTwist_center` fixes normal zero. The parent block is disjoint from this actual cap co-core: `block_mem_cap_iff` plus `cap_trace` and actual cap injectivity force any purported intersection to have source base norm `R q`, while the co-core base is zero and `R q>0`.

No unproved intrinsic normal-radius assertion for this parent core is required. Compact disjointness gives a positive distance between the two disk images. A sufficiently small contraction of ONLY the normal coordinate of `F₀` preserves disjointness, fixes its boundary (normal zero), and makes its normal norm strictly `<r`. This construction must itself be proved, not treated as generic-position data.

## Boundary homotopies: faces checked separately

For `Φ(z,w)=F(z)-G(w)` on the entire bidisk, disjointness gives nonzero values everywhere, hence the normalized boundary map has degree zero. Homotope `F` to `(R • z,0)` by linear interpolation, **only claiming nonvanishing on the product boundary**:

1. If `‖z‖=1`, `F(z)` is already `(R • z,0)` throughout. Its first norm is `R`, strictly larger than `‖G(w).1‖`.
2. If `‖w‖=1`, `‖G(w).2‖=r`, whereas the interpolated second coordinate has norm `<r`. This also covers points with interior `z`.

Next remove the first-coordinate shear `G(w).1`. On the first face the first-coordinate bound remains strict; on the second face the unchanged second coordinate is nonzero. Replace the disk map `G₂` by the radial cone over its boundary **relative to the entire boundary**; possible interior zeros are harmless because the first face is separated. Positive rescalings and the normal minus sign are explicit linear homeomorphisms; their orientation effects must be justified or cancelled by conjugacy.

## Existing APIs, and the genuinely missing bridge

Reference `DifferentialGeometry/Topology/LocalDegree/ClosedBall.lean` supplies `euclideanBallDegree_eq_zero_of_nonzero` and `euclideanBallDegree_eq_of_homotopy`. `SphereDegree.lean` supplies degree invariance under actual homotopy and multiplicativity. `SphereSuspension.lean` supplies `euclideanSphereDegree_suspension`. `Product.lean` supplies `euclideanLocalDegree_product_zero`, but **requires an isolated zero** and cannot directly be applied to an arbitrary disk map with possibly many/nonisolated zeros.

The needed concrete equality identifies the normalized boundary of `(z,w) ↦ (z,cone(ρ)(w))` with a double sphere suspension of `ρ:S¹→S¹`, up to simultaneous source/target coordinate homeomorphisms. `CassonStandardHandle.markedBall` gives the actual bidisk-to-4-ball radial homeomorphism with norm `max ‖z‖ ‖w‖`; native `euclideanProductChart` and `euclideanProductPoint` supply the exact equatorial coordinates for suspension (they are chosen orthonormal coordinates, so a naive coordinate-permutation formula is NOT definitionally available).

A completed proof must then use `Poincare4D.CircleDegreeWinding.degree_eq_native_winding` and the genuine circle homotopy classification to obtain a nullhomotopy of `ρ`. Finally construct the disk filling in the **original** `ball R × sphere r`, restoring the actual first coordinate. A degree-zero integer alone is not the promised output.

## Honest boundary

This is one actual edge-inessentiality input. It is not an independently recognized Whitehead pattern, a relative smooth slice certification, a Cantor design, shrinking, Thm5.1, or Casson standardness. All new helpers remain in this leased scope. Existing source/objects are read-only.

## Implemented endpoint and no hidden premise

`ActualCapMeridianFilling.exists_actual_cap_meridian_filling` takes only `sign : Fin n → Bool`, `k : Fin n`, and `q : ℕ`. It returns an actual continuous disk into the original `OpenFreeFace n`, with every boundary value equal after literal inclusion to `capCoCore sign k q`. `capCoCore` itself is the original `cap sign k q` at source base zero and source normal `normalRadius • θ`. The separate `exists_single_kink_meridian_filling` specializes BOTH signs at n=1,k=0,q=0. No nonzero-interpolation assertion inside the bidisk was introduced.
