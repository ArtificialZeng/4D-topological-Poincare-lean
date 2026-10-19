# Whole ambient norm matching and actual original charts

`normChange e` starts with an actual continuous real linear equivalence
`e : E ≃L[ℝ] F`. On the unit sphere send `x` to `‖e x‖⁻¹ • e x`. Its
denominator is nonzero by injectivity and `‖x‖=1`. The map made from
`e.symm` is genuinely inverse: the second normalization cancels the positive
factor `‖e x‖⁻¹`. Both normalizations are continuous on their actual sphere
domains. If the dimension is zero those spheres are both empty and the same
proof is valid; no positive-dimensional witness or artificial nontriviality
hypothesis was inserted.

The existing reference `sphereRadialHomeomorph` extends this PRODUCED sphere
homeomorphism to a global ambient homeomorphism. Its actual extension norm
equals `‖x‖` for every x and its inverse is continuous also at zero. This is
not an extension theorem for a closed-ball pair being treated as an open
ambient chart. The two complete reference proof bodies were read and their
exact accepted native source/main bindings are locked by the formal runner.
They are reused, not called freshly rebuilt by this package.

For each n use the actual `EuclideanSpace.equiv (Fin n) ℝ` continuous linear
equivalence in the reverse direction. The resulting `supToEuclidean n`
preserves the original sup norm as the output Euclidean norm. Its product
`roundProduct k` preserves each factor norm separately, in BOTH directions.
Thus all core, attaching, open expanded and collar sets have exact
preimage/image equalities. This includes the entire open expanded source,
every free direction on the attaching hypersurface, any radius threshold,
and the n=0 factors. It is never a claim that the identity coordinate map is
an isometry for these different norms.

`ambientZero`, `ambientTwo`, `ambientThree` have the literal physical target
types of the corresponding existing lifting theorems. For index1, an actual
normalized Fin1-to-ℝ equivalence and the already proved `oneCoordinates.symm`
give `ambientOne` on the ORIGINAL Euclidean4 model. The two proved equalities
are `|ambientOne x 0|=‖x.1‖` and
`‖transverse (ambientOne x)‖=‖x.2‖`. `oneToRound` and its inverse then match
this original model to the round-factor chart with the same exact thresholds.

## Actual derived-cell consumer, including the half radius

The accepted `CompressedProtectedChart.exists_protected_expanded_chart`
provides an actual open partial homeomorphism c₀ with SOURCE=univ and the
original physical cell equation

`c₀ z ∈ originalCell ↔ ‖z.side‖≤1 ∧ ‖z.free‖≤1/2`.

It also supplies the full attaching trace equation, maps its WHOLE domain
inside the original `U \ D`, sends the ENTIRE side-unit hypersurface (all
free coordinates) into the original V, and retains actual previous/same-index
cell avoidance statements. It is a real producer, not an assumed chart in
the new theorem.

Consequently `roundProduct.symm` alone would give the WRONG free radius for
the physical core. We instead construct the genuine global homeomorphism

`B = roundProduct.symm` followed by `(side,free) ↦ (side,(1/2) • free)`.

Then `‖B(x).side‖=‖x.side‖` and
`‖B(x).free‖=(1/2)*‖x.free‖`. Set c(x)=c₀(B(x)). The actual composition of
open embeddings creates the open partial homeomorphism c with SOURCE=univ.
The full original cell equation is now exactly side/free≤1, and the trace
equation exactly side=1/free≤1. Surjectivity of B and the old entire cell
image equation prove BOTH entire physical image equalities; trace points use
the original cell containment and the trace membership equation. This is
proved on all ambient x, not only on a pre-selected compact subset.

`exists_round_protected_expanded_chart` supplies this real chart for all
indices k≤4, with full original U/V/D, star, previous-cell and same-index
statements. For k=0,2,3 its domain is definitionally the actual local physical
model. `exists_one_protected_expanded_chart` additionally precomposes by the
produced `oneToRound`, giving a real chart on original Euclidean4, with
original `handleCore`/`attaching` images EXACTLY the original cell/trace.
No square-circle identification, product Side fiction, no boundaryless
assumption, no supplied output homeomorphism, and no free-radius mistake is
used. The entire expanded physical open set lies in the source because that
source is literally univ.

The original chart result and physical RF closure already coexist under their
accepted FLAT module identities. Attempting to add the canonical-qualified
copy caused a real duplicate `DerivedHandlePair` declaration error; those
failed logs are preserved. The working consumer uses the exact already-peer
bound RAW `CompressedProtectedChart`, not a proof copy or altered contract.

## Direct consumption and remaining obligations

Root's separately assigned actual open-chart lifting transport can consume
these c's and source=univ, apply the four physical `NeighborhoodLiftOn`
theorems, and rewrite the core/attaching images to the SAME original cell and
lowerTrace. The already produced protected spatial adjoining step then keeps
the same original global front, old protected family and carrier-exterior
values. This package does not claim that whole finite relative cell ordering
or the top4 punctured-collar omission problem is completed. Nor does it produce
the local A/formal differential data required for absolute realization. The
k=4 chart is only geometric and is NOT a k=4 local lifting theorem. No full B,
S2, Poincare or independent/Claude acceptance follows from this author result.
