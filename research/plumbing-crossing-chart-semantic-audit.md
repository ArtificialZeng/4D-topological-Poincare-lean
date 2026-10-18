# Independent audit: actual compact plumbing in the actual crossing chart

Audited frozen source: `formal435/Poincare4D/PlumbingCrossingChart.lean`.
SHA256: `de1aad216d6143901b160c982262932e060ac86196e6e30a6b1ff5c4f0d3028c`.
No source changes or new theoretical assumptions were made by this audit.
The independent kernel and selected-axiom metadata are recorded in
`plumbing_crossing_chart_audit/verification.json`.

## Conclusion

No substantive semantic defect was found. The module embeds the entire
actual compact signed plumbing quotient into the actual smooth ambient
normal-crossing chart of the polynomial sphere core. It proves the inverse
coordinate identity and exact northern/southern core formulas. It preserves
the distinction between the real polynomial parameter and the Bool plumbing
conjugation parameter, and makes no framed-pair identification.

## Entire compact patch, strict domain and actual inverse

The source `Space negative` is the existing actual `ClosedPlumbing` quotient
at normal radius `1/8` and base radius `1/4`. `physical` is the already
proved quotient realization in the whole physical closed cross, rather
than a model field assigning convenient coordinates. `range_physical`
proves that the entire closed cross is represented.

`coordinates` is the actual product of the complex orthonormal-basis
representations. Each factor is a real linear isometry, so it correctly
converts the two complex plumbing coordinates into two Euclidean real
planes with their actual norms. `norm_sum_coordinates_le` checks both
physical tubes and proves the uniform bound

```text
norm(u+v) ≤ 1/4 + 1/8 = 3/8 < 1.
```

`radiusSq_eq_norm_sq` and `planeDomain_of_norm_lt_one` turn that bound into
the exact strict source condition of the square-root chart. Consequently
the *entire compact patch*, including its closed outer ports, stays away
from the square-root boundary. No unproved reduction to a smaller subset
is hidden in the map definition or continuity proof.

The actual map is `embedding s negative = Ψ_s ∘ coordinates ∘ physical`.
For `s≠0`, `inverse_embedding` applies the proved inverse formula of the
actual chart and recovers `coordinates (physical p)` exactly. Injectivity
then follows through the actual isometry and actual quotient realization.
Continuity plus source compactness yields `isClosedEmbedding_embedding`
in Euclidean four-space. Neither an embedding nor a manifold property is
an input. `range_embedding` describes the entire image exactly as the
image under `Ψ_s` of the coordinate-converted whole physical closed cross.
The formula and range theorem are also valid when `s=0`; injectivity and
the closed embedding appropriately retain `s≠0`.

## Exact axes and actual signed ports

For the left source disk, `embedding_leftCore` is pointwise equality with
the actual northern sphere branch, using its actual positive square-root
height. For the right source disk, `embedding_rightCore` is pointwise
equality with the actual southern branch and parameter
`repr (planeTwist negative z)`. The conjugation is required: the physical
right realization is `signedSwap negative (z,0)`, so its nonzero physical
coordinate is `planeTwist negative z`. The code does not silently identify
that coordinate with the unmodified `z`.

These are formulas for the nonlinear polynomial sphere core, not tangent
frames. The imported `KinkNormalCrossingChart` separately proves full
hemisphere coverage and the no-extra-branch core-image equality in its
target cylinder. The actual port formulas `embedding_leftOuter` and
`embedding_rightOuter` keep both base and normal coordinates, including
the swapped and twisted order on the right. The two
`inverse_*Outer_coordinates` endpoints recover exactly those actual
coordinates from the inverse chart, with no boundary-normalization or
framing convention inserted.

## Remaining scope

The module provides an actual local compact-patch comparison. It does
not identify the whole global self-plumbing quotient with a neighborhood
of the polynomial disk, prove a manifold atlas or rounded seam collar for
that global quotient, identify the outer marked pair with the source's
kinky-handle pair, establish zero framing, or identify an oriented sign
convention. The real `s≠0` and Bool `negative` deliberately remain
independent. There is no circular use of a desired handle normal form,
regular-neighborhood theorem, or Casson-handle conclusion.

## Independent verification

The direct-source command
`lake env lean Poincare4D/PlumbingCrossingChart.lean` is recorded in
`plumbing_crossing_chart_audit/kernel.log`; it returned exit 0 with an
empty diagnostic log and zero warnings. A separate `KeyAxioms.lean`
checks eight meaningful endpoints: strict source inclusion, closed
embedding, actual inverse, exact range, both actual core-branch formulas,
and both outer-port inverse formulas. It returned exit 0 and reported
only `propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
The exact exit codes, source hash, and axiom results are in the adjacent
verification JSON.
