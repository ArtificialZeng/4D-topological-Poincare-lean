# Scoped root semantic review — source-chart transport

Result: PASS for `FormalSourceChart.lean` at
`b17723874866e054cff4c9a7664bf33f880d0f600437fe7bfcfa4a065d490fc1`
and `SourceChartDifferential.lean` at
`7c3adb0b5bd0b467f45a8527821f654c8762be5ad87baef02631be8bbcc81af9`.
Reviewer: Codex root; author: supported_avoidance. Root authored the regular-side
predecessor and final point assembly; this review does not review those own sources.

The representative domain is the actual intersection of chart source and the
inverse image of the old open domain. The total map sends both physical tangent
points through the chart. Its source separately requires the second point to
belong to the chart source, as needed for continuity and fibre injectivity.
The whole section is included. Uniform agreement is pulled back on one common
spatial neighborhood, not pointwise in the parameter.

Both inverse transports use the actual partial-homeomorphism inverse, on a
produced smaller domain. The quotient and simplex-map equalities are proved;
no chosen inverse or desired naturality is supplied as a premise. The formal
SSet carrier and the actual ambient tangent microbundle are unchanged.

For the differential square, the common source intersects both independently
selected differential sources with the condition that the second point belongs
to the new chart domain. Values reduce to the same two original evaluations.
No equality of choices of differential sources is asserted. Compact T2 parameter
and source metrizability are precisely the existing differential's requirements.

Successful author receipts: `build/chart-06.json` and
`build-differential/differential-02.json`, official Lean 4.35, zero diagnostics,
terminal axioms only propext/Classical.choice/Quot.sound. Root consumed these
objects in the successful general-source point assembly; unchanged libraries
were not rebuilt. This proves chart transport, not full-cell realization/S2.
