# Actual flat-cell height collar

`formal435/Poincare4D/FlatCellHeightCollar.lean` constructs the entire height collar
from an actual open embedding φ:E→Z, where E is a proper real normed vector space
and Z is Hausdorff. It applies in particular to E=Euclidean four-space.

The height is `min 2 (2*(norm(coordinates)-1))` inside the chart and 2 outside.
Its continuity is proved by closed pasting on φ(closedBall(0,2)) and the complement
of φ(ball(0,2)). Compactness makes the first piece closed; openness of the chart
makes the second piece closed. On their boundary the radial profile equals 2.

The nonpositive side is exactly φ(closedBall(0,1)); the zero level is exactly
φ(sphere(0,1)); the closed [-1,1] height band is exactly the chart annulus with
coordinate norms in [1/2,3/2]. An actual homeomorphism from
`sphere(0,1) × SuspensionInterval` to this height band is constructed using the
reference library's radial annulus homeomorphism and the affine radius
`1+s/2`. Its height identity is proved pointwise. No actual collar is assumed.

`exists_flatCell_height_collar` bundles continuous height, actual product collar,
the exact height coordinate formula, and the two exact level sets.

All 19 definitions/theorems were audited on Lean 4.35.0-rc3. The actual module
build exits 0 with no warnings; every transitive axiom list is contained in
`propext`, `Classical.choice`, `Quot.sound`. See `build.log`, `axioms.log`,
`AxiomAudit.lean`, and `verification.json`. Existing verified modules and aggregates
were not edited.

The fixed-width band need not avoid a specified singular set merely because the
unit sphere does. A narrower adjustable collar and a regular-band selection
argument are still needed to use this construction in inverse-image recognition.
This module alone does not assert the full local-replacement or Poincare theorem.
