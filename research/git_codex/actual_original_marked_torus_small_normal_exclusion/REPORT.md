# Small normal displacements avoiding the original marked torus

Task `CX-ORIGINAL-MARKED-TORUS-SMALL-NORMAL-EXCLUSION-20261107`.

The original marked chart, two global circle phases and the actual source
membership of the whole unit torus give a smooth map from `ℝ × ℝ` whose range
is exactly the original marked torus `Qt`. To examine this torus in a supplied
ambient chart `A`, the proof pulls back the actual open target of `A` under the
angle map. On that open source, `A.symm` followed by the fixed
`arcSplitLinear` and the normal projection is smooth.

The image of this projection has Haar measure zero since its source has
dimension two and its target has dimension three. The inverse image of the
displacement ball under `n ↦ arcSplitLinear.symm (0,n)` is open and contains
zero. A point of that open set outside the projected torus supplies the
required normal vector. The final proof uses `A.left_inv` on the actual chart
source to transfer exclusion back to every point of the original torus in
the chart.

`originalMarkedTorusSmallNormalExclusionTarget_holds` supplies the exact raw
target. `originalMarkedTorusSmallNormalExclusion_literal` supplies the
independently expanded unit-torus and coordinate formula. Both are in
`Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion`.

The source binding retains the original coordinate object and verified Sard
object already resolved by the middle-room environment. It records the
actual original chart-source and circle-phase receipts. The next consumer
combines the small normal vector with the actual compact middle room to
construct an ambient detour fixing the original end segments, cap, frontiers
and protected sets. That detour and the subsequent protected cap move
remain separate proof obligations.

## Verification

The exact raw and literal are frozen at proof `c162c7329cd829b312ddc037dffa7f31de2c2a47`
and source integration `50fd5981f25d7eeed3c32ace0d39971566153878`. The Lean 4.35
build accepted Target001, Literal001, Core004, Main001 and Audit001 with zero
warnings. The audit checked 9 owned declarations (1 private, 4 generated),
85,667 actual dependency declarations, 6 supplier declarations and the exact
raw and literal supplier types. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

Core001, Core002 and Core003 preserve the failed binder-introduction,
original-chart instance, and chart-inverse coercion attempts. No resource
guard fired. The final proof explicitly transports the chart inverse equality
through the same normal projection. The five accepted source snapshots,
objects, logs and receipts are bound in `VERIFICATION.json`. This is author
compilation and a source-bound audit.
