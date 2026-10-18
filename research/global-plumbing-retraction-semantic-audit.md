# Independent actual global plumbing retraction review

Verdict: pass for the actual compact global quotient's strong deformation
retract onto the actual global core image. Frozen source SHA256:
`e22e159de8053dd1bae3ea10bae84d0246df24b165c17dc92b86891bb4f6d3ff`.

The local homotopy is the proved physical closed-crossing homotopy transported
through the actual `closedPlumbingHomeomorph`. The outside homotopy keeps the
actual outside-base point fixed and scales the actual normal-disk coordinate
by `1-t`. Both are actual continuous maps.

On each of the two actual inner ports, the local homotopy has exactly this
same base-preserving normal contraction. On the right port, this uses the
proved signed-exchange equivariance, including the actual conjugation.
The resulting equalities are pointwise at every time, so the two piece maps
respect the actual adjunction relation. They therefore descend to an actual
global quotient map at every time. Joint continuity follows through the
actual product quotient-map theorem, with the continuous maps of both
summands; it is not a separately assumed global homotopy field.

At time zero, both summands give the identity. At time one, every local point
lies on an actual axis and every outside point lies on the zero section.
Each of these sets is fixed pointwise throughout. These formulas construct
the reference strong-deformation-retract package onto the actual geometric
core union.

The subsequent target change is justified by the separately proved exact
`GlobalPlumbingCore.range_core` equality. Its local-axis coverage accounts
for the actual signed right parameter and its outside coverage accounts for
every zero-section point. Hence `strongDeformationRetractActualCore` truly
retracts onto the full image of the actual global disk map; no unproved
core/zero-section identification is introduced. The actual homotopy fixes
every point of that actual core for every time. The final homotopy equivalence
is assembled from this constructed strong deformation retract.

The retained outer marking has the proved exact formula: its base coordinate
is fixed and its normal coordinate is scaled by `1-t`. This preserves the
marked product set, while it is not pointwise fixing of the entire outer
solid torus. The code states that distinction correctly.

The conclusion concerns the actual compact topological quotient and its
actual core. It does not establish a smooth or topological four-manifold
atlas, a framed regular-neighborhood identification, an open-embedding
infinite Casson tower, or a standard-handle recognition theorem.

The frozen source passed an independent direct Lean 4.35.0-rc3 check with
exit code zero and an empty diagnostic log. Independent checks of global
joint continuity, the exact outer-marking formula, the actual-core strong
deformation retract, and its homotopy equivalence reported only `propext`,
`Classical.choice`, and `Quot.sound`. All five recorded source/dependency
hashes remained unchanged, and no source was edited. Evidence:
`research/global_plumbing_retraction_semantic/`.
