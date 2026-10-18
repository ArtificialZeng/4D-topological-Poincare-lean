# ClearedBoundaryTransfer independent review

FINAL PASS, official Lean 4.35.0. The complete frozen source and its two
proofs were read, then freshly compiled into reviewer-owned objects with
zero diagnostics. Both public declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. All 19 explicitly tracked source,
prerequisite object, configuration, prior-review, and evidence hashes remain
unchanged. No author source or environment was edited.

Source: `research/whitney_boundary_consumer/ClearedBoundaryTransfer.lean`.
SHA256: `190d76bbc85544030aeb37af5eb26d9a98af86cd0dd086094a6fe4a162d6225c`.
Evidence: `evidence_clearing_transfer/verification.json`.
Reproduction: `verify_clearing_transfer.py`.

Reviewed public declarations, in `Poincare4D.WhitneyBoundaryConsumer`:

* `exists_stationary_chart_of_boundary_agreement`;
* `exists_boundaryData_and_move_of_family_clearing`.

## The genuine chart and full-fiber transfer

`BoundaryAgreement f k δ` has two distinct components: all fibers over the
entire selected family boundary image are exactly unchanged, and `k` has
the original source germ at every old source point mapping into that image.
The proof uses both, in their correct directions.

It constructs the actual open set `U = interior {x | k x = f x}`. The germ
component puts every source point over the whole stationary boundary arc
inside `U`. The new partial diffeomorphism is the genuine source restriction
`a.source ∩ U`, with target `a.target ∩ a.symm ⁻¹' U`; its forward map and
inverse are unchanged pointwise. Thus every central arc parameter remains in
the true target, and the old parametrization `T` equals `k ∘ a'.symm` on the
entire new open target. This gives an actual neighborhood formula, not only
equality on the one-dimensional arc or of tangent vectors.

For any source point with `k x` equal to a stationary arc value, the complete
fiber agreement first yields the corresponding old `f x` equality. Old
`hafull` then recovers both the old source membership and its exact real
coordinate. The germ component places that same point in `U`. Consequently
the new full-fiber statement quantifies over the entire stationary source,
not just the old chart or a preselected compact source neighborhood.

## Actual use of finite clearing output

The second theorem consumes a given witness `k` and the actual properties
returned by finite family clearing; it does not itself rerun that existence
theorem. The existing `exists_finite_family_clearing` output has the needed
`FamilyPosition`, whole-source `Disjoint`, and `BoundaryAgreement` components.

Only `(hk.position i₀).proper` is needed from the new position data here.
Its native `isClosedMap` consequence supplies closedness for the actual band
constructor. No new closed-map assumption is silently inserted, and no new
whole-arc chart is taken from a hidden field of `FamilyPosition`.

The selected boundary-image inclusion puts every upper-arc value in the
family boundary set. The first theorem therefore constructs the restricted
stationary chart and its formula and full fibers for `k`. The same inclusion
also covers the moving diameter. Complete fiber agreement transfers its old
avoidance from `f` to `k`; pointwise fixation of existing boundary preimages
alone would not have sufficed for this direction.

The selected strict-interior image inclusion, together with
`Disjoint (range k) (δ i₀ '' ball 0 1)`, gives the exact clean-interior
condition over the entire stationary source. The proof then actually invokes
`exists_boundaryData_and_move_of_clean_halfDisk_filling` with `k`, its derived
closedness, the constructed restricted chart, the derived full fibers and
diameter avoidance, and that derived interior condition. Thus the resulting
data retain the same original `d`, and the returned global continuous weak
move is the one already constructed from those data.

## The two explicit image bridges: honest remaining scope

`hboundaryImage` states that the prescribed smooth half-disk boundary map
`σ` has its entire geometric boundary in the image of the selected unit-disk
boundary. `hinteriorImage` states that the same original continuous `d` maps
the strict half-disk interior into the selected unit-disk open image.
Neither premise mentions `k`, its range, a collar, a new chart, a normal
preimage equation, or the final weak move. They are genuine selected-disk
comparison conditions, rather than direct encodings of the new conclusions.
They are used at the precise boundary and interior steps described above.

These bridges are nevertheless **not proved by this consumer**, and neither
follows just from a continuous filling with the correct boundary or from the
clearing statement. A compatible actual source parametrization satisfying
the pointwise filling formula and boundary/interior domain properties would
be one way to establish them; no such parametrization is constructed here.
The assumptions assert image inclusions, not injectivity, orientation, a
boundary homeomorphism, or exact parameter matching. The existing raw
boundary germ, shared-curve, clean tangent, corner gauge, old stationary
chart/full fibers, and moving source-chart inputs also remain explicit.

Therefore the theorem correctly eliminates the **new** stationary chart,
formula, full-fiber, closed-map, and clean-interior hypotheses relative to
known finite-clearing output. It does not eliminate the selected-disk image
bridge or all original boundary geometry. The weak move retains intersections
outside its actual moving source patch exactly; it is not a global regular
homotopy, ambient isotopy, or a complete original Whitney/DET theorem.
No mathematical defect or source correction was found necessary.

## Verification environment and provenance

The review used `clearing-environment.json`, not the older boundary-only
environment. Its family/manifold paths and `reference_objects` priority ahead
of the core/reference fallback were retained. The old boundary-realization
`RelativeSmoothGerm` object was explicitly selected, preventing collision
with the homonymous Mathlib foundation candidate.

The new module has fresh first-priority reviewer objects. Its earlier three
consumer prerequisites were taken from this reviewer's already independently
fresh objects after their current source hashes were rechecked. The family
clearing and source-restriction modules use the supplied normal caches in
the recorded explicit scope. No rebuild or hash audit of the full old
boundary/family dependency closure is claimed.
