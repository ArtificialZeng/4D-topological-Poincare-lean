# Independent audit: ParametricCirclePasting

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/ParametricCirclePasting.lean`.
SHA-256: `69fdb3bfc44068a293edafc14df8ac76bbdc84a2867bc7d76f2f3efbaed4d0d3`.

## Actual family and complete face conditions

The inputs are actual jointly continuous maps `F,G : C(I × B,X)`, with
equalities `F(0,b)=G(0,b)` and `F(1,b)=G(1,b)` for every transverse parameter
`b`. Thus the hypotheses concern both complete faces, not only a single
central curve or transverse origin.

`slice F b` is the actual interval slice. `returnPath` reverses the actual
`G` slice and uses the two face equalities only to cast its endpoints to
`F(1,b)` and `F(0,b)`. The underlying map remains the reversed `G` slice.
`closedPath` concatenates the `F` slice with this return path. Its base
point may vary with `b`; no fixed-base path-space topology is silently
assumed for this varying family.

The proof of `continuous_closed_family` uses the upstream actual
`Path.trans_continuous_family`, whose endpoints are allowed to depend on
the family parameter. That theorem glues the two reparameterized path
halves at their common actual endpoint. Thus continuity is joint in time
and transverse parameter.

## Product quotient and absence of compactness assumptions

The audit also read the implementation of
`unitInterval_to_loopCircle_prod_quotient` in the reference
`External/CanonicalTopology/Topology/LoopSpace/BasedCircle.lean`.

The actual map from the compact unit interval to the actual quotient
circle is continuous, surjective, and proper. Its product with the
identity of an arbitrary topological space `B` is proved proper. The
resulting closed continuous surjection is therefore a quotient map. The
theorem has only `[TopologicalSpace B]`; it does not use `CompactSpace B`,
local compactness of `B`, or any separation property of `B`.

`continuous_circle_family` descends the actual continuous closed family
through this product quotient. `pathToCircle_coe` identifies its pullback
with the closed family on the whole closed unit interval, including both
identified endpoints. The proof therefore establishes continuity on
`B × loopCircle`, rather than separate continuity of its circle slices.

`circleMap` swaps the two product factors to obtain the advertised
`loopCircle × B` domain. `circleMap_interval` and `circleMap_zero` retain
the exact original interval parameter and actual varying base point.
Uniqueness follows from actual interval-to-circle surjectivity, and
`circleMap_natural` respects actual composition with an arbitrary
continuous target map.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 elaboration of the frozen source: exit 0,
  empty diagnostic log, hence no warnings.
- Eight meaningful endpoint `#print axioms` queries: exit 0; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Target source, upstream Rotation and BasedCircle, and the actual
  Mathlib Path source were hashed before and after. All four hashes are
  unchanged.
- No Lean source was edited and no new theory was added during the audit.

Evidence: `research/parametric_circle_pasting_semantic/`, containing
`AxiomAudit.lean`, `axioms.log`, `direct-source.log`, the query list,
before/after hash snapshots, and verification metadata.

Queried endpoints: `continuous_closed_family`, `continuous_circle_family`,
`rawCircleMap`, `circleMap`, `circleMap_interval`, `circleMap_zero`,
`circleMap_unique`, and `circleMap_natural`.

## Scope

The result supplies an actual jointly continuous circle family from
actual complete face equalities. It asserts neither injectivity nor
openness, a disk-bundle structure, a periodic tubular neighborhood, or
an attaching framing. Those conclusions do not follow from continuous
pasting alone and are not present in the contracts.
