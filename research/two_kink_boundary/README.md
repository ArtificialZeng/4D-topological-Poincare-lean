# Actual two-kink physical boundary and compatible atlas

These four new sources identify the physical boundary of the literal
`TwoKinkPlumbing.Space sign` with the boundary of a constructed Mathlib H4
atlas, for every `sign : Bool → Bool`. The six frozen sources in
`research/two_kink_atlas` are imported without modification.

## Literal sets and complete quotient preimages

`TwoKinkBoundaryDefs` defines the local retained set as the disjoint union
of the old actual local lateral boundaries. Its explicit `localBoundary_iff`
reads both physical coordinate norms as at least r = 1/8. On the closed
physical cross this includes the genuine concave lateral corner and the
port edges, while strictly normal-interior port points are not boundary.

The new outside retained set is the complement of
`‖base‖ < 3 ∧ ‖normal‖ < r`. `outsideBoundary_iff` proves that it is exactly
the union of the outer base face `‖base‖ = 3` and the normal face
`‖normal‖ = r` inside the actual four-holed outside piece.

`boundarySet sign` is the literal union of the quotient images of these
retained local and outside sets. For every one of the four actual signed
ports, both branch predicates are proved equivalent to `‖normal‖ = r`.
`MarkedAdjunctionBoundary` then gives exact membership under both branch
inclusions and the full disjoint-sum preimage:

```
adjunctionMk ⁻¹' boundarySet =
  Sum.inl '' localBoundary ∪ Sum.inr '' outsideBoundary
```

Thus no additional representatives arrive through the trace. Closedness is
proved directly from this full preimage and the actual quotient topology;
no compactness or differentiable boundary theorem is used for that step.

## Entire-source coordinate identification

`TwoKinkBoundaryLocal` pulls the disjoint union of the two old physical
boundaries back through the actual model homeomorphism. Old compatible
charts are transported to that model. Quotient induction checks that the
already proved common-annulus maps preserve literal boundary membership
on every representative. The local representatives use the exact old and
new branch membership theorems. On the annular outside representatives,
both base norms are strictly below three, the normal coordinate is
unchanged, and both predicates reduce to the same normal-radius condition.

`TwoKinkBoundaryOutside` checks the full domains of the remaining outside
windows. Both base coordinates in an inner translated window are strictly
below three; the normal coordinate is unchanged. In the outer window both
base and normal coordinates are identical. This last check includes the
outer/normal corner, not only the centre of a selected chart.

`TwoKinkBoundaryAtlas` exhausts the actual quotient representatives. It
constructs charts with `HalfSpaceBoundaryRestriction.Compatible` on their
entire sources, selects the resulting atlas, and proves:

* `chosenChart_normal_zero_iff sign x y hy` for every point `y` in that
  chart source;
* `isBoundaryPoint_iff sign x`;
* `manifoldBoundary_eq sign`: the Mathlib boundary is exactly the literal
  `boundarySet sign`;
* `manifoldInterior_eq sign`: the Mathlib interior is its actual complement;
* `isManifold_zero sign`.

No target boundary identification, atlas, source-coverage assertion or local
neighborhood conclusion is an extra hypothesis.

## Verification and scope

All four proof sources are frozen. `verify.py` checks each entire source
with official Lean 4.35.0 in dependency order, queries all 42 public
declarations, and records before/after hashes of the actual recursively
resolved source closure. See `evidence/verification.json` and the full logs.

The result is a topological boundary identification and a compatible H4
atlas on the genuine compact two-kink quotient. It does not assert a
positive smooth structure, orientation/framing data, handle standardness,
or a Casson-handle theorem. No canonical, original reference, frozen port,
or frozen six-source atlas proof was edited.
