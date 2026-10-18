# Actual side-boundary atlas on official Lean 4.35.0

`SideBoundaryAtlas.lean` is frozen at SHA-256
`c5b45bed5fbd644ae79042c6163c06ce65c391363ee8a80c71e426674f665541`.
The entire 455-line source was checked directly with official stable Lean
4.35.0, exit 0 with an empty diagnostic log. All **49** named public
declarations were queried with `#print axioms`; only `propext`,
`Classical.choice`, and `Quot.sound` occur. Eight selected source hashes
are unchanged before/after the queries. See `verification.json`,
`declarations.json`, `check.log`, `axioms.log`, and the two source-hash files.
No frozen main module, aggregate, or either finite-tower research source
was edited.

## Exact object and conclusion

Namespace: `Poincare4D.CompactPlumbingAtlas`.

`Side negative` is the **existing actual subtype**
`GlobalPlumbingInwardHeight.sideBoundary negative`, namely the actual
boundary complement of the intrinsic interior, with the **entire retained
compact outer collar removed**. This is an open part of the actual boundary;
the source does not assert that this side is compact.

The endpoints are:

* `chartedSpaceSide negative : ChartedSpace E3 (Side negative)`, where
  `E3 = EuclideanSpace ℝ (Fin 3)`;
* `exists_euclidean_chart negative x`, giving an actual open `U : Set E3`
  and an actual `f : U → Side negative` which is an open embedding and whose
  range contains the prescribed point `x`.

The atlas uses the inherited subspace topology. No coverage, local
injectivity, openness, or boundary-manifold statement is an input field.

## Complete coverage and actual coordinates

Write `r=1/8`, `R=1/4`. There are three families, including **both** seam
indices and **arbitrary** real angular centres:

1. The actual local lateral map has coordinates
   `σ ∈ (-(R-r),R-r)` and two unit-circle phases. Its physical coordinates are
   `((r+max σ 0)•phase₁, (r+max (-σ) 0)•phase₂)`.
   Both physical norms are strictly less than `R`. This includes the actual
   concave corner at both norms equal to `r`; it is not limited to the
   previously studied generator path.
2. The outside base is the open planar set
   `‖z‖<2`, `dist z 1>R`, `dist z (-1)>R`, with the normal on the actual
   radius-`r` sphere. It maps by the existing actual outside boundary chart.
3. For each hole, the full actual boundary seam chart has base in the open
   annulus `(R-1/32,R+1/32)` and normal on the radius-`r` sphere. Its entire
   image avoids the retained collar: the low part lies in the local patch,
   and the high base norm is at most `1+R+1/32<2`.

`localBoundary_region_or_port` proves that a local boundary point either has
both physical norms strictly less than `R` or is an actual marked port with
normal norm exactly `r`. This uses the physical closed-cross inequalities,
not a presumed normal form for the global boundary. For the right port it
uses the actual signed swap and its actual coordinate twist.

`outsideSide_region_or_port` proves that an outside representative of a
side point has base norm `<2` and normal norm exactly `r`. Its two hole
distances are at least `R`; either both are strict or equality gives a true
marked port. `sideBoundary_covered` then uses the actual boundary quotient
surjection and the existing exact port-to-seam formulas to cover **every**
side point. Overlapping chart images are allowed.

Each circle is replaced by `phaseWindow c` or `radiusWindow r hr c` on
`(-π,π)`. Every phase is attained at the zero window coordinate by choosing
its actual complex argument as centre. No globally continuous argument is
claimed. `localSourceHomeomorph` and `planarSourceHomeomorph` are actual
homeomorphisms from open subsets of `ℝ×(ℝ×ℝ)` to these product coordinate
domains. A continuous linear equivalence changes this model to `E3`.

All full angular maps and actual boundary charts are open embeddings.
Their images lie in `Side`; the actual inclusion of `Side` into the
boundary is itself an open embedding. Cancellation through that inclusion
therefore proves `isOpenEmbedding_chartMap`. The atlas and its coverage
are assembled from these proved maps.

## Scope still missing

This is a topological three-dimensional atlas on the entire specified
side boundary. It is **not** an atlas on the retained outer marking or its
old outer corner, and it does not assert a whole compact four-manifold
with boundary, smooth coordinate compatibility, attachment framing, or
an infinite Casson-handle recognition result. The actual inward collar
can consume this side atlas to obtain half-space charts near this side;
that separate product/model-change consumer is not proved by this file.

## Reproduction

From `stable435/formal`, with the official `lean-4.35.0-darwin_aarch64/bin`
on `PATH`:

```sh
lake env lean --root=../../research/compact_plumbing_atlas \
  ../../research/compact_plumbing_atlas/SideBoundaryAtlas.lean \
  -o ../../research/compact_plumbing_atlas/SideBoundaryAtlas.olean
```

Add the research folder to `LEAN_PATH` before the audit (or a consumer):

```sh
export LEAN_PATH="$PWD/../../research/compact_plumbing_atlas${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root=../../research/compact_plumbing_atlas \
  ../../research/compact_plumbing_atlas/AxiomAudit.lean
```

Any promotion into the main source collection still requires its separate
whole-project gate and a fresh independent semantic/kernel audit.
