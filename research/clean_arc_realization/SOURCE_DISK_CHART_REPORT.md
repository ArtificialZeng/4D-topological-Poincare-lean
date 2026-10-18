# Actual normalized disk source chart

`SourceDiskSide.lean` and `SourceDiskHalfPlaneChart.lean` construct the half-plane source chart previously left as a geometric input to `ActualArcDiskClearing`.

The highest terminal is

`Poincare4D.CleanArcRealization.exists_normalized_disk_halfplane_chart σ hσ α hα haxis hsource hinside hb htrans`.

Here `σ` is the same actual source normalization already constructed, not a newly selected one. Its whole map is smooth; `σ(t)=α(t)`; its source contains the closed central arc; `α([0,1))` is genuinely in the open unit disk; `σ(1+i*u)` lies on the actual unit circle for every real parameter; and the actual derivative of `t ↦ normSq(α(t))` at the endpoint is nonzero. The actual finite-obstacle source-arc construction supplies a positive radial derivative, so it can discharge this last hypothesis. One may simply set `α(t):=σ(t)` to consume the same existing normalization.

No disk-side inequality or half-plane chart is supplied as a hypothesis to this terminal.

It constructs `d : OpenPartialHomeomorph UnitSourceDisk SourceHalfPlane` and proves:

- for every original disk point `p` in `d.source`, `σ (d p).val = p.val`;
- for every `t∈[0,1]`, there is the actual disk point with value `α(t)`, lying in `d.source`, and its coordinate is exactly the original real parameter `t`.

## Actual side proof

The sign of the radial derivative is derived from the curve being inside on the left and the actual derivative being nonzero. A negative derivative would make the squared norm decrease toward the endpoint, contradicting the actual interior values.

The positive derivative of the squared norm in the real direction remains positive on a genuine two-dimensional neighborhood of the endpoint. On every horizontal slice, the mean-value theorem gives strict monotonicity. The literal full boundary formula fixes the value at real coordinate one. Consequently the actual inequality is proved in both directions:

`norm(σ z) ≤ 1 ↔ z.re ≤ 1`.

This endpoint neighborhood is joined to the open set of genuine interior points with `z.re<1`. Their union is one open neighborhood of the entire central arc on which the same side equivalence holds.

`pairRestriction` restricts the actual partial homeomorphism to the corresponding closed sides. Its source and target are genuinely open in the two closed subspaces, and both maps, inverse identities and relative continuity are proved. The actual disk-to-half-plane chart is its inverse.

## Verification

`evidence-source-disk-chart/verification.json` records fresh whole-source objects for both sources and three selected terminal axiom queries. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. `source-freeze-source-disk-chart.json` gives both exact hashes. These are bounded research checks, not an all-public or recursive-header audit.

All previously frozen proof sources and the tracked direct dependencies remain unchanged. The source-arc selection avoiding finite obstacles and the ultimate composition with whole-source normal-data preservation belong to the root's separate consumers. This batch does not claim arbitrary ambient-manifold realization, framing, or completion of Freedman Lemma 3.1 or the original Poincaré theorem.
