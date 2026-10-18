# Independent peer review: actual ambient dumbbell straightening

Reviewer: `cell_stretching`; author: `geometry_replacement`. **Independent FINAL PASS**: both fresh complete sources have empty diagnostics, all 16 public declarations use only `propext`, `Classical.choice`, `Quot.sound`; all 5782 actual import-header sources and 5820 tracked hashes are unchanged; forbidden-token and unresolved-import checks are empty. Peer handle `66167` completed with exit0. No author, canonical or reference source was edited. The author FINAL PASS (2 complete sources / 16 public declarations) and normal canonical513 cache were checked before starting this independent gate.

Frozen final sources:

- `WholeChartStraightening.lean`: `aa06e8c761a2cbee49c79ca253cb61490580d722b1fb6a7ed3e1eddc4003ec46`.
- `DumbbellAmbientStraightening.lean`: `63a0b1bc329a9abbb2f87b96c86f1ca1f8506ec91589428dc2e2fb71a899d86b`.

The two entire final sources and all 16 public declarations were read. The actual contracts and proofs in `FlatCellHeightCollar`, the two-cell portion of `FlatSphereStraightening`, and `BrownSchoenflies` were also read. There is no mathematical repair recommendation.

## Generic whole-chart construction

The source is a genuine whole E³ open embedding into an already known standard S³. Compactness of the image of the closed unit ball makes it closed. The open-map frontier-preimage theorem gives its exact sphere preimage; closedness ensures no extra ambient frontier points lie outside that image. Thus the claimed full frontier equality is proved, not assumed.

`FlatCellHeightCollar` constructs the global height from a bounded radial profile, extended constantly outside a compact chart ball, and proves continuity. Its closed height band is exactly a positive-radius annulus, with a genuine spherical product homeomorphism and exact height coordinate. Brown's `exists_side_disks_of_height_collar` is invoked with `Homeomorph.refl S3`. Its essential ambient-sphere hypothesis is therefore satisfied by the same actual standard sphere, not by a homotopy sphere or by a target conclusion. The complementary disk and its complete boundary image are outputs of this theorem.

The new source then proves that the actual cell interior is the strict negative height side, using the full frontier equality. Therefore Brown's nonnegative side is exactly the complement of the actual cell interior. No complementary-ball or Schoenflies conclusion is added as a premise.

For straightening, the first cell is the original whole-chart restriction. The second cell is the constructed complement. Their cover, exact intersection and full shared-boundary predicates are discharged. The previously proved two-cell theorem matches the two boundary parameterizations and uses the actual Alexander extension to correct the **second** cell's parameterization. The first cell remains parameterwise untouched and is sent pointwise to `lowerHemisphere 2`. The result is an ambient homeomorphism, not merely a map or image equality.

## Actual dumbbell consumer

The actual application uses the independently checked `DumbbellWholeChart` open embedding of E³ into the same original S³. Its complete closed-ball and sphere image identities identify Brown's complementary cell with the actual dumbbell exterior and its boundary with the actual original marked S².

The selected ambient homeomorphism is chosen only after a proved actual existence theorem. It retains every `CutDumbbell.sphereBall negative d` parameter. Its inverse, whole boundary, complete tube and both complete feet formulas are derived for that same selected homeomorphism. The tube and feet values go through the original `ballHomeomorph` of the actual joining adjunction, preserving all closed transverse parameters, including edges and seams. The full range-image identities accompany, rather than replace, the pointwise formulas.

The terminal actual theorem requires only the sign. There is no additional chart, complementary disk, ambient homeomorphism, isotopy or standardness hypothesis.

## Reproducibility and scope

```sh
python3 research/dumbbell_ambient_straightening_peer_review/verify.py
```

The peer gate rebuilds both sources in order into its own fresh `objects/`; the actual consumer uses the peer's newly built generic object. No author consumer object or raw external research dependency is used. All 16 public declarations, including both abbreviations, are listed in `evidence/AxiomAudit.lean`. The actual import-header closure and package/configuration/control records are hashed before/after. Exact commands, diagnostic logs, environment, object hashes and the final verdict are under `evidence/`.

This is actual same-S³ dumbbell standardization preserving the full original ball marking. It does not assert that the transported feet-and-tube are a separately fixed Kirby configuration, does not supply parent zero framing or the retained outer Whitehead attaching torus comparison, and does not identify an arbitrary punctured four-manifold with R⁴. In particular the known-S³ Brown application is not circularly applied to the original homotopy four-sphere.
