# Actual lateral boundary coordinates, including the plumbing corner

`formal435/Poincare4D/LocalPlumbingBoundary.lean` constructs a genuine homeomorphism for every `0 < r < R`:

```text
(-(R-r), R-r) × sphere(0:Complex,1) × sphere(0:Complex,1)
    ≃ₜ lateralSet r R.
```

The target is the physical set of pairs whose two norms are at least `r`, strictly less than `R`, and at least one of whose norms equals `r`. `lateralSet_iff` proves equivalently that it is the portion of the actual closed crossing with both coordinate norms at least `r` and both strictly below `R`. Thus the concave corner where both norms equal `r` is included, while the outer ports are excluded.

## Actual coordinate formulas

For radius-difference coordinate `s` in the open interval `(-(R-r), R-r)` and unit phases `u,v`, the forward coordinates are

```text
((r+max(s,0)) u, (r+max(-s,0)) v).
```

`radius_difference` proves that the two radii differ by exactly `s`. `radii_bounds` proves positivity, the strict outer radius bounds, and that one radius equals `r`. Norms of the actual forward points are proved equal to these radii.

The inverse is the actual radius difference together with the two normalized phases:

```text
(|z|-|w|, |z|⁻¹ z, |w|⁻¹ w).
```

All divisions are safe because the proved lower bound `r>0` gives positive coordinate norms. Both inverse identities are proved by the two alternatives `|z|=r` or `|w|=r`. Joint continuity of the forward map follows from continuity of `max` and scalar multiplication, including at `s=0`; no artificial smoothing of the corner is used. Joint inverse continuity follows from continuous reciprocal of the two everywhere nonzero norm functions. These facts construct `lateralHomeomorph`; no homeomorphism or manifold conclusion is assumed.

## Actual map to the global boundary

At the fixed physical plumbing radii `normalRadius=1/8` and `portRadius=1/4`, the target is included in the physical closed crossing, sent through the inverse of the actual closed-plumbing homeomorphism, and then through the actual global local-piece inclusion. `lateralLocal_mem_boundary` proves that it lies in the shared `GlobalPlumbingBoundaryDefs.boundarySet`, the actual complement of the intrinsic interior.

The local window consists of closed-plumbing points whose **two** physical coordinate norms are strictly below `portRadius`. It is open in the local piece, and every actual left or signed-right port is excluded because one coordinate norm there equals `portRadius`. The full preimage under the global quotient of the local-window image is proved to be exactly its `Sum.inl` image. The quotient topology therefore makes that image open in the whole global space.

`range_boundaryChart` identifies the range of the actual coordinate map exactly with the inverse image of this open image in the actual boundary subspace. The reverse inclusion is proved from closed-crossing membership and failure of the intrinsic local-good predicate, which force one coordinate norm to equal `normalRadius`. The map is an actual embedding by composition and codomain restriction. Thus `isOpenEmbedding_boundaryChart` proves an actual open embedding in the boundary's original relative topology.

The phase factors remain genuine unit circles. This module does not replace them by real coordinate planes, assert a complete three-dimensional boundary atlas, introduce a rounded smooth structure, or establish a framing comparison.

## Verification

Lean 4.35.0-rc3 built the frozen module with 3423 jobs, no warnings and no errors. All 37 public declarations were queried for axioms and use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or additional axiom. Source SHA256: `48ffe4fdeaf69ff86759d41c1e84f1e8236fcf5bff5c084b2ac0246c31189489`.

The commands, logs, list of checked declarations, and unchanged before/after hashes of this module and five geometric dependencies are recorded in `build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log`. No earlier source or aggregate was changed.
