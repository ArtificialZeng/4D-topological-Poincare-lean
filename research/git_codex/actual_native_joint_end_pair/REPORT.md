# Actual native end pairs for the global joint family

Task: `ACTUAL-NATIVE-JOINT-END-PAIR`. Status: author verification; no independent
semantic acceptance or increase in the original theorem's completion is claimed.

## Exact result

`Poincare4D.ActualNativeJointEndPair.nativeBottomGlobalPairHomeomorph` and
`nativeTopGlobalPairHomeomorph` take only the original
`A : JointRoundings F c η`, an original bottom/top critical point, and the original
ambient topological classes (including `T2Space P`). Their literal source is

```
(range (nativeBottomPoint A p) ∩ {w | g w ≤ c - A.b / 4})
  ∪ range (fun originalCell =>
      bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
        (parameters (bottomCut A p) originalCell))
```

and their literal target is

```
range (nativeBottomPoint A p) ∩
  {w | ActualJointGlobalRegularFamily.normalizedFamily A (w, 0) ≤ 0}.
```

The top theorem has the corresponding original top chart and top half-cell.
The whole original cut half-cell is retained, with its unchanged original
parameters, extent and closed handle. The same original physical `R₂` region
appears in source and target. The result is an actual homeomorphism of these
subspaces of the same original capped W.

## Three discharged obligations

1. `bottomCut_quarter` / `topCut_quarter` derive the original physical cut
   `δ = A.b/4` directly from `A.cut.δ_eq` and `A.cut_eq`. No altered cut is used.
2. Every point of the entire original native `R₂` region lies in the original
   `bottomBoxCore` / `topBoxCore`, hence in the original whole-handle `oldMap`.
   Original `oldMaps_separated` and `kernel_subset_oldMap` then exclude every
   other interior/bottom/top kernel; each other correction is explicitly zero.
   The already proved finite-patch locality theorem selects the original
   correction. Its actual `correction_on_core` formula, `p.property` and the
   original `A.ratiosB/T` prove
   `normalizedFamily A (nativePoint z,s) = originalEndFamily s (nativePoint z)`
   for **every real s**, including all physical boundary points.
   No equality, support-disjointness, whole-pair or end-identification assumption
   is supplied by the caller.
3. The prior literal native pair is transported along the proved source/target
   set equalities. Thus the target is the actual global joint normalized family,
   not merely the selected local correction.

`NativeGlobalRelative` additionally supplies the actual native application
formula, full bottom-zero/top-one equivalence, deep fixedness and exact
identity on the original physical `R₂` seam. The latter two use the internally
produced original model support bounds, with no caller-supplied support radius.

## Mathematical provenance and dependencies

This is the finite native boundary-crossing consumer of the project's original
Morse half-handle construction. No new classical smoothing, disk embedding,
Whitney, cancellation or recognition theorem is asserted or assumed here.
The arithmetic normalization and finite correction selection are proved in
the new source from the existing definitions.

- Literal original bounded end pair: proof `88eaeab3869935ddcf3166116580014b0e80960c`.
- Original three-stratum finite joint patch: `5f67fa59c305396f125404f65bdc7f16c5acd2b6`.
- The actual `NormalizedRegularFamily` producer is consumed from root's
  author-compiled source; its exact current SHA-256 is in `verification.json`.
  Its proof commit is not invented if the source has not yet been committed.
- Existing numerical/model inputs, including DS073, are imported through the
  prior literal pair rather than recomputed.

## Verification and boundary

`compile.py` records actual official Lean 4.35.0 source compilation commands,
source hashes, exit statuses and logs. `Audit.lean` checks all declarations
owned by the three mathematical modules, including private/generated names,
for transitive axioms restricted to `propext`, `Classical.choice`, `Quot.sound`,
and rejects custom axioms, unsafe/partial declarations and implementedBy.

The next consumer is finite original-chart pasting with the original interior
pair. No entire-upper-sublevel comparison, 2/3 cancellation, proper product,
Casson standardness, DET or original Poincaré theorem is proved by this package.
No architecture or progress percentage was modified.
