# Same-fold homeomorphism off the cut

These four sources prove an actual homeomorphism for the original parent folding map and its full physical boundary restriction. They use the ordinary canonical imports at baseline 487; no project or upstream source is changed.

| Source | Public declarations | Content |
| --- | ---: | --- |
| `CutFoldAway.lean` | 18 | Restrict the original quotient fold to the open complement of the cut. The complete fiber formula proves injectivity; quotient restriction proves it is a homeomorphism. Transport the same map through the actual cut-ball homeomorphism. |
| `HalfRoofBoundary.lean` | 3 | Identify the true convex half-disk interior and prove that, away from the imaginary cut plane, collar time one is exactly the original outer base boundary. |
| `FoldBoundaryRecognition.lean` | 7 | Read the actual extended-cross gauge on every local and half-outside representative. Prove ball-sphere membership iff original physical boundary membership for every off-cut quotient point. |
| `FoldBoundaryHomeomorph.lean` | 20 | Restrict the same fold to an actual homeomorphism from S3 minus both complete feet to the original physical BoundarySpace minus the complete cut. |

The final namespace is `Poincare4D.CutFoldBoundaryHomeomorph`.

The stable consumer interface is:

- `sphereAway negative` is the open subset of the actual S3 on which `sphereFold negative` avoids the original `cutSet negative`.
- `sphereAway_eq_compl_feet` identifies it with the complement of the ranges of the two complete `CutParentCocore.sphereCocore` maps, with every co-core parameter retained.
- `boundarySpaceAway negative` is the open subset of literal `GlobalPlumbingBoundaryDefs.BoundarySpace negative` that avoids the original cut.
- `foldAwayBoundaryHomeomorph negative : sphereAway negative ≃ₜ boundarySpaceAway negative` is the same original folding map.
- `foldAwayBoundaryHomeomorph_apply` gives its underlying `Space` value exactly as `sphereFold negative p`.
- `sphereFold_foldAwayBoundaryHomeomorph_symm` proves that the inverse folds back to every original target point.

`cutBall_boundary_iff` is established on all actual quotient representatives. Its hypothesis excludes the entire original cut; it is not restricted to the generator tube or a selected family.

## Verification

`source-freeze.json` records the four immutable proof hashes and the declaration count 48 = 18 + 3 + 7 + 20. `verify.py` rebuilds all four sources into fresh `objects/`, queries all 48 public declarations, checks recursive actual import-header source hashes before and after, and records official Lean 4.35.0, forbidden-token and unresolved-import checks. Its terminal record is `evidence/verification.json`.

## Scope

This is the actual off-cut fold and full physical-boundary homeomorphism. It does not establish a global collar, ambient standard position, an ambient isotopy, a Kirby framing comparison, or the final original theorem.
