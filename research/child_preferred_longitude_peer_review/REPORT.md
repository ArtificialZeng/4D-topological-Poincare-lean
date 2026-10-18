# Independent review: actual normal winding and peripheral homotopies

**FINAL PASS. No defect was found within the exact stated scope.**

Reviewer: `supported_avoidance`, independent of all three sources authored by `geometry_replacement`. Every definition and proof body in the final frozen files was read. No author proof, canonical source or frozen dependency was modified. The directory name is a roadmap label: these files expressly do not define a preferred longitude or claim a preferred framing result.

## Frozen sources

| Source | Public declarations | SHA256 |
|---|---:|---|
| `NormalLoopClassification.lean` | 4 | `ecef550f5676f7bfa03cfc501544a78f4abe4727a450787cea0cc5d03f748cb9` |
| `BoundaryNormalHomotopy.lean` | 4 | `ecc942946811e9a6fd7ba092e5ebf75173688d7eff03900593a907d0a826c241` |
| `ActualPeripheralHomotopy.lean` | 7 | `d0cf702c5635ce392db5e2b66e6de4e9af322a890f6c1fd22bfc29574a6f77b3` |

The actual source paths are in `research/child_preferred_longitude`. Their hashes match the final author manifest and final author PASS. `read-source-hashes.json` records the independently read final bodies before the fresh gate; the final gate status is in `evidence/verification.json`.

## Native winding classification

`normalCoordinates` is the composite of the existing explicit polar homeomorphism of the actual punctured closed normal disk with the existing actual complex-phase/circle homeomorphism. Its radial coordinate is the actual norm in `Ioc 0 r`; its angular coordinate is the actual `normalAngle`. It is not an abstract homotopy equivalence asserted as input.

The forward implication from equality of native winding to based path homotopy first uses the actual `AddCircle.windingNumberIso` injectivity on the angular loop classes. The radial interval is convex and receives a genuine `ContractibleSpace` instance from convexity, with the actual radial coordinate of the given basepoint as its nonempty witness. Therefore there is no accidental assumption that `Ioc 0 r` or the punctured disk is nonempty for arbitrary nonpositive `r`: a specified punctured-disk basepoint supplies exactly the needed witness.

The product fundamental-group equivalence for a simply connected first factor then recovers equality of the full polar loop classes. The wrapped group equality is taken back to path-quotient equality using `End.asHom`, and `Quotient.exact` gives actual based path homotopy. Mapping through the actual inverse homeomorphism and proving both round trips pointwise returns a homotopy of the original paths, with the same fixed endpoints. The reverse implication uses the already proved homotopy invariance of the native winding. No equality of free loops is silently upgraded to equality of based loops.

## Actual boundary homotopies

`loopOfMap` uses the actual `basedPathCircleHomeomorph`, not just a homotopy type. `pathToCircle_loopOfMap` proves the original circle map is recovered exactly. The input equalities `α 0 = w` and `β 0 = w` specify the common basepoint required for the loop-classification theorem.

The based path homotopy is transported by the existing continuous actual `pathToCircle` construction to an actual continuous circle-map homotopy. Its codomain throughout is `PuncturedDisk r`; both nonvanishing and the closed normal-radius bound hold there by type. The sphere-3 boundary map is formed using the actual radius-3 `BoundaryTubeMarking.circleCoordinate`. The final returned Plane-valued map is the composite of that punctured-disk-valued homotopy with the actual subtype inclusion. Its nonzero property follows for every time and boundary point from the punctured-disk predicate; the endpoint formulas use the homotopy endpoint equalities. Thus neither a nonvanishing homotopy nor its endpoint identities are supplied as desired conclusions.

## Actual core-complement peripheral curves

`outerMark_not_mem_core` is proved for every actual outer base point and every nonzero normal parameter. It uses the full existing actual push-off/core source-pair classification. A contrary core membership would force the outer source point, of norm 3, to be one of the actual port centers, of norm 1. The contradiction does not merely exclude zero normal coordinates in a formal product: it excludes membership in the entire image of the actual immersed global core, including all quotient identifications.

`peripheralParallel` is then an actual continuous circle map into the subtype complement of that entire core image. Its base coordinate is the inverse actual outer-circle coordinate and its normal coordinate is the given actual punctured-disk circle map. It is injective because equality under the actual outer marking recovers the base coordinate; the existing actual outer marking is a closed embedding. Compactness of the circle and the actual target's Hausdorff topology give the claimed closed embedding. No desired manifold or tubular-neighborhood conclusion is assumed.

`peripheralParallels_homotopic` constructs the joint map explicitly by inserting each value of the punctured-normal homotopy into the actual outer marking. Every point remains in the actual core complement by the previously proved whole-outer-mark avoidance lemma. Continuity and both endpoint formulas are proved for that actual subtype-valued map. The last theorem applies the native winding classification to produce this homotopy. The result is an actual homotopy of peripheral curves in the actual core complement; it is not merely an equality in an abstract circle model.

## Fresh independent gate

The peer checker was adapted into this unique directory with exact per-file public-count checks. It freshly compiled all three whole sources, in order, into this directory's `objects`. The only research object path in `LEAN_PATH` was that fresh peer path, followed by the canonical official environment; no author research object was loaded. There are no new raw research dependencies beyond the three reviewed sources.

Official Lean 4.35.0 was used, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All three whole-source compilations returned exit 0 with empty diagnostics. All **15** named public declarations (4 + 4 + 7) were queried with whitespace/attribute-tolerant parsing. Only `propext`, `Classical.choice` and `Quot.sound` occur. No forbidden proof tokens or unresolved imports were found.

All **4984** actual recursively parsed import-header source hashes and **38** additional configuration, manifest and checker/read-record hashes were identical before and after, giving **5022** tracked hashes in total. All three source hashes match the final freeze. Full logs, commands, environment, declaration list, axiom output and before/after hashes are in `evidence/`.

Reproduce from the workspace root:

```sh
python3 research/child_preferred_longitude_peer_review/verify.py
```

The canonical peer gate result is `evidence/verification.json`.

## Exact scope and limits

The based loops in the actual punctured normal disk are completely classified by their native winding. For the actual peripheral curves, equality of that native winding gives a homotopy in the actual core complement. The converse classification of curve homotopy in the whole core complement is not proved here. No ambient isotopy, extension to an ambient homeomorphism, finite-multiple-kink version, preferred longitude definition, required zero framing, Kirby framing comparison, Casson-handle standardness or full Poincare result is asserted.
