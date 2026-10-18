# Independent semantic and kernel audit: boundary definitions and seam charts

**Result: pass within the stated scope.** I found no substantive defect in the frozen `GlobalPlumbingBoundaryDefs.lean` or `GlobalPlumbingBoundarySeam.lean`. I read their constructions and complete proofs, including the private coordinate-recovery and full-preimage arguments, rather than relying only on their public signatures. I did not edit either source or its dependencies.

The checked source hashes are:

| Source | SHA256 |
| --- | --- |
| `GlobalPlumbingBoundaryDefs.lean` | `0636449399c2f5f772c7b94417f099c3b35fd30049ba42cc58c51b46b8a85fd3` |
| `GlobalPlumbingBoundarySeam.lean` | `594f1d9e6768d2f03d346fb80d706636f9a5117aaf3c9e2035b342ab54a11afa` |

## The actual complement and its quotient topology

`boundarySet` is literally the complement of the previously constructed intrinsic open `interiorSet` in the actual compact global plumbing quotient. `BoundarySpace` has the inherited subspace topology. The two piece boundary predicates are the corresponding complements of `localGood` and `outsideGood`. The already proved exact interior-membership equivalences are negated to prove the exact boundary-membership equivalences; no boundary-manifold statement is used.

All three boundary subsets are closed in the respective existing compact spaces, so their compactness instances are derived. The actual boundary is Hausdorff as a subtype of the existing Hausdorff global quotient. `boundaryMk` is the sum of the actual local- and outside-boundary inclusions. Its continuity is proved from continuity of those actual piece inclusions. Its surjectivity is constructed by lifting an arbitrary boundary value through the original global quotient map, inspecting its actual summand, and using the exact membership equivalence to prove that the lifted point belongs to that summand's boundary.

The invocation of `IsQuotientMap.of_surjective_continuous` is justified by these real instances. In the reference library its proof is the closed-map theorem for a continuous map from a compact source to a Hausdorff target, followed by the continuous-surjective closed-map quotient criterion (`Mathlib/Topology/Separation/Hausdorff.lean`, lines 682–694 in the checked dependency). It does **not** assume that an arbitrary continuous surjection is quotient or that this particular map is proper. The independent audit file explicitly reconstructs the actual sum-source compactness, target Hausdorffness, closed-map proof, and quotient-map proof.

## A new normal-sphere seam source

The seam source is defined by a strict base annulus of width `1/32` about `portRadius=1/4` and normal norm **equal** to `normalRadius=1/8`. It is a new source with its actual induced topology, rather than a restriction of the intrinsic-interior source, whose normal inequality is strict. `sourceHomeomorph` proves an actual homeomorphism from this new source to the open planar annulus times the actual normal sphere. Its two inverses are literal coordinate splitting/recombination, and both directions are proved continuous.

The lower source piece has base norm at most the port radius and enters the actual marked closed local tube. The higher piece has base norm at least the port radius and enters the actual outside product after translation by the chosen hole center. Bounds on the annulus prove that this translated point really belongs to the outside base and misses the other open hole. Both pieces are closed in the new source and cover it. At their common base radius, the two maps agree by the actual global port coherence. The closed-piece pasting proof therefore proves continuity of their actual combined map.

The right branch really uses the signed coordinate swap in the physical closed-plumbing realization. The inverse-coordinate proofs undo that exact involution. The source's base norm is strictly greater than the normal radius, so a local point in these coordinates cannot meet the opposite local port. The two hole centers have distance two; the annulus bounds similarly exclude accidental association with the opposite outside port. The actual cell/lower equality criterion is used in the mixed-branch injectivity proof. Thus injectivity is a proved consequence of the actual quotient geometry.

The map is proved to lie in the actual boundary complement. In the local piece its base coordinate has norm greater than the normal radius while its normal coordinate has norm equal to that radius, which defeats both alternatives of `localGood`. In the outside piece the normal equality defeats the strict normal inequality in `outsideGood`. The codomain restriction to `BoundarySpace` consequently uses a proved membership condition.

## Whole-boundary relative openness

The key obligation is handled explicitly. For a local **boundary** point whose reconstructed base lies in the annulus, failure of `localGood` gives lower bounds of the normal radius on both physical coordinate norms. Closed-crossing membership and the reconstructed base norm being strictly larger than the normal radius force the other coordinate norm to be at most that radius, hence equal to it. The signed-right case is proved separately with the actual norm-preserving swap.

For an outside **boundary** point whose translated base lies in the annulus, the existing normal disk gives the upper bound. If its normal norm were strictly smaller, the annulus's upper radius and the center norm one would also force its original base norm strictly below three. That would make it `outsideGood`, contradicting its actual boundary membership. This proves the normal equality without silently adding it as a hypothesis or accidentally allowing the remote radius-three outer face.

For an arbitrary ambient set `O`, the private theorems `preimage_boundary_local` and `preimage_boundary_outside` identify the **entire** preimages of

```text
boundarySeamMap '' (Subtype.val ⁻¹' O)
```

in the two boundary pieces with the corresponding continuous coordinate preimages of

```text
O ∩ Prod.fst ⁻¹' baseAnnulus.
```

The forward directions use the actual coordinate-recovery proofs, including mixed-summand collisions. The reverse directions use the just-proved forced normal equality and the actual reconstruction theorems. Consequently these are equalities of full preimages, not only inclusions of the displayed chart pieces.

An arbitrary relatively open source subset is represented as an ambient open preimage. The displayed intersection is then open, and both full boundary-piece preimages are open by continuity. The actual `boundaryMk` quotient topology promotes this to openness in the **whole** boundary subspace. Continuity, injectivity, and this open-map proof establish `isOpenEmbedding_boundarySeamMap`. The product version `boundarySeamChart` is its composition with the inverse of the proved source homeomorphism. The endpoint port-range theorems use actual marked coordinates with normal norm equal to the radius, for both local and outside descriptions.

## Independent checks and precise scope

Both frozen sources were independently run directly through Lean 4.35.0-rc3. Both commands exited zero with empty diagnostics: no warnings or errors. Eight selected public declarations, including the actual boundary quotient, the source homeomorphism, actual boundary membership, open-map proof, both open embeddings, and both actual port-range theorems, were independently queried for axioms. Only `propext`, `Classical.choice`, and `Quot.sound` occur; no `sorryAx` or additional axiom occurs. Hashes of both reviewed sources and three foundational geometric dependencies remained unchanged before and after every check.

Evidence is in `research/global_plumbing_boundary_seam_semantic/`: `KernelAudit.lean`, `defs-kernel.log/json`, `seam-kernel.log/json`, and `axioms.log/json`. These are fresh independent source checks, separate from the author's existing full-public audit.

The proved result is an actual compact-boundary complement with a genuine two-piece quotient presentation and genuine open seam embeddings modeled on an annulus times a normal circle. These modules by themselves do not assert a full three-dimensional Euclidean boundary atlas, a smooth or rounded compact four-manifold structure, or a global framing comparison. The term “boundary” here retains its explicit complement definition; no separate recognition theorem identifying it with the boundary of a pre-assumed manifold is inserted.
