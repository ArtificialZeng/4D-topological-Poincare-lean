# Actual two-block retained physical boundary

This batch identifies the physical boundary of the **actual ordinary two-block plumbing attachment**. All eight Lean sources are frozen; no canonical proof, reference source, or other research module was modified.

Namespace: `Poincare4D.ActualAttachmentBoundary`. Import terminal: `ActualAttachmentBoundaryAtlas` from this directory, together with the frozen sibling directory `research/marked_adjunction_boundary` on `LEAN_PATH`.

For `p c : Bool`, the definitions are literal subsets of the existing quotient:

```lean
markInterior = {a : OuterTorus | ‖(a.2 : Plane)‖ < normalRadius}
removedChild c = outerMark c '' markInterior
removedParent p = BoundaryTubeMarking.attachMap p '' markInterior
keptChild c = boundarySet c \ removedChild c
keptParent p = boundarySet p \ removedParent p
physicalBoundary p c = childInclusion p c '' keptChild c ∪
  parentInclusion p c '' keptParent p
```

The two markings are actual closed embeddings. Their retained-trace membership is proved equivalent to `‖a.normal‖ = normalRadius`; it is not a compatibility assumption. The generic `MarkedAdjunctionBoundary` theorem then proves membership on each whole quotient branch and the **full disjoint-sum quotient preimage**. In particular the two representatives of every identified trace point have the same membership.

The actual geometric coordinate comparisons are:

- In the child outer collar, original boundary is `time = 0 ∨ normalNorm = r`; the removed subset is `time = 0 ∧ normalNorm < r`. The retained subset is exactly `normalNorm = r`.
- In the genuine parent inward collar, original boundary is exactly `time = 0`. This is proved using the actual collar injectivity and its image avoiding the old retained collar, rather than treating a deformation retraction as a collar.
- In each entire polar edge coordinate domain, the child retained boundary is `normalDeficit = 0`. The parent retained boundary is `signedNormalDeficit ≤ 0 ∧ inwardTime = 0`. The latter uses the actual trace lift and the radius identity, including all transverse parameters.
- These two conditions coincide with normal zero in the actual proved `EdgeFour` half-space model.
- The entire actual Cartesian interior-seam neighborhood has no retained-boundary points, including normal-disk coordinate zero. It is transported through the explicit Euclidean-to-strict-half-space embedding, whose normal coordinate is positive.
- Off the attaching trace, physical boundary agrees with the original block boundary. The transported charts come from `BoundaryCompatibleAtlas.exists_chart`, with its proved whole-source physical-boundary identity.

Terminal contracts (with no geometric compatibility or coverage hypotheses):

```lean
exists_compatible_chart (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
  ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) (EuclideanHalfSpace 4),
    q ∈ e.source ∧ HalfSpaceBoundaryRestriction.Compatible e (physicalBoundary p c)

manifoldBoundary_eq (p c : Bool) :
  letI := boundaryChartedSpace p c
  (𝓡∂ 4).boundary (ActualPlumbingAttachment.Next p c) = physicalBoundary p c
```

`boundaryChartedSpace` uses the existing actual quotient topology and the derived complete coverage. `isManifold_zero` gives the corresponding C⁰ manifold-with-boundary structure. No positive differentiability, required zero framing, finite-tower boundary formula, infinite Casson handle, or Poincaré conclusion is claimed.

## Author verification

Run `python3 research/actual_attachment_boundary/verify.py` from the workspace root. Exact commands, source logs, full public queries, dependencies, and manifests are in `evidence/`. Official Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` compiled all eight complete sources with empty diagnostics. All **51** explicit public declarations were queried: exactly the three standard axioms `propext`, `Classical.choice`, `Quot.sound` were present, with no `sorryAx`. All **8,769** recursively resolved source hashes were unchanged. The author verification is PASS.

This batch consumes the separately authored frozen generic `MarkedAdjunctionBoundary.lean`, SHA256 `7e040f89b006d514d7c04e940c53707c4260f7d1b874bdf0e05eebd052415170`. Independent peer review of the present eight sources is separate from this author gate.

## Frozen source hashes

- `PhysicalBoundaryDefs.lean`: `e48f396125ea489a2476887c4d50aa31c02cf45b4e35676acfd325341533269c`
- `PhysicalBoundaryQuotient.lean`: `d3d01c5b5910d6a05d4de972aeffa003dae951a22beaf3d85f7a2259d3e60be4`
- `CollarBoundaryCoordinates.lean`: `d3facad1ac0dce57808829009b55135689ce3417bdc42a7eb0d0a1067adf89b7`
- `PolarBoundaryCoordinates.lean`: `33031044c911ffa6572896679705e227c3085ce1358005c8060dfdc7e0f5a2b0`
- `InteriorBoundaryCoordinates.lean`: `bf3d17d80b71d7b05fd4e3c6f4339c9e5670e83d5e6de18debdf8f00104917dd`
- `BoundaryChartTransport.lean`: `f83062d830ea3c81256ff26e786fec66c06a531b7753a1bc29fc9304a31b082e`
- `EdgeBoundaryCoordinates.lean`: `0fa731a677aa7f2f6e0488886c0b0cf69e6b5445909b81de11ccc62a2e281ca6`
- `ActualAttachmentBoundaryAtlas.lean`: `5a9d4f363e33326d0e870a1258973fa0dce672e466d4fe14563320af43385e75`
