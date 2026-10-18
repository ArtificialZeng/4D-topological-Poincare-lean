# Explicit simplex-horn / cube-front pair

S(m) is literally Convexity.StdSimplex.coordinateSet ℝ (Fin(m+2)), imported from
DifferentialGeometry.Topology.Simplex.Coordinates. Cube uses the accepted single
flat LashofHandleContract identity. No differently named substitute polytope.
For every m≥0 and i:Fin(m+2), construct an actual cubeSimplexHomeomorph from
Cube(m+1) to S(m). With a=max coordinates, s=sum coordinates,d=s+1−a≥1, its
coordinates are b_i=(1−a)/d and b_(i.succAbove k)=x_k/d. The inverse has
x_k=b_(i.succAbove k)/(b_i+max other b). Prove all denominators positive,
coordinate inequalities/sum1, both inverse equations and joint continuity,
including every boundary face, zero cube point and m=0.

Horn i={z:S(m)|∃j,j≠i∧z.val j=0}. Prove lower facet union={x|∃k,xk=0}
maps EXACTLY to this horn. Then consume the actual previously independently
reviewed CubicalIncomingFaces.exists_front_to_lower_face_union m univ and
last-coordinate cube-product homeomorphism, producing:

```lean
∀m (i:Fin(m+2)),∃e:(Cube m×unitInterval)≃ₜS(m),
  e '' Set.range (LashofHandleContract.front m) = horn m i
```

No expected homeomorphism, pair certificate, onto, input regular-family filler
or horn retraction substitutes for this producer. Direct consumer is Lashof
printedp313 simplex-horn-to-front reparameterization of the actual handle lifting
problem. This task does not claim general-source B, germ quotient descent, S2
or Poincare. Two intended mathematical sources: CubeSimplex and SimplexHornPair.
Official4.35 full fresh/all-owned/std3/safety and precise readonly source/cache
provenance will be recorded before author freeze; independent review remains separate.
No Git/shared/old source edits.
