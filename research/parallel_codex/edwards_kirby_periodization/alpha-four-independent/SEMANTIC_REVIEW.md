# AlphaFour independent semantic review

Main source `AlphaFour.lean`:177 lines, frozen SHA `4304c7464f512f942bb754b3da81322468bc0b2c6b778b675849bb2765bcc9b5`. Complete target body and all private helpers were read, together with the actual full AlphaPlane/AlphaRectangles/AlphaRectanglePhase constructions. The unchanged old cylinder/quotient predecessors retain their accepted independent reviews; this gate also rebuilds all13 complete actual sources and audits all their constants. No mathematical blocker or source repair request was found. No source, reference, old canonical or shared config was edited.

## Zero geometric output certificates as inputs

The source and target are fixed definitions:

```text
AlphaFourSource = AlphaInterval × (Fin3→AddCircle8)
AlphaInterval = actual open interval(-6,6)
AlphaFourSpace = Fin4→ℝ with its original topology
```

The concrete `alphaFour` is a continuous map defined by three actual planar insertions. Its input is only its source point. `injective_alphaFour`, the strict output bound and `isOpenEmbedding_alphaFour` have no assumed alpha, chart, embedding, injectivity, openness, image-containment or central-coordinate certificates. The older formal cylinder theorem's geometric premise is not being installed as an alpha certificate: AlphaPlane has its own explicit rectangular formula, native quotient descent and proved geometric fibre converse.

## Three actual insertions and whole-source domains

The first source is `(t,θ0)`. The second source is `(first(alphaPlane(t,θ0)),θ1)` and the third uses the second planar first coordinate with θ2. Private `alphaFourAdvance_mem` takes the proved strict first-coordinate bound `|first|<4` and derives actual membership in(-6,6), before forming the next source subtype. Thus every insertion is genuinely defined on the **entire** original source, without assuming an intended output lies in the next domain.

The output is ordered

```text
(first a3, second a1, second a2, second a3).
```

Continuity is joint in the interval and all three native circle coordinates, by actual coordinate projections, continuous AlphaPlane and actual subtype restrictions. No independently selected family maps or discontinuous representatives of a circle phase are used.

`injective_alphaFour` first compares output coordinates0 and3 to recover the entire third planar input using the genuine injective_alphaPlane. That recovers the second planar first output and θ2. Comparing the second output component then recovers the second input and θ1. Finally the first planar pair recovers t and θ0. All source components are recovered; no inverse/extraneous embedding assertion is assumed.

The four strict coordinate bounds follow directly from the appropriate actual planar output bounds. They state `∀i,|alphaFour p i|<4`, not equality of the range with the cube or an unproved global extension.

## Entire central cube identity

`alphaFourCentralInput` is the actual continuous quotient-coordinate map

```text
x∈alphaCube3 ↦ (x0,class8 x1,class8 x2,class8 x3).
```

All original coordinate inequalities are non-strict≤3, so every closed-cube face and edge is included. The interval point x0 is genuinely in(-6,6). `alphaFour_central` applies AlphaPlane's actual central formula at each of the three successive input points. The first-coordinate equalities from earlier insertions supply the hypotheses for the next ones; the real x1,x2,x3 phases are the original native quotients. The final equality is literally `alphaFour(centralInput x)=x.val` in the original target. It is not an identity between unrelated spaces or a small central germ only.

## Correct flag direction and indexing

For each i:Fin3, θi=0 implies output coordinate i+1 is zero, by the actual AlphaPlane zero-phase formula at that insertion. For q:Fin4, if all phases i≥q are zero, `alphaFour_initialCoordinateFlag` proves every target coordinate j>q is zero. These are exactly the image inclusions from the interval×first-q-circle subtorus into the first-(q+1)-coordinate subspace; q=0,1,2,3 are the four cases. No R0 case is silently claimed for a source with an unrestricted first real coordinate.

The proof does **not** claim that the inverse image of a coordinate plane equals the selected zero subtorus. Such a strengthening would be false already in the planar construction: the opposite rectangular midpoint at phase4 also has second output0. The stated one-way inclusion is the mathematically correct output and is sufficient for the claimed flag property.

## Real topology and IoD

The native AddCircle8 is transported by a genuine homeomorphism to Circle, with its real one-dimensional Euclidean atlas. Finite product charts provide the source three-torus atlas, and the interval is genuinely open, not a closed manifold-with-boundary being treated as boundaryless.

The source product model `(ℝ×(Fin3→EuclideanSpace ℝ(Fin1)))` and target `Fin4→ℝ` are moved by continuous linear equivalences to `EuclideanSpace ℝ(Fin4)`, using actual finite-rank equality. This preserves the fixed source/target topologies. In particular the native supremum norm on Fin4→ℝ is **not** incorrectly asserted to be the Euclidean inner-product norm. The existing manifold invariance-of-domain theorem applies to the common Euclidean chart model and the already-proved continuous injection; its actual open-map conclusion gives IsOpenEmbedding.

## Concrete planar proof consumed

AlphaRectangles uses explicit piecewise affine alphaLeft, affine alphaRight and alphaHeight, not supplied family data. On(-6,6), the rectangle edges satisfy strict bounds inside(-4,4)² and height>3. alphaLeft strictly increases while right/height strictly decrease, so different parameter boundaries cannot meet.

AlphaRectanglePhase is an explicit piecewise affine traversal of all four rectangle edges over[-4,4]. Values agree at all real breakpoints; reflected lower-half values agree at0; the only duplicate phase is the two actual endpoints±4, with the same rectangular point. AlphaPlane identifies exactly that **native AddCircle8 source relation** by an actual proper closed-interval quotient. Injectivity uses independently proved strict nesting to recover the rectangle parameter, and the exact phase-fibre theorem to recover the native circle phase. All continuity, central and zero-phase formulas are concrete. There is no desired quotient kernel or chart supplied as a premise.

## Limits retained

This is an actual bounded open embedding α4 with full central identity and the stated flag image inclusions. It does not prove range equality with the entire open four-cube, smoothness, properness to allℝ4, a supported ambient extension, the family conjugation/support estimates needed later, full Edwards–Kirby deformation, S2 or the original Poincare theorem. The separately read CylinderCentralAgreement source is not imported by this13-source gate, is not counted here, and retains its own review/integration obligation.
