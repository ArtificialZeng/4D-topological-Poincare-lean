# Narrow original Theorem A consumer and the actual remaining gap

This is a source-grounded dependency diagram, not a claim that Theorem A is proved. Primary evidence: Aarhus original printed pp295–296, visually checked in `open_smoothing_source/sources/aarhus_p295.png` and `aarhus_p296.png`; original DjVu SHA5985d428dbff212c78db1fba0422d42d15b282ee610cd9ab1297d9f198c18214. No frozen Lean source was changed for this note.

## The now implemented one-parameter diagram

Given the **original** ξ, ζ, H, f0 and F0 over f0, with H0=f0 and H(a,t)=f0(a) on an actual open V containing closed C:

1. Native square pullback plus the actual zero-face inclusion produces the initial representative ξ→H-pullback ζ with exactly F0.source and the same physical F0 value.
2. Actual stationarity of H on V supplies the commuting square. Pullback of F0 and controlled6.4 produce a true local whole-family equivalence, retaining its actual source and full original physical value. No local equivalence is an input.
3. The literal relative-family theorem produces an actual family map retaining that local family on a smaller open U containing C, and preserving the initial germ on an actual whole-section neighbourhood.
4. The accepted actual pullback projection and a legitimate open source restriction give F covering the **same H**, stationary on U at every source point and all times, with the original initial germ.

This is precisely `exists_stationary_neighbourhood_homotopyLift` in the frozen `StationaryNeighbourhoodLift.lean`. Its input is stronger than pointwise stationarity on a closed set: V is genuinely open. There is no expected-lift field or global-triviality certificate.

## Original horn/collar data not yet supplied

On p295 the original target R(τM′,τQ) consists of germs over an **open neighbourhood** of M′. M′ is a full-dimensional closed locally flat submanifold of the open manifold M. On p296 the extension has a whole simplex family near M′ and a compatible whole-M family on the parameter horn Λ. The deformation is fixed on Λ×M and on Δ×U1 for a closed collar neighbourhood U1 of M′ inside U.

An actual collar expansion would provide an open neighbourhood of M′ in the interior of U1, so the new open-stationary consumer can cover that spatial part. **No such collar/deformation has been built from generic local flatness in these six sources.** A consumer must supply its actual geometric construction; adding the desired deformation as an unexplained target field would not prove Theorem A.

The horn is a different issue. It is closed in Δ, and the original deformation is fixed there, not on a given open horn neighbourhood. One cannot merely enlarge its stationary set: if p=(λ,m) lies outside S=(Λ×M)∪(Δ×U), but in such an open horn neighbourhood, and the deformation fixes p throughout, its endpoint remains outside S. That contradicts the endpoint condition r1(Δ×M)⊂S. This refutes the suggested automatic **strengthening** of this deformation, not Theorem A itself.

A genuine thickening route would need to extend the prescribed horn representatives to a true parameter neighbourhood and make them compatible with the prescribed spatial-neighbourhood family on the overlap. Neither extension nor compatibility follows just by precomposing a horn retraction: on the overlap that generally gives the family at the retracted parameter rather than the prescribed family at the original parameter.

## Next actual regular-lifting assertion

The narrower producer to attack is the following, for the literal H-pullback of the **same original ζ**. Let Z⊂A be closed and assume only H(a,t)=H(a,0) for a∈Z, all t. Produce actual R0 on that pullback covering time0, fixing the whole time0 source, and satisfying

```text
∀ y∈R0.source, y.base.spatial∈Z → (R0.toFun y).physicalZetaPoint = y.physicalZetaPoint.
```

The physical ζ total point is essential. The entire H-pullback point has a changed time tag and should not be called fixed when time changes. A chart-coordinate identity, an abstract equivalence of germs, or a hypothesis asserting the above physical formula would not be this producer.

Controlled6.4 inverse and the initial F0 graph would then give actual F covering H with F(y)=F0(y.originalXiPoint) on Z, initial agreement and a common whole-section open domain. If H is also stationary on an open V containing closed C, choose a genuine open U with C⊂U and closure U⊂V; apply closed regular lifting to Z∪closure U. This would handle both the closed horn and the open spatial-neighbourhood stationarity in the **same F**, without assuming that stationarity magically thickens from the horn.

A concrete proof route is available but not yet implemented: near each a∈Z, compactness of I and the base domain of ζ's actual local chart provide an open strip neighbourhood Va with H(Va×I) in that one chart. Transport formed with this same original ζ chart keeps the physical ζ point whenever its H path is constant. Cover the remaining A\Z with ordinary interval-triviality neighbourhoods avoiding Z. Actual subordinate supported stages then either use the same-chart physical identity or have support avoiding Z. Finite words must retain true domains; an actual common-section restriction is required before word values pass through locally finite pasting. Arbitrary chosen interval trivializations do **not** by themselves have the required physical identity, so their existence cannot replace this new proof.

## Full Theorem A still needs actual geometry and representative compatibility

After regular lifting, the remaining finite-parameter consumer must construct the actual simplex/horn and collar deformation, form the actual source and target pullback maps along it, paste the given horn/spatial-neighbourhood representatives on their true common domains, and retain all horn faces and a smaller spatial neighbourhood. These six sources contain neither that geometric assembly nor a semisimplicial map-germ complex/Kan-fibration packaging. The geometric representative extension is the next meaningful endpoint; a new abstract Kan interface alone would add no proof of it.

Immersion Theorem B and its compact-support embedding-deformation input remain separate deeper obligations for the open immersion/smoothing route.
