# Resume 004: actual signed intersection certificate

**Bounded necessary producer, not the preferred-framing theorem.** The fixed
resume-003 curve and reflected corrected parallel now have a proved exhaustive
intersection calculation against an explicit spanning disk map in the original
unit S3 in C2. All four intersection parameter pairs are interior. Their actual
lift derivatives have nonzero determinants with cancelling signs, and the
original sphere's outward-first coordinate frame has determinant +1. The
intrinsic homology statement `ZeroFraming b` is defined but **not proved**.
Whitehead recognition, Casson standardness, and the original topological 4D
Poincare theorem remain incomplete.

Only new resume-004 files were written. Earlier sources/evidence are frozen.
Model: gpt-6-astra, ultra. No agents, publication, canonical integration,
dependency/configuration changes, or shared object writes.

## Fixed target and actual consumer

`ClaspZeroFraming.lean` uses the actual sphere

```
SphereThree = { (z,w) : C × C | ‖z‖² + ‖w‖² = 1 }
CurveComplement b = SphereThree \ range (sphereCurve b)
```

and lifts the frozen nonempty embedded parallel into this complement using its
proved disjointness. The preferred-framing target is the exact proposition

```
∀ c : integralSingularHomology 1 Circle,
  integralSingularHomologyMap 1 (parallelInComplement b) c = 0.
```

This is the vanishing of the parallel's actual integral first-homology class.
It does not define a link by a comparison image, specify a coordinate winding
as linking, assume recognition, or assume its desired output. No knot-complement
H1 ≅ Z identification or choice of meridian sign is needed to state vanishing.

The downstream target remains framed relative recognition of the **fixed**
`IndependentSignedClasp.correctedCandidate b` against the corrected original
outer mark transported by `SingleKinkCancellation.parentComparison b`.
The actual existing gluing consumer is
`DifferentialGeometry.Topology.adjunctionHomeomorph`, used by
`SingleKinkCancellation.filledToReference` (native source line 145). Its parent,
cell, and seam maps must satisfy the entire generator seam equation; a
constructed recognition must also preserve the preferred longitude class and
retained torus. Nothing here supplies that ambient comparison. In particular,
`finitePair` and `InfiniteCorrected.homeomorph` are already closed results;
they do not have an unfilled hypothesis discharged by the present certificate.
They and all finite/infinite accepted comparison results remain untouched.

No claim is made that a pointwise fixed generator or a chosen parameterwise
isotopy is the unique necessary recognition interface. The published
pp.394–395 statement is a pair statement with framing content.

## One explicit geometric producer

For epsilon = +1 when b=false and -1 when b=true, A=3π/2, extend the frozen
core over the ordinary closed unit complex disk p=s+it:

```
N = 1/2 + t/8 + i epsilon*s*t/8
F_b(p) = (sqrt(1-|N|²) exp(i*A*s), N).
```

`spanningDisk` is an actual continuous map into the original sphere;
`spanningDisk_boundary` is literal equality to the frozen core. It is not an
embedded Seifert surface: `spanningDisk_not_injective` proves that its two
parameters p=2/3 and p=-2/3 have the same image. No injectivity or surface
recognition premise is smuggled into the calculation.

For the **frozen** reflected corrected parallel, q=x+iy on Circle, the source
proves the exact original-coordinate formulas

```
rho = 1 + (x²-y²)/200,   X=rho*x,   Y=rho*y,
M = 1/2 + Y/8 + i epsilon*(X*Y + x*y/100)/8,
P_b(q) = (sqrt(1-|M|²) exp(i*A*X), M).
```

`reflected_parameter` derives this from the literal disk parameter
`conj(q^(if b then 2 else -2)/200)`. Thus both the accepted correction and
the disk reflection survive, including their signs. This is not a newly
chosen easier parallel.

The theorem `intersection_iff` proves that **equality in original C2**, not
only agreement of projected curves, is equivalent to

```
t = Y,   s*Y = X*Y + x*y/100,   exp(i*A*s) = exp(i*A*X).
```

`intersectionEquiv b : Fin 4 ≃ Intersections b` then proves all and only the
following parameter pairs occur:

| q | p=s+it | Derivative determinant |
|---|---|---|
| 1 | -197/600 | epsilon * 81π/2560 |
| -1 | 197/600 | epsilon * 81π/2560 |
| i | i*199/200 | -epsilon * 3π/12800 |
| -i | -i*199/200 | -epsilon * 3π/12800 |

The completeness argument uses the actual phase period: s-X=(4/3)m.
When y is nonzero, the height equation forces |s-X|≤1/50, hence m=0 and x=0.
When y=0, the disk bound forces m=-1 at q=1 and m=1 at q=-1. The explicit
listed parameters satisfy the original equations. All are strictly interior.
This is a symbolic kernel proof, not a numerical sampling calculation.

The determinant columns are the proved derivatives of the disk lift with
respect to (s,t), followed by the proved derivative of the parallel along
q=exp(iθ). `actual_intersection_sign_sum_zero` sums over the entire actual
intersection subtype, with its Fintype obtained from the proved bijection.
For b=false the signs are +,+,-,-; b=true reverses all four. This integer sum
is **not defined to be linking**.

## Ambient and normal orientation

`ClaspAmbientOrientation.lean` ties the cylindrical parameterization to the
accepted `StandardKirbyReference.realCoordinates` in exactly the order
(Re z, Im z, Re w, Im w). It proves actual coordinate derivatives of

```
Phi(alpha,a,h) = (r cos alpha, r sin alpha, a, h),
r = sqrt(1-a²-h²),
```

and proves that the matrix with columns

```
(Phi, dPhi/dalpha, dPhi/da, dPhi/dh)
```

has determinant **+1** whenever a²+h²<1. Its first vector is the outward
radial vector. Every actual intersection satisfies that chart bound.
`intersection_frames_agree` proves that disk and parallel use exactly the
same ambient frame at each intersection, even when their real angle lifts
differ by a full turn. Thus the sign calculation has no unrecorded angular
lift or outward-normal reversal. It remains a derivative/intersection
certificate, not a formal singular-homology intersection theorem. The
formal regularity statement is nonvanishing of this derivative matrix, not
a separate library transversality predicate. Passing to oriented fundamental
chains and their singular-homology intersection pairing is still part of
the missing bridge.

Freedman's p.377 defines the preferred parallel using signed transverse
intersections of the core surface with a normal displacement, and warns that
the raw self-plumbing product has twice the signed self-plumbing number.
The present calculation uses an actual disk map and actual parallel in S3;
the identification of that boundary intersection calculation with the
intrinsic knot-complement class remains a theorem to prove. The warning
cannot be bypassed by adding an integer to an annular crossing count.

## Precise remaining bridge and component finding

The remaining framing producer must construct the topological bridge for
these fixed objects: identify the oriented intersection count of a disk map
bounding `sphereCurve b` with `sphereParallel b` with the linking functional
on `H1(S3 \ sphereCurve b; Z)`, prove that functional detects this class, and
thereby prove `ZeroFraming b`. Using the opposite link order requires the
corresponding symmetry/duality argument. Alternatively, construct an actual
integral two-chain in the core complement bounded by the parallel. No such
bridge or chain is proved here. In particular, the disk map's four
intersections and zero signed total do **not** by themselves define a disk
map into the parallel complement.

The targeted native code was read before this construction:
`CircleHomologyAction` supplies genuine H1 action; `NativeWindingTransport`
and `PuncturedNormalWinding` supply normal winding, not a preferred longitude;
`PolygonComplementHomology` supplies an H1 ≅ Z result for PL circles in E3,
without an intersection formula for this analytic disk map;
`OpenCoverSphereLinking` is a Mayer–Vietoris realization result, not a classical
crossing-number bridge. The present source does not claim to have searched
or disproved availability in every dependency.

There is an actual component-convention mismatch if the retained reference
core is labelled as the dotted component. In the fixed coordinates,

```
D = { (0,w) : |w|=1 }     (boundary of the deleted standard slice),
R = { (z,0) : |z|=1 }     (reference cancellation generator, meridian of D).
```

The frozen candidate lies in Re(w)≥3/8; the full reference tube lies in
Re(w)≤1/8. The level Re(w)=1/4 in the original S3 is a separating two-sphere.
Consequently the two-component pair (R, candidate core) is split; it cannot
be the historical nonsplit Whitehead link. The intended diagram pair would
be (D, candidate core), with R an additional cancellation marking. This
geometric separator consequence is recorded as a mathematical convention
finding, not as a newly compiled ambient-isotopy theorem.

The two proved annular double crossings alone do **not** certify the latter
pair. Diagrams 2.4–2.5 on p.378 invoke a symmetry of the Whitehead link, and
Diagram 2.7 on p.380 transports all marked material and its framings through
the cancellation disks. No isotopy identifying the candidate with those
marked diagrams, nor a signed-clasp convention correspondence, has yet been
constructed. The current candidate remains frozen pending root's independent
review; it is not silently redefined.

## Verification

See `verification.json` and `evidence/final/` for the fresh whole-source
compilation, native collectAxioms output, all declarations including generated
and private declarations, actual loader paths, source/object hashes, and
before/after frozen-prerequisite hashes. The official Lean is 4.35.0. The only
research import prefix is the exact frozen resume-003/objects-final; the
remaining imports use the supplied native LEAN_PATH. No numerical work was
used in a proof; resume-003's diagnostics remain frozen and explicitly nonproof.

Fresh compilation and audit passed for all six sources, with zero compilation
diagnostics. Native collectAxioms checked **164 owned compiled declarations**,
including **72 internal/private declarations**. Only `propext`,
`Classical.choice`, and `Quot.sound` occurred; the auditor's own generated
constants and `main` are included. Scoped source and prerequisite hashes
were unchanged, including the eleven frozen resume-003 artifacts. This
verifies the bounded certificate, not the unproved intrinsic target.
