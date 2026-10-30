# Independent bounded raw validity and consumer audit

**VALID_PRECISE_RAW_UNPROVED.** No topological, orientation or consumer-contract
defect remains in the frozen target. This is approval of the precise raw and
its intended input/output contract, not acceptance of a formal motion producer.
The official Target003 elaboration succeeded with zero warnings. Fixed raw:
`e4b1c177ee83b33fbf5d0739351b67ee4f4623c6`; complete source/receipt hashes are
in `RAW-REVIEW.json`.

The reviewer edited no mathematical/environment source, ran no Lean, started
no agent and did not rebuild the library. The first failed import/namespace
attempts are recorded as failures; neither is accepted as successful evidence.
Only the unnecessary import/open and the accurate disk namespace changed.
All three mathematical declaration bodies are identical to the initial raw.

## Finite ambient disk statement is mathematically coherent

`ActualFiniteSourceFootTarget.lean:15–24` permits every finite label type,
including the empty type. Each configuration has a common positive foot radius
(a for the source, b for the target), arbitrary labeled centers and positive
outer radii R/Q. It requires ENTIRE closed feet to lie strictly in the open
outer disks and requires distinct closed feet to be disjoint. Source and target
configurations may overlap each other; no separation between the two different
configurations is assumed or needed.

The exterior map is (Q/R) times complex conjugation, and every closed foot map
is translation followed by (b/a) times conjugation. Both reverse planar
orientation. Their directions are consistent; there is no requirement that a
globally orientation-preserving map conjugate isolated feet. Interior labeled
disks can be permuted by ambient planar motion; a boundary-point cyclic-order
obstruction does not apply to these interior disks.

A concrete validity argument is to first apply A(z)=(Q/R)conj(z). In ball Q,
the remaining prescribed foot similarities are all positive homotheties.
Choose finitely many auxiliary centers and sequential paths avoiding the other
current centers, all inside ball Q. Their compact traces give positive uniform
clearance. Shrink the complete source disks by radial maps in disjoint collars,
move the resulting sufficiently small disks by exact translations along those
paths, then expand them in disjoint target collars. Supports stay inside ball Q.
The composite post-map is identity outside ball Q and acts on each whole source
foot by the exact positive similarity b/((Q/R)a). Postcomposing A therefore
gives precisely t_i+(b/a)conj(u), including every boundary point, and leaves the
required exterior formula unchanged.

This is a mathematical construction scheme for raw validity, not a supplied
Lean proof. A future producer must certify the entire affine formulas; moving
only centers or moving disks setwise does not certify these parameterizations.
In the empty case A itself is a valid homeomorphism, and all foot requirements
are vacuous. No positive number of feet is silently assumed.

## Actual G/CutRadius supplies all source geometry

The actual specialization uses the finite label equivalence
kappa.prodCongr (Equiv.refl Bool), source outer radius 1, target outer radius
FiniteKinkPorts.outerRadius n, source foot radius a and target radius 1/4.
No new source-geometry success premise is required.

`OriginalCutDefinitions.lean:35–37` defines CutRadius G a using ONLY 0<a and
a<G.delta. Its source_interior_radius (lines 63–69) places every point of the
entire closedBall(center l,a) in interior disk, hence ball(0,1). Its
actual_source_disjoint (lines 71–78) proves disjointness at G.delta; restricting
both balls using a<G.delta gives the required actual radius-a disjointness.
These statements concern all branch labels and both sides, not a finite sample
or merely the centers. Their source membership proof also supplies exactly
the subtype proof used by the closed_foot field.

`FiniteKinkPorts.lean:13–53` gives target centers, outerRadius n=4(n+1),
norm(center)<=4n+1 and distance between distinct centers >=2.
GlobalSelfPlumbing.portRadius=1/4 (its source line 26). Thus any target closed
foot has norm <=4n+5/4<4n+4, and two radius-1/4 closed feet are disjoint since
their radii sum to 1/2<2. Both hypotheses hold for the ENTIRE target disks with
strict outer clearance. outerRadius is positive even at n=0, where it is 4.

If the actual representative type is empty, kappa forces n=0 and its product
with Bool is empty. The source and target outside bases are then the entire
closed disks, and the restriction of 4conj supplies both h and outside. The raw
does not accidentally exclude the zero-double-point case.

## Literal restriction and exact h/B consumer contract

An ambient homeomorphism with the exterior formula maps closedBall(0,R)
exactly onto closedBall(0,Q). This follows directly from injectivity and the
explicit exterior inverse, plus surjectivity: an interior point cannot share
an image with an exterior point. Thus its disk restriction has the required h
type, and R=1 gives the literal exterior field on Circle.

The whole affine foot formula maps every corresponding open foot exactly onto
its target open foot, as well as the closed feet. This follows from positive
radius scaling and conjugation, and the converse uses the explicit affine
inverse. OutsideBase G a (OriginalCutDefinitions lines 39–40) is the source
disk with those OPEN feet removed; FiniteKinkPorts.Base (lines 55–56) is exactly
the analogous target complement. Kappa covers all target labels. Restricting
the SAME h therefore gives the outside homeomorphism with precisely outside_eq,
including the retained inner boundaries. There is no second unrelated B.

The full closed_foot formula was mechanically compared with
`WholeFiniteCutTarget.lean:77–80` and is identical modulo whitespace. The h,
outside and outside_eq fields have the exact h/B/hBmap types used by
transportedWholeFiniteCutTarget (lines 63–92), specialized to S=disk.
The comparison is to that existing reference contract; this raw does not need
to import or claim to load its full consumer provider.

This target supplies the base h/B/foot part of that consumer. The normal map
chi, positive normal radius and r/2<a, its two radial image equations,
conjugation compatibility, signed transition data and actual RealizedCut are
still separate obligations. No full whole-cut or marked-block producer follows
from writing or elaborating this raw.

## Exact evidence and limits

The frozen source and successful Target003 receipt are bound to the raw Git
commit; pre/post/snapshot source bytes, zero-warning log, environment, wrapper,
object and first effective provider agree. Target001's unavailable unnecessary
module import and Target002's unresolved disk namespace were reported to root,
corrected before freeze, and retained as failed history. No mathematical body
was weakened to obtain elaboration.

Generic finite ambient motion and the actual normalization producer remain
UNPROVED at this raw checkpoint. No prescribed Whitney framing, obstruction
integer value/zero, relative standard kinky block, DET, infinite Casson,
cancellation or full original Poincare result is accepted by this review.
