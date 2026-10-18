# Actual dumbbell boundary away from the attaching seams

Read-only interface audit by `supported_avoidance`, 2026-10-17. Baseline supplied by
root: canonical 476 PASS, with CornerFlat being integrated separately. All source
references below are under `stable435/formal/Poincare4D/` unless specified.
No canonical, reference, configuration, or frozen proof source was changed.

## Result

The foot-away case has a short concrete route from existing ambient coordinates.
For the original tube's lateral boundary, there is **no exported theorem yet**
giving an ambient open extension at every point of its closed transverse disk.
The existing three-dimensional flowboxes are useful ingredients, but their
proved center-membership is generally only at transverse zero. Two additional
bridges are needed: local inverses on the original closed disk, and a boundary
restriction of the actual off-cut folding homeomorphism.

This is an interface gap, not a counterexample to the geometry. An intrinsic
three-ball, a closed embedded cylinder, or the already identified frontier does
not supply local flatness or an exterior collar.

## Exact object and boundary partition

`CutGeneratorTube.lean:14` fixes `NormalDisk negative` at
`ExplicitPeriodicTube.radius negative`, and `:16` defines `cutTube` by restricting
the full `cutFamily`. `SphereCutTube.lean:14` is the same map transported by the
same `CutParentBall.homeomorph`, cod-restricted to S3. Its theorem at `:24` is a
closed embedding, not a three-dimensional ambient open extension.

`CutSeamLocalization.mem_range_sphereBall_iff` (`:85`) proves the literal union:
tube range, or one of the two complete foot ranges. `DumbbellBoundaryPieces:45`
proves that a tube point is frontier exactly when `norm w = δ`, at **all** times,
where `δ = ExplicitPeriodicTube.radius negative`. At `:61`, `norm w < δ` is
ambient interior. These identify the locus still needing ambient charts.

The remaining non-seam cases are (a) foot-frontier points outside the attaching
closed disk, and (b) `0 < T < 1, norm w = δ`. The circles `T=0,1, norm w=δ` are
the separately assigned seam-edge cases. Interior points of the end disks are
already interior of the union; they are not additional boundary strata.

## A. Foot away from its attaching disk

`CocoreBallNeighborhood.lean` contains the required **whole ambient** chart:
`ambientChart : E3 → S3`, `isOpenEmbedding_ambientChart` (`:25`), exact complete
closed-ball restriction (`:47`), `preimage_foot = closedBall 0 1` (`:72`),
`image_openBall = interior foot` (`:83`), and `image_sphere = frontier foot`
(`:105`). The last equality uses actual compactness/closedness, excluding extra
frontier points at the edge of the open hemisphere.

For `x` in foot `b` but outside its attaching disk, use
`SphereCutTube.sphereTube_intersection_sphereCocore` (`:60`) to exclude the
**entire** tube. The other foot is disjoint. Thus the complement of the compact
tube range and the other closed foot is an actual open S3 neighborhood of `x`.
On it the union-membership theorem above reduces to membership in foot `b`.
This is the same compact-image-exclusion argument actually proved in
`CutSeamLocalization.isOpen_neighborhood` (`:33`), without the endpoint premise.

The remaining small consumer is the ordinary Euclidean ball boundary chart.
At a unit vector `e`, split `x=a e+v` with `v ⟂ e`; on `a>0, norm v<1`, use
`h=sqrt(1-norm v^2)-a`. This is an ambient coordinate with continuous explicit
inverse `x=(sqrt(1-norm v^2)-h)e+v`, and closed-ball membership is exactly `h≥0`
after an open restriction keeping `a>0`. Compose with `ambientChart` and the
open neighborhood just described. No further co-core geometry is required.
I did not find an already exported Poincare4D terminal for this final elementary
ball-to-half-space consumer; it has not been proved by this audit.

## B. Why the original lateral tube is not finished by its current contract

`ExplicitPeriodicTube.exists_radius` (`:65`) exports only `δ>0`, `δ<width`, the
closed embedding of `diskMap`, and the open embedding of `diskInteriorMap` on
**open** disk δ. The public `radius`, `tube`, and `isOpenEmbedding_interiorTube`
at `:122`, `:132`, `:159` choose and consume exactly that weaker proposition.

I read its proof: it obtains an open transverse set V and a uniform open
embedding from `CompactCoreTube.exists_uniform_openEmbedding` (`:83`), then
chooses `δ=min(ε/2,width/2)`. The internal calculation has margin, but V/ε and
the closed-disk-to-V inclusion are not retained in the exported existential
contract. `choose_spec` alone therefore cannot certify that the chosen **same**
δ has an ambient inverse at `norm w=δ`. This is not repaired by rewriting the
literal map formula, and the proof's hidden local witnesses must not be treated
as fields of the chosen radius.

There is a safe smaller-radius route for a **new** tube:
`ExplicitProtectedTube.radius_lt` (`:58`) places its whole closed disk strictly
inside the old open disk. It can inherit an ambient open extension from
`ExplicitPeriodicTube.interiorTube`. But the actual dumbbell audited here uses
the old radius, not this smaller radius. Substitution would change the actual
attaching disk and joined ball; no comparison/isotopy is currently supplied.

## C. Full-parameter local inverses that can preserve the original δ

The available bound is `δ<width<gap/2=1/16` from
`BoundaryPeriodicFamily.width` and `width_lt_local`; all complex parameters,
including nonzero imaginary part and both signs, must remain.

| Actual cut time T | Existing route | Additional genuine obligation |
|---|---|---|
| `1/4<T<3/4` | `BoundaryPeriodicLocal.localCoordinates` is a global R3 homeomorphism; `boundaryChart neg c d` is openly embedded (`:175–184`). `BoundaryPeriodicLocalInverse.localMap_eq_localFamily` (`:162`) retains all transverse values on its domain. | Prove strict sigma for interior normalized time and every `abs u<gap`, strengthening `sigma_mem_of_between` (`:300`); recenter the two phase windows at the actual angles. The graph's three explicit branches give this directly. Existing `core_sigma_strict` (`LocalInverse:82`) only proves u=v=0. |
| `0<T<1/4` or `3/4<T<1` | `BoundaryPeriodicOutsideInverse.actualOutsideLocalMap` (`:181`) is an actual open map with exact base/normal (`:190–197`). Full strict outside-base membership is already in `exists_uniform_strip_strict` (`BoundaryPeriodicOutside:286`). | The planar inverse is proved at `(t,0)` only (`OutsideInverse:22–113`). Prove invertibility at the actual `(t,u)` throughout the needed small-u strip, then recenter the normal phase window at the actual v. No supplied theorem puts every closed-disk parameter in the old IFT chart source. |
| `T=1/4,3/4` | `BoundaryPeriodicPortInverse` proves full-face shared jets for every u (`:134`), full-parameter low/high family equality (`:499`, `:749`), and actual open port maps (`:384–390`). | Its inverse derivative/chart center is `(0,0)` (`:272–300`). Rebuild the IFT chart at `(0,u0)`: `lowBase=(R+3Rτ) direction(±u)`, so radial/angular derivative columns are nonzero and independent. Use its already proved whole-face jet agreement; recenter phase at v0. |

For the outside strip the exact missing analytic lemma is
`det D[(t,u) ↦ gamma t u] ≠ 0` for `t∈[0,1]` and the original small-u range.
`BoundaryPeriodicPortInverse.hasDerivAt_gamma_time` (`:40`) already supplies
one column at **all** `(t,u)`; the other follows by differentiating the displayed
`gammaX/gammaY`. `BoundaryPeriodicOutside.coreJacobian_pos` only covers u=0.
`CutFacePlanarChart.jacobian_lower_bound` (`:137`) is stronger in a different
direction: it covers every real u at **t=1/2**, not every t. It does not fill
the outside-arc obligation. No new nonzero-Jacobian bound is claimed here.

`BoundaryPeriodicInteriorInjectivity.exists_open_embedding_first/second`
(`:266`, `:277`) and `BoundaryPeriodicSeamInjectivity.exists_open_embedding_seam`
contain zero transverse in their stated conclusions. Their full-domain map
equalities are reusable, but replacing zero by an arbitrary closed-disk point
requires the domain-membership/invertibility work in the table.

## D. Actual cut/fold transport to S3

`GeneratorCocore.periodicFamily_mem_cutSet_iff` (`:56`) is already quantified
over **every** full transverse q: the cut occurs exactly at circle time 3/4.
`CutGeneratorFold.fold_cutFamily` (`:74`) reads the actual circle time as
`3/4+T mod 1`. Thus all `0<T<1` parameters avoid the cut, uniformly in q.

`CutParent.isQuotientMap_fold` (`:129`), `preimage_fold_cutSet` (`:157`), and
`fold_eq_iff` (`:227`) give an immediate short route to the off-cut homeomorphism:
restrict the quotient map to the preimage of the open cut complement, use
`Topology.IsQuotientMap.restrictPreimage_isOpen`, and use the complete fiber
formula to prove injectivity. `isHomeomorph_iff_isQuotientMap_injective` then
gives the actual inverse. This consumer is not currently exported by CutParent.

One must additionally restrict this homeomorphism to the original physical
boundary and the S3 boundary of the same cut ball, **away from both feet**.
`CutParentBall.ballFold_eq_iff` (`:110`) supplies the same complete fibers on the
ball. `ClosedCrossBoundary.homeomorph_mem_sphere_iff` (`:65`) identifies the
extended-cross frontier. `CutTubeBoundary` proves that the **family points**
lie there (`:89–127`), not the required whole open boundary-neighborhood
equivalence. No full exported `foldAwayBoundaryHomeomorph` was found.

The shortest coordinate proof splits the actual quotient representatives:
on the local piece both norms are at most R<1, so extended cross gauge=1 iff
both are at least r, precisely the local physical boundary. On a half-outside
arm the unchanged normal N and long radius `L=R*(1+3h)` give
`crossGauge r 1 = max L (norm N/r)`: the other branch of the minimum is at
least R/r=2. Hence gauge=1 iff h=1 or `norm N=r`. The roof at h=1 is exactly
the original base-radius3 arc or the imaginary cut; remove the latter by the
off-cut condition. This yields the required original-boundary iff.
`HalfOutsideCollar` and `HalfRoofGeometry.ray_mem_shiftedHalf_iff` give the
actual inverse parameters, but the roof-boundary and whole-neighborhood iff
are still lemmas to prove. The existing H4 atlas is not their substitute.

## Recommended next bounded proofs and scope

1. Close the foot-away half-space consumer by the explicit unit-ball graph.
2. Export the genuine off-cut homeomorphism and its full boundary restriction.
3. Prove the full-small-u planar Jacobian lemma, plus the short local/port
   recentered-domain lemmas above, preserving the original chosen δ.
4. Compose with the off-cut boundary-to-S3 homeomorphism. Localize by removing
   both compact feet and the compact image of unwanted tube parameters, as in
   CutSeamLocalization. This prevents distant pieces from entering the chart.
   Recenter polar coordinates in the complex w-plane at `norm w=δ`; radial
   deficit `δ-norm w` gives the half-space equation for the actual tube side.

These steps are separate from the endpoint edge OPH/whole-union membership
work assigned to the other agents. No whole-union local-flatness, global
bicollar, ambient standardness, or preferred/Kirby zero-framing result follows
from this report. The old proofs have no identified contradiction; the missing
claims above are deliberately not promoted to existing interfaces.

## Reproducible interface check

`InterfaceProbe.lean` only checks the displayed existing contracts and their
21 transitive-axiom queries. `verify_probe.py` records official Lean version,
recursive real import-header source/config hashes, and before/after equality
in `evidence/verification.json`. This is an interface probe using canonical
objects, not a fresh re-audit of all canonical modules and not a new proof of
any missing geometry. The directly read source list is in
`evidence/read-source-hashes.json`.

Actual result: official Lean 4.35.0, exit 0, zero warnings, 21/21 axiom queries
using only `propext`, `Classical.choice`, `Quot.sound`; 5753 recursive header
sources and 5789 total tracked hashes unchanged, with no unresolved imports.
