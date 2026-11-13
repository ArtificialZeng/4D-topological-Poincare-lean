# LEAD-CX-TRIAD-R5 — corrected D2' design

Lead: Claude. D2' replaces the rejected pointwise side-fixation requirement.
The old obstruction remains frozen diagnostic evidence; it does not obstruct
the corrected contract. The target passed official build 001 with exit 0 and is frozen by
TARGET_FREEZE.sha256. Further modules are developed in dev/probe first.

## Source coordinates and conventions

F is the read-only `research/sources/freedman1982.txt` in this worktree.
Printed p.443: F:3554–3595; p.444: F:3596–3625; p.445 starts F:3626.
F:3568–3570 defines complementary end boundary pieces. F:3584, Diagram 10.5,
describes the vertical boundary as a three-manifold times an interval.
Specification 2, p.444, F:3611–3613 supplies side products and end labeling.
F:3622–3624 describes compact four-manifolds with boundary. F:3637–3639,
p.445, gives the lower/upper boundaries of Y using cap pieces and frontiers.
These motivate a geometric contract; they do not themselves prove its fields.

Homology remains relative to the lower face alone. Specification 3, p.444,
F:3614–3621 specifies the pair (B_i, lower B_i) and H3(W_i, lower W_i; Z).
There is no source instruction here to replace lower by lower union side.

## Field-by-field frozen diff from OneTriad4

| R4 field | R5 disposition |
| --- | --- |
| compact | Retain CompactSpace X. |
| hausdorff | Retain T2Space X. |
| manifold | Change Model to triadModel = (real half-space 4) product (real half-space 1). |
| lower_manifold | Change boundaryless real-four model to real half-space four. |
| upper_manifold | Same change for upper. |
| faces | Retain lower/upper closedness and disjointness; add stage sides below. |
| boundary_eq | Replace lower union upper by lower union upper union side. |
| lowerCollar | Generalize EndCollar to a four-manifold with boundary and the corner codomain. |
| upperCollar | Same generalization. |
| resident | Retain a lower-face resident. |
| filtration | Retain actual adjunctions, seam, full Foot/FreeFace, inclusions and initial product; extend by side equations. |
| homology | Retain Homology of the same filtration, actual relative singular homology and generator equations. |
| classes | Retain map, square, faithful, relative to lower only. |
| marks | Retain ascending/descending tubes, embeddings, belt and foot equations. |
| regular | Retain height, cut order, submersion, genuine collars, cut realizations, transport endpoints and lower fixation and add D2' horizontal compatibility. |
| twoSmooth | Retain per-label StandardHandleSmooth 2. |
| threeSmooth | Retain per-label StandardHandleSmooth 3. |
| two_cells_smooth | Retain complement of Corner 2; change codomain model only. |
| three_cells_smooth | Retain complement of Corner 3; change codomain model only. |
| two_cells_tangent | Retain injectivity only off Corner 2; change codomain model only. |
| three_cells_tangent | Retain injectivity only off Corner 3; change codomain model only. |
| two_attach_smooth | Retain OpenFoot 2 domain and regular.initial map, with new model. |
| three_attach_smooth | Retain OpenFoot 3 domain and regular.middle map, with new model. |
| two_foot_smooth | Retain OpenFoot 2 and intrinsic face charts, with new model. |
| two_free_smooth | Retain OpenFree 2 and intrinsic face charts, with new model. |
| three_foot_smooth | Retain OpenFoot 3 and intrinsic face charts, with new model. |
| three_free_smooth | Retain OpenFree 3 and intrinsic face charts, with new model. |

The generalized regular-level base must be a compact four-manifold with
boundary, rather than R4 ClosedFour. LevelCollar must use its actual smooth
product collar. This is a type change, not an omission of regular collars.
Boundary, handleToRelativeHomology, traces and CoefficientExport retain their
derived definitions, using the same homology records and characteristic maps.

## Proposed side fields and provenance

| New field or extension | Content | Justification |
| --- | --- | --- |
| Sides.side / initialSide / middleSide | A subset of X, plus sides in A and B. | p.443 F:3584; p.444 F:3611–3613; D2'. |
| Sides.closed / initial_closed / middle_closed | Closed side at each stage. | Compact face interpretation of the vertical boundary, p.443 F:3584; old CompactTriad.side_closed; D2'. This is regularity data to supply. |
| boundary_eq extension | Boundary is lower union upper union side. | p.443 F:3568–3570, 3584; p.445 F:3637–3639; D2'. |
| face_normal_form | Side is first normal zero, chosen end is second normal zero; corners occur at side intersect end. | p.444 F:3622–3624 and p.445 F:3637–3639 motivate faces with edge; old CompactTriad.face_normal_form gives the precise chart encoding; D2'. |
| lower_edge / upper_edge | Intrinsic face boundaries are the inverse images of the side under the two end-face embeddings. | p.444 F:3622–3624, p.445 F:3637–3639, and D2'. |
| sideCollar | Actual CollaredFace, with smoothness and injective derivative of the side inclusion. | Old CompactTriad.side_face and CollaredFace; product side at p.443 F:3584; D2'. |
| Sides.product | side homeomorphic to (side intersect lower) times unitInterval. | Specification 2, p.444 F:3611–3613; old CompactTriad.side_product; D2'. |
| Sides.lower | Product coordinate zero exactly on lower. | Same specification and old side_lower; D2'. |
| Sides.upper | Product coordinate one exactly on upper. | Same specification and old side_upper; D2'. |
| Sides.two_attach_interior / three_attach_interior | Entire attaching foot avoids the stage side, including foot corners. | Relative handle structure in Spec 3, p.444 F:3614–3617, with product side in Spec 2; old RelativeLayer.attach_interior; D2' explicitly requires this. |
| Sides.two_side / three_side | Outgoing side is the image of the incoming side under the characteristic inclusion. | Old RelativeLayer.side_eq; handles attach away from the preserved product side (Spec 2/3 above). This is the side-propagation hypothesis in the obstruction. |
| sideCollars | SideTube collars on A and B, with two_agree and three_agree matching their normal coordinates under the actual characteristic inclusions. The final collar is the smooth CollaredFace. | Old RelativeLayer.side_collar, Spec 2, p.444 F:3611–3613, and D2'. |
| Sides.initialProduct / middleProduct | Stage side products use the same base as the final side product. | Specification 2, p.444 F:3611–3613 and D2'. |
| Sides.initial_lower / initial_upper / middle_lower / middle_upper | Both stage products label the lower and upper ends by interval zero and one. | Same specification, old side_lower / side_upper, and D2'. |
| Sides.initial_in_side / middle_in_side | Composite characteristic inclusions map stage side points into final side. | Consequences of side preservation in Spec 2 and the two side_eq equations. |
| Sides.initial_horizontal / middle_horizontal | Characteristic inclusions commute with the common side base coordinate. | Product compatibility in Spec 2 and D2' transport endpoint compatibility. |
| SideTube.collar / zero_target / zero_eq / face_iff | Actual topological side collars at A and B with normal coordinate zero on the face. | Old CollaredFace and RelativeLayer.side_collar, Spec 2, and attachment away from the side. |
| SideCollars.initial / middle / two_in_side / two_agree / three_agree | Stage collars agree under the actual handle inclusions and with the final smooth side collar. | Old CollarsAgree equations and RelativeLayer.side_collar, with product side at p.443 F:3584 and Spec 2. |
| Horizontal.initial_side / middle_side | Regular realizations map stage side points into the final side. | D2'; product side in Spec 2, p.444 F:3611–3613. |
| Horizontal.initial_horizontal / middle_horizontal | Regular realizations commute with the first coordinate of the chosen side products. | D2'; product side in Spec 2. |
| Horizontal.initial_transport_side / middle_transport_side | Every transport time maps stage side points into final side. | D2'; product side in Spec 2. |
| Horizontal.initial_transport_horizontal / middle_transport_horizontal | Every transport time keeps the side base coordinate. | D2'; product side in Spec 2. |

## Corrected D2' and sanity

No pointwise side-fixation field is present. R4 lower fixation stays unchanged.
`TriadR5Sanity` proves `vertical_D2'` and `verticalTransport_D2'` for every
P, every side base subset S, and every factor in unitInterval. The transport
factor is (1-s)*c+s; start is id times compression c, end is the identity.
The final audit checks the exact Horizontal field inventory, so the old
pointwise-fixation premise cannot enter silently.

The implemented side data are `Sides`: final product with base side intersect
lower, two stage products with that same base, closed stage sides, side_eq,
interior attachments, and horizontal compatibility of the characteristic
inclusions. Final normal-form and sideCollar data are explicit. SideCollars retains
topological collar agreement at the abstract characteristic stages. R4 gives
A and B topologies, so their SideTube records carry topological collars.

## D3 and mandatory empty-face collars

The frozen contract has a precise obstruction to an empty-side adapter.
`CollaredFace X side` contains an OpenPartialHomeomorph with a total function
X -> side times EuclideanHalfSpace 1. `resident` and lowerCollar.face supply
a point of X. Applying that total function supplies a point of side, regardless
of the partial source. `TriadR5Adapter` proves OneTriad5.side_nonempty,
OneTriad5.side_ne_empty and no_emptySide_upgrade. Thus the precise-reason
alternative of D3 applies. The target freeze remains unchanged. This issue is
independent of the accepted old pointwise-transport obstruction.

## Completed product construction

The concrete base is P = [0,1] times S3, with its smooth cylinder structure
transferred to EuclideanHalfSpace 4. Its boundary is the disjoint union of
two copies of S3. X is P times [0,1], with the required product corner model.
TriadR5Instances.noHandles5 supplies the full OneTriad5 record. Its side is
proved equal to the inverse image of the intrinsic boundary of P under fst,
and is nonempty. All handles are absent and the actual singular-homology
incidence map is proved zero. Both cut transports use verticalTransport.
The side is a smooth collared union of the two inner-interval endpoint faces,
constructed by gluing disjoint half-collars and exchanging the interval
coordinates. Every collar, regular-level, side and off-corner field is supplied.
