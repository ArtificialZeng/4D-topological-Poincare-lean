# LEAD-CX-TRIAD-R5 — blocked design review

Lead: Claude. This is a proposed field diff, not a frozen R5 interface.
The requested nonempty-side product is incompatible with literal pointwise
fixation of the propagated side by the retained R4 cut transports. See
`source/TriadR5SideObstruction.lean` and `HANDOFF.md`. No proof route was changed.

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

## Field-by-field proposed diff from OneTriad4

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
| regular | Retain height, cut order, submersion, genuine collars, cut realizations, transport endpoints and lower fixation; see blocker below. |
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
| side | A subset of X, plus sides in A and B. | p.443 F:3584; p.444 F:3611–3613; D2. |
| side_closed | Closed side at each stage. | Compact face interpretation of the vertical boundary, p.443 F:3584; old CompactTriad.side_closed; D2. This is regularity data to supply. |
| boundary_eq extension | Boundary is lower union upper union side. | p.443 F:3568–3570, 3584; p.445 F:3637–3639; D2. |
| face_normal_form | Side is first normal zero, chosen end is second normal zero; corners occur at side intersect end. | p.444 F:3622–3624 and p.445 F:3637–3639 motivate faces with edge; old CompactTriad.face_normal_form gives the precise chart encoding; D2. |
| lower_corner / upper_corner | Intrinsic face boundaries correspond to side intersect lower / side intersect upper. | Same source and D2; may be consequences of the chosen normal-form and collar records rather than independent fields. |
| side_face | Actual CollaredFace, with smoothness and injective derivative of the side inclusion. | Old CompactTriad.side_face and CollaredFace; product side at p.443 F:3584; D2. |
| side_product | side homeomorphic to (side intersect lower) times unitInterval. | Specification 2, p.444 F:3611–3613; old CompactTriad.side_product; D2. |
| side_lower | Product coordinate zero exactly on lower. | Same specification and old side_lower; D2. |
| side_upper | Product coordinate one exactly on upper. | Same specification and old side_upper; D2. |
| two/three attach_interior | Entire attaching foot avoids the stage side, including foot corners. | Relative handle structure in Spec 3, p.444 F:3614–3617, with product side in Spec 2; old RelativeLayer.attach_interior; D2 explicitly requires this. |
| two/three side_eq | Outgoing side is the image of the incoming side under the characteristic inclusion. | Old RelativeLayer.side_eq; handles attach away from the preserved product side (Spec 2/3 above). This is the side-propagation hypothesis in the obstruction. |
| two/three side_collar | Stage inclusion respects the side collar, in the sense of old CollarsAgree. | Old RelativeLayer.side_collar; preservation of product side from Spec 2 and attachment away from it; additional compatibility data, not proved from the text. |
| initial/middle side_fixed | Extend R4 lower-fixed transport equation to all incoming side points. | D2 explicitly requires pointwise side fixation. No cited Freedman passage supplies it. It contradicts the retained cut/end equations for a nonempty propagated side. |

## Blocker and decision required

A product side reaches height 1. By the two side_eq equations it comes from
initialSide. At transport time 1, side_fixed and initial_end identify that
point with regular.initial(a), which has height at most cuts(0) < 1.
The compiled diagnostic proves side = empty from this field subset alone.
No corner chart, handle, homology or smoothness assumption is needed.

A possible correction for the lead to evaluate is preservation of the side
stratum and its three-dimensional base coordinate while allowing the interval
coordinate to change from cut*t to t. This keeps lower fixation. It is not
pointwise fixation of the entire side, and has NOT been substituted for D2.

D3 remains unimplemented because no R5 target is frozen. Empty sides avoid
this particular obstruction. No impossibility of an empty-side adapter is
claimed; constructing its compatible corner charts is a separate obligation.
