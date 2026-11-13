# R4 plan and field changes

The lead is Claude. Scope is LEAD-CX-TRIAD-R4. R3 source remains frozen.

## Retained field types

R4 imports R3's Faces, Layer, Filtration, Homology, Classes, Marks, EndCollar,
ClosedFour, LevelCollar and Regular directly. Every field has exactly the
R3 type, including actual adjunctions, full free faces, lower-fixed
transports, actual singular homology and generator equations.

OneTriad4 retains compact, hausdorff, manifold, lower_manifold,
upper_manifold, faces, boundary_eq, lowerCollar, upperCollar, resident,
filtration, homology, classes, marks, regular, twoSmooth and threeSmooth
with their exact R3 types. StandardHandleSmooth and its intrinsic face
collars retain their imported R3 types.

## Changed fields

| R3 field | R4 field type change |
|---|---|
| two_cells_smooth | ContMDiffOn on the complement of Corner 2 |
| three_cells_smooth | ContMDiffOn on the complement of Corner 3 |
| two_cells_tangent | Injective mfderiv requires q ∉ Corner 2 |
| three_cells_tangent | Injective mfderiv requires q ∉ Corner 3 |
| two_attach_smooth | Regular initial attachment is ContMDiffOn OpenFoot 2 |
| three_attach_smooth | Regular middle attachment is ContMDiffOn OpenFoot 3 |

Corner k is exactly Foot k ∩ FreeFace k. OpenFoot excludes FreeFace and
OpenFree excludes Foot. Four explicit fields two_foot_smooth,
three_foot_smooth, two_free_smooth and three_free_smooth require the
characteristic maps restricted to those open faces to be smooth, using
the unchanged StandardHandleSmooth face charts. This implements L1's
face restrictions alongside the off-corner cell requirements.
Continuity at corners follows from the retained continuous characteristic
maps. Seam and full-face equations hold there.

Boundary, handleToRelativeHomology and both traces retain the same derived
definitions. CoefficientExport retains its equality to the derived boundary.

## Corner test

no_immersed_last_handle_corner concludes noninjectivity of the corner
derivative under its Euclidean seam/face hypotheses. R4 supplies no
injectivity premise at that point. Its smoothness field also excludes that
point. The polynomial cornerMap has an injective derivative throughout
the nonnegative quadrant except where both normal coordinates vanish.
The corner sanity module will prove this and check R4 projection types.
This tests local compatibility only.

## Deliverables

Probe and officially compile the target, freeze its hash, then reuse the
R3 no-handle term's retained projections to build Instances4 and prove
noHandles4_boundary_zero. Compile corner sanity. Inspect the exact old
PresentationExportR3 fields and record L2's precise missing-field list,
with a compiled Section10AdapterTarget pinning the consumer types. Finish
with a throwing all-owned safety/closure audit, REPORT and HANDOFF.
