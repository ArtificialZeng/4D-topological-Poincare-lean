# H2 frame R2 changes

The R1 freeze and all R1 build sources are preserved. R2 uses a build
environment under `r2/` so that the H3 comparison dependency does not change
R1's environment or receipts. The mathematical baseline is the same anchored
realization and the same frozen `H2TargetR21`.

| Question | R1 declaration → R2 declaration | Change |
|---|---|---|
| Q1 | `Windows` → unchanged | The same initial, middle, finish and provenance indices. |
| Q1 | `E1Selection` → `E1SelectionR2` | Keep selection zero, strictness, forward cuts, odd Q width and the old bracket. Require `select i % 2 = i % 2` at every slot. `first_parity_of_e1R2` transports the parity through the H1 buffered selection. |
| Q1 | no R1 adjacency field → `H6ConsecutiveWindows` | The literal shared-cut route to H6 `ChunkSystem.cover` and `Itinerary.continuation` pins `finish i = first (i+1)`. `raw_cover_of_consecutiveR2` proves the numerical raw-shell cover. The frozen H6 interface can also accept separately constructed coverage and seams, so the equation stays out of H2. |
| Q2 | `A2Target`, `A2PushOff` → `SlabPushR2`, `A2TargetR2` | Use one closed-embedding isotopy on the whole raw shell, fixed off the width-two collar. Its Y/Q restrictions and the actual slabs give the enlarged carriers. The pushed whole shell avoids the added slab interiors. |
| Q2 | `SlabInclusions` → `SlabFaceMapsR2`, `CornerRetractionR2` | The carrier map restricts the actual time-one push. Both face maps compose it with the respective corner retraction. The retractions fix their target marks and are homotopic to the corresponding inclusions in the enlarged carrier. |
| Q2 | `B1Target` → `B1TargetR2` | The three zero maps are computed on those specific continuous maps. The Y fundamental groups and the component-aware Y⁺/Q⁺ face comparisons are unchanged. |
| Q3 | `NativeCut` → `NativeCutR2`, `NativeProductCollarR2` | Extend the lower sublevel by a regular side product before the adjunction. The level coordinate follows a positive rescaling of `-S.V`, and the entire side strip is already in `before.carrier`. |
| Q3 | `AttachedCut`, `MorsePresentation` → `CollaredAttachedCutR2`, `MorsePresentationR2` | Retain the actual foot, cell, one-layer adjunction, and upper sublevel on the product-extended before piece. |
| Q3 | `B3aTarget`, `B3bTarget` → `B3aTargetR2`, `B3bTargetR2` | Use the revised cuts and the same marked handle matches. Keep transport of the native height and require the time-one opening smooth. A3's CollaredFace and BoundaryData fields pin the horizontal face levels on the opened marks. They supply no collar-germ equation relating the unopened core to the push. The freeze therefore takes the smooth-opening branch, and the flow export must supply its rescaling. |
| Q4 | `C2Target`, `SlidBody`, `KernelChange`, `c2_boundary_zero` → unchanged | Coefficient moves remain as stated. Iterate signed unit slides inside the proof that realizes a coefficient. |
| Q5 | `D1Target` → `D1TargetR2` | Preserve individual embeddings and constrain their entire tracks to `Z.carrier \ Z.side`. The intersection of B and X is in the marked upper/lower seam or the common sides. `D2Target` is unchanged and owns the dual trivial disks. |
| Q6 | unnamed diagram incidence → `Diagram106Labels` | Parameterize active keys, label bars and slab footprints, away slots and interval orientations, and the inherited seven-stage keys. No printed vertex labels are assigned. |
| Q6 | `LegacySlabs`, `E2Incidence`, `E2Target` → `LegacySlabsR2`, `E2IncidenceR2`, `E2TargetR2` | Each active source and target is the region realized by its bar. F:3727 fixes the S³ base as the closed difference of the actual successive B lower and Z upper marks, with interval [0,1]. F:3728–3739 fixes the away closed differences of improved end neighborhoods and the Spec 5 inheritance of the other slabs. Inherited stages sit inside the labelled Spec 5 stages and end in the actual slab footprint. |
| Q7 | `C3Target` → `C3TargetR2` | Only `classToTailTargetR21` on the actual revised blueprint. `C3Literal` and its established reduction are still available for a geometry that supplies that case. |
| Q7 | bare `JointExportR4.compare_d` → `CompareTargetR2` on the same `JointExportR4` | In each local relative quotient, the corresponding column is represented by the actual characteristic cell and its oriented relative class. Even chunks use the swapped disk factors and the dual orientation. The class must survive in the chosen local quotient. Zero compare maps are excluded in each degree with an actual label. |
| Assembly | `FrameData`, `FrameChecks`, `VerifiedFrame` → corresponding R2 declarations | The existential choices remain coupled at one actual `H1Output`. The old sphere, export, A1/A3/A4, B2/B4, C1/C2, and D2 producers/checks are reused. |
| Assembly | `blueprint`, `tailProvenance`, `H2LeavesAt`, `H2Leaves` → R2 declarations | The frozen destination is unchanged. E2 depends on the selected diagram parameter. `h2Target_of_leaves_R2` is conditional on `H2LeavesR2`. |

## Compiled obstruction scope

`positive_frontier_meets_side` derives the resident on *either* physical side of every positive improved frontier from the anchored outside point, noncompact W, and the H1 component conditions. `no_literal_slab_inclusions_of_neat_marks` uses the raw Y corner at that resident. `not_old_h2LeavesAt` refutes the full R1 frame at every actual H1 output. A bare `FrameData` type does not itself assert the forward positive windows. The exact obstruction on it is `old_frame_impossible_at_positive_window`. Similarly, the bare B1 group clauses alone do not assert disjoint opened marks.

`not_old_b3b_of_critical` refutes old B3b, hence old B3a+B3b, whenever the chosen state has an index-two or index-three critical point. A point halfway up the side strip was forced to lie in the alleged cell. The canonical side is the image of the old side through the adjunction, and the adjunction quotient forces a cell meeting it to meet there at a foot. The frozen feet avoid the side. R2's `side_strip_in_extended_before_R2` shows where that point goes before attachment. The zero-critical product case remains legitimate. Single-critical windows still require distinct heights for same-index critical points. Ordering by index alone does not provide that separation.

## H3 and the printed diagram

D1's support and contact constrain sets, while `FlowExportR3` requires a single height and flow. `flow_height_agrees_at_BX_overlap` gives the necessary scaled-height equality. A flow gluing proof still needs compatible collar-coordinate and scaled derivative/vector-field germs on each seam, a coherent local flow/time normalization, and global domain/proper support control. Individual moving cells also give no simultaneous attaching-family clearance.

Printed page 444 must settle the active slot keys, ordered vertex bars and their actual adjacent face regions, the exact slab footprint labels and away interval positions, and the assignment of inherited stages to the Spec 5 sequences. The raw arrays can represent inactive slots by empty endpoints. The text pins the S³ difference and the stated away/toward constructions independently of the unread keys. H3 A2e/SUPPORT and final H6 chunk coverage still need the realized marked incidences.
