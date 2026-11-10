# Actual slabs: R2 field supply ledger

**BLOCKED / incomplete revision.** No honest full no-handle or 2/3-handle
instance has been constructed. `RegularComparisonR2` is a provisional repair
contract, not an accepted replacement interface. The examples compiled in
`ProductCollarComparisonR2` test only collar reparametrization, not these full
records. Nothing here makes the R1 interface admissible again.

The literal original band is
`originalBandR2 R a b = {w | a ≤ R.function w ∧ R.function w ≤ b}`.
`originalBand_compactR2` supplies its compactness. It supplies neither its
intrinsic faces nor a B/X presentation. A regular-level assumption is needed
for a smooth cut, and proper relative 2/3 normalization is still additional
geometry. A parity-labeled B/X piece need not be an original g-band.

Names `R.data`, `R.inputs`, `R.exhaustion_eq`, `R.point` refer to the actual
`OriginalRealization U`; the same R is retained throughout the proven point
adapter. No function or map from an assumed replacement cobordism is used in
that adapter.

## Named missing constructions

| ID | Missing construction, not a theorem claimed here |
| --- | --- |
| M01 | Neat compact band/B/X triad construction: actual intrinsic faces, corner atlas, smooth embeddings, relative collars, side product and commuting corner compatibility. |
| M02 | Finite relative 2/3 normalization on one characteristic carrier, including full disk-product adjunctions and intrinsic outgoing faces. Original all-stratum g-attachments alone do not supply it. |
| M03 | Regular collars/rounding comparison: distinct characteristic and regular-cut realizations, specified transports, lower/side protection and intrinsic outgoing-face comparisons. |
| M04 | Oriented relative handle excision: each standard pair generator, basis isomorphisms and actual cell-pair generator equations. |
| M05 | Cycle-to-relative-class construction and uniqueness from the same filtration's exact pair/triple comparisons. |
| M06 | Marked belt and attaching tubes from the actual characteristic cell/foot maps, including normal-coordinate and middle-face identification. |
| M07 | Allowed relative Morse modification with the desired boundary values, critical indices/centers, protection and comparison to the original R. A continuous interpolation alone is not such a construction. |

## New R2 records: every field

| Record.field | Existing supplier for an original band, or missing construction |
| --- | --- |
| `OriginalStageComparisonR2.index` | `R.exhaustion.exists_superset_of_isCompact`; implemented in `compactStageComparisonTargetR2_holds`. |
| `.map` | Inclusion into `{g ≤ R.inputs.level n}` using `R.exhaustion_eq n`, then inverse of `CountableBufferedAttachments.stages(...).homeo`; implemented in `compactLiftR2`. |
| `.same_point` | `R.point n`, followed by that very homeomorphism's inverse equation; proved in `compactLift_pointR2`. |
| `CanonicalSphereRecordR2.marks` | M06, after M01/M02. No actual-band supplier identified. |
| `.classes` | M05, after M04. No actual-band supplier identified. |
| `CanonicalCoefficientExportR2.map` | `canonicalExportR2 S` defines it from the assumed S's canonical boundary. This supplies no S. |
| `.canonical` | Definitional equality in `canonicalExportR2`. An arbitrary q cannot replace it without proving q equals that boundary. |
| `RegularComparisonR2.function` | M07. `R.function` exists, but does not automatically have the required relative face values. |
| `.smooth` | For the unchanged function restricted along an already supplied smooth triad inclusion: `R.data.smooth` and composition. For the modified function: M07. |
| `.lower` | M07/M01, no theorem from an exhaustion restriction. |
| `.upper` | M07/M01, no theorem from an exhaustion restriction. |
| `.side` | M07/M01, including the actual side marking. |
| `.cuts` | M07/M03, common regular cuts for the actual relative function. |
| `.cut_order` | M07/M03; constants with this order alone do not give the remaining fields. |
| `.final` | M03, between the characteristic terminal carrier and regular triad. |
| `.final_lower` | M03, on that SAME homeomorphism. |
| `.final_upper` | M03, on that SAME homeomorphism. |
| `.final_side` | M03, on that SAME homeomorphism. |
| `.initial` | M03; source is the characteristic initial carrier, target the actual regular sublevel. |
| `.middle` | M03; source is the characteristic after-two carrier, target the actual regular middle sublevel. |
| `.initial_upper` | M03, comparison of the intrinsic source upper face with the regular cut. |
| `.middle_upper` | M03, comparison of the intrinsic source upper face with the regular cut. |
| `.initial_transport` | M03. The standalone product model has `productTransportR2`, but no full intrinsic-triad instance is supplied. |
| `.initial_start` | M03 on the chosen transport; `productTransport_startR2` verifies the separate product port. |
| `.initial_end` | M03, same characteristic inclusion and final realization; no actual-band producer. |
| `.middle_transport` | M03; the transport must move old upper points, as `corner_requires_transportR2` proves conditionally. |
| `.middle_start` | M03, same chosen maps. |
| `.middle_end` | M03, same chosen maps. |
| `.initial_fixed_lower` | M03; `productTransport_lowerR2` checks the separate product port only. |
| `.middle_fixed_lower` | M03; no proper/support/side preservation theorem follows from this lower-face equation. |
| `.original_stage` | `compactStageComparisonTargetR2_holds R Z.carrier Z.compact` (a Nonempty witness, obtainable by choice). This is provenance only. |

## Inherited characteristic data: every field remains an obligation

R2 reuses the independent characteristic geometry/homology records from R1;
it does NOT reuse `RelativeModification` or `ActualRelativePresentation`.
The following is a field-by-field supplier ledger for that inherited portion.
Multiple field names in a row have exactly the same missing supplier.

| Record.field(s) | Existing supplier / missing construction |
| --- | --- |
| `CompactTriad.carrier` | Original g-band carrier can be defined explicitly. Correct B/X carrier: M01. |
| `.compact` | For a g-band: `originalBand_compactR2`. For B/X: M01. |
| `.charts`, `.manifold` | M01. Native ambient charts are `CappedBoundary.cappedChartedSpace` and `CappedBoundary.isManifold_capped`; those do not themselves construct subspace corner charts. |
| `.inclusion_smooth`, `.inclusion_tangent` | M01, for that very carrier and its chosen charts. |
| `.lower`, `.upper`, `.side` | M01, with parity/slab face identification. |
| `.lower_closed`, `.upper_closed`, `.side_closed` | M01. Closed level sets alone do not identify the desired faces. |
| `.lower_upper` | M01, after the actual collared convention. |
| `.boundary_eq`, `.face_normal_form` | M01, intrinsic boundary and actual chart-neighborhood equations. |
| `.lower_face`, `.upper_face`, `.side_face` | M01; expanded in the next row. |
| `CollaredFace.charts`, `.manifold`, `.smooth`, `.tangent_injective`, `.collar`, `.zero_in`, `.zero_eq`, `.face_iff`, `.forward_smooth`, `.inverse_smooth` | Each requires M01 on the designated face. No source theorem supplying this complete record for a compact g-band was identified. |
| `CompactTriad.side_product`, `.side_lower`, `.side_upper` | M01. Smooth side-product compatibility and commuting corner collars are further required work, absent from this partial contract. |
| `RelativeFiltration.initial`, `.afterTwo` | M02 plus M01. These are CHARACTERISTIC stages, not the literal regular sublevels. |
| `.two`, `.three` | M02; R's original indices/strata need not be pure 2/3. |
| `.twoLayer`, `.threeLayer` | M02/M01; expanded below. |
| `.initial_collar`, `.initial_lower`, `.initial_upper`, `.initial_bottom` | M02 initial collar with the precise marking; no inherited g-sublevel theorem. |
| `.lower_in_middle` | Follows from an already supplied layer's lower-face equation; constructing that layer is M02. |
| `RelativeLayer.inclusion` | M02. R1's characteristic inclusions are retained only inside the characteristic model. |
| `.attach`, `.attach_embedding`, `.attach_interior` | M02/M01, with intrinsic outgoing target. `CommonFiniteData.attachingAt` exists for ORIGINAL cut cells; it is not this intrinsic-face comparison. |
| `.cells`, `.cells_embedding` | M02, actual full relative handles. Original complete cell maps are analogues, not an index-normalization theorem. |
| `.handle_smooth`, `.cells_smooth`, `.cells_tangent` | M02/M01; no standard disk-product corner/relative-handle producer identified. |
| `StandardHandleSmooth.charts`, `.manifold`, `.euclidean_smooth`, `.euclidean_tangent`, `.boundary_eq`, `.foot_collar`, `.free_collar` | Each requires the standard smooth disk-product/corner construction (part of M02). The present record even requests it when a layer's count is zero; that unused requirement should be redesigned before attempting a zero-handle full instance. |
| `RelativeLayer.quotient` | M02. Original analogue: `CommonFiniteData.stages_succ_carrier` and the actual stage homeomorphisms. |
| `.old_eq` | M02. Original analogue: `.stages_succ_lower`. |
| `.cell_eq` | M02. Original analogue: `.stages_succ_cell`. |
| `.seam` | M02. Original analogues: `.stage_seam`, `.attachingAt_original_point`. |
| `.lower_eq`, `.side_eq`, `.lower_collar`, `.side_collar`, `.upper_eq` | M01/M02 intrinsic-face bridge, absent from original physical trace statements. |
| `HandleHomology.orientationTwo`, `.orientationThree` | M04. |
| `.twoBasis`, `.threeBasis` | M04. |
| `.two_generator`, `.three_generator` | M04 with the SAME actual cell-pair maps. |
| `RelativeClassLift.classes`, `.square`, `.faithful` | M05. Existing `integralRelativeConnecting` and the three `integralRelative_exact_*` theorems supply canonical maps/exactness ingredients, not these full finite-filtration comparisons. |
| `MarkedMiddle.ascendingTube`, `.descendingTube`, `.ascending_emb`, `.descending_emb`, `.belt_eq`, `.attaching_eq` | M06 with M01/M02. |

Once these characteristic records are actually supplied, `incidence` is a
DEFINITION using `integralRelativeConnecting`, `integralSingularHomologyMap`
and `integralAbsoluteToRelative` on that filtration. No independent matrix is
supplied by R or chosen by the R2 export. Agreement with oriented geometric
intersection signs remains a separate theorem, not a property of free labels.

## Acceptance consequences

The point adapter is now compiled, strengthening the successful ingredients
but failed direct adapter attempt noted in review §C. That closes only its
three provenance fields. The full revision remains blocked on M01/M02/M04/M05
and honest instances. It must not be consumed as a repaired H2 interface.
