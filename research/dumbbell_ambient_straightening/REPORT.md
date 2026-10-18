# Author semantic account and exact scope

## Construction, rather than a requested conclusion as an assumption

For a genuine whole-space open embedding `φ : E3 → S3`, the actual frontier equality is proved by taking the inverse image of the frontier under the continuous open map, using injectivity to recover the closed unit ball, and using compactness to ensure every frontier point stays in the chart image. No frontier-recognition premise is added.

The canonical `FlatCellHeightCollar.exists_flatCell_height_collar` supplies a continuous height on the entire S3 and an actual S2 × [-1,1] product homeomorphism of its full height band. Its nonpositive and zero sets are exactly the chart closed ball and sphere. The generic source invokes the existing reference `exists_side_disks_of_height_collar` at `m = 2`, with the identity homeomorphism of the same S3. The resulting positive-side disk is constructed by that Brown theorem. The identity `D \ frontier D = interior D` identifies its range with the complement of the actual interior, rather than merely some disk with the same boundary.

The first closed disk remains the original map `φ ∘ Subtype.val`; its closed embedding follows from continuity and injectivity on the compact closed unit ball. Full cover, exact intersection, and common full boundary are derived from the complementary disk's proved range and frontier formulas. `FlatSphereStraightening.exists_two_cell_straightening` then applies its proved boundary correction and closed pasting while retaining the complete first-cell parameterization. The complementary disk and ambient homeomorphism are never assumptions of these results.

## Actual dumbbell instance and all markings

The second source consumes the proved actual `DumbbellWholeChart.isOpenEmbedding_wholeChart` and its **pointwise** `wholeChart_closedBall` formula. This discharges the complete generic input and rewrites every first-ball value to the original `CutDumbbell.sphereBall negative`; no extra ambient-comparison hypothesis remains.

The actual complementary disk's entire range and boundary image are obtained using the whole-chart image identities. The ambient homeomorphism is selected only after the proved actual existence theorem. Every later point, inverse, image, tube, and feet formula refers to this same selected homeomorphism. Tube and feet formulas are obtained by the existing exact `sphereBall_tube` and `sphereBall_feet` identities, preserving all original transverse and co-core parameters. They are not inferred just from equal centers or equal images.

The sources contain no private theorem, no named instance, and exactly 16 public declarations (6 + 10). The complete relevant proofs in `FlatCellHeightCollar`, `FlatSphereStraightening.exists_two_cell_straightening`, and `BrownSchoenflies` were read for this author construction. This report does not claim a new independent audit of the entire long reference closure; that closure is tracked as the existing controlled dependency.

## Limits

This proves ambient standardness of the complete original parameterized three-ball in the same S3. It does not yet prove that the transported marked feet/tube equal a separately specified standard Kirby marked configuration. The target formulas explicitly retain the original `ballHomeomorph` parameterization; their geometric interpretation remains visible. No ambient orientation calculation, preferred longitude or zero framing identification, parent Kirby-zero comparison, or full four-dimensional Poincaré endpoint is asserted here.

The generic-only fresh gate has already passed. Final two-source author results are recorded in `evidence/verification.json`; independent peer review is to be supplied separately. The old checkpoint notes remain historical and are superseded only by the current freeze and verification records.

## Final author gate

The final two-source author gate has actually completed with PASS in `evidence/verification.json`: both whole sources were rebuilt to fresh own objects with zero diagnostic bytes, all 16 public declarations were queried and used only `propext`, `Classical.choice`, and `Quot.sound`. The actual recursive header closure contains 5,782 source files; all 5,819 tracked source/configuration/checker hashes were unchanged. Both final source SHA values match `source-freeze.json`; forbidden and unresolved counts are zero. The official tool reports Lean 4.35.0. This is author verification, not independent certification.
