# PROOF_DAG — rows 3 and 4

All sizes and readiness judgments are ARGUED estimates. S ≤ 300 substantive Lean lines, M ≤ 1500, L above.
"Plan-ready" = a weaker prover can do it from the plan written here, with the named suppliers. Names without a module are in
namespace `Poincare4D.Thm51Rows34` of this scope.

## Done here (COMPILED, official builds exit 0)

| Node | Content | Module |
|---|---|---|
| D0 | `carriedSpines`, `restrictSpines`, `stageMap_lowerSpine`, `lowerSpine_mono`, `SpineComplement`, `spineInclusion`, `complementStageMap` | `R34Carrier` |
| D1 | `linkingCircle`, `distinguishedTorus`, `TorusCompression.sphere` (the surgered sphere as a continuous map) | `R34Row3` |
| D2 | `connecting_track`, `spine_pullback`, `transferMap`, `secondMeridianFilling` (Lemma 4.1 last clause on the corrected carrier, trees without terminal vertices) | `R34Transfer` |
| D3 | zero tower in coordinates; `zeroInternal` with `zeroInternal_agreement`, `zeroInternal_proper` | `R34Instances` |

## Row 3

| Node | Statement | Depends on | Suppliers | Size | Plan-ready |
|---|---|---|---|---|---|
| A1 | converse of `spine_pullback`: `compare T '' lowSpine T = val '' lowerSpine (carriedSpines T 2) 1`, and the same for `C₁` | D2 | `connecting_track`, `attach_congr`, `InfiniteCorrected.homeomorph_block` | S | YES: mirror the two cases of `spine_pullback`; the cylinder case uses `attach_congr` with the equality reversed |
| A2 | `lowSpinePi1Target` for trees without terminal vertices | A1, objects of `actual_low_spine_complement_pi1` on the path | `lowSpineComplementPi1Target_holds`; Mathlib `FundamentalGroup.map` functoriality | S | YES after an environment change by the lead |
| A3 | remove `NoTerminalVertices` in favour of `LowNonterminal T 2` in D2 and A2 | — | the uses of the hypothesis inside `MeridianDisk`, `SourceMeridian` (other scopes) | S–M | PARTLY: needs reading where the hypothesis is used; alternative is a tree-extension lemma (dependent types, M) |
| A4 | `torusOffTarget` | D0 | `ThreeStageMeridian.local_not_core`, `FiniteKinkBoundary.localInclusion_mem_iff`, `InfiniteCorrected.adjacent_block_equal_iff` (block overlaps only along seams), `cp1` clause 4 (track off the boundary after its top) | S–M | YES. Do this FIRST: it validates `Row3Output` |
| A5 | `torusMeetsOnceTarget` | A4 | `TorusCommutatorTarget.facePuncture`, `faceBPoint` and the proofs in `TorusCommutator` that the generator crosses the face torus once; `connecting_track` | M | PARTLY: the crossing computation exists only inside earlier proofs, not as a lemma |
| A6 | both generators of `τ₂` bound disks in `T₃ − C₁₋₂` (`compression`, `dualCap`) | A4, D2 | `sourceMeridianNullTarget_holds` (every normal circle of a second-stage core is null; not on the path) or `secondMeridianFilling` plus a slide; a homotopy in the plumbing chart from a torus generator to a normal circle of one sheet | M | PARTLY: the chart homotopy is routine (`KinkyPlumbing.closedRealization` coordinates), the slide needs the earlier module |
| A7 | `row3OutputTarget` (assembly) | A4, A6, D2 (or A3) | — | S | YES |
| A8 | `CylinderSphere ≃ₜ GeometricDualMeridian.Sphere` | — | Mathlib only (radial projection of the boundary of a convex body) | S–M | YES |
| A9 | statement and proof of "algebraic dual" for `TorusCompression.sphere` (signs, pairing, Whitney loops null) | smooth structure near `C₃`, A5 | orientation/intersection-number infrastructure (not located in this scope) | DESIGN-OPEN | NO |

## Row 4

| Node | Statement | Depends on | Suppliers | Size | Plan-ready |
|---|---|---|---|---|---|
| B0 | decision 1 of SPEC: pin `GeometricTower.spines` to the accepted cylinders, or generalize row 3 | lead | — | S (pin) / L (generalize) | lead decision |
| B1 | `(zeroInternal m n).Negligible D` | D3 | `ZeroKinkCoreComplement.complementCoordinates`; both `{‖w‖ > λ(z)·r}` and `{w ≠ 0}` deformation retract radially onto the rim `{‖w‖ = r}`; Mathlib homotopy equivalence ⇒ `π₁` | S–M | YES. Gives a nondegenerate true instance of `Negligible` |
| B2 | chart of a block neighbourhood onto the `ConnectedWhitneyMove` model | row-2 smooth realization | `ConnectedWhitneyMove.chart`, `contDiffOn_chart`, `ThreeStageSmoothAtlas.blockMap` | M | NO: the pair of sheets to be separated comes out of B4 |
| B3 | `RelativeCoreMove` from a finger/Whitney move in a chart off the spine | B2 | `exists_actual_whitney_move`, `exists_whole_connected_whitney_move` | M | after B2 |
| B4 | Lemma 3.1 on the corrected carrier: algebraic dual ⇒ Casson moves ⇒ geometric dual and π₁-negligible core | A9, B3 | `GeometricDualMeridian.loop_nullhomotopic`, `tubeMeridian_last_kills`; `core_reembedding` (`ActualNormalCassonMove` and neighbours, not audited here) | L | NO |
| B5 | "regular neighbourhood of `C₁ − C₃¹` is a tower": from moved cores to a tree `T`, an `InternalTower` and its `GeometricTower` | B4, row 2 smooth | calibration `PlacementSuppliersR3.correctedCalibration`; tubular neighbourhoods | L, DESIGN-OPEN | NO. This is the largest unrepresented step |
| B6 | `theorem41Target` | A7, B4, B5 | — | M after its inputs | NO |
| B7 | `theorem42Target` | B6, sub-tower operation (row 5 list in SPEC §4), commutator computation p. 388 l. 1331–1337 | `TorusCommutator` (earlier scope) | M–L | NO |
| B8 | chain of `w` reembeddings and its collars; `cleanCollarTarget` extended to all `j` | B7 | `CleanAnnulus`, `distinguishedTorus`, `BlockSpine` levels of the cylinder | L, DESIGN-OPEN | NO |
| B9 | disks `δ^i`, Norman trick, framing (*), triangular basis, `V₅¹` | B8, intersection numbers | not located | L, DESIGN-OPEN | NO |
| B10 | Addendum to Theorem 3.2 on the corrected carrier | B4, B5 | — | L, DESIGN-OPEN | NO |
| B11 | `theorem43Target` | B8, B9, B10 | — | L | NO |
| B12 | `theorem44Target` | B11, B10, D2/A3 with `complementStageMap` (p. 391 l. 1473–1477) | — | M after its inputs | NO |

Chain: `A4 → A6 → A7`; `A1 → A2`; `A9 → B4 → B5 → B6 → B7 → B8 → B9, B10 → B11 → B12`. Row 5 consumes B12.

Work a weaker prover can start today from this file: A1, A4, A8, B1 (independent of each other), then A7.
Not ready for any prover: A9, B5, B8–B10 need further design; I did not find the intersection-number layer they require.
