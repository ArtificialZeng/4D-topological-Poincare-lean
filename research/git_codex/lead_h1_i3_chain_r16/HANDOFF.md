# LEAD-R16-H1-I3 handoff

Scope `research/git_codex/lead_h1_i3_chain_r16`. The frozen `i3GeometryW R` remains conditional. The exact dependency list, size classes, and library π₁ review are in [CHAIN.md](CHAIN.md), with official source snapshots and receipts in [build](build).

## Verified work

- `I3CStatements` fixes the proposed leaves. `I3CReduction.i3GeometryW_of_leaves` reduces the identical target and supplies the exact original continuous deformation disks by `finite_original_side_disks_in_band`. Its word argument handles both physical sides, and its final continuation holds for every result.
- `I3CMixedObstruction.mixed_handleSiteR2_impossible` proves the frozen mixed placement impossible. The global Euclidean source and the range of the height function force the derivative to lie tangent to the physical side on the flat face. A future routing proof must use valid interior/half moves for boundary-touching events, or the lead can specify a new one-sided interface and a compatible model theorem.
- `I3CGeometry.markedSurface_of_relativeGeneralPosition` reduces the embedded transverse marked surface to `MarkedRelativeGeneralPosition U` using the actual continuous annular filling. `I3CAdmitted.admittedInteriorSite_of_generalPosition` derives every R2 interior-site field from `AdmittedInteriorGeneralPosition U`, including the sign and the exact attaching germ. The first proposed whole-shell supplier has an exact inner-wall counterexample in [CHAIN.md](CHAIN.md). The successor keeps a smaller exact shell.
- `I3CStrip.markedStripLeaf_holds` and `markedAnnulusLeaf_holds` are unconditional. The predecessor ambient extension was ported into the local `I3C` modules and rebuilt. The compactly supported flow is on P × ℝ, enters the actual cap uniformly at positive time, and preserves the supplied exact marked boundary and inward derivative. Local immersion, compactness, and the native cap lift give the one-sided strip. The old compact thinning produces the literal annulus.
- `I3CComponents.interior_two_preserves_invUpTo_two` is unconditional. Each disk has a path-connected attaching circle, and clopen component separation shows the finite batch preserves the old component relation. The closed cores add no points to either physical side. The actual strata-preserving trace retraction transports the two invariants.
- `I3CCoreHomotopy.interiorTwoBatchEffect_of_corePathLift` glues the entire given trace homotopy to the identity and transfers fixed-endpoint paths from the literal core union to the actual result. It produces the endpoint whiskers on the correct physical side using `square_boundary_homotopic`. The small hypothesis `InteriorCorePathLiftLeaf U` is discharged by the closed-cell comparison below.
- `I3COpenPath.pathLift_star_open_cover` gives the open-cover groupoid comparison for disjoint simply connected cells with path-connected overlaps. Its proof subdivides a path, replaces each piece, then concatenates the transported paths. `I3CClosedCellPaths.ClosedTwoCell.old_path_surjective` applies this to the punctured outer region and the disjoint open disks, and radially pushes the lifted paths into the old tail. `I3CBatchConclusion.interiorCorePathLiftLeaf_holds`, `interiorTwoCore_piOne_surjective`, and `interiorTwoBatchEffectLeaf_holds` prove the full terminal attachment effect, official build `I3CBatchConclusion-001` exit 0.
- `I3CLoopPresentation.finitePresentation_of_loopPresentation` reduces the finite relative path presentation to the based-loop case, using the two side component injections. The marked family is kept unchanged.

## Lead decision

Choose whether to retain the frozen R2 site interface and develop admissible boundary routing within it, or to specify a successor mixed-site interface with a true one-sided derivative and re-verify the handle model consumer. The verified obstruction applies to the direct mixed realization only. The old target allows interior and half placements.

The strongest terminal reduction, `i3GeometryW_of_loop_and_geometry_leaves` in `I3CBatchConclusion`, has exactly four open hypotheses.

1. `FiniteLoopPresentationLeaf R`
2. `MarkedRelativeGeneralPosition U`
3. `AdmittedInteriorGeneralPosition U`
4. `AdmittedExchangeRoutingLeaf R`

These are propositions with exact typed interfaces in the local sources. The frozen final geometry is conditional on them. The terminal π₁ proof supplies surjectivity and the finite relation test uses literally attached core disks. A separate kernel equality for the finite batch is outside that argument. The reference single-cell kernel theorem and its presence in source are recorded in [CHAIN.md](CHAIN.md).

## Build and audit receipts

All 27 owned Lean modules have source-matching official exit-0 receipts. The terminal reduction and both unconditional suppliers are checked by [I3CAudit-003](build/I3CAudit-003.json). Its kernel walk covered 453 owned declarations and 62,389 declarations in their transitive closure. The only axioms were `propext`, `Classical.choice`, and `Quot.sound`. The proof constants in the outer reduction and the existing consumer retain their frozen owners.
