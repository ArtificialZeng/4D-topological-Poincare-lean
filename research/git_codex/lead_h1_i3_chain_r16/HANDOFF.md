# LEAD-R16-H1-I3 continuation 3 handoff

The shared five-dimensional relative disk theorem is proved in [DGPConclusion](source/DGPConclusion.lean). Both I3 general-position leaves are closed. The exact target now follows from the single open premise `AdmittedExchangeRoutingLeaf R` through `i3GeometryW_of_exchangeRouting`. [Official receipt](build/I3CDiskGeneralPosition-001.json)

| Target | Status | Verified result |
|---|---|---|
| T1 | Five-dimensional statement and all three exact adapters compiled | `DGPStatements`, `DGPInterior`, `DGPMarked`, `DGPI5`. See [DGP_PLAN.md](DGP_PLAN.md). The first four official receipts are from the first 25 minutes. |
| T2 | DONE, NON-VACUOUS | `smooth_disk_by_finite_charts`, `embed_compact_region_by_finite_charts`, `embed_smooth_complex_disk_family`, `diskGeneralPosition_holds`. |
| T3 | DONE, NON-VACUOUS | `regularize_embedded_complex_disk` and `regularize_embedded_complex_family` keep the whole embedding, the literal thinner shell, the support window, and family disjointness. |
| T4 | Both frozen I3 leaves compiled. I5 REDUCED | `markedRelativeGeneralPosition_holds`, `admittedInteriorGeneralPosition_holds`, `i3GeometryW_of_exchangeRouting`, and `transverseDiskApproximationLeaf_of_boundaryPackets`. |

The embedding update uses a cutoff and three five-dimensional parameters. Each unwanted equality with at least one moving point is solved for one of the parameter vectors. The other two vectors and the source data have dimension at most fourteen, making the forbidden parameter set null. The update preserves all attained ranks and separated pairs. In the final frontier pass, actual compact native level flow and scalar regularization are used together with compact embedding stability. The continuous homotopy in the frozen result remains in the prescribed open band, keeps the open disk in its moving region, and fixes the thinner shell throughout.

The four-dimensional face family assertion is false for relative data. Take the two coordinate disks of the unit polydisk of `ℂ²`. Their prescribed outer shells are disjoint. For any permitted relative homotopy, the difference on the boundary of the product of the two source disks stays nonzero. At time zero the difference is `(z,w) ↦ (z,-w)`, of degree one at zero. The two final disks intersect. `coordinate_disks_must_intersect` verifies the endpoint obstruction directly using Brouwer fixed point, and `coordinate_disk_annuli_disjoint` verifies the positive input. [Official receipt](build/DGPHalfFaceObstruction-001.json) [Exact argument](DGP_PLAN.md)

The I5 frozen input consists of arbitrary continuous generator loops with band contractions. It has no regular embedded circle or radial germ. The strongest compiled adapter reduces it to the open `I5GeneratorBoundaryPacketLeaf U`. The packet contains regular generator annuli and independent continuous fills. `attach_shell_to_filling` and `collaredGenerators_of_boundaryPacket` glue these and preserve their exact boundary and radial derivative. Choosing regular representatives in the actual interior frontier, transporting their classes and contractions, and obtaining the disjoint radial germs are still part of the producer. The paired exact-filling theorem for every `EmbeddedFrontierCircle` has a compiled singular-boundary counterexample, so the regularity of the replacement circle must be proved. The frozen I5 target and original I3 target are unchanged.

[DGPWitness](source/DGPWitness.lean) supplies a genuine positive disk in the accepted native standard cylinder, with a regular crossing on its fixed shell. [DGPI5Witness](source/DGPI5Witness.lean) and [DGPI5BoundaryWitness](source/DGPI5BoundaryWitness.lean) supply a genuine count-one regular generator, signed radial germ and independent continuous fill, and apply the compiled constructions to that packet. The shared geometric theorems and exact I5 packet assembly are NON-VACUOUS. The marked I3 adapter uses the actual original annular filling once `AdmittedCollar M` holds. No proof in this run establishes that extra regularity for the actual marked annulus from arbitrary original input. Producing it, and the actual cut `InteriorDiskRequest` data, is in the remaining routing obligation. The formal I3 adapters are unconditional inhabitants of their frozen leaf propositions.

[I3CAudit3-002](build/I3CAudit3-002.json) exited 0. The kernel walk checked 465 owned declarations and 70,062 declarations in their transitive closure. The axioms are `propext`, `Classical.choice`, and `Quot.sound`. The audit checks ownership, exact final interfaces, and the dependencies from the I3 and I5 adapters through the chart and frontier steps.

The lead must decide whether a separate half-face statement is needed with weaker intersection requirements or restricted to already embedded input. The exact full I3 theorem awaits exchange routing. Completion estimate for this continuation is 90 percent.

## Continuation 2 handoff retained for provenance

# LEAD-R16-H1-I3 continuation 2 handoff

The canonical target remains `i3GeometryW R = improvementGeometry R 2 (seqProg (stepW i3Allowed))`. [I3CContinuation.lean](source/I3CContinuation.lean) proves `i3GeometryW_of_remaining_three_leaves`. Its exact remaining premises are `MarkedRelativeGeneralPosition U`, `AdmittedInteriorGeneralPosition U`, and `AdmittedExchangeRoutingLeaf R`. The unconditional target is open.

## T1. Relative general position

- The original homotopies produce the actual paired continuous collar packets. `actual_collaredDiskFamily` constructs those packets from `OriginalDisks`, and `actual_collaredDisk_interior_read` gives a continuous disk off both physical sides on its open disk with the exact marked shell and the original band. [I3CActualDiskPreparation](source/I3CActualDiskPreparation.lean)
- The paired split has a false embedding supplier on every actual positive packet. `paired_interiorEmbedding_refuted_by_originalDisks` checks the actual input, and `paired_smoothDiskFamily_isEmpty` and `paired_transverseDiskFamily_isEmpty` show why the subsequent interface is empty there. At a physical cap the height of a globally smooth read has an extremum, so every two-sided derivative is tangent. The canonical one-sided `MarkedSurface` remains the interface. [I3CPairedObstruction](source/I3CPairedObstruction.lean)
- `admitted_interiorSite_of_native_chart` gives all frozen R2 site fields, including the signed radial derivative and exact smaller shell, for the actual `InteriorDiskRequest` when its closed disk is contained in one native interior chart. `actual_interiorDisk_chart_point` produces those coordinates locally at each point. The proof uses relative smoothing and dimension drop of the bad double-point and rank parameters, then transfers through the native partial diffeomorphism and the isometric `Disk 2` parametrization. [I3CInteriorSiteChart](source/I3CInteriorSiteChart.lean)
- `exists_small_scalar_regularPerturb` removes critical zeros by choosing a small affine first-jet perturbation with a nonnegative cutoff. `levelMotion_near_disk_frontier` supplies the exact native defining-function translation on a uniform window around the compact set of actual frontier hits. `frontier_regular_read_of_regular_shell` builds the cutoff from the compact set of inner level hits and applies the update to a smooth disk with already regular shell. It gives frontier regularity on the entire closed disk with the exact thinner shell, band and physical-side memberships. Preservation of immersion and injectivity through that update is open. [I3CFrontierRegularRead](source/I3CFrontierRegularRead.lean)
- `finite_native_disk_charts` produces finite controlled native chart reads with open balls covering the compact source and each closed ball still in its designated chart. Remaining work includes relative approximation and perturbation across this atlas, with double-point avoidance across chart boundaries and preservation of the attained rank and embedding. The marked disk also needs an actual admitted crossing collar and a proof that the available small frontier-regular update preserves rank and global injectivity. The accepted `GPL.Global.globalDiskTransversality_holds` verifies transversality for two already immersed sheets in a four-dimensional carrier. Its source and hypotheses do not supply either native five-dimensional disk construction.

## T2. Finite loop presentation

`finiteLoopPresentationLeaf_holds` proves the exact leaf unconditionally with height margin `d = 1`. Compactness of the frontier itself is also proved by `compact_frontier_of_high_tail`. For the loop construction, properness and closedness make the tail portion at or below level `h + 2` compact. A finite double refinement supplies path-connected patches and a homotopy comparison for paths in overlapping pairs. Any patch touching the outer open region lies in the larger region where the original bottom or top deformation is controlled. The proof uses pair marks and one base mark per patch per side, divides paths into finite segments, and uses `Inv2` to move the base point along its physical side. Paths lying entirely outside the patches use the original deformation with both endpoints fixed. The reduction gives `FinitePresentationLeaf R` with the same finite family. [I3CFiniteLoopAssembly](source/I3CFiniteLoopAssembly.lean) [Official receipt](build/I3CFiniteLoopAssembly-001.json)

## T3. Exchange routing

- The proved paired subtraction argument is ported on the canonical interior placement. `half_subtract_preserves_invUpTo_two` handles either allowable index of half subtraction using the curved cocore boundary and its equator. `half_two_attach_preserves_invUpTo_two` proves the half index-two attachment effect. `half_attach_preserves_invUpTo_two_of_same_component` also permits a half index-one attachment when all old attaching points are already in one old ambient component. [I3CPaired](source/I3CPaired.lean) [I3CHalfTwoSubtract](source/I3CHalfTwoSubtract.lean) [I3CHalfTwoAttach](source/I3CHalfTwoAttach.lean)
- `markedRelations_of_retained_originalDisks` reads the exact homotopies as marked relations when the prescribed disks are retained. The zero-preliminary-step branch is compiled when those relations hold in the old tail. [I3CRetainedDisks](source/I3CRetainedDisks.lean)
- `AdmittedExchangeRoutingLeaf R` remains open. The remaining geometry must produce the cut interiors and side cores, parameterize them as allowable sites, and prove a finite progression under every result in one bounded band. For a half index-one attachment that merges different old components, preservation requires a check on the opposite side or a later repair before the terminal state. The route must establish `MarkedRelations` for its terminal presentation in the literal core union.

## Lead decisions and scope

This is the canonical I3 chain. Boundary-touching exchanges use interior and half sites under the lead decision. The new I4 consumer is `I4C.improveTargets_of_geometry_R22`; it consumes the same `i3GeometryW R` and uses `i4GeometryWR22 R` for the next improvement. No new interface decision is required for the compiled reductions. The continuation used the current R16 builder and non-vacuity checks, with all writes in this scope. See the five chart target type checks and the global target check in [I3CAudit2](source/I3CAudit2.lean).

## Continuation audit

[I3CAudit2-003](build/I3CAudit2-003.json) exited 0. It type-checks the five library chart targets and the global target, the unchanged I3 definition, the exact three-premise reduction, and the proved finite loop leaf. It checks declaration ownership and the principal proof dependencies, then walks 730 owned declarations and 64,736 declarations in their closure. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. All 55 local Lean sources match current exit-0 receipts, source snapshots, and build objects.

Continuation completion estimate is 60%. One of the four mathematical leaves is closed, both general-position leaves have compiled geometric subcases, and the routing work proves individual effects without the finite route.

## Run 1 handoff retained for provenance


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
