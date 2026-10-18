# Recovery checkpoint — verified canonical 451

Goal ACTIVE, unbudgeted: formalize the exact known four-dimensional topological Poincare theorem in Lean, with no sorry or nonstandard axioms, on latest official Lean or authorized 4.35rc3, and submit only if genuinely complete. The original endpoint is absent/incomplete/not submitted. Comparator/Nanoda not run. Never substitute desired embedding/framing/homeomorphism conclusions as assumptions. sources/ is READONLY.

Latest human asks completion/confidence. Answer candidly: whole formalization remains incomplete; no defensible completion percentage can be inferred from auxiliary module counts; subjective confidence of autonomous completion on the current route remains below 10%, not a calibrated probability or doubt about the already proved mathematical theorem. Commentary already answered, final should independently state same. No fresh ZIP request this turn.

Exact endpoint:
```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

## Actual current unified PASS

Session95685 DONE exit0: **451 local modules +41 vendored PoincareLib**,5016 jobs,7648 public axiom queries,531 recorded source/config hashes unchanged. Only propext/Classical.choice/Quot.sound, forbidden0. Lean4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, mathlib56a005855ea17e0b0958f73ec801ae140b0a1679. Authority research/build435stable/main-verification.json, main-build.log, main-axioms.log. Latest warnings863=857 module-system advice+6 deprecated-name,other[]. Reference closure451:591qinz+41PoincareLib,missing sources/objects0. Original qinz fd2f07fba4c6c102ba626c59153ad98da8f0d442 untouched; compatibility only stable435/differential-geometry. PoincareLib snapshot62db01af9388dc1d9b56b66d6674f4c09b2318a2.

STATUS.md and stable435/formal/README.md refreshed451. No root compile remains running. Next integration guard451/7648/531. Never rerun older integration scripts. Immutable prior440 snapshot research/checkpoints/stable-440/snapshot.json preserved; archive SHA ad31a568e57f8963fd2216fa7785e47e6d56b2754b47af7924aa2d518a3b6848. Save fresh451 snapshot after this checkpoint.

## Integrated since440: eleven sources,224 queries

All final sources and independent reports were completely read by root before integration; whole fresh author+independent peer compilation and all-public axiom gates PASS; all older source proof bodies preserved.

1. CutParentBall1/17, rootauthor/geopeer: actual cutCrossHomeomorph composed with closedCrossBall to B4, same complete co-core/tube markings and complete fold fibers. integration cut-parent-ball-integration.json,441/7441PASS.
2. CutCocoreCoordinates1/23, supportedauthor/cellpeer: full actual co-core normalized S3 coordinates and same sphereCocore closed embeddings, including all product edges, both signs. integration cut-cocore-coordinates-integration.json,442/7464PASS.
3. CutTubeBoundary+SphereCutTube2/18, geometryauthor/rootpeer: entire real cut tube on same S3, exact whole endpoint disks and complete co-core intersections. CutDumbbell1/29 rootauthor/geopeer: actual JoiningSpace adjunction homeomorphic to literal union of two feet and joining tube, not yet D3. CocoreBall1/33 cellauthor/rootpeer: genuine closed cylinder ≃ Euclidean closed D3 from actual convexity, complete boundary recognition, original attaching disk on boundary. integration sphere-tube-joining-cocore-ball-integration.json,446/7544PASS.
4. HemisphereCoordinates+CocoreHemisphereChart2/51, supportedauthor/cellpeer: entire unbounded ℝ×ℂ homeomorphism to true open S3 hemisphere, pointwise restricts to original full co-core; correct signedSwap and inverse. DumbbellSphere1/17 rootauthor/geopeer: JoiningSpace closed embedded in same S3, full D3 foot parameters, actual whole attaching disks on S2. CocoreAttachmentHeight1/17 geometryauthor/rootpeer: literal height F(u)=7/16 cos(u/2)-u/4 derivative≤-1/32 on all ℝ, global heightHomeomorph and inverse recovers original Re parameter. integration cocore-charts-sphere-height-integration.json,450/7629PASS.
5. CocoreBallNeighborhood1/19, supportedauthor/cellpeer: whole E3 open ambient ball chart into same S3; full closed ball restricts to same co-core parameterization, openBall maps onto actual global interior, S2 maps onto actual global frontier. Closedness of whole compact foot excludes missing frontier outside hemisphere. Raw and canonical identical SHA d35b9fce04770a784dcf95a28d6721da33d63058e65468063a5e4404bdf8b9ed. Root read entire source, full peer REPORT and both verification.json. Author5045headers5082hash;peer5045/5087,1whole0diag/19standard3. integration cocore-ball-neighborhood-integration.json,451/7648PASS above.

## Agents and pending work

### geometry_replacement — CocoreLateral2/36 AUTHOR FINAL PASS, frozen
research/cocore_lateral_chart/CocoreLateralCoordinates.lean SHA effd267344f44a7127604a384476f4d7a1b1757f7bb4cde679a86a009a60bafc.
research/cocore_lateral_chart/CocoreLateralSphere.lean SHA 53d67f8fbc8e04a12f484565783ce5c16bd5befa9a37b1a2d010c463fbf3e571.
Author evidence/verification.json actualPASS2whole0diag/36std3,4993actualheaders5029trackedhash fixed,forbidden/unresolved0. Source1 canonical imports;source2 import CocoreLateralCoordinates must become Poincare4D.CocoreLateralCoordinates on integration (proof body unchanged).
Root has completely read both final sources matching above hashes. Genuine source is {z:ℂ | height(Re z)∈Ioo(-3)3 ∧ Im z∈Ioo(-π)π}. ParameterMap via global heightHomeomorph and exp angle window is an open embedding into Ioo×normalCircle. Full original closedDiskδ including edge proved in source via δ<1/8. Actual lateral subset open in whole CocoreBall.boundarySet; strict height forces norm(normal)=r. Actual boundaryMap open embedding, then whole boundarySphereHomeomorph to actual S2. sphereMap_disk pointwise equals same CocoreBall.homeomorph(tubeCutDisk w); whole-chart exact disk inverse-image iff norm z≤δ. No combined union D3/localflat/ambient isotopy/Kirby claim.

### cell_stretching — independent peer for above2/36 running/preparing
Requested research/cocore_lateral_chart_peer_review, complete source read, fresh own whole2/all36 gate only after author's FINALPASS, preserve author/canonical/reference sources. Direct coordination with geometry. At checkpoint evidence/verification.json not yet exists. Previous CocoreBall is dependency only, not counted as new peer-reviewed author result. After independent FINALPASS root must read full peer REPORT and evidence before integrate451→453/7684 then one unified gate.
Cell also wrote read-only research/marked_disk_extension_reuse/REPORT.md (exists, ROOT NOT YET READ) locating complete parameter extension. Need read next.

### supported_avoidance — reference PlanarExtension reuse audit/build
New assignment after Neighborhood complete: read entire stable435/differential-geometry/DifferentialGeometry/Topology/Homeomorph/PlanarExtension.lean and specific dependencies, review theorem exists_homeomorph_eqOn_closedBall, actually compile required reference closure on official Lean4.35.0 and query transmitted axioms. Evidence research/planar_extension_reuse. Do not edit controlled source; report exact compatibility issue if needed. Generate normal reference objects in normal cache, NOT incomplete shadow namespace LEAN_PATH. No new main verification/canonical edits.

## Next genuine mathematical route

Cell located reference PlanarExtension.lean:91:
`OpenPartialHomeomorph.exists_homeomorph_eqOn_closedBall (e : OpenPartialHomeomorph Plane Plane) (x) (hr : 0<r) (hs : closedBall x r ⊆ e.source) : ∃F : Plane≃ₜPlane, EqOn F e (closedBall x r)`.
This preserves the full disk parameters, stronger than JordanDiskMove.lean:80 exists_image_closed_region_eqOn_compl (only image equality for two Jordan regions in a connected open U).
Combine actual side chart with appropriate punctured-S2 plane charts to form actual plane partial homeomorphism; extend preserving entire closed disk; use Homeomorph.onePointCongr + one-point/sphere comparison to S2, then canonical CellBoundaryExtension.extendBoundaryHomeomorph_apply_boundary or reference SphereExtension.closedBallHomeomorphExtension_apply_sphere to D3. Actual assembly and full marked formulas are STILL MISSING. PlanarExtension not yet compiled as of cell discovery; supported checking. Do not pretend image equality is marked equality.

Actual JoiningSpace is two genuine D3 feet joined by whole I×D2 on actual closed disks in each S2. Need genuine attaching-disk straightening, then D3 recognition, then actual combined boundary collar/localflatness. Whole tube outside foot in co-core hemisphere coordinates has recovered normal norm r/L>r when crosslongnorm L<1; endpoint L=1. This suggests true local transverse chart at joins, NOT a proved result yet.

Reference BrownSchoenflies.lean:182 exists_side_disks_of_height_collar is dimension-general: actual X≃S^(m+1), continuous height t and actual complete product height collar gives two side disks. m=1 for S3/D3. Requires actual whole continuous height and collar, not desired hypotheses. HighDimensional/RoundedProduct.lean uses it only after h5-specific boundary sphere identification; cannot discard h5 for4D. Root read Brown theorem and RoundedProduct source previously. Possible generic co-core complement construction from whole E3 chart via clipped radial height/shell collar remains unimplemented.

## Unchanged core endpoint obligations

1. Actual parent-to-independent standard Kirby attaching pair with full co-core/tube/outer markings and genuine zero framing. Normal push-off zero signed count and unmarked ball topology do not supply this.
2. Controlled realization in arbitrary original punctured 4-manifold of required Casson/Whitney towers, spherical duals, complement fundamental groups and any needed special smoothability bridge. Abstract towers/simply connected limit are not this embedding.
3. Full controlled design/gap/shrinking and relative marked Casson standardness/recognition yielding original puncture ≃ₜ R4 and exact S4 compactification. Standard S4 shrinking does not prove arbitrary homotopy sphere recognition.
Existing puncture contractibility and WholeStageKill.simplyConnectedSpace_limit(T:LevelTree) are genuine partial results, not R4 recognition.
Audits research/preferred_framing_audit/REPORT.md, research/framing_invariant_audit/REPORT.md, research/parent_kirby_comparison/REPORT.md. Freedman primary research/sources/freedman1982.pdf SHA e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7.

## Workflow and artifacts

Canonical sources stable435/formal/Poincare4D. Author/reviewer fresh official objects, complete public scanner includes abbrev and named instances and indentation; exclude hidden .lake/packages duplicates when scanning closure. Root read proof AND independent report; compare freeze hashes; rewrite imports only on integration, preserve old proof sources. Latest integration script research/build435stable/integrate-cocore-ball-neighborhood.py is already executed; do NOT rerun. Verify script research/build435stable/verify-current.py. Update actual warnings/reference closure/docs and snapshot once after a coherent newly integrated batch. Never claim endpoint proved or submitted from auxiliary PASS.

Earlier user ZIP exports/poincare4d-handoff-20261016-201540.zip is old321baseline+thenextras, SHA6a63beaebf12e22a4ae8ebbbcb49a18be2e56ba891adbd9abd5482e768812e3c, not current451. Current user asks status/confidence, not another ZIP. Keep goal ACTIVE; original task incomplete, not paused or blocked. Provide honest final status and continue goal via normal continuation.
