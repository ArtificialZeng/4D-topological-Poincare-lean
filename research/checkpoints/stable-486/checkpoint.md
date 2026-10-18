# Recovery checkpoint — verified canonical486, before tube-margin migration

Goal ACTIVE/unbudgeted. Exact known 4D topological Poincare Lean formalization, no sorry/nonstandard axioms; official latest Lean or authorized4.35rc3. Submit only genuinely complete. Original endpoint absent/incomplete/not submitted; Comparator/Nanoda not run. sources/ READONLY. Do not assume desired embeddings, framings, Casson realization/recognition or final homeomorphism.

Exact endpoint:
```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

Latest human asked completion/confidence. Answered verified479/8117, full original incomplete/not near finish; no defensible overall percentage; subjective confidence independently completing current route <10%, uncalibrated and not doubt about known theorem. Current goal continuation is PROGRESS: 479->483->486 with genuine actual boundary/foot charts, and complete stronger tube radius replacement independently verified pending consumer regression. No true blocker. Leave ACTIVE.

## Current authority

research/build435stable/main-verification.json: PASS486local+41vendor;8182queries;5289jobs;566source/config hashes stable. Rootmain24052 DONE0. Only propext/Classical.choice/Quot.sound; forbidden/nonstandard0. Lean4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, mathlib56a005855ea17e0b0958f73ec801ae140b0a1679.935warnings=928module-system advice+6deprecated+1unused tactic referenceInitialPair1056. No errors/axiom warnings. Reference closure refreshed486:733qinz+41PoincareLib, missing sources/objects0. STATUS and formalREADME now486/8182, explicitly margin trial not enabled.

Originalqinzfd2f07fba4c6c102ba626c59153ad98da8f0d442 untouched; compatibility isolated stable435/differential-geometry. PoincareLibsnapshot62db01af9388dc1d9b56b66d6674f4c09b2318a2. All historical snapshots retained. Latest prior snapshot477 SHA7d57115c2369f9ec0e30b919b8f39baed447bdaeb3c18e3b2c1e1da22fbb875c. Old deliveredZIP321 is stale, no new ZIP requested.

## Integrated477->486

All final sources and reports read fully by root; author and independent fresh entire-source/public gates PASS, frozen hashes checked. Integration only rewrites imports; old proof sources unchanged.
1. CutSeamUnionDomain26 + CutSeamUnionMembership6: same actual full union in actual open seam chart iff s>=1/2 OR norm(normal)<=originalradius. Both feet and entire tube accounted for by actual open localization. Geo author/root peer. Integrated477->479/8117 via integrate-cut-seam-whole-union.py, already executed.
2. OpenCoordinateComparison4 + CornerFlatteningCoordinates6 + CutSeamEdgeChart13: actual S3 OPH at every original tube endpoint disk-circle point, endpoint->0, whole-source sphereBall membership iff second coordinate>=0. Phase-center equation derived, no desired geometry assumption. Cell author/geo peer. Plus HalfSpaceChartBoundary7 rootauthor/geopeer: true ambient frontier/interior and exact source-target boundary image from whole-source halfspace iff. Integrated479->483/8147 via integrate-cut-seam-edge-halfspace.py, already executed.
3. CutSeamEdgeBoundary2 rootauthor/geopeer, SHA33ade7616f8a1d5320a40a481272f51ba15501e1a478bdec48067faba15058df: actual sphereBoundary=zero plane, ambient interior=positive halfspace, entire boundary image identity at every original attaching-circle point. No actual chart/hA assumption; canonical actual constructor supplies both.
4. UnitBallHalfSpace16 + FootAwayHalfSpace17 cellauthor/rootpeer. UnitSHAde11b931a1622df4db85a8c9fe469f3ed8390265114bb73fa34965aab9520938; FootSHA53c06b3ecf415fc1f0ed1e527da1cfd526be0cb62f5f95dd1721334dac4fe381. True norm-preserving reflection handles q=north; whole ambient sqrt shear restricted axial>0, actual Euclidean closed ball iffheight>=0. Actual co-core ambient chart + full compact tube/other-foot exclusion gives sameS3 OPH at original p:Cocore with actual boundaryPredicate and outside entire closed tubeCutDisk. Whole-source actual sphereBall iffheight>=0. Rootpeer79791 DONEPASS5217headers5254hash/33std3, report saved.
3+4 integrated together483->486/8182 via integrate-cut-seam-boundary-and-foot-away.py, already executed. The separate prepared integrate-cut-seam-edge-boundary.py was never run and is superseded.

## Most important next maintenance: retain existing open margin

Original ExplicitPeriodicTube chooses radius from weaker existence that drops the actual open V, despite its proof already constructing V containing the entire closed normal disk. Therefore its existing APIs cannot prove ambient extension at normw=radius. Rather than add many all-transverse Jacobian proofs, root authorized coherent source maintenance: choose radius from a stronger already constructible proposition retaining V. User imposes no historical arbitrary choice value. Do NOT claim new radius equals old one; recompile every consumer so all marks/feet/tube share revised public radius.

Frozen full proposed module: research/explicit_periodic_tube_margin_trial/ProposedExplicitPeriodicTube.lean, SHAe52f2f06b90beffa22f640fbd35b870d50c58f9ea3f364001ffe8cc4020b3fd3. Full same namespace, imports only canonical BoundaryPeriodicTube (not old Explicit). Old25API names/types retained, oldexists remainscorollary; newstrongexists defines radius, 4chosen-property proofs changed. Adds16: openTransverse, wholeclosedDisk membership/inverseLocus, actual open complex normalNeighborhood containingclosedBall, actual coordinatehomeomorphism, ambientTube openly embedded and pointwise entire closed-disk restriction equal to same tube. All literal transverse/tube/map formulas preserved. No new geometric hypotheses.

Author41 freshPASS4986headers5022hash. Rootindependent complete fresh41 gate28981 DONEPASS4986headers5023hash; onlystd3, source0diag, allhashstable. Rootfullyread old/new/diff/CompactCoreTube proof; report research/explicit_periodic_tube_margin_peer_review/REPORT.md saved. AuthorREPORT also fully read.

ACTIVE supported_avoidance started complete consumer regression session47896 after root announced486/8182PASS. Script verify_consumers.py uses complete source mirror of all canonical files, changes only ExplicitPeriodicTube, parses trueheaders/real reverse closure, freshly rebuilds all affected objects inclaggregate, compares old25#checktypes, then all8182+16=8198queries. It clears own mirror/objects eachrun; no canonical edits. Rootread fullscript; preliminary affected43 not final; await actualclosure. Canonical proof/config/AxiomAudit must remain fixed during this regression. STATUS/README/checkpoint/snapshot edits okay.

Prepared (NOT EXECUTED) research/build435stable/integrate-explicit-periodic-tube-margin.py guards486/8182 and author+peer41+consumer8198 PASS and identical baseline hashes. It replaces only ExplicitPeriodicTube with byte-identical reviewed full candidate, backs up old source, appends16newqueries, records old485othersunchanged. Then main verify-current.py required. Expected modulecount still486, query8198. Save before/after immutable snapshots with different names. snapshot_current.py now accepts optional second tag, e.g. `486 tube-margin` -> stable-486-tube-margin, default old naming preserved. Do not rerun executed integration scripts.

## Active agents / remaining candidates

geometry_replacement: actual off-cut fold homeomorphism and full physical-boundary↔S3 restriction, research/cut_fold_boundary_homeomorph. Read-only audit D route uses quotient restriction to open cut complement+whole fiber formula, then actual local/arm crossGauge=1 iff original physical boundary awaycut. Do not substitute only-family-point boundary proof. Recently completed tiny CutSeamEdgeBoundary independent fresh2 (35844) and REPORT; rootread fullREPORT beforejointintegration. Root took FootAway peer, so geo should NOT duplicate that gate.

cell_stretching: generic cylinder chart research/periodic_cylinder_halfspace/PeriodicCylinderHalfSpace.lean frozenSHA2ea2abc8499147c6cd9d0636bf41173f8492f0c966386925d31637785596ee5d; authorfresh1/21 PASS4957headers4994hash, allstd3/emptydiag. REPORT/README saved, ROOT HAS NOT YET READ source/report nor independently reviewed. Exact terminal anyδ>0,z:AddCircle1,w:sphere0δ gives real OPH(loopCircle×C)->Spatial centeredat(z,w), wholeSource normnormal<=δ iffheight>=0; actualphasewindow+radialdeficit. No radiuschoice. Need fullpeer beforecanonical.
Cell actual consumer research/periodic_tube_side_halfspace/PeriodicTubeSideHalfSpace.lean UNCOMPILED awaiting normalcanonical enhancedExplicit + generichelper. Proposed actual BoundarySpace whole-source tube range iffheight>=0 derives from ambientTube injectivity+entireclosedDiskrestriction, not suppliedpredicate. Root has not read. Do not allowrawreplacementoverlay. Transfer toS3 then requiresgeoactualoffcut boundaryhomeo.

supported_avoidance: running radius consumer regression47896 as above; waiting rootstatus before canonical promotion. Offseam read-only audit research/dumbbell_offseam_flatness_audit/REPORT.md fullyread byroot; its former originalradiusgap is intentionally being removed by coherent entireconstruction maintenance, not by falsely extracting hiddenproofwitnesses. Audit21interfacequeryPASS is notnewgeometricproof.

## Global gaps / scope

Known actual closedembeddedD3 (sphereBall) in sameS3, its ambient interior and frontier=markedS2 allproved. Seam edge actualflatness and footaway actualhalfspace nowproved; lateral fullactualS3chart still pending strongerextension+offcuttransport. No generic C0localflat->globalbicollar producer found in prior20proof audit. Need genuine collarassembly or explicit globalstrip withoverlap/crosspatchinjectivity andcompactuniformwidth; BrownSchoenflies requires actualglobalneighborhoodstrip, correctm=2 forS3/D3. Do not inferglobalbicollar fromlocalcharts.

Full originalendpoint gaps: actualparent-to-standardKirbypair preserving fullmarks and genuinezeroframing; controlledCasson/Whitneyrealization in arbitraryoriginalpunctured4manifold with sphericalduals/complementpi1/smoothabilityifneeded; controlleddesign/gap/shrinking/relative markedCassonrecognition givingactualpuncture≃R4 thenS4. Contractibility/simplyconnectedlimit do not identifyR4. These remain unproved, original theorem absent. Preserve full objective.

Workflow: rootcomplete source/reportsemanticreading, author and independent fresh fullsource/publicqueriesinclabbrev/namedinstances, frozenhash verification, actual normalcanonical objects, final unifiedmain. Chinesecommentary<=60s, concise honest final. No unsupported percentage/completion claim. No rootcompile currentlylive. Next: preserve486pre migration snapshot; await consumer47896; then promote andmainvalidate; separatelyread/review cylinder21.
