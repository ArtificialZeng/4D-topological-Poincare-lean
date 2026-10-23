# CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES

Owner existing Claude-Q, exclusive new scope research/git_claude/actual_corrected_seam_smooth_pieces. Root is proving parent-piece differential rank in disjoint actual_boundary_piece_immersion, Main003 already compiles. Do not duplicate it. No new model/process/push.

## Actual target
Supply a finite CLOSED CONVEX smooth-realization cover for the FULL original one-step corrected attachment seam, all parentSign/count/childSign/k, including phase0,1/2,1 and full closed normal disk. Freeze typed Target/Raw before the proof. Canonical consumer is CoreFramedTubeBridge.CorrectedNext / corrected_coherence in Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment. NOT an abstract replacement Stage.

Let D = Icc(0: R)1 x closedBall(0:C)normalRadius, treated as a set in R x C. For (t,w) in D let a(t,w) = ((FiniteOuterCoordinates.circleCoordinate(count k)).symm(t:loopCircle), w). Keep the SAME existing diskScale in torusCoordinates: parent normal is (radius parentSign k / normalRadius)*R w. Do not silently replace it or twist the parent leg. The child's correctedMark is already proved smooth in actual outside coordinates in cd9fbf30d.

Prove an 19-piece indexed cover S : (ActualPeriodicBoundarySmoothPieces.Piece ⊕ Unit) → Set(R x C), with every S closed convex, union S = D. For each of the18 local pieces, give a globally ContDiff R infinity physical map F_k : R x C → C x C and an ACTUAL original parent-kink local representative r(p) for every p in S_k, with:
- closedRealization(parentSign k) r(p) = F_k(p);
- FiniteKinkPlumbing.localInclusion parentSign <k,r(p)> = explicitAttachMap parentSign count k a(p).
For the outside piece give a globally smooth physical F_out and an ACTUAL parent Outside n representative r_out(p), with its literal physical pair = F_out(p) and outsideInclusion parentSign r_out(p) = the SAME explicitAttachMap parameter.
Also package the resulting whole seam equality in CorrectedNext: childrenInclusion <k, correctedMark(childSign k)a(p)> = parentInclusion of that SAME chosen representative; child physical value must equal your existing physical(childSign k)(t,w). Invoke existing corrected_coherence rather than reprove quotient construction.

## Concrete construction / suppliers
Root sealed c76c08247 / handoff82a4e72fc, scope codex-desk/research/git_codex/actual_periodic_boundary_smooth_pieces, modules BoundarySmoothPiecesMain/Cells/Maps. Define first-half real affine input A(t,w) = (lineMap leftParameter rightParameter (2*t), Re(scaled w), Im(scaled w)). Local S = D intersect{t<=1/2} intersect A^-1(cell negative j); F_j = extension negative j composed A. Second piece S_out=D intersect{1/2<=t}; use original outsidePhysical negative(2-2*t, Re(scaled w), Im(scaled w)) with the literal finite corridor base translation k. Closedness/convexity follows from existing convex cells and affine A; smooth extensions from root. These covers overlap at endpoints; preserve both descriptions, no false global smoothness assertion.
Use your3576b7b30 SeamCornerLocus.periodicFamily_first_half/second_half and actualMap/oldMap injectivity, coordinateLift_spec, actualMap_local/outside. For actual finite outside transfer: canonical FiniteCommonGeneratorBlocks.lean, FiniteCorridorEmbeddings.translatedOutside, FiniteGeneratorCorridor.translation; this translation is affine. If a necessary outside representative formula is missing, prove it on the SAME chosen radius using oldTube_mem_common / common quotient, not a stronger radius assumption.
The exact chain must terminate in ORIGINAL explicitAttachMap and corrected_coherence, not merely a generic polar map. Both signs, all finite counts (k inhabited implies positive parent count) retained. This is not a preferred Kirby zero-framing, nor full Stage PS atlas/generalposition/4.3/DET.

## Validation
Official435 scoped builds, all-owned/private/generated std3/safety and frozen exactRaw. Preserve failed probes; source-bound receipts, proof SHA, report and handoff. Reuse sealed dependencies; no routine recompile of libraries. If exact stated19-piece target has a genuine mathematical defect, report counterexample and proposed precise correction before weakening it. Author candidates immediately usable. Deliver actual proof, not only a specification.

## Orientation erratum accepted 2026-10-23T22:31:53.712097+00:00
Claude ACK fef929640 correctly identified the outside leg reversal: periodicFamily_second_half uses unitInterval.symm, so the actual parameter is 2-2*t. At t=1/2 it equals1, at t=1 it equals0. The former 2*t-1 in c924b14bd was a coordinator specification error, not an alteration of the canonical map. Freeze the corrected exact original target, preserve the counterexample/provenance; no success hypothesis added. Root full18piece rank is delivered734ef6144/handoffb82e16899.
