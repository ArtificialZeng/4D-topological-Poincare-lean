# Original stationary open germ from actual corner data

Task: CX-ACTUAL-ORIGINAL-STATIONARY-OPEN-GERM; integration contract f29694a99.
Role: proof author. This report is not an independent review of its own code.

## Original mathematical obligation

The native stationary chart-cleaning theorem requires a set J open in the real line, containing the whole closed interval [-1,1], and equality of the original sphere parametrization with the disk along the actual rational upper circle for every parameter in J. Equality only on [-1,1] does not supply this premise. The old final source-chart target also did not retain its producer's stronger all-real inverse-axis formula.

## Actual proof

`collar_left_expanded` destructs the SAME `WholeCollar.corners` witnesses. Each actual corner retains `PrescribedPatchData.first_edge`, quantified for every real tau with |tau| <= epsilon, and equality of the collar on a two-sided open corner square. With eta the minimum of the two corner widths, it proves collar.map(diam t) = original leftExtension t on Ioo(-eta,1+eta): negative t uses the zero corner, t > 1 uses the one corner at 1-t, and the middle uses the existing closed-edge identity. No equality is extrapolated by continuity.

`beta_left_open` intersects this interval with the actual preimage of interior B.K under diam. B.frontier_K puts [0,1] in that open set, and B.eq_open supplies the SAME beta's pointwise identity there.

`exists_original_source_open_axis` reuses the already proved original source-arc smoothness, rank and compact injectivity construction. Its selected D already has D(t,0) = gammaL(t) for EVERY real t. The SAME c obtained by inverse D and the affine clock therefore satisfies c.symm(t) = gammaL((t+1)/2) for every real t, while retaining the old whole unit-interval c.source and clock formulas. It does not strengthen an arbitrary witness extracted from the old weaker final target.

`originalStationaryOpenGermTarget_holds` takes J to be the intersection of three actual open preimages: the beta left-edge open domain under t -> (t+1)/2, preservedStrip under UpperArc.circle, and c.target under Complex.ofReal. It proves [-1,1] is contained in this J. On it, the globalHalfDiskMap remains literally the old parametrization, its originalCoordinates_circle formula gives diam((t+1)/2), and E.edges.F.left_arc identifies the SAME original sphere value. Neither beta nor the disk is modified in this packet.

## Direct consumer and scope

Output is the complete literal `originalStationaryOpenGermTarget`, with the original X/r/s/O/T/Q/S/a/b/A/gammaL/gammaR/E/W/F/N/B inputs. There is no additional source-chart, open-germ, smoothness, rank or successful-clearing premise. For S := normalSlice O T a composed with c.symm, the final equality is exactly hshared in NativeStationaryCleanTarget, with the actual fixed globalHalfDiskMap B.beta as delta.

The all-real inverse-axis formula is a formula for the selected partial chart's total underlying inverse function. No global inverse/homeomorphism property is claimed outside c.target; the shared identity is used on the actual target domain.

Root separately handles transfer to the SAME cleared sphere via BoundaryAgreement. This packet does not establish a new ambient D0, its sheet formula, complete-fiber inputs, full BoundaryData, prescribed framing, an embedded Whitney disk, DET, actual handle cancellation or final Poincare.

## Suppliers and validation

Original source chart b99bee2a987f2962ddc540886fb10de07b810e65; root half-disk c519316918d4cb331fe54f8f0263ac29129f1aa2; actual global smooth extension 5f110b163940f8d0665deab0901fa2842fb6bd59. Direct older definitions are AgreedCornerGerms, PrescribedPatchData.first_edge and ProtectedGenericDisk.eq_open/frontier_K. The unused FourCornerGerms result excludes endpoints and is deliberately not the producer used here.

Official Lean 4.35.0, existing bounded builder, no old supplier rebuild. Target compiled/frozen before producer. All source snapshots and attempts retained; early failures are name/preimage normalization issues and unused-section warnings, not credited proofs. Final exact raw and all-owned std3/safety checks are recorded in VERIFICATION.json and build receipts.

## Actual final acceptance

All six accepted module builds exited 0 with zero warnings. AuditOriginalStationaryOpenGerm-001 reports ALL 8, PRIVATE 0, GENERATED 2, exact target/main/raw type agreement, std3 and safety PASS. Accepted receipt/source snapshot/log/environment/object hashes were matched before sealing; VERIFICATION.json records the exact receipts. Earlier failed or warned attempts remain in build/. This is author verification, not an independent semantic review of this packet.
