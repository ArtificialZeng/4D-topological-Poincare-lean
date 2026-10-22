# Independent supported-plumbing milestone review

**SCOPED PASS** for author commit `3db263ebafd80b21cf2cd2a11e0aaca20695f27a`, restricted to the three frozen local targets and the actual signed endpoint consumer. This is an independent source-semantic review of CLI4's result. The original Freedman4D theorem remains incomplete; full original human expert semantic certification is **NOT_REVIEWED**.

The reviewed author scope is [actual_supported_plumbing_isotopy](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy). No author files were changed, no Lean compilation was repeated, and no whole dependency bank was scanned or hashed.

## Exact mathematical findings

1. **The germ and conjugation orders are correct.** [SupportedPath.lean:14](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/source/SupportedPath.lean:14) applies the actual compact-isotopy theorem to the original path with initial map `Lambda`, obtaining
   `Phi_t(Lambda x) = triangularPath C t x`.
   [SourceRoom.lean:19](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/source/SourceRoom.lean:19) defines
   `Psi_t = Lambda^-1 o Phi_t o Lambda`,
   and proves the corresponding inverse formula. Its open-germ equation is therefore exactly `Psi_t p = Lambda^-1(triangularPath C t p)`.

2. **Support is genuinely compact and the original room is preserved.** The unchanged DG compact-local-isotopy supplier constructs the time-dependent vector field from the actual suspension. Its local-flow extension multiplies by an actual smooth cutoff equal to one on the compact track. The spatial projection of its compact spacetime support lies inside the requested open set and works for all real times, for the maps and inverses. The source construction uses `U = Lambda '' R` and `Q' = Lambda^-1(Q)`, proving `Q'` compact and contained in `R`. Injectivity plus identity outside `Q'` proves both maps preserve `R`; this is not asserted from support terminology alone. The full zero axis is fixed, including outside the local room. The output open set is `V ∩ R`, still containing the small closed polydisk. Identity on all of `Rᶜ`, hence on its boundary, is explicitly exported by `SourceNormalization.outside_room`.

3. **The later targets remove the successful-track premise internally.** The first raw target honestly assumes containment of the entire compact track. [TrackTube.lean:9](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/source/TrackTube.lean:9) then produces a positive radius from joint continuity, compactness of `Icc 0 1`, the actual zero track, and the product max-norm estimate. Consequently `sourceRoomTarget` needs only the original change and an open room containing zero. It takes neither an isotopy nor a normalization certificate as input.

4. **A single positive finite radius is actually constructed.** [FiniteRooms.lean:10](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/source/FiniteRooms.lean:10) proves the finite positive bound, with radius 1 for the empty family. Shrinking changes only closed-core containment; the previously constructed open germs, diffeomorphisms, and supports are retained. The actual family is `P.representatives × Bool`, so the final epsilon works for both sides of every original representative.

5. **The final equations concern the same original G.H.** [ActualGSupported.lean:13](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/source/ActualGSupported.lean:13) retains the supplied `CompatiblePlumbingData G`, original centers, jets, normal forms, and room `ball 0 G.delta × ball 0 G.rho`. It proves the moved point remains in that room before applying `G.left_matches` or `G.right_matches`. Cancellation of `Lambda o Lambda^-1` gives the complete time-dependent branch equations on the open germs and the signed endpoint equations on the common closed core. This result is conditional on the existing original G packet, exactly as frozen; it does not re-prove that supplier.

6. **Signs and categories are kept honest.** [ActualSignedCoreConsumer.lean:18](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/source/ActualSignedCoreConsumer.lean:18) exposes each actual normal determinant separately: identity for positive determinant and complex conjugation otherwise. Arbitrary real invertible B of either sign is allowed. The parameter C is fixed when constructing each smooth time path; global smooth dependence on C is not asserted. Independent source-coordinate corrections are not promoted to independent isotopies of overlapping branches in ambient X. No Boundaryless hypothesis on X is introduced.

## Source and evidence binding

The three literal expanded consumer types in [RawSupportedConsumers.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/source/RawSupportedConsumers.lean) were compared token-for-token with the frozen definitions. Both freezes precede their respective first core attempts. Generic target source SHA256 is `1baa3c2271d410b90fc35f18e6f963a20bc7b23683825e7bc1888dac14f8312c`; SAME-G target source SHA256 is `047d9afa0d022df439e6f88f567ad50453653b6cf60650dc336c8473b372c6dd`.

The final accepted [AuditActualSupportedRooms-001.json](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_supported_plumbing_isotopy/build/AuditActualSupportedRooms-001.json) has exit 0. Its receipt SHA256 is `72fac8a90b29e67f1e1be28050edb054e5bb79705b5ffa594fb93303fcc17c34`; log SHA256 is `25ff7a9b83ffc0c6080f2521e58c8dd96f8f2b1fa689ed773aa43f6df12f4783`; object SHA256 is `930510b50e475da0099ecad8d73e560b394afd8ae466c2a93c2196af31569297`.

The log contains **ALL97 across 12 proof modules**, including **4 private and 18 internal declarations** (these labels need not be disjoint). The three unchanged DG modules contribute 34 declarations; the nine new proof modules contribute 63. The gate includes generated declarations and recursively allows only `propext`, `Classical.choice`, and `Quot.sound`; it rejects owned axioms, unsafe/partial definitions, and `implementedBy`. All three audit modules introduce zero declarations. The recorded compiler is official Lean 4.35.0.

I verified 15 selected current source/snapshot/log/object/receipt records: 12 proof modules and three gates. The three named external source/object/receipt triples—TriangularPath, TriangularIsotopyTarget, and GlobalPlumbingTarget—match their snapshots and current first-resolution objects. The three locally compiled DG sources exactly match their pinned original supplier bytes. The lower ODE and cutoff namespace aliases were checked at their actual first-resolution paths. Detailed pins are in [REVIEW.json](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_supported_plumbing_review/REVIEW.json).

There are **22 preserved attempts: 16 successes, six failures, no watchdog kills**. The current accepted selection has **one style warning**, in ActualGSupported about `letI`; its final audit has none. The earlier successful diagnostic TrackTube-003 has six trace-linter warnings and was superseded by clean TrackTube-004. Failed attempts are preserved and are not accepted proofs. Selected current recorded peak RSS is below the 5 GiB bound.

Eighty-three selected source/evidence files were compared with the frozen Git blobs. Eighteen selected binary object/snapshot files are excluded from the commit; their existing bytes nevertheless match Git-bound receipt/manifest hashes. This review does not claim the binary banks were committed or independently rebuilt.

## Remaining boundary and administrative correction

Global coherent source/quotient assembly, full relative original outer-port collar equations, standard FiniteKinkPorts placement/marking, and the rounded standard finite-block comparison remain open. This module does not establish equality of branch signs, framing obstruction zero, embedded/disjoint Whitney disks, DET, geometric cancellation, or the final original theorem.

The author's sentence “Dispatch reported by the human” is administrative misattribution: root Codex dispatched this task under user authority. It is not a mathematical defect. No substantive defect was found in the exact reviewed targets.
