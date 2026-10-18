# Actual arbitrary-finite marked cancellation

`FiniteMarkedPair.exists_actual_finite_marked_pair` (namespace `Poincare4D.CassonDesignRealization.ArbitraryFinite`) now proves, for **every** finite kink count and every sign assignment, a homeomorphism from the actual explicit/corrected zero-child filling to the original-radius compact bidisk. It preserves every parameter of the complete corrected outer solid torus, including the whole normal disk and its rim.

The source is literally `CoreFramedTubeBridge.CorrectedNext sign (fun _ => 0) (fun _ => Fin.elim0)`. It is not defined as a standard handle and the theorem does not assume a cancellation homeomorphism or splitting certificate. Both n=0 and arbitrary positive n are included in the same final construction.

## Actual construction

1. Each full single-kink quotient is embedded in the original finite parent, inside a physical disk of radius7/4 centred at4k. The radial change fixes the complete actual generator corridor, so the full attaching tube is unchanged.
2. These embeddings extend through the actual zero-child adjunction. The complete filled blocks are disjoint. Together with the remaining host they cover the original filled quotient. Every possible host/block collision is classified: it is precisely the original raw outer circle times the complete normal disk.
3. The accepted single-kink relative recognition is transported to each actual generator radius. It fixes the **corrected** marking; on the raw interface its normal coordinate has the inverse marking twist.
4. An explicit circle-valued host phase has outer exponent equal to minus the total correction. At each inner boundary it is the appropriate single-kink factor times a phase extending across that entire block disk. Denominators are proved nonzero. This supplies actual matching maps across all interfaces.
5. The original filling and target compact handle are continuous images of the same compact sum of host and filled blocks. All four kinds of fibres are compared, including every mixed fibre. The existing reference same-fibres theorem yields the global homeomorphism.
6. The actual outer-host formula gives cancellation of the opposite phase powers. Hence the resulting map agrees pointwise with the full original corrected outer marking.

## Verification

Official Lean4.35.0 freshly compiles the complete final source with zero diagnostics. Its49compiled declarations (31public, including generated declarations where applicable) use only `propext`, `Classical.choice`, `Quot.sound`.

- Author: `final-pair-author-evidence/verification.json`.
- Independent nonauthor review of the complete final source: `final-pair-independent/REPORT.md` and `verification.json`, PASS. The reviewer authored seven prerequisites; those are explicitly excluded from that review's new nonauthor scope.
- The six actual source-decomposition prerequisites separately passed `decomposition-independent/` full-source and semantic review.
- The arbitrary-radius helper and host phase separately passed root's nonauthor reviews in `arbitrary-radius-root-review/` and `host-phase-root-review/`.
- Target geometry separately passed the complete nonauthor fresh-source/semantic review in `target-geometry-independent/`: all40compiled constants/17public, zero source diagnostics and standard axioms only.

The final source SHA256 is `0da0a41d32d163113b32c1ce3e09016023f2d9e44c3a2c8ad44c97849e517543`. Exact object paths, selected prerequisite hashes, fresh-target exclusions and compiler commands are retained. Prior accepted dependencies are reused, not silently described as freshly rebuilt.

## Scope and next consumer

This closes the exact arbitrary-finite **explicit/corrected** marked-pair target in `../NEXT_DEEP_INPUT_REVIEW.md`. It does not automatically close the historical `CoreCassonTarget.CandidateFiniteCancellation` on earlier raw/chosen attachments: the diagrams must first be compared. It also supplies no relative smooth slice identification or infinite zero-framing certification.

The immediate consumer is actual replacement of children with arbitrary finite kink counts, fixing the same parent and each complete trace. That work can now use the proved map instead of accepting it as an input. Infinite Casson standardness, controlled six-stage reembedding, the design and gaps geometry, Edwards shrinking, DET, S2 and the final proper product remain open.

Canonical promotion is a separate engineering step. The read-only dependency plan identifies111research modules in this theorem's actual import closure. Until its integration evidence passes, this report claims the research result and its checks, not a completed111-module mainline promotion.
