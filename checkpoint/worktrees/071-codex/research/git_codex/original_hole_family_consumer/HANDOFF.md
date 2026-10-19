# Proposed next implementation: same original holes

Implement `exists_locallyFinite_original_ball_compression` with the type checked in `SignatureChecks.lean`: original chart closedBall1 holes, pairwise disjoint/LF original closedBall2 carriers, and ordinary open W_i containing the original centers. Construct one actual H that compresses whole holes into W_i, fixes centers, preserves carriers, and fixes their exterior. No given H/family is a premise.

Use existing `exists_radial_compression_supported` with R=1,S=3/2, chart-source restriction, accepted compact-support extension, then actual `Homeomorph.liftClosedCover` with both inverse/forward seam equations. After a centered family A is separately supplied by its actual producer, instantiate W_i=int D_i and conjugate A by H^-1; prove exact derived-disk preimage equality and SAME original B_i containment. This is the substantive missing independent producer.

DS012 exact7857af74 already implements all four original-center radialization outputs (peer pending); DS015 exactsource3180feed already outputs full-domain LF/disjointness and full-range norm<3‖q_i‖ (author-only). Norm<5/16 gives the common full-range margin1 required by PunctureClosedMargin.locallyFinite_transfer, so do not weaken hUlf to tube LF. Do not duplicate these modules.

Only a proposition/API typecheck was done here, not a new proof. See REPORT.md for exact signatures, source pages and acceptance boundaries. Parent decides implementation/lease; no Git/shared-state mutation.
