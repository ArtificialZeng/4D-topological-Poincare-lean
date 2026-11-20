# LEAD-R16-H7-SEAM, continuation 3 (time box: 80 minutes) — the lead's decision on the seam field, after independent review

`COMMON_R16.md` stays binding (note the non-vacuity rule at its end); same scope, prefix `H7S`. Your packet is accepted (gate
AcceptH7FirstSeam). Independent review with a compiled probe:
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_h7_seam_review_r16_agy/REVIEW.md` and its probe (theorems
`lower_lower_refutes_ownership_and_faces`, `firstExchangeOwnership_iff_directed`, `oriented_faceIncidence_all`, …). Its verdict:
`FirstExchangeOwnership` is FALSE on handle-oriented exchanged chunks whose consecutive seams meet in lower ∩ lower, has no
producer in H1–H5 and covers the seam 0→1 only; it proposes `ExchangedSeamIncidence` (for `i ≠ j`, an off-side overlap forces
opposite parity and lower/lower incidence) together with a parity-flipped projection `CertifiedChunks.orientedSystem (flipEven)`
into the UNCHANGED `chunkTrajectoryBridgeTarget_holds`.
Decision of the lead: (1) `FirstExchangeOwnership` is NOT adopted unless you rebut the review by a compiled theorem showing that
the actual exchanged chunks satisfy it; (2) the seam contract is `ExchangedSeamIncidence` + the oriented projection, for ALL
seams; (3) ONE parity convention for V/V′ across H2, H3 and H6–H7: the one already frozen in H2/H3 (`H2R5Target.tailLower`:
bottom on even `n`, top on odd `n`; H3 `EvenConvention`), so H6–H7 take `flipEven` accordingly; record where Freedman's Diagram
10.6 labels differ only by this relabelling.
Targets:
T1. Verify or rebut the review (compiled, either way), in `H7SReviewCheck.lean`.
T2. `H7SStatementsR2.lean` (frozen, official compile, freeze file): `ExchangedSeamIncidence`, the oriented projection, the seam
    adapter for every seam `i → i+1`; non-vacuity: an inhabitant on a concrete exchanged chain of length ≥ 3, and a statement of
    which producer (H2 leaf of `lead_h2_frame_r16`, H5/H6 statement) is to supply `ExchangedSeamIncidence` for the actual chunks.
T3. `allSeamsAdapter_holds`: incidence and mark agreement for every seam from `ExchangedSeamIncidence` and the named pasting
    input, plugged into `Itinerary.continuation`; then the itinerary of the whole finite chain, as far as it goes.
T4. Updated `NEXT.md`; audit `H7SAuditR2` (no well-founded-recursive helpers: the lead's gate rejects `_unsafe_rec`).
