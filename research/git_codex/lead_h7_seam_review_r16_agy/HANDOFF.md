# HANDOFF — LEAD-R16-AGY-H7-REVIEW

Independent review of `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16`
(`LANE_STATUS.md`, `source/H7SStatements.lean`, `H7SSeam.lean`, `H7SCounter.lean`, `H7SLive.lean`, `NEXT.md`, `HANDOFF.md`).

## Deliverables

- `REVIEW.md` (≤ 80 lines): answers questions 1–4 with exact file:line citations, Freedman §10 line references, verdict (`ADOPT A DIFFERENT FIELD`), exact Lean definition (`ExchangedSeamIncidence`), and three 3-line briefs for the H6–H7 lane.
- `probe_scope/dev/probe/RevH7SCheck.lean` (`run=002-RevH7SCheck`, exit 0, 69 s, 4.36 GiB peak RSS, standard three axioms `[propext, Classical.choice, Quot.sound]` only):
  - `Poincare4D.RevH7S.counter_already_fails_empty_transfer`: shows `H7SCounter`'s `Z = Sanity.triad Sphere4` already violates `FaceIncidence Z Z` with `transfer = ∅`.
  - `Poincare4D.RevH7S.disjoint_pre_chunks_flip_breaks_faces`: sharper counterexample on disjoint-interior half-cylinders showing unpinned `lower`/`upper` faces break `FaceIncidence` under a flip while preserving `carrier` and `exchangedCarrier`.
  - `Poincare4D.RevH7S.firstExchangeOwnership_iff_directed`: proves `FirstExchangeOwnership C₀ C₁` is logically equivalent to the directed `(0, 1)` incidence conclusion.
  - `Poincare4D.RevH7S.lower_lower_refutes_ownership_and_faces`: proves any off-side handle-oriented `lower ∩ lower` seam point refutes both `FirstExchangeOwnership C₀ C₁` and `FaceIncidence C₀.triad C₁.triad`.
  - `Poincare4D.RevH7S.flipProduct` & `Poincare4D.RevH7S.oriented_faceIncidence_all`: defines `flipTriad`/`flipProduct`/`orientedTriad` and proves `ExchangedSeamIncidence` implies `FaceIncidence` for ALL `i ≠ j` (both parity choices `flipEven`).
- `PROGRESS.md`: UTC chronology log.

## Lead decisions flagged

1. Reject `FirstExchangeOwnership`; adopt `ExchangedSeamIncidence` (handle-oriented `lower ∩ lower` with opposite parity) together with a parity-flipped `CertifiedChunks.orientedSystem flipEven` projection into the unchanged `chunkTrajectoryBridgeTarget_holds`.
2. Fix the single `V/V'` parity convention across H2 (`H2R5Target.tailLower`), H3 (`EvenConvention`, `relativeComplexR4`), and H6–H7 (`flipEven = true` for Diagram 10.6 `V' = bottom`, or `flipEven = false` for `H2R5Target.tailLower` `V' = top`).
