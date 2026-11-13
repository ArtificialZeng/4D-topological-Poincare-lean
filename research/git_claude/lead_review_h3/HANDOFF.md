# HANDOFF — LEAD-CL-REVIEW-H3 (reviewer: Claude Opus 5.5)

Status: **COMPLETE, round 2** (2026-11-13). Overall verdict on revision 2 (`31331258f`): **MAJOR**, narrower than round 1.

## Read
1. `REVIEW_R2.md`: the revision-2 verdicts, findings and required changes RR1–RR5.
2. `REVIEW.md`: round 1. Its Q3 item 3 is RETRACTED (see REVIEW_R2 Q2).

## Verdicts
1. **R1–R8: MAJOR.**
   - Resolved: R2 signs, R6, R8. The sign-flip and tower-on-sheet tricks are now rejected (COMPILED).
   - R3: mostly resolved. Still missing: disjointness of the copies, and of the pushed collars.
   - R4: done on the H3 side.
   - R1 and R5: nominal only. F-FLOW: the certificate's `LocalMorseFlow` is free. COMPILED: the stationary flow satisfies
     `EvenConvention`. Because of this, `H3bTargetR2` and `ExchangedChain.Identified` quantify over fake-flow phases.
   - R7: partial.
2. **Parity question.** The author's reading is right (F:3633–3639, 3766–3767, 3864–3866, 3889–3891, 3898). The K⁻ columns are ordinary
   cellular incidences in chunk `i`'s direction. `exchangedChainTarget` must be re-frozen:
   - blocks derived from a cellular complex of `(W,V)`, not free;
   - `Identified` as a flow lemma;
   - `Excision` derived from acyclicity plus the chunk-face homology hypotheses.
3. **Towers off the sheets plus a shadow annulus: PASS_WITH_SCOPE.** This is consistent with `WhitneyAttachment` and with
   `TowerIn`/`rootOpenIn`. Still needed: a "collar shrink" leaf, and the framing comparison, which is open.
4. **Owner edits: MAJOR.**
   - The K⁺ and K⁻ requests return to the same tower (COMPILED), so two Whitney formulas would act on one Whitney pair.
   - The Casson part of `Bmove` conflicts with `Bcoordinate_action`.
   - `EvenConvention` can move to H2 only if H2 exports the flow and H3 uses it.

## Evidence
- `source/RevH3CheckR2.lean`, official build `build/RevH3CheckR2-001.json`: exit 0, no `sorry`, standard axioms.
- Round 1: `source/RevH3Check.lean`, `build/RevH3Check-003.json`.
- Probes 010–023 in `dev/probe/runs/` are not evidence.

## Not done
- No explicit fake-flow phase is constructed, only the stationary-flow `EvenConvention` instance. The claim that the targets are unprovable or
  false with a free flow is ARGUED.
- The resolution of the two-handle issue (Q4a) is a design question for the lead and the H4/H5 owners.
