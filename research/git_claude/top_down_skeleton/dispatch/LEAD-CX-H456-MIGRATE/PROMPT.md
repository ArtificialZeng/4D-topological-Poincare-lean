# LEAD-CX-H456-MIGRATE (lead: Claude, 2026-11-14): migrate §10 H4/H5 and both H6 versions to H3 revision 4 (RR4-3, RR4-4, RR4-5)

You are Codex, a design author and proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration` (prefix `H456`). The owner scopes (H4/H5
  `…/claude-q/research/git_claude/lead_h45_design`, H6 `…/claude-q/research/git_claude/lead_h6_one_chunk`, H2 `…/lead_h2_export_r5`, H3
  `…/lead_h3_design`) are READ-ONLY: you write the migrated statements as NEW frozen files here, never edit theirs.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `H3TargetR4`, `H3AssemblyR4`, `H45Target`, `H45Assembly`, `OneChunkTarget`, `H2R5PortOneChunk`, `H2R5PortAction`, run 001 exit 0). Caps
  240 s / 8 GiB. PROBE first; strikes = official builds (three per module). HARD OUTPUT CAP 8 KB per tool output.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Throwing audit. `HANDOFF.md` first and after every module. An unresolved step is a reason to TRY.
- The original theorem is INCOMPLETE. Never weaken a statement silently; every change of a consumer statement is listed with its reason.

## Inputs
- The accepted round-4 review `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_h3_r4/REVIEW.md` (RR4-3, RR4-4, RR4-5, l. ~68–76)
  and its compiled gates `source/RevH3R4OwnerGate.lean`, `RevH3R4Consumers.lean`, `RevH3R4Initial.lean` (reuse them).
- H3 R4: `…/lead_h3_design/SPEC_R4.md`, `OWNER_EDITS_R4.md`, `source/H3TargetR4.lean` (`OneMoveActionR4`, `FinalBeltDataR4`, `FinalPairingR4`,
  `PackageR4.toR3`, `initialEmpty`).
- H4/H5 `…/lead_h45_design/source/H45Target.lean` (l. ~121–132 H4 ports; ~230 `BSide.plus_transport`), `H45Assembly.lean` (l. ~158–203
  `ofOneMove`/`toOneMove`/`asOneMove`).
- H6 `…/lead_h6_one_chunk/source/OneChunkTarget.lean` and the H2 port `…/lead_h2_export_r5/source/H2R5PortOneChunk.lean` (both H6 versions: find
  them by `grep -n "ascending_eq\|removed\|ExchangedChunk"`).

## Items (in order)
1. `H456H4H5.lean` (RR4-3): H4 unchanged through `PackageR4.toR3` (prove the port lemma that the R3 requests/returns/minus bridge are reused); H5
   migrated: `BSide.plus_transport` removed, the one-move action switched to `OneMoveActionR4` with the explicit Whitney boundary condition kept,
   `FinalBeltDataR4` with the embedding and level fields, `FinalPairingR4`. Freeze (`STATEMENT_FREEZE_H45R4.sha256`) and re-prove the H5 assembly
   and the H5 port for the migrated statement.
2. `H456H6.lean` (RR4-4): both H6 versions migrated: final belts threaded through the action/`ExchangedChunk` interfaces; the honest-only
   `ascending_eq` replaced by the all-column presentation-belt equation; kept points with standard transverse data on those belts; `removed 0 = ∅`
   DERIVED from the normalized `initialEmpty` (both versions), successor additions, exchange carriers and side markings preserved. Freeze
   (`STATEMENT_FREEZE_H6R4.sha256`) and prove the adapters from the old H6 targets where they still apply.
3. `H456Gate.lean` (RR4-5): compile the revised H45→H6 declarations together with the final-belt carrier equation, keeping the support, boundary,
   level and `whitney_formula` premises explicit; the reviewer's deferred R3-adapter gate re-run unchanged as a regression check.
4. `OWNER_EDITS_456.md` (what each owner must adopt, file:line), throwing audit `H456Audit`, `REPORT.md`, `HANDOFF.md`.
Final message (≤ 25 lines): status per item, official exit codes, `HANDOFF.md` path.
