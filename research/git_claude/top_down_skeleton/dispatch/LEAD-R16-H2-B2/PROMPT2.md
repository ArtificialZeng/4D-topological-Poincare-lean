# LEAD-R16-H2-B2, continuation 2 (time box: 100 minutes) — the lead's decision: repair the B2 interfaces (R2), then B2S2

`COMMON_R16.md` stays binding. Same scope (`lead_h2_b2_chain_r16`, prefix `B2C`). Your first run is accepted (gate AcceptB2ChainR16).
You stopped after 18 of 100 minutes; this time use the box: an unresolved step is a reason to try.

Decision. `exists_not_b2s1` and `universal_b2s7_iff_no_crossing` show that the frozen programme quantifies over too many inputs:
the degenerate triads make `B2S1` false, and `B2S7` without clearance is false whenever a crossing meets the protected collar.
The mathematics is not at fault; the interfaces are. Repair them with the SMALLEST change that the real consumer can discharge:
R1. `B2CStatementsR2.lean` (frozen, official compile, `STATEMENT_FREEZE_R2.sha256`):
    (a) `AdmissibleInput Z D : Prop` — exactly the regularity the seed needs and the actual H2 chunks have (carrier with the
        frontier regularity your obstruction shows is necessary: the reference height is a collar function with non-vanishing
        normal derivative on the frontier of the carrier, non-degenerate faces; write each clause with a one-line reason and the
        place in the H2 design that supplies it: `claude-q/research/git_claude/lead_h2_export_r5/PROOF_DAG.md`, the H1 output
        `H1Output.chunk_between`, `integration/research/git_codex/lead_h2_*`);
    (b) `B2S1R2 D := AdmissibleInput Z D → Nonempty (MorseState D)`;
    (c) `B2S7R2 D` — cancellation of a crossing GIVEN its clearance (`B2CCancellationClearance`-style premises `hclear`, `hOld`,
        `hmark`), per crossing, not universally;
    (d) `B2S3R2`, `B2S6R2`, `B2S8R2` — the same statements as before except that every crossing they hand to the cancellation
        comes with its clearance, and everything is under `AdmissibleInput`;
    (e) `B2R2` — the final B2 statement under `AdmissibleInput`, and `b2R2_of_leaves`.
    Unchanged leaves (B2S2, B2S4, B2S5) are reused as they are.
R2. `B2CSanityR2.lean`: (i) `AdmissibleInput` is inhabited by a concrete non-degenerate instance and the seed exists there
    (non-vacuity); (ii) the triad of `exists_not_b2s1` is NOT admissible; (iii) `b2s7R2_holds` from your `b2s7_of_clearance`
    (this should now be an unconditional theorem); (iv) the old leaves imply the new ones where they were true.
R3. `REFREEZE_NOTE.md` (≤ 60 lines): old statement, new statement, why the change is minimal, what the consumer must now supply
    and where it gets it. An independent reviewer (another model) will check this note against the Lean file.
R4. Then prove `B2S2 D` (ordering by adjacent swaps: the adapter from `exists_original_native_relative_swap` to an arbitrary frozen
    state with joint support away from the marked open collar, then finite sorting). Stop it only at its strike limit.
Done = R1–R3 compiled with the audit `B2CAuditR2`, plus R4 proved or reduced by a compiled theorem to a smaller frozen statement.
