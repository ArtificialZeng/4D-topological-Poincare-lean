# LEAD-R16-CX-A9, continuation 2 (time box: 90 minutes) — the pinned A9 case to the end; non-vacuity first

`COMMON_R16.md` stays binding — read its LAST paragraph (the non-vacuity rule, added after your run started). Same scope, prefix `A9X`.
Run 1 is accepted (gate AcceptRow4A9PartsCx). The lead's route choice: the PINNED A9 case first, to an unconditional
`a9Target_holds`; the universal compression bridge only as far as the pinned case needs it.
New fact you must take into account: `Poincare4D.Row4Design.B4X.row3Geometry_isEmpty_of_lowNonterminal`
(`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_row4_b4b_r16_cx/native/source/B4XNative.lean`) proves that the frozen
`Row3Geometry Q` is EMPTY under `LowNonterminal Q 2` (a retained rim point without the required open Euclidean chart), so every
Row 4 leaf quantified over `E : Row3Geometry Q` is vacuous.
Targets:
T1 (first 15 minutes). `NONVACUITY.md`: the exact binders of the frozen `a9Target` and of `torusCompressionBridgeTarget`,
    `torusTransverseOnceTarget`: does any of them range over `Row3Geometry` or another input that is empty for the actual
    objects? For each input: the actual producer theorem, or EMPTY with the theorem. If `a9Target` is vacuous or its conclusion
    feeds only vacuous consumers, say so and state the repaired Row 3 contract your rounded one-sided compression DOES inhabit
    (its exact proposed Lean statement) — that statement is then the target of T2.
T2. Close the four open targets in this order: `roundedAtlasTarget`, `nativeCoreTorusTarget`, `compatibleNativeCoreTorusTarget`,
    `nativeFamilyCoefficientTarget` (use `familyPreparationTarget` for the one move against all cores), then `a9Target_holds`
    (or the repaired statement of T1) with NO hypotheses. Stop a target only at its strike limit.
T3. Audit `A9XAudit2`; `HANDOFF.md`. Final message ≤ 15 lines: what is unconditional, what is open, vacuous or not.
